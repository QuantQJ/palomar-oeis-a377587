"""Resumable search for the earliest odd integer with thirteen failed shifts."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PRIOR = json.loads((ROOT / 'a377587_bounds.json').read_text())
START = PRIOR['strict_lower']
WITNESS = PRIOR['upper']
WIDTH = 2**33
HOSTS = ('studio', 'dgx-spark', 'dgx-spark2', 'localhost')
# Parallel workers per machine (QJ approved 2026-12-05: 16 per Spark, 12 Studio, 8 MacBook).
SLOTS = {'studio': 12, 'dgx-spark': 16, 'dgx-spark2': 16, 'localhost': 0}
BATCH = 32  # chunks sent in one remote call, to keep the number of connections low
SOURCE = (ROOT / 'a377587_interval.cpp').read_bytes()
VERSION = hashlib.sha256(SOURCE).hexdigest()[:16]
BINARY = '.local/libexec/proof-search/a377587-' + VERSION
SSH = ['/usr/bin/ssh', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=5',
       '-o', 'ServerAliveInterval=15', '-o', 'ServerAliveCountMax=2']
REPORT = ROOT / 'a377587_live.json'
RECENT_RECEIPT_SECONDS = 15 * 60

# Coordinator runs on the Studio (moved from the MacBook 2026-12-05). Host labels are unchanged
# so the receipts database stays consistent: 'studio' is this machine, 'localhost' is the MacBook.
TARGET = {'localhost': 'macbook'}

def command(host, script, data=None, timeout=180):
    args = ['/bin/sh','-c',script] if host == 'studio' else SSH + [TARGET.get(host,host),script]
    proc = subprocess.run(args,input=data,cwd=Path.home(),capture_output=True,timeout=timeout,check=True)
    return proc.stdout.decode().strip()

def parse(output, lo, hi):
    lines = output.splitlines()
    hits = [int(re.fullmatch(r'hit ([0-9]+)',line)[1]) for line in lines[:-1]]
    expected = f'range {lo} {hi} exponents 13 odd_checked {(hi-lo)//2} hits {len(hits)}'
    if lines[-1:] != [expected] or any(n%2!=1 or not lo<n<hi for n in hits) or hits!=sorted(set(hits)):
        raise ValueError('Incomplete or inconsistent interval result')
    return hits

def run_interval(host, lo, hi):
    return parse(command(host,f'nice -n 12 {BINARY} {lo} {hi} 13',timeout=900),lo,hi)

def run_batch(host, chunks):
    script='set -e\n'+'\n'.join(f'nice -n 12 {BINARY} {lo} {hi} 13' for lo,hi in chunks)
    lines=command(host,script,timeout=1800).splitlines()
    results=[]; start=0
    for lo,hi in chunks:
        end=next((i for i in range(start,len(lines)) if lines[i].startswith('range ')),None)
        if end is None: raise ValueError('Missing interval result')
        results.append(parse('\n'.join(lines[start:end+1]),lo,hi)); start=end+1
    if start!=len(lines): raise ValueError('Unexpected extra output')
    return results

def prepare(host):
    script=f'''set -eu
mkdir -p .local/libexec/proof-search
if [ ! -x {BINARY} ]; then
    tmp=$(mktemp -d .local/libexec/proof-search/build.XXXXXX)
    trap 'rm -f "$tmp/sieve.cpp" "$tmp/sieve"; rmdir "$tmp"' EXIT
    cat > "$tmp/sieve.cpp"
    c++ -O3 -std=c++17 "$tmp/sieve.cpp" -o "$tmp/sieve"
    mv "$tmp/sieve" {BINARY}
fi'''
    command(host,script,data=SOURCE)
    if run_interval(host,WITNESS-81,WITNESS+79)!=[WITNESS]:
        raise ValueError(f'{host} failed the positive control')

def certify(n):
    # The independent PARI implementation must return one exact prime-square divisor per shift.
    prog=f'for(k=1,13,v={n}-2^k;f=factor(v);for(j=1,matsize(f)[1],if(f[j,2]>=2 && isprime(f[j,1]),print(k," ",f[j,1]);break)))\n'
    proc=subprocess.run(['/opt/homebrew/bin/gp','-fq'],input=prog,text=True,capture_output=True,timeout=180,check=True)
    rows=[list(map(int,s.split())) for s in proc.stdout.splitlines()]
    if [r[0] for r in rows]!=list(range(1,14)) or any((n-2**k)%(p*p) for k,p in rows):
        raise ValueError(f'PARI could not certify {n}')
    return [p for k,p in rows]

def save(report):
    with tempfile.NamedTemporaryFile(mode='w',dir=ROOT,delete=False) as handle:
        json.dump(report,handle,indent=2)
        handle.write('\n')
    os.replace(handle.name,REPORT)

def task(host,ready,chunks,delay):
    time.sleep(delay)
    if not ready:
        prepare(host)
    return [[[n,certify(n)] for n in hits] for hits in run_batch(host,chunks)]

def host_activity(now, finished, failures):
    activity = {}
    for host in HOSTS:
        receipt = finished.get(host)
        failure = failures.get(host)
        if failure is not None and (receipt is None or failure >= receipt):
            state = 'retrying'
        elif receipt is None:
            state = 'awaiting_first_receipt'
        elif now - receipt <= RECENT_RECEIPT_SECONDS:
            state = 'recent_verified_receipt'
        else:
            state = 'stale_receipt'
        activity[host] = dict(status=state, last_verified_receipt_unix=receipt, last_failure_unix=failure)
    return activity

def serve():
    db=sqlite3.connect(ROOT/'a377587_intervals.sqlite')
    db.execute('CREATE TABLE IF NOT EXISTS ranges (lo INTEGER PRIMARY KEY, hi INTEGER NOT NULL, host TEXT NOT NULL, hits TEXT NOT NULL, version TEXT NOT NULL, finished INTEGER NOT NULL)')
    db.execute("CREATE INDEX IF NOT EXISTS hits_only ON ranges(lo) WHERE hits != '[]'")
    totals=list(db.execute('SELECT host,count(*),max(finished) FROM ranges GROUP BY host'))
    counts={host: count for host,count,_ in totals}
    finished={host: stamp for host,_,stamp in totals}
    failures={}
    ready=set()
    retry={}
    active={}
    cursor=START
    upper=WITNESS
    extra=ROOT/"a377587_upper.json"
    witness_proof=PRIOR['prime_square_witnesses_by_exponent']
    with ThreadPoolExecutor(max_workers=sum(SLOTS.values())) as pool:
        while True:
            if extra.exists():
                candidate=json.loads(extra.read_text())
                if candidate['upper']<upper:
                    n=candidate['upper']
                    if n<=cursor or not n%2 or candidate['prime_square_witnesses_by_exponent']!=certify(n):
                        raise ValueError(f'Conflicting upper bound at {n}')
                    upper,witness_proof=n,candidate['prime_square_witnesses_by_exponent']
            # Restore both disjoint hit receipts and the contiguous negative prefix after restart.
            for receipt, in db.execute("SELECT hits FROM ranges WHERE hits != '[]'"):
                for n,proof in json.loads(receipt):
                    if n<upper:
                        upper,witness_proof=n,proof
            while cursor<upper:
                row=db.execute('SELECT hi,hits FROM ranges WHERE lo=?',(cursor,)).fetchone()
                if not row: break
                found=json.loads(row[1])
                cursor=found[0][0]-1 if found else row[0]
                if found: break
            solved=cursor==upper-1
            if not solved:
                booked={lo for host,chunks in active.values() for lo,hi in chunks}
                load={}
                for host,chunks in active.values(): load[host]=load.get(host,0)+1
                lo=cursor
                for host in HOSTS:
                    if retry.get(host,0)>time.time(): continue
                    started=0
                    while load.get(host,0)<SLOTS[host]:
                        chunks=[]
                        while len(chunks)<BATCH and lo<upper:
                            existing=db.execute('SELECT hi FROM ranges WHERE lo=?',(lo,)).fetchone()
                            if existing: lo=existing[0]
                            elif lo in booked: lo+=WIDTH
                            else:
                                hi=min(lo+WIDTH,WITNESS+1)
                                chunks.append((lo,hi)); booked.add(lo); lo=hi
                        if not chunks: break
                        future=pool.submit(task,host,host in ready,chunks,0.5*started)
                        active[future]=(host,chunks)
                        load[host]=load.get(host,0)+1; started+=1
            now=int(time.time())
            report=dict(sequence='A377587',index=13,strict_lower=cursor,upper=upper,proved_exact=solved,
                        prime_square_witnesses_by_exponent=witness_proof,
                        contiguous_odds_since_published_cutoff=(cursor-2**50)//2,
                        completed_chunks=counts,host_activity=host_activity(now,finished,failures),
                        recent_receipt_window_seconds=RECENT_RECEIPT_SECONDS,
                        assigned=[dict(host=h,low=c[0][0],high=c[-1][1],chunks=len(c),status='awaiting_receipt') for h,c in active.values()],updated_unix=now)
            save(report)
            if solved:
                subprocess.run(['/usr/bin/osascript','-e','on run argv\ndisplay notification (item 1 of argv) with title "A377587 exact term verified"\nend run','--',f'a(13) = {upper}. The exhaustive interval and all thirteen square divisors are verified.'],check=True)
                return
            if not active:
                time.sleep(10)
                continue
            done,_=wait(active,timeout=30,return_when=FIRST_COMPLETED)
            for future in done:
                host,chunks=active.pop(future)
                try:
                    results=future.result()
                except Exception as exc:
                    failures[host]=int(time.time())
                    ready.discard(host)
                    retry[host]=time.time()+60
                    print(f'{time.ctime()} {host} {chunks[0][0]} pending retry: {str(exc)[:300]}',flush=True)
                    continue
                stamp=int(time.time())
                with db:
                    for (lo,hi),hits in zip(chunks,results):
                        db.execute('INSERT INTO ranges VALUES (?,?,?,?,?,?)',(lo,hi,host,json.dumps(hits),VERSION,stamp))
                finished[host]=stamp
                failures.pop(host,None)
                counts[host]=counts.get(host,0)+len(chunks)
                ready.add(host)

if __name__=='__main__':
    with (ROOT/'a377587-fleet.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        serve()
