"""Independent checks for a(13) of OEIS A377587. Usage: python3 verify.py [a377587_intervals.sqlite]"""
import sqlite3, sys
N = 9579717479644589
W = [3, 13, 19, 101, 7, 5, 3, 29, 23, 41, 11, 17, 3]
assert N % 2 == 1 and N > 2 ** 13
for k, p in enumerate(W, start=1):
    assert all(p % q for q in range(2, p)), p          # p is prime
    assert (N - 2 ** k) % (p * p) == 0, k               # p^2 divides N - 2^k
print("witness check passed: N - 2^k is divisible by p_k^2 for k = 1..13")
if len(sys.argv) > 1:
    db = sqlite3.connect(sys.argv[1])
    rows = db.execute("select lo, hi, hits from ranges order by lo").fetchall()
    START = 2 ** 50 + 2 ** 32      # [2^50, 2^50 + 2^32) is covered by the separate receipts in this folder
    assert rows[0][0] == START, rows[0][0]
    for (lo, hi, _), (lo2, _, _) in zip(rows, rows[1:]):
        assert hi == lo2, (lo, hi, lo2)                 # contiguous, no gap, no overlap
    assert rows[-1][1] == N + 1
    hits = [r for r in rows if r[2] != "[]"]
    assert len(hits) == 1 and hits[0][2].startswith("[[%d," % N), hits
    print("coverage check passed: %d contiguous intervals from 2^50 + 2^32 to N + 1; the only hit is N" % len(rows))
