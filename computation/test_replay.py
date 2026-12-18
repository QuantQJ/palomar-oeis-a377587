"""Run python3 test_replay.py [-march=native] with a C++17 compiler."""
import os
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

def build(directory, source, flags):
    target = Path(directory) / source
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                    *flags, HERE / (source + ".cpp"), "-o", target], check=True)
    return target

def run(directory, flags):
    ref = build(directory, "a377587_interval", [])
    replay = build(directory, "a377587_replay", flags)
    subprocess.run([build(directory, "replay_masks", flags)], check=True)
    print("All 129024 masks passed.")
    subprocess.check_output([build(directory, "replay_marks", flags)])
    print("Sieve marks and prefixes passed for K=11..16.")
    count = 0

    def compare(low, high, k):
        nonlocal count
        args = [str(low), str(high), str(k)]
        expected = subprocess.check_output([ref, *args])
        output = subprocess.check_output([replay, *args])
        if output != expected:
            raise ValueError((args, expected, output))
        count += 1

    rng = random.Random(377587)
    for k in range(11, 17):
        a = 1 << k
        for length in [1, 63, 64, 65, 511, 512, 513, 1048577]:
            compare(a, a + 2*length, k)
        for _ in range(8):
            a = rng.randrange(1 << k, 1 << 34, 2)
            compare(a, a + rng.randrange(2, 1 << 22, 2), k)

    # Test inclusive/exclusive ends and the history carried between blocks.
    for k, n in [(11, 23373845739407), (12, 60690478781437), (13, 9579717479644589)]:
        for a, b in [(n-1,n+1), (n-21,n-1), (n+1,n+43), (n-1,n+257)]:
            compare(a, b, k)
        for d in [-1, 0, 1]:
            compare(n - 1 - 2*((1 << 20) + d), n + 257, k)
    # Place a known hit just after, exactly at and just before the first
    # odd position of the second band (2^31 odd positions per band).
    n = 9579717479644589
    for d in (-2, 0, 2):
        compare(n - 1 - (1 << 32) + d, n + 257, 13)
    print(count, "intervals matched the original program.")

    # Above the original range, validate the witnesses without a sieve.
    n = 218243035014578023
    for e, p in enumerate([7,3,73,19,11,53,41,3,23,97,5,251,17,3], 1):
        if (n - 2**e) % (p*p):
            raise ValueError((n,e,p))
    got = subprocess.check_output([replay, str(n-1), str(n+1), "14"], text=True)
    if got != f"hit {n}\nrange {n-1} {n+1} exponents 14 odd_checked 1 hits 1\n":
        raise ValueError(got)
    for args in [(1,2,11), (4096,4097,11), (2046,2048,11), (4096,4096,11),
                 (4096,4100,10), (1<<17,1<<18,17), (1<<20,(1<<62)+2,13)]:
        if subprocess.run([replay, *map(str,args)]).returncode != 2:
            raise ValueError(args)
    print("Upper-range witness and invalid inputs passed.")

if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        run(tmp, sys.argv[1:])
