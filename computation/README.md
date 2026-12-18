Compile: `c++ -O3 -std=c++17 -o sieve a377587_interval.cpp`. Run: `./sieve <low> <high> 13` (low, high even).
`python3 verify.py a377587_intervals.sqlite` checks the witnesses and that the recorded intervals cover
[2^50 + 2^32, N + 1) without gap or overlap. The slice [2^50, 2^50 + 2^32) is covered by
`a377587_gap_2p50.txt` and `a377587_first_chunk_receipt.txt`.

## Optional interval replay

The archived computation above used the original interval program. For a separate
CPU implementation with the same hit and range lines, try the following from this
directory. The first comparison checks output compatibility with the archived
first chunk. That interval has no hits, so a matching receipt alone cannot
establish that the sieve marks every required position.

```sh
c++ -O3 -std=c++17 a377587_replay.cpp -o replay
./replay 1125899906842624 1125908496777216 13 | diff - a377587_first_chunk_receipt.txt
./replay 9579717479644588 9579717479644590 13
python3 test_replay.py
```

Pass even endpoints with `2^k <= low < high <= 2^62` and `11 <= k <= 16`.
The upper endpoint is excluded. For a local build add `-march=native` to the
compile and test commands to enable AVX-512 on capable hosts. Compile separately
on each target CPU. The tests exhaust the four-mark filter inputs and compare 120 intervals with
the original program. Three intervals put the known a(13) hit just before,
at and just after the start of the second band.

For each exponent count, `replay_marks.cpp` compares the marks in full and
partial blocks, including their prefixes, with a direct prime-square sieve.
Two-block test bands exercise both the prefix carried between blocks and
the prefix rebuilt at each band restart. The executable retains its full
band size of 2^31 odd positions. The comparison rejects marks on squarefree
integers and missing marks on multiples of non-deferred prime squares.
Multiples of deferred squares may also be marked by the cofactor loop.
A short interval near a(13) tests a required cofactor of 30011. Separate
integer square-root checks cover rounding near the upper limit.

A prime square other than 9 divides at most one shifted odd number for these
exponent windows. The replay tool leaves some small prime squares unmarked and
requires at least four marks among the remaining shifts. It checks the deferred
squares at every survivor. For large squares it loops over cofactors first to
avoid constructing a prime table up to the square root of the upper endpoint.
