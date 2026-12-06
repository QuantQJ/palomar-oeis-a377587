Compile: `c++ -O3 -std=c++17 -o sieve a377587_interval.cpp`. Run: `./sieve <low> <high> 13` (low, high even).
`python3 verify.py a377587_intervals.sqlite` checks the witnesses and that the recorded intervals cover
[2^50 + 2^32, N + 1) without gap or overlap. The slice [2^50, 2^50 + 2^32) is covered by
`a377587_gap_2p50.txt` and `a377587_first_chunk_receipt.txt`.
