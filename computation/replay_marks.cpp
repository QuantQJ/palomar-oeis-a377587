// Compare the replay's bit array with a direct sieve of odd prime squares.
#define main replay_entry
#include "a377587_replay.cpp"
#undef main
#include <stdexcept>
#include <string>

static U next_odd;

// 0 = squarefree, 1 = only deferred prime squares, 2 = must be marked.
// A composite square from the cofactor loop can legitimately mark case 1.
void inspect_marks(int k, U first, const U* bits, I size) {
    const I pad = 1U << (k-1);
    if (first + 2*pad != next_odd || size <= pad)
        throw std::runtime_error("missing or overlapping block");
    next_odd = first + 2*size;
    const U last = next_odd - 2;
    constexpr U first_required[] = {19, 23, 23, 29, 31, 37}; // K = 11..16
    std::vector<unsigned char> expected(size);
    std::vector<bool> composite(U(std::sqrt(double(last))) + 2);
    for (U p = 3; p*p <= last; p += 2) {
        if (composite[p]) continue;
        const U q = p*p;
        for (U j = q; j < composite.size(); j += 2*p) composite[j] = true;
        // Walk all multiples and discard even ones. No offsets or bins.
        for (U n = first + (q-first%q)%q; n <= last; n += q)
            if (n%2) expected[(n-first)/2] = p < first_required[k-11] ? 1 : 2;
    }
    for (I t = 0; t < size; ++t) {
        const bool marked = (bits[t/64] >> (t%64)) & 1;
        if (expected[t] != 1 && marked != (expected[t] == 2))
            throw std::runtime_error("wrong mark at " + std::to_string(first + 2*t)
                                     + " for K=" + std::to_string(k));
    }
}

template<int K> void check_interval(U low, U count) {
    constexpr U band = U(1) << 21;
    const U high = low + 2*count;
    next_odd = low + 1;
    replay<K, inspect_marks, band>(low, high);
    if (next_odd != high + 1) throw std::runtime_error("incomplete interval");
}

template<int K> void test_marks() {
    // Two blocks per band test both carried and freshly rebuilt prefixes.
    // Include two full bands followed by a partial third band.
    // The higher interval also puts 65537^2 in the prefix and spans squares
    // on both sides of the bin and cofactor cutoffs.
    constexpr U count = (U(1) << 22) + 513;
    check_interval<K>(U(1) << K, count);
    check_interval<K>(U(65537)*65537 + 1, count);
}

void test_roots() {
    // Check both sides of exact squares where conversion to double can
    // round the input, without allocating a reference sieve up to 2^31.
    for (U d : {U(100000001), U(1) << 30, (U(1) << 31) - 1}) {
        if (isqrt(d*d - 1) != d-1 || isqrt(d*d) != d || isqrt(d*d + 1) != d)
            throw std::runtime_error("wrong integer square root");
    }
}

int main() try {
    test_marks<11>(); test_marks<12>(); test_marks<13>();
    test_marks<14>(); test_marks<15>(); test_marks<16>();
    // The first odd position has just one prime-square divisor, 564983^2.
    // Its prime exceeds top, so only the cofactor m = 30011 can mark it.
    check_interval<13>(U(30011)*564983*564983 - 1, 513);
    test_roots();
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
