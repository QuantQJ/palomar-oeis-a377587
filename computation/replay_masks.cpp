// Exhaust all 129024 masks for K = 11..16, varying the bit and lane.
#define main replay_entry
#include "a377587_replay.cpp"
#undef main

template<int K> bool test() {
    U data[512 + lanes] = {};
    U* p = data + 512;
    for (I mask = 0; mask < (1U << K); ++mask) {
        const I pos = mask % (64 * lanes);
        for (I e = 0; e < K; ++e) {
            const I t = 512*64 + pos - (1U << e);
            const U bit = U(1) << (t%64);
            if ((mask >> e) & 1) data[t/64] |= bit;
            else data[t/64] &= ~bit;
        }
        U out[lanes];
        store(out, four_or_more<K>(p));
        if (((out[pos/64] >> (pos%64)) & 1) != (__builtin_popcount(mask) >= 4))
            return false;
    }
    return true;
}

int main() {
    return test<11>() && test<12>() && test<13>() &&
           test<14>() && test<15>() && test<16>() ? 0 : 1;
}
