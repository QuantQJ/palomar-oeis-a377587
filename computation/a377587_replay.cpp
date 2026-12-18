// Optional CPU replay for the A377587 interval search. Compile as C++17.
// Odd n in [low, high), exponents 1..K. The original program is unchanged.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <type_traits>
#include <vector>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

using U = std::uint64_t;
using I = std::uint32_t;

// One bit for each odd integer. Adjacent 64-bit words provide the
// low and high halves of each unaligned load, including across lanes.
#ifdef __AVX512F__
using V = __m512i;
constexpr I lanes = 8;
inline V load(const U* p) { return _mm512_loadu_si512(p); }
inline void store(U* p, V x) { _mm512_storeu_si512(p, x); }
inline bool any(V x) { return _mm512_test_epi64_mask(x, x); }
inline V parity(V x, V y, V z) { return _mm512_ternarylogic_epi64(x, y, z, 0x96); }
inline V majority(V x, V y, V z) { return _mm512_ternarylogic_epi64(x, y, z, 0xe8); }
#else
using V = U;
constexpr I lanes = 1;
inline V load(const U* p) { return *p; }
inline void store(U* p, V x) { *p = x; }
inline bool any(V x) { return x != 0; }
inline V parity(V x, V y, V z) { return x ^ y ^ z; }
inline V majority(V x, V y, V z) { return (x & y) | ((x | y) & z); }
#endif

template<int bits> inline V shifted(V prev, V curr) {
#ifdef __AVX512VBMI2__
    return _mm512_shrdi_epi64(prev, curr, 64 - bits);
#elif defined(__AVX512F__)
    return _mm512_maskz_srli_epi64(0xff, prev, 64 - bits) |
           _mm512_maskz_slli_epi64(0xff, curr, bits);
#else
    return (prev >> (64 - bits)) | (curr << bits);
#endif
}

// A full adder on three inputs returns a weight-one sum and a weight-two
// carry. The parallel test below asks whether at least two carries occur.
template<int K> inline V four_or_more(const U* p) {
    const V prev = load(p - 1), curr = load(p);
    const V a = shifted<1>(prev, curr), b = shifted<2>(prev, curr);
    const V c = shifted<4>(prev, curr), d = shifted<8>(prev, curr);
    const V e = shifted<16>(prev, curr), f = shifted<32>(prev, curr);
    const V g = prev, h = load(p - 2), i = load(p - 4);
    const V j = load(p - 8), k = load(p - 16);
    const V l = K >= 12 ? load(p - 32) : V{};
    const V m = K >= 13 ? load(p - 64) : V{};
    const V n = K >= 14 ? load(p - 128) : V{};
    const V o = K >= 15 ? load(p - 256) : V{};

    const V s = parity(a,b,c), t = parity(d,e,f), u = parity(g,h,i);
    const V v = parity(j,k,l), w = parity(m,n,o), r = parity(s,t,u);
    const V c1 = majority(a,b,c), c2 = majority(d,e,f), c3 = majority(g,h,i);
    const V c4 = majority(j,k,l), c5 = majority(m,n,o), c6 = majority(s,t,u);
    const V c7 = majority(r,v,w);
    const V x = parity(c1,c2,c3), y = parity(c4,c5,c6);
    V keep = majority(c1,c2,c3) | majority(c4,c5,c6) | majority(x,y,c7);
    if constexpr (K == 16) {
        // Add the last bit to the sole weight-one bit left over.
        V c8 = load(p - 512) & parity(r,v,w);
        keep |= c8 & (x | y | c7);
    }
    return keep;
}

U isqrt(U x) {
    U d = U(std::sqrt(double(x)));
    while (d*d > x) --d;
    while ((d+1)*(d+1) <= x) ++d;
    return d;
}

std::vector<U> odd_squares(I top) {
    std::vector<bool> composite(top + 1);
    std::vector<U> squares;
    for (U p = 3; p <= top; p += 2) {
        if (composite[p]) continue;
        squares.push_back(p*p);
        for (U i = p*p; i <= top; i += 2*p) composite[i] = true;
    }
    return squares;
}

// Tests can inspect each completed block, including the carried prefix.
// Smaller test bands exercise restarts without scanning billions of positions.
template<int K, auto inspect = nullptr, U band = U(1) << 31>
void replay(U low, U high) {
    static_assert(11 <= K && K <= 16);
    // If p^2 divides two remainders then p^2 divides 2^gap - 1.
    // For 1 <= gap <= 15 only 3 can repeat, with period 6. Defer
    // 3 and K-ceil(K/6)-4 other primes. A hit still needs four marks.
    constexpr I defer = 1 + K - (K+5)/6 - 4;
    constexpr I pad = 1U << (K-1);
    constexpr I block = 1U << 20;     // odd positions per bit array
    static_assert(band > 0 && band % block == 0);
    const I top = std::max(251U, I(2 * std::cbrt(double(high))));
    const auto squares = odd_squares(top);
    const auto split = std::lower_bound(squares.begin(), squares.end(), U(block));
    std::vector<I> offset(split - squares.begin());
    std::vector<std::vector<I>> bins(band / block);
    std::vector<U> bits((pad + block)/64 + lanes);
    U hits = 0;
    const U count = (high-low)/2;
    for (U base = 0; base < count; base += band) {
        const U width = std::min(band, count-base);
        const U first = low + 2*base + 1 - 2*pad;
        const U last = first + 2*(width + pad - 1);
        for (auto& bin : bins) bin.clear();
        std::fill_n(bits.begin(), pad/64, U(0));
        auto mark = [&](U t) {
            if (t < pad) bits[t/64] |= U(1) << (t%64);
            else bins[(t-pad)/block].push_back(I((t-pad)%block));
        };

        // For a small square save the next offset, for a sparse square
        // put its marks into the affected blocks. Both include the prefix.
        for (I j = defer; j < squares.size() && squares[j] <= last; ++j) {
            const U q = squares[j];
            const U m = ((first + q - 1)/q) | 1;
            U t = (m*q - first)/2;
            if (q < block) {
                for (; t < pad; t += q) mark(t);
                offset[j] = I(t-pad);
            } else {
                for (; t < pad + width; t += q) mark(t);
            }
        }

        // top affects only speed. For every odd d > top, enumerate the
        // cofactor m first to cover m*d*d. Composite d also give valid marks.
        for (U m = 1; m <= last/(U(top+1)*(top+1)); m += 2) {
            U d = isqrt(last/m);
            if (d%2 == 0) --d;
            for (; d > top && m*d*d >= first; d -= 2) mark((m*d*d - first)/2);
        }

        U* body = bits.data() + pad/64;
        for (U b = 0; b < width; b += block) {
            const I len = I(std::min<U>(block, width-b));
            std::fill_n(body, (len+63)/64 + lanes, U(0));
            for (I j = defer; j < offset.size() && squares[j] <= last; ++j) {
                I t = offset[j];
                for (; t < len; t += I(squares[j])) body[t/64] |= U(1) << (t%64);
                offset[j] = t - len;
            }
            for (I t : bins[b/block]) body[t/64] |= U(1) << (t%64);

            if constexpr (!std::is_same_v<decltype(inspect), std::nullptr_t>)
                inspect(K, low + 2*(base+b) + 1 - 2*pad, bits.data(), pad + len);

            auto check = [&](I i) {
                const U n = low + 2*(base+b+i) + 1;
                for (I shift = 1; shift <= pad; shift *= 2) {
                    const I t = pad + i - shift;
                    if ((bits[t/64] >> (t%64)) & 1) continue;
                    I j = 0;
                    while (j < defer && (n - 2*shift) % squares[j]) ++j;
                    if (j == defer) return;
                }
                std::cout << "hit " << n << '\n';
                ++hits;
            };
            for (I t = 0; t < len; t += lanes*64) {
                const V live = four_or_more<K>(body + t/64);
                if (!any(live)) continue;
                U words[lanes];
                store(words, live);
                for (I j = 0; j < lanes; ++j) {
                    for (U w = words[j]; w; w &= w-1) {
                        I i = t + j*64 + __builtin_ctzll(w);
                        if (i < len) check(i);
                    }
                }
            }
            if (b+len < width) std::copy_n(body + (len-pad)/64, pad/64, bits.data());
        }
    }
    std::cout << "range " << low << " " << high << " exponents " << K
              << " odd_checked " << count << " hits " << hits << '\n';
}

bool number(const char* str, U& value) {
    const char* end = str + std::strlen(str);
    auto result = std::from_chars(str, end, value);
    return result.ec == std::errc{} && result.ptr == end;
}

int main(int argc, char** argv) {
    U low, high, k;
    if (argc != 4 || !number(argv[1], low) || !number(argv[2], high) ||
        !number(argv[3], k) || k < 11 || k > 16 || low%2 || high%2 ||
        high <= low || low < (U(1) << k) || high > (U(1) << 62)) return 2;
    switch (k) {
        case 11: replay<11>(low, high); break;
        case 12: replay<12>(low, high); break;
        case 13: replay<13>(low, high); break;
        case 14: replay<14>(low, high); break;
        case 15: replay<15>(low, high); break;
        case 16: replay<16>(low, high); break;
    }
    return 0;
}
