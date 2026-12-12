// Exponential coefficients of the graph in the two-end obstruction.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <gmpxx.h>

using Z = mpz_class;

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) return 2;
    const int m = std::atoi(argv[1]);
    if (m < 6 || m > 1000000 || m % 2) return 2;
    const int N = m + 4;
    using Layer = std::array<std::vector<Z>, 4>;
    Layer old, cur;
    std::vector<std::array<Z, 4>> c(N + 1);
    for (int j = 0; j <= 3; ++j) {
        old[j].resize(N + 2);
        cur[j].resize(N + 2);
    }
    old[0][0] = 1;
    for (int n = 1; n <= N; ++n) {
        for (int j = 1; j <= 3; ++j) {
            const int hi = std::min(N - n, 2*n - j);
            const int lo = (2*j - n%3 + 3)%3;
            for (int k = lo; k <= hi; k += 3) {
                Z& x = cur[j][k];
                x = (k+1)*old[j][k+1];
                if (k >= 3) x -= (k-2)*old[j][k-2];
                if (k) x += old[j-1][k-1];
            }
            if (!lo) c[n][j] = cur[j][0];
        }
        if (n == 1) old[0][0] = 0;
        std::swap(old, cur);
        if (n % 1000 == 0) std::cerr << "order " << n << std::endl;
    }
    if (argc == 3) {
        const unsigned long p = std::strtoul(argv[2], nullptr, 10);
        if (p <= static_cast<unsigned long>(N)) return 2;
        for (int i = 1; i <= N; ++i)
            for (int j = 1; j <= 3; ++j)
                if ((i+j)%3 == 0)
                    std::cout << i << " " << j << " "
                              << mpz_fdiv_ui(c[i][j].get_mpz_t(), p) << "\n";
    }
    int count = 0;
    Z fact = 120;
    for (int s = 4; s <= m; ++s) {
        fact *= (s+2);
        auto k = [s](int t) { return 1+((s+t-1)%3); };
        Z d = 0;
        for (int t : {-3,-1,0}) {
            const int i = k(t);
            if (i+2*t >= k(1)+2) continue;
            Z& a = c[s+t+i][i];
            d = gcd(d, a);
        }
        if (d != 0) {
            Z common = gcd(d, fact);
            while (common > 1) {
                d /= common;
                common = gcd(d, common*common);
            }
        }
        if (d != 1) std::cout << "exception " << s << " " << d << std::endl;
        ++count;
    }
    std::cout << "tested " << m << " " << count << std::endl;
}
