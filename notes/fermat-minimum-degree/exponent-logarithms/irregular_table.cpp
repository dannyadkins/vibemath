// Scan Hart--Harvey--Ong indices.txt as plain text on stdin.
// Each row contains the prime followed by its irregular even indices.
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using U = std::uint64_t;
constexpr int T = 47;
using Row = std::array<U, T + 2>;
U binom[T + 2][T + 2];

U power(U x, U a, U p) {
    U y = 1;
    for (; a; a >>= 1, x = x*x % p)
        if (a & 1) y = y*x % p;
    return y;
}

bool independent(U p, const std::vector<int>& gaps, int last) {
    assert(last <= T && 2*last+3 <= int(p));
    int m = int(gaps.size()), cols = m;
    for (int j : gaps) cols += j <= last;
    int nr = (last-1)/2;
    if (nr < cols) return false;

    Row inv, H;
    H[1] = inv[1] = 1;
    for (int i=2; i<=last; ++i) {
        inv[i] = p - (p/i)*inv[p%i] % p;
        H[i] = (H[i-1]+inv[i]) % p;
    }

    Row rows[T/2];
    int extra = m;
    for (int a=0; a<m; ++a) {
        int j = gaps[a];
        Row f;
        f[1] = 1;
        for (int i=2; i<=last+1; ++i) {
            if (i>2 && i%2==0) f[i] = f[2]*f[i/2] % p;
            else f[i] = power(i, p-1-j, p);
        }
        U c = (2*p+2-2*f[2]) % p;
        for (int k=3; k<=last; k+=2) {
            int n = k+1;
            U x = 0;
            for (int i=1; i<=n; ++i) {
                U t = (binom[n][i]%p)*f[i] % p;
                x = (x + (i%2 ? t : p-t)) % p;
            }
            rows[(k-3)/2][a] = (x + 2*p - f[n] - (c*H[k])%p) % p;
        }
        if (j<=last) {
            Row poly{};
            poly[0] = 1;
            U invfact = 1;
            for (int k=1; k<=last; ++k) {
                for (int i=k; i>0; --i)
                    poly[i] = (poly[i]+k*poly[i-1]) % p;
                invfact = invfact*inv[k] % p;
                if (k>=3 && k%2)
                    rows[(k-3)/2][extra] = k<j ? 0 : invfact*poly[k-j] % p;
            }
            ++extra;
        }
    }
    assert(extra==cols);
    // Cross multiplication avoids all inversions at this stage.
    for (int i=0; i<cols; ++i) {
        int s=i;
        while (s<nr && !rows[s][i]) ++s;
        if (s==nr) return false;
        if (s!=i)
            for (int a=i; a<cols; ++a) std::swap(rows[i][a],rows[s][a]);
        for (int b=i+1; b<nr; ++b) {
            U z = rows[b][i];
            if (!z) continue;
            for (int a=i+1; a<cols; ++a)
                rows[b][a] = (rows[b][a]*rows[i][i] + p*p - z*rows[i][a]) % p;
        }
    }
    return true;
}

int test(U p, const std::vector<int>& gaps) {
    for (int t=2*int(gaps.size())+1; t<=T && 2*t+3<=int(p); t+=2)
        if (independent(p,gaps,t)) return t;
    return -1;
}

int main(int argc, char** argv) {
    const bool detail = argc==2 && std::string(argv[1])=="--detail";
    assert(detail || argc==1);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    for (int i=0;i<=T+1;++i) {
        binom[i][0] = binom[i][i] = 1;
        for (int j=1;j<i;++j)
            binom[i][j] = binom[i-1][j]+binom[i-1][j-1];
    }
    std::string line;
    std::vector<int> gaps;
    Row by_count{}, by_last{};
    U previous=0, count=0, failed=0, active=0;
    int high=0;
    while (std::getline(std::cin,line)) {
        ++count;
        auto end=line.data()+line.size();
        auto read=[end](const char*& s) {
            int a=0;
            auto r=std::from_chars(s,end,a);
            assert(r.ec==std::errc{} && r.ptr>s);
            s=r.ptr;
            return a;
        };
        const char* s=line.data();
        int p=read(s);
        assert(p>=2 && U(p)>previous && U(p)<(U(1)<<31));
        previous=p;
        gaps.clear();
        while (s<end) {
            assert(*s==' ');
            ++s;
            int a=read(s);
            assert(a>=2 && a<=p-3 && a%2==0);
            assert(gaps.empty() || gaps.back()>p-a);
            gaps.push_back(p-a);
        }
        assert(gaps.size()<=T);
        ++by_count[gaps.size()];
        if (!gaps.empty()) {
            ++active;
            int t=test(p,gaps);
            if (detail) std::cout<<"rank "<<p<<" "<<t<<"\n";
            if (t<0) {
                std::cout<<"failed "<<line<<std::endl;
                ++failed;
            } else {
                ++by_last[t];
                if (t>high) {
                    high=t;
                    std::cout<<"new maximum "<<t<<" at "<<line<<std::endl;
                }
            }
        }
        if (count%10000000==0) std::cerr<<"read "<<count<<" through "<<p<<"\n";
    }
    assert(std::cin.eof());
    for (int j=0;j<=T;++j) {
        if (by_count[j]) std::cout<<"index "<<j<<" "<<by_count[j]<<"\n";
        if (by_last[j]) std::cout<<"last "<<j<<" "<<by_last[j]<<"\n";
    }
    std::cout<<"records "<<count<<" active "<<active<<" failed "<<failed
             <<" final prime "<<previous<<std::endl;
    return failed?1:0;
}
