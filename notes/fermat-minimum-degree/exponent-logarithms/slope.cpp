// Check (110) on the prime field with exact integer dot products.
// Build with assertions enabled. On macOS use -framework Accelerate.
#ifdef __APPLE__
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#else
#include <cblas.h>
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
using V = std::vector<int>;
using D = std::vector<double>;

int main(int argc, char** argv) {
    assert(argc == 2 || (argc == 3 && std::string(argv[2]) == "--roots"));
    int p = std::stoi(argv[1]);
    assert(11 <= p && p <= 10000);
    for (int a=2; a*a<=p; ++a) assert(p%a);
    int g = p/2, count = 0, doubleCount = 0;
    V inv(p), power(p,1);
    inv[1] = 1;
    for (int j=2; j<p; ++j) inv[j] = p - (p/j)*inv[p%j]%p;
    // m^(2j) for one representative m of each pair m,-m.
    D M(g*g);
    std::fill_n(M.data(), g, 1);
    for (int j=1; j<g; ++j)
        for (int m=1; m<=g; ++m)
            M[j*g+m-1] = I(M[(j-1)*g+m-1])*m*m%p;
    // Even and odd parts relative to m. The constant position is zero.
    for (int lo=1; lo<=p-2; lo+=192) {
        int n = std::min(192, p-1-lo), k = (lo+n-1)/2+1;
        D A(2*n*k), B(2*n*g);
        for (int i=0; i<n; ++i) {
            int d = lo+i;
            int u = d;
            for (int j=0; j<d-1; ++j) u = u*d%p;
            power[d] = u*inv[d]%p;
            int bin = 1;
            for (int a=1; a<=d; ++a) {
                bin = I(bin)*(d+1-a)*inv[a]%p;
                A[(2*i+a%2)*k+a/2] = bin*power[a]%p;
                power[a] = a*power[a]%p;
            }
            assert(bin == 1 && power[d]==u);
        }
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, 2*n,g,k,
                    1., A.data(),k, M.data(),g, 0., B.data(),g);
        for (double x: B) assert(x>=0 && x<=I(k)*p*p && double(I(x))==x);
        for (int i=0; i<n; ++i) {
            int d=lo+i;
            for (int m=1; m<=g; ++m) {
                int x=I(B[2*i*g+m-1])%p, y=I(B[(2*i+1)*g+m-1])%p;
                for (int t: {m,p-m}) {
                    if (t==p-1 || (x+t*y)%p) continue;
                    // Re-evaluate at each root by simultaneous Horner steps.
                    int v=0, a1=0, a2=0;
                    for (int j=d; j>=0; --j) {
                        int c=A[(2*i+j%2)*k+j/2];
                        a2=(a2*t+2*a1)%p;
                        a1=(a1*t+v)%p;
                        v=(v*t+c)%p;
                    }
                    assert(!v);
                    ++count;
                    if (!a1) ++doubleCount;
                    if (argc==3) std::cerr<<d<<" "<<t<<" "<<a1<<" "<<a2<<"\n";
                    if (!a1 && !a2) {
                        std::cerr<<"triple root "<<p<<" "<<d<<" "<<t<<"\n";
                        return 1;
                    }
                }
            }
        }
    }
    std::cout<<p<<" "<<p-2<<" "<<count<<" "<<doubleCount<<"\n";
}
