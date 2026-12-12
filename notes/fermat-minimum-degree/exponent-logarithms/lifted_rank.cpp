// Streamed row reduction for (96),(97). Native 32-bit input from lifted_rank.py.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint32_t;
using Wide = std::int64_t;
using Vector = std::vector<Word>;

static int p, g;
static Vector inv;

static int mod(Wide x) {
    int r = x % p;
    return r < 0 ? r+p : r;
}

static int regulator(int j, const Word *L, const Word *R, int val) {
    int t = g+j;
    auto wedge = [&](int a,int b) {
        return Wide(L[a])*R[b] - Wide(L[b])*R[a];
    };
    Wide A=0, B=0;
    for (int a=1; a<t; ++a)
        A += Wide(t-2*a)*L[a]*R[t-a];
    for (int a=1; a<j; ++a)
        B += Wide(j-2*a)*(Wide(L[a+g])*R[j-a]+Wide(L[a])*R[j+g-a]);
    return mod(wedge(0,j)*inv[2] + wedge(1,j-1)*inv[j]
             - A*inv[(2*t)%p] + B*inv[2*j]
             + Wide(val)*R[t]*(Wide(inv[t])-inv[j]));
}

// Return t_{2a,2b} as a vector indexed by a, with b = j-a mod g.
// Row coefficients in each echelon step fit in 32 bits because
// there are at most g/2 normalized pivots, and p < 1000.
static Vector solve(int n, bool cup, const Vector &symbols, int count) {
    const int j=(p+1-n)/2;
    std::vector<int> left,right;
    for (int a=0; a<g; ++a) {
        int b=(j-a+g)%g;
        if (a<b) {
            left.push_back(a);
            right.push_back(b);
        }
    }
    const int k=left.size();
    std::vector<Vector> piv(k);
    std::vector<Vector> raw(count,Vector(k+1));
    int rank=0;
    for(int i=0; i<count; ++i) {
        const Word *X = symbols.data()+i*(2*g+2*p);
        const Word *Y = X+g;
        const Word *L = Y+g;
        const Word *R = L+p;
        Vector &v=raw[i];
        for(int a=0; a<k; ++a)
            v[a]=mod(Wide(X[left[a]])*Y[right[a]]-Wide(Y[left[a]])*X[right[a]]);
        if(!cup) v[k]=regulator(j,L,R,X[0]);
        if(rank==k) continue;
        Vector w=v;
        for(int a=0; a<k; ++a) {
            int x=w[a]%p;
            if(!x) continue;
            if(piv[a].empty()) {
                w[a]=1;
                for(int b=a+1;b<=k;++b)w[b]=w[b]%p*inv[x]%p;
                piv[a]=std::move(w);
                ++rank;
                break;
            }
            const Word *z=piv[a].data();
            Word t=p-x;
            for(int b=a+1;b<=k;++b) w[b]+=t*z[b];
        }
    }
    // A missing valuation column is harmless when only unit pairs are needed.
    bool emptyVal=!cup && piv[0].empty();
    if(rank!=k-int(cup)-int(emptyVal))return {Word(k-rank)};
    Vector x(k);
    for(int a=k-1; a>=0; --a) {
        auto &v=piv[a];
        if(v.empty()) {x[a]=1;continue;}
        Wide t=v[k];
        for (int b=a+1; b<k; ++b)t-=v[b]*x[b];
        x[a]=mod(t);
    }
    // Also check rows not used in solving.
    for(auto &v:raw) {
        Wide t=v[k];
        for (int b=0;b<k;++b)t-=v[b]*x[b];
        assert(mod(t)==0);
    }
    Vector y(g);
    for(int a=0;a<k;++a) {
        y[left[a]]=x[a];
        y[right[a]]=(p-x[a])%p;
    }
    return y;
}

int main() {
    static_assert(sizeof(Word)==4);
    int count;
    std::cin >> p >> count;
    assert(11<=p && p<1000 && p%2==1);
    assert(0<count && count<=2*p);
    g=p/2;
    std::vector<bool> cup(p,false);
    for (int n; std::cin>>n && n; ) {assert(0<n && n<p);cup[n]=true;}
    assert(std::cin.get()=='\n');
    inv.resize(p);
    inv[1]=1;
    for(int i=2;i<p;++i)inv[i]=p-(p/i)*inv[p%i]%p;
    Vector V(count*(2*g+2*p));
    std::cin.read(reinterpret_cast<char*>(V.data()),V.size()*sizeof(Word));
    assert(std::cin && std::cin.peek()==EOF);
    for(auto x:V)assert(x<Word(p));
    for(int n=6;n<p-1;n+=2) {
        auto row=solve(n,cup[n],V,count);
        std::cout<<n;
        for(int v:row) std::cout<<" "<<v;
        std::cout<<"\n";
    }
}
