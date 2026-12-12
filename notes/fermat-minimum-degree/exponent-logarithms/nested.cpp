// Standard disks for p=5 mod 6. Compile with assertions and 64-bit GMP.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <gmp.h>
using Wide = std::int64_t;
using Word = std::uint32_t;
using Vec = std::vector<Word>;
using Rows = std::array<Vec,3>;
using Mat = std::vector<Vec>;
int p,g,h;
Vec inv,fac,ifac;
int mod(Wide x) {
    int y=x%p;
    return y<0 ? y+p : y;
}
int third(int a) {return (a%3+3)%3;}

// Products by packing one coefficient in each limb. All inputs reduced.
Vec mul(const Vec &a,const Vec &b) {
    static_assert(GMP_NUMB_BITS==64);
    if(a.size()<b.size())return mul(b,a);
    assert(b.size() && a.size()<=size_t(p+3));
    Vec c(a.size()+b.size()-1);
    if(b.size()<=12) {
        for(size_t i=0;i<a.size();i++)
            for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];
        for(auto &v:c)v%=p;
    } else {
        std::vector<mp_limb_t> A(a.begin(),a.end()), B(b.begin(),b.end()), C(c.size()+1);
        mpn_mul(C.data(),A.data(),A.size(),B.data(),B.size());
        assert(C.back()==0);
        for(size_t i=0;i<c.size();i++)c[i]=C[i]%p;
    }
    return c;
}

// Polynomial numerator for a cusp of index a, with its irrelevant
// nonzero scalar dropped. Pair the complementary indices.
Vec product(int a,int lo,int hi) {
    if(lo>=hi)return {1};
    if(hi==lo+1) {
        if(2*lo==a)return {1,1};
        int b=-3*a*a,c=(a-2*lo)*(a-2*lo);
        return {Word(mod(b-c)),Word(mod(2*(b+c))),Word(mod(b-c))};
    }
    int m=(lo+hi)/2;
    return mul(product(a,lo,m),product(a,m,hi));
}

Rows cusp(int a) {
    Vec P=product(a,1,a/2+1);
    assert(int(P.size())==a);
    // Z (1+Z+Z^2) P_a /(1-Z)^(a+1) through degree p.
    Vec D(p-a);
    D[0]=1;
    for(int i=1;i<p-a;i++)D[i]=mod(Wide(D[i-1])*(a+i)*inv[i]);
    Vec v=mul(mul(P,Vec{0,1,1,1}),D);
    Rows C;
    for(int t=1;t>=-1;--t) {
        int c=t==1 ? -a : t==0 ? 1 : -int(inv[a]);
        C[t+1].resize(p+1);
        for(int j=0;j<=p;j++)C[t+1][j]=mod(Wide(v[j])*c);
        for(int j=p;j>0;j--)v[j]=mod(int(v[j])-int(v[j-1]));
    }
    return C;
}

Mat graph() {
    // G(V)=V^2 A(V^3), G'(V)=V B(V^3), 3 G'' = 1 - G'^3.
    int l=h/3+1;
    Vec A(l),B(l),C(l);
    for(int i=0;i<l;i++) {
        Wide s=0;
        for(int a=0;a<i;a++)s+=B[a]*C[i-1-a];
        B[i]=i ? mod(-Wide(mod(s))*inv[3]*inv[3*i+1]) : inv[3];
        A[i]=B[i]*inv[3*i+2]%p;
        s=0;
        for(int a=0;a<=i;a++)s+=B[a]*B[i-a];
        C[i]=mod(s);
    }
    Mat phi(h+1,Vec(h+1));
    phi[0][0]=1;
    Vec e={1};
    for(int k=1;k<=h;k++){
        e=mul(e,A);
        e.resize((h-k)/3+1);
        for(int i=k;i<=h;i+=3)
            phi[i][k]=mod(Wide(fac[i+k])*ifac[k]*e[(i-k)/3]);
    }
    return phi;
}

// After reduction modulo Z^(p+1)-1, take (1-Z^3) and retain
// the coefficients with indices 3 through p.
Rows sixth(const Mat &phi,int s,bool flip) {
    Rows F;
    for(int t=-1;t<=1;t++){
        auto &v=F[t+1];
        v.assign(p+1,0);
        int i=s+t;
        if(i<0)continue;
        for(int k=i%3;k<=i;k+=3) {
            int j=flip ? p-t-s-k : s+k;
            assert(j>=0 && j<=p);
            int y=phi[i][k];
            if(flip && t==0)y=-y;
            v[j]=mod(int(v[j])+y);
            if(j+3<=p)v[j+3]=mod(int(v[j+3])-y);
        }
    }
    return F;
}

struct Test {
    int t,l,depth;
};
struct Echelon {
    Mat piv;
    Vec level;
    int count=0,slack=100000;
    explicit Echelon(Vec L):piv(L.size()),level(std::move(L)){}
    void add(Vec r,int cap){
        assert(r.size()==piv.size());
        const int step=int(((Wide(1)<<32)-p-1)/(p*p));
        int n=int(r.size());
        for(int i=0;i<n;i++){
            if(int(level[i])>cap)break;
            if(i && i%step==0)for(int l=i;l<n;l++)r[l]%=p;
            int a=r[i]%p;
            if(!a)continue;
            if(piv[i].empty()){
                r[i]=1;
                for(int j=i+1;j<n;j++)r[j]=r[j]%p*inv[a]%p;
                piv[i]=std::move(r);
                ++count;
                slack=std::min(slack,cap-int(level[i]));
                return;
            }
            Word s=p-a;
            const Word *w=piv[i].data();
            for(int l=i+1;l<n;l++)r[l]+=s*w[l];
        }
        std::cerr<<"failed "<<p<<" after "<<count<<" columns of "<<n<<" at "<<cap<<std::endl;
        std::abort();
    }
};

std::vector<Test> high(int eps) {
    std::vector<Test> out;
    for(int k=1;k<=g;k++) {
        if((k%2 ? 1 : -1)!=eps)continue;
        for(int t=-1;t<=1;t++)
            if(int l=p-k+t;l<=p-3-std::abs(t))out.push_back({t,l,k});
    }
    return out;
}

void upper(Echelon &E,const std::vector<Test> &tests,const Rows &v,int cap) {
    Rows R;
    for(int t=-1;t<=1;t++) {
        int start=t==-1 ? 4 : 3;
        int n=p-2-std::abs(t);
        Vec a(n),b(n);
        for(int l=0;l<n;l++){
            a[l]=ifac[l]*v[t+1][start+l]%p;
            b[l]=l%2 ? p-ifac[l] : ifac[l];
        }
        R[t+1]=mul(a,b);
    }
    Vec w;
    for(auto [t,l,k]:tests)
        w.push_back(R[t+1][l]*fac[l]%p);
    E.add(std::move(w),cap);
}

void large(const Mat &phi) {
    for(int eps:{1,-1}){
        auto tests=high(eps);
        Vec levels;
        for(auto a:tests)levels.push_back(a.depth);
        Echelon E(std::move(levels));
        for(int a=1;a<=g-6;a++){
            auto V=cusp(a);
            int parity=a%2 ? eps : -eps;
            for(int t=-1;t<=1;t++)for(int j=3;j<=p;j++){
                int r=third(1+t-j);
                int c=parity==1 ? (r==0 ? 2 : -1) : (r==0 ? 0 : r==1 ? 1 : -1);
                V[t+1][j]=mod(Wide(c)*V[t+1][j]);
            }
            upper(E,tests,V,a+6);
            if(a%2==0){
                int s=a/2-1;
                auto X=sixth(phi,s,false),Y=sixth(phi,s,true);
                for(int t=0;t<3;t++)for(int j=3;j<=p;j++)
                    X[t][j]=mod(int(X[t][j])+eps*int(Y[t][j]));
                upper(E,tests,X,a+6);
            }
        }
        assert(E.count==g-6+(g-6)/2);
        std::cout<<" "<<E.count<<" "<<E.slack;
    }
}

void ordinary(const Mat &phi){
    for(int mode=0;mode<3;mode++){
        Echelon E(Vec(p-2));
        auto append=[&](const Rows &v) {
            Vec w;
            for(int t=-1;t<=1;t++)for(int j=3;j<=p;j++)
                if(third(1+t-j)==mode)w.push_back(v[t+1][j]);
            E.add(std::move(w),0);
        };
        for(int s=0;s<h;s++){
            if(third(1-2*s)==mode)append(sixth(phi,s,false));
            if(third(2*s+1-p)==mode)append(sixth(phi,s,true));
        }
        for(int a=1;a<=g;a++)append(cusp(a));
        std::cout<<" "<<E.count;
    }
}

void dump(const Mat &phi){
    auto emit=[](const Rows &rows) {
        for(auto &v:rows) {
            for(auto j:v)std::cout<<j<<" ";
            std::cout<<"\n";
        }
    };
    for(int a=1;a<=g;a++)emit(cusp(a));
    for(int s=0;s<h;s++)for(bool flip:{false,true})emit(sixth(phi,s,flip));
}

int main(int argc,char **argv) {
    assert(argc==2 || (argc==3 && std::string(argv[2])=="--columns"));
    p=std::stoi(argv[1]);
    assert(29<=p && p<=10000 && p%6==5);
    for(int a=2;a*a<=p;a++)assert(p%a);
    g=p/2;h=g-3;
    inv.assign(p,0);fac.assign(p,1);ifac.assign(p,1);
    inv[1]=1;
    for(int i=1;i<p;i++) {
        if(i>=2)inv[i]=p-(p/i*inv[p%i])%p;
        fac[i]=fac[i-1]*i%p;
        ifac[i]=ifac[i-1]*inv[i]%p;
    }
    Mat phi=graph();
    if(argc==3){dump(phi);return 0;}
    std::cout<<p;
    ordinary(phi);
    std::cout<<std::flush;
    large(phi);
    std::cout<<std::endl;
}
