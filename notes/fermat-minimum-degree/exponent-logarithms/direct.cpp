// Direct standard disk ranks. Compile with assertions enabled.
// On macOS use -framework Accelerate. On other platforms link CBLAS.
#if defined(INTEGER_PRODUCTS)
// No BLAS dependency for the integer replay.
#elif defined(__APPLE__)
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#else
#include <cblas.h>
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
bool dump=false;

using I=std::int64_t;
using V=std::vector<int>;
using Tiny=std::uint16_t;
int p,g,h;
V fac,ifac,inv;
int mod(I a){int x=a%p;return x<0?x+p:x;}
int bin(int n,int a){
    return a>n?0:mod(I(fac[n])*ifac[a]*ifac[n-a]);
}

struct Mat{
    int r,c;
    std::vector<double> x;
    Mat(int a,int b):r(a),c(b),x(size_t(a)*b){}
    double* operator[](int i){return x.data()+size_t(i)*c;}
    const double* operator[](int i) const{return x.data()+size_t(i)*c;}
};

// Compute C := A B, or C := C - A B. Every integer before and after
// accumulation is exactly representable, including partial sums.
void product(int r,int n,int k,const double *A,const double *B,double *C,bool sub){
    assert(r>0 && n>0 && k>0 && k<=10000);
#ifdef INTEGER_PRODUCTS
    std::vector<I> tmp(n),y(size_t(k)*n);
    for(size_t i=0;i<y.size();i++)y[i]=I(B[i]);
    for(int i=0;i<r;i++){
        std::fill(tmp.begin(),tmp.end(),0);
        for(int h=0;h<k;h++){
            I v=I(A[i*k+h]);
            const I* w=&y[h*n];
            for(int j=0;j<n;j++)tmp[j]+=v*w[j];
        }
        for(int j=0;j<n;j++)C[i*n+j]=sub ? I(C[i*n+j])-tmp[j] : tmp[j];
    }
#else
    cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,r,n,k,
                sub?-1.:1.,A,k,B,n,sub?1.:0.,C,n);
#endif
    for(size_t i=0;i<size_t(r)*n;i++){
        I v=I(C[i]);
        assert(std::abs(v)<=I(k)*p*p+p && C[i]==double(v));
        C[i]=mod(v);
    }
}

// Rows are unknowns, columns are tests. Each new unknown must be
// independent with just the tests allowed at its own cost.
struct Rank{
    Mat R;
    V piv,cap;
    int slack;
    Rank(int n,int m):R(n,m),piv(n,-1),cap(n,m),slack(m){}
    void clear(int i,int r,int j,int k){
        Mat A(r,k);
        for(int l=0;l<r;l++)for(int b=0;b<k;b++)
            A[l][b]=R[i+l][piv[j+b]];
        product(r,R.c,k,A[0],R[j],R[i],true);
    }
    void solve(int i,int n){
        if(n>32){
            int k=n/2;
            solve(i,k);
            clear(i+k,n-k,i,k);
            solve(i+k,n-k);
            clear(i,k,i+k,n-k);
            return;
        }
        for(int j=i;j<i+n;j++){
            double *row=R[j];
            for(int l=i;l<j;l++){
                int m=mod(I(row[piv[l]]));
                const double *w=R[l];
                if(m)for(int t=0;t<R.c;t++)row[t]-=m*w[t];
            }
            int b=0;
            while(b<cap[j] && !mod(I(row[b])))++b;
            if(b==cap[j]){
                std::cerr<<"pivot failed "<<p<<" "<<R.r<<"x"<<R.c
                         <<" "<<j<<" "<<b<<std::endl;
                std::abort();
            }
            piv[j]=b;
            slack=std::min(slack,cap[j]-1-b);
            int m=inv[mod(I(row[b]))];
            for(int t=0;t<R.c;t++)row[t]=mod(I(row[t])*m);
        }
        for(int j=i+n-1;j>=i;j--){
            double *row=R[j];
            for(int l=j+1;l<i+n;l++){
                int m=row[piv[l]];
                const double *w=R[l];
                if(m)for(int t=0;t<R.c;t++)row[t]-=m*w[t];
            }
            for(int t=0;t<R.c;t++)row[t]=mod(I(row[t]));
        }
    }
    void run(){
        if(dump){
            std::cerr<<R.r<<" "<<R.c<<"\n";
            for(int i=0;i<R.r;i++){
                for(int j=0;j<R.c;j++)std::cerr<<int(R[i][j])<<" ";
                std::cerr<<"\n";
            }
        }
        solve(0,R.r);
        for(int i=0;i<R.r;i++)for(int j=0;j<R.r;j++)
            assert(R[i][piv[j]]==(i==j));
        std::cout<<" "<<R.r<<" "<<slack<<std::flush;
    }
};

// At one representative u of each reflection pair tabulate
// ((u-w')^s B_{s+t}(w;u)), using w=(1+delta)/2, delta^2=-3.
// Store twice each component in the basis (1,delta).
struct Disk{
    int n;
    std::vector<Tiny> x;
    Disk():n(g),x(size_t(2)*g*3*h){}
    Tiny& at(int d,int t,int i,int s){
        return x[((d*3+t+1)*g+i)*h+s];
    }
    void fill(){
        int P=p-1;
        Mat B(P,h+1);
        for(int q=1;q<=P;q++){
            int b=1;
            for(int j=0;j<=h;j++){
                B[q-1][j]=b;
                b=b*q%p;
            }
        }
        constexpr int R[2][6]={{2,1,-1,-2,-1,1},{0,1,1,0,-1,-1}};
        for(int lo=0;lo<n;lo+=384){
            int m=std::min(n-lo,384);
            Mat W(2*m,P),C(2*m,h+1);
            for(int l=0;l<m;l++){
                int u=2+lo+l;
                for(int q=1;q<=P;q++){
                    int a=q*u%p;
                    if(a>=q)continue;
                    int v=bin(q,a),r=(2*a-q+6*p)%6;
                    for(int j=0;j<2;j++) W[j*m+l][q-1]=mod(R[j][r]*v);
                }
            }
            product(2*m,h+1,P,W[0],B[0],C[0],false);
            for(int l=0;l<m;l++){
                int u=2+lo+l,x=1,y=0;
                for(int s=0;s<h;s++){
                    for(int t=-1;t<=1;t++){
                        int e=s+t;
                        if(e<0)continue;
                        int a=C[l][e],b=C[m+l][e];
                        at(0,t,lo+l,s)=mod(x*a-3*y*b);
                        at(1,t,lo+l,s)=mod(x*b+y*a);
                    }
                    int a=mod(I((2*u-1)*x-3*y)*inv[2]);
                    int b=mod(I((2*u-1)*y+x)*inv[2]);
                    x=a;y=b;
                }
            }
        }
    }
    int value(int eps,int t,int i,int s){
        return at((eps<0)^(s&1),t,i,s);
    }
};

// Represent each cusp sum by base value times q^t.
struct Cusp{
    int a,b,x,y,z;
    Cusp(int u,int j,bool needZ=true){
        a=j*inv[u]%p;
        b=j*inv[p+1-u]%p;
        x=bin(a,j);y=bin(b,j);
        z=needZ ? mod(-bin(mod(I(j)*(1-u)-1),j-1)):0;
    }
    int operator()(int j,int eps,int zscale,int t) const {
        int U=t<0?inv[a]:t==0?1:a;
        int V=t<0?inv[b]:t==0?1:b;
        int W=t<0?-inv[j]:t==0?1:-j;
        return mod(x*U+eps*y*V+zscale*z*W);
    }
};

V representative(int mode){
    // One reflection representative per orbit, or two for the
    // part on which the three-cycle has vanishing sum.
    V out,used(p);
    for(int u=2;u<=g+1;u++)if(!used[u]){
        int v=u;
        V orb;
        for(int j=0;j<3;j++){
            int a=std::min(v,p+1-v);
            if(!used[a]){orb.push_back(a);used[a]=1;}
            v=mod(1-inv[v]);
        }
        assert(v==u && orb.size()>=2);
        out.push_back(orb[0]-2);
        if(mode==0)out.push_back(orb[1]-2);
    }
    return out;
}

void ordinary(Disk &D,int mode){
    int eps=mode<0?-1:1;
    V J,S,Ix=representative(mode);
    for(int a=1;a<=g;a++)if(!mode || (a%2?1:-1)==eps)J.push_back(a);
    for(int s=0;s<h;s++)if((s%3==2)==bool(mode))S.push_back(s);
    Rank E(J.size()+S.size(),3*Ix.size());
    int l=0;
    for(int j:J){
        int z=mode?1:(j%2?-2:0);
        int b=0;
        for(int i:Ix){
            Cusp C(i+2,j);
            for(int t=-1;t<=1;t++)E.R[l][b++]=C(j,eps,z,t);
        }
        l++;
    }
    for(int s:S){
        int b=0;
        for(int i:Ix)for(int t=-1;t<=1;t++)E.R[l][b++]=D.value(eps,t,i,s);
        l++;
    }
    assert(l==E.R.r);
    E.run();
}

void large(Disk &D,int eps){
#ifdef PENCIL
    int L=g-1,par=eps==1?0:1;
    // With at least three points at each sixth root, use i < a-1.
    auto cols=[&](int a){return (a-par)/2;};
#elif !defined(FULL_RANGE)
    int L=g-6,par=eps==1?0:1;
    // For size a use powers i=0,...,a+3 of the indicated parity.
    auto cols=[&](int a){return (a+5-par)/2;};
#else /* FULL_RANGE */
    int L=g-2,par=eps==1?0:1;
    // For size a use powers i=0,...,a-1 of the indicated parity.
    auto cols=[&](int a){return (a+1-par)/2;};
#endif /* FULL_RANGE */
    int m=cols(L);
#ifdef PENCIL
    Rank E(std::max(0,L-6)+L/2,3*m);
#elif !defined(FULL_RANGE)
    Rank E(L+L/2,3*m);
#else /* FULL_RANGE */
    Rank E(std::max(0,L-4)+L/2,3*m);
#endif /* FULL_RANGE */
    Mat U(g,m);
    for(int i=0;i<g;i++){
        int u=i+2,x=2*u-1;
        int a=mod(u*(1-u));
        if(par)a=a*x%p;
        if(i==g-1)a=a*inv[2]%p;
        for(int j=0;j<m;j++){
            U[i][j]=a;
            a=mod(I(a)*x*x);
        }
    }
    V order;
#ifdef PENCIL
    for(int a=2;a<=L;a++){
        if(a>=7){order.push_back(a-6); E.cap[order.size()-1]=3*cols(a);}
#elif !defined(FULL_RANGE)
    for(int a=1;a<=L;a++){
        order.push_back(a);
        E.cap[order.size()-1]=3*cols(a);
#else /* FULL_RANGE */
    for(int a=2;a<=L;a++){
        if(a>=5){order.push_back(a-4); E.cap[order.size()-1]=3*cols(a);}
#endif /* FULL_RANGE */
        if(a%2==0){
            order.push_back(-a/2+1);
#ifdef PENCIL
            E.cap[order.size()-1]=3*cols(std::max(a,4));
#else
            E.cap[order.size()-1]=3*cols(a);
#endif
        }
    }
    for(int lo=0;lo<E.R.r;lo+=192){
        int r=std::min(E.R.r-lo,192);
        Mat Vals(r*3,g),Out(r*3,m);
        for(int j=0;j<r;j++){
            int a=order[lo+j];
            for(int i=0;i<g;i++){
                if(a>0){
                    Cusp C(i+2,a,false);
                    for(int t=-1;t<=1;t++)
                        Vals[3*j+t+1][i]=C(a,eps,0,t);
                }else{
                    for(int t=-1;t<=1;t++)
                        Vals[3*j+t+1][i]=D.value(eps,t,i,-a);
                }
            }
        }
        product(3*r,m,g,Vals[0],U[0],Out[0],false);
        for(int j=0;j<r;j++)for(int k=0;k<m;k++)for(int i=0;i<3;i++)
            E.R[lo+j][3*k+i]=Out[3*j+i][k];
    }
    E.run();
}

int main(int argc,char **argv){
    assert(argc==2 || (argc==3 && std::string(argv[2])=="--dump"));
    dump=argc==3;
    p=std::stoi(argv[1]);
#if !defined(FULL_RANGE) && !defined(PENCIL)
    assert(29<=p && p<=10000 && p%6==5);
#else /* FULL_RANGE */
    assert(11<=p && p<=10000 && p%6==5);
#endif /* FULL_RANGE */
    for(int a=2;a*a<=p;a++)assert(p%a);
#ifdef PENCIL
    g=p/2;h=g;
#elif !defined(FULL_RANGE)
    g=p/2;h=g-3;
#else /* FULL_RANGE */
    g=p/2;h=g-1;
#endif /* FULL_RANGE */
    inv.assign(p,0);fac.assign(p,1);ifac.assign(p,1);
    inv[1]=1;
    for(int i=1;i<p;i++){
        if(i>=2)inv[i]=p-p/i*inv[p%i]%p;
        fac[i]=fac[i-1]*i%p;
        ifac[i]=ifac[i-1]*inv[i]%p;
    }
    std::cout<<p<<std::flush;
    Disk D;
    D.fill();
    for(int mode:{1,-1,0})ordinary(D,mode);
    for(int eps:{1,-1})large(D,eps);
    std::cout<<std::endl;
}
