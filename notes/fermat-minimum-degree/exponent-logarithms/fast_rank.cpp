// Independent computation of the first three rows via Lagrange
// interpolation. Rank is measured by restricting a dual vector space.
// Range limited for explicit, checked bounds on delayed reductions.
#include <algorithm>
#include <cstdlib>
#include <string>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

int p,g,d;
using U=uint32_t;
using Wide=uint64_t;
using Vec=vector<U>;
int mod(int x) { int a=x%p; return a<0?a+p:a; }
int power(int x,int n,int q) {
    int64_t y=x,t=1;
    while(n){
        if(n&1)t=t*y%q;
        y=y*y%q;
        n>>=1;
    }
    return int(t);
}
int inv(int x){
    int v=power(mod(x),p-2,p);
    assert(mod(x*v)==1);
    return v;
}
vector<int> wild;

struct Dual {
    // Live rows span the annihilator of all the vectors seen so far.
    vector<Vec> q;
    Vec eval;
    int m;
    explicit Dual(int n): q(n,Vec(n)), eval(n),m(n) {
        for(int i=0;i<n;i++)q[i][i]=1;
        // Every pivot adds at most (p-1)^2 to an entry. At most m
        // pivots, then dot products of length m against reduced entries.
        assert(1+Wide(m)*p*p < (Wide(1)<<32));
        assert(Wide(m)*p < (Wide(1)<<32));
    }
    int rank() const {return m-int(q.size());}
    bool feed(const Vec& v) {
        assert(int(v.size())==m);
        int pivot=-1;
        for(int i=0;i<int(q.size());i++){
            Wide z=0;
            const U* a=q[i].data();
            for(int j=0;j<m;j++) z+=Wide(a[j])*v[j];
            eval[i]=U(z%p);
            if(eval[i])pivot=i;
        }
        if(pivot<0)return false;
        auto& b=q[pivot];
        const U f=inv(int(eval[pivot]));
        for(U& u:b) u=U(Wide(u)*f%p);
        for(int i=0;i<int(q.size());i++)if(i!=pivot && eval[i]){
            U* a=q[i].data();
            U w=p-eval[i];
            for(int j=0;j<m;j++)a[j]+=b[j]*w;
        }
        swap(q.back(),q[pivot]);
        q.pop_back();
        return true;
    }
};

vector<Vec> X,Y,Z,W;
int num;
void add(Vec& v,int j,int t){
    v[j]=U((v[j]+mod(t))%p);
}
void build(bool all){
    int pp=p*p;
    for(int r=1;r<=p-2;r++){
        int a=power(r,r*(p-1),pp);
        int b=power(r+1,(r+1)*(p-1),pp);
        if(all || a!=b)wild.push_back(r);
    }
    num=3*int(wild.size());
    X.assign(d+1,Vec(num));
    Y.assign(d/2+1,Vec(num));
    Z.assign(d/3+1,Vec(num));
    W.assign(2*(d/2),Vec(num));
    Vec iv(p);
    for(int i=1;i<p;i++)iv[i]=inv(i);
    int pos=0;
    for(int r:wild){
        vector<int> ix;
        for(int i=1;i<p;i++)if(i+r*i%p<p)ix.push_back(i);
        assert(int(ix.size())==g);
        for(int i:ix){
            int b=r*i%p,c=p-i-b;
            int scale=power(r+1,i+b,p)*power(iv[r],b,p)%p;
            // Coefficients in degrees 0,1,2 of i times the Lagrange
            // polynomial. The values interpolated are the input times i.
            int t0=i*scale%p,t1=0,t2=0;
            for(int j:ix)if(i!=j){
                int f=iv[mod(i-j)];
                t2=mod(t1-j*t2)*f%p;
                t1=mod(t0-j*t1)*f%p;
                t0=mod(-j*t0)*f%p;
            }
            int t[3]={t0,t1,t2};
            for(int k=0;k<3;k++){
                if(i<=d)add(X[i],pos+k,t[k]);
                if(b<=d/2)add(Y[b],pos+k,(c+i)%2?-t[k]:t[k]);
                if(c<=d/3)add(Z[c],pos+k,(c+b)%2?-t[k]:t[k]);
            }
            // w^2=w-1. Multiply by w successively for the initial value.
            int x=1,y=0;
            for(int j=0;j<(i-b+p)%6;j++){
                int z=-y;
                y=x+y;
                x=z;
            }
            int e=i-1+(p%6==1?b:0), f=p%6==1?-b:b;
            for(int j=0;j<d/2;j++){
                for(int k=0;k<3;k++){
                    add(W[2*j],pos+k,x*t[k]);
                    add(W[2*j+1],pos+k,y*t[k]);
                }
                int xx=mod(x*(e-j)-y*f)*int(iv[j+1])%p;
                y=mod(y*(e-j)+(x+y)*f)*int(iv[j+1])%p;
                x=xx;
            }
        }
        pos+=3;
    }
}
void ordinary(){
    Dual basis(num);
    for(auto *a:{&X,&Y,&Z})for(int i=1;i<int(a->size());i++)basis.feed((*a)[i]);
    for(auto& v:W)basis.feed(v);
    cout<<p<<" ordinary "<<num<<" "<<basis.rank()<<endl;
    assert(basis.rank()==d+3*(d/2)+d/3);
}

bool interval(int lo,int hi){
    Dual basis(num);
    int rem=d-lo;
    for(int i=1;i<lo;i++)basis.feed(X[i]);
    for(int i=1;i<=rem;i++)basis.feed(Y[i]);
    for(int i=1;i<=rem/2;i++)basis.feed(Z[i]);
    for(int i=0;i<2*(rem/2);i++)basis.feed(W[i]);
    Vec v(num);
    // Each possible correction at i has scalar (r*i)^j on a block.
    for(int i=1;i<=hi-(p-hi);i++){
        v=X[i];
        for(int j=1;i<=hi-j*(p-hi);j++){
            for(int k=0;k<num;k+=3){
                U f=U(wild[k/3]*i%p);
                for(int l=k;l<k+3;l++)v[l]=v[l]*f%p;
            }
            basis.feed(v);
        }
    }
    int before=basis.rank();
    for(int i=lo;i<=hi;i++)if(!basis.feed(X[i]))return false;
    assert(basis.rank()==before+hi-lo+1);
    cout<<p<<" interval "<<lo<<" "<<hi<<" "<<basis.rank()<<" "<<before<<endl;
    return true;
}
void cover(int lo,int hi){
    if(lo>hi)return;
    if((hi<d || hi-lo<8) && interval(lo,hi))return;
    if(lo==hi) {
        cerr<<"no rank drop at "<<p<<" "<<lo<<endl;
        exit(1);
    }
    int mid=(lo+hi)/2;
    cover(lo,mid);cover(mid+1,hi);
}
int main(int argc,char**argv){
    assert(argc==2 || argc==3);
    p=stoi(argv[1]);
    assert(11<=p && p<=1000);
    for(int j=2;j*j<=p;j++)assert(p%j);
    g=(p-1)/2;
    d=p-(p%6==5?6:8);
    bool all=argc==3 && string(argv[2])=="--all";
    build(all);
    if(argc==3 && !all){
        assert(string(argv[2])=="--matrix");
        for(int i=0;i<num;i++){
            for(auto *a:{&X,&Y,&Z})for(int k=1;k<int(a->size());k++)cout<<(*a)[k][i]<<" ";
            for(auto& v:W)cout<<v[i]<<" ";
            cout<<"\n";
        }
        return 0;
    }
    ordinary();
    cover(g+1,d);
}
