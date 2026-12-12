// Polynomial sieve at 283 for p=47. All coordinates reduced modulo q.
#include <cstdio>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
constexpr int q=283,S=24,D=18;
int inv[q],root[6],eta[S],baseval[S],id;
inline int mod(int a){int x=a%q;return x<0?x+q:x;}
inline int add(int x,int y){int s=x+y;return s<q?s:s-q;}
inline int mul(int x,int y){return x*y%q;}
inline int pow6(int x){int v=mul(mul(x,x),x);return mul(v,v);}
uint64_t hits,checked,accepted;
int polyReduction[D+1], lagrange[S][S], weights[S][S], value[S];
int positions[S], deg, avail;

// Polynomial arithmetic modulo a monic polynomial of degree d, d<=18.
struct Poly {int a[D]={};};
inline Poly product(const Poly& x,const Poly& y,int d){
    int tmp[2*D]={};
    for(int i=0;i<d;++i)for(int j=0;j<d;++j)tmp[i+j]+=x.a[i]*y.a[j];
    for(int i=2*d-2;i>=d;--i){
        int m=tmp[i]%q;
        for(int j=0;j<d;++j)tmp[i-d+j]+=m*polyReduction[j];
    }
    Poly r;
    for(int i=0;i<d;++i)r.a[i]=tmp[i]%q;
    return r;
}
Poly dickson(int n,int d){ // D_n(u+u^-1) = u^n + u^-n
    Poly x,y;
    x.a[0]=2;y.a[1]=1;
    for(int k=1;k<n;++k){
        int v=y.a[d-1];Poly z;
        for(int j=0;j<d;++j)z.a[j]=(q+(j?y.a[j-1]:0)+v*polyReduction[j]-x.a[j])%q;
        x=y;y=z;
    }
    return y;
}
// Require dependence of U^i V^(k-i), i=0..k. No inversions of V used.
bool dependent(int d){
    assert(d%3==0 && d>=3 && d<=D);
    int k=d/3;
    Poly v=dickson(47,d);
    v.a[0]=mod(v.a[0]-1);
    Poly u=product(product(v,v,d),v,d);
    v.a[0]=mod(v.a[0]-1);
    Poly up[7],vp[7],basis[7];
    up[0].a[0]=vp[0].a[0]=1;up[1]=u;vp[1]=v;
    for(int i=2;i<=k;++i){up[i]=product(up[i-1],u,d);vp[i]=product(vp[i-1],v,d);}
    int pivot[7];
    for(int i=0;i<=k;++i){
        Poly w=i==0?vp[k]:(i==k?up[k]:product(up[i],vp[k-i],d));
        for(int j=0;j<i;++j){
            int r=q-w.a[pivot[j]];
            for(int l=0;l<d;++l)w.a[l]=(w.a[l]+r*basis[j].a[l])%q;
        }
        int col=0;
        while(col<d&&!w.a[col])++col;
        if(col==d)return true;
        pivot[i]=col;
        int r=inv[w.a[col]];
        for(int l=0;l<d;++l)basis[i].a[l]=mul(w.a[l],r);
    }
    return false;
}

void candidate(){
    ++hits;
    // 'value' encodes H/L at all assigned positions.
    for(int j=deg+1;j<avail;++j){
        int s=0;
        for(int i=0;i<=deg;++i)s+=value[i]*weights[j][i];
        if(pow6(mul(s%q,inv[baseval[j]]))!=1)return;
        value[j]=s%q;
    }
    ++checked;
    int a[D+1]={};
    for(int i=0;i<=deg;++i)for(int j=0;j<=deg;++j)
        a[j]+=value[i]*lagrange[i][j];
    for(int j=0;j<=deg;++j)a[j]%=q;
    if(avail==S && a[deg]==0)return;
    if(deg && a[deg]){
        for(int j=0;j<deg;++j)polyReduction[j]=mul(q-a[j],inv[a[deg]]);
        if(!dependent(deg))return;
    }
    int actual=deg;while(actual>0&&!a[actual])--actual;
    if((actual-deg)%2)return;
    ++accepted;
    cout<<id<<' '<<deg;
    for(int j=0;j<avail;++j)cout<<' '<<positions[j]<<' '<<value[j];
    cout<<'\n'<<flush;
}

struct Small {int u[5];uint32_t code;};
struct Entry {uint32_t key,code;};
struct Team {
    vector<Small> first,second[q];
    vector<Entry> bins[q];
    int len,off,mult;
    void build(int start,int length,int sign,int h){
        off=start;len=length;
        int left=len/2;mult=1;
        for(int i=0;i<len-left;++i)mult*=6;
        first.clear();
        for(auto& v:second)v.clear();
        for(int side=0;side<=1;++side){
            int low=side?left:0,high=side?len:left,limit=1;
            for(int j=low;j<high;++j)limit*=6;
            for(int code=0;code<limit;++code){
                Small s={};s.code=code;int c=code;
                for(int j=high-1;j>=low;--j){
                    int i=start+j;
                    int val=mul(baseval[i],root[c%6]);c/=6;
                    for(int b=0;b<h;++b)s.u[b]+=weights[deg+1+b][i]*val;
                }
                for(int b=0;b<h;++b)s.u[b]=mod(sign*s.u[b]);
                if(side)second[s.u[0]].push_back(s);else first.push_back(s);
            }
        }
    }
    void combine(int r){
        for(auto& v:bins)v.clear();
        for(const auto& a:first) {
            int need=r-a.u[0];if(need<0)need+=q;
            for(const auto& b:second[need]){
                int key=(add(a.u[2],b.u[2])*q+add(a.u[3],b.u[3]))*q+add(a.u[4],b.u[4]);
                bins[add(a.u[1],b.u[1])].push_back({(uint32_t)key,a.code*mult+b.code});
            }
        }
    }
    void decode(uint32_t code){
        for(int i=off+len-1;i>=off;--i){
            value[i]=mul(baseval[i],root[code%6]);code/=6;
        }
        assert(code==0);
    }
};
Team A,B;
constexpr int bucketCount=65536;
int head[bucketCount];vector<int> chain;
void join(int h){
    int n=deg+1+h;
    assert(n<=avail && h>=2 && h<=5);
    // Last h columns of the check matrix are minus the identity.
    for(int j=deg+1;j<n;++j)for(int i=deg+1;i<n;++i)
        weights[j][i]=i==j?q-1:0;
    A.build(0,n/2,1,h); B.build(n/2,n-n/2,-1,h);
    for(int r=0;r<q;++r){
        bool skip=false;
        for(int t:root)if(mul(t,r)<r)skip=true;
        if(skip)continue;
        A.combine(r);B.combine(r);
        for(int j=0;j<q;++j){
            auto &a=A.bins[j],&b=B.bins[j];if(a.empty()||b.empty())continue;
            chain.resize(a.size());
            for(int i=0;i<int(a.size());++i){
                int x=a[i].key%bucketCount;chain[i]=head[x];head[x]=i;
            }
            for(auto& e:b){
                for(int i=head[e.key%bucketCount];i!=-1;i=chain[i])if(a[i].key==e.key){
                    A.decode(a[i].code);B.decode(e.code);
                    candidate();
                }
            }
            for(auto& e:a)head[e.key%bucketCount]=-1;
        }
    }
}
int input[S];
void plain(int j,int first){
    if(j==deg+1){
        if(pow6(mul(first%q,inv[baseval[j]]))==1)candidate();
        return;
    }
    for(int t:root){
        value[j]=mul(t,baseval[j]);
        plain(j+1,first+value[j]*weights[deg+1][j]);
    }
}
uint64_t masks;

void test(uint32_t mask,int t) {
    deg=3*(6-t);avail=0;
    for(int i=0;i<S;++i)if(!(mask>>i&1)){
        int f=1;
        for(int j=0;j<S;++j)if(mask>>j&1)f=mul(f,mod(eta[i]-eta[j]));
        positions[avail]=i;
        baseval[avail++]=mul(input[i],inv[f]);
    }
    for(int j=0;j<=deg;++j){
        int p[D+1]={1},den=1,n=0;
        for(int i=0;i<=deg;++i)if(i!=j){
            int x=eta[positions[i]];
            den=mul(den,mod(eta[positions[j]]-x));
            ++n;
            for(int k=n;k>=0;--k)p[k]=mod((k?p[k-1]:0)-x*p[k]);
        }
        for(int i=0;i<=deg;++i)lagrange[j][i]=mul(p[i],inv[den]);
        for(int i=deg+1;i<avail;++i){
            int x=eta[positions[i]],s=0;
            for(int k=deg;k>=0;--k)s=(s*x+lagrange[j][k])%q;
            weights[i][j]=s;
        }
    }
    ++masks;
    if(t<=3) join(5-t);
    else{
        value[0]=baseval[0];
        plain(1,value[0]*weights[deg+1][0]);
    }
}
void enumerate(int low,int t,int left,uint32_t mask){
    if(!left){test(mask,t);return;}
    for(int i=low;i<=S-left;++i)enumerate(i+1,t,left-1,mask|(1u<<i));
}
int main(int argc,char** argv){
    fill(head,head+bucketCount,-1);
    int r=0;
    for(int x=1;x<q;++x){
        for(int y=1;y<q;++y)if(mul(x,y)==1)inv[x]=y;
        if(pow6(x)==1)root[r++]=x;
    }
    assert(r==6);
    while(cin>>id){
        for(auto& x:eta)cin>>x;for(auto& x:input)cin>>x;
        int begin=argc>=2?atoi(argv[1]):0,end=argc>=3?atoi(argv[2]):6;
        for(int t=begin;t<=end;++t){
            masks=hits=checked=accepted=0;
            enumerate(0,t,t,0);
            cerr<<id<<" "<<t<<" "<<masks<<" "<<hits<<" "<<checked<<" "<<accepted<<"\n";
        }
    }
}
