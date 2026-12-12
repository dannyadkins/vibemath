// Enumerate constrained interpolants at split primes using two partial sums.
// Input lines are written by split.py. Only exact modular arithmetic is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

constexpr int N=48;
int q, g, k, h, id, eta[N], baseval[N], invs[400], roots[8];
int c, n, place[N], values[N], cut, weight[N][N], bucket[400*400];
uint64_t total, found;
struct Node {int next, last; uint64_t code;};
vector<Node> pool;

int mod(int a) {int t=a%q;return t<0?t+q:t;}
int mul(int a,int b) {return a*b%q;}
int power(int a,int b) {int v=1;while(b-- >0)v=mul(v,a);return v;}
void record() {
    int v[N]={};
    for (int i=0;i<c;++i) v[place[i]]=values[i];
    for (int i=c;i<n;++i) {
        int sum=0;
        for(int j=0;j<c;++j)sum+=weight[i][j]*values[j];
        int a=sum%q;
        if(power(mul(a,invs[baseval[place[i]]]),h)!=1)return;
        v[place[i]]=a;
    }
    ++found;
    cout<<id;
    for(int i=0;i<g;++i)cout<<" "<<v[i];
    cout<<"\n";
}
void plain(int j, int first) {
    if(j==c) {
        if(power(mul(first%q,invs[baseval[place[c]]]),h)==1)record();
        return;
    }
    for(int a=0;a<h;++a) {
        values[j]=mul(baseval[place[j]],roots[a]);
        plain(j+1,first+values[j]*weight[c][j]);
    }
}
// Use the signs at c,c+1,c+2 as variables as well. For each of these
// three positions we need interpolated value minus assigned value = 0.
void half(int j,int stop,int x,int y,int z,uint64_t code,bool left) {
    if(j==stop) {
        if(left) {
            const int key=(x%q)*q+y%q;
            pool.push_back({bucket[key],z%q,code});
            bucket[key]=int(pool.size())-1;
        } else {
            const int key=mod(-x)*q+mod(-y);
            for(int t=bucket[key];t!=-1;t=pool[t].next) {
                if((pool[t].last+z)%q!=0)continue;
                uint64_t u=pool[t].code;
                for(int i=cut-1;i>=1;--i) {
                    if(i<c) values[i]=mul(baseval[place[i]],roots[u%h]);
                    u/=h;
                }
                record();
            }
        }
        return;
    }
    for(int a=0;a<h;++a) {
        int v=mul(baseval[place[j]],roots[a]);
        values[j]=v;
        half(j+1,stop,x+v*weight[c][j],y+v*weight[c+1][j],z+v*weight[c+2][j],
             code*h+a,left);
    }
}
void test(unsigned long long mask,int zeros) {
    ++total;
    n=0;
    for(int i=0;i<g;++i) if(!(mask>>i&1))place[n++]=i;
    c=3*(k-zeros)+1;
    assert(n>=c+3);
    // H is divisible by the product L of the distinct prescribed linear factors.
    // Interpolate H/L at the first c nonzero positions, then multiply back by L.
    int diff[N];
    for(int i=0;i<n;++i) {
        int a=eta[place[i]], d=1;
        for(int j=0;j<g;++j) if(mask>>j&1)d=mul(d,mod(a-eta[j]));
        for(int j=0;j<c;++j) if(j!=i)d=mul(d,mod(a-eta[place[j]]));
        diff[i]=d;
    }
    for(int i=c;i<n;++i) {
        for(int j=0;j<c;++j)
            weight[i][j]=mul(mul(diff[i],invs[diff[j]]),invs[mod(eta[place[i]]-eta[place[j]])]);
        if(i<c+3)for(int j=c;j<c+3;++j)weight[i][j]=i==j?q-1:0;
    }
    values[0]=baseval[place[0]];
    if((h==2&&c<=16)||(h==4&&c<=7)||(h==6&&c<=6)) {
        plain(1,values[0]*weight[c][0]);
    } else {
        cut=1+(c+2)/2;
        pool.clear();
        half(1,cut,values[0]*weight[c][0],values[0]*weight[c+1][0],values[0]*weight[c+2][0],0,true);
        half(cut,c+3,0,0,0,0,false);
        fill(bucket,bucket+q*q,-1);
    }
}
void enumerate(int start,int left,int zeros,uint64_t mask){
    if(!left) {test(mask,zeros);return;}
    for(int i=start;i<=g-left;++i)enumerate(i+1,left-1,zeros,mask|(1ULL<<i));
}
int main(){
    ios::sync_with_stdio(false);
    while(cin>>id>>q>>g>>k>>h) {
        assert(g<N && q<400 && h<=6 && h>=2);
        for(int i=0;i<g;++i)cin>>eta[i];
        for(int i=0;i<g;++i)cin>>baseval[i];
        int r=0;
        for(int a=1;a<q;++a) {
            invs[a]=power(a,q-2);
            if(power(a,h)==1)roots[r++]=a;
        }
        assert(r==h && roots[0]==1);
        fill(bucket,bucket+q*q,-1);
        for(int zeros=0;zeros<=k;++zeros)enumerate(0,zeros,zeros,0);
    }
    cerr<<total<<" supports, "<<found<<" polynomials\n";
}
