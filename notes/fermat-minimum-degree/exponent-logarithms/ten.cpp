// Exponent 71, degree ten over F_5. Search the three Frobenius types
// of unordered projective triples with no zero coordinate.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;

constexpr int L=3125, Q=L*L, p=71;
using digit=int;
int logs[L], exps[2*L], negs[L], add5[125][125];
int add(int x,int y) {
    return add5[x%125][y%125]+125*add5[x/125][y/125];
}
int mul(int x,int y) {
    return (x && y) ? exps[logs[x]+logs[y]] : 0;
}
void init() {
    for(int i=0;i<125;i++)
        for(int j=0;j<125;j++)
            add5[i][j]=(i%5+j%5)%5+5*((i/5+j/5)%5)+25*((i/25+j/25)%5);
    // a^5=a+2. Check that a generates the entire multiplicative group.
    int v=1;
    for(int i=0;i<L-1;i++) {
        assert(v && (i==0 || v!=1));
        logs[v]=i;
        exps[i]=exps[i+L-1]=v;
        int h=v/625;
        v=add((5*v)%L,5*h+(2*h)%5);
    }
    assert(v==1);
    for(int i=0;i<L;i++) {
        negs[i]=mul(i,4);
        assert(add(i,negs[i])==0);
    }
}

// F_Q = F_3125[t]/(t^2-2)
struct F {
    int a,b;
    F(int x=0,int y=0):a(x),b(y){}
    int code() const {return a+L*b;}
    F operator-() const {return {negs[a],negs[b]};}
    F operator+(F v) const {return {add(a,v.a),add(b,v.b)};}
    F operator-(F v) const {return *this+(-v);}
    F operator*(F v) const {
        int u=mul(b,v.b);
        return {add(mul(a,v.a),add(u,u)),add(mul(a,v.b),mul(b,v.a))};
    }
    F scale(int v) const {return {mul(a,v),mul(b,v)};}
    F pow(uint64_t n) const {
        F x=*this, r=1;
        while(n) {
            if(n&1) r=r*x;
            x=x*x;
            n>>=1;
        }
        return r;
    }
    int norm() const {int x=mul(b,b);return add(mul(a,a),negs[add(x,x)]);}
    F inv() const {
        int v=norm();assert(v);
        return F(a,negs[b]).scale(exps[L-1-logs[v]]);
    }
    F frob() const {
        return {a?exps[5*logs[a]%(L-1)]:0,b?negs[exps[5*logs[b]%(L-1)]]:0};
    }
};
F sq(F x){return x*x;}
F cube(F x){return x*x*x;}
F generator(){
    for(int i=1;i<L;i++){
        F x(i,1);
        bool ok=x.pow(Q-1).code()==1;
        for(int h:{2,3,11,71,521}) ok&=x.pow((Q-1)/h).code()!=1;
        if(ok) return x;
    }
    assert(false); return 0;
}

using Sig=array<digit,7>;
set<Sig> bad, controls;
int eta[7][5], weight[5], zeta;
void indices(){
    zeta=exps[44];
    int i=0;
    for(int j:{1,2,3,6,7,9,18}){
        int k=j;
        for(int n=0;n<5;n++){
            eta[i][n]=add(exps[44*k],exps[44*(p-k)]);
            k=k*5%p;
        }
        assert(k==j);++i;
    }
    weight[0]=1;
    for(int j=1;j<5;j++)weight[j]=(57*weight[j-1])%p; // 5^-1
}
long long examined=0;
void test(F s,F b,F c) {
    ++examined;
    F v=cube(s)*c+cube(b), w=s*b*c, u=sq(c);
    assert(c.code());
    F h[4]={-v.scale(2)+sq(s*b)-w-u,v+u.scale(3),w-u.scale(3),u};
    Sig sig;
    for(int j=0;j<7;j++){
        int acc=0;
        for(int k=0;k<5;k++){
            int e=eta[j][k];
            F y=h[3];
            for(int a=2;a>=0;a--) y=y.scale(e)+h[a];
            int val=y.norm();
            assert(val);
            acc+=weight[k]*logs[val];
        }
        sig[j]=acc%p;
    }
    assert(!bad.count(sig));
    controls.erase(sig);
}

bool least(F x,bool reflect){
    F y=x;
    for(int k=0;k<10;k++){
        if(y.code()<x.code() || (reflect && (F(1)-y).code()<x.code()))return false;
        y=y.frob();
    }
    return true;
}
void pair_test(F tr,F n){
    test(tr-1,n-tr,-n);
}
constexpr int N=(Q-1)/p;
void pairs(F d){
    // Index the pth powers and choose one root of each.
    map<int,F> root;
    F a=1, m=1, step=d.pow(p);
    for(int i=0;i<N;i++){
        root.emplace(m.code(),a);
        m=m*step;
        a=a*d;
    }
    assert(root.size()==N);
    long long split=0, nonsplit=0;
    for(auto [code,r]:root){
        F v(code%L,code/L);
        auto it=root.find((F(1)-v).code());
        if(it!=root.end()){
            split+=p*p;
            if(least(v,true)){
                F x=r;
                for(int i=0;i<p;i++,x=x.scale(zeta)){
                    F y=it->second;
                    for(int j=0;j<p;j++,y=y.scale(zeta))pair_test(x+y,x*y);
                }
            }
        }
        // The two conjugate pth powers have trace 1 and norm v.
        F delta=v+1; // 1-4v
        if(delta.code()==0 || logs[delta.norm()]%2==0)continue;
        nonsplit+=2*p;
        if(!least(v,false))continue;
        // For V^2=V-v take V^b r^-35, 71b-35(Q+1)=1.
        constexpr int b=4814041;
        static_assert(71*b-35*(Q+1)==1);
        F x=0,y=1;
        for(int bit=22;bit>=0;--bit){
            F j=sq(y), t=sq(x)-v*j;
            y=(x*y).scale(2)+j; x=t;
            if((b>>bit)&1){F h=-v*y;y=x+y;x=h;}
        }
        F tr=(x.scale(2)+y)*r.inv().pow(35);
        F norm=r;
        for(int k=0;k<p;k++){
            pair_test(tr,norm);
            tr=tr.scale(zeta);
            norm=norm.scale(mul(zeta,zeta));
        }
    }
    cout<<"split ordered "<<split<<", nonsplit ordered "<<nonsplit
        <<", representatives "<<examined<<endl;
}

// x=A+B*theta+C*theta^2, with theta^3=d.  The conjugates over F_Q
// are obtained by replacing theta by omega*theta and omega^2*theta.
F d;
struct Cubic{
    F a,b,c;
    Cubic operator*(const Cubic& y) const {
        return {a*y.a+d*(b*y.c+c*y.b),a*y.b+b*y.a+d*c*y.c,
                a*y.c+b*y.b+c*y.a};
    }
    Cubic pow(uint64_t m) const {
        Cubic r{1,0,0},x=*this;
        while(m){
            if(m&1) r=r*x;
            x=x*x;
            m>>=1;
        }
        return r;
    }
};
void triples(){
    constexpr uint64_t m=63130559804138ULL;
    static_assert(71*m%(uint64_t(Q)*Q+Q+1)==1);
    F omega=d.pow((Q-1)/3);
    assert(cube(omega).code()==1 && omega.code()!=1);
    // The trace-zero projective line has coordinates theta+t*theta^2.
    // t=0,infinity give only the standard pair. For t nonzero enumerate
    // one representative under t -> omega*t and t -> 1/(d^2*t^5).
    vector<bool> used(Q);
    long long visited=0;
    for(int i=1;i<Q;i++) {
        if(used[i])continue;
        F t(i%L,i/L),y=t;
        for(int k=0;k<10;k++){
            F u=y;
            for(int j=0;j<3;j++){
                visited+=!used[u.code()];
                used[u.code()]=true;
                u=u*omega;
            }
            y=(sq(d)*y.frob()).inv();
        }
        auto x=Cubic{0,1,t}.pow(m);
        auto [a,b,c]=x;
        F s=a.scale(3),B=(sq(a)-d*b*c).scale(3);
        F C=cube(a)+d*cube(b)+sq(d)*cube(c)-(d*a*b*c).scale(3);
        test(s,B,C);
    }
    assert(visited==Q-1);
    cout<<"cubic parameters "<<visited<<", total evaluations "<<examined<<endl;
}
int main(){
    init(); indices(); d=generator();
    int n,m;
    cin>>n>>m;
    for(int i=0;i<n+m;i++){
        Sig v;
        for(auto& a:v)cin>>a;
        (i<n?bad:controls).insert(v);
    }
    assert(cin && (int)bad.size()==n && (int)controls.size()==m && n==271 && m>0);
    pairs(d); triples();
    cout<<"missed controls "<<controls.size()<<" of "<<m<<endl;
    assert(controls.empty());
}
