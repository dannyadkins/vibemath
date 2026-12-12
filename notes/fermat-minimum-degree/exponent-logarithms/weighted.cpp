// Weighted unit symbols. Input p, Bernoulli factorial coefficients D_i,
// followed by the desired equation indices n, terminated by zero.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Wide = std::int64_t;
using Word = std::uint32_t;
using Row = std::vector<Word>;
int p, g;
Row inv, fac, ifac, two, scale, Q;

int red(Wide x) {
    int r=x%p;
    return r<0 ? r+p : r;
}
int choose(int n,int k) {
    if(k>n)return 0;
    return Wide(fac[n])*ifac[k]*ifac[n-k]%p;
}
int fermat(Wide a) {
    Wide m=p*p,r=1;
    for(int n=p-1;n;n/=2){
        if(n&1)r=r*a%m;
        a=a*a%m;
    }
    assert(r%p==1);
    return (r-1)/p;
}
// The two coordinate pairs as functions of the even exponent 2i.
// L, R are the low log coefficients. U, V are the corrected high ones.
struct Symbol {
    Row L,R,U,V;
    explicit Symbol(int a,bool alt): L(g),R(g),U(g),V(g) {
        const int h=inv[2];
        int A=1,B=1,C=1;
        for(int i=0;i<g;i++) {
            const int l=two[2*i],r=l*l%p;
            for(int high=0; high<=1; high++){
                int x,y;
                if(!alt) {
                    x=high ? red(Wide(A)*Q[a]) : A-1;
                    y=red(h*(high ? Wide(B)*Q[a+1]+Wide(C)*Q[a-1] : B+C-2));
                } else {
                    auto coord=[&](int b,int power,bool half) {
                        int lo=half ? 1 : l;
                        int hi=half ? l : r;
                        Wide k=high ? Wide(hi)*Q[(half?2:4)*b]-Wide(lo)*Q[(half?1:2)*b] : hi-lo;
                        return red(Wide(power)*h*k);
                    };
                    int e=coord(1,1,false);
                    x=coord(a,A,false)-e;
                    y=coord(a+1,B,true)+coord(a-1,C,true)-e;
                }
                // s_{2i}=-D_i/(2i) for i>0. The entry L[0] is unused.
                int b=high ? scale[i] : red(-Wide(scale[i])*inv[2*i]);
                (high ? U : L)[i]=red(b*x);
                (high ? V : R)[i]=red(b*y);
            }
            A=Wide(A)*a*a%p;
            B=Wide(B)*(a+1)*(a+1)%p;
            C=Wide(C)*(a-1)*(a-1)%p;
        }
    }

    int rhs(int j) const {
        const int t=g+j;
        Wide x=0,y=0;
        for(int i=0;i<j;i++) {
            x+=Wide(j-i)*(Wide(U[i])*R[j-i]-Wide(V[i])*L[j-i]);
        }
        for(int i=j+1;i<g;i++)y+=Wide(t-2*i)*L[i]*R[t-i];
        return red(Wide(red(x))*g*inv[j]*inv[t]-Wide(red(y))*inv[2*t%p]);
    }
};

struct System {
    int n, d, j, k;
    std::vector<Row> rhs;
    explicit System(int n): n(n),d(n-2),j(g-d/2),k((d-2)/4),rhs(2,Row(k)) {
        assert(8<=n && n<=p-3 && n%2==0);
    }

    void add(const Symbol &v,int a,int alt){
        int cur=red(-2*v.rhs(j));
        for(int l=0;l<k;l++) {
            cur=Wide(cur)*a*a%p;
            rhs[alt][l]=(rhs[alt][l]+cur)%p;
        }
    }

    Row solve() const {
        std::vector<Row> piv(k), rows;
        int rank=0;
        // Each entry gains at most p^2 per pivot between reductions.
        const int step=std::min(k,int(((Wide(1)<<32)-1-p)/(p*p)));
        assert(step>=1);
        for(int i=0;i<k;i++) {
            int z=2*i+2;
            for(int alt=0;alt<=1;alt++){
                Row r(k+1);
                for(int b=0;b<k;b++) {
                    int a=2*b+2,c=d-a;
                    auto factor=[&](int u){
                        int v=inv[two[u]];
                        return alt ? red(Wide(v)*(v-1)*inv[2]) : 1;
                    };
                    auto h=[&](int u){
                        return (alt ? int(two[u+1]) : 1)*(choose(d-z,u)-choose(z,u));
                    };
                    r[b]=red(Wide(factor(a))*factor(c)*(h(c)-h(a)-(z==a)+(z==c)));
                }
                r[k]=rhs[alt][i];
                rows.push_back(r);
                if(rank==k)continue;
                for(int b=0;b<k;b++){
                    if(b && b%step==0)for(int l=b;l<=k;l++)r[l]%=p;
                    int x=r[b]%p;
                    if(!x)continue;
                    if(piv[b].empty()){
                        r[b]=1;
                        for(int l=b+1;l<=k;l++)r[l]=r[l]%p*inv[x]%p;
                        piv[b]=std::move(r);
                        ++rank;
                        break;
                    }
                    Word s=p-x;
                    const Word *w=piv[b].data();
                    for(int l=b+1;l<=k;l++)r[l]+=s*w[l];
                }
            }
        }
        if(rank<k)return {};
        Row sol(k);
        for(int i=k-1;i>=0;i--) {
            Wide v=piv[i][k];
            for(int b=i+1;b<k;b++)v-=piv[i][b]*sol[b];
            sol[i]=red(v);
        }
        for(const auto &r:rows){
            Wide v=r[k];
            for(int b=0;b<k;b++)v-=r[b]*sol[b];
            assert(!red(v));
        }
        return sol;
    }
};

int main(){
    std::cin>>p;
    assert(11<=p && p<=12000 && p%2);
    g=p/2;
    fac.assign(p,1);ifac.assign(p,1);inv.assign(p,0);
    two.assign(p,1);scale.resize(g);
    for(auto &v:scale){std::cin>>v;assert(v<Word(p));}
    inv[1]=1;
    for(int a=1;a<p;a++) {
        if(a>1)inv[a]=p-p/a*inv[p%a]%p;
        fac[a]=fac[a-1]*a%p;
        ifac[a]=ifac[a-1]*inv[a]%p;
        two[a]=2*two[a-1]%p;
    }
    Q.resize(4*(g+1)+1);
    for(int a=1;a<int(Q.size());a++)if(a%p)Q[a]=fermat(a);
    std::vector<System> jobs;
    for(int n;std::cin>>n && n;)jobs.emplace_back(n);
    for(int a=2;a<=g;a++)for(int alt=0;alt<=1;alt++) {
        Symbol v(a,alt);
        for(auto &job:jobs)job.add(v,a,alt);
    }
    for(auto &job:jobs){
        std::cout<<job.n;
        for(auto v:job.solve())std::cout<<" "<<v;
        std::cout<<"\n";
    }
}
