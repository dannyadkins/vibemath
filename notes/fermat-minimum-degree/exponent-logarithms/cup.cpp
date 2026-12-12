// Test the two divided period equations at irregular pairs.
// Input lines: p n B_0 B_2 ... B_m. Optional --matrix dumps the rows.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Word = std::uint32_t;
using Wide = std::int64_t;
using Row = std::vector<Word>;

struct Test {
    int p,n,d,m,k;
    Row B,F,I,inv,two,H;
    Test(int p, int n): p(p),n(n),d(n-2),m(p-1-d),k((d-2)/4),
        B(p),F(p,1),I(p,1),inv(p,1),two(p,1),H(p) {
        assert(11<=p && p<=12000 && 8<=n && n<=p-3 && n%2==0);
        for(int i=0;i<=m;i+=2) {
            std::cin>>B[i];
            assert(std::cin && B[i]<Word(p));
        }
        for(int i=1;i<p;i++) {
            if(i>1)inv[i]=p-(p/i)*inv[p%i]%p;
            F[i]=F[i-1]*i%p;
            I[i]=I[i-1]*inv[i]%p;
            two[i]=two[i-1]*2%p;
            H[i]=(H[i-1]+inv[i])%p;
        }
    }
    int reduce(Wide v) const {
        int a=v%p;
        return a<0?a+p:a;
    }
    int choose(int a,int b) const {
        if(a<b)return 0;
        return Wide(F[a])*I[b]*I[a-b]%p;
    }
    Row build(int z,int q) const {
        auto power=[&](int i)->int {return q==1?1:two[i];};
        Row row(k+1);
        for(int l=0;l<k;l++) {
            int i=2*l+2;
            int u=power(d-i)*(choose(i,z)-choose(i,d-z));
            int v=power(i)*(choose(d-i,d-z)-choose(d-i,z));
            int diag=q==1?-1:power(i)+power(d-i)-1-power(d+1);
            row[l]=reduce(u+v+(i==z?diag:0));
        }
        Wide s=Wide(power(m))*B[m]*choose(d,z)*(int(H[z])-int(H[d-z]));
        for(int i=0;i<m;i+=2) {
            Wide h=Wide(B[i])*B[m-i]%p*inv[m-i]%p*power(i)%p;
            s+=h*(choose(z+i,i)-choose(d-z+i,i));
        }
        row[k]=reduce(Wide(power(d))*reduce(s));
        return row;
    }
    void run(bool dump, bool solve) const {
        const int step=std::min(k,int(((Wide(1)<<32)-1-p)/(p*p)));
        assert(step>=1);
        int rank=0, witness=0, delta=0;
        std::vector<Row> piv(k);
        for(int line=0;line<2*k;line++) {
            Row r=build(2*(line/2+1),1+line%2);
            if(dump) {
                for(auto v:r)std::cout<<v<<" ";
                std::cout<<"\n";
            }
            if(solve && rank==k)break;
            int b=0;
            for(;b<k;b++) {
                if(b && b%step==0)for(int l=b;l<=k;l++)r[l]%=p;
                int a=r[b]%p;
                if(!a)continue;
                if(piv[b].empty()) {
                    r[b]=1;
                    for(int l=b+1;l<=k;l++)r[l]=r[l]%p*inv[a]%p;
                    piv[b]=std::move(r);
                    ++rank;
                    break;
                }
                Word x=p-a;
                const Word *v=piv[b].data();
                for(int l=b+1;l<=k;l++)r[l]+=x*v[l];
            }
            if(b==k && r[k]%p && !witness) {
                witness=line+1;
                delta=r[k]%p;
            }
        }
        if(solve) {
            std::cout<<p<<" "<<n;
            if(rank==k) {
                Row x(k);
                for(int i=k-1;i>=0;i--) {
                    Wide a=piv[i][k];
                    for(int l=i+1;l<k;l++)a-=Wide(piv[i][l])*x[l];
                    x[i]=reduce(a);
                }
                for(int line=0;line<2*k;line++) {
                    Row h=build(2*(line/2+1),1+line%2);
                    Wide a=h[k];
                    for(int l=0;l<k;l++)a-=Wide(h[l])*x[l];
                    assert(!reduce(a));
                }
                for(int i=0;i<k;i++)std::cout<<" "<<x[i];
            }
            std::cout<<std::endl;
            return;
        }
        std::cout<<p<<" "<<n<<" "<<k<<" "<<rank<<" "<<witness<<" "<<delta<<std::endl;
    }
};

int main(int argc,char **argv) {
    bool dump=argc==2 && std::string(argv[1])=="--matrix";
    bool solve=argc==2 && std::string(argv[1])=="--solve";
    assert(argc==1 || dump || solve);
    int p,n;
    while(std::cin>>p>>n)Test(p,n).run(dump,solve);
}
