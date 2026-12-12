// Simultaneous exact leading minors via CRT, for use with residual.py.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <gmpxx.h>

using W=std::uint32_t;
using L=std::uint64_t;
using Big=mpz_class;

bool prime(W q) {
    if(q<2 || q%2==0)return false;
    for(W j=3;j*j<=q;j+=2)if(q%j==0)return false;
    return true;
}
W inv(L a,W q){
    L x=1;
    for(W j=q-2;j;j/=2){
        if(j&1)x=x*a%q;
        a=a*a%q;
    }
    assert(x!=0);
    return x;
}

int main(){
    int n;
    std::cin>>n;
    assert(0<n && n<=255);
    std::vector<Big> data(n*n),value(n);
    std::vector<int> need(n);
    int bits=1;
    for(int i=0;i<n;i++){
        Big u=0;
        for(int j=0;j<n;j++){
            auto &x=data[n*i+j];
            std::cin>>x;
            u+=abs(x);
        }
        assert(std::cin && u>0);
        bits+=mpz_sizeinbase(u.get_mpz_t(),2);
        need[i]=bits;
    }
    Big M=1;
    W q=(1<<28)-1;
    std::vector<L> mat(n*n);
    std::vector<W> v(n),det(n);
    int start=0;
    while(start<n){
        while(!prime(q))q-=2;
        assert(q>(1U<<27));
        for(int i=0;i<n*n;i++)mat[i]=mpz_fdiv_ui(data[i].get_mpz_t(),q);
        W d=1;
        // No row swaps: a single pass gives all the leading minors.
        // Fewer than 256 increments below 2^56 per entry.
        for(int i=0;i<n;i++){
            L *base=mat.data()+i*n;
            W x=base[i]%q;
            if(x==0){d=0;break;}
            d=L(d)*x%q;
            det[i]=d;
            W mult=q-inv(x,q);
            for(int j=i+1;j<n;j++)v[j]=base[j]%q*mult%q;
            for(int a=i+1;a<n;a++){
                L *row=mat.data()+a*n;
                W b=row[i]%q;
                for(int j=i+1;j<n;j++)row[j]+=L(b)*v[j];
            }
        }
        if(d){
            W invM=inv(mpz_fdiv_ui(M.get_mpz_t(),q),q);
            for(int i=start;i<n;i++){
                W old=mpz_fdiv_ui(value[i].get_mpz_t(),q);
                W b=L(det[i]+q-old)*invM%q;
                mpz_addmul_ui(value[i].get_mpz_t(),M.get_mpz_t(),b);
            }
            M*=q;
            int size=mpz_sizeinbase(M.get_mpz_t(),2);
            while(start<n && need[start]<size){
                Big &a=value[start];
                if(2*a>M)a-=M;
                assert(a!=0);
                std::cout<<a.get_str(16)<<"\n";
                ++start;
            }
        }
        if(q<(1U<<28)-10000 && M==1)return 2;
        q-=2;
    }
}
