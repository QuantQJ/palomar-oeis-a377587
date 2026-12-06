// Exhaustive search over odd n in [low,high). A bit is set exactly when an
// odd integer in the padded interval has a prime-square divisor.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
constexpr U block_width=U(1)<<29;
int main(int argc,char** argv){
    if(argc!=4) return 2;
    U low=std::stoull(argv[1]), high=std::stoull(argv[2]);
    int kmax=std::stoi(argv[3]);
    if(kmax<1 || kmax>20 || low%2==1 || high%2==1 || high<=low ||
       low<(U(1)<<kmax) || high>(U(1)<<56))return 2;
    U limit=std::sqrt((long double)high);
    while((limit+1)*(limit+1)<=high) ++limit;
    while(limit*limit>high) --limit;
    std::vector<bool> composite(limit+1);
    std::vector<U> squares;
    for(U p=3;p<=limit;p+=2){
        if(composite[p]) continue;
        squares.push_back(p*p);
        if(p*p<=limit)
            for(U m=p*p;m<=limit;m+=2*p)composite[m]=true;
    }
    U hits=0,pad=U(1)<<(kmax-1);
    for(U block=low;block<high;block+=block_width){
        U end=std::min(high,block+block_width), count=(end-block)/2;
        U first=block+1-2*pad;
        std::vector<U> flags((count+pad+63)/64+1);
        for(U s:squares){
            U m=(first+s-1)/s;
            if(m%2==0)++m;
            for(U i=(m*s-first)/2;i<count+pad;i+=s)
                flags[i/64]|=U(1)<<(i%64);
        }
        for(U i=0;i<count;i+=64){
            U candidates=~U(0);
            for(int k=1;k<=kmax && candidates;++k){
                U j=i+pad-(U(1)<<(k-1)), shift=j%64;
                U word=flags[j/64]>>shift;
                if(shift)word|=flags[j/64+1]<<(64-shift);
                candidates&=word;
            }
            while(candidates){
                auto pos=i+__builtin_ctzll(candidates);
                if(pos<count){std::cout<<"hit "<<block+1+2*pos<<"\n";++hits;}
                candidates&=candidates-1;
            }
        }
    }
    std::cout<<"range "<<low<<" "<<high<<" exponents "<<kmax<<" odd_checked "<<(high-low)/2<<" hits "<<hits<<std::endl;
}
