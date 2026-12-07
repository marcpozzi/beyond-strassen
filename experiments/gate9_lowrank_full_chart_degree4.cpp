// All raw-rank-six, four-gate homogeneous XOR-AND circuits up to GL(6,2)
// on raw operands. Constants in operands can be absorbed in signal rebasing.
// Only probes a NECESSARY affine-switch condition, never claims classification.
#include <array>
#include <cstdint>
#include <iostream>
using U=uint64_t;
U anf(U x){constexpr U ms[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};for(unsigned i=0;i<6;++i)x^=(x&ms[i])<<(1u<<i);return x;}
unsigned rank(U f){std::array<unsigned,6>a{};for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(f>>((1u<<i)|(1u<<j))&1){a[i]^=1u<<j;a[j]^=1u<<i;}unsigned r=0;for(unsigned j=0;j<6;++j){unsigned i=r;while(i<6&&!(a[i]>>j&1))++i;if(i==6)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<6;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
unsigned linrank(std::array<U,6>a,unsigned count){unsigned r=0;for(int j=63;j>=0;--j){unsigned i=r;while(i<count&&!(a[i]>>j&1))++i;if(i==count)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<count;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
U high=0,quad=0,cub=0,four=0;std::array<U,64>lin{};std::array<unsigned,8>raw{};uint64_t charts=0,circuits=0,outputs=0,h2=0;bool bad=false;
void inspect(){++charts;for(unsigned skeleton=0;skeleton<4096;++skeleton){++circuits;unsigned code=skeleton;std::array<U,4>w{},a{};for(unsigned i=0;i<4;++i){unsigned lim=(1u<<i)-1,u=code&lim,v=(code>>i)&lim;code>>=2*i;U l=lin[raw[2*i]],r=lin[raw[2*i+1]];for(unsigned j=0;j<i;++j){if(u>>j&1)l^=w[j];if(v>>j&1)r^=w[j];}w[i]=l&r;a[i]=anf(w[i]);}
 std::array<U,16>pa{};for(unsigned m=1;m<16;++m)pa[m]=pa[m&(m-1)]^a[__builtin_ctz(m)];bool success=false;unsigned out=0;for(unsigned m=8;m<16;++m){U f=pa[m];if(f&high||rank(f)!=6)continue;bool old=false;for(unsigned t=0;t<8;++t)if(!((pa[t]^f)&(high|quad)))old=true;if(old)continue;++outputs;success=true;out=m;}if(!success)continue;
 std::array<U,6>rows{};for(unsigned i=0;i<4;++i)rows[i]=a[i]&high;unsigned hr=linrank(rows,4);if(hr<2)continue;++h2;
 for(unsigned m=1;m<16;++m){U hi=pa[m]&high;if(!hi)continue;const char*failure=nullptr;if(hi&~(cub|four))failure="degree_above_four";else{U top=(hi&four)?hi&four:hi&cub;std::array<U,6>cols{};for(unsigned bb=0;bb<64;++bb)if(top>>bb&1)for(unsigned j=0;j<6;++j)if(!(bb>>j&1))cols[j]^=U(1)<<(bb|(1u<<j));if(linrank(cols,6)==6)failure="top_without_linear_factor";}if(failure){std::cout<<"FAIL "<<failure<<" raw=";for(auto v:raw)std::cout<<v<<",";std::cout<<" skeleton="<<skeleton<<" output="<<out<<" hidden="<<m<<"\n";bad=true;return;}}
}}
void generate(unsigned p,unsigned used){if(bad)return;if(p==8){if(used==6)inspect();return;}if(8-p>6-used)for(unsigned v=0;v<(1u<<used);++v){raw[p]=v;generate(p+1,used);if(bad)return;}if(used<6){raw[p]=1u<<used;generate(p+1,used+1);}}
int main(){std::array<U,6>x{};for(unsigned z=0;z<64;++z){for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=U(1)<<z;unsigned pc=__builtin_popcount(z);if(pc>=3)high|=U(1)<<z;if(pc==2)quad|=U(1)<<z;if(pc==3)cub|=U(1)<<z;if(pc==4)four|=U(1)<<z;}for(unsigned m=1;m<64;++m)lin[m]=lin[m&(m-1)]^x[__builtin_ctz(m)];generate(0,0);std::cout<<"charts="<<charts<<" circuits="<<circuits<<" first_fullrank_outputs="<<outputs<<" nonlinear_rank2_circuits="<<h2<<" found_counterexample="<<bad<<"\n";}
