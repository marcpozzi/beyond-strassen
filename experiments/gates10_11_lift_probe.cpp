// Exact finite probe: does a raw-rank-six four-AND scalar circuit admitting
// a nondegenerate quadratic output always have a quadratic raw-rank-seven
// one-bit lift? This is only a finite classification test.
#include <array>
#include <cstdint>
#include <iostream>
using U=uint64_t;
U anf(U x){constexpr U ms[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};for(unsigned i=0;i<6;++i)x^=(x&ms[i])<<(1u<<i);return x;}
unsigned rank(U f){std::array<unsigned,6>a{};for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(f>>((1u<<i)|(1u<<j))&1){a[i]^=1u<<j;a[j]^=1u<<i;}unsigned r=0;for(unsigned j=0;j<6;++j){unsigned i=r;while(i<6&&!(a[i]>>j&1))++i;if(i==6)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<6;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
U high=0,quad=0,nonaff=0;std::array<U,64>lin{};std::array<unsigned,8>raw{};std::array<unsigned,2>dep{};uint64_t charts=0,circuits=0,outputs=0,liftable=0;bool bad=false;
void inspect(){++charts;for(unsigned skeleton=0;skeleton<4096;++skeleton){++circuits;unsigned code=skeleton;std::array<U,4>w{},a{};std::array<unsigned,4>us{},vs{};for(unsigned i=0;i<4;++i){unsigned lim=(1u<<i)-1,u=code&lim,v=(code>>i)&lim;code>>=2*i;us[i]=u;vs[i]=v;U l=lin[raw[2*i]],r=lin[raw[2*i+1]];for(unsigned j=0;j<i;++j){if(u>>j&1)l^=w[j];if(v>>j&1)r^=w[j];}w[i]=l&r;a[i]=anf(w[i]);}
 bool independent=true,nonlinear=false;std::array<U,64>basis{};for(unsigned i=0;i<4;++i){U z=a[i]&nonaff;nonlinear|=bool(a[i]&high);for(int j=63;j>=0;--j)if(z>>j&1){if(basis[j])z^=basis[j];else{basis[j]=z;break;}}if(!z)independent=false;}if(!independent||!nonlinear)continue;unsigned highrank=0;basis.fill(0);for(unsigned i=0;i<4;++i){U z=a[i]&high;for(int j=63;j>=0;--j)if(z>>j&1){if(basis[j])z^=basis[j];else{basis[j]=z;++highrank;break;}}}if(highrank<2)continue;
 std::array<U,16>pa{};for(unsigned m=1;m<16;++m)pa[m]=pa[m&(m-1)]^a[__builtin_ctz(m)];
 for(unsigned m=8;m<16;++m){U f=pa[m];if(f&high||rank(f)!=6)continue;bool old=false;for(unsigned t=0;t<8;++t)if(!((pa[t]^f)&nonaff))old=true;if(old)continue;
 unsigned ancestors=m;for(int i=3;i>=0;--i)if(ancestors>>i&1)ancestors|=us[i]|vs[i];if(ancestors!=15)continue;++outputs;
 bool lift=false;for(unsigned delta=1;delta<4&&!lift;++delta){unsigned ports=((delta&1)?(1u<<dep[0]):0)^((delta&2)?(1u<<dep[1]):0);std::array<U,4>w1{};U ff=0;for(unsigned i=0;i<4;++i){U l=lin[raw[2*i]]^((ports>>(2*i)&1)?~U(0):0),r=lin[raw[2*i+1]]^((ports>>(2*i+1)&1)?~U(0):0);for(unsigned j=0;j<i;++j){if(us[i]>>j&1)l^=w1[j];if(vs[i]>>j&1)r^=w1[j];}w1[i]=l&r;if(m>>i&1)ff^=w1[i];}if(!((anf(ff)^f)&nonaff))lift=true;}
 if(lift){++liftable;continue;}
 std::cout<<"NO_LIFT raw=";for(auto v:raw)std::cout<<v<<",";std::cout<<" dependent_ports="<<dep[0]<<","<<dep[1]<<" skeleton="<<skeleton<<" output="<<m<<" high_parts=";for(auto v:a)std::cout<<(v&high)<<",";std::cout<<"\n";bad=true;return;
 }
}}
void generate(unsigned p,unsigned used,unsigned dcount){if(bad)return;if(p==8){if(used==6)inspect();return;}if(8-p>6-used)for(unsigned v=0;v<(1u<<used);++v){raw[p]=v;dep[dcount]=p;generate(p+1,used,dcount+1);if(bad)return;}if(used<6){raw[p]=1u<<used;generate(p+1,used+1,dcount);}}
int main(){std::array<U,6>x{};for(unsigned z=0;z<64;++z){for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=U(1)<<z;unsigned pc=__builtin_popcount(z);if(pc>=3)high|=U(1)<<z;if(pc==2)quad|=U(1)<<z;if(pc>=2)nonaff|=U(1)<<z;}for(unsigned m=1;m<64;++m)lin[m]=lin[m&(m-1)]^x[__builtin_ctz(m)];generate(0,0,0);std::cout<<"charts="<<charts<<" circuits="<<circuits<<" active_first_fullrank_outputs="<<outputs<<" liftable="<<liftable<<" found_counterexample="<<bad<<"\n";}
