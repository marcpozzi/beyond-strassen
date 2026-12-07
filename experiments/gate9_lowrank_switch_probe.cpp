// Exhaustive audit of one canonical raw-rank-six four-gate chart.
// The first three raw operand pairs are independent; the fourth pair is arbitrary.
// This is not an exhaustive audit of every raw-rank-six circuit.
#include <array>
#include <cstdint>
#include <iostream>
using U=uint64_t;
U anf(U x){for(unsigned i=0;i<6;++i){U m=0;for(unsigned j=0;j<64;++j)if(!(j>>i&1))m|=U(1)<<j;x^=(x&m)<<(1u<<i);}return x;}
unsigned rank(U f){std::array<unsigned,6>a{};for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(f>>((1u<<i)|(1u<<j))&1){a[i]^=1u<<j;a[j]^=1u<<i;}unsigned r=0;for(unsigned j=0;j<6;++j){unsigned i=r;while(i<6&&!(a[i]>>j&1))++i;if(i==6)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<6;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
unsigned hrank(std::array<U,4> a,U high){unsigned r=0;for(auto &v:a)v&=high;for(int j=63;j>=0;--j){unsigned i=r;while(i<4&&!(a[i]>>j&1))++i;if(i==4)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<4;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
int main(){std::array<U,6>x{};U high=0;for(unsigned z=0;z<64;++z){for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=U(1)<<z;if(__builtin_popcount(z)>=3)high|=U(1)<<z;}std::array<U,64>lin{};for(unsigned m=1;m<64;++m)lin[m]=lin[m&(m-1)]^x[__builtin_ctz(m)];std::array<uint64_t,5>counts{};std::array<bool,5>seen{};uint64_t circuits=0;
 for(unsigned skeleton=0;skeleton<64;++skeleton){unsigned code=skeleton;std::array<U,4>w{},a{};w[0]=x[0]&x[1];a[0]=anf(w[0]);for(unsigned i=1;i<3;++i){unsigned lim=(1u<<i)-1,u=code&lim,v=(code>>i)&lim;code>>=2*i;U l=x[2*i],r=x[2*i+1];for(unsigned j=0;j<i;++j){if(u>>j&1)l^=w[j];if(v>>j&1)r^=w[j];}w[i]=l&r;a[i]=anf(w[i]);}
 std::array<U,8>pw{},pa{};for(unsigned m=1;m<8;++m){pw[m]=pw[m&(m-1)]^w[__builtin_ctz(m)];pa[m]=pa[m&(m-1)]^a[__builtin_ctz(m)];}
 for(unsigned u=0;u<8;++u)for(unsigned v=0;v<8;++v)for(unsigned l=0;l<64;++l)for(unsigned r=l;r<64;++r){++circuits;w[3]=(lin[l]^pw[u])&(lin[r]^pw[v]);a[3]=anf(w[3]);for(unsigned m=0;m<8;++m){U f=a[3]^pa[m];if(f&high||rank(f)!=6)continue;bool old=false;// Exact quadratic-part availability checked below.
 U quadMask=0;for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)quadMask|=U(1)<<((1u<<i)|(1u<<j));
 for(unsigned t=0;t<8;++t)if(!((pa[t]^f)&(high|quadMask)))old=true;if(old)continue;unsigned h=hrank(a,high);++counts[h];
 if(h>=2){
  for(unsigned mm=1;mm<16;++mm){U fff=0;for(unsigned jj=0;jj<4;++jj)if(mm>>jj&1)fff^=a[jj];unsigned degree=0;for(unsigned bb=0;bb<64;++bb)if(fff>>bb&1)degree=std::max(degree,unsigned(__builtin_popcount(bb)));if(degree>=4){std::cout<<"HIGHDEG h="<<h<<" skeleton="<<skeleton<<" final="<<l<<","<<r<<","<<u<<","<<v<<" decoder="<<(m+8)<<" hidden="<<mm<<" degree="<<degree<<"\n";return 0;}
  if(degree==3){U cubic=0;for(unsigned bb=0;bb<64;++bb)if(__builtin_popcount(bb)==3&&(fff>>bb&1))cubic|=U(1)<<bb;bool factor=false;for(unsigned ll=1;ll<64;++ll){U wedge=0;for(unsigned bb=0;bb<64;++bb)if(cubic>>bb&1)for(unsigned jj=0;jj<6;++jj)if((ll>>jj&1)&&!(bb>>jj&1))wedge^=U(1)<<(bb|(1u<<jj));if(!wedge){factor=true;break;}}if(!factor){std::cout<<"NOFACTOR h="<<h<<" skeleton="<<skeleton<<" final="<<l<<","<<r<<","<<u<<","<<v<<" decoder="<<(m+8)<<" hidden="<<mm<<"\n";return 0;}}
  }
 }
if(!seen[h]){seen[h]=true;std::cout<<"example highrank="<<h<<" skeleton="<<skeleton<<" final="<<l<<","<<r<<","<<u<<","<<v<<" decoder="<<(m+8)<<"\n";}
 }
 }}std::cout<<"circuits="<<circuits<<" counts=";for(auto z:counts)std::cout<<z<<",";std::cout<<"\n";}
