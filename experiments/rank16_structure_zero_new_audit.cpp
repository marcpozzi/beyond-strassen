// Independent exhaustive coefficient audit for r=3, four paid gates.
// Only the first three raw pairs are fixed independent. Last operands are
// arbitrary homogeneous raw forms plus paid signals. Constants at the last
// gate can be absorbed into the free decoder without changing this audit.
// This is a small-chart audit, not the general proof or a Lean certificate.
#include <array>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
using U=uint64_t;
U anf(U x){for(unsigned i=0;i<6;++i){U m=0;for(unsigned j=0;j<64;++j)if(!(j>>i&1))m|=U(1)<<j;x^=(x&m)<<(1u<<i);}return x;}
unsigned rank(U f){std::array<unsigned,6>a{};for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(f>>((1u<<i)|(1u<<j))&1){a[i]^=1u<<j;a[j]^=1u<<i;}unsigned r=0;for(unsigned j=0;j<6;++j){unsigned i=r;while(i<6&&!(a[i]>>j&1))++i;if(i==6)continue;std::swap(a[i],a[r]);for(unsigned k=0;k<6;++k)if(k!=r&&(a[k]>>j&1))a[k]^=a[r];++r;}return r;}
U reduce(U v,const std::array<U,64>&basis){for(int i=63;i>=0;--i)if(v>>i&1)v^=basis[i];return v;}
void insert(U v,std::array<U,64>&basis){v=reduce(v,basis);if(v)basis[63-__builtin_clzll(v)]=v;}
uint64_t checked_leaves=0,dispensable_outputs=0;
bool leaf(U mask,const std::vector<U>&refs,U q,U decoder,unsigned depth,const std::array<U,6>&x){
 if(!mask)return true;unsigned budget=depth==0?4:depth==1?3:1;if(refs.size()>budget){std::cout<<"FAIL reference budget\n";return false;}
 std::array<U,64>basis{};insert(mask,basis);for(U v:x)insert(v&mask,basis);U sum=q;for(U p:refs)sum^=p;
 if(reduce(sum&mask,basis)){std::cout<<"FAIL full-XOR target at depth "<<depth<<"\n";return false;}
 for(U p:refs)insert(p&mask,basis);if(reduce(decoder&mask,basis)){std::cout<<"FAIL decoder span at depth "<<depth<<"\n";return false;}++checked_leaves;return true;
}
bool trees(const std::array<U,4>&w,U q,unsigned raw_a,unsigned raw_b,unsigned alpha,unsigned beta,unsigned gamma,unsigned holes,unsigned hole_index,const std::array<unsigned,3>&N,const std::array<U,6>&x,const std::array<U,64>&lin){
 const U one=~U(0);std::array<U,3>Q{},K{},M{};for(unsigned i=0;i<3;++i)Q[i]=x[2*i]&x[2*i+1];U a=lin[raw_a],b=lin[raw_b];unsigned split_index=0;U split=0,factor=0;bool no_first_split=false;
 if(!holes){unsigned common=0;for(unsigned i=0;i<3;++i)if(((alpha|beta)>>i)&1)common=(alpha>>i&1)|((beta>>i&1)<<1);
  if(!common){for(unsigned d=0;d<16;++d){U dec=0;for(unsigned i=0;i<4;++i)if(d>>i&1)dec^=w[i];if(!leaf(one,{Q[0],Q[1],Q[2],a&b},q,dec,0,x))return false;}return true;}
  if(common==2){std::swap(a,b);std::swap(raw_a,raw_b);alpha=beta;beta=0;}
  else if(common==3){b=a^b^one;raw_b^=raw_a;beta=0;}
  for(unsigned i=0;i<3;++i){if(alpha>>i&1)split_index=i;unsigned coeff=(raw_b>>(2*i))&3;K[i]=((coeff&1)?x[2*i]:0)^((coeff&2)?x[2*i+1]:0)^((coeff==3)?one:0);M[i]=coeff==1?x[2*i+1]:x[2*i];if(coeff&&((K[i]&M[i])!=Q[i])){std::cout<<"FAIL K factor\n";return false;}}
  split=K[split_index];factor=a;no_first_split=!split;
 }else{
  split_index=hole_index;unsigned ah=(alpha>>hole_index)&1,bh=(beta>>hole_index)&1;
  U kfinal=(ah?b:0)^(bh?a:0)^((ah&&bh)?one:0);factor=(ah&&!bh)?a:(bh&&!ah)?b:a;
  split=(gamma>>hole_index&1)?one:0;split^=kfinal;
  for(unsigned j=hole_index+1;j<3;++j){unsigned coeff=(N[hole_index]>>(2*j))&3;K[j]=((coeff&1)?x[2*j+1]:0)^((coeff&2)?x[2*j]:0)^((coeff==3)?one:0);M[j]=coeff==2?x[2*j+1]:x[2*j];if(coeff&&((K[j]&M[j])!=Q[j])){std::cout<<"FAIL late K factor\n";return false;}split^=K[j];}
  if(w[hole_index]&split){std::cout<<"FAIL affine annihilator\n";return false;}
  if(!split){++dispensable_outputs;return true;}
  if((kfinal&factor)!=(a&b)){std::cout<<"FAIL final factor\n";return false;}
 }
 for(unsigned d=0;d<16;++d){U dec=0;for(unsigned i=0;i<4;++i)if(d>>i&1)dec^=w[i];bool eta=d>>3&1;unsigned late=7u&~((1u<<(split_index+1))-1),I=d&late,J=late^I,A=eta?J:I,B=late^A;
  if(!no_first_split){std::vector<U>refs;for(unsigned i=0;i<split_index;++i)refs.push_back(Q[i]);
   if(holes){for(unsigned j=split_index+1;j<3;++j)refs.push_back(Q[j]);refs.push_back(a&b);}
   else{U H=M[split_index];for(unsigned j=split_index+1;j<3;++j){unsigned coeff=(raw_b>>(2*j))&3;refs.push_back((x[2*j]^((coeff&2)?H:0))&(x[2*j+1]^((coeff&1)?H:0)));}refs.push_back((a^H)&b);}
   if(!leaf(split,refs,q,dec,1,x))return false;
  }
  U selector=0;for(unsigned j=0;j<3;++j)if(A>>j&1)selector^=K[j];U lowmask=no_first_split?one:~split;
  if(!selector||selector==one){std::vector<U>refs;for(unsigned i=0;i<3;++i)if(no_first_split||i!=split_index)refs.push_back(Q[i]);refs.push_back(a&b);if(!leaf(lowmask,refs,q,dec,no_first_split?0:1,x))return false;continue;}
  unsigned pivot=0;while(!(A>>pivot&1)||!K[pivot])++pivot;
  std::vector<U>refs;for(unsigned i=0;i<split_index+(no_first_split?1:0);++i)refs.push_back(Q[i]);
  for(unsigned j=0;j<3;++j)if(A>>j&1){if(!K[j])refs.push_back(Q[j]);else if(j!=pivot)refs.push_back(K[j]&(M[j]^M[pivot]));}
  for(unsigned j=0;j<3;++j)if(B>>j&1)refs.push_back(K[j]?(K[j]&(M[j]^factor)):Q[j]);
  for(unsigned bit=0;bit<2;++bit)if(!leaf(lowmask&(bit?selector:~selector),refs,q,dec,no_first_split?1:2,x))return false;
 }
 return true;
}
int main(){std::array<U,6>x{};U high=0;for(unsigned z=0;z<64;++z){for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=U(1)<<z;if(__builtin_popcount(z)>=3)high|=U(1)<<z;}std::array<U,64>lin{};for(unsigned m=1;m<64;++m)lin[m]=lin[m&(m-1)]^x[__builtin_ctz(m)];
 uint64_t circuits=0,outputs=0,allones=0,hole=0;std::array<uint64_t,4>source_counts{};
 for(unsigned skeleton=0;skeleton<64;++skeleton){unsigned code=skeleton;std::array<U,4>w{},a{};std::array<unsigned,3>N{};w[0]=x[0]&x[1];a[0]=anf(w[0]);for(unsigned i=1;i<3;++i){unsigned lim=(1u<<i)-1,u=code&lim,v=(code>>i)&lim;code>>=2*i;U left=x[2*i],right=x[2*i+1];for(unsigned j=0;j<i;++j){if(u>>j&1){left^=w[j];N[j]^=1u<<(2*i);}if(v>>j&1){right^=w[j];N[j]^=1u<<(2*i+1);}}w[i]=left&right;a[i]=anf(w[i]);}
 std::array<U,8>pw{},pa{};for(unsigned m=1;m<8;++m){pw[m]=pw[m&(m-1)]^w[__builtin_ctz(m)];pa[m]=pa[m&(m-1)]^a[__builtin_ctz(m)];}
 for(unsigned u=0;u<8;++u)for(unsigned v=0;v<8;++v)for(unsigned l=0;l<64;++l)for(unsigned r=l;r<64;++r){++circuits;w[3]=(lin[l]^pw[u])&(lin[r]^pw[v]);a[3]=anf(w[3]);U ab=anf(lin[l]&lin[r]);for(unsigned m=0;m<8;++m){U f=a[3]^pa[m];if(f&high||rank(f)!=6)continue;++outputs;
 U delta=f^ab;unsigned holes=0,h=0;bool good=true;for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j){bool edge=(delta>>((1u<<i)|(1u<<j)))&1;if(i/2!=j/2&&edge)good=false;if(i%2==0&&j==i+1&&!edge){++holes;h=i/2;}}
 if(!good||holes>1){std::cout<<"FAIL polar skeleton="<<skeleton<<" l,r,u,v,m="<<l<<","<<r<<","<<u<<","<<v<<","<<m<<"\n";return 1;}
 // Check C directly in raw coordinates, including each triangular column.
 for(unsigned i=0;i<3;++i){unsigned residual=((u>>i&1)?r:0)^((v>>i&1)?l:0);for(unsigned j=0;j<3;++j)if(!(holes==1&&j==h)){unsigned bits=(N[i]>>(2*j))&3;residual^=((bits>>1)|((bits&1)<<1))<<(2*j);}if(residual&~(3u<<(2*i))){std::cout<<"FAIL cubic\n";return 1;}}
 // Check H without relying on C simplification in the implementation.
 for(unsigned i=0;i<3;++i)for(unsigned j=i+1;j<3;++j){unsigned up=(u>>i&1)^(__builtin_popcount(l&N[i])&1),vp=(v>>i&1)^(__builtin_popcount(r&N[i])&1);if((up&(v>>j&1))^(vp&(u>>j&1))){std::cout<<"FAIL quartic\n";return 1;}}
 if(!holes){++allones;unsigned common=0,nz=0;for(unsigned i=0;i<3;++i){unsigned c=(u>>i&1)|((v>>i&1)<<1);if(c){++nz;if(common&&common!=c){std::cout<<"FAIL nonparallel\n";return 1;}common=c;}}++source_counts[nz];}
 else{++hole;for(unsigned i=0;i<3;++i)if(i!=h&&(((u|v)>>i)&1)){std::cout<<"FAIL nonhole source\n";return 1;}unsigned ah=(l>>(2*h))&3,bh=(r>>(2*h))&3;if(!ah||!bh||ah==bh){std::cout<<"FAIL hole independence\n";return 1;}}
 if(!trees(w,w[3]^pw[m],l,r,u,v,m,holes,h,N,x,lin)){std::cout<<"skeleton="<<skeleton<<" raw_a,raw_b,alpha,beta,gamma="<<l<<","<<r<<","<<u<<","<<v<<","<<m<<" holes,h="<<holes<<","<<h<<"\n";return 1;}
 }
 }}std::cout<<"circuits="<<circuits<<" nonsingular_quadratic_outputs="<<outputs<<" all_ones="<<allones<<" one_hole="<<hole<<"\n";std::cout<<"all_ones_source_counts=";for(auto n:source_counts)std::cout<<n<<",";std::cout<<"\nchecked_decoder_leaves="<<checked_leaves<<" dispensable_outputs="<<dispensable_outputs<<"\nPASS: Q/C/H, source classification, every constructed target full-XOR and decoder leaf span.\n";return 0;
}
