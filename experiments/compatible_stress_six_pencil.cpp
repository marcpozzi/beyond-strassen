// Finite normal-form check for every nonsingular alternating6D pencil.
// All matrices use GF(2). A zero-drop promise plane is transported to two
// coordinates on one side of a3-by3 bilinear pencil. This is not Lean.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Assertions are the finite certificate and must remain enabled."
#endif
using M=std::array<unsigned,6>;
unsigned par(unsigned x){return __builtin_parity(x);}
unsigned apply(M a,unsigned x){unsigned y=0;for(int i=0;i<6;++i)y|=par(a[i]&x)<<i;return y;}
M plus(M a,M b){for(int i=0;i<6;++i)a[i]^=b[i];return a;}
M tr(M a){M b{};for(int i=0;i<6;++i)for(int j=0;j<6;++j)b[i]|=((a[j]>>i)&1)<<j;return b;}
M mm(M a,M b){M c{};for(int i=0;i<6;++i)for(int j=0;j<6;++j)if(a[i]>>j&1)c[i]^=b[j];return c;}
unsigned rank(M a){unsigned r=0;for(int b=5;b>=0;--b){unsigned i=r;while(i<6&&!(a[i]>>b&1))++i;if(i==6)continue;std::swap(a[i],a[r]);for(i=r+1;i<6;++i)if(a[i]>>b&1)a[i]^=a[r];++r;}return r;}
M inv(M a){M b{};for(int i=0;i<6;++i)b[i]=1u<<i;for(int i=0;i<6;++i){int j=i;while(j<6&&!(a[j]>>i&1))++j;assert(j<6);std::swap(a[i],a[j]);std::swap(b[i],b[j]);for(j=0;j<6;++j)if(i!=j&&(a[j]>>i&1)){a[j]^=a[i];b[j]^=b[i];}}return b;}
M outer(unsigned u,unsigned v){M a{};for(int i=0;i<6;++i)a[i]=((u>>i&1)?v:0)^((v>>i&1)?u:0);return a;}
int main(){
 M F{8,16,32,1,2,4},I{1,2,4,8,16,32};
 std::vector<std::pair<unsigned,unsigned>> planes;
 for(unsigned u=1;u<64;++u)for(unsigned v=u+1;v<64;++v)if(v<(u^v))planes.push_back({u,v});
 assert(planes.size()==651);
 uint64_t pencils=0,zero_planes=0,transports=0;std::array<uint64_t,2> types{};
 for(unsigned mask=0;mask<(1u<<15);++mask){
  M G{};unsigned b=0;
  for(int i=0;i<6;++i)for(int j=i+1;j<6;++j,++b)if(mask>>b&1){G[i]^=1u<<j;G[j]^=1u<<i;}
  M H=plus(F,G);if(rank(G)!=6||rank(H)!=6)continue;++pencils;
  M T=mm(F,G),T2=mm(T,T),T3=mm(T2,T),K=tr(T);
  bool p0=plus(plus(T3,T),I)==M{},p1=plus(plus(T3,T2),I)==M{};
  assert(p0!=p1);++types[p1];unsigned local=0;
  for(auto [u,v]:planes){
   M P=outer(u,v);
   if(rank(plus(F,P))!=6||rank(plus(G,P))!=6||rank(plus(H,P))!=6)continue;
   ++zero_planes;++local;
   unsigned ku=apply(K,u),k2u=apply(K,ku);
   std::array<unsigned,8> line{0,u,ku,u^ku,k2u,u^k2u,ku^k2u,u^ku^k2u};
   auto in_line=[&](unsigned z){for(auto y:line)if(y==z)return true;return false;};
   assert(in_line(v));
   unsigned third=0;for(auto z:line)if(z&&z!=u&&z!=v&&z!=(u^v)){third=z;break;}assert(third);
   unsigned c=1;while(in_line(c))++c;assert(c<64);
   M R{u,v,third,c,apply(K,c),apply(K,apply(K,c))};assert(rank(R)==6);
   M Ri=inv(R),Fn=mm(mm(tr(Ri),F),Ri),Gn=mm(mm(tr(Ri),G),Ri);
   for(int i=0;i<6;++i)for(int j=0;j<6;++j)if((i<3)==(j<3)){
    assert(!(Fn[i]>>j&1));assert(!(Gn[i]>>j&1));
   }
   // Full6D rank and zero diagonal blocks force each3D cross matrix,
   // and their sum, to be invertible; retain direct rank assertions too.
   assert(rank(Fn)==6&&rank(Gn)==6&&rank(plus(Fn,Gn))==6);
   assert(R[0]==u&&R[1]==v);++transports;
  }
  assert(local==63);
 }
 std::cout<<"{\"alternating_second_matrices\":32768,\"nonsingular_pencils\":"<<pencils
  <<",\"irreducible_cubic_counts\":["<<types[0]<<","<<types[1]<<"]"
  <<",\"normal_planes_per_pencil\":651,\"zero_drop_planes_per_pencil\":63"
  <<",\"zero_drop_planes\":"<<zero_planes<<",\"checked_bilinear_transports\":"<<transports<<"}\n";
}
