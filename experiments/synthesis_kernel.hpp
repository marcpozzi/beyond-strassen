// Exact bilinear image tests on 256-bit truth tables. Requires C++17.
#pragma once
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using Word=uint64_t;
using T=std::array<Word,4>;
T add(T a,T b){for(int i=0;i<4;++i)a[i]^=b[i];return a;}
T mul(T a,T b){for(int i=0;i<4;++i)a[i]&=b[i];return a;}
bool zero(T a){return !(a[0]|a[1]|a[2]|a[3]);}
int lead(T a){for(int i=3;i>=0;--i)if(a[i])return i*64+63-__builtin_clzll(a[i]);return -1;}
struct Basis {
 std::array<T,256> p{};
 T reduce(T a) const {
   // Descending pivots; the remainder map is linear, even with gaps in the pivots.
   for(int i=3;i>=0;--i){Word w=a[i];while(w){int j=63-__builtin_clzll(w);if(p[64*i+j][i])a=add(a,p[64*i+j]);w=a[i]&((Word(1)<<j)-1);}}
   return a;
 }
 bool insert(T a){a=reduce(a);int j=lead(a);if(j<0)return false;p[j]=a;return true;}
};
T lin(const std::vector<T>& s,unsigned mask){T a{};while(mask){int j=__builtin_ctz(mask);a=add(a,s[j]);mask&=mask-1;}return a;}
using Code=unsigned __int128;
struct Encoder {
 std::array<T,256> p{};
 std::array<Code,256> codes{};
 int count=0;
 Code encode(T v,bool counted=true){
   Code result=0;
   while(!zero(v)){
     int k=lead(v);
     if(zero(p[k])){
       if(counted && count>=128) std::abort();
       Code code=counted?(Code(1)<<count++):0;
       p[k]=v;codes[k]=code;return result^code;
     }
     v=add(v,p[k]);result^=codes[k];
   }
   return result;
 }
};
// Coordinates of products outside W occupy the high bits. A low bit
// represents a direction in W/S. Eliminate only high bits, carrying low bits.
template<class C> T kernelSearch(const std::vector<T>& s,const std::array<std::array<Code,16>,16>& m,int low){
 const int d=s.size();C form[16][16]{},vals[16]{};
 for(int j=0;j<d;j++)for(int k=0;k<d;k++)form[j][k]=C(m[j][k]);
 for(unsigned t=1;t<(1u<<d);++t){
   auto u=t^(t>>1);int changed=__builtin_ctz(t);
   for(int j=0;j<d;j++)vals[j]^=form[changed][j];
   C piv[128]{};unsigned witness[128];
   for(int j=0;j<d;j++){
     C a=vals[j];unsigned v=1u<<j;
     while(a>>low){
       auto high=a>>low;
       int k;
       if constexpr(sizeof(C)==8) k=__builtin_ctzll(high);
       else k=Word(high)?__builtin_ctzll(Word(high)):64+__builtin_ctzll(Word(high>>64));
       if(!piv[k]){piv[k]=a;witness[k]=v;break;}
       a^=piv[k];v^=witness[k];
     }
     if(a && !(a>>low))return mul(lin(s,u),lin(s,v));
   }
 }
 return {};
}
T extend(const std::vector<T>& s,const Basis& S,const Basis& W){
 Encoder e;
 for(T row:S.p)if(!zero(row))e.encode(row,false);
 for(T row:W.p)if(!zero(row))e.encode(row);
 const int low=e.count;
 if(!low)return {};
 std::array<std::array<Code,16>,16> m{};
 for(int j=0;j<(int)s.size();j++)for(int k=0;k<j;k++)
   m[j][k]=m[k][j]=e.encode(mul(s[j],s[k]));
 return e.count<=64?kernelSearch<Word>(s,m,low):kernelSearch<Code>(s,m,low);
}
