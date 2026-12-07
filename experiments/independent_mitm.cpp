// Standalone exact verification by meeting in the middle on right operands.
// No shared includes, quotient coding, Gray-order left kernels or SAT solver.
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Bits=unsigned __int128;
using Signals=std::vector<Bits>;
[[noreturn]] void bug(){std::abort();}
int first(Bits x){if(!x)bug();return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
struct Span{
 Bits rows[128]{};
 Bits mod(Bits s) const{
    Bits missing=0;
    while(s){int k=first(s);if(rows[k])s^=rows[k];else {Bits bit=Bits(1)<<k;missing|=bit;s^=bit;}}
    return missing;
 }
 void add(Bits x){x=mod(x);if(!x)bug();rows[first(x)]=x;}
};
Signals multiples(const Signals& coords){
 Signals all={0};
 for(Bits c:coords){int size=all.size();for(int i=0;i<size;i++)all.push_back(c^all[i]);}
 return all;
}
struct DirectTable{
 // Store up to 64 residues. Epoch tags avoid clearing the hash table for every left operand.
 struct Entry{Bits residue=0;int tag=0,representative=0;};
 std::array<Entry,256> buf;
 Entry& lookup(Bits x,int tag){
   uint64_t h=(uint64_t)x ^ ((uint64_t)(x>>64)*0xc6a4a7935bd1e995ULL);
   h^=h>>33;h*=0xff51afd7ed558ccdULL;h^=h>>33;
   unsigned k=h&255;
   while(buf[k].tag==tag && buf[k].residue!=x)k=(k+1)&255;
   return buf[k];
 }
};
// If distinct right operands have equal envelope residues, their sum
// gives a product inside the envelope. A check mod CURRENT determines gain.
Bits next(const Signals& basis,const Span& current,const Span& envelope){
 const int d=basis.size(),lo=d/2,nlow=1<<lo,nhigh=1<<(d-lo);
 if(d>12)bug();
 const auto all=multiples(basis);
 std::vector<Signals> cols(d,Signals(1<<d));
 for(int j=0;j<d;j++){
   Signals pj;for(auto v:basis)pj.push_back(envelope.mod(basis[j]&v));
   cols[j]=multiples(pj);
 }
 DirectTable table; std::vector<Bits> low(nlow), high(nhigh);
 for(int u=1;u<(1<<d);u++){
   for(int l=0;l<nlow;l++){
     if(l)low[l]=low[l&(l-1)]^cols[__builtin_ctz(l)][u];
     auto& item=table.lookup(low[l],u);
     if(item.tag!=u)item={low[l],u,l};
     else {
       Bits z=all[u]&(all[l]^all[item.representative]);
       if(current.mod(z))return z;
     }
   }
   for(int h=1;h<nhigh;h++){
     high[h]=high[h&(h-1)]^cols[lo+__builtin_ctz(h)][u];
     auto& item=table.lookup(high[h],u);
     if(item.tag==u){
       Bits z=all[u]&all[(h<<lo)|item.representative];
       if(current.mod(z))return z;
     }
   }
 }
 return 0;
}
void close(Signals& basis,Span& space,const Span& envelope){
 while(Bits g=next(basis,space,envelope)){if(envelope.mod(g))bug();space.add(g);basis.push_back(g);}
}
int solve(int normal,bool control){
 Signals x(7),targets(4);int pos=0,drop=31-__builtin_clz((unsigned)normal);
 for(int idx=0;idx<256;idx++)if(!__builtin_parity((unsigned)(idx&normal))){
   Bits bit=Bits(1)<<pos++;int j=0;
   for(int i=0;i<8;i++)if(i!=drop){if((idx>>i)&1)x[j]|=bit;j++;}
   bool a=idx&1,b=idx&2,c=idx&4,d=idx&8,e=idx&16,f=idx&32,g=idx&64,h=idx&128;
   bool truth[4]={bool((a&&e)^(b&&g)),bool((a&&f)^(b&&h)),bool((c&&e)^(d&&g)),bool((c&&f)^(d&&h))};
   for(int k=0;k<4;k++)if(truth[k])targets[k]|=bit;
 }
 if(pos!=128)bug();
 if(control){Bits inner=x[0]&x[1];targets={inner^(x[2]&x[3]),x[4]&x[5],inner&x[6],(x[4]^x[0])&x[3]};}
 Span available;available.add(~Bits(0));for(auto v:x)available.add(v);
 Span plain=available;for(auto v:targets)plain.add(v);
 close(x,available,plain);
 for(auto v:targets)if(available.mod(v))goto outside;
 std::cout<<"fits without exception\n";return 1;
 outside:
 auto all=multiples(x);std::map<Bits,Bits> exceptions;
 for(unsigned i=1;i<all.size();i++)for(unsigned j=i+1;j<all.size();j++){
   Bits v=all[i]&all[j], residue=plain.mod(v);
   if(residue)exceptions.emplace(residue,v);
 }
 int hist[5]{};
 for(auto [outside,actual]:exceptions){
   Span envelope=plain,current=available;
   envelope.add(outside);current.add(actual);
   auto coords=x;coords.push_back(actual);close(coords,current,envelope);
   int contained=0;for(auto q:targets)if(!current.mod(q))contained++;
   hist[contained]++;
   if(contained==4){std::cout<<"fits with one exception\n";return 1;}
 }
 std::cout<<normal<<" envelope count "<<exceptions.size()<<" individual outputs present";
 for(int k:hist)std::cout<<" "<<k;std::cout<<"\n";return 0;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 if(std::string(argv[1])=="control")return solve(1,true)==1?0:2;
 int n=std::atoi(argv[1]);if(n<1||n>255)return 2;return solve(n,false);
}
