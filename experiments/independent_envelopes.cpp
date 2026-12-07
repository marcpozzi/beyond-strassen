// All-normal driver sharing the product-extension kernel with hyperplane_exact.cpp: Boolean truth
// tables, incremental image coding and exact operand-kernel elimination.
#include "synthesis_kernel.hpp"
#include <string>
int solve(int normal,bool control){
 if(normal<1||normal>=256)return 2;
 int drop=__builtin_ctz(normal);
 std::vector<T> x(7), target(4);T one{};for(Word& w:one)w=~Word(0);
 for(int row=0;row<256;row++){
   // The 128 rows are duplicated to fill our generic 256-bit domain.
   int j=row%128, full=(j&((1<<drop)-1))|((j>>drop)<<(drop+1));
   full|=__builtin_parity((unsigned)(full&normal))<<drop;
   assert(!__builtin_parity((unsigned)(full&normal)));
   for(int k=0;k<7;k++)if((j>>k)&1)x[k][row/64]|=Word(1)<<(row%64);
   for(int i=0;i<2;i++)for(int k=0;k<2;k++){
     int bit=0;for(int z=0;z<2;z++)
       bit^=((full>>(2*i+z))&1)&((full>>(4+2*z+k))&1);
     if(bit)target[2*i+k][row/64]|=Word(1)<<(row%64);
   }
 }
 if(control){
   // Five AND gates, including an intermediate AND output as a later operand.
   T h=mul(x[0],x[1]);target={add(h,mul(x[2],x[3])),mul(x[4],x[5]),
          mul(h,x[6]),mul(add(x[4],x[0]),x[3])};
 }
 Basis S0;bool ok=S0.insert(one);if(!ok)return 2;
 for(T v:x)if(!S0.insert(v))return 2;
 Basis envelope=S0;for(T z:target)if(!envelope.insert(z))return 2;
 auto base=x;
 for(;;){T z=extend(base,S0,envelope);if(zero(z))break;if(!S0.insert(z))return 2;base.push_back(z);}
 int initial=base.size()-x.size();
 if(initial==4){std::cout<<normal<<" feasible before defect\n";return 1;}
 std::vector<T> values(1u<<base.size());for(unsigned i=0;i<values.size();i++)values[i]=lin(base,i);
 std::map<T,std::vector<T>> groups;
 // Plane representatives: u < v < u+v; all three products differ by old signals.
 for(unsigned u=1;u<values.size();u++)for(unsigned v=u+1;v<values.size();v++)if(v<(u^v)){
   T z=mul(values[u],values[v]),key=envelope.reduce(z);if(!zero(key))groups[key].push_back(z);
 }
 int hist[5]{};
 for(const auto& [key,products]:groups){
   auto s=base;Basis b=S0, W=envelope;if(!W.insert(key))return 2;
   for(T z:products)if(b.insert(z))s.push_back(z);
   for(;;){T z=extend(s,b,W);if(zero(z))break;if(!b.insert(z))return 2;s.push_back(z);}
   int r=s.size()-8;
   if(r<0||r>4)return 2;
   hist[r]++;
   if(r==4){std::cout<<normal<<" feasible via one defect\n";return 1;}
 }
 std::cout<<normal<<" initial="<<initial<<" envelopes="<<groups.size()<<" histogram_target_dimension=";
 for(int i=0;i<5;i++)std::cout<<(i?",":"")<<hist[i];
 std::cout<<" verdict=impossible\n";return 0;
}
int main(int argc,char**argv){
 if(argc==2&&std::string(argv[1])=="control")return solve(1,true)==1?0:2;
 if(argc!=2)return 2;
 return solve(std::atoi(argv[1]),false);
}
