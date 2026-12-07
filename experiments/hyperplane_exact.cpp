// Exhaust one hyperplane, allowing one independent signal outside affine + target.
#include "../src/tt_closure.hpp"
#include <set>
int main(int argc,char**argv){
 if(argc!=2)return 2;
 char *end=nullptr;
 long normal=std::strtol(argv[1],&end,10);
 if(*end || normal<1 || normal>255)return 2;
 int l=static_cast<int>(normal),pivot=31-__builtin_clz(static_cast<unsigned>(l)),row=0;
 T one{};std::vector<T> vars(7),targets(4);
 for(int a=0;a<256;a++)if(!(a>>pivot&1)){
   int input=a^(__builtin_parity(a&l)<<pivot);
   auto set=[&](T&t){t[row/64]|=Word(1)<<(row%64);};
   set(one);
   for(int j=0;j<7;j++)if(row>>j&1)set(vars[j]);
   for(int i=0;i<2;i++)for(int j=0;j<2;j++)
     if(((input>>(2*i)&1)&(input>>(4+j)&1))^((input>>(2*i+1)&1)&(input>>(6+j)&1)))set(targets[2*i+j]);
   row++;
 }
 Basis S,W; S.insert(one);for(auto v:vars)S.insert(v);
 W=S;for(auto v:targets)if(!W.insert(v))return 3;
 for(;;){auto g=extend(vars,S,W);if(zero(g))break;S.insert(g);vars.push_back(g);}
 int initial=vars.size()-7;
 std::cout<<"normal "<<l<<" initial "<<initial<<std::endl;
 if(initial==4)return 0;
 std::set<T> spaces;int limit=1<<vars.size();std::vector<T> table(limit);
 for(int i=1;i<limit;i++)table[i]=add(table[i&(i-1)],vars[__builtin_ctz(i)]);
 for(int a=1;a<limit;a++)for(int b=a+1;b<limit;b++)if(b<(a^b)){
    T v=W.reduce(mul(table[a],table[b]));if(!zero(v))spaces.insert(v);
 }
 int count[5]{};std::cout<<"candidate envelopes "<<spaces.size()<<std::endl;
 for(auto d:spaces){
    Basis envelope=W;envelope.insert(d);
    // d is a coset representative only. Start from a genuine generating
    // product in this envelope, never insert d itself as a paid gate.
    Basis reachable=S;auto sig=vars;
    while(sig.size()<12){
      T g=extend(sig,reachable,envelope);if(zero(g))break;
      reachable.insert(g);sig.push_back(g);
    }
    int t=0;for(auto q:targets)if(zero(reachable.reduce(q)))t++;
    count[t]++;
    if(t==4){std::cout<<"reachable after "<<sig.size()-7<<" gates; tried "<<count[0]+count[1]+count[2]+count[3]+count[4]<<std::endl;return 0;}
 }
 std::cout<<"IMPOSSIBLE; histogram (individual target coordinates present):";for(int x:count)std::cout<<" "<<x;std::cout<<std::endl;
}
