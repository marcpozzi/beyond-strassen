#include "synthesis_kernel.hpp"
int main(int argc,char**argv){
 if(argc!=3&&argc!=5)return 2;
 int lo=argc==5?std::atoi(argv[3]):1,hi=argc==5?std::atoi(argv[4]):32768;
 unsigned left=std::strtoul(argv[1],nullptr,0),right=std::strtoul(argv[2],nullptr,0);
 if(!left||!right||left==right||left>=256||right>=256)return 2;
 std::vector<T> x(8);T one{};for(auto& a:one)a=~Word(0);
 for(int i=0;i<8;i++)for(int n=0;n<256;n++)if((n>>i)&1)x[i][n/64]|=Word(1)<<(n%64);
 std::vector<T> target;for(int i=0;i<2;i++)for(int j=0;j<2;j++)
   target.push_back(add(mul(x[2*i],x[4+j]),mul(x[2*i+1],x[6+j])));
 Basis S1;S1.insert(one);for(T v:x)S1.insert(v);T first=mul(lin(x,left),lin(x,right));S1.insert(first);x.push_back(first);
 Basis W1=S1;for(T v:target)if(!W1.insert(v))return 2;
 int earlyGains=0;
 while(true){T v=extend(x,S1,W1);if(zero(v))break;if(!S1.insert(v))return 2;x.push_back(v);earlyGains++;}
 if(earlyGains==4){std::cout<<"SUCCESS without second defect\n";return 1;}
 int limit=1<<x.size();std::vector<T> signs(limit);for(int j=0;j<limit;j++)signs[j]=lin(x,j);
 long count[7]{}; long redundant=0,early=0,planes=0;auto begin=std::chrono::steady_clock::now();
 std::map<T,std::vector<T>> groups;
 for(int a=lo;a<limit&&a<hi;a++)for(int b=a+1;b<limit;b++)if(b<(a^b)){
   planes++;T z=mul(signs[a],signs[b]);T key=W1.reduce(z);
   if(zero(key)){if(zero(S1.reduce(z)))redundant++;else early++;continue;}
   groups[key].push_back(z);
 }
 for(const auto& pair:groups){
   Basis W=W1,S=S1;auto s=x;if(!W.insert(pair.first))return 2;
   for(T z:pair.second)if(S.insert(z))s.push_back(z);
   int extras=s.size()-x.size()-1;
   while(extras<4-earlyGains){T v=extend(s,S,W);if(zero(v))break;if(!S.insert(v))return 2;s.push_back(v);extras++;}
   count[extras]++;
   if(extras==4-earlyGains){std::cout<<"SUCCESS "<<left<<" "<<right<<"\n";return 1;}
 }
 std::cout<<"first "<<left<<" "<<right<<" earlyGains "<<earlyGains<<" lo "<<lo<<" hi "<<hi<<" planes "<<planes<<" redundant "<<redundant<<" early "<<early<<" saturated_histogram";for(int i=0;i<=4;i++)std::cout<<" "<<count[i];std::cout<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<"\n";
}
