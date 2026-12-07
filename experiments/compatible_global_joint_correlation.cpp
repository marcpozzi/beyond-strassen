// Falsification audit: beta(f)*beta(g)*beta(f+g) >= 2^(-2k),
// beta the maximum absolute normalized Walsh coefficient. No proof claimed.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using U=uint64_t;
using TT=std::vector<U>;
struct Gate{unsigned a,b;};
TT combine(const std::vector<TT>& v,unsigned mask){TT t(v[0].size());while(mask){unsigned b=__builtin_ctz(mask);mask&=mask-1;for(unsigned j=0;j<t.size();++j)t[j]^=v[b][j];}return t;}
struct Result{U product;unsigned a,b;std::array<unsigned,3>w;bool independent;};
bool independent(const std::vector<TT>& v, unsigned n, unsigned k){
 unsigned points=unsigned(v[0].size()*64);std::vector<TT>p(points);TT one(v[0].size(),~U(0));
 std::vector<TT> all{one};all.insert(all.end(),v.begin(),v.end());unsigned rank=0;
 for(TT t:all){bool added=false;for(int bit=int(points)-1;bit>=0;--bit)if(t[bit/64]>>(bit%64)&1){if(p[bit].empty()){p[bit]=t;++rank;added=true;break;}for(unsigned j=0;j<t.size();++j)t[j]^=p[bit][j];}if(!added)return false;}
 return rank==n+k+1;
}
Result evaluate(unsigned n,unsigned k,const std::vector<Gate>& gates,bool check_independent){
 unsigned N=1u<<n,words=N/64;std::vector<TT>v(n,TT(words));
 for(unsigned x=0;x<N;++x)for(unsigned i=0;i<n;++i)if(x>>i&1)v[i][x/64]|=U(1)<<(x%64);
 for(Gate gate:gates){TT a=combine(v,gate.a),b=combine(v,gate.b);for(unsigned j=0;j<words;++j)a[j]&=b[j];v.push_back(a);}
 bool indep=check_independent?independent(v,n,k):true;
 if(!indep)return {~U(0),0,0,{},false};
 std::vector<TT>functions(1u<<k,TT(words));std::vector<unsigned>walsh(1u<<k);walsh[0]=N;std::vector<int>a(N);
 for(unsigned mask=1;mask<(1u<<k);++mask){unsigned bit=__builtin_ctz(mask),prev=mask^(1u<<bit);for(unsigned j=0;j<words;++j)functions[mask][j]=functions[prev][j]^v[n+bit][j];
  for(unsigned x=0;x<N;++x)a[x]=(functions[mask][x/64]>>(x%64)&1)?-1:1;
  for(unsigned stride=1;stride<N;stride*=2)for(unsigned base=0;base<N;base+=2*stride)for(unsigned j=0;j<stride;++j){int x=a[base+j],y=a[base+j+stride];a[base+j]=x+y;a[base+j+stride]=x-y;}
  for(int x:a)walsh[mask]=std::max(walsh[mask],unsigned(std::abs(x)));
 }
 Result best{~U(0),0,0,{},indep};
 for(unsigned i=1;i<(1u<<k);++i)for(unsigned j=i+1;j<(1u<<k);++j)if(j<(i^j)){U p=U(walsh[i])*walsh[j]*walsh[i^j];if(p<best.product)best={p,i,j,{walsh[i],walsh[j],walsh[i^j]},indep};}
 return best;
}
int main(int argc,char**argv){
 unsigned n=argc>1?std::stoul(argv[1]):6,k=argc>2?std::stoul(argv[2]):4;
 unsigned count=argc>3?std::stoul(argv[3]):100000,seed=argc>4?std::stoul(argv[4]):19;
 unsigned hill=argc>5?std::stoul(argv[5]):0;
 unsigned fixed=argc>6?std::stoul(argv[6]):0;
 assert(n>=6&&n<=10&&k>=2&&k<=8&&3*n>=2*k&&fixed<k&&2*fixed<=n);
 std::mt19937 rng(seed);U threshold=U(1)<<(3*n-2*k),best=~U(0);unsigned checked=0,redundant=0;
 std::vector<Gate>saved(k);Result bestR{};
 auto report=[&](bool found,unsigned iteration,const std::vector<Gate>& g,Result r){std::cout<<"{\"found\":"<<(found?"true":"false")<<",\"n\":"<<n<<",\"k\":"<<k<<",\"seed\":"<<seed<<",\"fixed_prefix\":"<<fixed<<",\"iteration\":"<<iteration<<",\"checked\":"<<checked<<",\"rejected_redundant\":"<<redundant<<",\"threshold\":"<<threshold<<",\"best_product\":"<<r.product<<",\"walsh_maxima\":["<<r.w[0]<<","<<r.w[1]<<","<<r.w[2]<<"],\"outputs\":["<<r.a<<","<<r.b<<"],\"gates\":[";for(unsigned i=0;i<k;++i){if(i)std::cout<<",";std::cout<<"["<<g[i].a<<","<<g[i].b<<"]";}std::cout<<"]}"<<std::endl;};
 for(unsigned iteration=0;iteration<count;++iteration){std::vector<Gate>g(k);
  if(hill&&iteration%hill!=0&&best!=~U(0)){g=saved;unsigned changes=1+(rng()%8==0);for(unsigned c=0;c<changes;++c){unsigned i=fixed+rng()%(k-fixed),side=rng()%2;unsigned &m=side?g[i].b:g[i].a;if(rng()%4)m^=1u<<(rng()%(n+i));else m=rng()%((1u<<(n+i))-1)+1;}}
  else{for(unsigned i=0;i<k;++i){if(i<fixed){g[i]={1u<<(2*i),1u<<(2*i+1)};continue;}unsigned limit=1u<<(n+i);g[i]={rng()%(limit-1)+1,rng()%(limit-1)+1};unsigned mode=rng()%4;if(mode==0)g[i].a&=(1u<<n)-1;if(mode==1)g[i].b&=(1u<<n)-1;if(mode==2){g[i].a&=(1u<<n)-1;g[i].b&=(1u<<n)-1;}}}
  Result r=evaluate(n,k,g,true);if(!r.independent){++redundant;continue;}++checked;
  if(r.product<best||(r.product==best&&rng()%3==0)){best=r.product;saved=g;bestR=r;}
  if(r.product<threshold){report(true,iteration,g,r);return 0;}
 }
 report(false,count,saved,bestR);
}
