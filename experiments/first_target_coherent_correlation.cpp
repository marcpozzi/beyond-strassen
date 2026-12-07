// Stress a coherent three-correlation update; a negative result is decisive,
// while passing finitely many samples is not a proof.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using U=uint64_t;
using I=long long;
int pc(U x){return __builtin_popcountll(x);}
std::vector<U> span(const std::vector<U>& b){
  std::vector<U> s(1,0);
  for(U v:b){int z=s.size();for(int i=0;i<z;++i)s.push_back(s[i]^v);}
  return s;
}
I potential(const std::vector<U>& a,U f,U g,int N){
  int z=a.size();std::vector<I> F(z),G(z),H(z);
  for(int i=0;i<z;++i){F[i]=abs(N-2*pc(a[i]^f));G[i]=abs(N-2*pc(a[i]^g));H[i]=abs(N-2*pc(a[i]^f^g));}
  I best=0;
  for(int i=0;i<z;++i)for(int j=0;j<z;++j)best=std::max(best,F[i]*G[j]*H[i^j]);
  return best;
}
int main(int argc,char**argv){
  int n=argc>1?atoi(argv[1]):6,r=argc>2?atoi(argv[2]):2;
  int tries=argc>3?atoi(argv[3]):1000,mode=argc>4?atoi(argv[4]):0;
  if(n!=4&&n!=6)return 2;
  int N=1<<n;U mask=n==6?~U(0):(U(1)<<N)-1;
  std::mt19937_64 rng(1307+100*r+10*n+mode);
  std::vector<U> inputs(n,0);
  for(int i=0;i<n;++i)for(int x=0;x<N;++x)if(x>>i&1)inputs[i]|=U(1)<<x;
  U f=0,g=0;
  for(int i=0;i<n/2;++i)f^=inputs[i]&inputs[n/2+i];
  if(n==4)g=(inputs[0]&inputs[3])^(inputs[1]&inputs[2])^(inputs[1]&inputs[3]);
  else g=(inputs[0]&inputs[5])^(inputs[1]&inputs[3])^(inputs[1]&inputs[5])^(inputs[2]&inputs[4]);
  I maxNum=0,maxDen=1;
  for(int it=0;it<tries;++it){
    std::vector<U>b=inputs;
    std::vector<std::pair<int,int>> gates;
    for(int j=0;j<r;++j){
      auto s=span(b);int u=rng()%s.size(),v=rng()%s.size();
      U w=mode==0?(s[u]&s[v]):(rng()&mask);
      b.push_back(w);gates.push_back({u,v});
    }
    auto s=span(b);I old=potential(s,f,g,N);
    int u=rng()%s.size(),v=rng()%s.size();U w=s[u]&s[v];
    b.push_back(w);I now=potential(span(b),f,g,N);
    if(now*maxDen>maxNum*old){maxNum=now;maxDen=old;}
    if(now>4*old){
      std::cout<<"{\"found\":true,\"n\":"<<n<<",\"r\":"<<r<<",\"mode\":"<<mode<<",\"iteration\":"<<it<<",\"old\":"<<old<<",\"new\":"<<now<<",\"f\":"<<f<<",\"g\":"<<g<<",\"u\":"<<u<<",\"v\":"<<v<<",\"free_truths\":[";
      for(int j=n;j<n+r;++j)std::cout<<(j==n?"":",")<<b[j];
      std::cout<<"],\"prefix_gate_masks\":[";
      for(int j=0;j<r;++j)std::cout<<(j?",":"")<<"["<<gates[j].first<<","<<gates[j].second<<"]";
      std::cout<<"]}"<<std::endl;return 0;
    }
  }
  std::cout<<"{\"found\":false,\"n\":"<<n<<",\"r\":"<<r<<",\"mode\":"<<mode<<",\"checked\":"<<tries<<",\"max_num\":"<<maxNum<<",\"max_den\":"<<maxDen<<"}"<<std::endl;
}
