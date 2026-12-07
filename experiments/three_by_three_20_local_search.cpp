// Complete depth-one 3-to-2 replacement test around the supplied 21-gate seed.
// Each retained-18-plus-target envelope has dimension20 when replacement is
// possible by the quotient-dimension test. Enumerate all its2^20 forms exactly.
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
struct Term {uint32_t u,v,w;};
using Mat=std::array<uint32_t,18>;
Mat add(Mat a,const Mat&b){for(int i=0;i<18;++i)a[i]^=b[i];return a;}
Mat quad(uint32_t u,uint32_t v){Mat a{};for(int i=0;i<18;++i)a[i]=((u>>i&1)?v:0)^((v>>i&1)?u:0);return a;}
int pivot(const Mat&a){for(int i=17;i>=0;--i)if(a[i])return 18*i+31-__builtin_clz(a[i]);return -1;}
struct Linear {
  std::array<Mat,324> rows{};std::array<uint32_t,324> labels{};int dim=0;
  std::pair<Mat,uint32_t> reduce(Mat a,uint32_t w=0) const {
    for(int p=pivot(a);p>=0;p=pivot(a)) {
      if(!rows[p][p/18])break;a=add(a,rows[p]);w^=labels[p];
    }
    return {a,w};
  }
  bool insert(Mat a,uint32_t label){auto r=reduce(a,label);int p=pivot(r.first);if(p<0)return false;
    rows[p]=r.first;labels[p]=r.second;++dim;return true;}
};
bool decomposable(const Mat&a,uint32_t&u,uint32_t&v){
  int i=0;while(i<18&&!a[i])++i;if(i==18)return false;
  int j=__builtin_ctz(a[i]);u=a[j];v=a[i];
  for(int k=0;k<18;++k)if(a[k]!=(((u>>k&1)?v:0)^((v>>k&1)?u:0)))return false;
  return true;
}
int rank3(uint32_t a,uint32_t b,uint32_t c){if(!a||!b||!c)return 0;if(a==b||a==c||b==c)return 2;return (a^b^c)?3:2;}
int main(int argc,char**argv){
  if(argc!=3){std::cerr<<"seed-text receipt-json\n";return 2;}
  std::ifstream in(argv[1]);std::vector<Term> seed;Term t;while(in>>t.u>>t.v>>t.w)seed.push_back(t);assert(seed.size()==21);
  std::array<Mat,9> target{};for(auto m:seed)for(int i=0;i<9;++i)if(m.w>>i&1)target[i]=add(target[i],quad(m.u,m.v));
  Linear original;for(int i=0;i<21;++i)assert(original.insert(quad(seed[i].u,seed[i].v),1<<i));
  std::ofstream out(argv[2]);out<<"{\"gate_dimension\":21,\"tested_triples\":[";bool comma=false;int found=0,tested=0;
  for(int x=0;x<21;++x)for(int y=x+1;y<21;++y)for(int z=y+1;z<21;++z){
    if(rank3(seed[x].w,seed[y].w,seed[z].w)>2)continue;++tested;
    Linear space;std::vector<Mat> basis;std::vector<Term> fixed;
    for(int i=0;i<21;++i)if(i!=x&&i!=y&&i!=z){auto q=quad(seed[i].u,seed[i].v);space.insert(q,0);basis.push_back(q);fixed.push_back(seed[i]);}
    for(auto q:target)if(space.insert(q,0))basis.push_back(q);assert(basis.size()==20);
    Mat q{};int last=0;std::array<uint64_t,4> counts{};std::array<Term,4> witness{};
    for(int n=1;n<(1<<20);++n){int gray=n^(n>>1),changed=gray^last;last=gray;
      q=add(q,basis[__builtin_ctz(unsigned(changed))]);int coset=gray>>18;if(!coset)continue;
      uint32_t u,v;if(decomposable(q,u,v)){++counts[coset];witness[coset]={u,v,0};}
    }
    int nonzero=0;for(int k=1;k<4;++k)nonzero+=bool(counts[k]);
    if(comma)out<<',';comma=true;out<<"{\"removed\":["<<x<<','<<y<<','<<z<<"],\"nonzero_coset_points\":["<<counts[1]<<','<<counts[2]<<','<<counts[3]<<"]}";
    std::cout<<x<<','<<y<<','<<z<<" cosets="<<counts[1]<<','<<counts[2]<<','<<counts[3]<<"\n";
    if(nonzero>=2){
      ++found;std::vector<Term> gates=fixed;for(int k=1;k<4&&gates.size()<20;++k)if(counts[k])gates.push_back(witness[k]);
      Linear decode;for(int i=0;i<20;++i){gates[i].w=0;assert(decode.insert(quad(gates[i].u,gates[i].v),1<<i));}
      for(int j=0;j<9;++j){auto r=decode.reduce(target[j]);assert(pivot(r.first)<0);for(int i=0;i<20;++i)if(r.second>>i&1)gates[i].w|=1<<j;}
      std::ofstream hit(std::string(argv[2])+".hit.json");hit<<"{\"best_gate_count\":20,\"gates\":[";
      std::array<uint32_t,9> affine{};for(int i=0;i<20;++i){if(i)hit<<',';auto m=gates[i];hit<<'['<<m.u<<','<<m.v<<','<<m.w<<']';for(int j=0;j<9;++j)if(m.w>>j&1)affine[j]^=m.u&m.v;}
      hit<<"],\"output_affine_masks\":[";for(int j=0;j<9;++j){if(j)hit<<',';hit<<affine[j];}hit<<"]}\n";
    }
  }
  out<<"],\"eligible_triples\":"<<tested<<",\"successful_triples\":"<<found<<",\"forms_per_envelope\":1048576}\n";
}
