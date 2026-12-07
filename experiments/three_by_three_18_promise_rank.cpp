// Exact small-domain audit of a candidate promise-rank invariant.
// Domain S = {x : x0*x1=0}; constants and XOR are free.
// Enumerates all two-AND scalar circuits, including nonlinear gate reuse,
// modulo affine readouts. NOT a 3x3 lower-bound proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint64_t;
int rank(std::array<unsigned,6> a,int n){int r=0;for(int p=0;p<n;++p){int j=r;while(j<n&&!(a[j]>>p&1))++j;if(j==n)continue;std::swap(a[j],a[r]);for(int i=0;i<n;++i)if(i!=r&&(a[i]>>p&1))a[i]^=a[r];++r;}return r;}
int main(){constexpr int n=6;U dom=0;std::array<U,n>x{};for(int z=0;z<(1<<n);++z)if((z&3)!=3){dom|=U(1)<<z;for(int i=0;i<n;++i)if(z>>i&1)x[i]|=U(1)<<z;}
 auto normalize=[&](U f){bool c=f&1;if(c)f^=dom;for(int i=0;i<n;++i)if(f>>(1<<i)&1)f^=x[i];return f;};
 std::vector<std::pair<int,int>> pairs;std::vector<U> terms;for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(i||j!=1){pairs.push_back({i,j});terms.push_back(x[i]&x[j]);}
 std::unordered_map<U,int> qrank;std::unordered_map<U,unsigned> qmask;for(unsigned m=0;m<(1u<<terms.size());++m){U f=0;std::array<unsigned,n>a{};for(int i=0;i<int(terms.size());++i)if(m>>i&1){f^=terms[i];auto [s,t]=pairs[i];a[s]^=1<<t;a[t]^=1<<s;}int r=rank(a,n);a[0]^=2;a[1]^=1;r=std::min(r,rank(a,n));assert(!qrank.count(f));qrank[f]=r;qmask[f]=m;}
 std::array<U,1<<n> lin{};for(int m=0;m<(1<<n);++m)for(int i=0;i<n;++i)if(m>>i&1)lin[m]^=x[i];
 struct First{U f;int u,v;};std::vector<First> first;std::unordered_set<U> seen;for(int u=1;u<(1<<n);++u)for(int v=1;v<u;++v){U f=normalize(lin[u]&lin[v]);if(f&&seen.insert(f).second)first.push_back({f,u,v});}
 std::unordered_set<U> reached;long circuits=0,quad=0,nonlinear=0;for(auto g:first){std::array<U,1<<(n+1)> sig{};for(int m=0;m<(1<<(n+1));++m)sig[m]=lin[m&((1<<n)-1)]^((m>>n)?g.f:0);for(int u=1;u<(1<<(n+1));++u)for(int v=1;v<u;++v){if((u^v)>u || v>(u^v))continue; // exactly one basis per operand plane
 ++circuits;U h=normalize(sig[u]&sig[v]);for(int c=0;c<2;++c){U out=h^(c?g.f:0);auto it=qrank.find(out);if(it==qrank.end())continue;++quad;if((u|v)>>n)++nonlinear;reached.insert(out);if(it->second>4){std::cout<<"COUNTEREXAMPLE first="<<g.u<<","<<g.v<<" second="<<u<<","<<v<<" output_first="<<c<<" min_completion_rank="<<it->second<<" qmask="<<qmask[out]<<"\n";return 1;}}}}
 int rank6=0,covered=0;for(auto [f,r]:qrank){rank6+=r==6;covered+=r<=4&&reached.count(f);}
 std::cout<<"n="<<n<<" promise_points="<<__builtin_popcountll(dom)<<" first_gate_classes="<<first.size()<<" second_operand_planes="<<circuits<<" quadratic_readouts="<<quad<<" nonlinear_reuse_readouts="<<nonlinear<<" quadratic_classes="<<qrank.size()<<" rank6_classes="<<rank6<<" reached_classes="<<reached.size()<<" lowrank_covered="<<covered<<" rank_invariant_counterexamples=0\n";
}
