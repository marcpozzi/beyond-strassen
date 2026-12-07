// Finite depth-one full-oracle matrix-vector screen; no arbitrary-depth claim.
#include <array>
#include <iostream>
#include <vector>
struct Term{int w,t,tensor;std::vector<int>directions;};
std::vector<Term>terms;std::vector<int>sel,best;long long tested,zero;int maxrank;
int outer(int a,int b){int x=0;for(int i=0;i<3;++i)if(a>>i&1)x^=b<<(3*i);return x;}
int rank(){std::array<int,9>rows{};int rank=0;for(int idx:sel)for(int x:terms[idx].directions){for(int i=8;i>=0;--i)if(x>>i&1){if(rows[i])x^=rows[i];else{rows[i]=x;++rank;break;}}}return rank;}
void enumerate(int left,int start,int x){if(!left){++tested;if(x)return;++zero;int r=rank();if(r>maxrank){maxrank=r;best=sel;}return;}for(int i=start;i<int(terms.size());++i){sel.push_back(i);enumerate(left-1,i,x^terms[i].tensor);sel.pop_back();}}
int main(){for(int w=1;w<8;++w)for(int t=1;t<8;++t){Term a{w,t,outer(w,t),{}};for(int u=1;u<8;++u)if(!__builtin_parity(unsigned(u&t)))a.directions.push_back(outer(w,u));terms.push_back(a);}for(int q=0;q<=5;++q){tested=zero=maxrank=0;best.clear();enumerate(q,0,0);std::cout<<"q="<<q<<" multisets="<<tested<<" cancel="<<zero<<" max_rank="<<maxrank<<" rank_plus_remaining="<<maxrank+5-q<<" witness=";for(int i:best)std::cout<<"("<<terms[i].w<<","<<terms[i].t<<")";std::cout<<"\n";}}
