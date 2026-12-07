// Exact six-variable audit of adjacent lambda=0 terminal one-new gates.
// Reuses only the elementary truth-table Gaussian elimination and leaf checker.
#define main zero_new_audit_main
#include "rank16_structure_zero_new_audit.cpp"
#undef main
uint64_t adjacent_dispensable=0;
bool adjacent_trees(const std::array<U,4>&g,U q,unsigned um,unsigned vm,unsigned gm,unsigned wm,unsigned lm,unsigned holes,unsigned hole,const std::array<unsigned,2>&N,const std::array<U,6>&x,const std::array<U,32>&lin){
 U one=~U(0),W=lin[wm],L=lin[lm],c=x[4],d=x[5];std::array<U,2>Q{x[0]&x[1],x[2]&x[3]},K{},M{};unsigned source=0,common=0;
 if(holes){source=hole;common=(um>>source&1)|((vm>>source&1)<<1);}
 else for(unsigned i=0;i<2;++i)if(((um|vm)>>i)&1){source=i;common=(um>>i&1)|((vm>>i&1)<<1);}
 if(!holes&&!common){for(unsigned decmask=0;decmask<16;++decmask){U dec=0;for(unsigned i=0;i<4;++i)if(decmask>>i&1)dec^=g[i];if(!leaf(one,{Q[0],Q[1],c&W,d&L},q,dec,0,x))return false;}return true;}
 U partner=((common&1)?W:0)^((common&2)?L:0);unsigned km=((common&1)?wm:0)^((common&2)?lm:0);
 for(unsigned i=0;i<2;++i){unsigned pair=(km>>(2*i))&3;K[i]=((pair&1)?x[2*i]:0)^((pair&2)?x[2*i+1]:0)^((pair==3)?one:0);M[i]=pair==1?x[2*i+1]:x[2*i];if(pair&&(K[i]&M[i])!=Q[i])return false;}
 U first=K[source];bool nofirst=false;
 if(holes){first=partner^((gm>>source&1)?one:0);for(unsigned j=source+1;j<2;++j)first^=K[j];if(g[source]&first){std::cout<<"FAIL adjacent annihilator\n";return false;}if(!first){++adjacent_dispensable;return true;}}
 else nofirst=!first;
 unsigned late=3u&~((1u<<(source+1))-1);U low=nofirst?one:~first;
 for(unsigned decmask=0;decmask<16;++decmask){U dec=0;for(unsigned i=0;i<4;++i)if(decmask>>i&1)dec^=g[i];unsigned I=decmask&late,J=I^late;bool eta=decmask>>2&1,theta=decmask>>3&1;
  if(!nofirst){std::vector<U>refs;for(unsigned i=0;i<source;++i)refs.push_back(Q[i]);if(holes){for(unsigned i=source+1;i<2;++i)refs.push_back(Q[i]);refs.push_back(c&W);refs.push_back(d&L);}else{U H=M[source];for(unsigned i=source+1;i<2;++i){unsigned pair=(km>>(2*i))&3;refs.push_back((x[2*i]^((pair&2)?H:0))&(x[2*i+1]^((pair&1)?H:0)));}refs.push_back((c^((common&1)?H:0))&W);refs.push_back((d^((common&2)?H:0))&L);}if(!leaf(first,refs,q,dec,1,x))return false;}
  auto natural=[&](){std::vector<U>refs;for(unsigned i=0;i<2;++i)if(nofirst||i!=source)refs.push_back(Q[i]);refs.push_back(c&W);refs.push_back(d&L);return leaf(low,refs,q,dec,nofirst?0:1,x);};
  unsigned early=source+(nofirst?1:0),A=0,B=0;U selector=0,extra=0,absorb=0;bool unequal=common==3&&(eta!=theta);
  if(unequal){selector=eta?W:L;for(unsigned i=0;i<2;++i)if(I>>i&1)selector^=K[i];if(!(low&selector)||!(low&~selector)){std::cout<<"FAIL adjacent selector independence\n";return false;}}
  else{bool endbit=common==1?eta:common==2?theta:eta;A=endbit?J:I;B=late^A;for(unsigned i=0;i<2;++i)if(A>>i&1)selector^=K[i];if(!selector||selector==one){if(!natural())return false;continue;}if(common==1){extra=d&L;absorb=c;}else if(common==2){extra=c&W;absorb=d;}else{extra=(c^d)&W;absorb=d;}}
  std::vector<U>refs;for(unsigned i=0;i<early;++i)refs.push_back(Q[i]);
  if(unequal){for(unsigned i=0;i<2;++i)if(late>>i&1){U shift=(I>>i&1)?(eta?c:d):(eta?d:c);refs.push_back(K[i]?(K[i]&(M[i]^shift)):Q[i]);}}
  else{unsigned pivot=0;while(!(A>>pivot&1)||!K[pivot])++pivot;for(unsigned i=0;i<2;++i)if(A>>i&1){if(!K[i])refs.push_back(Q[i]);else if(i!=pivot)refs.push_back(K[i]&(M[i]^M[pivot]));}for(unsigned i=0;i<2;++i)if(B>>i&1)refs.push_back(K[i]?(K[i]&(M[i]^absorb)):Q[i]);refs.push_back(extra);}
  for(unsigned value=0;value<2;++value){U mask=low&(value?selector:~selector);unsigned depth=nofirst?1:2;if(__builtin_popcountll(mask)!=(64u>>depth)){std::cout<<"FAIL adjacent leaf codimension\n";return false;}if(!leaf(mask,refs,q,dec,depth,x))return false;}
 }
 return true;
}
int main(){std::array<U,6>x{};U high=0;for(unsigned z=0;z<64;++z){for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=U(1)<<z;if(__builtin_popcount(z)>=3)high|=U(1)<<z;}std::array<U,32>lin{};for(unsigned m=0;m<32;++m){if(m&16)lin[m]=~U(0);for(unsigned i=0;i<4;++i)if(m>>i&1)lin[m]^=x[i];}
 uint64_t circuits=0,outputs=0,present=0,missing=0;for(unsigned feedback=0;feedback<4;++feedback){std::array<U,4>g{};g[0]=x[0]&x[1];g[1]=(x[2]^((feedback&1)?g[0]:0))&(x[3]^((feedback&2)?g[0]:0));std::array<unsigned,2>N{feedback<<2,0};std::array<U,4>paid{0,g[0],g[1],g[0]^g[1]};
 for(unsigned u=0;u<4;++u)for(unsigned v=0;v<4;++v)for(unsigned w=0;w<32;++w)for(unsigned l=0;l<32;++l){++circuits;g[2]=(x[4]^paid[u])&lin[w];g[3]=(x[5]^paid[v])&lin[l];for(unsigned gamma=0;gamma<4;++gamma){U q=g[2]^g[3]^paid[gamma],f=anf(q);if((f&high)||rank(f)!=6)continue;++outputs;U f0=anf(q^(x[4]&lin[w])^(x[5]&lin[l]));unsigned holes=0,hole=0;for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){bool edge=f0>>((1u<<i)|(1u<<j))&1;if(i/2!=j/2&&edge){std::cout<<"FAIL adjacent old offblock\n";return 1;}if(i%2==0&&j==i+1&&!edge){++holes;hole=i/2;}}if(holes>1)return 2;
 if(!holes){++present;unsigned chi=0,common=0;for(unsigned i=0;i<2;++i){unsigned wi=(w>>(2*i))&3,li=(l>>(2*i))&3;chi^=((wi&1)&(li>>1))^((wi>>1)&(li&1));unsigned cc=(u>>i&1)|((v>>i&1)<<1);if(cc&&common&&cc!=common){std::cout<<"FAIL adjacent parallel\n";return 1;}if(cc)common=cc;}if(!chi)return 3;}
 else{++missing;for(unsigned i=0;i<2;++i)if(i!=hole&&((u|v)>>i&1))return 4;unsigned wh=(w>>(2*hole))&3,lh=(l>>(2*hole))&3;if(!wh||!lh||wh==lh)return 5;}
 if(!adjacent_trees(g,q,u,v,gamma,w,l,holes,hole,N,x,lin)){std::cout<<"feedback,u,v,w,l,gamma="<<feedback<<","<<u<<","<<v<<","<<w<<","<<l<<","<<gamma<<" holes,hole="<<holes<<","<<hole<<"\n";return 1;}
 }} }
 std::cout<<"circuits="<<circuits<<" nonsingular_quadratic_outputs="<<outputs<<" all_present="<<present<<" one_hole="<<missing<<"\nchecked_decoder_leaves="<<checked_leaves<<" dispensable_outputs="<<adjacent_dispensable<<"\nPASS: adjacent lambda-zero classification, reference full-XOR, decoder spans, budgets, and codimensions.\n";
}
