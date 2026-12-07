// Independent exhaustive three-block audit of the terminal-zero coefficient
// reduction. This is finite evidence, not a proof of the eight-block result.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
constexpr int r=3,n=6;
constexpr U ALL=~U(0);
U X[n],D[r];
U anf(U v){ for(int i=0;i<n;i++){U m=0;for(int x=0;x<64;x++)if(x&(1<<i))m|=U(1)<<x;v^=(v<<(1<<i))&m;}return v; }
int rank(std::array<unsigned,n> rows){int k=0;for(int j=0;j<n;j++){int p=k;while(p<n&&!(rows[p]>>j&1))p++;if(p==n)continue;std::swap(rows[p],rows[k]);for(int i=0;i<n;i++)if(i!=k&&(rows[i]>>j&1))rows[i]^=rows[k];k++;}return k;}
U lin(unsigned a){U z=0;for(int j=0;j<n;j++)if(a>>j&1)z^=X[j];return z;}
int dot(unsigned a,unsigned b){return __builtin_parity(a&b);}
unsigned long long leaf_checks=0;
bool span(U value,std::vector<U> rows){U piv[64]={};for(U x:rows){while(x){int p=63-__builtin_clzll(x);if(piv[p])x^=piv[p];else{piv[p]=x;break;}}}while(value){int p=63-__builtin_clzll(value);if(!piv[p])return false;value^=piv[p];}return true;}
void checkleaf(U mask,std::vector<U> refs,U q,U decoder,int depth){
 assert(__builtin_popcountll(mask)==(64>>depth));assert(refs.size()+5<=unsigned(depth==0?9:depth==1?8:6));
 std::vector<U> raw{mask};for(U x:X)raw.push_back(x&mask);U sum=0;for(U ref:refs)sum^=ref;assert(span((q^sum)&mask,raw));for(U ref:refs)raw.push_back(ref&mask);assert(span(decoder&mask,raw));leaf_checks++;
}
void selector(U mask,int depth,int first,std::array<U,r> K,std::array<U,r> M,std::vector<U> keep,U absorb,U ab,U q,U decoder,int dec,bool eta){
 std::vector<int>A,B;U cut=0;for(int j=first;j<r;j++){if(bool(dec>>j&1)!=eta){A.push_back(j);cut^=K[j];}else B.push_back(j);}
 if(cut==0||cut==ALL){for(int j=first;j<r;j++)keep.push_back(D[j]);keep.push_back(ab);checkleaf(mask,keep,q,decoder,depth);return;}
 int pivot=-1;for(int j:A)if(K[j]){pivot=j;break;}assert(pivot>=0);
 for(int eps=0;eps<2;eps++){auto refs=keep;for(int j:A){if(!K[j])refs.push_back(D[j]);else if(j!=pivot)refs.push_back(K[j]&(M[j]^M[pivot]));}for(int j:B)refs.push_back(K[j]?(K[j]&(M[j]^absorb)):D[j]);checkleaf(mask&(eps?cut:~cut),refs,q,decoder,depth+1);}
}
int main(){
 for(int j=0;j<n;j++)for(int x=0;x<64;x++)if(x>>j&1)X[j]|=U(1)<<x;
 for(int j=0;j<r;j++)D[j]=X[2*j]&X[2*j+1];
 U high=0;for(int m=0;m<64;m++)if(__builtin_popcount((unsigned)m)>2)high|=U(1)<<m;
 unsigned long long pairs=0,accepted=0,all_blocks=0,one_hole=0,active=0;
 for(unsigned chart=0;chart<64;chart++){
  unsigned N[r]={};int bit=0;for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)for(int z=0;z<2;z++)if(chart>>bit++&1)N[i]|=1u<<(2*j+z);
  U g[r];for(int j=0;j<r;j++){U u=X[2*j],v=X[2*j+1];for(int i=0;i<j;i++){if(N[i]>>(2*j)&1)u^=g[i];if(N[i]>>(2*j+1)&1)v^=g[i];}g[j]=u&v;}
  U gs[8]={},forms[512],polys[8];for(int c=0;c<8;c++){for(int i=0;i<r;i++)if(c>>i&1)gs[c]^=g[i];polys[c]=anf(gs[c]);}
  for(int c=0;c<512;c++)forms[c]=lin(c&63)^gs[c>>6];
  for(int u=0;u<512;u++)for(int v=u;v<512;v++){
   pairs++;U w=forms[u]&forms[v],wp=anf(w);unsigned a=u&63,b=v&63,alpha=u>>6,beta=v>>6;
   for(int gamma=0;gamma<8;gamma++){
    U p=wp^polys[gamma];if(p&high)continue;
    std::array<unsigned,n> F{};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(p>>( (1<<i)|(1<<j))&1){F[i]^=1u<<j;F[j]^=1u<<i;}
    if(rank(F)!=n)continue;accepted++;
    bool before=false;for(int c=0;c<8;c++){U z=p^polys[c];if(!(z&high)){bool q=false;for(int m=0;m<64;m++)if(__builtin_popcount((unsigned)m)==2&&(z>>m&1))q=true;if(!q)before=true;}}
    if(!before)active++;
    std::array<unsigned,n> E=F;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(((a>>i&1)&&(b>>j&1))^((b>>i&1)&&(a>>j&1)))E[i]^=1u<<j;
    int holes=0,h=-1;unsigned delta=0;for(int i=0;i<r;i++){bool d=E[2*i]>>(2*i+1)&1;if(d)delta|=1u<<i;else{holes++;h=i;}assert(E[2*i]==(d?(1u<<(2*i+1)):0));assert(E[2*i+1]==(d?(1u<<(2*i)):0));}assert(holes<=1);
    unsigned ap=alpha,bp=beta;for(int i=0;i<r;i++){if(dot(a,N[i]))ap^=1u<<i;if(dot(b,N[i]))bp^=1u<<i;unsigned c=0;for(int j=0;j<r;j++)if(delta>>j&1){if(N[i]>>(2*j)&1)c^=1u<<(2*j+1);if(N[i]>>(2*j+1)&1)c^=1u<<(2*j);}if(alpha>>i&1)c^=b;if(beta>>i&1)c^=a;assert(!(c&~(3u<<(2*i))));}
    for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)assert(!(((ap>>i&1)&(beta>>j&1))^((bp>>i&1)&(alpha>>j&1))));
    if(!holes){
     all_blocks++;for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)assert(!(((alpha>>i&1)&(beta>>j&1))^((beta>>i&1)&(alpha>>j&1))));
     unsigned aa=a,bb=b,al=alpha,be=beta;
     if(!al){std::swap(aa,bb);std::swap(al,be);}else if(al==be){bb^=aa;be^=al;}
     assert(!be);
     if(!al){for(int j=0;j<r;j++)assert(g[j]==D[j]);std::vector<U> refs{D[0],D[1],D[2],lin(aa)&lin(bb)};for(int dec=0;dec<16;dec++)checkleaf(ALL,refs,w^gs[gamma],gs[dec&7]^((dec&8)?w:0),0);continue;}
     int m=31-__builtin_clz(al);U H0=gs[al&((1u<<m)-1)],K[r];
     for(int j=0;j<r;j++)K[j]=((bb>>(2*j)&1)?X[2*j]:0)^((bb>>(2*j+1)&1)?X[2*j+1]:0)^(((bb>>(2*j)&3)==3)?ALL:0);
     U H=D[m]^((ALL^K[m])&H0);for(int j=0;j<m;j++)assert(g[j]==D[j]);assert(g[m]==(D[m]^(K[m]&H0)));for(int j=m+1;j<r;j++)assert(g[j]==(D[j]^(K[j]&H)));assert(gs[al]==H);
     std::array<U,r> KK,MM;for(int j=0;j<r;j++){KK[j]=K[j];MM[j]=(bb>>(2*j)&3)==1?X[2*j+1]:X[2*j];}
     for(int dec=0;dec<16;dec++){U target=w^gs[gamma],decoder=gs[dec&7]^((dec&8)?w:0);std::vector<U> keep;for(int j=0;j<m;j++)keep.push_back(D[j]);
      if(K[m]){auto refs=keep;for(int j=m+1;j<r;j++)refs.push_back(g[j]);refs.push_back((lin(aa)^H)&lin(bb));checkleaf(K[m],refs,target,decoder,1);selector(~K[m],1,m+1,KK,MM,keep,lin(aa),lin(aa)&lin(bb),target,decoder,dec,dec&8);}
      else{keep.push_back(D[m]);selector(ALL,0,m+1,KK,MM,keep,lin(aa),lin(aa)&lin(bb),target,decoder,dec,dec&8);}
     }
    }else{
     one_hole++;assert(!(alpha&~(1u<<h)));assert(!(beta&~(1u<<h)));unsigned aa=alpha>>h&1,bb=beta>>h&1;U Kfinal=(aa?lin(b):0)^(bb?lin(a):0)^((aa&&bb)?ALL:0);U L=(gamma>>h&1)?ALL:0;L^=Kfinal;
     for(int j=0;j<h;j++)assert(g[j]==D[j]);for(int j=h+1;j<r;j++){unsigned cc=(aa?b:0)^(bb?a:0);U Kj=((cc>>(2*j)&1)?X[2*j]:0)^((cc>>(2*j+1)&1)?X[2*j+1]:0)^(((cc>>(2*j)&3)==3)?ALL:0);assert(g[j]==(D[j]^(g[h]&Kj)));L^=Kj;assert(gamma>>j&1);}
     assert((g[h]&L)==0);
     if(!L)assert(!alpha&&!beta&&!(gamma>>h&1));
     else{
      std::array<U,r> KK{},MM{};unsigned cc=(aa?b:0)^(bb?a:0);for(int j=h+1;j<r;j++){KK[j]=((cc>>(2*j)&1)?X[2*j]:0)^((cc>>(2*j+1)&1)?X[2*j+1]:0)^(((cc>>(2*j)&3)==3)?ALL:0);MM[j]=(cc>>(2*j)&3)==1?X[2*j+1]:X[2*j];}
      U absorb=aa?lin(a):lin(b);for(int dec=0;dec<16;dec++){U target=w^gs[gamma],decoder=gs[dec&7]^((dec&8)?w:0);std::vector<U> keep,refs;for(int j=0;j<h;j++)keep.push_back(D[j]);for(int j=0;j<r;j++)if(j!=h)refs.push_back(D[j]);refs.push_back(lin(a)&lin(b));checkleaf(L,refs,target,decoder,1);selector(~L,1,h+1,KK,MM,keep,absorb,lin(a)&lin(b),target,decoder,dec,dec&8);}
     }
    }
   }
  }
 }
 std::cout<<"{\"charts\":64,\"operand_pairs\":"<<pairs<<",\"nonsingular_scalar_cases\":"<<accepted<<",\"first_target_at_four\":"<<active<<",\"all_diagonal_blocks\":"<<all_blocks<<",\"one_missing_block\":"<<one_hole<<",\"decoder_leaf_checks\":"<<leaf_checks<<",\"all_checks_passed\":true,\"universal_classification_proved\":false}\n";
}
