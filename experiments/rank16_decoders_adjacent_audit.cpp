// Exhaustive two-old-block adjacent-one/one audit, lambda=0.
#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
#include <iostream>
using U=uint64_t;constexpr int n=6,r=2;constexpr U ALL=~U(0);U X[n],D[r];
U anf(U v){for(int i=0;i<n;i++){U m=0;for(int x=0;x<64;x++)if(x>>i&1)m|=U(1)<<x;v^=(v<<(1<<i))&m;}return v;}
U lin(unsigned a){U z=0;for(int i=0;i<n;i++)if(a>>i&1)z^=X[i];return z;}
int dot(unsigned a,unsigned b){return __builtin_parity(a&b);}
int rank(std::array<unsigned,n> a){int k=0;for(int j=0;j<n;j++){int p=k;while(p<n&&!(a[p]>>j&1))p++;if(p==n)continue;std::swap(a[p],a[k]);for(int i=0;i<n;i++)if(i!=k&&(a[i]>>j&1))a[i]^=a[k];k++;}return k;}
bool span(U x,std::vector<U> rows){U p[64]={};for(U z:rows)while(z){int k=63-__builtin_clzll(z);if(p[k])z^=p[k];else{p[k]=z;break;}}while(x){int k=63-__builtin_clzll(x);if(!p[k])return false;x^=p[k];}return true;}
unsigned long long leaves=0,unused=0;
void leaf(U mask,std::vector<U> refs,U q,U decoder,int depth){assert(__builtin_popcountll(mask)==(64>>depth));assert(refs.size()+5<=unsigned(depth==0?9:depth==1?8:6));std::vector<U> raw{mask};for(U x:X)raw.push_back(x&mask);U sum=0;for(U x:refs)sum^=x;assert(span((q^sum)&mask,raw));for(U x:refs)raw.push_back(x&mask);assert(span(decoder&mask,raw));leaves++;}
void low(U mask,int depth,int first,std::vector<U> keep,std::array<U,r>K,std::array<U,r>M,U W,U L,bool va,bool vb,U q,U decoder,int dec){
 bool eta=dec>>2&1,theta=dec>>3&1;U KI=0;for(int i=first;i<r;i++)if(dec>>i&1)KI^=K[i];
 U c=X[4],d=X[5],cw=c&W,dl=d&L;
 if(va&&vb&&eta!=theta){U cut=KI^(eta?W:L);assert(cut&&cut!=ALL);for(int eps=0;eps<2;eps++){auto refs=keep;for(int i=first;i<r;i++){U partner=((dec>>i&1)==eta)?c:d;refs.push_back(K[i]?(K[i]&(M[i]^partner)):D[i]);}leaf(mask&(eps?cut:~cut),refs,q,decoder,depth+1);}return;}
 bool bit=va?(vb?eta:eta):theta;std::vector<int>A,B;U cut=0;for(int i=first;i<r;i++){if(bool(dec>>i&1)!=bit){A.push_back(i);cut^=K[i];}else B.push_back(i);}
 if(!cut||cut==ALL){for(int i=first;i<r;i++)keep.push_back(D[i]);keep.push_back(cw);keep.push_back(dl);leaf(mask,keep,q,decoder,depth);return;}
 int pivot=-1;for(int i:A)if(K[i]){pivot=i;break;}assert(pivot>=0);
 U absorb=va?(vb?d:c):d;U extra=(va&&vb)?((c^d)&W):(va?dl:cw);
 for(int eps=0;eps<2;eps++){auto refs=keep;for(int i:A){if(!K[i])refs.push_back(D[i]);else if(i!=pivot)refs.push_back(K[i]&(M[i]^M[pivot]));}for(int i:B)refs.push_back(K[i]?(K[i]&(M[i]^absorb)):D[i]);refs.push_back(extra);leaf(mask&(eps?cut:~cut),refs,q,decoder,depth+1);}
}
int main(){for(int i=0;i<n;i++)for(int x=0;x<64;x++)if(x>>i&1)X[i]|=U(1)<<x;for(int i=0;i<r;i++)D[i]=X[2*i]&X[2*i+1];U high=0;for(int x=0;x<64;x++)if(__builtin_popcount((unsigned)x)>2)high|=U(1)<<x;unsigned long long all=0,ok=0,present=0,hole=0;
 for(unsigned chart=0;chart<4;chart++){unsigned N[2]={chart<<2,0};U g[2]={D[0],(X[2]^((chart&1)?D[0]:0))&(X[3]^((chart&2)?D[0]:0))};U gs[4]={0,g[0],g[1],g[0]^g[1]};
 for(unsigned w=0;w<32;w++)for(unsigned l=0;l<32;l++)if((w&15)&&(l&15)&&((w^l)&15))for(unsigned al=0;al<4;al++)for(unsigned be=0;be<4;be++){
  U W=lin(w&15)^((w&16)?ALL:0),L=lin(l&15)^((l&16)?ALL:0),h=(X[4]^gs[al])&W,j=(X[5]^gs[be])&L;
  for(int gamma=0;gamma<4;gamma++){all++;U q=h^j^gs[gamma],p=anf(q);if(p&high)continue;std::array<unsigned,n>F{};for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(p>>((1<<a)|(1<<b))&1){F[a]^=1u<<b;F[b]^=1u<<a;}if(rank(F)!=n)continue;ok++;
   unsigned delta=0;int holes=0,hh=-1;for(int i=0;i<r;i++){bool v=F[2*i]>>(2*i+1)&1;unsigned expected=(v?(1u<<(2*i+1)):0)|((w>>(2*i)&1)?16:0)|((l>>(2*i)&1)?32:0);assert(F[2*i]==expected);expected=(v?(1u<<(2*i)):0)|((w>>(2*i+1)&1)?16:0)|((l>>(2*i+1)&1)?32:0);assert(F[2*i+1]==expected);if(v)delta|=1u<<i;else{holes++;hh=i;}}assert(holes<=1);
   for(int i=0;i<r;i++){unsigned z=((al>>i&1)?(w&15):0)^((be>>i&1)?(l&15):0);for(int t=0;t<r;t++)if(delta>>t&1){if(N[i]>>(2*t)&1)z^=1u<<(2*t+1);if(N[i]>>(2*t+1)&1)z^=1u<<(2*t);}assert(!(z&~(3u<<(2*i))));}assert(!(((al>>1&1)*dot(w,N[0]))^((be>>1&1)*dot(l,N[0]))));
   if(!holes){present++;assert(!((al&1)*(be>>1&1)^((be&1)*(al>>1&1))));}else{hole++;assert(!(al&~(1u<<hh)));assert(!(be&~(1u<<hh)));}
   bool va=bool(al),vb=bool(be);unsigned helper=al?al:be;unsigned kmask=(va?w:0)^(vb?l:0);std::array<U,r>K{},M{};for(int i=0;i<r;i++){unsigned b=kmask>>(2*i)&3;K[i]=((b&1)?X[2*i]:0)^((b&2)?X[2*i+1]:0)^((b==3)?ALL:0);M[i]=b==1?X[2*i+1]:X[2*i];}
   if(!holes&&!helper){for(int dec=0;dec<16;dec++)leaf(ALL,{D[0],D[1],X[4]&W,X[5]&L},q,gs[dec&3]^((dec&4)?h:0)^((dec&8)?j:0),0);continue;}
   int src=holes?hh:(31-__builtin_clz(helper));U firstcut;
   if(holes){firstcut=(gamma>>src&1)?ALL:0;firstcut^=(va?W:0)^(vb?L:0);for(int i=src+1;i<r;i++)firstcut^=K[i];assert(!(g[src]&firstcut));if(!firstcut){assert(!helper);unused++;continue;}}
   else firstcut=K[src];
   for(int dec=0;dec<16;dec++){U decoder=gs[dec&3]^((dec&4)?h:0)^((dec&8)?j:0);std::vector<U>keep;for(int i=0;i<src;i++)keep.push_back(D[i]);
    if(firstcut){auto refs=keep;for(int i=src+1;i<r;i++)refs.push_back(holes?D[i]:g[i]);refs.push_back(holes?(X[4]&W):h);refs.push_back(holes?(X[5]&L):j);leaf(firstcut,refs,q,decoder,1);low(~firstcut,1,src+1,keep,K,M,W,L,va,vb,q,decoder,dec);}
    else{assert(!holes);keep.push_back(D[src]);low(ALL,0,src+1,keep,K,M,W,L,va,vb,q,decoder,dec);}
   }
  }
 }}
 std::cout<<"{\"cases\":"<<all<<",\"nonsingular_quadratic_cases\":"<<ok<<",\"all_present\":"<<present<<",\"one_hole\":"<<hole<<",\"unused_source_cases\":"<<unused<<",\"decoder_leaf_checks\":"<<leaves<<",\"all_checks_passed\":true,\"universal_proof\":false}\n";
}
