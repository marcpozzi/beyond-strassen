#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using U=uint64_t; using V=__uint128_t;
int rank(std::vector<U> a) { U bs[64]={};int r=0;for(U x:a)while(x){int i=63-__builtin_clzll(x);if(bs[i])x^=bs[i];else{bs[i]=x;r++;break;}}return r;}
template<class T> T anf(T f,int n){for(int j=0;j<n;j++){T mask=0;for(int x=0;x<(1<<n);x++)if(x>>j&1)mask|=T(1)<<x;f^=(f<<(1<<j))&mask;}return f;}
int polar(U p){std::vector<U> rows(6);for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(p>>((1<<i)|(1<<j))&1){rows[i]^=U(1)<<j;rows[j]^=U(1)<<i;}return rank(rows);}
template<class T> std::array<T,4> eval(const std::array<int,8>& raw,const std::array<int,8>& fb,const std::array<int,8>& con,int n){std::array<T,4>w{};for(int i=0;i<4;i++){T ops[2]={};for(int j=0;j<2;j++){int p=2*i+j;for(int x=0;x<(1<<n);x++)if((__builtin_parity(unsigned(raw[p]&x))^con[p]))ops[j]|=T(1)<<x;for(int k=0;k<i;k++)if(fb[p]>>k&1)ops[j]^=w[k];}w[i]=ops[0]&ops[1];}return w;}
int main(){std::mt19937 rng(7481209);U qm=0;for(int m=0;m<64;m++)if(__builtin_popcount(unsigned(m))<=2)qm|=U(1)<<m;V qm7=0;for(int m=0;m<128;m++)if(__builtin_popcount(unsigned(m))<=2)qm7|=V(1)<<m;
long active=0,quad=0;for(int trial=0;trial<20000000;trial++){std::array<int,8>raw,fb,con;std::vector<U>rawv;for(int i=0;i<8;i++){raw[i]=rng()%64;fb[i]=rng()%(1<<(i/2));con[i]=rng()%2;rawv.push_back(raw[i]);}if(rank(rawv)!=6)continue;auto ws=eval<U>(raw,fb,con,6);std::array<U,4>as;for(int i=0;i<4;i++)as[i]=anf(ws[i],6);
for(int gam=8;gam<16;gam++){U out=0;for(int i=0;i<4;i++)if(gam>>i&1)out^=as[i];if((out&~qm)||polar(out)!=6)continue;quad++;
std::vector<U>twos;for(int z=1;z<16;z++){U p=0;for(int i=0;i<4;i++)if(z>>i&1)p^=as[i];if(!(p&~qm)&&polar(p)==2){for(int m=0;m<64;m++)if(__builtin_popcount(unsigned(m))<=1)p&=~(U(1)<<m);twos.push_back(p);}}if(rank(twos)>=3)continue;active++;
std::vector<U>columns;for(int i=0;i<6;i++){U c=0;for(int j=0;j<8;j++)if(raw[j]>>i&1)c|=U(1)<<j;columns.push_back(c);}int v1=0,v2=0;for(int v=1;v<256;v++){auto cs=columns;cs.push_back(v);if(rank(cs)>6){if(!v1)v1=v;else{cs.push_back(v1);if(rank(cs)==8){v2=v;break;}}}}
bool good=false;for(int v:{v1,v2,v1^v2}){auto lifted=raw;for(int j=0;j<8;j++)if(v>>j&1)lifted[j]|=64;auto wide=eval<V>(lifted,fb,con,7);V out7=0;for(int i=0;i<4;i++)if(gam>>i&1)out7^=wide[i];if(!(anf(out7,7)&~qm7)){good=true;break;}}
if(!good){std::cout<<"COUNTER trial "<<trial<<" selector "<<gam<<" active "<<active<<" quad "<<quad<<"\n";for(auto pair:{std::pair<const char*,std::array<int,8>>("raw",raw),{"feedback",fb},{"constant",con}}){std::cout<<pair.first;for(int x:pair.second)std::cout<<" "<<x;std::cout<<"\n";}std::cout<<"degrees";for(U p:as){int d=0;for(int m=0;m<64;m++)if(p>>m&1)d=std::max(d,__builtin_popcount(unsigned(m)));std::cout<<" "<<d;}std::cout<<"\n";return 0;}
}if(trial%1000000==0)std::cerr<<trial<<" active="<<active<<" quadratic="<<quad<<"\n";
}std::cout<<"No counterexample; active="<<active<<" quadratic="<<quad<<"\n";}
