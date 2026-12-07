// A necessary condition for an unrestricted XOR-AND circuit, never a synthesis claim.
// g++ -O3 -std=c++17 experiments/restriction_game.cpp -o /tmp/rgame && /tmp/rgame
#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using Basis=std::vector<int>;
// Coordinates ordered a,b,c,d,e,f,g,h.
int product(int x) {
    int a=x&15,b=x>>4,z=0;
    for(int i=0;i<2;i++)for(int j=0;j<2;j++)
      z|=(__builtin_parity((a>>(2*i)&3)&((b>>j&1)|(b>>(j+1)&2)))<<(2*i+j));
    return z;
}
int polar[256][256];
void insert(Basis &basis,int x) {
    for(auto b:basis) x=std::min(x,x^b);
    if(!x)return;
    for(auto& b:basis)b=std::min(b,b^x);
    basis.push_back(x);
    std::sort(basis.rbegin(),basis.rend());
}
uint64_t key(const Basis& b){uint64_t x=0;for(auto v:b)x=x*256+v;return x;}
std::unordered_map<uint64_t,bool> memo[9];
long long tested[9],ok[9],rankFail[9],gateFail[9];
int ceiling=6;
bool pass(const Basis& b) {
    int d=b.size(),k=d-8+ceiling;
    uint64_t id=key(b);
    auto p=memo[d].find(id);if(p!=memo[d].end())return p->second;
    auto done=[&](bool v){tested[d]++;ok[d]+=v;memo[d][id]=v;return v;};
    std::array<int,16> ranks{};int kernel=0;
    for(int t=0;t<16;t++){
        Basis rows;
        for(int x:b){int row=0;for(int y:b)row=row*2+__builtin_parity(polar[x][y]&t);insert(rows,row);}
        ranks[t]=rows.size();kernel+=rows.empty();
    }
    int r=4-__builtin_ctz(kernel);
    if(r==0)return done(true);
    if(k<r || *std::max_element(ranks.begin(),ranks.end())>2*k){rankFail[d]++;return done(false);}
    // At time k-1 at most one target direction can still be missing.
    // In general, every target in the earlier prefix costs at most i gates.
    for(int i=1;i<k;i++){
        int needed=4-(k-i); // includes the kernel of restriction in the label space
        if(needed<=0)continue;
        bool exists=false;
        extern std::vector<std::pair<int,int>> spaces;
        int forbidden=0;for(int t=0;t<16;t++)if(ranks[t]>2*i)forbidden|=1<<t;
        for(auto [dim,mask]:spaces)if(dim>=needed && !(mask&forbidden)){exists=true;break;}
        if(!exists){rankFail[d]++;return done(false);}
    }
    // Test restrictions of every first gate. If k=r its polar form belongs to T.
    std::vector<int> child(1<<d,-1);
    auto test=[&](int u){
        if(child[u]>=0)return child[u];
        Basis sub;int pivot=__builtin_ctz(u);
        for(int j=0;j<d;j++)if(j!=pivot)insert(sub,b[j]^((u>>j&1)?b[pivot]:0));
        return child[u]=(int)pass(sub);
    };
    for(int u=1;u<(1<<d);u++)for(int v=u+1;v<(1<<d);v++)if((u^v)>v){
        if(k==r) {
            int candidates=0xffff;
            for(int i=0;i<d;i++)for(int j=0;j<i;j++){
                int val=((u>>i&1)&(v>>j&1))^((v>>i&1)&(u>>j&1));
                int good=0;for(int t=1;t<16;t++)if(__builtin_parity(polar[b[i]][b[j]]&t)==val)good|=1<<t;
                candidates&=good;
            }
            if(!candidates)continue;
        }
        if(test(u)&&test(v)&&test(u^v))return done(true);
    }
    gateFail[d]++;return done(false);
}
std::vector<std::pair<int,int>> spaces;
int main(int argc,char** argv){
    if(argc>1)ceiling=atoi(argv[1]);
    for(int s=1;s<65536;s+=2){bool good=true;
      for(int i=1;i<16&&good;i++)if(s>>i&1)for(int j=1;j<i;j++)if((s>>j&1)&&!(s>>(i^j)&1)){good=false;break;}
      if(good)spaces.emplace_back(__builtin_ctz(__builtin_popcount((unsigned)s)),s);
    }
    for(int i=0;i<256;i++)for(int j=0;j<256;j++)polar[i][j]=product(i)^product(j)^product(i^j);
    printf("budget %d unrestricted necessary test passes=%d\n",ceiling,(int)pass({128,64,32,16,8,4,2,1}));
    std::vector<int> good;
    for(int h=1;h<256;h++){Basis b;int pivot=__builtin_ctz(h);
       for(int j=0;j<8;j++)if(j!=pivot)insert(b,(1<<j)^((h>>j&1)<<pivot));
       if(pass(b))good.push_back(h);}
    printf("good codimension one %zu:",good.size());for(int h:good)printf(" %d",h);puts("");
    int first=0;for(auto u:good)for(auto v:good)if(u<v&&v<(u^v)&&std::binary_search(good.begin(),good.end(),u^v))first++;
    printf("surviving first planes %d / 10795\n",first);
    for(int d=0;d<9;d++)if(tested[d])printf("d=%d visited=%lld pass=%lld rank fail=%lld gate fail=%lld\n",d,tested[d],ok[d],rankFail[d],gateFail[d]);
}
