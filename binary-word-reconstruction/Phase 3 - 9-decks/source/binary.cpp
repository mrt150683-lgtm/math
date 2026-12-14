// Second necessary test, translated from independent.py. Common *bits*,
// reversed column order, different modulus, before-and-between weights.
// Do not discard modular false positives. stdin has canonical difference rows.
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <string>
#include <cstdlib>
#include <utility>
using namespace std;
using I=int64_t;
constexpr int N=85, P=2147483647;
I C[N+1][10],weight[36][N][N];
int K,D;
int md(I a){ a%=P;return int(a<0?a+P:a); }
int inverse(int a){
    int z=1;
    for(int n=P-2,b=a;n;n>>=1,b=md(I(b)*b))if(n&1)z=md(I(z)*b);
    if(md(I(z)*a)!=1)abort();
    return z;
}
void init(){
    for(int i=0;i<=N;i++){
        C[i][0]=1;
        if(i)for(int j=1;j<=9;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];
    }
    for(int b=K-2;b>=0;--b)for(int a=0;a<=K-2-b;++a){
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
            weight[D][i][j]=weight[D][j][i]=C[i][a]*C[j-i-1][b];
        ++D;
    }
}
struct Result {uint64_t masks=0,ties=0;vector<string> pairs;};
Result solve(const string& s){
    Result out;
    const int n=int(s.size());
    if(n<K||n>N||s.front()!='+'||s.back()=='.')abort();
    vector<int> f,h;
    int v[N]{};
    for(int i=0;i<n;++i){
        if(s[i]=='.')h.push_back(i);
        else if(s[i]=='+'||s[i]=='-'){v[i]=s[i]=='+'?1:-1;f.push_back(i);}
        else abort();
    }
    reverse(h.begin(),h.end());
    for(int r=0;r<K;r++){
        I z=0; for(int i:f)z+=C[i][r]*v[i];if(z)abort();
    }
    int m=int(h.size()),A[N+1][N+1]{};
    for(int d=0;d<D;++d){
        int cur[N+1]{};
        for(int j=0;j<m;j++){
            I z=0;for(int i:f)z+=v[i]*weight[d][i][h[j]];cur[j]=md(z);
        }
        I rhs=0;
        for(int i:f)for(int j:f)if(i<j&&v[i]==v[j])rhs-=v[i]*weight[d][i][j];
        cur[m]=md(rhs);
        int j=0;
        for(;j<m;++j)if(cur[j]){
            if(!A[j][j]){
                int t=inverse(cur[j]);
                for(int u=j;u<=m;u++)A[j][u]=md(I(t)*cur[u]);
                if(A[j][j]!=1)abort();break;
            }
            int t=cur[j];
            for(int u=j;u<=m;++u)cur[u]=md(cur[u]-I(t)*A[j][u]);
            if(cur[j])abort();
        }
        if(j==m&&cur[m])return out;
    }
    vector<int> free;
    int last=m;
    for(int j=0;j<m;++j)if(A[j][j])last=j;else free.push_back(j);
    int b=int(free.size())/2,c=int(free.size())-b;
    if(c>25)abort();
    auto sums=[&](int a,int len){
        vector<int> z(1<<len);
        for(int i=0;i<len;++i)for(int t=0;t<(1<<i);++t)
            z[t+(1<<i)]=md(I(z[t])+A[last][free[a+i]]);
        return z;
    };
    auto left=sums(0,b),right=sums(b,c);
    out.masks=left.size()+right.size();
    vector<pair<int,int>> table;
    for(int i=0;i<int(left.size());i++)table.emplace_back(left[i],i);
    sort(table.begin(),table.end());
    for(int j=0;j<int(right.size());j++)for(int u=0;u<=(last!=m);u++){
        int key=md(I(A[last][m])-u-right[j]);
        auto it=lower_bound(table.begin(),table.end(),make_pair(key,-1));
        for(;it!=table.end()&&it->first==key;++it){
            out.ties++;
            uint64_t mask=uint64_t(it->second)+(uint64_t(j)<<b);
            int bits[N]{};
            for(int t=0;t<b+c;t++)bits[free[t]]=(mask>>t)&1;
            bool good=true;
            for(int t=m-1;t>=0;--t)if(A[t][t]){
                I z=A[t][m];for(int a=t+1;a<m;++a)z-=I(A[t][a])*bits[a];
                bits[t]=md(z);
                if(bits[t]>1){good=false;break;}
            }
            if(good){
                string x(n,'0'),y(n,'0');
                for(int i:f)(v[i]==1?x:y)[i]='1';
                for(int a=0;a<m;a++)x[h[a]]=y[h[a]]=char('0'+bits[a]);
                out.pairs.push_back(x+" "+y);
            }
        }
    }
    return out;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    K=atoi(argv[1]);if(K<2||K>9)return 3;init();
    vector<string> rows;string s;while(cin>>s)rows.push_back(s);
    if(rows.empty()||!cin.eof())return 4;
    vector<Result> results(rows.size());
    const int size=int(rows.size());
    #pragma omp parallel for schedule(dynamic,4)
    for(int i=0;i<size;++i)results[i]=solve(rows[i]);
    for(int i=0;i<size;++i){
        auto &r=results[i];
        cout<<rows[i]<<" "<<r.masks<<" "<<r.ties<<" "<<r.pairs.size()<<"\n";
        for(auto &p:r.pairs)cout<<"PAIR "<<p<<"\n";
    }
    return cout?0:5;
}
