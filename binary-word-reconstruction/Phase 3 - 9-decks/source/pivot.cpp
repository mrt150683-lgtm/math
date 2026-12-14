#include <utility>
// Solve the two-slot necessary equations for every shared-bit filling.
// Input rows are trimmed +/−/. differences, oriented to start with +.
// C++17, all decisions exact. The multiplicative inverse is checked.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
using I = int64_t;
constexpr I P=1000000007;
I md(I x){x%=P;return x<0?x+P:x;}
I inv(I x){
    I v=1,u=x;
    for(I d=P-2;d;d/=2){if(d%2)v=v*u%P;u=u*u%P;}
    if(v*x%P!=1)abort();
    return v;
}
constexpr int N=85;
I C[N+1][10];
using Row = vector<I>;
using Entry = pair<int,unsigned>;
using U=uint64_t;
struct Task {
    int m,r,n;
    U matches=0,halves=0,checked=0;
    string s;
    vector<string> out;
    vector<int> v,pos,order;
    vector<Row> exact,a;
    void make(int k){
        n=s.size();
        if(n<k || n>N || s.front()!='+' || s.back()=='.')abort();
        for(int i=0;i<n;i++){
            if(s[i]=='.')pos.push_back(i);
            if(s[i]!='.'&&s[i]!='+'&&s[i]!='-')abort();
            v.push_back(int(s[i]=='+')-int(s[i]=='-'));
        }
        for(int d=0;d<k;d++){
            I x=0;for(int i=0;i<n;i++)x+=v[i]*C[i][d];
            if(x)abort();
        }
        m=pos.size();
        order.resize(m);
        iota(order.begin(),order.end(),0);
        // Antisymmetric part only. For a hole h, the sum of v_j C(j,d)
        // over j>h equals minus the sum over j<h for every d<k.
        for(int b=1;b<=k-2;b++)for(int d=0;d<b && d+b<=k-2;d++){
            Row t;
            I x=0,y=0;
            for(int i=0;i<n;i++){
                if(!v[i]) t.push_back(x*C[i][b]-y*C[i][d]);
                x+=v[i]*C[i][d];y+=v[i]*C[i][b];
            }
            exact.push_back(t);
            for(I& z:t)z=md(z);
            a.push_back(t);
        }
    }
    void reduce(){
        r=0;
        for(int j=0;j<m;j++){
            int t=r;while(t<int(a.size())&&!a[t][j])t++;
            if(t==int(a.size()))continue;
            swap(a[t],a[r]);swap(order[j],order[r]);
            for(auto& row:a)swap(row[j],row[r]);
            I z=inv(a[r][r]);
            for(int i=0;i<m;i++)a[r][i]=md(a[r][i]*z);
            for(int h=0;h<int(a.size());h++)if(h!=r){
                I b=a[h][r];
                for(int i=0;i<m;i++)a[h][i]=md(a[h][i]-b*a[r][i]);
            }
            ++r;
        }
        for(int j=0;j<r;j++)for(int i=0;i<int(a.size());i++)if(a[i][j]!=(i==j))abort();
        // Choose a row using many free terms to reduce ties.
        if(r>1){
            auto nz=[&](int h){return count_if(a[h].begin(),a[h].end(),[](I x){return x!=0;});};
            int best=0;
            for(int h=1;h<r;h++)if(nz(h)>nz(best))best=h;
            swap(a[best],a[r-1]);swap(order[best],order[r-1]);
            for(auto& row:a)swap(row[best],row[r-1]);
        }
    }
    vector<Entry> sums(int lo,int hi,I sign){
        if(hi-lo>25)abort();
        vector<Entry> f(1u<<(hi-lo));I start=0;
        if(r)for(int i=lo;i<hi;i++)start-=sign*a[r-1][i];
        f[0]={int(md(start)),0};
        for(int i=lo;i<hi;i++){
            unsigned size=1u<<(i-lo);
            I s=r?md(2*sign*a[r-1][i]):0;
            for(unsigned j=0;j<size;j++)f[j+size]={int(md(f[j].first+s)),j+size};
        }
        sort(f.begin(),f.end());return f;
    }
    void test(U mask,int off){
        matches++;
        Row x(m);
        for(int j=off;j<m;j++)x[order[j]]=(mask>>(j-off))&1?1:-1;
        for(int i=0;i<off;i++){
            I t=0;
            for(int j=r;j<m;j++)t-=a[i][j]*x[order[j]];
            t=md(t);if(t!=1 && t!=P-1)return;
            x[order[i]]=t==1?1:-1;
        }
        checked++;
        for(auto& row:exact){
            I value=0;for(int i=0;i<m;i++)value+=row[i]*x[i];if(value)return;
        }
        string l(n,'0'),u(n,'0');
        for(int i=0;i<n;i++){if(v[i]==1)l[i]='1';if(v[i]==-1)u[i]='1';}
        for(int i=0;i<m;i++)if(x[i]>0)l[pos[i]]=u[pos[i]]='1';
        out.push_back(l+" "+u);
    }
    void run(int k){
        make(k);reduce();
        int off=max(r-1,0),cut=(off+m)/2;
        auto l=sums(off,cut,1),u=sums(cut,m,-1);
        halves=l.size()+u.size();size_t j=0;
        for(auto [z,h]:u){
            while(j<l.size() && l[j].first<z)++j;
            for(size_t i=j;i<l.size() && l[i].first==z;i++)
                test((U(h)<<(cut-off))+l[i].second,off);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int k=atoi(argv[1]);if(k<3||k>9)return 2;
    for(int j=0;j<=N;j++){
        C[j][0]=1;
        for(int i=1;i<=min(j,9);i++)C[j][i]=C[j-1][i]+C[j-1][i-1];
    }
    vector<string> words;
    for(string s;cin>>s;)words.push_back(s);
    if(!cin.eof()||words.empty())return 2;
    vector<vector<string>> out(words.size());
    vector<string> log(words.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(words.size());i++){
        Task t; t.s=words[i]; t.run(k);
        log[i]=t.s+" "+to_string(t.m)+" "+to_string(t.r)+" "+to_string(t.halves)+" "+to_string(t.matches)+" "+to_string(t.checked)+" "+to_string(t.out.size());
        out[i]=std::move(t.out);
    }
    for(size_t i=0;i<words.size();i++){
        cout<<log[i]<<"\n";
        for(auto& p:out[i])cout<<"PAIR "<<p<<"\n";
    }
}
