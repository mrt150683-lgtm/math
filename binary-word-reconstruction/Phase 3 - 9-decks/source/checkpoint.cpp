#include <utility>
// Standalone k=9, odd capacity 2R+1. No input list, no row symmetry assumptions.
// Separate centre, exact interpolation for inner coordinates, no hash or modular test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cstdlib>
using I=std::int64_t;
constexpr int maxR=42,H=6;
int R;
using V=std::array<I,5>;
struct Test {V p{}; I bound=0;};
constexpr int W=10;
constexpr int roots[37][W][4]={
#include "roots.inc"
};
Test E[43][W], O[43][H];
I jump[43];
I absO[43][H][43];
V ev[43],od[43],lag[5];
I den[5];
I dot(const V& p,const V& v){return p[0]*v[0]+p[1]*v[1]+p[2]*v[2]+p[3]*v[3]+p[4]*v[4];}
I sq(I t){return t*t;}
void factor(V& v,I z){
    for(int i=4;i>0;--i)v[i]=v[i-1]-z*v[i];v[0]*=-z;
}
void setup(){
    for(int j=0;j<=R;j++){
        I t=sq(j);ev[j]={1,t,t*t,t*t*t,t*t*t*t};od[j]={j,j*t,j*t*t,j*t*t*t,0};
    }
    for(int j=0;j<=4;j++){
        den[j]=1;lag[j][0]=1;
        for(int h=0;h<=4;h++)if(h!=j){den[j]*=sq(j)-sq(h);factor(lag[j],sq(h));}
    }
    for(int m=5;m<R;m++){
        for(int h=0;h<W;h++){
            Test& a=E[m][h];a.p[0]=1;
            for(int u:roots[m-5][h]){if(u<0||u>m)std::abort();factor(a.p,sq(u));}
            a.bound=std::abs(a.p[0]);
            for(int j=1;j<=m;j++)a.bound+=2*std::abs(dot(a.p,ev[j]));
        }
        jump[m]=dot(E[m][0].p,ev[m+1]);
    }
    int ro[H][3]={{38,71,92},{24,58,84},{50,80,98},{33,65,98},{16,51,79},{45,76,89}};
    for(int m=5;m<R;m++)for(int h=0;h<H;h++){
        Test& b=O[m][h];b.p[0]=1;

        for(int u:ro[h])factor(b.p,sq((m*u+50)/100));
        for(int j=1;j<=m;j++){
            absO[m][h][j]=std::abs(dot(b.p,od[j]));
            b.bound+=2*absO[m][h][j];
        }
    }
}
struct Solver{
    int e[43]{},d[43]{};
    I seen=0, even=0, odd=0;
    I precise[43][H]{};
    std::vector<std::string> result;
    bool oddOK(int j,I v){
        // Directly invert and check that both original entries are ternary integers.
        return (e[j]+v)%2==0 && std::abs(e[j]+v)<=2 && std::abs(e[j]-v)<=2;
    }
    void record(){
        std::string s(2*R+1,'.');
        s[R]="-.+"[1+e[0]];
        for(int j=1;j<=R;j++){
            if(!oddOK(j,d[j]))std::abort();
            s[R-j]="-.+"[1+(e[j]-d[j])/2];s[R+j]="-.+"[1+(e[j]+d[j])/2];
        }
        if(s[0]!='+')std::abort();
        s.erase(s.find_last_not_of('.')+1);
        result.push_back(s);
    }
    void dif(int m,const V& v){
        ++odd;
        if(std::abs(v[0])>m*(m+1))return;
        if(m==4){
            // Nonzero interpolation nodes 1,4,9,16. lag[j] contains a factor x.
            for(int j=4;j>0;--j){
                const V& a=lag[j];
                I num=-(v[0]*a[1]+v[1]*a[2]+v[2]*a[3]+v[3]*a[4]);
                I divisor=den[j]/j;
                if(num%divisor || std::abs(num/divisor)>2 || !oddOK(j,num/divisor))return;
                d[j]=int(num/divisor);
            }
            record();return;
        }
        for(int h=0;h<H;h++){
            I value=std::abs(dot(O[m][h].p,v));
            if(value>O[m][h].bound)return;
            if(precise[m][h]<0){
                I z=0;
                for(int j=1;j<=m;j++)z+=(2-std::abs(e[j]))*absO[m][h][j];
                precise[m][h]=z;
            }
            if(value>precise[m][h])return;
        }
        for(int x=-2;x<=2;x++)if(oddOK(m,x)){
            d[m]=x; V z{};
            for(int i=0;i<4;i++)z[i]=v[i]+x*od[m][i];
            dif(m-1,z);
        }
    }
    void sum(int m,const V& v){
        ++seen;
        if(std::abs(v[0])>2*m+1)return;
        if(m==4){
            for(int j=4;j>=0;--j){
                I num=-dot(lag[j],v);
                if(num%den[j] || std::abs(num/den[j])>(j?2:1))return;
                e[j]=int(num/den[j]);
            }
            ++even;
            d[R]=e[R]-2;
            for(int j=5;j<R;j++)for(int h=0;h<H;h++)precise[j][h]=-1;
            V z{};
            for(int i=0;i<4;i++)z[i]=d[R]*od[R][i];
            dif(R-1,z);return;
        }
        // Projection 0 was tested before this call, except at the seed where it may safely be skipped.
        for(int h=1;h<(m<=24?W:6);h++){
            const auto& c=E[m][h];
            if(std::abs(dot(c.p,v))>c.bound)return;
        }
        const I k=jump[m-1], cap=E[m-1][0].bound;
        I first=dot(E[m-1][0].p,v)-2*k;
        for(int x=-2;x<=2;x++,first+=k){
            if(std::abs(first)>cap)continue;
            e[m]=x; V z;
            for(int i=0;i<=4;i++)z[i]=v[i]+x*ev[m][i];
            sum(m-1,z);
        }
    }
    void run(int seed){
        V v{};
        for(int j=R;j>R-6;j--){
            int x=j==R ? seed%3 : seed%5-2;
            seed/=j==R ? 3 : 5;
            e[j]=x;
            for(int i=0;i<=4;i++)v[i]+=x*ev[j][i];
        }
        sum(R-6,v);
    }
};

int main(int argc,char**argv){
    if(argc!=4)return 2;
    R=std::atoi(argv[1]);
    if(R<11||R>maxR)return 2;
    std::ifstream ins(argv[2]);std::vector<int> seeds;
    int n;
    while(ins>>n){if(n<0||n>=9375)return 3;seeds.push_back(n);}
    if(!ins.eof()||seeds.empty())return 4;
    std::ofstream out(argv[3],std::ios::binary);
    if(!out)return 5;
    setup();
    const int count=int(seeds.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int index=0;index<count;index++){
        int seed=seeds[index];
        Solver a;a.run(seed);
        #pragma omp critical
        {
            out<<seed<<" "<<a.seen<<" "<<a.even<<" "<<a.odd<<" "<<a.result.size();
            for(const auto& s:a.result)out<<" "<<s;
            out<<" ok\n";out.flush();
            if(!out)std::abort();
        }
    }
    out.close();return out?0:6;
}
