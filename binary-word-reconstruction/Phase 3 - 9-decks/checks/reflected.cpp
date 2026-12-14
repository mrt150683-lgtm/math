// Independent enumeration of the antisymmetric subset for n = 84, 85.
// Set w_i = v_i = -v_(n-1-i), with w_0=1. Test the four odd moments
// on one half. The even moments vanish automatically. No row input.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <array>
using I = std::int64_t;
constexpr int H = 42;
struct Test { I a,b,c,cap; };
constexpr int roots[][3]={{24,61,89},{46,76,95},{11,48,78},{35,64,98},
  {15,52,96},{58,81,98},{5,30,75},{21,74,94},{0,0,0},{10,46,87}};
constexpr int T=sizeof(roots)/sizeof(roots[0]);
struct Column { I r,r3,r5,r7; Test poly[T]; I bounds[4]; };
Column tab[H+1]{};
char word[86];
unsigned long long nodes,hits;
void visit(int m,I x,I y,I z,I t,int n) {
    ++nodes;
    auto &v=tab[m];
    if (std::abs(x)>v.bounds[0] || std::abs(y)>v.bounds[1] ||
        std::abs(z)>v.bounds[2] || std::abs(t)>v.bounds[3]) return;
    if (!m) { std::puts(word); ++hits; return; }
    for (const auto &p:v.poly)
        if (std::abs(t-p.a*z+p.b*y-p.c*x)>p.cap) return;
    const int left=H-m, right=n-1-left;
    for (int k=-1;k<=1;++k) {
        word[left]="-.+"[k+1];word[right]="-.+"[1-k];
        visit(m-1,x+k*v.r,y+k*v.r3,z+k*v.r5,t+k*v.r7,n);
    }
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int n=std::atoi(argv[1]);
    if (n!=84 && n!=85) return 2;
    for(int m=1;m<=H;++m){
        auto &v=tab[m]; I r=n==85 ? m : 2*m-1;
        v.r=r;v.r3=r*r*r;v.r5=v.r3*r*r;v.r7=v.r5*r*r;
        I q=r;
        for(int j=0;j<4;++j) {v.bounds[j]=tab[m-1].bounds[j]+q; q*=r*r;}
        for(int i=0;i<T;++i) {
            auto root=[&](int j){I a=(r*roots[i][j]+50)/100;return a*a;};
            I a=root(0),b=root(1),c=root(2);
            auto &p=v.poly[i]; p={a+b+c,a*b+b*c+a*c,a*b*c,0};
            for(int j=1;j<=m;++j) {
                I u=tab[j].r,s=u*u;
                p.cap+=std::abs(u*(s-a)*(s-b)*(s-c));
            }
        }
    }
    word[0]='+';word[n-1]='-';word[H]='.';
    auto &v=tab[H];
    visit(H-1,v.r,v.r3,v.r5,v.r7,n);
    std::fprintf(stderr,"n=%d nodes=%llu results=%llu\n",n,nodes,hits);
}
