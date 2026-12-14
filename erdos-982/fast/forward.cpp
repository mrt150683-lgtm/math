// Standalone C++17 checker for the positive-hint subset of ASCII LRAT.
// Format: consecutive identifier, literals, 0, earlier unit/conflict IDs, 0.
// No solver, watched literals, backward trimming, deletions or RAT trusted.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static void check(bool ok, const char* why) {
    if (!ok) { std::fprintf(stderr,"REJECT %s\n",why); std::exit(1); }
}

class Text {
    std::FILE *file;
    std::vector<unsigned char> buf;
    size_t i=0,size=0;
    int ch=' ';
    void step() {
        if (i==size) {
            size=std::fread(buf.data(),1,buf.size(),file);
            i=0;
            if (!size) {
                check(!std::ferror(file),"input error");
                ch=EOF;
                return;
            }
        }
        ch=buf[i++];
    }
    bool white() const { return ch==' ' || (ch>=9 && ch<=13); }
    void spaces() { while (white()) step(); }
public:
    explicit Text(const char *path): file(std::fopen(path,"rb")),buf(65536) {
        check(file!=nullptr,"cannot open input");
    }
    ~Text() { std::fclose(file); }
    void cnfHeader() {
        spaces();
        while (ch=='c') {
            while (ch!='\n' && ch!=EOF) step();
            spaces();
        }
        check(ch=='p',"expected DIMACS header");
        step(); check(white(),"bad header"); spaces();
        for (const char *p="cnf"; *p; ++p) {
            check(ch==*p,"expected cnf"); step();
        }
        check(white(),"bad header end");
    }
    bool done() { spaces(); return ch==EOF; }
    int number(int bound) {
        spaces();
        bool neg=ch=='-';
        if (neg) step();
        check(ch>='0' && ch<='9',"expected an integer");
        int64_t x=0;
        do {
            x=10*x+(ch-'0');
            check(x<=bound,"out-of-range integer");
            step();
        } while (ch>='0' && ch<='9');
        check(white() || ch==EOF,"invalid integer");
        check(!neg || x!=0,"negative zero");
        return neg ? -int(x) : int(x);
    }
};

int main(int argc,char**argv) {
    check(argc==3,"usage: forward input.cnf proof.lrat");
    const auto start=std::chrono::steady_clock::now();
    Text cnf(argv[1]), proof(argv[2]);
    cnf.cnfHeader();
    int n=cnf.number(10000000),m=cnf.number(1000000000);
    check(n>0 && m>0,"bad formula size");
    std::vector<int> literals;
    std::vector<size_t> begin{0,0};
    for (int id=1;id<=m;++id) {
        while (int x=cnf.number(n)) literals.push_back(x);
        begin.push_back(literals.size());
    }
    check(cnf.done(),"extra CNF data");

    // A fresh positive step ID acts as the assignment stamp. The opposite
    // sign denotes a negative literal. No stamp is reused across steps.
    std::vector<int> values(n+1);
    uint64_t hints=0;
    for (int id=m+1;;++id) {
        check(id<2000000000 && proof.number(2000000000)==id,
              "missing or nonconsecutive step");
        bool conflict=false;
        while (int x=proof.number(n)) {
            literals.push_back(x);
            int forced=x>0 ? -id : id; // negate the proposed clause
            int &v=values[std::abs(x)];
            if (v==-forced) conflict=true;
            v=forced;
        }
        while (int src=proof.number(id-1)) {
            check(src>0 && !conflict,"invalid hint or hint after contradiction");
            ++hints;
            int unit=0;
            for (size_t j=begin[src];j<begin[src+1];++j) {
                int x=literals[j], value=values[std::abs(x)];
                int yes=x>0 ? id : -id;
                check(value!=yes,"satisfied hint");
                if (value==-yes) continue; // false literal
                check(unit==0 || unit==x,"hint is not unit");
                unit=x;
            }
            if (unit) values[std::abs(unit)]=unit>0 ? id : -id;
            else conflict=true;
        }
        check(conflict,"no contradiction for this step");
        if (begin[id]==literals.size()) {
            check(proof.done(),"extra LRAT data");
            double elapsed=std::chrono::duration<double>(
                std::chrono::steady_clock::now()-start).count();
            std::printf("VERIFIED %d CNF clauses, %d LRAT additions, %llu hints, %.3f s\n",
                        m,id-m,(unsigned long long)hints,elapsed);
            return 0;
        }
        begin.push_back(literals.size());
    }
}
