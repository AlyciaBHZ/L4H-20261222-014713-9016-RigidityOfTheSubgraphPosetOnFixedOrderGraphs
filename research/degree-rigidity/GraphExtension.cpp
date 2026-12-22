// C++17. Exact small-order check for GraphExtension.tex.
// Codes use the bit j*(j-1)/2+i for each 0<=i<j<n.
// No graph catalogue, hashing assumption or random choice is needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <utility>
#include <vector>
using Code = std::uint64_t;
using Codes = std::vector<Code>;
constexpr int capacity = 9;

struct Graph {
    int n;
    std::array<unsigned,capacity> row{};
    explicit Graph(int order) : n(order) {}
    Graph(int order, Code bits) : n(order) {
        for (int j=1; j<n; ++j)
            for (int i=0; i<j; ++i, bits >>= 1)
                if (bits&1) add(i,j);
    }
    void add(int i, int j) { row[i] |= 1u<<j; row[j] |= 1u<<i; }
    int degree(int i) const { return __builtin_popcount(row[i]); }
    Graph remove(int v) const {
        Graph h(n-1);
        for (int i=0; i<n; ++i) if (i!=v) {
            unsigned before=(1u<<v)-1;
            h.row[i-(i>v)]=(row[i]&before)|((row[i]>>1)&~before);
        }
        return h;
    }
    // A 4-bit counter for each degree.
    Code histogram() const {
        Code r=0;
        for (int i=0; i<n; ++i) r+=Code(1)<<(4*degree(i));
        return r;
    }
    bool is_minimum(int v) const {
        for (int i=0; i<n; ++i) if (degree(i)<degree(v)) return false;
        return true;
    }
};

// Choose the next vertex by its invariant (degree, neighbor degree
// histogram, adjacency to the ordered prefix). Branch on every tie,
// omitting only vertices interchanged by a transposition fixing all others.
// Take the least resulting code. Each code actually represents the input.
struct Canonical {
    const Graph &g;
    std::array<Code,capacity> color{};
    std::array<unsigned,capacity> prefix{};
    Code best=std::numeric_limits<Code>::max();
    explicit Canonical(const Graph &input) : g(input) {
        for (int i=0; i<g.n; ++i) {
            color[i]=Code(g.degree(i))<<40;
            for (int j=0; j<g.n; ++j) if ((g.row[i]>>j)&1)
                color[i]+=Code(1)<<(4*g.degree(j));
        }
        visit(0,(1u<<g.n)-1,0);
    }
    void visit(int k, unsigned left, Code code) {
        if (!left) { best=std::min(best,code); return; }
        Code key=std::numeric_limits<Code>::max();
        unsigned choices=0;
        for (unsigned m=left; m; m&=m-1) {
            int i=__builtin_ctz(m);
            Code val=(color[i]<<capacity)|prefix[i];
            if (val<key) { key=val; choices=0; }
            if (val==key) choices|=1u<<i;
        }
        while (choices) {
            int i=__builtin_ctz(choices);
            choices&=choices-1;
            for (unsigned m=choices; m; m&=m-1) {
                int j=__builtin_ctz(m);
                if (!((g.row[i]^g.row[j])&~((1u<<i)|(1u<<j))))
                    choices&=~(1u<<j);
            }
            unsigned next=left^(1u<<i);
            for (unsigned m=g.row[i]&next; m; m&=m-1)
                prefix[__builtin_ctz(m)]^=1u<<k;
            visit(k+1,next,code|(Code(prefix[i])<<(k*(k-1)/2)));
            for (unsigned m=g.row[i]&next; m; m&=m-1)
                prefix[__builtin_ctz(m)]^=1u<<k;
        }
    }
};
Code canon(const Graph &g) { return Canonical(g).best; }
void make_set(Codes &v) {
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
}
Codes vertex_cards(const Graph &g, bool exact) {
    int low=g.n, high=-1;
    for (int i=0; i<g.n; ++i) {
        low=std::min(low,g.degree(i));
        high=std::max(high,g.degree(i));
    }
    Codes s;
    for (int i=0; i<g.n; ++i)
        if (g.degree(i)==low || g.degree(i)==high) {
            Graph h=g.remove(i);
            Code id=exact ? canon(h) : h.histogram();
            s.push_back((id<<1)|(g.degree(i)==low));
        }
    make_set(s);
    s.push_back(g.histogram());
    return s;
}
Codes edge_cards(int n, Code code) {
    Codes s;
    for (Code m=code; m; m&=m-1) {
        Code bit=m&(-m);
        s.push_back(canon(Graph(n,code^bit)));
    }
    make_set(s);
    return s;
}

// Each group is one fixed minimum-degree vertex card and one common
// degree sequence and degree-histogram signature of extreme vertex cards.
// Remove isomorphic duplicates, then test the exact signatures.
struct Count {
    std::uint64_t raw=0, groups=0, exact=0, edge=0;
};
bool check(int n, Codes &candidates, Count &t) {
    if (candidates.size()<2) return true;
    make_set(candidates);
    if (candidates.size()<2) return true;
    ++t.groups;
    std::vector<std::pair<Codes,Code>> keyed;
    for (Code x:candidates)
        keyed.emplace_back(vertex_cards(Graph(n,x),true),x);
    std::sort(keyed.begin(),keyed.end());
    for (std::size_t i=0; i<keyed.size(); ) {
        std::size_t j=i+1;
        while (j<keyed.size() && keyed[i].first==keyed[j].first) ++j;
        if (j>i+1) {
            ++t.exact;
            std::set<Codes> signatures;
            for (std::size_t k=i; k<j; ++k) {
                ++t.edge;
                if (!signatures.insert(edge_cards(n,keyed[k].second)).second) {
                    std::cerr<<"Unseparated candidates, n="<<n
                             <<" code="<<keyed[k].second<<"\n";
                    return false;
                }
            }
        }
        i=j;
    }
    return true;
}
int main() {
    Codes previous{0}; // empty graph on zero vertices
    for (int n=1; n<=capacity; ++n) {
        std::set<Code> next;
        Count t;
        for (Code c:previous) {
            std::vector<std::pair<Codes,Code>> bucket;
            for (unsigned mask=0; mask<(1u<<(n-1)); ++mask) {
                Code labelled=c|(Code(mask)<<((n-1)*(n-2)/2));
                Graph g(n,labelled);
                if (!g.is_minimum(n-1)) continue;
                ++t.raw;
                // The ninth-order catalogue is never stored.
                if (n<capacity) next.insert(canon(g));
                if (n>=6) bucket.emplace_back(vertex_cards(g,false),labelled);
            }
            std::sort(bucket.begin(),bucket.end());
            for (std::size_t i=0; i<bucket.size(); ) {
                std::size_t j=i+1;
                while (j<bucket.size() && bucket[j].first==bucket[i].first) ++j;
                if (j>i+1) {
                    Codes candidates;
                    for (std::size_t k=i; k<j; ++k)
                        candidates.push_back(canon(Graph(n,bucket[k].second)));
                    if (!check(n,candidates,t)) return 1;
                }
                i=j;
            }
        }
        std::cout<<"n="<<n<<" roots="<<previous.size()<<" candidates="<<t.raw
                 <<" coarse_collisions="<<t.groups<<" exact_collisions="<<t.exact
                 <<" edge_tests="<<t.edge<<std::endl;
        previous.assign(next.begin(),next.end());
    }
    std::cout<<"Every local group separated through n="<<capacity<<"\n";
}
