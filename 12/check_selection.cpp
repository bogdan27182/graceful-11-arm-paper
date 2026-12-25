// Verify the bounded selection claim for twelve legs. All lengths are in edges.
// The mathematical inputs are Sato's path and supply theorems and the nested paths in the paper.
// Compile with a C++20 compiler. OpenMP is optional.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Eight = std::array<int, 8>;
using Code = std::uint64_t;
constexpr int bound = 30;
static_assert(bound < 32 && 11 * 5 < 64);

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or failed check");
}

// Each digit is one length in [2,30], most significant first.
Code encode(const Eight& a) {
    Code u = 0;
    for (int x : a) u = 32*u+x;
    return u;
}

void read_bank(const char* path, std::set<Code>& bank) {
    std::ifstream input(path);
    require(input.good());
    for (std::string line; std::getline(input, line); ) {
        std::istringstream row(line);
        char kind;
        int n, total = 0;
        Eight a{};
        require((row >> kind >> n) && kind == 'Z' && n == 8);
        for (int& x : a) {
            require((row >> x) && 2 <= x && x <= bound);
            total += x;
        }
        require(std::is_sorted(a.begin(), a.end()));
        std::vector<bool> labels(total+1), diffs(total+1);
        for (int len : a) {
            int prev = 0;
            for (int j = 0; j < len; ++j) {
                int x;
                require((row >> x) && 1 <= x && x <= total && !labels[x]);
                int d = std::abs(x-prev);
                require(1 <= d && d <= total && !diffs[d]);
                labels[x] = diffs[d] = true;
                prev = x;
            }
        }
        std::string extra;
        require(!(row >> extra));
        require(bank.insert(encode(a)).second);
    }
}

struct Tail {
    int w;        // length after an optional early first edge
    int rank;     // -1 for no early edge
    auto operator<=>(const Tail&) const = default;
};

struct Test {
    std::array<Tail, 7> tails{};
    std::array<int, 7> remaining{};
    int n = 0, cut = 0, total = 0;

    // Free interval [lo,hi] in the actual labeling. Try each unused R_j.
    bool place(int i, int lo, int hi, unsigned unused) const {
        const auto [w, rank] = tails[i];
        for (unsigned bits = unused; bits; bits &= bits-1) {
            const int j = std::countr_zero(bits);
            const int x = rank < 0 ? remaining[j] : total+remaining[0]+1+rank-remaining[j];
            if (x < lo || x > hi) continue;
            if (i == n-1) return true;
            const unsigned next = unused ^ (1u << j);
            int p = x-lo;
            if (2*p < w && w != 4*p+1 && place(i+1,lo+(w+1)/2,hi-w/2,next))
                return true;
            p = hi-x;
            if (2*p < w && w != 4*p+1 && place(i+1,lo+w/2,hi-(w+1)/2,next))
                return true;
        }
        return false;
    }

    bool order() {
        std::sort(tails.begin(), tails.begin()+n);
        do {
            int q = 0;
            for (int i = n-1; i >= 0; --i) remaining[i] = (q += tails[i].w);
            if (place(0,cut+1,cut+q,(1u<<n)-1)) return true;
        } while (std::next_permutation(tails.begin(), tails.begin()+n));
        return false;
    }

    bool prefixes(int count) {
        if (count == 0) return order();
        for (int i = 0; i < n; ++i) {
            if (tails[i].rank >= 0) continue;
            Test child = *this;
            child.tails[i] = {tails[i].w-1, count-1};
            if (child.prefixes(count-1)) return true;
        }
        return false;
    }
};

// Theorems 3.1 to 3.3. Single arms use an alternating path from 0.
bool supplied(const Eight& a, int n) {
    static const std::set<int> exceptions{
        222,223,224,226,233,244,333,344,444,445,446
    };
    if (n == 4) return a[3] >= 13;
    if (n == 3) return a[2] >= 7 || !exceptions.contains(100*a[0]+10*a[1]+a[2]);
    if (n == 2) return a[1] > 2;
    return n == 1;
}

bool hub_zero(const Eight& a, int prefixes) {
    for (int size = 4; size > 0; --size) {
        for (unsigned mask = 1; mask < 256; ++mask) {
            if (std::popcount(mask) != size) continue;
            Test test;
            Eight alpha{};
            int k = 0;
            bool duplicate = false;
            for (int i = 0; i < 8; ++i) {
                if (mask & (1u << i)) {
                    if (i && a[i-1] == a[i] && !(mask & (1u << (i-1)))) {
                        duplicate = true;
                        break;
                    }
                    alpha[k++] = a[i];
                    test.cut += a[i]/2;
                    test.total += a[i];
                } else {
                    test.tails[test.n++] = {a[i],-1};
                }
            }
            if (duplicate || !supplied(alpha, size)) continue;
            // A conservative search filter. Every missed list is retained.
            if (test.cut >= test.tails[test.n-1].w) continue;
            if (test.prefixes(prefixes)) return true;
        }
    }
    return false;
}

Code erase_digit(Code u, int i) {
    const Code mask = (Code(1) << (5*i))-1;
    return (u & mask) | ((u >> (5*i+5)) << (5*i));
}

// A (k+1)-multiset has no known good eight if and only if every one of
// its k-submultisets has no known good eight. Start by deleting its maximum.
std::vector<Code> extend(const std::vector<Code>& bad, int k) {
    std::vector<Code> next;
    for (Code u : bad) {
        for (int x = u & 31; x <= bound; ++x) {
            Code v = 32*u+x;
            bool keep = true;
            for (int i = k; i >= 1; --i) {
                if (!std::binary_search(bad.begin(), bad.end(), erase_digit(v, i))) {
                    keep = false;
                    break;
                }
            }
            if (keep) next.push_back(v);
        }
    }
    return next;
}

// Exact eight-arm range with seven short arms and a single longer arm.
// Print every missing profile to stderr so a separate generator can try it.
int seven_short(int last, const std::set<Code>& bank) {
    require(last >= 13 && last <= bound);
    long total=0,missed=0;
    for (int t=13;t<=last;++t) {
        long count=0,direct=0;
        std::vector<Eight> gaps;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:count,direct)
        for (int seventh=2;seventh<=12;++seventh) {
            Eight v{};
            v[6]=seventh;
            v[7]=t;
            for (v[5]=2;v[5]<=v[6];++v[5])
            for (v[4]=2;v[4]<=v[5];++v[4])
            for (v[3]=2;v[3]<=v[4];++v[3])
            for (v[2]=2;v[2]<=v[3];++v[2])
            for (v[1]=2;v[1]<=v[2];++v[1])
            for (v[0]=2;v[0]<=v[1];++v[0]) {
                ++count;
                if (hub_zero(v,0)||hub_zero(v,1)||hub_zero(v,2)) continue;
                if (bank.contains(encode(v))) {++direct;continue;}
                #pragma omp critical
                gaps.push_back(v);
            }
        }
        require(count==19448);
        total+=count;
        missed+=gaps.size();
        std::cout << t << " edges in eighth arm, " << count << " profiles, "
                  << direct << " direct, " << gaps.size() << " missing" << std::endl;
        std::sort(gaps.begin(),gaps.end());
        for (const auto& v:gaps)
            for (int i=0;i<8;i++) std::cerr<<v[i]<<(i==7?'\n':' ');
    }
    require(total==19448L*(last-12));
    std::cout << total << " profiles, " << missed << " missing" << std::endl;
    return missed!=0;
}

int main(int argc, char** argv) {
    bool extra=argc>=3 && std::string(argv[1])=="--seven-short";
    std::set<Code> bank;
    for (int i=extra?3:1;i<argc;++i) read_bank(argv[i],bank);
    if (extra) return seven_short(std::stoi(argv[2]),bank);
    std::cout << bank.size() << " explicit labelings checked\n";
    std::vector<Eight> ends;
    Eight a{};
    for (a[7]=2; a[7]<=bound; ++a[7])
    for (a[6]=2; a[6]<=a[7]; ++a[6])
    for (a[5]=2; a[5]<=a[6]; ++a[5])
    for (a[4]=2; a[4]<=a[5]; ++a[4]) ends.push_back(a);

    std::vector<Code> bad;
    long count = 0, small = 0, missed = 0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:count,small,missed)
    for (int i = 0; i < int(ends.size()); ++i) {
        Eight x = ends[i];
        std::vector<Code> local;
        for (x[3]=2; x[3]<=x[4]; ++x[3])
        for (x[2]=2; x[2]<=x[3]; ++x[2])
        for (x[1]=2; x[1]<=x[2]; ++x[1])
        for (x[0]=2; x[0]<=x[1]; ++x[0]) {
            ++count;
            small += x[7] <= 12;
            if (hub_zero(x,0)) continue;
            if (x[7] <= 12 && (hub_zero(x,1) || hub_zero(x,2))) continue;
            if (bank.contains(encode(x))) continue;
            missed += x[7] <= 12;
            local.push_back(encode(x));
        }
        #pragma omp critical
        bad.insert(bad.end(),local.begin(),local.end());
    }
    require(small == 43758 && count == 30260340);
    std::cout << small << " short profiles, " << missed << " uncovered\n";
    std::cout << count << " eight-arm profiles, " << bad.size() << " uncovered\n";
    std::sort(bad.begin(), bad.end());
    for (int k = 8; k < 11; ++k) {
        bad = extend(bad,k);
        std::cout << k+1 << " arms, " << bad.size() << " without a known eight\n";
    }
    for (Code u : bad) {
        for (int i = 10; i >= 0; --i)
            std::cerr << ((u >> (5*i)) & 31) << (i ? ' ' : '\n');
    }
    return !bad.empty() || missed != 0;
}
