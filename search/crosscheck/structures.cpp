#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
using P = array<int, 7>;
using V = vector<int>;
vector<P> perms;
set<V> seen[13];
int cnt[5][7];
int image(int x, const P &p) {
    int m = 0;
    while (x) {
        m |= 1 << p[countr_zero((unsigned)x)];
        x &= x - 1;
    }
    return m;
}
void rec(V a, int total, const vector<P> &g, int k) {
    if (total == 12) {
        int t = 0, q = 0;
        for (int x : a) {
            t += popcount((unsigned)x) == 3;
            q += popcount((unsigned)x) == 4;
        }
        cnt[q][t]++;
        for (int i = 1; i < 128; i *= 2) {
            int c = 0;
            for (int x : a)
                c += !!(x & i);
            while (c++ < 4)
                a.push_back(i);
        }
        printf("%d %d %zu", q, t, g.size());
        for (int x : a)
            printf(" %d", x);
        puts("");
        return;
    }
    for (int j = min(k, 13 - total); j >= 2; j--) {
        set<int> skip;
        for (int b = 1; b < 128; b++) {
            if (popcount((unsigned)b) != j || skip.count(b))
                continue;
            int ok = 1;
            for (int x : a)
                if (popcount((unsigned)(x & b)) > 1)
                    ok = 0;
            for (int i = 1; i < 128; i *= 2)
                if (b & i) {
                    int c = 0;
                    for (int x : a)
                        c += !!(x & i);
                    if (c >= 4)
                        ok = 0;
                }
            if (!ok)
                continue;
            for (auto &p : g)
                skip.insert(image(b, p));
            V newa = a;
            newa.push_back(b);
            sort(newa.begin(), newa.end());
            V best = newa;
            vector<P> ng;
            for (auto &p : perms) {
                V aa;
                for (int x : newa)
                    aa.push_back(image(x, p));
                sort(aa.begin(), aa.end());
                if (aa == newa)
                    ng.push_back(p);
                if (aa < best)
                    best = aa;
            }
            if (seen[total + j - 1].insert(best).second)
                rec(newa, total + j - 1, ng, j);
        }
    }
}
int main() {
    P p = {0, 1, 2, 3, 4, 5, 6};
    do {
        perms.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
    rec({}, 0, perms, 4);
    for (auto &r : cnt) {
        for (int i : r)
            fprintf(stderr, "%d ", i);
        fprintf(stderr, "\n");
    }
}
