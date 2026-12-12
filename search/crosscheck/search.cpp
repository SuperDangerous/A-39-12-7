#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <ctime>
using namespace std;
using U = unsigned;
#define EACH(i, m)                                                                           \
    for (U v##i = (m), i; v##i && ((i = countr_zero(v##i)), true); v##i &= v##i - 1)
U a[16], adj[16], deg[16], pairs[6], edge[6], col[6], color[16], sol[24][4];
long long nodes = 0, tries = 0, mats = 0;
int id;
void hit() {
    printf("SOLUTION %d\n", id);
    for (int j = 0; j < 7; j++) {
        for (int i = 0; i < 16; i++)
            if (a[i] >> j & 1)
                printf("%d ", i);
        puts("");
    }
    puts("16 18 20\n17 19 21");
    for (int i = 0; i < 6; i++) {
        EACH(j, edge[i]) printf("%u ", j);
        printf("%d %d\n", 16 + i, 16 + (i + 1) % 6);
    }
    for (auto &r : sol)
        printf("%u %u %u %u\n", r[0], r[1], r[2], r[3] + 16);
    exit(0);
}
void triangles(int d) {
    nodes++;
    if (d == 24)
        hit();
    // most constrained uncovered pair
    U best = 1000, x = 0, y = 0;
    for (U i = 0; i < 16; i++) {
        EACH(j, adj[i] & (~1u << i)) {
            U cm = color[i] & color[j], nb = adj[i] & adj[j], n = 0;
            EACH(k, cm) {
                n += popcount(nb & col[k]);
                if (n >= best)
                    break;
            }
            if (!n)
                return;
            if (n < best) {
                best = n;
                x = i;
                y = j;
            }
        }
    }
    U X = 1 << x, Y = 1 << y;
    adj[x] ^= Y;
    adj[y] ^= X;
    EACH(c, color[x] & color[y]) {
        U C = 1 << c;
        EACH(z, adj[x] & adj[y] & col[c]) {
            U Z = 1 << z;
            sol[d][0] = x;
            sol[d][1] = y;
            sol[d][2] = z;
            sol[d][3] = c;
            color[x] ^= C;
            color[y] ^= C;
            color[z] ^= C;
            col[c] ^= X | Y | Z;
            adj[x] ^= Z;
            adj[y] ^= Z;
            adj[z] ^= X | Y;
            triangles(d + 1);
            adj[x] ^= Z;
            adj[y] ^= Z;
            adj[z] ^= X | Y;
            color[x] ^= C;
            color[y] ^= C;
            color[z] ^= C;
            col[c] ^= X | Y | Z;
        }
    }
    adj[x] ^= Y;
    adj[y] ^= X;
}
void arrange(int d, U m) {
    if (d == 6) {
        if (edge[1] > edge[5] || (edge[0] & edge[5]))
            return;
        tries++;
        fill(color, color + 16, 63);
        for (int i = 0; i < 6; i++) {
            U t = edge[i] | edge[(i + 5) % 6];
            col[i] = 65535 ^ t;
            EACH(j, t) color[j] ^= 1 << i;
        }
        triangles(0);
        return;
    }
    EACH(i, m) if (!(edge[d - 1] & pairs[i])) {
        edge[d] = pairs[i];
        arrange(d + 1, m ^ (1 << i));
    }
}
void match(int d, U pts, int last = -1, int lo = 0) {
    if (!pts) {
        mats++;
        edge[0] = pairs[0];
        arrange(1, 62);
        return;
    }
    U i = countr_zero(pts), I = 1 << i;
    if ((int)i != last)
        lo = 0;
    deg[i]--;
    if (!deg[i])
        pts ^= I;
    EACH(j, adj[i] & pts & (~0u << lo)) {
        U J = 1 << j;
        pairs[d] = I | J;
        adj[i] ^= J;
        adj[j] ^= I;
        --deg[j];
        match(d + 1, deg[j] ? pts : pts ^ J, i, j + 1);
        ++deg[j];
        adj[i] ^= J;
        adj[j] ^= I;
    }
    deg[i]++;
}
int main(int argc, char **argv) {
    int q, t, g;
    clock_t start = clock();
    while (scanf("%d%d%d", &q, &t, &g) == 3) {
        id++;
        for (auto &x : a)
            scanf("%u", &x);
        if (argc > 1 && (id % atoi(argv[1]) != atoi(argv[2])))
            continue;
        if (argc > 3 && id < atoi(argv[3]))
            continue;
        sort(a, a + 16, [](U x, U y) { return popcount(x) > popcount(y); });
        U pts = 0;
        for (int i = 0; i < 16; i++) {
            deg[i] = popcount(a[i]) - 1;
            if (deg[i])
                pts |= 1 << i;
            adj[i] = 0;
            for (int j = 0; j < 16; j++)
                if (!(a[i] & a[j]))
                    adj[i] |= 1 << j;
        }
        match(0, pts);
        fprintf(stderr, "%d %d %d %d %lld %lld %lld %.3f\n", id, q, t, g, mats, tries, nodes,
                (clock() - start) * 1. / CLOCKS_PER_SEC);
    }
}
