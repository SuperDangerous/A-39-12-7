// Verify the six-cycle case of D(2,7,39). C++20, no external libraries.
// This program generates its own representatives from scratch.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using namespace std;
using Mask = unsigned;
using Key = uint64_t;
using Points = vector<Mask>;
using Graph = array<Mask, 22>;
constexpr Mask ordinary = (1u << 16) - 1;
constexpr Mask special = ((1u << 22) - 1) ^ ordinary;
long long labelled = 0, types = 0, cycles = 0, calls = 0;
unordered_set<Key> seen;
vector<array<Mask, 128>> renamings;
Mask bit(int i) { return 1u << i; }
int take(Mask &m) {
    int i = countr_zero(m);
    m &= m - 1;
    return i;
}

void require(bool ok) {
    if (!ok)
        throw runtime_error("internal consistency check failed");
}

// Graph of pairs still required. Each remaining block is a clique with
// exactly one special point. Branch on a pair with fewest legal completions.
// No assumptions about the order or the symmetry of these blocks.
bool complete(const Graph &g, int remaining) {
    ++calls;
    if (!remaining) {
        for (Mask neighbors : g)
            require(!neighbors);
        return true;
    }
    int x = -1, y = -1, best = 10000;
    for (int i = 0; i < 16; ++i) {
        Mask successors = g[i] & ~(bit(i + 1) - 1);
        while (successors) {
            int j = take(successors);
            Mask common = g[i] & g[j];
            Mask first = common & (j < 16 ? special : ordinary);
            Mask second = common & ordinary;
            int ways = 0;
            while (first && ways < best) {
                int k = take(first);
                ways += popcount(g[k] & (j < 16 ? second : first));
            }
            if (!ways)
                return false;
            if (ways < best) {
                best = ways;
                x = i;
                y = j;
            }
        }
    }
    require(x >= 0);
    Mask both = g[x] & g[y];
    Mask a = both & (y < 16 ? special : ordinary);
    while (a) {
        int z = take(a);
        Mask b = g[z] & (y < 16 ? (both & ordinary) : a);
        while (b) {
            int w = take(b);
            Graph next = g;
            Mask block = bit(x) | bit(y) | bit(z) | bit(w);
            for (int u : {x, y, z, w})
                next[u] &= ~block;
            if (complete(next, remaining - 1))
                return true;
        }
    }
    return false;
}

// Edge i of the cycle carries an unordered pair of ordinary points.
// Choose these in cyclic order. The smallest pair comes first and the
// smaller of its two neighboring pairs comes second.
void assign(Graph &g, array<int, 16> &need, array<Mask, 6> &pair, int i) {
    if (i == 6) {
        for (auto v : need)
            require(!v);
        ++cycles;
        Graph h = g;
        for (int j = 0; j < 6; ++j) {
            Mask available = ordinary & ~(pair[j] | pair[(j + 5) % 6]);
            require(popcount(available) == 12);
            h[16 + j] = available;
            while (available)
                h[take(available)] |= bit(16 + j);
        }
        if (complete(h, 24))
            throw runtime_error("counterexample in cycle case");
        return;
    }
    Mask allowed = 0;
    for (int v = 0; v < 16; ++v)
        if (need[v])
            allowed |= bit(v);
    if (i)
        allowed &= ~pair[i - 1];
    if (i == 5)
        allowed &= ~pair[0];
    while (allowed) {
        int x = take(allowed);
        Mask opts = allowed & g[x];
        while (opts) {
            int y = take(opts);
            Mask p = bit(x) | bit(y);
            if ((i && p < pair[0]) || (i == 5 && p < pair[1]))
                continue;
            pair[i] = p;
            --need[x];
            --need[y];
            g[x] ^= bit(y);
            g[y] ^= bit(x);
            assign(g, need, pair, i + 1);
            g[x] ^= bit(y);
            g[y] ^= bit(x);
            ++need[x];
            ++need[y];
        }
    }
}

// Encode the non-singleton membership sets by the pairs they contain
// and the explicit list of sets of size 3 or 4. This is injective:
// delete the pairs within those larger sets to recover the 2-sets.
// At most six larger sets occur. 21 + 6*7 = 63 bits suffice.
Key key(const Points &sets) {
    Key result = 0;
    Mask pairs = 0;
    for (Mask s : sets) {
        if (popcount(s) > 2)
            result = (result << 7) | s;
        int pos = 0;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < i; ++j, ++pos)
                if ((s & bit(i)) && (s & bit(j)))
                    pairs |= bit(pos);
    }
    return (result << 21) | pairs;
}
void process(Points sets, const array<int, 7> &used) {
    ++labelled;
    if (seen.contains(key(sets)))
        return;
    ++types;
    for (const auto &map : renamings) {
        Points image;
        for (Mask m : sets)
            image.push_back(map[m]);
        sort(image.begin(), image.end());
        seen.insert(key(image));
    }
    for (int j = 0; j < 7; ++j)
        for (int k = used[j]; k < 4; ++k)
            sets.push_back(bit(j));
    require(sets.size() == 16);
    Graph g{};
    array<int, 16> need{};
    for (int i = 0; i < 16; ++i) {
        need[i] = popcount(sets[i]) - 1;
        for (int j = 0; j < 16; ++j)
            if (!(sets[i] & sets[j]))
                g[i] |= bit(j);
    }
    array<Mask, 6> pair{};
    assign(g, need, pair, 0);
}

// List all labeled systems on seven block names. Pick each non-singleton
// subset at most once, in numerical order, with total excess 12.
void generate(Points &sets, array<int, 7> &used, int start, int left) {
    if (left == 0) {
        process(sets, used);
        return;
    }
    for (Mask m = start; m < 128; ++m) {
        int cost = popcount(m) - 1;
        if (cost < 1 || cost > 3 || cost > left)
            continue;
        bool legal = true;
        for (Mask s : sets)
            if (popcount(s & m) > 1) {
                legal = false;
                break;
            }
        if (!legal)
            continue;
        for (int i = 0; i < 7; ++i)
            if ((m & bit(i)) && used[i] == 4)
                legal = false;
        if (!legal)
            continue;
        sets.push_back(m);
        for (int i = 0; i < 7; ++i)
            if (m & bit(i))
                ++used[i];
        generate(sets, used, m + 1, left - cost);
        for (int i = 0; i < 7; ++i)
            if (m & bit(i))
                --used[i];
        sets.pop_back();
    }
}

int main() {
    // Sanity tests for clique completion, with and without a required pair.
    Graph test{};
    for (int i : {0, 1, 2, 16})
        test[i] = (7 | bit(16)) ^ bit(i);
    require(complete(test, 1));
    test[0] ^= bit(1);
    test[1] ^= bit(0);
    require(!complete(test, 1));
    calls = 0;
    array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
    do {
        array<Mask, 128> map{};
        for (Mask m = 1; m < 128; ++m)
            for (int i = 0; i < 7; ++i)
                if (m & bit(i))
                    map[m] |= bit(p[i]);
        renamings.push_back(map);
    } while (next_permutation(p.begin(), p.end()));
    Points sets;
    array<int, 7> used{};
    seen.reserve(4400000);
    generate(sets, used, 1, 12);
    require(seen.size() == static_cast<size_t>(labelled));
    cout << "Cycle: " << labelled << " labeled systems, " << types << " types, " << cycles
         << " cycle assignments, " << calls << " completion nodes, zero solutions.\n";
}
