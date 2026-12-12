from itertools import combinations, product


def solve(line, s):
    L = list(map(int, line.split()))
    ss = L[:3] if s == 4 else [5, 5, 5]
    L = L[3:] if s == 4 else L
    D = [
        (5 * x + i, 5 * y + L[5 * j + i])
        for j, (x, y) in enumerate(combinations(range(3), 2))
        for i in range(5)
        if i != ss[x]
    ]
    T = [(a, b + 5, c + 10) for a, b, c in zip(*[iter(L[15:])] * 3)]
    S = [(x + 5 * i,) for i, x in enumerate(ss)] if s == 4 else []
    B = S + D + T
    pats = []

    def rec(left, ix):
        if not left:
            pats.append(ix)
            return
        i = (left & -left).bit_length() - 1
        for j, mask in by[i]:
            if mask & left == mask:
                rec(left ^ mask, ix | 1 << j)

    by = [[] for i in range(15)]
    for j, b in enumerate(B):
        for i in b:
            by[i].append((j, sum(1 << x for x in b)))
    rec(32767, 0)
    # choose 7 covers of grid: each pair meets exactly once, except four sharing the outside K4
    sm = (1 << len(S)) - 1
    dm = ((1 << len(D)) - 1) << len(S)
    tm = ((1 << len(T)) - 1) << (len(S) + len(D))
    pats = [
        x
        for x in pats
        if (x & dm).bit_count() + 2 * (x & sm).bit_count()
        in ([6] if s == 4 else [3, 6])
    ]
    pats.sort(key=lambda p: ((p & dm).bit_count(), -p))
    if s == 5:
        special = [(p & dm).bit_count() == 3 for p in pats]
    else:
        special = [False] * len(pats)
    col = [sum(1 << i for i, p in enumerate(pats) if p >> j & 1) for j in range(len(B))]
    adj = []
    for i, p in enumerate(pats):
        adj.append(
            sum(
                1 << j
                for j, q in enumerate(pats)
                if (
                    (p & q & tm) == 0
                    and (p & q).bit_count() == 1 - (special[i] and special[j])
                )
            )
        )

    def search(sel, avail, todo, one, two, three):
        if len(sel) == 7:
            if not (one | two | three):
                print("HIT", s, flush=True)
                bs = [tuple(range(5 * i, 5 * i + 5)) for i in range(3)] + [
                    (i, i + 5, i + 10) for i in range(5)
                ]
                if s == 5:
                    bs.append(tuple(15 + i for i, k in enumerate(sel) if special[k]))
                bs.extend(
                    b + tuple(15 + i for i, k in enumerate(sel) if pats[k] >> j & 1)
                    for j, b in enumerate(B)
                )
                print(bs, flush=True)
                quit()
            return
        best = 10000
        cand = avail
        while todo:
            bit = todo & -todo
            todo -= bit
            a = col[bit.bit_length() - 1] & avail
            n = a.bit_count()
            if not n:
                return
            if n < best:
                best = n
                cand = a
        while cand:
            bit = cand & -cand
            cand -= bit
            i = bit.bit_length() - 1
            avail -= bit
            p = pats[i]
            if p & ~(one | two | three):
                continue
            n1 = (one & ~p) | (two & p)
            n2 = (two & ~p) | (three & p)
            n3 = three & ~p
            search(sel + [i], avail & adj[i], n1 & tm, n1, n2, n3)

    search([], (1 << len(pats)) - 1, tm, tm, dm, sm)
    return len(pats)


for s in [5, 4]:
    for i, l in enumerate(open("tri5" if s == 5 else "trifull")):
        print(s, i, solve(l, s), flush=True)
