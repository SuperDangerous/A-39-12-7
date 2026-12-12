from itertools import permutations

P = list(permutations(range(5)))
R = list(permutations(range(3)))


def gen():
    for sb, sc in [(4, 4), (4, 3), (3, 2)]:

        def d(x, y):
            return [
                p
                for p in P
                if p[x] == y and all(i == x or i != j for i, j in enumerate(p))
            ]

        for ab in d(4, sb):
            for ac in d(4, sc):
                for bc in d(sb, sc):
                    L = [
                        (a, b)
                        for a, b in permutations(range(5), 2)
                        if a == 4 or ab[a] != b
                    ]

                    def rec(t):
                        if len(t) == len(L):
                            yield (4, sb, sc), (ab, ac, bc), t
                            return
                        a, b = L[len(t)]
                        for c in range(5):
                            if (
                                c in (a, b)
                                or (a != 4 and c == ac[a])
                                or (b != sb and c == bc[b])
                            ):
                                continue
                            if all(z != c or (x != a and y != b) for x, y, z in t):
                                yield from rec(t + [(a, b, c)])

                    yield from rec([])


seen = set()
n = 0
with open("trifull", "w") as f:
    for ss, ps, t in gen():
        if tuple(t) in seen:
            continue
        for perm in R:
            for p in P:
                if tuple(p[ss[i]] for i in perm) == ss:
                    seen.add(tuple(sorted(tuple(p[b[i]] for i in perm) for b in t)))
        n += 1
        print(" ".join(str(i) for b in [ss] + list(ps) + t for i in b), file=f)
print(n, len(seen))
