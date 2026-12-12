import itertools as it

P = list(it.permutations(range(5)))
trip = list(it.permutations(range(5), 3))


def patterns(s):
    # triangle decomposition of all off-diagonal edges except doubles
    der = [p for p in P if all(i != j for i, j in enumerate(p) if i != s)]
    der = [p for p in der if s == 5 or p[s] == s]
    for ab in (
        [(1, 2, 3, 4, 0), (1, 0, 3, 4, 2)]
        if s == 5
        else [(1, 2, 3, 0, 4), (1, 0, 3, 2, 4)]
    ):
        for ac in der:
            for bc in der:
                L = [(a, b) for a, b in it.permutations(range(5), 2) if ab[a] != b]

                def rec(t):
                    if len(t) == len(L):
                        yield (ab, ac, bc), t
                        return
                    a, b = L[len(t)]
                    for c in range(5):
                        if c in (a, b, ac[a], bc[b]):
                            continue
                        if all(z != c or (x != a and y != b) for x, y, z in t):
                            yield from rec(t + [(a, b, c)])

                yield from rec([])


def canonical(t):
    return min(
        tuple(sorted(tuple(p[b[i]] for i in perm) for b in t))
        for perm in it.permutations(range(3))
        for p in P
    )


if __name__ == "__main__":
    for s in [5, 4]:
        seen = set()
        n = 0
        with open("tri" + str(s), "w") as f:
            for ps, t in patterns(s):
                n += 1
                if tuple(t) in seen:
                    continue
                for perm in it.permutations(range(3)):
                    for p in P:
                        if s == 4 and p[s] != s:
                            continue
                        seen.add(tuple(sorted(tuple(p[b[i]] for i in perm) for b in t)))
                print(" ".join(str(i) for b in list(ps) + t for i in b), file=f)
        print(s, n, len(seen), flush=True)
