"""Replay moves from separate masks and compare with the fort enumeration."""
from collections import Counter
from itertools import combinations
from math import comb
from check import G, H, active, enumerate_sets, mask, subset
from witnesses import boundary

G11 = [18,429,1602,514,65,1026,788,258,194,76,36]
H9 = [24,136,496,291,261,140,260,294,220]

def clears(N, seed, leaks):
    white = ((1 << len(N)) - 1) ^ seed
    while white:
        for i, nb in enumerate(N):
            if not ((white | leaks) >> i & 1):
                x = nb & white
                if x.bit_count() == 1:
                    white ^= x
                    break
        else:
            return False
    return True

def exhaust(rows, N, k):
    n = len(N)
    full = (1 << n)-1
    seeds = range(1 << n)
    senders = [boundary(N,F) for F in seeds]
    total = 0
    for j in range(k+1):
        neighbors, _, valid, _, _ = enumerate_sets(rows, j)
        assert neighbors == N
        leaks = [mask(*L) for L in combinations(range(n), j)]
        assert len(set(leaks)) == comb(n,j)
        succeeds = [True] * len(seeds)
        for L in leaks:
            # Mark forts for this exact leak placement, then all their supersets.
            # A seed fails precisely when its initial whites contain such a fort.
            bad = [F != 0 and not (senders[F] & ~L) for F in seeds]
            for i in range(n):
                bit = 1 << i
                for F in seeds:
                    if F & bit and bad[F ^ bit]:
                        bad[F] = True
            for s in seeds:
                ok = clears(N,s,L)
                assert ok == (not bad[full ^ s]), (n,s,L)
                succeeds[s] &= ok
                total += 1
        assert [s for s in seeds if succeeds[s]] == valid
    return total

def path_graph(t):
    N = []
    for i in range(t):
        h = 12*i+11
        N.extend((nb << (12*i)) | (1 << h) for nb in G11)
        N.append((2047 << (12*i)) | (1 << (h-12) if i else 0)
                 | (1 << (h+12) if i+1 < t else 0))
    assert len(N) == 12*t and max(map(int.bit_count,N)) == (12 if t == 2 else 13)
    return N

def path(t):
    N = path_graph(t)
    def join(sites):
        return sum(s << (12*i) for i,s in enumerate(sites))
    def test(s, f, b, c):
        assert s & f == s and (s.bit_count(), f.bit_count()) == (b,c)
        assert clears(N, s, 0)
        assert all(clears(N, f, 1 << j) for j in range(12*t))
    for r in range(t-1):
        S = join([836 if 1 <= i <= r else mask(0,1,3) for i in range(t)]) | (1 << 9)
        T = join([836 if 1 <= i <= r else mask(0,1,3,7,9) for i in range(t)])
        test(S, T, 3*t+1+r, 5*t-r)
    test(join([mask(0,5,10)]*t) | (1 << 11),
         join([mask(0,1,2,5,7,10)]*t) | (1 << 11), 3*t+1, 6*t+1)

def two_sites():
    """Use only local projection to prune seven-seed starts, then play on X_2."""
    N = path_graph(2)
    _, ordinary, robust, _, _ = enumerate_sets(G,1)
    hub = 1 << 11
    triples = [s for s in ordinary if s.bit_count() == 3]
    fours = [s for s in ordinary if s.bit_count() == 4] + [s | hub for s in triples]
    # Each endpoint must finish active. Include both choices for its hub.
    ends = [s | hub for s in robust] + [s for s in robust if active(G11,s)]
    cost = {s: min(t.bit_count() for t in ends if subset(s,t)) for s in triples + fours}
    counts = Counter()
    for left, right in [(triples,fours), (fours,triples)]:
        for a in left:
            for b in right:
                if clears(N, a | (b << 12), 0):
                    counts[cost[a]+cost[b]] += 1
    assert counts == {10:56, 11:394, 12:428, 13:18}, counts
    print("Two sites, minimum final size and number of starts:", sorted(counts.items()))

def grid_example():
    """The two quantifiers on the 4-by-5 grid preceding Problem 5.1."""
    V = range(20)
    N = [mask(*(j for j in V if abs(i//5-j//5) + abs(i%5-j%5) == 1)) for i in V]
    def minima(size, leaks):
        # By monotonicity it suffices to exclude the preceding size.
        def works(s):
            return all(clears(N,s,L) for L in leaks)
        assert not any(works(mask(*p)) for p in combinations(V,size-1))
        return {mask(*p) for p in combinations(V,size) if works(mask(*p))}
    ordinary = minima(4,[0])
    robust = minima(5,[1 << i for i in V])
    column = mask(0,5,10,15)
    assert column in ordinary and all(not subset(column,t) for t in robust)
    assert mask(0,1,2,7) in ordinary and mask(0,1,2,4,7) in robust
    print('Grid example: choosing the ordinary minimum changes the answer.')

def run():
    trials = exhaust(G,G11,1), exhaust(H,H9,2)
    assert trials == (24576,23552), trials
    print(f"Chronological simulation: {sum(trials):,} trials on G and H passed.")
    two_sites()
    for t in range(2,7):
        path(t)
    print('One construction per frontier point and the worst-case example passed for t = 2,...,6.')
    grid_example()

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Please run with assertions enabled")
    run()
