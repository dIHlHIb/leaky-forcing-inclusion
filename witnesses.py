"""Check the small hand certificates, including the coefficients for all leak counts."""
from itertools import product
from string import ascii_uppercase
from check import G, H, enumerate_sets, mask, minimum, subset

def read(s):
    assert len(set(s)) == len(s) and set(s) <= set("0123456789a")
    return mask(*(int(ch, 16) for ch in s))

def boundary(N, F):
    return mask(*(i for i, nb in enumerate(N)
                  if not F >> i & 1 and (nb & F).bit_count() == 1))

def play(N, start, line):
    s, used = read(start), 0
    for edge in line.split():
        i, j = (int(ch, 16) for ch in edge)
        assert s >> i & 1 and N[i] & ~s == 1 << j
        s |= 1 << j
        used |= 1 << i
    assert s == (1 << len(N))-1
    return s ^ used

def one_leak():
    N = enumerate_sets(G,1)[0]
    traps = {'04':'0146', '5a':'125a', '3':'139', '7':'1678'}
    assert {i for i,nb in enumerate(N) if nb.bit_count() == 2} == set(map(
        lambda c: int(c,16), ''.join(traps)))
    for sources, stop in traps.items():
        assert not boundary(N,2047 ^ read(stop))
        for ch in sources:
            assert subset(N[int(ch,16)] | read(ch),read(stop))
    play(N, '013', '04 39 46 92 2a 68 87 15')
    plans = {'1357':'64 40 01 2a 87 93 a5', '3579':'64 40 01 2a 87 a5 13',
             '3578':'64 40 01 2a 93 a5 17', '027a':'64 40 93 31 87 15 5a',
             '4567':'93 31 2a 87 a5 10 04'}
    leaks = 0
    for targets, line in plans.items():
        assert play(N, '2689', line) == read(targets)
        leaks |= read(targets)
    assert leaks == 2047
    assert (play(N,'01379','04 46 78 62 15 5a') |
            play(N,'01379','04 46 92 2a a5 18') |
            play(N,'01379','78 86 92 2a 64 a5')) == 2047
    labels = ascii_uppercase[:19]
    sets = '78 235 239 259 359a 048 0245 0256 0267 0369 1479 148a 2567 0136a 0169a 0234 0567a 13467 13468'
    forts = dict(zip(labels, map(read, sets.split()), strict=True))
    for F, v in zip(forts.values(), '66a36798a853477a955', strict=True):
        assert boundary(N, F) == read(v)
    pairs = '23 25 29 2a 35 39 59'.split()
    for x, row in [('7','FLO JL FLN FJS FLO HL FLN'), ('8','KOQ JKN NQR JKR IKO GIMQ IPR')]:
        for p, word in zip(pairs, row.split(), strict=True):
            left = 2047
            for label in word:
                assert not read(x+p) & forts[label]
                left &= forts[label]
            assert left == (read('6') if x+p == '829' else 0)
    for s, f in zip('268 269 289 689'.split(), '1479a 0478 01367a 02345'.split(), strict=True):
        assert not read(s) & read(f) and not boundary(N,read(f))
    print('G: hand certificates passed')

def more_leaks():
    N = enumerate_sets(H,2)[0]
    play(N, '135', '17 52 78 30 04 26')
    # With one white per class in F, the boundary is w + (ell - 2) * u.
    def coeff(F):
        return (boundary(N,F).bit_count(),
                sum(((N[i] | (1 << i)) & F).bit_count()==1 for i in (0,1,2,8)))
    ordinary = list(map(read, '258 347 1567 02456 01457 1345 1278 01236'.split()))
    misses = '1567 1567 1345 1278 01236 01236 1567 1567 02456'.split()
    for (x,y), f in zip(product('258','347'), misses, strict=True):
        assert read(f) in ordinary and not read(x+y) & read(f)
    for s,f in zip('038 138 368'.split(), '1567 02456 01457'.split(), strict=True):
        assert read(f) in ordinary and not read(s) & read(f)
    robust = list(map(read, '0 1 46 67 256 28 58 345 347 357'.split()))
    assert all(coeff(f) == (0,0) for f in ordinary)
    for f in robust:
        w,u = coeff(f)
        assert w <= 2 and u <= 1
    d = read('01368')
    weights = {read(s):w for w,row in enumerate(
        ['4 5 27 47 57 245 247 457', '7 24 25 45 257 2457', '2'],3)
        for s in row.split()}
    assert len(weights)==15
    for f in range(1,512):
        w,u = coeff(f)
        if not f & d:
            assert w == weights[f] and u >= 1
    def hits(s, forts):
        return all(s&f for f in forts)
    for s in range(512):
        if s.bit_count() <= 2 or (s.bit_count()==3 and subset(s,d)):
            assert not hits(s,ordinary)
        if s.bit_count() <= 5:
            assert hits(s,robust) == (s==d)
    print('H: checked both boundary coefficients for the clique argument.')

def three_leaks():
    """Expand the four cliques for ell = 3 and enumerate all 8192 seed masks."""
    labels = [0,1,2,3,4,5,6,7,8,0,1,2,8]
    rows = []
    for i, a in enumerate(labels):
        rows.append([j for j,b in enumerate(labels) if i < j and
                     (a == b or max(a,b) in H[min(a,b)])])
    _, X, Y, _, _ = enumerate_sets(rows,3)
    A, B = minimum(X), minimum(Y)
    assert len(A) == 64 and all(s.bit_count() == 7 for s in A)
    assert len(B) == 2 and all(s.bit_count() == 9 for s in B)
    assert not any(subset(a,b) for a,b in product(A,B))
    print('H_3: 64 ordinary minima of size 7, two leaky minima of size 9, no inclusion.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Please run with assertions enabled')
    one_leak()
    more_leaks()
    three_leaks()
