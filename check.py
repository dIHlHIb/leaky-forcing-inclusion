"""Offline replay. Run python3 check.py from the distribution directory."""
from collections import Counter, defaultdict
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

# Neighbors with larger labels, in order from vertex 0.
G = [(1,4), (2,3,5,7,8), (6,9,10), (9,), (6,), (10,), (8,9), (8,), (), (), ()]
H = [(3,4), (3,7), (4,5,6,7,8), (5,8), (8,), (7,), (8,), (8,), ()]

def mask(*xs):
    return sum(1 << i for i in xs)

def subset(a, b):
    return a & b == a

def enumerate_sets(rows, k):
    n = len(rows)
    V = range(n)
    N = [mask(*row) for row in rows]
    for i, row in enumerate(rows):
        assert len(set(row)) == len(row) and all(i < j < n for j in row)
        for j in row:
            N[j] |= 1 << i
    U = range(1 << n)
    w = [sum((F >> i & 1) == 0 and (F & N[i]).bit_count() == 1 for i in V)
         for F in U]
    def minimal_forts(d):
        forts = []
        for F in U:
            if F and w[F] <= d and not any(subset(A, F) for A in forts):
                forts.append(F)
        return forts
    def successful(forts):
        return [s for s in U if all(s & F for F in forts)]
    A, B = minimal_forts(0), minimal_forts(k)
    return N, successful(A), successful(B), A, B

def minimum(sets):
    m = min(map(int.bit_count, sets))
    return [s for s in sets if s.bit_count() == m]

def active(N, s):
    return any(subset(nb | (1 << i), s) for i, nb in enumerate(N))

def tag(s):
    return ''.join(ch for i, ch in enumerate('0123456789a') if s >> i & 1)

def verify(rows, k, D, counts):
    N, X, Y, A, B = enumerate_sets(rows, k)
    reached = 1
    for _ in N:
        for i, nb in enumerate(N):
            if (reached >> i) & 1:
                reached |= nb
    assert reached == (1 << len(N))-1, 'graph disconnected'
    triples = minimum(X)
    assert (len(A), len(B), len(X), len(Y), len(triples)) == counts
    assert all(s.bit_count() == 3 and not subset(s, D) for s in triples)
    assert minimum(Y) == [D]
    print(f'n={len(N)}, leaks={k}, unique optimum={tag(D)}')
    print('ordinary minima:', *map(tag, triples))
    return N, X, Y, triples

def local_table():
    D = mask(2,6,8,9)
    N, X, Y, triples = verify(G, 1, D, (25,38,1542,726,16))
    assert min(map(int.bit_count, N)) == 2
    assert not any(active(N, s) for s in triples + [D])
    assert mask(0,1,3) in triples and mask(0,1,3,7,9) in Y and N[3] == mask(1,9)
    assert mask(0,1,2,5,7,10) in Y and active(N, mask(0,1,2,5,7,10))
    fours = [s for s in X if s.bit_count() == 4 and active(N, s)]
    def costs(s):
        opts = [t for t in Y if subset(s,t)]
        return (min(t.bit_count() for t in opts),
                min(t.bit_count() for t in opts if active(N,t)))
    table = defaultdict(list)
    interior, inactive, occupied = Counter(), Counter(), Counter()
    for s in triples + fours:
        m, a = costs(s)
        table[s.bit_count(),m,a].append(tag(s))
        if s.bit_count() == 3:
            interior[m] += 1
            inactive[min(a,1+m)] += 1
            occupied[1+m] += 1  # retain the seeded hub
        else:
            assert a == m
            occupied[m] += 1
    assert interior == {5:15, 6:1}
    assert inactive == {5:7, 6:9}
    assert occupied == {5:4, 6:23, 7:1}
    assert table[3,6,6] == ['05a']
    return {key:' '.join(sorted(group)) for key,group in table.items()}


def check_printed(table, G11, H9):
    """Check drawing inputs, masks, the Markdown adjacency list and the local cost rows."""
    md = (ROOT / 'note.md').read_text(encoding='utf-8')
    typ = (ROOT / 'note.typ').read_text(encoding='utf-8')
    lean = (ROOT / 'Forcing.lean').read_text(encoding='utf-8')
    for rows, neighbors, seeds in [(G,G11,(2,6,8,9)), (H,H9,(0,1,3,6,8))]:
        drawing = f'{tuple(rows)},{seeds})'.replace(' ','')
        assert drawing in typ, 'edges or filled vertices in Figure 1'
        masks = '   '.join(map(str,neighbors))
        assert masks in md and masks in typ, 'neighborhoods in Section 6'
    assert str(G11).replace(' ','') in lean, 'Lean graph differs'
    for i, nb in enumerate(G11):
        other = f'`{tag(H9[i])}`' if i < 9 else '—'
        assert f'| {i:x} | `{tag(nb)}` | {other} |' in md, f'neighbors of vertex {i}'
    assert len(table) == 5
    for (size,m,a), labels in sorted(table.items()):
        kind = 'Triple' if size == 3 else 'Saturated four'
        assert f'| {kind} | {m} | {a} | `{labels}` |' in md, labels
        assert f'[{m}],[{a}],[`{labels}`]' in typ, labels
    print('Drawing inputs, masks and local rows agree. Local counts match the expected factors.')


def integrity():
    expected = set(""".gitattributes README.md LICENSE.md LICENSE-MIT CHANGES.md LITERATURE.md
        note.md note.typ note.pdf graphs.svg Forcing.lean Certificates.lean
        Counterexample.lean check.py simulate.py witnesses.py""".split())
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='ascii').splitlines():
        digest, name = line.split('  ')
        if name not in expected:
            raise SystemExit(f'Unexpected or repeated manifest entry: {name}')
        expected.remove(name)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'SHA-256 mismatch: {name}')
    if expected:
        raise SystemExit(f'Missing manifest entries: {sorted(expected)}')
    print('SHA256SUMS passed.')


def run_tool(args, *, data=None, env=None):
    result = subprocess.run(args, cwd=ROOT, env=env, input=data,
                            stdout=subprocess.PIPE, timeout=30)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout)
        raise SystemExit(f'{Path(args[0]).name} failed (exit {result.returncode})')
    return result.stdout


def check_proof():
    lean = os.environ.get('LEAN') or 'lean'
    if not shutil.which(lean) or b'version 4.19.0,' not in run_tool([lean,'--version']):
        raise SystemExit('Lean 4.19.0 required. Set LEAN to the executable or put it on PATH.')
    modules = ['Forcing','Certificates','Counterexample']
    build = Path(tempfile.mkdtemp(prefix='.lean-',dir=ROOT))
    env = dict(os.environ, LEAN_PATH=str(build))
    try:
        for module in modules:
            target = build / (module + '.olean')
            report = run_tool([lean,'-j1','-o',target,module+'.lean'], env=env)
            if not target.is_file() or b'warning:' in report:
                raise SystemExit(f'Unexpected Lean output for {module}: {report!r}')
        lines = report.decode().splitlines()
        for name in ['simple','census','minimum_zero','minimum_one','counterexample']:
            axioms = 'propext' if name in ('simple','census') else 'propext, Quot.sound'
            if f"'Leaky.{name}' depends on axioms: [{axioms}]" not in lines:
                raise SystemExit(f'Unexpected axiom report: {lines}')
        print('Lean 4.19.0 rebuilt all three modules.', lines[-1])
    finally:
        for module in modules:
            (build / (module + '.olean')).unlink(missing_ok=True)
        build.rmdir()


def check_typesetting():
    typst = os.environ.get('TYPST') or 'typst'
    if not shutil.which(typst) or run_tool([typst,'--version']).split()[1] != b'0.15.1':
        raise SystemExit('Typst 0.15.1 required. Set TYPST or put it on PATH.')
    command = [typst,'compile','--ignore-system-fonts','-j','1','-f']
    pdf = run_tool(command + ['pdf','note.typ','-'])
    fig = run_tool(command + ['svg','-','-'], data=b'''#import "note.typ": graphs, ink
#set page(width: 160mm, height: auto, margin: (x: 0pt, y: 8pt), fill: white)
#set text(font: "Libertinus Serif", size: 11pt, fill: ink)
#graphs
''')
    for name, rebuilt in [('note.pdf',pdf), ('graphs.svg',fig)]:
        if rebuilt != (ROOT / name).read_bytes():
            raise SystemExit(f'Typst output differs: {name}')
    print('Typst 0.15.1 reproduced note.pdf and graphs.svg byte for byte.')


def main():
    if sys.version_info < (3,10) or not __debug__:
        raise SystemExit('Use Python 3.10+ with assertions enabled.')
    sys.dont_write_bytecode = True
    integrity()
    import simulate
    import witnesses
    table = local_table()
    verify(H, 2, mask(0,1,3,6,8), (18,7,301,28,4))
    check_printed(table, simulate.G11, simulate.H9)
    simulate.run()
    witnesses.one_leak()
    witnesses.more_leaks()
    witnesses.three_leaks()
    check_typesetting()
    check_proof()
    print('PASS')


if __name__ == '__main__':
    main()
