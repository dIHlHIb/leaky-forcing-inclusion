#let title = [Minimum leaky forcing sets need not contain#linebreak()
  minimum zero forcing sets]
#set document(title: "Minimum leaky forcing sets need not contain minimum zero forcing sets",
  author: "dIHlHIb", date: none)
#let ink = rgb("#19202a")
#let blue = rgb("#134d71")
#let gray = rgb("#505d6b")
#let rule = rgb("#9baab5")
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 24mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 9pt, fill: gray)
    [#smallcaps[Minimum leaky forcing sets] #h(1fr) #counter(page).display()]
    v(3pt)
    line(length: 100%, stroke: 0.45pt + rule)
  },
  footer: context if counter(page).get().first() == 1 {align(center)[1]})
#set text(font: "Libertinus Serif", size: 11pt, lang: "en", fill: ink)
#set par(justify: true, leading: 0.58em, spacing: 0.93em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 14pt, below: 9pt, breakable: false)[
  #text(size: 14pt, weight: "bold", fill: blue)[#counter(heading).display() #h(3pt)#it.body]]
#show raw: set text(font: "DejaVu Sans Mono", size: 0.855em)
#show link: set text(fill: blue)
#let stmt(name, body) = block(above: 10pt, below: 9pt, breakable: false)[
  #text(weight: "bold", fill: blue)[#name.] #emph(body)]
#let qed = box(width: 0.62em, height: 0.62em, stroke: 0.6pt + ink)
#let finish = [#h(1fr)#qed]
#let proof = emph[Proof.]
#let lab = text.with(weight: "bold", fill: blue)
#let header = text.with(weight: "bold", size: 10pt)
#let hr = table.hline(stroke: 0.6pt + gray)
#let mid = table.hline(stroke: 0.4pt + rule)
#let tbl(body) = block(width: 100%, above: 8pt, below: 8pt, breakable: false)[
  #set text(size: 10.5pt)
  #align(center,body)]
#set table(stroke: none, align: center + horizon, inset: (x: 8pt, y: 4pt))
#let drawing(coords, edges, seeds) = {
  let xy(p) = (p.at(0) * 1pt, p.at(1) * 1pt)
  box(width: 194pt, height: 144pt, {
    for (i, row) in edges.enumerate() {
      for j in row {
        place(top+left, line(start: xy(coords.at(i)), end: xy(coords.at(j)), stroke: 0.8pt + gray))
      }
    }
    for (i, pos) in coords.enumerate() {
      let filled = seeds.contains(i)
      place(top+left, dx: pos.at(0)*1pt - 8pt, dy: pos.at(1)*1pt - 8pt,
        circle(radius: 8pt, fill: if filled {blue} else {white},
          stroke: 0.85pt + if filled {blue} else {ink}, inset: 0pt,
          align(center+horizon, text(size: 10pt, weight: "bold",
            fill: if filled {white} else {ink}, if i == 10 {"a"} else {str(i)}))))
    }
  })
}
#let G = drawing(((12,41),(64,23),(180,79),(82,51),(12,115),(121,11),
      (64,133),(37,54),(55,79),(100,79),(168,33)),
    ((1,4),(2,3,5,7,8),(6,9,10),(9,),(6,),(10,),(8,9),(8,),(),(),()),(2,6,8,9))
#let H = drawing(((64,12),(54,85),(177,89),(15,48),(155,12),(44,132),
      (148,47),(93,89),(95,47)),
    ((3,4),(3,7),(4,5,6,7,8),(5,8),(8,),(7,),(8,),(8,),()),(0,1,3,6,8))

#let graphs = grid(columns: (1fr, 1fr), gutter: 10pt, align: center, G, H,
    [$G$ #h(4pt) One leak], [$H$ #h(4pt) Two leaks])

#align(center, text(size: 20pt, weight: "bold", title))
#align(center, text(size: 12pt, fill: blue, weight: "bold")[dIHlHIb])
#v(6pt)
#block(inset: (x: 13pt))[
  #set text(size: 10.5pt)
  *Abstract.* For every positive integer $ell$ we construct a connected graph in which no
  minimum $ell$-leaky forcing set contains a minimum zero forcing set. This answers
  Problem 5.1 of Alameda, Kritschgau, Warnberg and Young. For one leak, a graph of order
  eleven has sixteen minimum zero forcing sets and a unique minimum one-leak set.
  For $ell >= 2$ the construction has order $4ell+1$. We also determine the exact cost
  of retaining a minimum zero forcing set on a connected family of bounded degree.
  On graphs of order $12t$ for $t>=2$, the least final size ranges from
  $5t$ through $6t+1$ as the initial minimum varies. A free choice needs only $4t+2$ vertices.
]
= The inclusion question

All graphs are finite, simple and undirected. Initially the vertices of a set $S$ are blue
and the others white. A blue vertex can *force* its unique white neighbor to turn blue.
After $S$ is chosen, an adversary designates $ell$ vertices as *leaks*. A leak may
turn blue but cannot force. We call $S$ an $ell$-leaky forcing set if, for each choice
of the leaks, a sequence of forces colors the graph blue. Write $Z_ell$ for the least
size of such a set, and $Z=Z_0$ for the ordinary zero forcing number. We take
$0 <= ell <= |V|$, so we may equivalently allow at most $ell$ leaks.

#stmt[Problem 5.1 of Alameda et al][For fixed $ell$, does every graph admit a pair
$S subset.eq T$ where $S$ is a minimum zero forcing set and $T$ is a minimum
$ell$-leaky forcing set?]

The examples in #link("https://arxiv.org/pdf/2008.06552#page=20")[[1, p. 20]]
show that prescribing one of the two minima can preclude inclusion.
The problem allows both sets to be chosen. Herrman [3, Question 1.3] studies
this question and gives positive results for several classes, including trees.
We prove that inclusion can fail even when the two minimum sizes differ by one.
This also rules out a general chain of nested minima starting at zero leaks
[3, preprint Question 5.5].

#align(center, graphs)
#align(center)[#text(size: 10pt)[*Figure 1.* Filled vertices form the unique minimum leaky set in each graph. The label `a` denotes 10.]]
#v(3pt)
For a nonempty set $F$ let $w(F)$ count the vertices outside $F$ with exactly one neighbor in
$F$. Call $F$ an $ell$-leaky *fort* if $w(F)<=ell$. A seed set succeeds exactly when it
meets every such fort [2, Proposition 2.7]. Indeed, leaking all the counted vertices
prevents the first force into a missed fort. Conversely, if the process stops with white
set $F != emptyset$, all the counted vertices must be leaks. This also proves that
adding seeds preserves success.

#pagebreak()
= One leak

We write a string of vertex labels for the set of its entries. In a list of moves,
`xy` denotes the force from $x$ to $y$. All labels refer to Figure 1.

#stmt[Theorem 1][The graph $G$ has $Z(G)=3$ and $Z_1(G)=4$.
Its unique minimum one-leak set $D_0=$ `2689` contains no minimum zero forcing set.]

#proof Since the minimum degree is two, a pair can start only if it consists of a
degree-two vertex and one of its neighbors. According as that vertex belongs to
`04`, `5a`, `3` or `7`, the pair lies in `0146`, `125a`, `139` or `1678`,
respectively. Each of these four larger sets also contains the entire closed
neighborhood of the degree-two vertex. In each case the complement is a nonempty
ordinary fort, so no such pair can succeed. The triple `013` succeeds by
`04 39 46 92 2a 68 87 15`. Hence $Z(G)=3$.

The following rows start at $D_0$. The vertices never used as sources in a row
can leak without affecting that sequence. Their union is the whole vertex set.

#tbl(table(columns: (auto,auto), align: left, hr,
  header[Forces in order], header[Unused sources], mid,
  [`64 40 01 2a 87 93 a5`], [`1357`],
  [`64 40 01 2a 87 a5 13`], [`3579`],
  [`64 40 01 2a 93 a5 17`], [`3578`],
  [`64 40 93 31 87 15 5a`], [`027a`],
  [`93 31 2a 87 a5 10 04`], [`4567`],hr))

For uniqueness, consider a one-leak set of size four. It must meet the following
nineteen forts. Each entry gives a fort followed in parentheses by the only outside
vertex having exactly one neighbor in it, which can be checked from Figure 1.

#tbl(table(columns: (auto,auto,auto,auto), align: left, hr,
  [A #h(3pt)`78 (6)`], [F #h(3pt)`048 (7)`], [K #h(3pt)`1479 (5)`], [P #h(3pt)`0234 (a)`],
  [B #h(3pt)`235 (6)`], [G #h(3pt)`0245 (9)`], [L #h(3pt)`148a (3)`], [Q #h(3pt)`0567a (9)`],
  [C #h(3pt)`239 (a)`], [H #h(3pt)`0256 (8)`], [M #h(3pt)`2567 (4)`], [R #h(3pt)`13467 (5)`],
  [D #h(3pt)`259 (3)`], [I #h(3pt)`0267 (a)`], [N #h(3pt)`0136a (7)`], [S #h(3pt)`13468 (5)`],
  [E #h(3pt)`359a (6)`], [J #h(3pt)`0369 (8)`], [O #h(3pt)`0169a (7)`], [],hr))

Fort A requires a vertex $x$ in `78`. If 2 is present, E requires another
vertex from `359a`. If 2 is absent, B, C and D require at least two of
`359`. Thus we may choose $x$ and one of the following pairs. Each entry gives
selected forts missed by those three vertices. The fourth must lie in the intersection
of the listed forts.

#tbl(table(columns: 8, hr, [$x$], [`23`],[`25`],[`29`],[`2a`],[`35`],[`39`],[`59`],mid,
  [7],[FLO],[JL],[FLN],[FJS],[FLO],[HL],[FLN],
  [8],[KOQ],[JKN],[*NQR*],[JKR],[IKO],[GIMQ],[IPR],hr))

For instance, F and L meet in `48`, which misses O. All fourteen intersections are
empty except N ∩ Q ∩ R $=$ `6`. That cell has $x=8$ and pair `29`, so the four must be $D_0$.
No smaller set can work, as it would extend to several different fours.
Finally the triples `268`, `269`, `289`, `689` respectively miss the ordinary
forts `1479a`, `0478`, `01367a`, `02345`. #finish

#pagebreak()
= Every higher leak count

Fix $ell >= 2$. In $H$ replace each vertex of $C=$ `0128` by a clique of order
$ell-1$ and leave each other vertex as a singleton. Join two classes completely
exactly when their labels are adjacent in $H$. Since $H$ is connected, so is
$H_ell$. It has $n=4(ell-1)+5=4ell+1$ vertices, with $H_2=H$.

#stmt[Theorem 2][We have $Z(H_ell)=n-6$ and $Z_(ell)(H_ell)=n-4$. None of the
$ell-1$ minimum $ell$-leaky forcing sets contains a minimum zero forcing set.]

#proof Two vertices in the same class form an ordinary fort, since every outside
vertex sees both or neither. Thus any successful set seeds all but at most one
vertex in each class. Let $B$ be the labels of the classes seeded in full. The seed
count is $n-9+|B|$. Inclusion of seed sets implies inclusion of their sets of full
classes.

For nonempty $F subset.eq V(H) without B$, take the unique white vertex from
each class indexed by $F$. The number of outside vertices seeing
exactly one vertex of this set is
$ w_(H)(F)+(ell-2) u(F), quad
  u(F)=|{i in C : |N_(H)[i] inter F|=1}|, $
where $N_(H)[i]$ is a closed neighborhood. This is the special case of Wang [4, Eq. (10)]
with four classes of order $ell-1$ and five singletons. To see it directly, mark one representative
per class, choosing the white vertex whenever present. Representatives outside
$F$ contribute $w_(H)(F)$. In each class indexed by $i in C$, the $ell-2$ other
vertices each see exactly $|N_(H)[i] inter F|$ of the chosen whites. This accounts
for every potentially missed fort, since all subsets of the initial whites arise this way.

#lab[Ordinary forcing.] The choice $B=$ `135` works. On $H$ use
`17 52 78 30 04 26`. Each source class is already full when used, so this lifts to
$H_ell$. For the lower bound, each of the sets
#align(center)[`258   347   1567   02456   01457   1345   1278   01236`]
has $w_H=u=0$, by Figure 1. Thus $B$ must meet all eight. The first two are
disjoint. For a pair taking one element from each, the following entries are
missed sets.
#tbl(table(columns: 4, hr, [], [3], [4], [7], mid,
  [2], [`1567`], [`1567`], [`1345`],
  [5], [`1278`], [`01236`], [`01236`],
  [8], [`1567`], [`1567`], [`02456`],hr))

#lab[Leaky forcing.] The following sets have $w_H<=2$ and $u<=1$, so each must meet $B$.
#align(center)[`0   1   46   67   256   28   58   345   347   357`]
Suppose $|B|<=5$. Besides 0 and 1 it has at most three places. Omitting 6
requires 4 and 7, then 8 to meet both `28` and `58`, missing `256`.
With 6 present, omitting 8 requires 2 and 5, missing `347`. With 6 and 8 present
the remaining place must meet `345`, `347` and `357`, forcing 3.

Conversely take $B=$ `01368`. On the fifteen nonempty subsets of `2457`,
$w_H$ is at least three. More explicitly, the values read from Figure 1 are
#tbl(table(columns: (auto,auto), align: left, hr,
   [$w_H$], [Subsets],mid,
   [3],[`4   5   27   47   57   245   247   457`],
   [4],[`7   24   25   45   257   2457`],
   [5],[`2`],hr))
Each has $u>=1$. Indeed 0 sees 4 alone
and 1 sees 7 alone among these labels. On a subset of `25` containing 2 use 8,
and on `5` use 2. Thus the boundary has size at least $3+(ell-2)=ell+1$. Only the
omitted vertex in class 2 can vary, giving $ell-1$ minima. An ordinary minimum
contained in any of these would have three full classes in `01368`. A triple inside
`01368` meeting `258` and `347` must contain 8 and 3. The possible triples
`038`, `138`, `368` miss `1567`, `02456`, `01457`, respectively. #finish

#pagebreak()
= Retaining the initial set on a path of hubs

Let $X_t$ consist of $t>=2$ disjoint copies $G_i$ of $G$, with one new hub $h_i$
adjacent to all of $G_i$ at each *site* $i$. Join consecutive hubs to form a path.
Thus $X_t$ is connected of order $12t$ and maximum degree 12 if $t=2$, and 13
otherwise. A set is *ordinary* if it is zero forcing and *robust* if it tolerates
one leak. We require two sets $S subset.eq T$ on the same graph, where $S$ is
ordinary and $T$ is robust. We first choose both sets together.

#stmt[Theorem 3][For integer upper bounds $b,c$, such a pair with
$|S|<=b$ and $|T|<=c$ exists if and only if
$ b>=3t+1, quad c>=4t+2, quad b+c>=8t+1. $
In particular $Z(X_t)=3t+1$ and $Z_1(X_t)=4t+2$. A minimum ordinary start
requires at least $5t$ vertices in the final set, and some such start attains this.]

#proof We separate the local forcing requirement from the propagation along the path.
For a seed set $U$ let $U_i=U inter V(G_i)$. Say that $U_i$ is *saturated* if it
contains the closed neighborhood in $G_i$ of at least one vertex. Call site $i$
*active* if $h_i in U$ or $U_i$ is saturated.

#lab[Local restriction.] If $U$ works for $k in {0,1}$ leaks, so does each $U_i$
on $G_i$. Indeed, every local $k$-leaky fort has size at least two, since the
minimum degree of $G$ is two. The hub sees the whole fort and hence adds no witness.
No other external vertex sees it. It is therefore still a fort in $X_t$.

#lab[Starting the path.] In an inactive site every initially blue vertex sees
both the white hub and a white local neighbor. The first change there must come
from an adjacent hub. Thus an ordinary set needs an active site. A robust set
needs *both endpoints* active, since the sole neighboring hub of either endpoint
can be made the leak.

Conversely, with ordinary local sets, one active endpoint suffices in the absence
of leaks. Its hub starts blue or can be forced by a local seed. Once the hub is
blue, all local moves on $G_i$ are available. After the copy finishes, the hub
can force the next hub if it is white. Continue along the path.
With robust local sets and two active endpoints,
a local leak leaves one endpoint unaffected. Proceed from there, using local
robustness when the affected site is reached. For a hub leak, start both ends
and proceed inward up to the leaking hub. It can receive a force and its own
copy can finish without it sending one. This includes a leaking endpoint.

#lab[Counting.] No ordinary triple is saturated, since the closed neighborhoods of
degree-two vertices were trapped in the proof of Theorem 1. Nor is $D_0$ saturated.
Counting the hub with its own copy, each site costs at least 3 in $S$ and 4 in $T$,
with at least one more for activity
in the corresponding set. This proves the separate bounds. A combined cost of 7
would put an ordinary triple inside $D_0$. At an $S$-active site, $T$ is active
as well by inclusion, so the cost there is at least $4+5=9$. Summation proves
the third bound.

#lab[Attainment.] Write $P=$ `013`, $Q=$ `01379`. The set $P$ is ordinary.
Adding 9 to $P$ saturates vertex 3, so $Q$ is also saturated. The following sequences certify that
$Q$ is robust, since each vertex is unused as a source in at least one sequence.
#align(center)[`04 46 78 62 15 5a` #h(10pt) `04 46 92 2a a5 18` #h(10pt) `78 86 92 2a 64 a5`]
Use $(P,Q)$ at both ends, adding 9 to $S$ on the left. Choose $(D_0,D_0)$ at $r$
interior sites and $(P,Q)$ elsewhere. No hub is seeded. The preceding propagation
argument gives sizes $(3t+1+r,5t-r)$. The three bounds imply
$ max(0,5t-c) <= min(t-2,b-3t-1). $
Any integer $r$ between these limits meets both budgets. The choices $r=0$
and $r=t-2$ give the individual minima, and the sum bound at $b=3t+1$ gives
$c>=5t$. #finish

#pagebreak()
= The cost of a prescribed start

Let $cal(M)_t$ denote the minimum ordinary sets of $X_t$. For $S in cal(M)_t$ put
$ c(S)=min { |T| : S subset.eq T, quad T " is robust on " X_t }. $
The freedom to select $S$ matters even among sets of the same minimum size.

#stmt[Theorem 4][Counting labeled vertex sets, the distribution of final sizes is given by
$ sum_(S in cal(M)_t) x^(c(S)-5t) = 2(4+23x+x^2)(7+9x)(15+x)^(t-2). $
In particular every integer from $5t$ through $6t+1$ occurs, and no other size occurs.]

#proof A minimum ordinary set has exactly one active site, of cost four.
All other sites have ordinary triples and no hub. The active site must be an endpoint.
Otherwise, even after that site finishes, its hub would see two white neighbors,
and there could be no first change outside the site. At the active endpoint we
therefore have either a seeded hub and an ordinary triple or a saturated ordinary
four. Conversely all such choices work by the proof of Theorem 3.

For a local set $A$ let $m(A)$ be the least size of a robust superset on $G$, and
let $a(A)$ be the least such size with saturation required. The following finite
table gives all the needed local values. Its enumeration is detailed in Section 6.

#tbl(table(columns: 4, align: (left,center,center,left), hr,
  header[Type], [$m$], [$a$], header[Local sets], mid,
  [Triple], [5],[5],[`013 039 137 157 378 379 578`],
  [], [5],[6],[`015 02a 034 045 27a 346 456 57a`],
  [], [6],[6],[`05a`], mid,
  [Saturated four], [5],[5],[`0139 1378 1379 1578`],
  [],[6],[6],[`0134 0145 015a 025a 0346 0456 157a 257a`],hr))

By the proof of Theorem 3, robustness has two requirements. Each local set must be
robust and both ends must be active. Thus extension costs add independently over sites.
Consider each cost in excess of five and let a choice of excess $j$ contribute $x^j$.

- At an interior site the final cost is $m(A)$, giving $15+x$.
- At the initially inactive endpoint the final cost is $min(a(A),1+m(A))=a(A)$
  by the table. The second option seeds its hub. The factor is $7+9x$.
- At the initially active endpoint a saturated four stays saturated, giving
  $4+8x$. With a seeded hub we must retain it and pay $1+m(A)$, giving
  $x(15+x)$. Together these choices contribute $4+23x+x^2$.

There are two choices of active endpoint. Multiplication proves the formula.
Its coefficients are positive from degree zero through degree $t+1$. #finish

#lab[Two sites.] For $t=2$ the polynomial is $56+394x+428x^2+18x^3$.
Of the $896$ minimum ordinary sets, just $56$ extend to a minimum robust set.
The $18$ most expensive starts each need a final set of size $13$.

#lab[Two starts.] The construction with $r=0$ in Theorem 3 finishes at $5t$.
At the other extreme, take `05a` everywhere and seed just $h_1$ among the hubs.
Every copy needs at least six local vertices by the table. The saturated robust
six `01257a` in each copy, together with $h_1$, attains $6t+1$.

Thus the best and worst numbers of *additions* are $2t-1$ and $3t$, whereas
$Z_1(X_t)-Z(X_t)=t+1$. For $t=2$ a pair of minima exists. For $t>=3$
even the best minimum start incurs an excess of $t-2$ over $Z_1(X_t)$.

#pagebreak()
= Finite verification

The proofs of Theorems 1–3 can be checked directly from Figure 1. Here we give a
reproducible enumeration for the local table in Theorem 4 and a second way to check
the finite examples. With vertex $i$ represented by bit $i$, starting at bit zero,
the open neighborhood masks in vertex order are
#align(center)[
  $G$ #h(6pt) `18   429   1602   514   65   1026   788   258   194   76   36` \
  $H$ #h(6pt) `24   136   496   291   261   140   260   294   220`.
]

For each $k$, take the inclusion-minimal $k$-leaky forts. Every fort contains one,
so testing against these suffices. Proper submasks are smaller as integers.
Thus the following single forward pass over nonempty masks finds exactly these
forts. The second pass retains exactly the successful seed sets by Section 1.

#block(width: 100%, inset: (x: 12pt, y: 9pt), fill: rgb("#f3f6f8"))[
  #set text(size: 10.5pt)
  ```
  forts = []
  for F in 1,...,2^n - 1:
      w = count i outside F with popcount(N[i] AND F) = 1
      if w <= k and no member of forts is contained in F:
          append F to forts
  good[k] = all masks in 0,...,2^n - 1 meeting every member of forts
  ```
]

#tbl(table(columns: 6, hr, header[Graph], [$k$], header[Forts kept],
  header[Successful sets], header[Minimum size], header[Minimizers], mid,
  [$G$],[0],[25],[1542],[3],[16],
  [$G$],[1],[38],[726],[4],[1],
  [$H$],[0],[18],[301],[3],[4],
  [$H$],[2],[7],[28],[5],[1],hr))

For $G$, take the triples in `good[0]` and all fours there containing some
closed neighborhood. For each such $A$, scan all 726 members of `good[1]` and
retain those that contain $A$. Their minimum size is $m(A)$. Restricting the
minimum to those that also contain a closed neighborhood gives $a(A)$. This
yields the five rows of Section 5.

#lab[Supplement.] Run `python3 check.py` to replay the checks. The program
enumerates from edges.
The file `simulate.py` starts from the neighborhood masks and checks the resulting
families by individual legal forces for every initial set and every placement of
up to one leak on $G$ or two on $H$, a total of 48,128 trials.
The script `witnesses.py` checks the small certificates and the two coefficients
in the clique construction. A separate Lean 4.19 proof in
`Counterexample.lean` and its two imports proves Theorem 1 and certifies the
sixteen minimum triples. It verifies legal moves for the upper bounds and
non-entry into missed forts for the lower bounds, using kernel reduction.
The Lean proof covers $G$ alone. The arguments for arbitrary $ell$ and $t$ are mathematical
proofs. Theorem 4 also uses the finite enumeration above.

#v(6pt)
#text(size: 14pt, weight: "bold", fill: blue)[References]
#v(2pt)
#let ref(n, body) = block(above: 6pt, below: 6pt)[
  #set text(size: 10.4pt)
  #grid(columns: (18pt,1fr), [[#n]], body)]
#ref(1)[J. S. Alameda, J. Kritschgau, N. Warnberg and M. Young.
On leaky forcing and resilience. #link("https://doi.org/10.1016/j.dam.2021.09.005")[_Discrete Applied Mathematics_ *306* (2022), 32–45].
Problem 5.1 in #link("https://arxiv.org/pdf/2008.06552#page=20")[arXiv:2008.06552v1].]
#ref(2)[S. Dillman and F. Kenter. Leaky forcing: A new variation of zero forcing.
#link("https://arxiv.org/pdf/1910.00168#page=4")[arXiv:1910.00168v1] (2019).
Published with J. S. Alameda in _Australasian Journal of Combinatorics_ *88* (2024), 308–326.]
#ref(3)[R. Herrman. The $(d-2)$-leaky forcing number of $Q_d$ and $ell$-leaky forcing
number of $"GP"(n,1)$. #link("https://doi.org/10.1016/j.disopt.2022.100744")[_Discrete Optimization_ *46* (2022), 100744].
Preprint #link("https://arxiv.org/pdf/2202.12671")[arXiv:2202.12671v1].]
#ref(4)[X. Wang. #link("https://www.researchgate.net/publication/405317381_Modular_Compression_of_Leaky_Forts_and_Leaky_Forcing_Polynomials")[Modular Compression of Leaky Forts and Leaky Forcing Polynomials].
Preprint, May 2026, §5, Eq. (10).]

#v(6pt)
#line(length: 100%, stroke: 0.45pt + rule)
#text(size: 9.5pt, fill: gray)[
  © 2026 dIHlHIb. Text and figures under
  #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]. Code and Lean proofs under MIT. #linebreak()
  AI assisted the research, writing, proofs and checks. No human review has taken place.]
