# How far apart can two unresolved vertices be?

Take two vertices $x,y$ of one unweighted tree. Suppose they are still the same color after $r$ rounds of distance refinement, although no automorphism sends $x$ to $y$. Fix their distance $D\ge1$. What is the smallest possible order of the tree? At the ten-vertex minimum for one uniform round, [exactly two trees](unique.md#the-two-smallest-single-trees) occur. Their unresolved vertices are one and three edges apart.

For a uniform start and $r\ge2$, the exact answer is

$$
\boxed{N_{\min}(r,D)=\frac{7\cdot4^r+2}{3}+D-1.}
$$

With eccentricity as the initial color this also holds at $r=1$. Each extra edge of separation costs one extra vertex. At the [single-tree minimum](exact-rounds.md) the two vertices must be the endpoints of the central edge for $r\ge2$. Conversely at every larger order the maximum distance is attained. All the examples split in round $r+1$.

**One uniform round has a parity exception.** The answer is $D+7$ for odd $D\ge3$, and $D+9$ for even $D$ or $D=1$.

| Distance $D$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| One uniform round | 10 | 11 | 10 | 13 | 12 | 15 | 14 |
| One round from eccentricities | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| Two rounds, either start | 38 | 39 | 40 | 41 | 42 | 43 | 44 |
| Three rounds, either start | 150 | 151 | 152 | 153 | 154 | 155 | 156 |

This gives a concrete distinction between the two initializations, even though the unrestricted minima coincide.

In the [offline explorer](thresholds.html), select **Compare two vertices**, set **Rounds tied** to 1 and move the distance from 2 to 3. The smallest tree shrinks by one vertex.

## A proof by counting the connecting path

Write $p=p_{r-1}=(14\cdot4^{r-1}-2)/3$. Use the [ancestor labels](uniform.md) available after $r$ rounds. They have three properties. Equal labels imply equal subtree sizes. Labels give the labels of all ancestors. For equally labelled roots, if their descendant histograms differ then at least $p$ entries on one side cannot be matched.

Consider ancestors $a,b$ of $x,y$ at the same eccentricity, with $a\ne b$. They have equal labels. The paths down from them to $x,y$ both have length $t$ and match in label at **every** step. The subtrees at $a,b$ are disjoint, and the open path between $a,b$ lies outside them. If their common size is $s$, then

$$
2s+d(a,b)-1\le N,\qquad D\le d(a,b)+2t.
$$

Suppose $N<2p+1+D$. Then $s\le p+t$. The two downward paths already supply $t+1$ matched entries, leaving fewer than $p$ available for a discrepancy. The two subtree histograms must agree.

The same reasoning applies inside these branches. A descendant subtree off the designated path misses every vertex of that path, leaving it at most $p$ vertices. Matching roots use one of those vertices. On the path, moving down $i$ edges reduces the available size by at least $i$, exactly what is needed to repeat the estimate. Thus all equally labelled descendant pairs have matching inventories. Restricting them by depth recovers the entire downward structure. Matching the branches along the two paths gives a symmetry taking $x$ to $y$, a contradiction.

[Corridor](Corridor.lean) counts the paths. [ChainCredit](ChainCredit.lean) formalizes the shared entries and reconstruction. [Spacing](Spacing.lean) applies the proof to both initializations.

## Attaining the bound

Take the two forests $A_{r-1}$ and $B_{r-1}$ from the [pair construction](exact-rounds.md#where-the-number-comes-from). Join the endpoints of a path of length $D$ to the roots of their respective forests. This uses $2p+D+1$ vertices. The two endpoint labels agree through round $r$. One more round sees a marked child at one end only.

When $D$ is odd the midpoint is an edge. When $D$ is even it is a single vertex. [LongArms](LongArms.lean) extends the two arms equally. [CentralRoot](CentralRoot.lean) handles the extra center and the degree test away from it. [AtDistance](AtDistance.lean) proves exactness in both cases.

For $r\ge2$ these witnesses also minimize the [number of unmatched input entries](rows.md#equality-at-every-separation) when the two colors first split. Exactly the $D+1$ path entries can be matched by reversing the path.

## Why one uniform round is different

An endpoint now knows only the histogram of distances. For each vertex $z$, draw a directed arrow from $a=d(x,z)$ to $b=d(y,z)$. Equal histograms say that at every number, the incoming and outgoing counts agree.

The $D+1$ vertices on the path already balance in reverse pairs. Ignore them and all loops $a=b$. Every remaining arrow has $a+b=D+2h$, where $h$ is the distance to the path. If $h>1$, there must also be an arrow $(a-1,b-1)$, supplied by the next vertex toward the path.

Suppose at most seven vertices lie outside the path, or at most five for odd $D$. [The cycle argument](Trails.lean) proves that the arrows balance in **reverse pairs** individually.

1. If there are any arrows, the smallest endpoint forces a reversed pair. Both an incoming and an outgoing arrow there must have $h=1$.
2. Cancel all opposite pairs. Any nonempty remainder is a circulation with at most five arrows, no loops and no reversed pair. It must be a single cycle of length three, four or five.
3. At most five original arrows allow only a triangle with one canceled pair. For six or seven original arrows the hypothesis gives even $D$. All vertices of the cycle have the same parity, also true for a triangle because an odd cycle cannot alternate parities. The predecessor of any cycle arrow of height above one must therefore come from a canceled pair.
4. With one canceled pair only one cycle arrow can have height above one. Two consecutive arrows of height one would reverse each other. For a triangle with two canceled pairs the three sums $a+b$ on the cycle are distinct. This would require two different heights above one. The higher supporting pair itself needs a predecessor pair, so the two supporting pairs would have opposite parities. They cannot both support the cycle. [ShortCycles](ShortCycles.lean) checks the arithmetic and [Circulation](Circulation.lean) proves the cancellation step.

Why does reversal help? For $a\ne b$, the [tree four-point inequality](FourPoint.lean) implies

$$
E(z)+D=E(x)+\max(a,b)
$$

when $E(x)=E(y)$. So reversal preserves eccentricity. Equidistant vertices can match to themselves. [PathRows](PathRows.lean) and [ParityBound](ParityBound.lean) turn this into a one-round match **with** eccentricities. Its lower bound $D+9$ now contradicts the assumed order. For $D=1$ we use the unrestricted ten-vertex minimum.

### The six extra vertices

For $D=2j+3$, start with a path from $x$ to $y$ of length $D$. Attach three pendant paths. At distance $j$ from $x$ attach two new vertices in a chain. At distance $j$ from $y$ attach a single leaf. At distance $j+1$ from $y$ attach three vertices in a chain.

The distances from $x$ and $y$ to these six vertices are as follows, after subtracting $j$ in each column.

| Attachment | Distance from $x$ minus $j$ | Distance from $y$ minus $j$ |
|---|---:|---:|
| Two-vertex chain | 1 | 4 |
| | 2 | 5 |
| Leaf | 4 | 1 |
| Three-vertex chain | 3 | 2 |
| | 4 | 3 |
| | 5 | 4 |

The columns have the same multiset. The row $(2,5)$ has no reverse. The eccentricity identity rules out a match in the next round. [OddRows](OddRows.lean) proves this for arbitrary $j$. [FirstDistance](FirstDistance.lean) checks the ten-vertex example and [FirstLaw](FirstLaw.lean) proves the complete first-round formula.

## Earlier work

We are grateful to Mowshowitz and Dehmer for identifying the smallest order before adding the distance constraint. [Figure 3 and the following paragraph (2015)](https://www.mdpi.com/1099-4300/17/3/1054) give the unrestricted one-round minimum under the name Hosoya equivalence. [The Hosoya Entropy of Graphs (2019), Section 2](https://www.mdpi.com/2073-8994/11/8/1013) also discusses the distinction between this partition and automorphism orbits. The distance constraint is additional. I found no matching prescribed-distance formula in searches for Hosoya equivalence, nonsimilar vertices, distance profiles, distance degree sequences or shortest-path refinement. Priority remains open.
