# How many rounds do all walk counts buy?

**For every $r\ge1$ there are two subcubic trees that first separate in round $r$, even when every update sees the number of walks of every length between every pair of vertices.** The very same pair has an exact threshold for sequential vertex choices and for deletion spectra.

[Matching logarithmic upper bound](logarithmic.md) · [Lean statement](Depth.lean) · [Independent calculation](rounds.py) · [Deletion spectra](README.md) · [Prior work](priority.md)

| First distinguishing round | Vertices per tree | Successful sequential choices | First different deletion deck |
|---:|---:|---:|---:|
| 1 | 47 | 1 | 2 |
| 2 | 191 | 2 | 4 |
| 3 | 767 | 3 | 8 |
| 4 | 3,071 | 4 | 16 |
| $r$ | $12\cdot4^r-1$ | $r$ | $2^r$ |

**Every sufficiently large order works.** For fixed $r$ the three thresholds above also hold at **every** order $N\ge 12\cdot4^r+5$. For instance, one pair of 1,000-vertex trees first separates in walk round three, permits exactly three adaptive choices and first differs at eight deletions. These are existence results. We do not claim minimality.

## Fixing the order and working inside a single tree

[Play.everyRound](EveryRound.lean) joins the original tree to a variable-length stem ending in two sibling leaves. There are two reasons for that choice. The stem's three initial determinant coefficients are always $(16,16,16)$, and attaching it preserves a nonzero leading difference modulo five. The two leaves create no extra marks in the walk test. [JoinMarks](JoinMarks.lean) and [LongStem](LongStem.lean) check the boundary between the two parts. [Play.everyPair](AllSpectral.lean) gives the result in the same tree model as the [upper bounds](logarithmic.md).

There is a related test **inside one tree**. Put a fresh parent over each member of the original pair and join those parents to a new common root. The two parents are in distinct automorphism orbits but agree in walk color through round $r$. Exchanging the two branches preserves the answers for $r$ choices. Round $r+1$ counts two-step walks from each parent to the marked vertices, and the counts differ. This uses $24\cdot4^r+1$ vertices by [Play.spectralSplit](SpectralSplit.lean). Attaching the same stem gives every order $N\ge24\cdot4^r+7$ by [Play.everyOrbit](AllSpectral.lean).

Both constructions have maximum degree three. Together with [Tree.walkOrbit](OrbitBound.lean), they give a worst-case orbit identification time of $\log_4 N+O(1)$ even when $N$ is prescribed exactly. See the [exact thresholds for the eccentricity start](exact-rounds.md) for a related rule.

## The refinement rule

Write $W(u,v)=((A^k)_{uv})_{k\ge0}$, including length zero. At round zero each vertex $u$ has color $W(u,u)$. Each update retains that color and takes a multiset over **all** vertices, including $u$ itself,

$$
C_{j+1}(u)=\left(C_j(u),\ \{\!\{(W(u,v),C_j(v)):v\in V\}\!\}\right).
$$

Compare the multisets of vertex colors. There is no distinguished root or vertex numbering in the observation. [Profiles.lean](Profiles.lean) expresses equality by a bijection matching the multiset entries. The requirement that the current vertex maps to its counterpart also follows from the length-zero coordinate. The tree root is bookkeeping for the proof.

## Why no earlier round works

Start with two rootings $X,Y$ of the same eleven-vertex tree. The [seed certificate](Intertwine.lean) permits a change of rooting while preserving walk experiments made from outside the untouched seed. Join four copies under two new parents and a root. The alternatives are

~~~text
       •                 •
     /   \             /   \
    •     •           •     •
   / \   / \         / \   / \
  X   X Y   Y       X   Y Y   X
~~~

Use the resulting pair in place of $X,Y$ and repeat. The number of vertices plus one quadruples at each step.

Imagine that a matcher announces a bijection before you choose a vertex. Your choice fixes that match forever. It then announces another bijection consistent with all earlier choices. At every prefix all permitted [walk experiments](experiments.md) on the selected points must agree. This is stronger than finding a matching after seeing the whole set.

The first offer pairs the three upper vertices in place and pairs copies by type. If you select the first column, retain the two rows. If you select the second column, exchange the rows. In either case the chosen copy matches an identical copy. A choice among the top vertices permits retaining the rows. Any remaining unequal copies admit the previous round guarantee. [Play.advance](Adaptive.lean) implements this strategy. [Offers.lean](Offers.lean) and [Profiles.lean](Profiles.lean) prove consistency and turn $r$ offers into equal color multisets through round $r-1$. The first offer is used to match the vertex whose color we compare. Further offers match the vertices in successive updates.

## A short test at the exact round

The lower bound gives the observer infinitely many walk lengths. The following test only uses lengths up to three.

1. At round zero find the leaves. Their two-step return count is one.
2. In round one mark a vertex if there are no walks of lengths 0, 1 or 2 from it to a leaf and there are exactly four walks of length 3 to leaves.
3. In every subsequent round replace all marks simultaneously. Mark a vertex if it was unmarked and has exactly two length-2 walks to vertices marked in the previous round.

At the bottom of the construction the root of $X$ has one nearest leaf at distance two. The root of $Y$ has two. In the left tree the two parents see two and four nearest leaves at distance three. On the right they each see three. Thus exactly one parent on the left is marked, and none on the right. On later rounds the same pattern repeats two levels higher. Ignoring previously marked vertices matters because two-step walks can return to their starting point.

[WalkAction.lean](WalkAction.lean) derives the action of a matrix power from the pairwise walk counts. [ShortWalks.lean](ShortWalks.lean) proves equal colors force equal mark totals. [Rows.lean](Rows.lean), [Canopy.lean](Canopy.lean) and [Rounds.lean](Rounds.lean) account for **every vertex**, including backtracking and all boundary effects. At round $r$ the totals are 1 and 0. This also rules out an $(r+1)$st successful offer. Finally [Play.sharp](Depth.lean) identifies the pair with the earlier deletion construction and proves all three thresholds together.

For instance, run `python rounds.py`. At 767 vertices the two sequences of totals are $(8,2,1)$ and $(8,2,0)$. Agreement of these shorter lists alone would not prove the lower bound. The sequential strategy is what rules out every earlier test using the full update rule.

## Where the result stands

We thank the authors below for giving careful comparisons between the different ways of supplying walk information.

* [Arvind, Fuhlbrück, Köbler & Verbitsky, equation (2) and Theorem 4](https://arxiv.org/pdf/2310.04391#page=4) give the hierarchy and relate spectral projectors to walk counts. Their [journal version](https://doi.org/10.1007/s00037-025-00270-x) appeared in 2025. Our Lean result is for the explicit walk rule above. The translation to the spectral formulation uses the literature.
* [Gai, Du, Zhang, Maron & Wang, ICLR 2025, Corollaries 3.11 and 3.13](https://arxiv.org/pdf/2503.00485#page=6) **already proved strictness at every depth for general graphs**, with a linear lower bound on the required number of rounds in terms of graph order. Their parallel trees describe homomorphism tests. A test pattern and the graphs it distinguishes play different roles.
* [Lin, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) uses a closely related switch to delay distinguishability of leaf-distance samples. The tree pair here comes from our earlier [deletion threshold](threshold.md) construction, whose informal sequential observation motivated the proof.

I searched for follow-ups on the spectral hierarchy, walk-count refinement, spectral invariant graph networks, distance refinement on trees and round complexity. I found no source giving an exact separation at every round **with both inputs subcubic trees**, much less the simultaneous $2^r$ deletion threshold. The restricted input class and the link between the three tests look like the strongest contributions. General strictness was settled previously. This search does not establish priority.
