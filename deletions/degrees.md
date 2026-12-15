# What does a degree limit cost?

Two nonisomorphic trees agree through round $r$ if their vertex color histograms still agree. At each step a vertex retains its old color and takes the multiset of pairs (distance, old color) over all vertices. We consider two starts. Either give every vertex the same color or give each vertex its **eccentricity**, the distance to a farthest vertex. From round two onward the minimum order is the same for both starts. The first round has two exceptions.

| Degree cap | Formula for $r\ge2$ | Uniform round 1 | Eccentricity round 1 | Round 2 | Round 3 | Round 4 |
|---|---|---:|---:|---:|---:|---:|
| 3 | $(18\cdot4^r-6)/3$ | 20 | 22 | 94 | 382 | 1,534 |
| 4 | $(16\cdot4^r-4)/3$ | 18 | 20 | 84 | 340 | 1,364 |
| 5 or more | $(14\cdot4^r-2)/3$ | 18 | 18 | 74 | 298 | 1,194 |

[Uniform thresholds](UniformDegrees.lean) · [Eccentricity thresholds](CappedLaw.lean) · [Formulas](Narrow.lean) · [Witness trees](NarrowTrees.lean) · [Degree five](Five.lean)

For example, at round two each of the two degree-four trees needs **ten more vertices** than an unrestricted tree. With maximum degree three the penalty doubles. The ratios to the unrestricted minimum tend to $8/7$ and $9/7$ respectively.

## Which orders are possible?

In each row of the table let $Q_r$ be the formula in the second column, evaluated also at $r=1$. For degree caps three and four, the following are the **complete sets of orders** of nonisomorphic pairs tied after $r$ rounds. The order is per tree.

| Test | Degree at most three | Degree at most four |
|---|---|---|
| One uniform round | 20 and every $N\ge22$ | 18 and every $N\ge20$ |
| One round from eccentricities | Every $N\ge22$ | Every $N\ge20$ |
| Either start, $r\ge2$ | Every $N\ge Q_r$ | Every $N\ge Q_r$ |
| Require one center, either start, $r\ge1$ | Every $N>Q_r$ | Every $N>Q_r$ |

[All orders and the single-center threshold](CappedOrders.lean) · [Excluded orders](CappedGap.lean) · [Both exceptional pairs are unique](UniqueTwenty.lean)

The gaps are real. Under a degree-three cap, equal tables first occur at 20, disappear at 21 and return at 22. The unrestricted 19-vertex solution needs degree five. For a uniform tie that first breaks in the following round, at least the uniform minimum number of vertices per tree lose their color matches. An odd order forces the centers to keep their matches by [bipartition parity](unique.md#one-more-vertex). One vertex above the minimum, only one match is affordable. But with a unique center the discrepancy must occur strictly below it, requiring at least $Q_r$ other vertices. This also proves the lower bound in the last row.

**How to achieve every larger order.** Start from the two forests of size $Q_r$ described [below](#the-cost-of-grouping-branches). Adding a parent above each produces two trees with one center each. To add a few vertices, attach a common path to each center, optionally giving it a second leaf at the far end. For a long extension, plant the old forest under a chain of new parents. At the new center put a path of matching height on the opposite side. Increasing both heights together costs two vertices. The extra leaf handles the other parity. The proof checks the degree bound, equal colors from eccentricities and nonisomorphism by cancellation of the common rooted shapes.

## Why only the first round differs

At round one the minimum under degree four is 18 from a uniform start. See the [example of diameter seven](eighteen.md). Under degree three the uniform minimum is **20**. [Twenty](Twenty.lean) gives a pair of diameter nine. Its central edge separates sides of orders nine and eleven. Each side contains a five-vertex subtree. Swapping those subtrees preserves the distance table. Only the first tree has a vertex with four degree-two vertices at distance two, so the next round separates them.

The diameter-seven pair is the only minimum pair with degree at most four, by [exhaustion at 18](eighteen.md). At degree three there is also exactly one pair at 20. Its two exchangeable subtrees each have five vertices. One root has a leaf and a child with two leaves. The other has two paths of length two. In the smaller half, a single child of the center carries the exchangeable subtree beside a two-vertex path. In the larger half the center has a three-vertex path and a child carrying the other subtree beside one leaf.

To prove uniqueness at 20, [sort the two halves](TwoTables.lean) by order. Each must contain at least five vertices. For splits from $5+15$ to $7+13$, [RimTwenty](RimTwenty.lean) combines a row's depth and child count with a congruence modulo 31 for the sum of subtree orders along the path to that row. The resulting restrictions prevent the smaller side's changes from being canceled. For $8+12$, a kernel-checked row filter rules out cancellation. For $10+10$, the [score differences](Buckets.lean) force a common branch. At $9+11$, [Eleven](Eleven.lean) uses four selected rows to narrow the eleven-vertex candidates, then checks every survivor. [UniqueTwenty](UniqueTwenty.lean) recovers the shapes and compares them to the witness.

As a separate check, run `python eighteen.py --extended` with NetworkX. The census found one repeated distance table among all 317,955 trees on 19 vertices. For maximum degree three it found one repeated table among 52,233 trees on 20 vertices and none among 114,796 trees on 21 vertices.

For later rounds, the key is where the first exchange of branches takes place. At the central edge, the distance row on one side depends directly on the other side. Below a parent with prescribed information, the same comparison has a different normalization. This is the [interior case](uniform.md). Its exact lower bound is **22** under degree three and **20** under degree four, two larger than at the central edge. Every recursive step uses the interior case for its input.

[ThinMass](ThinMass.lean) proves the finite bounds, and [CappedRise](CappedRise.lean) propagates them without further enumeration.

* The second base-32 digit of a branch row gives the number of children, plus one at a nonroot. [Thin](Thin.lean) checks the degree restriction on the generated codes.
* With at least three changes of total size at most 21, the smallest order $n$ is at most seven. Every other order is between $n$ and $21-2n$. [NoTriple](NoTriple.lean) proves that on one side a row from the smallest change requires an identical branch on the other side, contradicting cancellation.
* For two changes, [PairScreens](PairScreens.lean) combines three tests. [Buckets](Buckets.lean) compares candidate changes with matching additive score differences. [Lenses](Lenses.lean) and [LensTwelve](LensTwelve.lean) use row filters found by [a Python search](cap_masks.py) and rechecked in Lean. [RemoteRows](RemoteRows.lean) rules out larger partners by arithmetic. Along a path the successive subtree orders decrease by at least one, and their sum is visible modulo 31 in the interior row. This restricts which rows a larger partner can supply.

## Two vertices in one tree

For **both** starts, let $Q_r$ denote the eccentricity entry of the first table and put $Q_0=4$. The least order of a single tree with two vertices in different automorphism orbits still tied after $r\ge1$ rounds is **$2(Q_{r-1}+1)$**. The first three values are 10, 46, 190 at degree three and 10, 42, 170 at degree four.

The two vertices can be adjacent. Put one parent over each of the two forests from the previous round and connect the parents. Their rooted shapes differ. Conversely the first discrepancy beneath two equally colored vertices requires two disjoint subtrees, each of size at least $Q_{r-1}+1$. [NarrowOrbit](NarrowOrbit.lean) and [UniformOrbitCaps](UniformOrbitCaps.lean) prove both directions. For $r\ge2$, requiring the two vertices to be distance $D$ apart adds at least $D-1$ vertices to this lower bound.

## The cost of grouping branches

Write $Q_0=4$ and $Q_{r+1}=4Q_r+c$. The three rows use $c=6,4,2$ in order. The initial four is the cost of a forest exchange, with two roots on each side. It does not assert the presence of a four-vertex tree pair with every degree limit.

Begin with two forests $P,Q$. In $P$ one root has two leaf children and the other stands alone. In $Q$ each root has one leaf child. Their level counts agree. Let $W(P)$ join the two roots to a new parent, and similarly for $Q$.

To make one half of the next tree, create a center and give it two groups of branches. The contents of the groups depend on how much room the center has beside its edge to the other center.

| Cap | First group from $P$ | Second group from $Q$ | Children per center |
|---|---|---|---:|
| 5 | $P$ | $Q$ | 4 |
| 4 | $W(P)$ | $Q$ | 3 |
| 3 | $W(P)$ | $W(Q)$ | 2 |

Use the same rule for any ordered choice of two forests. One tree joins the halves $(P,P)$ and $(Q,Q)$. The other joins $(P,Q)$ and $(Q,P)$. For another iteration keep the two centers as separate roots before making the next pair. Each step uses four old forests, two centers and zero, two or four extra parents. [Rectangle](Rectangle.lean) proves that the rearrangement gains a round, and that the rooted shapes still differ. [Narrow](Narrow.lean) checks the degree budget also at vertices that become internal in later steps.

## Why no cheaper arrangement works

The [reconstruction proof](exact-rounds.md) traces a failure to match branches to a collection of roots at one level with a common old label. After canceling identical inventories, the two lists have the same length $m\ge2$. Their combined inventories agree, but each left branch differs from each right branch by at least $d=Q_r$ entries. A difference of $d$ means some set of labels occurs at least $d$ more times on the left. The set may depend on the branch pair.

Remove the $m$ matching roots on each side. Each remaining branch has the same size $s$. The [overlap inequality](Overlap.lean) gives $md+s\le ms$. It also gives $4d\le ms$. To improve the usual $4d+2$ bound one has to charge for entries that recur in every branch.

* **Two roots per side.** Every left branch shares a child label with each right branch. Otherwise all its entries would be forced into its sole remaining partner, since a descendant label determines its ancestor's label. Equal sizes would make the two inventories identical.
* **At most three children.** Matching all but one child label determines the last one by subtraction from the parent's previous inventory. With two roots per side, cancel common labels of a chosen opposing pair. If their lists differ, at least two children remain on each side. Those two have to match the other partner. The last-child rule then forces that partner's list to coincide with the chosen left list. Thus the two lists on each side agree up to reordering of the roots, and some child label occurs in all four branches. Removing one copy everywhere preserves every gap. Together with the roots this gives $4d+4$.
* **At most two children.** A shared child forces the full lists to agree. With two children, remove both copies as well as the root in each branch to obtain $4d+6$. With a single child, descend one level. The branches below the two original roots cost at least $4d+4$, giving the same total.
* **More roots.** For $m\ge4$, $s>d$ suffices. When $m=3$ the overlap inequality already pays the degree-four bound. For degree three, each root meets at least two opposing roots. Any two on one side therefore meet a common partner, forcing identical child lists and paying the extra cost.

[Sharing](Sharing.lean) proves the matching constraints. [Reserve](Reserve.lean) counts the shared entries. [Unary](Unary.lean) handles the descent through a single child. [CappedLaw](CappedLaw.lean) applies the improved cost at each round. The lower bound needs a degree assumption on only one of the two trees.

## Scope and related work

[Zhang et al., equation 4](https://arxiv.org/pdf/2301.09505#page=7) give the shortest-path distance refinement rule. [Dulio and Pannone, §1](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=2) discuss earlier one-round tree invariants. [Recognizing distance-count matrices](https://pmc.ncbi.nlm.nih.gov/articles/PMC13345339/) studies realizability of distance data. [Kiefer and de Mel](https://arxiv.org/abs/2510.20802) classify extremal examples for ordinary neighbor refinement. Here we fix the number of distance rounds, the starting information and the maximum degree, then minimize the size of a pair.

We owe the distinction between the two classes to the earlier literature. [Quintas and Slater (1981), §3](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=5) explicitly distinguish chemical trees of maximum degree four from unrestricted trees. [Dulio and Pannone, Table 2](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=4) give a 20-vertex example with matching endpoint and through-path counts. Its table has degree four and diameter seven. We also thank [Diudea and colleagues, Fig. 2(a)](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=8) for the [18-vertex degree-four pair](eighteen.md). The subcubic pair here has diameter nine.

Searches under shortest-path WL, distance and color refinement, bounded-degree trees, distance-degree sequences, path layer matrices and chemical trees did not locate these two recurrences. That is evidence for investigating priority further. The Lean proofs establish the mathematics only.

Run `python verify.py /path/to/lean` in this directory with Lean 4.19.0.
