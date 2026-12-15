# How many vertices can still match when two trees first separate?

Take two trees of the same order $N$. All vertices start with the same color. At each round, a vertex keeps its color and records the multiset of pairs **(distance, old color)** over the whole tree. We use the same color names across trees.

Suppose the color histograms agree through round $r\ge1$ and differ in round $r+1$. At that first difference, try to match as many vertices as possible, one-to-one, by color. How many can we keep?

$$
\boxed{\displaystyle K_{\max}=N-p_r,\qquad p_r=\frac{14\cdot4^r-2}{3}.}
$$

This is an exact maximum for **every** $N\ge p_r$. Below $p_r$ no such pair exists. In other words, at least $p_r$ vertices per tree lose their matches at once. The same bound applies even when $N$ is large enough for other pairs to stay tied for many more rounds.

[Explore the examples offline](thresholds.html) · [Lean theorem](TotalVariation.lean) · [Exact-size construction](AllSizes.lean) · [Center constraints](MinimumCenters.lean)

| First difference | Vertices per tree | Maximum still matched | Minimum unmatched |
|---:|---:|---:|---:|
| Round 2 | 18 | 0 | 18 |
| Round 2 | 100 | 82 | 18 |
| Round 3 | 74 | 0 | 74 |
| Round 3 | 100 | 26 | 74 |
| Round 4 | 300 | 2 | 298 |

For **100 vertices per tree**, merely knowing that two rounds have passed without a difference raises the next split's minimum cost from 18 to 74. Since 100 is below 298, a nonisomorphic pair tied through round two must split at round three.

There is a second question at the level of individual vertices. When two vertices first get different colors, [how many entries in their update inputs must differ](rows.md)? The sharp answer depends on whether their trees have already separated.

## What is measured

If the color counts are $a_i$ and $b_i$, a maximum matching has size $\sum_i\min(a_i,b_i)$. The unmatched count per side is

$$
N-\sum_i\min(a_i,b_i)
=\frac12\sum_i |a_i-b_i|
=\max_{S}\sum_{i\in S}(a_i-b_i).
$$

The maximizing set collects colors in surplus on the left. Dividing by $N$ gives the total variation distance between the two empirical color distributions. The matching can change from one round to the next. There is no requirement to preserve adjacency in this matching.

Lean proves the set-of-colors bound as **Tree.variation** and the partial-matching bound as **Tree.Retains.limit**. **Tree.exactOverlap** says that a pair of order exactly $N$ with at least $K$ surviving matches exists if and only if $p_r+K\le N$.

## Why a split must be large

The [uniform proof](uniform.md) starts with a compressed color at each vertex, its eccentricity and one evaluation of its distance polynomial. The compression suffices to find the minimum order. At much larger orders it might miss a difference in the full histogram. To measure an arbitrary first split, we keep the entire first-round distance row as well.

There are two facts to check.

**1. The same finite base case still works.** Consider a collection of branches hanging from parents with matching distance rows. Once we know the level counts inside a branch, the parent's distance row determines the child's row. Remove the inside vertices from the parent's row, move every remaining distance up by one and put the inside vertices back one step closer. The analogous rule at the centers uses global eccentricity counts. [ShellTransport](ShellTransport.lean) proves both rules.

Below 18 vertices in the collection, the compressed inventories already pair up branch by branch. Inside each paired branch the roots have matching rows by the rule above. Remove them and apply the same argument to their children. Thus the full inventories pair up as well. [LiftRows](LiftRows.lean) and [SeedCost](SeedCost.lean) formalize this descent. The 18-vertex bound still applies after the extra information is added.

**2. The labels used in the counting proof capture the exact update.** Starting with the full distance row, each new label stores histograms inside the subtrees at all ancestors. One direction follows from the chart inequality in [the uniform proof](uniform.md#from-one-round-to-all-rounds). For the other direction, use the same inside/outside rule separately for each old color. The center knows the entire distribution of old colors by eccentricity and its own subtree inventory. Then walk toward the specified vertex, removing each next subtree, shifting the outside distances and replacing the inside counts. The label supplies every inventory needed along this path. [ColoredRows](ColoredRows.lean) and [Tree.fullIff](FullProfiles.lean) give the equivalence.

Now the [cancellation argument](uniform.md#from-one-round-to-all-rounds) applies to the actual first difference. Its starting cost is 18 and its recurrence is $p_{j+1}=4p_j+2$. A set of colors has at least $p_r$ more occurrences on one side. No partial matching can use up that excess.

## Equality at every order

At $N=p_r$ use the [central-edge pair](exact-rounds.md#where-the-number-comes-from). No colors survive across the trees. For $N>p_r$, subdivide the central edge once and hang $N-p_r-1$ leaves from the new center. Do this in both trees.

The old forests still agree through round $r$. The center and the added leaves see the same old colors at the same distances, so they keep their matches in round $r+1$. One child of the center is marked on just one side by the [branching test](exact-rounds.md#why-one-more-round-separates-them), so the pair splits. This leaves exactly $N-p_r$ matches. See [PaddingColors](PaddingColors.lean) and [ExactSize](ExactSize.lean).

## What every minimum pair looks like at the center

A unique center would keep a match because its distance to each vertex is the difference of their eccentricities. Hence **each tree in a minimum pair must have two centers**. The padded examples show that requiring a unique center raises the minimum to **$p_r+1$**. At that order [there is just one pair](unique.md#one-more-vertex). At $p_r$ the two bipartition classes have equal size, even when the two halves at the central edge have different sizes. Otherwise [parity](Bipartition.lean) would keep the centers matched.

For $r\ge2$, a center whose color is unique among the centers would also keep a match. At these rounds each descendant's color identifies its center's color by truncation. If the two center colors differed, we could recover each half's histogram separately, enough to update the centers. Consequently both centers have the same color, and their halves have the same order. [MinimumCenters](MinimumCenters.lean) proves this for arbitrary minimum pairs. The [degree and matching theorem](quarters.md) goes further. Every center has exactly five neighbors, and every color-preserving bijection sends half of each side's noncentral vertices to each side of the other tree. The [classification](unique.md) gives exactly one unordered pair up to isomorphism at every such round.

## Why exclude round zero?

Take a tree with three paths of lengths 2, 2 and 3 attached to one vertex. Compare it to a central edge with a leaf and a two-edge path attached to each end. Both have eight vertices. They differ in round one but retain five matches. Substituting $p_0=4$ into the later-round formula would allow only four. [RoundZero](RoundZero.lean) verifies this counterexample.

## Literature and scope

We thank the authors below for the refinement rule and the histogram comparison used in stating this bound.

* [Zhang, Luo, Wang and He, ICLR 2023, equation (4) and Theorem 4.1](https://arxiv.org/pdf/2301.09505#page=7) study shortest-path distance refinement and its ability to distinguish cut-edge structure. Here the variables are the first separating round, tree order and the number of remaining matches.
* [Kriege, Giscard and Wilson, NeurIPS 2016, Theorem 2 and Figure 3](https://proceedings.neurips.cc/paper_files/paper/2016/file/0efe32849d230d7f53049ddc4a4b0c60-Paper.pdf#page=6) relate optimal assignment to histogram intersection and develop a Weisfeiler–Lehman assignment kernel. Our statistic counts exact color matches at a single round. Its interpretation as histogram intersection is standard.
* [Franks et al.](https://arxiv.org/abs/2402.07568) study expressivity and classification margins. [Zhu](https://arxiv.org/abs/2610.22909) studies common spanning forests for graphs indistinguishable by ordinary color refinement. Color matches here impose no edge constraints, and the graphs are trees that do separate.
* The [one-round distance-table history](eighteen.md) and [one-tree problem](spacing.md) have independent precedents. Searches also covered distance-based WL, SPD-WL depth, graph kernels, total variation, histogram intersection and partial vertex matching. I found no earlier statement of this exact first-split bound on trees. Priority remains unconfirmed.

These results concern exact discrete distance refinement on unweighted trees. They do not assert robustness to graph edits, statistical classification accuracy or the same overlap formula for walk refinement.
