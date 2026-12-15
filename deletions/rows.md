# What does a vertex see when its color changes?

Start with identical colors on finite unweighted trees. In each round every vertex keeps its old color and collects one entry per vertex, including itself. An entry gives the **distance and old color** of that vertex. This list, with order ignored, is the input row.

Suppose $x$ and $y$ still have the same color after $r\ge2$ rounds and acquire different colors at round $r+1$. Match equal entries between their two input rows one-to-one, as many as possible. How many entries must remain unmatched **in each row**?

**The answer depends on whether the whole trees are still tied.** Put $p_j=(14\cdot4^j-2)/3$.

| When the two vertices first split | Same tree, or trees still tied at round $r$ | Trees already split at round $r$ |
|---|---:|---:|
| Round 3 | 36 | 18 |
| Round 4 | 148 | 74 |
| Round 5 | 596 | 298 |
| Round $r+1$ | $2p_{r-1}$ | $p_{r-1}$ |

These are **sharp lower bounds**. The first holds across trees with equal histograms and is attained inside one tree at every prescribed positive distance. The second is attained across two trees at every possible order.

[Lean proof of the two cases](RowAfter.lean) · [One-tree equality](RowSharp.lean) · [Example checker](rows.py) · [Offline explorer](thresholds.html)

## The smallest example of each cost

![Connecting the centers of two 19-vertex trees doubles the minimum loss from 18 to 36.](rows.svg)

Focus on the two green vertices $x,y$. In **both** experiments they tie twice and split at round three. Restart from identical colors for each experiment.

* **Top** — The central edge joins the two halves into a single 38-vertex tree. Each row has 38 entries. The two vertices can match themselves at distance zero and each other at distance one. The other 36 entries per side have no match.
* **Bottom** — Remove that edge and compare the two 19-vertex trees separately. Their histograms first disagree in round two, but their unique centers keep the same color. In round three, only the centers' own entries match. The remaining 18 entries in each row have no match.

The [global overlap theorem](overlap.md) compares counts of vertex colors in two trees. Here we compare the inputs of **two individual vertices**, preserving distance as well as color. A single histogram bin can account for many unmatched entries.

## Why there are two cases

Write $H_r$ for the round-$r$ color histogram of a whole tree. Since $x,y$ still agree at round $r$, discarding distances from their previous inputs shows that $H_{r-1}$ agrees. The trees therefore either still agree at $r$ or first separate at $r$.

**Case 1. The histograms have just separated.** Forget the distance in each current entry. What remains is precisely $H_r$. At least $p_{r-1}$ entries per side are already impossible to match by color alone, by the [global theorem](overlap.md). Restoring distances cannot increase the number matched.

For equality take the [padded pair](overlap.md#equality-at-every-order) at the preceding index. Its unique centers have the same eccentricity. From either center the distance to a vertex equals the difference of their eccentricities, so every color match is also a distance match. The centers keep the same color when the trees separate and must split at the next update. They achieve exactly $p_{r-1}$ losses. The order must be at least $p_{r-1}+1$ since the self-entries match, and the padding achieves every such order.

**Case 2. The histograms still agree.** This includes any two vertices of the same tree. The proof uses [the full ancestor labels](overlap.md#why-a-split-must-be-large). For a vertex $x$ and integer $i$, mark a row entry $(d,c)$ as inside when

$$
2i+d\le E(x)+E(c).
$$

Here $E$ denotes eccentricity, which the color determines. For an ancestor of $x$ at eccentricity $i$, this selects its entire subtree. At the other indices the selection is either empty or the whole tree.

1. **Find a differing subtree.** If the inside color counts agreed at every index, the [full label equivalence](FullProfiles.lean) would make the next colors equal. Choose an index where they differ.
2. **Find a surplus.** At this index the two ancestors still have equal old labels, obtained by truncating the labels of $x,y$. Their subtrees have equal sizes. By the [branch discrepancy bound](ToneRise.lean), some set $S$ of old colors has at least $p_{r-1}$ more entries inside on the left than on the right.
3. **Double the surplus.** Since the whole color counts agree, the same number of entries of $S$ must be missing on the left outside the subtree. Outside sizes agree, so it has at least $p_{r-1}$ more entries **outside and not in $S$**. A match preserves both subtree membership and membership in $S$, so the two surpluses add.

The table shows differences in counts, left minus right, for a surplus $a\ge p_{r-1}$.

| | In $S$ | Outside $S$ | Sum |
|---|---:|---:|---:|
| Inside the subtree | $+a$ | $-a$ | 0 |
| Outside the subtree | $-a$ | $+a$ | 0 |
| Sum | 0 | 0 | 0 |

The positive diagonal alone forces at least $2a$ losses. [RowGap](RowGap.lean) encodes both positive cells by a single test for agreement of two Boolean values.

## Equality at every separation

In a single tree let $D=d(x,y)$. Reversing the path from $x$ to $y$ matches all $D+1$ path entries. Each vertex closer to an endpoint is its ancestor, so truncation gives equal old colors at reflected positions. A midpoint matches itself.

Thus in a tree of order $N$ the loss is at most $N-D-1$. The [distance witnesses](spacing.md) have exactly $N=2p_{r-1}+D+1$ vertices and split at the next update. The upper and lower bounds coincide. This works for every $D\ge1$, and varying $D$ realizes every possible order for the single-tree problem.

## Formal statements and checks

For equal-length lists, the greatest surplus of a set of entries equals the number left unmatched by a maximum matching. The Lean predicate `Gap k` means that some set has surplus at least $k$. The second coordinate of `inputRow n` represents round $n+1$ by [Tree.fullIff](FullProfiles.lean). Thus the index in the following theorems is $n=r-2$.

| Statement | Lean |
|---|---|
| Lower bound when the old global histograms agree | [Tree.rowVariationAcross](RowGap.lean) |
| Same-tree upper and lower bounds, with sharp examples | [Tree.rowBounds and Tree.sharpRowVariation](RowSharp.lean) |
| Both cases and exact feasibility across arbitrary trees | [Tree.rowDichotomy, Tree.sharpAfterSplit and Tree.exactAcrossRows](RowAfter.lean) |

Run `python rows.py` to recompute the examples with rerooted histograms. The explorer uses breadth-first searches independently. Add `--draw` to regenerate the diagram or `--census 15` with NetworkX installed to audit the separate [first-round distance law](spacing.md). Run `python verify.py /path/to/lean` for the Lean proofs.

## Prior work and scope

We owe the choice of what to count in a row to the following update. [Zhang et al., ICLR 2023, equation (4)](https://arxiv.org/pdf/2301.09505#page=7) give the distance refinement rule. [Calabuig, Sánchez Pérez and Sanjuan, Sections 3–4](https://link.springer.com/article/10.1007/s00010-024-01145-2) compare uncolored distance distributions, including distance cutoffs. [Boldi et al., 2026](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0352427) study recognition and composition of distance-count matrices. These are closely related to the first input row.

The [histogram intersection literature](overlap.md#literature-and-scope) explains the matching statistic. Searches for shortest-path WL, iteration bounds, distance distributions, color histogram margins and partial matchings did not uncover either sharp local cost. Priority remains open. The result concerns exact colored distance multisets. Its implications for a model using learned or approximate features are unproved.
