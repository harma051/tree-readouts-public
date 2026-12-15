# Round complexity to within a constant on trees

How many rounds of color refinement does it take to distinguish two trees if every vertex can look any distance away? And does seeing **all walks**, including those that backtrack, improve the worst-case order of growth?

**Both rules take $\log_4 N+O(1)$ rounds in the worst case over pairs of trees with at most $N$ vertices each.** This holds even if both inputs have maximum degree three. The upper bound allows arbitrary degrees.

[Exact minimum for distance refinement](exact-rounds.md) · [Subcubic lower-bound pair](rounds.md) · [Upper bound in Lean](UniformBound.lean) · [Joint lower bound in Lean](Bounds.lean) · [Prior work](#where-this-fits)

## Rules and bounds

Each round replaces a vertex's color with the old color and a multiset of pairs, one per vertex in the graph. A pair consists of a relation label and the other vertex's old color. Compare the resulting multisets of vertex colors across the two graphs.

| Rule | Starting color at $u$ | Label for $(u,v)$ |
|---|---|---|
| Distance refinement (SPD-WL) | The same for everyone | Shortest-path distance |
| Walk refinement | All closed-walk counts at $u$ | The entire sequence of counts of walks from $u$ to $v$, starting at length zero |

These are exact updates, with no collisions between distinct colors. We count rounds **after** the distance or walk labels are available. This is a statement about the amount of refinement, independent of the running time needed to compute or store the labels.

* **Upper bound.** For $k\ge1$, if $3N+2<14\cdot4^k$, then $k$ rounds of distance refinement identify every tree of order at most $N$ among trees. The first nonzero walk count gives distance, so this also bounds walk refinement.
* **Lower bound.** For every integer $r\ge1$ there is a nonisomorphic pair of order $12\cdot4^r-1$ whose walk colors agree through $r-1$. Their distance colors therefore agree at least that long. Their walk colors differ in round $r$.

If $L(N)$ is the largest number of rounds needed over nonisomorphic pairs of order at most $N$ under either rule, for $N\ge47$ we obtain

$$
\left\lfloor\log_4\frac{N+1}{12}\right\rfloor
\le L(N)\le \left\lceil\log_4\frac{3N+5}{14}\right\rceil.
$$

The leading constants match. Giving the algorithm walk counts of every length can save at most a bounded number of rounds in this worst-case comparison. For ordinary distance refinement alone, the [central-edge examples](exact-rounds.md) give the exact worst case $1+\lfloor\log_4((3N+2)/14)\rfloor$ for $N\ge18$ when degrees are unrestricted. The [padded witnesses](rounds.md#fixing-the-order-and-working-inside-a-single-tree) extend the leading-constant result to each sufficiently large **exact** order, with a lower bound of $\lfloor\log_4((N-5)/12)\rfloor$ when $N\ge53$. We do not assert the same pair first separates at round $r$ under both rules.

## Why four appears

A radius test alone would miss the structure of the argument. We need to group descendants by the label of an ancestor **without spending another round**.

Let $E(x)$ be the eccentricity of $x$, the largest distance from $x$ to any vertex. The first round gives it to us. Orient edges outwards from the center, omitting the middle edge in the two-center case. Descendants include the vertex itself. At vertex $x$ define

$$
C_i(x)=\{z: 2i+d(x,z)\le E(x)+E(z)\}.
$$

For $i=E(x)$ this is the subtree at $x$. For any ancestor $p$ of $x$, setting $i=E(p)$ gives exactly the subtree at $p$. To see this, step from a parent to a child. Distances to vertices outside the child's branch increase by one, just as eccentricity does. Vertices in its branch already satisfy the inequality at the parent's level. So all earlier sets are inherited. The formula works unchanged across a central edge.

Define $S_0(x)=E(x)$. To obtain $S_{j+1}(x)$, retain the old label and record the histogram of old labels in each $C_i(x)$. A distance update can compute all these histograms at once. Crucially, a descendant's $S_j$ determines its ancestor's $S_j$ at any given ancestral eccentricity. Just truncate the record. Write $H_j(x)$ for the histogram of $S_j$ over the subtree at $x$.

### A counting lemma about cancellation

Suppose two lists of $k>0$ histograms have the same sum. Each histogram has total mass $s$. Every left histogram differs from every right one by at least $d$ units of excess, meaning that some set of entries has at least $d$ more occurrences on the left. Then

$$
ks\ge 4d.
$$

Pick one left histogram. Its overlap with any right histogram, summing the smaller count in each entry, is at most $s-d$. Its overlaps with **all** right histograms sum to at least $s$, because the right side covers each entry. Thus $s\le k(s-d)$. For $k>1$, this gives $ks\ge k^2 d/(k-1)\ge4d$. For $k=1$ we have $d=0$.

The factor four is attained by splitting four objects as $AB,CD$ on the left and $AC,BD$ on the right. The total mass is four and every cross comparison has one unit of excess. The proof also handles three or more simultaneous exchanges. [Overlap.lean](Overlap.lean) proves the inequality with integer counts and intersections of witness sets.

### The induction

Set $p_0=4$ and $p_{j+1}=4p_j+2$. Thus $3p_j+2=14\cdot4^j$.

**Claim.** For roots with equal $S_{j+1}$, either their $H_{j+1}$ agree or some set of labels has excess at least $p_j$.

For the step, start with a pair of roots of equal $S_{j+2}$ and different $H_{j+2}$. Allow groups of equally many roots at the same level, all with the same $S_{j+2}$, and compare their combined histograms.

1. Remove the roots. Their own contributions agree. The child forests still differ at $S_{j+2}$, and their total $S_{j+1}$ histograms agree by the parents' labels.
2. If the children's $S_{j+2}$ labels balance, some one of these classes has a discrepancy further down. Restrict to that class and repeat on a strictly smaller forest. Truncation lets us recognize all its descendants by their labels, so any excess found there survives in the original comparison.
3. Otherwise, select a discrepant group of children sharing one **old** label $S_{j+1}$. Their total old histograms agree, again by truncation. Cancel pairs of children with equal new labels. Each such cancellation removes equal old histograms.
4. Every remaining cross pair has unequal old histograms. If they were equal, the matching parent records and the common old label would give equal new labels as well. The induction hypothesis gives excess at least $p_j$ for each cross pair. Remove the roots of these subtrees, one common entry per histogram. The old label fixes subtree size, so the counting lemma gives remaining mass at least $4p_j$. There were at least two unmatched roots per side, since a single remaining pair would have equal histograms. Restoring these roots gives mass at least $4p_j+2$.
5. All this mass becomes visible as excess at the new level. Count descendants whose ancestor has one of the remaining left labels. None of the remaining right labels qualifies, and the canceled pairs contribute equal sizes.

For the base case, use the same descent with new label $S_1$ and old label $S_0$. At least two roots remain on each side. Both sides cannot have a remaining leaf because any two such leaves have equal old histograms. On one side each remaining subtree has at least two vertices. This gives four. See [Tree.firstPay](Cut.lean) and [Tree.separation](Amplify.lean).

### Use the global histogram to save a round

Suppose the trees have fewer than $p_j$ vertices and the same histogram of $S_j$. At each eccentricity $k$ that occurs in the trees, the subtrees rooted at level $k$ partition the vertices of eccentricity at least $k$. Within any one $S_j$ class at that level, the combined $H_j$ histograms agree by truncation.

In fact the **list of individual histograms** must match up to permutation. Cancel equal inventories within the class. Any nonempty remainder would cost at least $p_j$ by the same counting step. This pairs the roots by both $S_j$ and $H_j$. At any matched pair, remove the roots. Their child forests again have matching combined histograms, so the argument repeats. Starting at the centers gives an isomorphism. [Inventory.lean](Inventory.lean) and [Leading.lean](Leading.lean) formalize this last step.

This argument gives $j+1$ ordinary rounds below $p_j$, or $j$ rounds with eccentricity supplied by [Tree.initialized](Eccentric.lean). The [sharper argument](uniform.md) makes use of the first distance histogram to get $j$ rounds in both cases for $j\ge1$. The first three guarantees go through 17, 73 and 297 vertices.

An earlier [doubling argument](Promotion.lean) is also included. It uses just one observation. A subtree of size at most $2^{i+1}$ has at most one child larger than $2^i$, and its histogram can be recovered by subtracting its siblings' histograms. The stronger proof above tracks how much must differ when multiple children change together.

## Lean proof map

| Step | Files |
|---|---|
| Finite tree geometry | [Geometry](Geometry.lean), [Branches](Branches.lean) |
| Multisets and the large-child argument | [Bags](Bags.lean), [Promotion](Promotion.lean) |
| Extract downward views and construct a global bijection | [DistanceColors](DistanceColors.lean), [ChildMatch](ChildMatch.lean), [Assembly](Assembly.lean), [Reconstruction](Reconstruction.lean) |
| Read off ancestor histograms | [Charts](Charts.lean), [Forests](Forests.lean) |
| Account for simultaneous cancellations | [Overlap](Overlap.lean), [Cut](Cut.lean), [Exchange](Exchange.lean), [Amplify](Amplify.lean) |
| Reconstruct with base four | [Bands](Bands.lean), [Inventory](Inventory.lean), [Leading](Leading.lean), [Eccentric](Eccentric.lean) |
| Walk counts recover distances and are isomorphism invariants | [AllWalks](AllWalks.lean) |
| Put the recursive lower-bound trees in this metric model, with the same adjacency powers | [PathMetric](PathMetric.lean), [MetricLink](MetricLink.lean), [Bounds](Bounds.lean) |

The upper theorem uses a finite list of distinct vertices, a natural-number metric and two tree conditions. From any vertex there is a step toward any different destination. At most one neighbor fails to go farther from a given destination. These are properties of ordinary unweighted tree distance. Conversely, the first condition and triangle inequality give shortest paths. A farthest vertex on a hypothetical cycle would violate the second condition. [Play.space](MetricLink.lean) explicitly constructs the model for every recursive binary tree in this repository. Lean proves the bounds in integer form. The displayed logarithms restate the integer inequalities.

## Where this fits

We thank the authors below for the precise definitions that let us separate three questions about depth. [Zhang, Luo, Wang & He, ICLR 2023, equation (4) and Theorem 4.1](https://arxiv.org/pdf/2301.09505#page=7) define SPD-WL and prove a result about block cut-edge trees. Eventual separation of trees also follows from ordinary color refinement since distance one recovers adjacency. [Levet, Rombach & Sieger](https://arxiv.org/abs/2303.07985) prove logarithmic round bounds at higher WL dimension for bounded treewidth, building on Grohe and Verbitsky. Those algorithms refine tuples of vertices. Our upper bound uses one color per vertex with fixed distance labels.

For walk refinement, [Arvind et al.](https://arxiv.org/pdf/2310.04391#page=4) give the spectral hierarchy. [Gai et al., Corollaries 3.11 and 3.13](https://arxiv.org/pdf/2503.00485#page=6) establish strictness and linear worst-case depth for unrestricted graphs. See the [round-by-round comparison](rounds.md#where-the-result-stands). The contribution worth checking is the **tree-specific** leading constant, including a lower bound for the stronger update and an upper bound for the weaker one.

Additional searches covered distance degree sequences, tree isomorphism in counting logic, pebble games, logarithmic WL on bounded treewidth, distance refinement and spectral graph neural network depth. I did not locate the matching tree-specific bounds in the accessible sources. This is a literature assessment, not a proof of priority.

## Reproduce

Run `python distance.py` to compute the distance histograms independently by rerooting the trees. The optional `--audit 11` checks the implementation against small trees enumerated by NetworkX. Run `python rounds.py` to see the short-walk witness. Both scripts are examples. [verify.py](verify.py) rebuilds the Lean proofs in a fresh folder.
