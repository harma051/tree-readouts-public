# Exactly how many vertices can hide a difference for $r$ rounds?

Start all vertices with the same color. Alternatively, give each vertex its eccentricity, the maximum distance from it to any vertex. **Both rules have the same worst-case thresholds.** At every round, each vertex records its current color and a multiset of **(distance, current color)** pairs, one per vertex. Compare the two trees by the resulting color histograms.

For **every** $r\ge 1$, the minimum order of two nonisomorphic trees that still agree after $r$ rounds is

$$
p_r=\frac{14\cdot 4^r-2}{3}.
$$

The minimum counts vertices **per tree**. We allow all finite unweighted trees. No vertex gets a root label or a name. The first four answers are 18, 74, 298 and 1,194.

There is a second exact minimum. How large must a **single** tree be for two vertices that still have the same color after $r$ rounds to lie in different automorphism orbits? Equivalently for this minimum, how large must a tree be for a color class to split in the very next round? Both answers are

$$
s_r=\frac{7\cdot4^r+2}{3}.
$$

| Rounds completed | Smallest single tree with a split still to come | Smallest surviving pair, vertices per tree |
|---:|---:|---:|
| 1 | 10 | 18 |
| 2 | 38 | 74 |
| 3 | 150 | 298 |
| 4 | 598 | 1,194 |

[Pair theorem in Lean](UniformBound.lean) · [Single-tree theorems in Lean](UniformOrbits.lean) · [Uniform proof](uniform.md) · [Run the examples](centers.py)

## What the 74-vertex answer tells us

Take two nonisomorphic trees of order 74 with the same histogram after two rounds from identical colors. The following statements hold for **every** such pair.

* [The split is complete](overlap.md). Round three leaves no color shared between trees. At order 100, as many as 26 vertices per tree can still match.
* [The central edge is forced](quarters.md). Each half contains 37 vertices. Each center has four branches of order nine plus its partner. Every color-preserving matching at round two sends 18 of each side's 36 noncentral vertices to each side of the other tree.
* [Individual inputs differ substantially](rows.md). Pick any two vertices matched across the trees at round two. In the update to round three, at least 36 of their 74 entries per side cannot be matched by distance and old color.

Download the [offline explorer](thresholds.html) and choose **Trace a minimum pair** to see the four groups. Select round three to see the matches disappear.

## Fixing the order or the distance

[Uniqueness holds at the very next order](unique.md#one-more-vertex) even in the first round. [One total closed-walk count](delays.md) resolves every tie through that order. If we insist that all such counts agree, the [minimum order grows by a vanishing fraction](spectrum.md).

The same thresholds apply at **every exact order** from the minimum onward. For a pair of trees, subdivide the middle edge once and attach all remaining extra vertices as leaves of the new center. The old forest comparison is unchanged. The center and the new leaves stay matched for one additional round. [PaddingColors](PaddingColors.lean), [ExactSize](ExactSize.lean) and [AllSizes](AllSizes.lean) prove the construction. At the minimum itself use the original central edge.

For $r\ge2$ both the [minimum pair and the minimum single tree are unique](unique.md) up to isomorphism. For a uniform start, [the overlap theorem](overlap.md) shows that these examples keep as many matches as possible at the first split. Every minimum pair has a central edge. For $r\ge2$ the halves have equal size. Requiring a unique center raises the minimum to $p_r+1$. For $r\ge2$ [the sharp degree cutoff](quarters.md) for attaining $p_r$ is five.

In one tree, put any extra vertices between the two centers of the original example. For $r\ge2$ this makes the two designated vertices as far apart as possible. [The distance theorem](spacing.md) gives the exact formula and explains the first-round parity exception.

## Which initialization?

| Starting information | Proved result |
|---|---|
| Eccentricity | The exact minimum to agree through round $r$ is $p_r$. |
| Uniform color | The exact minimum is again $p_r$. At this order **all** colors separate at $r+1$. |
| All closed-walk counts, with all walk counts replacing distance labels | [One diagonal length](returns.md) separates these examples at initialization. See also the [subcubic construction](rounds.md) and [worst-case bounds](logarithmic.md). |

One uniform round reveals eccentricity. Using the rest of the distance histogram too [closes the one-round gap](uniform.md). In particular, for a budget of $N\ge18$ vertices per tree, the worst-case distinguishing round for ordinary distance refinement is $1+\lfloor\log_4((3N+2)/14)\rfloor$. The same worst case holds at exactly $N$ vertices.

## Where the number comes from

The [counting proof](logarithmic.md#why-four-appears) shows that a difference surviving another round must occupy four times as many vertices, plus two roots. It starts with groups of four. In Lean, [Tree.initialized](Eccentric.lean) and [Tree.uniformBound](UniformBound.lean) prove that agreement through round $r$ below this threshold implies isomorphism. Here is a construction that meets the bound at every positive round.

Start with two forests on four vertices, each intended to hang from one parent.

* $A_0$ consists of one isolated vertex and a root with two leaves.
* $B_0$ consists of two copies of an edge rooted at one end.

Both have two roots and two vertices one level below. Write $[X,Y]$ for a fresh vertex with the roots of the two forests $X,Y$ as children. Always use fresh copies. Define

$$
A_{i+1}=\{[A_i,A_i],[B_i,B_i]\},\qquad
B_{i+1}=\{[A_i,B_i],[A_i,B_i]\}.
$$

To finish at level $r$, connect the two roots of each forest by a single edge. Each side of that edge reaches the same height. Eccentricity is therefore depth from the nearer end of the central edge plus a common constant. The construction uses four copies and two vertices per step, giving $p_{i+1}=4p_i+2$. We stop only at a positive level, where the two halves have equal height.

## Why the pair stays together

Consider intermediate forests with their common parent omitted. Use depth as the initial label, and measure distances between different components through that parent. At level zero the depth histograms agree.

At the next level there are two copies of each old forest on each side. Match each vertex to the corresponding point of a copy of its own type, and pair the two new roots. For the update at a particular vertex, one may use a different matching of the other vertices. Keep that vertex's copy fixed. In each other position we only need the previous round's colors and depths. Those match by induction, even if the type changes. Distances to those positions depend only on depths and which half contains the position. The same argument works at a new root. It works with the two roots separated by distance two in a forest or by one at the final central edge. See [Fits.arrange](Arrange.lean).

## Why one more round separates them

Start by marking everyone. At each step mark a vertex if at least two of its children were marked in the preceding step. At step one, exactly one root of $A_0$ is marked and no root of $B_0$ is marked. A parent with two $A$ copies then has two marked children. A parent with mixed copies has only one. Induction gives one marked central vertex versus none at step $r+1$.

With initial eccentricity, children are the neighbors one level farther out. With uniform colors, the first update gives degrees. Exactly one incident edge at each vertex goes toward the center or across the central edge, so the first mark means degree at least three. All later updates already know eccentricities. [UniformRounds.lean](UniformRounds.lean) proves this directly for the constructed trees.

## Why one tree needs fewer vertices

Two vertices lie in the same orbit when a permutation preserving adjacency takes one to the other. Such a symmetry preserves every round's labels. To see the smallest example where the labels still miss a distinction, add a root to $A_{r-1}$ and another to $B_{r-1}$, then join those new vertices. This uses $2(p_{r-1}+1)=s_r$ vertices.

The new centers agree after $r$ rounds. Each sees its own half and the opposite half, whose forests agree through $r-1$. But at step $r$, one center has a child marked by the rule above and the other has none. Thus round $r+1$ separates the centers. This works from either starting color.

For the lower bound, consider two different vertices that still have equal colors at round $r$ from eccentricity. They have equal eccentricities, so their descendant subtrees are disjoint, and their common label fixes their subtree size. If there are fewer than $s_r$ vertices, each subtree has size at most $p_{r-1}$. By the [discrepancy bound](logarithmic.md#the-induction), unequal subtree inventories would have excess at least $p_{r-1}$, even though the two roots already match. That is impossible.

Consequently these vertices have the same full downward tree structure. Their corresponding ancestors also have equal labels by truncation, so the same argument applies to them. Match the centers, then match children recursively, always pairing the two branches leading to the chosen vertices. At every step a local bijection can be adjusted by swapping two children with identical downward structures. These choices give a single automorphism carrying one vertex to the other.

[SwapPath](SwapPath.lean) and [Orbit](Orbit.lean) implement the prescribed match, [OrbitBound](OrbitBound.lean) supplies the size argument, and [Motion](Motion.lean) proves symmetry preserves colors. [LateSplit](LateSplit.lean) proves both single-tree claims with initial eccentricities. [SmallOrbits](SmallOrbits.lean) and [UniformOrbits](UniformOrbits.lean) give the uniform version.

## Relation to earlier work

We thank [Quintas and Slater, Fig. 2.1](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=4) and [Diudea et al., Fig. 2(a)](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=8) for the two known 18-vertex pairs. In a tree the first uniform round records the distance table, counting paths ending at each vertex. We are grateful to [Dulio and Pannone, p. 60](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=2) for distinguishing this from counting paths through each vertex. See [the historical comparison](eighteen.md#how-the-two-accounts-fit-together) for the separate questions of minimum order and uniqueness.

Eventual orbit recovery on trees already follows from ordinary color refinement. See [Arvind et al. on compactness and refinability](https://eccc.weizmann.ac.il/report/2015/032/revision/2/download/#page=3) and their [discussion of trees](https://eccc.weizmann.ac.il/report/2015/032/revision/2/download/#page=14). [Kiefer and McKay](https://arxiv.org/abs/2005.10182) study the iteration number for ordinary neighbor refinement on general graphs. [Mowshowitz and Dehmer (2015), Figure 3 and the following paragraph](https://www.mdpi.com/1099-4300/17/3/1054), give the ten-vertex minimum for one uniform round under the name **Hosoya equivalence**. Our proof of this case uses a finite check of rooted branches.

The questions beyond these precedents include the matching minima for all later rounds, the agreement of the two initializations, the [overlap at a first split](overlap.md) and the [structure forced at minimum order](quarters.md). The [literature discussion](logarithmic.md#where-this-fits) explains the distinction from eventual separation and from higher-dimensional refinement. I did not locate an earlier statement of this exact formula. This assessment leaves priority open.

## Verification

The proofs use the [finite tree metric](Geometry.lean) in this repository, with one vertex for every point, natural-number distances and adjacency defined by distance one. For a destination different from the current vertex, a neighbor must take one step toward it. Among two different neighbors, at least one must take a step away from it. These are the unique-path properties used by the proofs. [DistanceColors](DistanceColors.lean) defines equal colors by the existence of bijections preserving distance and previous color. There is no numerical hashing assumption.

[Pieces](Pieces.lean), [Mix](Mix.lean) and [CenterEdge](CenterEdge.lean) check the tree metric, including the central edge. [LocalColors](LocalColors.lean) and [Arrange](Arrange.lean) prove the matching. [Red](Red.lean), [MarkStep](MarkStep.lean) and [Extremes](Extremes.lean) verify the distinction and sizes. [Thresholds](Thresholds.lean) combines these with the universal upper bound in the same tree model. The conclusion of `Tree.exactOrder` and [Tree.exactUniform](UniformBound.lean) is the integer equivalence $14\cdot4^r\le 3N+2$ for existence of a surviving pair of order at most $N$.

Run `python centers.py` for a direct comparison of the two rules on the first four examples. The script uses only the Python standard library.
