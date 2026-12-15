# The smallest pair is unique from round two onward

Give every vertex the same color. In each round a vertex keeps its current color and collects the multiset of **(distance, current color)** pairs over all vertices, including itself. Compare two trees by their color histograms.

**For every $r\ge2$, exactly one unordered pair of nonisomorphic trees of minimum order stays tied for $r$ rounds**, up to relabeling either tree. Starting with each vertex's eccentricity gives the same unique pair. The [minimum order per tree](exact-rounds.md) is

$$p_r=(14\cdot4^r-2)/3.$$

There is also a **unique smallest single tree** containing two vertices that still tie but cannot be exchanged by an automorphism. For $r\ge2$ it has $2(p_{r-1}+1)$ vertices and the two vertices are its centers.

| Rounds | Vertices per tree in the unique pair | Vertices in the unique single tree |
|---:|---:|---:|
| 2 | 74 | 38 |
| 3 | 298 | 150 |
| 4 | 1,194 | 598 |

[Pair uniqueness](UniqueMinimum.lean) · [Pair existence](Thresholds.lean) · [Single tree uniqueness](UniqueOrbit.lean) · [Single tree existence](LateSplit.lean)

At one uniform round **both problems have exactly two solutions**. Each has a diameter-five and a diameter-seven example. Starting from eccentricity leaves just the diameter-five solution in each problem. See [the two pairs at 18 vertices](eighteen.md) and the ten-vertex classification below.

## One more vertex

**At $p_r+1$ there is exactly one pair for every $r\ge1$**, under either start. This includes 19, 75 and 299 vertices. Take the diameter-five pair at 18, or the unique minimum pair in later rounds. Replace its central edge in each tree by a path of two edges. The inserted vertex is now the unique center.

Why is there no second example? The number of vertices at even distance from a vertex, including itself, is the size of its bipartition class. The first distance row records that number. At odd order the two classes have different sizes, so a color match preserves each class. A vertex's eccentricity gives its distance to the nearer center. With two centers, parity then tells us which center is nearer. This reconstructs the distances from **each** center to every vertex under the matching. Both centers would retain matches in the next round.

The [overlap bound](overlap.md) permits just one retained match at this size. Thus there is exactly one center. It retains a match and uses the entire allowance. Removing that center leaves two forests of order $p_r$ with equal total inventories and no individual branch match. The [minimum exchange argument](#why-no-other-pair-works) fixes those forests. In particular at 19 vertices the center is above $[A,B]$ in one tree and $[C,C]$ in the other. The diameter-seven pair at 18 cannot supply the required interior exchange.

[Parity argument](Bipartition.lean) · [Existence](MinimumCenters.lean) · [Uniqueness](OneMore.lean)

## The two smallest single trees

![Two ten-vertex trees. In one the marked centers have 61 and 59 returns at length six. In the other two vertices three edges apart have 22 and 20 returns.](ten-trees.png)

In the descriptions below, a path length counts edges. Both trees have ten vertices. The numbers in the last column count vertices at successive positive distances from either marked vertex.

| Diameter | Construction | Marked vertices | Shared distance row |
|---:|---|---|---|
| 5 | Join two centers. Give one center a leaf and a child with two leaves. Give the other two paths of length two. | The two centers | 3, 4, 2 |
| 7 | Give one junction three arms of lengths 2, 3 and 4. | One step along the short arm and two steps along the long arm | 2, 2, 2, 2, 1 |

In the first tree the two centers have different numbers of degree-two neighbors. In the second, the marked vertices are at different distances from the unique degree-three vertex. These features prevent a symmetry from exchanging the two vertices. In both trees the second uniform update separates them. The first local return difference is two at length six, as predicted by the [walk theorem](forced.md#inside-one-tree). [Recompute the figure](draw_ten.py).

**Why is the list complete?** If equal distance rows occur in different orbits, follow the paths from the marked vertices toward the center. Somewhere two distinct branches must share a row without agreeing on their entire inventories. Otherwise [matching along the ancestor paths](SmallOrbits.lean) would put the marked vertices in the same orbit. Together those branches must contain at least ten vertices. At equality they cover the tree, so their roots are the two centers.

[TenCases](TenCases.lean) checks every possible pair of rooted records of combined size ten. A shared row in unequal records is possible only at the roots of a $5+5$ split or one step below the roots of a $4+6$ split. In each case the two records are fixed. [TenTrace](TenTrace.lean) recovers the underlying tree and proves that the separation of the marked vertices determines the tree up to isomorphism. [TwoTen](TwoTen.lean) verifies the witnesses and proves exhaustion for both starts. The [eccentricity spacing bound](Spacing.lean) permits only adjacent vertices at this order.

We thank [Mowshowitz and Dehmer (2015), Figure 3](https://www.mdpi.com/1099-4300/17/3/1054) for establishing the minimum order ten for equal Hosoya profiles in distinct orbits. Their minimality statement is compatible with multiple examples. I did not locate an earlier classification of all minimizers in searches on Hosoya equivalence, non-similar vertices, co-distance and decane isomers. Priority remains open.

## A consequence for walk counts

[One extra closed-walk count](delays.md) resolves every tie through the first two ambiguous orders. At 74 and 75 vertices the shortest sufficient total is the count at length 28. A pair at 76 first differs at length 30, and a pair at 102 [matches the entire spectrum](spectrum.md).

## See the whole pair at round two

![Two 74-vertex trees. One has ABAB on one side and CCCC on the other. The second has ABCC on both sides.](unique-pair.png)

Each colored branch has nine vertices. Starting at its root, count the leaves attached to its four children. The three possible lists are A = (0,0,2,2), B = (1,1,1,1), and C = (0,1,1,2). The colors in this picture indicate shapes, independent of the colors calculated by refinement.

In either tree there are two A branches, two B branches and four C branches. **Only their grouping changes.** Swapping the two centers is a symmetry of Tree 2. It cannot be a symmetry of Tree 1. [Draw the figure and check the two rounds](draw_unique.py).

## Generate the unique pair at any round

Start with two forests $P=[A,B]$ and $Q=[C,C]$. Write $[P,Q]_*$ for the rooted tree obtained by making all four roots in the two forests children of one new vertex. Form the next two forests simultaneously,

$$P'=\big[[P,P]_*,[Q,Q]_*\big],\qquad Q'=\big[[P,Q]_*,[P,Q]_*\big].$$

At round two, connect the two roots of $P'$ by an edge to make the first tree, and do the same for $Q'$ to make the second. For another round keep those roots separate, use $P',Q'$ as the new inputs and repeat. The single-tree example at each round connects the root above $P$ to the root above $Q$ using the inputs to that round.

## Why no other pair works

The key is to apply the minimum-order argument again **inside** a minimum example. A branch inventory is the multiset of labels in the branch, including its root. At a given level, an exchange consists of two lists of branches whose total inventories agree, while no individual inventory on one side matches an inventory on the other. The labels used in the proof are [equivalent to distance colors](FullProfiles.lean).

1. **Find the first exchange.** A minimum pair has a central edge in each tree. The two halves on either side of each edge give an exchange. Equal individual half inventories would keep a center matched for the next round, which the [sharp overlap bound](overlap.md) forbids.
2. **Use all the available vertices.** Above the first round, select any root color. Descendant labels identify that ancestor color, so this class alone must pay for an exchange. The bound on its size is $4p_{r-1}+m$ for $m$ roots on one side. Since $m\ge2$ and the budget is $4p_{r-1}+2$, exactly two roots occur and there is no other class. Removing each root leaves $2p_{r-1}$ entries. No child color occurs below all four roots. If one did, we could remove one common entry from every list and the [overlap bound](Reserve.lean) would fail.
3. **Match the child colors.** Make a two-by-two array whose rows are the two original roots and whose columns are their partners' sides. A cell contains the children sent from that row to that column. Every cell is nonempty. If a row shared no child color with one column, all its descendant entries would have to go to the other column, giving a forbidden individual match. A shared color that missed its cell would occur in all four branches.
4. **Read the diagonals.** Opposite cells have equal total inventories from the preceding round. For instance, subtract the shared cell from the corresponding row and column totals. Any matching individual inventory on this diagonal would give a child color present in all four branches. Each diagonal is therefore an exchange. Each costs at least $p_{r-1}$ per side, and their costs sum to $2p_{r-1}$. Both are minimum exchanges. A child branch this small is determined by its current color, so the same shape goes to its matched position in the other tree.
5. **Repeat.** At the bottom, the only possible exchange is $[A,B]$ against $[C,C]$, as established below. At every higher level the two diagonals each carry the previous exchange in one of two orientations. Listing those four choices gives exactly the grouping rule above, allowing the two trees or the two roots to trade places.

[Deals](Deals.lean) formalizes the exchange and the small-branch argument. [Shuffle](Shuffle.lean) and [Subdeals](Subdeals.lean) construct the array and its two smaller exchanges. [NormalForm](NormalForm.lean) proves the recursion for every truncation depth. [TwigIso](TwigIso.lean) proves that matching these shapes to sufficient depth gives an isomorphism of the whole trees.

For the single-tree theorem, [the distance bound](spacing.md) forces the two vertices to be the centers. Their two child forests already form one minimum exchange. Applying the same recursion determines the tree.

## The finite step and what the kernel checks

The bottom exchange compares forests of total order 18 below parents with matching information. This is the **interior** case. A first-round comparison across the central edge of an 18-vertex tree uses a different formula. That distinction allows the diameter-seven example at one round.

[The equal-branch argument](quarters.md#equality-forces-four-children) leaves two nine-vertex branches per side. [Coverage](Coverage.lean) generates a list containing every possible rooted code. [NineTest](NineTest.lean) groups candidate changes by bits of a signed difference of two additive scores. If two changes cancel, reversing the second gives equal differences. The lemma `sameSlot` guarantees that the test examines every such pair. A coincidental equality of scores simply adds a comparison. The proof never assumes a hash is injective.

The kernel checks that every surviving case either has a common inventory to cancel or has exactly the codes above. [BranchShapes](BranchShapes.lean) recovers the actual child trees from those codes and [SeedForm](SeedForm.lean) proves the bottom exchange statement. The numerical check uses `decide +kernel`. Python and the illustration play no role in the proof.

## Relation to the literature

We gratefully acknowledge the authors who supplied [both one-round examples and the question about their minimum size](eighteen.md#history-and-priority). The availability of two distinct examples is what makes uniqueness from the second round surprising. [Zhang et al., equation 4](https://arxiv.org/pdf/2301.09505#page=7) describe shortest-path distance refinement. [Kiefer and de Mel](https://arxiv.org/abs/2510.20802) classify graphs that take very long to stabilize under ordinary neighbor refinement. Our extremal question fixes the number of all-distance rounds and minimizes the order of a tied pair of trees.

I found no previous classification of these minimum pairs for two or more rounds in searches for iterated distance-degree sequences, tree path tables, shortest-path WL, metric color refinement, extremal iteration counts and the specific 74-vertex case. Priority remains uncertain. The main advance over the [size theorem](exact-rounds.md) is rigidity at equality. The classification covers the first two possible orders. It leaves the pairs at $p_r+2$ and beyond open.

To rebuild, run `python verify.py /path/to/lean` in this directory with Lean 4.19.0.
