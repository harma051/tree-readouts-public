# Why degree five is unavoidable

In distance refinement every vertex starts with the same color. At each round it records its old color and a multiset of **(distance, old color)** pairs, one per vertex. A pair of trees is still tied if the resulting color histograms agree. All trees here are finite and unweighted.

For $r\ge2$, take **any** nonisomorphic pair that stays tied for $r$ rounds at the [smallest possible order](exact-rounds.md),

$$
N=p_r=\frac{14\cdot4^r-2}{3}.
$$

**Every center has degree exactly five.** Conversely, there are minimum pairs in which **no** vertex has degree above five. So a maximum degree cap $D$ permits the unrestricted minimum exactly when $D\ge5$. All eight branches off the central edge have equal order. See [degree limits](degrees.md) for what changes when the degree cap is smaller.

[Exact structure](FourBranches.lean) · [Attainment](Five.lean) · [Lower bound](CenterDegree.lean) · [Matching theorem](Quarters.lean) · [Reproduce the figure and check the counts](quarters.py)

## A constraint on every possible matching

Each minimum tree has a central edge. Removing the edge leaves two halves of equal size and the two centers have the same round-$r$ color. This follows from [complete separation in the next round](overlap.md#what-every-minimum-pair-looks-like-at-the-center).

Match the vertices of the first tree to vertices of the second by round-$r$ color, breaking ties however you like. The centers must go to centers because colors determine eccentricity. Set the two centers of each tree aside. Call the remaining vertices of each half a side.

**Each side sends exactly half of its vertices to each side of the other tree.** Every one of the four counts is

$$
p_{r-1}=\frac{N-2}{4}.
$$

| Rounds tied | Order per tree | Noncentral vertices per side | Number sent to each target side |
|---:|---:|---:|---:|
| 2 | 74 | 36 | 18 |
| 3 | 298 | 148 | 74 |
| 4 | 1,194 | 596 | 298 |

![Two 74-vertex trees showing one way to match the vertices in four groups of 18.](quarters.svg)

In this example one matching takes each lettered group to the corresponding copy in the other tree. The left tree groups P with Q and R with S. The right tree groups P with R and Q with S. The colors in the drawing identify the four groups for this matching. They are separate from the refinement colors. Changing the matching can change the groups' members, but the counts are forced.

To try it, download the [offline explorer](thresholds.html) and open it in a browser. With two or three rounds selected, choose **Trace a minimum pair** and then **Shuffle matching**. The explorer matches only equal refinement colors and recomputes all four counts. Select a round to return to the overlap display.

## Proof of the four equal counts

Put $p=p_{r-1}$, so $N=4p+2$. Choose centers $x,y$, one in each tree. Their round-$r$ colors agree. The two rooted halves at $x,y$ contain $2p+1$ vertices each.

**Their internal round-$r$ color histograms must differ.** If the histograms were equal, the two centers would keep the same color in the next round. Indeed, distance from a center to a vertex is determined by the vertex's eccentricity and whether it belongs to the same half. The whole-tree histogram agrees already. A surviving center match contradicts [disjointness at the minimum](CommonPart.lean).

The [branch discrepancy bound](ToneRise.lean) now forces at least $p$ unmatched entries in each half. Thus at most $p+1$ entries per half can match. We can always pair $x$ with $y$ in addition to all the noncentral matches from one specified side to the other. This leaves room for at most $p$ such matches. Each source side has $2p$ vertices and only two destinations. Both counts are therefore exactly $p$. See [Tree.exactQuarters](Quarters.lean).

This also says something about repeated colors. **A noncentral color cannot occur on both sides in both trees.** Otherwise swap the destinations of two vertices of that color on opposite sides whose images also lie on opposite sides. This preserves the colors and changes a forced count by one. [Tree.sideRigid](NoMix.lean) formalizes this swap.

## How the counts force four children

Call the centers in the first tree $x,a$ and those in the second tree $y,b$. A child of a center is a neighbor other than the opposite center. Every such child must map to a child of a center in the other tree because eccentricity is preserved.

Group the **children** by source and destination. Beneath each child is a branch, consisting of the child and all its descendants.

| | Sent to $y$ | Sent to $b$ |
|---|---|---|
| Children of $x$ | A | B |
| Children of $a$ | C | D |

We will show that every cell has at least two children. Counts for all vertices do not directly give counts for children. The chosen matching need not preserve edges or branches.

1. **No cell is empty.** Take one of the $p$ vertices going from the $x$ side to the $y$ side. The children above this vertex and its image have equal round-$r$ colors. This follows by [truncating their ancestor labels](uniform.md#from-one-round-to-all-rounds). If cell A were empty, the first child would map to the $b$ side and the second would have a preimage on the $a$ side. Swapping those two destinations contradicts the forced counts.
2. **Opposite cells have equal previous inventories.** For each child record the multiset of round-$(r-1)$ colors in its branch. A child's round-$r$ color determines this multiset. So we may compute the inventory of a group of children on either side of the matching, even though individual descendants may go elsewhere. The centers $x$ and $b$ have the same round-$r$ color. After removing the center entry from each of their previous half inventories we obtain A plus B equal to B plus D. Cancel B. Thus A and D have equal inventories. The number of children is read off by counting the entries at the first eccentricity above the center.
3. **A singleton is impossible.** If A had one child, D would have one too. They would have identical previous branch inventories. Since their parent colors agree, the children would also have equal round-$r$ colors by [Tree.toneChild](Tones.lean). That color would then occur on both sides of both trees, which the swap argument forbids.

The choices of centers were arbitrary. Each center must have at least two children sent to each target side, plus the other center as a neighbor. That gives **at least five neighbors**. [Corners](Corners.lean) proves the first two steps and [CenterDegree](CenterDegree.lean) proves the last.

## Equality forces four children

Take diagonally opposite cells A and D. Their previous inventories agree. No branch in A can have the same previous inventory as any branch in D. If it did, the two child roots would have the same current color, contradicting the swap argument above. Each diagonal therefore gives an exchange with nothing left to cancel.

The exchange bound gives at least $p_{r-1}$ vertices in the branches rooted in A and at least as many in B. Together they exhaust a half minus its center, exactly $2p_{r-1}$ vertices. Both bounds are equalities. This counts the branches selected by **where their roots go**, independently of where the matching sends their descendants.

* At $r=2$ each group has 18 vertices. After cancellation each changed branch costs at least five, so four branches cannot fit. For three, the only new size triples at total 18 are $(5,5,8)$, $(5,6,7)$ and $(6,6,6)$. [FiniteCases](FiniteCases.lean) checks all three in the Lean kernel. Each would leave a common branch inventory to cancel. With two branches left the possible splits are $5+13,6+12,7+11,8+10,9+9$. In each unequal split a change to the smaller branch leaves a detectable row that no larger branch can supply. [EvenSplit](EvenSplit.lean) checks this for the interior context. [Header](Header.lean) excludes the 13-vertex case using the row residue modulo 31.
* For $r\ge3$, isolate the previous color class of any chosen child. All its descendants can be selected by that color. This class alone costs at least $4p_{r-2}+m$ vertices, where $m$ is the number of roots in the class. Since $m\ge2$ and the entire group costs $4p_{r-2}+2$, those two roots exhaust the group. Their previous colors agree, so their branch sizes agree as well.

Thus **each cell has two child roots** and each center has four children plus its partner. For every $r\ge2$ each branch has order $p_{r-1}/2$. At $r=2$ all eight branches have nine vertices each. At $r=3$ this accounts for all $298=2+8\cdot37$ vertices. The [uniqueness theorem](unique.md) determines the internal shapes of all eight branches.

[TightExchange](TightExchange.lean) proves the equality case. [TightCorners](TightCorners.lean) applies it to every matching and [FourBranches](FourBranches.lean) gives the degree and branch sizes.

## Attainment and the first round

The [recursive construction](exact-rounds.md#where-the-number-comes-from) puts four children below each new root. A root acquires at most one further edge to its parent or the opposite center. The seed already fits this bound. [Piece.attainFive](Five.lean) verifies the degree cap on all vertices for every positive round, and [Tree.exactDegree](Five.lean) combines both directions for $r\ge2$.

One round genuinely differs. The [diameter-seven pair](eighteen.md) has 18 vertices per tree and maximum degree at most four, proved in [Eighteen](Eighteen.lean). The equal-center-color argument needs at least two rounds.

## Relation to earlier results

We thank the following authors for useful comparisons with ordinary refinement and metric symmetry. [Kiefer and de Mel](https://arxiv.org/abs/2510.20802) classify low-degree graphs with extreme stabilization time for ordinary neighbor-based color refinement. [Zhang et al.](https://arxiv.org/pdf/2301.09505#page=7) define refinement using shortest-path distances. The question here fixes the number of **distance** rounds and minimizes the order of two nonisomorphic trees with the same histogram. The [earlier distance-table question](eighteen.md) concerns one round.

I found no statement of the degree-five cutoff or the four forced counts in searches for bounded-degree refinement, metric symmetry, distance-degree sequences, tree path tables and shortest-path WL. The search does not establish priority.

Run `python quarters.py` to independently check these counts on the recursive examples. It computes the minimum and maximum possible overlap for every cell one color at a time. The script checks orders 74, 298 and 1,194. Add `--draw` to regenerate the figure. For an optional check of the explorer logic, run `node check-thresholds.cjs`. The proofs for arbitrary trees are included in `python verify.py /path/to/lean`.
