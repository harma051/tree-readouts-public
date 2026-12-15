# The first unequal walk count is predictable

[What can happen beyond this range](descent.md)

Pick any two nonisomorphic trees with **at most 77 vertices each**. Give every vertex the same color. Twice, let each vertex keep its color and record the multiset of distances to every color, including itself. Suppose the two trees still have identical counts of every color.

Start a walk at any vertex, follow edges and end at that same vertex. Count all such walks of length $j$ over all starting vertices. Repeated vertices and edges are allowed. Call the count $M_j$.

**There are only two possibilities for the first difference.**

| First unequal length | Absolute difference | Smallest example |
|---:|---:|---:|
| 28 | 1,792 | 74 vertices |
| 30 | 1,920 | 76 vertices |

All shorter counts agree. In either row, dividing the difference by the length gives **64**. No pair in this size range can have the same adjacency spectrum.

[Try both predictions offline](spectrum.html) · [The main Lean statements](SharpPrefix.lean) · [Both starting colors and the spectral minimum](SpectralBand.lean)

## The general rule

Let $r\ge1$ be the number of rounds. Write

$$
p_r=\frac{14\cdot4^r-2}{3},\qquad L_r=8\cdot2^r-4,\qquad c_r=2^{2^r-1}.
$$

The [distance-only minimum](exact-rounds.md) is $p_r$ vertices per tree. Allow $e$ extra vertices, where **$0\le e<2^r$**. Take all nonisomorphic pairs that tie through round $r$ and have order **at most** $p_r+e$.

* The possible first unequal lengths are exactly $L_r,L_r+2,\ldots,L_r+2\lfloor e/2\rfloor$. Each length occurs for some pair under the cap.
* If the first difference is at $j$, its magnitude is exactly $j c_r^2$. The sign depends on which tree you put first.
* Checking **all counts through** $L_r+2\lfloor e/2\rfloor$ always suffices to decide isomorphism after a tie. Every shorter prefix fails on some pair. Checking only the last count is a separate question.

These statements hold also when each initial color is the distance to a farthest vertex. Such a tie implies a uniform-start tie, and the examples attaining each length work with both starts. The examples even have maximum degree at most five. The upper limit on $e$ is where this proof stops. We do not claim failure at the next order.

| Rounds | Order cap | Possible first unequal lengths | Absolute gap divided by length |
|---:|---:|---|---:|
| 1 | 19 | 12 | 4 |
| 2 | 75 | 28 | 64 |
| 2 | 77 | 28, 30 | 64 |
| 3 | 305 | 60, 62, 64, 66 | 16,384 |
| 4 | 1,209 | 124, 126, …, 138 | 1,073,741,824 |

For instance, three rounds at 305 vertices have an exact worst case of 66 steps. A pair on 304 vertices attains it. The cap matters here. We do not assert that every listed length occurs at precisely 305.

## What this says about the full spectrum

Let $\sigma_r$ be the minimum order per tree if the two trees must also agree at **every** walk length. The first-difference theorem excludes all orders below $p_r+2^r$. Combine it with the [construction using a three-root forest](spectrum.md#the-bound-at-any-round) to get

$$
\boxed{2^r\le \sigma_r-p_r\le7\cdot2^r.}
$$

Thus the extra cost grows on the scale of the **square root of the distance-only minimum**. It grows without bound while its fraction of the tree tends to zero. Determining the exact excess remains open here. In particular, the interval for two rounds is **78 to 102**.

The proof of the lower bound starts with arbitrary finite tree metrics. There is no bound on their degrees, no prescribed center and no assumption about how the pair was built. This is why the result goes beyond [optimizing a given exchange construction](ExchangeCost.lean).

## Why the proof works

### 1. Find the part of the tree that actually changes

Orient the tree away from its one or two centers. A branch inventory is the multiset of current colors on a root and all its descendants. At a common level, remove matching inventories in pairs. Within the size budget the removed small branches have the same rooted shapes. When one matching inventory is itself large enough to hide a change, follow the change into its children.

For $r\ge2$, put $d=p_{r-1}$. The important estimate concerns $m$ remaining roots of one color, each with $s$ descendants excluding itself. Compare one branch on the left with every branch on the right. Each comparison must lose at least $d$ entries from the inventory. Counting the overlap with all $m$ branches gives

$$
md+s\le ms.
$$

For $m\ge3$ this forces $ms\ge 9d/2$. That exceeds the available budget for descendants. A second discrepant color class would also be too expensive. Exactly two roots remain on each side, all with the same color and order. See [Crowding](Crowding.lean) and [Clashes](Clashes.lean).

### 2. Account for every way the four branches can differ

If the child inventories match across the two sides collectively, match each child with its counterpart and sort by its old and new parent. That gives four groups. Calling the two smaller changes $P\leftrightarrow Q$ and $R\leftrightarrow S$, the regrouping is

$$
(P,R)\quad(Q,S)\qquad\longleftrightarrow\qquad(P,S)\quad(Q,R).
$$

Each parenthesis adds a parent. Both smaller changes cost at least $d$, and each extra vertex in either one is duplicated. The two smaller problems therefore stay inside the same bound one round down.

There is another possibility. The child inventories themselves can disagree. The same counting argument then forces two large children on each side, one per parent. Everything beside those children has matching shape. We strip off that common layer and continue at the **same** round. This step is what lets the proof handle a change buried below the centers.

The recursion ends with a finite check. For an interior one-round change, after cancellation the 18-vertex case has the familiar three branch shapes. A reduced 19-vertex change is impossible. Each changed component has order at least five, so there can be only two or three. For two components a distance row distinguishes the smaller alternatives and cannot come from the larger one. For three components the only size lists are $(5,5,9),(5,6,8),(5,7,7),(6,6,7)$. Lean checks all four. A 19-vertex pair **with** a common part is still allowed. The one-round case at the center of a whole tree is handled separately by the [earlier classification](delays.md).

[Splitting the four groups](Crossing.lean) · [Matching outer branches](Dressing.lean) · [Recursion](NearShapes.lean) · [Two components](OddInterior.lean) · [Three components](TripleInterior.lean) · [Exclusion at 19](NoNineteen.lean)

### 3. Track two walk counts

For a rooted forest, let $X$ be the generating series counting walks from roots back to roots. Let $F$ count closed walks starting anywhere. Both series add over disjoint components. Put a new parent above the roots. With $t$ marking a step, write $D=1-t^2X$. The new series are

$$
X_{\rm new}=1/D,\qquad F_{\rm new}=F+1-\frac{tD'}{D}.
$$

Each excursion from the new parent uses two edges in addition to the walk in the forest. This gives the geometric series for $X_{\rm new}$. For the second identity we sum returns at every vertex, accounting for visits to the parent. [WalkMessages](WalkMessages.lean), [BranchTraces](BranchTraces.lean) and [WholeTrace](WholeTrace.lean) derive the calculation from the actual walk recurrence, including the edge between two centers.

Suppose the two smaller changes have first return differences $a t^i$ and $b t^j$. In the four-group exchange the linear terms cancel. The first surviving product is at $k=i+j+4$. Up to orientation, the return coefficient is $2ab$ and the trace coefficient is $kab$. A common outer layer can delay the return difference by two while leaving the first trace difference intact. Tracking only the return series would lose that distinction.

At the bottom the basic return difference has coefficient 2 at length 4. At the first regrouping the trace gap is $12\cdot2^2=48$ and the return coefficient passed upward has magnitude $2\cdot2^2=8$. At the second regrouping, the two return coefficients of magnitude 8 give a trace gap of $64k$ at the first unequal length $k$. In general $c_1=2$ and $c_{r+1}=2c_r^2$, giving the trace gap $k c_r^2$.

### 4. Spend the extra vertices

A change with $e$ extra vertices can delay the return difference by at most $2e$. A regrouping duplicates the two inputs, so it can delay the **trace** difference by at most $e$. Common outer layers do not increase that trace delay. All possible delays are even.

To attain delay $2t$, put $t$ new parents above each copy of one input at the last regrouping. This uses exactly $2t$ extra vertices. It proves sharpness for every order cap in the range.

[Leading coefficients](FourReturns.lean) · [All allowed shapes](Detection.lean) · [Witnesses and exact cutoff](SharpPrefix.lean) · [Reproduce the small examples](spectrum.py)

## Where this fits in the literature

We are deeply grateful to the researchers whose work makes this question precise. Each comparison below describes what we used and why the questions differ.

* We thank [Zhang and colleagues, equation 4](https://arxiv.org/pdf/2301.09505#page=7) for the shortest-path distance refinement rule. The round count here is fixed before the trees are compared.
* We especially thank [Hua Wang and Shuai Yuan](https://combinatorialpress.com/article/jcmcc/Volume%20096/vol-096-paper%204.pdf#page=1) for their work on ordering trees by the first unequal spectral moment. They study trees with a given degree sequence. Here we condition on a tie after distance refinement and determine all possible first indices and their gaps under an order cap.
* We are grateful to Schwenk and to [McKay, who describes and extends Schwenk’s work](https://users.cecs.anu.edu.au/~bdm/papers/SpectralTrees.pdf#page=1) for the rooted replacement tradition and to [Wagner and Wang](https://digitalcommons.georgiasouthern.edu/math-sci-facpubs/219/) for studying simultaneous agreement of several invariants. We thank [Limeng Lin, Quanyu Tang, Kehua Wang and Wei Wang](https://arxiv.org/abs/2608.16497) for their construction matching six matrix spectra. Agreement of the distance **matrix spectrum** and agreement of iterated vertex color histograms are different conditions.
* We thank [Fangyuan Lin, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) for a closely related regrouping used to study samples of leaves. We also thank [van Dam and Haemers, Lemma 1](https://jupiter.math.nycu.edu.tw/~weng/references/distance-regular%20graphs/cospec_2003.pdf#page=3) for the equivalence between equality of all walk totals and adjacency cospectrality at equal order. The statements proved here in Lean use integer walk counts.

I searched for earlier results under shortest-path WL, distance degree sequences, path tables and path layer matrices, cospectral trees, spectral moments and S-order. I found no earlier statement of the additive order bound or the exact first-difference rule for this joint test. These searches cannot establish priority. I found no conflict with the works above.
