# How long can two different trees look the same?

Give each vertex a list of distances to every vertex in its tree. Forget the names and compare the collections of lists. Two different trees can tie. Now let each vertex record **which kinds of vertices** it sees at each distance, using the previous lists as the kinds. How big must two trees be to tie again?

**At one round the smallest examples have 18 vertices per tree. There are two pairs. At two rounds the minimum jumps to 74 and only one pair works. At every later round the smallest pair is still unique.**

[Proof of the minimum](deletions/exact-rounds.md) · [Why the pair is unique](deletions/unique.md) · [First unequal walk count](deletions/first-difference.md) · [Prescribe every split](deletions/universality.md) · [Earlier work and corrections](docs/credits.md) · [Lean index](deletions/README.md#formal-statements)

![The two 74-vertex trees have the same eight branches. The first tree puts all four C branches at one center. The second puts two at each center.](deletions/unique-pair.png)

## What forces the jump from 18 to 74?

A round keeps each vertex's old color and records the multiset of pairs (distance, old color) over **all** vertices, including itself. Start with one color and compare the number of vertices of each resulting color across the trees. A tie means every count agrees. The question concerns the smallest **nonisomorphic** trees that tie, so relabeling a tree never counts.

In the picture, cut the central edge. Each center carries four nine-vertex branches. There are two branches of shape A, two of B and four of C. The first tree puts all four C branches at one center. The second puts one A, one B and two Cs at each center. Two rounds miss the regrouping. In round three, **every vertex loses its match**.

The hard part is ruling out anything smaller. To keep the regrouping hidden, changes on one side must cancel changes on the other. The [counting argument](deletions/unique.md#why-no-other-pair-works) forces four copies' worth of the previous minimum, plus the two centers. At equality the branches have no room left for other changes. This pins down the grouping, even though we allowed every tree shape.

| Rounds tied | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Smallest order per tree | 18 | 74 | 298 | 1,194 |
| Unordered pairs at that order, up to isomorphism | 2 | 1 | 1 | 1 |

For $r\ge1$ the minimum is $p_r=(14\cdot4^r-2)/3$. Starting instead with each vertex's distance to its farthest vertex gives the same minimum and just one pair even in round one. The [degree limits](deletions/degrees.md) and [one-tree version](deletions/unique.md#the-two-smallest-single-trees) explain how the answer depends on the allowed shapes and symmetries.

**Historical credit.** We are grateful to [Quintas and Slater, Fig. 2.1](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=4) and [Diudea and colleagues, Fig. 2(a)](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=8). Together their papers already exhibit both 18-vertex pairs. See the [drawings, edge check and correction](deletions/eighteen.md) for how this bears on the uniqueness conjecture recorded by Dulio and Pannone. Our focus is the proof of completeness and the transition to uniqueness.

## What if we also know the spectrum?

A closed walk follows edges and ends where it started. Its steps may retrace edges. Knowing the total number of closed walks of every length is equivalent to knowing the adjacency spectrum.

**Two distance rounds, at most 77 vertices per tree.** For every nonisomorphic tie, the first unequal closed-walk count fits one of these two rows.

| First unequal length | Absolute gap | Smallest pair |
|---:|---:|---:|
| 28 | 1,792 | 74 vertices per tree |
| 30 | 1,920 | 76 vertices per tree |

At 76 vertices, all counts through length 29 can agree. Checking through 30 always works, even with 77 vertices. In both rows the gap divided by the length is **64**. [Why the ratio is fixed at each round](deletions/first-difference.md) · [Try the prediction offline](deletions/spectrum.html)

For any $r\ge1$, let $\sigma_r$ be the smallest order per tree when we require **both** a distance tie and equal adjacency spectra. Then

$$
\boxed{2^r\le\sigma_r-p_r\le 7\cdot 2^r.}
$$

The extra cost grows like the square root of the distance-only minimum. The [lower bound applies to arbitrary trees](deletions/SpectralBand.lean). The [construction](deletions/spectrum.md) uses maximum degree at most six. At two rounds the exact minimum is still open between **78 and 102**.

**What would a better pair have to hide?** At every round from four onward, any improvement on the construction forces one of [four types of smaller forest pairs](deletions/descent.md). The largest has just 351 vertices per side. And near the minimum, [cutting the central edge](deletions/descent.md#why-cutting-the-center-works) preserves whether two tied trees are cospectral.

There is also a sharp answer for a limited number of counts. For an order cap of $p_r+e$, where $0\le e<2^r$, the [shortest sufficient prefix](deletions/SharpPrefix.lean) ends at length $8\cdot 2^r-4+2\lfloor e/2\rfloor$. Every possible first difference in this range is classified.

This differs from giving every vertex the walk counts to **each destination** in each round. Even that stronger rule and the distance rule both take [about $\log_4 N$ rounds](deletions/logarithmic.md) in the worst case, up to an additive constant.

## What can we recover by deleting vertices?

For each set of $q$ vertices, delete it and record the characteristic polynomial of what remains. Keep repetitions and forget which set produced which polynomial. This collection is the **$q$-deck**. The zero-deck just records the original spectrum.

**Every finite pattern of nested splits can occur.** Start with any number of labels. Decide which groups split after each deletion level. The only rule is that labels separated by the accumulated data stay separate. If the final groups are singletons, [our construction](deletions/universality.md) realizes that schedule with trees of maximum degree three at every sufficiently large order.

For example, six trees on 1,146 vertices each can reveal the following groups. At level three one group splits three ways. At level four two groups split simultaneously.

| Decks observed | Groups still tied |
|---|---|
| Original spectrum | ABCDEF |
| Through one or two deletions | ABCD · EF |
| Through three | A · B · CD · EF |
| Through four | A · B · C · D · E · F |

[Build your own example](deletions/universality.md#try-a-different-pattern) · [Lean classification](deletions/DeckUniversality.lean)

We can prescribe **any positive** $q$ and construct an exponential number of trees of maximum degree three whose smaller decks all coincide. At exactly $q$, one integer recovers the entire hidden binary word. For example, at every order from 431 onward, 32 trees can agree through one deletion and all separate at two.

* [How the decoder works](deletions/all-orders.md) and [where it fails](deletions/blind.md). The choice of trees matters. On another family, evaluating every polynomial at the same point can erase the entire distinction.
* [Revealing a pairing](deletions/sums.md). Two counts can become visible at $a$ and $b$ deletions while their pairing stays hidden until $a+b$.
* [Three tests on the same trees](deletions/rounds.md). A single construction links walk refinement, adaptive choices and deletion thresholds.

## Other ways to explore

* Download the standalone [distance](deletions/thresholds.html), [closed-walk](deletions/spectrum.html) or [cutoff](deletions/cutoffs.html) explorer and open it locally. Try length 28 on 74, 75 and 76 vertices.
* [Walk-equivalent trees](walk-cubes/README.md) hide an entire Hamming cube from vertexwise walk counts. A transport distance recovers exactly how many bits changed. The [four-tree example](docs/readouts.md) is a simpler introduction to the switches.
* [Proof and reproduction guide](deletions/README.md) covers the remaining results and auxiliary constructions. [Sources and scope](docs/credits.md) separates prior examples, formal results, computations and open questions.

## Reproduce the main results

From the repository root, use Python 3.10+ with assertions enabled and Lean 4.19.0.

~~~sh
python deletions/eighteen.py
python deletions/spectrum.py
python deletions/center_test.py
python deletions/splits.py --test
python deletions/verify.py
~~~

The first four commands check examples independently. The last rebuilds the distance and deletion proofs from source in a fresh directory with warnings treated as errors and audits selected axiom dependencies. Pass the Lean executable as a final argument if needed. The [walk cubes](walk-cubes/README.md#check-the-claims) and [finite walk-count example](docs/verification.md) have separate verifiers.

This is an AI-assisted research draft. We welcome corrections, references we missed and independent checks of the definitions and proofs.
