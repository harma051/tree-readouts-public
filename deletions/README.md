# Proof guide for tree refinement and deletion spectra

[Overview](../README.md) · [Acknowledgments and historical corrections](../docs/credits.md) · [Lean entry points](#formal-statements) · [Checks](#independent-checks)

## When polynomial decks first differ

[Every nested pattern of first differences](universality.md) can be realized at every sufficiently large order. The [spectral reduction](descent.md) explains the remaining cases for distance ties.


Fix $q\ge 2$, let $m$ be the largest power of two at most $q$, and choose **any**

$$
N \ge 10m(3q-2m)-1.
$$

There are two trees of order $N$ with maximum degree at most three whose vertex-deletion polynomial multisets agree for every deletion size below $q$ and differ at $q$. Each multiset records one adjacency characteristic polynomial per subset, including multiplicities. For $q=3$ this gives every order from **99** onward. The minimum at three deletions is unknown. [Why the evaluation point matters](blind.md) explains a limitation of this construction.

[Smaller pairs and optimal splits](smaller.md) · [Original marked construction](threshold.md) · [Original extension](extension.md) · [21-vertex example](minimum.md) · [Interactive witness](example.html) · [Related work](literature.md)

## Distance and walk-count refinement

[The smallest pair is unique from round two onward](unique.md). The same recursion determines the unique smallest tree containing two unresolved vertices in distinct orbits.

[Matching every closed-walk total](spectrum.md) costs between $2^r$ and $7\cdot2^r$ extra vertices per tree. The [exact first-difference rule](first-difference.md) gives the possible lengths, the size of the first gap and the sharp prefix of walk counts under an order cap. [Larger examples](delays.md) show how placing extra vertices at different steps affects the delay.

[One extra count resolves every minimum collision](forced.md). The [walk cutoff](cutoffs.md) holds for every minimum pair from a uniform start. The [trace calculation](returns.md) explains the factor of two between local and total walk lengths.

[Exactly two 18-vertex pairs](eighteen.md) attain the minimum for equal distance tables. We thank the [earlier authors](eighteen.md#history-and-priority) for both examples. Lean proves that the list is complete.

[Exact round minima](exact-rounds.md) cover pairs of trees and orbits in one tree, starting uniformly or by eccentricity. [The uniform proof](uniform.md) explains why the first round costs no extra step.

[Overlap at the first split](overlap.md) gives the maximum number of vertices that can still match by color. The [offline explorer](thresholds.html) computes the matches and the single-tree examples. Download the file and open it locally.

[The central edge](quarters.md) forces four equal matching counts in every minimum pair from round two onward. Every center has degree five. The [degree limits](degrees.md#which-orders-are-possible) determine every possible order for maximum degrees three and four under both starts.

[Inputs at a vertex split](rows.md) explains why the minimum loss doubles when the whole trees still agree. The [diagram](rows.svg) shows both costs using the same two 19-vertex trees.

[Prescribing the distance](spacing.md) gives a sharp minimum for every positive separation and round. [AllSizes](AllSizes.lean) constructs witnesses at each exact order above the unrestricted thresholds.

[Logarithmic round complexity](logarithmic.md) gives the worst-case round count up to an additive constant on trees for both walk and distance refinement.

[Exact round thresholds](rounds.md) links three tests on the same pair of trees. They first separate at refinement round $r$, remain indistinguishable through $r$ sequential choices and first differ at $2^r$ deletions.

## Many trees separated at one level

[All orders](all-orders.md) strengthens the binary and flexible codes. At every order from 431 onward there are 32 trees first distinguished by two deletions. The same score differences work at every order.

[Exponential families](simultaneous.md) gives one tree per binary word of length $d$. All lower decks agree and a single integer from the $q$-deck determines the entire word. At fixed $q$ the order is linear in $d$. For instance 32 trees of order 432 first separate at level two.

## Three readings

[Flexible levels](sums.md) gives the same ten symbols at any $a<b$ and their sum. For a final level that is not a power of two, an appropriate split matches the binary code’s order.

[Two counts and a pairing](correlation.md) gives ten symbols per position. The first differing string determines whether the decks first separate at $2q$, $3q$ or $5q$.

## Two messages

[Collective cancellation](collective.md) gives exponential branching twice, using correlations among the same positions. See the [priority review](priority.md) for the literature on exponential families and the decoder.

## A family with a prescribed sequence of splits

[One more bit at each deletion level](hierarchy.md) constructs a tree for every binary word of a given length. If two words first differ at position $j$ starting from zero, their first different deck is at $q+j$ deletions. The [compact construction](smaller.md) reduces the original eight-tree example from 371 to 300 vertices per tree. [Simultaneous experiments](experiments.md) shows how one correspondence handles every subdeletion of a marked set, even when the blocked coordinates change during a walk.

## Formal statements

| Result | Lean entry point |
|---|---|
| Failure of evaluation at 2 | [Three.blind39, Three.blindFamily](Blind.lean) |
| Exact minima from identical colors | [Tree.exactUniform](UniformBound.lean), [Tree.exactUniformOrbit and Tree.exactUniformSplit](UniformOrbits.lean) |
| Exact overlap at the first split | [Tree.variation and Tree.exactOverlap](TotalVariation.lean), [round-zero counterexample](RoundZero.lean) |
| Minimum loss in the input rows of two vertices | [Tree.rowDichotomy and Tree.exactAcrossRows](RowAfter.lean), [Tree.sharpRowVariation](RowSharp.lean) |
| Exact matching counts and degree cutoff | [Tree.exactQuarters](Quarters.lean), [Tree.sideRigid](NoMix.lean), [Tree.minimumDegree](CenterDegree.lean), [Tree.exactDegree](Five.lean) |
| Structure at minimum order | [Tree.disjointAtMinimum](CommonPart.lean), [Tree.balancedCenters and Tree.exactSingleCenter](MinimumCenters.lean) |
| Distance between unresolved vertices | [Tree.exactSpacing](AtDistance.lean), [Tree.exactFirst](FirstLaw.lean) |
| Exact minima with eccentricity supplied | [Tree.exactOrder](Thresholds.lean), [Tree.exactOrbit and Tree.exactSplit](LateSplit.lean) |
| Unique minimum pairs and single trees | [UniqueMinimum](UniqueMinimum.lean), [UniqueOrbit](UniqueOrbit.lean), [one extra vertex](OneMore.lean) |
| Degree caps and exact orders | [CappedLaw](CappedLaw.lean), [UniformDegrees](UniformDegrees.lean), [CappedOrders](CappedOrders.lean) |
| One closed-walk count and its range | [ForcedWalks](ForcedWalks.lean), [NextMoment](NextMoment.lean), [MomentRange](MomentRange.lean) |
| Arbitrary nested splits, order bound and converse | [Relay.classification and Relay.universal](DeckUniversality.lean), [flags](SplitFlags.lean), [assemble](DeckSchedule.lean), [relay](DeckRelay.lean) |
| Wider structural theorem and central edge test | [Tree.wideFrame](NearShapes.lean), [Tree.centralTest](Descent.lean) |
| Necessary conditions for a better spectral pair | [Tree.localObstruction](ThreeRounds.lean), [Tree.shortList and Tree.twentyNecessary](ReducedInputs.lean) |
| Six explicit return comparisons from the exploratory search | [TwentyReturns](TwentyReturns.lean), [scope and remaining coverage question](descent.md#a-test-at-20-vertices) |
| Matching every closed-walk total | [Tree.spectralBand](SpectralBand.lean), [Tree.unrestricted](Unrestricted.lean), [Piece.sevenExtra](SpectralCost.lean) |
| Exact first unequal lengths, gaps and prefix cutoff | [Tree.firstLaw, Tree.allBreaks, Tree.sharpPrefix](SharpPrefix.lean), [Tree.prefixBoth](SpectralBand.lean) |
| How the proof rules out all smaller trees | [Tree.nearShapes](NearShapes.lean), [GF.finishGap and GF.fullTrace](WholeTrace.lean) |
| Optimum within a specified exchange family | [Piece.exchangeOptimum](ExchangeCost.lean) |
| Logarithmic upper and lower bounds | [Tree.bound and Tree.walkBound](Leading.lean), [Play.lower](Bounds.lean), [every order and single-tree bounds](AllSpectral.lean) |
| Walk refinement and online matching | [Play.sharp](Depth.lean) and [Play.colors](Profiles.lean) |
| All orders and marked tests | [AnySize.binary](AnySize.lean) and [Sums.combined](Combined.lean) |
| Flexible readings | [Sums.three](Sums.lean) and [Sums.sameWidth](Width.lean) |
| Three readings | [Codes.ten](Ten.lean) and [Mixed.five](Fifth.lean) |
| Two messages | [Messages.twoMessages](Messages.lean) and [Collective.bits](Collective.lean) |
| Exponential family | [Signal.exponential](Simultaneous.lean) and [Signal.transmit](Spine.lean) |
| Improved all-orders pair | [Three.everySize, Three.exactSize](Plans.lean) and [Three.Strong.graft](Graft.lean) |
| Optimal cost for the specified switch and hierarchy obstruction | [Three.optimal, Three.hierarchyLimit](Limits.lean) |
| Smaller hierarchy | [Three.compact, Three.saving](Compact.lean) |
| Original marked family | [deletionThreshold](Determinant.lean), [experiments](Experiments.lean) and [hierarchyPair](Hierarchy.lean) |

The original pair construction with the 11-vertex seed still has a separate all-orders proof in [Middle.lean](Middle.lean). To check the proofs, run this command from here using Python 3.10 or later and Lean 4.19.0 with Std.

~~~sh
python verify.py
~~~

Alternatively pass the path to the Lean executable as the first argument. Keep the sibling walk-cubes directory in place for Twin.lean. The verifier builds in a fresh directory with warnings as errors and audits dependencies of the main theorems. This suite and the original repository's Lake targets are independent.

Some finite checks take several minutes without printing a theorem name. The verifier compiles all modules in sequence and ends with a count of the modules and selected axiom reports. The reports allow only `propext`, `Classical.choice` and `Quot.sound`.

### The two tree representations

* The distance results use [a finite tree metric](Geometry.lean). A list names every vertex exactly once. Distances are natural numbers, a unit step toward any other vertex exists, and all other neighbors go one step farther away. The [uniform test](DistanceColors.lean) compares distances and old colors via a separate bijection for each vertex. A final bijection compares the color histograms. The [walk totals](TraceParts.lean) sum the diagonal entries of the integer walk recurrence over this same metric.
* In the deletion results, a tree is an empty branch or one new vertex above two disjoint branches. There is one edge to each nonempty child. This represents subcubic trees with a chosen root of degree at most two. The generated examples are nonempty. A mask gives each vertex its own independent Boolean. The function allSets sums over the entire product of choices exactly once.
* A polynomial is represented by its values at all integers. This determines an integer polynomial uniquely. The code uses a local determinant expansion for forests. Each surviving row and column must be occupied once. A permutation of nonzero entries consists of diagonal choices and disjoint transpositions because a longer cycle would be a cycle in the tree. Each transposition contributes $-1$. The four boundary states and the noFlow theorem reduce this expansion to two polynomial responses. This is a specialized forest definition, with no dependency on a general matrix or eigenvalue library.
* The function multiplicity uses the expansion and a direct count of selected bits. Theorem sameDeck proves that equality of these multiplicity functions is equivalent to equality against every integer test function. Thus the proof compares the full multiset, including collision multiplicities. Different multisets imply nonisomorphism since relabeling permutes subsets and preserves their polynomials.
* [Deck](Deck.lean) and [Layer](Layer.lean) prove the switching cancellation and derive the first surviving coefficient from the two child differences. [Field](Field.lean) checks reduction modulo five. [Trees](Trees.lean) and [Singles](Singles.lean) evaluate the seed from the actual tree and its vertex deletions. [Threshold](Threshold.lean) proves nonvanishing. [Exact](Exact.lean) combines these facts for all $q$. [Padding](Padding.lean) and [Middle](Middle.lean) handle all larger sizes.
* [Coefficients](Coefficients.lean) verifies a coefficient-list implementation. [Witness](Witness.lean) constructs the named 21-vertex subcubic example. It proves full and single-deletion polynomial equality at corresponding labels, agreement of local degree lists and failure of isomorphism by a walk count.

### Scope

For **vertex-deletion spectra**, the smallest-order and pair-count claims in [the census](minimum.md) rely on C# and Python enumeration. There is no Lean minimality proof for that census. For **distance refinement**, the minimum orders, overlap bounds and degree cutoff above have Lean proofs. Lean also proves [exhaustion at 18](TwoTables.lean), [uniqueness at 19](OneMore.lean) and [subcubic uniqueness at 20](UniqueTwenty.lean). The [random-tree argument](random.md), the radius-three claim in the [base note](threshold.md), and the translation of the integer map identities to real matrices remain outside Lean. The matching depends on the original marked set. Priority has not been established.

## Independent checks

~~~sh
python check.py
python threshold.py
python two_marks.py
python explore.py
python hierarchy.py
python families.py
python collective.py
python ten.py
python sums.py
python all_orders.py
python rounds.py
python centers.py
python rows.py
python quarters.py
python returns.py
python eighteen.py
python distance.py
~~~

The first command checks the supplied candidates. The second verifies the seed and determinant calculations through $q=16$. The third exhausts the 7,021 pairs of marks at $q=3$ using 238 integer matrix powers. Cayley–Hamilton on the direct sum of two 119-by-119 matrices makes this finite test sufficient. The fourth recreates the offline interactive example. The fifth checks the original hierarchy. The sixth tests the simultaneous decoding formula, smaller pairs and compact hierarchy. To print the 191-vertex trees use `python threshold.py --edges 4`.

To regenerate the census, run these commands in a new PowerShell 7 process here. Each row of candidates.txt contains the order, filter key and two balanced-parenthesis codes as unsigned integers.

~~~powershell
Add-Type -Path ./Census.cs
[Census]::new().Run((Join-Path (Get-Location) 'candidates.txt'))
python check.py
~~~
