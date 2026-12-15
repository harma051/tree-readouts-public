# A smaller witness inside any better spectral example

Can two different trees defeat both distance refinement and the adjacency spectrum using fewer vertices than the [known construction](spectrum.md)? The exact answer remains open. There are two new constraints on any improvement.

* **Cut the central edge.** Near the minimum, the resulting forests have equal spectra exactly when the original trees do. In the equal case the return counts at the roots also match, with one fixed pairing for all lengths.
* **Look inside the branches.** Any improvement from four rounds onward forces one of the four cases in the table below. The largest remaining forest has 351 vertices per side, however large the original trees were.

[Structure](NearShapes.lean) · [Center test](Descent.lean) · [All-round reduction](ThreeRounds.lean) · [Four remaining cases](ReducedInputs.lean)

## The four cases

Let $p_r=(14\cdot4^r-2)/3$ for $r\ge1$. This is the [minimum order](exact-rounds.md) of each tree in a nonisomorphic pair with identical distance-refinement histograms after $r$ rounds. Requiring equal total closed-walk counts at every length raises the minimum to $\sigma_r$. The current bounds are

$$
2^r\le \sigma_r-p_r\le 7\cdot 2^r.
$$

Suppose $r\ge4$ and a pair beats the upper bound, with $N<p_r+7\cdot2^r$ vertices per tree. Then at least one row below must be possible. **Each row describes an internal change of rooted forests.** The two sides agree on a lower-level inventory, disagree at the next level, have no matching component inventories left, and have exactly equal sums of root return counts for all walk lengths.

| Internal level | Roots per side | Vertices per side | Required budget in eighths |
|---|---:|---:|---:|
| 1 | 2 to 4, with $5m\le J$ for $m$ roots | $20\le J\le31$ | $4(J-18)$ |
| 2 | 3 | $3s$ with $28\le s\le33$ | $2(3s-74)$ |
| 2 | 4 | 100 | 52 |
| 3 | 3 | $3s$ with $112\le s\le117$ | $3s-298$ |

In the last three rows all components have the same order on both sides, respectively $s$, 25 and $s$. The last column gives a lower bound on $8(N-p_r)/2^r$. For example, a three-root change at level three costs at least $38/8$ times $2^r$ extra vertices. A proposed example with a smaller excess must use another row.

[Tree.shortList](ReducedInputs.lean) proves the implication for both uniform and eccentricity starting colors. [Tree.exactOfExclusion](ReducedInputs.lean) proves that excluding these cases would make $p_r+7\cdot2^r$ exact at every $r\ge4$. The implication goes one way. Finding a local candidate would still leave the problem of realizing it in a complete tree pair.

**What is bounded?** For [Shift](Diagonals.lean) at index $n$, the internal level is $n+1$. Compare two lists of branch roots at a common depth in one ambient tree. Pool the vertex inventories of their descendant trees, including each root. The formal inventories use the ambient colors at index $n$ and must agree, while those at $n+1$ must disagree. A few compatibility conditions retain the outside information needed for the comparison. In [Reduced](ReducedInputs.lean) no component on the left has the same inventory at $n$ as one on the right. Sizes count the listed subtrees with multiplicity. The bound concerns those subtrees. The ambient tree may be larger, so the reduction alone does not give a finite decision algorithm.

## A test at 20 vertices

Even at **two rounds**, any pair with fewer than $p_r+3\cdot2^{r-1}$ vertices per side forces the first row at **exactly 20**. See [twentyNecessary](ReducedInputs.lean). At two rounds this includes the two orders 78 and 79. Excluding this single obstruction would raise the lower bound on the excess by 50 percent for every $r\ge2$.

Run the exploratory search from the repository root.

~~~sh
python deletions/twenty_probe.py
~~~

It groups rooted components by depth profile, balances changes in their row multisets and checks return series by cross-multiplying integer matching polynomials. The run found six reduced row ties, one with component sizes 9 and 11 and five with sizes 10 and 10. All failed the return test. [TwentyReturns.lean](TwentyReturns.lean) independently checks the following coefficients for the six explicit forest expressions, in the orientations written there.

| Case | Walk length tested | Signed difference in summed returns |
|---|---:|---:|
| 1 | 10 | −4 |
| 2 | 12 | 8 |
| 3 | 12 | 16 |
| 4 | 12 | 8 |
| 5, 6 | 14 | 8 |

**Open proof obligation.** Prove that every admissible reduced input at order 20 is covered by these expressions, allowing permutations and reversal. The Python search is evidence for the shortlist. Lean checks the implication to order 20 and the six evaluations separately. We retain the unconditional interval **78–102** at two rounds.

## Why cutting the center works

For $r\ge2$, suppose two nonisomorphic trees tie after $r$ distance rounds and have at most

$$
p_r+\lfloor p_{r-1}/2\rfloor
$$

vertices per tree. The first caps are 83, 335 and 1,343. Cut the edge between the centers if there are two, keeping those endpoints as roots. For one center just root the original tree there. Compare three sequences.

1. The original total closed-walk counts.
2. The total closed-walk counts in the cut forest.
3. The sum over roots of the number of walks returning to that root in its component.

Either all three sequences match across the pair or each differs somewhere. In the matching case the individual root series agree as a multiset. For four rounds the cap covers the entire interval of possible minima, including the 1,306-vertex construction.

[Tree.centralTest](Descent.lean) uses [the recursive forest evaluation](ShapeStates.lean) and [the original trace identity](WholeTrace.lean). The same proof works for the stronger eccentricity start by forgetting the extra information. For a separate numerical check, run `python deletions/center_test.py`. It compares matching polynomials on both sides of the cut and checks the root ratios by exact multiplication.

## How the reduction works

**Count the branches.** Put $d=p_{r-1}$. After cancellation, a group of $m$ competing components of size $s$ has to satisfy

$$
md+(s-1)\le m(s-1).
$$

Compare one component with all $m$ on the other side. Each comparison loses at least $d$ descendants, but together the other components must cover every descendant. In the center-test range this leaves two roots. The [wider counting argument](Crowding.lean) also handles totals up to $5d+11$. It leaves two, three or four roots. At three roots $2s\ge3d+2$, and at four $3s\ge4d+3$. Three or four such components cannot be distributed under two equal parents within the available budget. [Nesting.lean](Nesting.lean) verifies this packing step.

**Locate the change.** With two roots the difference either lies under common outer branches or takes the form of two independent exchanges. The [one-layer description](Crossing.lean) records the actual two inputs, the grouping and the excess spent. Following a change under a common parent keeps the same level. At an exchange both inputs are duplicated, so each one's excess is at most half the available excess.

**Test the return series.** Let the two differences of summed root returns begin with $a t^i$ and $b t^j$. When both are nonzero the exchange produces a nonzero trace difference at length $i+j+4$ and a nonzero return difference. Outer layers can shift a return difference later but cannot erase the trace difference. When one input agrees exactly, the exchanges preserve the total trace and match the two new root series individually. [ReturnParity](ReturnParity.lean) and [Descent](Descent.lean) handle both alternatives without fixing the leading coefficients in advance.

**Repeat.** For every round from four onward the center-test range includes the entire construction budget. A better pair would thus force an internal level-three change with excess below 56. [Reduction and cancellation](ReducedInputs.lean) strip common terms. Two roots let us descend another level. At three or four roots insert $d=74$ or $18$ into the counting inequalities above. That gives precisely the candidate ranges in the table. The first-level case uses the earlier [small-component analysis](FiniteCases.lean).

## Context and credit

We are deeply grateful to [Godsil and Smith](https://arxiv.org/abs/1709.07975) for the perspective on vertex cospectrality, to [McKay](https://users.cecs.anu.edu.au/~bdm/papers/SpectralTrees.pdf) for the rich tradition of rooted replacements, and to [Zhang and colleagues](https://arxiv.org/pdf/2301.09505#page=7) for the distance-refinement rule. The equivalence of equal spectra and equal closed-walk totals is classical. We especially thank [van Dam and Haemers, Lemma 1](https://jupiter.math.nycu.edu.tw/~weng/references/distance-regular%20graphs/cospec_2003.pdf#page=3) for their clear account. The formal statements use integer walk counts. We found no prior statement of these size-dependent center and descent results in the sources reviewed. Independent priority checks are welcome.
