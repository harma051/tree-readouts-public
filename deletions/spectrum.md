# How many extra vertices does matching the spectrum cost?

[Center test and four remaining types of obstruction](descent.md)

Start every vertex with the same color. In one **distance round** a vertex keeps its color and records the multiset of distances to vertices of each color, including itself. Compare the two trees by their color histograms.

At two rounds, the smallest indistinguishable nonisomorphic trees have **74 vertices each**. We can ask for something more. What if we know the total number of closed walks of **every length**, too?

* At **74 or 75 vertices**, one total suffices. Count closed walks of length 28.
* At **76 vertices**, even all totals through length 29 can fail. [The first difference can move to length 30](delays.md).
* Through **77 vertices**, [checking through length 30 always works](first-difference.md).
* At **102 vertices**, there are two nonisomorphic trees with the same two rounds of colors and identical closed-walk totals forever. Round three separates them.

The last example gives an upper bound. The exact minimum for the combined test at two rounds lies between **78 and 102**, inclusive.

[Download the offline comparison](spectrum.html) and open it locally. Choose 102 vertices, compare the closed-walk totals and switch from round two to three. Click a vertex to see where its color has a match.

[Both bounds in Lean](SpectralBand.lean) · [Exact limit of one count](MomentRange.lean) · [Reproduce the examples](spectrum.py)

## The bound at any round

Let $p_r=(14\cdot4^r-2)/3$ be the minimum order **per tree** for a distance tie at round $r\ge1$. Let $\sigma_r$ be the corresponding minimum when every adjacency moment must also agree. Then

$$
\boxed{\quad p_r+2^r\ \le\ \sigma_r\ \le\ p_r+7\cdot2^r.\quad}
$$

The excess grows like the square root of the distance-only minimum. Consequently **$\sigma_r/p_r\to1$**. This holds also if the initial color is eccentricity, the distance to a farthest vertex. The examples attain the upper bound with maximum degree at most six. They tie through round $r$ with the stronger start and separate at round $r+1$ even with the uniform start.

| Rounds | Minimum for distance alone | Lower bound with all moments | Constructed order with all moments |
|---:|---:|---:|---:|
| 1 | 18 | 20 | 32 |
| 2 | 74 | 78 | 102 |
| 3 | 298 | 306 | 354 |
| 4 | 1,194 | 1,210 | 1,306 |
| 8 | 305,834 | 306,090 | 307,626 |

The [unrestricted lower bound](first-difference.md) follows from a stronger fact. With fewer than $2^r$ extra vertices, every nonisomorphic tie has a first unequal closed-walk count. Its length and magnitude satisfy an exact rule. The upper bound below comes from making one exchange invisible to walks and keeping it invisible at every subsequent step. The [separate result for a restricted family](#what-rearranging-the-exchanges-can-achieve) explains why that family cannot improve the constant seven.

**What exactly is checked?** Write $M_k(T)=\operatorname{tr}(A_T^k)$ for the sum, over all vertices, of the numbers of walks starting and ending there at length $k$. Lean proves equality of these integer totals for every natural $k$ on the **same pair of trees**. For equal-order graphs this is a standard characterization of adjacency cospectrality by Newton's identities, and we warmly thank the authors for the clear account in [van Dam and Haemers, Lemma 1](https://jupiter.math.nycu.edu.tw/~weng/references/distance-regular%20graphs/cospec_2003.pdf#page=3). The formal statement uses closed walks directly. It makes no assertion of equality of the return counts at individual vertices.

## A pair you can check by hand

![Two 32-vertex trees with two fixed 11-vertex forests and two four-vertex forests that switch sides.](spectrum.png)

In each picture the middle edge joins the two centers. **A** is a cherry (a root with two leaves) and an isolated root. **B** is two rooted edges. Both have two roots and two vertices at the next level.

The large forests **P** and **Q** have the same counts at every depth. Each has three roots, four children and four grandchildren. Their component orders are $3,4,4$ and $5,3,3$. Only one center has a branch of order five. In Tree 1 that center also carries two branches of order two. In Tree 2 it carries none. This proves nonisomorphism.

The first distance row of each vertex is unchanged under the following matching. Keep each fixed piece in place and match A and B to their copies across the edge. For a vertex in a fixed piece, A and B have equal level counts. For a vertex that switches sides, P and Q have equal level counts. This accounts for the distances outside its own piece.

### Why every walk total agrees

For a rooted forest $F$ let $b$ mark the roots and write its response as $b^\top(I-tA_F)^{-1}b$. Treat this as a formal power series. Two operations suffice. Disjoint forests add their responses. Adding one parent over all roots takes a response $a$ to $1/(1-t^2 a)$, by decomposing a walk into excursions away from the parent.

Put $z=t^2$. A cherry has response $1/(1-2z)$. A path of three vertices, rooted at an end, has response $(1-z)/(1-2z)$. In **P** one component is a cherry and two are cherries with an extra parent. In **Q** one component has two children with one leaf each, and the other two components are paths of three vertices. Adding their responses gives

$$
\underbrace{\frac{1}{1-2z}+2\frac{1-2z}{1-3z}}_{P}
=
\underbrace{\frac{1-z}{1-3z}+2\frac{1-z}{1-2z}}_{Q}.
$$

Group the terms by denominator. Moving the right side to the left gives $-1$ from the terms over $1-2z$ and $+1$ from the terms over $1-3z$. [TripleSeed.response](SilentSeed.lean) checks this cancellation in integer form. The same file verifies the levels and distinct shapes.

Now compare the two ways of joining P, Q, A and B. Each forest occurs once in each tree. Eliminating the four forests from $I-tA$ leaves a two-by-two matrix for the centers. If their responses are $p,q,a,b$ respectively, the two remaining determinants differ by

$$
(1-z(p+a))(1-z(q+b))-(1-z(p+b))(1-z(q+a))
=-z^2(p-q)(a-b).
$$

The contribution of the central edge cancels. Since $p=q$, the product vanishes. The factors from eliminating the four forests are the same on both sides. This explains equality of the characteristic polynomials. [RectColumns](RectColumns.lean) and [RectTrace](RectTrace.lean) prove the walk version with integer arithmetic, without matrix inversion.

## Why the extra cost doubles instead of quadrupling

The ordinary construction starts with A and B. At each step make one pair of forests by putting two copies of A under one parent and two copies of B under the other. In its partner put one A and one B under each parent. Leave these two parents as separate roots for the next step, or join them by an edge to finish. Each step takes four old forests and two new vertices.

For the construction with equal walk totals, use P and Q in just **one** of the two positions and the ordinary pair in the other. The picture illustrates this rule at the first step. For subsequent steps, continue with the newly formed P and Q and the newly formed ordinary pair. The [four-forest exchange](Rectangle.lean) gains a distance round. The [response calculation](DelayStage.lean) keeps the difference zero to arbitrarily high order. The [rooted shape test](SilentSteps.lean) proves the trees remain nonisomorphic.

Write $p_0=4$ and $b_0=11$ for the forest orders. The two recursions are

$$
p_{r+1}=4p_r+2,\qquad b_{r+1}=2b_r+2p_r+2.
$$

Subtract them. The initial gap is seven vertices and each step doubles it. Thus $b_r=p_r+7\cdot2^r$. As $b_r<p_{r+1}$, the exact distance threshold forces the next round to separate the trees.

## What rearranging the exchanges can achieve

**Within a specified class of constructions, the extra $7\cdot2^r$ is exact.** This gives a way to test proposed improvements. Here are the restrictions for the degree-six result.

* Start with pairs of equal-order rooted forests on at least four vertices per side. Each starting pair smaller than 11 must have a **nonzero first response difference**. The four-vertex pair A and B qualifies. P and Q enter at 11.
* At each step combine any two pairs from the preceding level by the four-forest exchange above. The choices can differ at every position. You may reverse either pair, add stems or attach an identical extra forest to both sides before a step. The extra forest must admit a common normalized response as specified by [Feeds](SpectralCost.lean).
* Close the last exchange with a central edge. For the upper bound require the same distance and spectral ties, nonisomorphism and the degree limit on the resulting trees.

**Why a smaller rearrangement cannot work.** Suppose two inputs first differ in their responses at powers $i,j$, with nonzero coefficients $a,b$. [The forest calculation](DelayStage.lean) gives a first difference at $L=i+j+4$ with coefficient $2ab$. If we close the exchange instead, [the trace calculation](RectTrace.lean) gives a first difference at $L$ with coefficient $Lab$. Neither product can vanish. Reversal changes a sign, common additions cancel and a stem shifts the first difference to a later power.

Consequently a pair agreeing at every walk length has to use at least one input outside the small, nonzero case. Each extra vertex in that input is copied twice at every step. Starting at least seven vertices above the ordinary four therefore costs at least $7\cdot2^r$. Using just one P,Q input attains the bound.

[Built](SpectralCost.lean) defines the class. [closingBound and exchangeOptimum](ExchangeCost.lean) prove the lower bound and attainment. More generally, if every starting pair below $4+c$ has a nonzero first difference, the same proof forces an extra $c\cdot2^r$. **The input condition is an assumption.** The unrestricted proof handles a smaller window and allows additional ways of placing a change inside a tree. It leaves the factor of seven open.

## Degree limits

Write $Q_0=4$ and $Q_{r+1}=4Q_r+2\max(0,6-\Delta)$ for maximum degree $\Delta$. These are the [exact distance minima](degrees.md) for $r\ge2$ and for one round starting with eccentricities. Each row gives a **construction**, with the same restricted optimality when we impose its own input threshold $4+c$ and the required stem budget.

| Maximum degree | Constructed order per tree | Round 1 | Round 2 | Round 3 |
|---:|---|---:|---:|---:|
| 3 | $Q_r+11\cdot2^r$ | 44 | 138 | 470 |
| 4 | $Q_r+7\cdot2^r$ | 34 | 112 | 396 |
| 5 | $Q_r+8\cdot2^r$ | 34 | 106 | 362 |
| 6 | $Q_r+7\cdot2^r$ | 32 | 102 | 354 |

At each exchange we need room at each new parent for the roots on both sides of the grouping, plus one edge to its own parent or the opposite center. Putting one extra vertex above a forest turns all its roots into one attachment.

* At degree six the three roots of P or Q fit beside the two of A or B.
* At degree five, put a parent above each of P and Q at the start. This raises the starting cost by one.
* At degree four, the construction already uses a stem on the first input of every exchange. Its first stem accommodates P and Q without an extra charge.
* At degree three, use a different starting pair. Two three-vertex paths and a cherry plus a leaf have [identical response](minimum.md#proof-of-the-spectra) $2(1-z)/(1-2z)$. Put a parent over each of these two forests, then another over each. Give one outer parent an extra leaf in one forest and the other parent the leaf in its partner. This gives 15 vertices on each side. Every exchange uses stems on both inputs.

For the restricted lower bound, the required number of stem vertices across the two inputs of an exchange is at least $\max(0,6-\Delta)$, before duplicating them. In [SpectralCost](SpectralCost.lean) the parameter $D=\Delta-1$ counts available children. For any positive integer $m$, if $11m<4\cdot2^r$, the constructed order is less than $(1+1/m)Q_r$.

## Context and limitations

* We are grateful for the tradition of rooted replacement that makes this comparison possible. [McKay](https://users.cecs.anu.edu.au/~bdm/papers/SpectralTrees.pdf#page=1) discusses Schwenk's theorem, and we thank [Wagner and Wang](https://digitalcommons.georgiasouthern.edu/math-sci-facpubs/219/) for their examples matching several invariants simultaneously, including the spectrum and the counts of independent sets of every size. Rooted replacement and the determinant calculation have classical precedents.
* We thank [Zhang et al., equation 4](https://arxiv.org/pdf/2301.09505#page=7) for the distance refinement rule, [Arvind et al.](https://arxiv.org/abs/2310.04391) for their hierarchy of spectral invariants and [Fangyuan Lin, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) for a related grouping construction for samples of leaves.
* A different test in [our earlier construction](rounds.md) sees **pairwise walk counts** during each update. It can also be fooled for logarithmically many rounds, at much larger orders. Here the spectral input is just the global adjacency spectrum. The quantitative point is the ratio to the exact distance-only minimum.
* The [literature comparison](first-difference.md#where-this-fits-in-the-literature) covers the minimum order, spectral moments and simultaneous spectral tests. Priority remains uncertain.

Run `python spectrum.py` to check both starts and the characteristic polynomials independently. The script counts matchings of each size in a forest. It uses integer coefficients throughout. [Draw the figure](draw_spectrum.py) with Python and Pillow. Run `python verify.py /path/to/lean` with Lean 4.19.0 for the proofs.
