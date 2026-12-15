# Smaller thresholds and the cost of switches

The ordinary deletion-deck construction now starts from nine vertices. This improves the guarantee for every threshold and gives a proof that no rebracketing of these switches does better. A separate bound explains why trying to assign hierarchy levels to internal switches still costs cubic size.

## A smaller pair at every order

For $q\ge2$ let $m$ be the largest power of two at most $q$. For **every**

$$
N\ge 10m(3q-2m)-1
$$

there are two unweighted trees of maximum degree three on $N$ vertices whose ordinary polynomial decks agree at all deletion sizes below $q$ and differ at $q$.

| First different level | Earlier guarantee | New guarantee |
|---:|---:|---:|
| 2 | 47 | 39 |
| 3 | 119 | 99 |
| 4 | 191 | 159 |
| 5 | 335 | 279 |
| 8 | 767 | 639 |

These are sufficient sizes. We do not know the unrestricted minima. The earlier 11-vertex seed remains useful because it supports the stronger [marked-set experiments](experiments.md). The new proof concerns ordinary decks and tracks an additional root minor for the induction.

## Why evaluation at three works

The seed is the tree with three arms of lengths 1, 2 and 5, rooted two edges along the length-five arm or one edge along the length-two arm. This is the classical nine-vertex example of cospectral vertices associated with Schwenk. See [the historical discussion in *Cospectral vertices, walk-regular planar graphs and the echolocation problem*](https://www.sciencedirect.com/science/article/pii/S0001870825005249). We are grateful for this example. Its vanishing determinant at 2 explains [why even the individual evaluations can fail](blind.md).

At 2 the seed determinant vanishes. At 3 its determinant $D$ and root minor $E$ are $(6600,2961)$. In the order used by [Nine.lean](Nine.lean), the difference of the one-deletion second moments $(D^2,DE,E^2)$ is $(0,30336,18756)$. These values are computed from the trees in Lean. As before, for deleted roots the corresponding minor is set to zero.

For a tree with full determinant and minor $(d,e)$ use the following representation of a signed moment difference $\Delta$ at its first possible level:

$$
k\Delta=(a d^2,\; a d e+b d,\; a e^2+2b e-c),\qquad k,b,c>0.
$$

The seed fits with $a=0$. Every switch produces **strictly negative** $a$. This proves that the first coordinate is nonzero. Hence the ordinary deck already differs, as witnessed by the sum of the squared determinants at 3.

To see the sign mechanism, write $(d,e)$ and $(f,g)$ for the two input pairs of full determinants and minors. Set $t=3df-ef-dg$, $r=df$ and $s=3t-2r$. We have $t>r>0$ and $s>t$. For the two sets of coefficients write

$$
p=(b_1 f)(b_2 d),\quad
u=(b_1 f)(c_2d^2)+(c_1f^2)(b_2d),\quad
v=(c_1f^2)(c_2d^2).
$$

All three are positive. In the new representation one can take

$$
a'=-6tsp-6(3t-r)u-9v.
$$

The other two coefficients are positive as well. [Cone.lean](Cone.lean) proves the transformation by exact polynomial identities. [Nine.lean](Nine.lean) checks the signs. [AtThree.lean](AtThree.lean) links this calculation to the signed decks. The cancellation below the sum of the two thresholds is the same bilinear switch as in the [original construction](threshold.md).

**Attaching a common branch preserves the exact threshold.** For any binary branch with full data $(f,g)$ we have $f>g\ge0$. Replacing each tree by a new parent with that common other branch produces a new first coefficient $a t^2-2bft-cf^2<0$. The representation stays valid. [Graft.lean](Graft.lean) proves this for arbitrary common branches. Taking the branch empty adds one vertex, so a unary path suffices for every larger order.

## What is optimal

A plan starts with one seed at level 1. A switch combines plans of levels $a,b$ into a plan of level $a+b$. It uses two physical copies of each child and three new vertices. For the weight $W=$ number of vertices plus one,

$$
W(\mathrm{seed})=10,\qquad W(P,Q)=2W(P)+2W(Q).
$$

[Plans.lean](Plans.lean) proves that **every** such plan of level at least two realizes its exact threshold, even with unequal splits. [Limits.lean](Limits.lean) proves the inequality

$$
W+20m^2\ge 30mq
$$

for every power of two $m$ and every plan of level $q$. For $m>1$ apply the inequality with $m/2$ to each child and double their sum. The $m=1$ case follows by induction using the positive child levels. The balanced plan attains equality for $m\le q\le 2m$. In particular $W\ge10q^2$ since $(q-m)(2m-q)\ge0$.

This optimizes the split tree for the specified seed and switch. It gives no lower bound on a pair built by an unrelated operation. Even the [21-vertex example](minimum.md) shows why the class of constructions needs to be kept explicit.

## Can internal switches provide the hierarchy for free?

Suppose a collection of plans must contain sites of each level $q,\ldots,q+2h-1$. A site here is a node of the **abstract** plan. Both child plans count once before physical duplication. A level can be supplied anywhere in a plan. This deliberately gives credit even for internal sites that might not be independently controllable.

Let $C$ count sites of level at least $h$ in a plan whose own level is at least $h$. Induction gives

$$
W\ge5h^2(C+1).
$$

If neither child reaches $h$, use $W\ge10h^2$. If at least one reaches $h$, doubling the child weights pays for the new site. The top half of the requested levels contains $h$ distinct values at least $h$, so the total weight of all plans is at least **$5h^3$**. This is **hierarchyLimit** in [Limits.lean](Limits.lean).

Thus assigning one required level to each of these switch sites cannot give a quadratic-size hierarchy. The proof leaves open constructions where the first difference arises collectively from cancellations between several sites, with no site itself at the target level. The [collective construction](collective.md) carries out this idea for two messages. The general size question remains open.

## A smaller hierarchy today

[Compact.lean](Compact.lean) uses the new components on a line with an empty terminal branch. For a $d$-bit word the order is

$$
N_{\rm new}=\sum_{i=0}^{d-1}W(\mathrm{balanced}(q+i))=\frac56(N_{\rm old}-11).
$$

The first differing bit at position $j$, starting from zero, still gives first separation at $q+j$. The proof grafts the critical component onto a common tail. Altering that tail at higher levels cannot change the leading difference. The common prefix preserves the sign by the graft theorem. The [original eight-tree example](hierarchy.md) drops from 371 to **300 vertices** per tree, with the same sequence of splits. The marked-set theorem is proved for the older version.

Run **python families.py** to check the concrete examples. For the 39- and 99-vertex pairs the script compares complete lower decks using a large integer evaluation. Each coefficient of a forest polynomial is a signed matching count bounded in magnitude by $2^N$. Evaluating at $2^{N+2}$ separates such polynomials by successively reducing their difference modulo that base. At the distinguishing level the script counts determinant values at 3 directly and checks the second moment independently.
