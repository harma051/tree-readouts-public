# Exactly how far does one closed-walk count go?

Two nonisomorphic trees can have identical color histograms after two rounds of shortest-path distance refinement. At **74 and 75 vertices** there is a complete tie-breaker. Compare their total numbers of length-28 closed walks. At **76** even the totals at all lengths through 29 can agree.

| Vertices per tree | First different length | Absolute difference at that length | Scope |
|---:|---:|---:|---|
| 74 | 28 | 1,792 | Every two-round collision |
| 75 | 28 | 1,792 | Every two-round collision |
| 76 | 30 | 1,920 | One example |
| 90 | 36, 40 or 44 | 2,304, 2,560 or 2,816 | Three examples |
| 102 | None | Zero at every length | [One example](spectrum.md) |

**What happens if we keep counting?** For all trees through 77 vertices, the [first unequal length must be 28 or 30](first-difference.md). The 76-vertex example makes the prefix through 30 sharp. The examples at 90 and 102 are beyond that theorem's range.

[Try all seven pairs offline](spectrum.html). At 90 vertices, change where the extra vertices go and select **First difference**.

A distance round records the multiset of distances to vertices of each current color. Start uniformly. Write $M_k=\operatorname{tr}(A^k)$ for the count of all closed walks of length $k$, summed over starting vertices. For $r\ge1$ write

$$
p_r=(14\cdot4^r-2)/3,\qquad L_r=8\cdot2^r-4,\qquad c_r=2^{2^r-1}.
$$

**Exact range.** On trees of order at most $N$, agreement through $r$ rounds plus equality of $M_{L_r}$ implies isomorphism **if and only if $N\le p_r+1$**. At the first two ambiguous orders, every nonisomorphic tie has equal totals at every shorter length and an absolute gap of $L_rc_r^2$ at $L_r$. At $p_r+2$ a pair tied even from eccentricities has its first difference at $L_r+2$, of size $(L_r+2)c_r^2$.

[Through the first two orders](NextMoment.lean) · [The sharp counterexample](MomentRange.lean) · [Earlier minimum-order theorem](forced.md)

## Why the extra vertex is free

At $p_r$ use the [classification and walk calculation](forced.md). At $p_r+1$ there is [one pair](unique.md#one-more-vertex). It is obtained by subdividing the central edge of the recursive pair. The [two branches](VertexTrace.lean) on either side still have opposite changes in their local closed-walk counts at $j=L_r/2$. The new center itself has no change through length $2j$.

Here is why the changes from returning through that new center cancel. Let $A,B$ be the two branch responses in one tree and $C,C$ the two in the other. A response records returns at the branch root with the new center removed. Let $X$ be the series for returns at the new center in the first tree and $Y$ the counterpart in the second. Then

$$
A-C=O(t^j),\qquad A+B-2C=O(t^{2j}),\qquad X-Y=O(t^{2j+2}).
$$

Throughout this argument $O(t^m)$ means zero coefficients below degree $m$. The correction to the sum of the two branch-root series is

$$
t^2\big((A^2+B^2)X-2C^2Y\big).
$$

Expand the squares around $C$. The linear part has a factor $A+B-2C$ and the quadratic part starts at $2j$. The correction therefore vanishes through $2j$. The contributions from deeper vertices follow by [counting walks through their parent](Excursion.lean). The first total difference is exactly the same as before. [NextMoment](NextMoment.lean) also recovers the two individual changes $+c_r,-c_r$ at length $j$ and the identity with the sum of squared local counts from [the earlier theorem](forced.md).

## Why two extra vertices can delay the difference

At the final step there are two independent pairs of forests. For the first pair, suppose the two response series first differ by $a t^i$. For the second pair suppose the leading difference is $b t^j$. Make one tree by putting both first choices on the left of the central edge and both second choices on the right. Make the other tree by switching only the second pair of forests.

[The mixed exchange theorem](RectTrace.lean) gives the leading difference in the total closed walks. For nonzero $a,b$ it is

$$
L=i+j+4,\qquad \Delta M_L=L ab.
$$

The [two-center determinant](spectrum.md#why-every-walk-total-agrees) explains the sum of the lengths. Its difference contains the product of the response differences and a factor $t^4$. The factor $L$ comes from counting all starting positions. Lean derives it by [solving for the two central vertices](RectColumns.lean) and adding the contributions inside the attached forests.

Giving both forests of just the first pair an extra parent raises $i$ by two without changing $a$. It costs one vertex on each side of each tree and preserves the distance tie. This produces the example at $p_r+2$. It bounds the range of the specific test at length $L_r$. Whether another single length suffices on larger trees is a separate question.

## Many different first lengths at the same order

Fix $r\ge2$ and a maximum degree $\Delta$ of 3, 4 or 5. Use the [minimum order for distance refinement](degrees.md) $Q_r$ for that degree limit. The following baseline lengths are attained by the constructed pairs at $Q_r$.

| Maximum degree | Baseline $B_r$ | Round 2 | Round 3 |
|---:|---|---:|---:|
| 3 | $12\cdot2^r-8$ | 40 | 88 |
| 4 | $10\cdot2^r-6$ | 34 | 74 |
| 5 | $8\cdot2^r-4$ | 28 | 60 |

For every $k\ge0$, at order **$Q_r+8k$** there are examples with **$k+1$ distinct first lengths**,

$$
B_r+4k+4i,\qquad 0\le i\le k.
$$

Every pair ties through round $r$ with either initialization. Each has gap $Lc_r^2$ at its first length $L$. This gives a set of attainable lengths. Other lengths may occur.

The tradeoff comes from **where** we put the extra parents. A pair of parents added in the last step costs two vertices and delays the total by two. Put the same pair of parents one step earlier. The next step uses four copies, so it costs eight vertices. But it uses the previous response difference twice, so the delay is only four. Spend $8(k-i)$ vertices the earlier way and $8i$ the later way.

[One step in Lean](DelayStage.lean) · [General theorem](ManyLengths.lean) · [Independent check](spectrum.py)

## Background

We thank the following authors for showing how to use early spectral moments to compare trees. [Wang and Yuan](https://combinatorialpress.com/article/jcmcc/Volume%20096/vol-096-paper%204.pdf#page=1) and [Andriantiana and Wagner](https://arxiv.org/abs/1304.4696) study spectral moments of trees with prescribed degrees. The first differing moment is the basis of the classical S-order. The results here constrain the two trees to have a prescribed number of equal distance rounds. I did not locate the same order cutoff or the family of attainable first lengths in those sources or in searches on spectral moments, S-order, tree switching and shortest-path WL. The determinant identity itself is elementary.

Use `python spectrum.py` for the table examples and `python verify.py /path/to/lean` for the formal proofs.
