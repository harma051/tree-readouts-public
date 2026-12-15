# A random labeled tree usually has many such alternatives

[Deletion theorem](threshold.md) · [Literature](literature.md)

Let $T_n$ be a uniformly random labeled tree on $[n]$. Fix $0<\varepsilon<1$, use natural logarithms and set

$$
q=\left\lfloor\sqrt{\frac{\varepsilon\log n}{27(1+\log 2)}}\right\rfloor .
$$

**Corollary.** With probability tending to one as $n\to\infty$, at least $n^{1-\varepsilon}$ pairwise nonisomorphic trees, each nonisomorphic to $T_n$, have all the same vertex-deletion polynomial multisets as $T_n$ for **every** $0\le s<q$. The simultaneous marked-set conjugacies from the theorem also hold. The random tree need not have bounded degree.

For fixed $q\ge2$ the same proof yields a positive constant times $n$ alternatives with high probability. The constants for this literal construction are very small. This is an asymptotic conclusion, not a practical prediction for small trees.

## Proof

Use $X_q,Y_q$ from the theorem as rooted pendant components, attached by one edge from their root to an outside vertex. Write $m=n(q)$ and let $a$ count root-preserving automorphisms of $X_q$. A rooted tree with at most two children per vertex has $a\le2^m$, by induction, allowing at most a swap of the two child subtrees at each vertex. Here $m=O(\log n)$, so for large $n$ we have $q\ge2$ and $2m<n$.

Let $Z$ count edges whose smaller component on cutting that edge is $X_q$, rooted at its attachment vertex. Two such components are disjoint. For example, orient the host away from a centroid. Each such component is a descendant subtree and two distinct equal-size descendant subtrees cannot be nested.

Use $(n)_j=n(n-1)\cdots(n-j+1)$. By Cayley's formula the exact first two factorial moments are

$$
\mathbb E Z=\frac{(n)_m}{a}\frac{(n-m)^{n-m-1}}{n^{n-2}},\qquad
\mathbb E[Z(Z-1)]=\frac{(n)_{2m}}{a^2}\frac{(n-2m)^{n-2m}}{n^{n-2}}.
$$

For the first identity, label a copy modulo its rooted automorphisms, choose an arbitrary tree on the remaining vertices and choose one outside attachment point. For the second identity choose two ordered disjoint copies. Their two outside attachment points lie in the remaining tree and may coincide. No edge can run between two such pendant copies, since there are vertices outside both and each copy has just one edge leaving it.

For $j=O(\log n)$, expanding $\log(1-x)$ gives $(n)_j/n^j=1+O(j^2/n)$ and $(1-j/n)^{n-j-c}=e^{-j}(1+O((j^2+j)/n))$ for $c=0,1$. Hence with $\mu=\mathbb E Z$,

$$
\mu=(1+o(1))ne^{-m}/a,\qquad
\operatorname{Var}(Z)/\mu^2=O(1/\mu+m^2/n).
$$

Since $m\le13.5q^2$, the definition of $q$ gives $\mu\ge(1+o(1))n^{1-\varepsilon/2}$. By Chebyshev's inequality, $Z\ge\mu/2\ge n^{1-\varepsilon}$ with high probability.

For each $i=1,\ldots,Z$ replace the first $i$ copies in any chosen ordering by $Y_q$. The outside tree is fixed. For any total of fewer than $q$ marks, partition them by the copies and the exterior, apply the marked-set bijections independently inside changed copies and use identity elsewhere. The direct sum of the maps intertwines the full trees since each map preserves the attachment coordinate. The set bijections also preserve the radius-three balls at singleton marks, by the same boundary argument as in the theorem.

Finally count *all* oriented pendant components of size $m$ with rooted type $X_q$. Each replacement decreases this count by exactly one. Interior edges of the inserted copy cut off fewer than $m$ vertices on the side away from the host. Other size-$m$ components are unchanged since they are disjoint. This count is an isomorphism invariant, so all $Z+1$ trees are distinct up to isomorphism.

This argument guarantees agreement below $q$ in a random host. It makes no assertion about the first size distinguishing those particular hosts. The exact first-difference claim applies to the standalone constructed pair.

## Context

We gratefully acknowledge the classical pendant-limb method. See [Schwenk's method as used in Fuhlbrück et al., §2.3](https://arxiv.org/pdf/2409.03690#page=10) and [Wang and Yeats on limbs and cospectral vertices](https://arxiv.org/abs/1811.12344). Here an explicit two-moment calculation handles a growing limb, and the strengthened invariant concerns simultaneous agreement of whole deletion levels. This is a proposed consequence of the construction, with priority unestablished.
