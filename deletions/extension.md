# Realizing every larger order

The [base pair](threshold.md) has order $n(q)=12m(3q-2m)-1$, where $m$ is the largest power of two at most $q$. We extend the exact first difference to every $N\ge n(q)$. This improves the scope of the result along the order axis. It does not improve the quadratic size bound.

Let $r=N-n(q)$. At $r=0$ use the base pair. We explain why the other sizes require two constructions.

## At least two extra vertices

Use the notation $B$, $K=(2,0,2)$ and $L=(1,3,4)$ from the base proof. The first surviving difference is a nonzero multiple of $K$ or $L$ modulo five. Adding a unary root sends the difference to $U(x)=B(x,(1,0,0))$. Adding a root whose other child is a single leaf sends it to $T(x)=B(x,(4,2,1))$. Both transformations preserve agreement below $q$ by the product rule in [Layer.lean](Layer.lean). A leaf has determinant 2 and root minor 1 at the evaluation point, explaining the second triple.

Choose the extension by $r$ modulo five.

* If $5\mid r$, add $r$ unary roots.
* Otherwise use $T$ once and add $r-2$ unary roots.

The first coordinates of the transformed $K$ and $L$ are as follows.

| $r\bmod 5$ | Effective transformation | $K$ | $L$ |
|---:|---|---:|---:|
| 0 | identity | 2 | 1 |
| 1 | $U^4 T$ | 3 | 4 |
| 2 | $T$ | 1 | 4 |
| 3 | $UT$ | 4 | 4 |
| 4 | $U^2 T$ | 2 | 4 |

Every entry is nonzero. [Padding.lean](Padding.lean) verifies the period-five reduction on the required states and all their nonzero multiples. A plain path would lose this witness for some remainders.

## Exactly one extra vertex

Split the central root of each base tree into an edge. Each endpoint is adjacent to one original arm. For the two arm trees $A,C$ this operation can be written as $J(A,J(C,\varnothing))$. Reflection swaps the endpoints. It preserves the ordinary deletion polynomial but can change the distinguished root minor. This distinction is the reason the one-vertex case needs a separate proof.

[Middle.lean](Middle.lean) proves reflection for all test functions depending only on the deletion size and the full polynomial. It redoes the switching cancellation at that level. If $x,y$ are the two child differences and $v=(4,3,1)$, the controlling first coordinate becomes that of

$$
B(B(x,y),U(B(v,v)))-B(B(x,v),U(B(v,y))).
$$

For $x,y$ among $H,K,L$ of the base construction the matrix of first coordinates is

$$
\begin{pmatrix}1&3&2\\3&4&1\\2&1&4\end{pmatrix}\pmod5.
$$

This remains nonzero after scaling either input by a nonzero field element. The result follows for all $q$, including the small cases when one or both children use the seed.

The extended theorem concerns ordinary deletion-polynomial multisets. The new edge case need not preserve the same rooted information as the base construction.
