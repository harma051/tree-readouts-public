# Exact first differences for vertex-deletion spectra of trees

Research note · 12 December 2026 · [Evidence and priority](literature.md) · [Smallest examples](minimum.md)

The [smaller ordinary-deck construction](smaller.md) improves the order bound for pairs. This note retains the marked-set guarantees of the original 11-vertex seed.

## Theorem

For every integer $q\ge2$ there are two nonisomorphic unweighted trees $X_q,Y_q$ of maximum degree three, both of order

$$
n(q)=12m(3q-2m)-1,\qquad m=2^{\lfloor\log_2 q\rfloor}.
$$

Write $\chi_G(z)=\det(zI-A_G)$ and let $\mathcal D_s(G)$ be the **multiset** of $\chi_{G-S}(z)$ over all $s$-element vertex sets $S$. In particular $\mathcal D_0$ records the full characteristic polynomial. Then

$$
\mathcal D_s(X_q)=\mathcal D_s(Y_q)\quad(0\le s<q),\qquad
\mathcal D_q(X_q)\ne\mathcal D_q(Y_q).
$$

In fact for $s<q$ one can bijectively match sets with an internal correspondence of their marked vertices. Each matched pair admits an orthogonal map $Q$ taking one adjacency matrix to the other by conjugation, preserving the all-ones vector, sending the distinguished root to the distinguished root and sending each marked coordinate vector to the corresponding one. The same map works simultaneously for all subdeletions of that marked set, and for complements.

[Lean proof of the simultaneous correspondence](experiments.md) · [From pairs to binary words](hierarchy.md)

**Quantifiers matter.** Different marked sets can use different maps and different correspondences. A single vertex bijection matching every two-vertex deletion would force an isomorphism. From spectra one knows edge counts, and for distinct $u,v$ one recovers their adjacency as $|E(G-\{u,v\})|-|E(G-u)|-|E(G-v)|+|E(G)|$.

| First differing deletion count | Vertices per tree | Matched deletion sizes |
|---:|---:|---|
| 2 | 47 | 0, 1 |
| 3 | 119 | 0, 1, 2 |
| 4 | 191 | 0, 1, 2, 3 |
| 5 | 335 | 0 through 4 |
| 8 | 767 | 0 through 7 |
| 16 | 3,071 | 0 through 15 |

The size satisfies $12q^2\le n(q)+1\le 13.5q^2$. Thus even knowing all these multisets through order $\Omega(\sqrt n)$ can leave a subcubic tree ambiguous along this sequence. No optimality of the constant or exponent is assumed.

## Construction

We owe the choice of seed to the [Harary–Palmer tree in Fuhlbrück et al., Fig. 1](https://arxiv.org/pdf/2409.03690#page=7). Take the path $3,2,1,0,4,6,7,8$, append leaf 5 to 4 and leaves 9 and 10 to 8. Use root 0 for $X_1$ and root 7 for $Y_1$. These two unrooted trees are identical. The integer matrix $M$ in [threshold.py](threshold.py) satisfies

$$
M^\top M=49I,\quad MA=AM,\quad M\mathbf1=7\mathbf1,\quad Me_0=7e_7.
$$

These finite identities are checked directly in the script. Thus $M/7$ supplies the base map with no marks.

Let $J(U,V)$ add one new root adjacent to the roots of disjoint fresh copies of $U,V$. Put $a=\lfloor q/2\rfloor$ and $b=q-a$. Form

$$
\begin{aligned}
X_q&=J(J(X_a,X_b),J(Y_a,Y_b)),\\
Y_q&=J(J(X_a,Y_b),J(Y_a,X_b)).
\end{aligned}
$$

Think of the four positions as two rows, each hanging from one arm of the top root. The left column has index $a$ and the right column index $b$. Only the right column switches. Every child root has degree two before attachment. The result is a tree of maximum degree three. Writing $N(q)=n(q)+1$ gives $N(1)=12$ and $N(q)=2N(a)+2N(b)$. On each dyadic interval $[m,2m]$ the stated formula is linear and agrees at endpoints, so substitution proves it by induction. The bounds follow from $m(3q-2m)-q^2=(q-m)(2m-q)$ and $9q^2/8-m(3q-2m)=(3q-4m)^2/8$.

The equal-size four-position construction has a close predecessor in [Lin, Appendix B.2](https://arxiv.org/pdf/2612.02091#page=30) for metric samples of leaves. Here the two columns can have different thresholds. We use marked vertices anywhere, and prove a matching upper limit by a determinant calculation.

## Why all smaller deletions agree

Use induction on $q$. Split a marked set into the four child positions and the three top vertices. Count marks in the two right positions together. If their total is at least $b$, the two left positions together contain fewer than $a$ marks since $s<a+b$.

* If the right column has fewer than $b$ marks, keep both rows fixed. Match the left copies identically. Match each right copy using induction.
* Otherwise exchange both rows, including their arm vertices. The right copies now match identically. The left copies can be matched by induction.

The top root stays fixed. These rules preserve the property used to select the case, since exchanging rows leaves the total number of marks in each column unchanged. In each recursive call take the inverse bijection when matching in reverse. This constructs a bijection of marked sets, respecting multiplicities. It carries an internal bijection of the marks as well.

Take the direct sum of the corresponding orthogonal maps, together with the prescribed top permutation. Each component map carries its root vector to the matching root vector. The rank-one edge blocks joining the components therefore transform correctly. This proves the asserted conjugacy. Restricting to the orthogonal complement of any selection of marked coordinate vectors proves cospectrality after those deletions. It still preserves the remaining all-ones vector, so the complement adjacency $J_{\rm all}-I-A$ is conjugated as well.

### Additional information that survives

1. For each matched set the same argument permits arbitrary common diagonal weights on the marked coordinates and even an arbitrary symmetric update supported on their submatrix. The pairwise walk counts between corresponding marks, and the numbers of walks starting at each mark, agree at all lengths. So do the pairwise distances, which are first nonzero walk lengths.
2. For a singleton the correspondence also preserves the rooted radius-three ball. At the seed the root balls agree through radius two. By induction every recursive root has this same *pairwise* agreement with its mate. At any recursion step an unmatched unmarked child is seen from outside across at least one edge, so its two-level agreement suffices at radius three. In the child containing the mark, apply induction if the child changes type, and identity otherwise. The distance from that mark to the child root is preserved by the root-and-mark conjugacy. The part beyond the parent edge therefore also matches. In particular every pair here answers the neighbor-degree question.
3. For $q=2^j$ there is an additional sequential guarantee. In each of $j$ rounds offer a bijection of vertices before the next distinct vertex is selected, extending the matches already fixed. After each selection an orthogonal map as above exists for the selected vertices. For the first offer, match top vertices in place and match whole copies by type, ignoring their grouping. Once a vertex is selected inside a copy, choose a top symmetry sending that one copy to the offered identical copy. Such a symmetry exists because the complete two-level skeleton is transitive on its four slots. If a top vertex is selected use the identity symmetry. Commit to this skeleton. Each remaining unequal child pair has the inductive $j-1$ round guarantee, and identical copies use identity. Combine their current offers, advancing only the child actually played in. This is a distinct assertion from a single fixed bijection for all pairs.

## A statistic that detects the first difference

All subsequent arithmetic is modulo five. The statistic is

$$
F_s(G)=\sum_{|S|=s}\det(2I-A_{G-S})^2\bmod 5.
$$

It is determined by the multiset of deletion polynomials. Squaring is important because the unsquared sum is fixed by the full characteristic polynomial via $\sum_{|S|=s}\chi_{G-S}(z)=\chi_G^{(s)}(z)/s!$ over the integers. This identity follows by collecting the coefficient of $t^s$ in $\det((z+t)I-A)$.

For a rooted tree $T$ with root $r$, write $D_S=\chi_{T-S}(2)$ and set $E_S=\chi_{T-S-r}(2)$ if $r\notin S$, with $E_S=0$ if $r\in S$. Use determinant one for an empty matrix. Store the triple of polynomials in $u$

$$
P_T=\sum_{S\subseteq V(T)} u^{|S|}(D_S^2,D_SE_S,E_S^2).
$$

For two child triples $x=(a,b,c),y=(d,e,f)$ define the symmetric bilinear map

$$
B_u(x,y)=((4+u)ad-4(bd+ae)+cd+af+2be,\;2ad-bd-ae,\;ad).
$$

Then $P_{J(U,V)}=B_u(P_U,P_V)$. To verify it, fix deletions inside the two children and write their remaining data as $D_1,E_1,D_2,E_2$. When the new root survives, expansion along its incident edges gives $D=2D_1D_2-E_1D_2-D_1E_2$ and $E=D_1D_2$. A deleted child root disables the corresponding term. When the new root is deleted, $D=D_1D_2$ and $E=0$, adding $uad$ to the first coordinate. Square, multiply and sum. Missing children can be represented by $(1,0,0)$.

Set $B=B_0$ and $v=(4,3,1)$. At the seed both constant triples are $v$, and the linear triples are respectively $(1,3,2)$ and $(1,0,2)$. These small values can be recomputed by [directly deleting each seed vertex](threshold.py). Since $B(v,v)=v$, every tree in the recursion has constant triple $v$.

Let $\Delta_q=P_{X_q}-P_{Y_q}$. We claim
$\Delta_q=u^q h_q+O(u^{q+1})$, where the order notation denotes divisibility in the polynomial ring. At the seed $h_1=H=(0,3,0)$. By bilinearity the difference of the two pairing expressions vanishes if either column's two input triples agree. More explicitly, write $X=P_{Y_a}$, $Y=P_{Y_b}$, $d=\Delta_a$, $e=\Delta_b$. The exact difference is

$$
B_u(B_u(X,Y),B_u(d,e))-B_u(B_u(d,Y),B_u(X,e)).
$$

Every term contains both differences. Comparing degree $q=a+b$ gives

$$
h_q=C(h_a,h_b),\quad C(d,e)=B(B(v,v),B(d,e))-B(B(d,v),B(v,e)).
$$

The algebra now fits in five entries. Put $K=(2,0,2)$, $L=(1,3,4)$. Direct substitution gives

| Inputs | $C$ |
|---|---|
| $H,H$ | $K$ |
| $H,K$ | $L$ |
| $K,K$ | $K$ |
| $K,L$ | $2L$ |
| $L,L$ | $4K$ |

The last entry is $(3,0,3)$ modulo five. The first two give $q=2,3$. For $q\ge4$ both children have index at least two. Equal parities give a nonzero multiple of $K$, unequal parities a nonzero multiple of $L$. Bilinearity and the absence of zero divisors in the field finish the induction. Both directions have nonzero first coordinate. Therefore $F_q(X_q)\ne F_q(Y_q)$ for **every** $q\ge2$, proving the claimed strict difference and nonisomorphism.

[Determinant.lean](Determinant.lean) proves the deletion threshold as equality and inequality of exact multiplicities. [Middle.lean](Middle.lean) gives the extension to every larger order. The [proof guide](README.md) describes the model. The Python checks independently verify the seed, the table and concrete instances through $q=16$.
