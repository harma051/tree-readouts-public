# Exponentially many trees separated at one deletion level

Fix $q\ge1$. Can we make many trees that look the same through $q-1$ deletions, yet all become distinguishable at $q$ deletions? Yes. Even **one integer** computed from the $q$-deck separates every pair in the family.

[Stronger theorem for every sufficiently large order](all-orders.md) · [Priority review](priority.md) · [Two-message extension](collective.md)

## The theorem

Let $\mathcal D_s(T)$ be the multiset of adjacency characteristic polynomials of the forests left after deleting every $s$-element vertex subset of $T$. Put $m=2^{\lfloor\log_2 q\rfloor}$. For every length $d$ the construction gives one unweighted tree $T_w$ of maximum degree three per binary word $w$, all of order

$$
N=7+dW_q,\qquad W_q=\frac{65m(3q-2m)-5}{3}\le\frac{195}{8}q^2.
$$

All the decks $\mathcal D_s$ agree for $s<q$. At $s=q$, **all $2^d$ decks are distinct**. This implies pairwise nonisomorphism since an isomorphism preserves every deck. For fixed $q$ the family size is exponential in $N$ along these orders. The result applies to arbitrarily large $q$.

For example, 32 trees on 432 vertices agree on the full polynomial and the one-vertex deck. The two-vertex deck distinguishes all 32. At threshold three we get 32 trees on 1,082 vertices.

[Simultaneous.lean](Simultaneous.lean) proves **Deletion.Signal.exponential** for arbitrary equal-length Boolean lists, including the width bound. **buildGood** and the original [order formula](Trees.lean) give the exact width above.

## How to read the word

Use the integer statistic

$$
F_q(T)=\sum_{|S|=q}\det(2I-A_{T-S})^2.
$$

Interpret $w$ as a base-16 integer $H(w)$ using only digits 0 and 1, with the first bit most significant. For each fixed $q,d$ with $d\ge1$ there are integers $B$ and $C\ne0$ independent of the word such that

$$
F_q(T_w)=B+C\,H(w).
$$

For length two, subtracting the score of 00 and dividing by the score difference between 01 and 00 gives the following table.

| Word | Normalized score |
|---|---:|
| 00 | 0 |
| 01 | 1 |
| 10 | 16 |
| 11 | 17 |

The base-16 digits recover the entire word when its length is known. We use arithmetic modulo five only to prove that the common multiplier cannot vanish. Reducing the final statistic modulo five would lose the information.

## Construction

Write $J(A,B)$ for a new root above two branches. Let $P$ be the three-vertex tree with two leaf children, $U(A)=J(A,\varnothing)$ and $R(A)=U(J(A,P))$.

1. Start with the two 11-vertex rootings of the [base construction](threshold.md). Apply $U^2 R U$ to each, reading compositions from right to left. These are the two components for threshold one.
2. For $q\ge2$ use the same four-position switch as the base proof on the components for $\lfloor q/2\rfloor,\lceil q/2\rceil$. Apply $R$ to each switched result. Denote the two resulting components by $X,Y$.
3. Start the line with a leaf. Read the word backwards. At each bit join the current line with $X$ for 1 or $Y$ for 0. Finally add a root whose other branch has two children, each a two-vertex path.

The components have 19 vertices at threshold one. The recurrence for their order is $n_q=2n_a+2n_b+8$. Each bit adds $W_q=n_q+1$ vertices. The initial leaf and final attachment contribute seven.

## Why the score works

Use the [rooted second-moment triple](threshold.md) for determinant and root minor at 2. Write $B(x,y)$ here for its join at deletion level zero. When a signed difference first appears at level $q$, attaching an unchanged branch propagates that difference by $B$ against the branch's level-zero triple. This is [coeffJoin](Layer.lean).

**The component.** The two options agree on rooted data below $q$. Their common level-zero triple is $i(4,-2,1)$ for some nonzero integer $i$. Let $\delta$ be their signed moment difference at $q$, taking $X$ minus $Y$. Then

$$
L(\delta)=\delta_1+4\delta_2+4\delta_3 \ne 0.
$$

[Signals.lean](Signals.lean) proves this inductively. The seed has $i=256$. Combining components with scalars $i,j$ gives $36864(ij)^2$, always 1 or 4 modulo five. The allowed residues for $\delta$ are $(2,4,1)$ and $(0,0,c)$ with $c\ne0$ modulo five. The switch followed by $R$ preserves this list. Each listed residue has nonzero $L$.

**The line.** Define $P(z)=z_1-4z_2+4z_3$. A line of length $r$ has level-zero triple $(16i)^r(4,2,1)$. Direct substitution gives

$$
P(B(z,i(4,-2,1)))=iP(z),\qquad
P(B(z,(4,2,1)))=L(z).
$$

Comparing two words, insert an intermediate tree so the tail changes first and the head bit second. Thus the two contributions add exactly. For length $d$ the projected difference before the final attachment is $i^{d-1} L(\delta)(H(w)-H(w'))$. The final attachment converts $P$ into the ordinary first coordinate multiplied by nine. Hence $C=9i^{d-1}L(\delta)$. [Spine.lean](Spine.lean) proves the identity without division and proves injectivity of the digits.

The formal comparison uses moments summed through $q$. The lower decks agree, so their contributions cancel and the difference is precisely the one at $q$.

## Scope and related work

We gratefully acknowledge the classical constructions of large cospectral families. See [Graham and Lovász, p. 24 of the PDF](https://mathweb.ucsd.edu/~ronspubs/78_12_matrix_polynomials.pdf#page=24) for historical context and [Lv et al. on spectral reconstruction](https://www.sciencedirect.com/science/article/pii/S0024379525003933) for one-deletion data. The particular question here combines all lower deletion sizes, a prescribed common first difference and a single decoding statistic. Priority for that combination is unestablished.

Run **python families.py** to test the affine identity on all 32 length-five words at every $q$ from 1 to 8. The check evaluates the full moment recurrence on the actual trees. The general proof is independent of this script.
