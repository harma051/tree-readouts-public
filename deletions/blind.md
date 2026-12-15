# When the deletion score loses the whole signal

[How the decoder works](all-orders.md) · [The smaller pairs](smaller.md) · [Lean proof](Blind.lean) · [Independent matrix check](decoder_check.py)

For a tree $T$ and a set $S$ of deleted vertices, a **card** is the polynomial $\chi_{T-S}(z)=\det(zI-A_{T-S})$. The $k$-deck collects one card for each $k$-element set, with repetitions. A natural shortcut is to evaluate every card at 2 and sum the squares. This recovers a binary word on the [specially constructed family](AnySize.lean). Does it always detect the first unequal deck?

**No.** In the [nine-vertex seed construction](Nine.lean) there are two distinct ways the shortcut fails.

## At two deletions the score can tie at a nonzero value

Take one switch of the two rootings of the nine-vertex tree. Each output has 39 vertices. The full polynomials agree and the one-decks agree. Each two-deck contains 741 cards. After matching identical polynomials as often as possible, **196 cards on each side remain unmatched**.

| Evaluation | Sum of squared values on the first tree | On the second tree |
|---:|---:|---:|
| 2 | 7,241,868,509,184 | 7,241,868,509,184 |
| 3 | 9,993,242,827,427,294,295,451,785,190,297,104 | 9,993,242,954,595,186,209,804,232,227,737,104 |

[Theorem `blind39`](Blind.lean) proves the order, first unequal deck and equality of the scores at 2. The exact totals and the count 196 are **independent computations**. Run `python decoder_check.py` here with NetworkX and SymPy. The script builds the two adjacency matrices and computes each principal submatrix's characteristic polynomial directly. The proof uses the [forest determinant recurrence](Determinant.lean).

## From three deletions onward even the individual values vanish

Choose any $q\ge3$ and let $m$ be the largest power of two at most $q$. At **every** order $N\ge10m(3q-2m)-1$ there are two trees of maximum degree three whose first unequal polynomial decks occur at $q$, yet

$$
\chi_{T-S}(2)=0\qquad\text{whenever}\qquad 3|S|<q^2+2
$$

on **both** trees. This covers every set of size at most $q$. For example at $q=8$ the decks differ at eight deletions, but even retaining every individual value at 2 gives only zeros through **21** deletions. At size $q$ the [score at 3](smaller.md#why-evaluation-at-three-works) separates the trees.

### Why so many zeros?

We are indebted to Schwenk for the classical rooted example discussed in [this account of cospectral vertices](https://www.sciencedirect.com/science/article/pii/S0001870825005249). Its determinant vanishes at 2 for either rooting. Joining two untouched seeds under a parent kills **both** the determinant and its root-deleted minor at 2. Once both vanish, every larger tree built above that parent inherits the two zeros, even if vertices elsewhere are deleted.

Here is the count behind the bound. Give a switch plan weight $W$ equal to its order plus one, before adding a stem. A seed has weight 10. A switch with input weights $u,v$ has weight $2u+2v$ because it uses each input twice.

* Suppose at least one of the two values at the top survives. At each of the two parents below it, both child subtrees must also have a surviving value.
* Each such parent needs at least $(u+v+10)/30$ deletions below or at it. For two seeds this is one deletion. If exactly one child is a seed, induction on the other child already pays the full amount. If both are switches, add their two inductive bounds.
* Together the parents require at least $(W+20)/30$ deletions. A stem cannot revive a pair of zeros. The [weight inequality](Limits.lean) gives $W\ge10q^2$, so survival requires $3|S|\ge q^2+2$.

[Theorem `zeroCards`](Blind.lean) covers every bracketing of these switches. [Theorem `blindFamily`](Blind.lean) combines that estimate with the first unequal deck and the order guarantee. [The exact size formula](Plans.lean) converts the formal threshold into the expression above.

The underlying persistence of a repeated eigenvalue under a few vertex deletions is classical. We thank [Johnson, Leal-Duarte and McMichael](https://www.mat.uc.pt/~leal/FCT09/changes_in_vertex_status.pdf) for their study of how deletion affects multiplicities in trees. The point here is the explicit range of vanishing **on the same pairs** whose first different polynomial deck is prescribed. This is a limitation of a particular evaluation. We make no priority claim for the general phenomenon.
