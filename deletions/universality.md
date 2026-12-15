# Choose exactly when each pair of trees separates

Start with six labels, A through F. Can we find six trees with the same spectrum that reveal the following groups as we delete more vertices?

| Deletions seen so far | Groups still indistinguishable | What happened |
|---|---|---|
| 0 | ABCDEF | All spectra agree |
| 0–1 | ABCD · EF | One split |
| 0–2 | ABCD · EF | Nothing changes |
| 0–3 | A · B · CD · EF | One group splits three ways |
| 0–4 | A · B · C · D · E · F | Two groups split simultaneously |

**Yes, at every order from 1,146 onward.** And the same method realizes every finite pattern of nested splits, with any positive first separation levels. The trees have maximum degree at most three.

For each deletion size $q$, keep the multiset of adjacency characteristic polynomials of the forests left after all $q$-vertex deletions. Forget which set gave which polynomial. A group at level $k$ means that all of these multisets agree separately for every $0\le q\le k$. This cumulative convention matters. A later deck on its own can lose information.

[Classification in Lean](DeckUniversality.lean) · [Construct the trees](splits.py) · [Earlier single-threshold construction](all-orders.md) · [Earlier binary hierarchy](hierarchy.md)

## Try a different pattern

Run these from the repository root. Each string describes one deletion level. Each character names the group of one label. Characters may be reused freely across levels.

~~~sh
python deletions/splits.py 000011 000011 012233 012345
python deletions/splits.py 0011 0123 --pad 10 --export four-trees
python deletions/splits.py --test
~~~

The export writes one text file per tree into a new directory, with one undirected edge per line. The second command asks for a split into two pairs and then four singletons. An attempted merge such as `001 011 012` is rejected. A and B matched at the first level, but B and C were already separated and cannot be put back together.

The test checks flag assignments in all 720 label orders of the six-label example. It also builds trees at three orders and computes exact integer scores at every level for all 15 pairs. The Lean proof supplies the stronger agreement of entire decks.

## The classification

Specify a positive integer $f(x,y)$ for each pair of distinct labels, the desired first deletion size at which the two decks differ. The diagonal is ignored. The specification is possible **if and only if** it is symmetric and, for every $k$, the relation

$$
x\sim_k y \quad\Longleftrightarrow\quad x=y\ \text{ or }\ k<f(x,y)
$$

is transitive. Equivalently, in any triple of distinct labels the smallest of the three first-split times occurs at least twice. For example, 1, 3, 3 is impossible. If both of the later pairs still coincide after one deletion, so does the third.

Necessity follows from transitivity of equality of all observations so far. Sufficiency is the construction below. With $m$ labels and last split at most $Q$, there is a starting order

$$
N_0\le 6+\left\lfloor\frac{195(m-1)Q^2}{8}\right\rfloor
$$

and a realization at **every** $N\ge N_0$. The bound is sufficient. Smaller examples may exist. Distinct labels give nonisomorphic trees because isomorphism preserves every polynomial deck.

## Why the construction works

**One decision per new label.** Insert the labels in any order. For a new label $x$, choose an earlier label $y$ whose split from $x$ is as late as possible, say at $q$. Add one bit at level $q$ indicating membership in the group of $x$ after that level. Every earlier label separating from $x$ at $q$ is outside that group. If a label $z$ separates sooner, it separates from $y$ at exactly the same earlier level. The bits already separating $y$ and $z$ therefore work for $x$ and $z$. This uses at most $m-1$ bits in total. [SplitFlags.flags](SplitFlags.lean) checks the induction.

**Several bits can arrive together.** At each level $q$, attach its bits as one block of rooted branches to the tree carrying all earlier levels. The [single-level construction](all-orders.md) supplies the two branch choices. At a pair's first split, the earlier trees are identical. The score

$$
F_q(T)=\sum_{|S|=q}\det(2I-A_{T-S})^2
$$

distinguishes the new bit strings because their base-16 readings differ by a nonzero amount. Later blocks multiply the surviving difference by nonzero factors. A final stem can increase the order by any number without destroying it. See [send and relay](DeckRelay.lean) and [assemble and realize](DeckSchedule.lean). Thus keeping just the sequence of these scalar scores produces the very same cumulative partitions on this family.

The example uses one bit at level 1, two at 3 and two at 4. With the [branch widths](all-orders.md) this costs $6+20+2(215)+2(345)=1146$ vertices. The widths come from the chosen construction.

**The same trees resist stronger observations.** For a pair splitting at $q$, the formal theorem supplies [matched experiments](experiments.md) with fewer than $q$ marks, a strategy for $n$ sequential choices when $2^n\le q$, and agreement through $r$ [walk-refinement rounds](rounds.md) when $2^{r+1}\le q$. These are lower guarantees for the stronger tests. The exact prescribed split is for the polynomial decks.

## What earlier work made possible

We are particularly grateful to [Carlsson and Mémoli, Theorem 9](https://www.jmlr.org/papers/volume11/carlsson10a/carlsson10a.pdf#page=15) for their beautiful treatment of the classical correspondence between hierarchies and ultrametrics. Here one can set $d(x,y)=2^{-f(x,y)}$ off the diagonal and zero on it. Our contribution concerns realizing the hierarchy by a specific graph observation with a degree and order bound.

We also warmly thank [Lin, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) for a close recursive precedent involving leaf-distance samples, and [Stevanović and colleagues](https://www.sciencedirect.com/science/article/pii/S0166218X25001131) for drawing attention to cospectral decks. The work of [Lv, Wang and Zhang](https://doi.org/10.37236/14650) helps put polynomial reconstruction in context. All our trees start with the same polynomial, so recovering that polynomial is compatible with every split pattern here. We found no earlier statement of this realization result in the sources checked. [The literature review](priority.md) records gaps in access, and priority remains provisional.
