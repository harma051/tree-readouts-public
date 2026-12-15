# Two messages in the same sixteen positions

[Proof guide](README.md) · [Original decoder](simultaneous.md) · [Prior work](priority.md)

Take two binary strings of length $d$. The new construction puts both into one tree. Each position uses the same 16 slots for the two bits. Fix any positive $q$.

* The polynomial decks below $2q$ agree for everyone.
* At $2q$ deletions the first string becomes recoverable. For a fixed first string, all second strings still have identical decks through $3q-1$.
* At $3q$ deletions the second string becomes recoverable given the first.

For example, at $q=1,d=4$ we get 256 trees on 1,287 vertices. Their two-deletion decks split them into 16 groups of 16. Their three-deletion decks separate every pair **within** each group. We do not need the three-deletion deck alone to tell different groups apart.

[Messages.lean](Messages.lean), theorem **Deletion.Messages.twoMessages**, proves the exact first differences for all distinct equal-length lists of pairs of bits. Encoding length $d$ uses $7+16dW_q$ vertices, where $W_q$ is the [original decoder's width](simultaneous.md). This gives exponential branching at each of two levels. The order is still linear in $d$ for fixed $q$. It does not settle quadratic size for a hierarchy of $d$ successive levels.

## How the cancellation works

In a complete binary tree of height four, replace its 16 leaf positions by copies of one of two rooted trees. A 0 uses the background $Y$ and a 1 uses $X$. Both have the same order. Their rooted deletion data agree below level $q$. Grouping the digits by fours makes the quarters of the tree visible.

| Group | Bit | Positions | Pair counts, nearest to farthest |
|---|---:|---|---|
| A | 0 | 0000 0101 0111 0111 | 2, 5, 9, 12 |
| A | 1 | 0001 0001 0101 1111 | 2, 5, 9, 12 |
| B | 0 | 0000 0111 0011 0111 | 3, 4, 6, 15 |
| B | 1 | 0001 0011 0001 1111 | 3, 4, 6, 15 |
| C | 0 | 0000 0111 0101 0111 | 2, 5, 6, 15 |
| C | 1 | 0001 0101 0001 1111 | 2, 5, 6, 15 |

Each row has eight 1s. For each pair of 1s, count how many steps up from a leaf it takes to reach their common ancestor. The four totals sum to 28. Within each group even the multiset of the numbers of 1s per quarter changes. A permutation of the four quarters cannot explain the match.

Write the deck at an active slot as the background deck plus the signed difference $\Delta=X-Y$. Here the symbols stand for rooted decks. Expand by bilinearity of the operation joining two branches. Each term selects some active slots to carry $\Delta$ and puts the background everywhere else. A term with $r$ selected slots vanishes below $rq$ by the product rule. Matching all terms of degrees zero through two therefore proves equality of **whole rooted decks** below $3q$, including multiplicities. Swapping children preserves the evaluation of a term. The Lean checker compares actual shapes after such swaps, with no reliance on a numerical hash.

[Expansion.lean](Expansion.lean) proves a general certificate for arbitrary templates. With the original [11-vertex seed family](threshold.md), [Collective.lean](Collective.lean) verifies the table's strict separations. One copy of the table gives six trees of order $16(n(q)+1)-1$. Any two rows from different groups first differ at $2q$, and the two in each group first differ at $3q$. At $q=1$ these are six 191-vertex examples. A mismatch of term inventories alone would be insufficient. We check the first surviving second moment modulo five.

## Why repeating the construction retains both messages

The exponential construction uses groups A and B with the **normalized** limbs of [Signals.lean](Signals.lean). Let $P_r(g,b)$ be the multiset of degree-$r$ terms from row $(g,b)$ up to child exchanges. The crucial extra fact is an exact equality of signed inventories

$$
P_3(A,1)-P_3(A,0)=P_3(B,1)-P_3(B,0).
$$

[Channels.lean](Channels.lean) checks this by moving the negative terms to the other side and checking a permutation. [Layers.lean](Layers.lean) shows why it implies the same signed numerical difference in both groups, over the integers. This matters because a string can mix A and B in any order. We also check that both projected differences survive, using modular arithmetic only for nonvanishing.

Four layers of binary joining return the common zero-deletion moment to a scalar multiple of $(4,-2,1)$. Each cell can therefore occupy one position of the original base-16 decoder. The first bit chooses A or B and the second bit chooses the row within that group. At $2q$ the first bit alone contributes. At $3q$, comparing words with identical first bits, the second bit has the same signed contribution in either group.

In [Messages.lean](Messages.lean), **send** proves the affine difference formula at both levels before the final root attachment. The final attachment converts the projection to the ordinary sum of squared determinants at 2. Thus the first score is calibrated against the all-zero word. For the second, use the recovered first word and compare with the all-zero second word. Each difference is a fixed nonzero multiple of the corresponding base-16 integer difference.

## Reproduction

Run **python collective.py** to enumerate the pair and triple inventories directly, evaluate the six concrete trees through $q=6$, and test the decoding formulas on 256, 64 and 16 words at three parameter choices. Run **python verify.py** for the general Lean proofs. The script uses actual tree recurrences for its numerical tests. The proof uses no Python output.

The [earlier cubic lower bound](smaller.md) assumes the requested levels occur as individual switch sites. Here one comparison comes from the joint distribution of triples of slots. The quarter-count test rules out a particular local explanation. It does not exclude every other representation of the same trees.
