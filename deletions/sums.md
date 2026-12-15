# Read two counts at any two levels, then their pairing at the sum

[All-orders extension](all-orders.md) · [Ten-symbol table](correlation.md) · [Binary decoder](simultaneous.md) · [Prior work](priority.md)

For any $0<a<b$, two strings of counts and one string of pairing choices can first become visible at **$a$, $b$ and $a+b$ deletions**. One tree stores a length-$d$ word on ten symbols. It has maximum degree three and order

$$
7+d(2W_a+2W_b+5),
$$

where $W_s$ is the [width of the binary code](simultaneous.md). [Sums.three](Sums.lean) proves the first differing deck for every pair of distinct equal-length words.

The two counts refer to the columns of a pair of two-bit answers. For instance, 00 with 11 has the same counts as 01 with 10. The third reading tells these apart. These are the only two symbols with the same counts. As before, the observations are **cumulative**. A later reading uses the earlier ones.

At $a=1,b=2,d=3$, 1,000 trees on 652 vertices have identical adjacency spectra. The one-deletion decks split them into 27 groups. The two-deletion decks refine these into 729 groups. The three-deletion decks finish the job. Each step uses only the sum of squares of determinants at 2, one integer from that level. Equality below a split always holds for **full polynomial multisets**.

## Where the savings come from

Build two normalized pairs $X_0,X_1$ and $Y_0,Y_1$, with thresholds $a,b$. For an answer $ij$ join $X_i$ to $Y_j$ under a new parent. For one symbol join the two resulting trees and apply the same fixed normalization used in the binary code.

* Below $a$ all four choices agree. At $a$, changing a first bit has the same projected contribution in either position, while changing a second bit has zero contribution.
* For equal first counts, sort the answers by their first bits. Corresponding first components now agree exactly. At $b$, each change of a second bit has the same contribution.
* For equal counts in both columns, the sole ambiguity is the original parallel versus crossed switch. Its first difference is exactly $a+b$.

[Marginal.lean](Marginal.lean) proves nonvanishing of both count responses. [Sums.reader](Sums.lean) combines those facts with the original switch. [Codes.send](Reading.lean) proves the transfer formula for any local construction satisfying these hypotheses. Within a class fixed by earlier readings, score differences equal a common nonzero multiplier times the difference of the current strings evaluated in base 16. All three readings use the same base.

## When the extra symbols cost no vertices

Suppose $m$ is a power of two and $m\le a<b\le2m$. Then the exact binary widths obey

$$
2W_a+2W_b+5=W_{a+b}.
$$

For every positive $q$ other than powers of two there is such a split $q=a+b$. The [sameWidth theorem](Width.lean) proves the resulting ten-symbol family has exactly the binary family's order, $7+dW_q$. The two center symbols remain a binary code whose first difference is at $q$. [Restriction](Width.lean) gives literal equality of the trees with the binary construction using the same split. When the split differs from the original balanced recursion only the order is asserted to agree with that recursion.

For example, at $q=6$ choose $a=2,b=4$. The width is $2(85)+2(345)+5=865$, also the balanced width at six. A power-of-two target is excluded only from the equal-cost statement. Taking $a=1,b=3$ gives a last split at four, at a larger width.

This is a tradeoff. Only the two center symbols remain ambiguous up to the sum. We do **not** get ten choices per position all first distinguished at $q$. The earlier [32-slot proof](correlation.md) is still useful because it gets the three readings from a single kind of input pair, by cancellations among copies at equal depth. The present proof uses two different input thresholds.

## Prior art and significance

We are especially grateful for the close precedent in [Lin's Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) for leaf-distance samples. The fact that two binary marginals can leave a pairing ambiguous is elementary. The question is whether whole vertex-deletion decks stay equal up to the claimed levels while a fixed scalar separates at all three. This proof establishes that and gives an exact cost comparison. I did not find this combination under tree multidecks, spectral reconstruction, hyper-cospectrality or group reconstruction. The [broader literature review](priority.md) gives the limits of the search. This is a refinement of the same switch method and leaves the asymptotic cost of a long hierarchy unresolved.

Run `python sums.py` to recompute the integer scores for 1,310 trees across five choices of $(a,b)$ and to check the binary restrictions. The general proofs use [verify.py](verify.py).
