# Two counts and a pairing

[Flexible thresholds and smaller trees](sums.md) · [Earlier two-bit construction](collective.md) · [Proof guide](README.md) · [Literature audit](priority.md)

Two people each answer two yes-or-no questions. One says **yes to both**, the other **no to both**. Another pair each says **yes to a different question**. Both groups give one yes per question. How many vertex deletions can it take to see which answers went together?

For every positive $q$ the construction hides this pairing through $5q-1$ deletions. The first two counts are already available at levels $2q$ and $3q$. The same integer statistic works at all three levels,

$$
F_k(T)=\sum_{|S|=k}\det(2I-A_{T-S})^2.
$$

Here a deck at level $k$ contains the characteristic polynomial of the surviving forest for **every** $k$-set of deleted vertices, with multiplicities. Hidden means equality of the whole deck. A single unequal $F_k$ certifies unequal decks.

## The ten symbols

A symbol is an unordered pair of two-bit answers, with repetitions allowed. Rows give the number of first bits equal to 1. Columns give the corresponding count of second bits.

| First count | Second count 0 | Second count 1 | Second count 2 |
|---:|---|---|---|
| 0 | 00,00 | 00,01 | 01,01 |
| 1 | 00,10 | **00,11 or 01,10** | 01,11 |
| 2 | 10,10 | 10,11 | 11,11 |

The third digit is 1 for **00,11** and 0 otherwise. Only the center cell needs it. A word of length $d$ gives three strings of digits. For two distinct equal-length words, the **first unequal string** determines the first unequal deck.

| First unequal string | First unequal deck | Classes after this reading |
|---|---:|---:|
| Row counts | $2q$ | $3^d$ |
| Column counts | $3q$ | $9^d$ |
| Pairings | $5q$ | $10^d$ |

The counts follow by reading the table independently at each position. Earlier readings remain available. We make no claim that a later reading on its own recovers all earlier digits. The final split can be exponential. With every position in the center cell, all $2^d$ choices of pairing survive together until $5q$.

[**Codes.ten**](Ten.lean) proves the exact first disagreement and order for arbitrary words. The trees are subcubic and have $7+d(32W_q+8)$ vertices, with $W_q$ the [normalized width](simultaneous.md). For $q=1,d=3$, this gives 1,000 trees of order 1,951. The successive class counts are 1, 27, 729 and 1,000.

## Why the pairing costs five

Use the first two groups from the [six-row table](collective.md) for 00, 01, 10 and 11. Call their rooted decks $a,b,c,d$ respectively. Let $J$ join two branches under a new root. To compare the center pairings we use the exact signed identity

$$
J(a,d)-J(b,c)=J(a,a+d-b-c)-J(b-a,c-a).
$$

It follows by bilinearity and symmetry. There are **two** contributions to check.

1. The four 16-slot patterns have matching combined inventories on the two sides of $a+d=b+c$ through degree four. Here degree counts occurrences of the signed slot difference. Each costs at least $q$ deletions. Thus the signed sum $a+d-b-c$ vanishes below $5q$. [Mixed.fourCancel and mixedGap](Mixed.lean) certify the inventory permutation and its effect on the full deck.
2. $b-a$ first contributes at $3q$ and $c-a$ at $2q$. Their product costs at least $5q$.

Both terms can contribute at $5q$. We must rule out cancellation **between** them. [Mixed.jointFormula and five](Fifth.lean) evaluate the leading difference modulo five. With the original limbs, just joining the two halves gives a strict pair of order 383 at $q=1$. This is a demonstration of the mechanism. Smaller first-at-five pairs already follow from [earlier results](README.md).

## Turning a pair into a word

For the word theorem we instead start with normalized limbs. [Tuning.lean](Tuning.lean) adds a fixed eight-vertex attachment to each joined pair. This brings the zero-deletion moment back to the direction required by the decoder while retaining a nonzero projected difference. [Tiles.lean](Tiles.lean) proves the response to each digit, including the exceptional center pair. The ordering of the two answers puts first bits in sorted order, so equal first counts let us compare corresponding halves at the second reading.

[Alphabet.lean](Alphabet.lean) proves uniqueness for the three digit strings. [Codes.send](Reading.lean) gives the transfer formula. Given equal earlier readings and fixed positive length, the difference of $F_k$ is the difference of the current base-16 numbers times a fixed nonzero integer. The last cap supplies the factor 9 in [Signal.capRead](Spine.lean). One may calibrate by encoding a legal reference with the same earlier readings. The proof uses exact integers for this step. Modulo five only establishes nonvanishing.

Run `python ten.py` for independent checks on the slot inventories and exact moment calculations on 1,110 encoded trees plus five uncapped pairs. Run [verify.py](verify.py) with Lean 4.19.0 for the proofs. The numerical checks supplement the universal statements.

## What looks distinctive?

We thank Radcliffe and Scott for the framework for counting small subsets up to automorphisms in [reconstruction under group actions](https://math.unl.edu/faculty/Radcliffe/Group.pdf). [Clifton et al.](https://arxiv.org/abs/2311.02255) study leaf-induced decks. [Lin, Appendix B.2](https://arxiv.org/pdf/2612.02091#page=30) gives an especially close four-position switch for leaf-distance data. The idea of distinguishing two pairings by a product of differences has clear precedents. The part to compare is the specific four-pattern cancellation through degree four, its surviving fifth-degree term for **vertex-deletion spectra**, and its incorporation into a decoder. I found no exact match in these sources or the additional searches for binary-tree orbit decks and reconstruction indices. This does not establish priority, minimality or a new asymptotic bound.
