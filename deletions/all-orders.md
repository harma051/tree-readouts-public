# One decoder for every sufficiently large order

[Prescribe different split times for every pair](universality.md)

[Original binary family](simultaneous.md) · [Three readings](sums.md) · [Marked experiments](experiments.md)

For a positive threshold $q$ and length $d$, take **any** integer

$$
N\ge 6+dW_q,\qquad
W_q=\frac{65m(3q-2m)-5}{3},\qquad m=2^{\lfloor\log_2 q\rfloor}.
$$

There are $2^d$ subcubic trees of order $N$ with identical polynomial decks at every deletion size below $q$. At exactly $q$, the same integer rule distinguishes all of them. In particular at each $N\ge6$ one may use $d=\lfloor(N-6)/W_q\rfloor$. Once $N$ is large enough to carry a bit, every pair first separates at $q$. The construction has no congruence restriction on order.

Take $q=2$, so $W_q=85$. We can fit 32 trees at **every** order from 431 onward. The former 432-vertex example used a different end piece.

The score works because of the particular rooted pieces used here. [A different family](blind.md) has unequal polynomial decks even when all the individual evaluations vanish.

## Exact score differences

Write $F_q(T)=\sum_{|S|=q}\det(2I-A_{T-S})^2$ and $D(s)$ for the binary word $s$ read in base 16. For equal-length inputs,

$$
F_q(T_{N,s})-F_q(T_{N,t})=c_{q,d}\bigl(D(s)-D(t)\bigr).
$$

The nonzero integer slope is independent of the final order $N$. The absolute offset may change. [AnySize.binary](AnySize.lean) proves this equation, the order, the exact first split and the experiment guarantee below. Its parameter $k=N-6-dW_q$ is any natural number.

The same extension works for [the ten-symbol construction](sums.md). Use any $0<a<b$ and $N\ge6+d(2W_a+2W_b+5)$. The readings at $a,b,a+b$ recover the count strings and the pairing in turn. At each step compare words with identical earlier readings. The slope depends on the stage and length, independently of $N$ and of the earlier readings. [Sums.combined](Combined.lean) gives the joint statement. In particular, 1,000 trees with successive splits at one, two and three deletions exist at every order from 651 onward.

## Why a longer stem works

Start with the three-vertex cherry (a parent and two leaves). Place $k$ successive new roots above it, each with just one child. Join the resulting stem to the word tree and put one last root on top. The zero-deletion determinant and root-deleted determinant of the cherry at 2 are both 4. Adding a new unary root sends $(D,E)$ to $(2D-E,D)$, so those two 4s persist forever. This gives a fixed triple $(16,16,16)$ of second moments. The [transfer lemma](AnySize.lean) shows how the last two joins turn the first surviving difference into exactly 16 times the decoder's linear functional. The proof only uses the unchanged stem at deletion size zero. If a deletion lands in the stem below or at the target, fewer than the target remain in the word, so its difference vanishes.

## What a lower-level observer can do

For a pair whose first difference is $r$, there is a size-preserving bijection of marked sets. For any one set of fewer than $r$ marks, a single match works for **all** [allowed experiments](experiments.md) on its submasks. These include varying the blocked marks between adjacency steps and using previous scalar outputs to initialize new vectors. [Matched.lean](Matched.lean) transports these guarantees through the code. The mask bijection can make different choices for different sets. This statement alone gives no strategy for selecting new marks while retaining earlier matches.

For the binary code there is now a separate [online strategy](rounds.md). At threshold $q$ the same proof of **AnySize.binary** supplies $n$ successive offers whenever $2^n\le q$, and matching walk-refinement colors through round $n-1$ for $n>0$.

The ordinary deck threshold and the stronger indistinguishability statement are both proved in the repository's recursive tree model. In particular the lower bound holds even with access to the allowed experiments. Strict separation at $r$ uses the polynomial deck itself.

Run `python all_orders.py` to check exact differences at seven stem lengths for 264 word and parameter combinations. The universal proofs rebuild with [verify.py](verify.py).
