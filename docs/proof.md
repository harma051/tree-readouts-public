# How the switches work

[Example](readouts.md) · [Formal statement](../lean/Certified.lean) · [Verification](verification.md)

The goal is to make a bit visible in the distribution of walk counts while keeping their sum fixed. The arithmetic is simple. Two copies of $M$ become $M-1$ and $M+1$. The challenge is to arrange this independently for every bit in a single unweighted tree.

## 1. Give each branch a number

Fix $d\ge 1$. Let $m$ be the smallest nonnegative integer with $2^m\ge 2d-1$. Choose one layout for the entire family.

| Layout | Height $h$ | First distinguishing round $t=h+2$ | Vertices at $d=8$ |
| --- | ---: | ---: | ---: |
| [Original](../experiments/tree_cube.py) | $m+1$ | $m+3$ | 1,472 |
| [Compact](../experiments/compact_cube.py) | $m$ | $m+2$ | 928 |

Build a path of $2d$ vertices called the spine. For each $q=0,\ldots,2d-1$, make two identical branch roots, or **ports**, $L_q$ and $R_q$.

* Give each port one child, then let the branch double at each level through depth $h$. Add $q$ leaves at depth $h+1$. The original layout takes one slot per terminal. The compact layout fills both child slots before moving on. When $h=0$, the port itself has one available slot.
* Connect $L_q$ to spine vertex $q$ by a path of $h+1$ edges. Give $R_q$ a free path of the same length.
* Each port has one remaining connection reserved for a center.

Count walks starting from a port. The added leaves are too far away to affect any count through round $h$. At round $h+1$, each added leaf supplies exactly one new walk, the unique shortest path to it. A walk of that length can reach the far end of a path, but it has no step left to explore its neighbors. The spine and free end therefore still look alike.

Consequently both ports of type $q$ have score $B+q$ at round $h+1$, for a common baseline $B$. For the original two-bit example the four port scores are 42, 43, 44 and 45.

## 2. Wire the bit

For bit $i$ (starting at zero), take the ports of types $2i$ and $2i+1$ on each side. Add two centers. Each center joins one left port and one right port.

![The first switch in the original two-bit family](switch.svg)

Write $a=B+2i$ and $M_i=2a+1$.

| Bit | Pairing | Center scores at round $t$ |
| --- | --- | --- |
| 0 | Cross the two types | $(a+(a+1),(a+1)+a)=(M_i,M_i)$ |
| 1 | Match equal types | $(2a,2a+2)=(M_i-1,M_i+1)$ |

Every right branch now hangs from exactly one left branch through one center. This connects all components without a cycle. The spine, ports and branching vertices have degree at most three, and some port has degree three even in the smallest case.

The vertex count, including the $q$ extra leaves on both sides, is

$$
n=2d(2^{h+1}+2h+3)+2d(2d-1)\le 52d^2.
$$

The compact layout saves $2d(2^{m+1}+2)$ vertices and one round. We make no claim that either size is minimal.

**Why does nothing else change at round $t$?** Name each branch by its side and type, and each center by its left port. Only the center-to-right-port connections depend on the word. Through round $h$, all ports send identical messages. Through round $h+1$, all centers therefore have identical scores. At the next update each right port still receives the same old center score. Only the centers can register the new port differences.

## 3. Remove the common scores

The other $n-2d$ scores can interleave with the center scores after sorting. Simply deleting entries at fixed ranks could give the wrong answer. Instead, for an integer list $X$, let $F_X(k)$ count entries at most $k$. For two equal-length lists of nonnegative integers,

$$
\sum_j |X_{(j)}-Y_{(j)}| = \sum_{k\ge 0}|F_X(k)-F_Y(k)|.
$$

Each matched pair contributes one unit for every integer threshold it crosses. Sorted matching crosses a given threshold in only one direction. Adding the same background to both lists adds exactly the same amount to both counts at every threshold, so it cancels.

The midpoints $M_i=2B+4i+1$ are four units apart. Their three-value intervals are disjoint. Each changed bit now contributes exactly two to the sorted distance, independently of the others. An isomorphism preserves all walk counts, so trees with different words cannot be isomorphic.

The same argument gives a short readout. Count every occurrence of each $M_i$. A change in bit $i$ moves only coordinate $i$, by exactly two. Equivalently, sum $\min(1,|x-M_i|)$ over all scores $x$. For integers the sum equals $n$ minus the midpoint count.

## 4. Explain the delay in total walks

Let $A$ be the adjacency matrix, $x_k=A^k\mathbf 1$ and $W_k$ the sum of the entries of $x_k$. Symmetry of $A$ gives

$$
W_{p+q}=\langle x_p,x_q\rangle.
$$

Through length $2t-2$, split the length into two parts smaller than $t$. Both vectors agree across words under the same vertex naming. At $2t-1$, take $p=t-1$ and $q=t$. The first vector is constant on the centers, and each pair in the second has fixed sum. This dot product still agrees.

At $2t$, the total is the squared norm of $x_t$. Each matched pair adds

$$
(M_i-1)^2+(M_i+1)^2-2M_i^2=2.
$$

Hence $W_{2t}(u)=W_{2t}(0)+2\,\mathrm{weight}(u)$. Words with the same number of ones still tie. For example, `01` and `10` have equal totals at length ten even though their round-five distance is four.

## Why fewer coordinates cannot work

Suppose a map into $\mathbb R^r$ preserves all the sorted distances under the Manhattan metric. Write $o$ and $z$ for the images of the all-zero and all-one words, and $v_i$ for the image of the word with a single one at position $i$.

1. Each $v_i$ is on a shortest path from $o$ to $z$. Equality in the Manhattan triangle inequality forces equality in every coordinate. Thus each coordinate of $v_i$ lies between the corresponding coordinates of $o$ and $z$.
2. For $i\ne j$, the distance from $v_i$ to $v_j$ equals the sum of their distances to $o$. By the same argument, $o$ lies between them in every coordinate.
3. On one real line, two points between $o$ and $z$ can have $o$ between them only if at least one equals $o$. Thus two different neighbors cannot move away from $o$ on the same coordinate.

Every neighbor moves somewhere. The $d$ neighbors need $d$ distinct coordinates, so $r\ge d$. The midpoint readout attains equality.

The [Lean dimension argument](../lean/Dimension.lean) isolates the coordinate laws used here. The [verification guide](verification.md) separates these assumptions from the unconditional integer construction.
