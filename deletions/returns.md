# The first closed walk that distinguishes the minimum pairs

[Every minimum pair for uniform distance refinement](forced.md) takes $r+1$ distance rounds to separate. **One length of closed walks separates them before the first walk update.** There is a precise price in walk length.

For every $r\ge1$ put

$$
j=4\cdot2^r-2,\qquad c=2^{2^r-1}.
$$

The calculation below uses the two trees of order $(14\cdot4^r-2)/3$ in the [recursive construction](exact-rounds.md). Write $w_i(v)=(A^i)_{vv}$ for the number of length-$i$ walks starting and ending at $v$. Repeated edges are allowed. These are raw adjacency counts.

* One bijection matches the vectors $(w_0,\ldots,w_{j-1})$ at **all** vertices.
* At length $j$, only two entries change. Where the balanced tree has $a,a$, the other has $a+c,a-c$. Both vertices lie on the central edge. Every other matched vertex agrees even at $j+1$.
* Therefore the sum at $j$ is unchanged, but the sum of squares increases by exactly $2c^2$. Alternatively, look at multiplicities. They are all even on the balanced tree, while some multiplicity is odd on the other.
* The **trace** $\operatorname{tr}(A^k)=\sum_v w_k(v)$ first differs at exactly $k=2j$, by $2jc^2$. This is a sum of diagonal entries. It counts closed walks and does not include walks with distinct endpoints.
* On the single-tree witnesses of order $(7\cdot4^r+2)/3$, the two central vertices also agree through $j-1$ and their return counts differ by exactly $c$ at $j$.

| $r$ | Vertices per tree | First separating distance round | First separating length $j$ | Displacement $c$ |
|---:|---:|---:|---:|---:|
| 1 | 18 | 2 | 6 | 2 |
| 2 | 74 | 3 | 14 | 8 |
| 3 | 298 | 4 | 30 | 128 |
| 4 | 1,194 | 5 | 62 | 32,768 |

The [universal theorem](forced.md) extends the two-entry change and trace formula to every minimum pair. For the diameter-seven exception at round one the two changing vertices are off the central edge. The parity explanation here applies to the recursive construction. The same distinction matters inside a single tree, where the second ten-vertex example has two tied vertices three edges apart.

[How many distance updates can shorter walks buy?](cutoffs.md) The same trees realize an exact tradeoff at every intermediate length.

## Why the discrepancy doubles in length

We thank Lin for the related four-branch construction for leaf-distance samples in [Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30). See the [comparison of observables](cutoffs.md#what-this-comparison-says).

Use a rooted forest with an omitted parent. The vector $b$ marks the roots. Think of the response as $b^\top(I-tA)^{-1}b$. For disjoint forests the responses add. Adding a parent changes response $a$ to $1/(1-t^2a)$ by decomposing returns into excursions.

Start with a cherry and an isolated vertex on one side, two disjoint rooted edges on the other. The responses are $1+1/(1-2t^2)$ and $2/(1-t^2)$. Their difference begins with $2t^4$. At each step let the two current forests be $P,Q$. Under two new parents put $PP,QQ$ on one side and $PQ,PQ$ on the other. If the responses were $a,b$, the difference becomes

$$
\frac{2t^4(a-b)^2}
{(1-2t^2a)(1-2t^2b)(1-t^2(a+b))}.
$$

Thus an initial term $ct^i$ becomes $2c^2t^{2i+4}$. After $r-1$ steps the first exponent is $i=j-2$.

Join the final two parents by an edge. With $u=1-2t^2a$, $v=1-2t^2b$, $s=(u+v)/2$, the two central diagonal series are $v/(uv-t^2)$ and $u/(uv-t^2)$. The balanced tree has $s/(s^2-t^2)$ twice. Subtraction gives the opposite displacements at $i+2$. For a single-tree witness attach just $P$ to one end and $Q$ to the other. The difference between the central entries begins with $ct^{i+2}$.

Match copies of each forest by identity. At any vertex inside a copy a walk must first reach its parent and eventually return to see a change outside. [The block lemma](Interior.lean) proves this two-step delay by propagating equality from the parent into the forest, reversing walks, then propagating again.

## Why the trace takes twice as long

Let $L,R$ be the changes in the left and right central series relative to the balanced tree. Their sum has numerator $2s\,t^4(a-b)^2$ over $(uv-t^2)(s^2-t^2)$. Its first term is $2c^2t^{2j}$. But a trace also includes the interiors of the four attached forests.

For a forest with response $a=\sum a_k t^k$, put $N_a=\sum(k+1)a_k t^k$. If the return series at its parent changes by $L$, the sum of changes in the forest is $t^2 N_a L$. To see why, cut a walk at its first and last visits to the parent. For any $k$ steps in the forest there are $k+1$ ways to split them into the outgoing and incoming parts. Summing over the common interior endpoint gives the same root-to-root count $a_k$ for each split, by walk reversal. The two crossings cost two steps.

All four branches together contribute

$$
2t^2(N_a L+N_b R)=2t^2\big((N_a-N_b)L+N_b(L+R)\big).
$$

The last summand starts too late to contribute at $2j$. The first contributes $2(i+1)c^2$ there, where $i=j-2$. Adding the centers gives $2jc^2$. Thus a nonlinear statistic of the diagonal sees the change at exactly half the length required by the ordinary spectral moments on this family.

[Impulse.lean](Impulse.lean) counts the splits, [Excursion.lean](Excursion.lean) transports a change into a block, [Central.lean](Central.lean) handles the centers and [TraceResult.lean](TraceResult.lean) combines them. Run `python returns.py` for an independent adjacency calculation. The first three trace differences are 48 at length 12, 1,792 at length 28 and 983,040 at length 60.

## Proof and context

[Speedup.lean](Speedup.lean) proves both existence statements. [TwoSites.lean](TwoSites.lean) gives the matching and [Diagonal.lean](Diagonal.lean) computes the change for **any** integer-valued function of the diagonal. [Probe.lean](Probe.lean) reads coefficients by integer divisibility at arbitrary positive $t$. [Transfer.lean](Transfer.lean), [Source.lean](Source.lean) and [Midpoint.lean](Midpoint.lean) clear the denominators with common sources congruent to 1 modulo $t$. Thus the Lean argument needs no convergence or inversion assumptions.

Closed-walk sequences and their finite truncations are classical. [Fuhlbrück, Köbler, Verbitsky and Zhukovskii](https://arxiv.org/pdf/2409.03690) study information from a vertex and the lengths needed in general graphs. [Andriantiana and Wagner](https://arxiv.org/pdf/1304.4696) study total closed-walk counts in trees with a prescribed degree sequence. [Arvind et al.](https://arxiv.org/pdf/2310.04391#page=4) use walk counts in a spectral refinement hierarchy. The specific comparison here ties exact diagonal discrepancies to an independently proved minimum order for distance refinement. I found no matching statement in those sources. This is a limited search result, not a priority claim.
