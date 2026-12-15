# One extra count resolves every minimum collision

**[The same count works one vertex further](delays.md).** The 74-vertex statement below also holds at 75. A 76-vertex example defeats the length-28 test. At [102 vertices](spectrum.md), two trees agree for two rounds and have the same total at every walk length.

Suppose two 74-vertex trees still look the same after two rounds of distance refinement. Count all closed walks of length **28** in each tree. Equal counts mean the trees are isomorphic. Otherwise the counts differ by **1,792**. Even knowing the totals at every length from 0 through 27 can leave the question open.

This is the second row of a sharp theorem. It applies to **all** trees through the first ambiguous order at each round, including both one-round exceptions.

| Uniform rounds $r$ | Order limit per tree $p_r$ | First local length $j$ | First total length $2j$ | Absolute difference in totals at $2j$ for a surviving pair |
|---:|---:|---:|---:|---:|
| 1 | 18 | 6 | 12 | 48 |
| 2 | 74 | 14 | 28 | 1,792 |
| 3 | 298 | 30 | 60 | 983,040 |
| 4 | 1,194 | 62 | 124 | 133,143,986,176 |

## Which information is being compared?

All trees are finite and unweighted. Start every vertex at the same color. Each distance round keeps the old color and adds the multiset of **(distance, old color)** pairs over the entire tree, including the vertex itself. A tie means equality of color histograms.

For adjacency matrix $A$ write $w_i(v)=(A^i)_{vv}$, the number of length-$i$ walks starting and ending at $v$. Repeated edges are allowed. Compare

$$
M_i(T)=\sum_v w_i(v)=\operatorname{tr}(A^i),
\qquad
S_i(T)=\sum_v w_i(v)^2.
$$

The order of operations matters. In $S_i$ each vertex's count is squared before summing. We use the ordinary adjacency matrix throughout.

## The theorem

Fix $r\ge1$ and put

$$
p_r=\frac{14\cdot4^r-2}{3},\qquad
j=4\cdot2^r-2,\qquad c=2^{2^r-1}.
$$

Assume $T,U$ each have at most $p_r$ vertices and tie for $r$ uniform rounds. If they are nonisomorphic, both have exactly $p_r$ vertices. The following statements hold after ordering the trees appropriately.

1. **Local counts.** One bijection matches every vertex's return vector through length $j-1$. At length $j$, all but two entries still agree. The two exceptional entries go from $a,a$ in $U$ to $a+c,a-c$ in $T$. All other entries continue to match at $j+1$.
2. **Global counts.** The totals agree for every length less than $2j$, including odd lengths. At $2j$ the difference $M_{2j}(T)-M_{2j}(U)$ is exactly $2jc^2$. Thus the trees cannot have equal adjacency spectra.
3. **A shorter scalar test.** Already $S_j(T)-S_j(U)=2c^2$. Writing $\Delta$ for the difference between the two trees, Lean proves

$$
\Delta M_{2i}=i\,\Delta S_i\qquad(0\le i\le j).
$$

Below $j$ both sides vanish. The substantive equality is at $j$. The two local changes cancel in the sum at length $j$, and survive squaring. The exact size of the later trace difference uses a separate walk calculation.

[Universal law and identity](ForcedWalks.lean) · [Sharp global and local budgets](SharpMoments.lean) · [Derivation of the trace coefficient](returns.md)

## Two ways to spend a walk budget

* **One graph-level statistic.** Use the distance tie and $M_{2j}$. Equality is sufficient for isomorphism. Even the entire list $M_0,\ldots,M_{2j-1}$ is insufficient in general. This is the precise sense in which $2j$ is optimal for totals.
* **Vertex information and further computation.** In a separate run, initialize each vertex with its vector through length $L$ and run $k\le r$ distance updates. Together with the original $r$-round test, this resolves all trees through order $p_r$ exactly when $L\ge4\cdot2^{r-k}-2$. At $k=0$ this compares multisets of vectors. At $k=r$ [one degree-initialized run suffices](SharpMoments.lean), since $w_0=1$, $w_1=0$ and $w_2$ is the degree.

For example, when $r=3$ the least sufficient $L$ falls from 30 to 14, 6 and 2 as $k$ rises from zero to three. [Explore the cutoff](cutoffs.md).

## Inside one tree

Now compare two vertices of a single tree with at most $(7\cdot4^r+2)/3$ vertices. If they tie after $r$ uniform rounds, equality of their two counts at length $j$ suffices for an automorphism taking one to the other. In different orbits their counts agree at every earlier length and differ by exactly $c$ at $j$. Both [ten-vertex examples](unique.md#the-two-smallest-single-trees) obey this rule. [OrbitReturns](OrbitReturns.lean) proves the discrepancy and the sharp cutoff.

## Why the result covers every minimum pair

For $r\ge2$, [uniqueness](unique.md) identifies every minimum pair with the recursive pair. The earlier [walk calculation](Speedup.lean) supplies the claims for that construction. [WalkTransport](WalkTransport.lean) carries them through relabeling and exchange of the trees. The same argument handles the diameter-five example at round one using uniqueness with eccentricity initialization.

The [other 18-vertex example](eighteen.md) needs its own proof. Its two exceptional vertices have degree four and lie **off** the central edge. At length six the two 104s become 102 and 106. Thus the difference in squared sums is $102^2+106^2-2\cdot104^2=8$. The first trace difference is $6\cdot8=48$ at length twelve. [SevenTrace](SevenTrace.lean) evaluates the walk recurrence by summing over neighbors. [SevenTrade](SevenTrade.lean) corrects the two entries and checks that the vectors then match. The finite checks run in the Lean kernel.

The [next-order extension](NextMoment.lean) proves the same local and total differences at $p_r+1$. The [sharp failure at $p_r+2$](MomentRange.lean) concerns the length of the total. The full tradeoff between initialization and updates above is proved through $p_r$.

## Related work and checks

We are grateful for the two perspectives that meet in this question. [Zhang et al., equation 4](https://arxiv.org/pdf/2301.09505#page=7) give the distance refinement rule. [Andriantiana and Wagner](https://arxiv.org/abs/1304.4696) study spectral moments of trees with prescribed degrees. [Fuhlbrück et al.](https://arxiv.org/abs/2409.03690) study walk information from a vertex. [Arvind et al.](https://arxiv.org/abs/2310.04391) develop a hierarchy of spectral invariants using walk counts. [OpenAI's overview, entry 133](https://github.com/openai/math/blob/main/overview.tex#L2295-L2296) concerns the computational complexity of higher-dimensional Weisfeiler–Leman equivalence. Here the parameter is the number of rounds of shortest-path refinement on trees.

I did not find the joint order and walk cutoffs in searches on shortest-path WL, spectral moments, S-order of trees, cospectrality, distance-degree sequences and diagonal walk counts. This leaves historical priority open. The trace equation follows from the discrepancy formulas, so it should be understood as a consequence of the classification and the earlier walk calculation.

Run `python returns.py` for an independent check using integer counts on adjacency lists, including both diameter-seven exceptions and the first three recursive examples. Run `python verify.py /path/to/lean` with Lean 4.19.0 for the proofs.
