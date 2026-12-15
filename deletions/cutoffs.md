# How many distance rounds is a longer walk worth?

[Offline explorer](cutoffs.html) · [Lean theorem](Speedup.lean) · [Trace comparison](returns.md)

To use the explorer, download the HTML file and open it in a browser.

Fix one pair of trees. Give each vertex its own counts of closed walks of lengths $0$ through $L$, once at the start. Then run $k$ ordinary distance refinement rounds. A round records the previous color and the multiset of pairs **(distance to a vertex, that vertex's previous color)**, including the vertex itself. Compare the two color histograms.

For every $r\ge1$ the [minimum distance witnesses](exact-rounds.md) of order $(14\cdot4^r-2)/3$ realize the following tradeoff **for all $L,k$ simultaneously**.

$$
\text{Histograms still agree}\quad\Longleftrightarrow\quad
k\le r\quad\text{and}\quad L<4\cdot2^{r-k}-2.
$$

For example, on the 298-vertex pair ($r=3$) the answer depends on how much information you compute before the first update.

| Closed-walk lengths available at the start | First distinguishing round |
|---|---:|
| Through 0 or 1 | 4 |
| Through 2–5 | 3 |
| Through 6–13 | 2 |
| Through 14–29 | 1 |
| Through 30 or more | 0 |

At $L=2$ each vertex knows its degree. At $L=30$ the histogram already differs before any update. For each round saved, the required length plus two doubles. The update always uses shortest-path distance. It never calls a walk counter again. The count is the diagonal of a power of the unnormalized adjacency matrix. Transition probabilities of a random walk give a different feature.

The same formula holds for this construction if the initial color also contains eccentricity. These pairs have [minimum order for distance refinement](exact-rounds.md) under either initialization. The [universal theorem](forced.md) extends the formula with walk counts alone to **every** minimum uniform pair, including the diameter-seven exception. That exception is already distinguished by one eccentricity-initialized update.

## Proof outline

1. Start with two forests, a cherry plus a singleton and two rooted edges. The cherry root has degree three once attached. Nothing on the other side has that degree at the same depth. This gives the first cutoff, 2.
2. Given forests $P,Q$, make two new parents. Attach $PP$ and $QQ$ on one side, and $PQ$ and $PQ$ on the other. [The return calculation](returns.md) gives the next cutoff. The first shift in a parent's return sequence occurs at $2j+2$ when the previous cutoff was $j$. Below the new cutoff all four parents have the same initial label. A [local calculation](Socket.lean) shows the leading discrepancy survives attachment to the rest of the tree whenever the outside return counts agree far enough.
3. At the active cutoff the two root counts in the first forest differ by $2c$ and straddle the two equal counts in the other forest, with $c>0$. In the degree case the respective pairs are $(3,1)$ and $(2,2)$. Either way, there is a label on exactly one root in the first forest and on no root in the second. One distance update can detect two children bearing this label. After the switch exactly one new parent passes that test, versus none. Repeat for each remaining level.
4. For the matching lower bound, swap the middle copies to match each forest to an identical copy. Inside a copy the full initial colors match because [a change outside must cross the boundary twice](Interior.lean). When a vertex asks for a multiset, match its own copy by identity and the other copies using one fewer round. This preserves every distance from the asking vertex. [InkStep.lean](InkStep.lean) implements this argument for arbitrary initial labels.
5. Close the construction with a central edge. The two ends have the same initial labels below the last cutoff. At the last cutoff the [two changing entries](returns.md) distinguish the trees immediately. Monotonicity in both the walk budget and round budget fills the intervals between consecutive cutoffs.

There is one subtlety when eccentricity is absent. In the first update a vertex sees the neighbors' starting colors without knowing which neighbor is its parent. Above the active layer, vertices at the same depth have the same initial label on both sides. The two parents therefore contribute the same label. If a proposed matching sends one of the distinguished children to the parent, exchange its match with the match of the other parent. From the second update on, vertices already know eccentricities from their distance histograms. [BackEdge.lean](BackEdge.lean) proves the exchange, including at the central edge. [Unlabelled.lean](Unlabelled.lean) proves that the threshold is unchanged.

[Full theorem](Speedup.lean) · [Walk counts alone](Flat.lean) · [With eccentricities](Cutoffs.lean) · [Induction and arithmetic](Staircase.lean) · [Independent test](returns.py)

## What this comparison says

Run `python returns.py` to check both endpoints of each interval on the first three pairs, under both starting rules. The explorer computes the current outcome by direct walk counting and distance refinement, independently of its predicted table.

We thank Lin for a particularly close precedent for the four-branch arrangement. [Lin, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) pairs copies as $AA,BB$ versus $AB,AB$ and proves exact doubling of the first distinguishing sample size for rooted leaf-distance data. The shared idea is that one must detect the pairing. The proof here needs two additional facts. The first diagonal discrepancy can be tracked inside a larger tree, and the number of further distance updates can be bounded from both sides for each cutoff.

The experiment isolates the value of a finite initial feature on a fixed family. [Zhang et al.](https://arxiv.org/pdf/2301.09505#page=7) define the distance update. [Ma et al.](https://proceedings.mlr.press/v202/ma23c/ma23c.pdf#page=3) use powers of a transition matrix in relative random-walk encodings and discuss diagonal node features. [Gai et al.](https://arxiv.org/pdf/2503.00485#page=6) give separations by spectral refinement depth and examples needing linearly many rounds on unrestricted graphs. See the [separate tree bound](logarithmic.md) for the worst-case comparison. These results concern related update rules and expressiveness questions. I did not find an exact two-parameter cutoff on the same trees in these sources. This theorem concerns exact combinatorial colors and supplies no running-time or training guarantee.
