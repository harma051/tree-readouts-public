# Four trees and two counts

[Project overview](../README.md) · [Switch construction](proof.md) · [Verification](verification.md)

This is a warm-up for the [walk-equivalent cubes](../walk-cubes/README.md). Here the totals agree for a finite time while the lists at individual vertices change. In the later construction even the lists agree forever, so we need a different way to measure the change.

Put a 1 on every vertex. In each round, replace every number with the sum of its neighbors’ previous numbers. After five rounds, each vertex holds the number of five-step walks starting there. A walk may retrace an edge.

Here are four trees with 112 vertices each. At round five, 108 scores stay fixed. Two independent switches control the remaining four.

| Tree | First pair | Second pair | Total over all vertices | Counts of 85 and 89 |
| :--- | :---: | :---: | ---: | :---: |
| `00` | 85, 85 | 89, 89 | 6,418 | (2, 4) |
| `01` | 85, 85 | 88, 90 | 6,418 | (2, 2) |
| `10` | 84, 86 | 89, 89 | 6,418 | (0, 4) |
| `11` | 84, 86 | 88, 90 | 6,418 | (0, 2) |

The outer circles below show round-four scores. Each dark center adds the two scores connected to it. The crossing is just two edges passing over each other.

![Crossed connections give 85 and 85. Matching like scores gives 84 and 86. Both pairs sum to 170.](switch.svg)

To compare two trees, sort all 112 scores and add the absolute differences between corresponding entries. Flipping one switch costs $|85-84|+|85-86|=2$. Flipping both costs 4. The four trees form a square in this distance.

A **readout** summarizes all the vertex scores. Here it simply counts how often 85 and 89 occur, including every vertex in the tree. Two background vertices also score 89, so they add the same offset to every row. The last column preserves all six distances exactly, with no vertex labels or knowledge of the switch locations.

From the repository root, run both examples with Python 3.10 or later. They use only the standard library.

```sh
python demo.py
python demo.py --compact
```

## The result in every dimension

For every positive integer $d$, we construct $2^d$ pairwise nonisomorphic trees of the same size, one per binary word of length $d$. Each tree has maximum degree three and at most $52d^2$ vertices.

At a chosen round $t=O(\log(d+1))$, write $S_t(u)$ for the sorted scores of the tree indexed by $u$. Then

$$
\lVert S_t(u)-S_t(v)\rVert_1 = 2\,\mathrm{Hamming}(u,v).
$$

The Hamming distance counts the bits where the two words differ. Before round $t$, all sorted lists agree. Total walk counts stay equal through length $2t-1$. At length $2t$, the total reveals how many bits are set.

Once the cube is present, an elementary consequence is that **exactly $d$ real coordinates are necessary and sufficient** to preserve these distances with the Manhattan metric. Counting $d$ chosen scores suffices. The [lower bound](proof.md#why-fewer-coordinates-cannot-work) uses just two opposite corners and the neighbors of one corner. This concerns exact distances. A single number can still assign distinct IDs to finitely many trees.


[WalkTree.certified](../lean/Certified.lean) proves the integer construction in both layouts. The [dimension lemma](../lean/Dimension.lean) assumes explicit coordinate laws, instantiated for natural numbers. The real-coordinate application is a [short mathematical argument](proof.md#why-fewer-coordinates-cannot-work).
