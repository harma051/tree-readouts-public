# Exactly two smallest pairs with equal distance tables

For a vertex $x$, count the vertices at distance one, two, three and so on. Sort the resulting rows over all vertices. This is the **distance degree sequence** of the tree, also called its Randić table. It is exactly what one uniform round of distance refinement records. Each path here **ends** at the named vertex. Counting all paths passing through it is a different problem.

**Both pairs in the figure were already in print by 1997.** We are grateful to [Quintas and Slater, Fig. 2.1](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=4) for the diameter-five pair and to [Diudea and colleagues, Fig. 2(a), graphs 2 and 3](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=8) for the diameter-seven pair. Their drawings let us compare the examples across two different literatures.

**The classification here is that these two pairs exhaust the minimum**, up to relabeling and exchanging the two trees. No smaller pair exists. At [two or more rounds](unique.md), the corresponding list has just one entry.

![Four trees in two rows. The upper row has diameter five, the lower row diameter seven.](eighteen.svg)

In each row the two trees have the same distance table but are nonisomorphic. Trees in different rows cannot be isomorphic because their diameters differ. [Eighteen.lean](Eighteen.lean) proves all six nonisomorphism comparisons. The two rows have different tables. The degree-four example is specific to the first round. For two or more rounds, [attaining the unrestricted minimum requires degree at least five](quarters.md).

## How to see the difference

The red vertices are the two vertices of maximum degree. Count their neighbors of degree two. This statistic is visible in the second round because degrees are already known in the first.

| Pair | Maximum degree | Left tree | Right tree |
|---|---:|---|---|
| Diameter five | 5 | 0 and 4 | 2 and 2 |
| Diameter seven | 4 | 2 and 2 | 0 and 4 |

For the diameter-seven pair, here is the entire shared table in compressed form. Each row sums to 17. The first column gives the number of vertices with that row.

| Copies | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 2 | 4 | 5 | 3 |
| 3 | 1 | 1 | 3 | 3 | 2 | 4 | 3 |
| 2 | 1 | 2 | 3 | 2 | 2 | 4 | 3 |
| 2 | 1 | 3 | 4 | 2 | 4 | 3 | 0 |
| 1 | 2 | 1 | 2 | 4 | 5 | 3 | 0 |
| 3 | 2 | 3 | 3 | 2 | 4 | 3 | 0 |
| 1 | 2 | 3 | 4 | 5 | 3 | 0 | 0 |
| 1 | 2 | 5 | 7 | 3 | 0 | 0 | 0 |
| 1 | 3 | 3 | 2 | 2 | 4 | 3 | 0 |
| 1 | 3 | 5 | 6 | 3 | 0 | 0 | 0 |
| 2 | 4 | 4 | 2 | 4 | 3 | 0 | 0 |

## What is proved

[RowCode.lean](RowCode.lean) turns equality of sorted distance lists into the required bijections. It proves that a match in round two must preserve degree and the number of neighbors of degree two. [Examples.twoPairs](Eighteen.lean) verifies the two pairs by kernel reduction and applies these facts. No external graph generator or numerical computation is assumed.

[Tree.exactUniform](UniformBound.lean) at $r=1$ proves that **18 is the minimum**. Thus both pairs are smallest. The [proof](uniform.md) checks small rooted branches in the Lean kernel and proves that they cover every possible smaller collision.

[Tree.exactlyTwo](TwoTables.lean) proves **exhaustion**. [Tree.onlyFive](TwoTables.lean) proves that if the initial color is eccentricity, every minimum pair is isomorphic to the diameter-five pair. This pair survives the stronger start by the [general construction](Thresholds.lean) and uniqueness. The diameter-seven example has maximum degree four, which would [require 20 vertices](degrees.md) with the stronger start.

### Why only two?

1. [The centers](MinimumCenters.lean) of a minimum example form an edge. Cutting it gives two rooted halves. The center rows determine the multiset of half orders, and each matched pair of halves has equal counts at each depth. An entire half cannot have an identical inventory across trees. That would give [a shared second-round color](CommonPart.lean), impossible at the minimum.
2. A changed half has at least five vertices. Put the smaller half first. The possible splits are $5+13$, $6+12$, $7+11$, $8+10$ and $9+9$. The [branch records](uniform.md#the-18-vertex-bottleneck) turn each change into a loss and gain of rows. The two changes must cancel exactly.
3. [CentralCases](CentralCases.lean) excludes the first three splits by finding rows that change in the smaller half and cannot occur in the larger one. For $8+10$, [EdgeTen](EdgeTen.lean) uses six explicit rows to narrow the ten-vertex candidates. For $9+9$, [EdgeNine](EdgeNine.lean) groups changes by a necessary score equality. The Lean kernel verifies every elimination. [CentralForm](CentralForm.lean) orders the two halves, and [TwoTables](TwoTables.lean) leaves one unordered pair of record patterns for each surviving split.
4. Why does a record determine the shape here? [SmallShape](SmallShape.lean) recovers a root's child profiles and their combined records. If matching child records leaves a nonempty discrepancy, the earlier forest bound requires at least 18 vertices **among the children and their descendants**. The root has already used one vertex. Recursing therefore recovers the full rooted shape. [TwoTables](TwoTables.lean) turns the two patterns into an upper bound of two isomorphism classes of pairs. The two explicit witnesses attain it.

For a separate computational check, `python eighteen.py --census` uses NetworkX to enumerate unlabeled trees of orders 2 through 18. On the run for this project, no table repeated through 17. At 18 the run returned 123,867 trees and two repeated tables, each with multiplicity two. The Lean proof is independent of the enumeration and its generator.

For the next order, [there is just one pair on 19 vertices](unique.md#one-more-vertex). The [degree-limited classification](degrees.md#which-orders-are-possible) gives a single pair on 18 vertices at maximum degree four and a single smallest pair on 20 vertices at maximum degree three.

## History and priority

* [Quintas and Slater (1981), pp. 78–79](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=4) show the diameter-five pair in Figure 2.1. They report a lower bound of 15 for trees of maximum degree four and an upper bound of 18 for unrestricted trees. On [p. 83, Problem (2)](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=9) they ask whether a bound indexed by the number of independent cycles is exact. For zero cycles the proposed value is 18. The path degree sequence counts paths with the specified vertex as an endpoint, so on trees this is exactly our problem. The proof here confirms this tree case. The other cycle counts are outside its scope. [Huilgol (2014)](https://doi.org/10.1155/2014/358792) reviews the older bounds.

* [Slater (1982)](https://doi.org/10.1002/jgt.3190060111) gives counterexamples to the proposed completeness of the distance table. The uniqueness wording above comes from the 2005 paper. I could check the abstract of the 1982 paper, not its full wording.
* [Skorobogatov and Dobrynin (1988), Figure 3b](https://match.pmf.kg.ac.rs/electronic_versions/Match23/match23_105-151.pdf#page=10) draw the diameter-five pair. Their [discussion on pp. 122–123](https://match.pmf.kg.ac.rs/electronic_versions/Match23/match23_105-151.pdf#page=18) points to [reference 5](https://match.pmf.kg.ac.rs/electronic_versions/Match23/match23_105-151.pdf#page=45), a 1976 paper by А. О. Кац. This is a secondary attribution. I did not obtain the 1976 original.
* [MATCH 70 (2013), Figure 3 and Table 6](https://match.pmf.kg.ac.rs/electronic_versions/Match70/n1/match70n1_239-258.pdf#page=11) also discuss the diameter-five example, calling it the smallest pair. That wording alone does not assert uniqueness.
### How the two accounts fit together

We thank [Dulio and Pannone, p. 60](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=2) for spelling out the distinction between endpoint and through-path counts and for recording the **unique smallest pair** conjecture they attribute to Slater. It concerns the endpoint table in their Figure 1. The two published examples have different diameters, so that uniqueness statement fails. The **minimum order** of 18 holds. These conclusions concern separate assertions. They leave the authors’ constructions for through-path tables intact.

We owe the correction to Mircea V. Diudea, Ovidiu M. Minailiuc, Gabriel Katona and Ivan Gutman, whose detailed chemical drawings appear in [*Szeged Matrices and Related Numbers*, pp. 135–136](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=7). Diudea and colleagues credit Ivanciuc and point to [reference 20](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=15), [Ivanciuc, Balaban and Balaban (1993)](https://doi.org/10.1007/BF01164452). We verified the 1997 diagrams directly. We have not verified the figures in the 1993 original. Our earlier search missed this precedent, and we withdraw any suggestion of priority for the second example or for observing nonuniqueness.

**Check the identification.** In each drawing, number the eight vertices of the bottom zigzag from 0 to 7, left to right. Count each bend, junction and endpoint. [The transcription and explicit vertex maps](eighteen.py) match graph 2 to our lower right and graph 3 to our lower left. Run `python eighteen.py` here to check both bijections, all 17 edges per tree and equality of the full row multisets. The published totals by distance alone would be insufficient for the last check.

Run `python eighteen.py` for the small independent test or add `--draw` to regenerate the diagram.
