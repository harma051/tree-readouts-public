# Has the question on page 131 already been answered?

**Priority audit through 12 December 2026.** I found no later source explicitly presenting a pair of trees that satisfies both requirements on page 131. I also found no earlier minimum-order classification for the joint condition. The available record does **not** establish that the question remained open until now. The construction uses classical tools, and one particularly relevant later problem statement was only partly accessible.

## What the book says

We are especially grateful to the authors for placing a concrete example beside the precise extra requirement. That comparison made it possible to test both conditions under the same vertex correspondence.

In [Cvetković, Rowlinson and Simić, *An Introduction to the Theory of Graph Spectra*, chapter 4](https://doi.org/10.1017/CBO9780511801518.005), the [paragraph beneath Fig. 4.12 on p. 131](https://ndl.ethernet.edu.et/bitstream/123456789/77279/1/31.pdf#page=144) describes a gap in the authors' knowledge. They ask in effect for one vertex correspondence preserving both cospectrality on deletion and the list of degrees at the neighbors. It is a statement of what they knew at publication, without a numbered conjecture or a claim that no such pairs exist.

The preceding figure already gives trees with the same eigenvalues and angles. Its displayed correspondence can change a vertex's neighbor-degree list. The following sentence defines the local list, which is stronger than the global degree sequence. The 19-vertex example from later comparisons fails even when the correspondence is optimized over all matches.

For a fixed full spectrum the following vertex data are equivalent. They are the vertex-deleted characteristic polynomial, all closed-walk counts, and the squared lengths of the projections onto the distinct eigenspaces. Indeed,

$$
\frac{\chi_{G-v}(z)}{\chi_G(z)}
=((zI-A)^{-1})_{vv}
=\sum_{\lambda}\frac{(E_\lambda)_{vv}}{z-\lambda}
=\sum_{k\ge0}\frac{(A^k)_{vv}}{z^{k+1}}.
$$

This identity supplies the alternate search terminology. A list of the degrees at the neighbors is equivalent to the rooted radius-two ball **on trees**. A polynomial deck by itself forgets how the two kinds of data are paired.

## What I checked

| Record | Relevance to the specific question |
|---|---|
| [Cvetković (1988), *Constructing trees with given eigenvalues and angles*](https://doi.org/10.1016/0024-3795(88)90002-X) and [Stevanović and Brankov (2006), pp. 20–21](https://doiserbia.nb.rs/img/doi/0350-1302/2006/0350-13020693019S.pdf#page=2) | The older construction and the almost-all-trees conclusion about spectra and angles predate the book. The 1988 paper was traced via later accounts and bibliographic records. |
| [Fürer (2010), *On the power of combinatorial and spectral invariants*](https://doi.org/10.1016/j.laa.2009.07.019) | Considers extra data involving projections of pairs of basis vectors. A theorem about arbitrary graphs is insufficient unless it gives the required examples among trees. |
| [Arvind, Fuhlbrück, Köbler and Verbitsky, STACS 2024, §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.6/LIPIcs.STACS.2024.6.pdf#page=13) | Explicitly recalls the only equal-eigenvalue-and-angle tree pair through order 20 and shows a stronger spectral invariant separates it. Our exact check separately tests the book's degree-list condition. |
| [Fuhlbrück et al. (2024), §2](https://arxiv.org/pdf/2409.03690#page=6) | Gives the classical Harary–Palmer seed and results about individual ambiguous vertices and vertex pairs within a tree. Their attached-limb arguments make an all-vertex extension plausible. I did not find the 21-vertex answer or the exact deletion threshold stated there. |
| [Stevanović's contribution to the 2025 research-problems collection](https://doi.org/10.1016/j.dam.2025.02.037) | The section on cospectral graphs with cospectral decks is a particularly important unresolved lead for priority. The publicly indexed opening discusses the polynomial reconstruction problem. I could not verify all of the section from the accessible excerpts. The [2024 conference booklet, p. 4](https://www.mi.sanu.ac.rs/cseecdma2024/book-web.pdf#page=4) credits a design of a smallest pair of graphs, without the additional tree and local-degree requirements in that caption. |
| [Lv et al., *The spectral reconstruction problem revisited* (2026), introduction](https://www.sciencedirect.com/science/article/pii/S0024379525003933) | Uses *hyper-cospectral* for the ordinary spectrum-and-deck collision. Also reports the search through order 20. Its accessible text concerns controllability, characteristic factors and complements. I could not verify every worked example in the full article. |
| [Wang, Wen and Guo, Theorem 3 (2025)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) and [Wang and Wu (2026)](https://arxiv.org/abs/2512.12599) | Orthogonal conjugacy and rank-one updates have established characterizations. The further construction here supplies entire multisets of marked configurations and exact separation at the next deletion size. |
| [Removal-cospectral sets, discussion of Godsil's criterion](https://researchnow-admin.flinders.edu.au/ws/portalfiles/portal/32746526/Haythorp_Constructing_AM2020.pdf#page=4) | Matching the spectra after every subdeletion of a specified set is a recognized concept. The simultaneous walk-count formulation has precedent. Asking for a bijection on **all** sets of a given size and the first size at which even the unmarked decks differ is more specific. |

The polynomial reconstruction problem asks whether the one-deletion polynomial deck determines the **full characteristic polynomial**. Our trees already agree on that polynomial. They do not refute that conjecture. They also do not have identical decks of actual vertex-deleted graphs.

## The closest precedent for the new construction

[Clifton et al., *Decks of rooted binary trees*](https://arxiv.org/abs/2311.02255) study smaller subtrees obtained by sampling leaves and suppressing paths. [Fangyuan Lin, *What random subtree lengths reveal about trees*, submitted 1 December 2026, Appendix B.2, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30), uses exactly the equal-size four-position rearrangement. Lin explains why two copies must receive enough sampled leaves before their pairing can be detected. Appendix B.3 treats the first difference of multidecks of induced leaf subtrees. The doubling idea and square-root scale therefore have a close precedent.

The [new theorem](threshold.md) permits arbitrary vertex marks, matches entire orthogonal responses, uses unequal child thresholds for nonpowers of two, and detects the **ordinary vertex-deletion polynomial multiset** with a sum of squared determinants modulo five. A difference of sampled leaf distances alone would not establish that final assertion. I did not locate that spectral assertion in these sources. Of the results here, that exact threshold looks most promising as a research contribution.

## Search coverage and limitations

I checked the quoted book text, the terms eigenvalues and angles, angle matrices, degree sequences of vertices, degree lists of neighbors, walk equivalence, spectral reconstruction, hyper-cospectrality, polynomial decks, removal-cospectral sets, multi-root perturbations, deletion of several vertices, tree multidecks and metric sampling. I queried public web and scholarly indexes, then searched OpenAlex forward citations of the 1988 article, the book chapter, the 2006 paper, the 2025 problem collection and the 2025 rooted-cospectrality article. The [1988 article citation query](https://api.openalex.org/works?filter=cites:W2017344556&select=id,title,doi) is what surfaced the 2025 problem collection.

OpenAlex citations are incomplete, and citations to the whole book need not link to the chapter. Negative keyword results are weak evidence for a small construction that could occur as an unlabeled figure, exercise or corollary. The most useful outstanding priority checks are the complete Stevanović section, the full Lv et al. examples and direct expert knowledge. No authors were contacted.
