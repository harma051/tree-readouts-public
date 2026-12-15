# How much of the result is new?

**Assessment as of 12 December 2026.** I found precedents for every major ingredient. I did not locate a prior theorem giving the exact scaled Hamming metric at the first separating depth on subcubic trees with both entire sequences fixed at every vertex. The strongest case for a contribution is that conjunction, including the size and depth bounds. There is substantial risk of rediscovery for the spectral part alone.

We thank the authors cited below for the rooted examples, spectral identities and transport definitions that the proof uses. See also the [project acknowledgments](../docs/credits.md).

## The most informative comparison

[Chapter 4 of Cvetković, Rowlinson and Simić, *An Introduction to the Theory of Graph Spectra* (2009)](https://doi.org/10.1017/CBO9780511801518.005), [§4.3, p. 131, Fig. 4.12](https://ndl.ethernet.edu.et/bitstream/123456789/77279/1/31.pdf#page=144), describes a construction with four copies of a limb and an arbitrary exterior. It preserves eigenvalues and angles. That is close enough that the idea of switching four copies should be credited to the earlier literature. The authors also report knowing no nonisomorphic tree pair with a correspondence preserving vertex-deleted spectra and every vertex's list of neighbor degrees. This is a historical statement of knowledge. Its current open status is unverified.

Why graph angles matter here follows from the spectral resolution $A=\sum_\lambda\lambda E_\lambda$. For every vertex $v$,

$$
(A^k)_{vv}=\sum_\lambda \lambda^k(E_\lambda)_{vv},\qquad
((zI-A)^{-1})_{vv}=\frac{\chi_{G-v}(z)}{\chi_G(z)}.
$$

The diagonal projector entries are squared vertex angles. Given the spectrum, all return counts, the angle data grouped by vertex, and the corresponding vertex-deleted polynomials determine one another. Summing returns also recovers traces and hence the spectrum. The open counts instead depend on $(E_\lambda\mathbf 1)_v$. Comparing only the scalar $\mathbf 1^TA^k\mathbf 1$ loses the vertex information.

### A separate 47-vertex witness

Take one central vertex with two neighbors. Each neighbor receives two copies of the eleven-vertex tree, attached by an edge at either root $X$ or root $Y$ from the [proof](proof.md). Use the groupings $(XX,YY)$ and $(XY,XY)$. Label the four blocks so that two of them, one of each rooting, swap which neighbor they attach to. This construction stands on its own.

* All four components have size 11. Deleting the central vertex leaves two components of size 23, so it is the unique centroid. An isomorphism would have to preserve the unordered grouping of rooted limbs, which is impossible because $X$ and $Y$ have different radius-three balls.
* The switched endpoints have the same degrees in both graphs. In particular, every attachment root has degree three after attachment. The list of degrees at the neighbors of each vertex is unchanged.
* For the walk identities, either interchange the moved blocks using the orthogonal limb map, or interchange the two neighbors and the other two blocks using that map. These intertwiners have disjoint supports. For any specified vertex one of them fixes its coordinate and both fix the constant vector. Restrict that one to the remaining coordinates after deletion. The deleted graphs and their complements are cospectral as well.

[The standalone script](pair.py) independently confirms nonisomorphism, neighbor-degree equality, the first 94 pairs of moments at all 47 vertices and equality of the radius-three balls. Only two radius-four balls change. The recurrence argument in the [proof](proof.md) makes the moment test conclusive. No minimality claim is intended. Even if this exact pair has not appeared in print, replacing the limb in the earlier four-copy construction is such a short step that priority for this consequence alone is a weak claim.

## Closest work on the spectral side

| Source | What it establishes and where the comparison stops |
|---|---|
| [Stevanović and Brankov, *Some trees characterized by eigenvalues and angles* (2006), pp. 20–21 and reference 2](https://doiserbia.nb.rs/img/doi/0350-1302/2006/0350-13020693019S.pdf) | Credits Cvetković's 1988 *Constructing trees with given eigenvalues and angles* for the almost-all-trees result. Returns under a correspondence have a long history. The 1988 attribution here is via the later paper. |
| [Liu and Siemons, *Unlocking the walk matrix of a graph*](https://arxiv.org/abs/1911.00062) | The walk matrix packages the starting counts. Reconstruction under rank hypotheses does not settle collisions in this singular family. |
| [Fuhlbrück, Köbler, Verbitsky and Zhukovskii, §2 and Fig. 1](https://arxiv.org/pdf/2409.03690#page=6) | The Harary–Palmer example, strong walk equivalence and grafting are direct antecedents. Theorem 2.1 treats an ambivalent vertex across trees and a pair of vertices within a tree. Neither conclusion by itself supplies a single pairing of all vertices across trees. Their §2.4 computational check goes through order 24 for walk identifiability. |
| [Wang, Wen and Guo (2025), Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) | Rooted generalized cospectrality is equivalent to an orthogonal conjugacy fixing the root and the all-ones vector. Our two intertwiners give a choice for **each** vertex. The choice depends on the vertex. A single operator fixing every basis vector would be the identity. |
| [Lv et al., *The spectral reconstruction problem revisited* (2026)](https://doi.org/10.1016/j.laa.2025.09.020) | Uses the term *hyper-cospectral* for matching spectra and the spectra of the vertex-deleted graphs. Discusses complements under factorization hypotheses. The accessible abstract and introduction also point to an order-19 tree pair. |
| [Zhu, Theorem 1.4 and Fig. 1 (2026 preprint)](https://arxiv.org/pdf/2608.21851#page=2) and [main-factor work](https://arxiv.org/abs/2608.24137) | Generalized spectrum and the total walk sequence are important weaker benchmarks. For the displayed 17-vertex pair, the multisets of starting counts agree at lengths one and two. At length three, two vertices in the first tree have count 4 and none in the second do. |
| [Lin, Tang, Wang and Wang, *A Family of Simultaneously Cospectral Trees for Degree-Distance Matrices*](https://arxiv.org/abs/2608.16497) | Simultaneous spectral constraints on other matrices are a separate direction. They do not state the recursive assignment result here. |

### Testing concrete precedents

I reproduced the order-19 comparison separately with [prior.py](prior.py) and NetworkX 3.5. Among 317,955 unlabeled trees there was one pair with matching return profiles. It failed both refinements individually. There is no correspondence preserving returns and neighbor-degree lists, and no correspondence preserving returns and starting counts.

The enumeration filters on the characteristic polynomial of the full tree and the sorted multiset for all single-vertex deletions, evaluated at one integer modulo a prime. Matching exact return profiles imply identical filter values by the resolvent identity above. Hash collisions can only add candidates. For repeated filters the script verifies nonisomorphism by exhaustive possible root images and compares the integer moments up to length 37 exactly. The conclusion is conditional on the tree enumerator and the code, independently of the main Lean proof.

For Zhu's Figure 1, take the seven-vertex path and add the successive numbers of pendant leaves $(2,0,0,1,6,0,1)$ and $(1,0,0,1,0,6,2)$. Starting with the all-ones vector and summing neighboring entries three times gives the length-three discrepancy reported above. Thus the equality of total counts in that example does not imply the equality used here.

## Metric side and significance

[Chuang and Jegelka, Eq. (2) and Definitions 1–5](https://arxiv.org/pdf/2210.01906#page=3) fix the normalization and the convention for blanks. [Krebs and Verbitsky, Lemma 2.6](https://arxiv.org/pdf/1407.3175) give related background on recovering truncated universal covers from local refinement. Distinguishing two trees by refinement would establish a positive distance. Exact Hamming distance for every pair needs the additional signed lower bound, including when vertices can be rematched across switches.

[FSW-GNN](https://arxiv.org/abs/2410.09118) studies bi-Lipschitz representations on classes with a size bound. The [classical Euclidean cube obstruction](https://web.math.princeton.edu/~naor/mat529.pdf#page=67) gives distortion at least $\sqrt d$ on our family even in unlimited dimension. Along these sizes this is $\Omega(\sqrt{n/\log n})$. This quantifies one obstruction to uniform constants as size and depth grow. It says nothing by itself about a particular training task or fixed depth.

[Weston, Theorem 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/41402878AE004721C7E640679C14A3C2/S0008439500014478a.pdf/on-locating-isometric-n1.pdf#page=4) supplies the dimension obstruction used in the [depth argument](proof.md). Counting possible types makes the depth optimal up to an additive constant. The order lower bound in this draft assumes affine dependence of the histogram on the bits. Unrestricted size optimality remains unproved here.

## Search limits

I searched web and scholarly indexes under walk matrices, strong walk equivalence, vertex angles, spectral reconstruction, hyper-cospectrality, rooted generalized spectra, vertex-deleted complements, transport over computation trees, Hamming cubes, metric distortion and inverse Lipschitz bounds. I also checked public OpenAI math repository search results. The result above is a comparison with the material located, not an exhaustive citation index or a priority certificate. Some sources were available only as excerpts or later citations.

A previous tagged construction with an equivalent transport identity would directly change the assessment. A prior all-vertex walk collision would reduce the spectral contribution further while leaving the quantitative metric question.
