# What is distinctive about the exponential family?

Literature review, 13 December 2026. [Original family](simultaneous.md) · [Collective cancellation](collective.md) · [Earlier review of the 2009 question](literature.md)

We are grateful to the authors below for the techniques and questions that made this construction possible. The precise combination we have yet to locate elsewhere is an exponential family at every prescribed first deletion level together with a single evaluation rule recovering each word. See [the all-orders extension](all-orders.md) and [the limits of this rule](blind.md).

## The claim being checked

For each positive integer $q$ and each word length $d$, a single family has all five properties.

1. It has $2^d$ unweighted trees of the **same order** and maximum degree three, on $7+O(dq^2)$ vertices.
2. All members have identical **multisets** of forest characteristic polynomials for each deletion size $s<q$, including zero. Every vertex is eligible.
3. At exactly $q$ every pair is distinguishable. There is no change of threshold from one pair to the next.
4. The same scalar rule works at every threshold, with no vertex labels or marked correspondences as input. Use $F_q(T)=\sum_{|S|=q}\det(2I-A_{T-S})^2$ over the integers.
5. For given $q,d$, this scalar is an affine function of the input word read in base 16, with nonzero slope when $d>0$.

The size statement concerns a sequence of orders for each fixed $q$. Reading the word presumes knowledge of the construction parameters and calibration. An integer can carry many bits. The decoder gives a natural polynomial statistic with a proved formula, with no claim of constant storage or of identifying a general tree.

## Closest results and their limits

| Source and location | What was already available | Relation to the decoder |
|---|---|---|
| Schwenk (1973), *Almost all trees are cospectral*, and [Graham & Lovász (1978), discussion by Fig. 18 and references 13 and 15](https://mathweb.ucsd.edu/~ronspubs/78_12_matrix_polynomials.pdf#page=24) | Rooted limb replacement and large cospectral classes are classical. The latter paper explicitly discusses exponential multiplicity and distinguishes adjacency and distance matrices. | We build on this abundance by asking for pairwise separation at a prescribed next deletion level. |
| [McKay (1977), §4, Theorem 4.2](https://users.cecs.anu.edu.au/~bdm/papers/SpectralTrees.pdf) and [Wagner & Wang (2014), Theorem 3.1 and Remark 3](https://math.sun.ac.za/swagner/indistinguishable.pdf) | Replacement can preserve several invariants at once and can tolerate substantial freedom in the attached graph. | The issue is strict separation of every pair by one specified deletion statistic. Counting independent limb substitutions alone cannot certify it. |
| [Cvetković (1988)](https://doi.org/10.1016/0024-3795(88)90002-X), reported in [Stevanović & Brankov (2006), pp. 20–21](https://draganstevanovic.wordpress.com/wp-content/uploads/2012/09/eatrees-published.pdf#page=2) | Almost all trees have a mate with the same eigenvalues and angles. With the full spectrum fixed, angle data at a vertex are equivalent to its deletion polynomial, by the diagonal resolvent identity. | This is a genuine antecedent for agreement below $q=2$. I have not verified the full 1988 paper for additional claims. |
| [Arvind, Fuhlbrück, Köbler & Verbitsky (2024), §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.6/LIPIcs.STACS.2024.6.pdf#page=13) and [Lv et al. (2026), introduction](https://www.sciencedirect.com/science/article/pii/S0024379525003933) | Concrete trees sharing eigenvalues and angles, comparison with stronger invariants and a spectral reconstruction problem involving the whole graph and its one-vertex deletions. The latter literature uses *hyper-cospectral*. | These are close comparisons at one deletion. The decoder theorem compares entire deletion levels and growth with $q$. The Lv article was only partially accessible. |
| [Stevanović, 2025 research-problem collection](https://www.sciencedirect.com/science/article/abs/pii/S0166218X25001131) and [conference booklet, p. 4](https://www.mi.sanu.ac.rs/cseecdma2024/book-web.pdf#page=4) | An explicit problem section concerns cospectral graphs with cospectral decks. The booklet describes a small graph pair. | The complete problem text remains an important priority check. The visible material does not establish an exact hierarchy or decoder. |
| [Li, Shi & Trinks, §2](https://ijc.or.id/index.php/ejgta/article/download/103/32#page=2) and [the 50-year polynomial reconstruction survey](https://www.sciencedirect.com/science/article/abs/pii/S0012365X23000353) | Polynomial decks, derivative identities and reconstruction of polynomials. In forests the matching-polynomial formulation is especially relevant. | Reconstructing the full polynomial is a different target from reconstructing a tree or identifying a word among trees already known to have that polynomial. Our examples all have the same full polynomial, in keeping with polynomial reconstruction. |
| [Haythorpe & Newcombe, Definition 1.1 and discussion of Godsil's criterion](https://researchnow-admin.flinders.edu.au/ws/portalfiles/portal/32746526/Haythorp_Constructing_AM2020.pdf#page=4) | Removal-cospectral sets match every subdeletion of a chosen marked set. | Our deck records one unlabeled multiset per size. The separate [marked result](experiments.md) allows a correspondence to depend on the chosen set. A global vertex correspondence matching all two-deletions would recover adjacency. |
| [Clifton et al., §3](https://arxiv.org/pdf/2311.02255#page=4) and [Lin, Appendix B.2, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) | Lin's four-position switch **already gives exact doubling of the first distinguishing sample size** for rooted leaf-distance samples. Its square-root scale is particularly close. | This is the closest structural precedent. Its observations concern sampled leaves and distances. Our construction uses arbitrary deleted vertices, determinant-valued observations, many words and a common decoder. We especially thank Lin for the precise threshold comparison. |
| [Najafi, Ramezanpour & Rajabpour, §§II–III](https://arxiv.org/pdf/2403.09874#page=3) and [the 2011 MathOverflow question on principal minors](https://mathoverflow.net/questions/61254/sum-of-squares-of-determinants-of-principal-minors) | Sums of squared principal minors and sums of higher powers have independent histories. | $F_q$ selects order $N-q$ principal minors of $2I-A$. It is a fixed-size part of a known type of statistic. The claim worth testing is its exact decoding action on this family. |
| [Radcliffe & Scott, Definition 6 and Lemma 1](https://math.unl.edu/faculty/Radcliffe/Group.pdf) and [Pebody (2016), §1](https://arxiv.org/pdf/1607.05675#page=1) | Counting subset types up to a group action is an established reconstruction technique. | This directly anticipates the language of our [16-slot calculation](collective.md). The added step is converting a matched inventory of small subpatterns into exact spectral thresholds and certifying separation. |

## Stronger comparisons for the all-orders extension

[All orders](all-orders.md) adds a uniform slope and matched experiments. [Dalfó, van Dam & Fiol, §2, Theorem 2.2 and following paragraph](https://arxiv.org/pdf/1202.3313#page=4) review Schwenk's removal-cospectral sets and Godsil's reduction to subdeletions of at most two vertices within a *specified correspondence*. Walk data on marked vertices have classical links to these deletion identities. The quantifier to watch is the existence of a bijection of all small marked sets across the family. The correspondence may depend on the set.

[Wang, Wen & Guo (2025), Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/#page=2) characterize generalized cospectrality of rooted graphs by a regular orthogonal similarity fixing the indicated coordinate. That is important prior art for one marked vertex. Our experiment theorem certifies integer identities in the recursive model. Its construction works at arbitrary thresholds and with multiple marks. The extension to every large order is a short fixed-point calculation at 2, so I would present it as a strengthening of the main theorem.

## How much is a straightforward consequence?

There is a substantial difference between *having many choices* and *proving that all choices remain visible at a given level*. Decorating a host with interchangeable limbs is an obvious way to search for large families. It can also identify different words by an automorphism of the host. Even on a host with no such symmetry, a multiset or a sum can discard the position of a change. The transfer identity and nonzero multiplier explain why every position remains recoverable.

Two cautionary cases matter.

* At $q=1$ the common invariant is just the spectrum. This is where the abundance claim has the most prior art.
* At $q=2$ the lower agreement is classical angle data. A meaningful comparison needs to ask whether one source also supplies exponentially many **pairwise different two-decks** and a common score recovering the position of every choice.

The more compelling scope is the single construction and proof for **all** positive $q$ with explicit dependence on $q$. The practical size is a limitation. No general lower bound matches the vertex cost per bit. The new two-message example is also larger than separately storing some simpler codes. Its interest is that both distinctions arise from correlations among the same positions.

## Search boundaries and unresolved checks

I searched web indexes and the arXiv literature index, followed references in the accessible papers and inspected the cited definitions and arguments. Search families included spectral reconstruction, polynomial and matching-polynomial decks, hyper-cospectral graphs, eigenvalues and angles, removal-cospectral sets, higher-order and $k$-vertex deletions, principal-minor power sums, limb replacement, binary tree multidecks and reconstruction under group actions. I looked separately for exponential class size, a common first distinguishing level and a numerical decoder. The review includes recent preprints and older papers cited by later authors. It is not a systematic review of subscription databases.

The complete 1988 article, the 2025 problem section and the full 2026 Lv et al. article are the most consequential unresolved checks. Some publisher pages yielded only indexed excerpts. Neither an unsuccessful keyword search nor a Lean proof establishes priority. No authors were contacted.
