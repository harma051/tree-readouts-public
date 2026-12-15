# What we owe to earlier work

[Overview](../README.md) · [Proof index](../deletions/README.md#formal-statements)

We are deeply grateful to the researchers whose examples, definitions and questions made this work possible. In particular, a drawing in a mathematical chemistry paper changed our understanding of the history. We explain that correction first so readers can check it directly.

## Two questions about the same 18 vertices

We thank Randić for the question of how much a table of distances tells us about a tree, and Slater for the examples that revealed the limits of that information. [Dulio and Pannone, §1](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=2) explain the history and bring together terminology from graph theory and chemistry.

**Is 18 the minimum?** Yes. [Quintas and Slater, Fig. 2.1](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=4) give the diameter-five example. We thank them for [Problem (2), p. 83](https://match.pmf.kg.ac.rs/electronic_versions/Match12/match12_75-86.pdf#page=9), which asks about a range of cycle counts. Our [lower bound](../deletions/UniformBound.lean) confirms the value 18 for the tree case only.

**Is there just one smallest pair?** No. We are particularly grateful to Mircea V. Diudea, Ovidiu M. Minailiuc, Gabriel Katona and Ivan Gutman for [Fig. 2(a), graphs 2 and 3](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=8). Their 1997 drawings give the other pair, of diameter seven. They [credit Ivanciuc](https://match.pmf.kg.ac.rs/electronic_versions/Match35/match35_129-143.pdf#page=7) and cite [Ivanciuc, Balaban and Balaban (1993)](https://doi.org/10.1007/BF01164452). We checked the 1997 drawings. The 1993 attribution is indirect.

We thank [Dulio and Pannone, p. 60](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/138/117/503#page=2) for carefully distinguishing paths ending at a vertex from paths passing through it. They report a uniqueness conjecture for the endpoint table, attributing it to Slater. We could verify their wording. We could not check the exact wording of [Slater's 1982 article](https://doi.org/10.1002/jgt.3190060111) in full. The two published pairs already contradict the reported conjecture. This leaves the through-path results untouched.

Our earlier account missed the chemistry precedent. We withdraw any suggestion that we discovered the second pair or first observed nonuniqueness. [Check both vertex maps](../deletions/eighteen.py) or read [how the proof rules out a third pair](../deletions/eighteen.md#why-only-two).

## What the main theorems add

### From a distance table to many rounds

* We thank [Mowshowitz and Dehmer, §4, Fig. 3](https://www.mdpi.com/1099-4300/17/3/1054) for the ten-vertex minimum for equal Hosoya profiles in different orbits. Their example helps distinguish equality of local data from genuine symmetry. Here we [classify the two smallest trees](../deletions/unique.md#the-two-smallest-single-trees) and [prescribe the distance between the vertices](../deletions/spacing.md).
* [Zhang and colleagues, Eq. 4 and Thm. 4.1](https://arxiv.org/pdf/2301.09505#page=7) give the shortest-path refinement rule and a structural result on bridges. We are grateful for the precise rule that lets us ask a finite-round question. We [minimize the order at each round](../deletions/exact-rounds.md) and [classify equality](../deletions/unique.md).
* The spectral hierarchy of [Arvind and colleagues](https://arxiv.org/pdf/2310.04391#page=4) and depth results of [Gai and colleagues](https://arxiv.org/pdf/2503.00485#page=6) make it possible to compare these tests carefully. Our [matching logarithmic bounds](../deletions/logarithmic.md#where-this-fits) restrict the inputs to trees. They are compatible with larger worst cases on unrestricted graphs.

### From cospectral examples to quantitative bounds

We owe much to Schwenk's rooted replacement method, [McKay's extensions](https://users.cecs.anu.edu.au/~bdm/papers/SpectralTrees.pdf) and [Wagner and Wang's simultaneous constructions](https://digitalcommons.georgiasouthern.edu/math-sci-facpubs/219/). [Graham and Lovász, discussion around Fig. 18](https://mathweb.ucsd.edu/~ronspubs/78_12_matrix_polynomials.pdf#page=24) already discuss large families. Our [distance and spectrum question](../deletions/spectrum.md) asks how close such pairs can come to the *optimal* order for a given number of distance rounds.

We especially thank [van Dam and Haemers, Lemma 1](https://jupiter.math.nycu.edu.tw/~weng/references/distance-regular%20graphs/cospec_2003.pdf#page=3) for the equivalence between spectra and closed-walk totals. Lean proves the integer walk statements. This classical equivalence supplies the translation to eigenvalues.

We are particularly grateful to [Wang and Yuan](https://combinatorialpress.com/article/jcmcc/Volume%20096/vol-096-paper%204.pdf#page=1) for studying trees in the order defined by their first unequal spectral moment. We also thank [Limeng Lin, Quanyu Tang, Kehua Wang and Wei Wang](https://arxiv.org/abs/2608.16497) for their examples agreeing on six spectra. Our [first-difference theorem](../deletions/first-difference.md) asks which spectral moment first separates trees tied after a fixed number of distance rounds. It gives both the possible indices and the absolute gap at each index under an order cap.

### From one deletion to a prescribed level

We thank [Cvetković, Rowlinson and Simić, p. 131](https://ndl.ethernet.edu.et/bitstream/123456789/77279/1/31.pdf#page=144) for singling out a particularly useful combination of deletion spectra and neighbor degrees. They describe an example they did not know at publication. Our [21-vertex witness](../deletions/Witness.lean) supplies one. Their observation is fully compatible with its existence. The [minimum and pair count](../deletions/minimum.md) rely on enumeration. See [the historical review](../deletions/literature.md) for the earlier examples and remaining source gaps.

We are particularly indebted to [Lin, Appendix B.2, Lemma B.3](https://arxiv.org/pdf/2612.02091#page=30) for a close precedent for regrouping four branches to double a sample threshold. Lin studies distances sampled at leaves. Here we delete arbitrary vertices and retain polynomials. We also thank [Najafi, Ramezanpour and Rajabpour](https://arxiv.org/pdf/2403.09874#page=7) for the broader context of sums of squared principal minors. Our specific result is [simultaneous recovery of exponentially many words at any prescribed level](../deletions/all-orders.md). The [failure on another family](../deletions/blind.md) explains why the construction matters. The [source comparison](../deletions/priority.md) also covers reconstruction, marked sets and earlier work on eigenvalues and angles.

### From walks to distances between trees

We thank [Fuhlbrück, Köbler, Verbitsky and Zhukovskii](https://arxiv.org/pdf/2409.03690#page=6) for tracing the rooted examples and walk equivalences, [Chuang and Jegelka, Definition 5](https://arxiv.org/pdf/2210.01906#page=4) for Tree Mover's Distance and [Weston, Theorem 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/41402878AE004721C7E640679C14A3C2/S0008439500014478a.pdf/on-locating-isometric-n1.pdf#page=4) for the metric dimension obstruction. The [construction](../walk-cubes/README.md) realizes an entire cube inside a single class of walk data. The [proof](../walk-cubes/proof.md) explains the passage from the discrete Lean model to the transport formulation.

## Limits of the review

A proof checks a mathematical implication. Priority requires comparing sources, including older diagrams and differently named invariants. We have left the main claims as research contributions subject to independent review. In particular, access to some articles was partial, as recorded in the [deletion review](../deletions/priority.md#search-boundaries-and-unresolved-checks) and [walk review](../walk-cubes/literature.md#search-limits). We would be grateful for earlier examples, missing references or corrections to any attribution.
