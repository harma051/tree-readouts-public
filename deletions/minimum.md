# The minimum order is 21

[The literature question](literature.md) · [Arbitrary numbers of deletions](threshold.md)

We thank Cvetković, Rowlinson and Simić for drawing attention to this example in [§4.3, p. 131](https://ndl.ethernet.edu.et/bitstream/123456789/77279/1/31.pdf#page=144). Their account records what was known to them at publication. We ask for nonisomorphic trees $G,H$ with equal adjacency characteristic polynomials and a single bijection $f$ of their vertices such that, for every $v$,

* $\chi_{G-v}=\chi_{H-f(v)}$, and
* the multisets of the degrees of the neighbors of $v$ and $f(v)$ agree, with degrees taken **before** deletion.

**Computational result.** Among unlabeled simple trees, the minimum order is 21. At this order there are exactly two unordered pairs meeting both conditions. Their maximum degrees are three and four. For the subcubic pair, [Witness.lean](Witness.lean) verifies the polynomial identities, the local lists and nonisomorphism without enumeration. Minimality and the count are computer-assisted.

## The subcubic pair

[Explore all 21 vertex matches offline](example.html)

Use the same 21 vertex names in both trees. Start with three disjoint components.

| Part | Edges, in path notation | Attachment |
|---|---|---|
| Core $C$ | $4-3-2-1-0-5-6-7$, plus $5-8$ | sites 1 and 6 |
| $U$ | $12-11-10-9-13-14-15$ | root 9 |
| $V$ | $17-16-18-19$, plus $18-20$ | root 16 |

Add edges $1-9,6-16$ in the first tree and $1-16,6-9$ in the second. The **identity** on the vertex names works. In both trees the four attachment endpoints have degree three. Every vertex retains its neighbor-degree list.

### Proof of the spectra

Write $p_R=\chi_R$ and $r_R=\chi_{R-o}/\chi_R$ for a rooted branch $R$ at root $o$, with spectral variable $z$. Adding a root above several branches gives $r=1/(z-\sum_i r_i)$ by the Schur complement. For a leaf $L$, a three-vertex path rooted at an end $P$ and the same path rooted at its middle $S$,

$$
r_L=1/z,\qquad r_P=(z^2-1)/(z(z^2-2)),\qquad r_S=z/(z^2-2).
$$

Hence $2r_P=r_L+r_S$, so $r_U=r_V$. The two sites of the core are cospectral. Indeed both deletions have polynomial $z^2(z^2-2)(z^4-4z^2+2)$, readily obtained by the leaf recurrence $\chi_T=z\chi_{T-v}-\chi_{T-v-w}$ for a leaf $v$ at $w$. We owe the core to Schwenk's classical nine-vertex tree. We thank the authors of [*Cospectral vertices, walk-regular planar graphs and the echolocation problem*](https://www.sciencedirect.com/science/article/pii/S0001870825005249) for documenting the history of this example.

For branches with responses $s,t$, the polynomial of the joined tree is the product of their full polynomials times

$$
\chi_C-s\chi_{C-1}-t\chi_{C-6}+st\chi_{C-\{1,6\}}.
$$

This follows by eliminating the two branch blocks and expanding in the two modified diagonal entries. All identities take place in rational functions, so no assumption about avoiding a shared eigenvalue is needed.

* In the full tree, or after deleting a core vertex, the responses are equal. Swapping them has no effect. For a deleted site omit its response term, keeping the detached branch's polynomial as a factor.
* After deleting a vertex of either branch the responses may differ. The core stays intact, so the displayed expression is symmetric in the two responses. The factor for the damaged branch is its remaining forest polynomial. If its attachment root was deleted, use response zero.

This proves all 22 polynomial equalities. Independently, [check.py](check.py) computes them over the integers. The common full polynomial is

$$
z^{21}-20z^{19}+165z^{17}-731z^{15}+1898z^{13}-2956z^{11}
+2712z^9-1380z^7+344z^5-32z^3.
$$

### Proof of nonisomorphism

Start all vertices at one and replace each value by the sum at its neighbors, simultaneously, five times. The resulting multisets are

~~~
G   13 13 13 25 25 31 31 32 35 36 38 51 51 53 62 75 78 87 88 88 97
H   13 13 13 25 25 31 31 32 35 38 40 49 49 51 64 73 78 87 88 90 97
~~~

Isomorphisms preserve these multisets. Thus the pair separates the book's condition from equality of starting-walk counts. The larger construction adds that equality.

## The other minimum pair

A compact description uses the same $P,S,L$ as above. Start with a four-vertex path $a-b-c-d$. At each endpoint attach three disjoint branches by one edge per root.

| Tree | At $a$ | At $d$ | One extra leaf |
|---|---|---|---|
| First | $L,S,S$ | $P,P,P$ | at $c$ |
| Second | $L,S,P$ | $S,P,P$ | at $b$ |

The maximum degree is four. Here the two internal path vertices are paired in reverse and the endpoints in place. Pair like branches by rooted isomorphism, allowing a branch to change endpoints. The integer check matches the joint signatures directly. This is the pair with key 456794263568438151 in [the candidate file](candidates.txt).

## How the exhaustive computation works

1. [Census.cs](Census.cs) constructs rooted tree types through order ten, each as a root above a sorted multiset of smaller rooted types. A tree with a unique centroid is represented once by its sorted branches of size strictly less than half its order. A tree with two centroids is represented once by an unordered pair of equal-sized rooted halves. This exhausts all unrooted trees through order 21. The centroid characterization follows by moving toward any component containing more than half the vertices until none remains. An exactly half-sized branch gives the second centroid. Distinct sorted representations have distinct rooted types.
2. For every tree the program evaluates its characteristic polynomial and every single-deletion polynomial at 17081989 modulo 2147483647. It uses the same determinant expansion in two passes, combining all incident components except the one across the edge being traversed. It forms an order-independent fingerprint by summing mixed deletion values and including the full value. Exact matches must survive. Hash collisions can only create extra candidates. All members of each repeated bucket are retained.
3. [check.py](check.py) decodes the candidates and compares all pairs in each repeated bucket. It checks exact integer polynomials, rooted tree codes for nonisomorphism and the multiset of **joint** signatures $(\chi_{T-v},\mathrm{neighborDegrees}(v))$. Comparing the two lists separately would be insufficient.

The program counted 3,490,529 nonempty unlabeled trees. Per-order totals agree with [OEIS A000055](https://oeis.org/A000055).

| Order | Trees | Pairs with equal full and deletion spectra | Also matching neighbor lists |
|---:|---:|---:|---:|
| 1–18 | 205,004 | 0 | 0 |
| 19 | 317,955 | 1 | 0 |
| 20 | 823,065 | 0 | 0 |
| 21 | 2,144,505 | 3 | 2 |

The published comparison through order 20 is an external check on the lower bound. See [Arvind et al., §6, p. 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.6/LIPIcs.STACS.2024.6.pdf#page=13) and [Lv et al., introduction](https://doi.org/10.1016/j.laa.2025.09.020). No claim about the first historical discoverer follows from the enumeration.
