# Exact Hamming cubes with identical open and closed walk data

[Overview and reproduction](README.md) · [Generator](cube.py) · [Lean theorem](Result.lean)

## Statement

For each $d\ge 1$ there are $2^d$ finite, simple, unweighted trees $G_x$, indexed by $x\in\{0,1\}^d$, on a common vertex set. The maximum degree is three. The number of vertices is $O(d\log(d+1))$. Write $A_x$ for adjacency in this fixed indexing. For every $k\ge 0$,

$$
 A_x^k\mathbf 1=A_y^k\mathbf 1,\qquad
 \operatorname{diag}(A_x^k)=\operatorname{diag}(A_y^k).
$$

Thus their full walk matrices, all total walk counts and adjacency spectra agree. Here “open” counts include walks that happen to end where they started. Subtracting the diagonal gives the counts ending elsewhere as well. No equality of all entries of $A_x^k$ is intended.

We are grateful to Chuang and Jegelka for defining the distance used here. Use [Tree Mover’s Distance (TMD), Eq. (2) and Definitions 1–5](https://arxiv.org/pdf/2210.01906#page=3) with feature one at every vertex, feature zero at a blank, unnormalized matching costs at every level, and positive weights $w(j)$ by remaining depth. A root alone has depth one. There is an edge radius $t=\log_2\log_2 d+O(1)$ for large $d$ such that, writing $P=\prod_{j=2}^{t+1} w(j)$,

$$
 \mathrm{TMD}^{L}_w(G_x,G_y)=0\quad(1\le L\le t),\qquad
 \mathrm{TMD}^{t+1}_w(G_x,G_y)=4P\,\mathrm{Ham}(x,y).
$$

In particular the graphs for distinct words cannot be isomorphic. The fixed names are solely for proving equality of walk data and exhibiting an upper-bound matching. TMD is free to match vertices arbitrarily.

## 1. A classical limb with two rootings

Use the path $3,2,1,0,4,6,7,8$, with an extra leaf 5 at 4 and two leaves 9 and 10 at 8. Define $T_0$ and $T_1$ by choosing root 0 or 7 respectively. This is the type of eleven-vertex Harary–Palmer example discussed by [Fuhlbrück, Köbler, Verbitsky and Zhukovskii, §2 and Fig. 1](https://arxiv.org/pdf/2409.03690#page=7). Their paper identifies the classical precedent for the equal walk responses. The proof here can also be checked directly from the ten listed edges.

At either root there are two children. One child has one child, and the other has two. The rooted balls agree through radius two. At radius three, along the one-child branch the next child count changes from one to two. Along the two-child branch it changes from the unordered pair $(0,1)$ to $(0,0)$. The two balls differ by **one removed and one added terminal leaf**, and they cannot be matched exactly.

The limb has a second property. If $B$ is its adjacency matrix, there exists a symmetric orthogonal $Q$ commuting with $B$, fixing $\mathbf1$ and exchanging $e_0,e_7$. One explicit certificate is $Q=M/7$, with the integer rows in [Twin.lean](Twin.lean). In that file `a` through `k` denote vertices 0 through 10. The formula for $M$ is symmetric by inspection. The checks `square`, `commutes` and `fixes` give

$$
 M^2=49I,\qquad MB=BM,\qquad M\mathbf1=7\mathbf1.
$$

The two root columns are $7e_7$ and $7e_0$. The map extends over an attached chain by the identity on its added vertices, taking one rooted attachment to the other and preserving the outer interface. [Core.lean](Core.lean) uses this certificate to show that each rooting has the same response to every sequence of inputs from a parent, for any constant initial value.

## 2. Build the switches

A *tag* is a rooted unordered binary tree complete through level $r-1$, with each vertex there receiving either zero or two children at level $r$. The number $a_r$ of possibilities satisfies

$$
 a_1=2,\qquad a_{r+1}=\binom{a_r+1}{2}.
$$

The recurrence chooses two unordered subtrees, with repetition. The first values are $2,3,6,21,231,26796$. Take the smallest $r\ge2$ with $a_r\ge d$, choose $d$ different tags, and put $t=r+4$. Every tag has an even number of leaves at level $r$, including possibly zero.

Make a path of $d$ spine vertices. At spine vertex $i$ perform the following operations, using fresh vertices throughout. All lengths count edges.

1. Run a stem of length $r+1$ from the spine to $p_i$. Attach the root of tag $i$ and a junction $j_i$ as its two additional neighbors.
2. Join the junction to arms $a_0,a_1$. Join each $a_b$ to its own center $c_b$ and to the root of a left copy of $T_b$ via a path of length $r$.
3. Make two independent right copies $T_0,T_1$. Run a path of length $r+1$ from the root of right copy $T_b$ to $c_{b\mathbin{\mathrm{xor}}x_i}$. Keep the path vertices indexed by the right copy, so changing the bit moves just two edges at the centers.

A local picture of one switch is

```text
                          tag i
                            |
spine i --- r+1 edges ----- p
                            |
                            j
                         /     \
T0 left -- r edges -- a0         a1 -- r edges -- T1 left
                       |         |
                       c0        c1
                       |         |
                  two paths of length r+1
                 straight (0) or crossed (1)
                       |         |
                    T0 right  T1 right
```

Each attachment adds a pendant tree, so the graph is connected and acyclic. The junction has degree three, and no vertex has higher degree. Direct counting gives

$$
 n=d(49+5r)+\sum_i |\mathrm{tag}_i|.
$$

Since $a_{r+1}\ge a_r^2/2$ and $a_2=3$, we have $\log a_r=\Theta(2^r)$. Minimality of $r$ gives $2^r=O(\log(d+1))$. Each tag uses between $2^r-1$ and $2^{r+1}-1$ vertices. This proves the stated size and depth.

## 3. Why the walk equalities hold forever

It suffices to change one bit with every other bit fixed. There are **two intertwiners** from the straight adjacency to the crossed adjacency.

* **Exchange the right branches.** Swap the two right chains position by position, acting by $Q$ between the two corresponding limb copies. Leave every other coordinate fixed. The root exchange in $Q$ preserves attachment edges inside these paired branches and the swap crosses their two connections to the centers.
* **Exchange the left branches.** Exchange the two centers, their arms and their left paths. Act by $Q$ between the two left limb copies. Fix the junction, the rest of the exterior and all right branches. The junction sees both arms, so its edges are preserved. The exchanged centers again cross exactly the desired two edges.

In each case the operation is an orthogonal involution $U$ with $U\mathbf1=\mathbf1$ and $A'=UAU^\mathsf T$. To verify this, check the limb blocks using $QB=BQ$, the limb attachment columns using $Qe_0=e_7$, and the remaining edges using the stated permutations. Crucially, the two operations have disjoint supports. **For any chosen vertex $v$, one can use the operation which fixes $e_v$.** Then

$$
 e_v^\mathsf T(A')^k\mathbf1=e_v^\mathsf TA^k\mathbf1,\qquad
 e_v^\mathsf T(A')^ke_v=e_v^\mathsf TA^ke_v.
$$

Both comparisons hold in the original indexing. Iterate a bit at a time. The same orthogonal conjugation fixes the all-ones matrix, so the complement spectra agree as well.

An additional consequence is that corresponding single-vertex deletions are cospectral, as are their complements. For a specified vertex, compose the intertwiners fixing its basis vector along the sequence of flips. Restrict to the orthogonal complement of that vector. The restricted map still fixes the remaining all-ones vector and conjugates the principal submatrices. This is the easy direction of [Wang, Wen and Guo, Theorem 3](https://doi.org/10.37236/13610).

**Lean interpretation.** In [Core.lean](Core.lean), a vertex is described by its three incident rooted components, with empty slots for missing neighbors. The center starts at one. Starting all components at one computes the row sum of each adjacency power. Starting them at zero computes its diagonal entry. This follows directly by iterating the simultaneous update that replaces each vertex value by the sum at its neighbors. The feedback in `probes` only needs earlier times, as proved by `causal`. [Collect.lean](Collect.lean) enumerates all vertices once by moving the omitted parent component down through the rooted tree. [Switches.lean](Switches.lean) pairs right branches by rooting, with the other vertices paired in place. [Indexing.lean](Indexing.lean) chooses one ordering for each word relative to the all-zero reference, valid for both sequences at every length.

## 4. Why the complete views separate the bits

A radius-$s$ view is the rooted tree obtained by unrolling all walks through $s$ edges, including immediate reversals. It has TMD depth $s+1$. A radius-$s$ graph ball determines this view. Conversely, on a tree, the view determines that ball. At an occurrence reached from a parent, remove one child copy representing the return to the parent. Its type is the parent’s original view truncated to the appropriate remaining depth. Identical copies are interchangeable. Doing this recursively with the unpruned views leaves exactly the nonbacktracking paths, which give the ball on a tree. See also [Krebs and Verbitsky, Lemma 2.6](https://arxiv.org/pdf/1407.3175).

**Timing.** The left and right limb roots are both $r+1$ edges from the corresponding center. Their first difference is three edges deeper. All centers within a switch have the same views through radius $t-1$. The first vertices of the right paths agree in view through radius $t-2$, since each is $r$ edges from its right limb root. For clarity, compare the two right paths looking away from the centers. Their forward truncations agree through $t-2$, and their backward views see centers that agree through the required smaller radius. Only the two center-to-right edges change. Induction on the radius, taking the multiset of neighbor views at each step, now gives identical views at each fixed vertex through $t-1$ and identical noncenter views through $t$. An affected center can change at $t$, and a right-path vertex would need one further step to see the difference through the center.

**Reading the center.** At radius $t$ a center determines the ordered triple (tag, left rooting, right rooting). In the recovered ball, the arm has two outward children and the right path begins with a unary vertex. At the arm, the junction has two outward children and the left path begins with a unary vertex because $r\ge2$. Both limb roots are visible to radius three, which identifies their rootings. At the junction the other arm’s truncated branch is fixed up to isomorphism, since its limbs are two steps farther from the initial center. Cancel that known branch from the unordered pair of children. At $p_i$ the stem is unary looking outward and the tag root is binary. The tag is visible to depth $r$, and the spine vertex is at distance $3+(r+1)=t$. Its incident edges along the spine are outside the ball. Thus all four possible center types for each switch are distinct, and types for different switches are disjoint.

**Parity.** All center balls agree through $t-1$, even between switches. At the final level each limb substitution relocates just one leaf, and all tags add an even number of leaves. The number of length-$t$ walks at a center therefore has a common parity. Walks that stay within radius $t-1$ contribute a common number. Each boundary vertex at radius $t$ contributes exactly one more walk.

## 5. Exact TMD, including arbitrary positive weights

Each changed switch affects two centers. Under the fixed vertex matching, a changed center has the same left side and a right limb that moves one final leaf. There is exactly one length-$t$ path to each changed leaf. Align the common unrolled tree and match the removed and added occurrences to blanks in their respective child lists. This costs $2P$ per changed center, hence at most $4P\,\mathrm{Ham}(x,y)$ in total.

For the converse, take any hierarchical matching. The unnormalized local transport problems can be solved by permutations after blank padding, since the equal-marginal assignment polytope is the convex hull of permutations. Count how many final occurrences are paired with blanks. Each costs $P$. Earlier discrepancies only add nonnegative cost.

Two facts about this count suffice.

1. Unequal full-depth types force at least one bottom discrepancy. A real occurrence can always continue to the final level because these graphs have no isolated vertices. If there is no bottom discrepancy, all child types can be matched exactly by induction.
2. The count has the parity of the sum of the two bottom-level populations, since each real-to-real match accounts for two. Thus two unequal center types require at least two discrepancies.

Mark types present in excess among the first graph’s changed centers by $+1$, and those in excess among the second graph’s changed centers by $-1$. Mark every other type by zero. Extend this marking to *all* occurrences by type, including any coincident background occurrences. For each matched pair the signed mark difference is at most its bottom discrepancy count. A difference of one uses fact 1 and a difference of two uses both facts. Summing cancels every unchanged vertex and gives $4\,\mathrm{Ham}(x,y)$. This proves the lower bound without requiring the optimizer to match the common background to itself. [Dual.lean](Dual.lean) formalizes the signed bound using the recovered ball and the parity of the final population. Its score is the difference of two indicators, so agreeing bits cancel.

**From the Lean optimization to the paper definition.** In [Weighted.lean](Weighted.lean), `Priced p k` charges $p(j)$ per discrepancy at a position with $j$ edges left. The scalar type is arbitrary. The structure `Schedule` lists the laws used, and `natural` instantiates them for integers greater than or equal to zero. For real prices take the ordinary addition and order, and set $\mathrm{unit}(n)=n p(0)$. The required laws are the zero and one identities, distributivity, reflexivity, transitivity, monotonicity of addition and multiplication by a nonnegative scalar, and nonnegativity of prices. For edge radius $k$, put $p(j)=\prod_{h=j+2}^{k+1}w(h)$ for $0\le j\le k$. This is precisely the product accumulated *before* paying for that occurrence. Real occurrences always have full remaining depth because backtracking is allowed and our trees have no isolated vertices. Blanks stand for zero features and have only blank descendants. In particular $p(0)=P$ at the first separating radius. The winning plan has no earlier gaps, and every competing plan pays at least as many final gaps.

Lean fills each child list to three, while the paper fills only to the larger arity. These give the same minimum. At the terminal level the cost is a multiple of absolute difference. Inductively the three-slot cost obeys the triangle inequality by composing permutations. If extra padding matches a real child to a blank in each direction, replacing those two pairs by the real pair and a blank pair cannot increase the cost, by the previous level's triangle inequality. Repeat until no extra padding is used. The top assignment has equal cardinalities. The reduction of fractional unit-marginal transport to permutations, this padding argument, and identification with adjacency powers are mathematical translations outside Lean.

**Failed shorter version.** If $p_i$ is only one edge from its spine vertex, even padding the two ends with long bare paths does not hide the difference between having one or two active neighboring attachments. At $d=3$ the draft gave unit TMD 4 between integer words 2 and 4, instead of 8. The revised stem puts the spine on the boundary, hiding its degree. The failed version is a regression test in [check.py](check.py).

## 6. How small can the construction be?

### Depth, without an affine assumption

Let $K$ be the number of possible radius-$t$ view types on subcubic trees with constant-one features. Each ball has at most $1+3(2^t-1)$ vertices and even ordered rooted trees admit a depth-first binary description of length twice the number of edges. Hence $K\le\exp(O(2^t))$.

At equal order, TMD is a transportation norm on differences of type histograms, in dimension at most $K-1$. At fixed depth the ground distance is a metric on types. To see the triangle inequality, pad each child list to three slots. Extra blank pairs cannot improve the cost, by the previous level’s triangle inequality through a blank. Compose assignments for the padded lists and induct. This also explains why identical masses may be cancelled in the tests. See the [transportation-cost space formulation](https://denka.web.illinois.edu/DilwKutzOstrII_revised.pdf#page=2).

A scaled $d$-cube requires ambient dimension at least $d$ by [Weston, Theorem 2.3](https://doi.org/10.4153/CMB-2001-037-5). Consequently $t\ge\log_2\log_2 d-O(1)$.

### Size, assuming affine view counts

Assume $t\le\log_2\log_2 d+C$ for a fixed constant $C$. Assume also that the histogram is $H(x)=H(0)+\sum_i x_i v_i$. This holds here since every switch changes only its own two centers. Then **$n=\Omega_C(d\log d)$**.

First, the $v_i$ are independent. For any sign pattern the difference between opposite corners is $\sum_i\pm v_i$ and has norm $d$ times the edge length. A norming linear functional must attain that edge length with the prescribed sign on each $v_i$. Choosing the signs of any proposed dependence rules it out. Hence at least $d$ histogram coordinates vary. A varying affine coordinate is positive on at least half the cube, because toggling a bit with nonzero coefficient separates its two nonnegative values. Some member therefore uses at least $d/2$ different view types.

Second, a subcubic tree at this depth has few vertices with a large ball. Here are the details, with logarithms to base two. Fix $\epsilon=1/8$. Balls of size below $\epsilon\log d$ have at most $O(4^{\epsilon\log d})=o(d)$ possible types by the ordered-tree encoding. The selected member thus has $\Omega(d)$ vertices whose ball size is at least $\epsilon\log d$.

Root that tree arbitrarily. For any ordered pair $(v,u)$ in a radius-$t$ ball, let $a$ be the upward distance from $v$ to the lowest common ancestor and $b$ the downward distance to $u$. Choose a constant integer $B$ so large that $6\cdot2^{C-B}<\epsilon/2$. For each $v$ the pairs with $a+b\le t-B$ lie in its radius-$(t-B)$ ball. Those with $a\ge B$ lie in the radius-$(t-B)$ ball of its $B$th ancestor, if it exists. Together these account for fewer than $(\epsilon/2)\log d$ vertices for large $d$.

Every remaining pair has $a<B$ and $t-B<a+b\le t$. For fixed $u$, there are $B$ choices of $a$, at most $B$ choices of $b$ for each, a unique candidate ancestor $b$ steps above $u$, and at most $3\cdot2^B$ choices of $v$ below it. Thus only $O_C(n)$ such pairs exist. Each large-ball vertex needs $\Omega(\log d)$ of them, proving the bound.

Without affine histograms the argument selecting a single member with many types does not follow. The unrestricted size question is open in this note.

## 7. Consequences and limits

Any Euclidean representation of this cube incurs distortion at least $\sqrt d$, in any target dimension, with equality attainable on the cube by the usual bit vectors. This is [Enflo’s classical cube result](https://web.math.princeton.edu/~naor/mat529.pdf#page=67). Along the constructed sizes that is $\Omega(\sqrt{n/\log n})$. At fixed distortion, [Eskenazis’s theorem](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2024.55) also gives a linear-in-$d$ dimension requirement in normed spaces. The additional point is that the obstructing cube fits inside a single class of equal walk and return data. A representation depending only on those invariants collapses the entire cube.

These statements concern growing size and depth, constant-one features, and the specified unnormalized TMD. They imply neither a fixed-depth impossibility nor an accuracy bound on a supervised task. Cospectrality, the root pair and metric-embedding results have prior art. The combination here is a candidate contribution and requires independent checking.

## Rechecking the finite examples

For two adjacency matrices of size $n$, each difference of corresponding walk or return sequences is a scalar linear observation of powers of their $2n$-dimensional block diagonal matrix. Its characteristic polynomial supplies a common recurrence of order $2n$. Equality for lengths 0 through $2n-1$ suffices. For returns, odd lengths vanish by bipartiteness, and $(A^{2k})_{vv}=\|A^ke_v\|_2^2$. This is what the [checker](check.py) evaluates. The larger tests compare tree distances on selected pairs only. Test results do not substitute for the general argument.
