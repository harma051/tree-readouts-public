# One more bit at each deletion level

[Generalization to arbitrary finite hierarchies](universality.md)

Start with eight trees on 371 vertices. All eight share their characteristic polynomial and their entire one-vertex deletion deck. Knowing the two-vertex deck splits them into two groups. Adding the three-vertex deck splits those groups into four. Adding the four-vertex deck identifies the word.

This works for any number of bits. The data at each stage are cumulative. A single later deck could forget an earlier distinction.

## Statement

Fix $q\ge2$ and $d\ge1$. Encode each length-$d$ bit string $w$ by an unweighted tree $T(w)$ of maximum degree three. If $x$ and $y$ differ for the first time at position $j$, numbering positions from zero, then

$$
\min\{s:\mathcal D_s(T(x))\ne\mathcal D_s(T(y))\}=q+j.
$$

Here $\mathcal D_s$ counts the polynomial of each induced forest left after deleting $s$ vertices, with multiplicity. As a result, among these $2^d$ trees, the decks through $q+r-1$ identify precisely the first $r$ bits, for $0\le r\le d$. Every pair is nonisomorphic since an isomorphism would preserve all decks.

Below the first difference there is also a bijection on marked sets. Each matched set supports all the [simultaneous experiments](experiments.md) with one fixed correspondence.

All the trees have the same order

$$
N=11+\sum_{i=0}^{d-1}(n(q+i)+1)\le 11+\tfrac{27}{2}d(q+d)^2.
$$

For fixed $q$ this gives a family of size at least $2^{\Omega(N^{1/3})}$ along the constructed orders. The point is the prescribed sequence of splits. Many trees having a common spectrum alone would give no control over those splits.

## Construction and proof

Use the [base pairs](threshold.md) $X_k,Y_k$ of order $n(k)$. Start with the 11-vertex rooted seed $X_1$. Read the word backwards. For bit $i$ add a new root with the current tree and either $X_{q+i}$ or $Y_{q+i}$ as its two children, according to the bit.

Why does the first difference survive embedding in a bigger tree?

1. **Later bits have no effect at the critical level.** At a differing bit of threshold $k$, all components farther down the branch have threshold at least $k+1$. The product rule for rooted deletion data implies that changing this tail preserves all rooted data through $k$. Thus we can hold the tail fixed while comparing the two choices at the critical bit.
2. **Attaching the common tail preserves the difference.** Use the triple of second moments modulo five from the base proof. Every tail has the same zero-deletion triple $v=(4,3,1)$ because the seed starts there and $B(v,v)=v$. The first difference is a nonzero multiple of $K=(2,0,2)$ or $L=(1,3,4)$. Attaching the tail sends it through $z\mapsto B(z,v)$. Direct evaluation gives $B(K,v)=-K$ and $B(L,v)=L$ modulo five. Both directions keep a nonzero first coordinate.
3. **The common prefix preserves it too.** Each earlier bit attaches another common component with zero-deletion triple $v$. The same calculation therefore applies at every remaining step. A nonzero first coordinate gives different sums of squares of determinant values, hence different polynomial decks. All lower levels agree by the product rule.

The marked matching uses identity on the common prefix and the appropriate forward or reverse matching in each remaining component. A total of fewer than $k$ marks puts each changed component strictly below its own threshold.

## Concrete check

Each entry below is $\sum_{|S|=s}\det(2I-A_{T-S})^2$ reduced modulo five. A difference certifies that the decks differ. The equality of the complete decks at lower levels comes from the proof.

| Word | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 000 | 4 | 0 | 4 | 0 | 4 |
| 001 | 4 | 0 | 4 | 0 | 1 |
| 010 | 4 | 0 | 4 | 4 | 1 |
| 011 | 4 | 0 | 4 | 4 | 3 |
| 100 | 4 | 0 | 1 | 1 | 1 |
| 101 | 4 | 0 | 1 | 1 | 3 |
| 110 | 4 | 0 | 1 | 0 | 3 |
| 111 | 4 | 0 | 1 | 0 | 0 |

Run **python hierarchy.py** in this directory. The program builds adjacency lists and computes every indicated level using the full recurrence. It checks all 28 pairs above and all 120 pairs for $q=3,d=4$ on 1,139 vertices.

## Lean proof

* [Hierarchy.lean](Hierarchy.lean) defines the actual trees, computes their order and proves **hierarchy** for any distinct equal-length Boolean lists. **hierarchyPair** gives the stronger matching. Its guarantee is for distinct words as stated above. On identical words the function firstDiff returns the end index as a convention.
* [SizeBounds.lean](SizeBounds.lean) proves **Hierarchy.cubic** and the uniform bound for the separate all-orders pair theorem. The inequalities use integer arithmetic. Counting the binary words and interpreting the size estimate asymptotically are elementary consequences.
* [Experiments.lean](Experiments.lean) gives the observations preserved by each matched set via **Aligned.bridge** and **Bridge.observe**.

## Subsequent results

The [single-level construction](simultaneous.md) now gives exponentially many trees distinguished at the same level. The [smaller construction](smaller.md) reduces the eight trees above to 300 vertices each for ordinary decks. The cubic bound is unavoidable when each level must be supplied by a switch site.

## Remaining questions

**Can we reduce the order to quadratic in the number of levels?** The current construction pays for a separate pair at each level. A candidate improvement would use cancellation across several switches to realize a threshold that occurs at none of the individual sites. The challenge is to preserve the first nonzero difference under every common prefix. A useful first target is a two-bit component with the same pattern of splits on four words but fewer vertices than two successive attachments.

**What is the least order for each threshold?** A lower bound ruling out substantially smaller examples would clarify how close the construction is to optimal. For $q=3$, 99 is an upper bound. Exhaustive searches should first group by full and single-deletion spectra, then refine the surviving classes by pair-deletion spectra.

These are research directions. We have no priority claim for the hierarchy. See the [literature review](literature.md) for related problems and distinctions.
