# Why a uniform start costs no extra round

Color every vertex alike. In one round each vertex records the multiset of distances to vertices of each current color, keeping its old color. Two trees agree when their color histograms match. Write $p_r=(14\cdot4^r-2)/3$.

**[Tree.exactUniform](UniformBound.lean).** For every $r\ge1$, the smallest nonisomorphic pair still agreeing after round $r$ has $p_r$ vertices per tree. The [same examples](exact-rounds.md) attain the bound even if the vertices start with eccentricities.

**[Tree.disjointAtMinimum](CommonPart.lean).** In every such minimum pair, round $r+1$ leaves **no color in common**. For example, any two nonisomorphic trees on 74 vertices that agree twice have disjoint third-round colors. More generally, if two trees first separate at round $r+1$, at most $N-p_r$ vertices per tree can be matched one-to-one by the new colors. The [full overlap theorem](overlap.md) proves this for every order $N\ge p_r$.

**[Tree.exactUniformOrbit and Tree.exactUniformSplit](UniformOrbits.lean).** In a single tree, the first possible order for an unresolved orbit after round $r$ is $2(p_{r-1}+1)$. This is also the first order where round $r+1$ can split a color class. The first values are 10, 38, 150 and 598.

[The exact-size construction](AllSizes.lean) attains the matching bound at each order from $p_r$ onward. The [distance theorem](spacing.md) gives the corresponding tradeoff inside one tree.

## The lost round

Round one gives eccentricity $E(x)$, the greatest distance from $x$. If we keep only this number and invoke the [eccentricity proof](logarithmic.md#why-four-appears), we spend an extra round. The additional information we will use is one integer per vertex,

$$
R(x)=\sum_z 32^{d(x,z)}.
$$

All arithmetic here is exact. A fixed base can have carries in large trees. The proof needs small-tree digit properties only in the finite base case.

Orient the tree outward from its center or its two centers, omitting the edge between centers. Let $B_x$ be the descendants of $x$, including $x$, and let $D(x)$ be the same sum as $R(x)$ restricted to $B_x$. For a child $x$ of $p$,

$$
R(x)+1023D(x)=32R(p).
$$

Distances to the outside go up by one and those to the inside go down by one. The corresponding formula at a center $x$ of eccentricity $k$ is

$$
R(x)+31D(x)=32\sum_z 32^{E(z)-k}.
$$

A vertex on the other side of a central edge is one step farther from $x$ than from its own center. The second formula works for a unique center too. [ShellSum.lean](ShellSum.lean) proves both identities.

## The 18-vertex bottleneck

Consider several branches rooted at the same eccentricity $k$. In the comparison, the right sides of the relevant identity above must have one common value $c$ across both forests. This happens under matching parents, or at the centers of trees with matching eccentricity histograms. Let $b$ be 1023 or 31, respectively.

Give every vertex its pair $(E,R)$. A branch inventory is the multiset of those pairs for all vertices in one branch. Suppose the two forests have equal totals and we cancel equal branch inventories across sides. Can any branches remain?

[Tree.bill](Context.lean) shows that a nonempty remainder costs **at least 18 vertices per side**. One branch against one would cancel, so the theorem assumes at least two. Here is why the calculation is finite even if an enormous tree surrounds the branches.

1. Inside the branch rooted at $x$, replace the pair at $z$ by
   $$i=32^{E(z)-k},\qquad f=\frac{ic-R(z)}{b}.$$
   At the root $f=D(x)$. At a child $w$ the update is $f(w)=32f(\mathrm{parent})+aD(w)$, with $a=1$ under an ordinary parent and $a=33$ at a central comparison. Thus the tags depend only on the rooted branch and which of the two formulas applies. The transformation is reversible with $k,c,b$ fixed.
2. Roots are recognizable by eccentricity. Their $R$ values give their $D$ values. Also $D(x)$ modulo 31 gives the order modulo 31. Below 18 the two sides therefore pair up by order and $D$.
3. Up through order four, equal $D$ forces the same branch record. Every remaining branch has at least five vertices. There can be only two or three branches per side, each of order at most twelve.
4. If all orders are at most eight, [Inside](Inside.lean) tests a necessary equality of integer scores, summing $f^7\bmod(10^{18}+3)$ over the tags. The kernel checks that every surviving case has an equal inventory across sides. A score collision could make this test fail to certify a case. It cannot invalidate a successful implication.
5. If the large order $q$ is 9 through 12, there is only one other branch, of order at most $17-q$. [Masks](Masks.lean) selects tags that never occur in **any** branch of order $q$. The selected tags still distinguish every possible change to the smaller branch. [Outside](Outside.lean) and [FiniteCases](FiniteCases.lean) check both requirements. A change to the smaller branch therefore cannot be canceled by any change to the larger one.

[Catalog](Catalog.lean) generates forests in nondecreasing order of component size. [Record](Record.lean) and [Coverage](Coverage.lean) prove that every actual rooted branch has a generated record. [Mass](Mass.lean) and [PairRows](PairRows.lean) handle the pairing and the integer bounds. The search script [masks.py](masks.py) supplies candidate constants only. The finite tests use Lean kernel reduction. Neither the search nor an external census is a hypothesis.

## From one round to all rounds

Start with $L_0=(E,R)$. Build $L_{j+1}(x)$ from $E(x)$ and the histograms of $L_j$ on all sets

$$
C_i(x)=\{z:2i+d(x,z)\le E(x)+E(z)\}.
$$

At $i=E(x)$ this gives $B_x$. At each ancestor's eccentricity it gives that ancestor's branch. At indices below the minimum eccentricity it gives the entire tree. The root is the unique entry of smallest eccentricity in its own branch, so the old label can be recovered. **An ordinary round $j+1$ color determines $L_j$.** For $j\ge1$, truncating a label gives the same-level label of any ancestor at a specified eccentricity. In [Tones](Tones.lean), `tone false` implements these labels. The [overlap proof](overlap.md#why-a-split-must-be-large) uses `tone true`, which also records the full first-round distance row.

A discrepancy of size $d$ means that some set of labels occurs at least $d$ more times on the left. The following implication is the key to the proof.

> If the whole-tree histograms of $L_j$ agree but those of $L_{j+1}$ differ, the discrepancy at the new level is at least $p_{j+1}$.

Start at the centers. When new root labels agree in aggregate, choose one label class where the subtrees still differ, remove its matching roots and descend to the children. The old totals there agree by the parents' records. When the new root labels disagree, cancel matching roots and their old branch inventories. The remaining mass gives a discrepancy in new labels, since descendants identify their new ancestor class, and canceled roots account for equal sizes. See [ToneCut](ToneCut.lean) and [ToneGap](ToneGap.lean).

At $j=0$ the surviving mass is at least 18 by the finite argument. At $j\ge1$, isolate a nonempty old label class by truncation. Each cross pair of remaining branches has a discrepancy of at least $p_j$ by induction. Their roots match. After removing these roots the [overlap inequality](logarithmic.md#a-counting-lemma-about-cancellation) gives total mass at least $4p_j$. Restoring at least two roots gives $4p_j+2$. See [Woods](Woods.lean), [ToneRise](ToneRise.lean) and [Tree.toneJump](UniformBound.lean).

Now suppose ordinary round $r$ agrees. This gives agreement at $L_{r-1}$. Below $p_r$, the discrepancy bound forces agreement at $L_r$ too. Those labels determine the eccentricity-based labels after $r$ updates, so [Tree.fromLabels](Leading.lean) reconstructs the tree. Conversely, below $p_{r+1}$, a nonisomorphic pair must differ at $L_r$ by this same reconstruction argument with the index shifted. At least $p_r$ entries cannot be matched. This proves the separation claim.

## One tree

For $r\ge2$ the same discrepancy argument applies inside two branches whose roots agree at $L_{r-1}$. The branches have equal size and are disjoint for distinct roots. Unequal inventories would need $p_{r-1}$ unmatched vertices **plus** a matching root in each branch. Below twice this size the inventories agree. Restricting them to each depth and repeating reconstructs the downward views. Truncation gives the same conclusion along the two ancestor chains, allowing [pathOrbit](Orbit.lean) to build a symmetry carrying the first vertex to the second.

For $r=1$, $L_0$ cannot be truncated in general. [SmallOrbits](SmallOrbits.lean) checks that disjoint branches totaling at most nine vertices in a common comparison need only **one shared tag** to force equal inventories. Starting at the centers, apply this to the branches containing the two specified vertices, then repeat at their children along the two paths. This recovers enough information for the earlier orbit proof.

## Scope and reproduction

[Mowshowitz and Dehmer (2015), Figure 3](https://www.mdpi.com/1099-4300/17/3/1054) give the ten-vertex result for one round. We are grateful for their minimality argument, which gives an independent point of comparison. The [18-vertex history](eighteen.md) discusses the older distance-table literature and the second minimum pair. [Zhang et al., equation (4)](https://arxiv.org/pdf/2301.09505#page=7) give the shortest-path distance refinement framework. I found no earlier statement of both all-round formulas or the complete separation result in searches under SPD-WL, iterated distance profiles, distance degree sequences, Randić tables and Hosoya equivalence. This leaves priority open.

Run `python verify.py /path/to/lean` from this directory with Lean 4.19.0. The verifier builds in a new directory, treats warnings as errors and checks the selected axiom reports. The finite checks can take several minutes and several GB of memory.
