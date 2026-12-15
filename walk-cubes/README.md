# Exact Hamming cubes inside one walk-equivalence class

Each bit swaps two branches of a tree. Every vertex keeps its counts of walks starting there and walks returning there, at every length. At one precisely chosen depth, the optimal cost of matching the computation trees counts exactly how many bits changed.

[Proof and construction](proof.md) · [Prior art and significance](literature.md) · [Formal theorem](Result.lean) · [Simultaneous indexing](Indexing.lean)

For each positive dimension $d$, the construction gives $2^d$ unweighted trees of maximum degree three on $O(d\log(d+1))$ vertices. We thank Chuang and Jegelka for the distance that makes this comparison possible. With constant feature one, use [Chuang and Jegelka's unnormalized TMD](https://arxiv.org/pdf/2210.01906#page=3). For $t=\log_2\log_2 d+O(1)$ as $d$ grows, all distances vanish at depths 1 through $t$. At depth $t+1$,

$$
\operatorname{TMD}^{t+1}_w(G_x,G_y)
=4\left(\prod_{j=2}^{t+1}w(j)\right)\operatorname{Ham}(x,y).
$$

Any positive depth weights work. A root alone has depth one. With unit weights, dimension two gives this distance matrix at depth seven.

| Word | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| 00 | 0 | 4 | 4 | 8 |
| 01 | 4 | 0 | 8 | 4 |
| 10 | 4 | 8 | 0 | 4 |
| 11 | 8 | 4 | 4 | 0 |

## Check the claims

Use Python 3.10+ with assertions enabled and Lean 4.19.0 with its bundled Std. The main checks use no third-party Python packages.

```sh
python demo.py
python verify.py
python check.py
python attack.py
python pair.py
```

Pass the Lean executable path as an argument to verify.py if necessary. It copies only the source files and toolchain pin to a fresh build folder, treats warnings as errors and checks the axiom lists. The optional historical experiment `python prior.py 19` also needs NetworkX (tested with 3.5). It enumerates 317,955 unlabeled trees twice, so expect a longer run.

## What Lean checks

* [Twin](Twin.lean) and [Core](Core.lean) prove equality of the two limb responses to arbitrary parent inputs, and define both infinite walk sequences by integer neighbor updates.
* [Ball](Ball.lean), [Plan](Plan.lean) and [Wave](Wave.lean) relate recursive assignments, including backtracking, to unordered rooted balls. A final cost of zero forces equal balls even if earlier discrepancies were free.
* [Parts](Parts.lean), [Decode](Decode.lean) and [Dual](Dual.lean) recover each center's label and limb choices, prove the parity constraint and bound the signed difference on **each possible matched pair**.
* [Collect](Collect.lean), [Switches](Switches.lean) and [Cube](Cube.lean) construct the matching and sum the lower bound. The two sides may be reordered independently. The lower bound has no requirement that an optimizer respect switch positions.
* [Tags](Tags.lean) supplies arbitrarily many distinct tags and their count recurrence. [Weighted](Weighted.lean) proves optimality for any schedule of nonnegative layer prices satisfying the explicit scalar laws in `Schedule`. The code includes a natural-number instance. [Result](Result.lean) uses unrestricted equal-length Boolean lists and ordinary Hamming distance. [Indexing](Indexing.lean) proves one simultaneous numbering and the exact vertex count.

The formal model is a recursive binary tree with a list of vertex occurrences, integer walk recurrences and three-slot assignments. The [mathematical proof](proof.md) translates this model to adjacency matrices and real-weight fractional transport with minimal blank padding. It also derives the asymptotics and embedding consequences. Those translations, the Python generator and the historical examples are outside the Lean kernel.

## Attempts to break the formula

* **Unrestricted assignment.** [check.py](check.py) checks 180 exact optima with unit, increasing, decreasing or mixed weights. Of these, 56 use full vertex assignments. The remaining 124 first cancel common histogram mass. The largest instances have 40,300 vertices. In dimensions 1 through 3 the test checks both sequences in the generator's original indexing through the common recurrence bound.
* **Free earlier errors.** [attack.py](attack.py) uses its own unrolling, allows every earlier discrepancy for free, and checks the signed lower bound on 10,047,746 pairs of types across every pair of distinct words through dimension five. It separately builds an upper bound with minimal padding and no early discrepancies.
* **Three failures outside the hypotheses.** On the short stem in check.py, the cost can fall from 8 to 4. In attack.py, a single-leaf difference between two tags allows a cost-4 plan where the formula predicts 8. Repeating a tag allows spine reversal and cost zero for different words. The one-leaf control shows an upper bound of 4, which suffices to refute 8.
* **Small spectral example.** [pair.py](pair.py) checks a separate pair on 47 vertices. See [the literature note](literature.md) for why it is useful.

This is a research draft. The priority assessment is provisional.
