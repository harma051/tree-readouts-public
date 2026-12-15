# One matching for many experiments

Choose fewer than $q$ marked vertices in the first [base tree](threshold.md). There is a matching marked set in the second tree. Keep those marks fixed. You can now run any finite sequence of the experiments below, changing which marks are blocked between steps. The same correspondence works throughout.

For example, choose marks $u,v$. Put a unit signal at $u$, take three adjacency steps, zero out $v$, take two more steps and read the signal at $u$. The answer counts five-step returns to $u$ that avoid $v$ at time three. The matching gives the same answer on the other tree. It works at every pair of step counts and with any number of intermediate restrictions.

## What can be measured

An experiment builds integer vectors on the vertices. It may

* fill a vector with an integer constant or subtract two vectors,
* take one adjacency step, optionally adding an integer input at the root,
* set the entries on any subset of the original marks to zero,
* take a dot product of two previously constructed vectors, apply any common function from integers to integers and fill a new vector with that result.

Observable outputs are the root value of a vector or a dot product. Subtracting a blocked all-ones vector from the all-ones vector isolates the indicator of the blocked set. This permits reading individual marks. Broadcasting the sum of the entries, then subtracting the input and its adjacency step, implements complement adjacency $J-I-A$. Blocking the same subset before and after a step implements adjacency of the surviving graph on the unblocked coordinates.

There is no arbitrary coordinatewise nonlinearity on the hidden vertices. A broadcast is a single scalar shared across all coordinates. Changing the original marked set can also change its correspondence. The matching does not give a single labeling for all queries on the entire tree.

## What Lean proves

[Marks.lean](Marks.lean) constructs a bijection on masks, preserving their sizes. Below the threshold its outputs are aligned recursively. In a switch with child thresholds $a,b$, count the marks across both positions of the second column. If this count is below $b$, keep the rows and match that column. Otherwise the first column has fewer than $a$ marks, so exchange the rows and match the first column. The column total is invariant under the rule, making it invertible.

[Ports.lean](Ports.lean) and [Intertwine.lean](Intertwine.lean) give two integer maps $M,R$ for each alignment. Lean checks the following identities on all integer vectors.

$$
R=M^\top,\qquad RM=MR=49I,\qquad
M A=A'M,\qquad M\mathbf 1=7\mathbf 1.
$$

Here the transpose identity is expressed by the dot-product adjunction. The adjacency identity includes a root input, and the root value is multiplied by seven. Both maps commute with blocking corresponding submasks. The key nontrivial block is the 11-coordinate map in [Twin.lean](../walk-cubes/Twin.lean). On an unaltered part the map multiplies by seven. Joining children uses the direct sum and a possible interchange of the two child positions.

[Experiments.lean](Experiments.lean) proves that the internal correspondence preserves and reflects inclusion and preserves cardinality and the forest characteristic polynomial. The two inverse identities on submasks are part of the bridge certificate. In particular the singleton correspondence determines the entire submask matching. For any expression, applying $M$ to its output on the first tree gives seven times its output on the second. The adjunction and square identities give equality of dot products, so measurement feedback is permitted. See **Bridge.subsets**, **Bridge.observe** and **experiments**.

The last theorem includes the ordinary deletion-deck difference at $q$. It does not assert that experiments in this language alone must separate at $q$. The interpretation as a real orthogonal matrix $M/7$ follows by extending the integer identities on basis vectors. The formalization uses the integer identities directly.
