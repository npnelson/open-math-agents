# A minimum genuinely unextendible product basis in three ququarts

**Answer. Yes, 24 suffice.** This note gives an explicit construction and two finite proofs by exact arithmetic. No numerical tolerance enters either proof. Developed using OpenAI Codex under npnelson, December 12, 2026. The [Left to Solve problem](https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis) has a separate Lean acceptance contract. This note does not claim that status.

## The family

Use the standard Hermitian inner product, conjugate-linear on the left. Put $\zeta=(1+i\sqrt{3})/2$. In the following table only the **middle** column uses a code. Each of its four digits $e=0,\ldots,5$ stands for $\zeta^e$, and the digit 9 stands for zero. In particular, digit 0 stands for one. Both outer columns are ordinary signed integers.

For each row take $a_i\otimes b_i\otimes c_i$. The vectors need not be normalized. Divide each by its norm if orthonormal vectors are wanted.

| $i$ | $a_i$ | $b_i$ code | $c_i$ |
|---:|:---|:---:|:---|
| 0 | (1, 0, 0, 0) | 0999 | (6, -3, -2, 0) |
| 1 | (0, 1, 0, 0) | 0009 | (8, -4, -2, 0) |
| 2 | (0, 0, 1, 0) | 9099 | (4, -4, -1, 0) |
| 3 | (0, 0, 0, 1) | 0390 | (3, -3, -1, 0) |
| 4 | (0, 78, -30, -97) | 0933 | (6, -3, -2, 0) |
| 5 | (78, 0, -97, 30) | 9909 | (8, -4, -2, 0) |
| 6 | (30, -97, 0, -78) | 9030 | (4, -4, -1, 0) |
| 7 | (97, 30, 78, 0) | 9990 | (3, -3, -1, 0) |
| 8 | (8, 27, 12, 18) | 9032 | (1, 1, 0, 5) |
| 9 | (27, -8, 18, -12) | 9034 | (1, 1, 0, 6) |
| 10 | (12, -18, -8, 27) | 0953 | (1, 2, 0, 5) |
| 11 | (18, 12, -27, -8) | 0913 | (1, 2, 0, 6) |
| 12 | (0, 0, 3, -2) | 0590 | (1, 1, 0, 5) |
| 13 | (0, 0, 2, 3) | 0190 | (1, 1, 0, 6) |
| 14 | (3, 2, 0, 0) | 0449 | (1, 2, 0, 5) |
| 15 | (2, -3, 0, 0) | 0229 | (1, 2, 0, 6) |
| 16 | (6, -9, -4, -6) | 9050 | (6, 0, 24, -1) |
| 17 | (9, 6, 6, -4) | 0931 | (5, 0, 15, -1) |
| 18 | (4, -6, 6, 9) | 0935 | (6, 0, 18, -1) |
| 19 | (6, 4, -9, 6) | 9010 | (5, 0, 20, -1) |
| 20 | (0, 4, -9, 0) | 0209 | (6, 0, 24, -1) |
| 21 | (4, 0, 0, 9) | 0592 | (5, 0, 15, -1) |
| 22 | (9, 0, 0, -4) | 0194 | (6, 0, 18, -1) |
| 23 | (0, 9, 4, 0) | 0409 | (5, 0, 20, -1) |

## Proof

There are no zero factors. Compute the three Hermitian inner products for each of the 276 pairs of distinct labels. Use $\zeta^2=\zeta-1$ and $\bar\zeta=1-\zeta$. Each party contributes 96 orthogonal pairs. Exactly 264 pairs are orthogonal at one party and the remaining 12 at two. Since tensor inner products multiply, the 24 states are mutually orthogonal.

Write $X,Y,Z$ for any cyclic ordering of the three local tables. Put $w_i=y_i\otimes z_i$ in the full 16-dimensional partner space. For any nonzero local vector $u$, let $H=\{i:\langle u,x_i\rangle=0\}$. To block **every** product vector on this cut it suffices to show that the $w_i$ with $i\notin H$ span all 16 dimensions. In particular the two-party vector is allowed to be entangled.

### A small finite certificate

Reduce the entries in $\mathbb Z[\zeta]$ into $\mathbb F_{103}$ by sending $\zeta$ to 47. This is a ring homomorphism since $47^2-47+1=21\cdot103$. We use it for minors. The Hermitian products above are evaluated in characteristic zero.

For each local table, first check rank four in this field. Enumerate all $\binom{24}3=2024$ triples $I$ of labels and skip those of rank less than three. Form
$$
T_I=\{j:\operatorname{rank}(X[I\cup\{j\}])=4\}.
$$
For each distinct $T_I$ check that the matrix with rows $w_j$ for $j\in T_I$ has rank 16 in the field. The determinant of the four rows in the definition can be computed by dotting row $j$ with the vector of signed three-column minors of $X[I]$.

| Cut | Independent triples | Distinct survivor sets | Minimum size | Minimum partner rank |
|---|---:|---:|---:|---:|
| A versus BC | 1,960 | 376 | 16 | 16 |
| B versus CA | 1,960 | 256 | 16 | 16 |
| C versus AB | 1,760 | 172 | 16 | 16 |

To see why the test suffices, take the **actual complex** set $H$ above. Every four-row minor on $H$ vanishes since its rows lie in $u^\perp$. The same minors vanish after reduction, so the reduced rows on $H$ have rank at most three. Choose a basis for their span and extend it using rows of the reduced table to three independent rows $I$. This works even for an empty $H$ because the whole reduced table has rank four. No index in $H$ belongs to $T_I$. A nonzero reduced 16-row minor on $T_I$ lifts to a nonzero complex minor. The surviving partner tensors therefore span the entire partner space. This reasoning neither reduces an arbitrary complex vector modulo a prime nor assumes that conjugation is preserved. The three cyclic tests cover every bipartition.

### Direct verification in characteristic zero

Independently, multiply each middle vector by 2 to work with pairs of integers representing $s+t\sqrt{-3}$. Compute the rank of every four-row subset directly by fraction-free elimination. Each independent triple occurs in at least one rank-four subset. For each such triple collect all labels extending it to rank four. Check the partner rank on each resulting set by the same exact elimination. The preceding proof applies directly with complex ranks and without the reduction step.

| Cut | Four-row bases | Independent triples | Distinct survivor sets | Minimum partner rank |
|---|---:|---:|---:|---:|
| A versus BC | 8,678 | 1,960 | 400 | 16 |
| B versus CA | 8,502 | 1,960 | 256 | 16 |
| C versus AB | 7,664 | 1,760 | 172 | 16 |

The different first count of survivor sets is harmless. Reduction can introduce dependencies. The direct test was written separately and shares the vector data with the modular test. Both implementations are by the same authoring agent.

### Minimality

In any such family of size $m$, choose the local test vector equal to a fixed row's nonzero local factor. After deleting its orthogonal neighbours, at least 16 labels must survive on each cut or the partner factors cannot span. Each local degree is at most $m-16$. The three neighbourhoods together cover the other $m-1$ labels. Hence $m-1\le3(m-16)$, and $m\ge24$. This is the standard lower bound in this dimension. The table attains it. ∎

## Reproduction

Use Python 3.10 or newer with assertions enabled, from this directory. Neither checker needs external packages or network access.

~~~sh
python -I verify.py
python -B direct.py
~~~

[verify.py](verify.py) checks the modular certificate and repeats it at a second prime. [direct.py](direct.py) rechecks all inner products and ranks directly in characteristic zero. A nonzero exit code is a failure.

## Lean proof

[Ququart24.lean](Ququart24.lean) is a self-contained Lean source file with Mathlib imports. Its definitions and theorem statement reproduce [the proposal in PR #218101](https://github.com/lefttosolve2/open-math-agents/pull/218101). The theorem proves existence, including unextendibility against an arbitrary joint vector at each cut. [Minimum.lean](Minimum.lean) imports that module, formalizes the counting bound above for arbitrary finite size and proves `exact_minimum`, saying that 24 is the least attainable cardinality.

The formal proof uses a different exhaustive test from the two scripts. A hypothetical extension makes at least one of two linear equations vanish at every label. The checker branches on which first-side equation with nonzero leading residue vanishes first. Earlier eligible rows must vanish on the partner side. It eliminates a coordinate on the first side in the pivot branch. It also checks the case in which none of the eligible first-side equations vanish. In that case the forced partner equations have full rank. This gives a contradiction on every branch.

The key lemmas are `combine`, `clear_kill`, `full_sound`, `check_sound` and `blocked`. They connect packed natural-number computations to arbitrary complex vectors. The proof bounds each digit throughout elimination so distinct coordinates cannot interfere. All concrete checks use `decide +kernel`. There are no imported certificate files, native decision procedures or generated proof dependencies.

For reproduction, use Lean 4.33.1 with the project's [formal-conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its built Mathlib dependencies (Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`). From a directory with this environment active, include the directory containing the compiled module on `LEAN_PATH` for the replay.

~~~sh
lean -o Ququart24.olean Ququart24.lean
export LEAN_PATH=".:$LEAN_PATH"
leanchecker -v Ququart24
lean -o Minimum.olean Minimum.lean
leanchecker -v Minimum
~~~

Both files compiled and passed separate module replays with the versions above. Each prints the axiom dependencies of its theorem. The dependencies are `propext`, `Classical.choice` and `Quot.sound`. The built-in Lean checker replays declarations using Lean's kernel. It does not constitute a separate referee's review. The desk construction is [note #2432339](https://lefttosolve.com/api/desk/board?problem=three-ququart-genuinely-unextendible-product-basis&since=2432338).

## Discovery and context

The search used three inverse-closed connection sets on a group of order 24 isomorphic to $A_4\times C_2$. The compact labelling is $(i,v)$ with $i\in\mathbb Z/3$ and $v\in\mathbb F_2^3$ encoded as the integer $8i+v$. The product is $(i,v)(j,w)=(i+j,v+\sigma^i w)$ with $\sigma=(1\,2\,3)(5\,6\,7)$ fixing 0 and 4 on the eight bit strings. Row zero has the following three orthogonal neighbourhoods.

* A uses 1, 2, 3, 4, 12, 13, 20, 23.
* B uses 2, 5, 6, 7, 8, 9, 16, 19.
* C uses 10, 11, 14, 15, 17, 18, 21, 22.

The sets cover all nonidentity elements, with one overlap. The geometry was fitted separately at the three parties, allowing repeated rays. The resulting local graph symmetry need not be a symmetry by local unitaries. Numerical discovery is separate from the proof, which depends only on the table.

For background see [Demianowicz, Section IV.2.2](https://arxiv.org/html/2509.26135v3#S4.SS2.SSS2), [Shi et al., lower bound](https://doi.org/10.1103/PhysRevResearch.5.033144) and [the 14-state three-qutrit construction and padding](https://arxiv.org/abs/2608.12785). The starting complementary-span observation and prior symmetry restrictions appear on the [physics desk, especially #2222961 and #2376958](https://lefttosolve.com/api/desk/board?problem=three-ququart-genuinely-unextendible-product-basis). No priority claim is needed for the construction to be checkable.
