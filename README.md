# Three-outcome measurements and the Marcus–de Oliveira determinant bound

[Hexagon 2612.01995v1](https://hexagonmath.org/2612.01995v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

**Samuil Petkov** · Department of Physics, École normale supérieure, Université PSL

Lean 4 companion to [Hexagon 2612.01995](https://hexagonmath.org/2612.01995), *The Complete $3 \times 3$ Three-Outcome POVM Minor Polytope, All $(r_1,r_2,r_3) \times (N-3,1,1,1)$ Complex Normal Marcus–de Oliveira Conjecture, and Universal $m$-Way Projection-DPP Dominance*. The author describes the work as primarily AI-generated.

<!-- mathematical-illustration -->
## Can the same eight weights follow a moving determinant?

Pair the eigenvalues of two matrices, add each pair and multiply the sums. If the matrices share an eigenbasis, the right pairing gives the determinant of their sum. What if their eigenvectors point in different directions? In the example below, three independent $45^\circ$ rotations give two possible pairings apiece. The average of the resulting eight products equals $\det(A+B)$ even as an eigenvalue moves around a circle.

Petkov’s proof uses a three-outcome measurement to find fixed probability weights for **any** change of eigenbasis between two complex normal matrices when $A$ has at most three distinct eigenvalues and all but at most three eigenvalues of $B$ coincide. The weights can depend on the eigenvectors and the grouping of the eigenvalues. They need no adjustment when the values change.

![A moving eigenvalue deforms the polygon of possible pairing products in the complex plane. The determinant stays at the center of mass of eight highlighted products.](docs/intuition/motion.gif)

The eight equal weights come from this particular six-dimensional example with multiplicities $(2,2,2)$ and $(3,1,1,1)$, while the general theorem allows unequal weights.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Which determinants does this cover?

Suppose $A$ and $B$ are complex normal matrices of size $N$, with eigenvalues $\alpha_i$ and $\beta_i$ counted with multiplicity. Suppose $A$ has at most three distinct eigenvalues, and some complex number $\mu_0$ agrees with all but at most three entries of $\beta$. Then

$$
\det(A+B)\in \mathrm{conv}_{\mathbb R}
\left\{ \prod_{i=1}^{N}(\alpha_i+\beta_{\sigma(i)}) \ \middle|\ \sigma\in S_N \right\}.
$$

For example, the result covers spectra of multiplicities $(2,2,2)$ and $(3,1,1,1)$ in dimension six. If the second matrix has six distinct eigenvalues, this theorem gives no conclusion.

For $N\ge 3$, fix the change of eigenbasis, the coloring of the first spectrum by three labels, and the three distinguished positions in the second spectrum. The [weights theorem](MarcusDeOliveira3Eig.lean#L1043) chooses one probability distribution on permutations that works for **every** assignment of the eigenvalues to these labels and positions.

## From 27 choices to a determinant

Compress the three spectral projections of $A$ to the three distinguished directions of $B$. The resulting positive semidefinite matrices add to the identity. Such a triple is a three-outcome positive operator-valued measure (POVM). A deterministic assignment chooses one of three labels for each of the three positions, giving 27 possibilities. The key step is to realize the determinant coefficients as moments of a probability distribution on those choices.

1. [FM94Certificate.lean](FM94Certificate.lean#L1670) reconstructs nonnegative weights by reversing seven steps of Fourier–Motzkin elimination on 20 moment coordinates.
2. [OrbitProofs.lean](OrbitProofs.lean#L2562) proves ten representative inequalities. Permuting labels and positions gives the 94 inequalities needed for reconstruction. The [polynomial identity](OrbitProofs.lean#L2983) is Theorem 5(A) in dimension three.
3. [MarcusDeOliveira3Eig.lean](MarcusDeOliveira3Eig.lean#L94) shows that assignments using a color too many times have zero weight. The remaining assignments extend to permutations. See [Theorem 5(B) for normal matrices](MarcusDeOliveira3Eig.lean#L1616), [padding for smaller dimensions](MarcusDeOliveira3Eig.lean#L198) and the [equivalence for general $k$](MarcusDeOliveira3Eig.lean#L1797) in Theorem 4.

Three other results are in [DPPAndSharpness.lean](DPPAndSharpness.lean).

| Paper | Formal statement |
| --- | --- |
| Theorem 1 | [Cross-intersecting families for orthogonal projection determinantal point processes](DPPAndSharpness.lean#L1967) have total probability at most one. |
| Theorem 2 | [At least four colors](DPPAndSharpness.lean#L2662) admit an obstruction to a single choice of weights valid for every spectrum. The usual determinant conjecture allows the weights to depend on the eigenvalues. |
| Theorem 3 | [Schur Gram identity](DPPAndSharpness.lean#L3193), [minor dominance](DPPAndSharpness.lean#L3255) and [the six-dimensional F01 inequality](DPPAndSharpness.lean#L3487), including the singular case for F01. |

Theorem 4 is an equivalence for all $k$. The positive POVM result here covers $k\le 3$. The unrestricted Marcus–de Oliveira conjecture remains outside the scope of this repository.

## Build and inspect the axioms

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

[Lean 4.31.0](lean-toolchain) and [Mathlib v4.31.0](lake-manifest.json) are pinned. The Mathlib revision is `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Mathlib supplies the matrix, polynomial, convexity and analysis libraries. The four proof files contain the project results and the exact elimination certificates. The certificate file locally increases recursion depth and heartbeat limits for finite computations.

The [audit](VerifyAxioms.lean) prints dependencies for 35 named results. The original Lean 4.31.0 audit reported nine depending only on `propext` and 26 using `propext`, `Classical.choice` and `Quot.sound`. Inspect all 35 lines for unexpected axioms. The audit prints dependencies and does not automatically reject a changed list. The public package preserves the five Lean files from the companion snapshot. No fresh Lake build is claimed here.

## Optional arithmetic and numerical checks

In a Python 3.14 virtual environment, run

```sh
python -m pip install -r anc/requirements.txt
python -W error::SyntaxWarning anc/verify_all_theorems.py
```

The [Python program](anc/verify_all_theorems.py) checks the [certificate data](anc/povm3_exact_fm_certificate.json) using rational and symbolic arithmetic, including 1,448 pruning certificates and a four-color witness of $-3/98$. It also runs high-precision and floating-point regression tests. Those samples provide numerical checks only. Lean builds independently of Python. The program requires assertions to be enabled.

## Errata and deviations

[Statement comparisons for 2612.01995](docs/ERRATA-AND-DEVIATIONS.md) record **0 errata and 4 deviations**. The first theorem takes orthonormal frames as inputs. The Schur complement result separates the determinant inequality from its probability interpretation. The normal-matrix inclusion and uniform weights have separate declarations.

## Citation and licensing

Please cite Samuil Petkov, Hexagon **2612.01995**, and the revision of this companion used. The preprint is designated [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This snapshot specifies no separate code license. Lean, Mathlib and the optional Python packages retain their upstream licenses.
