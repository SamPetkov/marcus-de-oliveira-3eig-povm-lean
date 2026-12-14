# Errata and deviations

This comparison uses the submitted text of Samuil Petkov, [Hexagon 2612.01995](https://hexagonmath.org/2612.01995), identified by the SHA-256 of its LaTeX source, `07320b2798b167ee3ebbdfeae3b4523f5f2fced5e4af21ec34ce796b87d666ed`. Locations follow the five main theorem numbers. Each entry counts once. An erratum means a demonstrable error in the text. A change of representation, choice of proof route or difference in scope counts as a deviation. No erratum was identified in the main statements. The archived audit for the normal-matrix inclusion and the uniform-weights theorem lists `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| 2612.01995 | 0 | 4 |

## Three-outcome measurements and determinant bounds

### Errata

None.

### Deviations

1. **Theorem 1, projection inputs.** The paper starts with pairwise orthogonal projections $P_a$. [`mway_cross_intersecting_projection_dpp`](../DPPAndSharpness.lean#L1967) takes frames $V_a$ satisfying $V_a^*V_a=I$ and $V_a^*V_b=0$ for distinct labels. It forms $P_a=V_aV_a^*$ and compares the real parts of the principal determinants. Applying this formulation to given projections requires orthonormal bases for their ranges. The declaration also allows an empty family.
2. **Theorem 2, rational witness.** The paper describes a rational orthogonal witness, up to simultaneous permutation of coordinates. [`sharpness_four_distinct_eigenvalues`](../DPPAndSharpness.lean#L2662) asserts existence of a complex unitary with the obstruction. The proof inserts the displayed rational block `U4` on four representative coordinates. The exported conclusion does not include a separate rationality predicate on the entries.
3. **Theorem 3(a,b), Schur complement.** [`schur_gram_identity`](../DPPAndSharpness.lean#L3193) takes the block orthogonality relations explicitly. [`schur_complement_psd_minor_dominance`](../DPPAndSharpness.lean#L3255) accepts any matrix $S$ satisfying $SS^*\succeq I$ and produces a row isometry $Q$ with the required minor inequality. Its conclusion specifies neither the paper's particular inverse-square-root formula for $Q$ nor the probability notation. The [F01 specialization](../DPPAndSharpness.lean#L3487) states the six-dimensional inequality directly.
4. **Theorem 5(B), spectral inputs and quantifiers.** [`marcus_de_oliveira_normal_three_eig_N_minus_3`](../MarcusDeOliveira3Eig.lean#L1616) takes eigenvalue lists through factorizations of the two characteristic polynomials. The [weights declaration](../MarcusDeOliveira3Eig.lean#L1043) instead takes a unitary, a coloring and an injection of three positions. Its existential quantifier for the weights precedes every choice of eigenvalues. The injection enforces the dimension restriction for this stronger conclusion. The [swapped statement](../MarcusDeOliveira3Eig.lean#L1224) uses unitarily diagonalized matrices.

## Proof route

The reduction to a finite moment problem and the reverse direction by dilation follow the paper. [Integer certificate evaluation](../FM94Certificate.lean#L1566) checks the elimination steps inside Lean. [Representative inequalities](../OrbitProofs.lean#L2562) use identities for complex matrices and continuity at singular boundary points. The optional Python tests supply no hypotheses for the Lean development.

## Outside the scope of the comparison

The formal equivalence [`povm_k_3_iff_eigenvalue_independent_moc`](../MarcusDeOliveira3Eig.lean#L1797) leaves the general POVM assertion for $k\ge 4$ unresolved. The obstruction for four colors concerns a single choice of weights for all spectra. It gives no counterexample to the pointwise determinant inclusion.

## Reference-only sources

None. The comparison covers the submitted paper alone.
