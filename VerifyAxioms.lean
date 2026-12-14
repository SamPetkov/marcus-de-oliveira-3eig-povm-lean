/-
  VerifyAxioms.lean
  Axiom audit for all 35 exported theorems across:
    1. FM94Certificate.lean        (Module 1: Pure integer cone-certified FM elimination)
    2. OrbitProofs.lean            (Module 2: All 10 analytic 3x3 PSD orbit proofs & Theorem 5A)
    3. MarcusDeOliveira3Eig.lean   (Module 3: Theorems 4 & 5B + r_a < 3 support vanishing)
    4. DPPAndSharpness.lean        (Module 4: Theorems 1, 2, and 3)

  Every single theorem MUST depend strictly on a subset of
  `[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
  ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/
import FM94Certificate
import OrbitProofs
import MarcusDeOliveira3Eig
import DPPAndSharpness

-- Module 1: FM94Certificate.lean (12 theorems)
#print axioms POVM3.FM94.fm_step_lift
#print axioms POVM3.FM94.fm_step1_verified
#print axioms POVM3.FM94.fm_step2_verified
#print axioms POVM3.FM94.fm_step3_verified
#print axioms POVM3.FM94.fm_step4_verified
#print axioms POVM3.FM94.fm_step5_verified
#print axioms POVM3.FM94.fm_step6_verified
#print axioms POVM3.FM94.fm_step7_verified
#print axioms POVM3.FM94.b2_mul_r0_eq_id
#print axioms POVM3.FM94.exists_weights_of_facets94
#print axioms POVM3.FM94.all94_facets_in_10_orbits
#print axioms POVM3.FM94.all94_of_10_orbits

-- Module 2: OrbitProofs.lean (5 theorems — Theorem 5A)
#print axioms POVM3.orbitRep_nonneg
#print axioms POVM3.povmMoments_act
#print axioms POVM3.povm3_exists_weights
#print axioms POVM3.povm3_convex_hull
#print axioms POVM3.povm3_poly_identity

-- Module 3: MarcusDeOliveira3Eig.lean (10 theorems — Theorems 4 & 5B)
#print axioms MarcusDeOliveira3Eig.povm3_holds
#print axioms MarcusDeOliveira3Eig.support_vanishing_of_gram_rank
#print axioms MarcusDeOliveira3Eig.povmk_holds_of_le_three
#print axioms MarcusDeOliveira3Eig.moc_weights_of_compressedPOVM
#print axioms MarcusDeOliveira3Eig.marcus_de_oliveira_three_eig_N_minus_3_weights
#print axioms MarcusDeOliveira3Eig.marcus_de_oliveira_three_eig_N_minus_3
#print axioms MarcusDeOliveira3Eig.marcus_de_oliveira_three_eig_N_minus_3_swapped
#print axioms MarcusDeOliveira3Eig.exists_unitary_diagonal_of_normal_charpoly
#print axioms MarcusDeOliveira3Eig.marcus_de_oliveira_normal_three_eig_N_minus_3
#print axioms MarcusDeOliveira3Eig.povm_k_3_iff_eigenvalue_independent_moc

-- Module 4: DPPAndSharpness.lean (8 theorems — Theorems 1, 2, 3)
#print axioms DPPAndSharpness.extInner_listWedge_ofFn
#print axioms DPPAndSharpness.cauchy_binet_gram_det
#print axioms DPPAndSharpness.mway_cross_intersecting_projection_dpp
#print axioms DPPAndSharpness.U4_no_eig_indep_weights
#print axioms DPPAndSharpness.sharpness_four_distinct_eigenvalues
#print axioms DPPAndSharpness.schur_gram_identity
#print axioms DPPAndSharpness.schur_complement_psd_minor_dominance
#print axioms DPPAndSharpness.facet_F01_n6_222
