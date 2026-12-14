import OrbitProofs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Theorems 4 & 5B: All `(r₁, r₂, r₃) × (N - 3, 1, 1, 1)` Complex Normal Marcus–de Oliveira Conjecture

This module proves **Theorem 4** and **Theorem 5B** completely from `OrbitProofs.lean` (`Theorem 5A`):
1. **General `k × k` 3-Outcome POVMs & `k ≤ 3` Embedding:**
   Extends `POVM(3, 3)` (`povm3_poly_identity`) to all `k ≤ 3` by trivial block padding.
2. **Critical Support-Vanishing Theorem (`support_vanishing_of_gram_rank`):**
   If `A a = Uᴴ * U` factors through `ℂ^r` and `W ≥ 0` satisfies the `POVM(k, 3)` polynomial
   identity, then `W c = 0` whenever `#{j | c j = a} > r` (proved in ~25 lines via a single
   kernel vector of `A a + diag(1_{Jᶜ})`, zero limits or multivariate polynomials).
3. **Weinstein–Aronszajn Reduction & Complex Continuity Extension:**
   Reduces `det(D_λ + U D_μ Uᴴ)` to the compressed `k × k` POVM `A_a = Eᴴ P_a E` on the open
   locus `λ_a + μ₀ ≠ 0, μ_j ≠ μ₀`, and extends to ALL complex spectra (including singular
   `A + U B Uᴴ` and repeated eigenvalues) by 1-parameter real continuity `t → 0⁺`.
4. **Theorem 5B (`marcus_de_oliveira_three_eig_N_minus_3` & Normal-Matrix Form):**
   For ALL `N : ℕ`, ALL complex normal `A` with at most 3 distinct eigenvalues (arbitrary
   multiplicities `(r₁, r₂, r₃)`), ALL complex normal `B` with spectrum `(μ₀^{N-3}, μ₁, μ₂, μ₃)`
   (or any coarsening), and ALL `U ∈ U(N)`, `det(A + U B Uᴴ)` lies in the real convex hull of
   `{∏ i, (α i + β (σ i)) | σ ∈ S_N}` with eigenvalue-independent weights.
5. **Theorem 4 (`povm_k_3_iff_eigenvalue_independent_moc`):**
   Full equivalence between `POVM(k, 3)` and eigenvalue-independent `(r₁, r₂, r₃) × (N - k, 1^k)`
   Marcus–de Oliveira across all `N ≥ k`, including explicit `3k × 3k` Naimark dilation via
   unitary completion of `V = [S₀; S₁; S₂]`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace MarcusDeOliveira3Eig

/-! ### Section 1: General `k × k` 3-Outcome POVM Definitions & `k ≤ 3` Extension -/

/-- A `k × k` complex 3-outcome POVM: three PSD matrices summing to `I_k`. -/
def IsPOVMk3 {k : ℕ} (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  (∀ a : Fin 3, (A a).PosSemidef) ∧ A 0 + A 1 + A 2 = 1

/-- The `POVM(k, 3)` polynomial convex-hull property for a `k × k` 3-outcome POVM `A`. -/
def HasPOVMk3Weights {k : ℕ} (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∃ W : (Fin k → Fin 3) → ℝ,
    (∀ c, 0 ≤ W c) ∧
    (∑ c : Fin k → Fin 3, W c = 1) ∧
    ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j)

/-- Universal `POVM(k, 3)` property for dimension `k`. -/
def POVMk3Holds (k : ℕ) : Prop :=
  ∀ A : Fin 3 → Matrix (Fin k) (Fin k) ℂ, IsPOVMk3 A → HasPOVMk3Weights A

/-- **Theorem 5A repackaged:** `POVM(3, 3)` holds universally. -/
theorem povm3_holds : POVMk3Holds 3 := by
  intro A hA
  have h3 : POVM3.IsPOVM3 (A 0) (A 1) (A 2) := ⟨hA.1 0, hA.1 1, hA.1 2, hA.2⟩
  exact POVM3.povm3_poly_identity h3

/-- Helper: `det (1 + X * Y) = det (1 + Y * X)` (Weinstein–Aronszajn identity). -/
lemma det_one_add_mul_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    (1 + X * Y).det = (1 + Y * X).det := by
  have h1 : Matrix.fromBlocks (1 : Matrix m m ℂ) X 0 (1 : Matrix n n ℂ) *
      Matrix.fromBlocks (1 : Matrix m m ℂ) (-X) Y (1 : Matrix n n ℂ) =
      Matrix.fromBlocks (1 + X * Y) 0 Y 1 := by
    simp [Matrix.fromBlocks_multiply]
  have h2 : Matrix.fromBlocks (1 : Matrix m m ℂ) (-X) Y (1 : Matrix n n ℂ) *
      Matrix.fromBlocks (1 : Matrix m m ℂ) X 0 (1 : Matrix n n ℂ) =
      Matrix.fromBlocks 1 0 Y (1 + Y * X) := by
    simp [Matrix.fromBlocks_multiply, add_comm]
  have hd1 := congrArg Matrix.det h1
  have hd2 := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, mul_one] at hd1 hd2
  exact hd1.symm.trans hd2

/-! ### Section 2: Critical Support-Vanishing Theorem (`r_a < k`) -/

/-- **Support-Vanishing Theorem:** If `A a = Uᴴ * U` factors through `ℂ^r` (`U : r × k`) and
nonnegative weights `W` satisfy the `POVM(k, 3)` polynomial identity, then `W c = 0` for EVERY
coloring `c : Fin k → Fin 3` assigning color `a` to strictly more than `r` positions! -/
theorem support_vanishing_of_gram_rank {k r : ℕ}
    {A : Fin 3 → Matrix (Fin k) (Fin k) ℂ}
    {W : (Fin k → Fin 3) → ℝ}
    (hW_nn : ∀ c, 0 ≤ W c)
    (hpoly : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j))
    (a : Fin 3) (U : Matrix (Fin r) (Fin k) ℂ) (hAa : A a = Uᴴ * U)
    (c : Fin k → Fin 3) (hgt : r < (Finset.univ.filter fun j : Fin k => c j = a).card) :
    W c = 0 := by
  set J : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c j = a
  set eJ := J.orderIsoOfFin rfl
  -- Linear map `L : (Fin J.card → ℂ) → (Fin r → ℂ)` given by restricting columns of `U` to `J`
  let L : (Fin J.card → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun x i => ∑ t : Fin J.card, U i (eJ t).1 * x t
      map_add' := fun x y => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  have hex_x : ∃ x : Fin J.card → ℂ, x ≠ 0 ∧ L x = 0 := by
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨x₁, x₂, hLx, hne⟩ := hnotinj
    refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, hLx, sub_self]
  obtain ⟨x, hx_ne, hLx⟩ := hex_x
  -- Lift `x` by zero-padding outside `J` to `v : Fin k → ℂ`
  let v : Fin k → ℂ := fun j => if hj : j ∈ J then x (eJ.symm ⟨j, hj⟩) else 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx_ne
    funext t
    have ht := congrFun hv0 (eJ t).1
    simp only [v, (eJ t).2, ↓reduceDIte, Pi.zero_apply] at ht
    rw [Subtype.eta, OrderIso.symm_apply_apply] at ht
    exact ht
  have hUv : U.mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hfilt : ∑ j : Fin k, U i j * v j = ∑ j ∈ J, U i j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
      simp [v, hj]
    rw [hfilt, ← Finset.sum_coe_sort J (fun j => U i j * v j)]
    have heqv := Fintype.sum_equiv eJ.toEquiv
      (fun t : Fin J.card => U i (eJ t).1 * x t)
      (fun y : J => U i y.1 * v y.1)
      (fun t => by simp [v, (eJ t).2])
    rw [← heqv]
    exact congrFun hLx i
  let xvec : Fin 3 → ℂ := fun b => if b = a then 1 else 0
  let βvec : Fin k → ℂ := fun j => if j ∈ J then 0 else 1
  have hmat_eq : xvec 0 • A 0 + xvec 1 • A 1 + xvec 2 • A 2 + Matrix.diagonal βvec =
      A a + Matrix.diagonal βvec := by
    fin_cases a <;> simp [xvec]
  have hker : (A a + Matrix.diagonal βvec).mulVec v = 0 := by
    rw [Matrix.add_mulVec, hAa, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero, zero_add]
    funext j
    simp only [Matrix.mulVec_diagonal, βvec, v, Pi.zero_apply]
    by_cases hj : j ∈ J <;> simp [hj]
  have hdet0 : (A a + Matrix.diagonal βvec).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
  have hspec := hpoly xvec βvec
  rw [hmat_eq, hdet0] at hspec
  -- Every term on the RHS is a real nonnegative number; the `c`-term is `W c * 1 = W c`!
  let valR : (Fin k → Fin 3) → ℝ := fun c' =>
    ∏ j : Fin k, ((if c' j = a then (1 : ℝ) else 0) + (if j ∈ J then 0 else 1))
  have hval_cast : ∀ c' : Fin k → Fin 3,
      ∏ j : Fin k, (xvec (c' j) + βvec j) = (valR c' : ℂ) := by
    intro c'
    dsimp only [valR, xvec, βvec]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : c' j = a <;> by_cases h2 : j ∈ J <;> simp [h1, h2]
  have hval_nn : ∀ c' : Fin k → Fin 3, 0 ≤ valR c' := fun c' =>
    Finset.prod_nonneg fun j _ => by
      by_cases h1 : c' j = a <;> by_cases h2 : j ∈ J <;> simp [h1, h2]
  have hval_c : valR c = 1 := by
    dsimp only [valR]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases h1 : c j = a
    · have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      simp [h1, hj]
    · have hj : j ∉ J := fun h => h1 (Finset.mem_filter.mp h).2
      simp [h1, hj]
  have hsum_zero : ∑ c' : Fin k → Fin 3, W c' * valR c' = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, Complex.ofReal_sum]
    symm
    calc (0 : ℂ) = ∑ c' : Fin k → Fin 3, (W c' : ℂ) * ∏ j : Fin k, (xvec (c' j) + βvec j) := hspec
      _ = ∑ c' : Fin k → Fin 3, ((W c' * valR c' : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun c' _ => by rw [hval_cast, Complex.ofReal_mul]
  have hterm0 : W c * valR c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => mul_nonneg (hW_nn c') (hval_nn c')).mp
      hsum_zero c (Finset.mem_univ c)
  simpa [hval_c] using hterm0

/-- **Padding `k ≤ 3` to `3 × 3`:** `POVM(k, 3)` holds for ALL `k ≤ 3` (`k = 0, 1, 2, 3`)! -/
theorem povmk_holds_of_le_three {k : ℕ} (hk : k ≤ 3) : POVMk3Holds k := by
  intro A hA
  -- Embed `A` into a `3 × 3` POVM by padding color 0 with `1` and colors 1, 2 with `0`
  let padMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun a i j =>
    if hi : i.val < k then
      if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if a = 0 ∧ i = j then 1 else 0
  have hpad_psd : ∀ a : Fin 3, (padMat a).PosSemidef := by
    intro a
    rw [POVM3.posSemidef_iff_herm_quad_re]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, padMat]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [hi, hj, ↓reduceDIte]
        have hh := congrFun (congrFun (hA.1 a).isHermitian ⟨i.val, hi⟩) ⟨j.val, hj⟩
        simpa [Matrix.conjTranspose_apply] using hh
      · simp [hi, hj, show j ≠ i from fun h => hj (h ▸ hi)]
      · simp [hi, hj, show i ≠ j from fun h => hi (h ▸ hj)]
      · by_cases hij : i = j
        · subst hij; by_cases ha0 : a = 0 <;> simp [hi, ha0]
        · simp [hi, hj, hij, Ne.symm hij]
    · let v' : Fin k → ℂ := fun t => v ⟨t.val, by omega⟩
      have hquad : star v ⬝ᵥ (padMat a).mulVec v =
          star v' ⬝ᵥ (A a).mulVec v' +
          (if a = 0 then ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ i.val < k),
            (Complex.normSq (v i) : ℂ) else 0) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, padMat]
        have hsplit : ∀ i : Fin 3,
            star (v i) * ∑ j : Fin 3,
              (if hi : i.val < k then
                if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
              else if a = 0 ∧ i = j then 1 else 0) * v j =
            (if hi : i.val < k then
              star (v i) * ∑ t : Fin k, A a ⟨i.val, hi⟩ t * v' t
            else if a = 0 then (Complex.normSq (v i) : ℂ) else 0) := by
          intro i
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]
            congr 1
            have hsum_j : ∑ j : Fin 3, (if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * v j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j.val < k),
                  (if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * v j := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
              have hj' : ¬ j.val < k := by simpa using hj
              simp [hj']
            rw [hsum_j]
            symm
            refine Finset.sum_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
              (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
              (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
              (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun t _ => by simp [t.isLt, v'])
          · simp only [hi, ↓reduceDIte]
            by_cases ha0 : a = 0
            · simp only [ha0, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
            · simp [ha0]
        simp_rw [hsplit]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 3 => i.val < k)]
        congr 1
        · symm
          refine Finset.sum_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
            (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun t _ => by simp [t.isLt, v'])
        · by_cases ha0 : a = 0
          · simp only [ha0, ↓reduceIte]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : ¬ i.val < k := (Finset.mem_filter.mp hi).2
            simp [hi']
          · simp only [ha0, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : ¬ i.val < k := (Finset.mem_filter.mp hi).2
            simp [hi']
      rw [hquad, Complex.add_re]
      have h1 : 0 ≤ (star v' ⬝ᵥ (A a).mulVec v').re :=
        POVM3.posSemidef_quad_re_nonneg (hA.1 a) v'
      have h2 : 0 ≤ (if a = 0 then ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ i.val < k),
            (Complex.normSq (v i) : ℂ) else 0).re := by
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte, POVM3.re_sum, Complex.ofReal_re]
          exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        · simp [ha0]
      linarith
  have hpad_sum : padMat 0 + padMat 1 + padMat 2 = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, padMat]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      have hs := congrFun (congrFun hA.2 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.add_apply, Matrix.one_apply] at hs
      have hiff : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ ↔ i = j := by
        constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
      simpa [hiff] using hs
    · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi)]
    · simp [hi, show i ≠ j from fun h => hi (h ▸ hj)]
    · by_cases hij : i = j <;> simp [hi, hj, hij]
  obtain ⟨W3, hW3_nn, hW3_sum, hW3_poly⟩ := povm3_holds padMat ⟨hpad_psd, hpad_sum⟩
  -- For any `c3 : Fin 3 → Fin 3` with `c3 j ≠ 0` for some `j ≥ k`, `W3 c3 = 0`!
  have hW3_zero : ∀ c3 : Fin 3 → Fin 3, (∃ j : Fin 3, ¬ j.val < k ∧ c3 j ≠ 0) → W3 c3 = 0 := by
    intro c3 ⟨j₀, hj₀, hne0⟩
    let xvec : Fin 3 → ℂ := ![0, 1, 1]
    let βvec : Fin 3 → ℂ := fun j => if j = j₀ then 0 else 1
    have hrow0 : ∀ l : Fin 3, (xvec 0 • padMat 0 + xvec 1 • padMat 1 + xvec 2 • padMat 2 +
        Matrix.diagonal βvec) j₀ l = 0 := by
      intro l
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
        xvec, βvec, padMat, hj₀, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
      by_cases hl : j₀ = l <;> simp [hl]
    have hdet0 : (xvec 0 • padMat 0 + xvec 1 • padMat 1 + xvec 2 • padMat 2 +
        Matrix.diagonal βvec).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero j₀ hrow0
    have hspec := hW3_poly xvec βvec
    rw [hdet0] at hspec
    let valR : (Fin 3 → Fin 3) → ℝ := fun c' =>
      ∏ j : Fin 3, ((if c' j = 0 then (0 : ℝ) else 1) + (if j = j₀ then 0 else 1))
    have hvc : ∀ c' : Fin 3 → Fin 3,
        ∏ j : Fin 3, (xvec (c' j) + βvec j) = (valR c' : ℂ) := by
      intro c'; dsimp only [valR, xvec, βvec]; rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      generalize c' j = b
      fin_cases b <;> by_cases hj : j = j₀ <;> simp [hj]
    have hvn : ∀ c' : Fin 3 → Fin 3, 0 ≤ valR c' := fun c' =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
    have hvpos : 0 < valR c3 :=
      Finset.prod_pos fun j _ => by
        by_cases hj : j = j₀
        · subst hj; simp [hne0]
        · split_ifs <;> norm_num
    have hsum0 : ∑ c' : Fin 3 → Fin 3, W3 c' * valR c' = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero, Complex.ofReal_sum]
      symm
      calc (0 : ℂ) = ∑ c' : Fin 3 → Fin 3, (W3 c' : ℂ) * ∏ j : Fin 3, (xvec (c' j) + βvec j) := hspec
        _ = ∑ c' : Fin 3 → Fin 3, ((W3 c' * valR c' : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun c' _ => by rw [hvc, Complex.ofReal_mul]
    have ht0 : W3 c3 * valR c3 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => mul_nonneg (hW3_nn c') (hvn c')).mp
        hsum0 c3 (Finset.mem_univ c3)
    exact (mul_eq_zero.mp ht0).resolve_right (ne_of_gt hvpos)
  -- Push forward `W3` to `Fin k → Fin 3` via extension by `0` outside `< k`
  let extC : (Fin k → Fin 3) → (Fin 3 → Fin 3) := fun c j =>
    if hj : j.val < k then c ⟨j.val, hj⟩ else 0
  have hext_inj : Function.Injective extC := by
    intro c₁ c₂ heq
    funext t
    have h := congrFun heq ⟨t.val, by omega⟩
    simpa [extC, t.isLt] using h
  let W : (Fin k → Fin 3) → ℝ := fun c => W3 (extC c)
  have hsum_restrict : ∀ f : (Fin 3 → Fin 3) → ℂ,
      (∑ c3 : Fin 3 → Fin 3, (W3 c3 : ℂ) * f c3) =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * f (extC c) := by
    intro f
    have hsupp : ∑ c3 : Fin 3 → Fin 3, (W3 c3 : ℂ) * f c3 =
        ∑ c3 ∈ Finset.univ.image extC, (W3 c3 : ℂ) * f c3 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c3 _ hc3 => ?_
      have hbad : ∃ j : Fin 3, ¬ j.val < k ∧ c3 j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hc3
        refine Finset.mem_image.mpr ⟨fun t => c3 ⟨t.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j.val < k
        · simp [extC, hj]
        · simp [extC, hj, hall j (Nat.le_of_not_lt hj)]
      simp [hW3_zero c3 hbad]
    rw [hsupp, Finset.sum_image (fun _ _ _ _ h => hext_inj h)]
  refine ⟨W, fun c => hW3_nn _, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h1 := hsum_restrict (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1, ← Complex.ofReal_sum, hW3_sum, Complex.ofReal_one]
  · intro x β
    let β3 : Fin 3 → ℂ := fun j => if hj : j.val < k then β ⟨j.val, hj⟩ else 1 - x 0
    have hspec := hW3_poly x β3
    rw [hsum_restrict] at hspec
    have hrhs : ∀ c : Fin k → Fin 3,
        ∏ j : Fin 3, (x (extC c j) + β3 j) = ∏ t : Fin k, (x (c t) + β t) := by
      intro c
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 3 => j.val < k)]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => ¬ j.val < k), (x (extC c j) + β3 j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hj' : ¬ j.val < k := (Finset.mem_filter.mp hj).2
        simp [extC, β3, hj']
      rw [h2, mul_one]
      symm
      refine Finset.prod_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
        (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by simp [extC, β3, t.isLt])
    simp_rw [hrhs] at hspec
    -- LHS is block-diagonal `(x₀ A₀ + x₁ A₁ + x₂ A₂ + diag β) ⊕ I_{3-k}`, so same determinant!
    let M3 : Matrix (Fin 3) (Fin 3) ℂ :=
      x 0 • padMat 0 + x 1 • padMat 1 + x 2 • padMat 2 + Matrix.diagonal β3
    let Mk : Matrix (Fin k) (Fin k) ℂ :=
      x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β
    have hdet_eq : M3.det = Mk.det := by
      -- Reindex `Fin 3 ≃ Fin k ⊕ Fin (3 - k)` and use `Matrix.det_fromBlocks_zero₂₁`
      let e : Fin k ⊕ Fin (3 - k) ≃ Fin 3 :=
        (finSumFinEquiv (m := k) (n := 3 - k)).trans (finCongr (by omega))
      rw [← Matrix.det_reindex_self e.symm M3]
      have hblk : Matrix.reindex e.symm e.symm M3 = Matrix.fromBlocks Mk 0 0 1 := by
        ext p q
        cases p with
        | inl i =>
          cases q with
          | inl j =>
            have hi : (e (Sum.inl i)).val = i.val := by simp [e]
            have hj : (e (Sum.inl j)).val = j.val := by simp [e]
            have hil : (e (Sum.inl i)).val < k := by omega
            have hjl : (e (Sum.inl j)).val < k := by omega
            have hij : e (Sum.inl i) = e (Sum.inl j) ↔ i = j := by simp
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₁₁, M3, Mk, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul, padMat, β3, hil, hjl, ↓reduceDIte, hij]
            have hfi : (⟨(e (Sum.inl i)).val, hil⟩ : Fin k) = i := Fin.ext hi
            have hfj : (⟨(e (Sum.inl j)).val, hjl⟩ : Fin k) = j := Fin.ext hj
            simp [hfi, hfj]
          | inr j =>
            have hil : (e (Sum.inl i)).val < k := by simp [e]
            have hjl : ¬ (e (Sum.inr j)).val < k := by simp [e]
            have hne : e (Sum.inl i) ≠ e (Sum.inr j) := by intro h; exact Sum.inl_ne_inr (e.injective h)
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M3, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul, padMat, β3, hil, hjl, ↓reduceDIte, hne,
              ↓reduceIte, mul_zero, add_zero]
        | inr i =>
          cases q with
          | inl j =>
            have hil : ¬ (e (Sum.inr i)).val < k := by simp [e]
            have hne : e (Sum.inr i) ≠ e (Sum.inl j) := by intro h; exact Sum.inr_ne_inl (e.injective h)
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M3, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul, padMat, β3, hil, ↓reduceDIte, hne,
              and_false, ↓reduceIte, mul_zero, add_zero]
          | inr j =>
            have hil : ¬ (e (Sum.inr i)).val < k := by simp [e]
            have hij : e (Sum.inr i) = e (Sum.inr j) ↔ i = j := by simp
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₂₂, Matrix.one_apply, M3, Matrix.add_apply,
              Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, padMat, β3, hil, ↓reduceDIte,
              hij]
            by_cases h : i = j <;> simp [h]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hdet_eq.symm.trans hspec

/-! ### Section 3: Compressed `k × k` POVM, Matrix Determinant Lemma, and Continuity Extension -/

/-- The `k × k` compressed 3-outcome POVM `(Eᴴ P₀ E, Eᴴ P₁ E, Eᴴ P₂ E)` extracted from
an `N × N` unitary `U`, a 3-coloring `color : Fin N → Fin 3` of rows, and `k` distinguished
columns `B_idx : Fin k ↪ Fin N`. -/
def compressedPOVM {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) : Fin 3 → Matrix (Fin k) (Fin k) ℂ :=
  fun a j₁ j₂ =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = a),
      star (U i (B_idx j₁)) * U i (B_idx j₂)

/-- Gram factor `U_a : Matrix (Fin r_a) (Fin k) ℂ` of `compressedPOVM U color B_idx a`. -/
def compressedGram {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) (a : Fin 3) :
    Matrix (Fin (Finset.univ.filter (fun i : Fin N => color i = a)).card) (Fin k) ℂ :=
  let Sa := Finset.univ.filter (fun i : Fin N => color i = a)
  fun t j => U ((Sa.orderIsoOfFin rfl t).1) (B_idx j)

lemma compressedPOVM_eq_gram {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) (a : Fin 3) :
    compressedPOVM U color B_idx a =
      (compressedGram U color B_idx a)ᴴ * compressedGram U color B_idx a := by
  ext j₁ j₂
  set Sa := Finset.univ.filter (fun i : Fin N => color i = a)
  simp only [compressedPOVM, compressedGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.sum_coe_sort Sa (fun i => star (U i (B_idx j₁)) * U i (B_idx j₂))]
  exact (Fintype.sum_equiv (Sa.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl).symm

lemma compressedPOVM_isPOVM {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) :
    IsPOVMk3 (compressedPOVM U color B_idx) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  refine ⟨fun a => ?_, ?_⟩
  · rw [compressedPOVM_eq_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · ext j₁ j₂
    simp only [Matrix.add_apply, Matrix.one_apply, compressedPOVM]
    have hsum_all :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 0), star (U i (B_idx j₁)) * U i (B_idx j₂)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 1), star (U i (B_idx j₁)) * U i (B_idx j₂)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 2), star (U i (B_idx j₁)) * U i (B_idx j₂)) =
        ∑ i : Fin N, star (U i (B_idx j₁)) * U i (B_idx j₂) := by
      have hpart : ∀ i : Fin N,
          (if color i = 0 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) +
          (if color i = 1 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) +
          (if color i = 2 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) =
          star (U i (B_idx j₁)) * U i (B_idx j₂) := fun i => by
        generalize color i = b; fin_cases b <;> simp
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib, hpart]
    rw [hsum_all]
    have hentry := congrFun (congrFun hU' (B_idx j₁)) (B_idx j₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
    have hiff : B_idx j₁ = B_idx j₂ ↔ j₁ = j₂ := B_idx.injective.eq_iff
    simpa [hiff] using hentry

/-- The full `N`-tuple of `B`-eigenvalues given bulk value `μ₀` and `k` distinguished values `μ`
placed at positions `B_idx : Fin k ↪ Fin N`. -/
def fullBSpec {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ) : Fin N → ℂ :=
  fun l => if h : ∃ j : Fin k, B_idx j = l then μ (Classical.choose h) else μ₀

lemma fullBSpec_apply_mem {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ) (j : Fin k) :
    fullBSpec B_idx μ₀ μ (B_idx j) = μ j := by
  have hex : ∃ t : Fin k, B_idx t = B_idx j := ⟨j, rfl⟩
  simp only [fullBSpec, hex, ↓reduceDIte]
  congr 1
  exact B_idx.injective (Classical.choose_spec hex)

lemma fullBSpec_apply_notMem {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ)
    {l : Fin N} (hl : l ∉ Finset.univ.image B_idx) :
    fullBSpec B_idx μ₀ μ l = μ₀ := by
  have hnex : ¬ ∃ j : Fin k, B_idx j = l := by
    intro ⟨j, hj⟩; exact hl (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  simp [fullBSpec, hnex]

/-- Exact Matrix Determinant Lemma identity on the non-vanishing locus `λ_a + μ₀ ≠ 0, μ_j ≠ μ₀`. -/
lemma det_reduction_open {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ)
    (hlam : ∀ a : Fin 3, lam a + μ₀ ≠ 0) (hΔ : ∀ j : Fin k, μ j - μ₀ ≠ 0) :
    (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
      (∏ a : Fin 3, (lam a + μ₀) ^ (Finset.univ.filter fun i : Fin N => color i = a).card) *
      (∏ j : Fin k, (μ j - μ₀)) *
      ((lam 0 + μ₀)⁻¹ • compressedPOVM U color B_idx 0 +
       (lam 1 + μ₀)⁻¹ • compressedPOVM U color B_idx 1 +
       (lam 2 + μ₀)⁻¹ • compressedPOVM U color B_idx 2 +
       Matrix.diagonal (fun j => (μ j - μ₀)⁻¹)).det := by
  let E : Matrix (Fin N) (Fin k) ℂ := fun i j => U i (B_idx j)
  let Δ : Fin k → ℂ := fun j => μ j - μ₀
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => lam (color i) + μ₀)
  let Dinv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (lam (color i) + μ₀)⁻¹)
  have hshift : Matrix.diagonal (fun i => lam (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ = D + E * Matrix.diagonal Δ * Eᴴ := by
    have hdiag_split : Matrix.diagonal (fullBSpec B_idx μ₀ μ) =
        μ₀ • (1 : Matrix (Fin N) (Fin N) ℂ) + Matrix.diagonal (fun l => fullBSpec B_idx μ₀ μ l - μ₀) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU]
    have hE_eq : U * Matrix.diagonal (fun l => fullBSpec B_idx μ₀ μ l - μ₀) * Uᴴ =
        E * Matrix.diagonal Δ * Eᴴ := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, E, Δ,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsub : ∑ x : Fin N, U p x * (fullBSpec B_idx μ₀ μ x - μ₀) * star (U q x) =
          ∑ x ∈ Finset.univ.image B_idx, U p x * (fullBSpec B_idx μ₀ μ x - μ₀) * star (U q x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [fullBSpec_apply_notMem B_idx μ₀ μ hx, sub_self, mul_zero, zero_mul]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => B_idx.injective h)]
      refine Finset.sum_congr rfl fun j _ => by rw [fullBSpec_apply_mem]
    rw [hE_eq, ← add_assoc]
    congr 1
    ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hlam (color _))
  have hfact1 : D + E * Matrix.diagonal Δ * Eᴴ = D * (1 + (Dinv * E * Matrix.diagonal Δ) * Eᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D,
        ← Matrix.mul_assoc D, hDDinv, Matrix.one_mul, Matrix.mul_assoc]
  have hDdet : D.det = ∏ a : Fin 3, (lam a + μ₀) ^ (Finset.univ.filter fun i : Fin N => color i = a).card := by
    rw [Matrix.det_diagonal]
    have hsplit : ∀ i : Fin N, lam (color i) + μ₀ =
        (if color i = 0 then lam 0 + μ₀ else 1) *
        (if color i = 1 then lam 1 + μ₀ else 1) *
        (if color i = 2 then lam 2 + μ₀ else 1) := fun i => by
      generalize color i = b; fin_cases b <;> simp
    simp_rw [hsplit]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Fin.prod_univ_three]
  have hcomp_eq : Eᴴ * Dinv * E =
      (lam 0 + μ₀)⁻¹ • compressedPOVM U color B_idx 0 +
      (lam 1 + μ₀)⁻¹ • compressedPOVM U color B_idx 1 +
      (lam 2 + μ₀)⁻¹ • compressedPOVM U color B_idx 2 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, E, Dinv, compressedPOVM, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    have hpart : ∀ i : Fin N,
        star (U i (B_idx j₁)) * (lam (color i) + μ₀)⁻¹ * U i (B_idx j₂) =
        (if color i = 0 then (lam 0 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) +
        (if color i = 1 then (lam 1 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) +
        (if color i = 2 then (lam 2 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) :=
      fun i => by generalize color i = b; fin_cases b <;> simp <;> ring
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_filter]
  have hfact2 : (1 + Eᴴ * (Dinv * E * Matrix.diagonal Δ)).det =
      (∏ j : Fin k, Δ j) * (Eᴴ * Dinv * E + Matrix.diagonal (fun j => (Δ j)⁻¹)).det := by
    have hΔinv : Matrix.diagonal (fun j => (Δ j)⁻¹) * Matrix.diagonal Δ = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      exact inv_mul_cancel₀ (hΔ _)
    have hmul : (Eᴴ * Dinv * E + Matrix.diagonal (fun j => (Δ j)⁻¹)) * Matrix.diagonal Δ =
        1 + Eᴴ * (Dinv * E * Matrix.diagonal Δ) := by
      rw [Matrix.add_mul, hΔinv, add_comm]
      simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  rw [hshift, hfact1, Matrix.det_mul, det_one_add_mul_comm, hfact2, hDdet, hcomp_eq]
  ring

/-- Helper: color multiplicity count `#{j : Fin k | c j = a}`. -/
def colorCount {k : ℕ} (c : Fin k → Fin 3) (a : Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin k => c j = a).card

/-- Construct an explicit permutation `σ : Equiv.Perm (Fin N)` realizing a valid coloring `c`
together with its color-preservation property `color (σ⁻¹ (B_idx j)) = c j`. -/
def permOfValidColoringPack {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3, colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card) :
    { σ : Equiv.Perm (Fin N) // ∀ j : Fin k, color (σ.symm (B_idx j)) = c j } := by
  classical
  -- Map each `j : Fin k` into the `colorCount`-th slot of `S_{c j}`
  let Ja (a : Fin 3) : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c j = a
  let Sa (a : Fin 3) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => color i = a
  let f : Fin k → Fin N := fun j =>
    let a := c j
    let idx : Fin (Ja a).card := ((Ja a).orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a) idx)).1
  have hf_color : ∀ j : Fin k, color (f j) = c j := fun j =>
    (Finset.mem_filter.mp ((Sa (c j)).orderIsoOfFin rfl _).2).2
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have ha : c j₁ = c j₂ := by rw [← hf_color j₁, ← hf_color j₂, heq]
    have hgen : ∀ (a : Fin 3) (h1 : c j₁ = a) (h2 : c j₂ = a),
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h1⟩⟩))).1 =
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩))).1 →
        j₁ = j₂ := by
      intro a h1 h2 hval
      have hcast := ((Sa a).orderIsoOfFin rfl).injective (Subtype.ext hval)
      have hidx : ((Ja a).orderIsoOfFin rfl).symm ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h1⟩⟩ =
          ((Ja a).orderIsoOfFin rfl).symm ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩ :=
        Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val hcast)
      exact congrArg Subtype.val (((Ja a).orderIsoOfFin rfl).symm.injective hidx)
    have hstep : ∀ (a : Fin 3) (h2 : c j₂ = a),
        ((Sa (c j₂)).orderIsoOfFin rfl (Fin.castLE (hvalid (c j₂))
          (((Ja (c j₂)).orderIsoOfFin rfl).symm ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, rfl⟩⟩))).1 =
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩))).1 := by
      intro a h2; subst h2; rfl
    exact hgen (c j₁) rfl ha.symm (heq.trans (hstep (c j₁) ha.symm))
  let fEmb : Fin k ↪ Fin N := ⟨f, hf_inj⟩
  let Aset : Finset (Fin N) := Finset.univ.image fEmb
  let Bset : Finset (Fin N) := Finset.univ.image B_idx
  have hcard_eq : (Finset.univ \ Aset).card = (Finset.univ \ Bset).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ fEmb.injective,
        Finset.card_image_of_injective _ B_idx.injective]
  let gComp : {x : Fin N // x ∉ Aset} ≃ {y : Fin N // y ∉ Bset} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      have hA : (Finset.univ.filter fun x : Fin N => x ∉ Aset) = Finset.univ \ Aset := by
        ext x; simp
      have hB : (Finset.univ.filter fun y : Fin N => y ∉ Bset) = Finset.univ \ Bset := by
        ext y; simp
      rw [hA, hB, hcard_eq])
  let fwd : Fin N → Fin N := fun i =>
    if h : i ∈ Aset then B_idx (Classical.choose (Finset.mem_image.mp h))
    else (gComp ⟨i, h⟩).1
  let bwd : Fin N → Fin N := fun l =>
    if h : l ∈ Bset then fEmb (Classical.choose (Finset.mem_image.mp h))
    else (gComp.symm ⟨l, h⟩).1
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun i => by
        dsimp only [fwd, bwd]
        by_cases h : i ∈ Aset
        · rw [dif_pos h]
          set j := Classical.choose (Finset.mem_image.mp h)
          have hj : fEmb j = i := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hBmem : B_idx j ∈ Bset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [dif_pos hBmem]
          have hch : Classical.choose (Finset.mem_image.mp hBmem) = j :=
            B_idx.injective (Classical.choose_spec (Finset.mem_image.mp hBmem)).2
          rw [hch, hj]
        · rw [dif_neg h]
          have hnotB : (gComp ⟨i, h⟩).1 ∉ Bset := (gComp ⟨i, h⟩).2
          rw [dif_neg hnotB]
          exact congrArg Subtype.val (gComp.symm_apply_apply ⟨i, h⟩)
      right_inv := fun l => by
        dsimp only [fwd, bwd]
        by_cases h : l ∈ Bset
        · rw [dif_pos h]
          set j := Classical.choose (Finset.mem_image.mp h)
          have hj : B_idx j = l := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hAmem : fEmb j ∈ Aset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [dif_pos hAmem]
          have hch : Classical.choose (Finset.mem_image.mp hAmem) = j :=
            fEmb.injective (Classical.choose_spec (Finset.mem_image.mp hAmem)).2
          rw [hch, hj]
        · rw [dif_neg h]
          have hnotA : (gComp.symm ⟨l, h⟩).1 ∉ Aset := (gComp.symm ⟨l, h⟩).2
          rw [dif_neg hnotA]
          exact congrArg Subtype.val (gComp.apply_symm_apply ⟨l, h⟩) }
  refine ⟨σ, fun j => ?_⟩
  have hBmem : B_idx j ∈ Bset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hsymm : σ.symm (B_idx j) = f j := by
    change bwd (B_idx j) = f j
    dsimp only [bwd]
    rw [dif_pos hBmem]
    have hj' : Classical.choose (Finset.mem_image.mp hBmem) = j :=
      B_idx.injective (Classical.choose_spec (Finset.mem_image.mp hBmem)).2
    rw [hj']; rfl
  rw [hsymm, hf_color j]

def permOfValidColoring {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3, colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card) :
    Equiv.Perm (Fin N) :=
  (permOfValidColoringPack color B_idx c hvalid).1

lemma prod_permOfValidColoring {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3, colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card)
    (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ) :
    ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (permOfValidColoring color B_idx c hvalid i)) =
      (∏ a : Fin 3, (lam a + μ₀) ^ ((Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a)) *
      (∏ j : Fin k, (lam (c j) + μ j)) := by
  classical
  set σ := permOfValidColoring color B_idx c hvalid
  -- Split the product over `Fin N` into `σ⁻¹(range B_idx)` and its complement!
  let Bset : Finset (Fin N) := Finset.univ.image B_idx
  let Aset : Finset (Fin N) := Finset.univ.filter fun i : Fin N => σ i ∈ Bset
  have hA_bij : ∀ j : Fin k, color (σ.symm (B_idx j)) = c j :=
    (permOfValidColoringPack color B_idx c hvalid).2
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => σ i ∈ Bset)]
  rw [mul_comm]
  congr 1
  · -- Product over `i ∈ Finset.univ \ Aset`, where `σ i ∉ Bset` so `fullBSpec (σ i) = μ₀`
    have hnot : ∀ i ∈ Finset.univ.filter (fun i : Fin N => σ i ∉ Bset),
        lam (color i) + fullBSpec B_idx μ₀ μ (σ i) = lam (color i) + μ₀ := by
      intro i hi
      rw [fullBSpec_apply_notMem B_idx μ₀ μ (Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hnot]
    -- Count how many `i` with `σ i ∉ Bset` have `color i = a`
    have hsplit : ∀ i : Fin N, lam (color i) + μ₀ =
        (if color i = 0 then lam 0 + μ₀ else 1) *
        (if color i = 1 then lam 1 + μ₀ else 1) *
        (if color i = 2 then lam 2 + μ₀ else 1) := fun i => by
      generalize color i = b; fin_cases b <;> simp
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Fin.prod_univ_three]
    have hcard_a : ∀ a : Fin 3,
        ((Finset.univ.filter fun i : Fin N => σ i ∉ Bset).filter fun i => color i = a).card =
          (Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a := by
      intro a
      set Sa := Finset.univ.filter fun i : Fin N => color i = a
      have htot := Finset.card_filter_add_card_filter_not (s := Sa) (p := fun i => σ i ∈ Bset)
      have h1 : (Finset.univ.filter fun i : Fin N => σ i ∉ Bset).filter (fun i => color i = a) =
          Sa.filter (fun i => σ i ∉ Bset) := by ext i; simp [Sa, and_comm]
      have h2 : (Sa.filter fun i => σ i ∈ Bset).card = colorCount c a := by
        dsimp only [colorCount]
        symm
        refine Finset.card_bij (fun (j : Fin k) _ => σ.symm (B_idx j)) ?_ ?_ ?_
        · intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hA_bij j]; exact (Finset.mem_filter.mp hj).2
          · rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · intro j₁ _ j₂ _ heq
          exact B_idx.injective (σ.symm.injective heq)
        · intro i hi
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
          have hi_eq : σ.symm (B_idx j) = i := by rw [hj, Equiv.symm_apply_apply]
          have hca : c j = a := by
            rw [← hA_bij j, hi_eq]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hca⟩, hi_eq⟩
      rw [h1]
      omega
    rw [hcard_a 0, hcard_a 1, hcard_a 2]
  · -- Product over `i ∈ Aset` bijects via `j ↦ σ⁻¹(B_idx j)` to `∏ j, (lam (c j) + μ j)`!
    symm
    refine Finset.prod_bij (fun j _ => σ.symm (B_idx j)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    · intro j₁ _ j₂ _ h
      exact B_idx.injective (σ.symm.injective h)
    · intro i hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      exact ⟨j, Finset.mem_univ j, by rw [hj, Equiv.symm_apply_apply]⟩
    · intro j _
      rw [hA_bij j, Equiv.apply_symm_apply, fullBSpec_apply_mem]

/-- **Exact Forward Reduction (`POVM(k, 3) → Eigenvalue-Independent MOC`):**
If a `k × k` compressed POVM admits nonnegative weights `W`, then for ALL complex `(lam, μ₀, μ)`
(including singular `A + U B Uᴴ` and coincident eigenvalues!), there exist eigenvalue-independent
permutation weights `W_perm : Equiv.Perm (Fin N) → ℝ` reproducing `det(D_λ + U D_μ Uᴴ)`! -/
theorem moc_weights_of_compressedPOVM {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (hW : HasPOVMk3Weights (compressedPOVM U color B_idx)) :
    ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ W_perm σ) ∧
      (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
      ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
        (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
          ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) := by
  classical
  obtain ⟨W, hW_nn, hW_sum, hW_poly⟩ := hW
  let r : Fin 3 → ℕ := fun a => (Finset.univ.filter fun i : Fin N => color i = a).card
  -- Critical support vanishing for ALL `a : Fin 3`!
  have hsupp : ∀ c : Fin k → Fin 3, (¬ ∀ a : Fin 3, colorCount c a ≤ r a) → W c = 0 := by
    intro c hbad
    push Not at hbad
    obtain ⟨a, hgt⟩ := hbad
    exact support_vanishing_of_gram_rank hW_nn hW_poly a
      (compressedGram U color B_idx a) (compressedPOVM_eq_gram U color B_idx a) c hgt
  -- First prove the coloring-level identity on ALL complex `(lam, μ₀, μ)` via continuity!
  have hcolor_all : ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
      (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) *
          (∏ a : Fin 3, (lam a + μ₀) ^ (r a - colorCount c a)) *
          (∏ j : Fin k, (lam (c j) + μ j)) := by
    -- Helper on the open non-vanishing locus
    have hopen : ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
        (∀ a : Fin 3, lam a + μ₀ ≠ 0) → (∀ j : Fin k, μ j - μ₀ ≠ 0) →
        (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
          ∑ c : Fin k → Fin 3, (W c : ℂ) *
            (∏ a : Fin 3, (lam a + μ₀) ^ (r a - colorCount c a)) *
            (∏ j : Fin k, (lam (c j) + μ j)) := by
      intro lam μ₀ μ hlam hΔ
      rw [det_reduction_open hU color B_idx lam μ₀ μ hlam hΔ]
      rw [hW_poly (fun a => (lam a + μ₀)⁻¹) (fun j => (μ j - μ₀)⁻¹)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hv : ∀ a : Fin 3, colorCount c a ≤ r a
      · have hprod_j :
            (∏ j : Fin k, (μ j - μ₀)) * (∏ j : Fin k, ((lam (c j) + μ₀)⁻¹ + (μ j - μ₀)⁻¹)) *
              (∏ a : Fin 3, (lam a + μ₀) ^ colorCount c a) =
            ∏ j : Fin k, (lam (c j) + μ j) := by
          have hpow : ∏ a : Fin 3, (lam a + μ₀) ^ colorCount c a =
              ∏ j : Fin k, (lam (c j) + μ₀) := by
            have hsp : ∀ j : Fin k, lam (c j) + μ₀ =
                (if c j = 0 then lam 0 + μ₀ else 1) *
                (if c j = 1 then lam 1 + μ₀ else 1) *
                (if c j = 2 then lam 2 + μ₀ else 1) := fun j => by
              generalize c j = b; fin_cases b <;> simp
            have hrw : ∏ j : Fin k, (lam (c j) + μ₀) =
                ∏ j : Fin k, ((if c j = 0 then lam 0 + μ₀ else 1) *
                  (if c j = 1 then lam 1 + μ₀ else 1) *
                  (if c j = 2 then lam 2 + μ₀ else 1)) :=
              Finset.prod_congr rfl fun j _ => hsp j
            rw [hrw]
            simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const, Fin.prod_univ_three, colorCount]
          rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 := hlam (c j)
          have h2 := hΔ j
          field_simp [h1, h2]
          ring
        have hpow_split :
            ∏ a : Fin 3, (lam a + μ₀) ^ r a =
              (∏ a : Fin 3, (lam a + μ₀) ^ (r a - colorCount c a)) *
              (∏ a : Fin 3, (lam a + μ₀) ^ colorCount c a) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← pow_add, Nat.sub_add_cancel (hv a)]
        calc (∏ a : Fin 3, (lam a + μ₀) ^ r a) * (∏ j : Fin k, (μ j - μ₀)) *
              ((W c : ℂ) * ∏ j : Fin k, ((lam (c j) + μ₀)⁻¹ + (μ j - μ₀)⁻¹))
            = (W c : ℂ) * (∏ a : Fin 3, (lam a + μ₀) ^ (r a - colorCount c a)) *
              ((∏ j : Fin k, (μ j - μ₀)) *
                (∏ j : Fin k, ((lam (c j) + μ₀)⁻¹ + (μ j - μ₀)⁻¹)) *
                (∏ a : Fin 3, (lam a + μ₀) ^ colorCount c a)) := by
              rw [hpow_split]; ring
          _ = (W c : ℂ) * (∏ a : Fin 3, (lam a + μ₀) ^ (r a - colorCount c a)) *
              (∏ j : Fin k, (lam (c j) + μ j)) := by rw [hprod_j]
      · simp [hsupp c hv]
    -- Extend from open locus to ALL complex `(lam, μ₀, μ)` via 1-parameter continuity `t → 0⁺`
    intro lam μ₀ μ
    let lamT : ℝ → Fin 3 → ℂ := fun t a => lam a + (t : ℂ)
    let μT : ℝ → Fin k → ℂ := fun t j => μ j + ((2 * t : ℝ) : ℂ)
    let lhsF : ℝ → ℂ := fun t =>
      (Matrix.diagonal (fun i => lamT t (color i)) +
        U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ).det
    let rhsF : ℝ → ℂ := fun t =>
      ∑ c : Fin k → Fin 3, (W c : ℂ) *
        (∏ a : Fin 3, (lamT t a + μ₀) ^ (r a - colorCount c a)) *
        (∏ j : Fin k, (lamT t (c j) + μT t j))
    -- Pick `δ > 0` avoiding all finitely many zeros `lam a + μ₀ + t = 0` and `μ j - μ₀ + 2t = 0`
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        (∀ a : Fin 3, lamT t a + μ₀ ≠ 0) ∧ (∀ j : Fin k, μT t j - μ₀ ≠ 0) := by
      let fA : Fin 3 → ℝ := fun a => if lam a + μ₀ = 0 then 1 else ‖lam a + μ₀‖
      let fB : Fin k → ℝ := fun j => if μ j - μ₀ = 0 then 1 else ‖μ j - μ₀‖ / 2
      have hfA : ∀ a : Fin 3, 0 < fA a := fun a => by
        dsimp only [fA]; split_ifs with h
        · norm_num
        · exact norm_pos_iff.mpr h
      have hfB : ∀ j : Fin k, 0 < fB j := fun j => by
        dsimp only [fB]; split_ifs with h
        · norm_num
        · exact half_pos (norm_pos_iff.mpr h)
      let S : Finset ℝ := ({1} : Finset ℝ) ∪ (Finset.univ.image fA) ∪ (Finset.univ.image fB)
      have hSne : S.Nonempty := ⟨1, by simp [S]⟩
      refine ⟨S.min' hSne, ?_, fun t ht0 htδ => ⟨fun a => ?_, fun j => ?_⟩⟩
      · rw [Finset.lt_min'_iff]
        intro x hx
        simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and] at hx
        rcases hx with (rfl | ⟨a, rfl⟩) | ⟨j, rfl⟩
        · norm_num
        · exact hfA a
        · exact hfB j
      · have hle : S.min' hSne ≤ fA a := Finset.min'_le S (fA a) (by simp [S])
        intro h0
        have hteq : lam a + μ₀ = -(t : ℂ) := by
          dsimp only [lamT] at h0; linear_combination h0
        by_cases hz : lam a + μ₀ = 0
        · rw [hz] at hteq
          have : (t : ℂ) = 0 := by linear_combination hteq
          exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp this)
        · have hnorm : ‖lam a + μ₀‖ = t := by
            rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
          simp only [fA, hz, ↓reduceIte] at hle
          linarith
      · have hle : S.min' hSne ≤ fB j := Finset.min'_le S (fB j) (by simp [S])
        intro h0
        have hteq : μ j - μ₀ = -((2 * t : ℝ) : ℂ) := by
          dsimp only [μT] at h0; linear_combination h0
        by_cases hz : μ j - μ₀ = 0
        · rw [hz] at hteq
          have : ((2 * t : ℝ) : ℂ) = 0 := by linear_combination hteq
          have h2t : 2 * t = 0 := Complex.ofReal_eq_zero.mp this
          linarith
        · have hnorm : ‖μ j - μ₀‖ = 2 * t := by
            rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          simp only [fB, hz, ↓reduceIte] at hle
          linarith
    obtain ⟨δ, hδ_pos, hδ_ok⟩ := hδ
    have hcontL : Continuous lhsF := by
      have hentry : ∀ p q : Fin N,
          Continuous (fun t : ℝ => (Matrix.diagonal (fun i => lamT t (color i)) +
            U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ) p q) := by
        intro p q
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        have h1 : Continuous (fun t : ℝ => if p = q then lamT t (color p) else 0) := by
          by_cases hpq : p = q
          · simp only [hpq, ↓reduceIte, lamT]
            exact continuous_const.add Complex.continuous_ofReal
          · simp only [hpq, ↓reduceIte]; exact continuous_const
        have h2 : Continuous (fun t : ℝ => ∑ x : Fin N,
            (∑ y : Fin N, U p y * if y = x then fullBSpec B_idx μ₀ (μT t) y else 0) * star (U q x)) := by
          refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
          refine continuous_finsetSum _ fun y _ => Continuous.mul continuous_const ?_
          by_cases hyx : y = x
          · simp only [hyx, ↓reduceIte, fullBSpec]
            by_cases hex : ∃ j : Fin k, B_idx j = x
            · simp only [hex, ↓reduceDIte, μT]
              exact continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
            · simp only [hex, ↓reduceDIte]; exact continuous_const
          · simp only [hyx, ↓reduceIte]; exact continuous_const
        exact h1.add h2
      dsimp only [lhsF]
      rw [show (fun t => (Matrix.diagonal (fun i => lamT t (color i)) +
          U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ).det) =
          (fun t => ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin N, (Matrix.diagonal (fun i => lamT t (color i)) +
              U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ) (σ i) i) by
        funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
      refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
      exact continuous_finsetProd _ fun i _ => hentry (σ i) i
    have hcontR : Continuous rhsF := by
      dsimp only [rhsF]
      refine continuous_finsetSum _ fun c _ => Continuous.mul (Continuous.mul continuous_const ?_) ?_
      · refine continuous_finsetProd _ fun a _ => Continuous.pow ?_ _
        exact (continuous_const.add Complex.continuous_ofReal).add continuous_const
      · refine continuous_finsetProd _ fun j _ => ?_
        exact (continuous_const.add Complex.continuous_ofReal).add
          (continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have hseq : ∀ n : ℕ, lhsF (δ / (n + 2 : ℝ)) = rhsF (δ / (n + 2 : ℝ)) := by
      intro n
      have hpos : 0 < δ / (n + 2 : ℝ) := div_pos hδ_pos (by positivity)
      have hlt : δ / (n + 2 : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        nlinarith
      have ⟨hl, hd⟩ := hδ_ok _ hpos hlt
      exact hopen (lamT _) μ₀ (μT _) hl hd
    have hlim0 : Filter.Tendsto (fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    have hL : Filter.Tendsto (fun n : ℕ => lhsF (δ / (n + 2 : ℝ))) Filter.atTop (nhds (lhsF 0)) :=
      (hcontL.tendsto 0).comp hlim0
    have hR : Filter.Tendsto (fun n : ℕ => rhsF (δ / (n + 2 : ℝ))) Filter.atTop (nhds (rhsF 0)) :=
      (hcontR.tendsto 0).comp hlim0
    have hLR : lhsF 0 = rhsF 0 := tendsto_nhds_unique hL (by simpa only [hseq] using hR)
    simpa [lhsF, rhsF, lamT, μT] using hLR
  -- Push forward weights `W` along `c ↦ permOfValidColoring color B_idx c`
  let permOf : (Fin k → Fin 3) → Equiv.Perm (Fin N) := fun c =>
    if hv : ∀ a : Fin 3, colorCount c a ≤ r a then permOfValidColoring color B_idx c hv else 1
  let W_perm : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin 3 => permOf c = σ), W c
  refine ⟨W_perm, fun σ => Finset.sum_nonneg fun c _ => hW_nn c, ?_, ?_⟩
  · dsimp only [W_perm]
    rw [Finset.sum_fiberwise_of_maps_to (g := permOf) (fun _ _ => Finset.mem_univ _)]
    exact hW_sum
  · intro lam μ₀ μ
    rw [hcolor_all lam μ₀ μ]
    have hfib :
        ∑ σ : Equiv.Perm (Fin N),
          (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) =
        ∑ c : Fin k → Fin 3,
          (W c : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (permOf c i)) := by
      have h1 : ∀ σ : Equiv.Perm (Fin N),
          (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin 3 => permOf c = σ),
            (W c : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (permOf c i)) := by
        intro σ
        dsimp only [W_perm]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.mp hc).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := permOf) (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hv : ∀ a : Fin 3, colorCount c a ≤ r a
    · dsimp only [permOf]
      rw [dif_pos hv, prod_permOfValidColoring color B_idx c hv lam μ₀ μ]
      ring
    · simp [hsupp c hv]

/-! ### Section 4: Theorem 5B — All `(r₁, r₂, r₃) × (N - 3, 1, 1, 1)` Complex Normal MOC -/

/-- **Theorem 5B (Eigenvalue-Independent Weights Form):**
For ALL `N ≥ 3`, arbitrary 3-coloring `color : Fin N → Fin 3` (arbitrary multiplicities
`(r₁, r₂, r₃)`), any 3 distinguished columns `B_idx : Fin 3 ↪ Fin N`, and any unitary
`U ∈ U(N)`, there exist **eigenvalue-independent** nonnegative weights `W_perm` on `S_N`
summing to `1` that reproduce `det(D_λ + U D_μ Uᴴ)` for ALL complex `(λ₀, λ₁, λ₂, μ₀, μ₁, μ₂, μ₃)`. -/
theorem marcus_de_oliveira_three_eig_N_minus_3_weights {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin 3 ↪ Fin N) :
    ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ W_perm σ) ∧
      (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
      ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin 3 → ℂ),
        (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
          ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) :=
  moc_weights_of_compressedPOVM hU color B_idx
    (povm3_holds _ (compressedPOVM_isPOVM hU color B_idx))

/-- **Theorem 5B (General Finite Type, Verbatim `DeterminantalConjecture.lean` Unitary Form):**
For ANY finite index type `n` (ALL sizes `|n| : ℕ`, including `|n| < 3` and all `|n| ≥ 3`),
ANY unitary matrices `U1 U2 : unitary (Matrix n n ℂ)`, and ANY eigenvalue tuples `d1 d2 : n → ℂ`
such that `d1` takes at most 3 distinct values (arbitrary multiplicities `(r₁, r₂, r₃)`) and
`d2` has an eigenvalue `μ₀` of multiplicity at least `|n| - 3` (spectrum `(μ₀^{N-3}, μ₁, μ₂, μ₃)`
or any coarsening),
`det(U1 diag(d1) U1* + U2 diag(d2) U2*) ∈ convexHull ℝ {∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n}`. -/
theorem marcus_de_oliveira_three_eig_N_minus_3
    (n : Type*) [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (h3 : (Finset.univ.image d1).card ≤ 3)
    (hB : ∃ μ₀ : ℂ, (Finset.univ.filter fun i : n => d2 i ≠ μ₀).card ≤ 3) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  classical
  -- Transport from arbitrary `n` to `Fin N` via `e : Fin N ≃ n`
  let N := Fintype.card n
  let e : Fin N ≃ n := (Fintype.equivFin n).symm
  let d1' : Fin N → ℂ := d1 ∘ e
  let d2' : Fin N → ℂ := d2 ∘ e
  let Uraw : Matrix n n ℂ := (star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e.symm e.symm Uraw
  have hU1_mul : (U1 : Matrix n n ℂ) * (star U1 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U1.2
  have hU1_mul' : (star U1 : Matrix n n ℂ) * (U1 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U1.2
  have hU2_mul : (U2 : Matrix n n ℂ) * (star U2 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U2.2
  have hUraw : Uraw * Urawᴴ = 1 := by
    change ((star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)) *
        ((star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U2 : Matrix n n ℂ)]
    have h2 : (U2 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU2_mul
    have h1 : (star U1 : Matrix n n ℂ) * (star U1 : Matrix n n ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU1_mul'
    rw [h2, Matrix.one_mul, h1]
  have hU : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_reindex]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm]
    rw [Fintype.sum_equiv e (fun x => Uraw (e i) (e x) * Urawᴴ (e x) (e j))
      (fun y => Uraw (e i) y * Urawᴴ y (e j)) (fun _ => rfl)]
    have hm : ∑ y : n, Uraw (e i) y * Urawᴴ y (e j) = (Uraw * Urawᴴ) (e i) (e j) := rfl
    rw [hm, hUraw, Matrix.one_apply]
    simp [e.injective.eq_iff]
  -- Conjugating by `U1` preserves `det`
  have hdet_red :
      (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det =
      (Matrix.diagonal d1' + U * Matrix.diagonal d2' * Uᴴ).det := by
    have hconj : (U1 : Matrix n n ℂ) * (Matrix.diagonal d1 + Uraw * Matrix.diagonal d2 * Urawᴴ) *
        (star U1 : Matrix n n ℂ) =
        (U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ) := by
      have hUraw_h : Urawᴴ = (star U2 : Matrix n n ℂ) * (U1 : Matrix n n ℂ) := by
        dsimp only [Uraw]
        rw [Matrix.conjTranspose_mul]
        simp [Matrix.star_eq_conjTranspose]
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [hUraw_h]
      dsimp only [Uraw]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U1 : Matrix n n ℂ) (star U1 : Matrix n n ℂ),
        hU1_mul, Matrix.one_mul, Matrix.mul_one]
    have hdet1 : ((U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ)).det =
        (Matrix.diagonal d1 + Uraw * Matrix.diagonal d2 * Urawᴴ).det := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det (star U1 : Matrix n n ℂ)),
          ← mul_assoc, ← Matrix.det_mul, hU1_mul', Matrix.det_one, one_mul]
    change ((U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ)).det = _
    rw [hdet1, ← Matrix.det_reindex_self e.symm]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      U, d1', d2', Function.comp_apply, e.injective.eq_iff]
    congr 1
    have hsum1 : ∀ x : n,
        (∑ y : n, Uraw (e i) y * if y = x then d2 y else 0) * star (Uraw (e j) x) =
        Uraw (e i) x * d2 x * star (Uraw (e j) x) := fun x => by simp
    simp_rw [hsum1]
    have hsum2 : ∀ x : Fin N,
        (∑ y : Fin N, Uraw (e i) (e y) * if y = x then d2 (e y) else 0) * star (Uraw (e j) (e x)) =
        Uraw (e i) (e x) * d2 (e x) * star (Uraw (e j) (e x)) := fun x => by simp
    simp_rw [hsum2]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  -- Build 3-coloring `color : Fin N → Fin 3` and `lam : Fin 3 → ℂ` with `d1' i = lam (color i)`
  have himg' : (Finset.univ.image d1').card ≤ 3 := by
    have heq : Finset.univ.image d1' = Finset.univ.image d1 := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, d1', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
    rwa [heq]
  set Simg := Finset.univ.image d1'
  let eImg : Simg ≃ Fin Simg.card :=
    (Fintype.equivFin Simg).trans (finCongr (Fintype.card_coe Simg))
  let lam : Fin 3 → ℂ := fun a =>
    if ha : a.val < Simg.card then (eImg.symm ⟨a.val, ha⟩).1 else 0
  let color : Fin N → Fin 3 := fun i =>
    ⟨(eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).val,
      lt_of_lt_of_le (eImg _).isLt himg'⟩
  have hd1_eq : ∀ i : Fin N, d1' i = lam (color i) := by
    intro i
    have hlt : (color i).val < Simg.card := (eImg _).isLt
    simp only [lam, hlt, ↓reduceDIte, color]
    have heta : (⟨(eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).val, hlt⟩ :
        Fin Simg.card) = eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ := Fin.ext rfl
    rw [heta]
    exact (congrArg Subtype.val
      (eImg.symm_apply_apply ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)).symm
  -- Extract `μ₀` and the `k ≤ 3` distinguished indices `B_idx : Fin k ↪ Fin N`
  obtain ⟨μ₀, hBcard⟩ := hB
  set Bfilt := Finset.univ.filter fun i : Fin N => d2' i ≠ μ₀
  have hBfilt_le : Bfilt.card ≤ 3 := by
    have hcard : Bfilt.card = (Finset.univ.filter fun x : n => d2 x ≠ μ₀).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro x hx
        exact ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [d2'] using (Finset.mem_filter.mp hx).2⟩, by simp⟩
    omega
  set k := Bfilt.card
  let B_idx : Fin k ↪ Fin N :=
    ⟨fun j => (Bfilt.orderIsoOfFin rfl j).1,
     Subtype.val_injective.comp (Bfilt.orderIsoOfFin rfl).injective⟩
  let μ : Fin k → ℂ := fun j => d2' (B_idx j)
  have hd2_eq : d2' = fullBSpec B_idx μ₀ μ := by
    funext l
    by_cases hl : l ∈ Bfilt
    · set j : Fin k := (Bfilt.orderIsoOfFin rfl).symm ⟨l, hl⟩
      have hlj : B_idx j = l := by
        change ((Bfilt.orderIsoOfFin rfl) ((Bfilt.orderIsoOfFin rfl).symm ⟨l, hl⟩)).1 = l
        simp
      rw [← hlj, fullBSpec_apply_mem]
    · have hnot : l ∉ Finset.univ.image B_idx := by
        intro him
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp him
        exact hl (Bfilt.orderIsoOfFin rfl j).2
      rw [fullBSpec_apply_notMem B_idx μ₀ μ hnot]
      have hne : ¬ (d2' l ≠ μ₀) := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      exact not_not.mp hne
  -- Apply `moc_weights_of_compressedPOVM` using `povmk_holds_of_le_three`!
  obtain ⟨W_perm, hW_nn, hW_sum, hW_eq⟩ :=
    moc_weights_of_compressedPOVM hU color B_idx
      (povmk_holds_of_le_three hBfilt_le _ (compressedPOVM_isPOVM hU color B_idx))
  rw [hdet_red, show d1' = fun i => lam (color i) from funext hd1_eq, hd2_eq, hW_eq lam μ₀ μ]
  -- Express as `convexHull ℝ` of `{∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n}`
  rw [convexHull_eq]
  refine ⟨Equiv.Perm (Fin N), Finset.univ, W_perm,
    fun σ => ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)),
    fun σ _ => hW_nn σ, hW_sum, ?_, ?_⟩
  · intro σ _
    let τ : Equiv.Perm n := e.symm.trans (σ.trans e)
    refine ⟨τ, ?_⟩
    rw [← Fintype.prod_equiv e (fun i : Fin N => d1 (e i) + d2 (τ (e i)))
      (fun x : n => d1 x + d2 (τ x)) (fun _ => rfl)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hτ : τ (e i) = e (σ i) := by simp [τ]
    rw [hτ]
    change d1' i + d2' (σ i) = lam (color i) + fullBSpec B_idx μ₀ μ (σ i)
    rw [hd1_eq i, ← hd2_eq]
  · simp only [Finset.centerMass, hW_sum, inv_one, one_smul, Complex.real_smul]

/-- **Theorem 5B (Swapped Form):** `B` has at most 3 distinct eigenvalues `(r₁, r₂, r₃)` and `A`
has spectrum `(λ₀^{N-3}, λ₁, λ₂, λ₃)` (or any coarsening). -/
theorem marcus_de_oliveira_three_eig_N_minus_3_swapped
    (n : Type*) [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (hA : ∃ lam0 : ℂ, (Finset.univ.filter fun i : n => d1 i ≠ lam0).card ≤ 3)
    (h3 : (Finset.univ.image d2).card ≤ 3) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  have hswap := marcus_de_oliveira_three_eig_N_minus_3 n d2 d1 U2 U1 h3 hA
  rw [add_comm]
  have hset : { ∏ i : n, (d2 i + d1 (σ i)) | σ : Equiv.Perm n } =
      { ∏ i : n, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.symm, ?_⟩
      rw [← Fintype.prod_equiv σ (fun i => d1 (σ i) + d2 (σ.symm (σ i)))
        (fun j => d1 j + d2 (σ.symm j)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.symm, ?_⟩
      rw [← Fintype.prod_equiv σ (fun i => d2 (σ i) + d1 (σ.symm (σ i)))
        (fun j => d2 j + d1 (σ.symm j)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
  rwa [hset] at hswap

/-! ### Section 5: Self-Contained Complex Normal Spectral Theorem, Normal-Matrix Form & Naimark Dilation -/

/-- Householder unitary matrix whose 0-th column is an arbitrary unit vector `v₀ ∈ ℂ^{n+1}`. -/
lemma exists_unitary_col_zero {n : ℕ} (v₀ : Fin (n + 1) → ℂ)
    (hv₀ : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      V * Vᴴ = 1 ∧ ∀ i : Fin (n + 1), V i 0 = v₀ i := by
  let r : ℝ := Real.sqrt (Complex.normSq (v₀ 0))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r * r = Complex.normSq (v₀ 0) := Real.mul_self_sqrt (Complex.normSq_nonneg _)
  let θ : ℂ := if v₀ 0 = 0 then 1 else - v₀ 0 / (r : ℂ)
  have hθ_unit : star θ * θ = 1 := by
    by_cases h0 : v₀ 0 = 0
    · simp [θ, h0]
    · have hns_pos : 0 < Complex.normSq (v₀ 0) := Complex.normSq_pos.mpr h0
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hmul : star (v₀ 0) * v₀ 0 = (r : ℂ) * (r : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.ofReal_mul, hr_sq]
      simp only [θ, if_neg h0, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
      field_simp [hr_ne]
      rw [← Complex.star_def]
      linear_combination hmul
  have hθ_v0 : star θ * v₀ 0 = -(r : ℂ) := by
    by_cases h0 : v₀ 0 = 0
    · simp [θ, r, h0]
    · have hns_pos : 0 < Complex.normSq (v₀ 0) := Complex.normSq_pos.mpr h0
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hmul : star (v₀ 0) * v₀ 0 = (r : ℂ) * (r : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.ofReal_mul, hr_sq]
      simp only [θ, if_neg h0, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]
      field_simp [hr_ne]
      rw [← Complex.star_def]
      linear_combination -hmul
  have hv0_θ : θ * star (v₀ 0) = -(r : ℂ) := by
    have h := congrArg star hθ_v0
    rw [star_mul', star_star, star_neg, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def] at h
    exact mul_comm (star (v₀ 0)) θ ▸ h
  let u : Fin (n + 1) → ℂ := fun i => θ * (if i = 0 then 1 else 0) - v₀ i
  have hu_norm : ∑ k : Fin (n + 1), star (u k) * u k = 2 * (1 + (r : ℂ)) := by
    have hexp : ∀ k : Fin (n + 1), star (u k) * u k =
        (if k = 0 then star θ * θ - star θ * v₀ 0 - θ * star (v₀ 0) else 0) +
          star (v₀ k) * v₀ k := by
      intro k
      dsimp only [u]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, mul_one, star_sub]; ring
      · simp [hk]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      hv₀, hθ_unit, hθ_v0, hv0_θ]
    ring
  have h1r_ne : (1 + (r : ℂ)) ≠ 0 := by
    have h1r : (0 : ℝ) < 1 + r := by linarith
    exact_mod_cast ne_of_gt h1r
  let c : ℂ := (1 + (r : ℂ))⁻¹
  have hc_star : star c = c := by
    dsimp only [c]
    rw [star_inv₀, star_add, star_one, Complex.star_def, Complex.conj_ofReal]
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun i j => (if i = j then 1 else 0) - c * u i * star (u j)
  have hH_herm : Hᴴ = H := by
    ext i j
    simp only [Matrix.conjTranspose_apply, H, star_sub, star_mul, star_star, hc_star]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hH_sq : H * H = 1 := by
    ext i j
    simp only [Matrix.mul_apply, H, Matrix.one_apply]
    have hsplit : ∀ k : Fin (n + 1),
        ((if i = k then (1 : ℂ) else 0) - c * u i * star (u k)) *
        ((if k = j then (1 : ℂ) else 0) - c * u k * star (u j)) =
        (if i = k then (if k = j then 1 else 0) else 0) -
        (if i = k then c * u k * star (u j) else 0) -
        (if k = j then c * u i * star (u k) else 0) +
        (c * c * u i * star (u j)) * (star (u k) * u k) := by
      intro k
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j <;> simp [hkj] <;> ring
      · by_cases hkj : k = j
        · subst hkj; simp [hik]; ring
        · simp [hik, hkj]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
    have hs1 : ∑ k : Fin (n + 1), (if i = k then (if k = j then (1 : ℂ) else 0) else 0) =
        if i = j then 1 else 0 := by simp [Finset.sum_ite_eq]
    have hs2 : ∑ k : Fin (n + 1), (if i = k then c * u k * star (u j) else 0) =
        c * u i * star (u j) := by simp [Finset.sum_ite_eq]
    have hs3 : ∑ k : Fin (n + 1), (if k = j then c * u i * star (u k) else 0) =
        c * u i * star (u j) := by simp [Finset.sum_ite_eq']
    rw [hs1, hs2, hs3]
    have hc_cancel : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ h1r_ne
    calc (if i = j then (1 : ℂ) else 0) - c * u i * star (u j) - c * u i * star (u j) +
          c * c * u i * star (u j) * (2 * (1 + (r : ℂ)))
        = (if i = j then (1 : ℂ) else 0) +
          2 * c * u i * star (u j) * (c * (1 + (r : ℂ)) - 1) := by ring
      _ = if i = j then 1 else 0 := by rw [hc_cancel, sub_self, mul_zero, add_zero]
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := θ • H
  refine ⟨V, ?_, ?_⟩
  · dsimp only [V]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hH_herm, hH_sq, smul_smul,
      mul_comm, hθ_unit, one_smul]
  · intro i
    dsimp only [V, H, Matrix.smul_apply, smul_eq_mul]
    have hu0 : star (u 0) * θ = 1 + (r : ℂ) := by
      dsimp only [u]
      simp only [↓reduceIte, mul_one, star_sub]
      rw [sub_mul, hθ_unit]
      have h' : star (v₀ 0) * θ = -(r : ℂ) := by rw [mul_comm, hv0_θ]
      rw [h']; ring
    have hc_cancel : c * (1 + (r : ℂ)) = 1 := inv_mul_cancel₀ h1r_ne
    calc θ * ((if i = 0 then (1 : ℂ) else 0) - c * u i * star (u 0))
        = θ * (if i = 0 then (1 : ℂ) else 0) - (c * (star (u 0) * θ)) * u i := by ring
      _ = θ * (if i = 0 then (1 : ℂ) else 0) - 1 * u i := by rw [hu0, hc_cancel]
      _ = v₀ i := by dsimp only [u]; ring

/-- Complex Normal Matrix Spectral Theorem (self-contained via Householder induction). -/
theorem exists_unitary_diagonal_of_normal_charpoly :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → ℂ),
      A * Aᴴ = Aᴴ * A →
      A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) →
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        U * Uᴴ = 1 ∧ A = U * Matrix.diagonal α * Uᴴ
  | 0, A, α, _, _ => by
      refine ⟨1, by simp, ?_⟩
      ext i; exact Fin.elim0 i
  | n + 1, A, α, hA_norm, hα => by
      let μ : ℂ := α 0
      have hdet0 : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A).det = 0 := by
        have heval_zero : A.charpoly.eval μ = 0 := by
          rw [hα, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [μ])
        have hmap := RingHom.map_det (Polynomial.evalRingHom μ) (Matrix.charmatrix A)
        have hchar_eval : A.charpoly.eval μ =
            (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - A).det := by
          change Polynomial.evalRingHom μ (Matrix.charmatrix A).det = _
          rw [hmap]
          congr 1
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
            Polynomial.coe_evalRingHom]
          by_cases hij : i = j <;> simp [hij]
        rw [← hchar_eval, heval_zero]
      obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hw_eig : A *ᵥ w = μ • w := by
        have h1 : (μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ w - A *ᵥ w = 0 := by
          simpa [Matrix.sub_mulVec] using hw_ker
        rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact (sub_eq_zero.mp h1).symm
      have hw_norm_pos : 0 < ∑ i : Fin (n + 1), Complex.normSq (w i) := by
        have ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := by
          by_contra h
          apply hw_ne
          funext i
          by_contra hi
          exact h ⟨i, hi⟩
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
          (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
      let s : ℝ := Real.sqrt (∑ i : Fin (n + 1), Complex.normSq (w i))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_norm_pos
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      let v₀ : Fin (n + 1) → ℂ := ((s : ℂ)⁻¹) • w
      have hv₀_unit : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i = 1 := by
        have hs_sq : (s : ℂ) * (s : ℂ) = ∑ i : Fin (n + 1), star (w i) * w i := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hw_norm_pos), Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hpull : ∑ i : Fin (n + 1), star (v₀ i) * v₀ i =
            ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * ∑ i : Fin (n + 1), star (w i) * w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [v₀, Pi.smul_apply, smul_eq_mul, star_mul, star_inv₀, Complex.star_def,
            Complex.conj_ofReal]
          ring
        rw [hpull, ← hs_sq]
        field_simp [hs_ne]
      have hv₀_eig : A *ᵥ v₀ = μ • v₀ := by
        dsimp only [v₀]
        rw [Matrix.mulVec_smul, hw_eig, smul_comm]
      have hv₀_eig_star : Aᴴ *ᵥ v₀ = star μ • v₀ := by
        let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A - μ • 1
        have hBstar : Bᴴ = Aᴴ - star μ • 1 := by
          ext i j
          simp only [B, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, star_sub]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        have hB_norm : B * Bᴴ = Bᴴ * B := by
          rw [hBstar]
          calc (A - μ • 1) * (Aᴴ - star μ • 1)
              = A * Aᴴ - star μ • A - μ • Aᴴ + (μ * star μ) • 1 := by
                simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                  Matrix.one_mul, smul_smul, mul_comm (star μ) μ]
                abel
            _ = Aᴴ * A - star μ • A - μ • Aᴴ + (star μ * μ) • 1 := by
                rw [hA_norm, mul_comm μ (star μ)]
            _ = (Aᴴ - star μ • 1) * (A - μ • 1) := by
                simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                  Matrix.one_mul, smul_smul, mul_comm μ (star μ)]
                abel
        have hBv0 : B *ᵥ v₀ = 0 := by
          dsimp only [B]
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₀_eig, sub_self]
        have hnorm0 : ∑ i : Fin (n + 1), Complex.normSq ((Bᴴ *ᵥ v₀) i) = 0 := by
          have hC : ((∑ i : Fin (n + 1), Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℝ) : ℂ) = 0 := by
            rw [Complex.ofReal_sum]
            have h1 : ∑ i : Fin (n + 1), (Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℂ) =
                star v₀ ⬝ᵥ ((B * Bᴴ) *ᵥ v₀) := by
              calc ∑ i : Fin (n + 1), (Complex.normSq ((Bᴴ *ᵥ v₀) i) : ℂ)
                  = ∑ i : Fin (n + 1), star ((Bᴴ *ᵥ v₀) i) * (Bᴴ *ᵥ v₀) i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Complex.star_def, mul_comm, Complex.mul_conj]
                _ = star (Bᴴ *ᵥ v₀) ⬝ᵥ (Bᴴ *ᵥ v₀) := rfl
                _ = (star v₀ ᵥ* B) ⬝ᵥ (Bᴴ *ᵥ v₀) := by
                    congr 1
                    ext j
                    simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
                      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
                    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
                _ = star v₀ ⬝ᵥ (B *ᵥ (Bᴴ *ᵥ v₀)) := (Matrix.dotProduct_mulVec _ _ _).symm
                _ = star v₀ ⬝ᵥ ((B * Bᴴ) *ᵥ v₀) := by rw [Matrix.mulVec_mulVec]
            rw [h1, hB_norm, ← Matrix.mulVec_mulVec, hBv0, Matrix.mulVec_zero, dotProduct_zero]
          exact Complex.ofReal_injective hC
        have hBstar_v0 : Bᴴ *ᵥ v₀ = 0 := by
          funext i
          have hi : Complex.normSq ((Bᴴ *ᵥ v₀) i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
              hnorm0 i (Finset.mem_univ i)
          exact Complex.normSq_eq_zero.mp hi
        rw [hBstar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hBstar_v0
        exact sub_eq_zero.mp hBstar_v0
      obtain ⟨V, hV_unit, hV_col0⟩ := exists_unitary_col_zero v₀ hv₀_unit
      have hV_unit' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV_unit
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Vᴴ * A * V
      have hM_col0 : ∀ i : Fin (n + 1), M i 0 = if i = 0 then μ else 0 := by
        intro i
        have h1 : M i 0 = ∑ k : Fin (n + 1), Vᴴ i k * (A *ᵥ v₀) k := by
          dsimp only [M]
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => by rw [hV_col0 l]
        rw [h1, hv₀_eig]
        have h2 : ∑ k : Fin (n + 1), Vᴴ i k * (μ • v₀) k = μ * (Vᴴ * V) i 0 := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, hV_col0 k]
          ring
        rw [h2, hV_unit', Matrix.one_apply]
        by_cases hi : i = 0 <;> simp [hi]
      have hM_row0 : ∀ j : Fin (n + 1), M 0 j = if j = 0 then μ else 0 := by
        intro j
        have h1 : M 0 j = ∑ k : Fin (n + 1), star ((Aᴴ *ᵥ v₀) k) * V k j := by
          dsimp only [M]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
            star_star, hV_col0]
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [h1, hv₀_eig_star]
        have h2 : ∑ k : Fin (n + 1), star ((star μ • v₀) k) * V k j = μ * (Vᴴ * V) 0 j := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star, Matrix.conjTranspose_apply,
            hV_col0 k]
          ring
        rw [h2, hV_unit', Matrix.one_apply]
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      let A' : Matrix (Fin n) (Fin n) ℂ := fun i j => M i.succ j.succ
      have hM_norm : M * Mᴴ = Mᴴ * M := by
        have hMstar : Mᴴ = Vᴴ * Aᴴ * V := by
          dsimp only [M]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hMstar]
        calc (Vᴴ * A * V) * (Vᴴ * Aᴴ * V)
            = Vᴴ * A * (V * Vᴴ) * Aᴴ * V := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (A * Aᴴ) * V := by rw [hV_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Vᴴ * (Aᴴ * A) * V := by rw [hA_norm]
          _ = Vᴴ * Aᴴ * (V * Vᴴ) * A * V := by rw [hV_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Vᴴ * Aᴴ * V) * (Vᴴ * A * V) := by simp only [Matrix.mul_assoc]
      have hA'_norm : A' * A'ᴴ = A'ᴴ * A' := by
        ext i j
        have h := congrFun (congrFun hM_norm i.succ) j.succ
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
          hM_row0, hM_col0, Fin.succ_ne_zero, ↓reduceIte, star_zero, mul_zero, zero_add] at h
        exact h
      have hM_charpoly : M.charpoly = (Polynomial.X - Polynomial.C μ) * A'.charpoly := by
        dsimp only [Matrix.charpoly]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∑ j : Fin n,
            (-1 : Polynomial ℂ) ^ (j.succ : ℕ) * Matrix.charmatrix M 0 j.succ *
              ((Matrix.charmatrix M).submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : Matrix.charmatrix M 0 j.succ = 0 := by
            simp [hM_row0 j.succ, (Fin.succ_ne_zero j).symm]
          rw [h0, mul_zero, zero_mul]
        rw [hrest, add_zero]
        have h00 : Matrix.charmatrix M 0 0 = Polynomial.X - Polynomial.C μ := by
          simp [hM_row0 0]
        have hsub : (Matrix.charmatrix M).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
            Matrix.charmatrix A' := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix_apply,
            Matrix.diagonal_apply, A', Fin.succ_inj]
        rw [h00, hsub]; simp
      have hM_eq_A_char : M.charpoly = A.charpoly := by
        dsimp only [M]
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_unit, Matrix.one_mul]
      have hA'_char : A'.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i.succ)) := by
        have hprod : (Polynomial.X - Polynomial.C μ) * A'.charpoly =
            (Polynomial.X - Polynomial.C μ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i.succ)) := by
          rw [← hM_charpoly, hM_eq_A_char, hα, Fin.prod_univ_succ]
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero μ) hprod
      obtain ⟨U', hU'_unit, hA'_diag⟩ :=
        exists_unitary_diagonal_of_normal_charpoly A' (fun i => α i.succ) hA'_norm hA'_char
      let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (fun j => U' i j))
      have hW_unit : W * Wᴴ = 1 := by
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, W]
        · intro b
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            (Fin.succ_ne_zero b).symm, W]
        · intro a
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, W]
        · intro b a
          have hab := congrFun (congrFun hU'_unit a) b
          simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.one_apply, W] using hab
      have hM_diag : M = W * Matrix.diagonal α * Wᴴ := by
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, W, hM_row0, μ]
        · intro b
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, W, hM_row0]
        · intro a
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, W, hM_col0]
        · intro b a
          have hab := congrFun (congrFun hA'_diag a) b
          simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, Fin.succ_inj, W, A'] using hab
      refine ⟨V * W, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW_unit,
          Matrix.one_mul, hV_unit]
      · have hA_eq : A = V * M * Vᴴ := by
          dsimp only [M]
          simp only [Matrix.mul_assoc, hV_unit, Matrix.mul_one]
          rw [← Matrix.mul_assoc V, hV_unit, Matrix.one_mul]
        rw [hA_eq, hM_diag, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- **Theorem 5B (Full Normal-Matrix Form for Arbitrary `A * Aᴴ = Aᴴ * A`, `B * Bᴴ = Bᴴ * B`):**
For ALL `N : ℕ` and arbitrary complex normal `N × N` matrices `A, B` with eigenvalue tuples
`α, β : Fin N → ℂ`, whenever `α` takes at most 3 distinct values and `β` has an eigenvalue of
multiplicity at least `N - 3`, `det (A + B) ∈ convexHull ℝ {∏ i, (α i + β (σ i)) | σ ∈ S_N}`. -/
theorem marcus_de_oliveira_normal_three_eig_N_minus_3
    {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * Aᴴ = Aᴴ * A) (hB : B * Bᴴ = Bᴴ * B)
    {α β : Fin N → ℂ}
    (hα : A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (α i)))
    (hβ : B.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (β i)))
    (h3 : (Finset.univ.image α).card ≤ 3)
    (hBspec : ∃ μ₀ : ℂ, (Finset.univ.filter fun i : Fin N => β i ≠ μ₀).card ≤ 3) :
    (A + B).det ∈ convexHull ℝ { ∏ i : Fin N, (α i + β (σ i)) | σ : Equiv.Perm (Fin N) } := by
  obtain ⟨U₁, hU₁, hA_eq⟩ := exists_unitary_diagonal_of_normal_charpoly A α hA hα
  obtain ⟨U₂, hU₂, hB_eq⟩ := exists_unitary_diagonal_of_normal_charpoly B β hB hβ
  let U1u : unitary (Matrix (Fin N) (Fin N) ℂ) :=
    ⟨U₁, (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hU₁)⟩
  let U2u : unitary (Matrix (Fin N) (Fin N) ℂ) :=
    ⟨U₂, (Matrix.mem_unitaryGroup_iff).mpr (by simpa [Matrix.star_eq_conjTranspose] using hU₂)⟩
  have hAB : A + B =
      (U1u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal α * (star U1u : Matrix (Fin N) (Fin N) ℂ) +
      (U2u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal β * (star U2u : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hA_eq, hB_eq]; rfl
  rw [hAB]
  exact marcus_de_oliveira_three_eig_N_minus_3 (Fin N) α β U1u U2u h3 hBspec

/-! ### Section 6: Theorem 4 — Exact Equivalence `POVM(k, 3) ↔ Eigenvalue-Independent MOC` -/

/-- Every complex PSD matrix `A : k × k` admits a square-root Gram factor `S : k × k` (`Sᴴ * S = A`). -/
lemma exists_psd_gram_factor {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix (Fin k) (Fin k) ℂ, Sᴴ * S = A := by
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hnatdeg : A.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = k := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatdeg]
  let eRoots : Fin k ≃ Fin A.charpoly.roots.toList.length :=
    finCongr (by rw [Multiset.length_toList, hcard])
  let α : Fin k → ℂ := fun i => A.charpoly.roots.toList.get (eRoots i)
  have hchar : A.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hcard, hnatdeg])
    rw [← hprod, ← Multiset.coe_toList A.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    symm
    calc ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i))
        = ∏ j : Fin A.charpoly.roots.toList.length,
            (Polynomial.X - Polynomial.C (A.charpoly.roots.toList.get j)) :=
          Fintype.prod_equiv eRoots _ _ (fun _ => rfl)
      _ = (List.ofFn fun j : Fin A.charpoly.roots.toList.length =>
            Polynomial.X - Polynomial.C (A.charpoly.roots.toList.get j)).prod :=
          List.prod_ofFn.symm
      _ = (A.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod := by
          congr 1; exact List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hAnorm : A * Aᴴ = Aᴴ * A := by rw [hA.isHermitian.eq]
  obtain ⟨U, hU, hA_eq⟩ := exists_unitary_diagonal_of_normal_charpoly A α hAnorm hchar
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα_real : ∀ i : Fin k, 0 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := by
    intro i
    let v : Fin k → ℂ := fun r => U r i
    have hquad : star v ⬝ᵥ A.mulVec v = α i := by
      have h1 : (Uᴴ * A * U) i i = α i := by
        rw [hA_eq]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one,
            Matrix.diagonal_apply_eq]
      rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, v]
    have hre : 0 ≤ (α i).re := by rw [← hquad]; exact POVM3.posSemidef_quad_re_nonneg hA v
    have hcast : ((α i).re : ℂ) = α i := by
      rw [← hquad]; exact POVM3.herm_quad_ofReal hA.isHermitian v
    exact ⟨hre, hcast⟩
  let S : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ)) * Uᴴ
  refine ⟨S, ?_⟩
  dsimp only [S]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _)ᴴ, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin k => star ((Real.sqrt (α i).re : ℂ)) * (Real.sqrt (α i).re : ℂ)) = α := by
    funext i
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hα_real i).1, (hα_real i).2]
  simp only [Pi.star_apply]
  rw [hdiag, ← Matrix.mul_assoc, ← hA_eq]

/-- Complete any isometry `V : Matrix (Fin m) (Fin k) ℂ` (`k ≤ m`, `Vᴴ * V = 1`) to a unitary
`U : Matrix (Fin m) (Fin m) ℂ` (`U * Uᴴ = 1`) whose first `k` columns equal `V`! -/
lemma exists_unitary_complete_isometry :
    ∀ {k m : ℕ} (hkm : k ≤ m) (V : Matrix (Fin m) (Fin k) ℂ),
      Vᴴ * V = 1 →
      ∃ U : Matrix (Fin m) (Fin m) ℂ,
        U * Uᴴ = 1 ∧ ∀ (i : Fin m) (j : Fin k), U i ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ = V i j
  | 0, m, _, _, _ => ⟨1, by simp, fun _ j => Fin.elim0 j⟩
  | k + 1, 0, hkm, _, _ => absurd hkm (by omega)
  | k + 1, m + 1, hkm, V, hV => by
      let v₀ : Fin (m + 1) → ℂ := fun i => V i 0
      have hv₀ : ∑ i : Fin (m + 1), star (v₀ i) * v₀ i = 1 := by
        have h00 := congrFun (congrFun hV 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, v₀] using h00
      obtain ⟨H, hH, hH_col0⟩ := exists_unitary_col_zero v₀ hv₀
      have hH' : Hᴴ * H = 1 := mul_eq_one_comm.mp hH
      let HV : Matrix (Fin (m + 1)) (Fin (k + 1)) ℂ := Hᴴ * V
      have hHV_row0 : ∀ j : Fin k, HV 0 j.succ = 0 := by
        intro j
        have h0j := congrFun (congrFun hV 0) j.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
        simp only [HV, Matrix.mul_apply, Matrix.conjTranspose_apply, hH_col0]
        exact h0j
      let V' : Matrix (Fin m) (Fin k) ℂ := fun i j => HV i.succ j.succ
      have hV' : V'ᴴ * V' = 1 := by
        ext j₁ j₂
        have h12 : (HVᴴ * HV) j₁.succ j₂.succ = (1 : Matrix (Fin k) (Fin k) ℂ) j₁ j₂ := by
          have heq : HVᴴ * HV = 1 := by
            dsimp only [HV]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
                ← Matrix.mul_assoc H, hH, Matrix.one_mul, hV]
          simp only [heq, Matrix.one_apply, Fin.succ_inj]
        rw [← h12]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hHV_row0, star_zero, zero_mul, zero_add, V']
      obtain ⟨U', hU', hU'_cols⟩ := exists_unitary_complete_isometry (Nat.le_of_succ_le_succ hkm) V' hV'
      let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (fun j => U' i j))
      have hW : W * Wᴴ = 1 := by
        ext i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, W]
        · intro b
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            (Fin.succ_ne_zero b).symm, W]
        · intro a
          simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, W]
        · intro b a
          have hab := congrFun (congrFun hU' a) b
          simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
            Matrix.one_apply, W] using hab
      refine ⟨H * W, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW,
            Matrix.one_mul, hH]
      · intro i j
        refine Fin.cases ?_ ?_ j
        · have h0 : (⟨(0 : Fin (k + 1)).val, lt_of_lt_of_le (0 : Fin (k + 1)).isLt hkm⟩ : Fin (m + 1)) = 0 :=
            Fin.ext rfl
          rw [h0]
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, W, Fin.cons_zero, Fin.cons_succ,
            mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          exact hH_col0 i
        · intro j'
          have hidx : (⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩ : Fin (m + 1)) =
              (⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le_succ hkm)⟩ : Fin m).succ :=
            Fin.ext rfl
          have hWcol : ∀ l : Fin (m + 1), W l ⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩ =
              HV l j'.succ := by
            intro l
            rw [hidx]
            refine Fin.cases ?_ ?_ l
            · simp only [W, Fin.cons_zero, Fin.cons_succ, hHV_row0 j']
            · intro l'
              simp only [W, Fin.cons_succ]
              exact hU'_cols l' j'
          calc (H * W) i ⟨j'.succ.val, lt_of_lt_of_le j'.succ.isLt hkm⟩
              = ∑ l : Fin (m + 1), H i l * HV l j'.succ := by
                rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [hWcol l]
            _ = (H * HV) i j'.succ := rfl
            _ = V i j'.succ := by
                dsimp only [HV]; rw [← Matrix.mul_assoc, hH, Matrix.one_mul]

/-- The eigenvalue-independent `(r₁, r₂, r₃) × (N - k, 1^k)` MOC statement for a fixed `k`. -/
def EigIndepMOC3kHolds (k : ℕ) : Prop :=
  ∀ (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ), U * Uᴴ = 1 →
    ∀ (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N),
      ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
        (∀ σ, 0 ≤ W_perm σ) ∧
        (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
        ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
          (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
            ∑ σ : Equiv.Perm (Fin N),
              (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i))

/-- **Theorem 4 (Exact `POVM(k, 3) ↔` Eigenvalue-Independent `(r₁, r₂, r₃) × (N - k, 1^k)` MOC):**
For every `k : ℕ`, `POVM(k, 3)` holds for all `k × k` complex 3-outcome POVMs IF AND ONLY IF
eigenvalue-independent Marcus–de Oliveira holds for ALL `N ≥ k`, ALL `(r₁, r₂, r₃)` partitions,
ALL `(N - k, 1^k)` spectra, and ALL `U ∈ U(N)`. (Reverse direction via explicit `3k × 3k` Naimark
dilation `V = [S₀; S₁; S₂]`!) -/
theorem povm_k_3_iff_eigenvalue_independent_moc (k : ℕ) :
    POVMk3Holds k ↔ EigIndepMOC3kHolds k := by
  constructor
  · -- Direction (→): already proved in `moc_weights_of_compressedPOVM`!
    intro hPOVM N U hU color B_idx
    exact moc_weights_of_compressedPOVM hU color B_idx
      (hPOVM _ (compressedPOVM_isPOVM hU color B_idx))
  · -- Direction (←): explicit `3k × 3k` Naimark dilation `V = [S₀; S₁; S₂]`!
    intro hMOC A hA
    obtain ⟨S0, hS0⟩ := exists_psd_gram_factor (hA.1 0)
    obtain ⟨S1, hS1⟩ := exists_psd_gram_factor (hA.1 1)
    obtain ⟨S2, hS2⟩ := exists_psd_gram_factor (hA.1 2)
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ => 1, fun _ => by norm_num, by simp, fun x β => ?_⟩
      simp
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      let N := 3 * k
      let S : Fin 3 → Matrix (Fin k) (Fin k) ℂ := ![S0, S1, S2]
      have hS_eq : ∀ a : Fin 3, (S a)ᴴ * S a = A a := by
        intro a; fin_cases a <;> assumption
      let color : Fin N → Fin 3 := fun i =>
        ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; dsimp only [N] at this; linarith)⟩
      let V : Matrix (Fin N) (Fin k) ℂ := fun i j =>
        S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j
      have hV_iso : Vᴴ * V = 1 := by
        ext j₁ j₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V]
        have hsum_blk :
            ∑ i : Fin N, star (S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j₁) *
              S (color i) ⟨i.val % k, Nat.mod_lt _ hk_pos⟩ j₂ =
            ∑ a : Fin 3, ∑ t : Fin k, star (S a t j₁) * S a t j₂ := by
          let eBlk : Fin 3 × Fin k ≃ Fin N :=
            { toFun := fun p => ⟨k * p.1.val + p.2.val, by
                have h1 := p.1.isLt; have h2 := p.2.isLt; dsimp only [N]; nlinarith⟩
              invFun := fun i => (color i, ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
              left_inv := fun ⟨a, t⟩ => by
                apply Prod.ext
                · apply Fin.ext; simp only [color]
                  rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
                · apply Fin.ext; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
              right_inv := fun i => by
                apply Fin.ext; simp only [color]
                exact Nat.div_add_mod i.val k }
          rw [← Fintype.sum_prod_type']
          refine (Fintype.sum_equiv eBlk _ _ fun ⟨a, t⟩ => ?_).symm
          have hc : color (eBlk (a, t)) = a := by
            apply Fin.ext; simp only [color, eBlk, Equiv.coe_fn_mk]
            rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
          have hm : (eBlk (a, t)).val % k = t.val := by
            simp only [eBlk, Equiv.coe_fn_mk, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          have hfin : (⟨(eBlk (a, t)).val % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = t := Fin.ext hm
          simp [hc, hfin]
        rw [hsum_blk, Fin.sum_univ_three]
        have h0 : ∑ t : Fin k, star (S 0 t j₁) * S 0 t j₂ = A 0 j₁ j₂ := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hS_eq 0) j₁) j₂
        have h1 : ∑ t : Fin k, star (S 1 t j₁) * S 1 t j₂ = A 1 j₁ j₂ := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hS_eq 1) j₁) j₂
        have h2 : ∑ t : Fin k, star (S 2 t j₁) * S 2 t j₂ = A 2 j₁ j₂ := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hS_eq 2) j₁) j₂
        rw [h0, h1, h2]
        simpa [Matrix.add_apply] using congrFun (congrFun hA.2 j₁) j₂
      obtain ⟨U, hU, hU_cols⟩ := exists_unitary_complete_isometry (by dsimp only [N]; omega) V hV_iso
      let B_idx : Fin k ↪ Fin N := ⟨fun j => ⟨j.val, by dsimp only [N]; omega⟩,
        fun (j₁ j₂ : Fin k) h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
      -- Verify compressed POVM of `U` recovers `A` identically!
      have hcomp_rec : compressedPOVM U color B_idx = A := by
        funext a j₁ j₂
        simp only [compressedPOVM]
        have hsum_a : ∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = a),
              star (U i (B_idx j₁)) * U i (B_idx j₂) =
            ∑ t : Fin k, star (S a t j₁) * S a t j₂ := by
          refine Finset.sum_nbij' (fun i => ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
            (fun t => ⟨k * a.val + t.val, by have := a.isLt; have := t.isLt; dsimp only [N]; nlinarith⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
          · intro t _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            apply Fin.ext; simp only [color]
            rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero]
          · intro i hi
            have hc : i.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi).2
            apply Fin.ext; simp only [← hc]
            exact Nat.div_add_mod i.val k
          · intro t _
            apply Fin.ext; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          · intro i hi
            have hc : color i = a := (Finset.mem_filter.mp hi).2
            dsimp only [B_idx, Function.Embedding.coeFn_mk]
            rw [hU_cols i j₁, hU_cols i j₂]
            simp [V, hc]
        rw [hsum_a]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hS_eq a) j₁) j₂
      -- Apply `hMOC` to `(N, U, color, B_idx)` and push `W_perm` down to `Fin k → Fin 3`!
      obtain ⟨W_perm, hW_nn, hW_sum, hW_eq⟩ := hMOC N U hU color B_idx
      let colOf : Equiv.Perm (Fin N) → (Fin k → Fin 3) := fun σ j => color (σ.symm (B_idx j))
      let W : (Fin k → Fin 3) → ℝ := fun c =>
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => colOf σ = c), W_perm σ
      have hcard_a : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin N => color i = a).card = k := by
        intro a
        rw [← Fintype.card_fin k, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin N) _ => (⟨i.val % k, Nat.mod_lt _ hk_pos⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
          have h2 : i₂.val / k = a.val := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
          have hm : i₁.val % k = i₂.val % k := congrArg Fin.val heq
          apply Fin.ext
          rw [← Nat.div_add_mod i₁.val k, ← Nat.div_add_mod i₂.val k, h1, h2, hm]
        · intro t _
          refine ⟨⟨k * a.val + t.val, by have := a.isLt; have := t.isLt; dsimp only [N]; nlinarith⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
              simp only [color]; rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt t.isLt, add_zero])⟩,
            Fin.ext (by simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt])⟩
      -- First verify polynomial identity on the open set `x a ≠ 0, β j ≠ 0`
      have hopen : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
          (∀ a : Fin 3, x a ≠ 0) → (∀ j : Fin k, β j ≠ 0) →
          (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
            ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
        intro x β hx hβ
        let lam : Fin 3 → ℂ := fun a => (x a)⁻¹
        let μ : Fin k → ℂ := fun j => (β j)⁻¹
        have hlam : ∀ a : Fin 3, lam a + 0 ≠ 0 := fun a => by simp [lam, hx a]
        have hΔ : ∀ j : Fin k, μ j - 0 ≠ 0 := fun j => by simp [μ, hβ j]
        have hred := det_reduction_open hU color B_idx lam 0 μ hlam hΔ
        rw [hW_eq lam 0 μ, hcomp_rec] at hred
        simp only [add_zero, sub_zero, inv_inv, lam, μ] at hred
        -- Rewrite each `σ`-product on the LHS of `hred` as prefactor * `∏ j, (x (colOf σ j) + β j)`!
        have hpref_ne : (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) ≠ 0 := by
          refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero k (inv_ne_zero (hx a)))
            (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hβ j))
        have hprod_σ : ∀ σ : Equiv.Perm (Fin N),
            ∏ i : Fin N, ((x (color i))⁻¹ + fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) =
            (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∏ j : Fin k, (x (colOf σ j) + β j) := by
          intro σ
          have h1 : ∏ a : Fin 3, (x a)⁻¹ ^ k = ∏ i : Fin N, (x (color i))⁻¹ := by
            have hsp : ∀ i : Fin N, (x (color i))⁻¹ =
                (if color i = 0 then (x 0)⁻¹ else 1) *
                (if color i = 1 then (x 1)⁻¹ else 1) *
                (if color i = 2 then (x 2)⁻¹ else 1) := fun i => by
              generalize color i = b; fin_cases b <;> simp
            have hrw : ∏ i : Fin N, (x (color i))⁻¹ =
                ∏ i : Fin N, ((if color i = 0 then (x 0)⁻¹ else 1) *
                  (if color i = 1 then (x 1)⁻¹ else 1) *
                  (if color i = 2 then (x 2)⁻¹ else 1)) :=
              Finset.prod_congr rfl fun i _ => hsp i
            rw [hrw]
            simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const, Fin.prod_univ_three, hcard_a]
          rw [h1, mul_assoc, ← Finset.prod_mul_distrib]
          have hfac : ∀ i : Fin N, (x (color i))⁻¹ + fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i) =
              (x (color i))⁻¹ * (1 + x (color i) * fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) :=
            fun i => by have := hx (color i); field_simp [this]
          simp_rw [hfac, Finset.prod_mul_distrib]
          congr 1
          let Bset : Finset (Fin N) := Finset.univ.image B_idx
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => σ i ∈ Bset)]
          have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin N => σ i ∉ Bset),
              (1 + x (color i) * fullBSpec B_idx 0 (fun j => (β j)⁻¹) (σ i)) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            rw [fullBSpec_apply_notMem B_idx 0 _ (Finset.mem_filter.mp hi).2, mul_zero, add_zero]
          rw [hrest, mul_one, ← Finset.prod_mul_distrib]
          symm
          refine Finset.prod_bij (fun j _ => σ.symm (B_idx j)) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          · intro j₁ _ j₂ _ h
            exact B_idx.injective (σ.symm.injective h)
          · intro i hi
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
            exact ⟨j, Finset.mem_univ j, by rw [hj, Equiv.symm_apply_apply]⟩
          · intro j _
            rw [Equiv.apply_symm_apply, fullBSpec_apply_mem]
            change (β j)⁻¹ * (x (colOf σ j) + β j) = 1 + x (color (σ.symm (B_idx j))) * (β j)⁻¹
            have hβj := hβ j
            dsimp only [colOf]
            field_simp [hβj]
            ring
        -- Cancel the nonzero prefactor!
        have hfib : ∑ σ : Equiv.Perm (Fin N), (W_perm σ : ℂ) * ∏ j : Fin k, (x (colOf σ j) + β j) =
            ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
          symm
          have h1 : ∀ c : Fin k → Fin 3,
              (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) =
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => colOf σ = c),
                (W_perm σ : ℂ) * ∏ j : Fin k, (x (colOf σ j) + β j) := by
            intro c
            dsimp only [W]
            rw [Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
          simp_rw [h1]
          exact Finset.sum_fiberwise_of_maps_to (g := colOf) (fun _ _ => Finset.mem_univ _) _
        simp_rw [hprod_σ, hcard_a] at hred
        have hpull : ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ((∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∏ j : Fin k, (x (colOf σ j) + β j)) =
            (∏ a : Fin 3, (x a)⁻¹ ^ k) * (∏ j : Fin k, (β j)⁻¹) *
              ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j) := by
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hpull] at hred
        exact (mul_left_cancel₀ hpref_ne hred).symm
      -- Extend to ALL complex `(x, β)` by 1-parameter continuity `t → 0⁺`!
      refine ⟨W, fun c => Finset.sum_nonneg fun σ _ => hW_nn σ, ?_, ?_⟩
      · dsimp only [W]
        rw [Finset.sum_fiberwise_of_maps_to (g := colOf) (fun _ _ => Finset.mem_univ _)]
        exact hW_sum
      · intro x β
        let xT : ℝ → Fin 3 → ℂ := fun t a => x a + (t : ℂ)
        let βT : ℝ → Fin k → ℂ := fun t j => β j + (t : ℂ)
        let lhsF : ℝ → ℂ := fun t =>
          (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)).det
        let rhsF : ℝ → ℂ := fun t =>
          ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (xT t (c j) + βT t j)
        have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
            (∀ a : Fin 3, xT t a ≠ 0) ∧ (∀ j : Fin k, βT t j ≠ 0) := by
          let fA : Fin 3 → ℝ := fun a => if x a = 0 then 1 else ‖x a‖
          let fB : Fin k → ℝ := fun j => if β j = 0 then 1 else ‖β j‖
          let S : Finset ℝ := ({1} : Finset ℝ) ∪ (Finset.univ.image fA) ∪ (Finset.univ.image fB)
          have hSne : S.Nonempty := ⟨1, by simp [S]⟩
          refine ⟨S.min' hSne, ?_, fun t ht0 htδ => ⟨fun a => ?_, fun j => ?_⟩⟩
          · rw [Finset.lt_min'_iff]
            intro r hr
            simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
              true_and] at hr
            rcases hr with (rfl | ⟨a, rfl⟩) | ⟨j, rfl⟩
            · norm_num
            · dsimp only [fA]; split_ifs with h; norm_num; exact norm_pos_iff.mpr h
            · dsimp only [fB]; split_ifs with h; norm_num; exact norm_pos_iff.mpr h
          · have hle : S.min' hSne ≤ fA a := Finset.min'_le S (fA a) (by simp [S])
            intro h0
            have hteq : x a = -(t : ℂ) := by dsimp only [xT] at h0; linear_combination h0
            by_cases hz : x a = 0
            · rw [hz] at hteq
              exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp (by linear_combination hteq))
            · have hn : ‖x a‖ = t := by
                rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
              simp only [fA, hz, ↓reduceIte] at hle; linarith
          · have hle : S.min' hSne ≤ fB j := Finset.min'_le S (fB j) (by simp [S])
            intro h0
            have hteq : β j = -(t : ℂ) := by dsimp only [βT] at h0; linear_combination h0
            by_cases hz : β j = 0
            · rw [hz] at hteq
              exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp (by linear_combination hteq))
            · have hn : ‖β j‖ = t := by
                rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
              simp only [fB, hz, ↓reduceIte] at hle; linarith
        obtain ⟨δ, hδ_pos, hδ_ok⟩ := hδ
        have hcontL : Continuous lhsF := by
          dsimp only [lhsF]
          rw [show (fun t => (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)).det) =
              (fun t => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
                ∏ i : Fin k, (xT t 0 • A 0 + xT t 1 • A 1 + xT t 2 • A 2 + Matrix.diagonal (βT t)) (σ i) i) by
            funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
          refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
          refine continuous_finsetProd _ fun i _ => ?_
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, xT, βT]
          have h0 : Continuous (fun t : ℝ => (x 0 + (t : ℂ)) * A 0 (σ i) i) :=
            (continuous_const.add Complex.continuous_ofReal).mul continuous_const
          have h1 : Continuous (fun t : ℝ => (x 1 + (t : ℂ)) * A 1 (σ i) i) :=
            (continuous_const.add Complex.continuous_ofReal).mul continuous_const
          have h2 : Continuous (fun t : ℝ => (x 2 + (t : ℂ)) * A 2 (σ i) i) :=
            (continuous_const.add Complex.continuous_ofReal).mul continuous_const
          have hd : Continuous (fun t : ℝ => if σ i = i then β (σ i) + (t : ℂ) else 0) := by
            by_cases hsi : σ i = i
            · simp only [hsi, ↓reduceIte]; exact continuous_const.add Complex.continuous_ofReal
            · simp only [hsi, ↓reduceIte]; exact continuous_const
          exact ((h0.add h1).add h2).add hd
        have hcontR : Continuous rhsF := by
          dsimp only [rhsF]
          refine continuous_finsetSum _ fun c _ => Continuous.mul continuous_const ?_
          refine continuous_finsetProd _ fun j _ => ?_
          exact (continuous_const.add Complex.continuous_ofReal).add
            (continuous_const.add Complex.continuous_ofReal)
        have hseq : ∀ n : ℕ, lhsF (δ / (n + 2 : ℝ)) = rhsF (δ / (n + 2 : ℝ)) := by
          intro n
          have hpos : 0 < δ / (n + 2 : ℝ) := div_pos hδ_pos (by positivity)
          have hlt : δ / (n + 2 : ℝ) < δ := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith
          have ⟨hx', hβ'⟩ := hδ_ok _ hpos hlt
          exact hopen (xT _) (βT _) hx' hβ'
        have hlim0 : Filter.Tendsto (fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have hL := (hcontL.tendsto 0).comp hlim0
        have hR := (hcontR.tendsto 0).comp hlim0
        have hR' : Filter.Tendsto (lhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds (rhsF 0)) := by
          have heq : (lhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) = (rhsF ∘ fun n : ℕ => δ / (n + 2 : ℝ)) :=
            funext fun n => hseq n
          rwa [heq]
        have hLR : lhsF 0 = rhsF 0 := tendsto_nhds_unique hL hR'
        simpa [lhsF, rhsF, xT, βT] using hLR

end MarcusDeOliveira3Eig

end
