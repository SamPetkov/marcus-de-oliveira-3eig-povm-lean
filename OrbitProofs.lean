import FM94Certificate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Analytic Proofs of All 10 `S₃ × S₃` Facet Orbits and Theorem 5A (`POVM(3, 3)`)

Using the three exact `2 × 2` algebraic identities (eliminating `Matrix.PosDef.sqrt`, CFC,
and `Matrix.PosDef.inv_le_inv` completely), together with strict convex perturbation
`A_ε = (1 - ε) A + (ε / 3) I₃ ≻ 0` and polynomial continuity as `ε → 0⁺`, this module proves:

1. All 10 canonical orbit facet inequalities hold for every `3 × 3` complex PSD POVM `(A, B, C)`
   (`A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A + B + C = 1`).
2. Exact `S₃ × S₃` equivariance of the 20-dimensional moment map `povmMoments` under the 4
   generators `swap_col01`, `swap_col12`, `swap_pos01`, `swap_pos12`.
3. **Theorem 5A (`povm3_exists_weights`, `povm3_convex_hull`, `povm3_poly_identity`):**
   Every `3 × 3` complex 3-outcome POVM `(A, B, C)` has its minor vector in
   `convexHull ℝ { v(c) | c ∈ {0,1,2}³ }` and satisfies the exact 6-variable determinantal
   convexity identity for all `(x₀, x₁, x₂, β₀, β₁, β₂) ∈ ℂ⁶`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace POVM3

/-! ### Section 1: `2 × 2` & `3 × 3` Mixed Discriminants, Hermitian PosDef Toolbox, and Critic Identities -/

section MatrixAlgebra

/-- Extract the `2 × 2` principal submatrix on indices `(i, j)`. -/
def sub2 (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M i i, M i j; M j i, M j j]

/-- Explicit `2 × 2` determinant. -/
def det2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Explicit `2 × 2` adjugate matrix. -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- Explicit `2 × 2` mixed discriminant `[X Y] = tr(adj(X) Y)`. -/
def m2 (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1

/-- Rank-1 outer product `u u*` in `M₂(ℂ)`. -/
def outer2 (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => u i * star (u j)

/-- Rank-1 outer product `u u*` in `M₃(ℂ)`. -/
def outer3 (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => u i * star (u j)

/-- `2 × 2` wedge/determinant of two vectors `u, v : Fin 2 → ℂ`. -/
def det2vec (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- `3 × 3` mixed discriminant `[X² Y] = d/dt|_{t=0} det(X + t Y)` (pure polynomial, no division). -/
def m21 (X Y : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  Y 0 0 * (X 1 1 * X 2 2 - X 1 2 * X 2 1) - Y 0 1 * (X 1 0 * X 2 2 - X 1 2 * X 2 0) +
  Y 0 2 * (X 1 0 * X 2 1 - X 1 1 * X 2 0) +
  X 0 0 * (Y 1 1 * X 2 2 + X 1 1 * Y 2 2 - Y 1 2 * X 2 1 - X 1 2 * Y 2 1) -
  X 0 1 * (Y 1 0 * X 2 2 + X 1 0 * Y 2 2 - Y 1 2 * X 2 0 - X 1 2 * Y 2 0) +
  X 0 2 * (Y 1 0 * X 2 1 + X 1 0 * Y 2 1 - Y 1 1 * X 2 0 - X 1 1 * Y 2 0)

/-- `3 × 3` mixed discriminant `[X Y Z]` via inclusion-exclusion. -/
def m111 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (X + Y + Z).det - (X + Y).det - (X + Z).det - (Y + Z).det + X.det + Y.det + Z.det

/-- Functional `Ψ⁽⁰⁾(X) = X₀₀ - det(X₀₁) - det(X₀₂) + det(X)`. -/
def Psi0 (X : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  X 0 0 - det2 (sub2 X 0 1) - det2 (sub2 X 0 2) + X.det

/-- Functional `Ψ⁽²⁾(X) = X₂₂ - det(X₀₂) - det(X₁₂) + det(X)`. -/
def Psi2 (X : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  X 2 2 - det2 (sub2 X 0 2) - det2 (sub2 X 1 2) + X.det

lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

lemma sum_fin20 {M : Type*} [AddCommMonoid M] (f : Fin 20 → M) :
    ∑ i : Fin 20, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
      f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ +
      f ⟨10, by decide⟩ + f ⟨11, by decide⟩ + f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ +
      f ⟨15, by decide⟩ + f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

lemma det2_eq_det (M : Matrix (Fin 2) (Fin 2) ℂ) : det2 M = M.det := by
  rw [Matrix.det_fin_two]; rfl

lemma sub2_eq_submatrix (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    sub2 M i j = M.submatrix ![i, j] ![i, j] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

lemma sub2_posSemidef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) (i j : Fin 3) :
    (sub2 M i j).PosSemidef := by
  rw [sub2_eq_submatrix]; exact hM.submatrix ![i, j]

lemma sub2_posDef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosDef) {i j : Fin 3} (hij : i ≠ j) :
    (sub2 M i j).PosDef := by
  rw [sub2_eq_submatrix, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext a b
    have hh := congrFun (congrFun hM.isHermitian (![i, j] a)) (![i, j] b)
    fin_cases a <;> fin_cases b <;> simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using hh
  · let y : Fin 3 → ℂ := fun k => (if k = i then x 0 else 0) + (if k = j then x 1 else 0)
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      funext a
      fin_cases a
      · have h0 := congrFun hy0 i
        simpa [y, hij] using h0
      · have h1 := congrFun hy0 j
        simpa [y, hij.symm] using h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hy
    have heq : star x ⬝ᵥ (M.submatrix ![i, j] ![i, j]).mulVec x = star y ⬝ᵥ M.mulVec y := by
      have hmul : ∀ a : Fin 3, (M.mulVec y) a = M a i * x 0 + M a j * x 1 := by
        intro a
        simp only [Matrix.mulVec, dotProduct, y, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdot : star y ⬝ᵥ M.mulVec y =
          star (x 0) * (M.mulVec y i) + star (x 1) * (M.mulVec y j) := by
        simp only [dotProduct, Pi.star_apply, y, star_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ j) h
      rw [hdot, hmul i, hmul j]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [heq]; exact hpos

lemma herm_diag_im_zero {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i : Fin n) :
    (M i i).im = 0 := by
  have h := congrFun (congrFun hM i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

lemma herm_diag_ofReal {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i : Fin n) :
    ((M i i).re : ℂ) = M i i := by
  apply Complex.ext <;> simp [herm_diag_im_zero hM i]

lemma herm_off_conj {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i j : Fin n) :
    star (M i j) = M j i := by
  have h := congrFun (congrFun hM j) i
  simpa [Matrix.conjTranspose_apply] using h

lemma herm_quad_im_zero {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (x : Fin n → ℂ) :
    (star x ⬝ᵥ M.mulVec x).im = 0 := by
  have hstar : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [herm_off_conj hM i j]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm_quad_ofReal {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (x : Fin n → ℂ) :
    ((star x ⬝ᵥ M.mulVec x).re : ℂ) = star x ⬝ᵥ M.mulVec x := by
  apply Complex.ext <;> simp [herm_quad_im_zero hM x]

lemma posSemidef_quad_re_nonneg {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : Fin n → ℂ) : 0 ≤ (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
  exact (Complex.le_def.mp h).1

lemma posDef_quad_re_pos {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    {x : Fin n → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx
  exact (Complex.lt_def.mp h).1

lemma posSemidef_diag_re_nonneg {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (i : Fin n) : 0 ≤ (M i i).re := by
  let e : Fin n → ℂ := fun k => if k = i then 1 else 0
  have h := posSemidef_quad_re_nonneg hM e
  have heq : star e ⬝ᵥ M.mulVec e = M i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [heq] at h

lemma posDef_diag_re_pos {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    (i : Fin n) : 0 < (M i i).re := by
  let e : Fin n → ℂ := fun k => if k = i then 1 else 0
  have hne : e ≠ 0 := by intro h0; have := congrFun h0 i; simp [e] at this
  have h := posDef_quad_re_pos hM hne
  have heq : star e ⬝ᵥ M.mulVec e = M i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [heq] at h

lemma posSemidef_iff_herm_quad_re {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ M.mulVec x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩; exact ⟨hH, fun x => (Complex.le_def.mp (hq x)).1⟩
  · rintro ⟨hH, hq⟩
    refine ⟨hH, fun x => Complex.le_def.mpr ⟨hq x, ?_⟩⟩
    simp [herm_quad_im_zero hH x]

lemma posDef_iff_herm_quad_re {n : Nat} {M : Matrix (Fin n) (Fin n) ℂ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ M.mulVec x).re := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩; exact ⟨hH, fun x hx => (Complex.lt_def.mp (hq hx)).1⟩
  · rintro ⟨hH, hq⟩
    refine ⟨hH, fun x hx => Complex.lt_def.mpr ⟨hq x hx, ?_⟩⟩
    simp [herm_quad_im_zero hH x]

lemma psd_add {n : Nat} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A + B).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (posSemidef_quad_re_nonneg hA x) (posSemidef_quad_re_nonneg hB x)

lemma pd_add_psd {n : Nat} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg (posDef_quad_re_pos hA hx) (posSemidef_quad_re_nonneg hB x)

lemma psd_smul_real {n : Nat} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hij := herm_off_conj hA.isHermitian j i
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij, mul_comm]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (posSemidef_quad_re_nonneg hA x)

lemma outer2_posSemidef (u : Fin 2 → ℂ) : (outer2 u).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, outer2, mul_comm]
  · have hq : star x ⬝ᵥ (outer2 u).mulVec x = star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, outer2, Fin.sum_univ_two, Pi.star_apply, star_add,
        star_mul', star_star]
      ring
    rw [hq, Complex.star_def, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (star u ⬝ᵥ x)

lemma outer3_posSemidef (u : Fin 3 → ℂ) : (outer3 u).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, outer3, mul_comm]
  · have hq : star x ⬝ᵥ (outer3 u).mulVec x = star (star u ⬝ᵥ x) * (star u ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, outer3, Fin.sum_univ_three, Pi.star_apply, star_add,
        star_mul', star_star]
      ring
    rw [hq, Complex.star_def, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (star u ⬝ᵥ x)

lemma herm2_det2_im_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    (det2 M).im = 0 := by
  have hstar : star (det2 M) = det2 M := by
    simp only [det2, star_sub, star_mul']
    rw [herm_off_conj hM 0 0, herm_off_conj hM 1 1, herm_off_conj hM 0 1, herm_off_conj hM 1 0]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm2_det2_ofReal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    ((det2 M).re : ℂ) = det2 M := by
  apply Complex.ext <;> simp [herm2_det2_im_zero hM]

lemma herm2_m2_im_zero {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (m2 X Y).im = 0 := by
  have hstar : star (m2 X Y) = m2 X Y := by
    simp only [m2, star_sub, star_add, star_mul']
    rw [herm_off_conj hX 0 0, herm_off_conj hX 1 1, herm_off_conj hX 0 1, herm_off_conj hX 1 0,
        herm_off_conj hY 0 0, herm_off_conj hY 1 1, herm_off_conj hY 0 1, herm_off_conj hY 1 0]
    ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm2_m2_ofReal {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((m2 X Y).re : ℂ) = m2 X Y := by
  apply Complex.ext <;> simp [herm2_m2_im_zero hX hY]

lemma herm3_det_im_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
    M.det.im = 0 := by
  have hstar : star M.det = M.det := by
    rw [← Matrix.det_conjTranspose, hM.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma herm3_det_ofReal {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.IsHermitian) :
    ((M.det).re : ℂ) = M.det := by
  apply Complex.ext <;> simp [herm3_det_im_zero hM]

lemma herm3_m21_im_zero {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (m21 X Y).im = 0 := by
  have h2 : (2 : ℂ) * m21 X Y = (X + Y).det - (X - Y).det - 2 * Y.det := by
    simp only [m21, Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hadd : (X + Y).IsHermitian := hX.add hY
  have hsub : (X - Y).IsHermitian := hX.sub hY
  have him := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    Complex.sub_im, herm3_det_im_zero hadd, herm3_det_im_zero hsub, herm3_det_im_zero hY] at him
  linarith

lemma herm3_m21_ofReal {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ((m21 X Y).re : ℂ) = m21 X Y := by
  apply Complex.ext <;> simp [herm3_m21_im_zero hX hY]

/-- Completing-the-square identity for any `2 × 2` Hermitian matrix `H` and vector `x : Fin 2 → ℂ`. -/
lemma herm2_complete_square {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) (x : Fin 2 → ℂ) :
    (H 0 0).re * (star x ⬝ᵥ H.mulVec x).re =
      Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) + (det2 H).re * Complex.normSq (x 1) := by
  have hC : ((H 0 0).re : ℂ) * ((star x ⬝ᵥ H.mulVec x).re : ℂ) =
      (Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) : ℂ) + ((det2 H).re : ℂ) * (Complex.normSq (x 1) : ℂ) := by
    rw [herm_diag_ofReal hH 0, herm_quad_ofReal hH x, herm2_det2_ofReal hH]
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, det2,
      Complex.star_def, map_add, map_mul]
    have h00 : (starRingEnd ℂ) (H 0 0) = H 0 0 := herm_off_conj hH 0 0
    have h01 : (starRingEnd ℂ) (H 0 1) = H 1 0 := herm_off_conj hH 0 1
    rw [h00, h01]
    ring
  exact Complex.ofReal_injective (by push_cast; exact hC)

lemma posDef2_det2_pos {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) : 0 < (det2 H).re := by
  have h00 : 0 < (H 0 0).re := posDef_diag_re_pos hH 0
  let x : Fin 2 → ℂ := ![-H 0 1, H 0 0]
  have hx1 : x 1 = H 0 0 := rfl
  have hx : x ≠ 0 := by
    intro h0
    have h1 : H 0 0 = 0 := by rw [← hx1, h0]; rfl
    rw [h1] at h00; simp at h00
  have hq : 0 < (star x ⬝ᵥ H.mulVec x).re := posDef_quad_re_pos hH hx
  have hcs := herm2_complete_square hH.isHermitian x
  have hzero : H 0 0 * x 0 + H 0 1 * x 1 = 0 := by
    change H 0 0 * (-H 0 1) + H 0 1 * H 0 0 = 0; ring
  rw [hzero, map_zero, zero_add, hx1] at hcs
  have hn1 : 0 < Complex.normSq (H 0 0) :=
    Complex.normSq_pos.mpr fun h0 => by rw [h0] at h00; simp at h00
  nlinarith

lemma posSemidef2_det2_nonneg {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) :
    0 ≤ (det2 H).re := by
  by_cases h00 : (H 0 0).re = 0
  · have hH00 : H 0 0 = 0 := by
      rw [← herm_diag_ofReal hH.isHermitian 0, h00]; simp
    have h01 : H 0 1 = 0 := by
      by_contra hne
      have h01_ns : 0 < Complex.normSq (H 0 1) := Complex.normSq_pos.mpr hne
      let t : ℝ := ((H 1 1).re + 1) / (2 * Complex.normSq (H 0 1)) + 1
      let y : Fin 2 → ℂ := ![-((t : ℂ) * H 0 1), 1]
      have hqy : 0 ≤ (star y ⬝ᵥ H.mulVec y).re := posSemidef_quad_re_nonneg hH y
      have hval : (star y ⬝ᵥ H.mulVec y).re = (H 1 1).re - 2 * t * Complex.normSq (H 0 1) := by
        have hC : ((star y ⬝ᵥ H.mulVec y).re : ℂ) =
            ((H 1 1).re : ℂ) - 2 * (t : ℂ) * (Complex.normSq (H 0 1) : ℂ) := by
          rw [herm_quad_ofReal hH.isHermitian y, herm_diag_ofReal hH.isHermitian 1, ← Complex.mul_conj]
          have h10 : H 1 0 = (starRingEnd ℂ) (H 0 1) := (herm_off_conj hH.isHermitian 0 1).symm
          have hy0 : y 0 = -((t : ℂ) * H 0 1) := rfl
          have hy1 : y 1 = 1 := rfl
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hy0, hy1,
            hH00, h10, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, map_one]
          ring
        exact Complex.ofReal_injective (by push_cast; exact hC)
      rw [hval] at hqy
      have h2t : 2 * t * Complex.normSq (H 0 1) = (H 1 1).re + 1 + 2 * Complex.normSq (H 0 1) := by
        dsimp only [t]; field_simp [ne_of_gt h01_ns]
      linarith
    have h10 : H 1 0 = 0 := by rw [← herm_off_conj hH.isHermitian 0 1, h01, star_zero]
    simp [det2, hH00, h01, h10]
  · have hpos : 0 < (H 0 0).re := lt_of_le_of_ne (posSemidef_diag_re_nonneg hH 0) (Ne.symm h00)
    let x : Fin 2 → ℂ := ![-H 0 1, H 0 0]
    have hx1 : x 1 = H 0 0 := rfl
    have hq : 0 ≤ (star x ⬝ᵥ H.mulVec x).re := posSemidef_quad_re_nonneg hH x
    have hcs := herm2_complete_square hH.isHermitian x
    have hzero : H 0 0 * x 0 + H 0 1 * x 1 = 0 := by
      change H 0 0 * (-H 0 1) + H 0 1 * H 0 0 = 0; ring
    rw [hzero, map_zero, zero_add, hx1] at hcs
    have hn1 : 0 < Complex.normSq (H 0 0) :=
      Complex.normSq_pos.mpr fun h0 => h00 (by rw [h0]; simp)
    nlinarith

lemma posDef2_of_herm_pos {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (h00 : 0 < (H 0 0).re) (hdet : 0 < (det2 H).re) : H.PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨hH, fun x hx => ?_⟩
  have hcs := herm2_complete_square hH x
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; funext i; fin_cases i
      · exact h0
      · exact hx1
    have hH00_ne : H 0 0 ≠ 0 := fun h0 => by rw [h0] at h00; simp at h00
    have hns : 0 < Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) := by
      rw [hx1, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr (mul_ne_zero hH00_ne hx0)
    have hnn : 0 ≤ (det2 H).re * Complex.normSq (x 1) :=
      mul_nonneg (le_of_lt hdet) (Complex.normSq_nonneg _)
    nlinarith
  · have hns1 : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr hx1
    have hnn : 0 ≤ Complex.normSq (H 0 0 * x 0 + H 0 1 * x 1) := Complex.normSq_nonneg _
    nlinarith

lemma adj2_isHermitian {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    (adj2 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, adj2, herm_off_conj hH]

lemma adj2_det2 (H : Matrix (Fin 2) (Fin 2) ℂ) : det2 (adj2 H) = det2 H := by
  simp [det2, adj2]; ring

lemma adj2_posDef {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) : (adj2 H).PosDef :=
  posDef2_of_herm_pos (adj2_isHermitian hH.isHermitian)
    (by simpa [adj2] using posDef_diag_re_pos hH 1)
    (by rw [adj2_det2]; exact posDef2_det2_pos hH)

lemma adj2_posSemidef {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) : (adj2 H).PosSemidef := by
  rw [posSemidef_iff_herm_quad_re]
  refine ⟨adj2_isHermitian hH.isHermitian, fun x => ?_⟩
  let y : Fin 2 → ℂ := ![-star (x 1), star (x 0)]
  have heq : star x ⬝ᵥ (adj2 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, adj2, Fin.sum_univ_two, y, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
      star_neg, star_star]
    ring
  rw [heq]; exact posSemidef_quad_re_nonneg hH y

/-- Exact 1-line `ring` identity proving `m2 A B ≥ 0` for `2 × 2` PSD matrices without eigenvalues! -/
lemma m2_nonneg {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (m2 A B).re := by
  by_cases h00 : (A 0 0).re = 0
  · have hA00 : A 0 0 = 0 := by rw [← herm_diag_ofReal hA.isHermitian 0, h00]; simp
    have hdetA : 0 ≤ (det2 A).re := posSemidef2_det2_nonneg hA
    have hA01 : A 0 1 = 0 := by
      have hre : (det2 A).re = -Complex.normSq (A 0 1) := by
        have hC : ((det2 A).re : ℂ) = -(Complex.normSq (A 0 1) : ℂ) := by
          rw [herm2_det2_ofReal hA.isHermitian, ← Complex.mul_conj]
          simp only [det2, hA00, zero_mul, zero_sub]
          rw [← herm_off_conj hA.isHermitian 0 1, Complex.star_def]
        exact Complex.ofReal_injective (by push_cast; exact hC)
      rw [hre] at hdetA
      exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))
    have hA10 : A 1 0 = 0 := by rw [← herm_off_conj hA.isHermitian 0 1, hA01, star_zero]
    have hm : (m2 A B).re = (A 1 1).re * (B 0 0).re := by
      have hC : ((m2 A B).re : ℂ) = ((A 1 1).re : ℂ) * ((B 0 0).re : ℂ) := by
        rw [herm2_m2_ofReal hA.isHermitian hB.isHermitian, herm_diag_ofReal hA.isHermitian 1,
            herm_diag_ofReal hB.isHermitian 0]
        simp [m2, hA00, hA01, hA10]
      exact Complex.ofReal_injective (by push_cast; exact hC)
    rw [hm]
    exact mul_nonneg (posSemidef_diag_re_nonneg hA 1) (posSemidef_diag_re_nonneg hB 0)
  · have hpos : 0 < (A 0 0).re := lt_of_le_of_ne (posSemidef_diag_re_nonneg hA 0) (Ne.symm h00)
    let u : Fin 2 → ℂ := ![-A 0 1, A 0 0]
    have hid : (A 0 0).re * (m2 A B).re = (det2 A).re * (B 0 0).re + (star u ⬝ᵥ B.mulVec u).re := by
      have hC : ((A 0 0).re : ℂ) * ((m2 A B).re : ℂ) =
          ((det2 A).re : ℂ) * ((B 0 0).re : ℂ) + ((star u ⬝ᵥ B.mulVec u).re : ℂ) := by
        rw [herm_diag_ofReal hA.isHermitian 0, herm2_m2_ofReal hA.isHermitian hB.isHermitian,
            herm2_det2_ofReal hA.isHermitian, herm_diag_ofReal hB.isHermitian 0,
            herm_quad_ofReal hB.isHermitian u]
        simp only [m2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg]
        rw [herm_off_conj hA.isHermitian 0 1, herm_off_conj hA.isHermitian 0 0]
        ring
      exact Complex.ofReal_injective (by push_cast; exact hC)
    have h1 : 0 ≤ (det2 A).re * (B 0 0).re :=
      mul_nonneg (posSemidef2_det2_nonneg hA) (posSemidef_diag_re_nonneg hB 0)
    have h2 : 0 ≤ (star u ⬝ᵥ B.mulVec u).re := posSemidef_quad_re_nonneg hB u
    nlinarith

lemma det2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    det2 (X + Y) = det2 X + m2 X Y + det2 Y := by
  simp [det2, m2]; ring

lemma det2_sub_outer2 (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    det2 (M - outer2 u) = det2 M - star u ⬝ᵥ (adj2 M).mulVec u := by
  simp only [det2, outer2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

lemma m2_outer2 (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    m2 M (outer2 u) = star u ⬝ᵥ (adj2 M).mulVec u := by
  simp only [m2, outer2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma det2_add_ge {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (det2 A).re ≤ (det2 (A + B)).re := by
  rw [det2_add, Complex.add_re, Complex.add_re]
  linarith [m2_nonneg hA hB, posSemidef2_det2_nonneg hB]

lemma det2_le_of_sub_posSemidef {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : (det2 A).re ≤ (det2 B).re := by
  have h := det2_add_ge hA hBA
  simpa [add_sub_cancel] using h

/-- Cauchy–Schwarz for any `2 × 2` Hermitian PSD matrix `H`. -/
lemma cauchy_schwarz_herm2 {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef) (a b : Fin 2 → ℂ) :
    ((star a ⬝ᵥ H.mulVec b).re) ^ 2 ≤ (star a ⬝ᵥ H.mulVec a).re * (star b ⬝ᵥ H.mulVec b).re := by
  set α := (star a ⬝ᵥ H.mulVec a).re
  set β := (star b ⬝ᵥ H.mulVec b).re
  set γ := (star a ⬝ᵥ H.mulVec b).re
  have hα : 0 ≤ α := posSemidef_quad_re_nonneg hH a
  have hβ : 0 ≤ β := posSemidef_quad_re_nonneg hH b
  have hquad : ∀ t : ℝ, 0 ≤ α * t ^ 2 + 2 * γ * t + β := by
    intro t
    have hq := posSemidef_quad_re_nonneg hH ((t : ℂ) • a + b)
    have hsym : star (star a ⬝ᵥ H.mulVec b) = star b ⬝ᵥ H.mulVec a := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul',
        star_star, herm_off_conj hH.isHermitian]
      ring
    have hexp : (star ((t : ℂ) • a + b) ⬝ᵥ H.mulVec ((t : ℂ) • a + b)).re =
        α * t ^ 2 + 2 * γ * t + β := by
      have hC : star ((t : ℂ) • a + b) ⬝ᵥ H.mulVec ((t : ℂ) • a + b) =
          ((t : ℂ) * (t : ℂ)) * (star a ⬝ᵥ H.mulVec a) +
          (t : ℂ) * ((star a ⬝ᵥ H.mulVec b) + star (star a ⬝ᵥ H.mulVec b)) +
          (star b ⬝ᵥ H.mulVec b) := by
        rw [hsym]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hC, ← herm_quad_ofReal hH.isHermitian a, ← herm_quad_ofReal hH.isHermitian b]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re]
      ring
    rwa [hexp] at hq
  by_cases hα0 : α = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * γ * t + β := fun t => by have := hquad t; rw [hα0] at this; linarith
    have hγ0 : γ = 0 := by
      by_contra hne
      have h1 := hlin (-(β + 1) / (2 * γ))
      have hmul : 2 * γ * (-(β + 1) / (2 * γ)) = -(β + 1) := by field_simp [hne]
      linarith
    rw [hα0, hγ0]; norm_num
  · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hmin := hquad (-γ / α)
    have hcalc : α * (-γ / α) ^ 2 + 2 * γ * (-γ / α) + β = (α * β - γ ^ 2) / α := by
      field_simp [ne_of_gt hαp]; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-! ### Critic's Three Exact `2 × 2` Identities (Zero `sqrt`, Zero `CFC`, Zero `inv_le_inv`!) -/

/-- **Critic Identity #1 (for Orbits #5 & #9):** `tr(adj(B) A) B - det(B) A = B adj(A) B`. -/
lemma critic_id1 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (m2 B A) • B - (det2 B) • A = B * adj2 A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2, det2, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Critic Identity #1b (adjugate form for Orbit #9):**
`m2(B, A) adj(B) - adj(B) A adj(B) = det(B) adj(A)`. -/
lemma critic_id1_adj (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (m2 B A) • adj2 B - adj2 B * A * adj2 B = (det2 B) • adj2 A := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [m2, det2, adj2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

/-- **Critic Identity #2 (for Orbit #10 Step 3 — eliminates `M^{1/2}` & ONB `{u₁, u₂}` completely!):**
`(v₁* M v₁) (p* adj(M) q) = det(M) (p* v₁)(v₁* q) + conj(det(M v₁, p)) det(M v₁, q)`. -/
lemma critic_id2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (v₁ p q : Fin 2 → ℂ) :
    (star v₁ ⬝ᵥ M.mulVec v₁) * (star p ⬝ᵥ (adj2 M).mulVec q) =
      det2 M * (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) +
        star (det2vec (M.mulVec v₁) p) * det2vec (M.mulVec v₁) q := by
  simp only [dotProduct, Matrix.mulVec, adj2, det2, det2vec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_sub, star_add, star_mul']
  rw [herm_off_conj hM 0 0, herm_off_conj hM 1 1, herm_off_conj hM 0 1, herm_off_conj hM 1 0]
  ring

/-- **Critic Identity #3 (for Orbit #10 Step 4 — eliminates `Matrix.PosDef.inv_le_inv` completely!):**
For `NB = M + SA`, `v₁ = adj(NB) e₀`, `vS = adj(SA) e₀`:
`v₁* M v₁ - det(M) (NB)₁₁ = det(M) (SA)₁₁ + vS* M vS`. -/
lemma critic_id3 {M SA : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (hSA : SA.IsHermitian) :
    let NB := M + SA
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    let vS : Fin 2 → ℂ := (adj2 SA).mulVec ![1, 0]
    star v₁ ⬝ᵥ M.mulVec v₁ - det2 M * NB 1 1 = det2 M * SA 1 1 + star vS ⬝ᵥ M.mulVec vS := by
  intro NB v₁ vS
  have hM11 : star (M 1 1) = M 1 1 := herm_off_conj hM 1 1
  have hM10 : star (M 1 0) = M 0 1 := herm_off_conj hM 1 0
  have hS11 : star (SA 1 1) = SA 1 1 := herm_off_conj hSA 1 1
  have hS10 : star (SA 1 0) = SA 0 1 := herm_off_conj hSA 1 0
  simp only [NB, v₁, vS, dotProduct, Matrix.mulVec, adj2, det2, Fin.sum_univ_two, Pi.star_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, star_add, star_neg,
    hM11, hM10, hS11, hS10]
  ring

/-! ### `3 × 3` Schur Complements and `LDLᴴ` Rank-1 Decomposition -/

/-- `1 × 1` Schur complement of `H : M₃(ℂ)` at index `0` (yields a `2 × 2` matrix on `{1, 2}`). -/
def schur0 (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sub2 H 1 2 - (H 0 0)⁻¹ • outer2 ![H 1 0, H 2 0]

/-- `1 × 1` Schur complement of `H : M₃(ℂ)` at index `2` (yields a `2 × 2` matrix on `{0, 1}`). -/
def schur2 (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sub2 H 0 1 - (H 2 2)⁻¹ • outer2 ![H 0 2, H 1 2]

lemma schur0_isHermitian {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (schur0 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schur0, sub2, outer2, Matrix.conjTranspose_apply, herm_off_conj hH, mul_comm]

lemma schur2_isHermitian {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    (schur2 H).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schur2, sub2, outer2, Matrix.conjTranspose_apply, herm_off_conj hH, mul_comm]

lemma schur0_posDef {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) : (schur0 H).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨schur0_isHermitian hH.isHermitian, fun x hx => ?_⟩
  have h00_ne : H 0 0 ≠ 0 := fun h0 => by
    have := posDef_diag_re_pos hH 0; rw [h0] at this; simp at this
  let u : Fin 2 → ℂ := ![H 1 0, H 2 0]
  let y : Fin 3 → ℂ := ![-(H 0 0)⁻¹ * (star u ⬝ᵥ x), x 0, x 1]
  have hy : y ≠ 0 := by
    intro hy0; apply hx; funext i; fin_cases i
    · simpa [y] using congrFun hy0 1
    · simpa [y] using congrFun hy0 2
  have heq : star x ⬝ᵥ (schur0 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    have h00 : star (H 0 0) = H 0 0 := herm_off_conj hH.isHermitian 0 0
    have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH.isHermitian 1 0
    have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH.isHermitian 2 0
    simp only [schur0, sub2, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
      y, u, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_fin_one,
      star_neg, star_mul', star_add, star_inv₀, h00, h10, h20]
    field_simp [h00_ne]
    ring
  rw [heq]; exact posDef_quad_re_pos hH hy

lemma schur2_posDef {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) : (schur2 H).PosDef := by
  rw [posDef_iff_herm_quad_re]
  refine ⟨schur2_isHermitian hH.isHermitian, fun x hx => ?_⟩
  have h22_ne : H 2 2 ≠ 0 := fun h0 => by
    have := posDef_diag_re_pos hH 2; rw [h0] at this; simp at this
  let u : Fin 2 → ℂ := ![H 0 2, H 1 2]
  let y : Fin 3 → ℂ := ![x 0, x 1, -(H 2 2)⁻¹ * (star u ⬝ᵥ x)]
  have hy : y ≠ 0 := by
    intro hy0; apply hx; funext i; fin_cases i
    · simpa [y] using congrFun hy0 0
    · simpa [y] using congrFun hy0 1
  have heq : star x ⬝ᵥ (schur2 H).mulVec x = star y ⬝ᵥ H.mulVec y := by
    have h22 : star (H 2 2) = H 2 2 := herm_off_conj hH.isHermitian 2 2
    have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH.isHermitian 0 2
    have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH.isHermitian 1 2
    simp only [schur2, sub2, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
      y, u, Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_fin_one,
      star_neg, star_mul', star_add, star_inv₀, h22, h02, h12]
    field_simp [h22_ne]
    ring
  rw [heq]; exact posDef_quad_re_pos hH hy

lemma det3_eq_schur0 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h00 : H 0 0 ≠ 0) :
    H.det = H 0 0 * det2 (schur0 H) := by
  have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH 1 0
  have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH 2 0
  simp only [Matrix.det_fin_three, det2, schur0, sub2, outer2, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h10, h20]
  field_simp [h00]
  ring

lemma det3_eq_schur2 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h22 : H 2 2 ≠ 0) :
    H.det = H 2 2 * det2 (schur2 H) := by
  have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH 0 2
  have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH 1 2
  simp only [Matrix.det_fin_three, det2, schur2, sub2, outer2, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h02, h12]
  field_simp [h22]
  ring

lemma Psi0_eq_schur0 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h00 : H 0 0 ≠ 0) :
    Psi0 H = H 0 0 * det2 (1 - schur0 H) := by
  have h10 : star (H 1 0) = H 0 1 := herm_off_conj hH 1 0
  have h20 : star (H 2 0) = H 0 2 := herm_off_conj hH 2 0
  simp only [Psi0, det2, schur0, sub2, outer2, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h20]
  norm_num
  field_simp [h00]
  ring

lemma Psi2_eq_schur2 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (h22 : H 2 2 ≠ 0) :
    Psi2 H = H 2 2 * det2 (1 - schur2 H) := by
  have h02 : star (H 0 2) = H 2 0 := herm_off_conj hH 0 2
  have h12 : star (H 1 2) = H 2 1 := herm_off_conj hH 1 2
  simp only [Psi2, det2, schur2, sub2, outer2, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h02, h12]
  norm_num
  field_simp [h22]
  ring

/-- Explicit 3-term `LDLᴴ` rank-1 decomposition of any `3 × 3` PosDef matrix (zero eigenvalues/sqrt!). -/
lemma posDef3_ldl {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.PosDef) :
    ∃ (d : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℂ),
      (∀ k, 0 < d k) ∧ H = ∑ k : Fin 3, (d k : ℂ) • outer3 (u k) := by
  have h00_pos : 0 < (H 0 0).re := posDef_diag_re_pos hH 0
  have h00_ne : H 0 0 ≠ 0 := fun h0 => by rw [h0] at h00_pos; simp at h00_pos
  set S := schur0 H
  have hS : S.PosDef := schur0_posDef hH
  have hs00_pos : 0 < (S 0 0).re := posDef_diag_re_pos hS 0
  have hs00_ne : S 0 0 ≠ 0 := fun h0 => by rw [h0] at hs00_pos; simp at hs00_pos
  have hdetS_pos : 0 < (det2 S).re := posDef2_det2_pos hS
  let d : Fin 3 → ℝ := ![(H 0 0).re⁻¹, (S 0 0).re⁻¹, (det2 S).re / (S 0 0).re]
  let u : Fin 3 → Fin 3 → ℂ :=
    ![![H 0 0, H 1 0, H 2 0], ![0, S 0 0, S 1 0], ![0, 0, 1]]
  refine ⟨d, u, ?_, ?_⟩
  · intro k; fin_cases k
    · exact inv_pos.mpr h00_pos
    · exact inv_pos.mpr hs00_pos
    · exact div_pos hdetS_pos hs00_pos
  · have hH00 : ((H 0 0).re : ℂ) = H 0 0 := herm_diag_ofReal hH.isHermitian 0
    have hS00 : ((S 0 0).re : ℂ) = S 0 0 := herm_diag_ofReal hS.isHermitian 0
    have hdetS : ((det2 S).re : ℂ) = det2 S := herm2_det2_ofReal hS.isHermitian
    have h00s : star (H 0 0) = H 0 0 := herm_off_conj hH.isHermitian 0 0
    have h10s : star (H 1 0) = H 0 1 := herm_off_conj hH.isHermitian 1 0
    have h20s : star (H 2 0) = H 0 2 := herm_off_conj hH.isHermitian 2 0
    have hS00s : star (S 0 0) = S 0 0 := herm_off_conj hS.isHermitian 0 0
    have hS10s : star (S 1 0) = S 0 1 := herm_off_conj hS.isHermitian 1 0
    have hS_00 : S 0 0 = H 1 1 - (H 0 0)⁻¹ * (H 1 0 * H 0 1) := by
      simp [S, schur0, sub2, outer2, h10s]
    have hS_01 : S 0 1 = H 1 2 - (H 0 0)⁻¹ * (H 1 0 * H 0 2) := by
      simp [S, schur0, sub2, outer2, h20s]
    have hS_10 : S 1 0 = H 2 1 - (H 0 0)⁻¹ * (H 2 0 * H 0 1) := by
      simp [S, schur0, sub2, outer2, h10s]
    have hS_11 : S 1 1 = H 2 2 - (H 0 0)⁻¹ * (H 2 0 * H 0 2) := by
      simp [S, schur0, sub2, outer2, h20s]
    ext i j
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply, outer3, d, u, hH00, hS00, hdetS,
        h00s, h10s, h20s, hS00s, hS10s]
    · field_simp [h00_ne]
    · field_simp [h00_ne]
    · field_simp [h00_ne]
    · field_simp [h00_ne]
    · rw [hS_00]; field_simp [h00_ne, hs00_ne]; ring
    · rw [hS_01]; field_simp [h00_ne, hs00_ne]; ring
    · field_simp [h00_ne]
    · rw [hS_10]; field_simp [h00_ne, hs00_ne]; ring
    · simp only [det2]
      have hmid : (S 0 0)⁻¹ * (S 1 0 * S 0 1) + (S 0 0 * S 1 1 - S 0 1 * S 1 0) / S 0 0 = S 1 1 := by
        field_simp [hs00_ne]; ring
      rw [add_assoc, hmid, hS_11]
      field_simp [h00_ne]; ring

lemma m21_add_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    m21 X (Y₁ + Y₂) = m21 X Y₁ + m21 X Y₂ := by
  simp only [m21, Matrix.add_apply]; ring

lemma m21_smul_right (X Y : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) :
    m21 X (c • Y) = c * m21 X Y := by
  simp only [m21, Matrix.smul_apply, smul_eq_mul]; ring

lemma m21_sum3_outer3 (d0 d1 d2 : ℂ) (u0 u1 u2 w : Fin 3 → ℂ) :
    m21 (d0 • outer3 u0 + d1 • outer3 u1 + d2 • outer3 u2) (outer3 w) =
      (d0 * d1) * ((Matrix.of ![u0, u1, w]).det * star (Matrix.of ![u0, u1, w]).det) +
      (d0 * d2) * ((Matrix.of ![u0, u2, w]).det * star (Matrix.of ![u0, u2, w]).det) +
      (d1 * d2) * ((Matrix.of ![u1, u2, w]).det * star (Matrix.of ![u1, u2, w]).det) := by
  simp only [m21, outer3, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, star_sub, star_add, star_mul']
  ring

lemma m21_outer3_nonneg {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.PosDef) (w : Fin 3 → ℂ) :
    0 ≤ (m21 X (outer3 w)).re := by
  obtain ⟨d, u, hd, hX_eq⟩ := posDef3_ldl hX
  rw [hX_eq, Fin.sum_univ_three, m21_sum3_outer3]
  have hns : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [hns, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have h01 : 0 ≤ d 0 * d 1 * Complex.normSq (Matrix.of ![u 0, u 1, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 0)) (le_of_lt (hd 1))) (Complex.normSq_nonneg _)
  have h02 : 0 ≤ d 0 * d 2 * Complex.normSq (Matrix.of ![u 0, u 2, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 0)) (le_of_lt (hd 2))) (Complex.normSq_nonneg _)
  have h12 : 0 ≤ d 1 * d 2 * Complex.normSq (Matrix.of ![u 1, u 2, w]).det :=
    mul_nonneg (mul_nonneg (le_of_lt (hd 1)) (le_of_lt (hd 2))) (Complex.normSq_nonneg _)
  linarith

lemma m21_posDef_nonneg {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ (m21 A B).re := by
  obtain ⟨d, u, hd, hB_eq⟩ := posDef3_ldl hB
  rw [hB_eq, Fin.sum_univ_three, m21_add_right, m21_add_right,
      m21_smul_right, m21_smul_right, m21_smul_right]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h0 : 0 ≤ d 0 * (m21 A (outer3 (u 0))).re :=
    mul_nonneg (le_of_lt (hd 0)) (m21_outer3_nonneg hA (u 0))
  have h1 : 0 ≤ d 1 * (m21 A (outer3 (u 1))).re :=
    mul_nonneg (le_of_lt (hd 1)) (m21_outer3_nonneg hA (u 1))
  have h2 : 0 ≤ d 2 * (m21 A (outer3 (u 2))).re :=
    mul_nonneg (le_of_lt (hd 2)) (m21_outer3_nonneg hA (u 2))
  linarith

lemma m111_outer3 (u v w : Fin 3 → ℂ) :
    m111 (outer3 u) (outer3 v) (outer3 w) =
      (Complex.normSq (Matrix.of ![u, v, w]).det : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def]
  simp only [m111, outer3, Matrix.det_fin_three, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, star_sub, star_add, star_mul']
  ring

lemma m111_add_left (X₁ X₂ Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
    m111 (X₁ + X₂) Y Z = m111 X₁ Y Z + m111 X₂ Y Z := by
  simp only [m111, Matrix.det_fin_three, Matrix.add_apply]; ring

lemma m111_smul_left (c : ℂ) (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) :
    m111 (c • X) Y Z = c * m111 X Y Z := by
  simp only [m111, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma m111_comm_12 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : m111 X Y Z = m111 Y X Z := by
  simp only [m111, add_comm X Y, add_right_comm]
  ring

lemma m111_comm_23 (X Y Z : Matrix (Fin 3) (Fin 3) ℂ) : m111 X Y Z = m111 X Z Y := by
  have h1 : X + Y + Z = X + Z + Y := by abel
  have h2 : Y + Z = Z + Y := add_comm Y Z
  simp only [m111, h1, h2]
  ring

lemma m111_posDef_nonneg {A B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) : 0 ≤ (m111 A B C).re := by
  obtain ⟨da, ua, hda, hA_eq⟩ := posDef3_ldl hA
  obtain ⟨db, ub, hdb, hB_eq⟩ := posDef3_ldl hB
  obtain ⟨dc, uc, hdc, hC_eq⟩ := posDef3_ldl hC
  have hlin_sum : ∀ (f : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (Y Z : Matrix (Fin 3) (Fin 3) ℂ),
      m111 (∑ i : Fin 3, f i) Y Z = ∑ i : Fin 3, m111 (f i) Y Z := by
    intro f Y Z
    simp only [Fin.sum_univ_three, m111_add_left]
  rw [hA_eq, hlin_sum, re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [m111_smul_left, m111_comm_12, hB_eq, hlin_sum, Finset.mul_sum, re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [m111_smul_left, m111_comm_12, m111_comm_23, m111_comm_12, hC_eq, hlin_sum,
      Finset.mul_sum, Finset.mul_sum, re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [m111_smul_left, m111_outer3]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (le_of_lt (hda i))
    (mul_nonneg (le_of_lt (hdb j)) (mul_nonneg (le_of_lt (hdc k)) (Complex.normSq_nonneg _)))

end MatrixAlgebra

/-! ### Section 2: `3 × 3` POVM Definitions, Strict Perturbation, and Continuity Transfer -/

/-- A `3 × 3` complex 3-outcome POVM: three Hermitian PSD matrices summing to `I₃`. -/
def IsPOVM3 (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A + B + C = 1

/-- A strictly positive definite `3 × 3` complex 3-outcome POVM. -/
def IsStrictPOVM3 (A B C : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.PosDef ∧ B.PosDef ∧ C.PosDef ∧ A + B + C = 1

/-- Strict interior perturbation `M_t = (1 - t) M + (t / 3) I₃`. -/
def perturbMat (M : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 - t : ℝ) : ℂ) • M + ((t / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

lemma perturbMat_posDef {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : (perturbMat M t).PosDef := by
  rw [posDef_iff_herm_quad_re]
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  have ht3 : (0 : ℝ) < t / 3 := by linarith
  have hH : (perturbMat M t).IsHermitian := by
    ext i j
    have hij := herm_off_conj hM.isHermitian j i
    simp only [perturbMat, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij]
    by_cases h : i = j <;> simp [h, Ne.symm]
  refine ⟨hH, fun x hx => ?_⟩
  have hq : star x ⬝ᵥ (perturbMat M t).mulVec x =
      ((1 - t : ℝ) : ℂ) * (star x ⬝ᵥ M.mulVec x) + ((t / 3 : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    simp only [perturbMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hMnn : 0 ≤ (star x ⬝ᵥ M.mulVec x).re := posSemidef_quad_re_nonneg hM x
  have hxpos : 0 < (star x ⬝ᵥ x).re := by
    have hsum : (star x ⬝ᵥ x).re = ∑ i : Fin 3, Complex.normSq (x i) := by
      rw [dotProduct, re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm, Complex.mul_conj]
    rw [hsum]
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, x i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  nlinarith

lemma perturbPOVM_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsStrictPOVM3 (perturbMat A t) (perturbMat B t) (perturbMat C t) := by
  rcases h with ⟨hA, hB, hC, hsum⟩
  refine ⟨perturbMat_posDef hA ht0 ht1, perturbMat_posDef hB ht0 ht1,
          perturbMat_posDef hC ht0 ht1, ?_⟩
  ext i j
  have hs := congrFun (congrFun hsum i) j
  simp only [perturbMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hs ⊢
  push_cast
  linear_combination (1 - (t : ℂ)) * hs

lemma perturbMat_zero (M : Matrix (Fin 3) (Fin 3) ℂ) : perturbMat M 0 = M := by
  ext i j; simp [perturbMat]

lemma nonneg_of_strict_tendsto {F : ℝ → ℝ} (hcont : Continuous F)
    (hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ F t) : 0 ≤ F 0 := by
  have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hFtend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (F 0)) :=
    (hcont.tendsto 0).comp htend
  refine ge_of_tendsto hFtend (Filter.Eventually.of_forall fun n => ?_)
  apply hpos
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

/-! ### Section 3: Analytic Proofs of Orbits #1–#9 on Strict `3 × 3` POVMs -/

section Orbits1to9

lemma orbit1_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ A.det.re := by
  have h00 : 0 < (A 0 0).re := posDef_diag_re_pos h.1 0
  have h00_ne : A 0 0 ≠ 0 := fun h0 => by rw [h0] at h00; simp at h00
  have hS : 0 < (det2 (schur0 A)).re := posDef2_det2_pos (schur0_posDef h.1)
  have heq : A.det.re = (A 0 0).re * (det2 (schur0 A)).re := by
    have hC : (A.det.re : ℂ) = ((A 0 0).re : ℂ) * ((det2 (schur0 A)).re : ℂ) := by
      rw [herm3_det_ofReal h.1.isHermitian, herm_diag_ofReal h.1.isHermitian 0,
          herm2_det2_ofReal (schur0_isHermitian h.1.isHermitian)]
      exact det3_eq_schur0 h.1.isHermitian h00_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [heq]; positivity

lemma orbit2_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (det2 (sub2 A 0 1) - A.det).re := by
  have hA01 : (sub2 A 0 1).PosDef := sub2_posDef h.1 (by decide)
  have hd : 0 < (det2 (sub2 A 0 1)).re := posDef2_det2_pos hA01
  let u : Fin 2 → ℂ := ![A 0 2, A 1 2]
  have hdet_id : (A.det).re =
      (det2 (sub2 A 0 1)).re * (A 2 2).re - (star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re := by
    have hC : (A.det.re : ℂ) =
        ((det2 (sub2 A 0 1)).re : ℂ) * ((A 2 2).re : ℂ) -
          ((star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re : ℂ) := by
      rw [herm3_det_ofReal h.1.isHermitian, herm2_det2_ofReal hA01.isHermitian,
          herm_diag_ofReal h.1.isHermitian 2,
          herm_quad_ofReal (adj2_isHermitian hA01.isHermitian) u]
      have h02 : star (A 0 2) = A 2 0 := herm_off_conj h.1.isHermitian 0 2
      have h12 : star (A 1 2) = A 2 1 := herm_off_conj h.1.isHermitian 1 2
      simp only [Matrix.det_fin_three, det2, sub2, adj2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, u, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h02, h12]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hA22_le : (A 2 2).re ≤ 1 := by
    have hs := congrArg Complex.re (congrFun (congrFun h.2.2.2 2) 2)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hs
    linarith [posDef_diag_re_pos h.2.1 2, posDef_diag_re_pos h.2.2.1 2]
  have hq : 0 ≤ (star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re :=
    posSemidef_quad_re_nonneg (adj2_posDef hA01).posSemidef u
  rw [Complex.sub_re, hdet_id]
  nlinarith

lemma orbit3_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m21 A B).re :=
  m21_posDef_nonneg h.1 h.2.1

lemma orbit4_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi2 C).re := by
  have hc : 0 < (C 2 2).re := posDef_diag_re_pos h.2.2.1 2
  have hc_ne : C 2 2 ≠ 0 := fun h0 => by rw [h0] at hc; simp at hc
  have h1S : (1 - schur2 C).PosSemidef := by
    have heq : 1 - schur2 C =
        sub2 A 0 1 + sub2 B 0 1 + (((C 2 2).re⁻¹ : ℝ) : ℂ) • outer2 ![C 0 2, C 1 2] := by
      have hC22 : ((C 2 2).re : ℂ) = C 2 2 := herm_diag_ofReal h.2.2.1.isHermitian 2
      ext i j
      have hs := congrFun (congrFun h.2.2.2 (![0, 1] i)) (![0, 1] j)
      fin_cases i <;> fin_cases j <;>
        (simp [schur2, sub2, outer2, hC22] at hs ⊢; linear_combination -hs)
    rw [heq]
    exact psd_add (psd_add (sub2_posSemidef h.1.posSemidef 0 1) (sub2_posSemidef h.2.1.posSemidef 0 1))
      (psd_smul_real (outer2_posSemidef _) (inv_nonneg.mpr (le_of_lt hc)))
  have hpsi : (Psi2 C).re = (C 2 2).re * (det2 (1 - schur2 C)).re := by
    have hC : ((Psi2 C).re : ℂ) = ((C 2 2).re : ℂ) * ((det2 (1 - schur2 C)).re : ℂ) := by
      have hPsi_im : (Psi2 C).im = 0 := by
        simp only [Psi2, Complex.add_im, Complex.sub_im, herm_diag_im_zero h.2.2.1.isHermitian 2,
          herm2_det2_im_zero (sub2_posSemidef h.2.2.1.posSemidef 0 2).isHermitian,
          herm2_det2_im_zero (sub2_posSemidef h.2.2.1.posSemidef 1 2).isHermitian,
          herm3_det_im_zero h.2.2.1.isHermitian]
        ring
      have hPsi_r : ((Psi2 C).re : ℂ) = Psi2 C := Complex.ext (by simp) (by simp [hPsi_im])
      rw [hPsi_r, herm_diag_ofReal h.2.2.1.isHermitian 2, herm2_det2_ofReal h1S.isHermitian]
      exact Psi2_eq_schur2 h.2.2.1.isHermitian hc_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [hpsi]
  exact mul_nonneg (le_of_lt hc) (posSemidef2_det2_nonneg h1S)

/-- **Orbit #5 (using Critic Identity #1 — ZERO `sqrt`, ZERO `Matrix.inv`!).** -/
lemma orbit5_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (det2 (sub2 B 0 2) + m2 (sub2 A 0 2) (sub2 B 0 2) - B.det - m21 B A).re := by
  set B2 := sub2 B 0 2
  set A2 := sub2 A 0 2
  have hB2 : B2.PosDef := sub2_posDef h.2.1 (by decide)
  have hA2 : A2.PosDef := sub2_posDef h.1 (by decide)
  set d : ℝ := (det2 B2).re
  set t : ℝ := (m2 B2 A2).re
  have hd : 0 < d := posDef2_det2_pos hB2
  have ht : 0 < t := by
    have hB2_00 : 0 < (B2 0 0).re := posDef_diag_re_pos hB2 0
    have hA2_00 : 0 < (A2 0 0).re := posDef_diag_re_pos hA2 0
    let u0 : Fin 2 → ℂ := ![-B2 0 1, B2 0 0]
    have hid : (B2 0 0).re * t = d * (A2 0 0).re + (star u0 ⬝ᵥ A2.mulVec u0).re := by
      have hC : ((B2 0 0).re : ℂ) * (t : ℂ) =
          (d : ℂ) * ((A2 0 0).re : ℂ) + ((star u0 ⬝ᵥ A2.mulVec u0).re : ℂ) := by
        rw [herm_diag_ofReal hB2.isHermitian 0, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
            herm2_det2_ofReal hB2.isHermitian, herm_diag_ofReal hA2.isHermitian 0,
            herm_quad_ofReal hA2.isHermitian u0]
        simp only [m2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u0, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg,
          herm_off_conj hB2.isHermitian]
        ring
      exact Complex.ofReal_injective (by push_cast; exact hC)
    have hq : 0 ≤ (star u0 ⬝ᵥ A2.mulVec u0).re := posSemidef_quad_re_nonneg hA2.posSemidef u0
    nlinarith
  let u : Fin 2 → ℂ := ![B 0 1, B 2 1]
  let z : Fin 2 → ℂ := (adj2 B2).mulVec u
  let zt : Fin 3 → ℂ := ![-z 0, det2 B2, -z 1]
  let vaux : Fin 3 → ℂ := ![z 0, m2 B2 A2, z 1]
  have hJS : d * (det2 B2 + m2 A2 B2 - B.det - m21 B A).re =
      (d + t) * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) -
        (star zt ⬝ᵥ A.mulVec zt).re := by
    have hC : (d : ℂ) * ((det2 B2 + m2 A2 B2 - B.det - m21 B A).re : ℂ) =
        ((d : ℂ) + (t : ℂ)) * ((d : ℂ) * (1 - ((B 1 1).re : ℂ)) +
          ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ)) -
        ((star zt ⬝ᵥ A.mulVec zt).re : ℂ) := by
      have hre_lhs : ((det2 B2 + m2 A2 B2 - B.det - m21 B A).re : ℂ) =
          det2 B2 + m2 A2 B2 - B.det - m21 B A := by
        apply Complex.ext
        · simp
        · simp [herm2_det2_im_zero hB2.isHermitian, herm2_m2_im_zero hA2.isHermitian hB2.isHermitian,
                herm3_det_im_zero h.2.1.isHermitian, herm3_m21_im_zero h.2.1.isHermitian h.1.isHermitian]
      rw [hre_lhs, herm2_det2_ofReal hB2.isHermitian, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
          herm_diag_ofReal h.2.1.isHermitian 1, herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u,
          herm_quad_ofReal h.1.isHermitian zt]
      have hB01 : star (B 0 1) = B 1 0 := herm_off_conj h.2.1.isHermitian 0 1
      have hB21 : star (B 2 1) = B 1 2 := herm_off_conj h.2.1.isHermitian 2 1
      have hB02 : star (B 0 2) = B 2 0 := herm_off_conj h.2.1.isHermitian 0 2
      have hB20 : star (B 2 0) = B 0 2 := herm_off_conj h.2.1.isHermitian 2 0
      have hB00 : star (B 0 0) = B 0 0 := herm_off_conj h.2.1.isHermitian 0 0
      have hB22 : star (B 2 2) = B 2 2 := herm_off_conj h.2.1.isHermitian 2 2
      simp only [B2, A2, zt, z, u, sub2, det2, adj2, m2, m21, Matrix.det_fin_three,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        star_neg, star_add, star_sub, star_mul',
        hB01, hB21, hB02, hB20, hB00, hB22]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hquad_id : t * (star zt ⬝ᵥ A.mulVec zt).re + d * (star vaux ⬝ᵥ A.mulVec vaux).re =
      (d + t) * (t * d * (A 1 1).re + (star z ⬝ᵥ A2.mulVec z).re) := by
    have hC : (t : ℂ) * ((star zt ⬝ᵥ A.mulVec zt).re : ℂ) +
        (d : ℂ) * ((star vaux ⬝ᵥ A.mulVec vaux).re : ℂ) =
        ((d : ℂ) + (t : ℂ)) * ((t : ℂ) * (d : ℂ) * ((A 1 1).re : ℂ) +
          ((star z ⬝ᵥ A2.mulVec z).re : ℂ)) := by
      rw [herm2_det2_ofReal hB2.isHermitian, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
          herm_quad_ofReal h.1.isHermitian zt, herm_quad_ofReal h.1.isHermitian vaux,
          herm_diag_ofReal h.1.isHermitian 1, herm_quad_ofReal hA2.isHermitian z]
      have hd_s : star (det2 B2) = det2 B2 := by rw [← herm2_det2_ofReal hB2.isHermitian]; simp
      have ht_s : star (m2 B2 A2) = m2 B2 A2 := by
        rw [← herm2_m2_ofReal hB2.isHermitian hA2.isHermitian]; simp
      simp only [zt, vaux, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, star_neg, hd_s, ht_s]
      simp only [A2, sub2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hcrit_bound : (star z ⬝ᵥ A2.mulVec z).re ≤ t * (star u ⬝ᵥ (adj2 B2).mulVec u).re := by
    have hnn : 0 ≤ (star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re :=
      posSemidef_quad_re_nonneg (adj2_posDef hA2).posSemidef (B2.mulVec z)
    have hgap : d * (t * (star u ⬝ᵥ (adj2 B2).mulVec u).re - (star z ⬝ᵥ A2.mulVec z).re) =
        (star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re := by
      have hC : (d : ℂ) * ((t : ℂ) * ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) -
            ((star z ⬝ᵥ A2.mulVec z).re : ℂ)) =
          ((star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re : ℂ) := by
        rw [herm2_det2_ofReal hB2.isHermitian, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
            herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u, herm_quad_ofReal hA2.isHermitian z,
            herm_quad_ofReal (adj2_isHermitian hA2.isHermitian) (B2.mulVec z)]
        have h1 := critic_id1 A2 B2
        have hBz : B2 * adj2 B2 = (det2 B2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [adj2, det2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        have hq1 : star z ⬝ᵥ ((m2 B2 A2) • B2 - (det2 B2) • A2).mulVec z =
            star z ⬝ᵥ (B2 * adj2 A2 * B2).mulVec z := by rw [h1]
        have hqL : star z ⬝ᵥ ((m2 B2 A2) • B2 - (det2 B2) • A2).mulVec z =
            m2 B2 A2 * (det2 B2 * (star u ⬝ᵥ (adj2 B2).mulVec u)) -
            det2 B2 * (star z ⬝ᵥ A2.mulVec z) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
              dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          congr 1; congr 1
          have hB2z : B2.mulVec z = (det2 B2) • u := by
            dsimp only [z]; rw [Matrix.mulVec_mulVec, hBz, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hB2z, dotProduct_smul, smul_eq_mul]
          have hzu : star z ⬝ᵥ u = star u ⬝ᵥ (adj2 B2).mulVec u := by
            simp only [z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
              star_mul', herm_off_conj (adj2_isHermitian hB2.isHermitian)]
            ring
          rw [hzu]
        have hqR : star z ⬝ᵥ (B2 * adj2 A2 * B2).mulVec z =
            star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
            star_mul', herm_off_conj hB2.isHermitian]
          ring
        rw [hqL, hqR] at hq1
        linear_combination hq1
      exact Complex.ofReal_injective (by push_cast; exact hC)
    nlinarith
  have hA11_le : (A 1 1).re ≤ 1 - (B 1 1).re := by
    have hs := congrArg Complex.re (congrFun (congrFun h.2.2.2 1) 1)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hs
    linarith [posDef_diag_re_pos h.2.2.1 1]
  have hvaux_nn : 0 ≤ (star vaux ⬝ᵥ A.mulVec vaux).re := posSemidef_quad_re_nonneg h.1.posSemidef vaux
  have h1 : t * d * (A 1 1).re + (star z ⬝ᵥ A2.mulVec z).re ≤
      t * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) := by
    nlinarith [mul_pos ht hd]
  have h2 : t * (star zt ⬝ᵥ A.mulVec zt).re ≤
      (d + t) * (t * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re)) := by nlinarith
  have h3 : (star zt ⬝ᵥ A.mulVec zt).re ≤
      (d + t) * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) := by nlinarith
  nlinarith

/-- **Orbit #6 (Schur-complement superadditivity + `2 × 2` Loewner det monotonicity).** -/
lemma orbit6_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B).re := by
  have hBC : (B + C).PosDef := pd_add_psd h.2.1 h.2.2.1.posSemidef
  have hb : 0 < (B 2 2).re := posDef_diag_re_pos h.2.1 2
  have hc : 0 < (C 2 2).re := posDef_diag_re_pos h.2.2.1 2
  have hbc : 0 < ((B + C) 2 2).re := by simpa using add_pos hb hc
  have hb_ne : B 2 2 ≠ 0 := fun h0 => by rw [h0] at hb; simp at hb
  have hc_ne : C 2 2 ≠ 0 := fun h0 => by rw [h0] at hc; simp at hc
  have hbc_ne : (B + C) 2 2 ≠ 0 := fun h0 => by rw [h0] at hbc; simp at hbc
  have hF6_id : m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B =
      Psi2 B + Psi2 C - Psi2 (B + C) := by
    simp only [Psi2, m2, sub2, det2, m21, Matrix.det_fin_three, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hF6_id]
  set SB := schur2 B
  set SC := schur2 C
  set SBC := schur2 (B + C)
  have hSB : SB.PosDef := schur2_posDef h.2.1
  have hSC : SC.PosDef := schur2_posDef h.2.2.1
  let u : Fin 2 → ℂ := ![B 0 2, B 1 2]
  let v : Fin 2 → ℂ := ![C 0 2, C 1 2]
  let w : Fin 2 → ℂ := (C 2 2) • u - (B 2 2) • v
  have hsuper : (SBC - (SB + SC)).PosSemidef := by
    have hB22 : ((B 2 2).re : ℂ) = B 2 2 := herm_diag_ofReal h.2.1.isHermitian 2
    have hC22 : ((C 2 2).re : ℂ) = C 2 2 := herm_diag_ofReal h.2.2.1.isHermitian 2
    have hcoeff_pos : 0 ≤ (((B 2 2).re * (C 2 2).re * ((B 2 2).re + (C 2 2).re))⁻¹ : ℝ) := by
      positivity
    have heq : SBC - (SB + SC) =
        ((((B 2 2).re * (C 2 2).re * ((B 2 2).re + (C 2 2).re))⁻¹ : ℝ) : ℂ) • outer2 w := by
      ext i j
      have hB22s : star (B 2 2) = B 2 2 := herm_off_conj h.2.1.isHermitian 2 2
      have hC22s : star (C 2 2) = C 2 2 := herm_off_conj h.2.2.1.isHermitian 2 2
      have hbc_ne' : B 2 2 + C 2 2 ≠ 0 := hbc_ne
      fin_cases i <;> fin_cases j <;>
        (simp [SBC, SB, SC, schur2, sub2, outer2, w, u, v, hB22, hC22, hB22s, hC22s];
         field_simp [hb_ne, hc_ne, hbc_ne']; ring)
    rw [heq]
    exact psd_smul_real (outer2_posSemidef w) hcoeff_pos
  have h1SBC : (1 - SBC).PosSemidef := by
    have hBC22 : (((B + C) 2 2).re : ℂ) = (B + C) 2 2 := herm_diag_ofReal hBC.isHermitian 2
    have heq : 1 - SBC =
        sub2 A 0 1 + (((((B + C) 2 2).re)⁻¹ : ℝ) : ℂ) • outer2 ![(B + C) 0 2, (B + C) 1 2] := by
      ext i j
      have hs := congrFun (congrFun h.2.2.2 (![0, 1] i)) (![0, 1] j)
      fin_cases i <;> fin_cases j <;>
        (simp only [SBC, schur2, sub2, outer2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
           Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq,
           ↓reduceIte] at hs ⊢;
         have h22 : ((B 2 2 + C 2 2).re : ℂ) = B 2 2 + C 2 2 := hBC22;
         rw [Complex.ofReal_inv, h22];
         linear_combination -hs)
    rw [heq]
    exact psd_add (sub2_posSemidef h.1.posSemidef 0 1)
      (psd_smul_real (outer2_posSemidef _) (inv_nonneg.mpr (le_of_lt hbc)))
  set M := 1 - SB - SC
  have hM_sub : M - (1 - SBC) = SBC - (SB + SC) := by ext i j; simp [M]; ring
  have hM_psd : M.PosSemidef := by
    have heq : M = (1 - SBC) + (SBC - (SB + SC)) := by ext i j; simp [M]; ring
    rw [heq]; exact psd_add h1SBC hsuper
  have hd_M_ge : (det2 (1 - SBC)).re ≤ (det2 M).re :=
    det2_le_of_sub_posSemidef h1SBC (by rwa [hM_sub])
  have hd_B_ge : (det2 M).re ≤ (det2 (1 - SB)).re := by
    have heq : 1 - SB = M + SC := by ext i j; simp [M]
    rw [heq]; exact det2_add_ge hM_psd hSC.posSemidef
  have hd_C_ge : (det2 M).re ≤ (det2 (1 - SC)).re := by
    have heq : 1 - SC = M + SB := by ext i j; simp [M]; ring
    rw [heq]; exact det2_add_ge hM_psd hSB.posSemidef
  have hpsi_re : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ), X.PosDef →
      (Psi2 X).re = (X 2 2).re * (det2 (1 - schur2 X)).re := by
    intro X hX
    have hx : 0 < (X 2 2).re := posDef_diag_re_pos hX 2
    have hx_ne : X 2 2 ≠ 0 := fun h0 => by rw [h0] at hx; simp at hx
    have h1SX_h : (1 - schur2 X).IsHermitian :=
      Matrix.isHermitian_one.sub (schur2_isHermitian hX.isHermitian)
    have hPsi_im : (Psi2 X).im = 0 := by
      simp only [Psi2, Complex.add_im, Complex.sub_im, herm_diag_im_zero hX.isHermitian 2,
        herm2_det2_im_zero (sub2_posSemidef hX.posSemidef 0 2).isHermitian,
        herm2_det2_im_zero (sub2_posSemidef hX.posSemidef 1 2).isHermitian,
        herm3_det_im_zero hX.isHermitian]
      ring
    have hC : ((Psi2 X).re : ℂ) = ((X 2 2).re : ℂ) * ((det2 (1 - schur2 X)).re : ℂ) := by
      have hpr : ((Psi2 X).re : ℂ) = Psi2 X := Complex.ext (by simp) (by simp [hPsi_im])
      rw [hpr, herm_diag_ofReal hX.isHermitian 2, herm2_det2_ofReal h1SX_h]
      exact Psi2_eq_schur2 hX.isHermitian hx_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [Complex.sub_re, Complex.add_re, hpsi_re B h.2.1, hpsi_re C h.2.2.1, hpsi_re (B + C) hBC]
  have hBC_diag : ((B + C) 2 2).re = (B 2 2).re + (C 2 2).re := rfl
  rw [hBC_diag]
  nlinarith

lemma orbit7_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m2 (sub2 A 0 2) (sub2 B 0 2)).re :=
  m2_nonneg (sub2_posSemidef h.1.posSemidef 0 2) (sub2_posSemidef h.2.1.posSemidef 0 2)

lemma orbit8_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m111 A B C).re :=
  m111_posDef_nonneg h.1 h.2.1 h.2.2.1

/-- Standalone Step-2 identity for Orbit #9 (opaque matrix variables for fast `ring`). -/
lemma orbit9_step2_complex {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    let B2 := sub2 B 1 2
    let C2 := sub2 C 1 2
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    det2 C2 * (m2 B2 C2 - m21 C B) =
      det2 C2 * m2 C2 B2 * (1 - C 0 0) - B 0 0 * (det2 C2) ^ 2 +
      det2 C2 * (star u ⬝ᵥ (adj2 C2).mulVec v + star v ⬝ᵥ (adj2 C2).mulVec u) +
      det2 C2 * (star v ⬝ᵥ (adj2 B2).mulVec v) := by
  intro B2 C2 u v
  have hB10 : star (B 1 0) = B 0 1 := herm_off_conj hB 1 0
  have hB20 : star (B 2 0) = B 0 2 := herm_off_conj hB 2 0
  have hC10 : star (C 1 0) = C 0 1 := herm_off_conj hC 1 0
  have hC20 : star (C 2 0) = C 0 2 := herm_off_conj hC 2 0
  simp only [B2, C2, u, v, sub2, det2, adj2, m2, m21, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hB10, hB20, hC10, hC20]
  ring

/-- **Orbit #9 (using Critic Identity #1b — ZERO `C₁₂^{-1/2}`, ZERO `K^{-1}`!).** -/
lemma orbit9_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi0 B + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 C B).re := by
  set a0 : ℝ := (A 0 0).re
  set b0 : ℝ := (B 0 0).re
  set c0 : ℝ := (C 0 0).re
  have ha0 : 0 < a0 := posDef_diag_re_pos h.1 0
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hc0 : 0 < c0 := posDef_diag_re_pos h.2.2.1 0
  have hb0_ne : B 0 0 ≠ 0 := fun h0 => by have : b0 = 0 := (by simp [b0, h0]); linarith
  set B2 := sub2 B 1 2
  set C2 := sub2 C 1 2
  have hB2 : B2.PosDef := sub2_posDef h.2.1 (by decide)
  have hC2 : C2.PosDef := sub2_posDef h.2.2.1 (by decide)
  set dC : ℝ := (det2 C2).re
  set dB : ℝ := (det2 B2).re
  set t : ℝ := (m2 C2 B2).re
  have hdC : 0 < dC := posDef2_det2_pos hC2
  have hdB : 0 < dB := posDef2_det2_pos hB2
  have ht_nn : 0 ≤ t := m2_nonneg hC2.posSemidef hB2.posSemidef
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
  let w : Fin 2 → ℂ := ![A 1 0, A 2 0]
  have hw_eq : w = -(u + v) := by
    funext i
    have h1 := congrFun (congrFun h.2.2.2 1) 0
    have h2 := congrFun (congrFun h.2.2.2 2) 0
    fin_cases i
    · simp [w, u, v]
      simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] at h1
      linear_combination h1
    · simp [w, u, v]
      simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] at h2
      linear_combination h2
  -- Step 1: Lower bound on Psi0 B
  have hPsi0_lb : b0 * dC + (star u ⬝ᵥ (adj2 C2).mulVec u).re +
      (b0 / a0) * (star w ⬝ᵥ (adj2 C2).mulVec w).re ≤ (Psi0 B).re := by
    have hSA : (schur0 A).PosDef := schur0_posDef h.1
    set Extra : Matrix (Fin 2) (Fin 2) ℂ :=
      ((b0⁻¹ : ℝ) : ℂ) • outer2 u + ((a0⁻¹ : ℝ) : ℂ) • outer2 w
    have hExtra_psd : Extra.PosSemidef :=
      psd_add (psd_smul_real (outer2_posSemidef u) (inv_nonneg.mpr (le_of_lt hb0)))
              (psd_smul_real (outer2_posSemidef w) (inv_nonneg.mpr (le_of_lt ha0)))
    have hdiff_eq : (1 - schur0 B) - (C2 + Extra) = schur0 A := by
      have hA00 : (a0 : ℂ) = A 0 0 := herm_diag_ofReal h.1.isHermitian 0
      have hB00 : (b0 : ℂ) = B 0 0 := herm_diag_ofReal h.2.1.isHermitian 0
      ext i j
      have hs := congrFun (congrFun h.2.2.2 (![1, 2] i)) (![1, 2] j)
      fin_cases i <;> fin_cases j <;>
        (simp [schur0, C2, Extra, sub2, outer2, u, w, hA00, hB00] at hs ⊢; linear_combination -hs)
    have hdet_lb : (det2 (C2 + Extra)).re ≤ (det2 (1 - schur0 B)).re :=
      det2_le_of_sub_posSemidef (psd_add hC2.posSemidef hExtra_psd) (by rw [hdiff_eq]; exact hSA.posSemidef)
    have hdet_exp : (det2 (C2 + Extra)).re ≥ dC + (b0⁻¹) * (star u ⬝ᵥ (adj2 C2).mulVec u).re +
        (a0⁻¹) * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
      rw [det2_add, Complex.add_re, Complex.add_re]
      have hm : (m2 C2 Extra).re =
          b0⁻¹ * (star u ⬝ᵥ (adj2 C2).mulVec u).re + a0⁻¹ * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
        have hC : ((m2 C2 Extra).re : ℂ) =
            ((b0⁻¹ : ℝ) : ℂ) * ((star u ⬝ᵥ (adj2 C2).mulVec u).re : ℂ) +
            ((a0⁻¹ : ℝ) : ℂ) * ((star w ⬝ᵥ (adj2 C2).mulVec w).re : ℂ) := by
          rw [herm2_m2_ofReal hC2.isHermitian hExtra_psd.isHermitian,
              herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
              herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w]
          simp only [Extra, m2, adj2, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
            Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_add, Complex.ofReal_mul] using hC)
      linarith [posSemidef2_det2_nonneg hExtra_psd]
    have hPsi_eq : (Psi0 B).re = b0 * (det2 (1 - schur0 B)).re := by
      have h1SB_h : (1 - schur0 B).IsHermitian :=
        Matrix.isHermitian_one.sub (schur0_isHermitian h.2.1.isHermitian)
      have hPsi_im : (Psi0 B).im = 0 := by
        simp only [Psi0, Complex.add_im, Complex.sub_im, herm_diag_im_zero h.2.1.isHermitian 0,
          herm2_det2_im_zero (sub2_posSemidef h.2.1.posSemidef 0 1).isHermitian,
          herm2_det2_im_zero (sub2_posSemidef h.2.1.posSemidef 0 2).isHermitian,
          herm3_det_im_zero h.2.1.isHermitian]
        ring
      have hC : ((Psi0 B).re : ℂ) = (b0 : ℂ) * ((det2 (1 - schur0 B)).re : ℂ) := by
        have hpr : ((Psi0 B).re : ℂ) = Psi0 B := Complex.ext (by simp) (by simp [hPsi_im])
        rw [hpr, herm_diag_ofReal h.2.1.isHermitian 0, herm2_det2_ofReal h1SB_h]
        exact Psi0_eq_schur0 h.2.1.isHermitian hb0_ne
      exact Complex.ofReal_injective (by push_cast; exact hC)
    rw [hPsi_eq]
    have hmul := mul_le_mul_of_nonneg_left (le_trans hdet_exp hdet_lb) (le_of_lt hb0)
    have hsimp : b0 * (dC + b0⁻¹ * (star u ⬝ᵥ (adj2 C2).mulVec u).re +
        a0⁻¹ * (star w ⬝ᵥ (adj2 C2).mulVec w).re) =
        b0 * dC + (star u ⬝ᵥ (adj2 C2).mulVec u).re +
        (b0 / a0) * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
      field_simp [ne_of_gt hb0, ne_of_gt ha0]
    linarith
  -- Step 2: Apply standalone orbit9_step2_complex
  have hre_cross_uv : (2 : ℂ) * ((star u ⬝ᵥ (adj2 C2).mulVec v).re : ℂ) =
      star u ⬝ᵥ (adj2 C2).mulVec v + star v ⬝ᵥ (adj2 C2).mulVec u := by
    have hsym : star v ⬝ᵥ (adj2 C2).mulVec u = star (star u ⬝ᵥ (adj2 C2).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
        star_star, herm_off_conj (adj2_isHermitian hC2.isHermitian)]
      ring
    rw [hsym, Complex.star_def, Complex.add_conj]; push_cast; ring
  have hStep2 : dC * (m2 B2 C2 - m21 C B).re =
      dC * t * (a0 + b0) - b0 * dC ^ 2 +
      dC * (2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re) +
      dC * (star v ⬝ᵥ (adj2 B2).mulVec v).re := by
    have hsumC : A 0 0 + B 0 0 = 1 - C 0 0 := by
      have hs := congrFun (congrFun h.2.2.2 0) 0
      simp only [Matrix.add_apply, Matrix.one_apply_eq] at hs
      linear_combination hs
    have hC : ((dC * (m2 B2 C2 - m21 C B).re : ℝ) : ℂ) =
        ((dC * t * (a0 + b0) - b0 * dC ^ 2 + dC * (2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re) +
          dC * (star v ⬝ᵥ (adj2 B2).mulVec v).re : ℝ) : ℂ) := by
      push_cast
      have hre_l : ((m2 B2 C2 - m21 C B).re : ℂ) = m2 B2 C2 - m21 C B := by
        apply Complex.ext <;> simp [herm2_m2_im_zero hB2.isHermitian hC2.isHermitian,
          herm3_m21_im_zero h.2.2.1.isHermitian h.2.1.isHermitian]
      rw [hre_l, herm2_det2_ofReal hC2.isHermitian, herm2_m2_ofReal hC2.isHermitian hB2.isHermitian,
          herm_diag_ofReal h.1.isHermitian 0, herm_diag_ofReal h.2.1.isHermitian 0,
          herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) v, hsumC, hre_cross_uv]
      exact orbit9_step2_complex h.2.1.isHermitian h.2.2.1.isHermitian
    exact Complex.ofReal_injective hC
  -- Step 3: Bound b0 * t ≥ Y via Critic Identity #1b
  set X : ℝ := (star w ⬝ᵥ (adj2 C2).mulVec w).re
  set Y : ℝ := (star u ⬝ᵥ (adj2 C2).mulVec u).re
  set Z : ℝ := (star v ⬝ᵥ (adj2 C2).mulVec v).re
  have hX_nn : 0 ≤ X := posSemidef_quad_re_nonneg (adj2_posDef hC2).posSemidef w
  have hY_nn : 0 ≤ Y := posSemidef_quad_re_nonneg (adj2_posDef hC2).posSemidef u
  have hbt_ge_Y : Y ≤ b0 * t := by
    have hB_schur : (star u ⬝ᵥ (adj2 B2).mulVec u).re ≤ b0 * dB := by
      have hdetB_pos : 0 < B.det.re := by
        have heq : B.det.re = b0 * (det2 (schur0 B)).re := by
          have hC : (B.det.re : ℂ) = (b0 : ℂ) * ((det2 (schur0 B)).re : ℂ) := by
            rw [herm3_det_ofReal h.2.1.isHermitian, herm_diag_ofReal h.2.1.isHermitian 0,
                herm2_det2_ofReal (schur0_isHermitian h.2.1.isHermitian)]
            exact det3_eq_schur0 h.2.1.isHermitian hb0_ne
          exact Complex.ofReal_injective (by push_cast; exact hC)
        rw [heq]; exact mul_pos hb0 (posDef2_det2_pos (schur0_posDef h.2.1))
      have hdetB_exp : B.det.re = b0 * dB - (star u ⬝ᵥ (adj2 B2).mulVec u).re := by
        have hC : (B.det.re : ℂ) = (b0 : ℂ) * (dB : ℂ) - ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) := by
          rw [herm3_det_ofReal h.2.1.isHermitian, herm_diag_ofReal h.2.1.isHermitian 0,
              herm2_det2_ofReal hB2.isHermitian, herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u]
          have h10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
          have h20 : star (B 2 0) = B 0 2 := herm_off_conj h.2.1.isHermitian 2 0
          simp only [Matrix.det_fin_three, B2, sub2, det2, adj2, u, dotProduct, Matrix.mulVec,
            Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h20]
          ring
        exact Complex.ofReal_injective (by push_cast; exact hC)
      linarith
    have hcrit_gap : t * (star u ⬝ᵥ (adj2 B2).mulVec u).re - dB * Y =
        (star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u)).re := by
      have hC : (t : ℂ) * ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) - (dB : ℂ) * (Y : ℂ) =
          ((star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u)).re : ℂ) := by
        rw [herm2_m2_ofReal hC2.isHermitian hB2.isHermitian, herm2_det2_ofReal hB2.isHermitian,
            herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
            herm_quad_ofReal hC2.isHermitian ((adj2 B2).mulVec u)]
        have h1 := critic_id1_adj C2 B2
        have hm_sym : m2 C2 B2 = m2 B2 C2 := by simp [m2]; ring
        rw [hm_sym]
        have hq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => star u ⬝ᵥ M.mulVec u) h1
        have hqR : star u ⬝ᵥ (adj2 B2 * C2 * adj2 B2).mulVec u =
            star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
            star_mul', herm_off_conj (adj2_isHermitian hB2.isHermitian)]
          ring
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hqR] at hq
        linear_combination hq
      exact Complex.ofReal_injective (by push_cast; exact hC)
    have hnn := posSemidef_quad_re_nonneg hC2.posSemidef ((adj2 B2).mulVec u)
    nlinarith
  -- Step 4: Combine via triangle inequality and AM-GM
  have hXYZ : Y + 2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re = X - Z := by
    have hC : ((Y + 2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re : ℝ) : ℂ) = ((X - Z : ℝ) : ℂ) := by
      push_cast
      rw [hre_cross_uv, herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
          herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w,
          herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) v, hw_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.neg_apply, Pi.add_apply,
        Pi.star_apply, star_neg, star_add]
      ring
    exact Complex.ofReal_injective hC
  have htri : Z ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
    have hcs := cauchy_schwarz_herm2 (adj2_posDef hC2).posSemidef w u
    have hre_le : (star w ⬝ᵥ (adj2 C2).mulVec u).re ≤ Real.sqrt (X * Y) := by
      have hsq : Real.sqrt (((star w ⬝ᵥ (adj2 C2).mulVec u).re) ^ 2) ≤ Real.sqrt (X * Y) :=
        Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs] at hsq
      exact le_trans (le_abs_self _) hsq
    have hZ_exp : Z = X + Y + 2 * (star w ⬝ᵥ (adj2 C2).mulVec u).re := by
      have hv_eq : v = -(w + u) := by
        rw [hw_eq]; funext i; simp only [Pi.neg_apply, Pi.add_apply]; ring
      have hsym : star u ⬝ᵥ (adj2 C2).mulVec w = star (star w ⬝ᵥ (adj2 C2).mulVec u) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
          star_star, herm_off_conj (adj2_isHermitian hC2.isHermitian)]
        ring
      have hC : (Z : ℂ) = ((X + Y + 2 * (star w ⬝ᵥ (adj2 C2).mulVec u).re : ℝ) : ℂ) := by
        push_cast
        have hcross : (2 : ℂ) * ((star w ⬝ᵥ (adj2 C2).mulVec u).re : ℂ) =
            star w ⬝ᵥ (adj2 C2).mulVec u + star u ⬝ᵥ (adj2 C2).mulVec w := by
          rw [hsym, Complex.star_def, Complex.add_conj]; push_cast; ring
        rw [hcross, herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) v,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u, hv_eq]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.neg_apply, Pi.add_apply,
          Pi.star_apply, star_neg, star_add]
        ring
      exact Complex.ofReal_injective hC
    have hsq_exp : (Real.sqrt X + Real.sqrt Y) ^ 2 = X + Y + 2 * Real.sqrt (X * Y) := by
      rw [Real.sqrt_mul hX_nn]
      nlinarith [Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]
    linarith
  have hamgm : 2 * Real.sqrt (X * Y) ≤ (b0 / a0) * X + a0 * t := by
    have h1 : 0 ≤ (Real.sqrt ((b0 / a0) * X) - Real.sqrt (a0 * t)) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt ((b0 / a0) * X) ^ 2 = (b0 / a0) * X :=
      Real.sq_sqrt (mul_nonneg (div_nonneg (le_of_lt hb0) (le_of_lt ha0)) hX_nn)
    have hs2 : Real.sqrt (a0 * t) ^ 2 = a0 * t :=
      Real.sq_sqrt (mul_nonneg (le_of_lt ha0) ht_nn)
    have hprod : Real.sqrt ((b0 / a0) * X) * Real.sqrt (a0 * t) = Real.sqrt (b0 * t * X) := by
      rw [← Real.sqrt_mul (mul_nonneg (div_nonneg (le_of_lt hb0) (le_of_lt ha0)) hX_nn)]
      congr 1; field_simp [ne_of_gt ha0]
    have hle : Real.sqrt (X * Y) ≤ Real.sqrt (b0 * t * X) :=
      Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hvb_nn : 0 ≤ (star v ⬝ᵥ (adj2 B2).mulVec v).re :=
    posSemidef_quad_re_nonneg (adj2_posDef hB2).posSemidef v
  have hsq_xy : (Real.sqrt X + Real.sqrt Y) ^ 2 = X + Y + 2 * Real.sqrt (X * Y) := by
    rw [Real.sqrt_mul hX_nn]
    nlinarith [Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]
  have hF9_re : dC * (Psi0 B + m2 B2 C2 - m21 C B).re =
      dC * (Psi0 B).re + dC * (m2 B2 C2 - m21 C B).re := by
    rw [show Psi0 B + m2 B2 C2 - m21 C B = Psi0 B + (m2 B2 C2 - m21 C B) by ring, Complex.add_re]
    ring
  rw [show (Psi0 B + m2 B2 C2 - m21 C B).re =
      (dC * (Psi0 B + m2 B2 C2 - m21 C B).re) / dC by field_simp [ne_of_gt hdC]]
  apply div_nonneg _ (le_of_lt hdC)
  rw [hF9_re, hStep2]
  have h1 := mul_le_mul_of_nonneg_left hPsi0_lb (le_of_lt hdC)
  nlinarith

end Orbits1to9

/-! ### Section 4: Complete Analytic Proof of Crown-Jewel Orbit #10 (Zero `sqrt`, Zero `inv_le_inv`!) -/

section Orbit10

/-- Block-Schur expansion of `det(B + t C)` at index `0`. -/
lemma det3_add_smul_block0 {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) (t : ℂ) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    (B + t • C).det = (B 0 0 + t * C 0 0) * det2 (schur0 B + t • schur0 C) +
      t * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + t • schur0 C)).mulVec d) := by
  intro u v d
  have hB00s : star (B 0 0) = B 0 0 := herm_off_conj hB 0 0
  have hC00s : star (C 0 0) = C 0 0 := herm_off_conj hC 0 0
  have hB10s : star (B 1 0) = B 0 1 := herm_off_conj hB 1 0
  have hB20s : star (B 2 0) = B 0 2 := herm_off_conj hB 2 0
  have hC10s : star (C 1 0) = C 0 1 := herm_off_conj hC 1 0
  have hC20s : star (C 2 0) = C 0 2 := herm_off_conj hC 2 0
  simp only [Matrix.det_fin_three, det2, adj2, schur0, sub2, outer2, d, u, v,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Pi.sub_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_sub, star_mul', hB00s, hC00s, hB10s, hB20s, hC10s, hC20s]
  field_simp [hb, hc]
  ring

lemma m21_block0_schur {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    m21 B C = C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d) := by
  intro u v d
  have h1 := det3_add_smul_block0 hB hC hb hc 1
  have hm1 := det3_add_smul_block0 hB hC hb hc (-1)
  have hdetC := det3_eq_schur0 hC hc
  have hpoly : (B + (1 : ℂ) • C).det - (B + (-1 : ℂ) • C).det - 2 * C.det = 2 * m21 B C := by
    simp only [m21, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2rhs :
      ((B 0 0 + 1 * C 0 0) * det2 (schur0 B + (1 : ℂ) • schur0 C) +
        1 * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + (1 : ℂ) • schur0 C)).mulVec d)) -
      ((B 0 0 + -1 * C 0 0) * det2 (schur0 B + (-1 : ℂ) • schur0 C) +
        -1 * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + (-1 : ℂ) • schur0 C)).mulVec d)) -
      2 * (C 0 0 * det2 (schur0 C)) =
      2 * (C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
        (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d)) := by
    simp only [det2, m2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2eq : 2 * m21 B C = 2 * (C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d)) := by
    rw [← hpoly, h1, hm1, hdetC, h2rhs]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq

lemma m21_block0_schur_swap {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    m21 C B = B 0 0 * det2 (schur0 C) + C 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 C)).mulVec d) := by
  intro u v d
  have h := m21_block0_schur hC hB hc hb
  have hd_neg : (B 0 0) • v - (C 0 0) • u = -d := by
    funext i; simp only [d, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm_sym : m2 (schur0 C) (schur0 B) = m2 (schur0 B) (schur0 C) := by simp [m2]; ring
  have hquad_neg : star (-d) ⬝ᵥ (adj2 (schur0 C)).mulVec (-d) =
      star d ⬝ᵥ (adj2 (schur0 C)).mulVec d := by
    simp [Matrix.mulVec_neg, dotProduct_neg]
  dsimp only at h
  rw [hd_neg, hm_sym, hquad_neg, mul_comm (C 0 0) (B 0 0)] at h
  exact h

/-- Standalone exact `2 × 2` matrix identity for Orbit #10 Step 5 (`K_num = Klb_num + gap_num`). -/
lemma orbit10_K_identity {M NB : Matrix (Fin 2) (Fin 2) ℂ}
    (hNB : NB.IsHermitian) (p : Fin 2 → ℂ) :
    let SA := NB - M
    let NA := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SA
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    let denom := star v₁ ⬝ᵥ M.mulVec v₁
    let dM := det2 M
    let pM := star p ⬝ᵥ (adj2 M).mulVec p
    let αp_sq := (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p)
    let βp_sq := denom * pM - dM * αp_sq
    NB 1 1 * denom * ((NA 0 0 - det2 NA) * pM + dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p)) +
      NB 1 1 * dM ^ 2 * αp_sq =
    denom * (NB 1 1 - det2 NB) * (SA 1 1 * pM + dM * (p 1 * star (p 1))) +
      (denom - NB 1 1 * dM) * βp_sq := by
  intro SA NA E00 v₁ denom dM pM αp_sq βp_sq
  have hNB11s : star (NB 1 1) = NB 1 1 := herm_off_conj hNB 1 1
  have hNB10s : star (NB 1 0) = NB 0 1 := herm_off_conj hNB 1 0
  simp only [SA, NA, E00, v₁, denom, dM, pM, αp_sq, βp_sq, adj2, det2, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, star_neg, hNB11s, hNB10s]
  norm_num
  ring

/-- Standalone exact `2 × 2` identity for Orbit #10 Step 4 (`NB₁₁ (X₀₀ - det X)`). -/
lemma orbit10_X_identity {NB : Matrix (Fin 2) (Fin 2) ℂ} (hNB : NB.IsHermitian) (q : Fin 2 → ℂ) :
    let X := (1 : Matrix (Fin 2) (Fin 2) ℂ) - NB + outer2 q
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    NB 1 1 * (X 0 0 - det2 X) =
      (NB 1 1 - det2 NB) * (NB 1 1 - q 1 * star (q 1)) + (star q ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) := by
  intro X v₁
  have hNB11s : star (NB 1 1) = NB 1 1 := herm_off_conj hNB 1 1
  have hNB10s : star (NB 1 0) = NB 0 1 := herm_off_conj hNB 1 0
  simp only [X, v₁, outer2, adj2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
    star_neg, hNB11s, hNB10s]
  norm_num
  ring

/-- Standalone core `Rem_core ≥ 0` lemma for Orbit #10 (Steps 3–5 with opaque free matrices!). -/
lemma orbit10_rem_core_nonneg
    {a0 b0 c0 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hsum0 : a0 + b0 + c0 = 1)
    {SA SB SC : Matrix (Fin 2) (Fin 2) ℂ} (hSA : SA.PosDef) (hSB : SB.PosDef) (hSC : SC.PosDef)
    (p q : Fin 2 → ℂ) (h5part : SA + SB + SC + outer2 p + outer2 q = 1) :
    let s := b0 + c0
    let P := SA + outer2 p
    let X := SB + outer2 q
    let M := SC + outer2 p + outer2 q
    0 ≤ b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
        (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
        (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
        (2 * Real.sqrt a0 * Real.sqrt b0 * Real.sqrt c0 / s) * (star p ⬝ᵥ (adj2 M).mulVec q).re := by
  intro s P X M
  have hs : 0 < s := add_pos hb0 hc0
  set ra := Real.sqrt a0
  set rb := Real.sqrt b0
  set rc := Real.sqrt c0
  have hra2 : ra ^ 2 = a0 := Real.sq_sqrt (le_of_lt ha0)
  have hrb2 : rb ^ 2 = b0 := Real.sq_sqrt (le_of_lt hb0)
  have hrc2 : rc ^ 2 = c0 := Real.sq_sqrt (le_of_lt hc0)
  have hW_psd : (outer2 p).PosSemidef := outer2_posSemidef p
  have hD_psd : (outer2 q).PosSemidef := outer2_posSemidef q
  have hM_eq : M = 1 - SA - SB := by
    calc M = SC + outer2 p + outer2 q := rfl
      _ = (SA + SB + SC + outer2 p + outer2 q) - SA - SB := by abel
      _ = 1 - SA - SB := by rw [h5part]
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  set NA := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SA
  set NB := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SB
  have hNA_eq : NA = M + SB := by simp only [NA, hM_eq]; abel
  have hNB_eq : NB = M + SA := by simp only [NB, hM_eq, NA]; abel
  have hNA : NA.PosDef := by rw [hNA_eq]; exact pd_add_psd hM hSB.posSemidef
  have hNB : NB.PosDef := by rw [hNB_eq]; exact pd_add_psd hM hSA.posSemidef
  set dM : ℝ := (det2 M).re
  have hdM : 0 < dM := posDef2_det2_pos hM
  let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    have hNB11_pos : 0 < (NB 1 1).re := posDef_diag_re_pos hNB 1
    simp only [v₁, adj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero] at h1
    rw [h1] at hNB11_pos; simp at hNB11_pos
  set denom : ℝ := (star v₁ ⬝ᵥ M.mulVec v₁).re
  have hdenom : 0 < denom := posDef_quad_re_pos hM hv₁_ne
  set NB11 : ℝ := (NB 1 1).re
  have hNB11 : 0 < NB11 := posDef_diag_re_pos hNB 1
  -- Step 4a: Critic Identity #3 gives denom ≥ dM * NB11!
  have hdenom_ge : dM * NB11 ≤ denom := by
    let vS : Fin 2 → ℂ := (adj2 SA).mulVec ![1, 0]
    have hC3 : denom - dM * NB11 = dM * (SA 1 1).re + (star vS ⬝ᵥ M.mulVec vS).re := by
      have hEq : (denom : ℂ) - (dM : ℂ) * (NB11 : ℂ) =
          (dM : ℂ) * ((SA 1 1).re : ℂ) + ((star vS ⬝ᵥ M.mulVec vS).re : ℂ) := by
        rw [herm_quad_ofReal hM.isHermitian v₁, herm2_det2_ofReal hM.isHermitian,
            herm_diag_ofReal hNB.isHermitian 1, herm_diag_ofReal hSA.isHermitian 1,
            herm_quad_ofReal hM.isHermitian vS]
        simpa only [← hNB_eq] using critic_id3 hM.isHermitian hSA.isHermitian
      exact Complex.ofReal_injective (by push_cast; exact hEq)
    have hSA11 : 0 < (SA 1 1).re := posDef_diag_re_pos hSA 1
    have hvS_nn : 0 ≤ (star vS ⬝ᵥ M.mulVec vS).re := posSemidef_quad_re_nonneg hM.posSemidef vS
    nlinarith
  have hNB_sub : 0 ≤ NB11 - (det2 NB).re := by
    have hdet_le : (det2 NB).re ≤ (NB 1 1).re * (NB 0 0).re := by
      have hC : ((det2 NB).re : ℂ) = ((NB 0 0).re : ℂ) * ((NB 1 1).re : ℂ) -
          (Complex.normSq (NB 0 1) : ℂ) := by
        rw [herm2_det2_ofReal hNB.isHermitian, herm_diag_ofReal hNB.isHermitian 0,
            herm_diag_ofReal hNB.isHermitian 1, ← Complex.mul_conj]
        simp only [det2, ← herm_off_conj hNB.isHermitian 0 1, Complex.star_def]
      have hr : (det2 NB).re = (NB 0 0).re * (NB 1 1).re - Complex.normSq (NB 0 1) :=
        Complex.ofReal_injective (by push_cast; exact hC)
      linarith [Complex.normSq_nonneg (NB 0 1)]
    have hNB00_le : (NB 0 0).re ≤ 1 := by
      have hSB00 : 0 < (SB 0 0).re := posDef_diag_re_pos hSB 0
      simp only [NB, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      linarith
    nlinarith
  set αp : ℂ := star v₁ ⬝ᵥ p
  set αq : ℂ := star v₁ ⬝ᵥ q
  set βp : ℂ := det2vec (M.mulVec v₁) p
  set βq : ℂ := det2vec (M.mulVec v₁) q
  -- Inequality (II)
  have hIneqII : dM * Complex.normSq αq ≤ denom * (X 0 0 - det2 X).re := by
    have hX_id : NB11 * (X 0 0 - det2 X).re =
        (NB11 - (det2 NB).re) * (NB11 - Complex.normSq (q 1)) + Complex.normSq αq := by
      have hX_nb : X = 1 - NB + outer2 q := by simp only [X, NB]; abel
      have hX_im : (X 0 0 - det2 X).im = 0 := by
        have hXh : X.IsHermitian := hSB.isHermitian.add hD_psd.isHermitian
        simp [herm_diag_im_zero hXh 0, herm2_det2_im_zero hXh]
      have hXr : ((X 0 0 - det2 X).re : ℂ) = X 0 0 - det2 X :=
        Complex.ext (by simp) (by simp [hX_im])
      have hαq_ns : (Complex.normSq αq : ℂ) = (star q ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) := by
        rw [← Complex.mul_conj, ← Complex.star_def]
        have hαs : star αq = star q ⬝ᵥ v₁ := by
          simp only [αq, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
          ring
        rw [hαs, mul_comm]
      have hq1_ns : (Complex.normSq (q 1) : ℂ) = q 1 * star (q 1) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hC : ((NB11 * (X 0 0 - det2 X).re : ℝ) : ℂ) =
          (((NB11 - (det2 NB).re) * (NB11 - Complex.normSq (q 1)) + Complex.normSq αq : ℝ) : ℂ) := by
        push_cast
        rw [hXr, hX_nb, herm_diag_ofReal hNB.isHermitian 1, herm2_det2_ofReal hNB.isHermitian,
            hq1_ns, hαq_ns]
        exact orbit10_X_identity hNB.isHermitian q
      exact Complex.ofReal_injective hC
    have hq1_le : Complex.normSq (q 1) ≤ NB11 := by
      have hdiff : (NB - outer2 q).PosSemidef := by
        have heq : NB - outer2 q = SA + SC + outer2 p := by rw [hNB_eq]; simp only [M]; abel
        rw [heq]; exact psd_add (psd_add hSA.posSemidef hSC.posSemidef) hW_psd
      have h11 := posSemidef_diag_re_nonneg hdiff 1
      have hD11 : (outer2 q 1 1).re = Complex.normSq (q 1) := by
        simp [outer2, Complex.mul_conj]
      rw [Matrix.sub_apply, Complex.sub_re, hD11] at h11
      linarith
    have hX_lb : Complex.normSq αq ≤ NB11 * (X 0 0 - det2 X).re := by nlinarith
    have hX_nn : 0 ≤ (X 0 0 - det2 X).re := by nlinarith [Complex.normSq_nonneg αq]
    nlinarith
  -- Critic Identity #2 scalar consequences
  have hpp_id : denom * (star p ⬝ᵥ (adj2 M).mulVec p).re =
      dM * Complex.normSq αp + Complex.normSq βp := by
    have h2 := critic_id2 hM.isHermitian v₁ p p
    have hC : (denom : ℂ) * ((star p ⬝ᵥ (adj2 M).mulVec p).re : ℂ) =
        (dM : ℂ) * (Complex.normSq αp : ℂ) + (Complex.normSq βp : ℂ) := by
      rw [herm_quad_ofReal hM.isHermitian v₁, herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p,
          herm2_det2_ofReal hM.isHermitian, ← Complex.mul_conj, ← Complex.mul_conj]
      have hαs : (starRingEnd ℂ) αp = star p ⬝ᵥ v₁ := by
        simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← Complex.star_def,
          star_add, star_mul', star_star]; ring
      rw [hαs]
      simp only [← Complex.star_def]
      linear_combination h2
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hqq_id : denom * (star q ⬝ᵥ (adj2 M).mulVec q).re =
      dM * Complex.normSq αq + Complex.normSq βq := by
    have h2 := critic_id2 hM.isHermitian v₁ q q
    have hC : (denom : ℂ) * ((star q ⬝ᵥ (adj2 M).mulVec q).re : ℂ) =
        (dM : ℂ) * (Complex.normSq αq : ℂ) + (Complex.normSq βq : ℂ) := by
      rw [herm_quad_ofReal hM.isHermitian v₁, herm_quad_ofReal (adj2_isHermitian hM.isHermitian) q,
          herm2_det2_ofReal hM.isHermitian, ← Complex.mul_conj, ← Complex.mul_conj]
      have hαs : (starRingEnd ℂ) αq = star q ⬝ᵥ v₁ := by
        simp only [αq, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← Complex.star_def,
          star_add, star_mul', star_star]; ring
      rw [hαs]
      simp only [← Complex.star_def]
      linear_combination h2
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hpq_id : denom * (star p ⬝ᵥ (adj2 M).mulVec q).re =
      dM * (star αp * αq).re + (star βp * βq).re := by
    have h2 := critic_id2 hM.isHermitian v₁ p q
    have hαs : star αp = star p ⬝ᵥ v₁ := by
      simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
      ring
    have hre := congrArg Complex.re h2
    rw [← herm_quad_ofReal hM.isHermitian v₁, ← herm2_det2_ofReal hM.isHermitian, ← hαs,
        mul_assoc (dM : ℂ)] at hre
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hre
  -- Inequality (I): |βp|² ≤ denom * (P 1 1 - det2 P).re!
  have hIneqI : Complex.normSq βp ≤ denom * (P 1 1 - det2 P).re := by
    have hpM_le : (star p ⬝ᵥ (adj2 M).mulVec p).re ≤ dM := by
      have hMW : (M - outer2 p).PosSemidef := by
        have heq : M - outer2 p = SC + outer2 q := by simp only [M]; abel
        rw [heq]; exact psd_add hSC.posSemidef hD_psd
      have hd_nn := posSemidef2_det2_nonneg hMW
      rw [det2_sub_outer2, Complex.sub_re] at hd_nn
      linarith
    have hNA_sub : 0 ≤ (NA 0 0 - det2 NA).re := by
      have hdet_le : (det2 NA).re ≤ (NA 0 0).re * (NA 1 1).re := by
        have hC : ((det2 NA).re : ℂ) = ((NA 0 0).re : ℂ) * ((NA 1 1).re : ℂ) -
            (Complex.normSq (NA 0 1) : ℂ) := by
          rw [herm2_det2_ofReal hNA.isHermitian, herm_diag_ofReal hNA.isHermitian 0,
              herm_diag_ofReal hNA.isHermitian 1, ← Complex.mul_conj]
          simp only [det2, ← herm_off_conj hNA.isHermitian 0 1, Complex.star_def]
        have hr : (det2 NA).re = (NA 0 0).re * (NA 1 1).re - Complex.normSq (NA 0 1) :=
          Complex.ofReal_injective (by push_cast; exact hC)
        linarith [Complex.normSq_nonneg (NA 0 1)]
      have hNA11_le : (NA 1 1).re ≤ 1 := by
        have hSA11 : 0 < (SA 1 1).re := posDef_diag_re_pos hSA 1
        simp only [NA, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
        linarith
      have hNA00 : 0 < (NA 0 0).re := posDef_diag_re_pos hNA 0
      rw [Complex.sub_re]; nlinarith
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    have hP_exp : (P 1 1 - det2 P).re =
        (NA 0 0 - det2 NA).re + (star p ⬝ᵥ (adj2 NA - E00).mulVec p).re := by
      have h1P : 1 - P = NA - outer2 p := by simp only [P, NA]; abel
      have hC : P 1 1 - det2 P = (NA 0 0 - det2 NA) + star p ⬝ᵥ (adj2 NA - E00).mulVec p := by
        have h1 : P 1 1 - det2 P = (1 - P) 0 0 - det2 (1 - P) := by
          simp only [det2, Matrix.sub_apply, Matrix.one_apply]; norm_num; ring
        rw [h1, h1P, det2_sub_outer2]
        simp only [outer2, E00, Matrix.sub_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hC, Complex.add_re]
    have hβp_eq : Complex.normSq βp =
        denom * (star p ⬝ᵥ (adj2 M).mulVec p).re - dM * Complex.normSq αp := by linarith
    have hK_id :
        NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
          dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
          NB11 * dM ^ 2 * Complex.normSq αp =
        denom * (NB11 - (det2 NB).re) *
          ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
        (denom - NB11 * dM) * Complex.normSq βp := by
      have hNA_sub_r : ((NA 0 0 - det2 NA).re : ℂ) = NA 0 0 - det2 NA := by
        apply Complex.ext <;> simp [herm_diag_im_zero hNA.isHermitian 0, herm2_det2_im_zero hNA.isHermitian]
      have hE00_h : (adj2 NA - E00 - adj2 M).IsHermitian := by
        have hE : E00.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
        exact ((adj2_isHermitian hNA.isHermitian).sub hE).sub (adj2_isHermitian hM.isHermitian)
      have hα_eq : (Complex.normSq αp : ℂ) = (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p) := by
        rw [← Complex.mul_conj, ← Complex.star_def]
        have hαs : star αp = star p ⬝ᵥ v₁ := by
          simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
          ring
        rw [hαs, mul_comm]
      have hβC : (Complex.normSq βp : ℂ) =
          (star v₁ ⬝ᵥ M.mulVec v₁) * (star p ⬝ᵥ (adj2 M).mulVec p) -
            det2 M * ((star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p)) := by
        have := congrArg ((↑) : ℝ → ℂ) hβp_eq
        push_cast at this
        rwa [herm_quad_ofReal hM.isHermitian v₁,
             herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p,
             herm2_det2_ofReal hM.isHermitian, hα_eq] at this
      have hp1_ns : (Complex.normSq (p 1) : ℂ) = p 1 * star (p 1) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hSA_sub : SA = NB - M := by rw [hNB_eq]; abel
      have hNA_sub2 : NA = 1 - (NB - M) := by rw [← hSA_sub]
      have hC :
          ((NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
            dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
            NB11 * dM ^ 2 * Complex.normSq αp : ℝ) : ℂ) =
          ((denom * (NB11 - (det2 NB).re) *
            ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
            (denom - NB11 * dM) * Complex.normSq βp : ℝ) : ℂ) := by
        push_cast
        rw [hNA_sub_r, herm_diag_ofReal hNB.isHermitian 1, herm_quad_ofReal hM.isHermitian v₁,
            herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p, herm2_det2_ofReal hM.isHermitian,
            herm_quad_ofReal hE00_h p, herm2_det2_ofReal hNB.isHermitian,
            herm_diag_ofReal hSA.isHermitian 1, hα_eq, hβC, hp1_ns, hNA_sub2, hSA_sub]
        exact orbit10_K_identity hNB.isHermitian p
      exact Complex.ofReal_injective hC
    have hsplit : (star p ⬝ᵥ (adj2 NA - E00).mulVec p).re =
        (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re + (star p ⬝ᵥ (adj2 M).mulVec p).re := by
      have h : adj2 NA - E00 = (adj2 NA - E00 - adj2 M) + adj2 M := by abel
      conv_lhs => rw [h]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hK_nn : 0 ≤ denom * (NB11 - (det2 NB).re) *
          ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
        (denom - NB11 * dM) * Complex.normSq βp := by
      have h1 : 0 ≤ (SA 1 1).re := le_of_lt (posDef_diag_re_pos hSA 1)
      have h2 : 0 ≤ (star p ⬝ᵥ (adj2 M).mulVec p).re :=
        posSemidef_quad_re_nonneg (adj2_posDef hM).posSemidef p
      have h3 : 0 ≤ Complex.normSq (p 1) := Complex.normSq_nonneg _
      have h4 : 0 ≤ Complex.normSq βp := Complex.normSq_nonneg _
      exact add_nonneg
        (mul_nonneg (mul_nonneg (le_of_lt hdenom) hNB_sub)
          (add_nonneg (mul_nonneg h1 h2) (mul_nonneg (le_of_lt hdM) h3)))
        (mul_nonneg (by linarith [hdenom_ge]) h4)
    have h_lhs_le :
        NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
          dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
          NB11 * dM ^ 2 * Complex.normSq αp ≤
        NB11 * dM * (denom * (P 1 1 - det2 P).re - Complex.normSq βp) := by
      have hgap_nn : 0 ≤ NB11 * denom * (NA 0 0 - det2 NA).re *
          (dM - (star p ⬝ᵥ (adj2 M).mulVec p).re) :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hNB11) (le_of_lt hdenom)) hNA_sub)
          (by linarith [hpM_le])
      rw [hP_exp, hsplit, hβp_eq]
      linarith
    have hNB11_dM : 0 < NB11 * dM := mul_pos hNB11 hdM
    have hprod_nn : 0 ≤ NB11 * dM * (denom * (P 1 1 - det2 P).re - Complex.normSq βp) := by
      linarith [hK_id, hK_nn, h_lhs_le]
    nlinarith [hNB11_dM, hprod_nn]
  -- Step 3 Final 2-Square Assembly
  set Rem_core : ℝ :=
    b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
    (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
    (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
    (2 * ra * rb * rc / s) * (star p ⬝ᵥ (adj2 M).mulVec q).re
  have hsq1 : 0 ≤ Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) :=
    Complex.normSq_nonneg _
  have hsq2 : 0 ≤ Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) :=
    Complex.normSq_nonneg _
  have hsq1_exp : Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) =
      a0 * b0 * Complex.normSq αp + c0 * Complex.normSq αq -
        2 * ra * rb * rc * (star αp * αq).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← hra2, ← hrb2, ← hrc2]
    ring
  have hsq2_exp : Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) =
      b0 * Complex.normSq βp + a0 * c0 * Complex.normSq βq -
        2 * ra * rb * rc * (star βp * βq).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← hra2, ← hrb2, ← hrc2]
    ring
  have hscaled : s * denom * Rem_core =
      s * b0 * (denom * (P 1 1 - det2 P).re) + s * c0 * (denom * (X 0 0 - det2 X).re) +
      a0 * b0 * (denom * (star p ⬝ᵥ (adj2 M).mulVec p).re) +
      a0 * c0 * (denom * (star q ⬝ᵥ (adj2 M).mulVec q).re) -
      2 * ra * rb * rc * (denom * (star p ⬝ᵥ (adj2 M).mulVec q).re) := by
    dsimp only [Rem_core]; field_simp [ne_of_gt hs]
  have hRem_lb : dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) +
      Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) ≤ s * denom * Rem_core := by
    have hb_step : s * b0 * Complex.normSq βp ≤ s * b0 * (denom * (P 1 1 - det2 P).re) :=
      mul_le_mul_of_nonneg_left hIneqI (mul_nonneg (le_of_lt hs) (le_of_lt hb0))
    have hc_step : s * c0 * (dM * Complex.normSq αq) ≤ s * c0 * (denom * (X 0 0 - det2 X).re) :=
      mul_le_mul_of_nonneg_left hIneqII (mul_nonneg (le_of_lt hs) (le_of_lt hc0))
    have hsb : s * b0 + a0 * b0 = b0 := by
      have : s + a0 = 1 := by linarith [hsum0]
      calc s * b0 + a0 * b0 = (s + a0) * b0 := by ring
        _ = 1 * b0 := by rw [this]
        _ = b0 := one_mul b0
    have hsc : s * c0 + a0 * c0 = c0 := by
      have : s + a0 = 1 := by linarith [hsum0]
      calc s * c0 + a0 * c0 = (s + a0) * c0 := by ring
        _ = 1 * c0 := by rw [this]
        _ = c0 := one_mul c0
    have hdiff : s * denom * Rem_core -
        (dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) +
          Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq)) =
        (s * b0 * (denom * (P 1 1 - det2 P).re) - s * b0 * Complex.normSq βp) +
        (s * c0 * (denom * (X 0 0 - det2 X).re) - s * c0 * (dM * Complex.normSq αq)) := by
      rw [hscaled, hpp_id, hqq_id, hpq_id, hsq1_exp, hsq2_exp]
      linear_combination Complex.normSq βp * hsb + dM * Complex.normSq αq * hsc
    linarith only [hdiff, hb_step, hc_step]
  have hs_denom : 0 < s * denom := mul_pos hs hdenom
  have hprod_nn : 0 ≤ s * denom * Rem_core := by
    have h1 : 0 ≤ dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) :=
      mul_nonneg (le_of_lt hdM) hsq1
    linarith only [hRem_lb, h1, hsq2]
  exact nonneg_of_mul_nonneg_right hprod_nn hs_denom

/-- **Crown-Jewel Orbit #10 (size 12)** — complete elementary proof using Critic Identities #2 & #3
(zero `Matrix.PosDef.sqrt`, zero `ONB`, zero `inv_le_inv`!). -/
lemma orbit10_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
          B.det - 2 * m21 B C - m21 C B).re := by
  set a0 : ℝ := (A 0 0).re
  set b0 : ℝ := (B 0 0).re
  set c0 : ℝ := (C 0 0).re
  have ha0 : 0 < a0 := posDef_diag_re_pos h.1 0
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hc0 : 0 < c0 := posDef_diag_re_pos h.2.2.1 0
  set s : ℝ := b0 + c0
  have hs : 0 < s := add_pos hb0 hc0
  have hsum0 : a0 + b0 + c0 = 1 := by
    have hs0 := congrArg Complex.re (congrFun (congrFun h.2.2.2 0) 0)
    simpa [a0, b0, c0] using hs0
  have ha0_ne : A 0 0 ≠ 0 := fun h0 => by have : a0 = 0 := (by simp [a0, h0]); linarith
  have hb0_ne : B 0 0 ≠ 0 := fun h0 => by have : b0 = 0 := (by simp [b0, h0]); linarith
  have hc0_ne : C 0 0 ≠ 0 := fun h0 => by have : c0 = 0 := (by simp [c0, h0]); linarith
  have hA00 : (a0 : ℂ) = A 0 0 := herm_diag_ofReal h.1.isHermitian 0
  have hB00 : (b0 : ℂ) = B 0 0 := herm_diag_ofReal h.2.1.isHermitian 0
  have hC00 : (c0 : ℂ) = C 0 0 := herm_diag_ofReal h.2.2.1.isHermitian 0
  set ra : ℝ := Real.sqrt a0
  set rb : ℝ := Real.sqrt b0
  set rc : ℝ := Real.sqrt c0
  set rs : ℝ := Real.sqrt s
  have hra : 0 < ra := Real.sqrt_pos.mpr ha0
  have hrb : 0 < rb := Real.sqrt_pos.mpr hb0
  have hrc : 0 < rc := Real.sqrt_pos.mpr hc0
  have hrs : 0 < rs := Real.sqrt_pos.mpr hs
  have ha_c : (ra : ℂ) ^ 2 = (a0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt ha0)
  have hb_c : (rb : ℂ) ^ 2 = (b0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hb0)
  have hc_c : (rc : ℂ) ^ 2 = (c0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hc0)
  have hs_c : (rs : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hs)
  have hsc_c : (s : ℂ) = (b0 : ℂ) + (c0 : ℂ) := by exact_mod_cast (rfl : s = b0 + c0)
  have ha0_sub : (a0 : ℂ) = 1 - (b0 : ℂ) - (c0 : ℂ) := by exact_mod_cast (by linarith : a0 = 1 - b0 - c0)
  have ha_ne : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha0)
  have hb_ne : (b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb0)
  have hc_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  set SA := schur0 A
  set SB := schur0 B
  set SC := schur0 C
  have hSA : SA.PosDef := schur0_posDef h.1
  have hSB : SB.PosDef := schur0_posDef h.2.1
  have hSC : SC.PosDef := schur0_posDef h.2.2.1
  let w : Fin 2 → ℂ := ![A 1 0, A 2 0]
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
  have hw_eq : w + u + v = 0 := by
    funext i
    have h1 := congrFun (congrFun h.2.2.2 1) 0
    have h2 := congrFun (congrFun h.2.2.2 2) 0
    fin_cases i
    · simpa [w, u, v, Matrix.add_apply] using h1
    · simpa [w, u, v, Matrix.add_apply] using h2
  let d : Fin 2 → ℂ := (c0 : ℂ) • u - (b0 : ℂ) • v
  let p : Fin 2 → ℂ := ((ra * rs : ℝ)⁻¹ : ℂ) • w
  let q : Fin 2 → ℂ := ((rb * rc * rs : ℝ)⁻¹ : ℂ) • d
  set W := outer2 p
  set D := outer2 q
  have hW_psd : W.PosSemidef := outer2_posSemidef p
  have hD_psd : D.PosSemidef := outer2_posSemidef q
  have hw_pq : w = ((ra * rs : ℝ) : ℂ) • p := by
    funext i; simp only [p, Pi.smul_apply, smul_eq_mul]
    have hne : ((ra * rs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hra hrs))
    field_simp [hne]
  have hd_pq : d = ((rb * rc * rs : ℝ) : ℂ) • q := by
    funext i; simp only [q, Pi.smul_apply, smul_eq_mul]
    have hne : ((rb * rc * rs : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos (mul_pos hrb hrc) hrs))
    field_simp [hne]
  have hu_pq : u = (((-b0 : ℝ) / s : ℝ) : ℂ) • w + ((s⁻¹ : ℝ) : ℂ) • d := by
    funext i
    have hwi := congrFun hw_eq i
    simp only [Pi.add_apply, Pi.zero_apply] at hwi
    simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hs_ne]
    rw [hsc_c]
    linear_combination (b0 : ℂ) * hwi
  have hv_pq : v = (((-c0 : ℝ) / s : ℝ) : ℂ) • w - ((s⁻¹ : ℝ) : ℂ) • d := by
    funext i
    have hwi := congrFun hw_eq i
    simp only [Pi.add_apply, Pi.zero_apply] at hwi
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hs_ne]
    rw [hsc_c]
    linear_combination (c0 : ℂ) * hwi
  -- 5-part identity: SA + SB + SC + W + D = 1
  have h5part : SA + SB + SC + W + D = 1 := by
    have h12 : sub2 A 1 2 + sub2 B 1 2 + sub2 C 1 2 = 1 := by
      ext i j
      have hs12 := congrFun (congrFun h.2.2.2 (![1, 2] i)) (![1, 2] j)
      fin_cases i <;> fin_cases j <;> simpa [sub2] using hs12
    have hsum_out : ((a0 : ℂ)⁻¹ • outer2 w) + ((b0 : ℂ)⁻¹ • outer2 u) + ((c0 : ℂ)⁻¹ • outer2 v) = W + D := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer2, W, D,
        hu_pq, hv_pq, hw_pq, hd_pq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        star_add, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      field_simp [ha_ne, hb_ne, hc_ne, hs_ne]
      have h1 : (ra : ℂ) * (ra : ℂ) = (a0 : ℂ) := by rw [← sq, ha_c]
      have h2 : (rb : ℂ) * (rb : ℂ) = (b0 : ℂ) := by rw [← sq, hb_c]
      have h3 : (rc : ℂ) * (rc : ℂ) = (c0 : ℂ) := by rw [← sq, hc_c]
      have h4 : (rs : ℂ) * (rs : ℂ) = (s : ℂ) := by rw [← sq, hs_c]
      ring_nf
      simp only [ha_c, hb_c, hc_c, hs_c, hsc_c, ha0_sub]
      ring
    calc SA + SB + SC + W + D
        = (sub2 A 1 2 + sub2 B 1 2 + sub2 C 1 2) -
          (((a0 : ℂ)⁻¹ • outer2 w) + ((b0 : ℂ)⁻¹ • outer2 u) + ((c0 : ℂ)⁻¹ • outer2 v)) + (W + D) := by
            simp only [SA, SB, SC, schur0, hA00, hB00, hC00, w, u, v]; abel
      _ = 1 - (W + D) + (W + D) := by rw [h12, hsum_out]
      _ = 1 := sub_add_cancel _ _
  set P := SA + W
  set X := SB + D
  set M := SC + W + D
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  let zB : Fin 2 → ℂ := (rc : ℂ) • p + ((ra * rb : ℝ) : ℂ) • q
  set sqB : ℝ := s⁻¹ * (star zB ⬝ᵥ (adj2 SB).mulVec zB).re
  set E6 : ℝ :=
    c0 * ((det2 SA).re + (m2 SA (SB + W + D)).re + Complex.normSq (det2vec p q)) +
    a0 * (m2 SB SC).re
  set Rem_core : ℝ :=
    b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
    (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
    (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
    (2 * ra * rb * rc / s) * (star p ⬝ᵥ (adj2 M).mulVec q).re
  have hsqB_nn : 0 ≤ sqB :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hs))
      (posSemidef_quad_re_nonneg (adj2_posDef hSB).posSemidef zB)
  have hE6_nn : 0 ≤ E6 := by
    have h1 : 0 ≤ (det2 SA).re := posSemidef2_det2_nonneg hSA.posSemidef
    have h2 : 0 ≤ (m2 SA (SB + W + D)).re :=
      m2_nonneg hSA.posSemidef (psd_add (psd_add hSB.posSemidef hW_psd) hD_psd)
    have h3 : 0 ≤ Complex.normSq (det2vec p q) := Complex.normSq_nonneg _
    have h4 : 0 ≤ (m2 SB SC).re := m2_nonneg hSB.posSemidef hSC.posSemidef
    nlinarith
  have hRem_nn : 0 ≤ Rem_core :=
    orbit10_rem_core_nonneg ha0 hb0 hc0 hsum0 hSA hSB hSC p q h5part
  -- Step 1 + Step 2 exact decomposition: F10.re = sqB + E6 + Rem_core!
  have hF10_decomp :
      (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
        B.det - 2 * m21 B C - m21 C B).re = sqB + E6 + Rem_core := by
    have hPsiC : Psi0 C = (c0 : ℂ) * det2 (SA + SB + W + D) := by
      rw [Psi0_eq_schur0 h.2.2.1.isHermitian hc0_ne, ← hC00]
      congr 2
      calc 1 - SC = (SA + SB + SC + W + D) - SC := by rw [h5part]
        _ = SA + SB + W + D := by abel
    have hdetB01 : det2 (sub2 B 0 1) = (b0 : ℂ) * SB 0 0 := by
      have hB10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
      simp only [SB, schur0, sub2, det2, outer2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ← hB00, hB10]
      field_simp [hb_ne]
    have hm2_01 : m2 (sub2 B 0 1) (sub2 C 0 1) =
        (b0 : ℂ) * SC 0 0 + (c0 : ℂ) * SB 0 0 + ((b0 * c0 : ℝ)⁻¹ : ℂ) * (d 0 * star (d 0)) := by
      have hB10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
      have hC10 : star (C 1 0) = C 0 1 := herm_off_conj h.2.2.1.isHermitian 1 0
      simp only [SB, SC, schur0, sub2, m2, outer2, d, u, v, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hB00, ← hC00, hB10, hC10, star_sub,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; field_simp [hb_ne, hc_ne]; ring
    have hm2_12 : m2 (sub2 B 1 2) (sub2 C 1 2) =
        m2 SB SC + ((b0 : ℂ)⁻¹) * (star u ⬝ᵥ (adj2 SC).mulVec u) +
        ((c0 : ℂ)⁻¹) * (star v ⬝ᵥ (adj2 SB).mulVec v) +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (det2vec u v * star (det2vec u v)) := by
      have hB12 : sub2 B 1 2 = SB + (b0 : ℂ)⁻¹ • outer2 u := by simp [SB, schur0, hB00, u]
      have hC12 : sub2 C 1 2 = SC + (c0 : ℂ)⁻¹ • outer2 v := by simp [SC, schur0, hC00, v]
      rw [hB12, hC12]
      simp only [m2, adj2, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
      push_cast; ring
    have hdetB : B.det = (b0 : ℂ) * det2 SB := by
      rw [det3_eq_schur0 h.2.1.isHermitian hb0_ne, ← hB00]
    have hm21BC : m21 B C = (c0 : ℂ) * det2 SB + (b0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SB).mulVec d) := by
      have h0 := m21_block0_schur h.2.1.isHermitian h.2.2.1.isHermitian hb0_ne hc0_ne
      simpa [SB, SC, d, u, v, hB00, hC00] using h0
    have hm21CB : m21 C B = (b0 : ℂ) * det2 SC + (c0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SC).mulVec d) := by
      have h0 := m21_block0_schur_swap h.2.1.isHermitian h.2.2.1.isHermitian hb0_ne hc0_ne
      simpa [SB, SC, d, u, v, hB00, hC00] using h0
    have hC_all :
        (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
          B.det - 2 * m21 B C - m21 C B) =
        ((s : ℂ)⁻¹ * (star zB ⬝ᵥ (adj2 SB).mulVec zB)) +
        ((c0 : ℂ) * (det2 SA + m2 SA (SB + W + D) + (det2vec p q * star (det2vec p q))) +
          (a0 : ℂ) * m2 SB SC) +
        ((b0 : ℂ) * (P 1 1 - det2 P) + (c0 : ℂ) * (X 0 0 - det2 X) +
          ((a0 * b0 / s : ℝ) : ℂ) * (star p ⬝ᵥ (adj2 M).mulVec p) +
          ((a0 * c0 / s : ℝ) : ℂ) * (star q ⬝ᵥ (adj2 M).mulVec q) -
          ((ra * rb * rc / s : ℝ) : ℂ) * (star p ⬝ᵥ (adj2 M).mulVec q + star q ⬝ᵥ (adj2 M).mulVec p)) := by
      rw [hPsiC, hdetB01, hm2_01, hm2_12, hdetB, hm21BC, hm21CB]
      have hSC_sub : SC = M - W - D := by simp only [M]; abel
      have hSC_pp : star p ⬝ᵥ (adj2 SC).mulVec p =
          star p ⬝ᵥ (adj2 M).mulVec p - det2vec p q * star (det2vec p q) := by
        rw [hSC_sub]
        simp only [adj2, W, D, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
        ring
      have hSC_qq : star q ⬝ᵥ (adj2 SC).mulVec q =
          star q ⬝ᵥ (adj2 M).mulVec q - det2vec p q * star (det2vec p q) := by
        rw [hSC_sub]
        simp only [adj2, W, D, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
        ring
      have hSC_pq : star p ⬝ᵥ (adj2 SC).mulVec q = star p ⬝ᵥ (adj2 M).mulVec q := by
        rw [hSC_sub]
        simp only [adj2, W, D, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hSC_qp : star q ⬝ᵥ (adj2 SC).mulVec p = star q ⬝ᵥ (adj2 M).mulVec p := by
        rw [hSC_sub]
        simp only [adj2, W, D, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hduv : det2vec u v * star (det2vec u v) =
          (a0 : ℂ) * (b0 : ℂ) * (c0 : ℂ) * (det2vec p q * star (det2vec p q)) := by
        have hduv_lin : det2vec u v = ((ra * rb * rc : ℝ) : ℂ) * det2vec p q := by
          simp only [det2vec, hu_pq, hv_pq, hw_pq, hd_pq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          push_cast; field_simp [hs_ne]
          ring_nf
          simp only [hs_c, hsc_c]
          ring
        rw [hduv_lin, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast; ring_nf
        simp only [ha_c, hb_c, hc_c]
        ring
      have hd0 : d 0 * star (d 0) = (b0 : ℂ) * (c0 : ℂ) * (s : ℂ) * (q 0 * star (q 0)) := by
        simp only [hd_pq, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast; ring_nf; simp only [hb_c, hc_c, hs_c]; ring
      have hd_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
          star d ⬝ᵥ K.mulVec d = (b0 : ℂ) * (c0 : ℂ) * (s : ℂ) * (star q ⬝ᵥ K.mulVec q) := by
        intro K
        simp only [hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply, Pi.star_apply,
          smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast; ring_nf; simp only [hb_c, hc_c, hs_c]; ring
      have hu_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
          (b0 : ℂ)⁻¹ * (star u ⬝ᵥ K.mulVec u) =
            (s : ℂ)⁻¹ * ((a0 : ℂ) * (b0 : ℂ) * (star p ⬝ᵥ K.mulVec p) +
              (c0 : ℂ) * (star q ⬝ᵥ K.mulVec q) -
              ((ra * rb * rc : ℝ) : ℂ) * (star p ⬝ᵥ K.mulVec q + star q ⬝ᵥ K.mulVec p)) := by
        intro K
        simp only [hu_pq, hw_pq, hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hb_ne, hs_ne]
        ring_nf; simp only [ha_c, hb_c, hc_c, hs_c]; ring
      have hv_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
          (c0 : ℂ)⁻¹ * (star v ⬝ᵥ K.mulVec v) =
            (s : ℂ)⁻¹ * ((a0 : ℂ) * (c0 : ℂ) * (star p ⬝ᵥ K.mulVec p) +
              (b0 : ℂ) * (star q ⬝ᵥ K.mulVec q) +
              ((ra * rb * rc : ℝ) : ℂ) * (star p ⬝ᵥ K.mulVec q + star q ⬝ᵥ K.mulVec p)) := by
        intro K
        simp only [hv_pq, hw_pq, hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        push_cast; field_simp [hc_ne, hs_ne]
        ring_nf; simp only [ha_c, hb_c, hc_c, hs_c]; ring
      have hzB_quad : star zB ⬝ᵥ (adj2 SB).mulVec zB =
          (c0 : ℂ) * (star p ⬝ᵥ (adj2 SB).mulVec p) +
          (a0 : ℂ) * (b0 : ℂ) * (star q ⬝ᵥ (adj2 SB).mulVec q) +
          ((ra * rb * rc : ℝ) : ℂ) * (star p ⬝ᵥ (adj2 SB).mulVec q + star q ⬝ᵥ (adj2 SB).mulVec p) := by
        simp only [zB, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast; ring_nf; simp only [ha_c, hb_c, hc_c]; ring
      have hdet_4 : det2 (SA + SB + W + D) =
          det2 SA + m2 SA (SB + W + D) + det2 (SB + D) + m2 SB W + det2vec p q * star (det2vec p q) := by
        have hdetW : det2 W = 0 := by simp [W, outer2, det2]; ring
        have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
        have hmWD : m2 W D = det2vec p q * star (det2vec p q) := by
          simp only [m2, W, D, outer2, det2vec, star_sub, star_mul']; ring
        have hlin : det2 (SA + (SB + W + D)) = det2 SA + m2 SA (SB + W + D) + det2 (SB + W + D) :=
          det2_add SA (SB + W + D)
        have h3 : det2 (SB + W + D) = det2 (SB + D) + m2 SB W + m2 W D := by
          have : SB + W + D = (SB + D) + W := by abel
          rw [this, det2_add, hdetW, add_zero]
          have hm : m2 (SB + D) W = m2 SB W + m2 W D := by simp [m2]; ring
          rw [hm]; ring
        rw [show SA + SB + W + D = SA + (SB + W + D) by abel, hlin, h3, hmWD]
        ring
      have hP_id : P 1 1 - det2 P = SC 0 0 + SB 0 0 + q 0 * star (q 0) - det2 SC - det2 SB - m2 SB SC -
          star q ⬝ᵥ (adj2 SC).mulVec q - star q ⬝ᵥ (adj2 SB).mulVec q := by
        have h1P : 1 - P = SB + SC + D := by
          calc 1 - P = (SA + SB + SC + W + D) - (SA + W) := by rw [h5part]
            _ = SB + SC + D := by abel
        have hP_comp : P 1 1 - det2 P = (1 - P) 0 0 - det2 (1 - P) := by
          simp only [det2, Matrix.sub_apply, Matrix.one_apply]; norm_num; ring
        rw [hP_comp, h1P]
        have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
        have h1 : det2 (SB + SC + D) = det2 (SB + SC) + m2 (SB + SC) D + det2 D := det2_add (SB + SC) D
        rw [h1, hdetD, add_zero, det2_add]
        have hmD : m2 (SB + SC) D = star q ⬝ᵥ (adj2 SB).mulVec q + star q ⬝ᵥ (adj2 SC).mulVec q := by
          simp only [m2, D, outer2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
            Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
        rw [hmD]
        simp only [D, outer2, Matrix.add_apply]
        ring
      have hX_id : X 0 0 - det2 X = SB 0 0 + q 0 * star (q 0) - det2 SB - star q ⬝ᵥ (adj2 SB).mulVec q := by
        have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
        rw [show X = SB + D by rfl, det2_add, hdetD, add_zero, m2_outer2]
        simp only [D, outer2, Matrix.add_apply]; ring
      have hdetX : det2 (SB + D) = det2 SB + star q ⬝ᵥ (adj2 SB).mulVec q := by
        have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
        rw [det2_add, hdetD, add_zero, m2_outer2]
      have hmSBW : m2 SB W = star p ⬝ᵥ (adj2 SB).mulVec p := m2_outer2 SB p
      rw [hu_quad (adj2 SC), hv_quad (adj2 SB), hd_quad (adj2 SB), hd_quad (adj2 SC),
          hd0, hduv, hzB_quad, hdet_4, hP_id, hX_id, hdetX, hSC_pp, hSC_qq, hSC_pq, hSC_qp, hmSBW]
      push_cast
      field_simp [hb_ne, hc_ne, hs_ne]
      rw [hsc_c, ha0_sub]
      ring
    have hre := congrArg Complex.re hC_all
    have hsym_pq : (star p ⬝ᵥ (adj2 M).mulVec q + star q ⬝ᵥ (adj2 M).mulVec p).re =
        2 * (star p ⬝ᵥ (adj2 M).mulVec q).re := by
      have hsym : star q ⬝ᵥ (adj2 M).mulVec p = star (star p ⬝ᵥ (adj2 M).mulVec q) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
          star_star, herm_off_conj (adj2_isHermitian hM.isHermitian)]
        ring
      rw [hsym, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hns_pq : (det2vec p q * star (det2vec p q)).re = Complex.normSq (det2vec p q) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hre]
    simp only [sqB, E6, Rem_core, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
      neg_zero, zero_div, zero_mul, sub_zero, hsym_pq, hns_pq]
    have hinv_s : s / (s * s) = s⁻¹ := by field_simp [ne_of_gt hs]
    rw [hinv_s]
    ring
  rw [hF10_decomp]
  linarith

end Orbit10

/-! ### Section 5: 20D Moment Map, `S₃ × S₃` Equivariance, and Theorem 5A (`POVM(3, 3)`) -/

section Theorem5A

/-- The exact 20-dimensional real moment vector of a `3 × 3` POVM `(A, B, I - A - B)`,
matching `FM94Certificate.B2Matrix` row-for-row. -/
def povmMoments (A B : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 20) : ℝ :=
  match i.val with
  | 0  => 1
  | 1  => (B 0 0).re
  | 2  => (A 0 0).re
  | 3  => (B 1 1).re
  | 4  => (A 1 1).re
  | 5  => (B 2 2).re
  | 6  => (A 2 2).re
  | 7  => (det2 (sub2 B 0 1)).re
  | 8  => (m2 (sub2 A 0 1) (sub2 B 0 1)).re
  | 9  => (det2 (sub2 A 0 1)).re
  | 10 => (det2 (sub2 B 0 2)).re
  | 11 => (m2 (sub2 A 0 2) (sub2 B 0 2)).re
  | 12 => (det2 (sub2 A 0 2)).re
  | 13 => (det2 (sub2 B 1 2)).re
  | 14 => (m2 (sub2 A 1 2) (sub2 B 1 2)).re
  | 15 => (det2 (sub2 A 1 2)).re
  | 16 => B.det.re
  | 17 => (m21 B A).re
  | 18 => (m21 A B).re
  | 19 => A.det.re
  | _  => 0

/-- Bundled `3 × 3` complex PSD POVM structure for `S₃ × S₃` group action. -/
structure POVM3Bundle where
  A : Matrix (Fin 3) (Fin 3) ℂ
  B : Matrix (Fin 3) (Fin 3) ℂ
  C : Matrix (Fin 3) (Fin 3) ℂ
  valid : IsPOVM3 A B C

/-- Permutations `swap01` and `swap12` on `Fin 3`. -/
def swap01 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

def swap12 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

lemma submatrix_swap01_sum (A B C : Matrix (Fin 3) (Fin 3) ℂ) (h : A + B + C = 1) :
    A.submatrix swap01 swap01 + B.submatrix swap01 swap01 + C.submatrix swap01 swap01 = 1 := by
  ext i j
  have hs := congrFun (congrFun h (swap01 i)) (swap01 j)
  fin_cases i <;> fin_cases j <;> simpa [swap01] using hs

lemma submatrix_swap12_sum (A B C : Matrix (Fin 3) (Fin 3) ℂ) (h : A + B + C = 1) :
    A.submatrix swap12 swap12 + B.submatrix swap12 swap12 + C.submatrix swap12 swap12 = 1 := by
  ext i j
  have hs := congrFun (congrFun h (swap12 i)) (swap12 j)
  fin_cases i <;> fin_cases j <;> simpa [swap12] using hs

/-- Action of the 4 `S₃ × S₃` generators on `POVM3Bundle`:
`0 = swap_col01`, `1 = swap_col12`, `2 = swap_pos01`, `3 = swap_pos12`. -/
def actPOVM (g : Fin 4) (P : POVM3Bundle) : POVM3Bundle :=
  match g with
  | ⟨0, _⟩ => ⟨P.B, P.A, P.C, P.valid.2.1, P.valid.1, P.valid.2.2.1,
      by rw [add_comm P.B P.A]; exact P.valid.2.2.2⟩
  | ⟨1, _⟩ => ⟨P.A, P.C, P.B, P.valid.1, P.valid.2.2.1, P.valid.2.1,
      by rw [add_right_comm]; exact P.valid.2.2.2⟩
  | ⟨2, _⟩ => ⟨P.A.submatrix swap01 swap01, P.B.submatrix swap01 swap01,
      P.C.submatrix swap01 swap01,
      P.valid.1.submatrix swap01, P.valid.2.1.submatrix swap01, P.valid.2.2.1.submatrix swap01,
      submatrix_swap01_sum P.A P.B P.C P.valid.2.2.2⟩
  | ⟨3, _⟩ => ⟨P.A.submatrix swap12 swap12, P.B.submatrix swap12 swap12,
      P.C.submatrix swap12 swap12,
      P.valid.1.submatrix swap12, P.valid.2.1.submatrix swap12, P.valid.2.2.1.submatrix swap12,
      submatrix_swap12_sum P.A P.B P.C P.valid.2.2.2⟩

/-- Explicit `dotInt` evaluation helper for a length-20 integer vector on `povmMoments`. -/
lemma dotInt_20_eq (f : List Int) (hf : f.length = 20) (v : Fin 20 → ℝ) :
    FM94.dotInt f (FM94.padFin v) = ∑ i : Fin 20, ((f.getD i.val 0 : Int) : ℝ) * v i := by
  rw [FM94.dotInt_eq_fin_sum hf]
  refine Finset.sum_congr rfl fun i _ => by simp [FM94.padFin, i.isLt]

/-- The 10 analytic orbit formulas evaluated on `(A, B, C)`. -/
def orbitFormula (o : Fin 10) (A B C : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  match o.val with
  | 0 => A.det.re
  | 1 => (det2 (sub2 A 0 1) - A.det).re
  | 2 => (m21 A B).re
  | 3 => (Psi2 C).re
  | 4 => (det2 (sub2 B 0 2) + m2 (sub2 A 0 2) (sub2 B 0 2) - B.det - m21 B A).re
  | 5 => (m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B).re
  | 6 => (m2 (sub2 A 0 2) (sub2 B 0 2)).re
  | 7 => (m111 A B C).re
  | 8 => (Psi0 B + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 C B).re
  | 9 => (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) +
            m2 (sub2 B 1 2) (sub2 C 1 2) - B.det - 2 * m21 B C - m21 C B).re
  | _ => 0

private lemma sum_fin20_of_list {r : List Int}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 : Int}
    (hr : r = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19])
    (v : Fin 20 → ℝ) :
    ∑ j : Fin 20, ((r.getD j.val 0 : Int) : ℝ) * v j =
      (c0 : ℝ) * v ⟨0, by decide⟩ + (c1 : ℝ) * v ⟨1, by decide⟩ + (c2 : ℝ) * v ⟨2, by decide⟩ +
      (c3 : ℝ) * v ⟨3, by decide⟩ + (c4 : ℝ) * v ⟨4, by decide⟩ + (c5 : ℝ) * v ⟨5, by decide⟩ +
      (c6 : ℝ) * v ⟨6, by decide⟩ + (c7 : ℝ) * v ⟨7, by decide⟩ + (c8 : ℝ) * v ⟨8, by decide⟩ +
      (c9 : ℝ) * v ⟨9, by decide⟩ + (c10 : ℝ) * v ⟨10, by decide⟩ + (c11 : ℝ) * v ⟨11, by decide⟩ +
      (c12 : ℝ) * v ⟨12, by decide⟩ + (c13 : ℝ) * v ⟨13, by decide⟩ + (c14 : ℝ) * v ⟨14, by decide⟩ +
      (c15 : ℝ) * v ⟨15, by decide⟩ + (c16 : ℝ) * v ⟨16, by decide⟩ + (c17 : ℝ) * v ⟨17, by decide⟩ +
      (c18 : ℝ) * v ⟨18, by decide⟩ + (c19 : ℝ) * v ⟨19, by decide⟩ := by
  subst hr; rw [sum_fin20]; rfl

/-- Exact match between the 10 `FM94.orbitRepVec` covectors and our 10 analytic orbit formulas! -/
lemma orbitRep_formula_eq (o : Fin 10) (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hsum : A + B + C = 1) :
    FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments A B)) = orbitFormula o A B C := by
  have hC : C = 1 - A - B := by rw [← hsum]; abel
  have hlen : (FM94.orbitRepVec o).length = 20 := by
    have h : ∀ k : Fin 10, (FM94.orbitRepVec k).length = 20 := by decide
    exact h o
  rw [dotInt_20_eq _ hlen]
  fin_cases o <;> dsimp only
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨0, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨1, _⟩ = [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1])]
    simp [povmMoments, orbitFormula]; ring
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨2, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨3, _⟩ = [0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,-1,-1,-1,-1]), hC]
    have hcomplex :
        det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) + det2 (sub2 A 0 1) -
          B.det - m21 B A - m21 A B - A.det = Psi2 (1 - A - B) := by
      simp only [Psi2, det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul,
      one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨4, _⟩ = [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,-1,-1,0,0])]
    simp [povmMoments, orbitFormula]; ring
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨5, _⟩ = [0,0,0,0,0,1,0,1,1,0,-1,0,0,-1,0,0,0,-1,-1,0]), hC]
    have hcomplex :
        B 2 2 + det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) - det2 (sub2 B 0 2) -
          det2 (sub2 B 1 2) - m21 B A - m21 A B =
        m2 (sub2 B 0 2) (sub2 (1 - A - B) 0 2) + m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) -
          m21 B (1 - A - B) - m21 (1 - A - B) B := by
      simp only [det2, m2, sub2, m21, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul,
      one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨6, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨7, _⟩ = [0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,-2,-2,0]), hC]
    have hcomplex :
        m2 (sub2 A 0 1) (sub2 B 0 1) + m2 (sub2 A 0 2) (sub2 B 0 2) + m2 (sub2 A 1 2) (sub2 B 1 2) -
          2 * m21 B A - 2 * m21 A B = m111 A B (1 - A - B) := by
      have hsum1 : A + B + (1 - A - B) = 1 := by abel
      have hAC : A + (1 - A - B) = 1 - B := by abel
      have hBC : B + (1 - A - B) = 1 - A := by abel
      simp only [m111, hsum1, hAC, hBC, Matrix.det_one, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨8, _⟩ = [0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,-2,-2,-1,0]), hC]
    have hcomplex :
        det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) + det2 (sub2 B 0 2) +
          m2 (sub2 A 0 2) (sub2 B 0 2) - 2 * B.det - 2 * m21 B A - m21 A B =
        Psi0 B + m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) - m21 (1 - A - B) B := by
      simp only [Psi0, det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list (by decide : FM94.orbitRepVec ⟨9, _⟩ = [0,0,0,1,0,0,0,-1,0,0,0,1,0,-1,1,1,1,-1,-2,-1]), hC]
    have hcomplex :
        B 1 1 - det2 (sub2 B 0 1) + m2 (sub2 A 0 2) (sub2 B 0 2) - det2 (sub2 B 1 2) +
          m2 (sub2 A 1 2) (sub2 B 1 2) + det2 (sub2 A 1 2) + B.det - m21 B A - 2 * m21 A B - A.det =
        Psi0 (1 - A - B) + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 (1 - A - B) 0 1) +
          m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) - B.det - 2 * m21 B (1 - A - B) - m21 (1 - A - B) B := by
      simp only [Psi0, det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]

/-- All 10 orbit representatives are nonnegative on EVERY `3 × 3` complex PSD POVM (including
singular and rank-deficient boundary cases via `ε → 0⁺`!). -/
theorem orbitRep_nonneg (o : Fin 10) (P : POVM3Bundle) :
    0 ≤ FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments P.A P.B)) := by
  let F : ℝ → ℝ := fun t =>
    FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments (perturbMat P.A t) (perturbMat P.B t)))
  have hF0 : F 0 = FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments P.A P.B)) := by
    simp [F, perturbMat_zero]
  rw [← hF0]
  refine nonneg_of_strict_tendsto ?_ ?_
  · have hlen : (FM94.orbitRepVec o).length = 20 := by
      have h : ∀ k : Fin 10, (FM94.orbitRepVec k).length = 20 := by decide
      exact h o
    have hF_sum : F = fun t => ∑ i : Fin 20, (((FM94.orbitRepVec o).getD i.val 0 : Int) : ℝ) *
        povmMoments (perturbMat P.A t) (perturbMat P.B t) i := by
      funext t; exact dotInt_20_eq _ hlen _
    rw [hF_sum]
    have hmat : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
        Continuous (fun t : ℝ => perturbMat M t i j) := by
      intro M i j
      simp only [perturbMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.add
        (Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)) continuous_const)
        (Continuous.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 3)) continuous_const)
    refine continuous_finsetSum _ fun i _ => Continuous.mul continuous_const ?_
    fin_cases i <;> dsimp only <;>
      simp only [povmMoments, det2, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop (disch := intro; exact hmat _ _ _)
  · intro t ht0 ht1
    have hst := perturbPOVM_strict P.valid ht0 ht1
    change 0 ≤ FM94.dotInt (FM94.orbitRepVec o)
      (FM94.padFin (povmMoments (perturbMat P.A t) (perturbMat P.B t)))
    rw [orbitRep_formula_eq o _ _ (perturbMat P.C t) hst.2.2.2]
    fin_cases o <;> dsimp only [orbitFormula]
    · exact orbit1_strict hst
    · exact orbit2_strict hst
    · exact orbit3_strict hst
    · exact orbit4_strict hst
    · exact orbit5_strict hst
    · exact orbit6_strict hst
    · exact orbit7_strict hst
    · exact orbit8_strict hst
    · exact orbit9_strict hst
    · exact orbit10_strict hst

private def gen0Perm : Fin 20 → Fin 20 :=
  ![0, 2, 1, 4, 3, 6, 5, 9, 8, 7, 12, 11, 10, 15, 14, 13, 19, 18, 17, 16]

private def gen2Perm : Fin 20 → Fin 20 :=
  ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 13, 14, 15, 10, 11, 12, 16, 17, 18, 19]

private def gen3Perm : Fin 20 → Fin 20 :=
  ![0, 1, 2, 5, 6, 3, 4, 10, 11, 12, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19]

private lemma gen0_is_perm : ∀ i j : Fin 20,
    (FM94.genMat0.getD i.val []).getD j.val 0 = if j = gen0Perm i then 1 else 0 := by decide

private lemma gen2_is_perm : ∀ i j : Fin 20,
    (FM94.genMat2.getD i.val []).getD j.val 0 = if j = gen2Perm i then 1 else 0 := by decide

private lemma gen3_is_perm : ∀ i j : Fin 20,
    (FM94.genMat3.getD i.val []).getD j.val 0 = if j = gen3Perm i then 1 else 0 := by decide

private lemma sum_perm_row (p : Fin 20 → Fin 20) (M : List (List Int))
    (h : ∀ i j : Fin 20, (M.getD i.val []).getD j.val 0 = if j = p i then 1 else 0)
    (v : Fin 20 → ℝ) (i : Fin 20) :
    ∑ j : Fin 20, (((M.getD i.val []).getD j.val 0 : Int) : ℝ) * v j = v (p i) := by
  have heq : ∀ j : Fin 20, (((M.getD i.val []).getD j.val 0 : Int) : ℝ) * v j =
      if j = p i then v j else 0 := fun j => by
    rw [h i j]; split_ifs <;> simp
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma povmMoments_act0 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments P.B P.A i =
      ∑ j : Fin 20, (((FM94.genMat0.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen0Perm FM94.genMat0 gen0_is_perm]
  fin_cases i <;>
    dsimp only [gen0Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [m2, sub2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private lemma povmMoments_act1 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments P.A P.C i =
      ∑ j : Fin 20, (((FM94.genMat1.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  have hC : P.C = 1 - P.A - P.B := by rw [← P.valid.2.2.2]; abel
  fin_cases i <;> dsimp only
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 0 [] = [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 1 [] = [1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 2 [] = [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 3 [] = [1,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 4 [] = [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 5 [] = [1,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 6 [] = [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 7 [] = [1,-1,-1,-1,-1,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 0 1) =
        1 - P.B 0 0 - P.A 0 0 - P.B 1 1 - P.A 1 1 + det2 (sub2 P.B 0 1) +
          m2 (sub2 P.A 0 1) (sub2 P.B 0 1) + det2 (sub2 P.A 0 1) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 8 [] = [0,0,1,0,1,0,0,0,-1,-2,0,0,0,0,0,0,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 0 1) (sub2 (1 - P.A - P.B) 0 1) =
        P.A 0 0 + P.A 1 1 - m2 (sub2 P.A 0 1) (sub2 P.B 0 1) - 2 * det2 (sub2 P.A 0 1) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 9 [] = [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 10 [] = [1,-1,-1,0,0,-1,-1,0,0,0,1,1,1,0,0,0,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 0 2) =
        1 - P.B 0 0 - P.A 0 0 - P.B 2 2 - P.A 2 2 + det2 (sub2 P.B 0 2) +
          m2 (sub2 P.A 0 2) (sub2 P.B 0 2) + det2 (sub2 P.A 0 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 11 [] = [0,0,1,0,0,0,1,0,0,0,0,-1,-2,0,0,0,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 0 2) (sub2 (1 - P.A - P.B) 0 2) =
        P.A 0 0 + P.A 2 2 - m2 (sub2 P.A 0 2) (sub2 P.B 0 2) - 2 * det2 (sub2 P.A 0 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 12 [] = [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 13 [] = [1,0,0,-1,-1,-1,-1,0,0,0,0,0,0,1,1,1,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 1 2) =
        1 - P.B 1 1 - P.A 1 1 - P.B 2 2 - P.A 2 2 + det2 (sub2 P.B 1 2) +
          m2 (sub2 P.A 1 2) (sub2 P.B 1 2) + det2 (sub2 P.A 1 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 14 [] = [0,0,0,0,1,0,1,0,0,0,0,0,0,0,-1,-2,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 1 2) (sub2 (1 - P.A - P.B) 1 2) =
        P.A 1 1 + P.A 2 2 - m2 (sub2 P.A 1 2) (sub2 P.B 1 2) - 2 * det2 (sub2 P.A 1 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 15 [] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 16 [] = [1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1]), hC]
    have hc : (1 - P.A - P.B).det =
        1 - P.B 0 0 - P.A 0 0 - P.B 1 1 - P.A 1 1 - P.B 2 2 - P.A 2 2 +
        det2 (sub2 P.B 0 1) + m2 (sub2 P.A 0 1) (sub2 P.B 0 1) + det2 (sub2 P.A 0 1) +
        det2 (sub2 P.B 0 2) + m2 (sub2 P.A 0 2) (sub2 P.B 0 2) + det2 (sub2 P.A 0 2) +
        det2 (sub2 P.B 1 2) + m2 (sub2 P.A 1 2) (sub2 P.B 1 2) + det2 (sub2 P.A 1 2) -
        P.B.det - m21 P.B P.A - m21 P.A P.B - P.A.det := by
      simp only [det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_one, Int.cast_neg, one_mul, neg_mul]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 17 [] = [0,0,1,0,1,0,1,0,-1,-2,0,-1,-2,0,-1,-2,0,1,2,3]), hC]
    have hc : m21 (1 - P.A - P.B) P.A =
        P.A 0 0 + P.A 1 1 + P.A 2 2 -
        m2 (sub2 P.A 0 1) (sub2 P.B 0 1) - 2 * det2 (sub2 P.A 0 1) -
        m2 (sub2 P.A 0 2) (sub2 P.B 0 2) - 2 * det2 (sub2 P.A 0 2) -
        m2 (sub2 P.A 1 2) (sub2 P.B 1 2) - 2 * det2 (sub2 P.A 1 2) +
        m21 P.B P.A + 2 * m21 P.A P.B + 3 * P.A.det := by
      simp only [det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 18 [] = [0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,-1,-3]), hC]
    have hc : m21 P.A (1 - P.A - P.B) =
        det2 (sub2 P.A 0 1) + det2 (sub2 P.A 0 2) + det2 (sub2 P.A 1 2) -
        m21 P.A P.B - 3 * P.A.det := by
      simp only [det2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list (by decide : FM94.genMat1.getD 19 [] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])]
    simp [povmMoments]

private lemma povmMoments_act2 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (P.A.submatrix swap01 swap01) (P.B.submatrix swap01 swap01) i =
      ∑ j : Fin 20, (((FM94.genMat2.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen2Perm FM94.genMat2 gen2_is_perm]
  fin_cases i <;>
    dsimp only [gen2Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [det2, m2, sub2, m21, swap01, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma povmMoments_act3 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (P.A.submatrix swap12 swap12) (P.B.submatrix swap12 swap12) i =
      ∑ j : Fin 20, (((FM94.genMat3.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen3Perm FM94.genMat3 gen3_is_perm]
  fin_cases i <;>
    dsimp only [gen3Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [det2, m2, sub2, m21, swap12, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Exact `S₃ × S₃` linear equivariance of `povmMoments` for all 4 generators! -/
theorem povmMoments_act (g : Fin 4) (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (actPOVM g P).A (actPOVM g P).B i =
      ∑ j : Fin 20, ((((FM94.genMat g).getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  fin_cases g <;> dsimp only [FM94.genMat, actPOVM]
  · exact povmMoments_act0 P i
  · exact povmMoments_act1 P i
  · exact povmMoments_act2 P i
  · exact povmMoments_act3 P i

/-- **Theorem 5A (Weight Form):** Every `3 × 3` complex PSD 3-outcome POVM `(A, B, C)` admits
nonnegative weights `W : Fin 27 → ℝ` summing to `1` that reproduce all 20 moments `povmMoments A B`. -/
theorem povm3_exists_weights {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    ∃ W : Fin 27 → ℝ, (∀ c, 0 ≤ W c) ∧ (∑ c : Fin 27, W c = 1) ∧
      ∀ r : Fin 20, ∑ c : Fin 27, (FM94.B2Entry r c : ℝ) * W c = povmMoments A B r := by
  let P : POVM3Bundle := ⟨A, B, C, h⟩
  have h94 : ∀ f ∈ FM94.R7, 0 ≤ FM94.dotInt f (FM94.padFin (povmMoments A B)) :=
    FM94.all94_of_10_orbits (fun Q => povmMoments Q.A Q.B) actPOVM povmMoments_act orbitRep_nonneg P
  obtain ⟨W, hW_nn, hW_eq⟩ := FM94.exists_weights_of_facets94 (povmMoments A B) h94
  refine ⟨W, hW_nn, ?_, hW_eq⟩
  have h0 := hW_eq 0
  have hb0 : ∀ c : Fin 27, FM94.B2Entry 0 c = 1 := by decide
  simpa [hb0, povmMoments] using h0

/-- **Theorem 5A (Convex Hull Form):** For every `3 × 3` complex PSD 3-outcome POVM `(A, B, C)`,
its 20D moment vector lies in `convexHull ℝ` of the 27 diagonal coloring vertices. -/
theorem povm3_convex_hull {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    povmMoments A B ∈ convexHull ℝ
      { v : Fin 20 → ℝ | ∃ c : Fin 27, v = fun r => (FM94.B2Entry r c : ℝ) } := by
  obtain ⟨W, hW_nn, hW_sum, hW_eq⟩ := povm3_exists_weights h
  rw [convexHull_eq]
  refine ⟨Fin 27, Finset.univ, W, fun c r => (FM94.B2Entry r c : ℝ),
    fun c _ => hW_nn c, hW_sum, fun c _ => ⟨c, rfl⟩, ?_⟩
  funext r
  simp only [Finset.centerMass, hW_sum, inv_one, one_mul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← hW_eq r]
  refine Finset.sum_congr rfl fun c _ => mul_comm (W c) _

/-- Canonical bijection between `Fin 27` and colorings `Fin 3 → Fin 3` (lexicographic order). -/
def idxToColor (k : Fin 27) : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨k.val / 9, by omega⟩
  | ⟨1, _⟩ => ⟨(k.val / 3) % 3, by omega⟩
  | ⟨2, _⟩ => ⟨k.val % 3, by omega⟩

def colorToIdx (c : Fin 3 → Fin 3) : Fin 27 :=
  ⟨9 * (c 0).val + 3 * (c 1).val + (c 2).val, by
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt; omega⟩

def colorEquiv : (Fin 3 → Fin 3) ≃ Fin 27 where
  toFun := colorToIdx
  invFun := idxToColor
  left_inv c := by
    funext i
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    fin_cases i <;> (apply Fin.ext; simp [idxToColor, colorToIdx]; omega)
  right_inv k := by
    apply Fin.ext; have hk := k.isLt; simp [idxToColor, colorToIdx]; omega

/-- The 20 monomials in `(x, y, β₀, β₁, β₂)` corresponding to the 20 rows of `B2Matrix`. -/
def povmMonom (x y : ℂ) (β : Fin 3 → ℂ) (i : Fin 20) : ℂ :=
  match i.val with
  | 0  => β 0 * β 1 * β 2
  | 1  => y * β 1 * β 2
  | 2  => x * β 1 * β 2
  | 3  => y * β 0 * β 2
  | 4  => x * β 0 * β 2
  | 5  => y * β 0 * β 1
  | 6  => x * β 0 * β 1
  | 7  => y ^ 2 * β 2
  | 8  => x * y * β 2
  | 9  => x ^ 2 * β 2
  | 10 => y ^ 2 * β 1
  | 11 => x * y * β 1
  | 12 => x ^ 2 * β 1
  | 13 => y ^ 2 * β 0
  | 14 => x * y * β 0
  | 15 => x ^ 2 * β 0
  | 16 => y ^ 3
  | 17 => x * y ^ 2
  | 18 => x ^ 2 * y
  | 19 => x ^ 3
  | _  => 0

lemma det_elim2_expand {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (x y : ℂ) (β : Fin 3 → ℂ) :
    (x • A + y • B + Matrix.diagonal β).det =
      ∑ r : Fin 20, (povmMoments A B r : ℂ) * povmMonom x y β r := by
  have hsubA01 : (sub2 A 0 1).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![0, 1]
  have hsubB01 : (sub2 B 0 1).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![0, 1]
  have hsubA02 : (sub2 A 0 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![0, 2]
  have hsubB02 : (sub2 B 0 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![0, 2]
  have hsubA12 : (sub2 A 1 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![1, 2]
  have hsubB12 : (sub2 B 1 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![1, 2]
  rw [sum_fin20]
  dsimp only [povmMoments, povmMonom]
  simp only [Complex.ofReal_one,
    herm_diag_ofReal hA, herm_diag_ofReal hB,
    herm2_det2_ofReal hsubA01, herm2_det2_ofReal hsubB01,
    herm2_det2_ofReal hsubA02, herm2_det2_ofReal hsubB02,
    herm2_det2_ofReal hsubA12, herm2_det2_ofReal hsubB12,
    herm2_m2_ofReal hsubA01 hsubB01, herm2_m2_ofReal hsubA02 hsubB02,
    herm2_m2_ofReal hsubA12 hsubB12,
    herm3_det_ofReal hA, herm3_det_ofReal hB,
    herm3_m21_ofReal hA hB, herm3_m21_ofReal hB hA]
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, det2, m2, sub2, m21, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte]
  ring

private def ind0 (b : Fin 3) : Int := if b = 0 then 1 else 0
private def ind1 (b : Fin 3) : Int := if b = 1 then 1 else 0

private def B2Poly (r : Fin 20) (c : Fin 3 → Fin 3) : Int :=
  match r.val with
  | 0  => 1
  | 1  => ind1 (c 0)
  | 2  => ind0 (c 0)
  | 3  => ind1 (c 1)
  | 4  => ind0 (c 1)
  | 5  => ind1 (c 2)
  | 6  => ind0 (c 2)
  | 7  => ind1 (c 0) * ind1 (c 1)
  | 8  => ind0 (c 0) * ind1 (c 1) + ind1 (c 0) * ind0 (c 1)
  | 9  => ind0 (c 0) * ind0 (c 1)
  | 10 => ind1 (c 0) * ind1 (c 2)
  | 11 => ind0 (c 0) * ind1 (c 2) + ind1 (c 0) * ind0 (c 2)
  | 12 => ind0 (c 0) * ind0 (c 2)
  | 13 => ind1 (c 1) * ind1 (c 2)
  | 14 => ind0 (c 1) * ind1 (c 2) + ind1 (c 1) * ind0 (c 2)
  | 15 => ind0 (c 1) * ind0 (c 2)
  | 16 => ind1 (c 0) * ind1 (c 1) * ind1 (c 2)
  | 17 => ind0 (c 0) * ind1 (c 1) * ind1 (c 2) + ind1 (c 0) * ind0 (c 1) * ind1 (c 2) +
          ind1 (c 0) * ind1 (c 1) * ind0 (c 2)
  | 18 => ind0 (c 0) * ind0 (c 1) * ind1 (c 2) + ind0 (c 0) * ind1 (c 1) * ind0 (c 2) +
          ind1 (c 0) * ind0 (c 1) * ind0 (c 2)
  | 19 => ind0 (c 0) * ind0 (c 1) * ind0 (c 2)
  | _  => 0

private lemma B2Entry_eq_poly : ∀ (r : Fin 20) (k : Fin 27),
    FM94.B2Entry r k = B2Poly r (idxToColor k) := by decide

lemma coloring_prod_elim2 (k : Fin 27) (x y : ℂ) (β : Fin 3 → ℂ) :
    let xvec : Fin 3 → ℂ := ![x, y, 0]
    ∏ j : Fin 3, (xvec (idxToColor k j) + β j) =
      ∑ r : Fin 20, ((FM94.B2Entry r k : Int) : ℂ) * povmMonom x y β r := by
  intro xvec
  have hx : ∀ b : Fin 3, xvec b = x * ((ind0 b : Int) : ℂ) + y * ((ind1 b : Int) : ℂ) := by
    intro b; fin_cases b <;> simp [xvec, ind0, ind1]
  simp_rw [B2Entry_eq_poly]
  rw [sum_fin20, Fin.prod_univ_three, hx, hx, hx]
  dsimp only [B2Poly, povmMonom]
  push_cast
  ring

/-- **Theorem 5A (Complete `POVM(3, 3)` Polynomial Identity Form):**
For EVERY `3 × 3` complex PSD 3-outcome POVM `(A, B, C)` (`A, B, C ≽ 0`, `A + B + C = I₃`),
there exist nonnegative probability weights `W : (Fin 3 → Fin 3) → ℝ` (`W ≥ 0`, `∑ W = 1`)
such that identically for ALL `(x₀, x₁, x₂, β₀, β₁, β₂) ∈ ℂ⁶`:
`det(x₀ A + x₁ B + x₂ C + diag(β₀, β₁, β₂)) = ∑_{c ∈ {0,1,2}³} W(c) ∏_{j=0}^2 (x_{c(j)} + β_j)`. -/
theorem povm3_poly_identity {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    ∃ W : (Fin 3 → Fin 3) → ℝ, (∀ c, 0 ≤ W c) ∧ (∑ c : Fin 3 → Fin 3, W c = 1) ∧
      ∀ (x β : Fin 3 → ℂ),
        (x 0 • A + x 1 • B + x 2 • C + Matrix.diagonal β).det =
          ∑ c : Fin 3 → Fin 3, (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j) := by
  obtain ⟨Widx, hW_nn, hW_sum, hW_eq⟩ := povm3_exists_weights h
  let W : (Fin 3 → Fin 3) → ℝ := fun c => Widx (colorEquiv c)
  refine ⟨W, fun c => hW_nn _, ?_, ?_⟩
  · simpa [W] using (Equiv.sum_comp colorEquiv Widx).trans hW_sum
  · intro x β
    let x' : ℂ := x 0 - x 2
    let y' : ℂ := x 1 - x 2
    let β' : Fin 3 → ℂ := fun j => β j + x 2
    have hmat_eq : x 0 • A + x 1 • B + x 2 • C + Matrix.diagonal β =
        x' • A + y' • B + Matrix.diagonal β' := by
      have hC : C = 1 - A - B := by rw [← h.2.2.2]; abel
      rw [hC]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [x', y', β']; ring
      · simp [x', y', β', hij]; ring
    rw [hmat_eq, det_elim2_expand h.1.isHermitian h.2.1.isHermitian x' y' β']
    have hsum_eq : ∑ c : Fin 3 → Fin 3, (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j) =
        ∑ k : Fin 27, (Widx k : ℂ) * ∏ j : Fin 3, (x (idxToColor k j) + β j) := by
      rw [← Equiv.sum_comp colorEquiv.symm
        (fun c => (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W, colorEquiv.apply_symm_apply]; rfl
    rw [hsum_eq]
    have hprod_shift : ∀ k : Fin 27,
        ∏ j : Fin 3, (x (idxToColor k j) + β j) =
          ∏ j : Fin 3, ((![x', y', 0] : Fin 3 → ℂ) (idxToColor k j) + β' j) := by
      intro k
      refine Finset.prod_congr rfl fun j _ => ?_
      generalize idxToColor k j = c
      fin_cases c <;> (simp [x', y', β']; try ring)
    simp_rw [hprod_shift, coloring_prod_elim2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_c : ((∑ k : Fin 27, (FM94.B2Entry r k : ℝ) * Widx k : ℝ) : ℂ) =
        (povmMoments A B r : ℂ) := congrArg ((↑) : ℝ → ℂ) (hW_eq r)
    rw [← hr_c, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring

end Theorem5A

end POVM3

end
