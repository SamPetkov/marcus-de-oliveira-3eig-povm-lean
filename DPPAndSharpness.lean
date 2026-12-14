import MarcusDeOliveira3Eig
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theorems 1, 2, & 3: Universal $m$-Way Projection-DPP, 3-vs-4 Sharpness, and Schur-Complement Dominance

This module proves **Theorems 1, 2, and 3** completely with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Theorem 1 (`mway_cross_intersecting_projection_dpp`):**
   Universal $m$-way pairwise cross-intersecting projection-DPP inequality
   `∑ a, ∑ T ∈ ℱ a, (det ((P a)_{T, T})).re ≤ 1` for arbitrary `m ≥ 1`, arbitrary `n ≥ 1`,
   arbitrary ranks `r : Fin m → ℕ` with `∑ r a ≤ n` (including `r a = 0` and sub-identity
   `∑ P a ≼ I_n`), using a unified conjugate-linear-in-1st-slot concrete exterior algebra
   with exact Koszul inversion signs and unitary exterior basis change `extMap Q`.
2. **Theorem 2 (`sharpness_four_distinct_eigenvalues`):**
   Exact 3-vs-4 distinct-eigenvalue sharpness via the explicit rational orthogonal matrix
   `U4 = (1/14) • !![7, -1, 11, -5; -7, -7, 7, 7; -7, 11, 5, -1; -7, -5, -1, -11] ∈ O(4, ℚ)`
   and its 4-term `{+1, +1, +1, -1}` `{0, 1}` evaluation witness (`-3/98 < 0 ≤ min_σ`), lifted via
   `U_n = U4 ⊕ I_{n-4}` to EVERY multiplicity partition `(r₁, ..., r_s)` with `s ≥ 4` distinct
   eigenvalues (also proving the exact degree-`n` monomial identity `λ_{c(j)} ∏_{k ≠ j} μ_k`).
3. **Theorem 3 (`schur_complement_psd_minor_dominance` & `facet_F01_n6_222`):**
   5-line Schur-complement identity `S1' * S1'ᴴ = I + A1 (A3ᴴ A3)⁻¹ A1ᴴ ≽ I`, general `k × k`
   Loewner determinant monotonicity, Cauchy–Binet Gram determinant identity, PSD minor dominance
   over the conditional projection DPP `μ_{T₃}`, and the explicit `n = 6 (2, 2, 2)` facet `F01`
   (including the trivial singular case `det A3 = 0`).
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace DPPAndSharpness

/-! ### Section 1: Concrete Exterior Algebra, Exact Koszul Wedge, & Gram–Cauchy–Binet -/

section ExteriorAlgebra

variable {n : ℕ}

/-- Concrete Koszul sign `(-1) ^ #{s ∈ S | s < j}` in `ℂ`. -/
def koszulSign (S : Finset (Fin n)) (j : Fin n) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < j)).card

/-- Exact inversion-count Koszul sign `(-1) ^ #{(a, b) ∈ S × T | b < a}` for merging `S, T`. -/
def mergeSign (S T : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((S ×ˢ T).filter fun p => p.2 < p.1).card

lemma koszulSign_star (S : Finset (Fin n)) (j : Fin n) :
    star (koszulSign S j) = koszulSign S j := by simp [koszulSign]

lemma koszulSign_mul_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign S j * koszulSign S j = 1 := by
  simp [koszulSign, ← pow_add, ← two_mul, pow_mul]

lemma mergeSign_star (S T : Finset (Fin n)) :
    star (mergeSign S T) = mergeSign S T := by simp [mergeSign]

lemma mergeSign_mul_self (S T : Finset (Fin n)) :
    mergeSign S T * mergeSign S T = 1 := by
  simp [mergeSign, ← pow_add, ← two_mul, pow_mul]

lemma mergeSign_empty_left (T : Finset (Fin n)) : mergeSign ∅ T = 1 := by simp [mergeSign]

lemma mergeSign_empty_right (S : Finset (Fin n)) : mergeSign S ∅ = 1 := by simp [mergeSign]

lemma koszulSign_insert_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign (insert j S) j = koszulSign S j := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma koszulSign_erase_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign (S.erase j) j = koszulSign S j := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

lemma koszulSign_insert_of_lt {S : Finset (Fin n)} {a b : Fin n} (ha : a ∉ S) (hab : a < b) :
    koszulSign (insert a S) b = - koszulSign S b := by
  unfold koszulSign
  have hfilt : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩); exact ⟨Or.inl rfl, hab⟩; exact ⟨Or.inr hx, hlt⟩
  have hnotmem : a ∉ S.filter (· < b) := by simp [ha]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ]; ring

lemma koszulSign_insert_of_gt {S : Finset (Fin n)} {a b : Fin n} (hab : b < a) :
    koszulSign (insert a S) b = koszulSign S b := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd (lt_trans hab hlt) (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma koszulSign_anticomm {S : Finset (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∉ S) :
    koszulSign S b * koszulSign (insert b S) a +
      koszulSign S a * koszulSign (S.erase a) b = 0 := by
  set T := S.erase a
  have haT : a ∉ T := Finset.notMem_erase a S
  have hbT : b ∉ T := fun h => hb (Finset.mem_of_mem_erase h)
  have hS : S = insert a T := (Finset.insert_erase ha).symm
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have h1 : koszulSign S a = koszulSign T a := by rw [hS, koszulSign_insert_self]
  have h2 : koszulSign (insert b S) a = koszulSign (insert b T) a := by
    rw [hS, Finset.insert_comm, koszulSign_insert_self]
  rw [h1, h2, hS]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [koszulSign_insert_of_lt haT hlt, koszulSign_insert_of_gt hlt]; ring
  · rw [koszulSign_insert_of_gt hgt, koszulSign_insert_of_lt hbT hgt]; ring

lemma mergeSign_insert_left {S T : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S) :
    mergeSign (insert j S) T = koszulSign T j * mergeSign S T := by
  unfold mergeSign koszulSign
  rw [← pow_add]
  congr 1
  have hsplit : ((insert j S) ×ˢ T).filter (fun p => p.2 < p.1) =
      ((T.filter (· < j)).image (fun t => (j, t))) ∪ ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨rfl | ha, hb⟩, hlt⟩
      · exact Or.inl ⟨b, ⟨hb, hlt⟩, rfl⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    · rintro (⟨t, ⟨ht, hlt⟩, hEq⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, ht⟩, hlt⟩
      · exact ⟨⟨Or.inr ha, hb⟩, hlt⟩
  have hdisj : Disjoint ((T.filter (· < j)).image (fun t => (j, t)))
      ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h1
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact hjS (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma mergeSign_union_left {A B C : Finset (Fin n)} (hAB : Disjoint A B) :
    mergeSign (A ∪ B) C = mergeSign A C * mergeSign B C := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hsplit : ((A ∪ B) ×ˢ C).filter (fun p => p.2 < p.1) =
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) ∪ ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((A ×ˢ C).filter (fun p => p.2 < p.1))
      ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma mergeSign_union_right {A B C : Finset (Fin n)} (hBC : Disjoint B C) :
    mergeSign A (B ∪ C) = mergeSign A B * mergeSign A C := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hsplit : (A ×ˢ (B ∪ C)).filter (fun p => p.2 < p.1) =
      ((A ×ˢ B).filter (fun p => p.2 < p.1)) ∪ ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ h1 h2
    exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma mergeSign_comm {S T : Finset (Fin n)} (hST : Disjoint S T) :
    mergeSign S T * mergeSign T S = (-1 : ℂ) ^ (S.card * T.card) := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hswap : ((T ×ˢ S).filter (fun p => p.2 < p.1)).card =
      ((S ×ˢ T).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨b, a⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  rw [hswap]
  have hdisj : Disjoint ((S ×ˢ T).filter (fun p => p.2 < p.1)) ((S ×ˢ T).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : ((S ×ˢ T).filter (fun p => p.2 < p.1)) ∪ ((S ×ˢ T).filter (fun p => p.1 < p.2)) =
      S ×ˢ T := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨ha, hb⟩
      have hne : a ≠ b := fun heq => Finset.disjoint_left.mp hST ha (heq ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inl ⟨⟨ha, hb⟩, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]

lemma koszulSign_union {S T : Finset (Fin n)} (hST : Disjoint S T) (j : Fin n) :
    koszulSign (S ∪ T) j = koszulSign S j * koszulSign T j := by
  unfold koszulSign; rw [← pow_add]; congr 1
  have hsplit : (S ∪ T).filter (· < j) = (S.filter (· < j)) ∪ (T.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint (S.filter (· < j)) (T.filter (· < j)) :=
    Finset.disjoint_filter_filter hST
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

/-- Unified sesquilinear inner product on `Λ(ℂⁿ)` (conjugate-linear in 1st slot, linear in 2nd). -/
def extInner (ω η : Finset (Fin n) → ℂ) : ℂ :=
  ∑ S : Finset (Fin n), star (ω S) * η S

/-- Squared Euclidean norm on `Λ(ℂⁿ)`. -/
def extNormSq (ω : Finset (Fin n) → ℂ) : ℝ :=
  ∑ S : Finset (Fin n), Complex.normSq (ω S)

lemma extNormSq_nonneg (ω : Finset (Fin n) → ℂ) : 0 ≤ extNormSq ω :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma extInner_self (ω : Finset (Fin n) → ℂ) :
    extInner ω ω = (extNormSq ω : ℂ) := by
  unfold extInner extNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma extInner_conj_symm (ω η : Finset (Fin n) → ℂ) :
    star (extInner ω η) = extInner η ω := by
  unfold extInner; rw [star_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [star_mul', star_star, mul_comm]

lemma extInner_add_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extInner (fun S => ω₁ S + ω₂ S) η = extInner ω₁ η + extInner ω₂ η := by
  unfold extInner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [star_add, add_mul]

lemma extInner_add_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extInner ω (fun S => η₁ S + η₂ S) = extInner ω η₁ + extInner ω η₂ := by
  unfold extInner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => mul_add _ _ _

lemma extInner_sub_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extInner (fun S => ω₁ S - ω₂ S) η = extInner ω₁ η - extInner ω₂ η := by
  unfold extInner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [star_sub, sub_mul]

lemma extInner_smul_left (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner (fun S => c * ω S) η = star c * extInner ω η := by
  unfold extInner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [star_mul']; ring

lemma extInner_smul_right (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner ω (fun S => c * η S) = c * extInner ω η := by
  unfold extInner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extNormSq_add_of_orth {ω η : Finset (Fin n) → ℂ} (horth : extInner ω η = 0) :
    extNormSq (fun S => ω S + η S) = extNormSq ω + extNormSq η := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← extInner_self, ← extInner_self, ← extInner_self,
      extInner_add_left, extInner_add_right, extInner_add_right, horth]
  have h2 : extInner η ω = 0 := by rw [← extInner_conj_symm, horth, star_zero]
  rw [h2]; ring

/-- Left exterior multiplication `L_v` on `Λ(ℂⁿ)`. -/
def leftWedge (v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (T : Finset (Fin n)) : ℂ :=
  ∑ j ∈ T, v j * koszulSign T j * ω (T.erase j)

/-- Interior multiplication `i_v = L_v^*` on `Λ(ℂⁿ)`. -/
def interiorProd (v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ j ∈ Finset.univ \ S, star (v j) * koszulSign S j * ω (insert j S)

/-- Full bilinear exterior wedge product `ω ∧ η` on `Λ(ℂⁿ)`. -/
def extWedge (ω η : Finset (Fin n) → ℂ) (U : Finset (Fin n)) : ℂ :=
  ∑ S ∈ U.powerset, mergeSign S (U \ S) * ω S * η (U \ S)

/-- Exterior vacuum `e_∅`. -/
def extOne : Finset (Fin n) → ℂ := fun S => if S = ∅ then 1 else 0

/-- Basis blade `e_T`. -/
def extBasis (T : Finset (Fin n)) : Finset (Fin n) → ℂ := fun S => if S = T then 1 else 0

/-- Iterated left wedge product `v₀ ∧ ... ∧ v_{r-1}`. -/
def listWedge : List (Fin n → ℂ) → (Finset (Fin n) → ℂ)
  | [] => extOne
  | v :: vs => leftWedge v (listWedge vs)

/-- Coordinate restriction to a family `𝒜`. -/
def restrictSet (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => if S ∈ 𝒜 then ω S else 0

lemma extNormSq_restrictSet (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) :
    extNormSq (restrictSet 𝒜 ω) = ∑ S ∈ 𝒜, Complex.normSq (ω S) := by
  unfold extNormSq restrictSet
  simp_rw [apply_ite Complex.normSq, map_zero]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ 𝒜) = 𝒜 := by ext x; simp
  rw [hfilt]

lemma extInner_restrictSet_self (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) :
    extInner (restrictSet 𝒜 ω) ω = (extNormSq (restrictSet 𝒜 ω) : ℂ) := by
  rw [← extInner_self]; unfold extInner restrictSet
  refine Finset.sum_congr rfl fun S _ => by by_cases hS : S ∈ 𝒜 <;> simp [hS]

lemma leftWedge_adjoint (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner (leftWedge v ω) η = extInner ω (interiorProd v η) := by
  unfold extInner leftWedge interiorProd
  have hL : ∀ T : Finset (Fin n),
      star (∑ j ∈ T, v j * koszulSign T j * ω (T.erase j)) * η T =
      ∑ j : Fin n, if j ∈ T then star (v j) * koszulSign T j * star (ω (T.erase j)) * η T else 0 := by
    intro T
    rw [star_sum, Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul, star_mul, koszulSign_star]; ring
  have hR : ∀ S : Finset (Fin n),
      star (ω S) * (∑ j ∈ Finset.univ \ S, star (v j) * koszulSign S j * η (insert j S)) =
      ∑ j : Fin n, if j ∉ S then star (v j) * koszulSign S j * star (ω S) * η (insert j S) else 0 := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun T => T.erase j) (fun S => insert j S) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.notMem_erase j T
  · intro S _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_insert_self j S
  · intro T hT; exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro T hT
    have hjT : j ∈ T := (Finset.mem_filter.mp hT).2
    rw [koszulSign_erase_self, Finset.insert_erase hjT]

lemma car_identity (w u : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    interiorProd w (leftWedge u ω) S + leftWedge u (interiorProd w ω) S =
      (∑ j : Fin n, star (w j) * u j) * ω S := by
  unfold interiorProd leftWedge
  have h1 :
      ∑ b ∈ Finset.univ \ S, star (w b) * koszulSign S b *
        (∑ a ∈ insert b S, u a * koszulSign (insert b S) a * ω ((insert b S).erase a)) =
      (∑ b ∈ Finset.univ \ S, star (w b) * u b * ω S) +
      ∑ b ∈ Finset.univ \ S, ∑ a ∈ S,
        star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) *
          ω (insert b (S.erase a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    rw [Finset.sum_insert hbS, mul_add, Finset.mul_sum]
    congr 1
    · rw [koszulSign_insert_self, Finset.erase_insert hbS]
      calc star (w b) * koszulSign S b * (u b * koszulSign S b * ω S)
          = star (w b) * u b * (koszulSign S b * koszulSign S b) * ω S := by ring
        _ = star (w b) * u b * ω S := by rw [koszulSign_mul_self, mul_one]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.erase_insert_of_ne (fun h : b = a => hbS (h ▸ ha))]; ring
  have h2 :
      ∑ a ∈ S, u a * koszulSign S a *
        (∑ b ∈ Finset.univ \ S.erase a,
          star (w b) * koszulSign (S.erase a) b * ω (insert b (S.erase a))) =
      (∑ a ∈ S, star (w a) * u a * ω S) +
      ∑ a ∈ S, ∑ b ∈ Finset.univ \ S,
        star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) *
          ω (insert b (S.erase a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsdiff : Finset.univ \ S.erase a = insert a (Finset.univ \ S) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]
    have ha_not : a ∉ Finset.univ \ S := by simp [ha]
    rw [hsdiff, Finset.sum_insert ha_not, mul_add, Finset.mul_sum]
    congr 1
    · rw [koszulSign_erase_self, Finset.insert_erase ha]
      calc u a * koszulSign S a * (star (w a) * koszulSign S a * ω S)
          = star (w a) * u a * (koszulSign S a * koszulSign S a) * ω S := by ring
        _ = star (w a) * u a * ω S := by rw [koszulSign_mul_self, mul_one]
    · refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  have hcross :
      (∑ b ∈ Finset.univ \ S, ∑ a ∈ S,
        star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) *
          ω (insert b (S.erase a))) +
      (∑ a ∈ S, ∑ b ∈ Finset.univ \ S,
        star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) *
          ω (insert b (S.erase a))) = 0 := by
    rw [Finset.sum_comm (s := S) (t := Finset.univ \ S), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hsign := koszulSign_anticomm ha (Finset.mem_sdiff.mp hb).2
    calc star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) * ω (insert b (S.erase a)) +
          star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) * ω (insert b (S.erase a))
        = star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a +
            koszulSign S a * koszulSign (S.erase a) b) * ω (insert b (S.erase a)) := by ring
      _ = 0 := by rw [hsign, mul_zero, zero_mul]
  have hdiag' :
      (∑ b ∈ Finset.univ \ S, star (w b) * u b * ω S) +
      (∑ a ∈ S, star (w a) * u a * ω S) =
      (∑ j : Fin n, star (w j) * u j) * ω S := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    congr 1; exact Finset.sum_sdiff (f := fun j => star (w j) * u j) (Finset.subset_univ S)
  linear_combination hdiag' + hcross

lemma leftWedge_anticomm (u v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge u (leftWedge v ω) = fun T => - leftWedge v (leftWedge u ω) T := by
  funext T
  unfold leftWedge
  have h1 : ∑ a ∈ T, u a * koszulSign T a * ∑ b ∈ T.erase a, v b * koszulSign (T.erase a) b * ω ((T.erase a).erase b) =
      ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then
        u a * v b * (koszulSign T a * koszulSign (T.erase a) b) * ω ((T.erase a).erase b) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : T.filter (fun b => a ≠ b) = T.erase a := by ext b; simp [ne_comm, and_comm]
    rw [hf]; refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b ∈ T, v b * koszulSign T b * ∑ a ∈ T.erase b, u a * koszulSign (T.erase b) a * ω ((T.erase b).erase a) =
      ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then
        u a * v b * (koszulSign T b * koszulSign (T.erase b) a) * ω ((T.erase a).erase b) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : T.filter (fun a => a ≠ b) = T.erase b := by ext a; simp [and_comm]
    rw [hf]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.erase_right_comm]; ring
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hab : a = b
  · simp [hab]
  · rw [if_pos hab, if_pos hab]
    have hsign : koszulSign T a * koszulSign (T.erase a) b =
        -(koszulSign T b * koszulSign (T.erase b) a) := by
      have ha' : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      have hb' : b ∉ T.erase b := Finset.notMem_erase b T
      have h0 := koszulSign_anticomm ha' hb'
      rw [Finset.insert_erase hb, Finset.erase_right_comm] at h0
      have hT : koszulSign (T.erase b) b = koszulSign T b := koszulSign_erase_self T b
      have hTa : koszulSign ((T.erase a).erase b) b = koszulSign (T.erase a) b :=
        koszulSign_erase_self (T.erase a) b
      rw [hT, hTa] at h0
      have hsq1 := koszulSign_mul_self T b
      have hsq2 := koszulSign_mul_self (T.erase a) b
      linear_combination koszulSign T b * koszulSign (T.erase a) b * h0
        - koszulSign T a * koszulSign (T.erase a) b * hsq1
        - koszulSign T b * koszulSign (T.erase b) a * hsq2
    rw [hsign]; ring

lemma leftWedge_self (u : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge u (leftWedge u ω) = 0 := by
  have h := leftWedge_anticomm u u ω
  funext T
  have hT := congrFun h T
  simp only [Pi.zero_apply]
  linear_combination hT / 2

lemma leftWedge_add_right (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    leftWedge v (fun S => ω S + η S) = fun S => leftWedge v ω S + leftWedge v η S := by
  funext T; unfold leftWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => mul_add _ _ _

lemma leftWedge_smul_right (v : Fin n → ℂ) (c : ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge v (fun S => c * ω S) = fun S => c * leftWedge v ω S := by
  funext T; unfold leftWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma listWedge_eq_zero_of_card_ne :
    ∀ (L : List (Fin n → ℂ)) (T : Finset (Fin n)), T.card ≠ L.length → listWedge L T = 0
  | [], T, hT => by
      simp only [listWedge, extOne, List.length_nil] at hT ⊢
      rw [if_neg (Finset.card_ne_zero.mp hT).ne_empty]
  | v :: vs, T, hT => by
      simp only [listWedge, leftWedge, List.length_cons] at hT ⊢
      refine Finset.sum_eq_zero fun j hj => ?_
      have hcard : (T.erase j).card ≠ vs.length := by
        rw [Finset.card_erase_of_mem hj]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hj⟩; omega
      rw [listWedge_eq_zero_of_card_ne vs (T.erase j) hcard, mul_zero]

lemma leftWedge_extWedge (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    leftWedge v (extWedge ω η) = extWedge (leftWedge v ω) η := by
  funext U
  unfold leftWedge extWedge
  -- Expand both sides as sums over pairs `(j, S)` with `j ∈ U, S ⊆ U \ {j}` vs `S' ⊆ U, j ∈ S'`
  have hL :
      ∑ j ∈ U, v j * koszulSign U j *
        (∑ S ∈ (U.erase j).powerset, mergeSign S ((U.erase j) \ S) * ω S * η ((U.erase j) \ S)) =
      ∑ S ∈ U.powerset, ∑ j ∈ U, if j ∉ S then
        v j * koszulSign U j * mergeSign S ((U.erase j) \ S) * ω S * η ((U.erase j) \ S) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : U.powerset.filter (fun S => j ∉ S) = (U.erase j).powerset := by
      ext S; simp [Finset.subset_erase]
    rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
  have hR :
      ∑ S' ∈ U.powerset, mergeSign S' (U \ S') *
        (∑ j ∈ S', v j * koszulSign S' j * ω (S'.erase j)) * η (U \ S') =
      ∑ S' ∈ U.powerset, ∑ j ∈ U, if j ∈ S' then
        v j * mergeSign S' (U \ S') * koszulSign S' j * ω (S'.erase j) * η (U \ S') else 0 := by
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
    have hf : U.filter (fun j => j ∈ S') = S' := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hS' h, h⟩⟩
    rw [hf]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => insert j S) (fun S' => S'.erase j) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSU, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hj, Finset.mem_powerset.mp hSU⟩), Finset.mem_insert_self j S⟩
  · intro S' hS'
    rcases Finset.mem_filter.mp hS' with ⟨hS'U, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset j S').trans (Finset.mem_powerset.mp hS'U)), Finset.notMem_erase j S'⟩
  · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro S' hS'; exact Finset.insert_erase (Finset.mem_filter.mp hS').2
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSU, hjS⟩
    have hsub : S ⊆ U := Finset.mem_powerset.mp hSU
    have hsdiff : (U.erase j) \ S = U \ insert j S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    have hT : U = insert j (S ∪ (U \ insert j S)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
      by_cases hxj : x = j
      · subst hxj; simp [hj]
      · by_cases hxS : x ∈ S
        · simp [hxj, hxS, hsub hxS]
        · simp [hxj, hxS]
    have hdisjST : Disjoint S (U \ insert j S) := by
      rw [Finset.disjoint_left]; intro x hxS hxT
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_insert_of_mem hxS)
    have hsign : koszulSign U j * mergeSign S (U \ insert j S) =
        mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j := by
      have hku : koszulSign U j = koszulSign S j * koszulSign (U \ insert j S) j := by
        conv_lhs => rw [hT]
        rw [koszulSign_insert_self, koszulSign_union hdisjST]
      rw [hku, mergeSign_insert_left hjS, koszulSign_insert_self]
      ring
    rw [hsdiff, Finset.erase_insert hjS]
    calc v j * koszulSign U j * mergeSign S (U \ insert j S) * ω S * η (U \ insert j S)
        = v j * (koszulSign U j * mergeSign S (U \ insert j S)) * ω S * η (U \ insert j S) := by ring
      _ = v j * (mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j) *
            ω S * η (U \ insert j S) := by rw [hsign]
      _ = v j * mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j *
            ω S * η (U \ insert j S) := by ring

lemma extWedge_extOne_left (η : Finset (Fin n) → ℂ) : extWedge extOne η = η := by
  funext U; unfold extWedge extOne
  have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * (if S = ∅ then 1 else 0) * η (U \ S) =
      if S = ∅ then η U else 0 := fun S _ => by
    by_cases hS : S = ∅ <;> simp [hS, mergeSign_empty_left]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq', if_pos (Finset.empty_mem_powerset U)]

lemma listWedge_append_eq_extWedge :
    ∀ (L₁ L₂ : List (Fin n → ℂ)),
      listWedge (L₁ ++ L₂) = extWedge (listWedge L₁) (listWedge L₂)
  | [], L₂ => by simp [listWedge, extWedge_extOne_left]
  | v :: L₁, L₂ => by
      simp only [List.cons_append, listWedge]
      rw [listWedge_append_eq_extWedge L₁ L₂, leftWedge_extWedge]

lemma extWedge_add_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extWedge (fun S => ω₁ S + ω₂ S) η = fun U => extWedge ω₁ η U + extWedge ω₂ η U := by
  funext U; unfold extWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_add_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => η₁ S + η₂ S) = fun U => extWedge ω η₁ U + extWedge ω η₂ U := by
  funext U; unfold extWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_sub_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extWedge (fun S => ω₁ S - ω₂ S) η = fun U => extWedge ω₁ η U - extWedge ω₂ η U := by
  funext U; unfold extWedge; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_sub_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => η₁ S - η₂ S) = fun U => extWedge ω η₁ U - extWedge ω η₂ U := by
  funext U; unfold extWedge; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_smul_left (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extWedge (fun S => c * ω S) η = fun U => c * extWedge ω η U := by
  funext U; unfold extWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_smul_right (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => c * η S) = fun U => c * extWedge ω η U := by
  funext U; unfold extWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_zero_left (η : Finset (Fin n) → ℂ) : extWedge 0 η = 0 := by
  funext U; simp [extWedge]

lemma extWedge_zero_right (ω : Finset (Fin n) → ℂ) : extWedge ω 0 = 0 := by
  funext U; simp [extWedge]

lemma extWedge_assoc (ω η ζ : Finset (Fin n) → ℂ) :
    extWedge (extWedge ω η) ζ = extWedge ω (extWedge η ζ) := by
  funext U; unfold extWedge
  have hL :
      ∑ ST ∈ U.powerset, mergeSign ST (U \ ST) *
        (∑ S ∈ ST.powerset, mergeSign S (ST \ S) * ω S * η (ST \ S)) * ζ (U \ ST) =
      ∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
        mergeSign (S ∪ T) (U \ (S ∪ T)) * mergeSign S T * ω S * η T * ζ (U \ (S ∪ T)) := by
    have h1 : ∀ ST ∈ U.powerset, mergeSign ST (U \ ST) *
        (∑ S ∈ ST.powerset, mergeSign S (ST \ S) * ω S * η (ST \ S)) * ζ (U \ ST) =
        ∑ S ∈ U.powerset, if S ⊆ ST then
          mergeSign ST (U \ ST) * mergeSign S (ST \ S) * ω S * η (ST \ S) * ζ (U \ ST) else 0 := by
      intro ST hST
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
      have hf : U.powerset.filter (fun S => S ⊆ ST) = ST.powerset := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hST), h⟩⟩
      rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun ST => ST \ S) (fun T => S ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro ST hST
      rcases Finset.mem_filter.mp hST with ⟨hSTU, _⟩
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSTU) (Finset.Subset.refl S))
    · intro T hT
      have hTS : T ⊆ U \ S := Finset.mem_powerset.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hS) (hTS.trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩
    · intro ST hST; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hST).2
    · intro T hT
      have hdisj : Disjoint S T :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT)
      exact Finset.union_sdiff_cancel_left hdisj
    · intro ST hST
      have hsub : S ⊆ ST := (Finset.mem_filter.mp hST).2
      rw [Finset.union_sdiff_of_subset hsub]
  have hR :
      ∑ S ∈ U.powerset, mergeSign S (U \ S) * ω S *
        (∑ T ∈ (U \ S).powerset, mergeSign T ((U \ S) \ T) * η T * ζ ((U \ S) \ T)) =
      ∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
        mergeSign S (U \ S) * mergeSign T (U \ (S ∪ T)) * ω S * η T * ζ (U \ (S ∪ T)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hs : (U \ S) \ T = U \ (S ∪ T) := by ext x; simp; tauto
    rw [hs]; ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
  have hTU : T ⊆ U \ S := Finset.mem_powerset.mp hT
  have hdisjST : Disjoint S T := Finset.disjoint_sdiff.mono_right hTU
  have hdisjTR : Disjoint T (U \ (S ∪ T)) := by
    rw [Finset.disjoint_left]; intro x hxT hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right S hxT)
  have hUS : U \ S = T ∪ (U \ (S ∪ T)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases hxT : x ∈ T
    · have hxUS := hTU hxT; simp only [Finset.mem_sdiff] at hxUS; simp [hxT, hxUS.1, hxUS.2]
    · simp [hxT]
  have hsign : mergeSign (S ∪ T) (U \ (S ∪ T)) * mergeSign S T =
      mergeSign S (U \ S) * mergeSign T (U \ (S ∪ T)) := by
    rw [mergeSign_union_left hdisjST, hUS, mergeSign_union_right hdisjTR]; ring
  rw [hsign]

lemma extWedge_comm_homogeneous {ω η : Finset (Fin n) → ℂ} {d₁ d₂ : ℕ}
    (hω : ∀ S, S.card ≠ d₁ → ω S = 0) (hη : ∀ T, T.card ≠ d₂ → η T = 0) :
    extWedge ω η = fun U => (-1 : ℂ) ^ (d₁ * d₂) * extWedge η ω U := by
  funext U; unfold extWedge
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => U \ S) (fun T => U \ T)
    (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS))
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)) ?_
  intro S hS
  have hsub : S ⊆ U := Finset.mem_powerset.mp hS
  rw [Finset.sdiff_sdiff_eq_self hsub]
  by_cases hc1 : S.card = d₁
  · by_cases hc2 : (U \ S).card = d₂
    · have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
      have hcomm := mergeSign_comm hdisj
      rw [hc1, hc2] at hcomm
      have hms : mergeSign S (U \ S) = (-1 : ℂ) ^ (d₁ * d₂) * mergeSign (U \ S) S := by
        calc mergeSign S (U \ S)
            = mergeSign S (U \ S) * (mergeSign (U \ S) S * mergeSign (U \ S) S) := by
              rw [mergeSign_mul_self, mul_one]
          _ = (mergeSign S (U \ S) * mergeSign (U \ S) S) * mergeSign (U \ S) S := by ring
          _ = (-1 : ℂ) ^ (d₁ * d₂) * mergeSign (U \ S) S := by rw [hcomm]
      rw [hms]; ring
    · rw [hη (U \ S) hc2]; ring
  · rw [hω S hc1]; ring

lemma extWedge_extBasis (I J : Finset (Fin n)) :
    extWedge (extBasis I) (extBasis J) =
      if Disjoint I J then fun U => mergeSign I J * extBasis (I ∪ J) U else 0 := by
  funext U
  by_cases hIJ : Disjoint I J
  · simp only [hIJ, ↓reduceIte, extWedge, extBasis]
    by_cases hU : U = I ∪ J
    · subst hU
      have h0 : ∀ S ∈ (I ∪ J).powerset,
          mergeSign S ((I ∪ J) \ S) * (if S = I then 1 else 0) * (if (I ∪ J) \ S = J then 1 else 0) =
          if S = I then mergeSign I J else 0 := fun S _ => by
        by_cases hSI : S = I
        · subst hSI; simp [Finset.union_sdiff_cancel_left hIJ]
        · simp [hSI]
      rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq',
          if_pos (Finset.mem_powerset.mpr Finset.subset_union_left)]
      simp
    · simp only [hU, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun S hS => ?_
      by_cases hSI : S = I
      · subst hSI
        have hne : U \ S ≠ J := fun heq => hU (by rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)])
        simp [hne]
      · simp [hSI]
  · simp only [hIJ, ↓reduceIte, Pi.zero_apply, extWedge, extBasis]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hSI : S = I
    · subst hSI
      have hne : U \ S ≠ J := fun heq => hIJ (heq ▸ Finset.disjoint_sdiff)
      simp [hne]
    · simp [hSI]

lemma extWedge_eq_zero_of_cross_intersecting {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcross : ∀ S ∈ 𝒜, ∀ T ∈ ℬ, (S ∩ T).Nonempty)
    {ω η : Finset (Fin n) → ℂ}
    (hω : ∀ S, S ∉ 𝒜 → ω S = 0) (hη : ∀ T, T ∉ ℬ → η T = 0) :
    extWedge ω η = 0 := by
  funext U; unfold extWedge
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S ∈ 𝒜
  · by_cases hT : U \ S ∈ ℬ
    · exfalso
      obtain ⟨x, hx⟩ := hcross S hS (U \ S) hT
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxUS⟩
      exact (Finset.mem_sdiff.mp hxUS).2 hxS
    · rw [hη (U \ S) hT, mul_zero]
  · rw [hω S hS, mul_zero, zero_mul]

/-- Order-preserving `r × r` submatrix `A_{S, T}`. -/
def submat (A : Matrix (Fin n) (Fin n) ℂ) (S T : Finset (Fin n)) {r : ℕ}
    (hS : S.card = r) (hT : T.card = r) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => A (S.orderIsoOfFin hS i).1 (T.orderIsoOfFin hT j).1

private lemma orderIsoOfFin_val_congr {r₁ r₂ : ℕ} (A B : Finset (Fin n)) (hAB : A = B)
    (h1 : A.card = r₁) (h2 : B.card = r₂) (hr : r₁ = r₂) (i : Fin r₁) (j : Fin r₂) (hij : i.val = j.val) :
    (A.orderIsoOfFin h1 i).1 = (B.orderIsoOfFin h2 j).1 := by
  subst hAB; subst hr
  have : i = j := Fin.ext hij
  subst this; rfl

private lemma orderIso_fin_eq_refl {r : ℕ} (f : Fin r ≃o Fin r) : f = OrderIso.refl (Fin r) := by
  ext i
  exact le_antisymm
    (by have h := f.symm.strictMono.id_le (f i); rwa [f.symm_apply_apply] at h)
    (f.strictMono.id_le i)

private lemma card_filter_lt_orderIsoOfFin {r : ℕ} (T : Finset (Fin n)) (hT : T.card = r) (j : Fin r) :
    (T.filter (· < (T.orderIsoOfFin hT j).1)).card = j.1 := by
  set e := T.orderIsoOfFin hT
  have himg : T.filter (· < (e j).1) =
      (Finset.univ.filter (· < j)).image (fun k : Fin r => (e k).1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxT, hxlt⟩
      refine ⟨e.symm ⟨x, hxT⟩, ?_, by simp⟩
      have : e (e.symm ⟨x, hxT⟩) < e j := by rw [OrderIso.apply_symm_apply]; exact hxlt
      exact e.lt_iff_lt.mp this
    · rintro ⟨k, hk, rfl⟩; exact ⟨(e k).2, e.lt_iff_lt.mpr hk⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))]
  have hIio : Finset.univ.filter (· < j) = Finset.Iio j := by ext k; simp
  rw [hIio, Fin.card_Iio]

private lemma orderIsoOfFin_erase_eq_succAbove {r : ℕ} (T : Finset (Fin n)) (hT : T.card = r + 1)
    (j : Fin (r + 1)) (hcard : (T.erase (T.orderIsoOfFin hT j).1).card = r) (k : Fin r) :
    ((T.erase (T.orderIsoOfFin hT j).1).orderIsoOfFin hcard k).1 =
      (T.orderIsoOfFin hT (j.succAbove k)).1 := by
  set e := T.orderIsoOfFin hT
  set x := (e j).1
  set Te := T.erase x
  have hmem : ∀ m : Fin r, (e (j.succAbove m)).1 ∈ Te := fun m =>
    Finset.mem_erase.mpr ⟨fun heq => Fin.succAbove_ne j m (e.injective (Subtype.ext heq)),
      (e (j.succAbove m)).2⟩
  let emb : Fin r ↪o Te :=
    OrderEmbedding.ofStrictMono (fun m => ⟨(e (j.succAbove m)).1, hmem m⟩)
      (fun _ _ hab => e.strictMono (j.strictMono_succAbove hab))
  have hsurj : Function.Surjective emb := by
    rintro ⟨y, hy⟩
    have hyT : y ∈ T := Finset.mem_of_mem_erase hy
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    set idx : Fin (r + 1) := e.symm ⟨y, hyT⟩
    have hidx_ne : idx ≠ j := fun heq => hyne (by simpa [idx, x] using congrArg (fun t => (e t).1) heq)
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hidx_ne
    refine ⟨m, Subtype.ext ?_⟩
    show (e (j.succAbove m)).1 = y
    rw [hm]; simp [idx]
  let g : Fin r ≃o Te := RelIso.ofSurjective emb hsurj
  have hk : g.symm (Te.orderIsoOfFin hcard k) = k :=
    congrArg (fun f : Fin r ≃o Fin r => f k) (orderIso_fin_eq_refl ((Te.orderIsoOfFin hcard).trans g.symm))
  have hk' := congrArg (fun y : Te => y.1) (congrArg g hk)
  rwa [g.apply_symm_apply] at hk'

/-- The `T`-coordinate of `u₀ ∧ ... ∧ u_{r-1}` equals `det (u i (e_T j))`. -/
lemma listWedge_ofFn_eq_det :
    ∀ {r : ℕ} (u : Fin r → (Fin n → ℂ)) (T : Finset (Fin n)) (hT : T.card = r),
      listWedge (List.ofFn u) T =
        Matrix.det (fun i j : Fin r => u i (T.orderIsoOfFin hT j).1)
  | 0, u, T, hT => by
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT; subst hTe; simp [listWedge, extOne]
  | r + 1, u, T, hT => by
      rw [List.ofFn_succ]
      simp only [listWedge, leftWedge]
      rw [Matrix.det_succ_row_zero]
      set e := T.orderIsoOfFin hT
      have hsum :
          ∑ x ∈ T, u 0 x * koszulSign T x * listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase x) =
          ∑ j : Fin (r + 1),
            u 0 (e j).1 * koszulSign T (e j).1 *
              listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase (e j).1) := by
        rw [← Finset.sum_coe_sort T (fun x =>
          u 0 x * koszulSign T x * listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase x))]
        exact (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).symm
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcard_erase : (T.erase (e j).1).card = r := by
        rw [Finset.card_erase_of_mem (e j).2, hT]; omega
      have hkosz : koszulSign T (e j).1 = (-1 : ℂ) ^ (j : ℕ) := by
        unfold koszulSign; rw [card_filter_lt_orderIsoOfFin T hT j]
      rw [listWedge_ofFn_eq_det (fun i : Fin r => u i.succ) (T.erase (e j).1) hcard_erase, hkosz]
      have hsub :
          (fun i k : Fin r => u i.succ ((T.erase (e j).1).orderIsoOfFin hcard_erase k).1) =
          Matrix.submatrix (fun i k : Fin (r + 1) => u i (e k).1) Fin.succ j.succAbove := by
        ext i k; simp only [Matrix.submatrix_apply]
        rw [orderIsoOfFin_erase_eq_succAbove T hT j hcard_erase k]
      rw [hsub]; ring

/-- Antiderivation rule for `interiorProd w` on a blade `listWedge (List.ofFn v)` of length `r + 1`. -/
lemma interiorProd_listWedge_ofFn :
    ∀ {r : ℕ} (w : Fin n → ℂ) (v : Fin (r + 1) → (Fin n → ℂ)) (S : Finset (Fin n)),
      interiorProd w (listWedge (List.ofFn v)) S =
        ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j x) *
          listWedge (List.ofFn (fun l : Fin r => v (j.succAbove l))) S
  | 0, w, v, S => by
      rw [List.ofFn_succ, List.ofFn_zero, listWedge, listWedge]
      have hcar := car_identity w (v 0) extOne S
      have hint0 : interiorProd w extOne = 0 := by
        funext T; unfold interiorProd extOne
        refine Finset.sum_eq_zero fun j _ => by simp [Finset.insert_ne_empty]
      have hLw0 : leftWedge (v 0) (interiorProd w extOne) S = 0 := by
        rw [hint0]; unfold leftWedge; simp
      rw [hLw0, add_zero] at hcar
      rw [Fin.sum_univ_one]
      simpa [List.ofFn_zero, listWedge] using hcar
  | r + 1, w, v, S => by
      rw [List.ofFn_succ, listWedge]
      have hcar := car_identity w (v 0) (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ)) S
      have hih : interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ)) =
          fun T => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j.succ x) *
            listWedge (List.ofFn (fun l : Fin r => v (j.succAbove l).succ)) T := by
        funext T; exact interiorProd_listWedge_ofFn w (fun i : Fin (r + 1) => v i.succ) T
      have hLw : leftWedge (v 0) (interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ))) S =
          ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j.succ x) *
            leftWedge (v 0) (listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ)) S := by
        rw [hih]; unfold leftWedge
        have hexp : ∀ x ∈ S,
            v 0 x * koszulSign S x *
              (∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ y : Fin n, star (w y) * v j.succ y) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ) (S.erase x)) =
            ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ y : Fin n, star (w y) * v j.succ y) *
              (v 0 x * koszulSign S x * listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ) (S.erase x)) := by
          intro x _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [Fin.sum_univ_succ]
      have h0 : (-1 : ℂ) ^ ((0 : Fin (r + 2)) : ℕ) * (∑ x : Fin n, star (w x) * v 0 x) *
          listWedge (List.ofFn fun l : Fin (r + 1) => v ((0 : Fin (r + 2)).succAbove l)) S =
          (∑ x : Fin n, star (w x) * v 0 x) *
            listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ) S := by
        simp
      have hrest : ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j.succ : ℕ) * (∑ x : Fin n, star (w x) * v j.succ x) *
          listWedge (List.ofFn fun l : Fin (r + 1) => v (j.succ.succAbove l)) S =
          - leftWedge (v 0) (interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ))) S := by
        rw [hLw, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfn : List.ofFn (fun l : Fin (r + 1) => v (j.succ.succAbove l)) =
            v 0 :: List.ofFn (fun l : Fin r => v (j.succAbove l).succ) := by
          rw [List.ofFn_succ]
          refine congrArg₂ List.cons ?_ ?_
          · refine congrArg v (Fin.ext ?_)
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
          · refine congrArg List.ofFn (funext fun l => congrArg v (Fin.ext ?_))
            unfold Fin.succAbove
            split_ifs <;> simp [Fin.lt_def] at * <;> omega
        rw [hfn, listWedge, Fin.val_succ, pow_succ]
        ring
      rw [h0, hrest]
      linear_combination hcar

/-- **Universal Gram–Cauchy–Binet Identity in `Λ(ℂⁿ)`:**
`⟨u₀ ∧ ... ∧ u_{r-1}, v₀ ∧ ... ∧ v_{r-1}⟩ = det (⟨u_i, v_j⟩_{i,j})`. -/
theorem extInner_listWedge_ofFn :
    ∀ {r : ℕ} (u v : Fin r → (Fin n → ℂ)),
      extInner (listWedge (List.ofFn u)) (listWedge (List.ofFn v)) =
        Matrix.det (fun i j : Fin r => ∑ x : Fin n, star (u i x) * v j x)
  | 0, _, _ => by
      simp [listWedge, extInner, extOne]
  | r + 1, u, v => by
      rw [List.ofFn_succ, listWedge, leftWedge_adjoint, Matrix.det_succ_row_zero]
      have hint : interiorProd (u 0) (listWedge (List.ofFn v)) =
          fun S => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
            listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S := by
        funext S; exact interiorProd_listWedge_ofFn (u 0) v S
      rw [hint]
      have hlin : extInner (listWedge (List.ofFn fun i : Fin r => u i.succ))
            (fun S => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
              listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) =
          ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
            extInner (listWedge (List.ofFn fun i : Fin r => u i.succ))
              (listWedge (List.ofFn fun l : Fin r => v (j.succAbove l))) := by
        unfold extInner
        have hexp : ∀ S : Finset (Fin n),
            star (listWedge (List.ofFn fun i : Fin r => u i.succ) S) *
              (∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) =
            ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
              (star (listWedge (List.ofFn fun i : Fin r => u i.succ) S) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) := by
          intro S; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [extInner_listWedge_ofFn (fun i : Fin r => u i.succ) (fun l : Fin r => v (j.succAbove l))]
      rfl

/-- **Classical Cauchy–Binet for Gram Determinants:**
For ANY `M : Matrix (Fin n) (Fin r) ℂ`, `det (Mᴴ * M) = ∑_{|T|=r} |det (M_{T, :})|²`. -/
theorem cauchy_binet_gram_det {r : ℕ} (M : Matrix (Fin n) (Fin r) ℂ) :
    (Mᴴ * M).det =
      ∑ T : {T : Finset (Fin n) // T.card = r},
        (Complex.normSq (Matrix.det fun i j : Fin r => M (T.1.orderIsoOfFin T.2 i).1 j) : ℂ) := by
  let u : Fin r → (Fin n → ℂ) := fun j x => M x j
  have hgram : (fun i j : Fin r => ∑ x : Fin n, star (u i x) * u j x) = Mᴴ * M := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, u]
  rw [← hgram, ← extInner_listWedge_ofFn u u, extInner_self]
  unfold extNormSq
  rw [Complex.ofReal_sum]
  have hfilt : ∑ T : Finset (Fin n), (Complex.normSq (listWedge (List.ofFn u) T) : ℂ) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r),
        (Complex.normSq (listWedge (List.ofFn u) T) : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
    have hne : T.card ≠ (List.ofFn u).length := by
      simp only [List.length_ofFn]; exact fun h => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩)
    simp [listWedge_eq_zero_of_card_ne _ T hne]
  rw [hfilt, ← Finset.sum_coe_sort (Finset.univ.filter (fun T : Finset (Fin n) => T.card = r))
    (fun T => (Complex.normSq (listWedge (List.ofFn u) T) : ℂ))]
  let eF : {T : Finset (Fin n) // T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r)} ≃
      {T : Finset (Fin n) // T.card = r} :=
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eF _ _ fun x => ?_
  have hcard : x.1.card = r := (Finset.mem_filter.mp x.2).2
  dsimp only [eF, Equiv.coe_fn_mk]
  rw [listWedge_ofFn_eq_det u x.1 hcard]
  have htr : (fun i j : Fin r => u i (x.1.orderIsoOfFin hcard j).1) =
      (fun i j : Fin r => M (x.1.orderIsoOfFin hcard i).1 j)ᵀ := rfl
  rw [htr, Matrix.det_transpose]

/-- Projection-DPP minor identity: for `V : n × r`, `P = V * Vᴴ`, `det(P_{T, T}) = |listWedge V T|²`. -/
lemma det_submat_proj_eq_normSq_listWedge {r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ)
    (T : Finset (Fin n)) (hT : T.card = r) :
    (submat (V * Vᴴ) T T hT hT).det =
      (Complex.normSq (listWedge (List.ofFn fun j i => V i j) T) : ℂ) := by
  let VT : Matrix (Fin r) (Fin r) ℂ := fun i j => V (T.orderIsoOfFin hT i).1 j
  have hsub : submat (V * Vᴴ) T T hT hT = VT * VTᴴ := by
    ext i j; simp [submat, VT, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
      listWedge_ofFn_eq_det _ T hT]
  have htr : (fun i j : Fin r => V (T.orderIsoOfFin hT j).1 i) = VTᵀ := rfl
  rw [htr, Matrix.det_transpose]

/-- Unitary exterior basis map `extMap Q`: sends `e_T` to `listWedge (cols_T Q)`. -/
def colsList (Q : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) : List (Fin n → ℂ) :=
  List.ofFn fun j : Fin T.card => fun i => Q i (T.orderIsoOfFin rfl j).1

def extMap (Q : Matrix (Fin n) (Fin n) ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ T : Finset (Fin n), ω T * listWedge (colsList Q T) S

lemma extMap_extBasis (Q : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) :
    extMap Q (extBasis T) = listWedge (colsList Q T) := by
  funext S; unfold extMap extBasis
  simp [ite_mul, one_mul, zero_mul]

lemma extMap_add (Q : Matrix (Fin n) (Fin n) ℂ) (ω η : Finset (Fin n) → ℂ) :
    extMap Q (fun S => ω S + η S) = fun S => extMap Q ω S + extMap Q η S := by
  funext S; unfold extMap; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => add_mul _ _ _

lemma extMap_sub (Q : Matrix (Fin n) (Fin n) ℂ) (ω η : Finset (Fin n) → ℂ) :
    extMap Q (fun S => ω S - η S) = fun S => extMap Q ω S - extMap Q η S := by
  funext S; unfold extMap; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => sub_mul _ _ _

lemma extInner_listWedge_colsList {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (S T : Finset (Fin n)) :
    extInner (listWedge (colsList Q S)) (listWedge (colsList Q T)) = if S = T then 1 else 0 := by
  have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  by_cases hcard : S.card = T.card
  · let u : Fin S.card → (Fin n → ℂ) := fun j i => Q i (S.orderIsoOfFin rfl j).1
    let v : Fin S.card → (Fin n → ℂ) := fun j i => Q i (T.orderIsoOfFin hcard.symm j).1
    have hT_eq : colsList Q T = List.ofFn v := by
      unfold colsList
      refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, v]
      funext x
      exact congrArg (Q x) (orderIsoOfFin_val_congr T T rfl rfl hcard.symm hcard.symm
        ⟨i, by simp at hi1; exact hi1⟩ ⟨i, by simp at hi2; exact hi2⟩ rfl)
    rw [colsList, hT_eq, extInner_listWedge_ofFn u v]
    have hentry : (fun a b : Fin S.card => ∑ x : Fin n, star (u a x) * v b x) =
        fun a b => if (S.orderIsoOfFin rfl a).1 = (T.orderIsoOfFin hcard.symm b).1 then 1 else 0 := by
      ext a b
      have h := congrFun (congrFun hQ' (S.orderIsoOfFin rfl a).1) (T.orderIsoOfFin hcard.symm b).1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, u, v] using h
    rw [hentry]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte, Subtype.val_inj, OrderIso.apply_eq_iff_eq]
      have h1 : (fun a b : Fin S.card => if a = b then (1 : ℂ) else 0) =
          (1 : Matrix (Fin S.card) (Fin S.card) ℂ) := by
        ext a b; simp [Matrix.one_apply]
      rw [h1, Matrix.det_one]
    · simp only [hST, ↓reduceIte]
      have hex : ∃ a : Fin S.card, (S.orderIsoOfFin rfl a).1 ∉ T := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ T := fun x hx => by
          have := hall ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)
          simpa using this
        exact hST (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
      obtain ⟨a, ha⟩ := hex
      refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
      have hne : (S.orderIsoOfFin rfl a).1 ≠ (T.orderIsoOfFin hcard.symm b).1 :=
        fun h => ha (h ▸ (T.orderIsoOfFin hcard.symm b).2)
      exact if_neg hne
  · have hne : S ≠ T := fun h => hcard (congrArg Finset.card h)
    simp only [hne, ↓reduceIte]
    unfold extInner
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U.card = S.card
    · have hUT : U.card ≠ (colsList Q T).length := by simp [colsList, hU, hcard]
      rw [listWedge_eq_zero_of_card_ne _ U hUT, mul_zero]
    · have hUS : U.card ≠ (colsList Q S).length := by simp [colsList, hU]
      rw [listWedge_eq_zero_of_card_ne _ U hUS, star_zero, zero_mul]

lemma extInner_extMap {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω η : Finset (Fin n) → ℂ) :
    extInner (extMap Q ω) (extMap Q η) = extInner ω η := by
  unfold extInner extMap
  have hL : ∀ U : Finset (Fin n),
      star (∑ S : Finset (Fin n), ω S * listWedge (colsList Q S) U) *
        (∑ T : Finset (Fin n), η T * listWedge (colsList Q T) U) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        star (ω S) * η T * (star (listWedge (colsList Q S) U) * listWedge (colsList Q T) U) := by
    intro U; rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by rw [star_mul']; ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin n),
      ∑ U : Finset (Fin n),
        star (ω S) * η T * (star (listWedge (colsList Q S) U) * listWedge (colsList Q T) U) =
      star (ω S) * η T * extInner (listWedge (colsList Q S)) (listWedge (colsList Q T)) :=
    fun T => (Finset.mul_sum _ _ _).symm
  simp_rw [hinner, extInner_listWedge_colsList hQ]
  simp

lemma extNormSq_extMap {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω : Finset (Fin n) → ℂ) :
    extNormSq (extMap Q ω) = extNormSq ω := by
  apply Complex.ofReal_injective
  rw [← extInner_self, ← extInner_self, extInner_extMap hQ]

lemma extMap_conjTranspose_inv {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω : Finset (Fin n) → ℂ) :
    extMap Q (extMap Qᴴ ω) = ω := by
  have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  have hadj : ∀ S T : Finset (Fin n),
      listWedge (colsList Qᴴ S) T = star (listWedge (colsList Q T) S) := by
    intro S T
    by_cases hcard : T.card = S.card
    · rw [colsList, colsList, listWedge_ofFn_eq_det _ T hcard, listWedge_ofFn_eq_det _ S hcard.symm]
      rw [← Matrix.det_conjTranspose]
      let eC : Fin S.card ≃ Fin T.card := finCongr hcard.symm
      rw [← Matrix.det_reindex_self eC (fun i j : Fin S.card => Qᴴ (T.orderIsoOfFin hcard j).1 (S.orderIsoOfFin rfl i).1)]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, eC,
        finCongr_symm, finCongr_apply]
      have h1 : (T.orderIsoOfFin hcard (Fin.cast hcard j)).1 = (T.orderIsoOfFin rfl j).1 :=
        orderIsoOfFin_val_congr T T rfl hcard rfl hcard.symm _ _ rfl
      have h2 : (S.orderIsoOfFin rfl (Fin.cast hcard i)).1 = (S.orderIsoOfFin hcard.symm i).1 :=
        orderIsoOfFin_val_congr S S rfl rfl hcard.symm hcard.symm _ _ rfl
      rw [h1, h2]
    · have h1 : T.card ≠ (colsList Qᴴ S).length := by simp [colsList, hcard]
      have h2 : S.card ≠ (colsList Q T).length := by simp [colsList, Ne.symm hcard]
      rw [listWedge_eq_zero_of_card_ne _ T h1, listWedge_eq_zero_of_card_ne _ S h2, star_zero]
  funext U
  have h1 : extMap Q (extMap Qᴴ ω) U = extInner (extBasis U) (extMap Q (extMap Qᴴ ω)) := by
    unfold extInner extBasis; simp
  rw [h1]
  have h2 : extBasis U = extMap Q (listWedge (colsList Qᴴ U)) := by
    -- Wait: check `extInner (extBasis U) (extMap Q η) = extInner (extMap Qᴴ (extBasis U)) η`!
    funext V
    unfold extMap extBasis
    have hsum : ∑ T : Finset (Fin n), listWedge (colsList Qᴴ U) T * listWedge (colsList Q T) V =
        ∑ T : Finset (Fin n), star (listWedge (colsList Q T) U) * listWedge (colsList Q T) V :=
      Finset.sum_congr rfl fun T _ => by rw [hadj]
    rw [hsum]
    -- Apply `extInner_listWedge_colsList` to `Qᴴ`!
    have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
    have h3 := extInner_listWedge_colsList hQh U V
    unfold extInner at h3
    have h4 : ∑ T : Finset (Fin n), star (listWedge (colsList Qᴴ U) T) * listWedge (colsList Qᴴ V) T =
        ∑ T : Finset (Fin n), listWedge (colsList Q T) U * star (listWedge (colsList Q T) V) :=
      Finset.sum_congr rfl fun T _ => by rw [hadj, hadj, star_star]
    rw [h4] at h3
    have h3s := congrArg star h3
    rw [star_sum] at h3s
    have h5 : ∑ T : Finset (Fin n), star (listWedge (colsList Q T) U * star (listWedge (colsList Q T) V)) =
        ∑ T : Finset (Fin n), star (listWedge (colsList Q T) U) * listWedge (colsList Q T) V :=
      Finset.sum_congr rfl fun T _ => by rw [star_mul', star_star, mul_comm]
    rw [h5] at h3s
    rw [h3s]
    by_cases hVU : V = U
    · simp [hVU]
    · simp [hVU, Ne.symm hVU]
  rw [h2, extInner_extMap hQ]
  unfold extInner extMap
  have hswap :
      ∑ T : Finset (Fin n), star (listWedge (colsList Qᴴ U) T) *
        (∑ S : Finset (Fin n), ω S * listWedge (colsList Qᴴ S) T) =
      ∑ S : Finset (Fin n), ω S *
        extInner (listWedge (colsList Qᴴ U)) (listWedge (colsList Qᴴ S)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold extInner; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hswap]
  have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
  simp_rw [extInner_listWedge_colsList hQh]
  simp

private lemma orderIsoOfFin_zero_eq_min' (A : Finset (Fin n)) (hne : A.Nonempty) :
    (A.orderIsoOfFin rfl ⟨0, Finset.card_pos.mpr hne⟩).1 = A.min' hne := by
  set e := A.orderIsoOfFin rfl
  apply le_antisymm
  · set j := e.symm ⟨A.min' hne, Finset.min'_mem A hne⟩
    have hle : (⟨0, Finset.card_pos.mpr hne⟩ : Fin A.card) ≤ j := Nat.zero_le j.val
    have hm : e ⟨0, Finset.card_pos.mpr hne⟩ ≤ e j := e.monotone hle
    have hej : (e j).1 = A.min' hne := congrArg Subtype.val (e.apply_symm_apply _)
    exact le_trans hm (le_of_eq hej)
  · exact Finset.min'_le A _ (e ⟨0, Finset.card_pos.mpr hne⟩).2

private lemma colsList_cons_min (Q : Matrix (Fin n) (Fin n) ℂ) (A : Finset (Fin n)) (hne : A.Nonempty) :
    colsList Q A = (fun i => Q i (A.min' hne)) :: colsList Q (A.erase (A.min' hne)) := by
  set m := A.min' hne
  have hm : m ∈ A := Finset.min'_mem A hne
  have hcard : A.card = (A.erase m).card + 1 := by
    have := Finset.card_erase_of_mem hm
    have hpos : 0 < A.card := Finset.card_pos.mpr hne
    omega
  refine List.ext_getElem (by simp [colsList, hcard]) fun idx hi1 hi2 => ?_
  cases idx with
  | zero =>
    simp only [colsList, List.getElem_ofFn, List.getElem_cons_zero]
    funext i; congr 1
    exact orderIsoOfFin_zero_eq_min' A hne
  | succ k =>
    simp only [colsList, List.getElem_ofFn, List.getElem_cons_succ]
    funext i; congr 1
    have hk : k < (A.erase m).card := by simp [colsList] at hi2; exact hi2
    have h0eq : (A.orderIsoOfFin hcard 0).1 = m := by
      have hsame := orderIsoOfFin_val_congr A A rfl hcard rfl hcard.symm
        0 ⟨0, Finset.card_pos.mpr hne⟩ rfl
      rw [hsame, orderIsoOfFin_zero_eq_min' A hne]
    have her := orderIsoOfFin_erase_eq_succAbove A hcard 0
      (by rw [h0eq]) ⟨k, hk⟩
    have hL := orderIsoOfFin_val_congr A A rfl rfl hcard hcard
      ⟨k + 1, by simp [colsList] at hi1; exact hi1⟩
      ((0 : Fin ((A.erase m).card + 1)).succAbove ⟨k, hk⟩) (by simp [Fin.succAbove])
    have hR := orderIsoOfFin_val_congr (A.erase (A.orderIsoOfFin hcard 0).1) (A.erase m)
      (by rw [h0eq]) (by rw [h0eq]) rfl rfl ⟨k, hk⟩ ⟨k, hk⟩ rfl
    rw [hL, ← her, hR]

private lemma leftWedge_col_colsList (Q : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (d : ℕ) (A : Finset (Fin n)), A.card = d → ∀ (a : Fin n),
      leftWedge (fun i => Q i a) (listWedge (colsList Q A)) =
        if a ∈ A then 0 else fun U => koszulSign A a * listWedge (colsList Q (insert a A)) U := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A hAd a
    by_cases hne : A.Nonempty
    · set m := A.min' hne
      have hmA : m ∈ A := Finset.min'_mem A hne
      set A' := A.erase m
      have hA'_lt : A'.card < d := by
        rw [← hAd, Finset.card_erase_of_mem hmA]
        exact Nat.sub_lt (Finset.card_pos.mpr hne) (by norm_num)
      have hcolsA : colsList Q A = (fun i => Q i m) :: colsList Q A' := colsList_cons_min Q A hne
      rw [hcolsA, listWedge]
      rcases lt_trichotomy a m with hlt | rfl | hgt
      · -- `a < m`: `a ∉ A`, `koszulSign A a = 1`, `a` is min of `insert a A`
        have haA : a ∉ A := fun h => not_le_of_gt hlt (Finset.min'_le A a h)
        rw [if_neg haA]
        have hks : koszulSign A a = 1 := by
          unfold koszulSign
          have hfe : A.filter (· < a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx; exact not_lt_of_ge (le_trans (le_of_lt hlt) (Finset.min'_le A x hx))
          simp [hfe]
        have hneI : (insert a A).Nonempty := Finset.insert_nonempty a A
        have hminI : (insert a A).min' hneI = a := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_self a A)
          · rw [Finset.le_min'_iff]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · exact le_refl x
            · exact le_trans (le_of_lt hlt) (Finset.min'_le A x hxA)
        have hcolsI : colsList Q (insert a A) = (fun i => Q i a) :: colsList Q A := by
          have h1 := colsList_cons_min Q (insert a A) hneI
          rw [hminI, Finset.erase_insert haA] at h1
          exact h1
        rw [hcolsI, hks, listWedge, hcolsA, listWedge]
        funext U; simp
      · -- `a = m`: `leftWedge_self` gives `0`
        rw [if_pos hmA]
        exact leftWedge_self (fun i => Q i m) (listWedge (colsList Q A'))
      · -- `m < a`: anticommute past `m` and apply IH on `A'`
        rw [leftWedge_anticomm]
        have hih := ih A'.card hA'_lt A' rfl a
        by_cases haA' : a ∈ A'
        · have haA : a ∈ A := Finset.mem_of_mem_erase haA'
          rw [if_pos haA'] at hih
          rw [if_pos haA, hih]
          funext U; simp [leftWedge]
        · have haA : a ∉ A := fun h => haA' (Finset.mem_erase.mpr ⟨ne_of_gt hgt, h⟩)
          rw [if_neg haA'] at hih
          rw [if_neg haA, hih, leftWedge_smul_right]
          have hneI : (insert a A).Nonempty := Finset.insert_nonempty a A
          have hminI : (insert a A).min' hneI = m := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hmA)
            · rw [Finset.le_min'_iff]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact le_of_lt hgt
              · exact Finset.min'_le A x hxA
          have herI : (insert a A).erase m = insert a A' :=
            Finset.erase_insert_of_ne (ne_of_gt hgt)
          have hcolsI : colsList Q (insert a A) = (fun i => Q i m) :: colsList Q (insert a A') := by
            have h1 := colsList_cons_min Q (insert a A) hneI
            rw [hminI, herI] at h1
            exact h1
          have hks : -koszulSign A' a = koszulSign A a := by
            have h1 := koszulSign_insert_of_lt (S := A') (Finset.notMem_erase m A) hgt
            rw [Finset.insert_erase hmA] at h1
            linear_combination -h1
          rw [hcolsI, listWedge]
          funext U; rw [← hks]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.notMem_empty, ↓reduceIte, koszulSign, Finset.filter_empty, Finset.card_empty,
        pow_zero, one_mul]
      have hins : insert a (∅ : Finset (Fin n)) = {a} := rfl
      have h0 : colsList Q ∅ = [] := by simp [colsList]
      have h1 : colsList Q {a} = [fun i => Q i a] := by
        refine List.ext_getElem (by simp [colsList]) fun idx hi1 hi2 => ?_
        have hidx : idx = 0 := by simp [colsList] at hi1; omega
        subst hidx
        simp only [colsList, List.getElem_ofFn, List.getElem_singleton]
        funext i; congr 1
        have hmem := (({a} : Finset (Fin n)).orderIsoOfFin rfl ⟨0, by simp⟩).2
        exact Finset.mem_singleton.mp hmem
      rw [hins, h0, h1]; rfl

/-- Helper: `listWedge` of merged sorted columns equals `mergeSign S T • listWedge (colsList (S ∪ T))`. -/
lemma extWedge_listWedge_colsList (Q : Matrix (Fin n) (Fin n) ℂ) (S T : Finset (Fin n)) :
    extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) =
      if Disjoint S T then fun U => mergeSign S T * listWedge (colsList Q (S ∪ T)) U else 0 := by
  have hgen : ∀ (d : ℕ) (S : Finset (Fin n)), S.card = d →
      extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) =
        if Disjoint S T then fun U => mergeSign S T * listWedge (colsList Q (S ∪ T)) U else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S hSd
      by_cases hne : S.Nonempty
      · set m := S.min' hne
        have hmS : m ∈ S := Finset.min'_mem S hne
        set S' := S.erase m
        have hS'_lt : S'.card < d := by
          rw [← hSd, Finset.card_erase_of_mem hmS]
          exact Nat.sub_lt (Finset.card_pos.mpr hne) (by norm_num)
        have hcolsS : colsList Q S = (fun i => Q i m) :: colsList Q S' := colsList_cons_min Q S hne
        rw [hcolsS, listWedge, ← leftWedge_extWedge]
        rw [ih S'.card hS'_lt S' rfl]
        by_cases hdisj' : Disjoint S' T
        · rw [if_pos hdisj', leftWedge_smul_right,
              leftWedge_col_colsList Q (S' ∪ T).card (S' ∪ T) rfl m]
          by_cases hmU : m ∈ S' ∪ T
          · have hmT : m ∈ T := (Finset.mem_union.mp hmU).resolve_left (Finset.notMem_erase m S)
            have hndisj : ¬ Disjoint S T := fun h => Finset.disjoint_left.mp h hmS hmT
            rw [if_pos hmU, if_neg hndisj]
            funext U; simp
          · have hmT : m ∉ T := fun h => hmU (Finset.mem_union_right S' h)
            have hdisj : Disjoint S T := by
              rw [← Finset.insert_erase hmS, Finset.disjoint_insert_left]
              exact ⟨hmT, hdisj'⟩
            rw [if_neg hmU, if_pos hdisj]
            have hun : insert m (S' ∪ T) = S ∪ T := by
              rw [← Finset.insert_union, Finset.insert_erase hmS]
            have hksS' : koszulSign S' m = 1 := by
              unfold koszulSign
              have hfe : S'.filter (· < m) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x hx; exact not_lt_of_ge (Finset.min'_le S x (Finset.mem_of_mem_erase hx))
              simp [hfe]
            have hms : mergeSign S' T * koszulSign (S' ∪ T) m = mergeSign S T := by
              rw [koszulSign_union hdisj', hksS', one_mul, mul_comm,
                  ← mergeSign_insert_left (Finset.notMem_erase m S), Finset.insert_erase hmS]
            rw [hun]; funext U; rw [← hms]; ring
        · have hndisj : ¬ Disjoint S T := fun h => hdisj' (h.mono_left (Finset.erase_subset m S))
          rw [if_neg hdisj', if_neg hndisj]
          funext U; simp [leftWedge]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        have h0 : colsList Q ∅ = [] := by simp [colsList]
        rw [h0, listWedge, extWedge_extOne_left]
        simp [mergeSign_empty_left]
  exact hgen S.card S rfl

lemma extMap_extWedge {Q : Matrix (Fin n) (Fin n) ℂ} (_hQ : Q * Qᴴ = 1)
    (ω η : Finset (Fin n) → ℂ) :
    extMap Q (extWedge ω η) = extWedge (extMap Q ω) (extMap Q η) := by
  have h1 : extWedge (extMap Q ω) (extMap Q η) =
      fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        ω S * η T * extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) U := by
    funext U; unfold extWedge extMap
    have hexp : ∀ A ∈ U.powerset,
        mergeSign A (U \ A) * (∑ S, ω S * listWedge (colsList Q S) A) *
          (∑ T, η T * listWedge (colsList Q T) (U \ A)) =
        ∑ S, ∑ T, ω S * η T *
          (mergeSign A (U \ A) * listWedge (colsList Q S) A * listWedge (colsList Q T) (U \ A)) := by
      intro A _
      have h1 : mergeSign A (U \ A) * (∑ S : Finset (Fin n), ω S * listWedge (colsList Q S) A) =
          ∑ S : Finset (Fin n), mergeSign A (U \ A) * (ω S * listWedge (colsList Q S) A) :=
        Finset.mul_sum _ _ _
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  funext U
  simp_rw [extWedge_listWedge_colsList Q]
  unfold extMap extWedge
  have hR : ∑ W : Finset (Fin n),
      (∑ S ∈ W.powerset, mergeSign S (W \ S) * ω S * η (W \ S)) * listWedge (colsList Q W) U =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        if Disjoint S T then ω S * η T * (mergeSign S T * listWedge (colsList Q (S ∪ T)) U) else 0 := by
    have hsplit : ∀ W : Finset (Fin n),
        (∑ S ∈ W.powerset, mergeSign S (W \ S) * ω S * η (W \ S)) * listWedge (colsList Q W) U =
        ∑ S : Finset (Fin n), if S ⊆ W then
          ω S * η (W \ S) * (mergeSign S (W \ S) * listWedge (colsList Q W) U) else 0 := by
      intro W; rw [Finset.sum_mul, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ W) = W.powerset := by
        ext S; simp
      rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun W => W \ S) (fun T => S ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro W _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩
    · intro T hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro W hW; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2
    · intro T hT; exact Finset.union_sdiff_cancel_left (Finset.mem_filter.mp hT).2
    · intro W hW; rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2]
  rw [hR]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
    by_cases h : Disjoint S T <;> simp [h]

end ExteriorAlgebra

/-! ### Section 2: Theorem 1 — Universal $m$-Way Pairwise Cross-Intersecting Projection-DPP -/

section Theorem1

variable {n : ℕ}

/-- Core inductive step in the `f`-basis (`ξ_A = e_I`, `ξ_B = e_J`, `I ∩ J = ∅`). -/
lemma dpp_inductive_step_basis {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    {pA rA pB rB : Finset (Fin n) → ℂ} {α β : ℝ}
    (hpA_deg : ∀ S, S.card ≠ I.card → pA S = 0)
    (hpB_deg : ∀ T, T.card ≠ J.card → pB T = 0)
    (hsumA : ∀ S, pA S + rA S = extBasis I S)
    (hsumB : ∀ T, pB T + rB T = extBasis J T)
    (hα_eq : extInner pA (extBasis I) = (α : ℂ))
    (hβ_eq : extInner pB (extBasis J) = (β : ℂ))
    (hrA_le : extNormSq rA ≤ 1 - α)
    (hrB_le : extNormSq rB ≤ 1 - β)
    (hcross : extWedge pA pB = 0) :
    let ξAB := extWedge (extBasis I) (extBasis J)
    let rAB := extWedge rA rB
    let pAB := fun U => ξAB U - rAB U
    extInner pAB ξAB = ((α + β : ℝ) : ℂ) ∧ extNormSq rAB ≤ 1 - (α + β) := by
  intro ξAB rAB pAB
  have hξAB : ξAB = fun U => mergeSign I J * extBasis (I ∪ J) U := by
    dsimp only [ξAB]; rw [extWedge_extBasis, if_pos hIJ]
  have hpA_I : pA I = (α : ℂ) := by
    have h1 : extInner pA (extBasis I) = star (pA I) := by
      unfold extInner extBasis; simp
    rw [h1] at hα_eq
    have h2 := congrArg star hα_eq
    simpa [Complex.star_def, Complex.conj_ofReal] using h2
  have hpB_J : pB J = (β : ℂ) := by
    have h1 : extInner pB (extBasis J) = star (pB J) := by
      unfold extInner extBasis; simp
    rw [h1] at hβ_eq
    have h2 := congrArg star hβ_eq
    simpa [Complex.star_def, Complex.conj_ofReal] using h2
  -- Decompose `pA = α e_I + ωA`, `pB = β e_J + ωB` with `ωA I = 0`, `ωB J = 0`
  let ωA : Finset (Fin n) → ℂ := fun S => pA S - (α : ℂ) * extBasis I S
  let ωB : Finset (Fin n) → ℂ := fun T => pB T - (β : ℂ) * extBasis J T
  have hωA_I : ωA I = 0 := by simp [ωA, hpA_I, extBasis]
  have hωB_J : ωB J = 0 := by simp [ωB, hpB_J, extBasis]
  have hrA_eq : ∀ S, rA S = ((1 - α : ℝ) : ℂ) * extBasis I S - ωA S := fun S => by
    have h := hsumA S; dsimp only [ωA]; push_cast; linear_combination h
  have hrB_eq : ∀ T, rB T = ((1 - β : ℝ) : ℂ) * extBasis J T - ωB T := fun T => by
    have h := hsumB T; dsimp only [ωB]; push_cast; linear_combination h
  have hωA_norm : extNormSq ωA ≤ α * (1 - α) := by
    have hrA_n : extNormSq rA = (1 - α) ^ 2 + extNormSq ωA := by
      have hsplit : ∀ S, Complex.normSq (rA S) =
          (if S = I then (1 - α) ^ 2 else 0) + Complex.normSq (ωA S) := fun S => by
        rw [hrA_eq S]
        by_cases hSI : S = I
        · subst hSI
          simp only [extBasis, ↓reduceIte, mul_one, hωA_I, sub_zero, Complex.normSq_ofReal, sq,
            Complex.normSq_zero, add_zero]
        · simp [extBasis, hSI]
      unfold extNormSq; simp_rw [hsplit, Finset.sum_add_distrib]; simp
    nlinarith
  have hωB_norm : extNormSq ωB ≤ β * (1 - β) := by
    have hrB_n : extNormSq rB = (1 - β) ^ 2 + extNormSq ωB := by
      have hsplit : ∀ T, Complex.normSq (rB T) =
          (if T = J then (1 - β) ^ 2 else 0) + Complex.normSq (ωB T) := fun T => by
        rw [hrB_eq T]
        by_cases hTJ : T = J
        · subst hTJ
          simp only [extBasis, ↓reduceIte, mul_one, hωB_J, sub_zero, Complex.normSq_ofReal, sq,
            Complex.normSq_zero, add_zero]
        · simp [extBasis, hTJ]
      unfold extNormSq; simp_rw [hsplit, Finset.sum_add_distrib]; simp
    nlinarith
  -- Split `ωA, ωB` into hit (`⊆ I ∪ J`) and miss (`¬ ⊆ I ∪ J`)
  let hitSet : Finset (Finset (Fin n)) := (I ∪ J).powerset
  let ωAh : Finset (Fin n) → ℂ := restrictSet hitSet ωA
  let ωAm : Finset (Fin n) → ℂ := fun S => ωA S - ωAh S
  let ωBh : Finset (Fin n) → ℂ := restrictSet hitSet ωB
  let ωBm : Finset (Fin n) → ℂ := fun T => ωB T - ωBh T
  have hωA_pyth : extNormSq ωA = extNormSq ωAh + extNormSq ωAm := by
    unfold extNormSq; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by
      by_cases hS : S ∈ hitSet <;> simp [ωAh, ωAm, restrictSet, hS]
  have hωB_pyth : extNormSq ωB = extNormSq ωBh + extNormSq ωBm := by
    unfold extNormSq; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by
      by_cases hT : T ∈ hitSet <;> simp [ωBh, ωBm, restrictSet, hT]
  -- Key identity: `rAB = (1 - α - β) ξAB - extWedge (e_I) ωBm - extWedge ωAm (e_J)`!
  have hωAh_J : extWedge ωAh (extBasis J) = 0 := by
    funext U; unfold extWedge extBasis
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hSJ : U \ S = J
    · by_cases hSh : S ∈ hitSet
      · by_cases hSI : S = I
        · subst hSI; simp [ωAh, restrictSet, hωA_I]
        · -- `S ⊆ I ∪ J`, `S.card = I.card` or `ωA S = 0`; if `S ⊆ I ∪ J` and `S` disjoint from `J` then `S ⊆ I`, so `S = I`!
          by_cases hcard : S.card = I.card
          · exfalso
            have hdisjSJ : Disjoint S J := hSJ ▸ Finset.disjoint_sdiff
            have hsubI : S ⊆ I := by
              intro x hx
              have hxIJ := Finset.mem_powerset.mp hSh hx
              rcases Finset.mem_union.mp hxIJ with hxI | hxJ
              · exact hxI
              · exact absurd hxJ (Finset.disjoint_left.mp hdisjSJ hx)
            exact hSI (Finset.eq_of_subset_of_card_le hsubI (le_of_eq hcard.symm))
          · have h0 : ωA S = 0 := by simp [ωA, hpA_deg S hcard, extBasis, hSI]
            simp [ωAh, restrictSet, h0]
      · simp [ωAh, restrictSet, hSh]
    · simp [hSJ]
  have hI_ωBh : extWedge (extBasis I) ωBh = 0 := by
    funext U; unfold extWedge extBasis
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hSI : S = I
    · subst hSI
      set T := U \ S
      by_cases hTh : T ∈ hitSet
      · by_cases hTJ : T = J
        · rw [hTJ]; simp [ωBh, restrictSet, hωB_J]
        · by_cases hcard : T.card = J.card
          · exfalso
            have hdisjIT : Disjoint S T := Finset.disjoint_sdiff
            have hsubJ : T ⊆ J := by
              intro x hx
              have hxIJ := Finset.mem_powerset.mp hTh hx
              rcases Finset.mem_union.mp hxIJ with hxI | hxJ
              · exact absurd hx (Finset.disjoint_left.mp hdisjIT hxI)
              · exact hxJ
            exact hTJ (Finset.eq_of_subset_of_card_le hsubJ (le_of_eq hcard.symm))
          · have h0 : ωB T = 0 := by simp [ωB, hpB_deg T hcard, extBasis, hTJ]
            simp [ωBh, restrictSet, h0]
      · simp [ωBh, restrictSet, hTh]
    · simp [hSI]
  have hrAB_decomp : ∀ U, rAB U =
      ((1 - α - β : ℝ) : ℂ) * ξAB U - extWedge (extBasis I) ωBm U - extWedge ωAm (extBasis J) U := by
    -- `rA ∧ rB = (e_I - pA) ∧ (e_J - pB) = ξAB - e_I ∧ pB - pA ∧ e_J + 0`!
    have h1 : rAB = fun U => ξAB U - extWedge (extBasis I) pB U - extWedge pA (extBasis J) U := by
      have hrA' : rA = fun S => extBasis I S - pA S := funext fun S => by linear_combination hsumA S
      have hrB' : rB = fun T => extBasis J T - pB T := funext fun T => by linear_combination hsumB T
      dsimp only [rAB]
      rw [hrA', hrB', extWedge_sub_left, extWedge_sub_right, extWedge_sub_right, hcross]
      funext U; simp [ξAB]
    have hpA_w : pA = fun S => (α : ℂ) * extBasis I S + ωAh S + ωAm S :=
      funext fun S => by dsimp only [ωA, ωAm]; ring
    have hpB_w : pB = fun T => (β : ℂ) * extBasis J T + ωBh T + ωBm T :=
      funext fun T => by dsimp only [ωB, ωBm]; ring
    intro U
    rw [h1, hpA_w, hpB_w]
    dsimp only
    have he1 : extWedge (extBasis I) (fun T => (β : ℂ) * extBasis J T + ωBh T + ωBm T) U =
        (β : ℂ) * ξAB U + extWedge (extBasis I) ωBm U := by
      rw [extWedge_add_right, extWedge_add_right, extWedge_smul_right, hI_ωBh]
      simp [ξAB]
    have he2 : extWedge (fun S => (α : ℂ) * extBasis I S + ωAh S + ωAm S) (extBasis J) U =
        (α : ℂ) * ξAB U + extWedge ωAm (extBasis J) U := by
      rw [extWedge_add_left, extWedge_add_left, extWedge_smul_left, hωAh_J]
      simp [ξAB]
    rw [he1, he2]; push_cast; ring
  -- Evaluate the three pieces explicitly on any `U` to get disjoint supports and exact norms!
  have hI_ωBm_val : ∀ U, extWedge (extBasis I) ωBm U =
      if I ⊆ U then mergeSign I (U \ I) * ωBm (U \ I) else 0 := by
    intro U; unfold extWedge extBasis
    have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * (if S = I then 1 else 0) * ωBm (U \ S) =
        if S = I then mergeSign I (U \ I) * ωBm (U \ I) else 0 := fun S _ => by
      by_cases hSI : S = I <;> simp [hSI]
    rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
    by_cases hIU : I ⊆ U <;> simp [hIU]
  have hωAm_J_val : ∀ U, extWedge ωAm (extBasis J) U =
      if J ⊆ U then mergeSign (U \ J) J * ωAm (U \ J) else 0 := by
    intro U; unfold extWedge extBasis
    have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * ωAm S * (if U \ S = J then 1 else 0) =
        if S = U \ J ∧ J ⊆ U then mergeSign (U \ J) J * ωAm (U \ J) else 0 := fun S hS => by
      by_cases h1 : U \ S = J
      · have hJU : J ⊆ U := h1 ▸ Finset.sdiff_subset
        have hSU : S = U \ J := by rw [← h1, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)]
        simp [hJU, hSU]
      · have h2 : ¬ (S = U \ J ∧ J ⊆ U) := fun ⟨hSJ, hJU⟩ =>
          h1 (by rw [hSJ, Finset.sdiff_sdiff_eq_self hJU])
        simp [h1, h2]
    rw [Finset.sum_congr rfl h0]
    by_cases hJU : J ⊆ U
    · simp only [hJU, and_true, ↓reduceIte, Finset.sum_ite_eq',
        Finset.mem_powerset.mpr Finset.sdiff_subset]
    · simp [hJU]
  -- Support disjointness: for EVERY `U`, at most ONE of the three terms in `hrAB_decomp U` is nonzero!
  have hI_ωBm_zero_IJ : extWedge (extBasis I) ωBm (I ∪ J) = 0 := by
    rw [hI_ωBm_val, if_pos Finset.subset_union_left, Finset.union_sdiff_cancel_left hIJ]
    have hJhit : J ∈ hitSet := Finset.mem_powerset.mpr Finset.subset_union_right
    simp [ωBm, ωBh, restrictSet, hJhit]
  have hωAm_J_zero_IJ : extWedge ωAm (extBasis J) (I ∪ J) = 0 := by
    rw [hωAm_J_val, if_pos Finset.subset_union_right, Finset.union_sdiff_cancel_right hIJ]
    have hIhit : I ∈ hitSet := Finset.mem_powerset.mpr Finset.subset_union_left
    simp [ωAm, ωAh, restrictSet, hIhit]
  have hdisj_miss : ∀ U, extWedge (extBasis I) ωBm U = 0 ∨ extWedge ωAm (extBasis J) U = 0 := by
    intro U
    by_cases hIU : I ⊆ U
    · by_cases hJU : J ⊆ U
      · -- Both `I ⊆ U` and `J ⊆ U`! If `U \ I` has card `J.card`, then `J ⊆ U \ I` implies `U \ I = J`, so `ωBm (U \ I) = 0`!
        left; rw [hI_ωBm_val, if_pos hIU]
        by_cases hcard : (U \ I).card = J.card
        · have hJsub : J ⊆ U \ I := by
            intro x hx; exact Finset.mem_sdiff.mpr ⟨hJU hx, fun hxI => Finset.disjoint_left.mp hIJ hxI hx⟩
          have heq : U \ I = J := (Finset.eq_of_subset_of_card_le hJsub (le_of_eq hcard)).symm
          rw [heq]; simp [ωBm, ωBh, restrictSet, hitSet]
        · have h0 : ωB (U \ I) = 0 := by
            have hne : U \ I ≠ J := fun h => hcard (congrArg Finset.card h)
            simp [ωB, hpB_deg (U \ I) hcard, extBasis, hne]
          simp [ωBm, ωBh, restrictSet, h0]
      · right; rw [hωAm_J_val, if_neg hJU]
    · left; rw [hI_ωBm_val, if_neg hIU]
  -- Part 1: `(I1)` inner product `extInner pAB ξAB = α + β`!
  have hI1 : extInner pAB ξAB = ((α + β : ℝ) : ℂ) := by
    have hr_inner : extInner rAB ξAB = ((1 - α - β : ℝ) : ℂ) := by
      rw [hξAB]
      unfold extInner extBasis
      have h0 : ∀ U : Finset (Fin n),
          star (rAB U) * (mergeSign I J * if U = I ∪ J then 1 else 0) =
          if U = I ∪ J then star (rAB (I ∪ J)) * mergeSign I J else 0 := fun U => by
        by_cases hU : U = I ∪ J <;> simp [hU]
      simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrAB_decomp (I ∪ J), hI_ωBm_zero_IJ, hωAm_J_zero_IJ, hξAB]
      simp only [extBasis, ↓reduceIte, mul_one, sub_zero, star_mul', mergeSign_star,
        Complex.star_def, Complex.conj_ofReal]
      calc ((1 - α - β : ℝ) : ℂ) * mergeSign I J * mergeSign I J
          = ((1 - α - β : ℝ) : ℂ) * (mergeSign I J * mergeSign I J) := by ring
        _ = ((1 - α - β : ℝ) : ℂ) := by rw [mergeSign_mul_self, mul_one]
    have hξ_norm : extInner ξAB ξAB = 1 := by
      rw [hξAB]; unfold extInner extBasis
      have h0 : ∀ U : Finset (Fin n),
          star (mergeSign I J * if U = I ∪ J then 1 else 0) *
            (mergeSign I J * if U = I ∪ J then 1 else 0) =
          if U = I ∪ J then 1 else 0 := fun U => by
        by_cases hU : U = I ∪ J
        · simp [hU, mergeSign_star, mergeSign_mul_self]
        · simp [hU]
      simp_rw [h0]; simp
    dsimp only [pAB]
    rw [extInner_sub_left, hξ_norm, hr_inner]; push_cast; ring
  -- Part 2: `2 α β ≤ ‖ωAh‖² + ‖ωBh‖²` from the `I ∪ J` coordinate of `pA ∧ pB = 0`!
  have h2ab : 2 * α * β ≤ extNormSq ωAh + extNormSq ωBh := by
    have hzero := congrFun hcross (I ∪ J)
    simp only [Pi.zero_apply] at hzero
    unfold extWedge at hzero
    -- Extract the `S = I` term (= `mergeSign I J * α * β`) and remaining hit terms!
    have hI_mem : I ∈ (I ∪ J).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    rw [← Finset.add_sum_erase _ _ hI_mem, Finset.union_sdiff_cancel_left hIJ, hpA_I, hpB_J] at hzero
    have hsum_eq : (α : ℂ) * (β : ℂ) =
        -(mergeSign I J) * ∑ S ∈ (I ∪ J).powerset.erase I,
          mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by
      have hterm : ∀ S ∈ (I ∪ J).powerset.erase I,
          mergeSign S ((I ∪ J) \ S) * pA S * pB ((I ∪ J) \ S) =
          mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by
        intro S hS
        have hSI : S ≠ I := (Finset.mem_erase.mp hS).1
        have hSmem : S ∈ hitSet := (Finset.mem_erase.mp hS).2
        have hTmem : (I ∪ J) \ S ∈ hitSet := Finset.mem_powerset.mpr Finset.sdiff_subset
        have hTJ : (I ∪ J) \ S ≠ J := fun heq => hSI (by
          have hsub : S ⊆ I ∪ J := Finset.mem_powerset.mp hSmem
          rw [← Finset.sdiff_sdiff_eq_self hsub, heq, Finset.union_sdiff_cancel_right hIJ])
        simp [ωAh, ωBh, ωA, ωB, restrictSet, hSmem, hTmem, extBasis, hSI, hTJ]
      rw [Finset.sum_congr rfl hterm] at hzero
      have hm := congrArg (fun z => mergeSign I J * z) hzero
      simp only [mul_add, mul_zero] at hm
      calc (α : ℂ) * (β : ℂ)
          = (mergeSign I J * mergeSign I J) * ((α : ℂ) * (β : ℂ)) := by rw [mergeSign_mul_self, one_mul]
        _ = -(mergeSign I J) * ∑ S ∈ (I ∪ J).powerset.erase I,
              mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by linear_combination hm
    -- Bound `2 Re(α β) ≤ ∑_{S ∈ hitSet} (|ωAh S|² + |ωBh ((I∪J)\S)|²) = ‖ωAh‖² + ‖ωBh‖²`!
    have hre : 2 * (α * β) =
        ∑ S ∈ (I ∪ J).powerset.erase I,
          (-(2 : ℝ) * (mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)).re) := by
      have hC := congrArg (fun z : ℂ => 2 * z.re) hsum_eq
      rw [show (2 : ℝ) * ((α : ℂ) * (β : ℂ)).re = 2 * (α * β) by simp] at hC
      rw [hC, Finset.mul_sum, POVM3.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hmul : -(mergeSign I J) * (mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)) =
          -(mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)) := by ring
      rw [hmul, Complex.neg_re]; ring
    have hpt : ∀ S ∈ (I ∪ J).powerset.erase I,
        -(2 : ℝ) * (mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)).re ≤
        Complex.normSq (ωAh S) + Complex.normSq (ωBh ((I ∪ J) \ S)) := by
      intro S _
      set sgn : ℂ := mergeSign I J * mergeSign S ((I ∪ J) \ S)
      have hsgn_sq : Complex.normSq sgn = 1 := by
        have h1 : sgn * star sgn = 1 := by
          dsimp only [sgn]; rw [star_mul', mergeSign_star, mergeSign_star]
          have hA := mergeSign_mul_self I J
          have hB := mergeSign_mul_self S ((I ∪ J) \ S)
          linear_combination mergeSign S ((I ∪ J) \ S) * mergeSign S ((I ∪ J) \ S) * hA + hB
        exact Complex.ofReal_injective (by rw [← Complex.mul_conj, ← Complex.star_def, h1, Complex.ofReal_one])
      have hnn : 0 ≤ Complex.normSq (sgn * ωAh S + star (ωBh ((I ∪ J) \ S))) := Complex.normSq_nonneg _
      have hexp : Complex.normSq (sgn * ωAh S + star (ωBh ((I ∪ J) \ S))) =
          Complex.normSq (ωAh S) + Complex.normSq (ωBh ((I ∪ J) \ S)) +
          2 * (sgn * ωAh S * ωBh ((I ∪ J) \ S)).re := by
        have hns1 : Complex.normSq (sgn * ωAh S) = Complex.normSq (ωAh S) := by
          rw [map_mul, hsgn_sq, one_mul]
        have hns2 : Complex.normSq (star (ωBh ((I ∪ J) \ S))) = Complex.normSq (ωBh ((I ∪ J) \ S)) := by
          rw [Complex.star_def, Complex.normSq_conj]
        have hadd : ∀ z w : ℂ, Complex.normSq (z + star w) =
            Complex.normSq z + Complex.normSq w + 2 * (z * w).re := fun z w => by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hadd, hns1]
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [← hre, Finset.sum_add_distrib] at hsum_le
    have hA_le : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωAh S) ≤ extNormSq ωAh := by
      rw [extNormSq_restrictSet]
      have heq : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωAh S) =
          ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωA S) :=
        Finset.sum_congr rfl fun S hS => by
          have hmem : S ∈ hitSet := (Finset.mem_erase.mp hS).2
          simp [ωAh, restrictSet, hmem]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => Complex.normSq_nonneg _)
    have hB_le : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωBh ((I ∪ J) \ S)) ≤ extNormSq ωBh := by
      rw [extNormSq_restrictSet]
      have hbij : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωBh ((I ∪ J) \ S)) =
          ∑ T ∈ (I ∪ J).powerset.erase J, Complex.normSq (ωB T) := by
        refine Finset.sum_nbij' (fun S => (I ∪ J) \ S) (fun T => (I ∪ J) \ T) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_erase.mp hS with ⟨hSI, hSmem⟩
          exact Finset.mem_erase.mpr ⟨fun heq => hSI (by
            rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hSmem), heq,
                Finset.union_sdiff_cancel_right hIJ]),
            Finset.mem_powerset.mpr Finset.sdiff_subset⟩
        · intro T hT
          rcases Finset.mem_erase.mp hT with ⟨hTJ, hTmem⟩
          exact Finset.mem_erase.mpr ⟨fun heq => hTJ (by
            rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hTmem), heq,
                Finset.union_sdiff_cancel_left hIJ]),
            Finset.mem_powerset.mpr Finset.sdiff_subset⟩
        · intro S hS; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2)
        · intro T hT; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2)
        · intro S _
          have hmem : (I ∪ J) \ S ∈ hitSet := Finset.mem_powerset.mpr Finset.sdiff_subset
          simp [ωBh, restrictSet, hmem]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => Complex.normSq_nonneg _)
    linarith
  -- Part 3: `(I2)` norm bound `‖rAB‖² ≤ 1 - (α + β)`!
  have hI2 : extNormSq rAB ≤ 1 - (α + β) := by
    have hnorm_sum : extNormSq rAB =
        (1 - α - β) ^ 2 + extNormSq (extWedge (extBasis I) ωBm) +
        extNormSq (extWedge ωAm (extBasis J)) := by
      have hpt : ∀ U : Finset (Fin n), Complex.normSq (rAB U) =
          (if U = I ∪ J then (1 - α - β) ^ 2 else 0) +
          Complex.normSq (extWedge (extBasis I) ωBm U) +
          Complex.normSq (extWedge ωAm (extBasis J) U) := by
        intro U
        rw [hrAB_decomp U]
        by_cases hU : U = I ∪ J
        · subst hU
          rw [hI_ωBm_zero_IJ, hωAm_J_zero_IJ, hξAB]
          have hms : Complex.normSq (mergeSign I J) = 1 :=
            Complex.ofReal_injective (by
              rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
                  Complex.ofReal_one])
          simp only [extBasis, ↓reduceIte, mul_one, sub_zero, map_zero, add_zero, map_mul, hms,
            Complex.normSq_ofReal]
          ring
        · have hξ0 : ξAB U = 0 := by rw [hξAB]; simp [extBasis, hU]
          rw [hξ0, mul_zero, zero_sub, if_neg hU, zero_add]
          rcases hdisj_miss U with h1 | h2
          · rw [h1]; simp
          · rw [h2]; simp
      unfold extNormSq
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    have hnorm_B : extNormSq (extWedge (extBasis I) ωBm) ≤ extNormSq ωBm := by
      unfold extNormSq
      have h1 : ∀ U : Finset (Fin n), Complex.normSq (extWedge (extBasis I) ωBm U) =
          if I ⊆ U then Complex.normSq (ωBm (U \ I)) else 0 := fun U => by
        rw [hI_ωBm_val U]
        by_cases hIU : I ⊆ U
        · have hms : Complex.normSq (mergeSign I (U \ I)) = 1 :=
            Complex.ofReal_injective (by
              rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
                  Complex.ofReal_one])
          simp [hIU, map_mul, hms]
        · simp [hIU]
      simp_rw [h1, ← Finset.sum_filter]
      have hbij : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => I ⊆ U),
            Complex.normSq (ωBm (U \ I)) =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint I T),
            Complex.normSq (ωBm T) := by
        refine Finset.sum_nbij' (fun U => U \ I) (fun T => I ∪ T) ?_ ?_ ?_ ?_ ?_
        · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩
        · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
        · intro U hU; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU).2
        · intro T hT; exact Finset.union_sdiff_cancel_left (Finset.mem_filter.mp hT).2
        · intro _ _; rfl
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Complex.normSq_nonneg _)
    have hnorm_A : extNormSq (extWedge ωAm (extBasis J)) ≤ extNormSq ωAm := by
      unfold extNormSq
      have h1 : ∀ U : Finset (Fin n), Complex.normSq (extWedge ωAm (extBasis J) U) =
          if J ⊆ U then Complex.normSq (ωAm (U \ J)) else 0 := fun U => by
        rw [hωAm_J_val U]
        by_cases hJU : J ⊆ U
        · have hms : Complex.normSq (mergeSign (U \ J) J) = 1 :=
            Complex.ofReal_injective (by
              rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
                  Complex.ofReal_one])
          simp [hJU, map_mul, hms]
        · simp [hJU]
      simp_rw [h1, ← Finset.sum_filter]
      have hbij : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => J ⊆ U),
            Complex.normSq (ωAm (U \ J)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Disjoint S J),
            Complex.normSq (ωAm S) := by
        refine Finset.sum_nbij' (fun U => U \ J) (fun S => S ∪ J) ?_ ?_ ?_ ?_ ?_
        · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩
        · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩
        · intro U hU; exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU).2
        · intro S hS; exact Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hS).2
        · intro _ _; rfl
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Complex.normSq_nonneg _)
    nlinarith [hnorm_sum, hnorm_A, hnorm_B, hωA_pyth, hωB_pyth, hωA_norm, hωB_norm, h2ab]
  exact ⟨hI1, hI2⟩

/-- Unconditional unitary complementary minor norm equality (`|det(Q_{S, I})|² = |det(Q_{Sᶜ, Iᶜ})|²`). -/
lemma unitary_complementary_minor_normSq {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    {r : ℕ} (S I : Finset (Fin n)) (hS : S.card = r) (hI : I.card = r) :
    Complex.normSq (submat Q S I hS hI).det =
      Complex.normSq (submat Q Sᶜ Iᶜ (by rw [Finset.card_compl, Fintype.card_fin, hS])
        (by rw [Finset.card_compl, Fintype.card_fin, hI])).det := by
  have hSc : Sᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hIc : Iᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let eS : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := Sum.elim (fun i => (S.orderIsoOfFin hS i).1) (fun j => (Sᶜ.orderIsoOfFin hSc j).1)
      invFun := fun x => if hx : x ∈ S then Sum.inl ((S.orderIsoOfFin hS).symm ⟨x, hx⟩)
                         else Sum.inr ((Sᶜ.orderIsoOfFin hSc).symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := fun x => by cases x with
        | inl i =>
          dsimp only [Sum.elim]
          rw [dif_pos (S.orderIsoOfFin hS i).2]
          congr 1; exact (S.orderIsoOfFin hS).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (Sᶜ.orderIsoOfFin hSc j).1 ∉ S := Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hSc j).2
          rw [dif_neg hnot]
          congr 1; exact (Sᶜ.orderIsoOfFin hSc).symm_apply_apply j
      right_inv := fun x => by
        dsimp only [Sum.elim]
        by_cases hx : x ∈ S
        · rw [dif_pos hx]; simp
        · rw [dif_neg hx]; simp }
  let eI : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := Sum.elim (fun i => (I.orderIsoOfFin hI i).1) (fun j => (Iᶜ.orderIsoOfFin hIc j).1)
      invFun := fun x => if hx : x ∈ I then Sum.inl ((I.orderIsoOfFin hI).symm ⟨x, hx⟩)
                         else Sum.inr ((Iᶜ.orderIsoOfFin hIc).symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := fun x => by cases x with
        | inl i =>
          dsimp only [Sum.elim]
          rw [dif_pos (I.orderIsoOfFin hI i).2]
          congr 1; exact (I.orderIsoOfFin hI).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (Iᶜ.orderIsoOfFin hIc j).1 ∉ I := Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc j).2
          rw [dif_neg hnot]
          congr 1; exact (Iᶜ.orderIsoOfFin hIc).symm_apply_apply j
      right_inv := fun x => by
        dsimp only [Sum.elim]
        by_cases hx : x ∈ I
        · rw [dif_pos hx]; simp
        · rw [dif_neg hx]; simp }
  let A : Matrix (Fin r) (Fin r) ℂ := submat Q S I hS hI
  let B : Matrix (Fin r) (Fin (n - r)) ℂ := fun i k => Q (S.orderIsoOfFin hS i).1 (Iᶜ.orderIsoOfFin hIc k).1
  let C : Matrix (Fin (n - r)) (Fin r) ℂ := fun k j => Q (Sᶜ.orderIsoOfFin hSc k).1 (I.orderIsoOfFin hI j).1
  let D : Matrix (Fin (n - r)) (Fin (n - r)) ℂ := submat Q Sᶜ Iᶜ hSc hIc
  let V : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℂ := Q.submatrix eS eI
  have hV_blk : V = Matrix.fromBlocks A B C D := by ext x y; cases x <;> cases y <;> rfl
  have hV_unit : V * Vᴴ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V, Matrix.submatrix_apply]
    have hsum := Fintype.sum_equiv eI (fun z => Q (eS x) (eI z) * star (Q (eS y) (eI z)))
      (fun k => Q (eS x) k * Qᴴ k (eS y)) (fun _ => rfl)
    rw [hsum]
    have hm : ∑ k : Fin n, Q (eS x) k * Qᴴ k (eS y) = (Q * Qᴴ) (eS x) (eS y) := rfl
    rw [hm, hQ, Matrix.one_apply]
    simp [eS.injective.eq_iff]
  have hblk_eq : Matrix.fromBlocks A B C D * Matrix.fromBlocks Aᴴ Cᴴ Bᴴ Dᴴ =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromBlocks_conjTranspose, ← hV_blk, hV_unit, Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_multiply] at hblk_eq
  have h11 : A * Aᴴ + B * Bᴴ = 1 := by
    ext i j; simpa using congrFun (congrFun hblk_eq (Sum.inl i)) (Sum.inl j)
  have h12 : A * Cᴴ + B * Dᴴ = 0 := by
    ext i j; simpa using congrFun (congrFun hblk_eq (Sum.inl i)) (Sum.inr j)
  have hprod : Matrix.fromBlocks A B 0 1 * Vᴴ = Matrix.fromBlocks 1 0 Bᴴ Dᴴ := by
    rw [hV_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h11, h12]; simp
  have hdet_eq : A.det * Vᴴ.det = star D.det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, mul_one, one_mul, Matrix.det_conjTranspose D] at h
    exact h
  have hVdet_ns : Complex.normSq Vᴴ.det = 1 := by
    have h1 : Vᴴ.det * star Vᴴ.det = 1 := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.det_mul,
          mul_eq_one_comm.mp hV_unit, Matrix.det_one]
    exact Complex.ofReal_injective (by rw [← Complex.mul_conj, ← Complex.star_def, h1, Complex.ofReal_one])
  have hns := congrArg Complex.normSq hdet_eq
  rw [map_mul, hVdet_ns, mul_one, Complex.star_def, Complex.normSq_conj] at hns
  exact hns

/-- Helper: `extMap Q` preserves homogeneity of degree `d`. -/
private lemma extMap_deg (Q : Matrix (Fin n) (Fin n) ℂ) {ω : Finset (Fin n) → ℂ} {d : ℕ}
    (hω : ∀ S, S.card ≠ d → ω S = 0) :
    ∀ U, U.card ≠ d → extMap Q ω U = 0 := by
  intro U hU
  unfold extMap
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.card = d
  · have hne : U.card ≠ (colsList Q T).length := by simp [colsList, hT, hU]
    rw [listWedge_eq_zero_of_card_ne _ U hne, mul_zero]
  · rw [hω T hT, zero_mul]

/-- Helper: `extWedge` of homogeneous forms of degrees `d₁, d₂` is homogeneous of degree `d₁ + d₂`. -/
private lemma extWedge_deg {ω η : Finset (Fin n) → ℂ} {d₁ d₂ : ℕ}
    (hω : ∀ S, S.card ≠ d₁ → ω S = 0) (hη : ∀ T, T.card ≠ d₂ → η T = 0) :
    ∀ U, U.card ≠ d₁ + d₂ → extWedge ω η U = 0 := by
  intro U hU
  unfold extWedge
  refine Finset.sum_eq_zero fun S hS => ?_
  by_cases h1 : S.card = d₁
  · have h2 : (U \ S).card ≠ d₂ := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), h1]
      have hle : d₁ ≤ U.card := h1 ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)
      omega
    rw [hη (U \ S) h2, mul_zero]
  · rw [hω S h1, mul_zero, zero_mul]

/-- Helper: `extMap Q` scales linearly. -/
private lemma extMap_smul (Q : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (ω : Finset (Fin n) → ℂ) :
    extMap Q (fun S => c * ω S) = fun U => c * extMap Q ω U := by
  funext U; unfold extMap; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- **Theorem 1 (Universal $m$-Way Pairwise Cross-Intersecting Projection-DPP Inequality):**
Let `m, n : ℕ`, ranks `r : Fin m → ℕ` with `∑ a, r a ≤ n`, pairwise orthogonal isometries
`V a : Matrix (Fin n) (Fin (r a)) ℂ` (`(V a)ᴴ * V a = 1`, `(V a)ᴴ * V b = 0` for `a ≠ b`,
defining orthogonal projections `P a = V a * (V a)ᴴ` with `∑ P a ≼ I_n`), and pairwise
cross-intersecting set families `ℱ a` of `r a`-subsets of `Fin n`. Then:
`∑ a : Fin m, ∑ T ∈ (ℱ a).attach, (submat (V a * (V a)ᴴ) T.1 T.1 _ _).det.re ≤ 1`. -/
theorem mway_cross_intersecting_projection_dpp
    {m : ℕ} (r : Fin m → ℕ) (hsum_r : ∑ a : Fin m, r a ≤ n)
    (V : ∀ a : Fin m, Matrix (Fin n) (Fin (r a)) ℂ)
    (hV_iso : ∀ a : Fin m, (V a)ᴴ * V a = 1)
    (hV_orth : ∀ a b : Fin m, a ≠ b → (V a)ᴴ * V b = 0)
    (ℱ : Fin m → Finset (Finset (Fin n)))
    (hℱ_card : ∀ a : Fin m, ∀ T ∈ ℱ a, T.card = r a)
    (hcross : ∀ a b : Fin m, a ≠ b → ∀ S ∈ ℱ a, ∀ T ∈ ℱ b, (S ∩ T).Nonempty) :
    ∑ a : Fin m, ∑ T ∈ (ℱ a).attach,
      (submat (V a * (V a)ᴴ) T.1 T.1 (hℱ_card a T.1 T.2) (hℱ_card a T.1 T.2)).det.re ≤ 1 := by
  classical
  cases m with
  | zero => simp
  | succ m' =>
    let K := ∑ a : Fin (m' + 1), r a
    have hK_le : K ≤ n := hsum_r
    let eIdx : (Σ a : Fin (m' + 1), Fin (r a)) ≃ Fin K :=
      (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp [K]))
    let V_all : Matrix (Fin n) (Fin K) ℂ := fun i col =>
      V (eIdx.symm col).1 i (eIdx.symm col).2
    have hV_all_iso : V_allᴴ * V_all = 1 := by
      ext c₁ c₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V_all]
      generalize h1 : eIdx.symm c₁ = p₁
      generalize h2 : eIdx.symm c₂ = p₂
      rcases p₁ with ⟨a₁, j₁⟩
      rcases p₂ with ⟨a₂, j₂⟩
      by_cases ha : a₁ = a₂
      · subst ha
        have hEntry := congrFun (congrFun (hV_iso a₁) j₁) j₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
        have hiff : c₁ = c₂ ↔ j₁ = j₂ := by
          constructor
          · intro hc; subst hc
            have hEq : (⟨a₁, j₁⟩ : Σ a, Fin (r a)) = ⟨a₁, j₂⟩ := h1.symm.trans h2
            exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          · intro hj; subst hj
            exact eIdx.symm.injective (h1.trans h2.symm)
        simpa [hiff] using hEntry
      · have hne : c₁ ≠ c₂ := fun hc => by
          subst hc; exact ha (congrArg Sigma.fst (h1.symm.trans h2))
        have hEntry := congrFun (congrFun (hV_orth a₁ a₂ ha) j₁) j₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hEntry
        simpa [hne] using hEntry
    obtain ⟨Q, hQ, hQ_cols⟩ :=
      MarcusDeOliveira3Eig.exists_unitary_complete_isometry hK_le V_all hV_all_iso
    have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
    have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
    let colOf (a : Fin (m' + 1)) (j : Fin (r a)) : Fin n :=
      ⟨(eIdx ⟨a, j⟩).val, lt_of_lt_of_le (eIdx ⟨a, j⟩).isLt hK_le⟩
    have hcolOf_inj : ∀ {a₁ a₂ : Fin (m' + 1)} {j₁ : Fin (r a₁)} {j₂ : Fin (r a₂)},
        colOf a₁ j₁ = colOf a₂ j₂ → (⟨a₁, j₁⟩ : Σ a, Fin (r a)) = ⟨a₂, j₂⟩ := by
      intro a₁ a₂ j₁ j₂ h
      exact eIdx.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    let I (a : Fin (m' + 1)) : Finset (Fin n) := Finset.univ.image (colOf a)
    have hI_card : ∀ a : Fin (m' + 1), (I a).card = r a := fun a => by
      dsimp only [I]
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
        eq_of_heq (Sigma.mk.inj_iff.mp (hcolOf_inj h)).2), Finset.card_univ, Fintype.card_fin]
    have hI_disj : ∀ a b : Fin (m' + 1), a ≠ b → Disjoint (I a) (I b) := fun a b hab => by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxa
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hxb
      exact hab (congrArg Sigma.fst (hcolOf_inj hj₂)).symm
    have hQ_colOf : ∀ (a : Fin (m' + 1)) (i : Fin n) (j : Fin (r a)),
        Q i (colOf a j) = V a i j := fun a i j => by
      dsimp only [colOf]
      rw [hQ_cols i (eIdx ⟨a, j⟩)]
      change V (eIdx.symm (eIdx ⟨a, j⟩)).1 i (eIdx.symm (eIdx ⟨a, j⟩)).2 = V a i j
      generalize h : eIdx.symm (eIdx ⟨a, j⟩) = p
      have hp : p = ⟨a, j⟩ := h ▸ eIdx.symm_apply_apply ⟨a, j⟩
      subst hp; rfl
    let ξ (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := extMap Q (extBasis (I a))
    let p (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := restrictSet (ℱ a) (ξ a)
    let r_rem (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := fun S => ξ a S - p a S
    let q (a : Fin (m' + 1)) : ℝ := extNormSq (p a)
    -- Match each `a`-summand to `q a` via column permutation between `V a` and `colsList Q (I a)`!
    have hnorm_match : ∀ (a : Fin (m' + 1)) (T : Finset (Fin n)) (hT : T.card = r a),
        (submat (V a * (V a)ᴴ) T T hT hT).det.re = Complex.normSq (ξ a T) := by
      intro a T hT
      have hd := det_submat_proj_eq_normSq_listWedge (V a) T hT
      rw [hd, Complex.ofReal_re]
      dsimp only [ξ]
      rw [extMap_extBasis, colsList]
      have hTI : T.card = (I a).card := hT.trans (hI_card a).symm
      rw [listWedge_ofFn_eq_det _ T hT, listWedge_ofFn_eq_det _ T hTI]
      let eCol : Fin (r a) ≃ Fin (I a).card :=
        { toFun := fun j => ((I a).orderIsoOfFin rfl).symm ⟨colOf a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          invFun := fun k => Classical.choose (Finset.mem_image.mp ((I a).orderIsoOfFin rfl k).2)
          left_inv := fun j => by
            have h1 : ((I a).orderIsoOfFin rfl (((I a).orderIsoOfFin rfl).symm
                ⟨colOf a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)).1 = colOf a j := by simp
            have h2 := (Classical.choose_spec (Finset.mem_image.mp ((I a).orderIsoOfFin rfl
                (((I a).orderIsoOfFin rfl).symm ⟨colOf a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)).2)).2
            exact eq_of_heq (Sigma.mk.inj_iff.mp (hcolOf_inj (h2.trans h1))).2
          right_inv := fun k => by
            have h2 := (Classical.choose_spec (Finset.mem_image.mp ((I a).orderIsoOfFin rfl k).2)).2
            apply ((I a).orderIsoOfFin rfl).injective
            apply Subtype.ext
            simpa using h2 }
      let eIcard : Fin (r a) ≃ Fin (I a).card := finCongr (hI_card a).symm
      let σ : Equiv.Perm (Fin (r a)) := eCol.trans eIcard.symm
      let M_Q : Matrix (Fin (r a)) (Fin (r a)) ℂ :=
        fun i j => Q (T.orderIsoOfFin hT j).1 ((I a).orderIsoOfFin rfl (eIcard i)).1
      have hdet_Q : Matrix.det (fun i j : Fin (I a).card =>
            Q (T.orderIsoOfFin hTI j).1 ((I a).orderIsoOfFin rfl i).1) = M_Q.det := by
        rw [← Matrix.det_reindex_self eIcard M_Q]
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M_Q, Equiv.apply_symm_apply]
        have hTeq : (T.orderIsoOfFin hT (eIcard.symm j)).1 = (T.orderIsoOfFin hTI j).1 :=
          orderIsoOfFin_val_congr T T rfl hT hTI (hI_card a).symm (eIcard.symm j) j (by simp [eIcard])
        rw [hTeq]
      have hM_V : (fun i j : Fin (r a) => V a (T.orderIsoOfFin hT j).1 i) = M_Q.submatrix σ id := by
        ext i j
        simp only [M_Q, Matrix.submatrix_apply, id_eq, σ, Equiv.trans_apply, Equiv.apply_symm_apply]
        have hcol : ((I a).orderIsoOfFin rfl (eCol i)).1 = colOf a i := by simp [eCol]
        rw [hcol, hQ_colOf]
      rw [hdet_Q, hM_V, Matrix.det_permute, map_mul]
      have hsign : Complex.normSq (Equiv.Perm.sign σ : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
    have hsum_eq : ∀ a : Fin (m' + 1),
        ∑ T ∈ (ℱ a).attach,
          (submat (V a * (V a)ᴴ) T.1 T.1 (hℱ_card a T.1 T.2) (hℱ_card a T.1 T.2)).det.re = q a := by
      intro a
      dsimp only [q, p]
      rw [extNormSq_restrictSet, ← Finset.sum_attach (ℱ a) (fun T => Complex.normSq (ξ a T))]
      refine Finset.sum_congr rfl fun T _ => hnorm_match a T.1 (hℱ_card a T.1 T.2)
    simp_rw [hsum_eq]
    -- Inductive invariant across `t = 0, ..., m'`:
    let Icum (t : ℕ) : Finset (Fin n) :=
      Finset.univ.biUnion fun a : Fin (m' + 1) => if a.val ≤ t then I a else ∅
    let αcum (t : ℕ) : ℝ :=
      ∑ a ∈ Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t), q a
    have hind : ∀ t : ℕ, t ≤ m' →
        ∃ (pt rt : Finset (Fin n) → ℂ),
          (∀ S, S.card ≠ (Icum t).card → pt S = 0) ∧
          (∀ S, pt S + rt S = extMap Q (extBasis (Icum t)) S) ∧
          extInner pt (extMap Q (extBasis (Icum t))) = (αcum t : ℂ) ∧
          extNormSq rt ≤ 1 - αcum t ∧
          (∀ U, pt U ≠ 0 → ∃ a : Fin (m' + 1), a.val ≤ t ∧ ∃ S ∈ ℱ a, S ⊆ U) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hI0 : Icum 0 = I 0 := by
          ext x; simp only [Icum, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha⟩
            by_cases h0 : a.val ≤ 0
            · have ha0 : a = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
              subst ha0; simpa using ha
            · simp [h0] at ha
          · intro hx; exact ⟨0, by simpa using hx⟩
        have hα0 : αcum 0 = q 0 := by
          dsimp only [αcum]
          have hf : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ 0) = {0} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by rw [Fin.val_zero]; omega), fun h => by subst h; simp⟩
          rw [hf, Finset.sum_singleton]
        refine ⟨p 0, r_rem 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro S hS
          rw [hI0, hI_card 0] at hS
          dsimp only [p, restrictSet]
          by_cases hmem : S ∈ ℱ 0
          · exact absurd (hℱ_card 0 S hmem) hS
          · simp [hmem]
        · intro S; rw [hI0]; dsimp only [r_rem, ξ]; ring
        · rw [hI0, hα0]; exact extInner_restrictSet_self (ℱ 0) (ξ 0)
        · rw [hα0]
          have hξ1 : extNormSq (ξ 0) = 1 := by
            dsimp only [ξ]; rw [extNormSq_extMap hQ]
            unfold extNormSq extBasis
            have h1 : ∀ S : Finset (Fin n), Complex.normSq (if S = I 0 then (1 : ℂ) else 0) =
                if S = I 0 then 1 else 0 := fun S => by by_cases h : S = I 0 <;> simp [h]
            simp_rw [h1]; simp
          have hpyth : extNormSq (p 0) + extNormSq (r_rem 0) = extNormSq (ξ 0) := by
            unfold extNormSq; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => by
              by_cases hS : S ∈ ℱ 0 <;> simp [p, r_rem, restrictSet, hS]
          dsimp only [q]; linarith
        · intro U hU
          have hmem : U ∈ ℱ 0 := by
            by_contra hn; exact hU (by simp [p, restrictSet, hn])
          exact ⟨0, by simp, U, hmem, Finset.Subset.refl U⟩
      | succ t ih =>
        intro ht
        obtain ⟨pt, rt, hpt_deg, hsumt, hαt, hrt_le, hpt_supp⟩ := ih (Nat.le_of_succ_le ht)
        let b : Fin (m' + 1) := ⟨t + 1, by omega⟩
        have hdisj_Ib : Disjoint (Icum t) (I b) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Icum, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1
          obtain ⟨a, ha⟩ := hx1
          by_cases hle : a.val ≤ t
          · rw [if_pos hle] at ha
            have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
            exact Finset.disjoint_left.mp (hI_disj a b hab) ha hx2
          · simp [hle] at ha
        have hI_succ : Icum (t + 1) = Icum t ∪ I b := by
          ext x
          simp only [Icum, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha⟩
            by_cases h1 : a.val ≤ t + 1
            · rw [if_pos h1] at ha
              by_cases h2 : a.val ≤ t
              · exact Or.inl ⟨a, by rwa [if_pos h2]⟩
              · have hab : a = b := Fin.ext (by dsimp [b]; omega)
                exact Or.inr (hab ▸ ha)
            · simp [h1] at ha
          · rintro (⟨a, ha⟩ | hx)
            · by_cases h2 : a.val ≤ t
              · rw [if_pos h2] at ha; exact ⟨a, by rw [if_pos (by omega)]; exact ha⟩
              · simp [h2] at ha
            · exact ⟨b, by rw [if_pos (by dsimp [b]; omega)]; exact hx⟩
        have hα_succ : αcum (t + 1) = αcum t + q b := by
          dsimp only [αcum]
          have hfilt : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t + 1) =
              insert b (Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h
              by_cases h2 : a.val ≤ t
              · exact Or.inr h2
              · exact Or.inl (Fin.ext (by dsimp [b]; omega))
            · rintro (rfl | h2)
              · dsimp [b]; omega
              · omega
          have hb_not : b ∉ Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t) := by
            simp [b]
          rw [hfilt, Finset.sum_insert hb_not, add_comm]
        -- Cross-intersection: `extWedge pt (p b) = 0`!
        have hcross_tb : extWedge pt (p b) = 0 := by
          funext U; unfold extWedge
          refine Finset.sum_eq_zero fun S _ => ?_
          by_cases hpt0 : pt S = 0
          · rw [hpt0, mul_zero, zero_mul]
          · by_cases hpb0 : p b (U \ S) = 0
            · rw [hpb0, mul_zero]
            · exfalso
              obtain ⟨a, ha_le, S₀, hS₀, hS₀_sub⟩ := hpt_supp S hpt0
              have hUS_mem : U \ S ∈ ℱ b := by
                by_contra hn; exact hpb0 (by simp [p, restrictSet, hn])
              have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
              obtain ⟨x, hx⟩ := hcross a b hab S₀ hS₀ (U \ S) hUS_mem
              rcases Finset.mem_inter.mp hx with ⟨hxS₀, hxUS⟩
              exact (Finset.mem_sdiff.mp hxUS).2 (hS₀_sub hxS₀)
        -- Pull back via `extMap Qᴴ` to the `f`-basis and invoke `dpp_inductive_step_basis`!
        let pA := extMap Qᴴ pt
        let rA := extMap Qᴴ rt
        let pB := extMap Qᴴ (p b)
        let rB := extMap Qᴴ (r_rem b)
        have hQinv_e : ∀ S : Finset (Fin n), extMap Qᴴ (extMap Q (extBasis S)) = extBasis S := fun S => by
          have h := extMap_conjTranspose_inv hQh (extBasis S)
          simpa using h
        have hsumA : ∀ S, pA S + rA S = extBasis (Icum t) S := fun S => by
          have h1 : extMap Qᴴ (fun U => pt U + rt U) S = extMap Qᴴ (extMap Q (extBasis (Icum t))) S :=
            congrFun (congrArg (extMap Qᴴ) (funext hsumt)) S
          rw [extMap_add, hQinv_e] at h1
          exact h1
        have hsumB : ∀ T, pB T + rB T = extBasis (I b) T := fun T => by
          have hpb_sum : (fun U => p b U + r_rem b U) = extMap Q (extBasis (I b)) :=
            funext fun U => by dsimp only [r_rem, ξ]; ring
          have h1 := congrFun (congrArg (extMap Qᴴ) hpb_sum) T
          rw [extMap_add, hQinv_e] at h1
          exact h1
        have hpA_deg : ∀ S, S.card ≠ (Icum t).card → pA S = 0 := extMap_deg Qᴴ hpt_deg
        have hpB_deg : ∀ T, T.card ≠ (I b).card → pB T = 0 := extMap_deg Qᴴ fun T hT => by
          rw [hI_card b] at hT
          by_cases hmem : T ∈ ℱ b
          · exact absurd (hℱ_card b T hmem) hT
          · simp [p, restrictSet, hmem]
        have hαA : extInner pA (extBasis (Icum t)) = (αcum t : ℂ) := by
          rw [← hQinv_e (Icum t), extInner_extMap hQh, hαt]
        have hβB : extInner pB (extBasis (I b)) = (q b : ℂ) := by
          rw [← hQinv_e (I b), extInner_extMap hQh]
          exact extInner_restrictSet_self (ℱ b) (ξ b)
        have hrA_le : extNormSq rA ≤ 1 - αcum t := by rw [extNormSq_extMap hQh]; exact hrt_le
        have hrB_le : extNormSq rB ≤ 1 - q b := by
          rw [extNormSq_extMap hQh]
          have hξ1 : extNormSq (ξ b) = 1 := by
            dsimp only [ξ]; rw [extNormSq_extMap hQ]
            unfold extNormSq extBasis
            have h1 : ∀ S : Finset (Fin n), Complex.normSq (if S = I b then (1 : ℂ) else 0) =
                if S = I b then 1 else 0 := fun S => by by_cases h : S = I b <;> simp [h]
            simp_rw [h1]; simp
          have hpyth : extNormSq (p b) + extNormSq (r_rem b) = extNormSq (ξ b) := by
            unfold extNormSq; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => by
              by_cases hS : S ∈ ℱ b <;> simp [p, r_rem, restrictSet, hS]
          dsimp only [q]; linarith
        have hcross_AB : extWedge pA pB = 0 := by
          dsimp only [pA, pB]
          rw [← extMap_extWedge hQh, hcross_tb]
          funext U; simp [extMap]
        have ⟨hstep1, hstep2⟩ := dpp_inductive_step_basis hdisj_Ib hpA_deg hpB_deg hsumA hsumB
          hαA hβB hrA_le hrB_le hcross_AB
        set sgn : ℂ := mergeSign (Icum t) (I b)
        let rAB := extWedge rA rB
        let ξAB := extWedge (extBasis (Icum t)) (extBasis (I b))
        let pAB := fun U => ξAB U - rAB U
        let pNext := fun U => sgn * extMap Q pAB U
        let rNext := fun U => sgn * extMap Q rAB U
        have hξAB_eq : ξAB = fun U => sgn * extBasis (Icum t ∪ I b) U := by
          dsimp only [ξAB, sgn]; rw [extWedge_extBasis, if_pos hdisj_Ib]
        have hQ_ξAB : (fun U => sgn * extMap Q ξAB U) = extMap Q (extBasis (Icum (t + 1))) := by
          rw [hξAB_eq, extMap_smul, hI_succ]
          funext U
          calc sgn * (sgn * extMap Q (extBasis (Icum t ∪ I b)) U)
              = (sgn * sgn) * extMap Q (extBasis (Icum t ∪ I b)) U := by ring
            _ = extMap Q (extBasis (Icum t ∪ I b)) U := by rw [mergeSign_mul_self, one_mul]
        have hpAB_alt : pAB = fun U => extWedge (extBasis (Icum t)) pB U + extWedge pA (extBasis (I b)) U := by
          have hrA' : rA = fun S => extBasis (Icum t) S - pA S := funext fun S => by linear_combination hsumA S
          have hrB' : rB = fun T => extBasis (I b) T - pB T := funext fun T => by linear_combination hsumB T
          dsimp only [pAB, rAB]
          rw [hrA', hrB', extWedge_sub_left, extWedge_sub_right, extWedge_sub_right, hcross_AB]
          funext U; dsimp only [ξAB]; simp; ring
        have hpNext_alt : pNext = fun U =>
            sgn * (extWedge (extMap Q (extBasis (Icum t))) (p b) U + extWedge pt (ξ b) U) := by
          dsimp only [pNext]
          rw [hpAB_alt, extMap_add, extMap_extWedge hQ, extMap_extWedge hQ,
              extMap_conjTranspose_inv hQ, extMap_conjTranspose_inv hQ]
        refine ⟨pNext, rNext, ?_, ?_, ?_, ?_, ?_⟩
        · -- Degree homogeneity of `pNext`
          intro U hU
          rw [hI_succ, Finset.card_union_of_disjoint hdisj_Ib] at hU
          have hpAB_deg : ∀ S, S.card ≠ (Icum t).card + (I b).card → pAB S = 0 := by
            intro S hS
            rw [hpAB_alt]
            dsimp only
            have h1 := extWedge_deg (d₁ := (Icum t).card) (d₂ := (I b).card)
              (ω := extBasis (Icum t)) (η := pB)
              (fun A hA => by
                have hne : A ≠ Icum t := fun h => hA (congrArg Finset.card h)
                unfold extBasis; exact if_neg hne) hpB_deg S hS
            have h2 := extWedge_deg (d₁ := (Icum t).card) (d₂ := (I b).card)
              (ω := pA) (η := extBasis (I b))
              hpA_deg (fun B hB => by
                have hne : B ≠ I b := fun h => hB (congrArg Finset.card h)
                unfold extBasis; exact if_neg hne) S hS
            rw [h1, h2, add_zero]
          dsimp only [pNext]
          rw [extMap_deg Q hpAB_deg U hU, mul_zero]
        · -- `pNext + rNext = extMap Q (extBasis (Icum (t + 1)))`
          intro U
          rw [← hQ_ξAB]
          have h1 : extMap Q pAB U + extMap Q rAB U = extMap Q ξAB U := by
            have := congrFun (extMap_add Q pAB rAB).symm U
            have hpr : (fun S => pAB S + rAB S) = ξAB := funext fun S => by dsimp only [pAB]; ring
            rw [hpr] at this; exact this
          dsimp only [pNext, rNext]; linear_combination sgn * h1
        · -- `extInner pNext (extMap Q (extBasis (Icum (t + 1)))) = αcum (t + 1)`
          rw [← hQ_ξAB, hα_succ]
          dsimp only [pNext]
          rw [extInner_smul_left, extInner_smul_right, extInner_extMap hQ, hstep1, mergeSign_star]
          calc sgn * (sgn * ((αcum t + q b : ℝ) : ℂ))
              = (sgn * sgn) * ((αcum t + q b : ℝ) : ℂ) := by ring
            _ = ((αcum t + q b : ℝ) : ℂ) := by rw [mergeSign_mul_self, one_mul]
        · -- `extNormSq rNext ≤ 1 - αcum (t + 1)`
          rw [hα_succ]
          have hns : extNormSq rNext = extNormSq rAB := by
            have h1 : extNormSq rNext = Complex.normSq sgn * extNormSq (extMap Q rAB) := by
              unfold extNormSq; dsimp only [rNext]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => map_mul _ _ _
            have hsgn1 : Complex.normSq sgn = 1 :=
              Complex.ofReal_injective (by
                rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
                    Complex.ofReal_one])
            rw [h1, hsgn1, one_mul, extNormSq_extMap hQ]
          rw [hns]; exact hstep2
        · -- Support invariant `(I4)`!
          intro U hU
          rw [hpNext_alt] at hU
          dsimp only at hU
          have hsum_ne : extWedge (extMap Q (extBasis (Icum t))) (p b) U + extWedge pt (ξ b) U ≠ 0 :=
            fun h => hU (by rw [h, mul_zero])
          by_cases h1 : extWedge (extMap Q (extBasis (Icum t))) (p b) U ≠ 0
          · unfold extWedge at h1
            have hex : ∃ S ∈ U.powerset,
                mergeSign S (U \ S) * extMap Q (extBasis (Icum t)) S * p b (U \ S) ≠ 0 := by
              by_contra hall; push Not at hall
              exact h1 (Finset.sum_eq_zero hall)
            obtain ⟨S, hSU, hterm⟩ := hex
            have hpb_ne : p b (U \ S) ≠ 0 := fun h => hterm (by rw [h, mul_zero])
            have hUS_mem : U \ S ∈ ℱ b := by
              by_contra hn; exact hpb_ne (by simp [p, restrictSet, hn])
            exact ⟨b, by dsimp [b]; omega, U \ S, hUS_mem, Finset.sdiff_subset⟩
          · push Not at h1
            have h2 : extWedge pt (ξ b) U ≠ 0 := by rw [h1, zero_add] at hsum_ne; exact hsum_ne
            unfold extWedge at h2
            have hex : ∃ S ∈ U.powerset, mergeSign S (U \ S) * pt S * ξ b (U \ S) ≠ 0 := by
              by_contra hall; push Not at hall
              exact h2 (Finset.sum_eq_zero hall)
            obtain ⟨S, hSU, hterm⟩ := hex
            have hpt_ne : pt S ≠ 0 := fun h => hterm (by rw [h, mul_zero, zero_mul])
            obtain ⟨a, ha_le, S₀, hS₀, hS₀_sub⟩ := hpt_supp S hpt_ne
            exact ⟨a, by omega, S₀, hS₀, hS₀_sub.trans (Finset.mem_powerset.mp hSU)⟩
    obtain ⟨_, rm, _, _, _, hrm_le, _⟩ := hind m' (le_refl m')
    have hα_all : αcum m' = ∑ a : Fin (m' + 1), q a := by
      dsimp only [αcum]
      have hf : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ m') = Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_of_lt_succ a.isLt
      rw [hf]
    rw [hα_all] at hrm_le
    linarith [extNormSq_nonneg rm]

end Theorem1

/-! ### Section 3: Theorem 2 — Exact 3-vs-4 Distinct-Eigenvalue Sharpness (`O(4, ℚ)`) -/

section Theorem2

/-- Explicit rational orthogonal matrix `U4 ∈ O(4, ℚ)` with denominator `14`. -/
def U4 : Matrix (Fin 4) (Fin 4) ℂ :=
  ((14 : ℂ)⁻¹) • !![7, -1, 11, -5; -7, -7, 7, 7; -7, 11, 5, -1; -7, -5, -1, -11]

lemma U4_unitary : U4 * U4ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [U4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, map_ofNat]; norm_num)

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, pow_two,
    show (-1 : ℂ) ^ 3 = -1 by norm_num, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private def U4r : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 7 / 14 | 0, 1 => -1 / 14 | 0, 2 => 11 / 14 | 0, 3 => -5 / 14
  | 1, 0 => -7 / 14 | 1, 1 => -7 / 14 | 1, 2 => 7 / 14 | 1, 3 => 7 / 14
  | 2, 0 => -7 / 14 | 2, 1 => 11 / 14 | 2, 2 => 5 / 14 | 2, 3 => -1 / 14
  | 3, 0 => -7 / 14 | 3, 1 => -5 / 14 | 3, 2 => -1 / 14 | 3, 3 => -11 / 14

private lemma U4_eq_ofReal (i j : Fin 4) : U4 i j = (U4r i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> (simp [U4, U4r]; ring)

private lemma eval_diag_add_conj (lam mu : Fin 4 → ℝ) (i j : Fin 4) :
    (Matrix.diagonal (fun a => (lam a : ℂ)) + U4 * Matrix.diagonal (fun a => (mu a : ℂ)) * U4ᴴ) i j =
      (((if i.val = j.val then lam i else 0) + ∑ k : Fin 4, U4r i k * mu k * U4r j k : ℝ) : ℂ) := by
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ∀ k : Fin 4, (∑ x : Fin 4, U4 i x * (if x = k then (mu x : ℂ) else 0)) * star (U4 j k) =
      ((U4r i k * mu k * U4r j k : ℝ) : ℂ) := fun k => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U4_eq_ofReal,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp only [h1, ← Complex.ofReal_sum, Complex.ofReal_add]
  congr 1; by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

private lemma U4_farkas_perm_nonneg (σ : Equiv.Perm (Fin 4)) :
    let l1 : Fin 4 → ℝ := fun | 0 => 0 | _ => 1
    let m1 : Fin 4 → ℝ := fun | 1 => 1 | _ => 0
    let l2 : Fin 4 → ℝ := fun | 2 => 0 | _ => 1
    let m2 : Fin 4 → ℝ := fun | 3 => 1 | _ => 0
    let l3 : Fin 4 → ℝ := fun | 0 => 0 | 1 => 0 | _ => 1
    let m3 : Fin 4 → ℝ := fun | 0 => 1 | 3 => 1 | _ => 0
    let l4 : Fin 4 → ℝ := fun | 0 => 0 | 3 => 0 | _ => 1
    let m4 : Fin 4 → ℝ := fun | 0 => 1 | 1 => 1 | _ => 0
    0 ≤ ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
         (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ)))).re := by
  intro l1 m1 l2 m2 l3 m3 l4 m4
  have hcast : ∀ (l m : Fin 4 → ℝ),
      ∏ i : Fin 4, ((l i : ℂ) + (m (σ i) : ℂ)) = ((∏ i : Fin 4, (l i + m (σ i)) : ℝ) : ℂ) := fun l m => by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => (Complex.ofReal_add _ _).symm
  rw [hcast, hcast, hcast, hcast, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.ofReal_re]
  have hp1 : ∏ i : Fin 4, (l1 i + m1 (σ i)) = if σ 0 = 1 then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m1 x = if x = 1 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l1, hm, zero_add]
    by_cases h0 : σ 0 = 1
    · have h1 : σ 1 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      have h2 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      have h3 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
      rw [if_pos h0, if_neg h1, if_neg h2, if_neg h3]; norm_num
    · rw [if_neg h0]; ring
  have hp2 : ∏ i : Fin 4, (l2 i + m2 (σ i)) = if σ 2 = 3 then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m2 x = if x = 3 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l2, hm, zero_add]
    by_cases h2 : σ 2 = 3
    · have h0 : σ 0 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h1 : σ 1 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h3 : σ 3 ≠ 3 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
      rw [if_pos h2, if_neg h0, if_neg h1, if_neg h3]; norm_num
    · rw [if_neg h2]; ring
  have hp3 : ∏ i : Fin 4, (l3 i + m3 (σ i)) =
      if (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3) then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m3 x = if x = 0 ∨ x = 3 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l3, hm, zero_add]
    by_cases h01 : (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3)
    · rcases h01 with ⟨h0, h1⟩
      have h01ne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h2 : ¬ (σ 2 = 0 ∨ σ 2 = 3) := by
        have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h21 : σ 2 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        all_goals first | exact h01ne (h0.trans h1.symm) | exact h20 (h.trans h0.symm) | exact h21 (h.trans h1.symm)
      have h3 : ¬ (σ 3 = 0 ∨ σ 3 = 3) := by
        have h30 : σ 3 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h31 : σ 3 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        all_goals first | exact h01ne (h0.trans h1.symm) | exact h30 (h.trans h0.symm) | exact h31 (h.trans h1.symm)
      rw [if_pos h0, if_pos h1, if_neg h2, if_neg h3, if_pos ⟨h0, h1⟩]; norm_num
    · rw [if_neg h01]
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 3
      · have h1 : ¬ (σ 1 = 0 ∨ σ 1 = 3) := fun h => h01 ⟨h0, h⟩
        rw [if_pos h0, if_neg h1]; ring
      · rw [if_neg h0]; ring
  have hp4 : ∏ i : Fin 4, (l4 i + m4 (σ i)) =
      if (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1) then 1 else 0 := by
    rw [Fin.prod_univ_four]
    have hm : ∀ x : Fin 4, m4 x = if x = 0 ∨ x = 1 then 1 else 0 := fun x => by fin_cases x <;> rfl
    simp only [l4, hm, zero_add]
    by_cases h03 : (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1)
    · rcases h03 with ⟨h0, h3⟩
      have h03ne : σ 0 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
      have h1 : ¬ (σ 1 = 0 ∨ σ 1 = 1) := by
        have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h13 : σ 1 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
        all_goals first | exact h03ne (h0.trans h3.symm) | exact h10 (h.trans h0.symm) | exact h13 (h.trans h3.symm)
      have h2 : ¬ (σ 2 = 0 ∨ σ 2 = 1) := by
        have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
        have h23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
        rintro (h | h) <;> rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
        all_goals first | exact h03ne (h0.trans h3.symm) | exact h20 (h.trans h0.symm) | exact h23 (h.trans h3.symm)
      rw [if_pos h0, if_neg h1, if_neg h2, if_pos h3, if_pos ⟨h0, h3⟩]; norm_num
    · rw [if_neg h03]
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 1
      · have h3 : ¬ (σ 3 = 0 ∨ σ 3 = 1) := fun h => h03 ⟨h0, h⟩
        rw [if_pos h0, if_neg h3]; ring
      · rw [if_neg h0]; ring
  rw [hp1, hp2, hp3, hp4]
  by_cases h4c : (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 3 = 0 ∨ σ 3 = 1)
  · rw [if_pos h4c]
    rcases h4c with ⟨h0, h3⟩
    rcases h0 with h0 | h0
    · have h3_1 : σ 3 = 1 := h3.resolve_left (fun h => absurd (σ.injective (h0.trans h.symm)) (by decide))
      have hinv3 : σ.symm 3 = 1 ∨ σ.symm 3 = 2 := by
        have hne0 : σ.symm 3 ≠ 0 := fun h => by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, h0] at this; exact absurd this (by decide)
        have hne3 : σ.symm 3 ≠ 3 := fun h => by
          have := congrArg σ h; rw [Equiv.apply_symm_apply, h3_1] at this; exact absurd this (by decide)
        generalize σ.symm 3 = k at hne0 hne3
        fin_cases k
        · exact absurd rfl hne0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne3
      rcases hinv3 with hi1 | hi2
      · have h1_3 : σ 1 = 3 := by rw [← hi1, Equiv.apply_symm_apply]
        have hc3 : (σ 0 = 0 ∨ σ 0 = 3) ∧ (σ 1 = 0 ∨ σ 1 = 3) := ⟨Or.inl h0, Or.inr h1_3⟩
        rw [if_pos hc3]
        split_ifs <;> norm_num
      · have h2_3 : σ 2 = 3 := by rw [← hi2, Equiv.apply_symm_apply]
        rw [if_pos h2_3]
        split_ifs <;> norm_num
    · rw [if_pos h0]
      split_ifs <;> norm_num
  · rw [if_neg h4c]
    split_ifs <;> norm_num

/-- The 4-term `{+1, +1, +1, -1}` `{0, 1}` Farkas witness proves NO eigenvalue-independent
nonnegative permutation weights exist on `S₄` for `U4`! -/
theorem U4_no_eig_indep_weights :
    ¬ ∃ W : Equiv.Perm (Fin 4) → ℝ,
      (∀ σ, 0 ≤ W σ) ∧
      ∀ (lam mu : Fin 4 → ℂ),
        (Matrix.diagonal lam + U4 * Matrix.diagonal mu * U4ᴴ).det =
          ∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, (lam i + mu (σ i)) := by
  rintro ⟨W, hW_nn, hW_eq⟩
  let l1 : Fin 4 → ℝ := fun | 0 => 0 | _ => 1
  let m1 : Fin 4 → ℝ := fun | 1 => 1 | _ => 0
  let l2 : Fin 4 → ℝ := fun | 2 => 0 | _ => 1
  let m2 : Fin 4 → ℝ := fun | 3 => 1 | _ => 0
  let l3 : Fin 4 → ℝ := fun | 0 => 0 | 1 => 0 | _ => 1
  let m3 : Fin 4 → ℝ := fun | 0 => 1 | 3 => 1 | _ => 0
  let l4 : Fin 4 → ℝ := fun | 0 => 0 | 3 => 0 | _ => 1
  let m4 : Fin 4 → ℝ := fun | 0 => 1 | 1 => 1 | _ => 0
  have hd1 : (Matrix.diagonal (fun i => (l1 i : ℂ)) + U4 * Matrix.diagonal (fun i => (m1 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l1, m1,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd2 : (Matrix.diagonal (fun i => (l2 i : ℂ)) + U4 * Matrix.diagonal (fun i => (m2 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l2, m2,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd3 : (Matrix.diagonal (fun i => (l3 i : ℂ)) + U4 * Matrix.diagonal (fun i => (m3 i : ℂ)) * U4ᴴ).det = (1 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l3, m3,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hd4 : (Matrix.diagonal (fun i => (l4 i : ℂ)) + U4 * Matrix.diagonal (fun i => (m4 i : ℂ)) * U4ᴴ).det = (9 / 196 : ℂ) := by
    rw [det_fin_four]
    simp only [eval_diag_add_conj, Fin.sum_univ_four, U4r, l4, m4,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
  have hcomb : ((-3 / 98 : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) *
        ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
         (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
         (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ)))) := by
    have h1 := hW_eq (fun i => (l1 i : ℂ)) (fun i => (m1 i : ℂ)); rw [hd1] at h1
    have h2 := hW_eq (fun i => (l2 i : ℂ)) (fun i => (m2 i : ℂ)); rw [hd2] at h2
    have h3 := hW_eq (fun i => (l3 i : ℂ)) (fun i => (m3 i : ℂ)); rw [hd3] at h3
    have h4 := hW_eq (fun i => (l4 i : ℂ)) (fun i => (m4 i : ℂ)); rw [hd4] at h4
    have hsum : (1 / 196 : ℂ) + 1 / 196 + 1 / 196 - 9 / 196 = ((-3 / 98 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hlin : (1 / 196 : ℂ) + 1 / 196 + 1 / 196 - 9 / 196 =
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
        (∑ σ : Equiv.Perm (Fin 4), (W σ : ℂ) * ∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ))) := by
      linear_combination h1 + h2 + h3 - h4
    rw [← hsum, hlin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hre := congrArg Complex.re hcomb
  rw [Complex.ofReal_re, POVM3.re_sum] at hre
  have hrhs_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin 4),
      ((W σ : ℂ) * ((∏ i : Fin 4, ((l1 i : ℂ) + (m1 (σ i) : ℂ))) +
       (∏ i : Fin 4, ((l2 i : ℂ) + (m2 (σ i) : ℂ))) +
       (∏ i : Fin 4, ((l3 i : ℂ) + (m3 (σ i) : ℂ))) -
       (∏ i : Fin 4, ((l4 i : ℂ) + (m4 (σ i) : ℂ))))).re := by
    refine Finset.sum_nonneg fun σ _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hW_nn σ) (U4_farkas_perm_nonneg σ)
  linarith

/-- **Exact Degree-`n` Monomial Isolation:**
For any `j : Fin n`, evaluating `∏ i, (lam (color i) + mu (σ i))` at `lam a = if a = color j then 0 else 1`
and `mu k = if k = j then 0 else 1` is strictly positive iff `color (σ⁻¹ j) ≠ color j`,
matching the exact degree-`n` monomial `λ_{color(j)} ∏_{k ≠ j} μ_k` (not the degree-2 product `λ_{c(j)} μ_j`). -/
lemma degree_n_monomial_isolation {n s : ℕ} (color : Fin n → Fin s) (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    let lam : Fin s → ℂ := fun a => if a = color j then 0 else 1
    let mu : Fin n → ℂ := fun k => if k = j then 0 else 1
    (∏ i : Fin n, (lam (color i) + mu (σ i))).re ≥ 0 ∧
    (0 < (∏ i : Fin n, (lam (color i) + mu (σ i))).re ↔ color (σ.symm j) ≠ color j) := by
  intro lam mu
  let valR : Fin n → ℝ := fun i => (if color i = color j then 0 else 1) + (if σ i = j then 0 else 1)
  have hcast : ∏ i : Fin n, (lam (color i) + mu (σ i)) = ((∏ i : Fin n, valR i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => by
      dsimp only [lam, mu, valR]
      by_cases h1 : color i = color j <;> by_cases h2 : σ i = j <;> simp [h1, h2]
  rw [hcast, Complex.ofReal_re]
  have hnn : ∀ i : Fin n, 0 ≤ valR i := fun i => by
    dsimp only [valR]; by_cases h1 : color i = color j <;> by_cases h2 : σ i = j <;> simp [h1, h2]
  refine ⟨Finset.prod_nonneg fun i _ => hnn i, ?_⟩
  constructor
  · intro hpos heq
    have hzero : valR (σ.symm j) = 0 := by simp [valR, heq]
    have hp0 : ∏ i : Fin n, valR i = 0 := Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) hzero
    linarith
  · intro hne
    refine Finset.prod_pos fun i _ => ?_
    dsimp only [valR]
    by_cases hσ : σ i = j
    · have hi : i = σ.symm j := by rw [← hσ, Equiv.symm_apply_apply]
      rw [hi]; simp [hne]
    · by_cases h1 : color i = color j <;> simp [h1, hσ]

/-- **Theorem 2 (Exact 3-vs-4 Distinct-Eigenvalue Sharpness Theorem):**
For EVERY `n ≥ 4`, EVERY `s ≥ 4`, and EVERY color assignment `color : Fin n → Fin s` achieving
at least 4 distinct colors (i.e. arbitrary multiplicity partition `(r₁, ..., r_s)` with at least
4 positive parts), there EXISTS a unitary matrix `U_n ∈ U(n)` (`U_n = U4 ⊕ I_{n-4}`) that admits
**NO** eigenvalue-independent nonnegative permutation weights `W : Equiv.Perm (Fin n) → ℝ`
(`W ≥ 0`) reproducing `det(diag(lam ∘ color) + U_n diag(mu) U_nᴴ)` identically in `(lam, mu)`. -/
theorem sharpness_four_distinct_eigenvalues {n s : ℕ} (color : Fin n → Fin s)
    (h4 : 4 ≤ (Finset.univ.image color).card) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧
      ¬ ∃ W : Equiv.Perm (Fin n) → ℝ,
        (∀ σ, 0 ≤ W σ) ∧
        ∀ (lam : Fin s → ℂ) (mu : Fin n → ℂ),
          (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det =
            ∑ σ : Equiv.Perm (Fin n), (W σ : ℂ) * ∏ i : Fin n, (lam (color i) + mu (σ i)) := by
  classical
  -- Pick 4 distinct colors `c : Fin 4 ↪ Fin s` and 4 representatives `idx : Fin 4 ↪ Fin n`
  set Img := Finset.univ.image color
  let cEmb : Fin 4 ↪ Fin s :=
    ⟨fun a => (Img.orderIsoOfFin rfl (Fin.castLE h4 a)).1,
     fun a₁ a₂ h => by
       have h1 := (Img.orderIsoOfFin rfl).injective (Subtype.ext h)
       exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h1)⟩
  have hc_mem : ∀ a : Fin 4, ∃ i : Fin n, color i = cEmb a := fun a => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Img.orderIsoOfFin rfl (Fin.castLE h4 a)).2
    exact ⟨i, hi⟩
  let idxFun : Fin 4 → Fin n := fun a => Classical.choose (hc_mem a)
  have hidx_col : ∀ a : Fin 4, color (idxFun a) = cEmb a := fun a => Classical.choose_spec (hc_mem a)
  have hidx_inj : Function.Injective idxFun := fun a₁ a₂ h =>
    cEmb.injective (by rw [← hidx_col a₁, ← hidx_col a₂, h])
  let idx : Fin 4 ↪ Fin n := ⟨idxFun, hidx_inj⟩
  -- Build `U = U4 ⊕ I_{n-4}` acting as `U4` on `range idx` and `I` outside `range idx`!
  let R4 : Finset (Fin n) := Finset.univ.image idx
  let U : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if hi : i ∈ R4 then
      if hj : j ∈ R4 then
        U4 (Classical.choose (Finset.mem_image.mp hi)) (Classical.choose (Finset.mem_image.mp hj))
      else 0
    else
      if i = j then 1 else 0
  have hU_on4 : ∀ a b : Fin 4, U (idx a) (idx b) = U4 a b := by
    intro a b
    have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hb : idx b ∈ R4 := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    simp only [U, ha, hb, ↓reduceDIte]
    have hca : Classical.choose (Finset.mem_image.mp ha) = a :=
      idx.injective (Classical.choose_spec (Finset.mem_image.mp ha)).2
    have hcb : Classical.choose (Finset.mem_image.mp hb) = b :=
      idx.injective (Classical.choose_spec (Finset.mem_image.mp hb)).2
    rw [hca, hcb]
  have hU_off : ∀ i j : Fin n, (i ∉ R4 ∨ j ∉ R4) → U i j = if i = j then 1 else 0 := by
    intro i j h
    rcases h with hi | hj
    · simp [U, hi]
    · by_cases hi : i ∈ R4
      · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
        simp [U, hi, hj, hne]
      · simp [U, hi]
  have hU_unit : U * Uᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hi : i ∈ R4
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      by_cases hj : j ∈ R4
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
        have hsub : ∑ k : Fin n, U (idx a) k * star (U (idx b) k) =
            ∑ k ∈ R4, U (idx a) k * star (U (idx b) k) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          rw [hU_off (idx a) k (Or.inr hk), if_neg (fun h : idx a = k => hk (h ▸ hi)), zero_mul]
        rw [hsub, Finset.sum_image (fun _ _ _ _ h => idx.injective h)]
        have hterm : ∀ t : Fin 4, U (idx a) (idx t) * star (U (idx b) (idx t)) =
            U4 a t * U4ᴴ t b := fun t => by rw [hU_on4, hU_on4]; rfl
        simp_rw [hterm]
        have h1 := congrFun (congrFun U4_unitary a) b
        simpa [Matrix.mul_apply, Matrix.one_apply, idx.injective.eq_iff] using h1
      · have hne : idx a ≠ j := fun h => hj (h ▸ hi)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ R4
        · rw [hU_off j k (Or.inl hj), if_neg (fun h : j = k => hj (h ▸ hk)), star_zero, mul_zero]
        · rw [hU_off (idx a) k (Or.inr hk), if_neg (fun h : idx a = k => hk (h ▸ hi)), zero_mul]
    · have hterm : ∀ k : Fin n, U i k * star (U j k) = if k = i then star (U j i) else 0 := fun k => by
        rw [hU_off i k (Or.inl hi)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hU_off j i (Or.inr hi)]
      by_cases hij : i = j <;> simp [hij, eq_comm]
  refine ⟨U, hU_unit, ?_⟩
  rintro ⟨W, hW_nn, hW_eq⟩
  -- Step 1: Every `σ` with `W σ ≠ 0` preserves color on EVERY extra column `j ∉ R4`!
  have hW_fix_color : ∀ σ : Equiv.Perm (Fin n), ∀ j : Fin n, j ∉ R4 →
      color (σ.symm j) ≠ color j → W σ = 0 := by
    intro σ j hj hne
    let lam : Fin s → ℂ := fun a => if a = color j then 0 else 1
    let mu : Fin n → ℂ := fun k => if k = j then 0 else 1
    have hrow0 : ∀ l : Fin n, (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ) j l = 0 := by
      intro l
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hUterm : ∀ x : Fin n, (∑ y : Fin n, U j y * if y = x then mu y else 0) * star (U l x) =
          if x = j then mu j * star (U l j) else 0 := fun x => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hU_off j x (Or.inl hj)]
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, Ne.symm hxj]
      simp only [hUterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hjl : j = l <;> simp [hjl, lam, mu]
    have hdet0 : (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero j hrow0
    have hspec := congrArg Complex.re (hW_eq lam mu)
    rw [hdet0, Complex.zero_re, POVM3.re_sum] at hspec
    have hterm_nn : ∀ τ : Equiv.Perm (Fin n),
        0 ≤ ((W τ : ℂ) * ∏ i : Fin n, (lam (color i) + mu (τ i))).re := fun τ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hW_nn τ) (degree_n_monomial_isolation color j τ).1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hterm_nn τ).mp hspec.symm σ (Finset.mem_univ σ)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
    have hpos : 0 < (∏ i : Fin n, (lam (color i) + mu (σ i))).re :=
      (degree_n_monomial_isolation color j σ).2.mpr hne
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  -- Step 2: Every surviving `σ` induces a permutation `τ_σ ∈ S₄` matching color `cEmb a` to column `idx (τ_σ a)`!
  let isGood (σ : Equiv.Perm (Fin n)) : Prop := ∀ j : Fin n, j ∉ R4 → color (σ.symm j) = color j
  have hgood_card : ∀ σ : Equiv.Perm (Fin n), isGood σ → ∀ a : Fin 4,
      ∃! b : Fin 4, color (σ.symm (idx b)) = cEmb a := by
    intro σ hgood a
    -- Count occurrences of color `cEmb a` in `R4` vs outside `R4`:
    set Sa := Finset.univ.filter fun i : Fin n => color i = cEmb a
    have hbij : (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).card = Sa.card := by
      refine Finset.card_bij (fun j _ => σ.symm j) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro i hi; exact ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩
    have hsplit1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a) (p := fun j => j ∈ R4)
    have hsplit2 := Finset.card_filter_add_card_filter_not (s := Sa) (p := fun j => j ∈ R4)
    have houtside : ((Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter fun j => j ∉ R4) =
        Sa.filter fun j => j ∉ R4 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa]
      constructor
      · rintro ⟨h1, h2⟩; rw [hgood j h2] at h1; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; rw [hgood j h2]; exact ⟨h1, h2⟩
    have hSaR4 : (Sa.filter fun j => j ∈ R4) = {idx a} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sa, Finset.mem_singleton]
      constructor
      · rintro ⟨hcol, hR⟩
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
        rw [show color (idx b) = cEmb b from hidx_col b] at hcol
        rw [cEmb.injective hcol]
      · rintro rfl; exact ⟨hidx_col a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    have hcard1 : ((Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter fun j => j ∈ R4).card = 1 := by
      rw [houtside] at hsplit1
      rw [hSaR4, Finset.card_singleton] at hsplit2
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    have hj₀_mem : j₀ ∈ (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter (fun j => j ∈ R4) := by
      rw [hj₀]; exact Finset.mem_singleton_self j₀
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₀_mem).2
    refine ⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀_mem).1).2, fun b' hb' => ?_⟩
    have hmem' : idx b' ∈ (Finset.univ.filter fun j : Fin n => color (σ.symm j) = cEmb a).filter (fun j => j ∈ R4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩,
        Finset.mem_image.mpr ⟨b', Finset.mem_univ b', rfl⟩⟩
    rw [hj₀, Finset.mem_singleton] at hmem'
    exact idx.injective hmem'
  let perm4Of (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin 4) :=
    if hg : isGood σ then
      let f : Fin 4 → Fin 4 := fun a => Classical.choose (hgood_card σ hg a)
      have hf_inj : Function.Injective f := fun a₁ a₂ heq => by
        have h1 : color (σ.symm (idx (f a₁))) = cEmb a₁ := (Classical.choose_spec (hgood_card σ hg a₁)).1
        have h2 : color (σ.symm (idx (f a₂))) = cEmb a₂ := (Classical.choose_spec (hgood_card σ hg a₂)).1
        exact cEmb.injective (by rw [← h1, ← h2, heq])
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    else 1
  -- Push `W` forward to `W4 : Equiv.Perm (Fin 4) → ℝ` and contradict `U4_no_eig_indep_weights`!
  let W4 : Equiv.Perm (Fin 4) → ℝ := fun τ =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => perm4Of σ = τ), W σ
  apply U4_no_eig_indep_weights
  refine ⟨W4, fun τ => Finset.sum_nonneg fun σ _ => hW_nn σ, fun x y => ?_⟩
  let lam : Fin s → ℂ := fun c => if h : ∃ a : Fin 4, cEmb a = c then x (Classical.choose h) else 0
  let mu : Fin n → ℂ := fun j =>
    if h : ∃ b : Fin 4, idx b = j then y (Classical.choose h) else 1 - lam (color j)
  have hlam_c : ∀ a : Fin 4, lam (cEmb a) = x a := fun a => by
    have hex : ∃ t : Fin 4, cEmb t = cEmb a := ⟨a, rfl⟩
    simp only [lam, hex, ↓reduceDIte]
    congr 1; exact cEmb.injective (Classical.choose_spec hex)
  have hmu_b : ∀ b : Fin 4, mu (idx b) = y b := fun b => by
    have hex : ∃ t : Fin 4, idx t = idx b := ⟨b, rfl⟩
    simp only [mu, hex, ↓reduceDIte]
    congr 1; exact idx.injective (Classical.choose_spec hex)
  have hmu_out : ∀ j : Fin n, j ∉ R4 → mu j = 1 - lam (color j) := fun j hj => by
    have hnex : ¬ ∃ b : Fin 4, idx b = j := fun ⟨b, hb⟩ => hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
    simp [mu, hnex]
  -- LHS block-diagonalizes to `(diag x + U4 * diag y * U4ᴴ) ⊕ I_{n-4}`!
  have hlhs : (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ).det =
      (Matrix.diagonal x + U4 * Matrix.diagonal y * U4ᴴ).det := by
    let eR : Fin 4 ⊕ {j : Fin n // j ∉ R4} ≃ Fin n :=
      { toFun := Sum.elim idx Subtype.val
        invFun := fun j => if hj : j ∈ R4 then Sum.inl (Classical.choose (Finset.mem_image.mp hj))
                           else Sum.inr ⟨j, hj⟩
        left_inv := fun z => by cases z with
          | inl a =>
            have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
            simp only [Sum.elim_inl, ha, ↓reduceDIte]
            congr 1; exact idx.injective (Classical.choose_spec (Finset.mem_image.mp ha)).2
          | inr j => simp [j.2]
        right_inv := fun j => by
          by_cases hj : j ∈ R4
          · simp only [hj, ↓reduceDIte, Sum.elim_inl]
            exact (Classical.choose_spec (Finset.mem_image.mp hj)).2
          · simp [hj] }
    rw [← Matrix.det_reindex_self eR.symm]
    have hblk : Matrix.reindex eR.symm eR.symm
        (Matrix.diagonal (fun i => lam (color i)) + U * Matrix.diagonal mu * Uᴴ) =
        Matrix.fromBlocks (Matrix.diagonal x + U4 * Matrix.diagonal y * U4ᴴ) 0 0 1 := by
      ext p q
      cases p with
      | inl a =>
        cases q with
        | inl b =>
          have hidx_a : color (idx a) = cEmb a := hidx_col a
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
            Equiv.coe_fn_mk, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
            Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            idx.injective.eq_iff, hidx_a, hlam_c]
          congr 1
          have hsub : ∀ k : Fin n,
              (∑ t : Fin n, U (idx a) t * if t = k then mu t else 0) * star (U (idx b) k) =
              if k ∈ R4 then U (idx a) k * mu k * star (U (idx b) k) else 0 := fun k => by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hk : k ∈ R4
            · simp [hk]
            · have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
              rw [hU_off (idx a) k (Or.inr hk), if_neg (fun h : idx a = k => hk (h ▸ ha))]; simp [hk]
          rw [Finset.sum_congr rfl (fun k _ => hsub k), ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun k : Fin n => k ∈ R4) = R4 := by ext k; simp
          rw [hf, Finset.sum_image (fun _ _ _ _ h => idx.injective h)]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hU_on4, hmu_b, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        | inr j =>
          have ha : idx a ∈ R4 := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          have hne : idx a ≠ j.1 := fun h => j.2 (h ▸ ha)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, hne, ↓reduceIte, zero_add]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ∈ R4
          · rw [hU_off j.1 k (Or.inl j.2), if_neg (fun h : j.1 = k => j.2 (h ▸ hk)), star_zero, mul_zero]
          · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hU_off (idx a) k (Or.inr hk), if_neg (fun h : idx a = k => hk (h ▸ ha)), zero_mul, zero_mul]
      | inr i =>
        cases q with
        | inl b =>
          have hb : idx b ∈ R4 := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
          have hne : i.1 ≠ idx b := fun h => i.2 (h ▸ hb)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, hne, ↓reduceIte, zero_add]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hU_off i.1 k (Or.inl i.2)]
          by_cases hik : i.1 = k
          · subst hik; rw [hU_off (idx b) i.1 (Or.inr i.2), if_neg hne.symm, star_zero, mul_zero]
          · simp [hik]
        | inr j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eR,
            Equiv.coe_fn_mk, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
            Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hterm : ∀ k : Fin n,
              (∑ t : Fin n, U i.1 t * if t = k then mu t else 0) * star (U j.1 k) =
              if k = i.1 then mu i.1 * (if j.1 = i.1 then 1 else 0) else 0 := fun k => by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              hU_off i.1 k (Or.inl i.2)]
            by_cases hki : k = i.1
            · subst hki; simp [hU_off j.1 i.1 (Or.inl j.2)]
            · simp [hki, Ne.symm hki]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmu_out i.1 i.2]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            simp [hij, hne, Ne.symm hne]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [← hlhs, hW_eq lam mu]
  -- Match RHS via fiberwise sum over `perm4Of`!
  have hfib :
      ∑ τ : Equiv.Perm (Fin 4), (W4 τ : ℂ) * ∏ a : Fin 4, (x a + y (τ a)) =
      ∑ σ : Equiv.Perm (Fin n), (W σ : ℂ) * ∏ a : Fin 4, (x a + y (perm4Of σ a)) := by
    have h1 : ∀ τ : Equiv.Perm (Fin 4),
        (W4 τ : ℂ) * ∏ a : Fin 4, (x a + y (τ a)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => perm4Of σ = τ),
          (W σ : ℂ) * ∏ a : Fin 4, (x a + y (perm4Of σ a)) := fun τ => by
      dsimp only [W4]; rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (g := perm4Of) (fun _ _ => Finset.mem_univ _) _
  rw [hfib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hg : isGood σ
  · congr 1
    -- Split `∏ i : Fin n` into `σ i ∈ R4` and `σ i ∉ R4`
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => σ i ∈ R4)]
    have hout : ∏ i ∈ Finset.univ.filter (fun i : Fin n => σ i ∉ R4), (lam (color i) + mu (σ i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : σ i ∉ R4 := (Finset.mem_filter.mp hi).2
      have hcol : color i = color (σ i) := by
        have := hg (σ i) hnot; simpa using this
      rw [hmu_out (σ i) hnot, ← hcol]; ring
    rw [hout, mul_one]
    symm
    refine Finset.prod_bij (fun a _ => σ.symm (idx (perm4Of σ a))) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨perm4Of σ a, Finset.mem_univ _, rfl⟩⟩
    · intro a₁ _ a₂ _ h
      exact (perm4Of σ).injective (idx.injective (σ.symm.injective h))
    · intro i hi
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      refine ⟨(perm4Of σ).symm b, Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply, hb, Equiv.symm_apply_apply]
    · intro a _
      have hcol : color (σ.symm (idx (perm4Of σ a))) = cEmb a := by
        have hdef : perm4Of σ a = Classical.choose (hgood_card σ hg a) := by
          simp [perm4Of, hg]
        rw [hdef]
        exact (Classical.choose_spec (hgood_card σ hg a)).1
      rw [hcol, Equiv.apply_symm_apply, hlam_c, hmu_b]
  · have hW0 : W σ = 0 := by
      dsimp only [isGood] at hg; push Not at hg
      obtain ⟨j, hj, hne⟩ := hg
      exact hW_fix_color σ j hj hne
    simp [hW0]

end Theorem2

/-! ### Section 4: Theorem 3 — Schur-Complement PSD Minor Dominance & Explicit `F01` Facet -/

section Theorem3

/-- Helper: every Hermitian `k × k` complex matrix is unitarily diagonalizable with real eigenvalues. -/
private lemma exists_unitary_diagonal_of_hermitian {k : ℕ} {X : Matrix (Fin k) (Fin k) ℂ}
    (hX : X.IsHermitian) :
    ∃ (U : Matrix (Fin k) (Fin k) ℂ) (α : Fin k → ℂ),
      U * Uᴴ = 1 ∧ X = U * Matrix.diagonal α * Uᴴ ∧
      (∀ i : Fin k, ((α i).re : ℂ) = α i ∧
        star (fun r => U r i) ⬝ᵥ X.mulVec (fun r => U r i) = α i) := by
  have hmonic : X.charpoly.Monic := Matrix.charpoly_monic X
  have hnatdeg : X.charpoly.natDegree = k := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hsplits : X.charpoly.Splits := IsAlgClosed.splits X.charpoly
  have hcard : X.charpoly.roots.card = k := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hnatdeg]
  let eRoots : Fin k ≃ Fin X.charpoly.roots.toList.length :=
    finCongr (by rw [Multiset.length_toList, hcard])
  let α : Fin k → ℂ := fun i => X.charpoly.roots.toList.get (eRoots i)
  have hchar : X.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hcard, hnatdeg])
    rw [← hprod, ← Multiset.coe_toList X.charpoly.roots, Multiset.map_coe, Multiset.prod_coe]
    symm
    calc ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i))
        = ∏ j : Fin X.charpoly.roots.toList.length,
            (Polynomial.X - Polynomial.C (X.charpoly.roots.toList.get j)) :=
          Fintype.prod_equiv eRoots _ _ (fun _ => rfl)
      _ = (List.ofFn fun j : Fin X.charpoly.roots.toList.length =>
            Polynomial.X - Polynomial.C (X.charpoly.roots.toList.get j)).prod :=
          List.prod_ofFn.symm
      _ = (X.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod := by
          congr 1; exact List.ext_getElem (by simp) (fun i hi _ => by simp)
  have hXnorm : X * Xᴴ = Xᴴ * X := by rw [hX.eq]
  obtain ⟨U, hU, hX_eq⟩ := MarcusDeOliveira3Eig.exists_unitary_diagonal_of_normal_charpoly X α hXnorm hchar
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  refine ⟨U, α, hU, hX_eq, fun i => ?_⟩
  let v : Fin k → ℂ := fun r => U r i
  have hq : star v ⬝ᵥ X.mulVec v = α i := by
    have h1 : (Uᴴ * X * U) i i = α i := by
      rw [hX_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, v]
  exact ⟨hq ▸ POVM3.herm_quad_ofReal hX v, hq⟩

/-- General `k × k` Loewner determinant monotonicity for complex PSD matrices:
if `X ≽ 0` and `Y ≽ 0`, then `0 ≤ X.det.re ≤ (X + Y).det.re` (with zero imaginary parts). -/
lemma det_posSemidef_re_nonneg {k : ℕ} {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.PosSemidef) :
    0 ≤ X.det.re ∧ (X.det.re : ℂ) = X.det := by
  obtain ⟨U, α, hU, hX_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hX.isHermitian
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα : ∀ i : Fin k, 0 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := fun i =>
    ⟨(hα_info i).2 ▸ POVM3.posSemidef_quad_re_nonneg hX _, (hα_info i).1⟩
  have hdet : X.det = ((∏ i : Fin k, (α i).re : ℝ) : ℂ) := by
    rw [hX_eq, Matrix.det_mul, Matrix.det_mul, mul_comm _ Uᴴ.det, ← mul_assoc,
        ← Matrix.det_mul, hU', Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => (hα i).2.symm
  rw [hdet, Complex.ofReal_re]
  exact ⟨Finset.prod_nonneg fun i _ => (hα i).1, rfl⟩

lemma det_add_ge_of_posSemidef {k : ℕ} {X Y : Matrix (Fin k) (Fin k) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    X.det.re ≤ (X + Y).det.re := by
  -- First prove for `X + t • 1` (`t > 0`), then take `t → 0⁺` by continuity!
  have hstrict : ∀ t : ℝ, 0 < t → (X + (t : ℂ) • 1).det.re ≤ (X + (t : ℂ) • 1 + Y).det.re := by
    intro t ht
    let Xt : Matrix (Fin k) (Fin k) ℂ := X + (t : ℂ) • 1
    have hXt_psd : Xt.PosSemidef := by
      rw [POVM3.posSemidef_iff_herm_quad_re]
      refine ⟨hX.isHermitian.add (by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.conjTranspose_apply, eq_comm]), fun v => ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hvv : 0 ≤ (star v ⬝ᵥ v).re := by
        rw [dotProduct, POVM3.re_sum]
        refine Finset.sum_nonneg fun i _ => by simp [mul_comm, Complex.mul_conj, Complex.normSq_nonneg]
      nlinarith [POVM3.posSemidef_quad_re_nonneg hX v]
    obtain ⟨U, α, hU, hXt_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hXt_psd.isHermitian
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hα_pos : ∀ i : Fin k, 0 < (α i).re ∧ ((α i).re : ℂ) = α i := by
      intro i
      let v : Fin k → ℂ := fun r => U r i
      have hvv1 : (star v ⬝ᵥ v).re = 1 := by
        have h1 := congrFun (congrFun hU' i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h2 : star v ⬝ᵥ v = 1 := h1
        rw [h2]; simp
      have hpos : 0 < (star v ⬝ᵥ Xt.mulVec v).re := by
        dsimp only [Xt]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hvv1, mul_one]
        linarith [POVM3.posSemidef_quad_re_nonneg hX v]
      exact ⟨(hα_info i).2 ▸ hpos, (hα_info i).1⟩
    -- Factor `Xt + Y = S * (1 + Z) * Sᴴ` where `S = U * diag(√α_i)` and `Z = S⁻¹ Y (S⁻¹)ᴴ ≽ 0`!
    let S : Matrix (Fin k) (Fin k) ℂ := U * Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ))
    let Sinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (α i).re)⁻¹ : ℂ)) * Uᴴ
    have hSSinv : S * Sinv = 1 := by
      dsimp only [S, Sinv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin k => (Real.sqrt (α i).re : ℂ) * ((Real.sqrt (α i).re)⁻¹ : ℂ)) = fun _ => 1 := by
        funext i
        have hne : (Real.sqrt (α i).re : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hα_pos i).1))
        exact mul_inv_cancel₀ hne
      rw [h1, Matrix.diagonal_one, Matrix.one_mul, hU]
    have hSSh : S * Sᴴ = Xt := by
      dsimp only [S]
      rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      simp only [Pi.star_apply]
      have h1 : (fun i : Fin k => (Real.sqrt (α i).re : ℂ) * star (Real.sqrt (α i).re : ℂ)) = α := by
        funext i
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (le_of_lt (hα_pos i).1), (hα_pos i).2]
      rw [h1, ← Matrix.mul_assoc, ← hXt_eq]
    let Z : Matrix (Fin k) (Fin k) ℂ := Sinv * Y * Sinvᴴ
    have hconj_psd : ∀ T : Matrix (Fin k) (Fin k) ℂ, (T * Y * Tᴴ).PosSemidef := fun T => by
      rw [POVM3.posSemidef_iff_herm_quad_re]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hY.isHermitian.eq, Matrix.mul_assoc], fun v => ?_⟩
      have hq : star v ⬝ᵥ (T * Y * Tᴴ).mulVec v = star (Tᴴ.mulVec v) ⬝ᵥ Y.mulVec (Tᴴ.mulVec v) := by
        have h1 : star v ⬝ᵥ (T * Y * Tᴴ).mulVec v = (star v ᵥ* T) ⬝ᵥ Y.mulVec (Tᴴ.mulVec v) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec]
        have h2 : star v ᵥ* T = star (Tᴴ.mulVec v) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
            Matrix.conjTranspose_apply, star_star]
          refine Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [h1, h2]
      rw [hq]; exact POVM3.posSemidef_quad_re_nonneg hY _
    have hZ_psd : Z.PosSemidef := hconj_psd Sinv
    have hfact : Xt + Y = S * (1 + Z) * Sᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSh]
      congr 1
      symm
      dsimp only [Z]
      have hSinvS : Sinvᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hSSinv, Matrix.conjTranspose_one]
      calc S * (Sinv * Y * Sinvᴴ) * Sᴴ
          = (S * Sinv) * Y * (Sinvᴴ * Sᴴ) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    have h1Z_ge : 1 ≤ (1 + Z).det.re ∧ (((1 + Z).det.re : ℝ) : ℂ) = (1 + Z).det := by
      obtain ⟨W, μ, hW, hZ_eq, hμ_info⟩ := exists_unitary_diagonal_of_hermitian hZ_psd.isHermitian
      have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
      have hμ_nn : ∀ i : Fin k, 0 ≤ (μ i).re ∧ ((μ i).re : ℂ) = μ i := fun i =>
        ⟨(hμ_info i).2 ▸ POVM3.posSemidef_quad_re_nonneg hZ_psd _, (hμ_info i).1⟩
      have h1Z_eq : 1 + Z = W * Matrix.diagonal (fun i => 1 + μ i) * Wᴴ := by
        have h1 : (1 : Matrix (Fin k) (Fin k) ℂ) = W * 1 * Wᴴ := by rw [Matrix.mul_one, hW]
        conv_lhs => rw [h1, hZ_eq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      have hdet1Z : (1 + Z).det = ((∏ i : Fin k, (1 + (μ i).re) : ℝ) : ℂ) := by
        rw [h1Z_eq, Matrix.det_mul, Matrix.det_mul, mul_comm _ Wᴴ.det, ← mul_assoc,
            ← Matrix.det_mul, hW', Matrix.det_one, one_mul, Matrix.det_diagonal, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => by rw [Complex.ofReal_add, Complex.ofReal_one, (hμ_nn i).2]
      rw [hdet1Z, Complex.ofReal_re]
      refine ⟨?_, rfl⟩
      have hprod1 : ∀ s : Finset (Fin k), 1 ≤ ∏ i ∈ s, (1 + (μ i).re) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          nlinarith [(hμ_nn a).1]
      exact hprod1 Finset.univ
    have hdet_eq : (Xt + Y).det = Xt.det * (1 + Z).det := by
      rw [hfact, Matrix.det_mul, Matrix.det_mul, mul_comm (S.det * (1 + Z).det) Sᴴ.det,
          ← mul_assoc, mul_comm Sᴴ.det S.det, ← Matrix.det_mul, hSSh]
    have hXt_det := det_posSemidef_re_nonneg hXt_psd
    have hmul_re : (Xt + Y).det = ((Xt.det.re * (1 + Z).det.re : ℝ) : ℂ) := by
      rw [hdet_eq, Complex.ofReal_mul, hXt_det.2, h1Z_ge.2]
    have hre : (Xt + Y).det.re = Xt.det.re * (1 + Z).det.re := by
      rw [hmul_re, Complex.ofReal_re]
    nlinarith [hXt_det.1, h1Z_ge.1]
  -- Pass `t → 0⁺` via continuity of `t ↦ ((X + t•1 + Y).det - (X + t•1).det).re`!
  let F : ℝ → ℝ := fun t => ((X + (t : ℂ) • 1 + Y).det - (X + (t : ℂ) • 1).det).re
  have hcont : Continuous F := by
    have hdet_cont : ∀ M : Matrix (Fin k) (Fin k) ℂ,
        Continuous (fun t : ℝ => (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det) := by
      intro M
      rw [show (fun t : ℝ => (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det) =
          (fun t : ℝ => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin k, (M + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) (σ i) i) by
        funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
      refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
      refine continuous_finsetProd _ fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : ∀ t : ℝ, (X + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + Y).det =
        ((X + Y) + (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det := fun t => by congr 1; abel
    dsimp only [F]; simp_rw [h1]
    exact Complex.continuous_re.comp ((hdet_cont (X + Y)).sub (hdet_cont X))
  have hF0 : 0 ≤ F 0 := POVM3.nonneg_of_strict_tendsto hcont (fun t ht _ => by
    dsimp only [F]; rw [Complex.sub_re]; linarith [hstrict t ht])
  simpa [F] using hF0

/-- **Theorem 3, Part 1 (5-Line Schur-Complement Gram Identity):**
For unitary `U` partitioned into row blocks `(A1, R1)` and `(A3, R3)` (`A3` invertible),
the Schur complement `S1' = R1 - A1 * A3⁻¹ * R3` satisfies
`S1' * S1'ᴴ = 1 + A1 * (A3ᴴ * A3)⁻¹ * A1ᴴ ≽ 1`. -/
theorem schur_gram_identity {r1 r3 m : ℕ}
    (A1 : Matrix (Fin r1) (Fin r3) ℂ) (R1 : Matrix (Fin r1) (Fin m) ℂ)
    (A3 : Matrix (Fin r3) (Fin r3) ℂ) (R3 : Matrix (Fin r3) (Fin m) ℂ)
    (h11 : A1 * A1ᴴ + R1 * R1ᴴ = 1)
    (h33 : A3 * A3ᴴ + R3 * R3ᴴ = 1)
    (h13 : A1 * A3ᴴ + R1 * R3ᴴ = 0)
    (hA3 : IsUnit A3.det) :
    let S1p := R1 - A1 * A3⁻¹ * R3
    S1p * S1pᴴ = 1 + (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ ∧
    (S1p * S1pᴴ - 1).PosSemidef := by
  intro S1p
  have hR1R3 : R1 * R3ᴴ = -(A1 * A3ᴴ) := eq_neg_of_add_eq_zero_right h13
  have hR3R1 : R3 * R1ᴴ = -(A3 * A1ᴴ) := by
    have h := congrArg Matrix.conjTranspose hR1R3
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg] using h
  have hR1R1 : R1 * R1ᴴ = 1 - A1 * A1ᴴ := eq_sub_of_add_eq' h11
  have hR3R3 : R3 * R3ᴴ = 1 - A3 * A3ᴴ := eq_sub_of_add_eq' h33
  have hA3_inv : A3 * A3⁻¹ = 1 := Matrix.mul_nonsing_inv A3 hA3
  have hA3_inv' : A3⁻¹ * A3 = 1 := Matrix.nonsing_inv_mul A3 hA3
  have hA3h_inv : A3ᴴ * (A3⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hA3_inv', Matrix.conjTranspose_one]
  have hA3h_inv' : (A3⁻¹)ᴴ * A3ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hA3_inv, Matrix.conjTranspose_one]
  have hid : S1p * S1pᴴ = 1 + (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ := by
    dsimp only [S1p]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have t1 : R1 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ)) = -(A1 * A1ᴴ) := by
      calc R1 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ))
          = (R1 * R3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = -(A1 * A3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by rw [hR1R3]
        _ = -(A1 * (A3ᴴ * (A3⁻¹)ᴴ) * A1ᴴ) := by simp [Matrix.mul_assoc]
        _ = -(A1 * A1ᴴ) := by rw [hA3h_inv, Matrix.mul_one]
    have t2 : A1 * A3⁻¹ * R3 * R1ᴴ = -(A1 * A1ᴴ) := by
      calc A1 * A3⁻¹ * R3 * R1ᴴ
          = A1 * A3⁻¹ * (R3 * R1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * (-(A3 * A1ᴴ)) := by rw [hR3R1]
        _ = -(A1 * (A3⁻¹ * A3) * A1ᴴ) := by simp [Matrix.mul_assoc]
        _ = -(A1 * A1ᴴ) := by rw [hA3_inv', Matrix.mul_one]
    have t3 : A1 * A3⁻¹ * R3 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ)) =
        A1 * A3⁻¹ * ((A3⁻¹)ᴴ * A1ᴴ) - A1 * A1ᴴ := by
      calc A1 * A3⁻¹ * R3 * (R3ᴴ * ((A3⁻¹)ᴴ * A1ᴴ))
          = A1 * A3⁻¹ * (R3 * R3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by simp only [Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * (1 - A3 * A3ᴴ) * (A3⁻¹)ᴴ * A1ᴴ := by rw [hR3R3]
        _ = A1 * A3⁻¹ * (A3⁻¹)ᴴ * A1ᴴ - A1 * (A3⁻¹ * A3) * (A3ᴴ * (A3⁻¹)ᴴ) * A1ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = A1 * A3⁻¹ * ((A3⁻¹)ᴴ * A1ᴴ) - A1 * A1ᴴ := by
            rw [hA3_inv', hA3h_inv, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hR1R1, t1, t2, t3]
    abel
  refine ⟨hid, ?_⟩
  rw [hid, add_sub_cancel_left]
  have hmul : (A1 * A3⁻¹) * (A1 * A3⁻¹)ᴴ = ((A1 * A3⁻¹)ᴴ)ᴴ * (A1 * A3⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Theorem 3, Part 2 (Schur-Complement PSD Minor Dominance):**
Given `S1' : r1 × m` with `G = S1' * S1'ᴴ ≽ 1`, there exists an orthonormal row frame
`Q : r1 × m` (`Q * Qᴴ = 1`) such that for EVERY `k`-subset `K ⊆ Fin m`:
`det((Qᴴ * Q)_{K, K}).re ≤ ∑_{|I|=k} |det((S1')_{I, K})|² = det((S1')_{:, K}ᴴ * (S1')_{:, K}).re`! -/
theorem schur_complement_psd_minor_dominance {r1 m : ℕ}
    (S1p : Matrix (Fin r1) (Fin m) ℂ) (hG : (S1p * S1pᴴ - 1).PosSemidef) :
    ∃ Q : Matrix (Fin r1) (Fin m) ℂ, Q * Qᴴ = 1 ∧
      ∀ {k : ℕ} (K : Finset (Fin m)) (hK : K.card = k),
        (submat (Qᴴ * Q) K K hK hK).det.re ≤
        ∑ I : {I : Finset (Fin r1) // I.card = k},
          Complex.normSq (Matrix.det fun i j : Fin k =>
            S1p (I.1.orderIsoOfFin I.2 i).1 (K.orderIsoOfFin hK j).1) := by
  let G : Matrix (Fin r1) (Fin r1) ℂ := S1p * S1pᴴ
  have hG_herm : G.IsHermitian := by
    dsimp only [G]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨U, α, hU, hG_eq, hα_info⟩ := exists_unitary_diagonal_of_hermitian hG_herm
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hα_ge1 : ∀ i : Fin r1, 1 ≤ (α i).re ∧ ((α i).re : ℂ) = α i := by
    intro i
    let v : Fin r1 → ℂ := fun r => U r i
    have hvv1 : star v ⬝ᵥ v = 1 := by
      have h1 := congrFun (congrFun hU' i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, v] using h1
    have hq : star v ⬝ᵥ (G - 1).mulVec v = α i - 1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, (hα_info i).2, hvv1]
    have hnn : 0 ≤ ((α i) - 1).re := hq ▸ POVM3.posSemidef_quad_re_nonneg hG v
    rw [Complex.sub_re, Complex.one_re] at hnn
    exact ⟨by linarith, (hα_info i).1⟩
  let Dinv : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (α i).re)⁻¹ : ℂ))
  let Dsqrt : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => (Real.sqrt (α i).re : ℂ))
  let Q : Matrix (Fin r1) (Fin m) ℂ := Dinv * Uᴴ * S1p
  have hDinv_mul : Dinv * Matrix.diagonal α * Dinvᴴ = 1 := by
    dsimp only [Dinv]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    convert Matrix.diagonal_one
    rename_i i
    have hpos : 0 < (α i).re := by linarith [(hα_ge1 i).1]
    have hne : Real.sqrt (α i).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hαeq : ((α i).re : ℂ) = α i := (hα_ge1 i).2
    have h1 : ((Real.sqrt (α i).re : ℂ)⁻¹) * α i * star ((Real.sqrt (α i).re : ℂ)⁻¹) =
        (((Real.sqrt (α i).re)⁻¹ * (α i).re * (Real.sqrt (α i).re)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← hαeq, Complex.ofReal_re]
      push_cast; ring
    rw [h1, ← Complex.ofReal_one]
    congr 1
    have hsq : Real.sqrt (α i).re * Real.sqrt (α i).re = (α i).re := Real.mul_self_sqrt (le_of_lt hpos)
    field_simp [hne]; nlinarith [hsq]
  have hQ_unit : Q * Qᴴ = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hassoc : Dinv * Uᴴ * S1p * (S1pᴴ * (U * Dinvᴴ)) =
        Dinv * (Uᴴ * G * U) * Dinvᴴ := by
      dsimp only [G]; simp only [Matrix.mul_assoc]
    have hUdiag : Uᴴ * G * U = Matrix.diagonal α := by
      rw [hG_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, Matrix.mul_one]
    rw [hassoc, hUdiag, hDinv_mul]
  have hS1p_fac : S1p = U * Dsqrt * Q := by
    dsimp only [Q, Dsqrt, Dinv]
    have hDD : Dsqrt * Dinv = 1 := by
      dsimp only [Dsqrt, Dinv]
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      rename_i i
      have hne : (Real.sqrt (α i).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by linarith [(hα_ge1 i).1])))
      exact mul_inv_cancel₀ hne
    symm
    calc U * Dsqrt * (Dinv * Uᴴ * S1p)
        = U * (Dsqrt * Dinv) * Uᴴ * S1p := by simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ) * S1p := by rw [hDD, Matrix.mul_one]
      _ = S1p := by rw [hU, Matrix.one_mul]
  refine ⟨Q, hQ_unit, fun {k} K hK => ?_⟩
  let S_K : Matrix (Fin r1) (Fin k) ℂ := fun i j => S1p i (K.orderIsoOfFin hK j).1
  let Q_K : Matrix (Fin r1) (Fin k) ℂ := fun i j => Q i (K.orderIsoOfFin hK j).1
  have hS_K_eq : S_K = U * Dsqrt * Q_K := by
    ext i j
    have h := congrFun (congrFun hS1p_fac i) (K.orderIsoOfFin hK j).1
    simpa [S_K, Q_K, Matrix.mul_apply] using h
  let DΔ : Matrix (Fin r1) (Fin r1) ℂ := Matrix.diagonal (fun i => (Real.sqrt ((α i).re - 1) : ℂ))
  have hDsq_split : (U * Dsqrt)ᴴ * (U * Dsqrt) = 1 + DΔᴴ * DΔ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]
    dsimp only [Dsqrt, DΔ]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Real.mul_self_sqrt (by linarith [(hα_ge1 i).1]),
          Real.mul_self_sqrt (by linarith [(hα_ge1 i).1])]
      push_cast; ring
    · simp [hij]
  have hgram_split : S_Kᴴ * S_K = Q_Kᴴ * Q_K + (DΔ * Q_K)ᴴ * (DΔ * Q_K) := by
    rw [hS_K_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U * Dsqrt)ᴴ,
        hDsq_split, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsubQ : submat (Qᴴ * Q) K K hK hK = Q_Kᴴ * Q_K := by
    ext a b; simp [submat, Q_K, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hle := det_add_ge_of_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self Q_K)
    (Matrix.posSemidef_conjTranspose_mul_self (DΔ * Q_K))
  rw [← hgram_split, ← hsubQ] at hle
  have hcb := congrArg Complex.re (cauchy_binet_gram_det S_K)
  rw [POVM3.re_sum] at hcb
  simp only [Complex.ofReal_re] at hcb
  simpa only [S_K, hcb] using hle

/-- **Theorem 3, Block-Schur Minor Factorization:**
For disjoint `S1, S3 ⊆ Fin n`, `T3 ⊆ Fin n` (`|T3| = |S3|`), `K ⊆ T3ᶜ`, and `I1 ⊆ S1` (`|I1| = |K|`),
if `A3 = U_{S3, T3}` is invertible, then
`|det(U_{I1 ∪ S3, K ∪ T3})|² = |det(A3)|² * |det((S1')_{I1, K})|²`. -/
lemma schur_block_minor_normSq {n r1 r3 k : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (S1 S3 T3 K I1 : Finset (Fin n))
    (hS1 : S1.card = r1) (hS3 : S3.card = r3) (hT3 : T3.card = r3)
    (hK : K.card = k) (hI1 : I1.card = k)
    (hI1S1 : I1 ⊆ S1) (hS13 : Disjoint S1 S3) (hKT3 : Disjoint K T3)
    (hA3 : IsUnit (submat U S3 T3 hS3 hT3).det) :
    let eT3c := T3ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hT3])
    let A1 : Matrix (Fin r1) (Fin r3) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).1 (T3.orderIsoOfFin hT3 j).1
    let R1 : Matrix (Fin r1) (Fin (n - r3)) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).1 (eT3c j).1
    let A3 : Matrix (Fin r3) (Fin r3) ℂ := submat U S3 T3 hS3 hT3
    let R3 : Matrix (Fin r3) (Fin (n - r3)) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).1 (eT3c j).1
    let S1p := R1 - A1 * A3⁻¹ * R3
    let hI1S3 : (I1 ∪ S3).card = k + r3 := by
      rw [Finset.card_union_of_disjoint (hS13.mono_left hI1S1), hI1, hS3]
    let hKT3c : (K ∪ T3).card = k + r3 := by
      rw [Finset.card_union_of_disjoint hKT3, hK, hT3]
    Complex.normSq (submat U (I1 ∪ S3) (K ∪ T3) hI1S3 hKT3c).det =
      Complex.normSq A3.det *
      Complex.normSq (Matrix.det fun i j : Fin k =>
        S1p ((S1.orderIsoOfFin hS1).symm ⟨(I1.orderIsoOfFin hI1 i).1, hI1S1 (I1.orderIsoOfFin hI1 i).2⟩)
            (eT3c.symm ⟨(K.orderIsoOfFin hK j).1,
              Finset.mem_compl.mpr (Finset.disjoint_left.mp hKT3 (K.orderIsoOfFin hK j).2)⟩)) := by
  intro eT3c A1 R1 A3 R3 S1p hI1S3 hKT3c
  have hdisjI : Disjoint I1 S3 := hS13.mono_left hI1S1
  -- Build bijections `Fin k ⊕ Fin r3 ≃ Fin (k + r3)` matching `I1 ∪ S3` and `K ∪ T3`
  let eRow : Fin k ⊕ Fin r3 ≃ Fin (k + r3) :=
    { toFun := Sum.elim
        (fun i => ((I1 ∪ S3).orderIsoOfFin hI1S3).symm
          ⟨(I1.orderIsoOfFin hI1 i).1, Finset.mem_union_left S3 (I1.orderIsoOfFin hI1 i).2⟩)
        (fun j => ((I1 ∪ S3).orderIsoOfFin hI1S3).symm
          ⟨(S3.orderIsoOfFin hS3 j).1, Finset.mem_union_right I1 (S3.orderIsoOfFin hS3 j).2⟩)
      invFun := fun idx =>
        let x := ((I1 ∪ S3).orderIsoOfFin hI1S3 idx)
        if hx : x.1 ∈ I1 then Sum.inl ((I1.orderIsoOfFin hI1).symm ⟨x.1, hx⟩)
        else Sum.inr ((S3.orderIsoOfFin hS3).symm ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
      left_inv := fun z => by cases z with
        | inl i =>
          dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply, dif_pos (I1.orderIsoOfFin hI1 i).2]
          congr 1; exact (I1.orderIsoOfFin hI1).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (S3.orderIsoOfFin hS3 j).1 ∉ I1 :=
            Finset.disjoint_right.mp hdisjI (S3.orderIsoOfFin hS3 j).2
          rw [OrderIso.apply_symm_apply, dif_neg hnot]
          congr 1; exact (S3.orderIsoOfFin hS3).symm_apply_apply j
      right_inv := fun idx => by
        dsimp only
        by_cases hx : ((I1 ∪ S3).orderIsoOfFin hI1S3 idx).1 ∈ I1
        · rw [dif_pos hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]; exact (I1 ∪ S3 |>.orderIsoOfFin hI1S3).symm_apply_apply idx
        · rw [dif_neg hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]; exact (I1 ∪ S3 |>.orderIsoOfFin hI1S3).symm_apply_apply idx }
  let eCol : Fin k ⊕ Fin r3 ≃ Fin (k + r3) :=
    { toFun := Sum.elim
        (fun i => ((K ∪ T3).orderIsoOfFin hKT3c).symm
          ⟨(K.orderIsoOfFin hK i).1, Finset.mem_union_left T3 (K.orderIsoOfFin hK i).2⟩)
        (fun j => ((K ∪ T3).orderIsoOfFin hKT3c).symm
          ⟨(T3.orderIsoOfFin hT3 j).1, Finset.mem_union_right K (T3.orderIsoOfFin hT3 j).2⟩)
      invFun := fun idx =>
        let x := ((K ∪ T3).orderIsoOfFin hKT3c idx)
        if hx : x.1 ∈ K then Sum.inl ((K.orderIsoOfFin hK).symm ⟨x.1, hx⟩)
        else Sum.inr ((T3.orderIsoOfFin hT3).symm ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
      left_inv := fun z => by cases z with
        | inl i =>
          dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply, dif_pos (K.orderIsoOfFin hK i).2]
          congr 1; exact (K.orderIsoOfFin hK).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (T3.orderIsoOfFin hT3 j).1 ∉ K :=
            Finset.disjoint_right.mp hKT3 (T3.orderIsoOfFin hT3 j).2
          rw [OrderIso.apply_symm_apply, dif_neg hnot]
          congr 1; exact (T3.orderIsoOfFin hT3).symm_apply_apply j
      right_inv := fun idx => by
        dsimp only
        by_cases hx : ((K ∪ T3).orderIsoOfFin hKT3c idx).1 ∈ K
        · rw [dif_pos hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]; exact (K ∪ T3 |>.orderIsoOfFin hKT3c).symm_apply_apply idx
        · rw [dif_neg hx]; dsimp only [Sum.elim]
          rw [OrderIso.apply_symm_apply]; exact (K ∪ T3 |>.orderIsoOfFin hKT3c).symm_apply_apply idx }
  let M : Matrix (Fin (k + r3)) (Fin (k + r3)) ℂ := submat U (I1 ∪ S3) (K ∪ T3) hI1S3 hKT3c
  let Mblk : Matrix (Fin k ⊕ Fin r3) (Fin k ⊕ Fin r3) ℂ := M.submatrix eRow eCol
  -- `|det M|² = |det Mblk|²` since `eRow, eCol` differ by a permutation `eCol.trans eRow.symm`
  have hnorm_blk : Complex.normSq M.det = Complex.normSq Mblk.det := by
    have hre : Mblk = (Matrix.reindex eRow.symm eRow.symm M).submatrix id (eCol.trans eRow.symm) := by
      ext p q; simp [Mblk, Matrix.reindex_apply]
    rw [hre, Matrix.det_permute', Matrix.det_reindex_self, map_mul]
    have hsign : Complex.normSq (Equiv.Perm.sign (eCol.trans eRow.symm) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (eCol.trans eRow.symm)) with h | h <;> simp [h]
    rw [hsign, one_mul]
  let B11 : Matrix (Fin k) (Fin k) ℂ := fun i j => U (I1.orderIsoOfFin hI1 i).1 (K.orderIsoOfFin hK j).1
  let B12 : Matrix (Fin k) (Fin r3) ℂ := fun i j => U (I1.orderIsoOfFin hI1 i).1 (T3.orderIsoOfFin hT3 j).1
  let B21 : Matrix (Fin r3) (Fin k) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).1 (K.orderIsoOfFin hK j).1
  have hMblk_eq : Mblk = Matrix.fromBlocks B11 B12 B21 A3 := by
    ext p q
    cases p <;> cases q <;>
      simp [Mblk, M, submat, eRow, eCol, B11, B12, B21, A3]
  have hmul : Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℂ) (-(B12 * A3⁻¹)) 0 (1 : Matrix (Fin r3) (Fin r3) ℂ) *
      Matrix.fromBlocks B11 B12 B21 A3 = Matrix.fromBlocks (B11 - B12 * A3⁻¹ * B21) 0 B21 A3 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul A3 hA3, sub_eq_add_neg]
  have hdet_blk : Mblk.det = A3.det * (B11 - B12 * A3⁻¹ * B21).det := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, one_mul, one_mul, ← hMblk_eq] at h
    rw [h, mul_comm]
  have hschur_eq : B11 - B12 * A3⁻¹ * B21 =
      fun i j : Fin k =>
        S1p ((S1.orderIsoOfFin hS1).symm ⟨(I1.orderIsoOfFin hI1 i).1, hI1S1 (I1.orderIsoOfFin hI1 i).2⟩)
            (eT3c.symm ⟨(K.orderIsoOfFin hK j).1,
              Finset.mem_compl.mpr (Finset.disjoint_left.mp hKT3 (K.orderIsoOfFin hK j).2)⟩) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, B11, B12, B21, S1p, R1, A1, R3,
      OrderIso.apply_symm_apply]
  rw [hnorm_blk, hdet_blk, hschur_eq, map_mul]

/-- **Theorem 3, Part 3 (Explicit `n = 6 (2, 2, 2)` Facet `F01`, Including Singular `det A3 = 0` Case):**
For ANY `U ∈ U(6)`, ANY disjoint 2-element row blocks `S1, S3 ⊆ Fin 6`, and ANY partition
`Fin 6 = Y ⊔ Z ⊔ {x1, x2}` (`|Y| = |Z| = 2`, `x1 ≠ x2`),
`q3(Y) ≤ C(2, 0, 2; Y ∪ Z) + C(1, 0, 2; Y ∪ {x1}) + C(1, 0, 2; Y ∪ {x2})`. -/
theorem facet_F01_n6_222 (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : U * Uᴴ = 1)
    (S1 S3 Y Z : Finset (Fin 6)) (x1 x2 : Fin 6)
    (hS1 : S1.card = 2) (hS3 : S3.card = 2) (hY : Y.card = 2) (hZ : Z.card = 2)
    (hS13 : Disjoint S1 S3) (hYZ : Disjoint Y Z)
    (hx1Y : x1 ∉ Y) (hx2Y : x2 ∉ Y) (hx1Z : x1 ∉ Z) (hx2Z : x2 ∉ Z) (hx12 : x1 ≠ x2) :
    let hS1S3 : (S1 ∪ S3).card = 4 := by rw [Finset.card_union_of_disjoint hS13, hS1, hS3]
    let hYZ4 : (Y ∪ Z).card = 4 := by rw [Finset.card_union_of_disjoint hYZ, hY, hZ]
    let hYx1 : (insert x1 Y).card = 3 := by rw [Finset.card_insert_of_notMem hx1Y, hY]
    let hYx2 : (insert x2 Y).card = 3 := by rw [Finset.card_insert_of_notMem hx2Y, hY]
    Complex.normSq (submat U S3 Y hS3 hY).det ≤
      Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det +
      (∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.1 S3) (insert x1 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx1).det) +
      (∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.1 S3) (insert x2 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx2).det) := by
  intro hS1S3 hYZ4 hYx1 hYx2
  set A3 : Matrix (Fin 2) (Fin 2) ℂ := submat U S3 Y hS3 hY
  by_cases hA3_0 : A3.det = 0
  · -- Trivial singular case `det A3 = 0`
    rw [hA3_0, map_zero]
    have h0 : 0 ≤ Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det := Complex.normSq_nonneg _
    have h1 : 0 ≤ ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.1 S3) (insert x1 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx1).det :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h2 : 0 ≤ ∑ i ∈ S1.attach, Complex.normSq
        (submat U (insert i.1 S3) (insert x2 Y)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx2).det :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  · -- Invertible case `IsUnit A3.det`
    have hA3 : IsUnit A3.det := isUnit_iff_ne_zero.mpr hA3_0
    have hYc_card : Yᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hY]
    set eYc := Yᶜ.orderIsoOfFin hYc_card
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).1 (Y.orderIsoOfFin hY j).1
    let R1 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S1.orderIsoOfFin hS1 i).1 (eYc j).1
    let R3 : Matrix (Fin 2) (Fin 4) ℂ := fun i j => U (S3.orderIsoOfFin hS3 i).1 (eYc j).1
    -- Row-orthonormality block identities from `U * Uᴴ = 1`
    have hrow_ip : ∀ r s : Fin 6,
        (∑ j : Fin 2, U r (Y.orderIsoOfFin hY j).1 * star (U s (Y.orderIsoOfFin hY j).1)) +
        (∑ j : Fin 4, U r (eYc j).1 * star (U s (eYc j).1)) = if r = s then 1 else 0 := by
      intro r s
      have h1 : ∑ j : Fin 2, U r (Y.orderIsoOfFin hY j).1 * star (U s (Y.orderIsoOfFin hY j).1) =
          ∑ x ∈ Y, U r x * star (U s x) := by
        rw [← Finset.sum_coe_sort Y (fun x => U r x * star (U s x))]
        exact Fintype.sum_equiv (Y.orderIsoOfFin hY).toEquiv _ _ fun _ => rfl
      have h2 : ∑ j : Fin 4, U r (eYc j).1 * star (U s (eYc j).1) =
          ∑ x ∈ Yᶜ, U r x * star (U s x) := by
        rw [← Finset.sum_coe_sort Yᶜ (fun x => U r x * star (U s x))]
        exact Fintype.sum_equiv eYc.toEquiv _ _ fun _ => rfl
      rw [h1, h2, Finset.sum_add_sum_compl]
      have hent := congrFun (congrFun hU r) s
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
    have h11 : A1 * A1ᴴ + R1 * R1ᴴ = 1 := by
      ext i j
      have h := hrow_ip (S1.orderIsoOfFin hS1 i).1 (S1.orderIsoOfFin hS1 j).1
      simpa [A1, R1, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Subtype.val_inj, OrderIso.apply_eq_iff_eq] using h
    have h33 : A3 * A3ᴴ + R3 * R3ᴴ = 1 := by
      ext i j
      have h := hrow_ip (S3.orderIsoOfFin hS3 i).1 (S3.orderIsoOfFin hS3 j).1
      simpa [A3, submat, R3, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Subtype.val_inj, OrderIso.apply_eq_iff_eq] using h
    have h13 : A1 * A3ᴴ + R1 * R3ᴴ = 0 := by
      ext i j
      have h := hrow_ip (S1.orderIsoOfFin hS1 i).1 (S3.orderIsoOfFin hS3 j).1
      have hne : (S1.orderIsoOfFin hS1 i).1 ≠ (S3.orderIsoOfFin hS3 j).1 :=
        fun heq => Finset.disjoint_left.mp hS13 (S1.orderIsoOfFin hS1 i).2
          (heq ▸ (S3.orderIsoOfFin hS3 j).2)
      rw [if_neg hne] at h
      simpa [A1, A3, submat, R1, R3, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    let S1p : Matrix (Fin 2) (Fin 4) ℂ := R1 - A1 * A3⁻¹ * R3
    have hG_psd : (S1p * S1pᴴ - 1).PosSemidef := (schur_gram_identity A1 R1 A3 R3 h11 h33 h13 hA3).2
    obtain ⟨Q, hQ, hdom⟩ := schur_complement_psd_minor_dominance S1p hG_psd
    -- Map `Z`, `x1`, `x2` into `Fin 4` via `eYc.symm`
    let KZ : Finset (Fin 4) := Z.attach.image fun z =>
      eYc.symm ⟨z.1, Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ z.2)⟩
    let j1 : Fin 4 := eYc.symm ⟨x1, Finset.mem_compl.mpr hx1Y⟩
    let j2 : Fin 4 := eYc.symm ⟨x2, Finset.mem_compl.mpr hx2Y⟩
    have hKZ_card : KZ.card = 2 := by
      dsimp only [KZ]
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := congrArg (fun idx => (eYc idx).1) h; simpa using this)),
        Finset.card_attach, hZ]
    have hj1_notZ : j1 ∉ KZ := by
      intro hmem
      obtain ⟨⟨z, hz⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have hzx : z = x1 := by have := congrArg (fun idx => (eYc idx).1) heq; simpa [j1] using this
      exact hx1Z (hzx ▸ hz)
    have hj2_notZ : j2 ∉ KZ := by
      intro hmem
      obtain ⟨⟨z, hz⟩, _, heq⟩ := Finset.mem_image.mp hmem
      have hzx : z = x2 := by have := congrArg (fun idx => (eYc idx).1) heq; simpa [j2] using this
      exact hx2Z (hzx ▸ hz)
    have hj12 : j1 ≠ j2 := fun h => hx12 (by have := congrArg (fun idx => (eYc idx).1) h; simpa [j1, j2] using this)
    -- Step 1: 2×4 orthonormal row-frame identity: `det((Qᴴ Q)_{KZ, KZ}).re + (Qᴴ Q)_{j1, j1}.re + (Qᴴ Q)_{j2, j2}.re ≥ 1`!
    have hQ_ge1 : 1 ≤ (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re +
        (submat (Qᴴ * Q) {j1} {j1} (Finset.card_singleton j1) (Finset.card_singleton j1)).det.re +
        (submat (Qᴴ * Q) {j2} {j2} (Finset.card_singleton j2) (Finset.card_singleton j2)).det.re := by
      -- For any `a b : Fin 4`, write `d2 a b := Q 0 a * Q 1 b - Q 1 a * Q 0 b`!
      let d2 (a b : Fin 4) : ℂ := Q 0 a * Q 1 b - Q 1 a * Q 0 b
      have hd2_symm : ∀ a b : Fin 4, Complex.normSq (d2 a b) = Complex.normSq (d2 b a) := fun a b => by
        have h : d2 b a = - d2 a b := by dsimp only [d2]; ring
        rw [h, Complex.normSq_neg]
      have hd2_diag : ∀ a : Fin 4, Complex.normSq (d2 a a) = 0 := fun a => by
        have h : d2 a a = 0 := by dsimp only [d2]; ring
        rw [h, map_zero]
      have hQ00 : ∑ b : Fin 4, Q 0 b * star (Q 0 b) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 0) 0
      have hQ11 : ∑ b : Fin 4, Q 1 b * star (Q 1 b) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 1) 1
      have hQ01 : ∑ b : Fin 4, Q 0 b * star (Q 1 b) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 0) 1
      have hQ10 : ∑ b : Fin 4, Q 1 b * star (Q 0 b) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hQ 1) 0
      have hdiag_sum : ∀ a : Fin 4,
          ((Qᴴ * Q) a a).re = ∑ b : Fin 4, Complex.normSq (d2 a b) := by
        intro a
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum]
        have hC : (∑ b : Fin 4, (Complex.normSq (d2 a b) : ℂ)) = (Qᴴ * Q) a a := by
          have hexp : ∀ b : Fin 4, (Complex.normSq (d2 a b) : ℂ) =
              (Q 0 a * star (Q 0 a)) * (Q 1 b * star (Q 1 b)) +
              (Q 1 a * star (Q 1 a)) * (Q 0 b * star (Q 0 b)) -
              (Q 0 a * star (Q 1 a)) * (Q 1 b * star (Q 0 b)) -
              (Q 1 a * star (Q 0 a)) * (Q 0 b * star (Q 1 b)) := fun b => by
            rw [← Complex.mul_conj, ← Complex.star_def]
            dsimp only [d2]; simp only [star_sub, star_mul']; ring
          simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hQ00, hQ11, hQ01, hQ10]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          ring
        rw [hC]
        have hre : (((Qᴴ * Q) a a).re : ℂ) = (Qᴴ * Q) a a := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          have h0 : star (Q 0 a) * Q 0 a = (Complex.normSq (Q 0 a) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          have h1 : star (Q 1 a) * Q 1 a = (Complex.normSq (Q 1 a) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [h0, h1, ← Complex.ofReal_add, Complex.ofReal_re]
        exact hre
      have htot_sum : ∑ a : Fin 4, ((Qᴴ * Q) a a).re = 2 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum]
        have htr : ∑ a : Fin 4, (((Qᴴ * Q) a a).re : ℂ) = ∑ a : Fin 4, (Qᴴ * Q) a a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          have h0 : star (Q 0 a) * Q 0 a = (Complex.normSq (Q 0 a) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          have h1 : star (Q 1 a) * Q 1 a = (Complex.normSq (Q 1 a) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [h0, h1, ← Complex.ofReal_add, Complex.ofReal_re]
        rw [htr]
        have h2 : ∑ a : Fin 4, (Qᴴ * Q) a a =
            (∑ b : Fin 4, Q 0 b * star (Q 0 b)) + (∑ b : Fin 4, Q 1 b * star (Q 1 b)) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Finset.sum_add_distrib]
          congr 1 <;> (refine Finset.sum_congr rfl fun b _ => mul_comm _ _)
        rw [h2, hQ00, hQ11]; norm_num
      -- Write the 2 elements of `KZ` as `z0, z1` (so `{z0, z1, j1, j2} = Finset.univ`)!
      set z0 : Fin 4 := (KZ.orderIsoOfFin hKZ_card 0).1
      set z1 : Fin 4 := (KZ.orderIsoOfFin hKZ_card 1).1
      have hz01 : z0 ≠ z1 := fun h => by
        have := (KZ.orderIsoOfFin hKZ_card).injective (Subtype.ext h); exact absurd this (by decide)
      have hz0j1 : z0 ≠ j1 := fun h => hj1_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 0).2)
      have hz1j1 : z1 ≠ j1 := fun h => hj1_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 1).2)
      have hz0j2 : z0 ≠ j2 := fun h => hj2_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 0).2)
      have hz1j2 : z1 ≠ j2 := fun h => hj2_notZ (h ▸ (KZ.orderIsoOfFin hKZ_card 1).2)
      have hKZ_pair : KZ = {z0, z1} := by
        ext x; constructor
        · intro hx
          generalize hidx : (KZ.orderIsoOfFin hKZ_card).symm ⟨x, hx⟩ = idx
          have hx_eq : x = (KZ.orderIsoOfFin hKZ_card idx).1 := by rw [← hidx]; simp
          fin_cases idx <;> simp [hx_eq, z0, z1]
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (KZ.orderIsoOfFin hKZ_card 0).2
          · rw [Finset.mem_singleton.mp hx]; exact (KZ.orderIsoOfFin hKZ_card 1).2
      have hU4 : ({z0, z1, j1, j2} : Finset (Fin 4)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [hz01, hz0j1, hz0j2]),
            Finset.card_insert_of_notMem (by simp [hz1j1, hz1j2]),
            Finset.card_insert_of_notMem (by simp [hj12]),
            Finset.card_singleton]
        rfl
      have hsum4 : ∀ f : Fin 4 → ℝ, ∑ a : Fin 4, f a = f z0 + f z1 + f j1 + f j2 := fun f => by
        rw [← hU4,
            Finset.sum_insert (by simp [hz01, hz0j1, hz0j2]),
            Finset.sum_insert (by simp [hz1j1, hz1j2]),
            Finset.sum_insert (by simp [hj12]),
            Finset.sum_singleton]
        ring
      have hdetKZ : (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re = Complex.normSq (d2 z0 z1) := by
        let QKZ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Q i (KZ.orderIsoOfFin hKZ_card j).1
        have hM : submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card = QKZᴴ * QKZ := by
          ext i j; simp [submat, QKZ, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hM, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
            Complex.ofReal_re]
        congr 1
        rw [Matrix.det_fin_two]
        dsimp only [QKZ, d2, z0, z1]; ring
      have hdetj1 : (submat (Qᴴ * Q) {j1} {j1} (Finset.card_singleton j1) (Finset.card_singleton j1)).det.re =
          ((Qᴴ * Q) j1 j1).re := by
        rw [Matrix.det_fin_one]
        have h0 : (({j1} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j1) 0).1 = j1 :=
          Finset.mem_singleton.mp (({j1} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j1) 0).2
        simp [submat, h0]
      have hdetj2 : (submat (Qᴴ * Q) {j2} {j2} (Finset.card_singleton j2) (Finset.card_singleton j2)).det.re =
          ((Qᴴ * Q) j2 j2).re := by
        rw [Matrix.det_fin_one]
        have h0 : (({j2} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j2) 0).1 = j2 :=
          Finset.mem_singleton.mp (({j2} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton j2) 0).2
        simp [submat, h0]
      rw [hdetKZ, hdetj1, hdetj2, hdiag_sum j1, hdiag_sum j2]
      rw [hsum4] at htot_sum
      rw [hdiag_sum z0, hdiag_sum z1, hdiag_sum j1, hdiag_sum j2] at htot_sum
      simp_rw [hsum4] at htot_sum ⊢
      simp only [hd2_diag, hd2_symm z1 z0, hd2_symm j1 z0, hd2_symm j1 z1,
          hd2_symm j2 z0, hd2_symm j2 z1, hd2_symm j2 j1] at htot_sum ⊢
      linarith [Complex.normSq_nonneg (d2 j1 j2)]
    -- Step 2: Combine `hdom` with `schur_block_minor_normSq` for `KZ`, `{j1}`, `{j2}`!
    have hq3_nn : 0 ≤ Complex.normSq A3.det := Complex.normSq_nonneg _
    have hZ_bound : Complex.normSq A3.det * (submat (Qᴴ * Q) KZ KZ hKZ_card hKZ_card).det.re ≤
        Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det := by
      have h1 := mul_le_mul_of_nonneg_left (hdom KZ hKZ_card) hq3_nn
      -- Only one 2-subset of `Fin 2` (`Finset.univ`)!
      have hsum_Z : ∑ I : {I : Finset (Fin 2) // I.card = 2},
            Complex.normSq (Matrix.det fun i j : Fin 2 =>
              S1p (I.1.orderIsoOfFin I.2 i).1 (KZ.orderIsoOfFin hKZ_card j).1) =
          Complex.normSq (Matrix.det fun i j : Fin 2 =>
            S1p ((S1.orderIsoOfFin hS1).symm ⟨(S1.orderIsoOfFin hS1 i).1, (S1.orderIsoOfFin hS1 i).2⟩)
              (eYc.symm ⟨(Z.orderIsoOfFin hZ j).1,
                Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).2)⟩)) := by
        have huniq : (Finset.univ : Finset {I : Finset (Fin 2) // I.card = 2}) =
            {⟨Finset.univ, by decide⟩} := by
          ext ⟨I, hI⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact Finset.eq_univ_of_card I hI
        rw [huniq, Finset.sum_singleton]
        -- Columns `KZ.orderIsoOfFin` and `eYc.symm ∘ Z.orderIsoOfFin` are identical (since `eYc` is order-preserving)!
        have hcol_eq : ∀ j : Fin 2, (KZ.orderIsoOfFin hKZ_card j).1 =
            eYc.symm ⟨(Z.orderIsoOfFin hZ j).1,
              Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).2)⟩ := by
          let f : Fin 2 ↪o KZ :=
            OrderEmbedding.ofStrictMono
              (fun j => ⟨eYc.symm ⟨(Z.orderIsoOfFin hZ j).1,
                Finset.mem_compl.mpr (Finset.disjoint_right.mp hYZ (Z.orderIsoOfFin hZ j).2)⟩,
                Finset.mem_image.mpr ⟨⟨(Z.orderIsoOfFin hZ j).1, (Z.orderIsoOfFin hZ j).2⟩,
                  Finset.mem_attach _ _, rfl⟩⟩)
              (fun a b hab => by
                change eYc.symm _ < eYc.symm _
                rw [eYc.symm.lt_iff_lt]
                exact (Z.orderIsoOfFin hZ).strictMono hab)
          have hsurj : Function.Surjective f := by
            rintro ⟨idx, hidx⟩
            obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hidx
            refine ⟨(Z.orderIsoOfFin hZ).symm ⟨z, hz⟩, Subtype.ext ?_⟩
            change eYc.symm ⟨(Z.orderIsoOfFin hZ ((Z.orderIsoOfFin hZ).symm ⟨z, hz⟩)).1, _⟩ = eYc.symm ⟨z, _⟩
            exact congrArg eYc.symm (Subtype.ext (congrArg (Subtype.val : ↥Z → Fin 6)
              ((Z.orderIsoOfFin hZ).apply_symm_apply ⟨z, hz⟩)))
          let g : Fin 2 ≃o KZ := RelIso.ofSurjective f hsurj
          intro j
          have hEq := congrArg (fun φ : Fin 2 ≃o Fin 2 => (g (φ j)).1)
            (orderIso_fin_eq_refl ((KZ.orderIsoOfFin hKZ_card).trans g.symm))
          simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply, OrderIso.refl_apply] at hEq
          exact hEq
        have hrow_eq : ∀ i : Fin 2, ((Finset.univ : Finset (Fin 2)).orderIsoOfFin (by decide) i).1 = i := by
          intro i
          have hEq := congrArg (fun φ : Fin 2 ≃o Fin 2 => φ i)
            (orderIso_fin_eq_refl ((Finset.univ : Finset (Fin 2)).orderIsoOfFin (by decide) |>.trans
              { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl,
                map_rel_iff' := Iff.rfl }))
          simpa using hEq
        congr 1; congr 1; ext i j
        rw [hcol_eq j, hrow_eq i, OrderIso.symm_apply_apply]
      rw [hsum_Z] at h1
      have hfac := schur_block_minor_normSq U S1 S3 Y Z S1 hS1 hS3 hY hZ hS1
        (Finset.Subset.refl S1) hS13 hYZ.symm hA3
      dsimp only at hfac
      have hZY4 : (Z ∪ Y).card = 4 := by rw [Finset.card_union_of_disjoint hYZ.symm, hZ, hY]
      have hU_eq : Complex.normSq (submat U (S1 ∪ S3) (Z ∪ Y) hS1S3 hZY4).det =
          Complex.normSq (submat U (S1 ∪ S3) (Y ∪ Z) hS1S3 hYZ4).det := by
        have hZY : Z ∪ Y = Y ∪ Z := Finset.union_comm Z Y
        congr 1; congr 1; ext i j
        simp only [submat]
        congr 1
        exact orderIsoOfFin_val_congr (Z ∪ Y) (Y ∪ Z) hZY hZY4 hYZ4 rfl j j rfl
      rw [hU_eq] at hfac
      linarith
    have hx_bound : ∀ (x : Fin 6) (hxY : x ∉ Y) (hYx : (insert x Y).card = 3),
        let jx : Fin 4 := eYc.symm ⟨x, Finset.mem_compl.mpr hxY⟩
        Complex.normSq A3.det * (submat (Qᴴ * Q) {jx} {jx} (Finset.card_singleton jx) (Finset.card_singleton jx)).det.re ≤
        ∑ i ∈ S1.attach, Complex.normSq
          (submat U (insert i.1 S3) (insert x Y)
            (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx).det := by
      intro x hxY hYx jx
      have h1 := mul_le_mul_of_nonneg_left (hdom {jx} (Finset.card_singleton jx)) hq3_nn
      rw [Finset.mul_sum] at h1
      have hsum_x :
          ∑ I : {I : Finset (Fin 2) // I.card = 1},
            Complex.normSq A3.det *
              Complex.normSq (Matrix.det fun i j : Fin 1 =>
                S1p (I.1.orderIsoOfFin I.2 i).1 (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) j).1) =
          ∑ i ∈ S1.attach, Complex.normSq
            (submat U (insert i.1 S3) (insert x Y)
              (by rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 i.2), hS3]) hYx).det := by
        let e1 : {I : Finset (Fin 2) // I.card = 1} ≃ {a : Fin 6 // a ∈ S1} :=
          { toFun := fun I => S1.orderIsoOfFin hS1 (I.1.orderIsoOfFin I.2 0).1
            invFun := fun a => ⟨{(S1.orderIsoOfFin hS1).symm a}, Finset.card_singleton _⟩
            left_inv := fun ⟨I, hI⟩ => Subtype.ext (by
              obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hI
              have h0 : (({t} : Finset (Fin 2)).orderIsoOfFin (Finset.card_singleton t) 0).1 = t :=
                Finset.mem_singleton.mp (({t} : Finset (Fin 2)).orderIsoOfFin (Finset.card_singleton t) 0).2
              simp [h0])
            right_inv := fun a => by
              have h0 : (({(S1.orderIsoOfFin hS1).symm a} : Finset (Fin 2)).orderIsoOfFin
                  (Finset.card_singleton _) 0).1 = (S1.orderIsoOfFin hS1).symm a :=
                Finset.mem_singleton.mp (({(S1.orderIsoOfFin hS1).symm a} : Finset (Fin 2)).orderIsoOfFin
                  (Finset.card_singleton _) 0).2
              simp [h0] }
        rw [← Finset.sum_coe_sort S1.attach]
        let eAtt : {a : Fin 6 // a ∈ S1} ≃ S1.attach :=
          { toFun := fun a => ⟨a, Finset.mem_attach S1 a⟩
            invFun := fun a => a.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine Fintype.sum_equiv (e1.trans eAtt) _ _ fun I => ?_
        set idx : Fin 2 := (I.1.orderIsoOfFin I.2 0).1
        set a := (S1.orderIsoOfFin hS1 idx)
        have hfac := schur_block_minor_normSq U S1 S3 Y {x} {a.1} hS1 hS3 hY
          (Finset.card_singleton x) (Finset.card_singleton a.1)
          (Finset.singleton_subset_iff.mpr a.2) hS13
          (Finset.disjoint_singleton_left.mpr hxY) hA3
        dsimp only at hfac
        have haS3 : ({a.1} ∪ S3).card = 1 + 2 := by
          rw [Finset.card_union_of_disjoint (hS13.mono_left (Finset.singleton_subset_iff.mpr a.2)),
              Finset.card_singleton, hS3]
        have hxY3 : ({x} ∪ Y).card = 1 + 2 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hxY),
              Finset.card_singleton, hY]
        have hInsA : (insert a.1 S3).card = 3 := by
          rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hS13 a.2), hS3]
        have hLHS_eq : Complex.normSq (submat U ({a.1} ∪ S3) ({x} ∪ Y) haS3 hxY3).det =
            Complex.normSq (submat U (insert a.1 S3) (insert x Y) hInsA hYx).det := by
          have hs1 : {a.1} ∪ S3 = insert a.1 S3 := Finset.singleton_union a.1 S3
          have hs2 : {x} ∪ Y = insert x Y := Finset.singleton_union x Y
          refine congrArg Complex.normSq (congrArg Matrix.det (Matrix.ext fun p q => ?_))
          simp only [submat]
          exact congrArg₂ U
            (orderIsoOfFin_val_congr ({a.1} ∪ S3) (insert a.1 S3) hs1 haS3 hInsA rfl p p rfl)
            (orderIsoOfFin_val_congr ({x} ∪ Y) (insert x Y) hs2 hxY3 hYx rfl q q rfl)
        rw [hLHS_eq] at hfac
        have hRHS_eq :
            (Matrix.det fun i j : Fin 1 =>
              S1p (I.1.orderIsoOfFin I.2 i).1 (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) j).1) =
            (Matrix.det fun i j : Fin 1 =>
              S1p ((S1.orderIsoOfFin hS1).symm
                  ⟨(({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) i).1,
                    Finset.singleton_subset_iff.mpr a.2
                      (({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) i).2⟩)
                (eYc.symm ⟨(({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) j).1,
                    Finset.mem_compl.mpr (Finset.disjoint_left.mp (Finset.disjoint_singleton_left.mpr hxY)
                      (({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) j).2)⟩)) := by
          rw [Matrix.det_fin_one, Matrix.det_fin_one]
          have h0j : (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) 0).1 = jx :=
            Finset.mem_singleton.mp (({jx} : Finset (Fin 4)).orderIsoOfFin (Finset.card_singleton jx) 0).2
          have h0a : (({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) 0).1 = a.1 :=
            Finset.mem_singleton.mp (({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) 0).2
          have h0x : (({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) 0).1 = x :=
            Finset.mem_singleton.mp (({x} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton x) 0).2
          rw [h0j]
          congr 1
          · change idx = (S1.orderIsoOfFin hS1).symm ⟨_, _⟩
            have hsub : (⟨(({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) 0).1,
                Finset.singleton_subset_iff.mpr a.2
                  (({a.1} : Finset (Fin 6)).orderIsoOfFin (Finset.card_singleton a.1) 0).2⟩ : ↥S1) = a :=
              Subtype.ext h0a
            rw [hsub]
            exact ((S1.orderIsoOfFin hS1).symm_apply_apply idx).symm
          · dsimp only [jx]
            exact congrArg eYc.symm (Subtype.ext h0x.symm)
        rw [hRHS_eq, ← hfac]
        rfl
      linarith
    have hx1_b := hx_bound x1 hx1Y hYx1
    have hx2_b := hx_bound x2 hx2Y hYx2
    nlinarith [hQ_ge1, hZ_bound, hx1_b, hx2_b, hq3_nn]

end Theorem3

end DPPAndSharpness

end
