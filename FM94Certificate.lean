import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Pure-Integer Fourier–Motzkin Polyhedral Characterization of `P_POVM(3, 3)`

This module provides a completely kernel-checked (ZERO `native_decide`, ZERO `Rat.gcd`,
ZERO `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) constructive backward
Fourier–Motzkin lifting theorem for the `3 × 3` 3-outcome POVM polytope `P_POVM(3, 3)`:

1. Any real 20-vector `v : Fin 20 → ℝ` satisfying all 94 facet inequalities `R7` admits
   nonnegative weights `W : Fin 27 → ℝ` (`∀ c, 0 ≤ W c`) satisfying the exact rank-20 moment
   system `B2 *ᵥ W = v` (and in particular `∑ c, W c = v 0`).
2. All 94 facets are generated from 10 canonical orbit representatives under the 4 involutive
   generators of `S₃(colors) × S₃(positions)` acting linearly on `ℝ²⁰` via exact `20 × 20`
   integer matrices `genMat 0..3`.
-/

open scoped BigOperators

namespace POVM3.FM94

/-! ### Section 1: Pure Integer Vector Operations & Balanced RowTree Lookup -/

/-- Default zero vector of length `d`. -/
def zeroVec (d : Nat) : List Int := List.replicate d 0

/-- Scalar multiplication of an integer vector by `c : Int`. -/
def scaleVec (c : Int) (v : List Int) : List Int := v.map (c * ·)

/-- Elementwise addition of two integer vectors of equal length. -/
def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | _, _ => []

/-- Linear combination `c1 • v1 + c2 • v2`. -/
def combVec (c1 : Int) (v1 : List Int) (c2 : Int) (v2 : List Int) : List Int :=
  addVec (scaleVec c1 v1) (scaleVec c2 v2)

/-- Drop element at index `k` from a list. -/
def dropAt : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- Insert scalar `t : ℝ` at index `k` into `x : Nat → ℝ`. -/
def insertAt (k : Nat) (t : ℝ) (x : Nat → ℝ) (i : Nat) : ℝ :=
  if i < k then x i else if i = k then t else x (i - 1)

/-- Real dot product of an integer list with `x : Nat → ℝ` starting at offset `off`. -/
def dotIntAux : Nat → List Int → (Nat → ℝ) → ℝ
  | _, [], _ => 0
  | off, a :: as, x => (a : ℝ) * x off + dotIntAux (off + 1) as x

/-- Real dot product `∑_i row[i] * x i`. -/
def dotInt (row : List Int) (x : Nat → ℝ) : ℝ := dotIntAux 0 row x

/-- Embed `v : Fin m → ℝ` into `Nat → ℝ` (zero-padded). -/
def padFin {m : Nat} (v : Fin m → ℝ) (i : Nat) : ℝ :=
  if h : i < m then v ⟨i, h⟩ else 0

lemma getD_eq_getElem_of_lt {α : Type*} :
    ∀ (l : List α) (i : Nat) (d : α) (h : i < l.length), l.getD i d = l[i]
  | [], _, _, h => by simp at h
  | a :: _, 0, _, _ => rfl
  | _ :: as, i + 1, d, h => by
      have h' : i < as.length := by simpa using h
      simpa using getD_eq_getElem_of_lt as i d h'

lemma dotIntAux_zeroVec (x : Nat → ℝ) : ∀ (d off : Nat), dotIntAux off (zeroVec d) x = 0
  | 0, _ => rfl
  | d + 1, off => by
      change dotIntAux off (0 :: zeroVec d) x = 0
      simp only [dotIntAux, Int.cast_zero, zero_mul, zero_add]
      exact dotIntAux_zeroVec x d (off + 1)

lemma dotInt_zeroVec (d : Nat) (x : Nat → ℝ) : dotInt (zeroVec d) x = 0 :=
  dotIntAux_zeroVec x d 0

lemma dotIntAux_scaleVec (c : Int) (x : Nat → ℝ) :
    ∀ (v : List Int) (off : Nat), dotIntAux off (scaleVec c v) x = (c : ℝ) * dotIntAux off v x
  | [], _ => by simp [scaleVec, dotIntAux]
  | a :: as, off => by
      change ((c * a : Int) : ℝ) * x off + dotIntAux (off + 1) (scaleVec c as) x =
        (c : ℝ) * ((a : ℝ) * x off + dotIntAux (off + 1) as x)
      rw [Int.cast_mul, dotIntAux_scaleVec c x as (off + 1)]
      ring

lemma dotInt_scaleVec (c : Int) (v : List Int) (x : Nat → ℝ) :
    dotInt (scaleVec c v) x = (c : ℝ) * dotInt v x :=
  dotIntAux_scaleVec c x v 0

lemma dotIntAux_addVec (x : Nat → ℝ) :
    ∀ (u v : List Int) (off : Nat), u.length = v.length →
      dotIntAux off (addVec u v) x = dotIntAux off u x + dotIntAux off v x
  | [], [], _, _ => by simp [addVec, dotIntAux]
  | a :: as, b :: bs, off, h => by
      have h' : as.length = bs.length := by simpa using h
      simp only [addVec, dotIntAux, Int.cast_add]
      rw [dotIntAux_addVec x as bs (off + 1) h']
      ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

lemma dotInt_addVec {u v : List Int} (h : u.length = v.length) (x : Nat → ℝ) :
    dotInt (addVec u v) x = dotInt u x + dotInt v x :=
  dotIntAux_addVec x u v 0 h

lemma length_scaleVec (c : Int) (v : List Int) : (scaleVec c v).length = v.length := by
  simp [scaleVec]

lemma length_addVec : ∀ (u v : List Int), u.length = v.length → (addVec u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
      have h' : as.length = bs.length := by simpa using h
      simp [addVec, length_addVec as bs h']
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma dotInt_combVec {u v : List Int} (h : u.length = v.length) (c1 c2 : Int) (x : Nat → ℝ) :
    dotInt (combVec c1 u c2 v) x = (c1 : ℝ) * dotInt u x + (c2 : ℝ) * dotInt v x := by
  unfold combVec
  have hlen : (scaleVec c1 u).length = (scaleVec c2 v).length := by
    rw [length_scaleVec, length_scaleVec, h]
  rw [dotInt_addVec hlen, dotInt_scaleVec, dotInt_scaleVec]

lemma dotIntAux_insertAt_shift (k : Nat) (t : ℝ) (x : Nat → ℝ) :
    ∀ (v : List Int) (off : Nat), k ≤ off →
      dotIntAux (off + 1) v (insertAt k t x) = dotIntAux off v x
  | [], _, _ => rfl
  | a :: as, off, h => by
      simp only [dotIntAux, insertAt]
      have h1 : ¬ (off + 1 < k) := by omega
      have h2 : ¬ (off + 1 = k) := by omega
      simp only [h1, ↓reduceIte, h2, Nat.add_sub_cancel]
      rw [dotIntAux_insertAt_shift k t x as (off + 1) (by omega)]

lemma dotIntAux_insertAt_dropAt (t : ℝ) (x : Nat → ℝ) :
    ∀ (k off : Nat) (v : List Int), k < v.length →
      dotIntAux off v (insertAt (off + k) t x) =
        dotIntAux off (dropAt k v) x + ((v.getD k 0 : Int) : ℝ) * t
  | 0, off, a :: as, _ => by
      simp only [Nat.add_zero, dotIntAux, dropAt, List.getD_cons_zero]
      have h0 : insertAt off t x off = t := by simp [insertAt]
      rw [h0, dotIntAux_insertAt_shift off t x as off (le_refl _)]
      ring
  | k + 1, off, a :: as, hk => by
      have hk' : k < as.length := by simpa using hk
      simp only [dotIntAux, dropAt, List.getD_cons_succ]
      have h0 : insertAt (off + (k + 1)) t x off = x off := by
        simp only [insertAt]
        have : off < off + (k + 1) := by omega
        simp [this]
      have heq : off + (k + 1) = (off + 1) + k := by omega
      rw [h0, heq, dotIntAux_insertAt_dropAt t x k (off + 1) as hk']
      ring
  | _, _, [], hk => by simp at hk

lemma dotInt_insertAt_dropAt {k : Nat} {v : List Int} (hk : k < v.length) (t : ℝ) (x : Nat → ℝ) :
    dotInt v (insertAt k t x) = dotInt (dropAt k v) x + ((v.getD k 0 : Int) : ℝ) * t := by
  have h := dotIntAux_insertAt_dropAt t x k 0 v hk
  simpa [dotInt] using h

/-! ### Balanced Binary Tree for O(log n) Kernel Certificate Lookup -/

/-- Balanced binary tree storing integer rows of fixed length. -/
inductive RowTree where
  | leaf (v : List Int)
  | branch (l r : RowTree)

/-- Split a list into even-indexed elements `(0, 2, 4, ...)` and odd-indexed elements `(1, 3, 5, ...)`. -/
def splitEvenOdd : List (List Int) → List (List Int) × List (List Int)
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
      let (es, os) := splitEvenOdd rest
      (a :: es, b :: os)

/-- Build a balanced binary tree of depth `≤ fuel` with default `zeroVec d`. -/
def RowTree.fromListAux (d : Nat) : Nat → List (List Int) → RowTree
  | 0, l => .leaf (l.headD (zeroVec d))
  | _ + 1, [] => .leaf (zeroVec d)
  | _ + 1, [v] => .leaf v
  | k + 1, l =>
      let (es, os) := splitEvenOdd l
      .branch (RowTree.fromListAux d k es) (RowTree.fromListAux d k os)

/-- Build a balanced binary tree for up to `2^7 = 128` rows of length `d`. -/
def RowTree.fromList (d : Nat) (l : List (List Int)) : RowTree :=
  RowTree.fromListAux d 7 l

/-- Binary-bit lookup in `RowTree`: list index `n` maps directly to `n`. -/
def RowTree.lookup : RowTree → Nat → List Int
  | .leaf v, _ => v
  | .branch l r, n => if n % 2 = 0 then l.lookup (n / 2) else r.lookup (n / 2)

/-- Predicate holding on every leaf of a `RowTree`. -/
def RowTree.All (P : List Int → Prop) : RowTree → Prop
  | .leaf v => P v
  | .branch l r => l.All P ∧ r.All P

lemma RowTree.all_lookup {P : List Int → Prop} :
    ∀ (t : RowTree), t.All P → ∀ n, P (t.lookup n)
  | .leaf _, h, _ => h
  | .branch l r, ⟨hl, hr⟩, n => by
      simp only [RowTree.lookup]
      split_ifs
      · exact l.all_lookup hl _
      · exact r.all_lookup hr _

lemma mem_splitEvenOdd_fst : ∀ (l : List (List Int)) (x : List Int),
    x ∈ (splitEvenOdd l).1 → x ∈ l
  | [], _, hx => by simp [splitEvenOdd] at hx
  | [a], _, hx => by simpa [splitEvenOdd] using hx
  | a :: b :: rest, x, hx => by
      simp only [splitEvenOdd, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_splitEvenOdd_fst rest x hrest))

lemma mem_splitEvenOdd_snd : ∀ (l : List (List Int)) (x : List Int),
    x ∈ (splitEvenOdd l).2 → x ∈ l
  | [], _, hx => by simp [splitEvenOdd] at hx
  | [_], _, hx => by simp [splitEvenOdd] at hx
  | a :: b :: rest, x, hx => by
      simp only [splitEvenOdd, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_splitEvenOdd_snd rest x hrest))

lemma RowTree.all_fromListAux {P : List Int → Prop} {d : Nat} (h0 : P (zeroVec d)) :
    ∀ (k : Nat) (l : List (List Int)), (∀ r ∈ l, P r) → (RowTree.fromListAux d k l).All P
  | 0, [], _ => by simpa [RowTree.fromListAux, RowTree.All] using h0
  | 0, a :: _, hl => by simpa [RowTree.fromListAux, RowTree.All] using hl a (by simp)
  | _ + 1, [], _ => by simpa [RowTree.fromListAux, RowTree.All] using h0
  | _ + 1, [a], hl => by simpa [RowTree.fromListAux, RowTree.All] using hl a (by simp)
  | k + 1, a :: b :: rest, hl => by
      simp only [RowTree.fromListAux, RowTree.All]
      refine ⟨RowTree.all_fromListAux h0 k _ fun r hr => hl r (mem_splitEvenOdd_fst (a :: b :: rest) r hr),
              RowTree.all_fromListAux h0 k _ fun r hr => hl r (mem_splitEvenOdd_snd (a :: b :: rest) r hr)⟩

lemma RowTree.all_fromList {P : List Int → Prop} {d : Nat} (h0 : P (zeroVec d))
    {l : List (List Int)} (hl : ∀ r ∈ l, P r) : (RowTree.fromList d l).All P :=
  RowTree.all_fromListAux h0 7 l hl

/-! ### Section 2: Certificate Checker and Backward FM Lifting Soundness -/

/-- Sum of scaled rows `∑ (j, c) ∈ terms, c • tree.lookup j`. -/
def sumScaled (tree : RowTree) (d : Nat) : List (Nat × Nat) → List Int
  | [] => zeroVec d
  | (j, c) :: rest => addVec (scaleVec (c : Int) (tree.lookup j)) (sumScaled tree d rest)

lemma length_sumScaled {tree : RowTree} {d : Nat}
    (hlen : tree.All (fun r => r.length = d)) :
    ∀ (terms : List (Nat × Nat)), (sumScaled tree d terms).length = d
  | [] => by simp [sumScaled, zeroVec]
  | (j, c) :: rest => by
      simp only [sumScaled]
      have hj : (scaleVec (c : Int) (tree.lookup j)).length = d := by
        rw [length_scaleVec]; exact tree.all_lookup hlen j
      have hr : (sumScaled tree d rest).length = d := length_sumScaled hlen rest
      rw [length_addVec _ _ (hj.trans hr.symm), hj]

lemma dotInt_sumScaled_nonneg {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x)) :
    ∀ (terms : List (Nat × Nat)), 0 ≤ dotInt (sumScaled tree d terms) x
  | [] => by simp [sumScaled, dotInt_zeroVec]
  | (j, c) :: rest => by
      simp only [sumScaled]
      have hj : (scaleVec (c : Int) (tree.lookup j)).length = d := by
        rw [length_scaleVec]; exact tree.all_lookup hlen j
      have hr : (sumScaled tree d rest).length = d := length_sumScaled hlen rest
      rw [dotInt_addVec (hj.trans hr.symm), dotInt_scaleVec]
      have hc : (0 : ℝ) ≤ ((c : Int) : ℝ) := by positivity
      have hv : 0 ≤ dotInt (tree.lookup j) x := tree.all_lookup hnonneg j
      have hrest : 0 ≤ dotInt (sumScaled tree d rest) x := dotInt_sumScaled_nonneg hlen hnonneg rest
      nlinarith

/-- Check a single integer-cleared cone certificate: `den > 0 ∧ den • target = ∑ c_j • tree[j]`. -/
def checkOneCert (tree : RowTree) (d : Nat) (target : List Int) (cert : Nat × List (Nat × Nat)) : Bool :=
  (cert.1 > 0) && (scaleVec (cert.1 : Int) target == sumScaled tree d cert.2)

lemma checkOneCert_sound {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x))
    {target : List Int} {cert : Nat × List (Nat × Nat)}
    (hok : checkOneCert tree d target cert = true) :
    0 ≤ dotInt target x := by
  simp only [checkOneCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨hden_pos, heq⟩
  have hsum : 0 ≤ dotInt (sumScaled tree d cert.2) x := dotInt_sumScaled_nonneg hlen hnonneg cert.2
  rw [← heq, dotInt_scaleVec] at hsum
  have hd : (0 : ℝ) < ((cert.1 : Int) : ℝ) := by exact_mod_cast hden_pos
  nlinarith

/-- Check that every `(target, cert)` in parallel lists satisfies `checkOneCert`. -/
def checkCertList (tree : RowTree) (d : Nat) :
    List (List Int) → List (Nat × List (Nat × Nat)) → Bool
  | [], [] => true
  | t :: ts, c :: cs => checkOneCert tree d t c && checkCertList tree d ts cs
  | _, _ => false

lemma checkCertList_sound {tree : RowTree} {d : Nat} {x : Nat → ℝ}
    (hlen : tree.All (fun r => r.length = d))
    (hnonneg : tree.All (fun r => 0 ≤ dotInt r x)) :
    ∀ (targets : List (List Int)) (certs : List (Nat × List (Nat × Nat))),
      checkCertList tree d targets certs = true → ∀ target ∈ targets, 0 ≤ dotInt target x
  | [], [], _, _, ht => by simp at ht
  | t :: ts, c :: cs, hok, target, ht => by
      simp only [checkCertList, Bool.and_eq_true] at hok
      simp only [List.mem_cons] at ht
      rcases ht with rfl | hmem
      · exact checkOneCert_sound hlen hnonneg hok.1
      · exact checkCertList_sound hlen hnonneg ts cs hok.2 target hmem
  | [], _ :: _, hok, _, _ => by simp [checkCertList] at hok
  | _ :: _, [], hok, _, _ => by simp [checkCertList] at hok

/-- Construct all raw Fourier–Motzkin projected rows from `prev` eliminating coordinate `elimIdx`. -/
def fmRawTargets (elimIdx : Nat) (prev : List (List Int)) : List (List Int) :=
  let zer := prev.filter (fun r => r.getD elimIdx 0 == 0)
  let pos := prev.filter (fun r => r.getD elimIdx 0 > 0)
  let neg := prev.filter (fun r => r.getD elimIdx 0 < 0)
  let zTargets := zer.map (dropAt elimIdx)
  let pnTargets := pos.flatMap fun rp =>
    let cp := rp.getD elimIdx 0
    neg.map fun rn =>
      let cn := -(rn.getD elimIdx 0)
      combVec cn (dropAt elimIdx rp) cp (dropAt elimIdx rn)
  zTargets ++ pnTargets

/-- Full boolean verifier for one Fourier–Motzkin elimination step. -/
def verifyFMStep (elimIdx dimNext : Nat) (prev next : List (List Int))
    (certs : List (Nat × List (Nat × Nat))) : Bool :=
  (elimIdx <= dimNext) &&
  (prev.all (fun r => r.length == dimNext + 1)) &&
  (next.all (fun r => r.length == dimNext)) &&
  checkCertList (RowTree.fromList dimNext next) dimNext (fmRawTargets elimIdx prev) certs

/-- Elementary real-line Helly / Fourier–Motzkin existence lemma for finite lists of bounds. -/
lemma exists_between_lists (L U : List ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    ∃ t : ℝ, (∀ a ∈ L, a ≤ t) ∧ (∀ b ∈ U, t ≤ b) := by
  induction L with
  | nil =>
      induction U with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons b bs ih =>
          obtain ⟨t, _, ht⟩ := ih (by simp)
          exact ⟨min b t, by simp, fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ht x hx)⟩
  | cons a as ih =>
      obtain ⟨t, htL, htU⟩ := ih (fun x hx b hb => h x (List.mem_cons_of_mem a hx) b hb)
      refine ⟨max a t, fun x hx => ?_, fun b hb => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (htL x hx) (le_max_right _ _)
      · exact max_le (h a (List.mem_cons_self ..) b hb) (htU b hb)

lemma length_dropAt {k : Nat} : ∀ (v : List Int), k < v.length → (dropAt k v).length = v.length - 1
  | [], hk => by simp at hk
  | _ :: xs, hk => by
      cases k with
      | zero => simp [dropAt]
      | succ k' =>
          have hk' : k' < xs.length := by simpa using hk
          simp only [dropAt, List.length_cons, Nat.add_sub_cancel]
          have ih := length_dropAt xs hk'
          omega

/-- **Constructive Backward Fourier–Motzkin Lifting Lemma (Single Step).** -/
theorem fm_step_lift {elimIdx dimNext : Nat} {prev next : List (List Int)}
    {certs : List (Nat × List (Nat × Nat))}
    (hver : verifyFMStep elimIdx dimNext prev next certs = true)
    {x : Nat → ℝ} (hx : ∀ r ∈ next, 0 ≤ dotInt r x) :
    ∃ t : ℝ, ∀ r ∈ prev, 0 ≤ dotInt r (insertAt elimIdx t x) := by
  simp only [verifyFMStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨helim, hprev_len⟩, hnext_len⟩, hcerts⟩
  have htree_len : (RowTree.fromList dimNext next).All (fun r => r.length = dimNext) :=
    RowTree.all_fromList (by simp [zeroVec]) hnext_len
  have htree_nn : (RowTree.fromList dimNext next).All (fun r => 0 ≤ dotInt r x) :=
    RowTree.all_fromList (by simp [dotInt_zeroVec]) hx
  have hraw : ∀ target ∈ fmRawTargets elimIdx prev, 0 ≤ dotInt target x :=
    checkCertList_sound htree_len htree_nn _ _ hcerts
  set pos := prev.filter (fun r => r.getD elimIdx 0 > 0)
  set neg := prev.filter (fun r => r.getD elimIdx 0 < 0)
  let L : List ℝ := pos.map fun rp => -(dotInt (dropAt elimIdx rp) x) / ((rp.getD elimIdx 0 : Int) : ℝ)
  let U : List ℝ := neg.map fun rn => (dotInt (dropAt elimIdx rn) x) / ((-(rn.getD elimIdx 0) : Int) : ℝ)
  have hLU : ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
    intro a ha b hb
    simp only [L, U, List.mem_map] at ha hb
    rcases ha with ⟨rp, hrp, rfl⟩
    rcases hb with ⟨rn, hrn, rfl⟩
    have hrp_mem : rp ∈ prev := (List.mem_filter.mp hrp).1
    have hrn_mem : rn ∈ prev := (List.mem_filter.mp hrn).1
    have hcp_int : 0 < rp.getD elimIdx 0 := by simpa using (List.mem_filter.mp hrp).2
    have hcn_int : 0 < -(rn.getD elimIdx 0) := by
      have hlt : rn.getD elimIdx 0 < 0 := by simpa using (List.mem_filter.mp hrn).2
      omega
    have hcp : (0 : ℝ) < ((rp.getD elimIdx 0 : Int) : ℝ) := by exact_mod_cast hcp_int
    have hcn : (0 : ℝ) < ((-(rn.getD elimIdx 0) : Int) : ℝ) := by exact_mod_cast hcn_int
    have hcomb_mem : combVec (-(rn.getD elimIdx 0)) (dropAt elimIdx rp) (rp.getD elimIdx 0) (dropAt elimIdx rn)
        ∈ fmRawTargets elimIdx prev := by
      simp only [fmRawTargets, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨rp, hrp, rn, hrn, rfl⟩
    have hcomb_nn : 0 ≤ dotInt
        (combVec (-(rn.getD elimIdx 0)) (dropAt elimIdx rp) (rp.getD elimIdx 0) (dropAt elimIdx rn)) x :=
      hraw _ hcomb_mem
    have hdp : (dropAt elimIdx rp).length = dimNext := by
      rw [length_dropAt rp (by rw [hprev_len rp hrp_mem]; omega), hprev_len rp hrp_mem]; omega
    have hdn : (dropAt elimIdx rn).length = dimNext := by
      rw [length_dropAt rn (by rw [hprev_len rn hrn_mem]; omega), hprev_len rn hrn_mem]; omega
    rw [dotInt_combVec (hdp.trans hdn.symm)] at hcomb_nn
    rw [div_le_div_iff₀ hcp hcn]
    linarith
  obtain ⟨t, htL, htU⟩ := exists_between_lists L U hLU
  refine ⟨t, fun r hr => ?_⟩
  have hr_len : elimIdx < r.length := by rw [hprev_len r hr]; omega
  rw [dotInt_insertAt_dropAt hr_len t x]
  rcases lt_trichotomy (r.getD elimIdx 0) 0 with hneg | hzero | hpos
  · have hrn : r ∈ neg := List.mem_filter.mpr ⟨hr, by simpa using hneg⟩
    have hle : t ≤ dotInt (dropAt elimIdx r) x / ((-(r.getD elimIdx 0) : Int) : ℝ) :=
      htU _ (List.mem_map.mpr ⟨r, hrn, rfl⟩)
    have hcn_pos : (0 : ℝ) < ((-(r.getD elimIdx 0) : Int) : ℝ) := by
      have : 0 < -(r.getD elimIdx 0) := by omega
      exact_mod_cast this
    have hmul : t * ((-(r.getD elimIdx 0) : Int) : ℝ) ≤ dotInt (dropAt elimIdx r) x :=
      (le_div_iff₀ hcn_pos).mp hle
    have hcast : ((-(r.getD elimIdx 0) : Int) : ℝ) = -((r.getD elimIdx 0 : Int) : ℝ) := by push_cast; ring
    rw [hcast] at hmul
    linarith
  · have hrz : r ∈ prev.filter (fun r => r.getD elimIdx 0 == 0) :=
      List.mem_filter.mpr ⟨hr, by rw [hzero]; rfl⟩
    have hmem : dropAt elimIdx r ∈ fmRawTargets elimIdx prev := by
      simp only [fmRawTargets, List.mem_append, List.mem_map]
      exact Or.inl ⟨r, hrz, rfl⟩
    have hnn := hraw _ hmem
    simp only [hzero, Int.cast_zero, zero_mul, add_zero]
    exact hnn
  · have hrp : r ∈ pos := List.mem_filter.mpr ⟨hr, by simpa using hpos⟩
    have hle : -(dotInt (dropAt elimIdx r) x) / ((r.getD elimIdx 0 : Int) : ℝ) ≤ t :=
      htL _ (List.mem_map.mpr ⟨r, hrp, rfl⟩)
    have hcp_pos : (0 : ℝ) < ((r.getD elimIdx 0 : Int) : ℝ) := by exact_mod_cast hpos
    have hmul : -(dotInt (dropAt elimIdx r) x) ≤ t * ((r.getD elimIdx 0 : Int) : ℝ) :=
      (div_le_iff₀ hcp_pos).mp hle
    linarith

lemma insertAt_lt {k : Nat} (t : ℝ) (x : Nat → ℝ) {i : Nat} (hi : i < k) :
    insertAt k t x i = x i := by
  simp [insertAt, hi]

/-! ### Section 3: Exact Integer Tables (`B2`, `R0..R7`, and Flattened FM Certificates) -/

private abbrev z0 : Int := 0

private abbrev p1 : Int := 1
private abbrev m1 : Int := -1
private abbrev p2 : Int := 2
private abbrev m2 : Int := -2
private abbrev p3 : Int := 3
private abbrev m3 : Int := -3

/-- Exact `20 × 27` binary moment matrix `B2` (columns ordered lexicographically over `{0,1,2}³`). -/
def B2Matrix : List (List Int) := [
  [p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,p1,p1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,p1,p1,p1,p1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0],
  [p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0],
  [p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,p1,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,p1,z0,z0,p1,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0],
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0]
]

/-- Initial 27 positivity rows `W_c(v, t) ≥ 0` in canonical coloring order `c = 0..26`. -/
def R0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,p1,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,z0,z0,p2,p1,z0,m2,m1,z0,z0,p1,z0,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,m1,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,m1,z0,z0,p1,p1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,z0,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,z0,p1,m1,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0,z0,z0]
]

/-- Active inequality table after FM Step 1 (30 rows in `ℝ^26`). -/
def R1 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,p1,m1,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,p1,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,m1,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,m1,z0,m1,m1,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m2,m1,z0,p2,p1,z0,m1,z0,p1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,m1,m1,z0,p1,p1,z0,m2,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,z0,z0,p1,p1,z0,m1]
]

private def R2_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m2,m1,z0,p2,p1,z0,m1,p1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,m1,m1,z0,p1,p1,z0,m2,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,z0,p1,p1,z0,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,m1,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,m1,z0,m1,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p3,p2,z0,m3,m3,m2,z0,m1,m1,m1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m1,m1,z0,z0,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,z0,m1,z0,z0]
]

private def R2_p1 : List (List Int) := [
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,m1,z0,p1]
]

/-- Active inequality table after FM Step 2 (33 rows in `ℝ^25`). -/
def R2 : List (List Int) := R2_p0 ++ R2_p1

private def R3_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,p1,m1,z0,m1,z0,p1,z0,m1,p1,z0,m1,p2,p1,z0,m2,m1,z0,p1,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,m1,m1],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,p1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,p1,p1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m1,m1,z0,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,p2,p1,z0,p2,p1,z0,m3,m2,m1,z0,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,p1,z0,p1,p1,z0,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,z0,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p2,p1,z0,m2,m2,m1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1]
]

private def R3_p1 : List (List Int) := [
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,z0,p1,p1,z0,p3,p2,z0,m3,m3,m2,z0,m1,m1,p1,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1,m1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m2,p1,p1,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,z0,p1,z0],
  [z0,z0,z0,m1,z0,m1,z0,p1,p1,p1,p1,p1,p1,p2,p1,z0,m2,m2,m2,m2,z0,z0,p1,p1]
]

/-- Active inequality table after FM Step 3 (43 rows in `ℝ^24`). -/
def R3 : List (List Int) := R3_p0 ++ R3_p1

private def R4_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,m1,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m2,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,z0,p1],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0,z0,z0],
  [z0,z0,p1,m1,z0,z0,p1,p1,z0,m1,z0,m1,m2,p1,z0,m1,m1,z0,p1,p2,z0,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,z0,p1,z0,z0,p1,z0,p1,z0]
]

private def R4_p1 : List (List Int) := [
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,p1,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,z0,m1,m1,z0,p1,z0,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m3,m1,z0,p3,p1,z0,z0,z0,p1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m2,m1,z0,p2,p1,z0,m1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,p1,z0,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m2,z0,z0,p2,z0,m1,z0,m1,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,m1,z0,z0,p1,z0,m1,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p1,z0,m1,m1,m1,z0,p1,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,p1,m1,m1,z0,z0,p1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,p1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,p1,p1,p1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1,m1,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p2,p1,m1,m2,m2,m1,p1,m1,m1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,p1,z0,m1,m2,m2,m1,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p2,p2,z0,m2,m3,m2,z0,m1,m1,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1,z0,m1]
]

private def R4_p2 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m2,z0,z0,p2,m1,m2,m1,m1,p1,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,z0,z0,p1,z0,m1,m1,m1,m1,m1,z0,z0,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,p1,p2,z0,z0,z0,z0,m1,m2,m3,p1,p1,p1]
]

/-- Active inequality table after FM Step 4 (69 rows in `ℝ^23`). -/
def R4 : List (List Int) := R4_p0 ++ R4_p1 ++ R4_p2

private def R5_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0,m1],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p1,z0,z0,m2,m1,z0,z0,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m1,m1,z0,z0,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,p1,z0,z0,p1,p1,z0,z0,m2,m1,m1,m2,p1,p1],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0,z0],
  [z0,z0,p1,m1,z0,z0,p1,p1,z0,m1,z0,m1,m2,p1,z0,m1,m1,z0,p1,p2,z0,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,z0,m1,m1,z0,p1,z0,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0,m1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0]
]

private def R5_p1 : List (List Int) := [
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p1,z0,m1,m1,m1,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,p1,z0,m1,m2,m2,m1,z0,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,p1,z0,z0,z0,p1,z0,m1,m1,m1,m1,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p2,p1,z0,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,z0,p1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,p1,p1,p1,z0,z0,z0,m1,p2,p1,m1,m2,m2,m1,p1,m1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p2,p2,z0,m2,m3,m2,z0,m1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,z0,p1,p1,z0,z0,m1,z0,m1,m2,p1,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,m1,z0],
  [z0,z0,p1,m1,z0,z0,z0,p2,p1,m1,z0,z0,m1,p1,p1,z0,m2,m2,m1,p1,z0,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p2,z0,m1,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,z0,p1],
  [z0,z0,p1,m2,z0,z0,z0,p3,p1,m1,z0,z0,z0,p2,p1,z0,m3,m2,m1,z0,p1,p2]
]

private def R5_p2 : List (List Int) := [
  [z0,z0,p1,m1,z0,z0,z0,p1,z0,m1,z0,z0,m1,p1,z0,z0,m1,z0,p1,p1,p1,p1],
  [z0,z0,p1,m1,z0,z0,z0,p2,z0,m1,p1,z0,m1,p1,z0,z0,m3,m1,p1,p1,p1,p1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,m1,z0,p1,p1,z0,m1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,p1,m1,m1,z0,m1,z0,z0,m1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2,z0,z0],
  [z0,z0,z0,m1,z0,p1,z0,p2,p1,z0,m1,z0,p1,z0,z0,z0,m1,m1,m1,m1,p1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,m1,z0,p1,z0,p1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,p1,p1,z0,z0,m1,m1,m1,m1,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p1,z0,z0,m1,m1,z0,z0,p1,p1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,z0,z0,p1,z0,p1,p1,z0,m1,m2,m1,z0,z0,p1],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1,m1,m1],
  [z0,z0,z0,m1,z0,z0,z0,p1,p1,p1,z0,p1,p2,p1,z0,z0,m1,m1,m2,m3,p1,p1]
]

/-- Active inequality table after FM Step 5 (87 rows in `ℝ^22`). -/
def R5 : List (List Int) := R5_p0 ++ R5_p1 ++ R5_p2

private def R6_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3,z0],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1,m1]
]

private def R6_p1 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,m1,z0,p1,p1,z0,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,p1,m1,m1,z0,m1,z0,z0,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,m1,z0,p1,p1,p1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,m1,z0,p1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2,m1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1,m2],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,z0,m1,m1,m1,z0,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,m1,m1,z0,p1,p1,p1,z0,p1]
]

private def R6_p2 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m2,m2,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,m1,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p2,p1,z0,z0,z0,z0,m1,m1,z0,m2,m1,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,m1,m1,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m2,m2,m1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,z0,z0,p2,p1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,z0,p1,z0,m1,z0,m1],
  [z0,p1,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,z0,z0,p1,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,p1,z0,m1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,m1,m1,z0,z0,m1,p1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,p1,m2,m1,p1,m1,m1,z0,p1,p1,z0,m2,p1],
  [z0,z0,p1,z0,p1,z0,p1,z0,m1,m2,z0,m1,m2,z0,m1,m2,z0,p1,p2,p3,z0],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,z0,m1,m2,z0,z0,m1,z0,z0,p1,p2,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,p1,z0,m2,z0,z0,m1,m1,m1,z0,p2,m1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,z0,m1,z0,z0,p1,p2,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,z0,z0,m1,z0,p1,m1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,p1,z0,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,z0,m1,m2,z0,z0,p1,p2,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,z0,z0,m1,z0,m1,z0,p1,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,p1,p1,m1,z0,z0,m1,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,z0,m1,z0,m1,m1,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,z0,p1,m1,z0,z0,p2,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,p1,p1,z0,p1,z0,p1,m1,m2,m1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,m1,m2,m1,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m2,m2,m1,z0,m1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,m2,m1,m1,z0,p2,m1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,p1,p1,m1,m1,m2,m1,p1,m2]
]

private def R6_p3 : List (List Int) := [
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,p1,p1,m1,m1,m2,m1,p1,m1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,m1,z0,p2,p2,p1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,m1,z0,p1,p1,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,p1,z0,m1,m1,z0,p1,z0,m1,p1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,p1,m2,m1,p1,m1,m1,z0,p2,p2,z0,m2,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,z0,m2,z0,z0,m1,z0,z0,m1,m1,m1,z0,p2,z0],
  [z0,z0,p1,z0,z0,z0,z0,p1,p1,m1,z0,z0,m1,z0,p1,z0,m1,m2,m1,p1,m1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,m1,m1,z0,p1,p1,p1,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,m1,m2,p1,z0,z0,z0,m1,m1,m2,z0,p1,p1,p1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,p2,z0,z0,p1,m1,m3,z0,z0,z0,z0,m1,m2,m1,z0,p1,p2,p1],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,m1,m1,z0,p1,p2,p2,p1],
  [z0,z0,p1,z0,p1,z0,z0,p1,m1,m2,p1,z0,m1,z0,m1,m1,m2,z0,p2,p2,p1],
  [z0,z0,z0,z0,p1,p1,z0,p1,z0,m1,m1,z0,p1,m1,m1,m1,z0,z0,z0,z0,p1],
  [z0,p1,z0,z0,z0,p2,z0,z0,z0,z0,m3,m1,p1,m2,m1,z0,p2,p1,z0,m1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,m1,m1,z0,z0,p1,p1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,m1,z0,p1,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,p1,p2,z0,m1,m1,z0,z0,m1,m2,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m1,m2,m2,z0]
]

/-- Active inequality table after FM Step 6 (118 rows in `ℝ^21`). -/
def R6 : List (List Int) := R6_p0 ++ R6_p1 ++ R6_p2 ++ R6_p3

private def R7_p0 : List (List Int) := [
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3],
  [z0,p1,p1,z0,z0,z0,z0,m1,m1,m1,m1,m1,m1,z0,z0,z0,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,z0,z0,z0,p1,z0,m1,m2],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,m1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m3,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,p1,z0,m1,p1,z0,m1,z0,z0,z0,m2,m1,z0,p1],
  [z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,m1,z0,z0,m1,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,m1,z0,p1,p1,z0,m1,m2],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,z0,z0,z0,m1,m1,z0],
  [z0,z0,z0,p1,p1,z0,z0,m1,m1,m1,z0,z0,z0,m1,m1,m1,p1,p1,p1,p1],
  [z0,p1,z0,p1,z0,p1,z0,m2,m1,z0,m2,m1,z0,m2,m1,z0,p3,p2,p1,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,m1,z0,p2,p1,z0,z0]
]

private def R7_p1 : List (List Int) := [
  [z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,z0,z0,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m2,m2,m1,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,z0,p1],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,m1,z0,m1,z0,z0,p2,p1,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,z0,z0,p1,z0,m1,z0],
  [z0,z0,p1,z0,p1,z0,p1,z0,m1,m2,z0,m1,m2,z0,m1,m2,z0,p1,p2,p3],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,m1,z0,z0,m1,z0,z0,p1,p2],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,z0,m1,m2,z0,z0,p1,p2],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,p1,z0,z0,m1,z0,m1,m1,z0],
  [z0,p1,z0,z0,z0,p1,z0,m1,z0,z0,m2,z0,p1,m1,z0,z0,p2,z0,m1,m1],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,z0,p1,z0,m1,m2,m1,z0,p1],
  [z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,p1,z0,z0,p1,z0,m2,z0,z0,m1,z0,z0,m1,m1,m1,z0,p2],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,z0,z0,z0,m1,m2,m2],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m2,m2,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,p1,z0,z0,m1,z0,z0,m1,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,p1,m1,m1,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,m1,m1,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,p1,z0,m1,p1,z0,m1,m2,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m2,m2,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,p1,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,m1,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,p1,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,p1,p1,z0,m1,m2,m2]
]

private def R7_p2 : List (List Int) := [
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,z0,z0,m1,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,p1,z0,z0,z0,m1,z0,p1,p1,z0,m1,m2],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,m1,z0,z0,m1,z0,z0,p2,p1,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,p1,p1,z0,m1,z0,z0,z0,m1,m1,z0],
  [z0,p1,z0,p1,z0,z0,z0,m2,z0,p1,m1,z0,z0,m1,z0,z0,p2,z0,m1,m1],
  [z0,p1,z0,p1,z0,z0,z0,m2,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,p1,z0,m1,z0,z0,m1,z0,z0,m2,z0,p1,p2,z0,m1,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,z0,z0,p1,z0,m1,z0],
  [z0,z0,z0,p1,z0,z0,z0,m1,z0,z0,z0,p1,z0,m1,p1,p1,p1,m1,m2,m1],
  [z0,z0,z0,p1,z0,z0,z0,m1,p1,p1,z0,p1,z0,m1,z0,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,p1,z0,z0,m1,m1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m1,m2,m2],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,z0,z0,p1,z0,p1,z0,m1,z0],
  [z0,p1,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,z0,z0,p1,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,z0,z0,m1,p1,p1,p1,m1,m2,m1],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,z0,m1,m2,z0,z0,m1,z0,z0,p1,p2],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,m1,p1,z0,m2,z0,z0,m1,m1,m1,z0,p2],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,z0,z0,m1,z0,p1,z0,z0,m1,z0,p1],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,m1,p1,p1,m1,z0,p1,z0,m1,m2,m1,p1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,z0,z0,m1,z0,m1,z0,p1],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,p1,p1,m1,z0,z0,m1,m1,m2,m1,p1],
  [z0,p1,z0,z0,z0,z0,z0,m1,z0,z0,m1,p1,p1,z0,p1,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,z0,z0,z0,p1,p1,z0,z0,z0,z0,p1,p1,z0,m2,m2,m1,z0],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,m1,z0,z0,m1,p1,z0,m2,m1,m1,z0,p2],
  [z0,z0,z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,m1,p1,p1,m1,m1,m2,m1,p1],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,m1,z0,p1,z0,p1,p1,m1,m1,m2,m1,p1],
  [z0,z0,p1,z0,z0,z0,z0,p1,p1,m1,z0,z0,m1,z0,p1,z0,m1,m2,m1,p1],
  [z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,m1,p1,p1,m1,z0,z0,p1,m1,m2,m1],
  [z0,z0,z0,z0,p1,z0,z0,p1,p1,m1,z0,p1,z0,z0,z0,m1,m1,m2,m1,p1]
]

/-- Final 94 irredundant facets of `P_POVM(3, 3)` in `ℝ²⁰`. -/
def R7 : List (List Int) := R7_p0 ++ R7_p1 ++ R7_p2

/-- Flattened pure-integer cone certificates for FM Step 1 (30 pairs, elimIdx=20). -/
def certsStep1 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(15,1)]), (1,[(10,1)]), (1,[(11,1)]), (1,[(16,1)]), (1,[(12,1)]),
  (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]), (1,[(13,1)]), (1,[(20,1)]),
  (1,[(14,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)])
]

/-- Flattened pure-integer cone certificates for FM Step 2 (33 pairs, elimIdx=20). -/
def certsStep2 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)])
]

/-- Flattened pure-integer cone certificates for FM Step 3 (47 pairs, elimIdx=20). -/
def certsStep3 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)]), (1,[(33,1)]), (1,[(34,1)]),
  (1,[(35,1)]), (1,[(12,1),(13,1)]), (1,[(12,1),(15,1)]), (1,[(36,1)]), (1,[(37,1)]),
  (1,[(38,1)]), (1,[(39,1)]), (1,[(12,1),(14,1)]), (1,[(12,1),(16,1)]), (1,[(40,1)]),
  (1,[(41,1)]), (1,[(42,1)])
]

/-- Flattened pure-integer cone certificates for FM Step 4 (77 pairs, elimIdx=23). -/
def certsStep4 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)]), (1,[(33,1)]), (1,[(34,1)]),
  (1,[(35,1)]), (1,[(36,1)]), (1,[(37,1)]), (1,[(38,1)]), (1,[(39,1)]),
  (1,[(40,1)]), (1,[(41,1)]), (1,[(42,1)]), (1,[(43,1)]), (1,[(44,1)]),
  (1,[(45,1)]), (1,[(46,1)]), (1,[(47,1)]), (1,[(48,1)]), (1,[(49,1)]),
  (1,[(50,1)]), (1,[(51,1)]), (1,[(52,1)]), (1,[(53,1)]), (1,[(54,1)]),
  (1,[(55,1)]), (1,[(56,1)]), (1,[(57,1)]), (2,[(57,1),(62,1)]), (1,[(58,1)]),
  (1,[(59,1)]), (1,[(60,1)]), (1,[(61,1)]), (2,[(57,1),(62,1)]), (1,[(62,1)]),
  (1,[(63,1)]), (1,[(64,1)]), (1,[(65,1)]), (2,[(65,1),(68,1)]), (2,[(8,1),(57,1),(65,1)]),
  (2,[(8,1),(62,1),(65,1)]), (1,[(66,1)]), (1,[(67,1)]), (2,[(65,1),(68,1)]), (1,[(68,1)]),
  (2,[(8,1),(57,1),(68,1)]), (2,[(8,1),(62,1),(68,1)])
]

private def certsStep5_p0 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)]), (1,[(33,1)]), (1,[(34,1)]),
  (1,[(35,1)]), (1,[(36,1)]), (1,[(37,1)]), (1,[(38,1)]), (1,[(39,1)]),
  (1,[(40,1)]), (1,[(41,1)]), (1,[(42,1)]), (1,[(43,1)]), (1,[(44,1)]),
  (1,[(45,1)]), (1,[(46,1)]), (1,[(47,1)]), (1,[(48,1)]), (1,[(49,1)]),
  (1,[(50,1)]), (1,[(9,1),(10,1)]), (1,[(51,1)]), (1,[(52,1)]), (1,[(9,1),(14,1)]),
  (1,[(10,1),(25,1)]), (1,[(10,1),(26,1)]), (1,[(10,1),(27,1)]), (1,[(14,1),(25,1)]), (1,[(14,1),(26,1)]),
  (1,[(14,1),(27,1)]), (1,[(53,1)]), (1,[(10,1),(13,1)]), (1,[(11,1),(14,1)]), (1,[(12,1),(14,1)]),
  (1,[(13,1),(14,1)]), (1,[(10,1),(31,1)]), (1,[(10,1),(32,1)]), (3,[(10,2),(14,1),(30,1),(84,2)]), (1,[(14,1),(31,1)]),
  (1,[(14,1),(32,1)]), (1,[(14,1),(84,1)]), (1,[(54,1)]), (1,[(10,1),(16,1)]), (1,[(14,1),(15,1)]),
  (1,[(6,1),(7,1),(14,1)]), (1,[(14,1),(16,1)]), (1,[(10,1),(35,1)]), (1,[(10,1),(36,1)]), (3,[(6,3),(10,2),(14,1),(28,1),(33,2)])
]

private def certsStep5_p1 : List (Nat × List (Nat × Nat)) := [
  (1,[(14,1),(35,1)]), (1,[(14,1),(36,1)]), (1,[(6,1),(14,1),(33,1)]), (1,[(55,1)]), (1,[(10,1),(18,1)]),
  (1,[(14,1),(17,1)]), (1,[(6,1),(8,1),(14,1)]), (1,[(14,1),(18,1)]), (1,[(10,1),(37,1)]), (1,[(10,1),(38,1)]),
  (3,[(6,3),(10,2),(14,1),(29,1),(34,2)]), (1,[(14,1),(37,1)]), (1,[(14,1),(38,1)]), (1,[(6,1),(14,1),(34,1)]), (1,[(56,1)]),
  (1,[(57,1)]), (1,[(58,1)]), (1,[(7,1),(21,1)]), (1,[(59,1)]), (1,[(19,1),(28,1)]),
  (1,[(20,1),(28,1)]), (1,[(21,1),(28,1)]), (1,[(19,1),(33,1)]), (1,[(20,1),(33,1)]), (1,[(21,1),(33,1)]),
  (1,[(60,1)]), (1,[(61,1)]), (1,[(62,1)]), (1,[(8,1),(21,1)]), (1,[(63,1)]),
  (1,[(19,1),(29,1)]), (1,[(20,1),(29,1)]), (1,[(21,1),(29,1)]), (1,[(19,1),(34,1)]), (1,[(20,1),(34,1)]),
  (1,[(21,1),(34,1)]), (1,[(64,1)]), (1,[(65,1)]), (1,[(11,1),(21,1)]), (1,[(12,1),(21,1)]),
  (1,[(13,1),(21,1)]), (1,[(19,1),(30,1)]), (1,[(20,1),(30,1)]), (1,[(21,1),(30,1)]), (3,[(19,2),(21,1),(31,1),(84,2)]),
  (3,[(20,2),(21,1),(32,1),(84,2)]), (1,[(21,1),(84,1)]), (1,[(66,1)]), (1,[(67,1)]), (1,[(68,1)]),
  (1,[(7,1),(24,1)]), (1,[(69,1)]), (1,[(22,1),(28,1)]), (1,[(23,1),(28,1)]), (1,[(24,1),(28,1)]),
  (1,[(22,1),(33,1)]), (1,[(23,1),(33,1)]), (1,[(24,1),(33,1)]), (1,[(70,1)]), (1,[(71,1)]),
  (1,[(72,1)]), (1,[(8,1),(24,1)]), (1,[(73,1)]), (1,[(22,1),(29,1)]), (1,[(23,1),(29,1)]),
  (1,[(24,1),(29,1)]), (1,[(22,1),(34,1)]), (1,[(23,1),(34,1)]), (1,[(24,1),(34,1)]), (1,[(74,1)]),
  (1,[(75,1)]), (1,[(11,1),(24,1)]), (1,[(12,1),(24,1)]), (1,[(13,1),(24,1)]), (1,[(22,1),(30,1)]),
  (1,[(23,1),(30,1)]), (1,[(24,1),(30,1)]), (3,[(22,2),(24,1),(31,1),(84,2)]), (3,[(23,2),(24,1),(32,1),(84,2)]), (1,[(24,1),(84,1)])
]

private def certsStep5_p2 : List (Nat × List (Nat × Nat)) := [
  (1,[(76,1)]), (1,[(9,1),(28,1)]), (1,[(77,1)]), (1,[(7,1),(27,1)]), (1,[(9,1),(33,1)]),
  (1,[(25,1),(28,1)]), (1,[(26,1),(28,1)]), (1,[(27,1),(28,1)]), (1,[(25,1),(33,1)]), (1,[(26,1),(33,1)]),
  (1,[(27,1),(33,1)]), (1,[(78,1)]), (1,[(9,1),(29,1)]), (1,[(79,1)]), (1,[(8,1),(27,1)]),
  (1,[(9,1),(34,1)]), (1,[(25,1),(29,1)]), (1,[(26,1),(29,1)]), (1,[(27,1),(29,1)]), (1,[(25,1),(34,1)]),
  (1,[(26,1),(34,1)]), (1,[(27,1),(34,1)]), (1,[(80,1)]), (1,[(9,1),(30,1)]), (1,[(11,1),(27,1)]),
  (1,[(12,1),(27,1)]), (3,[(9,2),(13,1),(27,1),(84,2)]), (1,[(25,1),(30,1)]), (1,[(26,1),(30,1)]), (1,[(27,1),(30,1)]),
  (3,[(25,2),(27,1),(31,1),(84,2)]), (3,[(26,2),(27,1),(32,1),(84,2)]), (1,[(27,1),(84,1)]), (1,[(81,1)]), (1,[(13,1),(28,1)]),
  (1,[(11,1),(33,1)]), (3,[(7,2),(12,1),(33,1),(84,2)]), (1,[(13,1),(33,1)]), (1,[(28,1),(31,1)]), (1,[(28,1),(32,1)]),
  (3,[(28,2),(30,1),(33,1),(84,2)]), (1,[(31,1),(33,1)]), (1,[(32,1),(33,1)]), (1,[(33,1),(84,1)]), (1,[(82,1)]),
  (1,[(13,1),(29,1)]), (1,[(11,1),(34,1)]), (3,[(8,2),(12,1),(34,1),(84,2)]), (1,[(13,1),(34,1)]), (1,[(29,1),(31,1)]),
  (1,[(29,1),(32,1)]), (3,[(29,2),(30,1),(34,1),(84,2)]), (1,[(31,1),(34,1)]), (1,[(32,1),(34,1)]), (1,[(34,1),(84,1)]),
  (1,[(83,1)]), (1,[(13,1),(30,1)]), (1,[(11,1),(84,1)]), (1,[(12,1),(84,1)]), (1,[(13,1),(84,1)]),
  (1,[(30,1),(31,1)]), (1,[(30,1),(32,1)]), (1,[(30,1),(84,1)]), (1,[(31,1),(84,1)]), (1,[(32,1),(84,1)]),
  (1,[(84,2)]), (1,[(85,1)]), (1,[(16,1),(28,1)]), (1,[(15,1),(33,1)]), (1,[(6,1),(7,1),(33,1)]),
  (1,[(16,1),(33,1)]), (1,[(28,1),(35,1)]), (1,[(28,1),(36,1)]), (1,[(6,1),(28,1),(33,1)]), (1,[(33,1),(35,1)]),
  (1,[(33,1),(36,1)]), (1,[(6,1),(33,2)]), (1,[(86,1)]), (1,[(18,1),(29,1)]), (1,[(17,1),(34,1)])
]

private def certsStep5_p3 : List (Nat × List (Nat × Nat)) := [
  (1,[(6,1),(8,1),(34,1)]), (1,[(18,1),(34,1)]), (1,[(29,1),(37,1)]), (1,[(29,1),(38,1)]), (1,[(6,1),(29,1),(34,1)]),
  (1,[(34,1),(37,1)]), (1,[(34,1),(38,1)]), (1,[(6,1),(34,2)])
]

/-- Flattened pure-integer cone certificates for FM Step 5 (248 pairs, elimIdx=21). -/
def certsStep5 : List (Nat × List (Nat × Nat)) := certsStep5_p0 ++ certsStep5_p1 ++ certsStep5_p2 ++ certsStep5_p3

private def certsStep6_p0 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)]), (1,[(33,1)]), (1,[(34,1)]),
  (1,[(35,1)]), (1,[(36,1)]), (1,[(37,1)]), (1,[(38,1)]), (1,[(39,1)]),
  (1,[(40,1)]), (1,[(41,1)]), (1,[(42,1)]), (1,[(43,1)]), (1,[(44,1)]),
  (1,[(45,1)]), (1,[(46,1)]), (1,[(47,1)]), (1,[(48,1)]), (1,[(49,1)]),
  (1,[(50,1)]), (1,[(51,1)]), (1,[(52,1)]), (1,[(53,1)]), (1,[(54,1)]),
  (1,[(55,1)]), (1,[(56,1)]), (1,[(57,1)]), (1,[(58,1)]), (1,[(59,1)]),
  (1,[(60,1)]), (1,[(61,1)]), (1,[(62,1)]), (1,[(8,1),(10,1)]), (1,[(63,1)]),
  (1,[(6,1),(19,1)]), (1,[(64,1)]), (1,[(10,1),(19,1)]), (1,[(19,1),(24,1)]), (1,[(65,1)]),
  (1,[(66,1)]), (1,[(8,1),(37,1)]), (1,[(6,1),(46,1)]), (1,[(6,1),(8,1),(20,1)]), (1,[(10,1),(46,1)]),
  (1,[(67,1)]), (1,[(68,1)]), (1,[(69,1)]), (1,[(70,1)]), (1,[(71,1)])
]

private def certsStep6_p1 : List (Nat × List (Nat × Nat)) := [
  (1,[(7,1),(20,1)]), (1,[(72,1)]), (1,[(7,1),(29,1)]), (1,[(73,1)]), (1,[(7,1),(37,1)]),
  (1,[(74,1)]), (1,[(20,1),(30,1)]), (1,[(20,1),(31,1)]), (1,[(20,1),(33,1)]), (1,[(75,1)]),
  (1,[(5,1),(10,1)]), (1,[(10,1),(11,1)]), (1,[(76,1)]), (1,[(6,1),(22,1)]), (1,[(10,1),(17,1)]),
  (1,[(10,1),(22,1)]), (1,[(22,1),(24,1)]), (1,[(10,1),(38,1)]), (1,[(10,1),(39,1)]), (2,[(10,1),(11,1),(37,1),(40,1)]),
  (3,[(6,2),(10,1),(43,1),(117,2)]), (1,[(6,1),(11,1),(20,1)]), (1,[(10,1),(117,1)]), (1,[(77,1)]), (1,[(78,1)]),
  (1,[(79,1)]), (1,[(12,1),(13,1)]), (1,[(12,1),(15,1)]), (1,[(80,1)]), (1,[(12,1),(21,1)]),
  (1,[(12,1),(27,1)]), (1,[(13,1),(34,1)]), (1,[(13,1),(35,1)]), (1,[(13,1),(36,1)]), (1,[(15,1),(34,1)]),
  (1,[(15,1),(36,1)]), (1,[(21,1),(34,1)]), (1,[(81,1)]), (1,[(82,1)]), (1,[(4,1),(36,1)]),
  (1,[(12,1),(14,1)]), (1,[(12,1),(16,1)]), (1,[(83,1)]), (1,[(4,1),(12,1),(20,1)]), (1,[(12,1),(28,1)]),
  (1,[(14,1),(34,1)]), (1,[(14,1),(35,1)]), (1,[(14,1),(36,1)]), (1,[(16,1),(34,1)]), (1,[(16,1),(36,1)]),
  (1,[(4,1),(20,1),(34,1)]), (1,[(84,1)]), (1,[(85,1)]), (1,[(8,1),(21,1)]), (1,[(13,1),(19,1)]),
  (1,[(15,1),(19,1)]), (1,[(86,1)]), (1,[(19,1),(21,1)]), (1,[(19,1),(27,1)]), (1,[(13,1),(46,1)]),
  (2,[(13,1),(66,1),(86,1)]), (1,[(8,1),(13,1),(20,1)]), (1,[(15,1),(46,1)]), (1,[(8,1),(15,1),(20,1)]), (1,[(21,1),(46,1)]),
  (1,[(87,1)]), (1,[(5,1),(20,1)]), (1,[(11,1),(20,1)]), (1,[(88,1)]), (1,[(89,1)]),
  (1,[(17,1),(20,1)]), (1,[(20,1),(22,1)]), (1,[(17,1),(29,1)]), (1,[(20,1),(38,1)]), (2,[(17,1),(20,1),(37,1),(39,1)]),
  (1,[(20,1),(40,1)]), (1,[(20,1),(43,1)]), (1,[(20,1),(44,1)]), (1,[(20,1),(117,1)]), (1,[(90,1)])
]

private def certsStep6_p2 : List (Nat × List (Nat × Nat)) := [
  (1,[(5,1),(21,1)]), (1,[(11,1),(21,1)]), (1,[(13,1),(22,1)]), (1,[(15,1),(22,1)]), (1,[(17,1),(21,1)]),
  (1,[(21,1),(22,1)]), (1,[(22,1),(27,1)]), (3,[(13,2),(21,1),(38,1),(117,2)]), (1,[(21,1),(39,1)]), (1,[(21,1),(40,1)]),
  (3,[(15,2),(21,1),(43,1),(117,2)]), (1,[(21,1),(44,1)]), (1,[(21,1),(117,1)]), (1,[(91,1)]), (1,[(92,1)]),
  (1,[(10,1),(25,1)]), (1,[(93,1)]), (1,[(6,1),(29,1)]), (1,[(20,1),(24,1)]), (1,[(10,1),(29,1)]),
  (1,[(24,1),(29,1)]), (1,[(23,1),(37,1)]), (1,[(24,1),(37,1)]), (1,[(25,1),(37,1)]), (1,[(6,1),(20,1),(23,1)]),
  (1,[(6,1),(20,1),(25,1)]), (1,[(10,1),(20,1),(23,1)]), (1,[(94,1)]), (1,[(95,1)]), (1,[(21,1),(25,1)]),
  (1,[(13,1),(29,1)]), (1,[(15,1),(29,1)]), (1,[(20,1),(27,1)]), (1,[(21,1),(29,1)]), (1,[(27,1),(29,1)]),
  (1,[(13,1),(20,1),(23,1)]), (1,[(27,1),(37,1)]), (1,[(13,1),(20,1),(25,1)]), (1,[(15,1),(20,1),(23,1)]), (1,[(15,1),(20,1),(25,1)]),
  (1,[(20,1),(21,1),(23,1)]), (1,[(96,1)]), (1,[(20,1),(26,1)]), (1,[(4,1),(20,1),(25,1)]), (1,[(14,1),(29,1)]),
  (1,[(16,1),(29,1)]), (1,[(20,1),(28,1)]), (1,[(4,1),(20,1),(29,1)]), (1,[(28,1),(29,1)]), (1,[(14,1),(20,1),(23,1)]),
  (1,[(28,1),(37,1)]), (1,[(14,1),(20,1),(25,1)]), (1,[(16,1),(20,1),(23,1)]), (1,[(16,1),(20,1),(25,1)]), (1,[(4,1),(20,2),(23,1)]),
  (1,[(97,1)]), (1,[(98,1)]), (1,[(8,1),(33,1)]), (1,[(99,1)]), (1,[(19,1),(30,1)]),
  (1,[(7,1),(46,1)]), (1,[(19,1),(33,1)]), (1,[(7,1),(19,1),(23,1)]), (1,[(100,1)]), (2,[(7,1),(66,1),(100,1)]),
  (2,[(8,1),(74,1),(100,1)]), (1,[(30,1),(46,1)]), (1,[(31,1),(46,1)]), (1,[(33,1),(46,1)]), (1,[(101,1)]),
  (1,[(5,1),(33,1)]), (1,[(11,1),(33,1)]), (1,[(102,1)]), (1,[(22,1),(30,1)]), (3,[(7,2),(17,1),(33,1),(117,2)]),
  (1,[(22,1),(33,1)]), (1,[(7,1),(22,1),(23,1)]), (1,[(33,1),(38,1)]), (1,[(33,1),(39,1)]), (1,[(11,1),(73,1)])
]

private def certsStep6_p3 : List (Nat × List (Nat × Nat)) := [
  (3,[(30,2),(33,1),(43,1),(117,2)]), (3,[(31,2),(33,1),(44,1),(117,2)]), (1,[(33,1),(117,1)]), (1,[(103,1)]), (1,[(104,1)]),
  (1,[(10,1),(36,1)]), (1,[(12,1),(37,1)]), (1,[(6,1),(12,1),(20,1)]), (1,[(20,1),(35,1)]), (1,[(10,1),(12,1),(20,1)]),
  (1,[(29,1),(35,1)]), (1,[(34,1),(37,1)]), (1,[(35,1),(37,1)]), (1,[(36,1),(37,1)]), (1,[(6,1),(20,1),(34,1)]),
  (1,[(6,1),(20,1),(36,1)]), (1,[(10,1),(20,1),(34,1)]), (1,[(105,1)]), (1,[(5,1),(34,1)]), (1,[(11,1),(34,1)]),
  (1,[(12,1),(38,1)]), (1,[(12,1),(43,1)]), (1,[(17,1),(34,1)]), (3,[(12,2),(22,1),(34,1),(117,2)]), (1,[(12,1),(17,1),(23,1)]),
  (1,[(34,1),(38,1)]), (2,[(34,1),(35,1),(38,1),(39,1)]), (2,[(34,1),(36,1),(38,1),(40,1)]), (1,[(34,1),(43,1)]), (2,[(34,1),(36,1),(43,1),(44,1)]),
  (1,[(34,1),(117,1)]), (1,[(106,1)]), (1,[(5,1),(35,1)]), (1,[(11,1),(35,1)]), (1,[(12,1),(39,1)]),
  (1,[(6,1),(12,1),(17,1)]), (1,[(17,1),(35,1)]), (1,[(22,1),(35,1)]), (1,[(12,1),(17,1),(24,1)]), (2,[(34,1),(35,1),(38,1),(39,1)]),
  (1,[(35,1),(39,1)]), (2,[(35,1),(36,1),(39,1),(40,1)]), (1,[(35,1),(43,1)]), (1,[(35,1),(44,1)]), (1,[(35,1),(117,1)]),
  (1,[(107,1)]), (1,[(5,1),(36,1)]), (1,[(11,1),(36,1)]), (1,[(12,1),(40,1)]), (1,[(12,1),(44,1)]),
  (1,[(17,1),(36,1)]), (1,[(22,1),(36,1)]), (1,[(12,1),(17,1),(25,1)]), (2,[(34,1),(36,1),(38,1),(40,1)]), (2,[(35,1),(36,1),(39,1),(40,1)]),
  (1,[(36,1),(40,1)]), (2,[(34,1),(36,1),(43,1),(44,1)]), (1,[(36,1),(44,1)]), (1,[(36,1),(117,1)]), (1,[(108,1)]),
  (1,[(5,1),(104,1)]), (1,[(10,1),(11,1),(36,1)]), (1,[(12,1),(112,1)]), (1,[(6,1),(12,1),(89,1)]), (1,[(17,1),(20,1),(35,1)]),
  (1,[(10,1),(12,1),(20,1),(22,1)]), (1,[(12,1),(17,1),(24,1),(29,1)]), (1,[(34,1),(37,1),(38,1)]), (1,[(35,1),(37,1),(39,1)]), (1,[(36,1),(37,1),(40,1)]),
  (1,[(6,1),(20,1),(34,1),(43,1)]), (1,[(6,1),(20,1),(36,1),(44,1)]), (1,[(10,1),(20,1),(34,1),(117,1)]), (1,[(109,1)]), (1,[(9,1),(34,1)]),
  (1,[(4,1),(8,1),(34,1)]), (1,[(12,1),(41,1)]), (1,[(12,1),(45,1)]), (1,[(18,1),(34,1)]), (3,[(4,3),(12,2),(19,1),(34,1),(46,2)])
]

private def certsStep6_p4 : List (Nat × List (Nat × Nat)) := [
  (1,[(12,1),(18,1),(23,1)]), (1,[(34,1),(41,1)]), (2,[(34,1),(35,1),(41,1),(42,1)]), (1,[(36,1),(41,1)]), (1,[(34,1),(45,1)]),
  (1,[(36,1),(45,1)]), (1,[(4,1),(34,1),(46,1)]), (1,[(110,1)]), (1,[(9,1),(35,1)]), (1,[(4,1),(8,1),(35,1)]),
  (1,[(12,1),(42,1)]), (1,[(6,1),(12,1),(18,1)]), (1,[(18,1),(35,1)]), (1,[(10,1),(12,1),(18,1)]), (1,[(12,1),(18,1),(24,1)]),
  (2,[(34,1),(35,1),(41,1),(42,1)]), (1,[(35,1),(42,1)]), (1,[(36,1),(42,1)]), (1,[(35,1),(45,1)]), (1,[(6,1),(8,1),(83,1)]),
  (1,[(4,1),(35,1),(46,1)]), (1,[(111,1)]), (1,[(5,1),(37,1)]), (2,[(10,1),(11,1),(37,1),(40,1)]), (1,[(112,1)]),
  (2,[(6,1),(89,1),(112,1)]), (2,[(17,1),(20,1),(37,1),(39,1)]), (2,[(10,1),(20,1),(22,1),(112,1)]), (1,[(17,1),(93,1)]), (1,[(37,1),(38,1)]),
  (1,[(37,1),(39,1)]), (1,[(37,1),(40,1)]), (1,[(37,1),(43,1)]), (1,[(37,1),(44,1)]), (1,[(37,1),(117,1)]),
  (1,[(113,1)]), (1,[(5,1),(46,1)]), (3,[(8,2),(11,1),(46,1),(117,2)]), (1,[(19,1),(38,1)]), (1,[(19,1),(43,1)]),
  (1,[(17,1),(46,1)]), (3,[(19,2),(22,1),(46,1),(117,2)]), (1,[(17,1),(19,1),(23,1)]), (1,[(38,1),(46,1)]), (1,[(39,1),(46,1)]),
  (1,[(40,1),(46,1)]), (1,[(43,1),(46,1)]), (1,[(44,1),(46,1)]), (1,[(46,1),(117,1)]), (1,[(114,1)]),
  (1,[(9,1),(46,1)]), (1,[(4,1),(8,1),(46,1)]), (1,[(19,1),(41,1)]), (1,[(19,1),(45,1)]), (1,[(18,1),(46,1)]),
  (1,[(4,1),(19,1),(46,1)]), (1,[(18,1),(19,1),(23,1)]), (1,[(41,1),(46,1)]), (2,[(18,1),(41,1),(46,1),(66,1)]), (2,[(8,2),(14,1),(20,1),(41,1),(46,1)]),
  (1,[(45,1),(46,1)]), (1,[(8,1),(20,1),(45,1)]), (1,[(4,1),(46,2)]), (1,[(115,1)]), (1,[(9,1),(20,1)]),
  (1,[(4,1),(8,1),(20,1)]), (1,[(14,1),(19,1)]), (1,[(16,1),(19,1)]), (1,[(18,1),(20,1)]), (1,[(4,1),(19,1),(20,1)]),
  (1,[(18,1),(29,1)]), (1,[(14,1),(46,1)]), (1,[(20,1),(42,1)]), (1,[(8,1),(14,1),(20,1)]), (1,[(20,1),(45,1)]),
  (1,[(8,1),(16,1),(20,1)]), (1,[(4,1),(20,1),(46,1)]), (1,[(116,1)]), (1,[(5,1),(117,1)]), (1,[(11,1),(117,1)])
]

private def certsStep6_p5 : List (Nat × List (Nat × Nat)) := [
  (1,[(22,1),(38,1)]), (1,[(22,1),(43,1)]), (1,[(17,1),(117,1)]), (1,[(22,1),(117,1)]), (1,[(17,1),(22,1),(23,1)]),
  (1,[(38,1),(117,1)]), (1,[(39,1),(117,1)]), (1,[(40,1),(117,1)]), (1,[(43,1),(117,1)]), (1,[(44,1),(117,1)]),
  (1,[(117,2)])
]

/-- Flattened pure-integer cone certificates for FM Step 6 (411 pairs, elimIdx=21). -/
def certsStep6 : List (Nat × List (Nat × Nat)) := certsStep6_p0 ++ certsStep6_p1 ++ certsStep6_p2 ++ certsStep6_p3 ++ certsStep6_p4 ++ certsStep6_p5

private def certsStep7_p0 : List (Nat × List (Nat × Nat)) := [
  (1,[(0,1)]), (1,[(1,1)]), (1,[(2,1)]), (1,[(3,1)]), (1,[(4,1)]),
  (1,[(5,1)]), (1,[(6,1)]), (1,[(7,1)]), (1,[(8,1)]), (1,[(9,1)]),
  (1,[(10,1)]), (1,[(11,1)]), (1,[(12,1)]), (1,[(13,1)]), (1,[(14,1)]),
  (1,[(15,1)]), (1,[(16,1)]), (1,[(17,1)]), (1,[(18,1)]), (1,[(19,1)]),
  (1,[(20,1)]), (1,[(21,1)]), (1,[(22,1)]), (1,[(23,1)]), (1,[(24,1)]),
  (1,[(25,1)]), (1,[(26,1)]), (1,[(27,1)]), (1,[(28,1)]), (1,[(29,1)]),
  (1,[(30,1)]), (1,[(31,1)]), (1,[(32,1)]), (1,[(33,1)]), (1,[(34,1)]),
  (1,[(35,1)]), (1,[(36,1)]), (1,[(37,1)]), (1,[(38,1)]), (1,[(39,1)]),
  (1,[(40,1)]), (1,[(41,1)]), (1,[(42,1)]), (1,[(43,1)]), (1,[(44,1)]),
  (1,[(45,1)]), (1,[(46,1)]), (1,[(47,1)]), (1,[(48,1)]), (1,[(49,1)]),
  (1,[(50,1)]), (1,[(51,1)]), (1,[(52,1)]), (1,[(53,1)]), (1,[(54,1)]),
  (1,[(55,1)]), (1,[(56,1)]), (1,[(57,1)]), (1,[(58,1)]), (1,[(59,1)]),
  (1,[(60,1)]), (1,[(61,1)]), (1,[(62,1)]), (1,[(63,1)]), (1,[(64,1)]),
  (1,[(65,1)]), (1,[(66,1)]), (1,[(67,1)]), (1,[(68,1)]), (1,[(69,1)]),
  (1,[(70,1)]), (1,[(71,1)]), (1,[(72,1)]), (1,[(73,1)]), (1,[(74,1)]),
  (1,[(75,1)]), (1,[(76,1)]), (1,[(77,1)]), (1,[(78,1)]), (1,[(79,1)])
]

private def certsStep7_p1 : List (Nat × List (Nat × Nat)) := [
  (1,[(80,1)]), (1,[(81,1)]), (1,[(82,1)]), (1,[(83,1)]), (1,[(84,1)]),
  (1,[(85,1)]), (1,[(86,1)]), (1,[(87,1)]), (1,[(88,1)]), (1,[(89,1)]),
  (1,[(90,1)]), (1,[(91,1)]), (1,[(12,1),(26,1)]), (1,[(13,1),(26,1)]), (1,[(92,1)]),
  (1,[(12,1),(50,1)]), (1,[(18,1),(25,1)]), (1,[(4,1),(13,1),(18,1)]), (1,[(12,1),(14,1),(18,1)]), (1,[(13,1),(14,1),(18,1)]),
  (1,[(18,1),(42,1)]), (1,[(20,1),(25,1)]), (1,[(4,1),(13,1),(20,1)]), (1,[(22,1),(25,1)]), (1,[(25,1),(26,1)]),
  (1,[(4,1),(31,1)]), (1,[(10,1),(31,1)]), (1,[(26,1),(30,1)]), (1,[(14,1),(31,1)]), (2,[(17,1),(30,1),(31,1),(50,1)]),
  (1,[(14,1),(18,1),(30,1)]), (1,[(25,1),(31,1)]), (1,[(26,1),(31,1)]), (1,[(25,1),(26,1),(31,1)]), (1,[(31,1),(50,1)]),
  (1,[(4,1),(37,1)]), (2,[(10,1),(21,1),(25,1),(37,1)]), (2,[(20,1),(26,1),(36,1),(42,1)]), (2,[(17,1),(21,1),(36,1),(92,1)]), (1,[(25,1),(37,1)]),
  (1,[(4,1),(12,1),(22,1)]), (1,[(10,1),(12,1),(22,1)]), (1,[(12,1),(14,1),(22,1)]), (1,[(4,1),(13,1),(22,1)]), (1,[(13,1),(14,1),(22,1)]),
  (1,[(4,1),(12,1),(28,1)]), (1,[(12,1),(14,1),(28,1)]), (1,[(26,1),(42,1)]), (1,[(4,1),(18,1),(24,1)]), (1,[(12,1),(18,1),(41,1)]),
  (1,[(4,1),(12,1),(18,1),(92,1)]), (1,[(13,1),(18,1),(41,1)]), (1,[(4,1),(22,1),(24,1)]), (1,[(5,1),(12,1),(14,1)]), (1,[(5,1),(13,1),(14,1)]),
  (1,[(14,1),(24,1)]), (1,[(9,1),(12,1),(14,1)]), (1,[(19,1),(25,1)]), (1,[(4,1),(13,1),(19,1)]), (1,[(12,1),(14,1),(19,1)]),
  (1,[(13,1),(14,1),(19,1)]), (2,[(14,1),(19,1),(42,1),(45,1)]), (1,[(5,1),(6,1),(25,1)]), (1,[(4,1),(5,1),(6,1),(13,1)]), (1,[(23,1),(25,1)]),
  (1,[(5,1),(14,1),(25,1)]), (1,[(4,1),(32,1)]), (1,[(10,1),(32,1)]), (1,[(5,1),(14,1),(30,1)]), (1,[(14,1),(32,1)]),
  (2,[(9,1),(14,1),(17,1),(30,1),(32,1)]), (1,[(14,1),(19,1),(30,1)]), (1,[(25,1),(32,1)]), (1,[(26,1),(32,1)]), (1,[(5,1),(14,1),(25,1),(32,1)]),
  (1,[(32,1),(50,1)]), (1,[(4,1),(6,1),(24,1)]), (2,[(6,2),(9,1),(10,1),(24,1),(25,1)]), (3,[(5,3),(6,2),(14,1),(36,1),(42,2)]), (3,[(6,2),(9,2),(14,1),(17,1),(24,1),(36,1),(42,1)])
]

private def certsStep7_p2 : List (Nat × List (Nat × Nat)) := [
  (1,[(6,1),(24,1),(25,1)]), (1,[(4,1),(12,1),(23,1)]), (1,[(10,1),(12,1),(23,1)]), (1,[(12,1),(14,1),(23,1)]), (1,[(4,1),(13,1),(23,1)]),
  (1,[(13,1),(14,1),(23,1)]), (3,[(4,2),(12,3),(14,1),(33,1),(34,2)]), (1,[(12,1),(14,1),(34,1)]), (1,[(5,1),(14,1),(42,1)]), (1,[(4,1),(19,1),(24,1)]),
  (2,[(12,2),(14,1),(19,1),(41,1),(44,1)]), (1,[(4,1),(12,1),(14,1),(19,1),(24,1)]), (2,[(13,2),(14,1),(19,1),(41,1),(44,1)]), (1,[(4,1),(23,1),(24,1)]), (1,[(12,1),(27,1)]),
  (1,[(13,1),(27,1)]), (1,[(13,1),(28,1)]), (1,[(3,1),(12,1),(28,1)]), (1,[(7,1),(13,1),(18,1)]), (1,[(8,1),(13,1),(18,1)]),
  (1,[(12,1),(15,1),(18,1)]), (1,[(13,1),(15,1),(18,1)]), (1,[(13,1),(16,1),(18,1)]), (1,[(7,1),(13,1),(20,1)]), (1,[(8,1),(13,1),(20,1)]),
  (1,[(7,1),(13,1),(22,1)]), (1,[(25,1),(27,1)]), (1,[(8,1),(31,1)]), (1,[(3,1),(7,1),(31,1)]), (1,[(27,1),(30,1)]),
  (1,[(15,1),(31,1)]), (2,[(3,2),(16,1),(28,1),(30,1),(31,1)]), (1,[(15,1),(18,1),(30,1)]), (1,[(7,1),(13,1),(31,1)]), (1,[(27,1),(31,1)]),
  (1,[(7,1),(13,1),(27,1),(31,1)]), (1,[(3,1),(28,1),(31,1)]), (2,[(8,1),(13,1),(37,1),(46,1)]), (3,[(3,2),(7,3),(13,1),(21,1),(37,2)]), (2,[(13,1),(16,1),(20,1),(27,1),(36,1)]),
  (2,[(3,1),(13,1),(16,1),(21,1),(28,1),(36,1)]), (1,[(7,1),(13,1),(37,1)]), (1,[(8,1),(12,1),(22,1)]), (1,[(3,1),(7,1),(12,1),(22,1)]), (1,[(12,1),(15,1),(22,1)]),
  (1,[(8,1),(13,1),(22,1)]), (1,[(13,1),(15,1),(22,1)]), (1,[(8,1),(12,1),(28,1)]), (1,[(12,1),(15,1),(28,1)]), (1,[(27,1),(42,1)]),
  (2,[(8,1),(13,1),(18,2),(24,1),(33,1)]), (3,[(12,2),(13,1),(18,3),(40,1),(49,2)]), (1,[(8,1),(12,1),(13,1),(18,1),(28,1)]), (1,[(13,1),(18,1),(49,1)]), (2,[(8,1),(13,1),(22,2),(24,1),(33,1)]),
  (1,[(5,1),(12,1),(15,1)]), (1,[(5,1),(13,1),(15,1)]), (2,[(13,1),(15,1),(24,1),(34,1)]), (3,[(3,2),(9,1),(12,3),(15,1),(34,2)]), (1,[(7,1),(13,1),(19,1)]),
  (1,[(8,1),(13,1),(19,1)]), (1,[(12,1),(15,1),(19,1)]), (1,[(13,1),(15,1),(19,1)]), (1,[(15,1),(45,1)]), (1,[(5,1),(6,1),(7,1),(13,1)]),
  (1,[(5,1),(6,1),(8,1),(13,1)]), (1,[(7,1),(13,1),(23,1)]), (1,[(5,1),(15,1),(25,1)]), (1,[(8,1),(32,1)]), (1,[(3,1),(7,1),(32,1)]),
  (1,[(5,1),(15,1),(30,1)]), (1,[(15,1),(32,1)]), (2,[(3,1),(9,1),(15,1),(16,1),(30,1),(32,1)]), (1,[(15,1),(19,1),(30,1)]), (1,[(7,1),(13,1),(32,1)]),
  (1,[(27,1),(32,1)]), (1,[(5,1),(7,1),(13,1),(15,1),(32,1)]), (2,[(3,2),(28,1),(31,1),(32,1),(34,1)]), (2,[(6,2),(8,1),(13,1),(24,1),(33,1)]), (3,[(3,2),(6,3),(7,3),(9,1),(13,1),(24,2)])
]

private def certsStep7_p3 : List (Nat × List (Nat × Nat)) := [
  (1,[(5,1),(6,1),(13,1),(16,1)]), (2,[(3,1),(9,1),(15,1),(34,1),(36,2)]), (1,[(6,1),(7,1),(13,1),(24,1)]), (1,[(8,1),(12,1),(23,1)]), (1,[(3,1),(7,1),(12,1),(23,1)]),
  (1,[(12,1),(15,1),(23,1)]), (1,[(8,1),(13,1),(23,1)]), (1,[(13,1),(15,1),(23,1)]), (3,[(8,2),(12,3),(15,1),(33,1),(34,2)]), (1,[(12,1),(15,1),(34,1)]),
  (1,[(5,1),(15,1),(42,1)]), (2,[(8,1),(13,1),(19,2),(24,1),(33,1)]), (4,[(12,2),(13,2),(15,1),(19,3),(40,2),(44,1),(49,1)]), (1,[(8,1),(12,1),(13,1),(19,1),(34,1)]), (2,[(13,2),(15,1),(19,1),(44,1),(49,1)]),
  (2,[(8,1),(13,1),(23,2),(24,1),(33,1)]), (1,[(5,1),(40,1)]), (1,[(5,1),(49,1)]), (1,[(93,1)]), (1,[(9,1),(40,1)]),
  (1,[(7,1),(44,1)]), (1,[(8,1),(44,1)]), (1,[(19,1),(40,1)]), (2,[(15,1),(19,1),(44,1),(49,1)]), (1,[(16,1),(44,1)]),
  (1,[(5,1),(7,1),(35,1)]), (1,[(5,1),(8,1),(35,1)]), (1,[(7,1),(47,1)]), (1,[(5,1),(7,1),(41,1)]), (1,[(29,1),(33,1)]),
  (1,[(7,1),(9,1),(29,1)]), (1,[(5,1),(16,1),(29,1)]), (1,[(29,1),(34,1)]), (1,[(9,1),(16,1),(29,1)]), (1,[(16,1),(19,1),(29,1)]),
  (1,[(7,1),(24,1),(29,1)]), (1,[(5,1),(28,1),(29,1)]), (1,[(5,1),(7,1),(29,1),(93,1)]), (1,[(9,1),(28,1),(29,1)]), (1,[(33,1),(35,1)]),
  (1,[(7,1),(9,1),(35,1)]), (1,[(5,1),(16,1),(35,1)]), (1,[(9,1),(16,1),(35,1)]), (1,[(7,1),(24,1),(35,1)]), (1,[(33,1),(38,1)]),
  (1,[(7,1),(9,1),(38,1)]), (2,[(23,1),(34,1),(38,1),(40,1)]), (2,[(8,1),(33,1),(39,1),(47,1)]), (2,[(15,1),(23,1),(39,1),(93,1)]), (1,[(33,1),(40,1)]),
  (1,[(34,1),(40,1)]), (1,[(5,1),(16,1),(41,1)]), (1,[(33,1),(44,1)]), (1,[(40,1),(44,1)]), (1,[(33,1),(40,1),(44,1)]),
  (1,[(44,1),(49,1)]), (1,[(33,1),(47,1)]), (1,[(5,1),(12,1),(16,1)]), (1,[(5,1),(13,1),(16,1)]), (1,[(16,1),(24,1)]),
  (1,[(9,1),(12,1),(16,1)]), (1,[(7,1),(45,1)]), (1,[(8,1),(45,1)]), (1,[(12,1),(16,1),(19,1)]), (1,[(15,1),(45,1)]),
  (1,[(16,1),(45,1)]), (1,[(5,1),(7,1),(36,1)]), (1,[(5,1),(8,1),(36,1)]), (1,[(7,1),(11,1),(24,1)]), (3,[(5,3),(7,2),(16,1),(25,1),(42,2)]),
  (1,[(30,1),(33,1)]), (1,[(7,1),(9,1),(30,1)]), (1,[(5,1),(16,1),(30,1)]), (2,[(16,1),(30,1),(32,1),(34,1)]), (1,[(9,1),(16,1),(30,1)]),
  (1,[(16,1),(19,1),(30,1)]), (1,[(7,1),(24,1),(30,1)]), (2,[(5,2),(16,1),(28,1),(30,1),(31,1)]), (1,[(5,1),(7,1),(16,1),(24,1),(30,1)]), (2,[(9,2),(16,1),(28,1),(30,1),(31,1)])
]

private def certsStep7_p4 : List (Nat × List (Nat × Nat)) := [
  (1,[(33,1),(36,1)]), (1,[(7,1),(9,1),(36,1)]), (1,[(5,1),(16,1),(36,1)]), (1,[(9,1),(16,1),(36,1)]), (1,[(7,1),(24,1),(36,1)]),
  (1,[(11,1),(12,1),(33,1)]), (1,[(7,1),(9,1),(11,1),(12,1)]), (3,[(11,2),(12,3),(16,1),(23,1),(34,2)]), (2,[(8,1),(11,2),(13,1),(24,1),(33,1)]), (2,[(11,1),(13,2),(16,1),(23,1),(34,1)]),
  (1,[(12,1),(16,1),(33,1)]), (1,[(12,1),(16,1),(34,1)]), (1,[(5,1),(16,1),(42,1)]), (1,[(33,1),(45,1)]), (1,[(40,1),(45,1)]),
  (1,[(12,1),(16,1),(33,1),(45,1)]), (1,[(45,1),(49,1)]), (1,[(11,1),(24,1),(33,1)]), (1,[(5,1),(12,1),(28,1)]), (2,[(5,1),(13,1),(24,1),(27,1),(28,1)]),
  (1,[(24,1),(28,1)]), (1,[(9,1),(12,1),(28,1)]), (1,[(7,1),(18,1),(24,1)]), (2,[(8,1),(13,1),(18,2),(24,1),(33,1)]), (3,[(12,3),(18,2),(19,1),(28,1),(34,2)]),
  (2,[(13,1),(15,1),(18,1),(19,1),(24,1),(28,1)]), (1,[(28,1),(45,1)]), (3,[(5,2),(7,3),(20,1),(24,1),(37,2)]), (6,[(5,4),(8,3),(13,3),(20,2),(24,1),(33,1),(37,2),(46,2)]), (1,[(7,1),(22,1),(24,1)]),
  (1,[(5,1),(25,1),(28,1)]), (1,[(31,1),(33,1)]), (1,[(7,1),(9,1),(31,1)]), (2,[(5,2),(16,1),(28,1),(30,1),(31,1)]), (2,[(28,1),(31,1),(32,1),(34,1)]),
  (2,[(9,2),(16,1),(28,1),(30,1),(31,1)]), (2,[(16,1),(18,1),(19,1),(30,1),(31,1),(34,1)]), (1,[(7,1),(24,1),(31,1)]), (1,[(5,1),(28,1),(31,1)]), (1,[(5,1),(7,1),(24,1),(28,1),(31,1)]),
  (1,[(9,1),(28,1),(31,1)]), (2,[(24,1),(33,1),(37,1),(46,1)]), (3,[(7,3),(9,2),(21,1),(24,1),(37,2)]), (3,[(5,2),(16,2),(20,1),(24,1),(28,1),(36,1),(37,1)]), (2,[(9,1),(16,1),(21,1),(24,1),(28,1),(36,1)]),
  (1,[(7,1),(24,1),(37,1)]), (1,[(12,1),(22,1),(33,1)]), (1,[(7,1),(9,1),(12,1),(22,1)]), (3,[(12,3),(22,2),(23,1),(28,1),(34,2)]), (2,[(8,1),(13,1),(22,2),(24,1),(33,1)]),
  (2,[(13,2),(22,1),(23,1),(28,1),(34,1)]), (1,[(12,1),(28,1),(33,1)]), (1,[(12,1),(28,1),(34,1)]), (1,[(5,1),(28,1),(42,1)]), (1,[(18,1),(24,1),(33,1)]),
  (1,[(12,1),(18,1),(93,1)]), (1,[(12,1),(18,1),(24,1),(28,1),(33,1)]), (1,[(18,1),(24,1),(49,1)]), (1,[(22,1),(24,1),(33,1)]), (1,[(5,1),(12,1),(34,1)]),
  (2,[(5,2),(13,1),(15,1),(24,1),(34,1)]), (1,[(24,1),(34,1)]), (1,[(9,1),(12,1),(34,1)]), (1,[(7,1),(19,1),(24,1)]), (2,[(8,1),(13,1),(19,2),(24,1),(33,1)]),
  (1,[(12,1),(19,1),(34,1)]), (1,[(15,1),(19,1),(24,1)]), (1,[(34,1),(45,1)]), (1,[(5,1),(6,1),(7,1),(24,1)]), (2,[(5,2),(6,2),(8,1),(13,1),(24,1),(33,1)]),
  (1,[(7,1),(23,1),(24,1)]), (1,[(5,1),(25,1),(34,1)]), (1,[(32,1),(33,1)]), (1,[(7,1),(9,1),(32,1)]), (2,[(5,2),(16,1),(30,1),(32,1),(34,1)]),
  (1,[(32,1),(34,1)]), (1,[(9,1),(30,1),(34,1)]), (1,[(19,1),(30,1),(34,1)]), (1,[(7,1),(24,1),(32,1)]), (1,[(5,1),(28,1),(32,1)])
]

private def certsStep7_p5 : List (Nat × List (Nat × Nat)) := [
  (1,[(5,1),(7,1),(24,1),(32,1),(34,1)]), (1,[(9,1),(31,1),(34,1)]), (1,[(6,1),(24,1),(33,1)]), (1,[(6,1),(7,1),(9,1),(24,1)]), (1,[(5,1),(34,1),(36,1)]),
  (1,[(9,1),(34,1),(36,1)]), (1,[(6,1),(7,1),(24,2)]), (1,[(12,1),(23,1),(33,1)]), (1,[(7,1),(9,1),(12,1),(23,1)]), (1,[(12,1),(23,1),(34,1)]),
  (2,[(8,1),(13,1),(23,2),(24,1),(33,1)]), (1,[(13,1),(23,1),(34,1)]), (1,[(12,1),(33,1),(34,1)]), (1,[(12,1),(34,2)]), (1,[(5,1),(34,1),(42,1)]),
  (1,[(19,1),(24,1),(33,1)]), (1,[(12,1),(19,1),(93,1)]), (1,[(12,1),(19,1),(24,1),(33,1),(34,1)]), (1,[(13,1),(34,1),(44,1)]), (1,[(23,1),(24,1),(33,1)]),
  (1,[(5,1),(43,1)]), (1,[(3,1),(5,1),(41,1)]), (1,[(9,1),(41,1)]), (1,[(9,1),(43,1)]), (1,[(10,1),(44,1)]),
  (1,[(3,1),(4,1),(44,1)]), (1,[(19,1),(43,1)]), (2,[(3,2),(14,1),(19,1),(41,1),(44,1)]), (1,[(17,1),(44,1)]), (1,[(5,1),(10,1),(35,1)]),
  (1,[(3,1),(4,1),(5,1),(35,1)]), (2,[(9,1),(10,1),(47,1),(48,1)]), (1,[(5,1),(10,1),(41,1)]), (1,[(4,1),(9,1),(29,1)]), (1,[(9,1),(10,1),(29,1)]),
  (1,[(5,1),(17,1),(29,1)]), (1,[(9,1),(14,1),(29,1)]), (1,[(9,1),(17,1),(29,1)]), (1,[(17,1),(19,1),(29,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(29,2)]),
  (3,[(5,2),(9,1),(26,1),(29,3),(50,2)]), (1,[(5,1),(9,1),(10,1),(29,1),(41,1)]), (1,[(9,1),(29,1),(50,1)]), (1,[(4,1),(9,1),(35,1)]), (1,[(9,1),(10,1),(35,1)]),
  (1,[(5,1),(17,1),(35,1)]), (1,[(9,1),(17,1),(35,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(35,2)]), (1,[(4,1),(9,1),(38,1)]), (1,[(9,1),(10,1),(38,1)]),
  (2,[(9,1),(14,1),(23,1),(38,1),(43,1)]), (3,[(3,2),(4,3),(9,1),(39,1),(47,2)]), (3,[(3,2),(9,1),(14,2),(23,1),(39,1),(41,1),(47,1)]), (1,[(33,1),(43,1)]), (1,[(34,1),(43,1)]),
  (1,[(5,1),(17,1),(41,1)]), (1,[(4,1),(9,1),(44,1)]), (1,[(43,1),(44,1)]), (1,[(4,1),(9,1),(43,1),(44,1)]), (1,[(3,1),(41,1),(44,1)]),
  (1,[(4,1),(9,1),(47,1)]), (1,[(5,1),(12,1),(17,1)]), (3,[(3,2),(5,3),(13,1),(17,1),(42,2)]), (2,[(9,1),(17,1),(24,1),(42,1)]), (1,[(9,1),(12,1),(17,1)]),
  (1,[(10,1),(45,1)]), (1,[(3,1),(4,1),(45,1)]), (1,[(12,1),(17,1),(19,1)]), (6,[(3,4),(13,2),(14,3),(17,2),(19,3),(42,1),(45,3)]), (1,[(17,1),(45,1)]),
  (1,[(5,1),(10,1),(36,1)]), (1,[(3,1),(4,1),(5,1),(36,1)]), (2,[(9,1),(10,1),(11,2),(24,1),(25,1)]), (3,[(5,3),(10,2),(17,1),(25,1),(42,2)]), (1,[(4,1),(9,1),(30,1)]),
  (1,[(9,1),(10,1),(30,1)]), (1,[(5,1),(17,1),(30,1)]), (2,[(9,1),(14,1),(17,1),(30,1),(32,1)]), (1,[(9,1),(17,1),(30,1)]), (1,[(17,1),(19,1),(30,1)])
]

private def certsStep7_p6 : List (Nat × List (Nat × Nat)) := [
  (2,[(9,1),(10,1),(24,1),(25,1),(30,2)]), (2,[(5,1),(9,1),(26,1),(30,2),(50,1)]), (1,[(5,1),(9,1),(10,1),(30,1),(42,1)]), (1,[(9,1),(30,1),(50,1)]), (1,[(4,1),(9,1),(36,1)]),
  (1,[(9,1),(10,1),(36,1)]), (1,[(5,1),(17,1),(36,1)]), (1,[(9,1),(17,1),(36,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(36,2)]), (1,[(4,1),(9,1),(11,1),(12,1)]),
  (1,[(9,1),(10,1),(11,1),(12,1)]), (1,[(12,1),(17,1),(23,1)]), (3,[(3,2),(4,3),(9,1),(11,3),(13,1),(24,2)]), (2,[(3,1),(13,1),(17,1),(23,2),(42,1)]), (1,[(12,1),(17,1),(33,1)]),
  (1,[(12,1),(17,1),(34,1)]), (1,[(5,1),(17,1),(42,1)]), (1,[(4,1),(9,1),(45,1)]), (1,[(43,1),(45,1)]), (1,[(4,1),(9,1),(12,1),(17,1),(45,1)]),
  (2,[(3,1),(13,1),(17,1),(42,1),(44,2)]), (1,[(4,1),(9,1),(11,1),(24,1)]), (1,[(20,1),(40,1)]), (2,[(20,1),(27,1),(35,1),(49,1)]), (1,[(28,1),(35,1)]),
  (1,[(21,1),(40,1)]), (1,[(7,1),(18,1),(35,1)]), (1,[(8,1),(18,1),(35,1)]), (1,[(6,1),(18,1),(40,1)]), (3,[(6,2),(15,1),(18,3),(35,1),(49,2)]),
  (1,[(16,1),(18,1),(35,1)]), (1,[(7,1),(20,1),(35,1)]), (1,[(8,1),(20,1),(35,1)]), (1,[(7,1),(22,1),(35,1)]), (2,[(7,2),(20,1),(26,1),(35,1),(41,1)]),
  (1,[(29,1),(46,1)]), (1,[(7,1),(21,1),(29,1)]), (1,[(16,1),(20,1),(29,1)]), (1,[(6,1),(28,1),(29,1)]), (1,[(16,1),(21,1),(29,1)]),
  (1,[(6,1),(16,1),(18,1),(29,1)]), (3,[(7,3),(29,2),(31,1),(35,1),(37,2)]), (1,[(20,1),(28,1),(29,1)]), (1,[(7,1),(20,1),(28,1),(29,1),(35,1)]), (1,[(21,1),(28,1),(29,1)]),
  (1,[(35,1),(46,1)]), (1,[(7,1),(21,1),(35,1)]), (1,[(16,1),(20,1),(35,1)]), (1,[(16,1),(21,1),(35,1)]), (1,[(7,1),(35,1),(37,1)]),
  (1,[(38,1),(46,1)]), (1,[(7,1),(21,1),(38,1)]), (2,[(6,2),(22,1),(28,1),(38,1),(40,1)]), (2,[(8,1),(22,1),(35,1),(39,1),(46,1)]), (2,[(6,2),(22,1),(28,1),(39,1),(49,1)]),
  (1,[(40,1),(46,1)]), (1,[(6,1),(28,1),(40,1)]), (2,[(16,2),(20,1),(26,1),(35,1),(41,1)]), (1,[(44,1),(46,1)]), (1,[(18,1),(35,1),(40,1)]),
  (1,[(18,1),(35,1),(40,1),(46,1)]), (1,[(18,1),(35,1),(49,1)]), (1,[(46,1),(47,1)]), (1,[(12,1),(16,1),(20,1)]), (2,[(13,1),(16,1),(20,1),(27,1),(36,1)]),
  (2,[(16,1),(28,1),(36,1),(37,1)]), (1,[(12,1),(16,1),(21,1)]), (1,[(7,1),(18,1),(36,1)]), (1,[(8,1),(18,1),(36,1)]), (1,[(6,1),(12,1),(16,1),(18,1)]),
  (2,[(6,1),(13,1),(15,1),(16,1),(18,2),(36,1)]), (1,[(16,1),(18,1),(36,1)]), (1,[(7,1),(20,1),(36,1)]), (1,[(8,1),(20,1),(36,1)]), (3,[(7,3),(11,2),(22,1),(36,1),(37,2)]),
  (2,[(7,1),(16,1),(20,1),(25,1),(26,1),(36,1)]), (1,[(30,1),(46,1)]), (1,[(7,1),(21,1),(30,1)]), (1,[(16,1),(20,1),(30,1)]), (2,[(6,2),(16,1),(28,1),(30,1),(31,1)])
]

private def certsStep7_p7 : List (Nat × List (Nat × Nat)) := [
  (1,[(16,1),(21,1),(30,1)]), (1,[(6,1),(16,1),(18,1),(30,1)]), (3,[(7,3),(30,2),(31,1),(36,1),(37,2)]), (2,[(16,1),(20,2),(28,1),(30,1),(31,1)]), (3,[(7,3),(16,2),(20,3),(28,1),(30,2),(31,1),(36,2),(37,1)]),
  (2,[(16,1),(21,2),(28,1),(30,1),(31,1)]), (1,[(36,1),(46,1)]), (1,[(7,1),(21,1),(36,1)]), (1,[(16,1),(20,1),(36,1)]), (1,[(16,1),(21,1),(36,1)]),
  (1,[(7,1),(36,1),(37,1)]), (1,[(11,1),(12,1),(46,1)]), (1,[(7,1),(11,1),(12,1),(21,1)]), (3,[(6,3),(11,2),(12,3),(16,1),(22,1),(28,2)]), (2,[(8,2),(11,1),(22,1),(36,1),(37,1)]),
  (2,[(11,1),(15,2),(22,1),(36,1),(37,1)]), (1,[(12,1),(16,1),(46,1)]), (1,[(6,1),(12,1),(16,1),(28,1)]), (1,[(16,1),(26,1),(36,1)]), (1,[(45,1),(46,1)]),
  (1,[(18,1),(36,1),(40,1)]), (1,[(12,1),(16,1),(18,1),(36,1),(46,1)]), (1,[(18,1),(36,1),(49,1)]), (2,[(11,1),(22,1),(24,1),(33,1),(36,1),(46,1)]), (1,[(12,1),(20,1),(28,1)]),
  (1,[(27,1),(37,1)]), (1,[(28,1),(37,1)]), (1,[(12,1),(21,1),(28,1)]), (1,[(7,1),(18,1),(37,1)]), (2,[(8,1),(13,1),(18,2),(37,1),(46,1)]),
  (1,[(6,1),(12,1),(18,1),(28,1)]), (1,[(15,1),(18,1),(37,1)]), (1,[(18,1),(28,1),(36,1)]), (1,[(7,1),(20,1),(37,1)]), (2,[(8,1),(13,1),(20,2),(37,1),(46,1)]),
  (1,[(7,1),(22,1),(37,1)]), (1,[(7,1),(26,1),(37,1)]), (1,[(31,1),(46,1)]), (1,[(7,1),(21,1),(31,1)]), (2,[(16,1),(20,2),(28,1),(30,1),(31,1)]),
  (1,[(6,1),(28,1),(31,1)]), (2,[(16,1),(21,2),(28,1),(30,1),(31,1)]), (1,[(6,1),(16,1),(18,1),(31,1)]), (1,[(7,1),(31,1),(37,1)]), (1,[(20,1),(28,1),(31,1)]),
  (1,[(7,1),(20,1),(28,1),(31,1),(37,1)]), (1,[(21,1),(28,1),(31,1)]), (1,[(37,1),(46,1)]), (1,[(7,1),(21,1),(37,1)]), (1,[(16,1),(20,1),(37,1)]),
  (1,[(16,1),(21,1),(37,1)]), (1,[(7,1),(37,2)]), (1,[(12,1),(22,1),(46,1)]), (1,[(7,1),(12,1),(21,1),(22,1)]), (1,[(6,1),(12,1),(22,1),(28,1)]),
  (1,[(8,1),(22,1),(37,1)]), (1,[(15,1),(22,1),(37,1)]), (1,[(12,1),(28,1),(46,1)]), (1,[(6,1),(12,1),(28,2)]), (1,[(20,1),(28,1),(42,1)]),
  (1,[(18,1),(24,1),(46,1)]), (1,[(18,1),(37,1),(40,1)]), (1,[(12,1),(18,1),(28,1),(37,1),(46,1)]), (1,[(18,1),(37,1),(49,1)]), (1,[(22,1),(24,1),(46,1)]),
  (1,[(20,1),(43,1)]), (2,[(3,2),(20,1),(26,1),(35,1),(41,1)]), (2,[(21,1),(35,1),(41,1),(50,1)]), (1,[(21,1),(43,1)]), (1,[(10,1),(18,1),(35,1)]),
  (1,[(3,1),(4,1),(18,1),(35,1)]), (1,[(6,1),(18,1),(43,1)]), (3,[(3,3),(6,2),(14,1),(18,3),(35,1),(41,2)]), (1,[(17,1),(18,1),(35,1)]), (1,[(10,1),(20,1),(35,1)]),
  (1,[(3,1),(4,1),(20,1),(35,1)]), (2,[(10,1),(21,1),(22,1),(35,1),(48,1)]), (2,[(10,2),(20,1),(26,1),(35,1),(41,1)]), (1,[(4,1),(21,1),(29,1)]), (1,[(10,1),(21,1),(29,1)])
]

private def certsStep7_p8 : List (Nat × List (Nat × Nat)) := [
  (1,[(17,1),(20,1),(29,1)]), (3,[(6,2),(14,1),(21,1),(29,3),(50,2)]), (1,[(17,1),(21,1),(29,1)]), (1,[(6,1),(17,1),(18,1),(29,1)]), (2,[(10,1),(21,1),(25,1),(29,1),(31,1),(35,1)]),
  (3,[(20,2),(21,1),(26,1),(29,3),(50,2)]), (3,[(10,3),(20,2),(21,2),(26,1),(29,3),(35,2),(41,1),(50,1)]), (1,[(21,1),(29,1),(50,1)]), (1,[(4,1),(21,1),(35,1)]), (1,[(10,1),(21,1),(35,1)]),
  (1,[(17,1),(20,1),(35,1)]), (1,[(17,1),(21,1),(35,1)]), (1,[(21,1),(25,1),(35,1)]), (1,[(4,1),(21,1),(38,1)]), (1,[(10,1),(21,1),(38,1)]),
  (2,[(6,2),(22,1),(38,1),(43,1),(50,1)]), (1,[(3,1),(4,1),(22,1),(35,1)]), (3,[(3,1),(6,1),(14,2),(21,1),(22,1),(35,1),(39,2),(50,1)]), (1,[(43,1),(46,1)]), (2,[(6,2),(28,1),(40,1),(43,1),(50,1)]),
  (2,[(17,2),(20,1),(26,1),(35,1),(41,1)]), (1,[(4,1),(21,1),(44,1)]), (1,[(18,1),(35,1),(43,1)]), (1,[(4,1),(18,1),(21,1),(35,1),(43,1)]), (1,[(3,1),(18,1),(35,1),(41,1)]),
  (1,[(4,1),(21,1),(47,1)]), (1,[(12,1),(17,1),(20,1)]), (2,[(3,1),(13,1),(17,1),(20,2),(42,1)]), (2,[(17,1),(21,1),(36,1),(92,1)]), (1,[(12,1),(17,1),(21,1)]),
  (1,[(10,1),(18,1),(36,1)]), (1,[(3,1),(4,1),(18,1),(36,1)]), (1,[(6,1),(12,1),(17,1),(18,1)]), (2,[(3,1),(6,1),(13,1),(14,1),(17,1),(18,2),(36,1)]), (1,[(17,1),(18,1),(36,1)]),
  (1,[(10,1),(20,1),(36,1)]), (1,[(3,1),(4,1),(20,1),(36,1)]), (2,[(10,1),(11,1),(21,1),(22,1),(25,1),(36,1)]), (2,[(10,1),(17,1),(20,1),(25,1),(26,1),(36,1)]), (1,[(4,1),(21,1),(30,1)]),
  (1,[(10,1),(21,1),(30,1)]), (1,[(17,1),(20,1),(30,1)]), (2,[(6,1),(14,1),(17,1),(21,1),(30,1),(31,1)]), (1,[(17,1),(21,1),(30,1)]), (1,[(6,1),(17,1),(18,1),(30,1)]),
  (2,[(10,2),(30,1),(31,1),(36,1),(37,1)]), (2,[(17,1),(20,1),(21,1),(26,1),(30,1),(31,1)]), (1,[(10,1),(21,1),(26,1),(30,1),(36,1)]), (1,[(17,1),(21,1),(31,1)]), (1,[(4,1),(21,1),(36,1)]),
  (1,[(10,1),(21,1),(36,1)]), (1,[(17,1),(20,1),(36,1)]), (1,[(17,1),(21,1),(36,1)]), (1,[(10,1),(36,1),(37,1)]), (1,[(4,1),(11,1),(12,1),(21,1)]),
  (1,[(10,1),(11,1),(12,1),(21,1)]), (1,[(6,1),(11,1),(12,1),(50,1)]), (1,[(3,1),(4,1),(22,1),(36,1)]), (1,[(6,1),(11,1),(13,1),(50,1)]), (1,[(12,1),(17,1),(46,1)]),
  (1,[(6,1),(12,1),(16,1),(50,1)]), (1,[(17,1),(20,1),(42,1)]), (1,[(4,1),(21,1),(45,1)]), (1,[(18,1),(36,1),(43,1)]), (1,[(4,1),(12,1),(17,1),(18,1),(21,1),(36,1)]),
  (1,[(3,1),(18,1),(36,1),(41,1)]), (1,[(4,1),(11,1),(21,1),(24,1)]), (1,[(26,1),(38,1)]), (1,[(26,1),(39,1)]), (1,[(22,1),(41,1)]),
  (2,[(22,1),(38,1),(43,1),(50,1)]), (1,[(18,1),(48,1)]), (1,[(4,1),(18,1),(39,1)]), (1,[(14,1),(18,1),(38,1)]), (1,[(14,1),(18,1),(39,1)]),
  (1,[(11,1),(18,1),(41,1)]), (1,[(20,1),(48,1)]), (1,[(4,1),(20,1),(39,1)]), (1,[(22,1),(48,1)]), (1,[(26,1),(48,1)])
]

private def certsStep7_p9 : List (Nat × List (Nat × Nat)) := [
  (1,[(4,1),(22,1),(29,1)]), (1,[(10,1),(22,1),(29,1)]), (1,[(11,1),(26,1),(29,1)]), (1,[(14,1),(22,1),(29,1)]), (3,[(11,2),(17,1),(22,1),(29,3),(50,2)]),
  (1,[(11,1),(14,1),(18,1),(29,1)]), (1,[(31,1),(48,1)]), (1,[(22,1),(26,1),(29,1)]), (1,[(22,1),(26,1),(29,1),(48,1)]), (1,[(22,1),(29,1),(50,1)]),
  (1,[(4,1),(22,1),(35,1)]), (2,[(10,1),(21,1),(22,1),(35,1),(48,1)]), (2,[(11,2),(20,1),(26,1),(35,1),(41,1)]), (2,[(11,1),(17,1),(22,1),(35,2),(50,1)]), (1,[(37,1),(48,1)]),
  (1,[(4,1),(22,1),(38,1)]), (1,[(10,1),(22,1),(38,1)]), (1,[(14,1),(22,1),(38,1)]), (1,[(4,1),(22,1),(39,1)]), (1,[(14,1),(22,1),(39,1)]),
  (2,[(4,2),(22,1),(28,1),(38,1),(40,1)]), (2,[(14,2),(22,1),(28,1),(38,1),(40,1)]), (1,[(11,1),(26,1),(41,1)]), (3,[(4,3),(18,2),(22,1),(44,1),(47,2)]), (1,[(18,1),(38,1),(41,1)]),
  (1,[(4,1),(18,1),(22,1),(38,1),(41,1)]), (1,[(18,1),(39,1),(41,1)]), (1,[(4,1),(22,1),(47,1)]), (1,[(5,1),(14,1),(38,1)]), (1,[(5,1),(14,1),(39,1)]),
  (2,[(14,1),(23,1),(41,1),(47,1)]), (2,[(9,1),(14,1),(23,1),(38,1),(43,1)]), (1,[(19,1),(48,1)]), (1,[(4,1),(19,1),(39,1)]), (1,[(14,1),(19,1),(38,1)]),
  (1,[(14,1),(19,1),(39,1)]), (2,[(11,2),(14,1),(19,1),(41,1),(44,1)]), (1,[(5,1),(6,1),(48,1)]), (1,[(4,1),(5,1),(6,1),(39,1)]), (1,[(23,1),(48,1)]),
  (1,[(5,1),(14,1),(48,1)]), (1,[(4,1),(23,1),(29,1)]), (1,[(10,1),(23,1),(29,1)]), (1,[(5,1),(11,1),(14,1),(29,1)]), (1,[(14,1),(23,1),(29,1)]),
  (1,[(17,1),(23,1),(29,1)]), (1,[(11,1),(14,1),(19,1),(29,1)]), (1,[(32,1),(48,1)]), (1,[(23,1),(26,1),(29,1)]), (1,[(5,1),(14,1),(23,1),(29,1),(48,1)]),
  (1,[(23,1),(29,1),(50,1)]), (3,[(4,3),(6,2),(23,1),(35,1),(47,2)]), (2,[(6,1),(9,1),(10,1),(23,1),(35,1),(48,1)]), (3,[(5,3),(6,2),(11,3),(14,1),(35,1),(41,2)]), (2,[(6,1),(17,2),(23,1),(35,1),(47,1)]),
  (1,[(6,1),(25,1),(47,1)]), (1,[(4,1),(23,1),(38,1)]), (1,[(10,1),(23,1),(38,1)]), (1,[(14,1),(23,1),(38,1)]), (1,[(4,1),(23,1),(39,1)]),
  (1,[(14,1),(23,1),(39,1)]), (2,[(4,1),(14,1),(33,1),(34,1),(38,2)]), (1,[(14,1),(34,1),(38,1)]), (1,[(5,1),(11,1),(14,1),(41,1)]), (3,[(4,3),(19,2),(23,1),(44,1),(47,2)]),
  (2,[(14,1),(19,1),(38,2),(41,1),(44,1)]), (1,[(4,1),(14,1),(19,1),(38,1),(47,1)]), (2,[(14,1),(19,1),(39,2),(41,1),(44,1)]), (1,[(4,1),(23,1),(47,1)]), (1,[(5,1),(38,1),(41,1)]),
  (1,[(5,1),(39,1),(41,1)]), (1,[(41,1),(47,1)]), (1,[(43,1),(47,1)]), (1,[(44,1),(48,1)]), (1,[(4,1),(39,1),(44,1)]),
  (2,[(14,1),(19,1),(38,2),(41,1),(44,1)]), (2,[(14,1),(19,1),(39,2),(41,1),(44,1)]), (1,[(11,1),(41,1),(44,1)]), (1,[(5,1),(35,1),(48,1)]), (1,[(4,1),(5,1),(35,1),(39,1)])
]

private def certsStep7_p10 : List (Nat × List (Nat × Nat)) := [
  (1,[(47,1),(48,1)]), (1,[(5,1),(41,1),(48,1)]), (1,[(4,1),(29,1),(47,1)]), (1,[(9,1),(29,1),(48,1)]), (1,[(5,1),(11,1),(29,1),(41,1)]),
  (1,[(23,1),(29,1),(41,1)]), (1,[(17,1),(29,1),(47,1)]), (1,[(11,1),(14,1),(29,1),(44,1)]), (2,[(24,1),(25,1),(29,2),(47,1),(48,1)]), (1,[(26,1),(29,1),(47,1)]),
  (1,[(5,1),(29,1),(41,1),(47,1),(48,1)]), (1,[(29,1),(47,1),(50,1)]), (1,[(4,1),(35,1),(47,1)]), (1,[(9,1),(35,1),(48,1)]), (1,[(5,1),(11,1),(35,1),(41,1)]),
  (1,[(17,1),(35,1),(47,1)]), (2,[(24,1),(25,1),(35,2),(47,1),(48,1)]), (1,[(4,1),(38,1),(47,1)]), (1,[(9,1),(38,1),(48,1)]), (1,[(23,1),(38,1),(41,1)]),
  (1,[(4,1),(39,1),(47,1)]), (1,[(23,1),(39,1),(41,1)]), (1,[(4,1),(40,1),(47,1)]), (1,[(14,1),(40,1),(47,1)]), (1,[(5,1),(11,1),(41,2)]),
  (1,[(4,1),(44,1),(47,1)]), (1,[(38,1),(41,1),(44,1)]), (1,[(4,1),(38,1),(41,1),(44,1),(47,1)]), (1,[(39,1),(41,1),(44,1)]), (1,[(4,1),(47,2)]),
  (1,[(27,1),(38,1)]), (1,[(27,1),(39,1)]), (2,[(22,1),(28,1),(39,1),(49,1)]), (2,[(3,2),(22,1),(28,1),(38,1),(40,1)]), (1,[(7,1),(18,1),(39,1)]),
  (1,[(8,1),(18,1),(39,1)]), (1,[(15,1),(18,1),(38,1)]), (1,[(15,1),(18,1),(39,1)]), (3,[(11,2),(16,1),(18,3),(39,1),(49,2)]), (1,[(7,1),(20,1),(39,1)]),
  (1,[(8,1),(20,1),(39,1)]), (1,[(7,1),(22,1),(39,1)]), (1,[(27,1),(48,1)]), (1,[(8,1),(22,1),(29,1)]), (1,[(3,1),(7,1),(22,1),(29,1)]),
  (1,[(11,1),(27,1),(29,1)]), (1,[(15,1),(22,1),(29,1)]), (3,[(3,3),(11,2),(16,1),(22,1),(28,2),(29,3)]), (1,[(11,1),(15,1),(18,1),(29,1)]), (1,[(7,1),(31,1),(39,1)]),
  (1,[(22,1),(27,1),(29,1)]), (1,[(7,1),(22,1),(27,1),(29,1),(39,1)]), (1,[(3,1),(22,1),(28,1),(29,1)]), (2,[(8,1),(22,1),(35,1),(39,1),(46,1)]), (1,[(7,1),(21,1),(39,1)]),
  (2,[(11,1),(16,1),(20,1),(27,1),(35,1),(39,1)]), (2,[(11,1),(16,1),(21,2),(39,1),(49,1)]), (1,[(7,1),(37,1),(39,1)]), (1,[(8,1),(22,1),(38,1)]), (1,[(3,1),(7,1),(22,1),(38,1)]),
  (1,[(15,1),(22,1),(38,1)]), (1,[(8,1),(22,1),(39,1)]), (1,[(15,1),(22,1),(39,1)]), (2,[(8,2),(22,1),(28,1),(38,1),(40,1)]), (2,[(15,2),(22,1),(28,1),(38,1),(40,1)]),
  (2,[(11,1),(16,1),(26,1),(27,1),(39,1),(41,1)]), (2,[(8,2),(18,1),(22,1),(44,1),(47,1)]), (3,[(18,3),(38,2),(39,1),(40,1),(49,2)]), (1,[(8,1),(18,1),(22,1),(38,1),(49,1)]), (1,[(18,1),(39,1),(49,1)]),
  (1,[(8,1),(22,1),(47,1)]), (1,[(5,1),(15,1),(38,1)]), (1,[(5,1),(15,1),(39,1)]), (2,[(15,1),(23,1),(39,1),(93,1)]), (2,[(3,1),(9,1),(15,1),(34,1),(38,2)]),
  (1,[(7,1),(19,1),(39,1)]), (1,[(8,1),(19,1),(39,1)]), (1,[(15,1),(19,1),(38,1)]), (1,[(15,1),(19,1),(39,1)]), (2,[(11,1),(15,1),(16,1),(19,1),(39,1),(44,1)])
]

private def certsStep7_p11 : List (Nat × List (Nat × Nat)) := [
  (1,[(5,1),(6,1),(7,1),(39,1)]), (1,[(5,1),(6,1),(8,1),(39,1)]), (1,[(7,1),(23,1),(39,1)]), (1,[(5,1),(15,1),(48,1)]), (1,[(8,1),(23,1),(29,1)]),
  (1,[(3,1),(7,1),(23,1),(29,1)]), (1,[(5,1),(11,1),(15,1),(29,1)]), (1,[(15,1),(23,1),(29,1)]), (1,[(3,1),(16,1),(23,1),(29,1)]), (1,[(11,1),(15,1),(19,1),(29,1)]),
  (1,[(7,1),(32,1),(39,1)]), (1,[(23,1),(27,1),(29,1)]), (1,[(5,1),(7,1),(15,1),(23,1),(29,1),(39,1)]), (1,[(3,1),(23,1),(28,1),(29,1)]), (2,[(6,1),(8,2),(23,1),(35,1),(47,1)]),
  (1,[(3,1),(7,1),(23,1),(35,1)]), (1,[(5,1),(6,1),(11,1),(49,1)]), (3,[(3,1),(6,1),(9,2),(11,1),(15,1),(16,2),(23,1),(35,2),(39,1)]), (1,[(7,1),(13,1),(23,1),(35,1)]), (1,[(8,1),(23,1),(38,1)]),
  (1,[(3,1),(7,1),(23,1),(38,1)]), (1,[(15,1),(23,1),(38,1)]), (1,[(8,1),(23,1),(39,1)]), (1,[(15,1),(23,1),(39,1)]), (2,[(8,1),(15,1),(33,1),(34,1),(38,2)]),
  (1,[(15,1),(34,1),(38,1)]), (1,[(5,1),(11,1),(14,1),(49,1)]), (2,[(8,2),(19,1),(23,1),(44,1),(47,1)]), (2,[(15,1),(19,1),(38,1),(39,1),(40,1),(44,1)]), (4,[(8,4),(15,3),(19,3),(23,2),(38,3),(39,1),(40,1),(44,1),(47,2)]),
  (1,[(15,1),(39,1),(44,1)]), (1,[(8,1),(23,1),(47,1)]), (1,[(5,1),(12,1),(41,1)]), (1,[(5,1),(13,1),(41,1)]), (1,[(24,1),(41,1)]),
  (1,[(24,1),(43,1)]), (1,[(25,1),(44,1)]), (1,[(4,1),(13,1),(44,1)]), (2,[(12,2),(14,1),(19,1),(41,1),(44,1)]), (2,[(13,2),(14,1),(19,1),(41,1),(44,1)]),
  (2,[(41,1),(42,1),(44,1),(45,1)]), (1,[(5,1),(25,1),(35,1)]), (1,[(4,1),(5,1),(13,1),(35,1)]), (1,[(25,1),(47,1)]), (1,[(5,1),(25,1),(41,1)]),
  (1,[(4,1),(24,1),(29,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(29,2)]), (3,[(5,3),(29,2),(30,1),(41,1),(42,2)]), (1,[(32,1),(41,1)]), (2,[(9,1),(17,1),(24,1),(29,1),(30,1),(41,1)]),
  (2,[(14,2),(29,1),(30,1),(44,1),(45,1)]), (1,[(24,1),(25,1),(29,1)]), (1,[(5,1),(31,1),(41,1)]), (1,[(5,1),(24,1),(25,1),(29,1),(41,1)]), (1,[(24,1),(29,1),(50,1)]),
  (1,[(4,1),(24,1),(35,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(35,2)]), (3,[(5,3),(35,2),(36,1),(41,1),(42,2)]), (2,[(9,1),(17,1),(24,1),(35,1),(36,1),(41,1)]), (1,[(24,1),(25,1),(35,1)]),
  (2,[(4,2),(12,1),(24,1),(38,1),(47,1)]), (1,[(9,1),(25,1),(38,1)]), (1,[(12,1),(23,1),(41,1)]), (2,[(4,2),(13,1),(24,1),(39,1),(47,1)]), (1,[(13,1),(23,1),(41,1)]),
  (1,[(4,1),(24,1),(40,1)]), (1,[(12,1),(34,1),(41,1)]), (1,[(5,1),(41,1),(42,1)]), (1,[(4,1),(24,1),(44,1)]), (1,[(12,1),(41,1),(44,1)]),
  (1,[(4,1),(12,1),(24,1),(41,1),(44,1)]), (1,[(13,1),(41,1),(44,1)]), (1,[(4,1),(24,1),(47,1)]), (1,[(5,1),(12,1),(42,1)]), (1,[(5,1),(13,1),(42,1)]),
  (1,[(24,1),(42,1)]), (1,[(9,1),(12,1),(42,1)]), (1,[(25,1),(45,1)]), (1,[(4,1),(13,1),(45,1)]), (2,[(12,2),(14,1),(19,1),(42,1),(45,1)])
]

private def certsStep7_p12 : List (Nat × List (Nat × Nat)) := [
  (2,[(13,2),(14,1),(19,1),(42,1),(45,1)]), (1,[(42,1),(45,1)]), (1,[(5,1),(25,1),(36,1)]), (1,[(4,1),(5,1),(13,1),(36,1)]), (1,[(11,1),(24,1),(25,1)]),
  (1,[(5,1),(25,1),(42,1)]), (1,[(4,1),(24,1),(30,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(30,2)]), (1,[(5,1),(30,1),(42,1)]), (1,[(32,1),(42,1)]),
  (1,[(17,1),(24,1),(30,1)]), (1,[(14,1),(30,1),(45,1)]), (1,[(24,1),(25,1),(30,1)]), (1,[(5,1),(31,1),(42,1)]), (1,[(5,1),(24,1),(25,1),(30,1),(42,1)]),
  (1,[(24,1),(30,1),(50,1)]), (1,[(4,1),(24,1),(36,1)]), (2,[(9,1),(10,1),(24,1),(25,1),(36,2)]), (1,[(5,1),(36,1),(42,1)]), (1,[(17,1),(24,1),(36,1)]),
  (1,[(24,1),(25,1),(36,1)]), (1,[(4,1),(11,1),(12,1),(24,1)]), (1,[(10,1),(11,1),(12,1),(24,1)]), (1,[(12,1),(23,1),(42,1)]), (1,[(4,1),(11,1),(13,1),(24,1)]),
  (1,[(13,1),(23,1),(42,1)]), (1,[(12,1),(33,1),(42,1)]), (1,[(12,1),(34,1),(42,1)]), (1,[(5,1),(42,2)]), (1,[(4,1),(24,1),(45,1)]),
  (1,[(12,1),(42,1),(44,1)]), (1,[(4,1),(12,1),(24,1),(42,1),(45,1)]), (1,[(13,1),(42,1),(44,1)]), (1,[(4,1),(11,1),(24,2)]), (1,[(26,1),(40,1)]),
  (2,[(26,1),(27,1),(41,1),(49,1)]), (1,[(28,1),(41,1)]), (2,[(28,1),(40,1),(43,1),(50,1)]), (1,[(7,1),(18,1),(41,1)]), (3,[(4,2),(8,1),(18,3),(41,1),(49,2)]),
  (1,[(14,1),(18,1),(40,1)]), (3,[(14,2),(15,1),(18,3),(41,1),(49,2)]), (1,[(16,1),(18,1),(41,1)]), (2,[(7,2),(20,1),(26,1),(35,1),(41,1)]), (2,[(4,1),(8,1),(20,2),(41,1),(49,1)]),
  (1,[(28,1),(48,1)]), (1,[(7,1),(26,1),(41,1)]), (1,[(4,1),(28,1),(29,1)]), (3,[(7,2),(10,1),(28,1),(29,3),(50,2)]), (1,[(16,1),(26,1),(29,1)]),
  (1,[(14,1),(28,1),(29,1)]), (3,[(16,2),(17,1),(28,1),(29,3),(50,2)]), (1,[(14,1),(16,1),(18,1),(29,1)]), (1,[(25,1),(28,1),(29,1)]), (1,[(26,1),(28,1),(29,1)]),
  (1,[(7,1),(26,1),(28,1),(29,1),(41,1)]), (1,[(28,1),(29,1),(50,1)]), (1,[(41,1),(46,1)]), (2,[(7,1),(10,1),(28,1),(35,2),(50,1)]), (2,[(16,2),(20,1),(26,1),(35,1),(41,1)]),
  (2,[(16,1),(17,1),(28,1),(35,2),(50,1)]), (1,[(25,1),(28,1),(35,1)]), (2,[(4,2),(22,1),(28,1),(38,1),(40,1)]), (2,[(7,1),(10,1),(28,1),(38,2),(50,1)]), (2,[(14,2),(22,1),(28,1),(38,1),(40,1)]),
  (2,[(4,1),(8,1),(22,1),(28,1),(39,1),(41,1)]), (2,[(14,1),(15,1),(22,1),(28,1),(39,1),(41,1)]), (1,[(4,1),(28,1),(40,1)]), (1,[(14,1),(28,1),(40,1)]), (1,[(16,1),(26,1),(41,1)]),
  (1,[(4,1),(28,1),(44,1)]), (1,[(18,1),(40,1),(41,1)]), (1,[(4,1),(18,1),(28,1),(40,1),(41,1)]), (1,[(18,1),(41,1),(49,1)]), (1,[(4,1),(22,1),(93,1)]),
  (1,[(27,1),(40,1)]), (1,[(27,1),(49,1)]), (1,[(28,1),(49,1)]), (1,[(3,1),(28,1),(40,1)]), (1,[(7,1),(18,1),(49,1)])
]

private def certsStep7_p13 : List (Nat × List (Nat × Nat)) := [
  (1,[(8,1),(18,1),(49,1)]), (1,[(15,1),(18,1),(40,1)]), (1,[(15,1),(18,1),(49,1)]), (1,[(16,1),(18,1),(49,1)]), (1,[(7,1),(20,1),(49,1)]),
  (1,[(8,1),(20,1),(49,1)]), (1,[(7,1),(22,1),(49,1)]), (1,[(7,1),(27,1),(41,1)]), (1,[(8,1),(28,1),(29,1)]), (1,[(3,1),(7,1),(28,1),(29,1)]),
  (1,[(16,1),(27,1),(29,1)]), (1,[(15,1),(28,1),(29,1)]), (1,[(3,1),(16,1),(28,1),(29,1)]), (1,[(15,1),(16,1),(18,1),(29,1)]), (1,[(7,1),(31,1),(49,1)]),
  (1,[(27,1),(28,1),(29,1)]), (1,[(7,1),(27,1),(28,1),(29,1),(49,1)]), (1,[(3,1),(28,2),(29,1)]), (1,[(46,1),(49,1)]), (1,[(7,1),(21,1),(49,1)]),
  (1,[(16,1),(27,1),(35,1)]), (1,[(16,1),(21,1),(49,1)]), (1,[(7,1),(37,1),(49,1)]), (2,[(8,2),(22,1),(28,1),(38,1),(40,1)]), (1,[(3,1),(7,1),(28,1),(38,1)]),
  (2,[(15,2),(22,1),(28,1),(38,1),(40,1)]), (1,[(8,1),(28,1),(39,1)]), (1,[(15,1),(28,1),(39,1)]), (1,[(8,1),(28,1),(40,1)]), (1,[(15,1),(28,1),(40,1)]),
  (1,[(16,1),(27,1),(41,1)]), (1,[(18,1),(33,1),(49,1)]), (1,[(18,1),(40,1),(49,1)]), (1,[(8,1),(18,1),(28,1),(40,1),(49,1)]), (1,[(18,1),(49,2)]),
  (1,[(8,1),(28,1),(47,1)]), (1,[(26,1),(43,1)]), (1,[(3,1),(26,1),(41,1)]), (1,[(41,1),(50,1)]), (1,[(43,1),(50,1)]),
  (1,[(10,1),(18,1),(41,1)]), (1,[(3,1),(4,1),(18,1),(41,1)]), (1,[(14,1),(18,1),(43,1)]), (1,[(3,1),(14,1),(18,1),(41,1)]), (1,[(17,1),(18,1),(41,1)]),
  (2,[(10,2),(20,1),(26,1),(35,1),(41,1)]), (1,[(3,1),(4,1),(20,1),(41,1)]), (1,[(48,1),(50,1)]), (1,[(10,1),(26,1),(41,1)]), (1,[(4,1),(29,1),(50,1)]),
  (1,[(10,1),(29,1),(50,1)]), (1,[(17,1),(26,1),(29,1)]), (1,[(14,1),(29,1),(50,1)]), (1,[(17,1),(29,1),(50,1)]), (1,[(14,1),(17,1),(18,1),(29,1)]),
  (1,[(25,1),(29,1),(50,1)]), (1,[(26,1),(29,1),(50,1)]), (1,[(10,1),(26,1),(29,1),(41,1),(50,1)]), (1,[(29,1),(50,2)]), (1,[(4,1),(35,1),(50,1)]),
  (1,[(10,1),(35,1),(50,1)]), (2,[(17,2),(20,1),(26,1),(35,1),(41,1)]), (1,[(17,1),(35,1),(50,1)]), (1,[(21,1),(25,1),(41,1)]), (1,[(4,1),(38,1),(50,1)]),
  (1,[(10,1),(38,1),(50,1)]), (1,[(14,1),(22,1),(43,1)]), (1,[(4,1),(39,1),(50,1)]), (1,[(14,1),(39,1),(50,1)]), (1,[(4,1),(28,1),(43,1)]),
  (1,[(14,1),(28,1),(43,1)]), (1,[(17,1),(26,1),(41,1)]), (1,[(4,1),(44,1),(50,1)]), (1,[(18,1),(41,1),(43,1)]), (1,[(4,1),(18,1),(41,1),(43,1),(50,1)]),
  (1,[(3,1),(18,1),(41,2)]), (1,[(4,1),(47,1),(50,1)])
]

/-- Flattened pure-integer cone certificates for FM Step 7 (1117 pairs, elimIdx=20). -/
def certsStep7 : List (Nat × List (Nat × Nat)) := certsStep7_p0 ++ certsStep7_p1 ++ certsStep7_p2 ++ certsStep7_p3 ++ certsStep7_p4 ++ certsStep7_p5 ++ certsStep7_p6 ++ certsStep7_p7 ++ certsStep7_p8 ++ certsStep7_p9 ++ certsStep7_p10 ++ certsStep7_p11 ++ certsStep7_p12 ++ certsStep7_p13

/-! ### Section 4: Kernel-Checked Verification of All 7 FM Steps (ZERO `native_decide`) -/

theorem fm_step1_verified : verifyFMStep 20 26 R0 R1 certsStep1 = true := by
  decide

theorem fm_step2_verified : verifyFMStep 20 25 R1 R2 certsStep2 = true := by
  decide

theorem fm_step3_verified : verifyFMStep 20 24 R2 R3 certsStep3 = true := by
  decide

theorem fm_step4_verified : verifyFMStep 23 23 R3 R4 certsStep4 = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fm_step5_verified : verifyFMStep 21 22 R4 R5 certsStep5 = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fm_step6_verified : verifyFMStep 21 21 R5 R6 certsStep6 = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fm_step7_verified : verifyFMStep 20 20 R6 R7 certsStep7 = true := by
  decide

/-- Check integer matrix identity `B2 * R0 = [I_20 | 0_{20 × 7}]`. -/
def checkB2R0 : Bool :=
  (List.range 20).all fun r =>
    let bRow := B2Matrix.getD r []
    (List.range 27).all fun j =>
      let dot := (List.range 27).foldl (fun acc c => acc + (bRow.getD c 0) * ((R0.getD c []).getD j 0)) 0
      dot == (if r == j then 1 else 0)

theorem b2_mul_r0_eq_id : checkB2R0 = true := by
  decide

lemma r0_lengths : ∀ r ∈ R0, r.length = 27 := by
  have h : R0.all (fun r => r.length == 27) = true := by decide
  simpa [List.all_eq_true, beq_iff_eq] using h

lemma r0_length_eq : R0.length = 27 := by decide

lemma dotIntAux_eq_fin_sum {m : Nat} (x : Nat → ℝ) :
    ∀ (v : List Int) (off : Nat), v.length = m →
      dotIntAux off v x = ∑ i : Fin m, ((v.getD i.val 0 : Int) : ℝ) * x (off + i.val) := by
  induction m with
  | zero =>
      intro v off hv
      cases v with
      | nil => simp [dotIntAux]
      | cons _ _ => simp at hv
  | succ m ih =>
      intro v off hv
      cases v with
      | nil => simp at hv
      | cons a as =>
          have has : as.length = m := by simpa using hv
          simp only [dotIntAux, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero, List.getD_cons_zero,
            Fin.val_succ, List.getD_cons_succ]
          rw [ih as (off + 1) has]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          omega

lemma dotInt_eq_fin_sum {m : Nat} {v : List Int} (hv : v.length = m) (x : Nat → ℝ) :
    dotInt v x = ∑ i : Fin m, ((v.getD i.val 0 : Int) : ℝ) * x i.val := by
  simpa [dotInt] using dotIntAux_eq_fin_sum x v 0 hv

lemma b2_row_dot_r0_eq (r : Fin 20) (j : Fin 27) :
    ∑ c : Fin 27, (((B2Matrix.getD r.val []).getD c.val 0 : Int) : ℝ) *
        (((R0.getD c.val []).getD j.val 0 : Int) : ℝ) =
      if r.val = j.val then 1 else 0 := by
  have hcheck := b2_mul_r0_eq_id
  simp only [checkB2R0, List.all_eq_true, List.mem_range, beq_iff_eq] at hcheck
  have hint := hcheck r.val r.isLt j.val j.isLt
  have hfold : ∀ (n : Nat) (f : Nat → Int),
      (List.range n).foldl (fun acc c => acc + f c) 0 = ∑ c : Fin n, f c.val := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Fin.sum_univ_castSucc]
        rfl
  rw [hfold] at hint
  have hcast : ((∑ c : Fin 27, (B2Matrix.getD r.val []).getD c.val 0 *
      (R0.getD c.val []).getD j.val 0 : Int) : ℝ) =
      ((if r.val = j.val then (1 : Int) else 0) : ℝ) := by
    exact_mod_cast hint
  rw [Int.cast_sum] at hcast
  convert hcast using 1
  · refine Finset.sum_congr rfl fun c _ => by push_cast; rfl
  · by_cases h : r.val = j.val <;> simp [h]

/-- Exact `B2` entry `(r, c)` as an integer in `{0, 1}`. -/
def B2Entry (r : Fin 20) (c : Fin 27) : Int :=
  (B2Matrix.getD r.val []).getD c.val 0

/-- **MAIN THEOREM OF MODULE 1 (Backward Fourier–Motzkin Lifting from 94 Facets).**
If `v : Fin 20 → ℝ` satisfies all 94 facet inequalities `f ∈ R7`, then there exist nonnegative
weights `W : Fin 27 → ℝ` (`∀ c, 0 ≤ W c`) satisfying the exact moment equations `B2 *ᵥ W = v`. -/
theorem exists_weights_of_facets94 (v : Fin 20 → ℝ)
    (h94 : ∀ f ∈ R7, 0 ≤ dotInt f (padFin v)) :
    ∃ W : Fin 27 → ℝ, (∀ c, 0 ≤ W c) ∧
      ∀ r : Fin 20, ∑ c : Fin 27, (B2Entry r c : ℝ) * W c = v r := by
  obtain ⟨t7, h6⟩ := fm_step_lift fm_step7_verified h94
  obtain ⟨t6, h5⟩ := fm_step_lift fm_step6_verified h6
  obtain ⟨t5, h4⟩ := fm_step_lift fm_step5_verified h5
  obtain ⟨t4, h3⟩ := fm_step_lift fm_step4_verified h4
  obtain ⟨t3, h2⟩ := fm_step_lift fm_step3_verified h3
  obtain ⟨t2, h1⟩ := fm_step_lift fm_step2_verified h2
  obtain ⟨t1, h0⟩ := fm_step_lift fm_step1_verified h1
  let xFull : Nat → ℝ :=
    insertAt 20 t1 (insertAt 20 t2 (insertAt 20 t3 (insertAt 23 t4
      (insertAt 21 t5 (insertAt 21 t6 (insertAt 20 t7 (padFin v)))))))
  have hx_prefix : ∀ i : Fin 20, xFull i.val = v i := by
    intro i
    have hi20 : i.val < 20 := i.isLt
    have hi21 : i.val < 21 := by omega
    have hi23 : i.val < 23 := by omega
    simp only [xFull]
    rw [insertAt_lt _ _ hi20, insertAt_lt _ _ hi20, insertAt_lt _ _ hi20,
        insertAt_lt _ _ hi23, insertAt_lt _ _ hi21, insertAt_lt _ _ hi21,
        insertAt_lt _ _ hi20]
    simp [padFin, hi20]
  let W : Fin 27 → ℝ := fun c => dotInt (R0.getD c.val []) xFull
  refine ⟨W, ?_, ?_⟩
  · intro c
    have hc : c.val < R0.length := by rw [r0_length_eq]; exact c.isLt
    have hmem : R0.getD c.val [] ∈ R0 := by
      rw [getD_eq_getElem_of_lt _ _ _ hc]
      exact List.getElem_mem hc
    exact h0 _ hmem
  · intro r
    have hW_expand : ∀ c : Fin 27, W c = ∑ j : Fin 27, (((R0.getD c.val []).getD j.val 0 : Int) : ℝ) * xFull j.val := by
      intro c
      have hc : c.val < R0.length := by rw [r0_length_eq]; exact c.isLt
      have hmem : R0.getD c.val [] ∈ R0 := by
        rw [getD_eq_getElem_of_lt _ _ _ hc]; exact List.getElem_mem hc
      exact dotInt_eq_fin_sum (r0_lengths _ hmem) xFull
    simp_rw [hW_expand, B2Entry, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 27,
        (∑ c : Fin 27, (((B2Matrix.getD r.val []).getD c.val 0 : Int) : ℝ) *
          ((((R0.getD c.val []).getD j.val 0 : Int) : ℝ) * xFull j.val)) =
        (if r.val = j.val then 1 else 0) * xFull j.val := by
      intro j
      have hfactor :
          (∑ c : Fin 27, (((B2Matrix.getD r.val []).getD c.val 0 : Int) : ℝ) *
            ((((R0.getD c.val []).getD j.val 0 : Int) : ℝ) * xFull j.val)) =
          (∑ c : Fin 27, (((B2Matrix.getD r.val []).getD c.val 0 : Int) : ℝ) *
            (((R0.getD c.val []).getD j.val 0 : Int) : ℝ)) * xFull j.val := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfactor, b2_row_dot_r0_eq r j]
    simp_rw [hinner]
    let r27 : Fin 27 := ⟨r.val, by omega⟩
    rw [Finset.sum_eq_single r27]
    · simp only [r27, ↓reduceIte, one_mul]
      exact hx_prefix r
    · intro j _ hj
      have hne : r.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r27) h

/-! ### Section 5: Exact `S₃ × S₃` Symmetry Reduction from 94 Facets to 10 Orbit Representatives -/

/-- Exact `20 × 20` integer moment-transformation matrix for generator `swap_col01`. -/
def genMat0 : List (List Int) := [
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0]
]

/-- Exact `20 × 20` integer moment-transformation matrix for generator `swap_col12`. -/
def genMat1 : List (List Int) := [
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,m1,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,m1,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,z0,z0,m1,m1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,m1,m1,m1,m1,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,p1,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [p1,m1,m1,z0,z0,m1,m1,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,p1,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [p1,z0,z0,m1,m1,m1,m1,z0,z0,z0,z0,z0,z0,p1,p1,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,p1,z0,z0,z0,z0,z0,z0,z0,m1,m2,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [p1,m1,m1,m1,m1,m1,m1,p1,p1,p1,p1,p1,p1,p1,p1,p1,m1,m1,m1,m1],
  [z0,z0,p1,z0,p1,z0,p1,z0,m1,m2,z0,m1,m2,z0,m1,m2,z0,p1,p2,p3],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,p1,z0,z0,p1,z0,z0,m1,m3],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1]
]

/-- Exact `20 × 20` integer moment-transformation matrix for generator `swap_pos01`. -/
def genMat2 : List (List Int) := [
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1]
]

/-- Exact `20 × 20` integer moment-transformation matrix for generator `swap_pos12`. -/
def genMat3 : List (List Int) := [
  [p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1,z0],
  [z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,z0,p1]
]

/-- Lookup generator `20 × 20` matrix by index `g : Fin 4`. -/
def genMat (g : Fin 4) : List (List Int) :=
  match g with
  | ⟨0, _⟩ => genMat0
  | ⟨1, _⟩ => genMat1
  | ⟨2, _⟩ => genMat2
  | ⟨3, _⟩ => genMat3

/-- Apply transpose of generator `g` to a 20D facet covector `f`: `(T_gᵀ f)[j] = ∑_i f[i] * T_g[i, j]`. -/
def applyGenVec (g : Fin 4) (f : List Int) : List Int :=
  let T := genMat g
  (List.range 20).map fun j =>
    (List.range 20).foldl (fun acc i => acc + (f.getD i 0) * ((T.getD i []).getD j 0)) 0

/-- Apply a word of generators `w : List (Fin 4)` to a facet covector `f`. -/
def applyWordVec : List (Fin 4) → List Int → List Int
  | [], f => f
  | g :: gs, f => applyGenVec g (applyWordVec gs f)

/-- Indices in `R7` of the 10 canonical orbit representatives (`#1..#10`). -/
def orbitRepIdx : Fin 10 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 15
  | ⟨5, _⟩ => 24
  | ⟨6, _⟩ => 27
  | ⟨7, _⟩ => 53
  | ⟨8, _⟩ => 34
  | ⟨9, _⟩ => 72

/-- The 10 canonical orbit representative covectors in `R7`. -/
def orbitRepVec (o : Fin 10) : List Int := R7.getD (orbitRepIdx o) []

/-- For each facet `i ∈ 0..93`, explicit `(orbitIdx, generatorWord)` mapping `orbitRepVec o ↦ R7[i]`. -/
def facetOrbitWitnesses : List (Fin 10 × List (Fin 4)) := [
  (0, []), (0, [0]), (0, [1, 0]), (1, []),
  (1, [3]), (1, [0]), (1, [3, 0]), (1, [2, 3]),
  (2, []), (3, []), (2, [1]), (1, [2, 3, 1, 0]),
  (1, [1, 0]), (3, [1]), (3, [3]), (4, []),
  (3, [2, 3, 1]), (4, [2, 1]), (1, [2, 3, 0]), (2, [0, 1]),
  (2, [0]), (4, [3, 0]), (3, [2, 3, 0, 1]), (4, [2, 0, 1]),
  (5, []), (4, [3, 1]), (4, [0]), (6, []),
  (5, [2, 3, 1, 0]), (1, [3, 1, 0]), (2, [0, 1, 0]), (4, [2, 0, 1, 0]),
  (6, [2, 0, 1]), (4, [3]), (8, []), (3, [3, 0, 1]),
  (4, [0, 1, 0]), (8, [3, 2, 0, 1, 0]), (2, [1, 0]), (4, [3, 1, 0]),
  (4, [2, 1, 0]), (5, [3, 0]), (8, [2, 1]), (6, [2, 1]),
  (4, [0, 1]), (6, [0, 1]), (6, [3]), (8, [3, 2, 0, 1]),
  (6, [3, 1]), (8, [2, 1, 0]), (8, [0]), (3, [0, 1]),
  (5, [1, 0]), (7, []), (5, [0]), (3, [2, 3]),
  (4, [2]), (4, [3, 0, 1]), (8, [3, 2]), (5, [2, 3]),
  (4, [2, 0]), (6, [2]), (5, [2, 3, 0]), (8, [3, 2, 0]),
  (3, [3, 1]), (4, [1]), (4, [3, 0, 1, 0]), (5, [3]),
  (8, [3, 2, 1]), (6, [3, 0, 1]), (8, [1]), (8, [2, 0, 1, 0]),
  (9, []), (9, [2, 1, 0]), (5, [3, 1, 0]), (8, [2, 0]),
  (8, [0, 1, 0]), (9, [1, 0]), (9, [3]), (4, [1, 0]),
  (6, [1]), (8, [2, 0, 1]), (8, [1, 0]), (9, [2, 0]),
  (8, [3, 2, 1, 0]), (9, [1]), (9, [2]), (8, [2]),
  (8, [0, 1]), (9, [3, 0]), (9, [0]), (9, [0, 1, 0]),
  (9, [0, 1]), (9, [3, 1])
]

/-- Check all 94 facets are generated from the 10 orbit representatives by `facetOrbitWitnesses`. -/
def checkAll94Orbits : Bool :=
  (R7.length == 94) && (facetOrbitWitnesses.length == 94) &&
  (List.range 94).all fun i =>
    let w := facetOrbitWitnesses.getD i (0, [])
    applyWordVec w.2 (orbitRepVec w.1) == R7.getD i []

set_option maxRecDepth 4096 in
theorem all94_facets_in_10_orbits : checkAll94Orbits = true := by
  decide

lemma r7_length_eq : R7.length = 94 := by decide

lemma r7_row_lengths : ∀ f ∈ R7, f.length = 20 := by
  have h : R7.all (fun f => f.length == 20) = true := by decide
  simpa [List.all_eq_true, beq_iff_eq] using h

lemma orbitRepIdx_lt : ∀ o : Fin 10, orbitRepIdx o < 94 := by decide

lemma applyGenVec_length (g : Fin 4) (f : List Int) : (applyGenVec g f).length = 20 := by
  simp [applyGenVec]

lemma dotInt_applyGenVec {g : Fin 4} {f : List Int} (hf : f.length = 20)
    (v : Fin 20 → ℝ) :
    dotInt (applyGenVec g f) (padFin v) =
      dotInt f (padFin (fun i : Fin 20 =>
        ∑ j : Fin 20, ((((genMat g).getD i.val []).getD j.val 0 : Int) : ℝ) * v j)) := by
  rw [dotInt_eq_fin_sum (applyGenVec_length g f), dotInt_eq_fin_sum hf]
  have hfold : ∀ (n : Nat) (h : Nat → Int),
      (List.range n).foldl (fun acc i => acc + h i) 0 = ∑ i : Fin n, h i.val := by
    intro n h
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Fin.sum_univ_castSucc]
        rfl
  have hget : ∀ j : Fin 20,
      ((applyGenVec g f).getD j.val 0 : Int) =
        ∑ i : Fin 20, (f.getD i.val 0) * (((genMat g).getD i.val []).getD j.val 0) := by
    intro j
    have hlt : j.val < (applyGenVec g f).length := by rw [applyGenVec_length]; exact j.isLt
    rw [getD_eq_getElem_of_lt _ _ _ hlt]
    simp only [applyGenVec, List.getElem_map, List.getElem_range]
    exact hfold 20 _
  simp only [padFin, Fin.is_lt, ↓reduceDIte]
  simp_rw [hget, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Abstract `S₃ × S₃` Orbit Reduction Theorem.**
Given any type `α` of POVMs with a moment map `v : α → (Fin 20 → ℝ)` and 4 generator actions
`act : Fin 4 → α → α` satisfying the 4 linear equivariance laws `v (act g P) = T_g *ᵥ v P`,
if all 10 orbit representatives are nonnegative on `α`, then all 94 facets in `R7` are
nonnegative on `α`! -/
theorem all94_of_10_orbits {α : Type*} (v : α → (Fin 20 → ℝ)) (act : Fin 4 → α → α)
    (hequiv : ∀ (g : Fin 4) (P : α) (i : Fin 20),
      v (act g P) i = ∑ j : Fin 20, ((((genMat g).getD i.val []).getD j.val 0 : Int) : ℝ) * v P j)
    (h10 : ∀ (o : Fin 10) (P : α), 0 ≤ dotInt (orbitRepVec o) (padFin (v P)))
    (P : α) :
    ∀ f ∈ R7, 0 ≤ dotInt f (padFin (v P)) := by
  have horb := all94_facets_in_10_orbits
  simp only [checkAll94Orbits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at horb
  rcases horb with ⟨⟨_, _⟩, hmatch⟩
  have hword_nn : ∀ (w : List (Fin 4)) (f : List Int), f.length = 20 →
      (∀ Q : α, 0 ≤ dotInt f (padFin (v Q))) →
      ∀ Q : α, 0 ≤ dotInt (applyWordVec w f) (padFin (v Q)) := by
    intro w
    induction w with
    | nil => intro f _ hf Q; exact hf Q
    | cons g gs ih =>
        intro f hf hnn Q
        have hgs_len : (applyWordVec gs f).length = 20 := by
          cases gs with
          | nil => exact hf
          | cons _ _ => exact applyGenVec_length _ _
        simp only [applyWordVec]
        rw [dotInt_applyGenVec hgs_len (v Q)]
        have hvec : (fun i : Fin 20 =>
            ∑ j : Fin 20, ((((genMat g).getD i.val []).getD j.val 0 : Int) : ℝ) * v Q j) = v (act g Q) := by
          funext i; exact (hequiv g Q i).symm
        rw [hvec]
        exact ih f hf hnn (act g Q)
  intro f hf
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  have hi94 : i < 94 := by rw [← r7_length_eq]; exact hi
  have heq := hmatch i hi94
  have hget : R7.getD i [] = f := (getD_eq_getElem_of_lt _ _ _ hi).trans hfi
  rw [← hget, ← heq]
  set w := facetOrbitWitnesses.getD i (0, [])
  have hrep_len : (orbitRepVec w.1).length = 20 := by
    have hmem : orbitRepVec w.1 ∈ R7 := by
      have hidx : orbitRepIdx w.1 < R7.length := by
        rw [r7_length_eq]; exact orbitRepIdx_lt w.1
      simp only [orbitRepVec, getD_eq_getElem_of_lt _ _ _ hidx]
      exact List.getElem_mem hidx
    exact r7_row_lengths _ hmem
  exact hword_nn w.2 (orbitRepVec w.1) hrep_len (h10 w.1) P

end POVM3.FM94
