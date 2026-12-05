module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.Defs
public import PaperLib.Combinatorics.Words.ChvatalSankoff
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Data.List.OfFn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model CS, Sticky-Braid Laws, and Rectangular LCS Equivalence

Formalizes Sections 3 and 4 of Alexander Tiskin's *The Chvátal–Sankoff problem: Understanding
random string comparison through stochastic processes* (`arXiv:2212.01582`, lines 384–660) under
standard Lean axioms:

- **Section 3.1**: Adjacent sorting wires `heckeSort` and $0$-Hecke / sticky-braid relations
  (`heckeSort_idem`, `heckeSort_comm_of_gt`, `heckeSort_braid`).
- **Section 3.2**: Rectangular particle conservation (`rectBottomParticles`, `rectRightHoles`,
  `rectSite_conservation`), step-initial LCS equivalence
  (`rectBottomParticles_lcsRect_eq_lcsLength`, `lcsLength_eq_bottomParticles`,
  `lcsLength_eq_rightHoles`), and square diagonal crossing counts
  (`lcsLength_eq_sub_rightParticles_of_length_eq`).
- **Section 4.1**: Proposition 2 (`p-cs-shape`: `csDiagState_particle_count_Ico`,
  `csDiagState_particle_count_tsum`) and Worked Examples 1–6 (`exampleWordA`, `exampleWordB`).
- **Section 4.2**: Model $\mathit{CS}$ measure (`uniformBoolMeasure`, `uniformStringMeasure`,
  `csMeasure`), Proposition 1 (`p-three-ind`: `csCellType_iIndepFun_three`,
  `csCellType_LShape_iIndepFun`, `csCellType_four_xor`, `csCellType_four_unique`, non-uniform
  failure `nonuniform_LShape_not_indep`), and duality invariance (`csDiagHalfState_dual_map`,
  `csDiagState_dual_map`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01582

open MeasureTheory ProbabilityTheory

/-! ### Section 3.1: 0-Hecke / sticky-braid monoid relations -/

/-- Adjacent sorting wire operator on `Fin N → α`: when `i + 1 < N`, sorts positions `i` and
`i + 1` using `comparatorGate true`, leaving all other wires unchanged. -/
def heckeSort {α : Type*} [LinearOrder α] {N : ℕ} (i : ℕ) (x : Fin N → α) : Fin N → α :=
  fun (k : Fin N) ↦ if h : i + 1 < N then
    if (k : ℕ) = i then (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).1
    else if (k : ℕ) = i + 1 then
      (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).2
    else x k
  else x k

lemma heckeSort_def {α : Type*} [LinearOrder α] {N : ℕ} (i : ℕ) (x : Fin N → α) :
    heckeSort i x = fun (k : Fin N) ↦ if h : i + 1 < N then
      if (k : ℕ) = i then (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).1
      else if (k : ℕ) = i + 1 then
        (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).2
      else x k
    else x k := by rfl

@[simp, grind =] lemma heckeSort_apply {α : Type*} [LinearOrder α] {N : ℕ} (i : ℕ)
    (x : Fin N → α) (k : Fin N) :
    heckeSort i x k = if h : i + 1 < N then
      if (k : ℕ) = i then (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).1
      else if (k : ℕ) = i + 1 then
        (comparatorGate true (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩)).2
      else x k
    else x k := by rfl

lemma heckeSort_of_ge {α : Type*} [LinearOrder α] {N i : ℕ} (h : N ≤ i + 1) (x : Fin N → α) :
    heckeSort i x = x := by
  ext k; simp [heckeSort_apply, Nat.not_lt_of_ge h]

@[grind =] lemma heckeSort_apply_fst {α : Type*} [LinearOrder α] {N i : ℕ} (h : i + 1 < N)
    (x : Fin N → α) :
    heckeSort i x ⟨i, Nat.lt_of_succ_lt h⟩ = min (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩) := by
  simp [heckeSort_apply, h, comparatorGate_true]

@[grind =] lemma heckeSort_apply_snd {α : Type*} [LinearOrder α] {N i : ℕ} (h : i + 1 < N)
    (x : Fin N → α) :
    heckeSort i x ⟨i + 1, h⟩ = max (x ⟨i, Nat.lt_of_succ_lt h⟩) (x ⟨i + 1, h⟩) := by
  simp [heckeSort_apply, h, comparatorGate_true]

lemma heckeSort_apply_ne {α : Type*} [LinearOrder α] {N i : ℕ} (x : Fin N → α) {k : Fin N}
    (hk1 : (k : ℕ) ≠ i) (hk2 : (k : ℕ) ≠ i + 1) : heckeSort i x k = x k := by
  by_cases h : i + 1 < N <;> simp [heckeSort_apply, h, hk1, hk2]

private lemma heckeSort_apply_mk {α : Type*} [LinearOrder α] {N i m : ℕ} (hm : m < N)
    (h1 : m ≠ i) (h2 : m ≠ i + 1) (x : Fin N → α) : heckeSort i x ⟨m, hm⟩ = x ⟨m, hm⟩ :=
  heckeSort_apply_ne x h1 h2

/-- Sticky-braid ($0$-Hecke) idempotence: `heckeSort i (heckeSort i x) = heckeSort i x`. -/
@[simp, grind =] theorem heckeSort_idem {α : Type*} [LinearOrder α] {N : ℕ} (i : ℕ)
    (x : Fin N → α) : heckeSort i (heckeSort i x) = heckeSort i x := by
  by_cases h : i + 1 < N
  · ext k
    by_cases hk1 : (k : ℕ) = i
    · obtain rfl : k = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext hk1
      rw [heckeSort_apply_fst h, heckeSort_apply_fst h, heckeSort_apply_snd h]
      exact min_eq_left (min_le_max (a := x ⟨i, Nat.lt_of_succ_lt h⟩) (b := x ⟨i + 1, h⟩))
    · by_cases hk2 : (k : ℕ) = i + 1
      · obtain rfl : k = ⟨i + 1, h⟩ := Fin.ext hk2
        rw [heckeSort_apply_snd h, heckeSort_apply_fst h, heckeSort_apply_snd h]
        exact max_eq_right (min_le_max (a := x ⟨i, Nat.lt_of_succ_lt h⟩) (b := x ⟨i + 1, h⟩))
      · simp [hk1, hk2]
  · rw [heckeSort_of_ge (Nat.le_of_not_lt h)]

/-- Sticky-braid ($0$-Hecke) far commutativity: non-adjacent sorting wires commute. -/
theorem heckeSort_comm_of_gt {α : Type*} [LinearOrder α] {N i j : ℕ} (hij : i + 1 < j)
    (x : Fin N → α) : heckeSort i (heckeSort j x) = heckeSort j (heckeSort i x) := by
  by_cases hj : j + 1 < N
  · have hi : i + 1 < N := by omega
    ext k
    by_cases hki : (k : ℕ) = i
    · obtain rfl : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hki
      rw [heckeSort_apply_fst hi, heckeSort_apply_mk _ (by omega) (by omega),
        heckeSort_apply_mk _ (by omega) (by omega), heckeSort_apply_mk _ (by omega) (by omega),
        heckeSort_apply_fst hi]
    · by_cases hki1 : (k : ℕ) = i + 1
      · obtain rfl : k = ⟨i + 1, hi⟩ := Fin.ext hki1
        rw [heckeSort_apply_snd hi, heckeSort_apply_mk _ (by omega) (by omega),
          heckeSort_apply_mk _ (by omega) (by omega), heckeSort_apply_mk _ (by omega) (by omega),
          heckeSort_apply_snd hi]
      · by_cases hkj : (k : ℕ) = j
        · obtain rfl : k = ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.ext hkj
          rw [heckeSort_apply_ne _ hki hki1, heckeSort_apply_fst hj, heckeSort_apply_fst hj,
            heckeSort_apply_mk _ (by omega) (by omega), heckeSort_apply_mk _ (by omega) (by omega)]
        · by_cases hkj1 : (k : ℕ) = j + 1
          · obtain rfl : k = ⟨j + 1, hj⟩ := Fin.ext hkj1
            rw [heckeSort_apply_ne _ hki hki1, heckeSort_apply_snd hj, heckeSort_apply_snd hj,
              heckeSort_apply_mk _ (by omega) (by omega),
              heckeSort_apply_mk _ (by omega) (by omega)]
          · simp [hki, hki1, hkj, hkj1]
  · rw [heckeSort_of_ge (Nat.le_of_not_lt hj), heckeSort_of_ge (Nat.le_of_not_lt hj)]

private lemma linearOrder_braid_eqs {α : Type*} [LinearOrder α] (a b c : α) :
    min (min a b) (min (max a b) c) = min a (min b c) ∧
      max (min a b) (min (max a b) c) = min (max a (min b c)) (max b c) ∧
      max (max a b) c = max (max a (min b c)) (max b c) := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · simp [hab, hbc]
  · obtain rfl : a = b := le_antisymm hab (hbc.trans hca)
    obtain rfl : a = c := le_antisymm (hab.trans hbc) hca; simp
  · simp [hab, hcb, hac]
  · simp [hab, hcb, hca]
  · simp [hba, hbc, hac]
  · simp [hba, hbc, hca]
  · obtain rfl : a = b := le_antisymm (hac.trans hcb) hba
    obtain rfl : a = c := le_antisymm hac (hcb.trans hba); simp
  · simp [hba, hcb, hca]

/-- Sticky-braid ($0$-Hecke) braid relation on three consecutive wires. -/
theorem heckeSort_braid {α : Type*} [LinearOrder α] {N i : ℕ} (hi : i + 2 < N)
    (x : Fin N → α) :
    heckeSort i (heckeSort (i + 1) (heckeSort i x)) =
      heckeSort (i + 1) (heckeSort i (heckeSort (i + 1) x)) := by
  have hi0 : i + 1 < N := by omega
  let p0 : Fin N := ⟨i, Nat.lt_of_succ_lt hi0⟩
  let p1 : Fin N := ⟨i + 1, hi0⟩
  let p2 : Fin N := ⟨i + 1 + 1, hi⟩
  have h0 (y : Fin N → α) : heckeSort i y p0 = min (y p0) (y p1) := heckeSort_apply_fst hi0 y
  have h1 (y : Fin N → α) : heckeSort i y p1 = max (y p0) (y p1) := heckeSort_apply_snd hi0 y
  have h2 (y : Fin N → α) : heckeSort i y p2 = y p2 :=
    heckeSort_apply_mk hi (by omega) (by omega) y
  have g0 (y : Fin N → α) : heckeSort (i + 1) y p0 = y p0 :=
    heckeSort_apply_mk (Nat.lt_of_succ_lt hi0) (by omega) (by omega) y
  have g1 (y : Fin N → α) : heckeSort (i + 1) y p1 = min (y p1) (y p2) := heckeSort_apply_fst hi y
  have g2 (y : Fin N → α) : heckeSort (i + 1) y p2 = max (y p1) (y p2) := heckeSort_apply_snd hi y
  obtain ⟨e1, e2, e3⟩ := linearOrder_braid_eqs (x p0) (x p1) (x p2)
  ext k
  by_cases hk0 : (k : ℕ) = i
  · obtain rfl : k = p0 := Fin.ext hk0; rw [h0, g0, g1, h0, h1, h2, g0, h0, g0, g1, e1]
  · by_cases hk1 : (k : ℕ) = i + 1
    · obtain rfl : k = p1 := Fin.ext hk1; rw [h1, g0, g1, h0, h1, h2, g1, h1, h2, g0, g1, g2, e2]
    · by_cases hk2 : (k : ℕ) = i + 2
      · obtain rfl : k = p2 := Fin.ext hk2; rw [h2, g2, h1, h2, g2, h1, h2, g0, g1, g2, e3]
      · simp [hk0, hk1, hk2]

/-! ### Section 3.2: Rectangular LCS transposition network equivalence -/

/-- Number of particles exiting the bottom boundary of an `i × j` transposition sub-network. -/
def rectBottomParticles (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, (rectSiteTop c l t i k).toNat

@[grind =] lemma rectBottomParticles_def (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (i j : ℕ) :
    rectBottomParticles c l t i j = ∑ k ∈ Finset.range j, (rectSiteTop c l t i k).toNat := by rfl

/-- Number of holes exiting the right boundary of an `i × j` transposition sub-network. -/
def rectRightHoles (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (i j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range i, (!(rectSiteLeft c l t r j)).toNat

@[grind =] lemma rectRightHoles_def (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (i j : ℕ) :
    rectRightHoles c l t i j = ∑ r ∈ Finset.range i, (!(rectSiteLeft c l t r j)).toNat := by rfl

private lemma bool_toNat_add_not (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl

private lemma row_conservation (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (r j : ℕ) :
    (∑ k ∈ Finset.range j, (rectSiteTop c l t (r + 1) k).toNat) + (rectSiteLeft c l t r j).toNat =
      (∑ k ∈ Finset.range j, (rectSiteTop c l t r k).toNat) + (l r).toNat := by
  induction j with
  | zero => simp [rectSiteLeft_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, rectSiteLeft_succ]
    have hcell := cellStep_toNat_add (c r j) (rectSiteLeft c l t r j) (rectSiteTop c l t r j)
    rw [rectSiteTop_succ]; omega

/-- Total particle conservation on any `i × j` rectangular transposition sub-network. -/
theorem rectSite_conservation (c : ℕ → ℕ → Bool) (l t : ℕ → Bool) (i j : ℕ) :
    rectBottomParticles c l t i j + ∑ r ∈ Finset.range i, (rectSiteLeft c l t r j).toNat =
      (∑ k ∈ Finset.range j, (t k).toNat) + ∑ r ∈ Finset.range i, (l r).toNat := by
  induction i with
  | zero => simp [rectBottomParticles_def, rectSiteTop_zero]
  | succ i ih =>
    simp only [rectBottomParticles_def] at ih ⊢
    rw [Finset.sum_range_succ (fun r ↦ (rectSiteLeft c l t r j).toNat),
      Finset.sum_range_succ (fun r ↦ (l r).toNat)]
    have hrow := row_conservation c l t i j; omega

/-- Under step initial condition (`l = true`, `t = false`), bottom-exiting particles equal
right-exiting holes. -/
theorem rectBottomParticles_stepInit_eq_rectRightHoles (c : ℕ → ℕ → Bool) (i j : ℕ) :
    rectBottomParticles c (fun _ ↦ true) (fun _ ↦ false) i j =
      rectRightHoles c (fun _ ↦ true) (fun _ ↦ false) i j := by
  have hcons := rectSite_conservation c (fun _ ↦ true) (fun _ ↦ false) i j
  have hnot :
      (∑ r ∈ Finset.range i, (rectSiteLeft c (fun _ ↦ true) (fun _ ↦ false) r j).toNat) +
        rectRightHoles c (fun _ ↦ true) (fun _ ↦ false) i j = i := by
    rw [rectRightHoles_def, ← Finset.sum_add_distrib]; simp [bool_toNat_add_not]
  simp only [Bool.toNat_false, Finset.sum_const_zero, zero_add, Bool.toNat_true, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one] at hcons
  omega

private lemma mismatch_bool_dp (L T : Bool) :
    (!L).toNat + (L && T).toNat = max (!L).toNat T.toNat := by cases L <;> cases T <;> rfl

/-- Exact prefix invariant of the finite LCS transposition network: for all `i ≤ |a|` and
`j ≤ |b|`, bottom-exiting particles of the `i × j` prefix equal `List.lcsLength (a.take i)
(b.take j)`. -/
theorem rectBottomParticles_lcsRect_eq_lcsLength {α : Type*} [DecidableEq α] (a b : List α)
    {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length) :
    ∑ k ∈ Finset.range j, (lcsRectTop a b i k).toNat =
      List.lcsLength (a.take i) (b.take j) := by
  induction i generalizing j with
  | zero => simp [lcsRectTop_zero]
  | succ i ih_i =>
    have hi_lt : i < a.length := hi
    induction j with
    | zero => simp
    | succ j ih_j =>
      have hj_lt : j < b.length := hj
      have h_ij := ih_i hi_lt.le hj_lt.le
      have h_i1j := ih_j hj_lt.le
      have h_ij1 := ih_i hi_lt.le hj
      have h_holes (m : ℕ) : ∑ r ∈ Finset.range m, (!(lcsRectLeft a b r j)).toNat =
          ∑ k ∈ Finset.range j, (lcsRectTop a b m k).toNat := by
        simpa [rectBottomParticles_def, rectRightHoles_def, lcsRectLeft_def, lcsRectTop_def] using
          (rectBottomParticles_stepInit_eq_rectRightHoles (lcsRectCellType a b) m j).symm
      have hL : (!(lcsRectLeft a b i j)).toNat + List.lcsLength (a.take i) (b.take j) =
          List.lcsLength (a.take (i + 1)) (b.take j) := by
        rw [← h_ij, ← h_i1j, ← h_holes i, ← h_holes (i + 1), Finset.sum_range_succ]; omega
      have hT : (lcsRectTop a b i j).toNat + List.lcsLength (a.take i) (b.take j) =
          List.lcsLength (a.take i) (b.take (j + 1)) := by
        rw [← h_ij, ← h_ij1, Finset.sum_range_succ]; omega
      rw [List.take_succ_eq_append_getElem hi_lt, List.take_succ_eq_append_getElem hj_lt,
        List.lcsLength_append_singleton, ← List.take_succ_eq_append_getElem hi_lt,
        ← List.take_succ_eq_append_getElem hj_lt, Finset.sum_range_succ, lcsRectTop_succ,
        lcsRectCellType_of_lt a b hi_lt hj_lt]
      by_cases hab : a[i] = b[j]
      · rw [matchCellType_eq_false_iff.mpr hab, cellStep_match]
        simp only [hab, ↓reduceIte]; have := bool_toNat_add_not (lcsRectLeft a b i j); omega
      · rw [matchCellType_eq_true_iff.mpr hab, cellStep_mismatch]
        simp only [hab, ↓reduceIte]
        have := mismatch_bool_dp (lcsRectLeft a b i j) (lcsRectTop a b i j); omega

/-- Exact prefix invariant for right-exiting holes in the finite LCS transposition network. -/
theorem rectRightHoles_lcsRect_eq_lcsLength {α : Type*} [DecidableEq α] (a b : List α)
    {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length) :
    ∑ r ∈ Finset.range i, (!(lcsRectLeft a b r j)).toNat =
      List.lcsLength (a.take i) (b.take j) := by
  have h := rectBottomParticles_stepInit_eq_rectRightHoles (lcsRectCellType a b) i j
  rw [rectBottomParticles_def, rectRightHoles_def] at h
  simp only [← lcsRectLeft_def, ← lcsRectTop_def] at h
  rw [← h]; exact rectBottomParticles_lcsRect_eq_lcsLength a b hi hj

/-- The LCS length of `a` and `b` equals the number of bottom-exiting particles. -/
theorem lcsLength_eq_bottomParticles {α : Type*} [DecidableEq α] (a b : List α) :
    List.lcsLength a b = ∑ k ∈ Finset.range b.length, (lcsRectTop a b a.length k).toNat := by
  simpa using (rectBottomParticles_lcsRect_eq_lcsLength a b le_rfl le_rfl).symm

/-- The LCS length of `a` and `b` equals the number of right-exiting holes. -/
theorem lcsLength_eq_rightHoles {α : Type*} [DecidableEq α] (a b : List α) :
    List.lcsLength a b = ∑ r ∈ Finset.range a.length, (!(lcsRectLeft a b r b.length)).toNat := by
  simpa using (rectRightHoles_lcsRect_eq_lcsLength a b le_rfl le_rfl).symm

/-- On an `n × n` square LCS grid, right-exiting particles plus `List.lcsLength a b` equals `n`.
-/
theorem rightParticles_add_lcsLength_of_length_eq {α : Type*} [DecidableEq α] {a b : List α}
    {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    (∑ r ∈ Finset.range n, (lcsRectLeft a b r n).toNat) + List.lcsLength a b = n := by
  have h := lcsLength_eq_rightHoles a b
  rw [ha, hb] at h; rw [h, ← Finset.sum_add_distrib]; simp [bool_toNat_add_not]

/-- On an `n × n` square LCS grid, `List.lcsLength a b` equals `n` minus right-exiting particles.
-/
theorem lcsLength_eq_sub_rightParticles_of_length_eq {α : Type*} [DecidableEq α] {a b : List α}
    {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    List.lcsLength a b = n - ∑ r ∈ Finset.range n, (lcsRectLeft a b r n).toNat := by
  have h := rightParticles_add_lcsLength_of_length_eq ha hb; omega

/-- On an `n × n` square LCS grid, bottom-exiting holes plus `List.lcsLength a b` equals `n`. -/
theorem bottomHoles_add_lcsLength_of_length_eq {α : Type*} [DecidableEq α] {a b : List α}
    {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    (∑ k ∈ Finset.range n, (!(lcsRectTop a b n k)).toNat) + List.lcsLength a b = n := by
  have h := lcsLength_eq_bottomParticles a b
  rw [ha, hb] at h; rw [h, add_comm, ← Finset.sum_add_distrib]; simp [bool_toNat_add_not]

/-- On an `n × n` square LCS grid, `List.lcsLength a b` equals right-exiting holes. -/
theorem lcsLength_eq_rightHoles_of_length_eq {α : Type*} [DecidableEq α] {a b : List α}
    {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    List.lcsLength a b = ∑ r ∈ Finset.range n, (!(lcsRectLeft a b r n)).toNat := by
  simpa [ha, hb] using lcsLength_eq_rightHoles a b

/-! ### Section 4.1: Proposition 2 (`p-cs-shape`) and Worked Examples 1–6 -/

private lemma trapezoid_conservation (c₀ : ℕ → ℕ → Bool) (l t : ℕ → Bool) {k m : ℕ}
    (hkm : k ≤ m) :
    (∑ c ∈ Finset.range (m - k), (rectSiteTop c₀ l t k c).toNat) +
      ∑ r ∈ Finset.range k,
        ((rectSiteTop c₀ l t (r + 1) (m - 1 - r)).toNat + (rectSiteLeft c₀ l t r (m - r)).toNat) =
    (∑ c ∈ Finset.range m, (t c).toNat) + ∑ r ∈ Finset.range k, (l r).toNat := by
  induction k with
  | zero => simp [rectSiteTop_zero]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hkm)
    have hsplit : m - k = (m - (k + 1)) + 1 := by omega
    have hidx : m - 1 - k = m - (k + 1) := by omega
    have hrow := row_conservation c₀ l t k (m - k)
    rw [Finset.sum_range_succ (fun r ↦ (rectSiteTop c₀ l t (r + 1) (m - 1 - r)).toNat +
        (rectSiteLeft c₀ l t r (m - r)).toNat), Finset.sum_range_succ (fun r ↦ (l r).toNat)]
    have h1 : (∑ c ∈ Finset.range (m - (k + 1)), (rectSiteTop c₀ l t (k + 1) c).toNat) +
        (rectSiteTop c₀ l t (k + 1) (m - 1 - k)).toNat =
        ∑ c ∈ Finset.range (m - k), (rectSiteTop c₀ l t (k + 1) c).toNat := by
      rw [hsplit, Finset.sum_range_succ, hidx]
    have h2 : ∑ c ∈ Finset.range (m - k), (rectSiteTop c₀ l t k c).toNat =
        (∑ c ∈ Finset.range (m - (k + 1)), (rectSiteTop c₀ l t k c).toNat) +
          (rectSiteTop c₀ l t k (m - (k + 1))).toNat := by rw [hsplit, Finset.sum_range_succ]
    omega

private lemma sum_Ico_csDiagState_eq_range (a b : ℕ → Bool) {n k : ℕ} (hkn : k ≤ 2 * n) :
    ∑ s ∈ Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ)), (csDiagState a b n s).toNat =
      ∑ r ∈ Finset.range k,
        ((rectSiteTop (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) (r + 1)
            (2 * n - 1 - r)).toNat +
          (rectSiteLeft (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) r (2 * n - r)).toNat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let base : ℤ := 2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)
    have hico : Finset.Ico base (2 * (n : ℤ)) =
        insert base (insert (base + 1) (Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ)))) := by
      ext z; simp only [base, Finset.mem_Ico, Finset.mem_insert]; omega
    have hm1 : base ∉ insert (base + 1)
        (Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ))) := by
      simp only [base, Finset.mem_insert, Finset.mem_Ico]; omega
    have hm2 : base + 1 ∉ Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ)) := by
      simp only [base, Finset.mem_Ico]; omega
    rw [hico, Finset.sum_insert hm1, Finset.sum_insert hm2, ih (Nat.le_of_succ_le hkn),
      Finset.sum_range_succ]
    have htop := csDiagHalfState_sub_eq_rectSiteTop a b (i := k + 1) (j := 2 * n - 1 - k)
      (h := 2 * n) (by omega)
    have hleft := csDiagHalfState_sub_one_eq_rectSiteLeft a b (i := k) (j := 2 * n - k)
      (h := 2 * n) (by omega)
    rw [show ((2 * n - 1 - k : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = base by
        simp only [base]; omega] at htop
    rw [show ((2 * n - k : ℕ) : ℤ) - (k : ℤ) - 1 = base + 1 by simp only [base]; omega] at hleft
    rw [csDiagState_def, ← htop, ← hleft]; omega

/-- **Proposition 2 (`p-cs-shape`)**: for `0 ≤ k ≤ 2 * n`, the number of particles at sites
`2 * n - 2 * k ≤ s < 2 * n` after `n` diagonal steps of Model `CS` equals
`k - List.lcsLength (a_{<k}) (b_{<2n-k})`. -/
theorem csDiagState_particle_count_Ico (a b : ℕ → Bool) {n k : ℕ} (hkn : k ≤ 2 * n) :
    ∑ s ∈ Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ)), (csDiagState a b n s).toNat =
      k - List.lcsLength (List.ofFn (fun i : Fin k ↦ a i))
        (List.ofFn (fun j : Fin (2 * n - k) ↦ b j)) := by
  let u : List Bool := List.ofFn (fun i : Fin k ↦ a i)
  let v : List Bool := List.ofFn (fun j : Fin (2 * n - k) ↦ b j)
  have hu : u.length = k := List.length_ofFn
  have hv : v.length = 2 * n - k := List.length_ofFn
  have hcons := trapezoid_conservation (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) hkn
  simp only [Bool.toNat_false, Finset.sum_const_zero, zero_add, Bool.toNat_true, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one] at hcons
  have hbridge : ∑ c ∈ Finset.range (2 * n - k),
      (rectSiteTop (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) k c).toNat =
      List.lcsLength u v := by
    have hcongr : ∀ c ∈ Finset.range (2 * n - k),
        rectSiteTop (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) k c = lcsRectTop u v k c := by
      intro c hc; rw [Finset.mem_range] at hc; rw [lcsRectTop_def]
      refine rectSiteTop_congr (fun i' hi' j' hj' ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [lcsRectCellType_of_lt u v (hu ▸ hi') (hv ▸ Nat.lt_of_le_of_lt hj' hc), csCellType_def]
      simp [u, v]
    rw [Finset.sum_congr rfl fun c hc ↦ congrArg Bool.toNat (hcongr c hc), ← hv, ← hu,
      ← lcsLength_eq_bottomParticles u v]
  dsimp only [u, v] at hbridge; rw [sum_Ico_csDiagState_eq_range a b hkn]; omega

/-- Equivalent `tsum` form of Proposition 2 (`p-cs-shape`). -/
theorem csDiagState_particle_count_tsum (a b : ℕ → Bool) {n k : ℕ} (hkn : k ≤ 2 * n) :
    (∑' s : ℤ, if 2 * (n : ℤ) - 2 * (k : ℤ) ≤ s then (csDiagState a b n s).toNat else 0) =
      k - List.lcsLength (List.ofFn (fun i : Fin k ↦ a i))
        (List.ofFn (fun j : Fin (2 * n - k) ↦ b j)) := by
  rw [tsum_eq_sum (s := Finset.Ico (2 * (n : ℤ) - 2 * (k : ℤ)) (2 * (n : ℤ)))]
  · rw [Finset.sum_congr rfl fun s hs ↦ ?_, csDiagState_particle_count_Ico a b hkn]
    rw [Finset.mem_Ico] at hs; simp [hs.1]
  · intro s hs; simp only [Finset.mem_Ico, not_and, not_lt] at hs
    split_ifs with hle
    · rw [csDiagState_def, csDiagHalfState_of_le a b (2 * n) (by exact_mod_cast hs hle),
        Bool.toNat_false]
    · rfl

/-- Specialization of Proposition 2 to the main diagonal (`k = n`). -/
theorem csDiagState_nonneg_particle_count (a b : ℕ → Bool) (n : ℕ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) (2 * (n : ℤ)), (csDiagState a b n s).toNat =
      n - List.lcsLength (List.ofFn (fun i : Fin n ↦ a i))
        (List.ofFn (fun j : Fin n ↦ b j)) := by
  simpa [show 2 * n - n = n by omega, show 2 * (n : ℤ) - 2 * (n : ℤ) = 0 by ring] using
    csDiagState_particle_count_Ico a b (n := n) (k := n) (by omega)

/-- Binary string $a = \textsf{``IOOO''}$ from Figure `f-example` (`I` as `true`, `O` as `false`).
-/
def exampleWordA : List Bool := [true, false, false, false]

/-- Binary string $b = \textsf{``OIOO''}$ from Figure `f-example` (`I` as `true`, `O` as `false`).
-/
def exampleWordB : List Bool := [false, true, false, false]

@[grind =] lemma exampleWordA_def : exampleWordA = [true, false, false, false] := by rfl
@[grind =] lemma exampleWordB_def : exampleWordB = [false, true, false, false] := by rfl
private lemma exampleWordA_length : exampleWordA.length = 4 := by rw [exampleWordA_def]; rfl
private lemma exampleWordB_length : exampleWordB.length = 4 := by rw [exampleWordB_def]; rfl

/-- Example 1: `List.lcsLength exampleWordA exampleWordB = 3`. -/
theorem lcsLength_exampleWords : List.lcsLength exampleWordA exampleWordB = 3 := by
  simp only [exampleWordA_def, exampleWordB_def, List.lcsLength_cons_cons,
    List.lcsLength_nil_left, List.lcsLength_nil_right]
  decide

/-- Example 2: existence of a $3$-diagonal walk for `exampleWordA` and `exampleWordB`. -/
theorem lcsGridWalk_exampleWords : LCSGridWalk exampleWordA exampleWordB (0, 0) (4, 4) 3 := by
  have h := exists_lcsGridWalk_lcsLength exampleWordA exampleWordB
  rwa [lcsLength_exampleWords, exampleWordA_length, exampleWordB_length] at h

/-- Example 3–5: three particles exit at the bottom boundary for `exampleWordA`, `exampleWordB`.
-/
theorem exampleWords_bottomParticles :
    ∑ k ∈ Finset.range 4, (lcsRectTop exampleWordA exampleWordB 4 k).toNat = 3 := by
  have h := (lcsLength_eq_bottomParticles exampleWordA exampleWordB).symm
  rwa [lcsLength_exampleWords, exampleWordA_length, exampleWordB_length] at h

/-- Example 3–5: three holes exit at the right boundary for `exampleWordA`, `exampleWordB`. -/
theorem exampleWords_rightHoles :
    ∑ r ∈ Finset.range 4, (!(lcsRectLeft exampleWordA exampleWordB r 4)).toNat = 3 := by
  have h := (lcsLength_eq_rightHoles exampleWordA exampleWordB).symm
  rwa [lcsLength_exampleWords, exampleWordA_length, exampleWordB_length] at h

/-- Example 5: exactly $4 - 3 = 1$ particle crosses the main diagonal. -/
theorem exampleWords_rightParticles :
    ∑ r ∈ Finset.range 4, (lcsRectLeft exampleWordA exampleWordB r 4).toNat = 1 := by
  have h := rightParticles_add_lcsLength_of_length_eq exampleWordA_length exampleWordB_length
  rw [lcsLength_exampleWords] at h; omega

/-- Example 6: for infinite extensions of `exampleWordA`, `exampleWordB`, `1` particle sits at
sites `s ≥ 0` after `n = 4` steps. -/
theorem exampleWords_csDiagState_nonneg {a b : ℕ → Bool}
    (ha : List.ofFn (fun i : Fin 4 ↦ a i) = exampleWordA)
    (hb : List.ofFn (fun j : Fin 4 ↦ b j) = exampleWordB) :
    ∑ s ∈ Finset.Ico (0 : ℤ) 8, (csDiagState a b 4 s).toNat = 1 := by
  have h := csDiagState_nonneg_particle_count a b 4
  rw [ha, hb, lcsLength_exampleWords] at h; simpa using h

/-- Equivalent `tsum` form of Example 6. -/
theorem exampleWords_csDiagState_nonneg_tsum {a b : ℕ → Bool}
    (ha : List.ofFn (fun i : Fin 4 ↦ a i) = exampleWordA)
    (hb : List.ofFn (fun j : Fin 4 ↦ b j) = exampleWordB) :
    (∑' s : ℤ, if 0 ≤ s then (csDiagState a b 4 s).toNat else 0) = 1 := by
  have h := csDiagState_particle_count_tsum a b (n := 4) (k := 4) (by omega)
  rw [show (2 * ((4 : ℕ) : ℤ) - 2 * ((4 : ℕ) : ℤ)) = 0 by norm_num,
    show 2 * 4 - 4 = 4 by norm_num, ha, hb, lcsLength_exampleWords] at h; exact h

/-! ### Section 4.2: Model `CS` measure, Proposition 1 (`p-three-ind`), and duality invariance -/

/-- Bernoulli distribution on `Bool` assigning probability `p` to `true` and `1 - p` to `false`.
-/
noncomputable def bernoulliBoolMeasure (p : NNReal) (hp : p ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, hp⟩

@[grind =] lemma bernoulliBoolMeasure_def (p : NNReal) (hp : p ≤ 1) :
    bernoulliBoolMeasure p hp = bernoulliMeasure true false ⟨(p : ℝ), p.coe_nonneg, hp⟩ := by rfl

instance instIsProbabilityMeasure_bernoulliBoolMeasure (p : NNReal) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p hp) := by
  rw [bernoulliBoolMeasure_def]; infer_instance

/-- Uniform probability measure on `Bool` (`1 / 2` on each of `true` and `false`). -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  bernoulliBoolMeasure (1 / 2) (by norm_num)

@[grind =] lemma uniformBoolMeasure_def :
    uniformBoolMeasure = bernoulliBoolMeasure (1 / 2) (by norm_num) := by rfl

instance instIsProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by rw [uniformBoolMeasure_def]; infer_instance

/-- Infinite product measure of i.i.d. `Bernoulli(p)` characters on `ℕ → Bool`. -/
noncomputable def bernoulliStringMeasure (p : NNReal) (hp : p ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ ↦ bernoulliBoolMeasure p hp)

@[grind =] lemma bernoulliStringMeasure_def (p : NNReal) (hp : p ≤ 1) :
    bernoulliStringMeasure p hp = Measure.infinitePi (fun _ ↦ bernoulliBoolMeasure p hp) := by rfl

instance instIsProbabilityMeasure_bernoulliStringMeasure (p : NNReal) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliStringMeasure p hp) := by
  rw [bernoulliStringMeasure_def]; infer_instance

/-- Infinite product measure of i.i.d. uniform binary characters on `ℕ → Bool`. -/
noncomputable def uniformStringMeasure : Measure (ℕ → Bool) :=
  bernoulliStringMeasure (1 / 2) (by norm_num)

@[grind =] lemma uniformStringMeasure_def :
    uniformStringMeasure = bernoulliStringMeasure (1 / 2) (by norm_num) := by rfl

instance instIsProbabilityMeasure_uniformStringMeasure :
    IsProbabilityMeasure uniformStringMeasure := by rw [uniformStringMeasure_def]; infer_instance

/-- Product measure on pairs of independent i.i.d. `Bernoulli(p)` infinite binary strings. -/
noncomputable def bernoulliProdMeasure (p : NNReal) (hp : p ≤ 1) :
    Measure ((ℕ → Bool) × (ℕ → Bool)) :=
  (bernoulliStringMeasure p hp).prod (bernoulliStringMeasure p hp)

@[grind =] lemma bernoulliProdMeasure_def (p : NNReal) (hp : p ≤ 1) :
    bernoulliProdMeasure p hp =
      (bernoulliStringMeasure p hp).prod (bernoulliStringMeasure p hp) := by rfl

instance instIsProbabilityMeasure_bernoulliProdMeasure (p : NNReal) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliProdMeasure p hp) := by
  rw [bernoulliProdMeasure_def]; infer_instance

/-- Canonical probability space for Model `CS`: two independent infinite uniform binary strings. -/
noncomputable def csMeasure : Measure ((ℕ → Bool) × (ℕ → Bool)) :=
  uniformStringMeasure.prod uniformStringMeasure

@[grind =] lemma csMeasure_def :
    csMeasure = uniformStringMeasure.prod uniformStringMeasure := by rfl

instance instIsProbabilityMeasure_csMeasure : IsProbabilityMeasure csMeasure := by
  rw [csMeasure_def]; infer_instance

@[simp, grind =] lemma bernoulliBoolMeasure_singleton_true (p : NNReal) (hp : p ≤ 1) :
    bernoulliBoolMeasure p hp {true} = (p : ENNReal) := by
  rw [bernoulliBoolMeasure_def, bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) rfl (by simp)]
  rfl

@[simp, grind =] lemma bernoulliBoolMeasure_singleton_false (p : NNReal) (hp : p ≤ 1) :
    bernoulliBoolMeasure p hp {false} = ((1 - p : NNReal) : ENNReal) := by
  rw [bernoulliBoolMeasure_def, bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by simp) rfl]
  have h : unitInterval.toNNReal (unitInterval.symm ⟨(p : ℝ), p.coe_nonneg, hp⟩) = 1 - p := by
    ext; simp [NNReal.coe_sub hp]
  rw [h]

@[simp, grind =] lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (1 / 2 : ENNReal) := by
  rw [uniformBoolMeasure_def]
  have h : (1 - (1 / 2 : NNReal) : NNReal) = (1 / 2 : NNReal) := by ext; norm_num
  cases b
  · rw [bernoulliBoolMeasure_singleton_false, h]; norm_num
  · rw [bernoulliBoolMeasure_singleton_true]; norm_num

private lemma exists_leaf_of_le_three {n : ℕ} (hn : n ≤ 3) (hnpos : 0 < n)
    {c : Fin n → ℕ × ℕ} (hc : Function.Injective c) :
    ∃ r : Fin n, (∀ q : Fin n, q ≠ r → (c q).1 ≠ (c r).1) ∨
      (∀ q : Fin n, q ≠ r → (c q).2 ≠ (c r).2) := by
  by_cases h01 : ∀ q : Fin n, q ≠ ⟨0, hnpos⟩ → (c q).1 ≠ (c ⟨0, hnpos⟩).1
  · exact ⟨⟨0, hnpos⟩, Or.inl h01⟩
  · by_cases h02 : ∀ q : Fin n, q ≠ ⟨0, hnpos⟩ → (c q).2 ≠ (c ⟨0, hnpos⟩).2
    · exact ⟨⟨0, hnpos⟩, Or.inr h02⟩
    · push Not at h01 h02
      obtain ⟨q₁, hq1, hq1eq⟩ := h01; obtain ⟨q₂, hq2, hq2eq⟩ := h02
      have hq12 : q₁ ≠ q₂ := fun h ↦ hq1 (hc (Prod.ext hq1eq (h ▸ hq2eq)))
      refine ⟨q₁, Or.inr fun q hq hcol ↦ ?_⟩
      have := q.isLt; have := q₁.isLt; have := q₂.isLt
      have hq' := Fin.val_ne_of_ne hq
      have hq1' : q₁.1 ≠ 0 := Fin.val_ne_of_ne hq1
      have hq2' : q₂.1 ≠ 0 := Fin.val_ne_of_ne hq2
      have hq12' := Fin.val_ne_of_ne hq12
      rcases (by omega : q.1 = 0 ∨ q.1 = q₂.1) with h0 | h2
      · obtain rfl : q = ⟨0, hnpos⟩ := Fin.ext h0
        exact hq1 (hc (Prod.ext hq1eq hcol.symm))
      · obtain rfl : q = q₂ := Fin.ext h2
        exact hq1 (hc (Prod.ext hq1eq (hq2eq.symm.trans hcol).symm))

private abbrev CellSol (I J : Finset ℕ) {n : ℕ} (c : Fin n → ℕ × ℕ) (hcI : ∀ q, (c q).1 ∈ I)
    (hcJ : ∀ q, (c q).2 ∈ J) (t : Fin n → Bool) :=
  {x : (I → Bool) × (J → Bool) // ∀ q, bne (x.1 ⟨(c q).1, hcI q⟩) (x.2 ⟨(c q).2, hcJ q⟩) = t q}

private lemma card_cells_sol_swap {n : ℕ} {I J : Finset ℕ} {c : Fin n → ℕ × ℕ}
    {hcI : ∀ q, (c q).1 ∈ I} {hcJ : ∀ q, (c q).2 ∈ J} {t : Fin n → Bool} :
    Fintype.card (CellSol I J c hcI hcJ t) =
      Fintype.card (CellSol J I (fun q ↦ ((c q).2, (c q).1)) hcJ hcI t) := by
  have hbne : ∀ a b : Bool, bne a b = bne b a := fun a b ↦ by cases a <;> cases b <;> rfl
  refine Fintype.card_congr <| Equiv.subtypeEquiv (Equiv.prodComm (I → Bool) (J → Bool)) ?_
  intro x; constructor <;> intro h q <;> [rw [hbne]; rw [← hbne]] <;> exact h q

private lemma card_cells_sol_left_elim {n : ℕ} {I J : Finset ℕ} {c : Fin (n + 1) → ℕ × ℕ}
    {t : Fin (n + 1) → Bool} (r : Fin (n + 1)) (hr : ∀ q, q ≠ r → (c q).1 ≠ (c r).1)
    (hcI : ∀ q, (c q).1 ∈ I) (hcJ : ∀ q, (c q).2 ∈ J) :
    Fintype.card (CellSol I J c hcI hcJ t) =
      Fintype.card (CellSol (I.erase (c r).1) J (fun p ↦ c (r.succAbove p))
        (fun p ↦ Finset.mem_erase.mpr ⟨hr _ (r.succAbove_ne p), hcI _⟩) (fun _ ↦ hcJ _)
        (fun p ↦ t (r.succAbove p))) := by
  let i0 : ℕ := (c r).1; let j0 : J := ⟨(c r).2, hcJ r⟩
  refine Fintype.card_congr
    { toFun := fun x ↦
        ⟨(fun u ↦ x.1.1 ⟨u.1, Finset.mem_of_mem_erase u.2⟩, x.1.2), fun p ↦ x.2 (r.succAbove p)⟩
      invFun := fun y ↦
        ⟨(fun u ↦ if hu : u.1 = i0 then bne (t r) (y.1.2 j0)
            else y.1.1 ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, y.1.2), fun q ↦ by
          rcases eq_or_ne q r with rfl | hq
          · simp only [i0, j0, ↓reduceDIte]; cases t q <;> cases y.1.2 ⟨(c q).2, hcJ q⟩ <;> rfl
          · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
            have hne : (c (r.succAbove p)).1 ≠ i0 := hr _ hq
            simpa [hne] using y.2 p⟩
      left_inv := fun x ↦ by
        ext1; ext1
        · ext u; by_cases hu : u.1 = i0
          · obtain rfl : u = ⟨i0, hcI r⟩ := Subtype.ext hu
            have hval : bne (t r) (x.1.2 j0) = x.1.1 ⟨i0, hcI r⟩ := by
              rw [← x.2 r]; cases x.1.1 ⟨i0, hcI r⟩ <;> cases x.1.2 j0 <;> rfl
            simp only [↓reduceDIte, hval]
          · simp [hu]
        · rfl
      right_inv := fun y ↦ by
        ext1; ext1
        · ext u; have hu : u.1 ≠ i0 := (Finset.mem_erase.mp u.2).1; simp [hu]
        · rfl }

private lemma pow_mul_card_cells_sol {n : ℕ} (hn : n ≤ 3) :
    ∀ (I J : Finset ℕ) (c : Fin n → ℕ × ℕ), Function.Injective c →
      ∀ (hcI : ∀ q, (c q).1 ∈ I) (hcJ : ∀ q, (c q).2 ∈ J) (t : Fin n → Bool),
      2 ^ n * Fintype.card (CellSol I J c hcI hcJ t) = 2 ^ (I.card + J.card) := by
  induction n with
  | zero =>
    intro I J c _ hcI hcJ t
    have e : CellSol I J c hcI hcJ t ≃ (I → Bool) × (J → Bool) :=
      Equiv.subtypeUnivEquiv (fun _ q ↦ Fin.elim0 q)
    rw [pow_zero, one_mul, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe, pow_add]
  | succ n ih =>
    intro I J c hc hcI hcJ t
    obtain ⟨r, hr | hr⟩ := exists_leaf_of_le_three hn (Nat.succ_pos n) hc
    · have ih' := ih (Nat.le_of_succ_le hn) (I.erase (c r).1) J (fun p ↦ c (r.succAbove p))
        (hc.comp Fin.succAbove_right_injective)
        (fun p ↦ Finset.mem_erase.mpr ⟨hr _ (r.succAbove_ne p), hcI _⟩) (fun p ↦ hcJ _)
        (fun p ↦ t (r.succAbove p))
      have hI : (I.erase (c r).1).card + 1 = I.card := Finset.card_erase_add_one (hcI r)
      rw [card_cells_sol_left_elim r hr hcI hcJ, pow_succ', mul_assoc]
      change 2 * (2 ^ n * _) = _
      rw [ih', ← pow_succ', show (I.erase (c r).1).card + J.card + 1 = I.card + J.card by omega]
    · have hc' : Function.Injective (fun q ↦ ((c q).2, (c q).1)) := fun a b h ↦ by
        exact hc (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      have ih' := ih (Nat.le_of_succ_le hn) (J.erase (c r).2) I
        (fun p ↦ ((c (r.succAbove p)).2, (c (r.succAbove p)).1))
        (hc'.comp Fin.succAbove_right_injective)
        (fun p ↦ Finset.mem_erase.mpr ⟨hr _ (r.succAbove_ne p), hcJ _⟩) (fun p ↦ hcI _)
        (fun p ↦ t (r.succAbove p))
      have hJ : (J.erase (c r).2).card + 1 = J.card := Finset.card_erase_add_one (hcJ r)
      rw [card_cells_sol_swap, card_cells_sol_left_elim r hr hcJ hcI, pow_succ', mul_assoc]
      change 2 * (2 ^ n * _) = _
      rw [ih', ← pow_succ', show (J.erase (c r).2).card + I.card + 1 = I.card + J.card by omega]

private lemma measurable_csCellType (i j : ℕ) :
    Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csCellType ω.1 ω.2 i j) := by
  have hpair : Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ (ω.1 i, ω.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  simp_rw [csCellType_def]
  exact (measurable_of_finite fun ab : Bool × Bool ↦ matchCellType ab.1 ab.2).comp hpair

/-- Joint probability of any `n ≤ 3` pairwise distinct grid cells under `csMeasure` equals
`(1 / 2) ^ n`. -/
theorem csMeasure_cells_eq_pow {n : ℕ} (hn : n ≤ 3) (c : Fin n → ℕ × ℕ)
    (hc : Function.Injective c) (t : Fin n → Bool) :
    csMeasure {ω | ∀ r : Fin n, csCellType ω.1 ω.2 (c r).1 (c r).2 = t r} =
      (1 / 2 : ENNReal) ^ n := by
  let I : Finset ℕ := Finset.univ.image fun r ↦ (c r).1
  let J : Finset ℕ := Finset.univ.image fun r ↦ (c r).2
  have hcI : ∀ r, (c r).1 ∈ I := fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have hcJ : ∀ r, (c r).2 ∈ J := fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  let S : Set ((I → Bool) × (J → Bool)) :=
    {x | ∀ r : Fin n, bne (x.1 ⟨(c r).1, hcI r⟩) (x.2 ⟨(c r).2, hcJ r⟩) = t r}
  have hpre : {ω : (ℕ → Bool) × (ℕ → Bool) |
      ∀ r : Fin n, csCellType ω.1 ω.2 (c r).1 (c r).2 = t r} =
      (Prod.map I.restrict J.restrict) ⁻¹' S := by
    ext ω; simp [S, csCellType_def, matchCellType_bool, Finset.restrict]
  let μfin : Measure ((I → Bool) × (J → Bool)) :=
    (Measure.pi fun _ : I ↦ uniformBoolMeasure).prod (Measure.pi fun _ : J ↦ uniformBoolMeasure)
  have hmap : csMeasure ((Prod.map I.restrict J.restrict) ⁻¹' S) = μfin S := by
    have hmI : Measurable (I.restrict : (ℕ → Bool) → I → Bool) := Finset.measurable_restrict I
    have hmJ : Measurable (J.restrict : (ℕ → Bool) → J → Bool) := Finset.measurable_restrict J
    rw [← Measure.map_apply (hmI.prodMap hmJ) MeasurableSet.of_discrete, csMeasure_def,
      ← Measure.map_prod_map uniformStringMeasure uniformStringMeasure hmI hmJ,
      uniformStringMeasure_def, bernoulliStringMeasure_def,
      Measure.infinitePi_map_restrict
        (μ := fun _ : ℕ ↦ bernoulliBoolMeasure (1 / 2) (by norm_num)) (I := I),
      Measure.infinitePi_map_restrict
        (μ := fun _ : ℕ ↦ bernoulliBoolMeasure (1 / 2) (by norm_num)) (I := J)]
    rfl
  have hsingle : ∀ x : (I → Bool) × (J → Bool),
      μfin {x} = (1 / 2 : ENNReal) ^ (I.card + J.card) := by
    rintro ⟨a, b⟩
    have hprod : ({(a, b)} : Set ((I → Bool) × (J → Bool))) = {a} ×ˢ {b} := by
      ext y; simp [Prod.ext_iff]
    rw [show μfin {(a, b)} = μfin ({a} ×ˢ {b}) by rw [hprod], Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton]
    simp [uniformBoolMeasure_singleton, pow_add]
  have hS_eq : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set ((I → Bool) × (J → Bool))) := by
    ext x; simp
  have hμS : μfin S = (Fintype.card (CellSol I J c hcI hcJ t) : ENNReal) *
      (1 / 2 : ENNReal) ^ (I.card + J.card) := by
    rw [hS_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]; rfl
  have hmul : (2 : ENNReal) ^ n * μfin S = 1 := by
    have hpow : (2 : ENNReal) ^ n * (Fintype.card (CellSol I J c hcI hcJ t) : ENNReal) =
        (2 : ENNReal) ^ (I.card + J.card) := by
      exact_mod_cast pow_mul_card_cells_sol hn I J c hc hcI hcJ t
    rw [hμS, ← mul_assoc, hpow, ← mul_pow, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc csMeasure {ω | ∀ r : Fin n, csCellType ω.1 ω.2 (c r).1 (c r).2 = t r}
      = μfin S := by rw [hpre, hmap]
    _ = (1 / 2 : ENNReal) ^ n * ((2 : ENNReal) ^ n * μfin S) := by
        rw [← mul_assoc, ← mul_pow, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_pow, one_mul]
    _ = (1 / 2 : ENNReal) ^ n := by rw [hmul, mul_one]

/-- Marginal probability of any single cell in Model `CS` equals `1 / 2`. -/
@[simp] theorem csMeasure_cell_eq (i j : ℕ) (t : Bool) :
    csMeasure {ω | csCellType ω.1 ω.2 i j = t} = (1 / 2 : ENNReal) := by
  simpa using csMeasure_cells_eq_pow (n := 1) (by decide) (fun _ ↦ (i, j))
    (Function.injective_of_subsingleton _) (fun _ ↦ t)

/-- **Proposition 1 (`p-three-ind`, Part 1)**: in Model `CS`, any three pairwise distinct grid
cells are mutually independent. -/
theorem csCellType_iIndepFun_three (c : Fin 3 → ℕ × ℕ) (hc : Function.Injective c) :
    iIndepFun (fun (r : Fin 3) (ω : (ℕ → Bool) × (ℕ → Bool)) ↦
      csCellType ω.1 ω.2 (c r).1 (c r).2) csMeasure := by
  let X : Fin 3 → (ℕ → Bool) × (ℕ → Bool) → Bool :=
    fun r ω ↦ csCellType ω.1 ω.2 (c r).1 (c r).2
  have mX : ∀ r, AEMeasurable (X r) csMeasure :=
    fun r ↦ (measurable_csCellType (c r).1 (c r).2).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map mX]
  refine Measure.ext_of_singleton fun t ↦ ?_
  have hm : Measurable (fun ω (r : Fin 3) ↦ X r ω) :=
    Measurable.of_eval fun r ↦ measurable_csCellType (c r).1 (c r).2
  have hpre : (fun ω (r : Fin 3) ↦ X r ω) ⁻¹' {t} =
      {ω | ∀ r : Fin 3, csCellType ω.1 ω.2 (c r).1 (c r).2 = t r} := by
    ext ω; simp [X, funext_iff]
  have hmarg : ∀ r : Fin 3, (csMeasure.map (X r)) {t r} = (1 / 2 : ENNReal) := fun r ↦ by
    rw [Measure.map_apply (measurable_csCellType (c r).1 (c r).2) (measurableSet_singleton (t r))]
    exact csMeasure_cell_eq (c r).1 (c r).2 (t r)
  rw [Measure.map_apply hm (measurableSet_singleton t), Measure.pi_singleton, hpre,
    csMeasure_cells_eq_pow (n := 3) le_rfl c hc t]
  simp_rw [hmarg, Finset.prod_const, Finset.card_fin]

/-- Three-cell L-shape (`⧄`) indexing `((i, j), (i + 1, j), (i, j + 1))`. -/
def LShapeCells (i j : ℕ) : Fin 3 → ℕ × ℕ
  | 0 => (i, j)
  | 1 => (i + 1, j)
  | 2 => (i, j + 1)

@[simp, grind =] lemma LShapeCells_zero (i j : ℕ) : LShapeCells i j 0 = (i, j) := by rfl
@[simp, grind =] lemma LShapeCells_one (i j : ℕ) : LShapeCells i j 1 = (i + 1, j) := by rfl
@[simp, grind =] lemma LShapeCells_two (i j : ℕ) : LShapeCells i j 2 = (i, j + 1) := by rfl
lemma LShapeCells_injective (i j : ℕ) : Function.Injective (LShapeCells i j) := by
  intro r₁ r₂ h; fin_cases r₁ <;> fin_cases r₂ <;> simp_all [LShapeCells]

/-- **⧄-independence**: in Model `CS`, the three cells of a `⧄`-shape are mutually independent.
-/
theorem csCellType_LShape_iIndepFun (i j : ℕ) :
    iIndepFun (fun (r : Fin 3) (ω : (ℕ → Bool) × (ℕ → Bool)) ↦
      csCellType ω.1 ω.2 (LShapeCells i j r).1 (LShapeCells i j r).2) csMeasure :=
  csCellType_iIndepFun_three (LShapeCells i j) (LShapeCells_injective i j)

/-- **Proposition 1 (`p-three-ind`, Part 2)**: the XOR of the four cell types in a `2 × 2` square
is `false`. -/
theorem csCellType_four_xor (a b : ℕ → Bool) (i j : ℕ) :
    xor (xor (csCellType a b i j) (csCellType a b (i + 1) j))
      (xor (csCellType a b i (j + 1)) (csCellType a b (i + 1) (j + 1))) = false := by
  simp only [csCellType_def, matchCellType_bool]
  cases a i <;> cases a (i + 1) <;> cases b j <;> cases b (j + 1) <;> rfl

/-- Four-cell `⊞`-shape indexing `((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))`. -/
def squareCells (i j : ℕ) : Fin 4 → ℕ × ℕ
  | 0 => (i, j)
  | 1 => (i + 1, j)
  | 2 => (i, j + 1)
  | 3 => (i + 1, j + 1)

@[simp, grind =] lemma squareCells_zero (i j : ℕ) : squareCells i j 0 = (i, j) := by rfl
@[simp, grind =] lemma squareCells_one (i j : ℕ) : squareCells i j 1 = (i + 1, j) := by rfl
@[simp, grind =] lemma squareCells_two (i j : ℕ) : squareCells i j 2 = (i, j + 1) := by rfl
@[simp, grind =] lemma squareCells_three (i j : ℕ) :
    squareCells i j 3 = (i + 1, j + 1) := by rfl

private lemma bool_xor_four_unique {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Bool}
    (hx : xor (xor x₀ x₁) (xor x₂ x₃) = false) (hy : xor (xor y₀ y₁) (xor y₂ y₃) = false)
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) : x₀ = y₀ := by
  subst h₁ h₂ h₃; cases x₀ <;> cases y₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> simp_all

/-- Any three cells of a `2 × 2` square `⊞` uniquely determine the fourth cell. -/
theorem csCellType_four_unique (a₁ b₁ a₂ b₂ : ℕ → Bool) (i j : ℕ) (r₀ : Fin 4)
    (h : ∀ r : Fin 4, r ≠ r₀ →
      csCellType a₁ b₁ (squareCells i j r).1 (squareCells i j r).2 =
        csCellType a₂ b₂ (squareCells i j r).1 (squareCells i j r).2) :
    csCellType a₁ b₁ (squareCells i j r₀).1 (squareCells i j r₀).2 =
      csCellType a₂ b₂ (squareCells i j r₀).1 (squareCells i j r₀).2 := by
  have hx1 := csCellType_four_xor a₁ b₁ i j
  have hx2 := csCellType_four_xor a₂ b₂ i j
  fin_cases r₀
  · exact bool_xor_four_unique hx1 hx2 (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
  · exact bool_xor_four_unique (by simpa [Bool.xor_comm] using hx1)
      (by simpa [Bool.xor_comm] using hx2) (h 0 (by decide)) (h 3 (by decide)) (h 2 (by decide))
  · exact bool_xor_four_unique (by simpa [Bool.xor_comm, Bool.xor_left_comm] using hx1)
      (by simpa [Bool.xor_comm, Bool.xor_left_comm] using hx2)
      (h 3 (by decide)) (h 0 (by decide)) (h 1 (by decide))
  · exact bool_xor_four_unique (by simpa [Bool.xor_comm, Bool.xor_left_comm] using hx1)
      (by simpa [Bool.xor_comm, Bool.xor_left_comm] using hx2)
      (h 2 (by decide)) (h 1 (by decide)) (h 0 (by decide))

private lemma bernoulliStringMeasure_coord (p : NNReal) (hp : p ≤ 1) (k : ℕ) (b : Bool) :
    bernoulliStringMeasure p hp {f : ℕ → Bool | f k = b} = bernoulliBoolMeasure p hp {b} := by
  have hset : {f : ℕ → Bool | f k = b} = Set.pi ({k} : Finset ℕ) (fun _ ↦ {b}) := by ext f; simp
  rw [bernoulliStringMeasure_def, hset,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliBoolMeasure p hp) (s := {k})
      (t := fun _ ↦ {b}) (fun _ _ ↦ measurableSet_singleton _)]
  simp

private lemma bernoulliStringMeasure_two_coords (p : NNReal) (hp : p ≤ 1) {j₀ j₁ : ℕ}
    (hjne : j₀ ≠ j₁) (b₀ b₁ : Bool) :
    bernoulliStringMeasure p hp {f : ℕ → Bool | f j₀ = b₀ ∧ f j₁ = b₁} =
      bernoulliBoolMeasure p hp {b₀} * bernoulliBoolMeasure p hp {b₁} := by
  let t : ℕ → Set Bool := fun k ↦ if k = j₀ then {b₀} else {b₁}
  have hset : {f : ℕ → Bool | f j₀ = b₀ ∧ f j₁ = b₁} = Set.pi ({j₀, j₁} : Finset ℕ) t := by
    ext f; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff, t]
    exact ⟨by rintro ⟨rfl, rfl⟩ k (rfl | rfl) <;> simp [hjne.symm],
      fun h ↦ ⟨by simpa using h j₀ (Or.inl rfl), by simpa [hjne.symm] using h j₁ (Or.inr rfl)⟩⟩
  rw [bernoulliStringMeasure_def, hset,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliBoolMeasure p hp) (s := {j₀, j₁}) (t := t)
      (fun _ _ ↦ by dsimp [t]; split_ifs <;> exact measurableSet_singleton _),
    Finset.prod_pair hjne]
  simp [t, hjne.symm]

/-- Marginal probability of a mismatch at cell `(i, j)` under i.i.d. `Bernoulli(p)` strings. -/
theorem bernoulliProdMeasure_cell_true (p : NNReal) (hp : p ≤ 1) (i j : ℕ) :
    bernoulliProdMeasure p hp {ω | csCellType ω.1 ω.2 i j = true} =
      ((2 * p * (1 - p) : NNReal) : ENNReal) := by
  let A : Set ((ℕ → Bool) × (ℕ → Bool)) := {a | a i = true} ×ˢ {b | b j = false}
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) := {a | a i = false} ×ˢ {b | b j = true}
  have hunion : {ω : (ℕ → Bool) × (ℕ → Bool) | csCellType ω.1 ω.2 i j = true} = A ∪ B := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, csCellType_def, matchCellType_eq_true_iff,
      Set.mem_union, Set.mem_prod, A, B]; cases a i <;> cases b j <;> simp
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ⟨a, b⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h2.symm.trans h1)
  have hmB : MeasurableSet B := ((measurableSet_singleton false).preimage
    (measurable_pi_apply i)).prod ((measurableSet_singleton true).preimage (measurable_pi_apply j))
  rw [hunion, measure_union hdisj hmB, bernoulliProdMeasure_def]
  simp only [A, B, Measure.prod_prod, bernoulliStringMeasure_coord,
    bernoulliBoolMeasure_singleton_true, bernoulliBoolMeasure_singleton_false]
  push_cast; ring

/-- Joint probability that adjacent cells `(0, 0)` and `(0, 1)` are both mismatches under i.i.d.
`Bernoulli(p)` strings equals `p * (1 - p)`. -/
theorem bernoulliProdMeasure_two_cells_true (p : NNReal) (hp : p ≤ 1) :
    bernoulliProdMeasure p hp
        {ω | csCellType ω.1 ω.2 0 0 = true ∧ csCellType ω.1 ω.2 0 1 = true} =
      ((p * (1 - p) : NNReal) : ENNReal) := by
  let A : Set ((ℕ → Bool) × (ℕ → Bool)) := {a | a 0 = true} ×ˢ {b | b 0 = false ∧ b 1 = false}
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) := {a | a 0 = false} ×ˢ {b | b 0 = true ∧ b 1 = true}
  have hunion : {ω : (ℕ → Bool) × (ℕ → Bool) |
      csCellType ω.1 ω.2 0 0 = true ∧ csCellType ω.1 ω.2 0 1 = true} = A ∪ B := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, csCellType_def, matchCellType_eq_true_iff,
      Set.mem_union, Set.mem_prod, A, B]; cases a 0 <;> cases b 0 <;> cases b 1 <;> simp
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ⟨a, b⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h2.symm.trans h1)
  have hmB : MeasurableSet B :=
    ((measurableSet_singleton false).preimage (measurable_pi_apply 0)).prod
      (((measurableSet_singleton true).preimage (measurable_pi_apply 0)).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply 1)))
  rw [hunion, measure_union hdisj hmB, bernoulliProdMeasure_def]
  simp only [A, B, Measure.prod_prod, bernoulliStringMeasure_coord,
    bernoulliStringMeasure_two_coords p hp (by decide : (0 : ℕ) ≠ 1),
    bernoulliBoolMeasure_singleton_true, bernoulliBoolMeasure_singleton_false]
  norm_cast
  calc p * ((1 - p) * (1 - p)) + (1 - p) * (p * p) = p * (1 - p) * ((1 - p) + p) := by ring
    _ = p * (1 - p) := by rw [tsub_add_cancel_of_le hp, mul_one]

/-- Failure of pairwise independence of adjacent cells `(0, 0)` and `(0, 1)` for any non-uniform
non-degenerate `Bernoulli(p)` distribution (`0 < p < 1`, `p ≠ 1 / 2`). -/
theorem nonuniform_cells_not_indepFun {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1)
    (hpne : (p : ℝ) ≠ 1 / 2) :
    ¬ IndepFun (fun ω ↦ csCellType ω.1 ω.2 0 0) (fun ω ↦ csCellType ω.1 ω.2 0 1)
        (bernoulliProdMeasure p hp1.le) := by
  intro hind
  have hinter := hind.measure_inter_preimage_eq_mul ({true} : Set Bool) ({true} : Set Bool)
    (measurableSet_singleton true) (measurableSet_singleton true)
  change bernoulliProdMeasure p hp1.le
      {ω | csCellType ω.1 ω.2 0 0 = true ∧ csCellType ω.1 ω.2 0 1 = true} =
    bernoulliProdMeasure p hp1.le {ω | csCellType ω.1 ω.2 0 0 = true} *
      bernoulliProdMeasure p hp1.le {ω | csCellType ω.1 ω.2 0 1 = true} at hinter
  rw [bernoulliProdMeasure_two_cells_true p hp1.le, bernoulliProdMeasure_cell_true p hp1.le 0 0,
    bernoulliProdMeasure_cell_true p hp1.le 0 1] at hinter
  have heq_nn : (p * (1 - p) : NNReal) = (2 * p * (1 - p)) * (2 * p * (1 - p)) := by
    exact_mod_cast hinter
  have hcoe := congrArg NNReal.toReal heq_nn
  push_cast [NNReal.coe_sub hp1.le] at hcoe
  have hpos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsq : (2 * (p : ℝ) - 1) ^ 2 = 0 := by nlinarith
  exact hpne (by linarith [sq_eq_zero_iff.mp hsq])

/-- Failure of `⧄`-independence for any non-uniform non-degenerate `Bernoulli(p)` distribution
(`0 < p < 1`, `p ≠ 1 / 2`). -/
theorem nonuniform_LShape_not_indep {p : NNReal} (hp0 : 0 < p) (hp1 : p < 1)
    (hpne : (p : ℝ) ≠ 1 / 2) :
    ¬ iIndepFun (fun (r : Fin 3) (ω : (ℕ → Bool) × (ℕ → Bool)) ↦
        csCellType ω.1 ω.2 (LShapeCells 0 0 r).1 (LShapeCells 0 0 r).2)
      (bernoulliProdMeasure p hp1.le) :=
  fun hind ↦
    nonuniform_cells_not_indepFun hp0 hp1 hpne (hind.indepFun (by decide : (0 : Fin 3) ≠ 2))

/-- Exchanging the two independent uniform strings preserves `csMeasure`. -/
theorem measurePreserving_swap_csMeasure : MeasurePreserving Prod.swap csMeasure csMeasure := by
  rw [csMeasure_def]; exact Measure.measurePreserving_swap

/-- Duality involution `dualSiteConfig` is measurable on `SiteConfig = ℤ → Bool`. -/
lemma measurable_dualSiteConfig : Measurable dualSiteConfig :=
  Measurable.of_eval fun s ↦ by
    simp_rw [dualSiteConfig_apply]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply (-1 - s))

private lemma measurable_csHalfStepCells (h : ℕ) (m : ℤ) :
    Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csHalfStepCells ω.1 ω.2 h m) := by
  simp only [csHalfStepCells_def]
  split_ifs
  · exact measurable_csCellType _ _
  · exact measurable_const

private lemma measurable_cellStep_pair {c x y : (ℕ → Bool) × (ℕ → Bool) → Bool}
    (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω ↦ cellStep (c ω) (x ω) (y ω)) :=
  (measurable_of_finite fun a : Bool × Bool × Bool ↦ cellStep a.1 a.2.1 a.2.2).comp
    (hc.prodMk (hx.prodMk hy))

/-- Measurability of the `h`-half-step state map `ω ↦ csDiagHalfState ω.1 ω.2 h`. -/
lemma measurable_csDiagHalfState (h : ℕ) :
    Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagHalfState ω.1 ω.2 h) := by
  refine Measurable.of_eval fun s ↦ ?_
  induction h generalizing s with
  | zero => simp [csDiagHalfState_zero]
  | succ h ih =>
    simp only [csDiagHalfState_def, diagHalfSteps_succ]
    split_ifs
    · by_cases hs : Even s <;> simp only [halfStepEven_def, hs, ↓reduceIte]
      · exact measurable_snd.comp (measurable_cellStep_pair (measurable_csHalfStepCells h _)
          (by simpa [csDiagHalfState_def] using ih (s - 1))
          (by simpa [csDiagHalfState_def] using ih s))
      · exact measurable_fst.comp (measurable_cellStep_pair (measurable_csHalfStepCells h _)
          (by simpa [csDiagHalfState_def] using ih s)
          (by simpa [csDiagHalfState_def] using ih (s + 1)))
    · by_cases hs : Even s <;> simp only [halfStepOdd_def, hs, ↓reduceIte]
      · exact measurable_fst.comp (measurable_cellStep_pair (measurable_csHalfStepCells h _)
          (by simpa [csDiagHalfState_def] using ih s)
          (by simpa [csDiagHalfState_def] using ih (s + 1)))
      · exact measurable_snd.comp (measurable_cellStep_pair (measurable_csHalfStepCells h _)
          (by simpa [csDiagHalfState_def] using ih (s - 1))
          (by simpa [csDiagHalfState_def] using ih s))

/-- Measurability of the `n`-step state map `ω ↦ csDiagState ω.1 ω.2 n`. -/
lemma measurable_csDiagState (n : ℕ) :
    Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagState ω.1 ω.2 n) := by
  simp_rw [csDiagState_def]; exact measurable_csDiagHalfState (2 * n)

/-- Duality invariance of Model `CS` at every half-step. -/
theorem csDiagHalfState_dual_map (h : ℕ) :
    Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ dualSiteConfig (csDiagHalfState ω.1 ω.2 h))
        csMeasure =
      Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagHalfState ω.1 ω.2 h) csMeasure := by
  have heq : (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ dualSiteConfig (csDiagHalfState ω.1 ω.2 h)) =
      (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagHalfState ω.1 ω.2 h) ∘ Prod.swap := by
    ext ⟨a, b⟩ s; exact congrFun (dualSiteConfig_csDiagHalfState a b h) s
  rw [heq, ← Measure.map_map (measurable_csDiagHalfState h) measurable_swap,
    measurePreserving_swap_csMeasure.map_eq]

/-- Duality invariance of the pushforward law of `csDiagHalfState` under `dualSiteConfig`. -/
theorem map_dualSiteConfig_csDiagHalfState (h : ℕ) :
    Measure.map dualSiteConfig
        (Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagHalfState ω.1 ω.2 h) csMeasure) =
      Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagHalfState ω.1 ω.2 h) csMeasure := by
  rw [Measure.map_map measurable_dualSiteConfig (measurable_csDiagHalfState h)]
  exact csDiagHalfState_dual_map h

/-- Duality invariance of Model `CS` at every full diagonal time step `n`. -/
theorem csDiagState_dual_map (n : ℕ) :
    Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ dualSiteConfig (csDiagState ω.1 ω.2 n))
        csMeasure =
      Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagState ω.1 ω.2 n) csMeasure := by
  simp_rw [csDiagState_def]; exact csDiagHalfState_dual_map (2 * n)

/-- Duality invariance of the pushforward law of `csDiagState` under `dualSiteConfig`. -/
theorem map_dualSiteConfig_csDiagState (n : ℕ) :
    Measure.map dualSiteConfig
        (Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagState ω.1 ω.2 n) csMeasure) =
      Measure.map (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦ csDiagState ω.1 ω.2 n) csMeasure := by
  simp_rw [csDiagState_def]; exact map_dualSiteConfig_csDiagHalfState (2 * n)

end Papers.arxiv_2212_01582
