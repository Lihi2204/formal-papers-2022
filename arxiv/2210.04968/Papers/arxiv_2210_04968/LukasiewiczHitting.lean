module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Łukasiewicz Random-Walk Hitting Times and Lamperti–Galton–Watson Equivalence

This module connects the Łukasiewicz parent walk `ProbabilityTheory.parentWalk` and discrete
Lamperti process `ProbabilityTheory.lampertiProcess` on the canonical i.i.d. offspring space
`ℕ → ℕ` equipped with `Measure.infinitePi (fun _ : ℕ ↦ μ)` (`[IsProbabilityMeasure μ]`) to
Galton–Watson transition laws `ProbabilityTheory.gwTransitionMeasure` and extinction probabilities
`ProbabilityTheory.gwExtinctionProb`:

1. **Hitting times and active particle counts**: `walkHitTime`, `walkHitFinite`, and `walkActive`,
   together with deterministic non-skipping and shift properties of `parentWalk` and the pathwise
   hitting equivalence `walkHitFinite x ξ ↔ ∃ n, lampertiProcess ξ x n = 0` for `0 < x`.
2. **Lamperti transition law**: prefix-locality of `lampertiClock` and prefix-suffix independence
   under `Measure.infinitePi` yield `HasLaw (fun ξ ↦ lampertiProcess ξ x n)
   (gwTransitionMeasure μ x n)`.
3. **Random-walk extinction formula**: for `0 < x`, the finite-time hitting probability equals
   `gwExtinctionProb μ ^ x`.
4. **Prefix-suffix Markov factorization**: exact factorization on `{walkActive x ξ m = s}` and the
   tail hitting bound on `{(Nat.floor r : ℕ∞) < walkHitTime 1 ξ ∧ walkHitFinite 1 ξ}`.

## Main declarations

- `Papers.arxiv_2210_04968.walkHitTime`, `Papers.arxiv_2210_04968.walkHitFinite`,
  `Papers.arxiv_2210_04968.walkActive`: Łukasiewicz hitting time, finite-time extinction event,
  and effective active population count along `ℕ → ℕ`.
- `Papers.arxiv_2210_04968.walkHitFinite_iff_exists_lampertiProcess_eq_zero`: pathwise
  equivalence between finite-time zero-hitting and Lamperti extinction.
- `Papers.arxiv_2210_04968.hasLaw_lampertiProcess`,
  `Papers.arxiv_2210_04968.measureReal_walkHitFinite`,
  `Papers.arxiv_2210_04968.ae_walkHitTime_lt_top_of_gwExtinctionProb_eq_one`: Galton–Watson
  transition law and hitting-probability formula `gwExtinctionProb μ ^ x`.
- `Papers.arxiv_2210_04968.measureReal_walkActive_eq_and_walkHitFinite`,
  `Papers.arxiv_2210_04968.measureReal_hitWindow_le`: prefix-suffix Markov factorization and
  supercritical extinction-window upper bound.

## Source correspondence

- `CovRatio-Out10.tex` (`arXiv:2210.04968v1`), Sections 3.1–3.2
  (branching-process extinction and hitting-window decomposition ):
  `walkHitTime`, `walkHitFinite`, `walkActive`, `hasLaw_lampertiProcess`,
  `measureReal_walkHitFinite`, `measureReal_walkActive_eq_and_walkHitFinite`,
  `measureReal_hitWindow_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2210_04968

/-! ### 1. Łukasiewicz hitting time, active counts, and Lamperti pathwise equivalence -/

section WalkHittingAndLamperti

/-- One-step increment of `ProbabilityTheory.parentWalk`. -/
theorem parentWalk_succ (ξ : ℕ → ℕ) (m : ℕ) :
    parentWalk ξ (m + 1) = parentWalk ξ m + ((ξ m : ℤ) - 1) := by
  rw [parentWalk_apply, parentWalk_apply, sum_range_succ]

/-- Additivity of `ProbabilityTheory.parentWalk` under index shifts. -/
theorem parentWalk_add (ξ : ℕ → ℕ) (m n : ℕ) :
    parentWalk ξ (m + n) = parentWalk ξ m + parentWalk (fun j ↦ ξ (m + j)) n := by
  simp only [parentWalk_apply, sum_range_add]

/-- Prefix locality of `ProbabilityTheory.parentWalk`. -/
theorem parentWalk_congr_of_lt {ξ₁ ξ₂ : ℕ → ℕ} {m : ℕ} (h : ∀ r < m, ξ₁ r = ξ₂ r) :
    parentWalk ξ₁ m = parentWalk ξ₂ m := by
  simp only [parentWalk_apply]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [h r (mem_range.mp hr)]

/-- Lower bound on `ProbabilityTheory.parentWalk` increments: each step drops by at most `1`. -/
theorem parentWalk_ge_sub (ξ : ℕ → ℕ) (c t : ℕ) :
    parentWalk ξ c - (t : ℤ) ≤ parentWalk ξ (c + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, parentWalk_succ]
    have hstep : (0 : ℤ) ≤ (ξ (c + t) : ℤ) := Nat.cast_nonneg _
    push_cast
    linarith

/-- Product measurability of `ProbabilityTheory.parentWalk · m` on `ℕ → ℕ`. -/
theorem measurable_parentWalk (m : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ parentWalk ξ m) := by
  simp_rw [parentWalk_apply]
  exact Finset.measurable_sum (range m) fun r _ ↦
    ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_pi_apply r)).sub measurable_const

/-- Product measurability of `ProbabilityTheory.lampertiClock · x n` on `ℕ → ℕ`. -/
theorem measurable_lampertiClock (x n : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ lampertiClock ξ x n) := by
  induction n with
  | zero => simp [lampertiClock_zero]
  | succ n ih =>
    simp_rw [lampertiClock_succ]
    have hwalk : Measurable (fun ξ : ℕ → ℕ ↦ parentWalk ξ (lampertiClock ξ x n)) :=
      (measurable_from_prod_countable_right
        (f := fun p : ℕ × (ℕ → ℕ) ↦ parentWalk p.2 p.1) fun c ↦
          measurable_parentWalk c).comp (ih.prodMk measurable_id)
    exact ih.add ((measurable_of_countable Int.toNat).comp (measurable_const.add hwalk))

/-- Product measurability of `ProbabilityTheory.lampertiProcess · x n` on `ℕ → ℕ`. -/
theorem measurable_lampertiProcess (x n : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) := by
  simp_rw [lampertiProcess_apply]
  have hwalk : Measurable (fun ξ : ℕ → ℕ ↦ parentWalk ξ (lampertiClock ξ x n)) :=
    (measurable_from_prod_countable_right
      (f := fun p : ℕ × (ℕ → ℕ) ↦ parentWalk p.2 p.1) fun c ↦
        measurable_parentWalk c).comp ((measurable_lampertiClock x n).prodMk measurable_id)
  exact (measurable_of_countable Int.toNat).comp (measurable_const.add hwalk)

/-- The first positive hitting time `R(x, ξ) ∈ ℕ∞` at which `(x : ℤ) + parentWalk ξ m = 0`
(equal to `⊤` when no positive step hits zero). -/
def walkHitTime (x : ℕ) (ξ : ℕ → ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0})

/-- Definitional unfolding of `walkHitTime`. -/
theorem walkHitTime_def (x : ℕ) (ξ : ℕ → ℕ) :
    walkHitTime x ξ =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0}) := rfl

/-- Predicate expressing that the Łukasiewicz walk starting from `x` hits `0` at some step
`m ≥ 1`. -/
def walkHitFinite (x : ℕ) (ξ : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0

/-- Characterization of `walkHitFinite`. -/
@[simp, grind =]
theorem walkHitFinite_iff (x : ℕ) (ξ : ℕ → ℕ) :
    walkHitFinite x ξ ↔ ∃ m : ℕ, 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0 := Iff.rfl

/-- Every hitting time satisfies `1 ≤ walkHitTime x ξ`. -/
theorem one_le_walkHitTime (x : ℕ) (ξ : ℕ → ℕ) : 1 ≤ walkHitTime x ξ := by
  rw [walkHitTime_def]
  refine le_sInf ?_
  rintro z ⟨m, ⟨hm1, _⟩, rfl⟩
  exact Nat.cast_le.mpr hm1

/-- Every hitting time is strictly positive (`0 < walkHitTime x ξ`). -/
theorem zero_lt_walkHitTime (x : ℕ) (ξ : ℕ → ℕ) : 0 < walkHitTime x ξ :=
  lt_of_lt_of_le (by norm_num) (one_le_walkHitTime x ξ)

/-- Any zero-hit at `m ≥ 1` upper-bounds `walkHitTime x ξ`. -/
theorem walkHitTime_le_coe {x : ℕ} {ξ : ℕ → ℕ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm0 : (x : ℤ) + parentWalk ξ m = 0) : walkHitTime x ξ ≤ (m : ℕ∞) := by
  rw [walkHitTime_def]
  exact sInf_le ⟨m, ⟨hm1, hm0⟩, rfl⟩

/-- Exact characterization of `(k : ℕ∞) < walkHitTime x ξ` via non-vanishing on `Finset.Icc 1 k`. -/
theorem coe_lt_walkHitTime_iff {x : ℕ} {ξ : ℕ → ℕ} {k : ℕ} :
    (k : ℕ∞) < walkHitTime x ξ ↔ ∀ m ∈ Finset.Icc 1 k, (x : ℤ) + parentWalk ξ m ≠ 0 := by
  constructor
  · intro hk m hm hzero
    rw [Finset.mem_Icc] at hm
    exact absurd (walkHitTime_le_coe hm.1 hzero)
      (not_le.mpr (lt_of_le_of_lt (Nat.cast_le.mpr hm.2) hk))
  · intro hne
    have hle : (k + 1 : ℕ∞) ≤ walkHitTime x ξ := by
      rw [walkHitTime_def]
      refine le_sInf ?_
      rintro z ⟨m, ⟨hm1, hm0⟩, rfl⟩
      have hgt : k < m := by
        by_contra hle
        exact hne m (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩) hm0
      exact_mod_cast hgt
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hle

/-- Exact characterization of `walkHitTime x ξ ≤ (k : ℕ∞)` via hitting in `Finset.Icc 1 k`. -/
theorem walkHitTime_le_coe_iff {x : ℕ} {ξ : ℕ → ℕ} {k : ℕ} :
    walkHitTime x ξ ≤ (k : ℕ∞) ↔ ∃ m ∈ Finset.Icc 1 k, (x : ℤ) + parentWalk ξ m = 0 := by
  rw [← not_lt, coe_lt_walkHitTime_iff]
  push Not
  rfl

/-- Finiteness of `walkHitTime x ξ` is equivalent to `walkHitFinite x ξ`. -/
@[simp, grind =]
theorem walkHitTime_lt_top_iff {x : ℕ} {ξ : ℕ → ℕ} :
    walkHitTime x ξ < ⊤ ↔ walkHitFinite x ξ := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt)
    obtain ⟨m, hm1, hm0⟩ := walkHitTime_le_coe_iff.mp hk.symm.le
    exact ⟨m, (Finset.mem_Icc.mp hm1).1, hm0⟩
  · rintro ⟨m, hm1, hm0⟩
    exact lt_of_le_of_lt (walkHitTime_le_coe hm1 hm0) (ENat.natCast_lt_top m)

/-- Infinite hitting time characterizes non-extinction of the walk. -/
theorem walkHitTime_eq_top_iff {x : ℕ} {ξ : ℕ → ℕ} :
    walkHitTime x ξ = ⊤ ↔ ¬ walkHitFinite x ξ := by
  rw [← not_ne_iff, ← lt_top_iff_ne_top, walkHitTime_lt_top_iff]

/-- Extracting the exact minimal finite hitting step when `walkHitFinite x ξ` holds. -/
theorem exists_natCast_eq_walkHitTime_of_walkHitFinite {x : ℕ} {ξ : ℕ → ℕ}
    (h : walkHitFinite x ξ) :
    ∃ m : ℕ, walkHitTime x ξ = (m : ℕ∞) ∧ 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0 ∧
      ∀ j, 1 ≤ j → j < m → (x : ℤ) + parentWalk ξ j ≠ 0 := by
  classical
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ (x : ℤ) + parentWalk ξ m = 0}
  have hS : S.Nonempty := h
  have hwalk : walkHitTime x ξ = ((sInf S : ℕ) : ℕ∞) := by
    rw [walkHitTime_def, ENat.natCast_sInf hS, sInf_image]
  have hm : sInf S ∈ S := Nat.sInf_mem hS
  refine ⟨sInf S, hwalk, hm.1, hm.2, fun j hj1 hjm hj0 ↦ ?_⟩
  exact Nat.not_le_of_gt hjm (Nat.sInf_le ⟨hj1, hj0⟩)

/-- For `0 < x`, before hitting zero the walk stays strictly positive: `(k : ℕ∞) < walkHitTime x ξ`
implies `0 < (x : ℤ) + parentWalk ξ k`. -/
theorem pos_add_parentWalk_of_lt_walkHitTime {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) < walkHitTime x ξ) : 0 < (x : ℤ) + parentWalk ξ k := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hk_lt : (k : ℕ∞) < walkHitTime x ξ :=
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hk
    have hpos_k : 0 < (x : ℤ) + parentWalk ξ k := ih hk_lt
    have hne : (x : ℤ) + parentWalk ξ (k + 1) ≠ 0 :=
      coe_lt_walkHitTime_iff.mp hk (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)
    have hge : (0 : ℤ) ≤ (x : ℤ) + parentWalk ξ (k + 1) := by
      rw [parentWalk_succ]
      have hξ : (0 : ℤ) ≤ (ξ k : ℤ) := Nat.cast_nonneg _
      linarith
    exact lt_of_le_of_ne hge hne.symm

/-- For `0 < x`, `(k : ℕ∞) < walkHitTime x ξ` is equivalent to positivity on `Finset.Icc 1 k`. -/
theorem coe_lt_walkHitTime_iff_pos {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ} :
    (k : ℕ∞) < walkHitTime x ξ ↔ ∀ j ∈ Finset.Icc 1 k, 0 < (x : ℤ) + parentWalk ξ j := by
  refine ⟨fun hk j hj ↦ ?_, fun hpos ↦ coe_lt_walkHitTime_iff.mpr fun j hj ↦ (hpos j hj).ne'⟩
  exact pos_add_parentWalk_of_lt_walkHitTime hx
    (lt_of_le_of_lt (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hk)

/-- For `0 < x`, up to and including `walkHitTime x ξ`, `(x : ℤ) + parentWalk ξ k ≥ 0`. -/
theorem nonneg_add_parentWalk_of_le_walkHitTime {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ walkHitTime x ξ) : 0 ≤ (x : ℤ) + parentWalk ξ k := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · have hfin : walkHitFinite x ξ :=
      walkHitTime_lt_top_iff.mp (heq ▸ ENat.natCast_lt_top k)
    obtain ⟨m, hm, _, hm0, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
    have hkm : k = m := Nat.cast_injective (heq.trans hm)
    rw [hkm, hm0]
  · exact (pos_add_parentWalk_of_lt_walkHitTime hx hlt).le

/-- Splitting `walkHitFinite` across a surviving prefix `m` with `(m : ℕ∞) < walkHitTime x ξ`. -/
theorem walkHitFinite_shift_iff_of_lt {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {m : ℕ}
    (hm : (m : ℕ∞) < walkHitTime x ξ) :
    walkHitFinite x ξ ↔
      walkHitFinite ((x : ℤ) + parentWalk ξ m).toNat (fun j ↦ ξ (m + j)) := by
  have hpos : 0 < (x : ℤ) + parentWalk ξ m := pos_add_parentWalk_of_lt_walkHitTime hx hm
  have hcoe : (((x : ℤ) + parentWalk ξ m).toNat : ℤ) = (x : ℤ) + parentWalk ξ m :=
    Int.toNat_of_nonneg hpos.le
  constructor
  · rintro ⟨k, hk1, hk0⟩
    have hgt : m < k := by
      by_contra hle
      exact coe_lt_walkHitTime_iff.mp hm k (Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hle⟩) hk0
    refine ⟨k - m, by omega, ?_⟩
    have hkm : m + (k - m) = k := Nat.add_sub_cancel' hgt.le
    rw [hcoe, add_assoc, ← parentWalk_add, hkm, hk0]
  · rintro ⟨r, hr1, hr0⟩
    refine ⟨m + r, by omega, ?_⟩
    rw [parentWalk_add, ← add_assoc, ← hcoe, hr0]

/-- Prefix monotonicity of `ProbabilityTheory.parentWalk`: pointwise domination on `r < m` implies
`parentWalk ξ₁ m ≤ parentWalk ξ₂ m`. -/
theorem parentWalk_mono_of_lt {ξ₁ ξ₂ : ℕ → ℕ} {m : ℕ} (h : ∀ r < m, ξ₁ r ≤ ξ₂ r) :
    parentWalk ξ₁ m ≤ parentWalk ξ₂ m := by
  simp only [parentWalk_apply]
  refine sum_le_sum fun r hr ↦ ?_
  have hr_le : (ξ₁ r : ℤ) ≤ (ξ₂ r : ℤ) := Nat.cast_le.mpr (h r (mem_range.mp hr))
  linarith

/-- If `0 < x` and `(x : ℤ) + parentWalk ξ k ≤ 0`, then `walkHitTime x ξ ≤ k`. -/
theorem walkHitTime_le_of_add_parentWalk_le_zero {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (x : ℤ) + parentWalk ξ k ≤ 0) : walkHitTime x ξ ≤ (k : ℕ∞) :=
  not_lt.mp fun hlt ↦ not_lt.mpr hk (pos_add_parentWalk_of_lt_walkHitTime hx hlt)

/-- Prefix coupling monotonicity: if `0 < x₁ ≤ x₂`, `ξ₁ ≤ ξ₂` on `r < k`, and
`walkHitTime x₂ ξ₂ ≤ k`, then `walkHitTime x₁ ξ₁ ≤ walkHitTime x₂ ξ₂`. -/
theorem walkHitTime_le_of_le_of_lt {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) {ξ₁ ξ₂ : ℕ → ℕ}
    {k : ℕ} (hξ : ∀ r < k, ξ₁ r ≤ ξ₂ r) (hk : walkHitTime x₂ ξ₂ ≤ (k : ℕ∞)) :
    walkHitTime x₁ ξ₁ ≤ walkHitTime x₂ ξ₂ := by
  have hfin : walkHitFinite x₂ ξ₂ :=
    walkHitTime_lt_top_iff.mp (lt_of_le_of_lt hk (ENat.natCast_lt_top k))
  obtain ⟨m, hm, _, hm0, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
  have hmk : m ≤ k := Nat.cast_le.mp (hm ▸ hk)
  have hle0 : (x₁ : ℤ) + parentWalk ξ₁ m ≤ 0 := by
    have h1 : (x₁ : ℤ) ≤ (x₂ : ℤ) := Nat.cast_le.mpr hx
    have h2 : parentWalk ξ₁ m ≤ parentWalk ξ₂ m :=
      parentWalk_mono_of_lt fun r hr ↦ hξ r (lt_of_lt_of_le hr hmk)
    linarith
  rw [hm]
  exact walkHitTime_le_of_add_parentWalk_le_zero hx₁ hle0

/-- Global coupling monotonicity: if `0 < x₁ ≤ x₂` and `∀ r, ξ₁ r ≤ ξ₂ r`, then
`walkHitTime x₁ ξ₁ ≤ walkHitTime x₂ ξ₂`. -/
theorem walkHitTime_mono {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) {ξ₁ ξ₂ : ℕ → ℕ}
    (hξ : ∀ r : ℕ, ξ₁ r ≤ ξ₂ r) : walkHitTime x₁ ξ₁ ≤ walkHitTime x₂ ξ₂ := by
  by_cases hfin : walkHitFinite x₂ ξ₂
  · obtain ⟨m, hm, _, _, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
    exact walkHitTime_le_of_le_of_lt hx₁ hx (fun r _ ↦ hξ r) hm.le
  · rw [walkHitTime_eq_top_iff.mpr hfin]
    exact le_top

/-- Coupling monotonicity of finite-time hitting: if `0 < x₁ ≤ x₂` and `∀ r, ξ₁ r ≤ ξ₂ r`, then
`walkHitFinite x₂ ξ₂` implies `walkHitFinite x₁ ξ₁`. -/
theorem walkHitFinite_of_mono {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) {ξ₁ ξ₂ : ℕ → ℕ}
    (hξ : ∀ r : ℕ, ξ₁ r ≤ ξ₂ r) (h : walkHitFinite x₂ ξ₂) : walkHitFinite x₁ ξ₁ :=
  walkHitTime_lt_top_iff.mp
    (lt_of_le_of_lt (walkHitTime_mono hx₁ hx hξ) (walkHitTime_lt_top_iff.mpr h))

/-- Number of effectively active particles at step `k` (`A_k = A'_k 1_{k < R}`). -/
def walkActive (x : ℕ) (ξ : ℕ → ℕ) (k : ℕ) : ℕ :=
  if (k : ℕ∞) < walkHitTime x ξ then ((x : ℤ) + parentWalk ξ k).toNat else 0

/-- Definitional unfolding of `walkActive`. -/
theorem walkActive_def (x : ℕ) (ξ : ℕ → ℕ) (k : ℕ) :
    walkActive x ξ k =
      if (k : ℕ∞) < walkHitTime x ξ then ((x : ℤ) + parentWalk ξ k).toNat else 0 := rfl

/-- At step `k = 0`, `walkActive x ξ 0 = x`. -/
@[simp, grind =]
theorem walkActive_zero (x : ℕ) (ξ : ℕ → ℕ) : walkActive x ξ 0 = x := by
  have h0 : ((0 : ℕ) : ℕ∞) < walkHitTime x ξ := by
    simpa only [Nat.cast_zero] using zero_lt_walkHitTime x ξ
  rw [walkActive_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
  simp

/-- At or after `walkHitTime x ξ`, `walkActive x ξ k` vanishes. -/
theorem walkActive_eq_zero_of_walkHitTime_le {x : ℕ} {ξ : ℕ → ℕ} {k : ℕ}
    (hk : walkHitTime x ξ ≤ (k : ℕ∞)) : walkActive x ξ k = 0 := by
  rw [walkActive_def, ite_eq_right_iff.mpr (fun h ↦ absurd hk (not_le.mpr h))]

/-- Strictly before hitting zero (`(k : ℕ∞) < walkHitTime x ξ` for `0 < x`),
`walkActive x ξ k > 0`. -/
theorem walkActive_pos_of_lt_walkHitTime {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) < walkHitTime x ξ) : 0 < walkActive x ξ k := by
  rw [walkActive_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  exact Int.lt_toNat.mpr (pos_add_parentWalk_of_lt_walkHitTime hx hk)

/-- Up to `walkHitTime x ξ` (`(k : ℕ∞) ≤ walkHitTime x ξ`), `walkActive x ξ k` agrees with
`((x : ℤ) + parentWalk ξ k).toNat`. -/
theorem walkActive_eq_toNat_of_le_walkHitTime {x : ℕ} {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ walkHitTime x ξ) :
    walkActive x ξ k = ((x : ℤ) + parentWalk ξ k).toNat := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · have hfin : walkHitFinite x ξ :=
      walkHitTime_lt_top_iff.mp (heq ▸ ENat.natCast_lt_top k)
    obtain ⟨m, hm, _, hm0, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
    have hkm : k = m := Nat.cast_injective (heq.trans hm)
    rw [walkActive_eq_zero_of_walkHitTime_le heq.ge, hkm, hm0]
    rfl
  · rw [walkActive_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]

/-- Integer cast of `walkActive x ξ k` whenever `(k : ℕ∞) ≤ walkHitTime x ξ` and `0 < x`. -/
theorem coe_walkActive_of_le_walkHitTime {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) ≤ walkHitTime x ξ) :
    (walkActive x ξ k : ℤ) = (x : ℤ) + parentWalk ξ k := by
  rw [walkActive_eq_toNat_of_le_walkHitTime hk,
    Int.toNat_of_nonneg (nonneg_add_parentWalk_of_le_walkHitTime hx hk)]

/-- Bridging real floor condition `(Nat.floor r : ℕ∞) < walkHitTime x ξ` (`0 ≤ r`). -/
theorem floor_lt_walkHitTime_iff {x : ℕ} {ξ : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (Nat.floor r : ℕ∞) < walkHitTime x ξ ↔ ∀ k : ℕ, walkHitTime x ξ = (k : ℕ∞) → r < (k : ℝ) := by
  constructor
  · intro hlt k hk
    rw [hk, Nat.cast_lt] at hlt
    exact (Nat.floor_lt hr).mp hlt
  · intro h
    by_cases hfin : walkHitFinite x ξ
    · obtain ⟨k, hk, _, _, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
      rw [hk, Nat.cast_lt]
      exact (Nat.floor_lt hr).mpr (h k hk)
    · rw [walkHitTime_eq_top_iff.mpr hfin]
      exact ENat.natCast_lt_top _

/-- Bridging `(Nat.ceil r : ℕ∞) ≤ walkHitTime x ξ` from `(Nat.floor r : ℕ∞) < walkHitTime x ξ`. -/
theorem ceil_le_walkHitTime_of_floor_lt {x : ℕ} {ξ : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : (Nat.floor r : ℕ∞) < walkHitTime x ξ) : (Nat.ceil r : ℕ∞) ≤ walkHitTime x ξ := by
  by_cases hfin : walkHitFinite x ξ
  · obtain ⟨k, hk, _, _, _⟩ := exists_natCast_eq_walkHitTime_of_walkHitFinite hfin
    have hlt : r < (k : ℝ) := (floor_lt_walkHitTime_iff hr).mp h k hk
    rw [hk, Nat.cast_le]
    exact Nat.ceil_le.mpr hlt.le
  · rw [walkHitTime_eq_top_iff.mpr hfin]
    exact le_top

/-- Product measurability of `walkHitTime x` on `ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_walkHitTime (x : ℕ) : Measurable (walkHitTime x) := by
  refine measurable_to_countable' fun a ↦ ?_
  induction a using ENat.recTopCoe with
  | top =>
    have heq : walkHitTime x ⁻¹' {⊤} =
        ⋂ m ∈ Set.Ici 1, {ξ : ℕ → ℕ | (x : ℤ) + parentWalk ξ m ≠ 0} := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_iInter, Set.mem_Ici, mem_ofPred_eq]
      rw [walkHitTime_eq_top_iff, walkHitFinite_iff]
      push Not
      exact Iff.rfl
    rw [heq]
    refine MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ ?_
    exact (measurableSet_eq_fun (measurable_const.add (measurable_parentWalk m))
      measurable_const).compl
  | coe k =>
    rcases eq_or_ne k 0 with rfl | hk0
    · have heq : walkHitTime x ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ξ
        simp only [Set.mem_preimage, mem_empty_iff_false, iff_false]
        exact (by simpa only [Nat.cast_zero] using zero_lt_walkHitTime x ξ :
          ((0 : ℕ) : ℕ∞) < walkHitTime x ξ).ne'
      rw [heq]
      exact MeasurableSet.empty
    · have heq : walkHitTime x ⁻¹' {(k : ℕ∞)} =
          ({ξ : ℕ → ℕ | (k - 1 : ℕ∞) < walkHitTime x ξ} ∩
            {ξ : ℕ → ℕ | walkHitTime x ξ ≤ (k : ℕ∞)}) := by
        ext ξ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          rw [h]
          exact ⟨Nat.cast_lt.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos), le_rfl⟩
        · rintro ⟨hlt, hle⟩
          have hge : (k : ℕ∞) ≤ walkHitTime x ξ := by
            have h1 : ((k - 1 : ℕ) : ℕ∞) + 1 ≤ walkHitTime x ξ := Order.add_one_le_of_lt hlt
            have h2 : ((k - 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) := by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
            exact h2 ▸ h1
          exact le_antisymm hle hge
      rw [heq]
      have hset1 : MeasurableSet {ξ : ℕ → ℕ | (k - 1 : ℕ∞) < walkHitTime x ξ} := by
        have hEq : {ξ : ℕ → ℕ | (k - 1 : ℕ∞) < walkHitTime x ξ} =
            ⋂ m ∈ Finset.Icc 1 (k - 1), {ξ : ℕ → ℕ | (x : ℤ) + parentWalk ξ m ≠ 0} := by
          ext ξ
          simp only [mem_ofPred_eq, mem_iInter]
          rw [show (k - 1 : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) from by
            exact_mod_cast (rfl : k - 1 = k - 1), coe_lt_walkHitTime_iff]
        rw [hEq]
        exact MeasurableSet.biInter (Finset.Icc 1 (k - 1)).countable_toSet fun m _ ↦
          (measurableSet_eq_fun (measurable_const.add (measurable_parentWalk m))
            measurable_const).compl
      have hset2 : MeasurableSet {ξ : ℕ → ℕ | walkHitTime x ξ ≤ (k : ℕ∞)} := by
        have hEq : {ξ : ℕ → ℕ | walkHitTime x ξ ≤ (k : ℕ∞)} =
            ⋃ m ∈ Finset.Icc 1 k, {ξ : ℕ → ℕ | (x : ℤ) + parentWalk ξ m = 0} := by
          ext ξ
          simp only [mem_ofPred_eq, mem_iUnion, walkHitTime_le_coe_iff, Finset.mem_Icc,
            exists_prop]
        rw [hEq]
        exact MeasurableSet.biUnion (Finset.Icc 1 k).countable_toSet fun m _ ↦
          measurableSet_eq_fun (measurable_const.add (measurable_parentWalk m)) measurable_const
      exact hset1.inter hset2

/-- Measurability of the finite-time hitting event `{ξ | walkHitFinite x ξ}`. -/
theorem measurableSet_walkHitFinite (x : ℕ) :
    MeasurableSet {ξ : ℕ → ℕ | walkHitFinite x ξ} := by
  have hEq : {ξ : ℕ → ℕ | walkHitFinite x ξ} = (walkHitTime x) ⁻¹' ({⊤}ᶜ : Set ℕ∞) := by
    ext ξ
    simp [walkHitTime_eq_top_iff]
  rw [hEq]
  exact (measurable_walkHitTime x) (measurableSet_singleton ⊤).compl

/-- Product measurability of `walkActive x · k` on `ℕ → ℕ`. -/
@[fun_prop]
theorem measurable_walkActive (x k : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ walkActive x ξ k) := by
  simp_rw [walkActive_def]
  have hset : MeasurableSet {ξ : ℕ → ℕ | (k : ℕ∞) < walkHitTime x ξ} := by
    change MeasurableSet ((walkHitTime x) ⁻¹' {a : ℕ∞ | (k : ℕ∞) < a})
    exact (measurable_walkHitTime x) (MeasurableSet.of_discrete)
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_of_countable Int.toNat).comp (measurable_const.add (measurable_parentWalk k))

private lemma parentWalk_pos_before_min {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {m₀ : ℕ}
    (hm₀_min : ∀ j, 1 ≤ j → j < m₀ → (x : ℤ) + parentWalk ξ j ≠ 0) :
    ∀ j < m₀, 0 < (x : ℤ) + parentWalk ξ j := by
  intro j hj
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hpos_j : 0 < (x : ℤ) + parentWalk ξ j := ih (Nat.lt_of_succ_lt hj)
    have hge : 0 ≤ (x : ℤ) + parentWalk ξ (j + 1) := by
      rw [parentWalk_succ]
      have hξ : (0 : ℤ) ≤ (ξ j : ℤ) := Nat.cast_nonneg _
      linarith
    have hne := hm₀_min (j + 1) (Nat.succ_pos j) hj
    exact lt_of_le_of_ne hge hne.symm

private lemma lampertiClock_add_toNat_le_min {x : ℕ} (hx : 0 < x) {ξ : ℕ → ℕ} {m₀ c : ℕ}
    (hm₀_zero : (x : ℤ) + parentWalk ξ m₀ = 0)
    (hm₀_min : ∀ j, 1 ≤ j → j < m₀ → (x : ℤ) + parentWalk ξ j ≠ 0) (hc : c < m₀) :
    c + ((x : ℤ) + parentWalk ξ c).toNat ≤ m₀ := by
  have hpos_c : 0 < (x : ℤ) + parentWalk ξ c := parentWalk_pos_before_min hx hm₀_min c hc
  set d : ℕ := ((x : ℤ) + parentWalk ξ c).toNat
  have hcoe : (d : ℤ) = (x : ℤ) + parentWalk ξ c := Int.toNat_of_nonneg hpos_c.le
  by_contra! hgt
  have hlt_d : m₀ - c < d := by omega
  have hwalk := parentWalk_ge_sub ξ c (m₀ - c)
  have hsum : c + (m₀ - c) = m₀ := Nat.add_sub_cancel' hc.le
  rw [hsum] at hwalk
  have hpos_m₀ : 0 < (x : ℤ) + parentWalk ξ m₀ := by
    have hcast : ((m₀ - c : ℕ) : ℤ) < (d : ℤ) := Nat.cast_lt.mpr hlt_d
    linarith
  linarith

/-- Pathwise equivalence between finite-time Łukasiewicz hitting and Lamperti extinction for
`0 < x`. -/
theorem walkHitFinite_iff_exists_lampertiProcess_eq_zero {x : ℕ} (hx : 0 < x) (ξ : ℕ → ℕ) :
    walkHitFinite x ξ ↔ ∃ n : ℕ, lampertiProcess ξ x n = 0 := by
  classical
  constructor
  · intro hhit
    obtain ⟨m₀, _, _, hm₀_zero, hm₀_min⟩ :=
      exists_natCast_eq_walkHitTime_of_walkHitFinite hhit
    have hle : ∀ n : ℕ, lampertiClock ξ x n ≤ m₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [lampertiClock_succ]
        rcases eq_or_lt_of_le ih with heq | hlt
        · rw [heq, hm₀_zero]
          simp
        · exact lampertiClock_add_toNat_le_min hx hm₀_zero hm₀_min hlt
    have hstep : ∀ n : ℕ, lampertiClock ξ x n < m₀ → n ≤ lampertiClock ξ x n := by
      intro n hlt
      induction n with
      | zero => simp
      | succ n ih =>
        have hmono : lampertiClock ξ x n ≤ lampertiClock ξ x (n + 1) :=
          lampertiClock_mono ξ x (Nat.le_succ n)
        have hlt_n : lampertiClock ξ x n < m₀ := lt_of_le_of_lt hmono hlt
        have ihn := ih hlt_n
        have hpos_step :
            0 < ((x : ℤ) + parentWalk ξ (lampertiClock ξ x n)).toNat :=
          Int.lt_toNat.mpr (parentWalk_pos_before_min hx hm₀_min _ hlt_n)
        rw [lampertiClock_succ]
        omega
    have hclock : lampertiClock ξ x m₀ = m₀ := by
      by_contra hne
      have hlt : lampertiClock ξ x m₀ < m₀ := lt_of_le_of_ne (hle m₀) hne
      exact absurd (hstep m₀ hlt) (not_le.mpr hlt)
    refine ⟨m₀, ?_⟩
    rw [lampertiProcess_apply, hclock, hm₀_zero]
    rfl
  · intro hex
    let n : ℕ := Nat.find hex
    have hn : lampertiProcess ξ x n = 0 := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [hn0, lampertiProcess_zero] at hn
      exact hx.ne' hn
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hk_ne : lampertiProcess ξ x k ≠ 0 :=
      Nat.find_min hex (lt_of_lt_of_eq (Nat.lt_succ_self k) hk_eq.symm)
    have hk_pos : 0 < lampertiProcess ξ x k := Nat.pos_of_ne_zero hk_ne
    refine ⟨lampertiClock ξ x (k + 1), ?_, ?_⟩
    · rw [lampertiClock_succ, ← lampertiProcess_apply]
      omega
    · rw [← coe_lampertiProcess, ← Nat.succ_eq_add_one, ← hk_eq, hn]
      rfl

/-- Absorption at `0` for `ProbabilityTheory.lampertiProcess`. -/
theorem lampertiProcess_eq_zero_of_le {ξ : ℕ → ℕ} {x m n : ℕ}
    (hm : lampertiProcess ξ x m = 0) (hmn : m ≤ n) : lampertiProcess ξ x n = 0 := by
  induction hmn with
  | refl => exact hm
  | @step k _ ih =>
    rw [Nat.succ_eq_add_one, lampertiProcess_succ, ih, range_zero, sum_empty]

end WalkHittingAndLamperti

/-! ### 2. Prefix-suffix independence and Lamperti transition law -/

section LampertiLaw

/-- Prefix locality of `lampertiClock` and `lampertiProcess`: agreement below `lampertiClock ξ₁ x n`
determines all clock and process values up to generation `n`. -/
theorem lampertiClock_congr_of_lt {ξ₁ ξ₂ : ℕ → ℕ} {x n : ℕ}
    (h : ∀ r < lampertiClock ξ₁ x n, ξ₁ r = ξ₂ r) :
    ∀ k ≤ n, lampertiClock ξ₁ x k = lampertiClock ξ₂ x k ∧
      lampertiProcess ξ₁ x k = lampertiProcess ξ₂ x k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [lampertiClock_zero]
  | succ n ih =>
    have hlt_n : ∀ r < lampertiClock ξ₁ x n, ξ₁ r = ξ₂ r := fun r hr ↦
      h r (lt_of_lt_of_le hr (lampertiClock_mono ξ₁ x (Nat.le_succ n)))
    have ihn := ih hlt_n
    intro k hk
    rcases Nat.le_succ_iff.mp hk with hk_le | rfl
    · exact ihn k hk_le
    · have hclk_n : lampertiClock ξ₁ x n = lampertiClock ξ₂ x n := (ihn n le_rfl).1
      have hproc_n : lampertiProcess ξ₁ x n = lampertiProcess ξ₂ x n := (ihn n le_rfl).2
      have hclk_succ : lampertiClock ξ₁ x (n + 1) = lampertiClock ξ₂ x (n + 1) := by
        rw [lampertiClock_succ, lampertiClock_succ, ← lampertiProcess_apply,
          ← lampertiProcess_apply, hclk_n, hproc_n]
      refine ⟨hclk_succ, ?_⟩
      simp only [lampertiProcess_apply, ← hclk_succ]
      rw [parentWalk_congr_of_lt h]

private noncomputable def patchPrefix (c : ℕ) (η : ↥(Set.Iio c) → ℕ) : ℕ → ℕ :=
  fun r ↦ if hr : r < c then η ⟨r, hr⟩ else 0

private lemma lampertiClock_and_process_eq_preimage (x n c k : ℕ) :
    {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k} =
      (fun ξ : ℕ → ℕ ↦ (Set.Iio c).domRestrict ξ) ⁻¹'
        {η : ↥(Set.Iio c) → ℕ | lampertiClock (patchPrefix c η) x n = c ∧
          lampertiProcess (patchPrefix c η) x n = k} := by
  ext ξ
  simp only [mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨hc, hk⟩
    have hloc : ∀ r < lampertiClock ξ x n,
        ξ r = patchPrefix c ((Set.Iio c).domRestrict ξ) r := by
      intro r hr
      rw [hc] at hr
      simp [patchPrefix, hr, Set.domRestrict_apply]
    have heq := (lampertiClock_congr_of_lt hloc) n le_rfl
    exact ⟨heq.1.symm.trans hc, heq.2.symm.trans hk⟩
  · rintro ⟨hc, hk⟩
    have hloc : ∀ r < lampertiClock (patchPrefix c ((Set.Iio c).domRestrict ξ)) x n,
        patchPrefix c ((Set.Iio c).domRestrict ξ) r = ξ r := by
      intro r hr
      rw [hc] at hr
      simp [patchPrefix, hr, Set.domRestrict_apply]
    have heq := (lampertiClock_congr_of_lt hloc) n le_rfl
    exact ⟨heq.1.symm.trans hc, heq.2.symm.trans hk⟩

private lemma measurableSet_patchPrefix_clock_process (x n c k : ℕ) :
    MeasurableSet {η : ↥(Set.Iio c) → ℕ |
      lampertiClock (patchPrefix c η) x n = c ∧ lampertiProcess (patchPrefix c η) x n = k} := by
  have hpatch : Measurable (patchPrefix c) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    by_cases hr : r < c
    · simp only [patchPrefix, hr, ↓reduceDIte]
      exact measurable_pi_apply (⟨r, hr⟩ : Set.Iio c)
    · simp only [patchPrefix, hr, ↓reduceDIte]
      exact measurable_const
  exact ((measurableSet_eq_fun ((measurable_lampertiClock x n).comp hpatch) measurable_const).inter
    (measurableSet_eq_fun ((measurable_lampertiProcess x n).comp hpatch) measurable_const))

private lemma measure_sum_range_eq_convolutionPower (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (c k s : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)) {ξ : ℕ → ℕ | ∑ r ∈ range k, ξ (c + r) = s} =
      (μ.convolutionPower k) {s} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hi : iIndepFun (fun (i : Fin k) (ξ : ℕ → ℕ) ↦ ξ (c + (i : ℕ))) P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).precomp
      (fun a b hab ↦ Fin.ext (Nat.add_left_cancel hab))
  have hlaw_i : ∀ i : Fin k, HasLaw (fun ξ : ℕ → ℕ ↦ ξ (c + (i : ℕ))) μ P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) (c + (i : ℕ))).hasLaw
  have hlaw_sum : HasLaw (fun ξ : ℕ → ℕ ↦ ∑ i : Fin k, ξ (c + (i : ℕ)))
      (μ.convolutionPower k) P := by
    simpa only [Finset.sum_fn, Fintype.card_fin] using hi.hasLaw_sum_convolutionPower hlaw_i
  have hpre : {ξ : ℕ → ℕ | ∑ r ∈ range k, ξ (c + r) = s} =
      {ξ : ℕ → ℕ | ∑ i : Fin k, ξ (c + (i : ℕ)) = s} := by
    ext ξ
    simp only [mem_ofPred_eq]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ξ (c + r)) k]
  rw [hpre]
  exact hlaw_sum.measure_eq (measurableSet_singleton s)

private lemma measure_clock_process_inter_sum_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x n c k s : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ))
        ({ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k} ∩
          {ξ : ℕ → ℕ | ∑ r ∈ range k, ξ (c + r) = s}) =
      (Measure.infinitePi (fun _ : ℕ ↦ μ))
          {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k} *
        (μ.convolutionPower k) {s} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hind : IndepFun (fun ξ : ℕ → ℕ ↦ (Set.Iio c).domRestrict ξ)
      (fun ξ : ℕ → ℕ ↦ (Set.Ici c).domRestrict ξ) P :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ)
      (Set.Iio_disjoint_Ici le_rfl)
  let S₁ : Set (↥(Set.Iio c) → ℕ) :=
    {η | lampertiClock (patchPrefix c η) x n = c ∧ lampertiProcess (patchPrefix c η) x n = k}
  let S₂ : Set (↥(Set.Ici c) → ℕ) :=
    {ζ | ∑ r ∈ range k, ζ ⟨c + r, Set.mem_Ici.mpr (Nat.le_add_right c r)⟩ = s}
  have hS₁ : MeasurableSet S₁ := measurableSet_patchPrefix_clock_process x n c k
  have hS₂ : MeasurableSet S₂ := measurableSet_eq_fun
    (Finset.measurable_sum (range k) fun r _ ↦ measurable_pi_apply _) measurable_const
  have hpre₁ : {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k} =
      (fun ξ : ℕ → ℕ ↦ (Set.Iio c).domRestrict ξ) ⁻¹' S₁ :=
    lampertiClock_and_process_eq_preimage x n c k
  have hpre₂ : {ξ : ℕ → ℕ | ∑ r ∈ range k, ξ (c + r) = s} =
      (fun ξ : ℕ → ℕ ↦ (Set.Ici c).domRestrict ξ) ⁻¹' S₂ := by
    ext ξ; simp [S₂, Set.domRestrict_apply]
  rw [hpre₁, hpre₂, hind.measure_inter_preimage_eq_mul _ _ hS₁ hS₂, ← hpre₂,
    measure_sum_range_eq_convolutionPower μ c k s]

/-- Law identification for `ProbabilityTheory.lampertiProcess` under `Measure.infinitePi`: at
generation `n`, `lampertiProcess · x n` has law `gwTransitionMeasure μ x n`. -/
theorem hasLaw_lampertiProcess (μ : Measure ℕ) [IsProbabilityMeasure μ] (x n : ℕ) :
    HasLaw (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) (gwTransitionMeasure μ x n)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  refine ⟨(measurable_lampertiProcess x n).aemeasurable, ?_⟩
  induction n with
  | zero =>
    have hconst : (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x 0) = fun _ ↦ x :=
      funext fun ξ ↦ lampertiProcess_zero ξ x
    rw [hconst, Measure.map_const, measure_univ, one_smul, gwTransitionMeasure_zero]
  | succ n ih =>
    refine Measure.ext_of_singleton fun s ↦ ?_
    rw [Measure.map_apply (measurable_lampertiProcess x (n + 1)) (measurableSet_singleton s)]
    let F : ℕ × ℕ → Set (ℕ → ℕ) := fun p ↦
      {ξ : ℕ → ℕ | lampertiClock ξ x n = p.1 ∧ lampertiProcess ξ x n = p.2} ∩
        {ξ : ℕ → ℕ | ∑ r ∈ range p.2, ξ (p.1 + r) = s}
    have hF_meas : ∀ p : ℕ × ℕ, MeasurableSet (F p) := fun p ↦
      ((measurableSet_eq_fun (measurable_lampertiClock x n) measurable_const).inter
        (measurableSet_eq_fun (measurable_lampertiProcess x n) measurable_const)).inter
        (measurableSet_eq_fun (Finset.measurable_sum (range p.2) fun r _ ↦
          measurable_pi_apply (p.1 + r)) measurable_const)
    have hF_disj : Pairwise (Function.onFun Disjoint F) := by
      rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ hne
      refine Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne ?_
      have hc : c₁ = c₂ := h₁.1.1.symm.trans h₂.1.1
      have hk : k₁ = k₂ := h₁.1.2.symm.trans h₂.1.2
      exact Prod.ext hc hk
    have hF_union :
        (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x (n + 1)) ⁻¹' {s} = ⋃ p : ℕ × ℕ, F p := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_iUnion, F, mem_inter_iff,
        mem_ofPred_eq, lampertiProcess_succ]
      constructor
      · intro hs
        exact ⟨⟨lampertiClock ξ x n, lampertiProcess ξ x n⟩, ⟨⟨rfl, rfl⟩, hs⟩⟩
      · rintro ⟨⟨c, k⟩, ⟨hc, hk⟩, hsum⟩
        rw [← hc, ← hk] at hsum
        exact hsum
    rw [hF_union, measure_iUnion hF_disj hF_meas]
    simp_rw [F, measure_clock_process_inter_sum_eq μ x n]
    rw [tsum_prod' (f := fun p : ℕ × ℕ ↦
      P {ξ : ℕ → ℕ | lampertiClock ξ x n = p.1 ∧ lampertiProcess ξ x n = p.2} *
        (μ.convolutionPower p.2) {s})]
    have hswap : (∑' c : ℕ, ∑' k : ℕ,
        P {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k} *
          (μ.convolutionPower k) {s}) =
        ∑' k : ℕ, (∑' c : ℕ,
          P {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k}) *
            (μ.convolutionPower k) {s} := by
      rw [tsum_comm]
      refine tsum_congr fun k ↦ ?_
      rw [ENNReal.tsum_mul_right]
    rw [hswap]
    have hfiber : ∀ k : ℕ,
        (∑' c : ℕ, P {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k}) =
          (gwTransitionMeasure μ x n) {k} := by
      intro k
      let G : ℕ → Set (ℕ → ℕ) := fun c ↦
        {ξ : ℕ → ℕ | lampertiClock ξ x n = c ∧ lampertiProcess ξ x n = k}
      have hG_meas : ∀ c, MeasurableSet (G c) := fun c ↦
        (measurableSet_eq_fun (measurable_lampertiClock x n) measurable_const).inter
          (measurableSet_eq_fun (measurable_lampertiProcess x n) measurable_const)
      have hG_disj : Pairwise (Function.onFun Disjoint G) := fun c₁ c₂ hne ↦
        Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
      have hG_union :
          (⋃ c : ℕ, G c) = (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) ⁻¹' {k} := by
        ext ξ; simp [G]
      rw [← measure_iUnion hG_disj hG_meas, hG_union,
        ← Measure.map_apply (measurable_lampertiProcess x n) (measurableSet_singleton k), ih]
    simp_rw [hfiber]
    rw [gwTransitionMeasure_succ, compoundRandomSumMeasure_apply]

/-- Pushforward of `Measure.infinitePi (fun _ ↦ μ)` under `lampertiProcess · x n`. -/
theorem map_lampertiProcess (μ : Measure ℕ) [IsProbabilityMeasure μ] (x n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) =
      gwTransitionMeasure μ x n :=
  (hasLaw_lampertiProcess μ x n).map_eq

end LampertiLaw

/-! ### 3. Random-walk extinction hitting probability -/

section ExtinctionHitting

/-- On `ℕ`, the singleton mass at `0` of an `x`-fold convolution power is `(ν {0}) ^ x`. -/
theorem convolutionPower_singleton_zero (ν : Measure ℕ) [SFinite ν] (x : ℕ) :
    ν.convolutionPower x {0} = ν {0} ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add (measurableSet_singleton 0)]
    have hpre : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {0} = ({0} : Set ℕ) ×ˢ ({0} : Set ℕ) := by
      ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, ih, pow_succ]

/-- Real probability that `lampertiProcess · x n = 0` under `Measure.infinitePi (fun _ ↦ μ)`. -/
theorem measureReal_lampertiProcess_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (x n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | lampertiProcess ξ x n = 0} =
      ((TauCeti.Probability.pgf id μ)^[n] 0) ^ x := by
  have hlaw := hasLaw_lampertiProcess μ x n
  have h0 : {ξ : ℕ → ℕ | lampertiProcess ξ x n = 0} =
      (fun ξ : ℕ → ℕ ↦ lampertiProcess ξ x n) ⁻¹' {0} := rfl
  rw [Measure.real, h0,
    ← Measure.map_apply (measurable_lampertiProcess x n) (measurableSet_singleton 0),
    hlaw.map_eq, gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure,
    convolutionPower_singleton_zero, ENNReal.toReal_pow, ← Measure.real,
    ← iterate_pgf_zero_eq_gwDescendantMeasure_real_zero]

/-- For `0 < x`, the real probability that the Łukasiewicz walk starting from `x` hits `0` in
finite positive time equals `gwExtinctionProb μ ^ x`. -/
theorem measureReal_walkHitFinite (μ : Measure ℕ) [IsProbabilityMeasure μ] {x : ℕ}
    (hx : 0 < x) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | walkHitFinite x ξ} =
      gwExtinctionProb μ ^ x := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let E : ℕ → Set (ℕ → ℕ) := fun n ↦ {ξ : ℕ → ℕ | lampertiProcess ξ x n = 0}
  have hE_mono : Monotone E := fun m n hmn ξ hξ ↦ lampertiProcess_eq_zero_of_le hξ hmn
  have hE_union : (⋃ n : ℕ, E n) = {ξ : ℕ → ℕ | walkHitFinite x ξ} := by
    ext ξ
    simp only [mem_iUnion, mem_ofPred_eq, E]
    exact (walkHitFinite_iff_exists_lampertiProcess_eq_zero hx ξ).symm
  have hlim_lhs : Tendsto (fun n : ℕ ↦ P.real (E n)) atTop
      (𝓝 (P.real {ξ : ℕ → ℕ | walkHitFinite x ξ})) := by
    have ht := tendsto_measure_iUnion_atTop hE_mono (μ := P)
    rw [hE_union] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ((TauCeti.Probability.pgf id μ)^[n] 0) ^ x) atTop
      (𝓝 (gwExtinctionProb μ ^ x)) :=
    (tendsto_iterate_pgf_zero μ).pow x
  have h_eq : (fun n : ℕ ↦ P.real (E n)) =
      fun n : ℕ ↦ ((TauCeti.Probability.pgf id μ)^[n] 0) ^ x :=
    funext fun n ↦ measureReal_lampertiProcess_eq_zero μ x n
  rw [h_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Extended nonnegative probability that the Łukasiewicz walk starting from `x > 0` hits `0`. -/
theorem measure_walkHitFinite (μ : Measure ℕ) [IsProbabilityMeasure μ] {x : ℕ} (hx : 0 < x) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) {ξ : ℕ → ℕ | walkHitFinite x ξ} =
      ENNReal.ofReal (gwExtinctionProb μ ^ x) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.infinitePi fun _ : ℕ ↦ μ) _),
    ← measureReal_def, measureReal_walkHitFinite μ hx]

/-- Real probability that `walkHitTime x ξ < ⊤` for `0 < x`. -/
theorem measureReal_walkHitTime_lt_top (μ : Measure ℕ) [IsProbabilityMeasure μ] {x : ℕ}
    (hx : 0 < x) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | walkHitTime x ξ < ⊤} =
      gwExtinctionProb μ ^ x := by
  have hEq : {ξ : ℕ → ℕ | walkHitTime x ξ < ⊤} = {ξ : ℕ → ℕ | walkHitFinite x ξ} := by
    ext ξ; simp [walkHitTime_lt_top_iff]
  rw [hEq, measureReal_walkHitFinite μ hx]

/-- When `gwExtinctionProb μ = 1`, almost every walk starting from `x > 0` hits `0` in finite time.
-/
theorem ae_walkHitFinite_of_gwExtinctionProb_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : gwExtinctionProb μ = 1) {x : ℕ} (hx : 0 < x) :
    ∀ᵐ ξ : ℕ → ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ μ), walkHitFinite x ξ := by
  rw [ae_iff]
  have hcompl : {ξ : ℕ → ℕ | ¬ walkHitFinite x ξ} = ({ξ : ℕ → ℕ | walkHitFinite x ξ})ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_walkHitFinite x),
    measure_walkHitFinite μ hx, hq, one_pow, ENNReal.ofReal_one, tsub_self]

/-- When `gwExtinctionProb μ = 1`, `walkHitTime x ξ < ⊤` almost surely for `0 < x`. -/
theorem ae_walkHitTime_lt_top_of_gwExtinctionProb_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq : gwExtinctionProb μ = 1) {x : ℕ} (hx : 0 < x) :
    ∀ᵐ ξ : ℕ → ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ μ), walkHitTime x ξ < ⊤ :=
  (ae_walkHitFinite_of_gwExtinctionProb_eq_one μ hq hx).mono fun _ h ↦
    walkHitTime_lt_top_iff.mpr h

end ExtinctionHitting

/-! ### 4. Prefix-suffix Markov factorization for surviving Łukasiewicz paths -/

section PrefixSuffixMarkov

private noncomputable def patchPrefixWalk (m : ℕ) (η : ↥(Set.Iio m) → ℕ) : ℕ → ℕ :=
  fun r ↦ if hr : r < m then η ⟨r, hr⟩ else 0

private lemma walkActive_eq_s_preimage {x m s : ℕ} (hs : 0 < s) :
    {ξ : ℕ → ℕ | walkActive x ξ m = s} =
      (fun ξ : ℕ → ℕ ↦ (Set.Iio m).domRestrict ξ) ⁻¹'
        {η : ↥(Set.Iio m) → ℕ | walkActive x (patchPrefixWalk m η) m = s} := by
  ext ξ
  simp only [mem_ofPred_eq, Set.mem_preimage, walkActive_def]
  have hcongr : ∀ j ≤ m, parentWalk ξ j =
      parentWalk (patchPrefixWalk m ((Set.Iio m).domRestrict ξ)) j := fun j hj ↦
    parentWalk_congr_of_lt fun r hr ↦ by
      have hrm : r < m := lt_of_lt_of_le hr hj
      simp [patchPrefixWalk, hrm, Set.domRestrict_apply]
  have hlt_iff : (m : ℕ∞) < walkHitTime x ξ ↔
      (m : ℕ∞) < walkHitTime x (patchPrefixWalk m ((Set.Iio m).domRestrict ξ)) := by
    simp only [coe_lt_walkHitTime_iff]
    refine forall₂_congr fun j hj ↦ ?_
    rw [hcongr j (Finset.mem_Icc.mp hj).2]
  by_cases h1 : (m : ℕ∞) < walkHitTime x ξ <;>
    by_cases h2 : (m : ℕ∞) < walkHitTime x (patchPrefixWalk m ((Set.Iio m).domRestrict ξ))
  · simp only [h1, h2, ↓reduceIte, hcongr m le_rfl]
  · exact absurd (hlt_iff.mp h1) h2
  · exact absurd (hlt_iff.mpr h2) h1
  · simp only [h1, h2, ↓reduceIte, eq_comm (a := 0), hs.ne']

private lemma measurableSet_patchPrefixWalk_active (x m s : ℕ) :
    MeasurableSet {η : ↥(Set.Iio m) → ℕ | walkActive x (patchPrefixWalk m η) m = s} := by
  have hpatch : Measurable (patchPrefixWalk m) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    by_cases hr : r < m
    · simp only [patchPrefixWalk, hr, ↓reduceDIte]
      exact measurable_pi_apply (⟨r, hr⟩ : Set.Iio m)
    · simp only [patchPrefixWalk, hr, ↓reduceDIte]
      exact measurable_const
  exact measurableSet_eq_fun ((measurable_walkActive x m).comp hpatch) measurable_const

private lemma walkActive_eq_and_hit_eq_inter {x : ℕ} (hx : 0 < x) (m : ℕ) {s : ℕ} (hs : 0 < s) :
    {ξ : ℕ → ℕ | walkActive x ξ m = s ∧ walkHitFinite x ξ} =
      {ξ : ℕ → ℕ | walkActive x ξ m = s} ∩
        {ξ : ℕ → ℕ | walkHitFinite s (fun j ↦ ξ (m + j))} := by
  ext ξ
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hact, hhit⟩
    have hm : (m : ℕ∞) < walkHitTime x ξ := by
      by_contra hnot
      rw [walkActive_eq_zero_of_walkHitTime_le (not_lt.mp hnot)] at hact
      exact hs.ne' hact.symm
    have hact_eq : ((x : ℤ) + parentWalk ξ m).toNat = s := by
      rwa [walkActive_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)] at hact
    refine ⟨hact, ?_⟩
    rw [← hact_eq]
    exact (walkHitFinite_shift_iff_of_lt hx hm).mp hhit
  · rintro ⟨hact, hshift⟩
    have hm : (m : ℕ∞) < walkHitTime x ξ := by
      by_contra hnot
      rw [walkActive_eq_zero_of_walkHitTime_le (not_lt.mp hnot)] at hact
      exact hs.ne' hact.symm
    have hact_eq : ((x : ℤ) + parentWalk ξ m).toNat = s := by
      rwa [walkActive_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)] at hact
    rw [← hact_eq] at hshift
    exact ⟨hact, (walkHitFinite_shift_iff_of_lt hx hm).mpr hshift⟩

private lemma measurePreserving_shift_infinitePi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℕ) :
    MeasurePreserving (fun (ξ : ℕ → ℕ) (j : ℕ) ↦ ξ (m + j))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) where
  measurable := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (m + j)
  map_eq := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ)
    (fun _ _ h ↦ Nat.add_left_cancel h)

/-- Exact prefix-suffix Markov factorization on the event `{walkActive x ξ m = s}` (`0 < s`). -/
theorem measure_walkActive_eq_and_walkHitFinite (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : ℕ} (hx : 0 < x) (m : ℕ) {s : ℕ} (hs : 0 < s) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) {ξ : ℕ → ℕ | walkActive x ξ m = s ∧ walkHitFinite x ξ} =
      (Measure.infinitePi fun _ : ℕ ↦ μ) {ξ : ℕ → ℕ | walkActive x ξ m = s} *
        ENNReal.ofReal (gwExtinctionProb μ ^ s) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hind : IndepFun (fun ξ : ℕ → ℕ ↦ (Set.Iio m).domRestrict ξ)
      (fun ξ : ℕ → ℕ ↦ (Set.Ici m).domRestrict ξ) P :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ)
      (Set.Iio_disjoint_Ici le_rfl)
  let S₁ : Set (↥(Set.Iio m) → ℕ) :=
    {η | walkActive x (patchPrefixWalk m η) m = s}
  let S₂ : Set (↥(Set.Ici m) → ℕ) :=
    {ζ | walkHitFinite s (fun j ↦ ζ ⟨m + j, Set.mem_Ici.mpr (Nat.le_add_right m j)⟩)}
  have hS₁ : MeasurableSet S₁ := measurableSet_patchPrefixWalk_active x m s
  have hS₂ : MeasurableSet S₂ := by
    have hproj : Measurable (fun (ζ : ↥(Set.Ici m) → ℕ) (j : ℕ) ↦
        ζ ⟨m + j, Set.mem_Ici.mpr (Nat.le_add_right m j)⟩) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    exact hproj (measurableSet_walkHitFinite s)
  have hpre₁ : {ξ : ℕ → ℕ | walkActive x ξ m = s} =
      (fun ξ : ℕ → ℕ ↦ (Set.Iio m).domRestrict ξ) ⁻¹' S₁ :=
    walkActive_eq_s_preimage hs
  have hpre₂ : {ξ : ℕ → ℕ | walkHitFinite s (fun j ↦ ξ (m + j))} =
      (fun ξ : ℕ → ℕ ↦ (Set.Ici m).domRestrict ξ) ⁻¹' S₂ := by
    ext ξ; simp [S₂, Set.domRestrict_apply]
  have hshift_meas : P {ξ : ℕ → ℕ | walkHitFinite s (fun j ↦ ξ (m + j))} =
      P {ξ : ℕ → ℕ | walkHitFinite s ξ} := by
    have hmp := measurePreserving_shift_infinitePi μ m
    have hEq : {ξ : ℕ → ℕ | walkHitFinite s (fun j ↦ ξ (m + j))} =
        (fun ξ j ↦ ξ (m + j)) ⁻¹' {ξ : ℕ → ℕ | walkHitFinite s ξ} := rfl
    rw [hEq, hmp.measure_preimage (measurableSet_walkHitFinite s).nullMeasurableSet]
  rw [walkActive_eq_and_hit_eq_inter hx m hs, hpre₁, hpre₂,
    hind.measure_inter_preimage_eq_mul _ _ hS₁ hS₂, ← hpre₁, ← hpre₂, hshift_meas,
    measure_walkHitFinite μ hs]

/-- Real-valued exact prefix-suffix Markov factorization on `{walkActive x ξ m = s}` (`0 < s`). -/
theorem measureReal_walkActive_eq_and_walkHitFinite (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : ℕ} (hx : 0 < x) (m : ℕ) {s : ℕ} (hs : 0 < s) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ξ : ℕ → ℕ | walkActive x ξ m = s ∧ walkHitFinite x ξ} =
      (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | walkActive x ξ m = s} *
        gwExtinctionProb μ ^ s := by
  have hq : 0 ≤ gwExtinctionProb μ ^ s := pow_nonneg (gwExtinctionProb_mem_Icc μ).1 s
  simp only [Measure.real, measure_walkActive_eq_and_walkHitFinite μ hx m hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq]

private lemma pow_le_rpow_of_lt {q b : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) {s : ℕ}
    (hs : b < (s : ℝ)) : q ^ s ≤ q ^ b := by
  have hs_pos : 0 < s := Nat.cast_pos.mp (lt_of_le_of_lt hb hs)
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · rw [zero_pow hs_pos.ne']
    exact Real.rpow_nonneg le_rfl b
  · rw [← Real.rpow_natCast q s]
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq.2 hs.le

/-- Markov upper bound on the event `{b < walkActive x ξ m ∧ walkHitFinite x ξ}` for `0 ≤ b`. -/
theorem measureReal_walkActive_gt_and_walkHitFinite_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : ℕ} (hx : 0 < x) (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ) ∧ walkHitFinite x ξ} ≤
      gwExtinctionProb μ ^ b *
        (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let I : Type := {s : ℕ // b < (s : ℝ)}
  let A : I → Set (ℕ → ℕ) := fun s ↦
    {ξ : ℕ → ℕ | walkActive x ξ m = (s : ℕ) ∧ walkHitFinite x ξ}
  let B : I → Set (ℕ → ℕ) := fun s ↦ {ξ : ℕ → ℕ | walkActive x ξ m = (s : ℕ)}
  have hA_meas : ∀ s : I, MeasurableSet (A s) := fun s ↦
    (measurableSet_eq_fun (measurable_walkActive x m) measurable_const).inter
      (measurableSet_walkHitFinite x)
  have hB_meas : ∀ s : I, MeasurableSet (B s) := fun s ↦
    measurableSet_eq_fun (measurable_walkActive x m) measurable_const
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun s₁ s₂ hne ↦
    Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne (Subtype.ext (h₁.1.symm.trans h₂.1))
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun s₁ s₂ hne ↦
    Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hA_union : {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ) ∧ walkHitFinite x ξ} =
      ⋃ s : I, A s := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion, A]
    refine ⟨fun ⟨hgt, hhit⟩ ↦ ⟨⟨walkActive x ξ m, hgt⟩, rfl, hhit⟩, ?_⟩
    rintro ⟨⟨s, hs⟩, hact, hhit⟩
    exact ⟨hact ▸ hs, hhit⟩
  have hB_union : {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} = ⋃ s : I, B s := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion, B]
    refine ⟨fun hgt ↦ ⟨⟨walkActive x ξ m, hgt⟩, rfl⟩, ?_⟩
    rintro ⟨⟨s, hs⟩, hact⟩
    exact hact ▸ hs
  have h_enn : P {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ) ∧ walkHitFinite x ξ} ≤
      P {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} * ENNReal.ofReal (gwExtinctionProb μ ^ b) := by
    rw [hA_union, hB_union, measure_iUnion hA_disj hA_meas, measure_iUnion hB_disj hB_meas,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun s ↦ ?_
    have hs_pos : 0 < (s : ℕ) := Nat.cast_pos.mp (lt_of_le_of_lt hb s.2)
    change P (A s) ≤ P (B s) * ENNReal.ofReal (gwExtinctionProb μ ^ b)
    rw [show P (A s) = P (B s) * ENNReal.ofReal (gwExtinctionProb μ ^ (s : ℕ)) from
        measure_walkActive_eq_and_walkHitFinite μ hx m hs_pos]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (pow_le_rpow_of_lt (gwExtinctionProb_mem_Icc μ) hb s.2))
      zero_le
  have hne : P {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} *
      ENNReal.ofReal (gwExtinctionProb μ ^ b) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top
  have hq : 0 ≤ gwExtinctionProb μ ^ b := Real.rpow_nonneg (gwExtinctionProb_mem_Icc μ).1 b
  have hrhs : (P {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} *
      ENNReal.ofReal (gwExtinctionProb μ ^ b)).toReal =
      gwExtinctionProb μ ^ b * P.real {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq, ← Measure.real, mul_comm]
  rw [← hrhs, Measure.real]
  exact ENNReal.toReal_mono hne h_enn

/-- Survival-set variant of `measureReal_walkActive_gt_and_walkHitFinite_le`. -/
theorem measureReal_walkActive_gt_and_walkHitFinite_le_surv (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {x : ℕ} (hx : 0 < x) (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ) ∧ walkHitFinite x ξ} ≤
      gwExtinctionProb μ ^ b *
        (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | (m : ℕ∞) < walkHitTime x ξ} := by
  have hsub : {ξ : ℕ → ℕ | b < (walkActive x ξ m : ℝ)} ⊆
      {ξ : ℕ → ℕ | (m : ℕ∞) < walkHitTime x ξ} := fun ξ hξ ↦ by
    by_contra hnot
    have h0 : walkActive x ξ m = 0 := walkActive_eq_zero_of_walkHitTime_le (not_lt.mp hnot)
    rw [mem_ofPred_eq, h0, Nat.cast_zero] at hξ
    linarith
  have hq : 0 ≤ gwExtinctionProb μ ^ b := Real.rpow_nonneg (gwExtinctionProb_mem_Icc μ).1 b
  exact (measureReal_walkActive_gt_and_walkHitFinite_le μ hx m hb).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hq)

/-- Prefix-suffix Markov bound written directly in terms of `parentWalk` positivity on
`Finset.Icc 1 m`. -/
theorem measureReal_prefix_surv_gt_and_hit_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ξ : ℕ → ℕ | (∀ j ∈ Finset.Icc 1 m, (0 : ℤ) < 1 + parentWalk ξ j) ∧
          b < ((1 : ℤ) + parentWalk ξ m : ℝ) ∧ walkHitFinite 1 ξ} ≤
      gwExtinctionProb μ ^ b *
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ξ : ℕ → ℕ | ∀ j ∈ Finset.Icc 1 m, (0 : ℤ) < 1 + parentWalk ξ j} := by
  have hpos_iff : ∀ ξ : ℕ → ℕ,
      (∀ j ∈ Finset.Icc 1 m, (0 : ℤ) < 1 + parentWalk ξ j) ↔ (m : ℕ∞) < walkHitTime 1 ξ :=
    fun ξ ↦ by
      simpa [Nat.cast_one] using (coe_lt_walkHitTime_iff_pos Nat.one_pos (ξ := ξ) (k := m)).symm
  have hEq1 : {ξ : ℕ → ℕ | (∀ j ∈ Finset.Icc 1 m, (0 : ℤ) < 1 + parentWalk ξ j) ∧
        b < ((1 : ℤ) + parentWalk ξ m : ℝ) ∧ walkHitFinite 1 ξ} =
      {ξ : ℕ → ℕ | b < (walkActive 1 ξ m : ℝ) ∧ walkHitFinite 1 ξ} := by
    ext ξ
    simp only [mem_ofPred_eq, hpos_iff]
    constructor
    · rintro ⟨hm, hgt, hhit⟩
      have hact : (walkActive 1 ξ m : ℝ) = ((1 : ℤ) + parentWalk ξ m : ℝ) := by
        exact_mod_cast coe_walkActive_of_le_walkHitTime Nat.one_pos hm.le
      exact ⟨hact ▸ hgt, hhit⟩
    · rintro ⟨hgt, hhit⟩
      have hm : (m : ℕ∞) < walkHitTime 1 ξ := by
        by_contra hnot
        rw [walkActive_eq_zero_of_walkHitTime_le (not_lt.mp hnot), Nat.cast_zero] at hgt
        linarith
      have hact : (walkActive 1 ξ m : ℝ) = ((1 : ℤ) + parentWalk ξ m : ℝ) := by
        exact_mod_cast coe_walkActive_of_le_walkHitTime Nat.one_pos hm.le
      exact ⟨hm, hact ▸ hgt, hhit⟩
  have hEq2 : {ξ : ℕ → ℕ | ∀ j ∈ Finset.Icc 1 m, (0 : ℤ) < 1 + parentWalk ξ j} =
      {ξ : ℕ → ℕ | (m : ℕ∞) < walkHitTime 1 ξ} := by
    ext ξ
    simp only [mem_ofPred_eq, hpos_iff]
  rw [hEq1, hEq2]
  exact measureReal_walkActive_gt_and_walkHitFinite_le_surv μ Nat.one_pos m hb

/-- Window hitting probability decomposition:
`P(walkHitTime x ξ ≤ Nat.floor r) = P(walkHitFinite x ξ) - P(Nat.floor r < walkHitTime x ξ ∧
walkHitFinite x ξ)`. -/
theorem measureReal_walkHitTime_le_floor_eq_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x : ℕ) (r : ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | walkHitTime x ξ ≤ (Nat.floor r : ℕ∞)} =
      (Measure.infinitePi fun _ : ℕ ↦ μ).real {ξ : ℕ → ℕ | walkHitFinite x ξ} -
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ξ : ℕ → ℕ | (Nat.floor r : ℕ∞) < walkHitTime x ξ ∧ walkHitFinite x ξ} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let A : Set (ℕ → ℕ) := {ξ : ℕ → ℕ | walkHitTime x ξ ≤ (Nat.floor r : ℕ∞)}
  let B : Set (ℕ → ℕ) := {ξ : ℕ → ℕ | (Nat.floor r : ℕ∞) < walkHitTime x ξ ∧ walkHitFinite x ξ}
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {ξ : ℕ → ℕ | (Nat.floor r : ℕ∞) < walkHitTime x ξ} := by
      change MeasurableSet ((walkHitTime x) ⁻¹' {a : ℕ∞ | (Nat.floor r : ℕ∞) < a})
      exact (measurable_walkHitTime x) MeasurableSet.of_discrete
    exact h1.inter (measurableSet_walkHitFinite x)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ξ hA hB ↦ not_le.mpr hB.1 hA
  have hunion : A ∪ B = {ξ : ℕ → ℕ | walkHitFinite x ξ} := by
    ext ξ
    simp only [Set.mem_union, mem_ofPred_eq, A, B, ← walkHitTime_lt_top_iff]
    constructor
    · rintro (hle | ⟨_, hlt⟩)
      · exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)
      · exact hlt
    · intro hlt
      rcases le_or_gt (walkHitTime x ξ) (Nat.floor r : ℕ∞) with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hlt⟩
  have hadd : P.real (A ∪ B) = P.real A + P.real B :=
    measureReal_union hdisj hB_meas
  rw [hunion] at hadd
  linarith

/-- Hitting-window upper bound (`B^+_r = {Nat.floor r < walkHitTime 1 ξ ∧ walkHitFinite 1 ξ}`)
splitting on whether `walkActive 1 ξ (Nat.ceil r)` exceeds threshold `b ≥ 0`. -/
theorem measureReal_hitWindow_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ξ : ℕ → ℕ | (Nat.floor r : ℕ∞) < walkHitTime 1 ξ ∧ walkHitFinite 1 ξ} ≤
      gwExtinctionProb μ ^ b +
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ξ : ℕ → ℕ | ((1 : ℤ) + parentWalk ξ (Nat.ceil r) : ℝ) ≤ b} := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let m : ℕ := Nat.ceil r
  let E₁ : Set (ℕ → ℕ) := {ξ : ℕ → ℕ | b < (walkActive 1 ξ m : ℝ) ∧ walkHitFinite 1 ξ}
  let E₂ : Set (ℕ → ℕ) := {ξ : ℕ → ℕ | ((1 : ℤ) + parentWalk ξ m : ℝ) ≤ b}
  have hsub : {ξ : ℕ → ℕ | (Nat.floor r : ℕ∞) < walkHitTime 1 ξ ∧ walkHitFinite 1 ξ} ⊆
      E₁ ∪ E₂ := by
    rintro ξ ⟨hfloor, hhit⟩
    by_cases hgt : b < (walkActive 1 ξ m : ℝ)
    · exact Or.inl ⟨hgt, hhit⟩
    · refine Or.inr ?_
      have hm : (m : ℕ∞) ≤ walkHitTime 1 ξ := ceil_le_walkHitTime_of_floor_lt hr hfloor
      have hact : (walkActive 1 ξ m : ℝ) = ((1 : ℤ) + parentWalk ξ m : ℝ) := by
        exact_mod_cast coe_walkActive_of_le_walkHitTime Nat.one_pos hm
      change ((1 : ℤ) + parentWalk ξ m : ℝ) ≤ b
      rw [← hact]
      exact not_lt.mp hgt
  have hE₁ : P.real E₁ ≤ gwExtinctionProb μ ^ b := by
    have h1 := measureReal_walkActive_gt_and_walkHitFinite_le μ Nat.one_pos m hb
    have h2 : P.real {ξ : ℕ → ℕ | b < (walkActive 1 ξ m : ℝ)} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hq : 0 ≤ gwExtinctionProb μ ^ b := Real.rpow_nonneg (gwExtinctionProb_mem_Icc μ).1 b
    exact h1.trans (mul_le_of_le_one_right hq h2)
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le E₁ E₂).trans (add_le_add hE₁ le_rfl))

end PrefixSuffixMarkov

end Papers.arxiv_2210_04968
