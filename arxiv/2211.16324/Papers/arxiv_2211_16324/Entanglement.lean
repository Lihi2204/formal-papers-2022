module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Loris Perez, Sylvie
   Tissot, Lou Vettier, "QuBOBS, interactive objects and a visual representation to explain
   quantum computing", arXiv:2211.16324, https://arxiv.org/abs/2211.16324. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2211_16324.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement, Partial Measurements, and the `n ≥ 3` Disk Impossibility Theorem

Formalizes Section 2.2 (`main.tex:776-876`) and the two-qubit angle reconstruction formula of
Section 2.5 (`main.tex:1016-1025`) from `arXiv:2211.16324`:

## Main definitions

* `Papers.arxiv_2211_16324.angleDisk₁` and `Papers.arxiv_2211_16324.angleDisk₂`: the
  synchronized pair of contiguous two-color circular disks parametrized by `(P, P', θ)`
  (Section 2.2.1 & Section 2.5, `main.tex:807-810, 1019-1025`).
* `Papers.arxiv_2211_16324.stateOfAngle`: the two-qubit pure state reconstructed from
  `(P, Q) θ (P', Q')` (`main.tex:1023-1025`).
* `Papers.arxiv_2211_16324.uniformSuperposition`: the `n`-qubit uniform superposition
  `|+⟩^{⊗ n}` with all `2^n` computational-basis outcomes having probability `2⁻ⁿ`.

## Main results

* `syncProb₂_angleDisks`: exact joint probabilities `(θ, P - θ, 1 - P - P' + θ, P' - θ)`
  for synchronized two-color disks under Fréchet–Hoeffding bounds (`main.tex:1019-1025`).
* `exists_two_colorDisks_of_twoQubit`: every two-qubit pure state (with arbitrary complex
  amplitudes) has its exact joint measurement distribution and both single-qubit marginals
  realized by two synchronized contiguous two-color disks (Section 2.2.1, `main.tex:796-811`).
* `separable_syncProb₂_eq_measure` and `ketPlus_prod_perpendicular`: separable states are
  realized with `θ = P · P'`; in particular `|+⟩ ⊗ |+⟩` uses perpendicular disks (`θ = 1/4`)
  (Section 2.2.1, `main.tex:832-839`).
* `twoQubit_partialMeasure_conditional`: conditioning the synchronized observation window on
  the first disk's color matches projective partial measurement and state renormalization
  `Cslib.Quantum.postMeasure` (Section 2.2.2, `main.tex:847-876`).
* `card_syncOutcome_image_le` and `not_exists_colorDisks_uniformSuperposition`: for every
  `n ≥ 1`, `n` contiguous two-color disks produce at most `2n` distinct joint outcomes on
  `[0, 1)`, so for all `n ≥ 3` (`2n < 2ⁿ`) arbitrary `n`-qubit states (in particular
  `uniformSuperposition n`) cannot be represented by `n` two-slice disks (Section 2.2.1,
  `main.tex:841-842`).
-/

public section

namespace Papers.arxiv_2211_16324

open Cslib.Quantum MeasureTheory Set
open scoped ENNReal

/-! ### Synchronized two-qubit disks and angle reconstruction (Sections 2.2.1 & 2.5) -/

/-- The first qubit's disk in the canonical synchronized representation: blue (`|0⟩`) starting
at the top (`0`) going clockwise for fraction `P` (Section 2.2.1, `main.tex:807`). -/
def angleDisk₁ (P : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) : ColorDisk where
  blueStart := 0
  blueFrac := P
  blueStart_nonneg := le_rfl
  blueStart_lt_one := zero_lt_one
  blueFrac_nonneg := hP0
  blueFrac_le_one := hP1

/-- The second qubit's disk in the canonical synchronized representation: orange (`|1⟩`)
starting at angle `θ · 2π` going clockwise for fraction `1 - P'`, and blue (`|0⟩`) occupying
the complementary contiguous arc of fraction `P'` (Section 2.2.1, `main.tex:808`; Section 2.5,
`main.tex:1019-1020`). -/
noncomputable def angleDisk₂ (P' θ : ℝ) (hP'0 : 0 ≤ P') (hP'1 : P' ≤ 1) (hθ0 : 0 ≤ θ) :
    ColorDisk where
  blueStart := if θ + (1 - P') < 1 then θ + (1 - P') else 0
  blueFrac := P'
  blueStart_nonneg := by
    split_ifs <;> linarith
  blueStart_lt_one := by
    split_ifs with h
    · exact h
    · exact zero_lt_one
  blueFrac_nonneg := hP'0
  blueFrac_le_one := hP'1

/-- The blue arc of `angleDisk₁` is `[0, P)`. -/
theorem angleDisk₁_blueSet (P : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    (angleDisk₁ P hP0 hP1).blueSet = Ico 0 P := by
  have h := (angleDisk₁ P hP0 hP1).blueSet_of_add_le_one (by simpa [angleDisk₁] using hP1)
  simpa [angleDisk₁] using h

/-- The orange arc of `angleDisk₁` is `[P, 1)`. -/
theorem angleDisk₁_orangeSet (P : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) :
    (angleDisk₁ P hP0 hP1).orangeSet = Ico P 1 := by
  have h := (angleDisk₁ P hP0 hP1).orangeSet_of_add_le_one (by simpa [angleDisk₁] using hP1)
  simpa [angleDisk₁] using h

/-- The orange arc of `angleDisk₂` is `[θ, θ + (1 - P'))`. -/
theorem angleDisk₂_orangeSet (P' θ : ℝ) (hP'0 : 0 ≤ P') (hP'1 : P' ≤ 1) (hθ0 : 0 ≤ θ)
    (hθP' : θ ≤ P') :
    (angleDisk₂ P' θ hP'0 hP'1 hθ0).orangeSet = Ico θ (θ + (1 - P')) := by
  by_cases hlt : θ + (1 - P') < 1
  · have hsum : 1 ≤ (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueStart +
        (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueFrac := by
      simp only [angleDisk₂, ite_eq_left hlt]
      linarith
    rw [(angleDisk₂ P' θ hP'0 hP'1 hθ0).orangeSet_of_one_le_add hsum]
    simp only [angleDisk₂, ite_eq_left hlt]
    congr 1
    ring
  · have hθeq : θ = P' := by linarith
    have hsum : (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueStart +
        (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueFrac ≤ 1 := by
      simp only [angleDisk₂, ite_eq_right hlt]
      linarith
    rw [(angleDisk₂ P' θ hP'0 hP'1 hθ0).orangeSet_of_add_le_one hsum]
    simp only [angleDisk₂, ite_eq_right hlt, Ico_self, empty_union, zero_add]
    congr 1 <;> linarith

/-- The blue arc of `angleDisk₂` is `[0, θ) ∪ [θ + (1 - P'), 1)`. -/
theorem angleDisk₂_blueSet (P' θ : ℝ) (hP'0 : 0 ≤ P') (hP'1 : P' ≤ 1) (hθ0 : 0 ≤ θ)
    (hθP' : θ ≤ P') :
    (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueSet = Ico 0 θ ∪ Ico (θ + (1 - P')) 1 := by
  by_cases hlt : θ + (1 - P') < 1
  · rcases hθ0.eq_or_lt with rfl | hθpos
    · have hlt' : 1 - P' < 1 := by linarith
      have hsum : (angleDisk₂ P' 0 hP'0 hP'1 le_rfl).blueStart +
          (angleDisk₂ P' 0 hP'0 hP'1 le_rfl).blueFrac ≤ 1 := by
        simp only [angleDisk₂, zero_add, ite_eq_left hlt']
        linarith
      rw [(angleDisk₂ P' 0 hP'0 hP'1 le_rfl).blueSet_of_add_le_one hsum]
      simp only [angleDisk₂, zero_add, ite_eq_left hlt', Ico_self, empty_union]
      congr 1
      ring
    · have hsum : 1 < (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueStart +
          (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueFrac := by
        simp only [angleDisk₂, ite_eq_left hlt]
        linarith
      rw [(angleDisk₂ P' θ hP'0 hP'1 hθ0).blueSet_of_one_lt_add hsum]
      simp only [angleDisk₂, ite_eq_left hlt]
      congr 1
      congr 1
      ring
  · have hθeq : θ = P' := by linarith
    have hsum : (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueStart +
        (angleDisk₂ P' θ hP'0 hP'1 hθ0).blueFrac ≤ 1 := by
      simp only [angleDisk₂, ite_eq_right hlt]
      linarith
    rw [(angleDisk₂ P' θ hP'0 hP'1 hθ0).blueSet_of_add_le_one hsum]
    simp only [angleDisk₂, ite_eq_right hlt, zero_add]
    have h1 : θ + (1 - P') = 1 := by linarith
    rw [h1, Ico_self, union_empty, hθeq]

/-- Exact joint outcome probabilities of the synchronized disk pair `(angleDisk₁, angleDisk₂)`
under the Fréchet–Hoeffding inequalities `max(0, P + P' - 1) ≤ θ ≤ min(P, P')`
(Section 2.2.1, `main.tex:807-810`; Section 2.5, `main.tex:1019-1025`). -/
theorem syncProb₂_angleDisks {P P' θ : ℝ} (hθ0 : 0 ≤ θ) (hθP : θ ≤ P) (hθP' : θ ≤ P')
    (hFH : P + P' - 1 ≤ θ) :
    let hP0 : 0 ≤ P := le_trans hθ0 hθP
    let hP1 : P ≤ 1 := by linarith
    let hP'0 : 0 ≤ P' := le_trans hθ0 hθP'
    let hP'1 : P' ≤ 1 := by linarith
    let d₁ := angleDisk₁ P hP0 hP1
    let d₂ := angleDisk₂ P' θ hP'0 hP'1 hθ0
    syncProb₂ d₁ d₂ (false, false) = ENNReal.ofReal θ ∧
      syncProb₂ d₁ d₂ (false, true) = ENNReal.ofReal (P - θ) ∧
      syncProb₂ d₁ d₂ (true, true) = ENNReal.ofReal (1 - P - P' + θ) ∧
      syncProb₂ d₁ d₂ (true, false) = ENNReal.ofReal (P' - θ) := by
  intro hP0 hP1 hP'0 hP'1 d₁ d₂
  have hb₁ : d₁.blueSet = Ico 0 P := angleDisk₁_blueSet P hP0 hP1
  have ho₁ : d₁.orangeSet = Ico P 1 := angleDisk₁_orangeSet P hP0 hP1
  have hb₂ : d₂.blueSet = Ico 0 θ ∪ Ico (θ + (1 - P')) 1 :=
    angleDisk₂_blueSet P' θ hP'0 hP'1 hθ0 hθP'
  have ho₂ : d₂.orangeSet = Ico θ (θ + (1 - P')) :=
    angleDisk₂_orangeSet P' θ hP'0 hP'1 hθ0 hθP'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [syncProb₂_eq_volume_inter, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, hb₁, hb₂, inter_union_distrib_left, Ico_inter_Ico,
      Ico_inter_Ico, max_self, min_eq_right hθP]
    have hempty : Ico (max (0 : ℝ) (θ + (1 - P'))) (min P 1) = ∅ :=
      Ico_eq_empty (by
        rw [not_lt]
        exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _)))
    rw [hempty, union_empty, Real.volume_Ico, sub_zero]
  · rw [syncProb₂_eq_volume_inter, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, hb₁, ho₂,
      Ico_inter_Ico, max_eq_right hθ0, min_eq_left (by linarith), Real.volume_Ico]
  · rw [syncProb₂_eq_volume_inter, ite_eq_left rfl, ite_eq_left rfl, ho₁, ho₂,
      Ico_inter_Ico, max_eq_left hθP, min_eq_right (by linarith), Real.volume_Ico]
    congr 1
    ring
  · rw [syncProb₂_eq_volume_inter, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ho₁, hb₂,
      inter_union_distrib_left, Ico_inter_Ico, Ico_inter_Ico]
    have hempty : Ico (max P (0 : ℝ)) (min 1 θ) = ∅ :=
      Ico_eq_empty (by
        rw [not_lt]
        exact le_trans (min_le_right _ _) (le_trans hθP (le_max_left _ _)))
    rw [hempty, empty_union, max_eq_right (by linarith), min_self, Real.volume_Ico]
    congr 1
    ring

/-- The two-qubit pure state reconstructed from the angle representation `(P, Q) θ (P', Q')`
ignoring relative phases (Section 2.5, `main.tex:1023-1025`):
`|ψ⟩ = √θ |00⟩ + √(P - θ) |01⟩ + √(1 - P - P' + θ) |11⟩ + √(P' - θ) |10⟩`. -/
noncomputable def stateOfAngle (P P' θ : ℝ) : EuclideanSpace ℂ (Bool × Bool) :=
  realTwoQubit (Real.sqrt θ) (Real.sqrt (P - θ)) (Real.sqrt (1 - P - P' + θ)) (Real.sqrt (P' - θ))

/-- `stateOfAngle P P' θ` has unit norm under the Fréchet–Hoeffding inequalities. -/
theorem norm_stateOfAngle {P P' θ : ℝ} (hθ0 : 0 ≤ θ) (hθP : θ ≤ P) (hθP' : θ ≤ P')
    (hFH : P + P' - 1 ≤ θ) : ‖stateOfAngle P P' θ‖ = 1 := by
  rw [stateOfAngle, norm_realTwoQubit_eq_one_iff,
    Real.sq_sqrt hθ0, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith)]
  ring

/-- The angle representation `(P, Q) θ (P', Q')` reproduces the exact Born-rule joint
distribution of `stateOfAngle P P' θ` (Section 2.5, `main.tex:1019-1025`). -/
theorem syncProb₂_angleDisks_eq_measure_stateOfAngle {P P' θ : ℝ} (hθ0 : 0 ≤ θ) (hθP : θ ≤ P)
    (hθP' : θ ≤ P') (hFH : P + P' - 1 ≤ θ) (p : Bool × Bool) :
    syncProb₂ (angleDisk₁ P (le_trans hθ0 hθP) (by linarith))
      (angleDisk₂ P' θ (le_trans hθ0 hθP') (by linarith) hθ0) p =
      measure (stateOfAngle P P' θ) (norm_stateOfAngle hθ0 hθP hθP' hFH) p := by
  obtain ⟨h00, h01, h11, h10⟩ := syncProb₂_angleDisks hθ0 hθP hθP' hFH
  rcases p with ⟨a, b⟩
  cases a <;> cases b
  · rw [h00, measure_apply, stateOfAngle, realTwoQubit_apply_ff, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hθ0]
  · rw [h01, measure_apply, stateOfAngle, realTwoQubit_apply_ft, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  · rw [h10, measure_apply, stateOfAngle, realTwoQubit_apply_tf, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  · rw [h11, measure_apply, stateOfAngle, realTwoQubit_apply_tt, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]

private theorem norm_sq_twoQubit_sum (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    ‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2 +
      ‖ψ.ofLp (true, true)‖ ^ 2 + ‖ψ.ofLp (true, false)‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Canonical first-qubit disk extracted from an arbitrary unit-norm two-qubit pure state `ψ`
(Section 2.2.1, `main.tex:796-810`). -/
noncomputable def twoQubitDisk₁ (ψ : EuclideanSpace ℂ (Bool × Bool)) (hψ : ‖ψ‖ = 1) : ColorDisk :=
  angleDisk₁ (‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2)
    (by positivity)
    (by
      have hsum := norm_sq_twoQubit_sum ψ
      rw [hψ, one_pow] at hsum
      have h1 : 0 ≤ ‖ψ.ofLp (true, true)‖ ^ 2 := by positivity
      have h2 : 0 ≤ ‖ψ.ofLp (true, false)‖ ^ 2 := by positivity
      linarith)

/-- Canonical second-qubit disk extracted from an arbitrary unit-norm two-qubit pure state `ψ`
(Section 2.2.1, `main.tex:796-810`). -/
noncomputable def twoQubitDisk₂ (ψ : EuclideanSpace ℂ (Bool × Bool)) (hψ : ‖ψ‖ = 1) : ColorDisk :=
  angleDisk₂ (‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (true, false)‖ ^ 2)
    (‖ψ.ofLp (false, false)‖ ^ 2)
    (by positivity)
    (by
      have hsum := norm_sq_twoQubit_sum ψ
      rw [hψ, one_pow] at hsum
      have h1 : 0 ≤ ‖ψ.ofLp (false, true)‖ ^ 2 := by positivity
      have h2 : 0 ≤ ‖ψ.ofLp (true, true)‖ ^ 2 := by positivity
      linarith)
    (by positivity)

/-- Key observation of Section 2.2.1 (`main.tex:804-810`): the canonical synchronized disk pair
`(twoQubitDisk₁ ψ hψ, twoQubitDisk₂ ψ hψ)` reproduces the exact joint standard-basis
measurement probability `Cslib.Quantum.measure ψ hψ p` for every `p : Bool × Bool`. -/
theorem syncProb₂_twoQubitDisks_eq_measure (ψ : EuclideanSpace ℂ (Bool × Bool)) (hψ : ‖ψ‖ = 1)
    (p : Bool × Bool) :
    syncProb₂ (twoQubitDisk₁ ψ hψ) (twoQubitDisk₂ ψ hψ) p = measure ψ hψ p := by
  have hsum := norm_sq_twoQubit_sum ψ
  rw [hψ, one_pow] at hsum
  have h00 : 0 ≤ ‖ψ.ofLp (false, false)‖ ^ 2 := by positivity
  have h01 : 0 ≤ ‖ψ.ofLp (false, true)‖ ^ 2 := by positivity
  have h11 : 0 ≤ ‖ψ.ofLp (true, true)‖ ^ 2 := by positivity
  have h10 : 0 ≤ ‖ψ.ofLp (true, false)‖ ^ 2 := by positivity
  obtain ⟨e00, e01, e11, e10⟩ := syncProb₂_angleDisks
    (P := ‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2)
    (P' := ‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (true, false)‖ ^ 2)
    (θ := ‖ψ.ofLp (false, false)‖ ^ 2)
    h00 (by linarith) (by linarith) (by linarith)
  rcases p with ⟨a, b⟩
  cases a <;> cases b
  · rw [twoQubitDisk₁, twoQubitDisk₂, e00, measure_apply]
  · rw [twoQubitDisk₁, twoQubitDisk₂, e01, measure_apply]
    congr 1
    ring
  · rw [twoQubitDisk₁, twoQubitDisk₂, e10, measure_apply]
    congr 1
    ring
  · rw [twoQubitDisk₁, twoQubitDisk₂, e11, measure_apply]
    congr 1
    linarith

/-- Two-qubit disk universality theorem (Section 2.2.1, `main.tex:796-811`): for every
unit-norm two-qubit pure state `ψ` (with arbitrary complex amplitudes), there exist two
contiguous two-color circular disks realizing both its exact joint measurement distribution
and both single-qubit marginal distributions. -/
theorem exists_two_colorDisks_of_twoQubit (ψ : EuclideanSpace ℂ (Bool × Bool)) (hψ : ‖ψ‖ = 1) :
    ∃ d₁ d₂ : ColorDisk,
      (∀ p : Bool × Bool, syncProb₂ d₁ d₂ p = measure ψ hψ p) ∧
      volume d₁.blueSet = (measure ψ hψ).map Prod.fst false ∧
      volume d₁.orangeSet = (measure ψ hψ).map Prod.fst true ∧
      volume d₂.blueSet = (measure ψ hψ).map Prod.snd false ∧
      volume d₂.orangeSet = (measure ψ hψ).map Prod.snd true := by
  refine ⟨twoQubitDisk₁ ψ hψ, twoQubitDisk₂ ψ hψ,
    syncProb₂_twoQubitDisks_eq_measure ψ hψ, ?_, ?_, ?_, ?_⟩
  · rw [ColorDisk.volume_blueSet, twoQubitDisk₁, angleDisk₁]
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      measure_apply, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  · rw [ColorDisk.volume_orangeSet, twoQubitDisk₁, angleDisk₁]
    have hsum := norm_sq_twoQubit_sum ψ
    rw [hψ, one_pow] at hsum
    have heq : 1 - (‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2) =
        ‖ψ.ofLp (true, true)‖ ^ 2 + ‖ψ.ofLp (true, false)‖ ^ 2 := by linarith
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      measure_apply, Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [heq, ENNReal.ofReal_add (by positivity) (by positivity)]
  · rw [ColorDisk.volume_blueSet, twoQubitDisk₂, angleDisk₂]
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      measure_apply, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  · rw [ColorDisk.volume_orangeSet, twoQubitDisk₂, angleDisk₂]
    have hsum := norm_sq_twoQubit_sum ψ
    rw [hψ, one_pow] at hsum
    have heq : 1 - (‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (true, false)‖ ^ 2) =
        ‖ψ.ofLp (true, true)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2 := by linarith
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      measure_apply, Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [heq, ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### Separable states and concrete Section 2.2.1 examples -/

/-- Separable states are realized by synchronized disks with angle offset `θ = P · P'`
(Section 2.2.1, `main.tex:832-839`). -/
theorem separable_twoQubitDisks (ψ₁ ψ₂ : EuclideanSpace ℂ Bool) (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    let hprod : ‖prodState ψ₁ ψ₂‖ = 1 := by rw [norm_prodState, h₁, h₂, mul_one]
    (twoQubitDisk₁ (prodState ψ₁ ψ₂) hprod).blueFrac = ‖ψ₁.ofLp false‖ ^ 2 ∧
      (twoQubitDisk₂ (prodState ψ₁ ψ₂) hprod).blueFrac = ‖ψ₂.ofLp false‖ ^ 2 ∧
      ‖(prodState ψ₁ ψ₂).ofLp (false, false)‖ ^ 2 =
        ‖ψ₁.ofLp false‖ ^ 2 * ‖ψ₂.ofLp false‖ ^ 2 := by
  have h1sq : ‖ψ₁.ofLp false‖ ^ 2 + ‖ψ₁.ofLp true‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ₁
    rw [h₁, one_pow, Fintype.sum_bool] at h
    linarith
  have h2sq : ‖ψ₂.ofLp false‖ ^ 2 + ‖ψ₂.ofLp true‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ₂
    rw [h₂, one_pow, Fintype.sum_bool] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [twoQubitDisk₁, angleDisk₁, prodState_apply, norm_mul, mul_pow]
    calc
      ‖ψ₁.ofLp false‖ ^ 2 * ‖ψ₂.ofLp false‖ ^ 2 + ‖ψ₁.ofLp false‖ ^ 2 * ‖ψ₂.ofLp true‖ ^ 2
        = ‖ψ₁.ofLp false‖ ^ 2 * (‖ψ₂.ofLp false‖ ^ 2 + ‖ψ₂.ofLp true‖ ^ 2) := by ring
      _ = ‖ψ₁.ofLp false‖ ^ 2 := by rw [h2sq, mul_one]
  · simp only [twoQubitDisk₂, angleDisk₂, prodState_apply, norm_mul, mul_pow]
    calc
      ‖ψ₁.ofLp false‖ ^ 2 * ‖ψ₂.ofLp false‖ ^ 2 + ‖ψ₁.ofLp true‖ ^ 2 * ‖ψ₂.ofLp false‖ ^ 2
        = (‖ψ₁.ofLp false‖ ^ 2 + ‖ψ₁.ofLp true‖ ^ 2) * ‖ψ₂.ofLp false‖ ^ 2 := by ring
      _ = ‖ψ₂.ofLp false‖ ^ 2 := by rw [h1sq, one_mul]
  · simp only [prodState_apply, norm_mul, mul_pow]

/-- Section 2.2.1 example (`main.tex:833-839`): the separable state `|+⟩ ⊗ |+⟩` is represented
by two half-blue, half-orange disks placed perpendicularly (`θ = 1/4`, i.e., a quarter turn
`π/2`). -/
theorem ketPlus_prod_perpendicular :
    let ketPlus := realQubit (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    let hPlus : ‖ketPlus‖ = 1 := by
      rw [norm_realQubit_eq_one_iff, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    let hprod : ‖prodState ketPlus ketPlus‖ = 1 := by
      rw [norm_prodState, hPlus, mul_one]
    (twoQubitDisk₁ (prodState ketPlus ketPlus) hprod).blueFrac = 1 / 2 ∧
      (twoQubitDisk₂ (prodState ketPlus ketPlus) hprod).blueFrac = 1 / 2 ∧
      (twoQubitDisk₂ (prodState ketPlus ketPlus) hprod).blueStart = 3 / 4 ∧
      ∀ p : Bool × Bool,
        syncProb₂ (twoQubitDisk₁ (prodState ketPlus ketPlus) hprod)
          (twoQubitDisk₂ (prodState ketPlus ketPlus) hprod) p = ENNReal.ofReal (1 / 4) := by
  intro ketPlus hPlus hprod
  have hnorm_half : ‖ketPlus.ofLp false‖ ^ 2 = 1 / 2 := by
    simp only [ketPlus, realQubit_apply_false, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hd1, hd2, hθ⟩ := separable_twoQubitDisks ketPlus ketPlus hPlus hPlus
  refine ⟨by rw [hd1, hnorm_half], by rw [hd2, hnorm_half], ?_, ?_⟩
  · simp only [twoQubitDisk₂, angleDisk₂]
    have h00 : ‖(prodState ketPlus ketPlus).ofLp (false, false)‖ ^ 2 = 1 / 4 := by
      rw [hθ, hnorm_half]
      norm_num
    have hP' : ‖(prodState ketPlus ketPlus).ofLp (false, false)‖ ^ 2 +
        ‖(prodState ketPlus ketPlus).ofLp (true, false)‖ ^ 2 = 1 / 2 := by
      simpa [twoQubitDisk₂, angleDisk₂, hnorm_half] using hd2
    rw [hP', h00]
    norm_num
  · intro p
    rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply, prodState_apply, norm_mul, mul_pow]
    have hval : ∀ b : Bool, ‖ketPlus.ofLp b‖ ^ 2 = 1 / 2 := by
      intro b
      cases b <;>
        simp [ketPlus, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hval p.1, hval p.2]
    norm_num

/-- Figure 3 (`fig:diagrams`, `main.tex:820-829`) witness: the entangled state
`(1/√3)|00⟩ + (1/√6)|01⟩ + (1/√3)|11⟩ + (1/√6)|10⟩` has marginals `1/2, 1/2` and angle
offset `θ = 1/3`. -/
theorem fig_diagrams_entangled_example :
    let ψ := realTwoQubit (1 / Real.sqrt 3) (1 / Real.sqrt 6) (1 / Real.sqrt 3) (1 / Real.sqrt 6)
    let hψ : ‖ψ‖ = 1 := by
      rw [norm_realTwoQubit_eq_one_iff]
      simp only [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    (twoQubitDisk₁ ψ hψ).blueFrac = 1 / 2 ∧
      (twoQubitDisk₂ ψ hψ).blueFrac = 1 / 2 ∧
      syncProb₂ (twoQubitDisk₁ ψ hψ) (twoQubitDisk₂ ψ hψ) (false, false) =
        ENNReal.ofReal (1 / 3) ∧
      syncProb₂ (twoQubitDisk₁ ψ hψ) (twoQubitDisk₂ ψ hψ) (false, true) =
        ENNReal.ofReal (1 / 6) ∧
      syncProb₂ (twoQubitDisk₁ ψ hψ) (twoQubitDisk₂ ψ hψ) (true, true) =
        ENNReal.ofReal (1 / 3) ∧
      syncProb₂ (twoQubitDisk₁ ψ hψ) (twoQubitDisk₂ ψ hψ) (true, false) =
        ENNReal.ofReal (1 / 6) := by
  intro ψ hψ
  have h3 : ‖((1 / Real.sqrt 3 : ℝ) : ℂ)‖ ^ 2 = 1 / 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h6 : ‖((1 / Real.sqrt 6 : ℝ) : ℂ)‖ ^ 2 = 1 / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [twoQubitDisk₁, angleDisk₁, ψ, realTwoQubit_apply_ff, realTwoQubit_apply_ft, h3, h6]
    norm_num
  · simp only [twoQubitDisk₂, angleDisk₂, ψ, realTwoQubit_apply_ff, realTwoQubit_apply_tf, h3, h6]
    norm_num
  · rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply, realTwoQubit_apply_ff, h3]
  · rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply, realTwoQubit_apply_ft, h6]
  · rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply, realTwoQubit_apply_tt, h3]
  · rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply, realTwoQubit_apply_tf, h6]

/-! ### Partial measurements and conditional residual states (Section 2.2.2) -/

/-- Section 2.2.2 (`main.tex:847-862`): conditioning the synchronized observation window on
observing color `b₁` on the first disk produces the exact Born-rule probabilities of the
renormalized post-measurement state `Cslib.Quantum.postMeasure b₁ ψ` on the second qubit. -/
theorem twoQubit_partialMeasure_conditional (ψ : EuclideanSpace ℂ (Bool × Bool)) (hψ : ‖ψ‖ = 1)
    (b₁ b₂ : Bool) (h : condState b₁ ψ ≠ 0) :
    let d₁ := twoQubitDisk₁ ψ hψ
    let d₂ := twoQubitDisk₂ ψ hψ
    syncProb₂ d₁ d₂ (b₁, b₂) / volume {t ∈ Ico (0 : ℝ) 1 | d₁.color t = b₁} =
      measure (postMeasure b₁ ψ) (norm_postMeasure b₁ ψ h) b₂ := by
  intro d₁ d₂
  have hnum : syncProb₂ d₁ d₂ (b₁, b₂) = ENNReal.ofReal (‖ψ.ofLp (b₁, b₂)‖ ^ 2) := by
    rw [syncProb₂_twoQubitDisks_eq_measure, measure_apply]
  have hden : volume {t ∈ Ico (0 : ℝ) 1 | d₁.color t = b₁} =
      ENNReal.ofReal (‖condState b₁ ψ‖ ^ 2) := by
    have hcs : ∀ b : Bool, ‖condState b ψ‖ ^ 2 =
        ‖ψ.ofLp (b, false)‖ ^ 2 + ‖ψ.ofLp (b, true)‖ ^ 2 := by
      intro b
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [condState_apply]
      ring
    cases b₁
    · have hset : {t ∈ Ico (0 : ℝ) 1 | d₁.color t = false} = d₁.blueSet := by
        ext t
        simp [ColorDisk.mem_blueSet_iff]
      rw [hset, ColorDisk.volume_blueSet, hcs false]
      rfl
    · have hset : {t ∈ Ico (0 : ℝ) 1 | d₁.color t = true} = d₁.orangeSet := by
        ext t
        simp [ColorDisk.mem_orangeSet_iff]
      have hsum := norm_sq_twoQubit_sum ψ
      rw [hψ, one_pow] at hsum
      rw [hset, ColorDisk.volume_orangeSet, hcs true]
      congr 1
      change 1 - (‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2) =
        ‖ψ.ofLp (true, false)‖ ^ 2 + ‖ψ.ofLp (true, true)‖ ^ 2
      linarith
  have hpos : 0 < ‖condState b₁ ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hpos, measure_apply, postMeasure_def]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, condState_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), mul_pow,
    inv_pow, div_eq_inv_mul]

/-- Figure 5 (`fig:measure`, `main.tex:864-876`) witness: for the two-qubit state with weights
`(1/10, 3/10, 2/10, 4/10)`, measuring the first qubit yields `0` with probability `2/5` and
residual probabilities `(1/4, 3/4)`, and `1` with probability `3/5` and residual probabilities
`(2/3, 1/3)`. -/
theorem fig_measure_partial_example :
    let ψ := realTwoQubit (Real.sqrt (1 / 10)) (Real.sqrt (3 / 10))
      (Real.sqrt (2 / 10)) (Real.sqrt (4 / 10))
    let hψ : ‖ψ‖ = 1 := by
      rw [norm_realTwoQubit_eq_one_iff,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    let h0 : condState false ψ ≠ 0 := by
      intro heq
      have := congrArg (fun v ↦ v.ofLp false) heq
      simp only [condState_apply, ψ, realTwoQubit_apply_ff, WithLp.ofLp_zero, Pi.zero_apply,
        Complex.ofReal_eq_zero] at this
      have hpos : 0 < Real.sqrt (1 / 10) := Real.sqrt_pos.mpr (by norm_num)
      linarith
    let h1 : condState true ψ ≠ 0 := by
      intro heq
      have := congrArg (fun v ↦ v.ofLp false) heq
      simp only [condState_apply, ψ, realTwoQubit_apply_tf, WithLp.ofLp_zero, Pi.zero_apply,
        Complex.ofReal_eq_zero] at this
      have hpos : 0 < Real.sqrt (4 / 10) := Real.sqrt_pos.mpr (by norm_num)
      linarith
    volume (twoQubitDisk₁ ψ hψ).blueSet = ENNReal.ofReal (2 / 5) ∧
      volume (twoQubitDisk₁ ψ hψ).orangeSet = ENNReal.ofReal (3 / 5) ∧
      measure (postMeasure false ψ) (norm_postMeasure false ψ h0) false = ENNReal.ofReal (1 / 4) ∧
      measure (postMeasure false ψ) (norm_postMeasure false ψ h0) true = ENNReal.ofReal (3 / 4) ∧
      measure (postMeasure true ψ) (norm_postMeasure true ψ h1) false = ENNReal.ofReal (2 / 3) ∧
      measure (postMeasure true ψ) (norm_postMeasure true ψ h1) true = ENNReal.ofReal (1 / 3) := by
  intro ψ hψ h0 h1
  have hn : ∀ r : ℝ, 0 ≤ r → ‖((Real.sqrt r : ℝ) : ℂ)‖ ^ 2 = r := by
    intro r hr
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  have h10 := hn (1 / 10) (by norm_num)
  have h30 := hn (3 / 10) (by norm_num)
  have h20 := hn (2 / 10) (by norm_num)
  have h40 := hn (4 / 10) (by norm_num)
  have hc0 : ‖condState false ψ‖ ^ 2 = 2 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [condState_apply, ψ, realTwoQubit_apply_ff, realTwoQubit_apply_ft, h10, h30]
    norm_num
  have hc1 : ‖condState true ψ‖ ^ 2 = 3 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [condState_apply, ψ, realTwoQubit_apply_tf, realTwoQubit_apply_tt, h20, h40]
    norm_num
  have hmeas : ∀ (b₁ b₂ : Bool) (hb : condState b₁ ψ ≠ 0),
      measure (postMeasure b₁ ψ) (norm_postMeasure b₁ ψ hb) b₂ =
        ENNReal.ofReal (‖ψ.ofLp (b₁, b₂)‖ ^ 2 / ‖condState b₁ ψ‖ ^ 2) := by
    intro b₁ b₂ hb
    rw [measure_apply, postMeasure_def]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, condState_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), mul_pow,
      inv_pow, div_eq_inv_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ColorDisk.volume_blueSet, twoQubitDisk₁, angleDisk₁]
    simp only [ψ, realTwoQubit_apply_ff, realTwoQubit_apply_ft, h10, h30]
    norm_num
  · rw [ColorDisk.volume_orangeSet, twoQubitDisk₁, angleDisk₁]
    simp only [ψ, realTwoQubit_apply_ff, realTwoQubit_apply_ft, h10, h30]
    norm_num
  · rw [hmeas false false h0, hc0, realTwoQubit_apply_ff, h10]
    norm_num
  · rw [hmeas false true h0, hc0, realTwoQubit_apply_ft, h30]
    norm_num
  · rw [hmeas true false h1, hc1, realTwoQubit_apply_tf, h40]
    norm_num
  · rw [hmeas true true h1, hc1, realTwoQubit_apply_tt, h20]
    norm_num

/-! ### Impossibility of representing arbitrary `n`-qubit states for `n ≥ 3` (Section 2.2.1) -/

/-- The `n`-qubit uniform superposition `|+⟩^{⊗ n} = 2^{-n/2} ∑_x |x⟩` on `Fin n → Bool`. -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))

/-- Every amplitude of `uniformSuperposition n` has squared norm `2⁻ⁿ`. -/
theorem norm_sq_uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    ‖(uniformSuperposition n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  simp only [uniformSuperposition, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

/-- `uniformSuperposition n` has unit norm. -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_sq_uniformSuperposition_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, one_pow]
    exact mul_inv_cancel₀ (by positivity)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every computational-basis outcome of `uniformSuperposition n` has strictly positive Born
probability `2⁻ⁿ`. -/
theorem measure_uniformSuperposition_pos (n : ℕ) (x : Fin n → Bool) :
    0 < measure (uniformSuperposition n) (norm_uniformSuperposition n) x := by
  rw [measure_apply, norm_sq_uniformSuperposition_apply]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private noncomputable def diskEnd (d : ColorDisk) : ℝ :=
  Int.fract (d.blueStart + d.blueFrac)

private theorem color_eq_of_same_boundary_order (d : ColorDisk) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ico (0 : ℝ) 1) (ht₂ : t₂ ∈ Ico (0 : ℝ) 1)
    (hs : d.blueStart ≤ t₁ ↔ d.blueStart ≤ t₂)
    (he : diskEnd d ≤ t₁ ↔ diskEnd d ≤ t₂) :
    d.color t₁ = d.color t₂ := by
  have hiff : d.color t₁ = false ↔ d.color t₂ = false := by
    rcases d.blueFrac_nonneg.eq_or_lt with hL0 | hLpos
    · have h1 : d.color t₁ = true := by
        rw [ColorDisk.color_eq_true_iff, ← hL0]
        exact Int.fract_nonneg _
      have h2 : d.color t₂ = true := by
        rw [ColorDisk.color_eq_true_iff, ← hL0]
        exact Int.fract_nonneg _
      simp [h1, h2]
    · rcases d.blueFrac_le_one.eq_or_lt with hL1 | hLlt1
      · have h1 : d.color t₁ = false := by
          rw [ColorDisk.color_eq_false_iff, hL1]
          exact Int.fract_lt_one _
        have h2 : d.color t₂ = false := by
          rw [ColorDisk.color_eq_false_iff, hL1]
          exact Int.fract_lt_one _
        simp [h1, h2]
      · rcases lt_trichotomy (d.blueStart + d.blueFrac) 1 with hlt | heq | hgt
        · have hend : diskEnd d = d.blueStart + d.blueFrac :=
            Int.fract_eq_self.mpr ⟨by linarith [d.blueStart_nonneg], hlt⟩
          have hmem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 →
              (d.color t = false ↔ d.blueStart ≤ t ∧ t < diskEnd d) := by
            intro t ht
            have hbs := d.blueSet_of_add_le_one hlt.le
            have : t ∈ d.blueSet ↔ t ∈ Ico d.blueStart (d.blueStart + d.blueFrac) := by
              rw [hbs]
            simp only [ColorDisk.mem_blueSet_iff, mem_Ico, ht, true_and, ← hend] at this
            exact this
          rw [hmem ht₁, hmem ht₂, hs, ← not_le, ← not_le, he]
        · have hmem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → (d.color t = false ↔ d.blueStart ≤ t) := by
            intro t ht
            have hbs := d.blueSet_of_add_le_one heq.le
            have : t ∈ d.blueSet ↔ t ∈ Ico d.blueStart (d.blueStart + d.blueFrac) := by
              rw [hbs]
            simp only [ColorDisk.mem_blueSet_iff, mem_Ico, ht, true_and, heq] at this
            exact this.trans ⟨And.left, fun h ↦ ⟨h, ht.2⟩⟩
          rw [hmem ht₁, hmem ht₂, hs]
        · have hend : diskEnd d = d.blueStart + d.blueFrac - 1 := by
            have h1 : Int.fract (d.blueStart + d.blueFrac - 1) = d.blueStart + d.blueFrac - 1 :=
              Int.fract_eq_self.mpr ⟨by linarith, by linarith [d.blueStart_lt_one,
                d.blueFrac_le_one]⟩
            simpa [diskEnd, Int.fract_sub_one] using h1
          have hmem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 →
              (d.color t = false ↔ t < diskEnd d ∨ d.blueStart ≤ t) := by
            intro t ht
            have hbs := d.blueSet_of_one_lt_add hgt
            have : t ∈ d.blueSet ↔
                t ∈ Ico 0 (d.blueStart + d.blueFrac - 1) ∪ Ico d.blueStart 1 := by
              rw [hbs]
            simp only [ColorDisk.mem_blueSet_iff, mem_union, mem_Ico, ht, true_and,
              ← hend] at this
            exact this.trans ⟨fun h ↦ h.imp And.right And.left,
              fun h ↦ h.imp (fun h' ↦ ⟨ht.1, h'⟩) (fun h' ↦ ⟨h', ht.2⟩)⟩
          rw [hmem ht₁, hmem ht₂, hs, ← not_le, ← not_le, he]
  cases h1 : d.color t₁ <;> cases h2 : d.color t₂ <;> simp_all

private theorem color_eq_of_wrap_around (d : ColorDisk) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ico (0 : ℝ) 1) (ht₂ : t₂ ∈ Ico (0 : ℝ) 1)
    (hs₁ : t₁ < d.blueStart) (he₁ : t₁ < diskEnd d)
    (hs₂ : d.blueStart ≤ t₂) (he₂ : diskEnd d ≤ t₂) :
    d.color t₁ = d.color t₂ := by
  have hiff : d.color t₁ = false ↔ d.color t₂ = false := by
    rcases d.blueFrac_nonneg.eq_or_lt with hL0 | hLpos
    · have h1 : d.color t₁ = true := by
        rw [ColorDisk.color_eq_true_iff, ← hL0]
        exact Int.fract_nonneg _
      have h2 : d.color t₂ = true := by
        rw [ColorDisk.color_eq_true_iff, ← hL0]
        exact Int.fract_nonneg _
      simp [h1, h2]
    · rcases d.blueFrac_le_one.eq_or_lt with hL1 | hLlt1
      · have h1 : d.color t₁ = false := by
          rw [ColorDisk.color_eq_false_iff, hL1]
          exact Int.fract_lt_one _
        have h2 : d.color t₂ = false := by
          rw [ColorDisk.color_eq_false_iff, hL1]
          exact Int.fract_lt_one _
        simp [h1, h2]
      · rcases lt_trichotomy (d.blueStart + d.blueFrac) 1 with hlt | heq | hgt
        · have hend : diskEnd d = d.blueStart + d.blueFrac :=
            Int.fract_eq_self.mpr ⟨by linarith [d.blueStart_nonneg], hlt⟩
          have hbs := d.blueSet_of_add_le_one hlt.le
          have h1 : d.color t₁ ≠ false := by
            intro hc
            have hmem : t₁ ∈ d.blueSet := (d.mem_blueSet_iff t₁).mpr ⟨ht₁, hc⟩
            rw [hbs, mem_Ico] at hmem
            linarith
          have h2 : d.color t₂ ≠ false := by
            intro hc
            have hmem : t₂ ∈ d.blueSet := (d.mem_blueSet_iff t₂).mpr ⟨ht₂, hc⟩
            rw [hbs, mem_Ico] at hmem
            linarith
          simp [h1, h2]
        · have hend : diskEnd d = 0 := by simp [diskEnd, heq]
          linarith [ht₁.1]
        · have hend : diskEnd d = d.blueStart + d.blueFrac - 1 := by
            have h1 : Int.fract (d.blueStart + d.blueFrac - 1) = d.blueStart + d.blueFrac - 1 :=
              Int.fract_eq_self.mpr ⟨by linarith, by linarith [d.blueStart_lt_one,
                d.blueFrac_le_one]⟩
            simpa [diskEnd, Int.fract_sub_one] using h1
          have hbs := d.blueSet_of_one_lt_add hgt
          have h1 : d.color t₁ = false := by
            have hmem : t₁ ∈ d.blueSet := by
              rw [hbs]
              exact Or.inl ⟨ht₁.1, by linarith⟩
            exact ((d.mem_blueSet_iff t₁).mp hmem).2
          have h2 : d.color t₂ = false := by
            have hmem : t₂ ∈ d.blueSet := by
              rw [hbs]
              exact Or.inr ⟨hs₂, ht₂.2⟩
            exact ((d.mem_blueSet_iff t₂).mp hmem).2
          simp [h1, h2]
  cases h1 : d.color t₁ <;> cases h2 : d.color t₂ <;> simp_all

/-- Combinatorial upper bound (Section 2.2.1, `main.tex:841-842`): for any `n ≥ 1` contiguous
two-color circular disks, at most `2n` distinct joint bitstrings occur across the entire circle
`[0, 1)`, so at most `2n` computational-basis outcomes can have strictly positive probability. -/
theorem card_pos_syncProb_le {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ColorDisk)
    [DecidablePred fun x : Fin n → Bool ↦ 0 < syncProb d x] :
    (Finset.univ.filter fun x : Fin n → Bool ↦ 0 < syncProb d x).card ≤ 2 * n := by
  classical
  let B : Finset ℝ :=
    (Finset.univ.image fun i : Fin n ↦ (d i).blueStart) ∪
      (Finset.univ.image fun i : Fin n ↦ diskEnd (d i))
  have hB_card : B.card ≤ 2 * n := by
    calc
      B.card ≤ (Finset.univ.image fun i : Fin n ↦ (d i).blueStart).card +
          (Finset.univ.image fun i : Fin n ↦ diskEnd (d i)).card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by simp [two_mul]
  have hB_pos : 0 < B.card := by
    have hmem : (d ⟨0, hn⟩).blueStart ∈ B :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  let bucket : ℝ → Fin B.card := fun t ↦
    ⟨(B.filter (· ≤ t)).card % B.card, Nat.mod_lt _ hB_pos⟩
  have hbucket_eq : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ico (0 : ℝ) 1 → t₂ ∈ Ico (0 : ℝ) 1 →
      bucket t₁ = bucket t₂ → syncOutcome d t₁ = syncOutcome d t₂ := by
    intro t₁ t₂ ht₁ ht₂ hbk
    have hmod : (B.filter (· ≤ t₁)).card % B.card = (B.filter (· ≤ t₂)).card % B.card :=
      congrArg Fin.val hbk
    have hle₁ : (B.filter (· ≤ t₁)).card ≤ B.card := Finset.card_filter_le _ _
    have hle₂ : (B.filter (· ≤ t₂)).card ≤ B.card := Finset.card_filter_le _ _
    have hsame_filter : (B.filter (· ≤ t₁)).card = (B.filter (· ≤ t₂)).card →
        syncOutcome d t₁ = syncOutcome d t₂ := by
      intro hcard
      have hfeq : B.filter (· ≤ t₁) = B.filter (· ≤ t₂) := by
        rcases le_total t₁ t₂ with h12 | h21
        · exact Finset.eq_of_subset_of_card_le
            (fun b hb ↦ by
              simp only [Finset.mem_filter] at hb ⊢
              exact ⟨hb.1, le_trans hb.2 h12⟩)
            hcard.ge
        · exact (Finset.eq_of_subset_of_card_le
            (fun b hb ↦ by
              simp only [Finset.mem_filter] at hb ⊢
              exact ⟨hb.1, le_trans hb.2 h21⟩)
            hcard.le).symm
      ext i
      have hs : (d i).blueStart ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have he : diskEnd (d i) ∈ B :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hs_iff : (d i).blueStart ≤ t₁ ↔ (d i).blueStart ≤ t₂ := by
        have := Finset.ext_iff.mp hfeq (d i).blueStart
        simpa [Finset.mem_filter, hs] using this
      have he_iff : diskEnd (d i) ≤ t₁ ↔ diskEnd (d i) ≤ t₂ := by
        have := Finset.ext_iff.mp hfeq (diskEnd (d i))
        simpa [Finset.mem_filter, he] using this
      rw [syncOutcome_apply, syncOutcome_apply]
      exact color_eq_of_same_boundary_order (d i) ht₁ ht₂ hs_iff he_iff
    rcases hle₁.eq_or_lt with h1eq | h1lt <;> rcases hle₂.eq_or_lt with h2eq | h2lt
    · exact hsame_filter (h1eq.trans h2eq.symm)
    · rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod
      have h2zero : B.filter (· ≤ t₂) = ∅ := Finset.card_eq_zero.mp hmod.symm
      have h1all : B.filter (· ≤ t₁) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h1eq.ge
      ext i
      have hs : (d i).blueStart ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have he : diskEnd (d i) ∈ B :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hs_mem : (d i).blueStart ∈ B.filter (· ≤ t₁) := by rw [h1all]; exact hs
      have he_mem : diskEnd (d i) ∈ B.filter (· ≤ t₁) := by rw [h1all]; exact he
      have hs1 : (d i).blueStart ≤ t₁ := (Finset.mem_filter.mp hs_mem).2
      have he1 : diskEnd (d i) ≤ t₁ := (Finset.mem_filter.mp he_mem).2
      have hs2 : t₂ < (d i).blueStart := by
        by_contra hnot
        have hmem : (d i).blueStart ∈ B.filter (· ≤ t₂) :=
          Finset.mem_filter.mpr ⟨hs, le_of_not_gt hnot⟩
        rw [h2zero] at hmem
        exact Finset.notMem_empty _ hmem
      have he2 : t₂ < diskEnd (d i) := by
        by_contra hnot
        have hmem : diskEnd (d i) ∈ B.filter (· ≤ t₂) :=
          Finset.mem_filter.mpr ⟨he, le_of_not_gt hnot⟩
        rw [h2zero] at hmem
        exact Finset.notMem_empty _ hmem
      rw [syncOutcome_apply, syncOutcome_apply]
      exact (color_eq_of_wrap_around (d i) ht₂ ht₁ hs2 he2 hs1 he1).symm
    · rw [h2eq, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hmod
      have h1zero : B.filter (· ≤ t₁) = ∅ := Finset.card_eq_zero.mp hmod
      have h2all : B.filter (· ≤ t₂) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h2eq.ge
      ext i
      have hs : (d i).blueStart ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have he : diskEnd (d i) ∈ B :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hs_mem : (d i).blueStart ∈ B.filter (· ≤ t₂) := by rw [h2all]; exact hs
      have he_mem : diskEnd (d i) ∈ B.filter (· ≤ t₂) := by rw [h2all]; exact he
      have hs2 : (d i).blueStart ≤ t₂ := (Finset.mem_filter.mp hs_mem).2
      have he2 : diskEnd (d i) ≤ t₂ := (Finset.mem_filter.mp he_mem).2
      have hs1 : t₁ < (d i).blueStart := by
        by_contra hnot
        have hmem : (d i).blueStart ∈ B.filter (· ≤ t₁) :=
          Finset.mem_filter.mpr ⟨hs, le_of_not_gt hnot⟩
        rw [h1zero] at hmem
        exact Finset.notMem_empty _ hmem
      have he1 : t₁ < diskEnd (d i) := by
        by_contra hnot
        have hmem : diskEnd (d i) ∈ B.filter (· ≤ t₁) :=
          Finset.mem_filter.mpr ⟨he, le_of_not_gt hnot⟩
        rw [h1zero] at hmem
        exact Finset.notMem_empty _ hmem
      rw [syncOutcome_apply, syncOutcome_apply]
      exact color_eq_of_wrap_around (d i) ht₁ ht₂ hs1 he1 hs2 he2
    · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      exact hsame_filter hmod
  -- Every `x` with `0 < syncProb d x` is hit by some `t ∈ Ico 0 1`, hence defines an injection
  -- into `Fin B.card`.
  let posSet := Finset.univ.filter fun x : Fin n → Bool ↦ 0 < syncProb d x
  have hnonempty : ∀ x ∈ posSet, ∃ t ∈ Ico (0 : ℝ) 1, syncOutcome d t = x := by
    intro x hx
    have hpos : 0 < volume {t ∈ Ico (0 : ℝ) 1 | syncOutcome d t = x} := by
      rw [← syncProb_eq_volume]
      exact (Finset.mem_filter.mp hx).2
    by_contra hempty
    have hset : {t ∈ Ico (0 : ℝ) 1 | syncOutcome d t = x} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hox
      exact hempty ⟨t, ht, hox⟩
    rw [hset, measure_empty] at hpos
    exact lt_irrefl _ hpos
  let f : (Fin n → Bool) → Fin B.card := fun x ↦
    if hx : x ∈ posSet then bucket (hnonempty x hx).choose else ⟨0, hB_pos⟩
  have hinj : Set.InjOn f (posSet : Set (Fin n → Bool)) := by
    intro x₁ hx₁ x₂ hx₂ hf
    have hx₁' : x₁ ∈ posSet := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ posSet := Finset.mem_coe.mp hx₂
    have h1 := (hnonempty x₁ hx₁').choose_spec
    have h2 := (hnonempty x₂ hx₂').choose_spec
    dsimp only [f] at hf
    rw [dite_eq_left hx₁', dite_eq_left hx₂'] at hf
    rw [← h1.2, ← h2.2]
    exact hbucket_eq h1.1 h2.1 hf
  calc
    posSet.card = (posSet.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin B.card)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = B.card := Fintype.card_fin B.card
    _ ≤ 2 * n := hB_card

private theorem two_mul_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Section 2.2.1 impossibility theorem (`main.tex:841-842`): for every `n ≥ 1`, no
configuration of `n` contiguous two-color circular disks can represent any `n`-qubit pure
state having more than `2n` nonzero computational-basis probabilities — in particular,
for `n ≥ 3`, `uniformSuperposition n` (`|+⟩^{⊗ n}`) cannot be represented by `n` two-slice
disks. -/
theorem not_exists_colorDisks_of_many_pos {n : ℕ} (hn : 1 ≤ n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (S : Finset (Fin n → Bool)) (hS : ∀ x ∈ S, 0 < measure ψ hψ x) (hcard : 2 * n < S.card) :
    ¬ ∃ d : Fin n → ColorDisk, ∀ x : Fin n → Bool, syncProb d x = measure ψ hψ x := by
  classical
  rintro ⟨d, hd⟩
  have hle := card_pos_syncProb_le hn d
  have hsub : S ⊆ Finset.univ.filter fun x : Fin n → Bool ↦ 0 < syncProb d x := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd x]
    exact hS x hx
  have hScard : S.card ≤ (Finset.univ.filter fun x : Fin n → Bool ↦ 0 < syncProb d x).card :=
    Finset.card_le_card hsub
  omega

/-- Concrete `n ≥ 3` impossibility corollary (Section 2.2.1, `main.tex:841-842`): for every
`n ≥ 3`, the uniform superposition `|+⟩^{⊗ n}` cannot be represented by `n` contiguous
two-color circular disks. -/
theorem not_exists_colorDisks_uniformSuperposition {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ d : Fin n → ColorDisk,
        ∀ x : Fin n → Bool,
          syncProb d x = measure (uniformSuperposition n) (norm_uniformSuperposition n) x := by
  apply not_exists_colorDisks_of_many_pos (by omega) (uniformSuperposition n)
    (norm_uniformSuperposition n) Finset.univ (fun x _ ↦ measure_uniformSuperposition_pos n x)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact two_mul_lt_two_pow hn

end Papers.arxiv_2211_16324
