module

/- Source paper attribution (adapted work):
   Creators: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son.
   Title: Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control.
   Source: arXiv:2211.14853 (v1) (https://arxiv.org/abs/2211.14853).
   Copyright: Copyright (c) 2022 Jean Pierre Allamaa, Panagiotis Patrinos,
     Herman Van der Auweraer, Tong Duy Son.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
     legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Warranty disclaimer: The source is provided as-is without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import PaperLib.Optimization.Control.BoxControl
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constrained Analytical Academic Optimal Control Example

Formalizes the constrained analytical academic optimal control problem of Section 4.2 of
Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, and Tong Duy Son,
*Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control*
(`arXiv:2211.14853v1`), proved under standard Lean axioms:

- Exact two-switching-time Pontryagin–Mangasarian global optimal solution
  (`Papers.arxiv_2211_14853.exists_academic_optimal_process`).
- Uniqueness among continuous-control admissible processes
  (`Papers.arxiv_2211_14853.academic_optimal_unique_of_continuous`).

## Main declarations

- `Papers.arxiv_2211_14853.academicDyn`, `Papers.arxiv_2211_14853.academicLag`,
  `Papers.arxiv_2211_14853.academicCost`, `Papers.arxiv_2211_14853.IsAcademicAdmissible`.
- `Papers.arxiv_2211_14853.exists_academic_optimal_process`,
  `Papers.arxiv_2211_14853.academic_optimal_unique_of_continuous`.
-/

public section

namespace Papers.arxiv_2211_14853

noncomputable section

open MeasureTheory Set

/-- Dynamics right-hand side `f(x, u) = -x + u` of the constrained academic OCP. -/
def academicDyn (x u : ℝ) : ℝ := -x + u
lemma academicDyn_def : academicDyn = fun x u ↦ -x + u := by funext x u; unfold academicDyn; rfl
@[simp, grind =] lemma academicDyn_apply (x u : ℝ) : academicDyn x u = -x + u := by
  unfold academicDyn; rfl

/-- Running Lagrangian cost `l(x, u) = (1 / 2) * (x ^ 2 + u ^ 2)` of the academic OCP. -/
def academicLag (x u : ℝ) : ℝ := (1 / 2 : ℝ) * (x ^ 2 + u ^ 2)
lemma academicLag_def : academicLag = fun x u ↦ (1 / 2 : ℝ) * (x ^ 2 + u ^ 2) := by
  funext x u; unfold academicLag; rfl
@[simp, grind =] lemma academicLag_apply (x u : ℝ) :
    academicLag x u = (1 / 2 : ℝ) * (x ^ 2 + u ^ 2) := by unfold academicLag; rfl

/-- Bolza objective `J(x, u) = (1 / 2) ∫_0^1 (x(t)^2 + u(t)^2) dt` of the academic OCP. -/
def academicCost (x u : ℝ → ℝ) : ℝ :=
  Dynamics.bolzaCost (fun _ s v ↦ academicLag s v) (fun _ ↦ 0) 0 1 x u
lemma academicCost_def (x u : ℝ → ℝ) :
    academicCost x u = Dynamics.bolzaCost (fun _ s v ↦ academicLag s v) (fun _ ↦ 0) 0 1 x u := by
  unfold academicCost; rfl
@[simp, grind =] lemma academicCost_apply (x u : ℝ → ℝ) :
    academicCost x u = ∫ t in (0 : ℝ)..1, academicLag (x t) (u t) := by
  rw [academicCost_def, Dynamics.bolzaCost_apply, add_zero]

/-- Admissibility predicate for the constrained academic OCP on `[0, 1]` with `x(0) = 1`,
`u(t) ∈ [-0.3, -0.1]`, and `x(t) ∈ [0.2, 1.0]`. -/
def IsAcademicAdmissible (x u : ℝ → ℝ) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess (fun _ s v ↦ academicDyn s v)
      (fun _ s v ↦ academicLag s v) (Set.Icc (-3 / 10 : ℝ) (-1 / 10)) 0 1 1 x u ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Icc (1 / 5 : ℝ) 1
lemma isAcademicAdmissible_def (x u : ℝ → ℝ) :
    IsAcademicAdmissible x u =
      (Dynamics.IsPiecewiseAdmissibleProcess (fun _ s v ↦ academicDyn s v)
          (fun _ s v ↦ academicLag s v) (Set.Icc (-3 / 10 : ℝ) (-1 / 10)) 0 1 1 x u ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Icc (1 / 5 : ℝ) 1) := by
  unfold IsAcademicAdmissible; rfl
@[simp, grind =] lemma isAcademicAdmissible_iff (x u : ℝ → ℝ) :
    IsAcademicAdmissible x u ↔
      Dynamics.IsPiecewiseAdmissibleProcess (fun _ s v ↦ academicDyn s v)
          (fun _ s v ↦ academicLag s v) (Set.Icc (-3 / 10 : ℝ) (-1 / 10)) 0 1 1 x u ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Icc (1 / 5 : ℝ) 1 := by
  rw [isAcademicAdmissible_def]

/-! ### Elementary transcendental bounds and piecewise-`C¹` gluing helpers -/

private lemma ite_pos' {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private lemma ite_neg' {p : Prop} [Decidable p] {α : Type*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hg : ∀ s : ℝ, HasDerivAt g (s - 1 + Real.exp (-s)) s := fun s ↦ by
    have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
      ((hasDerivAt_pow 2 s).div_const 2))
    exact (h1.sub (hasDerivAt_id' s).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt)
      fun s _ ↦ by rw [(hg s).deriv]; linarith [Real.add_one_le_exp (-s)]
  have h0 : g 0 ≤ g u := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp only [g] at h0; rw [neg_zero, Real.exp_zero] at h0; linarith

private lemma quad_cubic_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hg : ∀ s : ℝ, HasDerivAt g (1 - s + s ^ 2 / 2 - Real.exp (-s)) s := fun s ↦ by
    have h2 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
      ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
    exact ((hasDerivAt_id' s).neg.exp.sub h2).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hg s).deriv]; linarith [exp_neg_le_quad (interior_subset hs)]
  have h0 : g 0 ≤ g u := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp only [g] at h0; rw [neg_zero, Real.exp_zero] at h0; linarith

private lemma cubic_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at h
  linarith

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {c d : ℝ}
    (heq : f c = g c) (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) :
    HasDerivAt (fun t ↦ if t ≤ c then f t else g t) d c := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with t hft hgt
  by_cases htc : t ≤ c
  · simpa [slope, htc, le_rfl] using hft
  · simpa [slope, htc, le_rfl, heq] using hgt

private lemma hasDerivAt_ite_of_lt {f g : ℝ → ℝ} {c t d : ℝ}
    (ht : t < c) (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ if s ≤ c then f s else g s) d t :=
  hf.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦
    ite_pos' (le_of_lt hs))

private lemma hasDerivAt_ite_of_gt {f g : ℝ → ℝ} {c t d : ℝ}
    (ht : c < t) (hg : HasDerivAt g d t) :
    HasDerivAt (fun s ↦ if s ≤ c then f s else g s) d t :=
  hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦
    ite_neg' (not_le_of_gt hs))

/-! ### 1D shooting construction and three-regime extremal trajectory -/

private def shootX2 (r : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (2 - Real.exp (-r)) / (1 - Real.exp (-2 * r)) - 1 / 10
private def shootA (r : ℝ) : ℝ := (1 / 2 : ℝ) * (1 / 10 + (shootX2 r - 1 / 10) / Real.sqrt 2)
private def shootB (r : ℝ) : ℝ := (1 / 2 : ℝ) * (1 / 10 - (shootX2 r - 1 / 10) / Real.sqrt 2)
private def shootDisc (r : ℝ) : ℝ := 9 / 100 - 4 * shootA r * shootB r
private def shootZ (r : ℝ) : ℝ := (3 / 10 + Real.sqrt (shootDisc r)) / (2 * shootA r)
private def shootD (r : ℝ) : ℝ := Real.log (shootZ r) / Real.sqrt 2
private def shootT1 (r : ℝ) : ℝ := 1 - r - shootD r
private def shootX1Back (r : ℝ) : ℝ :=
  (1 + Real.sqrt 2) * shootA r * shootZ r + (1 - Real.sqrt 2) * shootB r / shootZ r
private def shootX1Fwd (r : ℝ) : ℝ := (13 / 10 : ℝ) * Real.exp (-shootT1 r) - 3 / 10
private def shootRes (r : ℝ) : ℝ := shootX1Back r - shootX1Fwd r

private lemma shootA_add_B (r : ℝ) : shootA r + shootB r = 1 / 10 := by
  dsimp only [shootA, shootB]; ring

private lemma shootDisc_eq (r : ℝ) :
    shootDisc r = 2 / 25 + (shootX2 r - 1 / 10) ^ 2 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp only [shootDisc, shootA, shootB]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith [hs2]

private lemma shootX2_eq_y (r : ℝ) :
    shootX2 r = (1 / 5 : ℝ) * (2 - Real.exp (-r)) / (1 - Real.exp (-r) ^ 2) - 1 / 10 := by
  dsimp only [shootX2]; rw [show (-2 : ℝ) * r = -r + -r by ring, Real.exp_add, sq]

private lemma shoot_basic_bounds {r : ℝ} (hr : r ∈ Set.Icc (3 / 10 : ℝ) (2 / 5)) :
    (66 / 100 : ℝ) < Real.exp (-r) ∧ Real.exp (-r) < 75 / 100 ∧
      (37 / 100 : ℝ) < shootX2 r ∧ shootX2 r < 48 / 100 ∧
      (14 / 100 : ℝ) < shootA r ∧ shootB r < -4 / 100 ∧
      (9 / 100 : ℝ) < shootDisc r ∧ 1 < shootZ r ∧
      0 < shootD r ∧ 0 < shootT1 r ∧ shootT1 r < 1 - r ∧
      (1 / 5 : ℝ) < (shootX2 r + 1 / 10) * Real.exp (-r) - 1 / 10 := by
  have hs2 := sqrt_two_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set y := Real.exp (-r)
  have hy_lo : (66 / 100 : ℝ) < y := by
    linarith [quad_cubic_le_exp_neg (by norm_num : (0 : ℝ) ≤ 2 / 5),
      Real.exp_le_exp.mpr (show -(2 / 5 : ℝ) ≤ -r by linarith [hr.2])]
  have hy_hi : y < 75 / 100 := by
    linarith [exp_neg_le_quad (by norm_num : (0 : ℝ) ≤ 3 / 10),
      Real.exp_le_exp.mpr (show -r ≤ -(3 / 10 : ℝ) by linarith [hr.1])]
  have hden : 0 < 1 - y ^ 2 := by nlinarith
  have hx2_eq : shootX2 r = (1 / 5 : ℝ) * (2 - y) / (1 - y ^ 2) - 1 / 10 := shootX2_eq_y r
  have hx2_lo : (37 / 100 : ℝ) < shootX2 r := by
    rw [hx2_eq]; linarith [(lt_div_iff₀ hden).mpr (by nlinarith :
      (47 / 100 : ℝ) * (1 - y ^ 2) < (1 / 5 : ℝ) * (2 - y))]
  have hx2_hi : shootX2 r < 48 / 100 := by
    rw [hx2_eq]; linarith [(div_lt_iff₀ hden).mpr (by nlinarith :
      (1 / 5 : ℝ) * (2 - y) < (58 / 100 : ℝ) * (1 - y ^ 2))]
  have hA_lo : (14 / 100 : ℝ) < shootA r := by
    dsimp only [shootA]
    have hdiv : (27 / 100 : ℝ) / (142 / 100) < (shootX2 r - 1 / 10) / Real.sqrt 2 :=
      (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hB_hi : shootB r < -4 / 100 := by linarith [shootA_add_B r]
  have hdisc_lo : (9 / 100 : ℝ) < shootDisc r := by dsimp only [shootDisc]; nlinarith
  have hz_gt1 : 1 < shootZ r := by
    dsimp only [shootZ]; rw [lt_div_iff₀ (by linarith)]
    have hsq : (2 * shootA r - 3 / 10) ^ 2 < shootDisc r := by
      dsimp only [shootDisc]; have hAB := shootA_add_B r; nlinarith
    rcases le_or_gt (2 * shootA r - 3 / 10) 0 with hle | hgt
    · linarith [Real.sqrt_pos.mpr (by linarith : 0 < shootDisc r)]
    · linarith [(Real.lt_sqrt hgt.le).mpr hsq]
  have hD_pos : 0 < shootD r := div_pos (Real.log_pos hz_gt1) (by linarith)
  have hZ_lt : shootZ r < 23 / 10 := by
    dsimp only [shootZ]; rw [div_lt_iff₀ (by linarith)]
    have hrad : Real.sqrt (shootDisc r) < (23 / 10 : ℝ) * (2 * shootA r) - 3 / 10 := by
      refine (Real.sqrt_lt' (by linarith)).mpr ?_
      rw [shootDisc_eq, show 2 * shootA r = 1 / 10 + (shootX2 r - 1 / 10) / Real.sqrt 2 by
        dsimp only [shootA]; ring]
      have hq : (27 / 142 : ℝ) < (shootX2 r - 1 / 10) / Real.sqrt 2 :=
        (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
      have hsq_rel : ((shootX2 r - 1 / 10) / Real.sqrt 2) ^ 2 = (shootX2 r - 1 / 10) ^ 2 / 2 := by
        rw [div_pow, hsq2]
      nlinarith
    linarith
  have hD_lt : shootD r < 3 / 5 := by
    dsimp only [shootD]
    rw [div_lt_iff₀ (by linarith), Real.log_lt_iff_lt_exp (by linarith)]
    linarith [cubic_le_exp (by norm_num : (0 : ℝ) ≤ 846 / 1000),
      Real.exp_le_exp.mpr (show (846 / 1000 : ℝ) ≤ 3 / 5 * Real.sqrt 2 by linarith)]
  have hx_end : (1 / 5 : ℝ) < (shootX2 r + 1 / 10) * y - 1 / 10 := by
    rw [hx2_eq, sub_add_cancel]
    have : (3 / 10 : ℝ) < (1 / 5 : ℝ) * (2 - y) / (1 - y ^ 2) * y := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hden]; nlinarith
    linarith
  exact ⟨hy_lo, hy_hi, hx2_lo, hx2_hi, hA_lo, hB_hi, hdisc_lo, hz_gt1, hD_pos,
    by dsimp only [shootT1]; linarith [hr.2], by dsimp only [shootT1]; linarith, hx_end⟩

private lemma shoot_quad_eq {r : ℝ} (hA : 0 < shootA r) (hdisc : 0 ≤ shootDisc r) :
    shootA r * shootZ r + shootB r / shootZ r = 3 / 10 := by
  have hz_pos : 0 < shootZ r :=
    div_pos (by linarith [Real.sqrt_nonneg (shootDisc r)]) (by linarith)
  have hquad : shootA r * shootZ r ^ 2 - (3 / 10 : ℝ) * shootZ r + shootB r = 0 := by
    have hsq : Real.sqrt (shootDisc r) ^ 2 = 9 / 100 - 4 * shootA r * shootB r :=
      Real.sq_sqrt hdisc
    dsimp only [shootZ]; field_simp [(by linarith : 2 * shootA r ≠ 0)]; nlinarith [hsq]
  field_simp [hz_pos.ne']; linarith

private lemma shootX1Back_eq {r : ℝ} (hA : 0 < shootA r) (hdisc : 0 ≤ shootDisc r) :
    shootX1Back r = 3 / 10 + Real.sqrt (4 / 25 + (shootX2 r - 1 / 10) ^ 2) := by
  have hBz : shootB r / shootZ r = 3 / 10 - shootA r * shootZ r := by
    linarith [shoot_quad_eq hA hdisc]
  have h2Az : 2 * shootA r * shootZ r = 3 / 10 + Real.sqrt (shootDisc r) := by
    dsimp only [shootZ]; field_simp [(by linarith : 2 * shootA r ≠ 0)]
  have hprod : Real.sqrt 2 * Real.sqrt (shootDisc r) =
      Real.sqrt (4 / 25 + (shootX2 r - 1 / 10) ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num), shootDisc_eq]; congr 1; ring
  dsimp only [shootX1Back]; rw [mul_div_assoc, hBz]
  linear_combination Real.sqrt 2 * h2Az + hprod

private lemma shootZ_eq_simp (r : ℝ) :
    shootZ r = ((3 / 10 : ℝ) * Real.sqrt 2 + Real.sqrt (4 / 25 + (shootX2 r - 1 / 10) ^ 2)) /
      ((1 / 10 : ℝ) * Real.sqrt 2 + (shootX2 r - 1 / 10)) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : Real.sqrt 2 * Real.sqrt (shootDisc r) =
      Real.sqrt (4 / 25 + (shootX2 r - 1 / 10) ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num), shootDisc_eq]; congr 1; ring
  have hden : 2 * shootA r * Real.sqrt 2 = (1 / 10 : ℝ) * Real.sqrt 2 + (shootX2 r - 1 / 10) := by
    dsimp only [shootA]; field_simp [hs2_pos.ne']
  dsimp only [shootZ]; rw [← hden, ← mul_div_mul_right _ _ hs2_pos.ne']; congr 1; linarith

private lemma shootRes_continuousOn : ContinuousOn shootRes (Set.Icc (3 / 10 : ℝ) (2 / 5)) := by
  have hX2 : ContinuousOn shootX2 (Set.Icc (3 / 10 : ℝ) (2 / 5)) := by
    refine ContinuousOn.sub (ContinuousOn.div ?_ ?_ fun r hr ↦ ?_) continuousOn_const
    · exact continuousOn_const.mul (continuousOn_const.sub (Real.continuous_exp.comp
        continuous_neg).continuousOn)
    · exact continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn
    · have hb := shoot_basic_bounds hr
      rw [show (-2 : ℝ) * r = -r + -r by ring, Real.exp_add, ← sq]; nlinarith [hb.1, hb.2.1]
  have hA : ContinuousOn shootA (Set.Icc (3 / 10 : ℝ) (2 / 5)) :=
    continuousOn_const.mul (continuousOn_const.add ((hX2.sub continuousOn_const).div_const _))
  have hB : ContinuousOn shootB (Set.Icc (3 / 10 : ℝ) (2 / 5)) :=
    continuousOn_const.mul (continuousOn_const.sub ((hX2.sub continuousOn_const).div_const _))
  have hZ : ContinuousOn shootZ (Set.Icc (3 / 10 : ℝ) (2 / 5)) :=
    (continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub ((continuousOn_const.mul hA).mul hB)))).div
      (continuousOn_const.mul hA) fun r hr ↦ by linarith [(shoot_basic_bounds hr).2.2.2.2.1]
  have hT1 : ContinuousOn shootT1 (Set.Icc (3 / 10 : ℝ) (2 / 5)) :=
    (continuousOn_const.sub continuousOn_id).sub
      ((hZ.log fun r hr ↦ by linarith [(shoot_basic_bounds hr).2.2.2.2.2.2.2.1]).div_const _)
  exact (((continuousOn_const.mul hA).mul hZ).add
    ((continuousOn_const.mul hB).div hZ fun r hr ↦ by
      linarith [(shoot_basic_bounds hr).2.2.2.2.2.2.2.1])).sub
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hT1.neg)).sub
      continuousOn_const)

private lemma shootRes_left_pos : 0 < shootRes (3 / 10) := by
  have hb := shoot_basic_bounds (⟨le_rfl, by norm_num⟩ : (3 / 10 : ℝ) ∈ Set.Icc (3 / 10) (2 / 5))
  have hs2 := sqrt_two_bounds
  set y := Real.exp (-(3 / 10 : ℝ))
  have hy_lo : (74 / 100 : ℝ) < y := by
    linarith [quad_cubic_le_exp_neg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hy_hi : y ≤ 745 / 1000 := by linarith [exp_neg_le_quad (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hden : 0 < 1 - y ^ 2 := by nlinarith
  have hx2_lo : (45 / 100 : ℝ) < shootX2 (3 / 10) := by
    rw [shootX2_eq_y]; linarith [(lt_div_iff₀ hden).mpr (by nlinarith :
      (55 / 100 : ℝ) * (1 - y ^ 2) < (1 / 5 : ℝ) * (2 - y))]
  have hx2_hi : shootX2 (3 / 10) < 47 / 100 := by
    rw [shootX2_eq_y]; linarith [(div_lt_iff₀ hden).mpr (by nlinarith :
      (1 / 5 : ℝ) * (2 - y) < (57 / 100 : ℝ) * (1 - y ^ 2))]
  have hBack_eq := shootX1Back_eq (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
  have hrad_lo : (53 / 100 : ℝ) < Real.sqrt (4 / 25 + (shootX2 (3 / 10) - 1 / 10) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hrad_hi : Real.sqrt (4 / 25 + (shootX2 (3 / 10) - 1 / 10) ^ 2) < 55 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hZ_lt2 : shootZ (3 / 10) < 2 := by
    rw [shootZ_eq_simp, div_lt_iff₀ (by linarith)]; nlinarith
  have hD_lt : shootD (3 / 10) < 1 / 2 := by
    dsimp only [shootD]
    rw [div_lt_iff₀ (by linarith), Real.log_lt_iff_lt_exp (by linarith [hb.2.2.2.2.2.2.2.1])]
    linarith [cubic_le_exp (by norm_num : (0 : ℝ) ≤ 705 / 1000),
      Real.exp_le_exp.mpr (show (705 / 1000 : ℝ) ≤ 1 / 2 * Real.sqrt 2 by linarith)]
  have hT1_gt : (1 / 5 : ℝ) < shootT1 (3 / 10) := by dsimp only [shootT1]; linarith
  have hexp_lt : Real.exp (-shootT1 (3 / 10)) ≤ 82 / 100 := by
    linarith [exp_neg_le_quad (by norm_num : (0 : ℝ) ≤ 1 / 5),
      Real.exp_le_exp.mpr (show -shootT1 (3 / 10) ≤ -(1 / 5 : ℝ) by linarith)]
  dsimp only [shootRes, shootX1Fwd]; linarith

private lemma shootRes_right_neg : shootRes (2 / 5) < 0 := by
  have hb := shoot_basic_bounds (⟨by norm_num, le_rfl⟩ : (2 / 5 : ℝ) ∈ Set.Icc (3 / 10) (2 / 5))
  have hs2 := sqrt_two_bounds
  set y := Real.exp (-(2 / 5 : ℝ))
  have hy_hi : y ≤ 68 / 100 := by linarith [exp_neg_le_quad (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  have hden : 0 < 1 - y ^ 2 := by nlinarith [hb.1]
  have hx2_hi : shootX2 (2 / 5) < 2 / 5 := by
    rw [shootX2_eq_y]; linarith [(div_lt_iff₀ hden).mpr (by nlinarith [hb.1] :
      (1 / 5 : ℝ) * (2 - y) < (1 / 2 : ℝ) * (1 - y ^ 2))]
  have hBack_eq := shootX1Back_eq (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
  have hrad_lo : (48 / 100 : ℝ) < Real.sqrt (4 / 25 + (shootX2 (2 / 5) - 1 / 10) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [hb.2.2.1])
  have hrad_hi : Real.sqrt (4 / 25 + (shootX2 (2 / 5) - 1 / 10) ^ 2) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hb.2.2.1])
  have hZ_gt2 : 2 < shootZ (2 / 5) := by
    rw [shootZ_eq_simp, lt_div_iff₀ (by linarith [hb.2.2.1])]; nlinarith
  have hexp_lt2 : Real.exp (9 / 20 * Real.sqrt 2) < 2 := by
    have h3 : (1 / 2 : ℝ) < Real.exp (-(9 / 20 * Real.sqrt 2)) := by
      linarith [quad_cubic_le_exp_neg (by norm_num : (0 : ℝ) ≤ 64 / 100),
        Real.exp_lt_exp.mpr (show -(64 / 100 : ℝ) < -(9 / 20 * Real.sqrt 2) by linarith)]
    rw [show Real.exp (9 / 20 * Real.sqrt 2) = (Real.exp (-(9 / 20 * Real.sqrt 2)))⁻¹ by
      rw [Real.exp_neg, inv_inv], inv_lt_comm₀ (by linarith) two_pos]
    linarith
  have hD_gt : (9 / 20 : ℝ) < shootD (2 / 5) := by
    dsimp only [shootD]
    rw [lt_div_iff₀ (by linarith), Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hT1_lt : shootT1 (2 / 5) < 3 / 20 := by dsimp only [shootT1]; linarith
  have hexp_gt : (17 / 20 : ℝ) < Real.exp (-shootT1 (2 / 5)) := by
    linarith [Real.add_one_le_exp (-shootT1 (2 / 5))]
  dsimp only [shootRes, shootX1Fwd]; linarith

private def optX1 (t : ℝ) : ℝ := (13 / 10 : ℝ) * Real.exp (-t) - 3 / 10
private def optX2 (r t : ℝ) : ℝ :=
  (1 + Real.sqrt 2) * shootA r * Real.exp (Real.sqrt 2 * (1 - r - t)) +
    (1 - Real.sqrt 2) * shootB r * Real.exp (-Real.sqrt 2 * (1 - r - t))
private def optX3 (r t : ℝ) : ℝ := (shootX2 r + 1 / 10) * Real.exp (-(t - (1 - r))) - 1 / 10
private def optP1 (r t : ℝ) : ℝ :=
  (3 / 5 : ℝ) * Real.exp (t - shootT1 r) +
    (13 / 20 : ℝ) * (Real.exp (-t) - Real.exp (t - 2 * shootT1 r)) - 3 / 10
private def optP2 (r t : ℝ) : ℝ :=
  shootA r * Real.exp (Real.sqrt 2 * (1 - r - t)) +
    shootB r * Real.exp (-Real.sqrt 2 * (1 - r - t))
private def optP3 (r t : ℝ) : ℝ :=
  (shootX2 r + 1 / 10) * (1 / 2 : ℝ) *
    (Real.exp (-(t - (1 - r))) - Real.exp (t + (1 - r) - 2)) +
    (1 / 10 : ℝ) * (Real.exp (t - 1) - 1)
private def optX (r t : ℝ) : ℝ :=
  if t ≤ shootT1 r then optX1 t else if t ≤ 1 - r then optX2 r t else optX3 r t
private def optP (r t : ℝ) : ℝ :=
  if t ≤ shootT1 r then optP1 r t else if t ≤ 1 - r then optP2 r t else optP3 r t
private def optU (r t : ℝ) : ℝ :=
  if t ≤ shootT1 r then -3 / 10 else if t ≤ 1 - r then -optP r t else -1 / 10

private lemma opt_matching {r : ℝ} (hr : r ∈ Set.Icc (3 / 10 : ℝ) (2 / 5)) (hres : shootRes r = 0) :
    optX1 (shootT1 r) = optX2 r (shootT1 r) ∧ optX2 r (1 - r) = optX3 r (1 - r) ∧
      optP1 r (shootT1 r) = 3 / 10 ∧ optP2 r (shootT1 r) = 3 / 10 ∧
      optP2 r (1 - r) = 1 / 10 ∧ optP3 r (1 - r) = 1 / 10 ∧ optP3 r 1 = 0 := by
  have hb := shoot_basic_bounds hr
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp_d : Real.exp (Real.sqrt 2 * (1 - r - shootT1 r)) = shootZ r := by
    have hd : Real.sqrt 2 * (1 - r - shootT1 r) = Real.log (shootZ r) := by
      dsimp only [shootT1, shootD]; field_simp [hs2_pos.ne']; ring
    rw [hd, Real.exp_log (by linarith [hb.2.2.2.2.2.2.2.1])]
  have hexp_nd : Real.exp (-Real.sqrt 2 * (1 - r - shootT1 r)) = (shootZ r)⁻¹ := by
    rw [neg_mul, Real.exp_neg, hexp_d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [optX1, optX2]; rw [hexp_d, hexp_nd, ← div_eq_mul_inv]
    exact (sub_eq_zero.mp hres).symm
  · dsimp only [optX2, optX3]; rw [sub_self, mul_zero, mul_zero, neg_zero, Real.exp_zero]
    have hAmB : Real.sqrt 2 * (shootA r - shootB r) = shootX2 r - 1 / 10 := by
      dsimp only [shootA, shootB]; field_simp [hs2_pos.ne']; ring
    linarith [shootA_add_B r]
  · dsimp only [optP1]
    rw [sub_self, Real.exp_zero, show shootT1 r - 2 * shootT1 r = -shootT1 r by ring]; ring
  · dsimp only [optP2]; rw [hexp_d, hexp_nd, ← div_eq_mul_inv]
    exact shoot_quad_eq (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
  · dsimp only [optP2]; rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
    exact shootA_add_B r
  · dsimp only [optP3, shootX2]
    rw [sub_self, neg_zero, Real.exp_zero,
      show (1 - r) + (1 - r) - 2 = -2 * r by ring, show (1 - r) - 1 = -r by ring]
    have hden : 1 - Real.exp (-2 * r) ≠ 0 := by
      rw [show (-2 : ℝ) * r = -r + -r by ring, Real.exp_add, ← sq]; nlinarith [hb.1, hb.2.1]
    rw [sub_add_cancel, mul_right_comm _ (1 / 2 : ℝ), div_mul_cancel₀ _ hden]; ring
  · dsimp only [optP3]
    rw [sub_self, Real.exp_zero, show (1 : ℝ) + (1 - r) - 2 = -(1 - (1 - r)) by ring]; ring

private lemma hasDerivAt_optX_and_optP {r : ℝ} (hr : r ∈ Set.Icc (3 / 10 : ℝ) (2 / 5))
    (hres : shootRes r = 0) (t : ℝ) :
    HasDerivAt (optX r) (academicDyn (optX r t) (optU r t)) t ∧
      HasDerivAt (optP r) (-optX r t + optP r t) t := by
  have hb := shoot_basic_bounds hr
  obtain ⟨hx12, hx23, hp1_t1, hp2_t1, hp2_t2, hp3_t2, -⟩ := opt_matching hr hres
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdx1 : ∀ s, HasDerivAt optX1 (-optX1 s - 3 / 10) s := fun s ↦
    (((hasDerivAt_id' s).neg.exp.const_mul (13 / 10 : ℝ)).sub_const (3 / 10 : ℝ)).congr_deriv
      (by dsimp only [optX1]; simp only [Pi.neg_apply]; ring)
  have hdx2 : ∀ s, HasDerivAt (optX2 r) (-optX2 r s - optP2 r s) s := fun s ↦ by
    have h1 := (((hasDerivAt_const s (1 - r)).sub (hasDerivAt_id' s)).const_mul
      (Real.sqrt 2)).exp.const_mul ((1 + Real.sqrt 2) * shootA r)
    have h2 := (((hasDerivAt_const s (1 - r)).sub (hasDerivAt_id' s)).const_mul
      (-Real.sqrt 2)).exp.const_mul ((1 - Real.sqrt 2) * shootB r)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [optX2, optP2]; simp only [Pi.sub_apply]
    linear_combination -(shootA r * Real.exp (Real.sqrt 2 * (1 - r - s)) +
      shootB r * Real.exp (-Real.sqrt 2 * (1 - r - s))) * hs2_sq
  have hdx3 : ∀ s, HasDerivAt (optX3 r) (-optX3 r s - 1 / 10) s := fun s ↦
    (((((hasDerivAt_id' s).sub_const (1 - r)).neg.exp).const_mul (shootX2 r + 1 / 10)).sub_const
      (1 / 10 : ℝ)).congr_deriv (by dsimp only [optX3]; simp only [Pi.neg_apply]; ring)
  have hdp1 : ∀ s, HasDerivAt (optP1 r) (-optX1 s + optP1 r s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).sub_const (shootT1 r)).exp.const_mul (3 / 5 : ℝ)
    have h2 := ((hasDerivAt_id' s).neg.exp.sub
      ((hasDerivAt_id' s).sub_const (2 * shootT1 r)).exp).const_mul (13 / 20 : ℝ)
    exact ((h1.add h2).sub_const (3 / 10 : ℝ)).congr_deriv
      (by dsimp only [optX1, optP1]; simp only [Pi.neg_apply]; ring)
  have hdp2 : ∀ s, HasDerivAt (optP2 r) (-optX2 r s + optP2 r s) s := fun s ↦ by
    have h1 := (((hasDerivAt_const s (1 - r)).sub (hasDerivAt_id' s)).const_mul
      (Real.sqrt 2)).exp.const_mul (shootA r)
    have h2 := (((hasDerivAt_const s (1 - r)).sub (hasDerivAt_id' s)).const_mul
      (-Real.sqrt 2)).exp.const_mul (shootB r)
    exact (h1.add h2).congr_deriv (by dsimp only [optX2, optP2]; simp only [Pi.sub_apply]; ring)
  have hdp3 : ∀ s, HasDerivAt (optP3 r) (-optX3 r s + optP3 r s) s := fun s ↦ by
    have h1 := (((((hasDerivAt_id' s).sub_const (1 - r)).neg.exp).sub
      (((hasDerivAt_id' s).add_const (1 - r)).sub_const 2).exp)).const_mul
        ((shootX2 r + 1 / 10) * (1 / 2 : ℝ))
    have h2 := ((((hasDerivAt_id' s).sub_const 1).exp).sub_const 1).const_mul (1 / 10 : ℝ)
    exact (h1.add h2).congr_deriv (by dsimp only [optX3, optP3]; simp only [Pi.neg_apply]; ring)
  have hdx_mid : ∀ s, HasDerivAt (fun u ↦ if u ≤ 1 - r then optX2 r u else optX3 r u)
      (if s ≤ 1 - r then -optX2 r s - optP2 r s else -optX3 r s - 1 / 10) s := fun s ↦ by
    rcases lt_trichotomy s (1 - r) with hlt | rfl | hgt
    · rw [ite_pos' hlt.le]; exact hasDerivAt_ite_of_lt hlt (hdx2 s)
    · rw [ite_pos' le_rfl]
      exact hasDerivAt_ite_le hx23 (hdx2 (1 - r)) (by rw [hx23, hp2_t2]; exact hdx3 (1 - r))
    · rw [ite_neg' (not_le_of_gt hgt)]; exact hasDerivAt_ite_of_gt hgt (hdx3 s)
  have hdp_mid : ∀ s, HasDerivAt (fun u ↦ if u ≤ 1 - r then optP2 r u else optP3 r u)
      (if s ≤ 1 - r then -optX2 r s + optP2 r s else -optX3 r s + optP3 r s) s := fun s ↦ by
    rcases lt_trichotomy s (1 - r) with hlt | rfl | hgt
    · rw [ite_pos' hlt.le]; exact hasDerivAt_ite_of_lt hlt (hdp2 s)
    · rw [ite_pos' le_rfl]
      exact hasDerivAt_ite_le (hp2_t2.trans hp3_t2.symm) (hdp2 (1 - r))
        (by rw [hx23, hp2_t2.trans hp3_t2.symm]; exact hdp3 (1 - r))
    · rw [ite_neg' (not_le_of_gt hgt)]; exact hasDerivAt_ite_of_gt hgt (hdp3 s)
  have hT1_lt : shootT1 r < 1 - r := hb.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · rcases lt_trichotomy t (shootT1 r) with hlt | rfl | hgt
    · refine (hasDerivAt_ite_of_lt hlt (hdx1 t)
        (g := fun u ↦ if u ≤ 1 - r then optX2 r u else optX3 r u)).congr_deriv ?_
      simp only [optX, optU, academicDyn_apply, ite_pos' hlt.le]; ring
    · have h2 : HasDerivAt (fun u ↦ if u ≤ 1 - r then optX2 r u else optX3 r u)
          (-optX1 (shootT1 r) - 3 / 10) (shootT1 r) := by
        simpa only [ite_pos' hT1_lt.le, ← hx12, hp2_t1] using hdx_mid (shootT1 r)
      refine (hasDerivAt_ite_le (by rw [ite_pos' hT1_lt.le]; exact hx12)
        (hdx1 (shootT1 r)) h2).congr_deriv ?_
      simp only [optX, optU, academicDyn_apply, ite_pos' le_rfl]; ring
    · refine (hasDerivAt_ite_of_gt hgt (hdx_mid t) (f := optX1)).congr_deriv ?_
      by_cases h2 : t ≤ 1 - r
      · simp only [optX, optP, optU, academicDyn_apply, ite_neg' (not_le_of_gt hgt),
          ite_pos' h2]; ring
      · simp only [optX, optU, academicDyn_apply, ite_neg' (not_le_of_gt hgt), ite_neg' h2]; ring
  · rcases lt_trichotomy t (shootT1 r) with hlt | rfl | hgt
    · refine (hasDerivAt_ite_of_lt hlt (hdp1 t)
        (g := fun u ↦ if u ≤ 1 - r then optP2 r u else optP3 r u)).congr_deriv ?_
      simp only [optX, optP, ite_pos' hlt.le]
    · have h2 : HasDerivAt (fun u ↦ if u ≤ 1 - r then optP2 r u else optP3 r u)
          (-optX1 (shootT1 r) + optP1 r (shootT1 r)) (shootT1 r) := by
        simpa only [ite_pos' hT1_lt.le, ← hx12, hp2_t1, ← hp1_t1] using hdp_mid (shootT1 r)
      refine (hasDerivAt_ite_le (by rw [ite_pos' hT1_lt.le]; exact hp1_t1.trans hp2_t1.symm)
        (hdp1 (shootT1 r)) h2).congr_deriv ?_
      simp only [optX, optP, ite_pos' le_rfl]
    · refine (hasDerivAt_ite_of_gt hgt (hdp_mid t) (f := optP1 r)).congr_deriv ?_
      by_cases h2 : t ≤ 1 - r
      · simp only [optX, optP, ite_neg' (not_le_of_gt hgt), ite_pos' h2]
      · simp only [optX, optP, ite_neg' (not_le_of_gt hgt), ite_neg' h2]

private lemma antitoneOn_optX_and_optP {r : ℝ} (hr : r ∈ Set.Icc (3 / 10 : ℝ) (2 / 5))
    (hres : shootRes r = 0) :
    AntitoneOn (optX r) (Set.Icc (0 : ℝ) 1) ∧ AntitoneOn (optP r) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨hy_lo, -, hx2_lo, -, hA_lo, hB_hi, -, -, -, hT1_pos, hT1_lt, -⟩ := shoot_basic_bounds hr
  obtain ⟨-, hx23, -, -, -, -, -⟩ := opt_matching hr hres
  have hderiv := hasDerivAt_optX_and_optP hr hres
  have hx_cont : Continuous (optX r) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).1.continuousAt
  have hp_cont : Continuous (optP r) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).2.continuousAt
  have hx_anti : AntitoneOn (optX r) (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hx_cont.continuousOn
      (fun t _ ↦ (hderiv t).1.differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).1.deriv]
    by_cases h1 : t ≤ shootT1 r
    · simp only [optX, optU, academicDyn_apply, ite_pos' h1, optX1]; linarith [Real.exp_pos (-t)]
    · by_cases h2 : t ≤ 1 - r
      · simp only [optX, optP, optU, academicDyn_apply, ite_neg' h1, ite_pos' h2, optX2, optP2]
        have hs2 := sqrt_two_bounds
        set e1 := Real.exp (Real.sqrt 2 * (1 - r - t))
        set e2 := Real.exp (-Real.sqrt 2 * (1 - r - t))
        have he1_le : e2 ≤ e1 := Real.exp_le_exp.mpr (by nlinarith [hs2.1])
        have hB_gt : -shootB r < shootA r := by linarith [shootA_add_B r]
        have hcmp : (2 - Real.sqrt 2) * (-shootB r) * e2 ≤ (2 + Real.sqrt 2) * shootA r * e1 :=
          mul_le_mul (by nlinarith) he1_le (Real.exp_pos _).le (by positivity)
        have hrew : -((1 + Real.sqrt 2) * shootA r * e1 + (1 - Real.sqrt 2) * shootB r * e2) +
            -(shootA r * e1 + shootB r * e2) =
            (2 - Real.sqrt 2) * (-shootB r) * e2 - (2 + Real.sqrt 2) * shootA r * e1 := by ring
        linarith
      · simp only [optX, optU, academicDyn_apply, ite_neg' h1, ite_neg' h2, optX3]
        linarith [mul_pos (show (0 : ℝ) < shootX2 r + 1 / 10 by linarith)
          (Real.exp_pos (-(t - (1 - r))))]
  have hp_anti : AntitoneOn (optP r) (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hp_cont.continuousOn
      (fun t _ ↦ (hderiv t).2.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hderiv t).2.deriv]
    by_cases h1 : t ≤ shootT1 r
    · simp only [optX, optP, ite_pos' h1, optX1, optP1]
      have ht₂_lt1 : 1 - r < 1 := by linarith [hr.1]
      have hx1_ge : (37 / 100 : ℝ) < optX1 (shootT1 r) := by
        have hge := hx_anti ⟨hT1_pos.le, (hT1_lt.trans ht₂_lt1).le⟩
          ⟨(hT1_pos.trans hT1_lt).le, ht₂_lt1.le⟩ hT1_lt.le
        have hxt1 : optX r (shootT1 r) = optX1 (shootT1 r) := by
          dsimp only [optX]; rw [ite_pos' le_rfl]
        have hxt2 : optX r (1 - r) = shootX2 r := by
          dsimp only [optX]; rw [ite_neg' (not_le_of_gt hT1_lt), ite_pos' le_rfl, hx23]
          dsimp only [optX3]; rw [sub_self, neg_zero, Real.exp_zero]; ring
        linarith
      have he1 : Real.exp (t - shootT1 r) * Real.exp (-shootT1 r) *
          Real.exp (2 * (shootT1 r - t)) = Real.exp (-t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (t - shootT1 r) * Real.exp (-shootT1 r) =
          Real.exp (t - 2 * shootT1 r) := by rw [← Real.exp_add]; congr 1; ring
      have he_ge1 : (1 : ℝ) ≤ Real.exp (2 * (shootT1 r - t)) := Real.one_le_exp (by linarith)
      have hexp_t1 : (13 / 10 : ℝ) * Real.exp (-shootT1 r) = optX1 (shootT1 r) + 3 / 10 := by
        dsimp only [optX1]; ring
      have hneg_in : (3 / 5 : ℝ) - (13 / 20 : ℝ) * Real.exp (-shootT1 r) *
          (Real.exp (2 * (shootT1 r - t)) + 1) ≤ 0 := by nlinarith [Real.exp_pos (-shootT1 r)]
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (t - shootT1 r)).le hneg_in]
    · by_cases h2 : t ≤ 1 - r
      · simp only [optX, optP, ite_neg' h1, ite_pos' h2, optX2, optP2]
        have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith [mul_pos (mul_pos hs2p (by linarith : 0 < shootA r))
            (Real.exp_pos (Real.sqrt 2 * (1 - r - t))),
          mul_pos (mul_pos hs2p (by linarith : 0 < -shootB r))
            (Real.exp_pos (-Real.sqrt 2 * (1 - r - t)))]
      · simp only [optX, optP, ite_neg' h1, ite_neg' h2, optX3, optP3]
        have he1 : Real.exp (-r) ≤ Real.exp (-(t - (1 - r))) :=
          Real.exp_le_exp.mpr (by linarith [ht_icc.2])
        have he3 : Real.exp (t - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht_icc.2])
        linarith [mul_lt_mul' (show (47 / 100 : ℝ) ≤ shootX2 r + 1 / 10 by linarith)
            (show (66 / 100 : ℝ) < Real.exp (-(t - (1 - r))) by linarith)
            (by norm_num) (by linarith),
          mul_pos (show (0 : ℝ) < shootX2 r + 1 / 10 by linarith)
            (Real.exp_pos (t + (1 - r) - 2))]
  exact ⟨hx_anti, hp_anti⟩

/-! ### Global Pontryagin–Mangasarian optimality and uniqueness -/

/-- **Complete analytical optimal control solution of the constrained academic OCP**:
there exist switching times `0 < t₁ < t₂ < 1`, an admissible state-control pair `(x*, u*)` with
continuous control `u*`, and a `C¹` costate `p*` (`p*(1) = 0`) realizing the three-regime
saturated feedback law `u* = -0.3` on `[0, t₁]`, `u* = -p*` on `[t₁, t₂]`, `u* = -0.1` on
`[t₂, 1]`, such that `(x*, u*)` globally minimizes `academicCost` over all admissible processes. -/
theorem exists_academic_optimal_process :
    ∃ (t₁ t₂ : ℝ) (x_star u_star p_star : ℝ → ℝ),
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
      IsAcademicAdmissible x_star u_star ∧
      ContinuousOn u_star (Set.Icc (0 : ℝ) 1) ∧
      ContDiff ℝ 1 p_star ∧
      p_star 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t₁, u_star t = -3 / 10) ∧
      (∀ t ∈ Set.Icc t₁ t₂, u_star t = -p_star t) ∧
      (∀ t ∈ Set.Icc t₂ 1, u_star t = -1 / 10) ∧
      (∀ x u : ℝ → ℝ, IsAcademicAdmissible x u →
        academicCost x_star u_star ≤ academicCost x u) := by
  obtain ⟨r, hr, hres⟩ := intermediate_value_Icc' (by norm_num : (3 / 10 : ℝ) ≤ 2 / 5)
    shootRes_continuousOn ⟨shootRes_right_neg.le, shootRes_left_pos.le⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hT1_pos, hT1_lt, hx_end⟩ := shoot_basic_bounds hr
  obtain ⟨-, -, hp1_t1, -, hp2_t2, -, hp3_1⟩ := opt_matching hr hres
  have ht₂_lt1 : 1 - r < 1 := by linarith [hr.1]
  have hderiv := hasDerivAt_optX_and_optP hr hres
  have ⟨hx_anti, hp_anti⟩ := antitoneOn_optX_and_optP hr hres
  have hx_cont : Continuous (optX r) := continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).1.continuousAt
  have hp_cont : Continuous (optP r) := continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).2.continuousAt
  have hp_C1 : ContDiff ℝ 1 (optP r) := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hderiv t).2.differentiableAt,
      (by ext t; exact (hderiv t).2.deriv : deriv (optP r) = fun t ↦ -optX r t + optP r t) ▸
        hx_cont.neg.add hp_cont⟩
  have hp_t1 : optP r (shootT1 r) = 3 / 10 := by dsimp only [optP]; rw [ite_pos' le_rfl, hp1_t1]
  have hp_t2 : optP r (1 - r) = 1 / 10 := by
    dsimp only [optP]; rw [ite_neg' (not_le_of_gt hT1_lt), ite_pos' le_rfl, hp2_t2]
  have hp_1 : optP r 1 = 0 := by
    dsimp only [optP]
    rw [ite_neg' (not_le_of_gt (hT1_lt.trans ht₂_lt1)), ite_neg' (not_le_of_gt ht₂_lt1), hp3_1]
  have hu_cont : Continuous (optU r) := by
    refine continuous_const.if_le (hp_cont.neg.if_le continuous_const continuous_id continuous_const
      fun _ h ↦ by simp only [Pi.neg_apply]; rw [h, hp_t2]; norm_num) continuous_id continuous_const
      fun _ h ↦ by rw [h, ite_pos' hT1_lt.le, hp_t1]; norm_num
  have hx_0 : optX r 0 = 1 := by
    dsimp only [optX, optX1]; rw [ite_pos' hT1_pos.le, neg_zero, Real.exp_zero]; norm_num
  have hx_1 : optX r 1 = (shootX2 r + 1 / 10) * Real.exp (-r) - 1 / 10 := by
    dsimp only [optX, optX3]
    rw [ite_neg' (not_le_of_gt (hT1_lt.trans ht₂_lt1)), ite_neg' (not_le_of_gt ht₂_lt1),
      show -(1 - (1 - r)) = -r by ring]
  have hlu : (-3 / 10 : ℝ) ≤ -1 / 10 := by norm_num
  have hu_eq_min : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      optU r t = Dynamics.quadControlMinimizer hlu (1 / 2) (-optP r t) := fun t ht ↦ by
    have ht1_m : shootT1 r ∈ Set.Icc (0 : ℝ) 1 := ⟨hT1_pos.le, (hT1_lt.trans ht₂_lt1).le⟩
    have ht2_m : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨(hT1_pos.trans hT1_lt).le, ht₂_lt1.le⟩
    by_cases h1 : t ≤ shootT1 r
    · have := hp_t1 ▸ hp_anti ht ht1_m h1
      dsimp only [optU]; rw [ite_pos' h1]
      exact (Dynamics.quadControlMinimizer_eq_left_of_le hlu (by norm_num) (by linarith)).symm
    · by_cases h2 : t ≤ 1 - r
      · have hle := hp_t1 ▸ hp_anti ht1_m ht (le_of_not_ge h1)
        have hge := hp_t2 ▸ hp_anti ht ht2_m h2
        dsimp only [optU]; rw [ite_neg' h1, ite_pos' h2]
        have hd := Dynamics.quadControlMinimizer_eq_div_of_mem hlu (B := 1 / 2) (a := -optP r t)
          (by norm_num) ⟨by linarith, by linarith⟩
        linarith
      · have := hp_t2 ▸ hp_anti ht2_m ht (le_of_not_ge h2)
        dsimp only [optU]; rw [ite_neg' h1, ite_neg' h2]
        exact (Dynamics.quadControlMinimizer_eq_right_of_ge hlu (by norm_num) (by linarith)).symm
  have hadm_star : IsAcademicAdmissible (optX r) (optU r) :=
    ⟨⟨hx_0, hx_cont.continuousOn, fun t ht ↦ hu_eq_min t ht ▸
        Dynamics.quadControlMinimizer_mem_Icc hlu (1 / 2) (-optP r t),
      (hx_cont.neg.add hu_cont).intervalIntegrable 0 1,
      (continuous_const.mul ((hx_cont.pow 2).add (hu_cont.pow 2))).intervalIntegrable 0 1,
      ∅, fun t _ ↦ (hderiv t).1⟩,
     fun t ht ↦ ⟨by linarith [hx_anti ht ⟨zero_le_one, le_rfl⟩ ht.2, hx_1],
        by linarith [hx_anti ⟨le_rfl, zero_le_one⟩ ht ht.1, hx_0]⟩⟩
  refine ⟨shootT1 r, 1 - r, optX r, optU r, optP r, hT1_pos, hT1_lt, ht₂_lt1, hadm_star,
    hu_cont.continuousOn, hp_C1, hp_1, ?_, ?_, ?_, ?_⟩
  · intro t ht; dsimp only [optU]; rw [ite_pos' ht.2]
  · intro t ht
    by_cases h1 : t ≤ shootT1 r
    · rw [le_antisymm h1 ht.1]; dsimp only [optU]; rw [ite_pos' le_rfl, hp_t1]; norm_num
    · dsimp only [optU]; rw [ite_neg' h1, ite_pos' ht.2]
  · intro t ht
    by_cases h2 : t ≤ 1 - r
    · rw [le_antisymm h2 ht.1]; dsimp only [optU]
      rw [ite_neg' (not_le_of_gt hT1_lt), ite_pos' le_rfl, hp_t2]; norm_num
    · dsimp only [optU]; rw [ite_neg' (not_le_of_gt (hT1_lt.trans_le ht.1)), ite_neg' h2]
  · intro x u hadm
    rw [academicCost_def, academicCost_def]
    refine Dynamics.bolzaCost_le_of_pontryagin_free_endpoint (p := optP r)
      (p' := fun t ↦ -optX r t + optP r t) (F_p := ∅) zero_le_one hadm_star.1
      hp_cont.continuousOn ((hx_cont.neg.add hp_cont).intervalIntegrable 0 1)
      (fun t _ ↦ (hderiv t).2) ?_ ?_ (fun y ↦ by simp [hp_1]) hadm.1
    · intro t ht v hv
      have hmin : Dynamics.quadControlObjective (1 / 2) (-optP r t)
            ((1 / 2 : ℝ) * optX r t ^ 2 - optP r t * optX r t) (optU r t) ≤
          Dynamics.quadControlObjective (1 / 2) (-optP r t)
            ((1 / 2 : ℝ) * optX r t ^ 2 - optP r t * optX r t) v := by
        rw [hu_eq_min t (Ioo_subset_Icc_self ht)]
        exact isMinOn_iff.mp (Dynamics.isMinOn_quadControlObjective hlu
          (by norm_num : (0 : ℝ) < 1 / 2) (-optP r t)
          ((1 / 2 : ℝ) * optX r t ^ 2 - optP r t * optX r t)) v hv
      simp only [Dynamics.pontryaginHamiltonian_apply, academicLag_apply, academicDyn_apply,
        Dynamics.quadControlObjective_apply, RCLike.inner_apply, conj_trivial] at hmin ⊢
      linarith
    · intro t _ y v _
      simp only [Dynamics.pontryaginHamiltonian_apply, academicLag_apply, academicDyn_apply,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (y - optX r t)]

/-- **Uniqueness of continuous-control optimal processes** for the constrained academic OCP:
any admissible process `(x, u)` with `ContinuousOn u (Icc 0 1)` achieving optimal cost coincides
with `(x_star, u_star)` everywhere on `[0, 1]`. -/
theorem academic_optimal_unique_of_continuous {x_star u_star x u : ℝ → ℝ}
    (hstar_adm : IsAcademicAdmissible x_star u_star)
    (hstar_cont : ContinuousOn u_star (Set.Icc (0 : ℝ) 1))
    (hstar_opt : ∀ x' u' : ℝ → ℝ, IsAcademicAdmissible x' u' →
      academicCost x_star u_star ≤ academicCost x' u')
    (hadm : IsAcademicAdmissible x u)
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hle : academicCost x u ≤ academicCost x_star u_star) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = x_star t ∧ u t = u_star t := by
  obtain ⟨⟨hx_s0, hx_scont, hu_sbox, hf_sint, hL_sint, F_s, hdx_s⟩, hx_sbox⟩ := hstar_adm
  obtain ⟨⟨hx_0, hx_cont, hu_box, hf_int, hL_int, F_x, hdx⟩, hx_box⟩ := hadm
  let x_m : ℝ → ℝ := fun t ↦ (x t + x_star t) / 2
  let u_m : ℝ → ℝ := fun t ↦ (u t + u_star t) / 2
  let diffSq : ℝ → ℝ := fun t ↦ (x t - x_star t) ^ 2 + (u t - u_star t) ^ 2
  have hdiff_cont : ContinuousOn diffSq (Set.Icc (0 : ℝ) 1) :=
    ((hx_cont.sub hx_scont).pow 2).add ((hu_cont.sub hstar_cont).pow 2)
  have hdiff_int : IntervalIntegrable diffSq volume 0 1 :=
    hdiff_cont.intervalIntegrable_of_Icc zero_le_one
  have hL_m_eq : ∀ t, academicLag (x_m t) (u_m t) =
      (academicLag (x t) (u t) + academicLag (x_star t) (u_star t)) / 2 -
        (1 / 8 : ℝ) * diffSq t := fun t ↦ by
    simp only [academicLag_apply, x_m, u_m, diffSq]; ring
  have hadm_m : IsAcademicAdmissible x_m u_m := by
    refine ⟨⟨by dsimp only [x_m]; linarith, (hx_cont.add hx_scont).div_const 2,
      fun t ht ↦ ⟨by dsimp only [u_m]; linarith [(hu_box t ht).1, (hu_sbox t ht).1],
        by dsimp only [u_m]; linarith [(hu_box t ht).2, (hu_sbox t ht).2]⟩, ?_, ?_, F_x ∪ F_s, ?_⟩,
      fun t ht ↦ ⟨by dsimp only [x_m]; linarith [(hx_box t ht).1, (hx_sbox t ht).1],
        by dsimp only [x_m]; linarith [(hx_box t ht).2, (hx_sbox t ht).2]⟩⟩
    · have hf_eq : (fun t ↦ academicDyn (x_m t) (u_m t)) =
          fun t ↦ (academicDyn (x t) (u t) + academicDyn (x_star t) (u_star t)) / 2 := by
        ext t; simp only [academicDyn_apply, x_m, u_m]; ring
      rw [hf_eq]; exact (hf_int.add hf_sint).div_const 2
    · simp_rw [hL_m_eq]
      exact ((hL_int.add hL_sint).div_const 2).sub (hdiff_int.const_mul (1 / 8 : ℝ))
    · intro t ht
      have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 \ (F_x : Set ℝ) :=
        ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_s h))⟩
      have ht2 : t ∈ Set.Ioo (0 : ℝ) 1 \ (F_s : Set ℝ) :=
        ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_x h))⟩
      exact (((hdx t ht1).add (hdx_s t ht2)).div_const 2).congr_deriv
        (by simp only [academicDyn_apply, x_m, u_m]; ring)
  have hcost_m : academicCost x_m u_m =
      (academicCost x u + academicCost x_star u_star) / 2 -
        (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..1, diffSq t := by
    simp only [academicCost_apply]; simp_rw [hL_m_eq]
    rw [intervalIntegral.integral_sub ((hL_int.add hL_sint).div_const 2)
      (hdiff_int.const_mul (1 / 8 : ℝ)), intervalIntegral.integral_div,
      intervalIntegral.integral_add hL_int hL_sint, intervalIntegral.integral_const_mul]
  have hint_le : ∫ t in (0 : ℝ)..1, diffSq t ≤ 0 := by linarith [hstar_opt x_m u_m hadm_m]
  intro t ht; by_contra hne
  have hpos : 0 < diffSq t := by
    dsimp only [diffSq]
    by_cases hx_eq : x t = x_star t
    · have hu_ne : u t ≠ u_star t := fun hu_eq ↦ hne ⟨hx_eq, hu_eq⟩
      linarith [sq_nonneg (x t - x_star t), sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)]
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx_eq), sq_nonneg (u t - u_star t)]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..1, diffSq s := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const hdiff_cont
      (fun s _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨t, ht, hpos⟩
  linarith

end

end Papers.arxiv_2211_14853
