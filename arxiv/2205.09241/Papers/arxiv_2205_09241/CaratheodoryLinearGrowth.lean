module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.CaratheodoryFlow
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier

/-!
# Linear-Growth Carathéodory ODE Flows and Unconditional $W_2$ Uniqueness

This module extends the bounded Carathéodory ODE and continuity-equation well-posedness theory of
`Papers.«arxiv-2205.09241».CaratheodoryFlow` to Carathéodory vector fields satisfying
`IsCaratheodoryUniformLip V T` and a linear spatial growth bound $\|V_t(x)\| \le K_g \|x\| + B_g$
on $[0, T] \times \mathbb{R}^d$, proved under standard Lean axioms for Elamvazhuthi, Gharesifard,
Bertozzi, and Osher (`arXiv:2205.09241v1`):

## Main declarations

* `Papers.«arxiv-2205.09241».projBall`, `Papers.«arxiv-2205.09241».radiallyClampedVecField`,
  `Papers.«arxiv-2205.09241».isCaratheodoryUniformLip_radiallyClamped`,
  `Papers.«arxiv-2205.09241».isUniformlyBoundedOn_radiallyClamped`: radial ball projection and
  radially clamped Carathéodory vector fields.
* `Papers.«arxiv-2205.09241».caratheodoryLinearGrowthFlow`,
  `Papers.«arxiv-2205.09241».caratheodoryLinearGrowthFlow_eq_add_intervalIntegral`,
  `Papers.«arxiv-2205.09241».ae_hasDerivAt_caratheodoryLinearGrowthFlow`,
  `Papers.«arxiv-2205.09241».norm_caratheodoryLinearGrowthFlow_le`,
  `Papers.«arxiv-2205.09241».lipschitzWith_caratheodoryLinearGrowthFlow`: global Carathéodory flow
  under linear spatial growth.
* `Papers.«arxiv-2205.09241».caratheodoryLinearGrowthMeasureCurve`,
  `Papers.«arxiv-2205.09241».isWeakContinuitySolution_caratheodoryLinearGrowthMeasureCurve`,
  `Papers.«arxiv-2205.09241».eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution`:
  existence and unconditional $W_2$-uniqueness of weak continuity-equation solutions without
  global boundedness or compact-support restrictions on candidate solutions.

## Source correspondence

* Section 4 (`\label{sec:ana}`): Proposition 4.4 (`\label{prop:propsu}`), Proposition 4.6
  (`\label{thm:apprne}`), Proposition 4.8 (`\label{prop:peri}`), Theorem 4.1 (`\label{thm:MR}`),
  and Corollary 4.2 (`\label{cor:appctr}`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported Convolution
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09241

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := ℝ → Vec d → Vec d
private abbrev W2 (d : ℕ) := TauCeti.WassersteinSpace 2 (Vec d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev Meas (d : ℕ) := Measure (Vec d)
private noncomputable abbrev lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

private noncomputable def lipConst {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) : ℝ≥0 := Classical.choose hV.2

private lemma lipConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T) :
    ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith (lipConst hV) (V t) := Classical.choose_spec hV.2

private noncomputable def boundConst {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) : ℝ := Classical.choose hC

private lemma boundConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hC : IsUniformlyBoundedOn V T) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ boundConst hC := (Classical.choose_spec hC).2

/-! ### Section 1: Radial ball projection and localized Carathéodory flows -/

section RadialClamp

/-- Radial metric projection onto the closed ball of radius `R` centered at `0`. -/
@[expose] noncomputable def projBall {d : ℕ} (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma projBall_eq_self {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    projBall R x = x :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hx h)

lemma norm_projBall_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projBall R x‖ ≤ R := by
  unfold projBall
  split_ifs with hx
  · exact hx
  · push Not at hx
    have hx0 : 0 < ‖x‖ := hR.trans_lt hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx0.le), div_mul_cancel₀ _ hx0.ne']

lemma norm_projBall_le_norm {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projBall R x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [projBall_eq_self hx]
  · push Not at hx
    exact (norm_projBall_le hR x).trans hx.le

private lemma norm_sub_sq_eucl {d : ℕ} (a b : Vec d) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

lemma lipschitzWith_projBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (projBall (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  suffices hsq : ‖projBall R x - projBall R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    nlinarith [norm_nonneg (projBall R x - projBall R y), norm_nonneg (x - y)]
  have h1ball {u v : Vec d} (hu : ‖u‖ ≤ R) (hv : R < ‖v‖) :
      ‖u - (R / ‖v‖) • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hv0 : 0 < ‖v‖ := hR.trans_lt hv
    set α : ℝ := R / ‖v‖
    have hα0 : 0 ≤ α := div_nonneg hR hv0.le
    have hα1 : α < 1 := (div_lt_one hv0).2 hv
    have hαv : α * ‖v‖ = R := div_mul_cancel₀ _ hv0.ne'
    have hns : ‖α • v‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hα0, hαv]
    rw [norm_sub_sq_eucl, norm_sub_sq_eucl, hns, inner_smul_right]
    have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm u v)
    have huv : inner ℝ u v ≤ R * ‖v‖ := hcs.trans (mul_le_mul_of_nonneg_right hu hv0.le)
    have hdiff :
        (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v) -
          (‖u‖ ^ 2 + R ^ 2 - 2 * (α * inner ℝ u v)) =
        (1 - α) * ((1 + α) * ‖v‖ ^ 2 - 2 * inner ℝ u v) := by
      have hRsq : R ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by rw [← hαv]; ring
      rw [hRsq]; ring
    have hpos : 0 ≤ (1 - α) * ((1 + α) * ‖v‖ ^ 2 - 2 * inner ℝ u v) := by
      refine mul_nonneg (by linarith) ?_
      have h1 : 2 * inner ℝ u v ≤ 2 * (α * ‖v‖ ^ 2) := by
        calc 2 * inner ℝ u v ≤ 2 * (R * ‖v‖) := by linarith
          _ = 2 * (α * ‖v‖ ^ 2) := by rw [← hαv]; ring
      nlinarith [sq_nonneg ‖v‖]
    linarith
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · simp [projBall_eq_self hx, projBall_eq_self hy]
  · push Not at hy
    rw [projBall_eq_self hx, projBall, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hy))]
    exact h1ball hx hy
  · push Not at hx
    rw [projBall, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx)),
      projBall_eq_self hy, norm_sub_rev, norm_sub_rev x y]
    exact h1ball hy hx
  · push Not at hx hy
    have hx0 : 0 < ‖x‖ := hR.trans_lt hx
    have hy0 : 0 < ‖y‖ := hR.trans_lt hy
    set α : ℝ := R / ‖x‖
    set β : ℝ := R / ‖y‖
    have hα0 : 0 ≤ α := div_nonneg hR hx0.le
    have hβ0 : 0 ≤ β := div_nonneg hR hy0.le
    have hα1 : α < 1 := (div_lt_one hx0).2 hx
    have hβ1 : β < 1 := (div_lt_one hy0).2 hy
    have hαx : α * ‖x‖ = R := div_mul_cancel₀ _ hx0.ne'
    have hβy : β * ‖y‖ = R := div_mul_cancel₀ _ hy0.ne'
    rw [projBall, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx)),
      projBall, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hy))]
    change ‖α • x - β • y‖ ^ 2 ≤ ‖x - y‖ ^ 2
    rw [norm_sub_sq_eucl, norm_sub_sq_eucl, norm_smul, norm_smul,
      Real.norm_of_nonneg hα0, Real.norm_of_nonneg hβ0, hαx, hβy,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm x y)
    have h1ab : 0 ≤ 1 - α * β := by nlinarith
    have hdiff :
        (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y) -
          (R ^ 2 + R ^ 2 - 2 * (α * (β * inner ℝ x y))) =
        (‖x‖ - ‖y‖) ^ 2 + 2 * (1 - α * β) * (‖x‖ * ‖y‖ - inner ℝ x y) := by
      have hR2 : R ^ 2 = (α * ‖x‖) * (β * ‖y‖) := by rw [hαx, hβy]; ring
      rw [hR2]; ring
    have hnonneg : 0 ≤ (‖x‖ - ‖y‖) ^ 2 + 2 * (1 - α * β) * (‖x‖ * ‖y‖ - inner ℝ x y) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) h1ab) (sub_nonneg.2 hcs))
    linarith

/-- Radial clamping of a vector field `V` outside the closed ball of radius `R`. -/
@[expose] noncomputable def radiallyClampedVecField {d : ℕ} (R : ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  V t (projBall R x)

@[simp]
theorem radiallyClampedVecField_def {d : ℕ} (R : ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radiallyClampedVecField R V t x = V t (projBall R x) :=
  rfl

lemma isCaratheodoryUniformLip_radiallyClamped {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T R : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hR : 0 ≤ R) :
    IsCaratheodoryUniformLip (radiallyClampedVecField R V) T := by
  refine ⟨fun x ↦ hV.1 (projBall R x), ⟨lipConst hV, fun t ht ↦ ?_⟩⟩
  have hcomp := (lipConst_spec hV t ht).comp (lipschitzWith_projBall hR)
  rw [mul_one] at hcomp
  exact hcomp

lemma isUniformlyBoundedOn_radiallyClamped {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T R B : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V t x‖ ≤ B) :
    IsUniformlyBoundedOn (radiallyClampedVecField R V) T := by
  refine ⟨B, hB0, fun t ht x ↦ hB t ht (projBall R x) ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact norm_projBall_le hR x

lemma caratheodoryFlow_radiallyClamped_mem_ball {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T r₀ B R : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hr₀ : 0 ≤ r₀) (hB0 : 0 ≤ B)
    (hR : R = r₀ + B * T)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V t x‖ ≤ B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryFlow hT
      (isCaratheodoryUniformLip_radiallyClamped hV (by linarith [mul_nonneg hB0 hT]))
      (isUniformlyBoundedOn_radiallyClamped (by linarith [mul_nonneg hB0 hT]) hB0 hB) t x ∈
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  have hR0 : 0 ≤ R := by linarith [mul_nonneg hB0 hT]
  rw [mem_closedBall, dist_zero_right] at hx ⊢
  have hdisp := norm_caratheodoryFlow_sub_le hT
    (isCaratheodoryUniformLip_radiallyClamped hV hR0)
    (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB)
    (fun s hs y ↦ hB s hs (projBall R y) (by
      rw [mem_closedBall, dist_zero_right]
      exact norm_projBall_le hR0 y)) x ht
  have hnorm_tri : ‖caratheodoryFlow hT
      (isCaratheodoryUniformLip_radiallyClamped hV hR0)
      (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB) t x‖ ≤
      ‖caratheodoryFlow hT
        (isCaratheodoryUniformLip_radiallyClamped hV hR0)
        (isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB) t x - x‖ + ‖x‖ := by
    simpa [add_comm] using norm_le_insert' _ x
  have hbt : B * t ≤ B * T := mul_le_mul_of_nonneg_left ht.2 hB0
  linarith [hdisp, hx, hnorm_tri, hbt, hR]

private lemma linearGrowth_ball_bound {d : ℕ} {V : VF d} {T K_g B_g R : ℝ}
    (hK : 0 ≤ K_g) (hB : 0 ≤ B_g) (hR : 0 ≤ R)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ K_g * ‖x‖ + B_g) :
    0 ≤ K_g * R + B_g ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Vec d) R, ‖V t x‖ ≤ K_g * R + B_g := by
  refine ⟨by positivity, fun t ht x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  exact (hlin t ht x).trans (by gcongr)

lemma caratheodoryFlow_radiallyClamped_mem_ball_of_linear_bound {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T r₀ L_g B₀ B R : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hr₀ : 0 ≤ r₀)
    (hLg0 : 0 ≤ L_g) (hB₀0 : 0 ≤ B₀)
    (hR : R = (r₀ + B₀ * T) * Real.exp (L_g * T) + 1)
    (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V t x‖ ≤ B)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖V t x‖ ≤ L_g * ‖x‖ + B₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryFlow hT
      (isCaratheodoryUniformLip_radiallyClamped hV (by rw [hR]; positivity))
      (isUniformlyBoundedOn_radiallyClamped (by rw [hR]; positivity) hB0 hB) t x ∈
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  let hVc := isCaratheodoryUniformLip_radiallyClamped hV hR0
  let hBc := isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB
  let X := caratheodoryFlow hT hVc hBc
  have hcont := continuousOn_caratheodoryFlow_apply hT hVc hBc x
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (a := (0 : ℝ)) (b := T) (C := r₀ + B₀ * T) (u := fun s ↦ ‖X s x‖)
    (k := fun _ ↦ L_g) hcont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (ae_of_all _ fun _ ↦ hLg0)
    (fun s hs ↦ ?_) t ht
  · rw [mem_closedBall, dist_zero_right]
    have hgron1 : ‖X t x‖ ≤ (r₀ + B₀ * T) * Real.exp (L_g * t) := by
      simpa [Real.volume_Ioc, measureReal_def, ENNReal.toReal_ofReal ht.1, mul_comm] using hgron
    have hgron' : ‖X t x‖ ≤ (r₀ + B₀ * T) * Real.exp (L_g * T) :=
      hgron1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hLg0)) (by positivity))
    linarith [hR]
  · have hs0 : 0 ≤ s := hs.1
    have hsT : s ≤ T := hs.2
    have hXs : X s x = x + ∫ τ in (0 : ℝ)..s, radiallyClampedVecField R V τ (X τ x) :=
      caratheodoryFlow_eq_add_intervalIntegral hT hVc hBc x hs
    rw [hXs]
    have h_int_norm :
        ‖∫ τ in (0 : ℝ)..s, radiallyClampedVecField R V τ (X τ x)‖ ≤
          ∫ τ in (0 : ℝ)..s, (B₀ + L_g * ‖X τ x‖) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hs0).trans ?_
      refine intervalIntegral.integral_mono_on hs0
        (intervalIntegrable_vecField_comp hT hVc hBc hcont (left_mem_Icc.2 hT) hs).norm
        (intervalIntegrable_const.add
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hs0).2
            (hcont.norm.integrableOn_Icc.mono_set (Icc_subset_Icc_right hsT))).const_mul _))
        fun τ hτ ↦ ?_
      have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans hsT⟩
      have hproj_mem : projBall R (X τ x) ∈ closedBall (0 : Vec d) R := by
        rw [mem_closedBall, dist_zero_right]; exact norm_projBall_le hR0 _
      have hn1 : ‖radiallyClampedVecField R V τ (X τ x)‖ ≤ L_g * ‖projBall R (X τ x)‖ + B₀ :=
        hlin τ hτ_Icc _ hproj_mem
      have hn2 : L_g * ‖projBall R (X τ x)‖ + B₀ ≤ L_g * ‖X τ x‖ + B₀ := by
        gcongr
        exact norm_projBall_le_norm hR0 _
      linarith [hn1, hn2]
    rw [mem_closedBall, dist_zero_right] at hx
    calc ‖x + ∫ τ in (0 : ℝ)..s, radiallyClampedVecField R V τ (X τ x)‖
        ≤ ‖x‖ + ‖∫ τ in (0 : ℝ)..s, radiallyClampedVecField R V τ (X τ x)‖ := norm_add_le _ _
      _ ≤ r₀ + ∫ τ in (0 : ℝ)..s, (B₀ + L_g * ‖X τ x‖) := add_le_add hx h_int_norm
      _ = r₀ + (B₀ * s + L_g * ∫ τ in (0 : ℝ)..s, ‖X τ x‖) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hs0).2
              (hcont.norm.integrableOn_Icc.mono_set (Icc_subset_Icc_right hsT))).const_mul _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            intervalIntegral.integral_const_mul]
          ring
      _ ≤ r₀ + B₀ * T + ∫ τ in (0 : ℝ)..s, L_g * ‖X τ x‖ := by
          rw [intervalIntegral.integral_const_mul]
          nlinarith
      _ = r₀ + B₀ * T + ∫ τ in (0 : ℝ)..s, (fun _ ↦ L_g) τ * ‖X τ x‖ := rfl

lemma isWeakContinuitySolution_of_radiallyClamped {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T r₀ B R : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))} (hr₀ : 0 ≤ r₀)
    (hsupp : ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
    (hB0 : 0 ≤ B) (hR : R = r₀ + B * T)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V t x‖ ≤ B) :
    IsWeakContinuitySolution V T μ₀
      (caratheodoryMeasureCurve hT.le
        (isCaratheodoryUniformLip_radiallyClamped hV (by linarith [mul_nonneg hB0 hT.le]))
        (isUniformlyBoundedOn_radiallyClamped (by linarith [mul_nonneg hB0 hT.le]) hB0 hB) μ₀) := by
  have hR0 : 0 ≤ R := by linarith [mul_nonneg hB0 hT.le]
  let Vc := radiallyClampedVecField R V
  let hVc := isCaratheodoryUniformLip_radiallyClamped hV hR0
  let hBc := isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB
  let μ := caratheodoryMeasureCurve hT.le hVc hBc μ₀
  have hμc := isWeakContinuitySolution_caratheodoryMeasureCurve hT.le hVc hBc μ₀
  have hae_ball : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂((μ t : Prob d) : Meas d),
      x ∈ closedBall (0 : Vec d) R := by
    intro t ht
    have hfl_lip := lipschitzWith_caratheodoryFlow hT.le hVc hBc (lipConst_spec hVc) t
    rw [ae_iff, ← Set.compl_def, caratheodoryMeasureCurve_coe,
      Measure.map_apply hfl_lip.continuous.measurable isClosed_closedBall.measurableSet.compl]
    have hnull₀ : ((μ₀ : Prob d) : Meas d) (closedBall (0 : Vec d) r₀)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp)
        ((μ₀ : Prob d) : Meas d).measure_compl_support
    refine measure_mono_null (fun x hx ↦ ?_) hnull₀
    intro hxr₀
    exact hx (caratheodoryFlow_radiallyClamped_mem_ball hT.le hV hr₀ hB0 hR hB hxr₀ ht)
  have hae_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂((μ t : Prob d) : Meas d), V t x = Vc t x := by
    intro t ht
    filter_upwards [hae_ball t ht] with x hx
    rw [mem_closedBall, dist_zero_right] at hx
    dsimp only [Vc, radiallyClampedVecField]
    rw [projBall_eq_self hx]
  refine ⟨hμc.1, hμc.2.1.congr (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV) ?_,
    hμc.2.2⟩
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  filter_upwards [hae_eq t ht_icc] with x hx
  simp only [ht_icc, ↓reduceIte]
  exact hx.symm

lemma isWeakContinuitySolution_of_radiallyClamped_linear {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T r₀ L_g B₀ B R : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))} (hr₀ : 0 ≤ r₀)
    (hsupp : ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
    (hLg0 : 0 ≤ L_g) (hB₀0 : 0 ≤ B₀)
    (hR : R = (r₀ + B₀ * T) * Real.exp (L_g * T) + 1)
    (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V t x‖ ≤ B)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖V t x‖ ≤ L_g * ‖x‖ + B₀) :
    IsWeakContinuitySolution V T μ₀
      (caratheodoryMeasureCurve hT.le
        (isCaratheodoryUniformLip_radiallyClamped hV (by rw [hR]; positivity))
        (isUniformlyBoundedOn_radiallyClamped (by rw [hR]; positivity) hB0 hB) μ₀) := by
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  let Vc := radiallyClampedVecField R V
  let hVc := isCaratheodoryUniformLip_radiallyClamped hV hR0
  let hBc := isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB
  let μ := caratheodoryMeasureCurve hT.le hVc hBc μ₀
  have hμc := isWeakContinuitySolution_caratheodoryMeasureCurve hT.le hVc hBc μ₀
  have hae_ball : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂((μ t : Prob d) : Meas d),
      x ∈ closedBall (0 : Vec d) R := by
    intro t ht
    have hfl_lip := lipschitzWith_caratheodoryFlow hT.le hVc hBc (lipConst_spec hVc) t
    rw [ae_iff, ← Set.compl_def, caratheodoryMeasureCurve_coe,
      Measure.map_apply hfl_lip.continuous.measurable isClosed_closedBall.measurableSet.compl]
    have hnull₀ : ((μ₀ : Prob d) : Meas d) (closedBall (0 : Vec d) r₀)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp)
        ((μ₀ : Prob d) : Meas d).measure_compl_support
    refine measure_mono_null (fun x hx ↦ ?_) hnull₀
    intro hxr₀
    exact hx (caratheodoryFlow_radiallyClamped_mem_ball_of_linear_bound hT.le hV hr₀ hLg0 hB₀0
      hR hB0 hB hlin hxr₀ ht)
  have hae_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂((μ t : Prob d) : Meas d), V t x = Vc t x := by
    intro t ht
    filter_upwards [hae_ball t ht] with x hx
    rw [mem_closedBall, dist_zero_right] at hx
    dsimp only [Vc, radiallyClampedVecField]
    rw [projBall_eq_self hx]
  refine ⟨hμc.1, hμc.2.1.congr (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV) ?_,
    hμc.2.2⟩
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  filter_upwards [hae_eq t ht_icc] with x hx
  simp only [ht_icc, ↓reduceIte]
  exact hx.symm

lemma dist_caratheodoryMeasureCurve_radiallyClamped_le {d : ℕ}
    {V₁ V₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T r₀ B R δ : ℝ} (hT : 0 < T)
    (hV₁ : IsCaratheodoryUniformLip V₁ T) (hV₂ : IsCaratheodoryUniformLip V₂ T)
    (hr₀ : 0 ≤ r₀) (hB0 : 0 ≤ B) (hR : R = r₀ + B * T)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V₁ t x‖ ≤ B)
    (hB₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖V₂ t x‖ ≤ B)
    {L : ℝ≥0} (hL₁ : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V₁ t))
    (hδ0 : 0 ≤ δ)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖V₁ t x - V₂ t x‖ ≤ δ)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp : ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (caratheodoryMeasureCurve hT.le
        (isCaratheodoryUniformLip_radiallyClamped hV₁ (by linarith [mul_nonneg hB0 hT.le]))
        (isUniformlyBoundedOn_radiallyClamped (by linarith [mul_nonneg hB0 hT.le]) hB0 hB₁) μ₀ t)
      (caratheodoryMeasureCurve hT.le
        (isCaratheodoryUniformLip_radiallyClamped hV₂ (by linarith [mul_nonneg hB0 hT.le]))
        (isUniformlyBoundedOn_radiallyClamped (by linarith [mul_nonneg hB0 hT.le]) hB0 hB₂) μ₀ t) ≤
      (δ * T) * Real.exp ((L : ℝ) * T) := by
  have hR0 : 0 ≤ R := by linarith [mul_nonneg hB0 hT.le]
  let hVc₁ := isCaratheodoryUniformLip_radiallyClamped hV₁ hR0
  let hBc₁ := isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB₁
  let hVc₂ := isCaratheodoryUniformLip_radiallyClamped hV₂ hR0
  let hBc₂ := isUniformlyBoundedOn_radiallyClamped hR0 hB0 hB₂
  let X₁ := caratheodoryFlow hT.le hVc₁ hBc₁
  let X₂ := caratheodoryFlow hT.le hVc₂ hBc₂
  let μ₀M : Meas d := (μ₀ : Prob d)
  have hflow_le {x : Vec d} (hx : x ∈ closedBall (0 : Vec d) r₀) :
      ‖X₁ t x - X₂ t x‖ ≤ (δ * T) * Real.exp ((L : ℝ) * T) := by
    have hcont1 := continuousOn_caratheodoryFlow_apply hT.le hVc₁ hBc₁ x
    have hcont2 := continuousOn_caratheodoryFlow_apply hT.le hVc₂ hBc₂ x
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (a := (0 : ℝ)) (b := T) (C := δ * T) (u := fun s ↦ ‖X₁ s x - X₂ s x‖)
      (k := fun _ ↦ (L : ℝ)) (hcont1.sub hcont2).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ae_of_all _ fun _ ↦ L.coe_nonneg)
      (fun s hs ↦ ?_) t ht
    · have hgron1 : ‖X₁ t x - X₂ t x‖ ≤ (δ * T) * Real.exp ((L : ℝ) * t) := by
        simpa [Real.volume_Ioc, measureReal_def, ENNReal.toReal_ofReal ht.1, mul_comm] using hgron
      exact hgron1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg))
        (mul_nonneg hδ0 hT.le))
    · have hs0 : 0 ≤ s := hs.1
      have hsT : s ≤ T := hs.2
      dsimp only [X₁, X₂]
      rw [caratheodoryFlow_eq_add_intervalIntegral hT.le hVc₁ hBc₁ x hs,
        caratheodoryFlow_eq_add_intervalIntegral hT.le hVc₂ hBc₂ x hs,
        add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub
          (intervalIntegrable_vecField_comp hT.le hVc₁ hBc₁ hcont1 (left_mem_Icc.2 hT.le) hs)
          (intervalIntegrable_vecField_comp hT.le hVc₂ hBc₂ hcont2 (left_mem_Icc.2 hT.le) hs)]
      have hint_diff :
          IntervalIntegrable
            (fun τ ↦ radiallyClampedVecField R V₁ τ (X₁ τ x) -
              radiallyClampedVecField R V₂ τ (X₂ τ x))
            volume 0 s :=
        (intervalIntegrable_vecField_comp hT.le hVc₁ hBc₁ hcont1 (left_mem_Icc.2 hT.le) hs).sub
          (intervalIntegrable_vecField_comp hT.le hVc₂ hBc₂ hcont2 (left_mem_Icc.2 hT.le) hs)
      have hint_sub : IntervalIntegrable (fun τ ↦ ‖X₁ τ x - X₂ τ x‖) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).2
          ((hcont1.sub hcont2).norm.integrableOn_Icc.mono_set (Icc_subset_Icc_right hsT))
      have hint_mono :
          ‖∫ τ in (0 : ℝ)..s,
              (radiallyClampedVecField R V₁ τ (X₁ τ x) -
                radiallyClampedVecField R V₂ τ (X₂ τ x))‖ ≤
            ∫ τ in (0 : ℝ)..s, (δ + (L : ℝ) * ‖X₁ τ x - X₂ τ x‖) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs0).trans ?_
        refine intervalIntegral.integral_mono_on hs0 hint_diff.norm
          (intervalIntegrable_const.add (hint_sub.const_mul _)) fun τ hτ ↦ ?_
        have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans hsT⟩
        have h1_ball := caratheodoryFlow_radiallyClamped_mem_ball hT.le hV₁ hr₀ hB0 hR hB₁ hx hτ_Icc
        have h2_ball := caratheodoryFlow_radiallyClamped_mem_ball hT.le hV₂ hr₀ hB0 hR hB₂ hx hτ_Icc
        rw [mem_closedBall, dist_zero_right] at h1_ball h2_ball
        have hc1 : radiallyClampedVecField R V₁ τ (X₁ τ x) = V₁ τ (X₁ τ x) := by
          dsimp only [radiallyClampedVecField]
          rw [projBall_eq_self h1_ball]
        have hc2 : radiallyClampedVecField R V₂ τ (X₂ τ x) = V₂ τ (X₂ τ x) := by
          dsimp only [radiallyClampedVecField]
          rw [projBall_eq_self h2_ball]
        rw [hc1, hc2]
        have hlip : ‖V₁ τ (X₁ τ x) - V₁ τ (X₂ τ x)‖ ≤ (L : ℝ) * ‖X₁ τ x - X₂ τ x‖ := by
          simpa [dist_eq_norm] using (hL₁ τ hτ_Icc).dist_le_mul (X₁ τ x) (X₂ τ x)
        have hd2 : ‖V₁ τ (X₂ τ x) - V₂ τ (X₂ τ x)‖ ≤ δ :=
          hdiff τ hτ_Icc (X₂ τ x) (by rw [mem_closedBall, dist_zero_right]; exact h2_ball)
        calc ‖V₁ τ (X₁ τ x) - V₂ τ (X₂ τ x)‖
            ≤ ‖V₁ τ (X₁ τ x) - V₁ τ (X₂ τ x)‖ + ‖V₁ τ (X₂ τ x) - V₂ τ (X₂ τ x)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (L : ℝ) * ‖X₁ τ x - X₂ τ x‖ + δ := add_le_add hlip hd2
          _ = δ + (L : ℝ) * ‖X₁ τ x - X₂ τ x‖ := add_comm _ _
      refine hint_mono.trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint_sub.const_mul _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
      have hsδ : s * δ ≤ δ * T := (mul_comm s δ).trans_le (mul_le_mul_of_nonneg_left hsT hδ0)
      linarith [hsδ]
  let M_err : ℝ := (δ * T) * Real.exp ((L : ℝ) * T)
  have hM_nn : 0 ≤ M_err := by positivity
  have hft := lipschitzWith_caratheodoryFlow hT.le hVc₁ hBc₁ (lipConst_spec hVc₁) t
  have hgt := lipschitzWith_caratheodoryFlow hT.le hVc₂ hBc₂ (lipConst_spec hVc₂) t
  have hae_pt : ∀ᵐ x ∂μ₀M, edist (X₁ t x) (X₂ t x) ^ (2 : ℝ) ≤ ENNReal.ofReal (M_err ^ 2) := by
    have hnull₀ : μ₀M (closedBall (0 : Vec d) r₀)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp) μ₀M.measure_compl_support
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull₀
    intro hxr₀
    apply hx
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hflow_le hxr₀) 2)
  have heLp : eLpNorm (fun x ↦ edist (X₁ t x) (X₂ t x)) 2 μ₀M ^ (2 : ℝ) =
      ∫⁻ x, edist (X₁ t x) (X₂ t x) ^ (2 : ℝ) ∂μ₀M := by
    rw [TauCeti.eLpNorm_eq_lintegral_rpow (μ := μ₀M) (p := 2) (by norm_num) ENNReal.coe_ne_top
      (hft.continuous.measurable.edist hgt.continuous.measurable).aemeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  have hsq_ed :
      edist (caratheodoryMeasureCurve hT.le hVc₁ hBc₁ μ₀ t)
        (caratheodoryMeasureCurve hT.le hVc₂ hBc₂ μ₀ t) ^ (2 : ℝ) ≤
      ENNReal.ofReal (M_err ^ 2) := by
    rw [TauCeti.WassersteinSpace.edist_def, caratheodoryMeasureCurve_coe,
      caratheodoryMeasureCurve_coe]
    refine ((ENNReal.rpow_le_rpow (wassersteinEDist_map_map_le μ₀M hft.continuous.measurable
      hgt.continuous.measurable 2) (by norm_num)).trans_eq heLp).trans ?_
    exact (lintegral_mono_ae hae_pt).trans_eq (by simp)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq_ed
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.rpow_two, ENNReal.toReal_pow, ← dist_edist] at h1
  dsimp only [M_err] at h1
  exact (Real.le_sqrt_of_sq_le h1).trans_eq (Real.sqrt_sq (by positivity))

end RadialClamp

/-! ### Section 2: Global Carathéodory flows under linear growth -/

section LinearGrowthFlow

private noncomputable def linRadius (T K_g B_g r : ℝ) : ℝ :=
  (r + B_g * T) * Real.exp (K_g * T) + 1

private lemma linRadius_nonneg (K_g : ℝ) {T B_g r : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B_g)
    (hr : 0 ≤ r) : 0 ≤ linRadius T K_g B_g r := by
  dsimp only [linRadius]; positivity

private lemma linRadius_mono {T K_g B_g r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    linRadius T K_g B_g r₁ ≤ linRadius T K_g B_g r₂ := by
  dsimp only [linRadius]; gcongr

private lemma clampedLip {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) {R : ℝ} (hR : 0 ≤ R) :
    IsCaratheodoryUniformLip (radiallyClampedVecField R V) T :=
  isCaratheodoryUniformLip_radiallyClamped hV hR

private lemma clampedBdd {d : ℕ} {V : VF d} {T K_g B_g : ℝ}
    (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    {R : ℝ} (hR : 0 ≤ R) :
    IsUniformlyBoundedOn (radiallyClampedVecField R V) T :=
  isUniformlyBoundedOn_radiallyClamped hR (linearGrowth_ball_bound hK hB hR hlin).1
    (linearGrowth_ball_bound hK hB hR hlin).2

private lemma caratheodoryFlow_clamped_indep {d : ℕ} {V : VF d} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    {r R₁ R₂ : ℝ} (hr : 0 ≤ r) (hR₁ : R₁ = linRadius T K_g B_g r) (hR₁₂ : R₁ ≤ R₂)
    {x₀ : Vec d} (hx₀ : ‖x₀‖ ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hR₁_nn : 0 ≤ R₁) (hR₂_nn : 0 ≤ R₂) :
    caratheodoryFlow hT (clampedLip hV hR₁_nn) (clampedBdd hK hB hlin hR₁_nn) t x₀ =
      caratheodoryFlow hT (clampedLip hV hR₂_nn) (clampedBdd hK hB hlin hR₂_nn) t x₀ := by
  let hV₁ := clampedLip hV hR₁_nn; let hC₁ := clampedBdd hK hB hlin hR₁_nn
  let hV₂ := clampedLip hV hR₂_nn; let hC₂ := clampedBdd hK hB hlin hR₂_nn
  let y₁ : ℝ → Vec d := fun s ↦ caratheodoryFlow hT hV₁ hC₁ s x₀
  let y₂ : ℝ → Vec d := fun s ↦ caratheodoryFlow hT hV₂ hC₂ s x₀
  have hmem₁ : ∀ s ∈ Icc (0 : ℝ) T, ‖y₁ s‖ ≤ R₁ := fun s hs ↦ by
    have hmem := caratheodoryFlow_radiallyClamped_mem_ball_of_linear_bound hT hV hr hK hB hR₁
      (linearGrowth_ball_bound hK hB hR₁_nn hlin).1
      (linearGrowth_ball_bound hK hB hR₁_nn hlin).2
      (fun τ hτ z _ ↦ hlin τ hτ z) (mem_closedBall_zero_iff.2 hx₀) hs
    simpa [y₁, mem_closedBall_zero_iff, hV₁, hC₁, clampedLip, clampedBdd] using hmem
  have heq₂ : ∀ s ∈ Icc (0 : ℝ) T,
      y₁ s = x₀ + ∫ τ in (0 : ℝ)..s, radiallyClampedVecField R₂ V τ (y₁ τ) := by
    intro s hs
    have h1 := caratheodoryFlow_eq_add_intervalIntegral hT hV₁ hC₁ x₀ hs
    refine h1.trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_))
    rw [uIcc_of_le hs.1] at hτ
    have hn₁ : ‖y₁ τ‖ ≤ R₁ := hmem₁ τ ⟨hτ.1, hτ.2.trans hs.2⟩
    have h1y : radiallyClampedVecField R₁ V τ (y₁ τ) = V τ (y₁ τ) := by
      dsimp only [radiallyClampedVecField]; rw [projBall_eq_self hn₁]
    have h2y : radiallyClampedVecField R₂ V τ (y₁ τ) = V τ (y₁ τ) := by
      dsimp only [radiallyClampedVecField]; rw [projBall_eq_self (hn₁.trans hR₁₂)]
    exact h1y.trans h2y.symm
  have hcar₂ : ODE.IsCaratheodoryLipschitzOn (radiallyClampedVecField R₂ V) 0 T
      (fun _ ↦ (lipConst hV₂ : ℝ)) :=
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ (lipConst hV₂).coe_nonneg,
      fun z ↦ (hV₂.1 z).aestronglyMeasurable,
      (integrableOn_const (C := boundConst hC₂) (hs := measure_Icc_lt_top.ne)).mono'
        (hV₂.1 0).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun τ hτ ↦ boundConst_spec hC₂ τ hτ 0)),
      (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ x y ↦ by
        simpa [dist_eq_norm] using (lipConst_spec hV₂ τ hτ).dist_le_mul x y)⟩
  have huniq₁ := hcar₂.eqOn_forwardSol_of_eq_add_intervalIntegral
    (continuousOn_caratheodoryFlow_apply hT hV₁ hC₁ x₀) heq₂ ht
  have huniq₂ := hcar₂.eqOn_forwardSol_of_eq_add_intervalIntegral
    (continuousOn_caratheodoryFlow_apply hT hV₂ hC₂ x₀)
    (fun s hs ↦ caratheodoryFlow_eq_add_intervalIntegral hT hV₂ hC₂ x₀ hs) ht
  exact huniq₁.trans huniq₂.symm

/-- Global forward Carathéodory ODE flow `X t x` under linear spatial growth
`‖V t x‖ ≤ K_g * ‖x‖ + B_g` on `[0, T]`, solving `X 0 x = x` and
`X t x = x + ∫ s in 0..t, V s (X s x)` for all `t ∈ [0, T]`. -/
noncomputable def caratheodoryLinearGrowthFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  caratheodoryFlow hT
    (clampedLip hV (linRadius_nonneg K_g hT hB (norm_nonneg x₀)))
    (clampedBdd hK hB hlin (linRadius_nonneg K_g hT hB (norm_nonneg x₀)))
    (max 0 (min T t)) x₀

private lemma clamp_eq_self_of_mem {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : max 0 (min T t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma flowLG_eq_clamped {d : ℕ} {V : VF d} {T K_g B_g r : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (hr : 0 ≤ r) {x₀ : Vec d} (hx₀ : ‖x₀‖ ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀ =
      caratheodoryFlow hT
        (clampedLip hV (linRadius_nonneg K_g hT hB hr))
        (clampedBdd hK hB hlin (linRadius_nonneg K_g hT hB hr)) t x₀ := by
  dsimp only [caratheodoryLinearGrowthFlow]
  rw [clamp_eq_self_of_mem ht]
  exact caratheodoryFlow_clamped_indep hT hV hK hB hlin (norm_nonneg x₀) rfl
    (linRadius_mono hx₀) le_rfl ht
    (linRadius_nonneg K_g hT hB (norm_nonneg x₀)) (linRadius_nonneg K_g hT hB hr)

@[simp, grind =]
theorem caratheodoryLinearGrowthFlow_zero {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    caratheodoryLinearGrowthFlow hT hV hK hB hlin 0 x₀ = x₀ := by
  dsimp only [caratheodoryLinearGrowthFlow]
  rw [clamp_eq_self_of_mem (left_mem_Icc.2 hT), caratheodoryFlow_zero]

theorem continuousOn_caratheodoryLinearGrowthFlow_apply {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀) (Icc (0 : ℝ) T) :=
  (continuousOn_caratheodoryFlow_apply hT
    (clampedLip hV (linRadius_nonneg K_g hT hB (norm_nonneg x₀)))
    (clampedBdd hK hB hlin (linRadius_nonneg K_g hT hB (norm_nonneg x₀))) x₀).congr
    fun _ ht ↦ by dsimp only [caratheodoryLinearGrowthFlow]; rw [clamp_eq_self_of_mem ht]

theorem absolutelyContinuousOnInterval_caratheodoryLinearGrowthFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀) 0 T :=
  (absolutelyContinuousOnInterval_caratheodoryFlow hT
    (clampedLip hV (linRadius_nonneg K_g hT hB (norm_nonneg x₀)))
    (clampedBdd hK hB hlin (linRadius_nonneg K_g hT hB (norm_nonneg x₀))) x₀).congr
    fun _ ht ↦ by
      dsimp only [caratheodoryLinearGrowthFlow]
      rw [clamp_eq_self_of_mem ((uIcc_of_le hT) ▸ ht)]

theorem norm_caratheodoryLinearGrowthFlow_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀‖ ≤
      (‖x₀‖ + B_g * T) * Real.exp (K_g * T) + 1 := by
  let R := linRadius T K_g B_g ‖x₀‖
  have hR0 := linRadius_nonneg K_g hT hB (norm_nonneg x₀)
  have hmem := caratheodoryFlow_radiallyClamped_mem_ball_of_linear_bound hT hV (norm_nonneg x₀)
    hK hB (rfl : R = _) (linearGrowth_ball_bound hK hB hR0 hlin).1
    (linearGrowth_ball_bound hK hB hR0 hlin).2 (fun τ hτ z _ ↦ hlin τ hτ z)
    (mem_closedBall_zero_iff.2 le_rfl) ht
  simpa [caratheodoryLinearGrowthFlow, clamp_eq_self_of_mem ht, mem_closedBall_zero_iff,
    clampedLip, clampedBdd, R, linRadius] using hmem

theorem caratheodoryLinearGrowthFlow_eq_add_intervalIntegral {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀ =
      x₀ + ∫ s in (0 : ℝ)..t,
        V s (caratheodoryLinearGrowthFlow hT hV hK hB hlin s x₀) := by
  have hR0 := linRadius_nonneg K_g hT hB (norm_nonneg x₀)
  have h1 := caratheodoryFlow_eq_add_intervalIntegral hT (clampedLip hV hR0)
    (clampedBdd hK hB hlin hR0) x₀ ht
  rw [caratheodoryLinearGrowthFlow, clamp_eq_self_of_mem ht, h1]
  refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le ht.1] at hs
  have hs_icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hnorm : ‖caratheodoryFlow hT (clampedLip hV hR0) (clampedBdd hK hB hlin hR0) s x₀‖ ≤
      linRadius T K_g B_g ‖x₀‖ := by
    have h2 := norm_caratheodoryLinearGrowthFlow_le hT hV hK hB hlin x₀ hs_icc
    dsimp only [caratheodoryLinearGrowthFlow] at h2
    rwa [clamp_eq_self_of_mem hs_icc] at h2
  dsimp only [caratheodoryLinearGrowthFlow]
  rw [clamp_eq_self_of_mem hs_icc]
  change radiallyClampedVecField (linRadius T K_g B_g ‖x₀‖) V s _ = V s _
  dsimp only [radiallyClampedVecField]
  rw [projBall_eq_self hnorm]

theorem ae_hasDerivAt_caratheodoryLinearGrowthFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun s ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin s x₀)
        (V t (caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀)) t := by
  have hR0 := linRadius_nonneg K_g hT hB (norm_nonneg x₀)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
    (ae_hasDerivAt_caratheodoryFlow hT (clampedLip hV hR0) (clampedBdd hK hB hlin hR0) x₀),
    compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.2 (measure_singleton T)] with t ht ht0 htT ht_icc
  have hnorm : ‖caratheodoryFlow hT (clampedLip hV hR0) (clampedBdd hK hB hlin hR0) t x₀‖ ≤
      linRadius T K_g B_g ‖x₀‖ := by
    have h2 := norm_caratheodoryLinearGrowthFlow_le hT hV hK hB hlin x₀ ht_icc
    dsimp only [caratheodoryLinearGrowthFlow] at h2
    rwa [clamp_eq_self_of_mem ht_icc] at h2
  have ht' := ht ht_icc
  dsimp only [radiallyClampedVecField] at ht'
  rw [projBall_eq_self hnorm] at ht'
  dsimp only [caratheodoryLinearGrowthFlow]
  rw [clamp_eq_self_of_mem ht_icc]
  exact ht'.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Ioo_mem_nhds (ht_icc.1.lt_of_ne' ht0) (ht_icc.2.lt_of_ne htT)) fun s hs ↦ by
      rw [clamp_eq_self_of_mem (Ioo_subset_Icc_self hs)])

theorem lipschitzWith_caratheodoryLinearGrowthFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t)) (t : ℝ) :
    LipschitzWith (Real.exp ((L : ℝ) * T)).toNNReal
      (fun x₀ ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  let tc := max (0 : ℝ) (min T t)
  have htc : tc ∈ Icc (0 : ℝ) T := clamp_mem hT t
  have hcl (z : Vec d) :
      caratheodoryLinearGrowthFlow hT hV hK hB hlin t z =
        caratheodoryLinearGrowthFlow hT hV hK hB hlin tc z := by
    dsimp only [caratheodoryLinearGrowthFlow]
    rw [clamp_eq_self_of_mem htc]
  let r := max ‖x‖ ‖y‖
  have hr : 0 ≤ r := le_max_of_le_left (norm_nonneg x)
  let R := linRadius T K_g B_g r
  have hR0 := linRadius_nonneg K_g hT hB hr
  rw [hcl x, hcl y,
    flowLG_eq_clamped hT hV hK hB hlin hr (le_max_left _ _) htc,
    flowLG_eq_clamped hT hV hK hB hlin hr (le_max_right _ _) htc]
  have hLR : ∀ s ∈ Icc (0 : ℝ) T, LipschitzWith L (radiallyClampedVecField R V s) :=
    fun s hs ↦ by
      have h1 := (hL s hs).comp (lipschitzWith_projBall hR0)
      rw [mul_one] at h1
      exact h1
  exact (norm_caratheodoryFlow_sub_flow_le hT (clampedLip hV hR0) (clampedBdd hK hB hlin hR0)
    hLR x y htc).trans (by gcongr; exact htc.2)

theorem continuous_uncurry_caratheodoryLinearGrowthFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g) :
    Continuous (uncurry (caratheodoryLinearGrowthFlow hT hV hK hB hlin)) := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ ↦ ?_
  have hcont_t : Continuous fun t ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀ := by
    have hfun : (fun t ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin t x₀) =
        (Icc (0 : ℝ) T).domRestrict
          (fun s ↦ caratheodoryLinearGrowthFlow hT hV hK hB hlin s x₀) ∘
            fun t ↦ ⟨max 0 (min T t), clamp_mem hT t⟩ := by
      ext t; simp only [Function.comp_apply, Set.domRestrict_apply,
        caratheodoryLinearGrowthFlow, clamp_eq_self_of_mem (clamp_mem hT t)]
    rw [hfun]
    exact (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_caratheodoryLinearGrowthFlow_apply hT hV hK hB hlin x₀)).comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  refine tendsto_const_nhds.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) (by
    simpa using (tendsto_const_nhds (x := Real.exp ((lipConst hV : ℝ) * T)).mul
      ((continuous_snd.sub (continuous_const (y := x₀))).norm.tendsto (t₀, x₀))).add
      (((hcont_t.comp continuous_fst).sub
        (continuous_const (y := caratheodoryLinearGrowthFlow hT hV hK hB hlin t₀ x₀))).norm.tendsto
          (t₀, x₀))))
  dsimp only [uncurry]; rw [dist_comm, dist_eq_norm]
  have h1 := (lipschitzWith_caratheodoryLinearGrowthFlow hT hV hK hB hlin
    (lipConst_spec hV) p.1).dist_le_mul p.2 x₀
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h1
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (caratheodoryLinearGrowthFlow hT hV hK hB hlin p.1 p.2)
    (caratheodoryLinearGrowthFlow hT hV hK hB hlin p.1 x₀)
    (caratheodoryLinearGrowthFlow hT hV hK hB hlin t₀ x₀)]

/-- Pushforward curve in `WassersteinSpace 2 ℝ^d` along the linear-growth Carathéodory flow. -/
noncomputable def caratheodoryLinearGrowthMeasureCurve {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.map (p := 2)
    (caratheodoryLinearGrowthFlow hT hV hK hB hlin t)
    (fun _ ↦ measurable_edist_right)
    (lipschitzWith_caratheodoryLinearGrowthFlow hT hV hK hB hlin
      (Classical.choose_spec hV.2) t).continuous.measurable
    (lipschitzWith_caratheodoryLinearGrowthFlow hT hV hK hB hlin
      (Classical.choose_spec hV.2) t) μ₀

@[simp]
theorem caratheodoryLinearGrowthMeasureCurve_coe {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ((caratheodoryLinearGrowthMeasureCurve hT hV hK hB hlin μ₀ t :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) =
      ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))).map
        (caratheodoryLinearGrowthFlow hT hV hK hB hlin t) := by
  rw [caratheodoryLinearGrowthMeasureCurve, TauCeti.WassersteinSpace.coe_map,
    ProbabilityMeasure.toMeasure_map]

private lemma memLp_norm_two_of_w2 {d : ℕ} (μ₀ : W2 d) :
    MemLp (fun x : Vec d ↦ ‖x‖) 2 ((μ₀ : Prob d) : Meas d) :=
  μ₀.hasFiniteMoment.memLp_id.norm

private lemma integrable_norm_of_w2 {d : ℕ} (μ₀ : W2 d) :
    Integrable (fun x : Vec d ↦ ‖x‖) ((μ₀ : Prob d) : Meas d) :=
  memLp_one_iff_integrable.1 ((memLp_norm_two_of_w2 μ₀).mono_exponent one_le_two)

private lemma integrable_affine_sq_of_w2 {d : ℕ} (μ₀ : W2 d) (a b : ℝ) :
    Integrable (fun x : Vec d ↦ (a * ‖x‖ + b) ^ 2) ((μ₀ : Prob d) : Meas d) := by
  have hm := ((memLp_norm_two_of_w2 μ₀).const_mul a).add (memLp_const b)
  exact Integrable.congr ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
    (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

theorem isWeakContinuitySolution_caratheodoryLinearGrowthMeasureCurve {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    IsWeakContinuitySolution V T μ₀
      (caratheodoryLinearGrowthMeasureCurve hT hV hK hB hlin μ₀) := by
  let X := caratheodoryLinearGrowthFlow hT hV hK hB hlin
  let μ := caratheodoryLinearGrowthMeasureCurve hT hV hK hB hlin μ₀
  let μ₀M : Meas d := (μ₀ : Prob d)
  let A : ℝ := K_g * Real.exp (K_g * T)
  let B : ℝ := K_g * ((B_g * T) * Real.exp (K_g * T) + 1) + B_g
  have hAB (x : Vec d) :
      K_g * ((‖x‖ + B_g * T) * Real.exp (K_g * T) + 1) + B_g = A * ‖x‖ + B := by
    dsimp only [A, B]; ring
  have hdisp_le {x : Vec d} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖X t x - X s x‖ ≤ (A * ‖x‖ + B) * |t - s| := by
    let r := ‖x‖
    let R := linRadius T K_g B_g r
    have hr0 : 0 ≤ r := norm_nonneg x
    have hR0 := linRadius_nonneg K_g hT hB hr0
    rw [← hAB x]
    dsimp only [X]
    rw [flowLG_eq_clamped hT hV hK hB hlin hr0 le_rfl ht,
      flowLG_eq_clamped hT hV hK hB hlin hr0 le_rfl hs]
    exact norm_caratheodoryFlow_sub_caratheodoryFlow_le hT (clampedLip hV hR0)
      (clampedBdd hK hB hlin hR0) (fun τ hτ y ↦ (linearGrowth_ball_bound hK hB hR0 hlin).2 τ hτ
        (projBall R y) (mem_closedBall_zero_iff.2 (norm_projBall_le hR0 y))) x hs ht
  have hdist_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
      dist (μ t) (μ s) ≤ Real.sqrt (∫ x, (A * ‖x‖ + B) ^ 2 ∂μ₀M) * |t - s| := by
    have hft := lipschitzWith_caratheodoryLinearGrowthFlow hT hV hK hB hlin (lipConst_spec hV) t
    have hfs := lipschitzWith_caratheodoryLinearGrowthFlow hT hV hK hB hlin (lipConst_spec hV) s
    have hI := integrable_affine_sq_of_w2 μ₀ A B
    have hI_nn : 0 ≤ ∫ x, (A * ‖x‖ + B) ^ 2 ∂μ₀M := integral_nonneg fun _ ↦ sq_nonneg _
    rw [dist_edist]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (b := ENNReal.ofReal
        (Real.sqrt (∫ x, (A * ‖x‖ + B) ^ 2 ∂μ₀M) * |t - s|)) ?_).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    rw [TauCeti.WassersteinSpace.edist_def, caratheodoryLinearGrowthMeasureCurve_coe,
      caratheodoryLinearGrowthMeasureCurve_coe]
    refine (wassersteinEDist_map_map_le μ₀M hft.continuous.measurable
      hfs.continuous.measurable 2).trans (ennreal_rpow2_le ?_)
    rw [TauCeti.eLpNorm_eq_lintegral_rpow (μ := μ₀M) (p := 2) (by norm_num) ENNReal.coe_ne_top
      (hft.continuous.measurable.edist hfs.continuous.measurable).aemeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hI_nn,
      ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal (hI.mul_const (|t - s| ^ 2))
        (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_mono fun x ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hdisp_le hs ht) 2)
  have hcont : ContinuousOn μ (Icc (0 : ℝ) T) := by
    let C₀ : ℝ := Real.sqrt (∫ x, (A * ‖x‖ + B) ^ 2 ∂μ₀M)
    have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
    refine Metric.continuousOn_iff.2 fun t₀ ht₀ ε hε ↦
      ⟨ε / (C₀ + 1), by positivity, fun t ht hd ↦ ?_⟩
    rw [Real.dist_eq] at hd
    have h2 : C₀ * (ε / (C₀ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact (hdist_le ht₀ ht).trans_lt ((mul_le_mul_of_nonneg_left hd.le hC₀).trans_lt h2)
  refine ⟨hcont, ?_, ?_⟩
  · have hae_d (x : Vec d) : ∀ᵐ t, t ∈ Ioo (0 : ℝ) T →
        HasDerivAt (fun t ↦ X t x)
          (if t ∈ Icc (0 : ℝ) T then V t (X t x) else 0) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
        (ae_hasDerivAt_caratheodoryLinearGrowthFlow hT hV hK hB hlin x)] with t ht ht_oo
      have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht_oo
      simpa only [ht_icc, ↓reduceIte] using ht ht_icc
    have hfin_len : ∫⁻ x, (∫⁻ t in Ioo (0 : ℝ) T,
        ‖if t ∈ Icc (0 : ℝ) T then V t (X t x) else 0‖ₑ) ∂μ₀M < ∞ := by
      have hlen (x : Vec d) : (∫⁻ t in Ioo (0 : ℝ) T,
          ‖if t ∈ Icc (0 : ℝ) T then V t (X t x) else 0‖ₑ) ≤
          ENNReal.ofReal (T * (A * ‖x‖ + B)) := by
        refine (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal (A * ‖x‖ + B))
          measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)).trans_eq
          (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT])
        have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
        simp only [ht_icc, ↓reduceIte, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hn1 := hlin t ht_icc (X t x)
        have hn2 := norm_caratheodoryLinearGrowthFlow_le hT hV hK hB hlin x ht_icc
        calc ‖V t (X t x)‖ ≤ K_g * ‖X t x‖ + B_g := hn1
          _ ≤ K_g * ((‖x‖ + B_g * T) * Real.exp (K_g * T) + 1) + B_g := by gcongr
          _ = A * ‖x‖ + B := hAB x
      have hint_AB : Integrable (fun x : Vec d ↦ T * (A * ‖x‖ + B)) μ₀M :=
        (((integrable_norm_of_w2 μ₀).const_mul A).add (integrable_const B)).const_mul T
      refine (lintegral_mono hlen).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_AB
        (Eventually.of_forall fun _ ↦ mul_nonneg hT (by positivity))]
      exact ENNReal.ofReal_lt_top
    simpa only [caratheodoryLinearGrowthMeasureCurve_coe] using TauCeti.isContinuityEquation_map μ₀M
      (γ := fun x t ↦ X t x)
      ((continuous_uncurry_caratheodoryLinearGrowthFlow hT hV hK hB hlin).comp
        continuous_swap).measurable
      (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV)
      (Eventually.of_forall fun x ↦
        absolutelyContinuousOnInterval_caratheodoryLinearGrowthFlow hT hV hK hB hlin x)
      (Eventually.of_forall hae_d) hfin_len
  · refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [caratheodoryLinearGrowthMeasureCurve_coe,
      show caratheodoryLinearGrowthFlow hT hV hK hB hlin 0 = id from
        funext (caratheodoryLinearGrowthFlow_zero hT hV hK hB hlin),
      Measure.map_id]

private lemma linearGrowth_twoTimeFlow_exit_lb {d : ℕ} {V : VF d} {T K_g B_g : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    {M₀ R₁ R_cut : ℝ} (hM₀ : 0 ≤ M₀)
    (hR₁ : R₁ = (M₀ + B_g * T) * Real.exp (K_g * T) + 1)
    (hRcut : 0 ≤ R_cut)
    {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T) {x : Vec d} (hx : R₁ < ‖x‖) :
    M₀ < ‖caratheodoryTwoTimeFlow (clampedLip hV hRcut)
      (clampedBdd hK hB hlin hRcut) s t x‖ := by
  have hT : 0 ≤ T := hs.1.trans (hs.2.trans ht)
  let hVc := clampedLip hV hRcut
  let hBc := clampedBdd hK hB hlin hRcut
  let Φ := caratheodoryTwoTimeFlow hVc hBc
  by_contra hle
  push Not at hle
  let q : ℝ → Vec d := fun r ↦ Φ s r x
  have hs_icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht⟩
  have hq_cont_all : Continuous q := cont_twoFlow_snd hVc hBc hs_icc x
  have hq_cont : ContinuousOn q (Icc s t) := hq_cont_all.continuousOn
  have hint_all : IntervalIntegrable (fun τ ↦ radiallyClampedVecField R_cut V τ (q τ))
      volume 0 T :=
    intervalIntegrable_vecField_comp hT hVc hBc hq_cont_all.continuousOn
      (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  have hq_int : ∀ r ∈ Icc s t,
      q r = q t - ∫ τ in r..t, radiallyClampedVecField R_cut V τ (q τ) := by
    intro r hr
    have h1 := caratheodoryTwoTimeFlow_eq_add_intervalIntegral hVc hBc hs.1 hr.1 (hr.2.trans ht) x
    have h2 := caratheodoryTwoTimeFlow_eq_add_intervalIntegral hVc hBc hs.1 hs.2 ht x
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc hs.1 (hr.2.trans ht)))
      (hint_all.mono_set (by
        rw [uIcc_of_le hr.2, uIcc_of_le hT]; exact Icc_subset_Icc (hs.1.trans hr.1) ht))
    change q r = x + ∫ τ in s..r, radiallyClampedVecField R_cut V τ (q τ) at h1
    change q t = x + ∫ τ in s..t, radiallyClampedVecField R_cut V τ (q τ) at h2
    rw [h1, h2, ← hadd]; abel
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
    (a := s) (b := t) (C := M₀ + B_g * T) (u := fun r ↦ ‖q r‖) (k := fun _ ↦ K_g)
    hq_cont.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_of_all _ fun _ ↦ hK)
    (fun r hr ↦ by
      rw [hq_int r hr]
      have hint_norm :
          ‖∫ τ in r..t, radiallyClampedVecField R_cut V τ (q τ)‖ ≤
            ∫ τ in r..t, (B_g + K_g * ‖q τ‖) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hr.2).trans ?_
        refine intervalIntegral.integral_mono_on hr.2
          ((hint_all.mono_set (by
            rw [uIcc_of_le hr.2, uIcc_of_le hT]; exact Icc_subset_Icc (hs.1.trans hr.1) ht)).norm)
          (intervalIntegrable_const.add
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).2
              (hq_cont.norm.integrableOn_Icc.mono_set (Icc_subset_Icc_left hr.1))).const_mul _))
          fun τ hτ ↦ ?_
        have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hs.1.trans (hr.1.trans hτ.1), hτ.2.trans ht⟩
        have hn1 : ‖radiallyClampedVecField R_cut V τ (q τ)‖ ≤ K_g * ‖projBall R_cut (q τ)‖ + B_g :=
          hlin τ hτ_icc _
        have hn2 : K_g * ‖projBall R_cut (q τ)‖ + B_g ≤ K_g * ‖q τ‖ + B_g := by
          gcongr; exact norm_projBall_le_norm hRcut _
        linarith [hn1, hn2]
      have hqt_le : ‖q t‖ ≤ M₀ := hle
      have hsub : ‖q t - ∫ τ in r..t, radiallyClampedVecField R_cut V τ (q τ)‖ ≤
          ‖q t‖ + ‖∫ τ in r..t, radiallyClampedVecField R_cut V τ (q τ)‖ := norm_sub_le _ _
      have hBgt : B_g * (t - r) ≤ B_g * T :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1, hr.1, ht]) hB
      have hsplit : (∫ τ in r..t, (B_g + K_g * ‖q τ‖)) =
          B_g * (t - r) + ∫ τ in r..t, K_g * ‖q τ‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).2
            (hq_cont.norm.integrableOn_Icc.mono_set (Icc_subset_Icc_left hr.1))).const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - r) B_g]
      linarith [hsub, hqt_le, hint_norm, hBgt, hsplit])
    s (left_mem_Icc.2 hs.2)
  have hqs : q s = x := caratheodoryTwoTimeFlow_self hVc hBc s x
  rw [hqs, intervalIntegral.integral_const, smul_eq_mul] at hgron
  have hts : t - s ≤ T := by linarith [hs.1, ht]
  have hexp : Real.exp (K_g * (t - s)) ≤ Real.exp (K_g * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts hK)
  have hfin : ‖x‖ ≤ (M₀ + B_g * T) * Real.exp (K_g * T) := by
    have hmul : (M₀ + B_g * T) * Real.exp ((t - s) * K_g) ≤
        (M₀ + B_g * T) * Real.exp (K_g * T) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hexp) (by positivity)
    exact hgron.trans hmul
  linarith [hR₁, hx, hfin]

/-- Unconditional $W_2$-uniqueness of weak continuity-equation solutions under linear spatial
growth (`‖V t x‖ ≤ K_g * ‖x‖ + B_g`), without requiring global boundedness of `V` or compact
support on candidate solutions `μ`. -/
theorem eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T K_g B_g : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hK : 0 ≤ K_g) (hB : 0 ≤ B_g)
    (hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ K_g * ‖x‖ + B_g)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    μ t = caratheodoryLinearGrowthMeasureCurve hT.le hV hK hB hlin μ₀ t := by
  refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hμ.2.2, caratheodoryLinearGrowthMeasureCurve_coe,
      show caratheodoryLinearGrowthFlow hT.le hV hK hB hlin 0 = id from
        funext (caratheodoryLinearGrowthFlow_zero hT.le hV hK hB hlin),
      Measure.map_id]
  · have hfc :=
      (lipschitzWith_caratheodoryLinearGrowthFlow
        hT.le hV hK hB hlin (lipConst_spec hV) t).continuous
    let bumpB : ℕ → ContDiffBump (0 : Vec d) :=
      fun m ↦ ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
    have hball_tend (P : Prob d) {g : Vec d → ℝ} (hgc : Continuous g) {M : ℝ} (hgb : ∀ x, ‖g x‖ ≤ M)
        {Tmap : Vec d → Vec d} (hTm : Continuous Tmap) :
        Tendsto (fun m ↦ ∫ x, ((bumpB m : Vec d → ℝ) * g) (Tmap x) ∂(P : Meas d))
          atTop (𝓝 (∫ x, g (Tmap x) ∂(P : Meas d))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun m ↦ (((bumpB m).continuous.mul hgc).comp hTm).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun x ↦ by
          simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          have h1 : |bumpB m (Tmap x)| ≤ 1 :=
            (abs_of_nonneg (bumpB m).nonneg).trans_le (bumpB m).le_one
          have h2 := hgb (Tmap x); rw [Real.norm_eq_abs] at h2
          nlinarith [abs_nonneg (bumpB m (Tmap x)), abs_nonneg (g (Tmap x))])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖Tmap x‖; refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
          have hm' : Tmap x ∈ closedBall (0 : Vec d) (bumpB m).rIn := by
            rw [mem_closedBall_zero_iff]; have : (m₀ : ℝ) ≤ m := Nat.cast_le.2 hm
            dsimp only [bumpB]; linarith
          simp [(bumpB m).one_of_mem_closedBall hm'])
    have hduh {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
        ∫ x, ψ x ∂((μ t : Prob d) : Meas d) =
          ∫ x, ψ (caratheodoryLinearGrowthFlow hT.le hV hK hB hlin t x)
            ∂((μ₀ : Prob d) : Meas d) := by
      obtain ⟨M₀', hM₀'⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Vec d)
      let M₀ : ℝ := max M₀' 0
      have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
      have hψ_out : ∀ y : Vec d, M₀ < ‖y‖ → ψ y = 0 := fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hy_supp ↦
          not_le_of_gt hy ((mem_closedBall_zero_iff.1 (hM₀' hy_supp)).trans (le_max_left _ _))
      let R₁ : ℝ := (M₀ + B_g * T) * Real.exp (K_g * T) + 1
      let R_cut : ℝ := linRadius T K_g B_g (R₁ + 2)
      have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; positivity
      have hRcut_nn : 0 ≤ R_cut := linRadius_nonneg K_g hT.le hB (by positivity)
      have hR₁_le_Rcut : R₁ + 2 ≤ R_cut := by
        dsimp [R_cut, linRadius]
        have hexp : 1 ≤ Real.exp (K_g * T) := Real.one_le_exp (mul_nonneg hK hT.le)
        nlinarith [mul_nonneg hB hT.le]
      let Vc := radiallyClampedVecField R_cut V
      let hVc := clampedLip hV hRcut_nn
      let hBc := clampedBdd hK hB hlin hRcut_nn
      have hagree : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖x‖ ≤ R₁ + 2 → Vc r x = V r x := by
        intro r _ x hx
        dsimp only [Vc, radiallyClampedVecField]
        rw [projBall_eq_self (hx.trans hR₁_le_Rcut)]
      have hexit : ∀ s ∈ Icc (0 : ℝ) t, ∀ x : Vec d, R₁ < ‖x‖ →
          M₀ < ‖caratheodoryTwoTimeFlow hVc hBc s t x‖ := fun s hs x hx ↦
        linearGrowth_twoTimeFlow_exit_lb hV hK hB hlin hM₀_nn rfl hRcut_nn hs ht.2 hx
      have heq_Vc := eq_integral_caratheodoryFlow_of_agree_on_ball hT hVc hBc hμ ht0 ht.2
        hagree hψ hψc hψ_out hexit
      rw [heq_Vc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : ‖x‖ ≤ R₁ + 2
      · rw [flowLG_eq_clamped hT.le hV hK hB hlin (r := R₁ + 2) (by positivity) hx ht]
      · push Not at hx
        have hx_out : R₁ < ‖x‖ := by linarith
        have h_lhs : ψ (caratheodoryFlow hT.le hVc hBc t x) = 0 := by
          apply hψ_out
          rw [← caratheodoryTwoTimeFlow_zero hT.le hVc hBc t x]
          exact hexit 0 ⟨le_rfl, ht0.le⟩ x hx_out
        have h_rhs : ψ (caratheodoryLinearGrowthFlow hT.le hV hK hB hlin t x) = 0 := by
          apply hψ_out
          have hR_x : 0 ≤ linRadius T K_g B_g ‖x‖ := linRadius_nonneg K_g hT.le hB (norm_nonneg x)
          dsimp only [caratheodoryLinearGrowthFlow]
          rw [clamp_eq_self_of_mem ht,
            ← caratheodoryTwoTimeFlow_zero hT.le (clampedLip hV hR_x) (clampedBdd hK hB hlin hR_x)
              t x]
          exact linearGrowth_twoTimeFlow_exit_lb hV hK hB hlin hM₀_nn rfl hR_x
            ⟨le_rfl, ht0.le⟩ ht.2 hx_out
        exact h_lhs.trans h_rhs.symm
    let bumpE' (n : ℕ) : ContDiffBump (0 : Vec d) := ContDiffBump.shrinking one_pos n
    let mollifyE' (n : ℕ) (f : Vec d → ℝ) : Vec d → ℝ :=
      (bumpE' n).normed Measure.addHaar ⋆[lsmulR, Measure.addHaar] f
    have hm_tend (P : Prob d) {f : Vec d → ℝ} (hf_cont : Continuous f) {M : ℝ}
        (hf_bdd : ∀ x, ‖f x‖ ≤ M) {Tmap : Vec d → Vec d} (hTm : Continuous Tmap) :
        Tendsto (fun n : ℕ ↦ ∫ x, mollifyE' n f (Tmap x) ∂P) atTop (𝓝 (∫ x, f (Tmap x) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ ((((bumpE' n).hasCompactSupport_normed.contDiff_convolution_left (lsmulR)
          (bumpE' n).contDiff_normed hf_cont.locallyIntegrable :
            ContDiff ℝ 1 (mollifyE' n f)).continuous).comp hTm).aestronglyMeasurable)
        (integrable_const M) (fun n ↦ Eventually.of_forall fun x ↦
          (bumpE' n).norm_normed_convolution_le (μ := Measure.addHaar) hf_bdd (Tmap x))
        (Eventually.of_forall fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
          (ContDiffBump.tendsto_rOut_shrinking one_pos) hf_cont (Tmap x))
    have hfin : (μ t : Prob d).toFiniteMeasure =
        (caratheodoryLinearGrowthMeasureCurve hT.le hV hK hB hlin μ₀ t : Prob d).toFiniteMeasure
        := by
      refine MeasureTheory.FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
      have hm_cd (n : ℕ) : ContDiff ℝ 1 (mollifyE' n f) :=
        (bumpE' n).hasCompactSupport_normed.contDiff_convolution_left (lsmulR)
          (bumpE' n).contDiff_normed f.continuous.locallyIntegrable
      have hm_bd (n : ℕ) (x : Vec d) : ‖mollifyE' n f x‖ ≤ ‖f‖ :=
        (bumpE' n).norm_normed_convolution_le (μ := Measure.addHaar) f.norm_coe_le_norm x
      have hg_eq (n : ℕ) : ∫ x, mollifyE' n f x ∂(μ t : Prob d) =
          ∫ x, mollifyE' n f (caratheodoryLinearGrowthFlow hT.le hV hK hB hlin t x)
            ∂(μ₀ : Prob d) :=
        tendsto_nhds_unique (hball_tend (μ t) (hm_cd n).continuous (hm_bd n) continuous_id)
          ((hball_tend μ₀ (hm_cd n).continuous (hm_bd n) hfc).congr'
            (Eventually.of_forall fun m ↦ (hduh (((bumpB m).contDiff (n := 1)).mul (hm_cd n))
              ((bumpB m).hasCompactSupport.mul_right)).symm))
      have heq_f : ∫ x, f x ∂(μ t : Prob d) =
          ∫ x, f (caratheodoryLinearGrowthFlow hT.le hV hK hB hlin t x) ∂(μ₀ : Prob d) :=
        tendsto_nhds_unique (hm_tend (μ t) f.continuous f.norm_coe_le_norm continuous_id)
          ((hm_tend μ₀ f.continuous f.norm_coe_le_norm hfc).congr'
            (Eventually.of_forall fun n ↦ (hg_eq n).symm))
      simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        caratheodoryLinearGrowthMeasureCurve_coe]
      rw [heq_f, integral_map hfc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact congrArg (fun ν : FiniteMeasure (Vec d) ↦ (ν : Meas d)) hfin

end LinearGrowthFlow

end Papers.arxiv_2205_09241
