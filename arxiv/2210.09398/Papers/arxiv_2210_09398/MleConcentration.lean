module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2210_09398.BoundedDiffConc

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Perturbation Stability and Sharp Concentration Inequalities for the MLE

Formalizes the finite-sample MLE stability and concentration theory of Yang, Liu, and Wei
(`arXiv:2210.09398`, Section 2.1, L114–187, and Section 3, L386–403):

1. **MLE perturbation stability (`\label{eq5}`)**: under strong convexity and score-Lipschitz
   regularity (`HasRegularScore`) on any convex parameter domain $\Theta \subseteq \mathbb{R}$,
   perturbing one observation $x_k \mapsto y$ moves the MLE by at most
   $c_l d(x_k, y) / (c_H n)$.
2. **Coordinate replacement stability and conditional-Lipschitz bridge**: integrability of MLE
   coordinate slices, pointwise and almost-everywhere bounds on `coordReplacementDiff`, and
   verification of the $\theta_2$ and $\theta_1$ conditional-Lipschitz hypotheses
   (`\label{eq:CSLC}`) with $L = c_l / (c_H n)$.
3. **Theorem 1 (`\label{thm:MLE}`) on product measures and independent random variables**: sharp
   sub-Gaussian MGF classification and tail bound (`\label{eq:subG}`), and two-sided sub-Gamma
   MGF classification, quantile bound (`\label{eq:SUBG}`), and Bernstein tail bound
   (`\label{eq:subE}`).

## Main declarations

* `Papers.«arxiv-2210.09398».abs_mle_update_sub_le`: MLE single-coordinate perturbation bound.
* `Papers.«arxiv-2210.09398».integrable_mle_update`,
  `Papers.«arxiv-2210.09398».abs_coordReplacementDiff_mle_le`,
  `Papers.«arxiv-2210.09398».ae_abs_coordReplacementDiff_mle_le`,
  `Papers.«arxiv-2210.09398».mle_coordCondLipschitz_theta2`,
  `Papers.«arxiv-2210.09398».mle_coordCondLipschitz_theta1`: slice integrability and conditional
  Lipschitz bounds for the MLE.
* `Papers.«arxiv-2210.09398».mle_isSubGaussianMGF_pi`,
  `Papers.«arxiv-2210.09398».mle_isSubGaussianMGF_pi_sixteen`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_le_subG_pi`,
  `Papers.«arxiv-2210.09398».mle_hasTwoSidedSubGammaMGF_pi`,
  `Papers.«arxiv-2210.09398».mle_isSubGammaMGF_pi`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_quantile_le_pi`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_le_quantile_ge_pi`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_le_subE_pi`: product-measure forms of
  Theorem 1.
* `Papers.«arxiv-2210.09398».mle_isSubGaussianMGF_iIndepFun`,
  `Papers.«arxiv-2210.09398».mle_isSubGaussianMGF_iIndepFun_sixteen`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_le_subG`,
  `Papers.«arxiv-2210.09398».mle_hasTwoSidedSubGammaMGF_iIndepFun`,
  `Papers.«arxiv-2210.09398».mle_isSubGammaMGF_iIndepFun`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_quantile_le`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_le_quantile_ge`,
  `Papers.«arxiv-2210.09398».mle_measureReal_abs_sub_gt_le_subE`: random-variable `iIndepFun`
  forms of Theorem 1.

## Source correspondence

* `main.tex` Section 2.1: eq. `\label{eq:condition}`,
  eq. `\label{eq5}` (L114–122), Theorem `\label{thm:MLE}`, eq. `\label{eq:subG}`, and
  eq. `\label{eq:subE}` (L175–187); Section 3: Proof of Theorem `\label{thm:MLE}` (L386–403).
-/

public section

namespace Papers.arxiv_2210_09398

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. MLE Perturbation Stability (`\label{eq5}`) -/

section MlePerturbation

private lemma hasDerivAt_empNegLogLik {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ) (x : Fin n → 𝒳) (θ : ℝ) :
    HasDerivAt (empNegLogLik l n x) ((1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (x i)) θ) θ := by
  have heq : empNegLogLik l n x = fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, l (x i) θ' :=
    funext (empNegLogLik_def l n x)
  rw [heq]
  exact (HasDerivAt.fun_sum fun i _ ↦ (hl (x i) θ).hasDerivAt).const_mul (1 / (n : ℝ))

private lemma deriv_empNegLogLik {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ) (x : Fin n → 𝒳) (θ : ℝ) :
    deriv (empNegLogLik l n x) θ = (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (x i)) θ :=
  (hasDerivAt_empNegLogLik hl x θ).deriv

private lemma hasDerivAt_deriv_empNegLogLik {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl₁ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ)
    (hl₂ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (l x)) θ)
    (x : Fin n → 𝒳) (θ : ℝ) :
    HasDerivAt (deriv (empNegLogLik l n x))
      ((1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (l (x i))) θ) θ := by
  have heq : deriv (empNegLogLik l n x) =
      fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (x i)) θ' :=
    funext (deriv_empNegLogLik hl₁ x)
  rw [heq]
  exact (HasDerivAt.fun_sum fun i _ ↦ (hl₂ (x i) θ).hasDerivAt).const_mul (1 / (n : ℝ))

private lemma cH_le_deriv_deriv_empNegLogLik {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    (hl : HasRegularScore l Θ cH cl) (x : Fin n → 𝒳) {θ : ℝ} (hθ : θ ∈ Θ) :
    cH ≤ deriv (deriv (empNegLogLik l n x)) θ := by
  obtain ⟨_, _, hl₁, hl₂, hcH, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  rw [(hasDerivAt_deriv_empNegLogLik hl₁ hl₂ x θ).deriv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : (n : ℝ) * cH ≤ ∑ i : Fin n, deriv (deriv (l (x i))) θ := by
    calc (n : ℝ) * cH = ∑ _i : Fin n, cH := by simp
      _ ≤ ∑ i : Fin n, deriv (deriv (l (x i))) θ :=
          Finset.sum_le_sum fun i _ ↦ hcH (x i) θ hθ
  calc cH = (1 / (n : ℝ)) * ((n : ℝ) * cH) := by field_simp
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (l (x i))) θ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma abs_deriv_empNegLogLik_sub_update_le {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} {cH cl : ℝ} (hl : HasRegularScore l Θ cH cl)
    (x : Fin n → 𝒳) (k : Fin n) (y : 𝒳) {θ : ℝ} (hθ : θ ∈ Θ) :
    |deriv (empNegLogLik l n x) θ - deriv (empNegLogLik l n (Function.update x k y)) θ| ≤
      cl * dist (x k) y / (n : ℝ) := by
  obtain ⟨_, _, hl₁, _, _, hlip⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  rw [deriv_empNegLogLik hl₁ x θ, deriv_empNegLogLik hl₁ (Function.update x k y) θ]
  have hdiff : (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (x i)) θ -
      (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (Function.update x k y i)) θ =
      (1 / (n : ℝ)) * (deriv (l (x k)) θ - deriv (l y) θ) := by
    rw [← mul_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ deriv (l (Function.update x k y i)) θ)
        (Finset.mem_univ k), Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase k, deriv (l (Function.update x k y i)) θ =
        ∑ i ∈ Finset.univ.erase k, deriv (l (x i)) θ :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  exact (mul_le_mul_of_nonneg_left (hlip (x k) y θ hθ) (by positivity)).trans_eq (by ring)

private lemma zero_le_deriv_mul_sub_of_isMinOn {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {g : ℝ → ℝ}
    {θ₀ θ₁ : ℝ} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hmin : IsMinOn g Θ θ₀)
    (hg : DifferentiableAt ℝ g θ₀) : 0 ≤ deriv g θ₀ * (θ₁ - θ₀) := by
  let d : ℝ := θ₁ - θ₀
  have hlin : HasDerivAt (fun t : ℝ ↦ θ₀ + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add θ₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (θ₀ + t * d)) (deriv g θ₀ * d) 0 :=
    (by simpa using hg.hasDerivAt : HasDerivAt g (deriv g θ₀) (θ₀ + 0 * d)).comp (0 : ℝ) hlin
  have htend : Tendsto (slope (fun t : ℝ ↦ g (θ₀ + t * d)) 0) (𝓝[>] 0)
      (𝓝 (deriv g θ₀ * d)) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun t : ℝ ↦ g (θ₀ + t * d)) 0 t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero, zero_mul, add_zero]
    have hmem : θ₀ + t * d ∈ Θ := by
      have hcomb := hΘ hθ₀ hθ₁ (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      simpa [d, smul_eq_mul, (by ring : (1 - t) * θ₀ + t * θ₁ = θ₀ + t * (θ₁ - θ₀))] using hcomb
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  exact ge_of_tendsto htend hge

private lemma cH_mul_sq_le_deriv_sub_mul_sub_of_lt {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (x : Fin n → 𝒳)
    {a b : ℝ} (ha : a ∈ Θ) (hb : b ∈ Θ) (hab : a < b) :
    cH * (b - a) ^ 2 ≤ (deriv (empNegLogLik l n x) b - deriv (empNegLogLik l n x) a) * (b - a) := by
  obtain ⟨_, _, hl₁, hl₂, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hdiff : ∀ θ : ℝ, DifferentiableAt ℝ (deriv (empNegLogLik l n x)) θ := fun θ ↦
    (hasDerivAt_deriv_empNegLogLik hl₁ hl₂ x θ).differentiableAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (empNegLogLik l n x))
    (deriv (deriv (empNegLogLik l n x))) hab
    (continuous_iff_continuousAt.mpr fun θ ↦ (hdiff θ).continuousAt).continuousOn
    fun θ _ ↦ (hdiff θ).hasDerivAt
  have hξ_mem : ξ ∈ Θ := hΘ.ordConnected.out ha hb ⟨hξ.1.le, hξ.2.le⟩
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hderiv_ge := (cH_le_deriv_deriv_empNegLogLik hl x hξ_mem).trans_eq hslope
  have hmul := mul_le_mul_of_nonneg_right hderiv_ge hsub_pos.le
  rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
  calc cH * (b - a) ^ 2 = (cH * (b - a)) * (b - a) := by ring
    _ ≤ (deriv (empNegLogLik l n x) b - deriv (empNegLogLik l n x) a) * (b - a) :=
        mul_le_mul_of_nonneg_right hmul hsub_pos.le

/-- Single-coordinate perturbation stability of the MLE under strong convexity and score-Lipschitz
regularity (`arXiv:2210.09398` Section 2.1, eq. `\label{eq5}`). -/
theorem abs_mle_update_sub_le {𝒳 : Type*} [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (x : Fin n → 𝒳) (k : Fin n) (y : 𝒳) :
    |f (Function.update x k y) - f x| ≤ cl * dist (x k) y / (cH * (n : ℝ)) := by
  obtain ⟨hcH, hcl, hl₁, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hx := (isMleEstimator_iff l Θ n f).mp hf x
  have hy := (isMleEstimator_iff l Θ n f).mp hf (Function.update x k y)
  set θ₀ : ℝ := f x
  set θ₁ : ℝ := f (Function.update x k y)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases heq : θ₀ = θ₁
  · rw [heq, sub_self, abs_zero]; positivity
  · have hpos : 0 < |θ₁ - θ₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq))
    have hcurv : cH * (θ₁ - θ₀) ^ 2 ≤
        (deriv (empNegLogLik l n x) θ₁ - deriv (empNegLogLik l n x) θ₀) * (θ₁ - θ₀) := by
      rcases lt_or_gt_of_ne heq with hlt | hlt
      · exact cH_mul_sq_le_deriv_sub_mul_sub_of_lt hΘ hl x hx.1 hy.1 hlt
      · have hcurv' := cH_mul_sq_le_deriv_sub_mul_sub_of_lt hΘ hl x hy.1 hx.1 hlt
        calc cH * (θ₁ - θ₀) ^ 2 = cH * (θ₀ - θ₁) ^ 2 := by ring
          _ ≤ (deriv (empNegLogLik l n x) θ₀ - deriv (empNegLogLik l n x) θ₁) *
                (θ₀ - θ₁) := hcurv'
          _ = (deriv (empNegLogLik l n x) θ₁ - deriv (empNegLogLik l n x) θ₀) *
                (θ₁ - θ₀) := by ring
    have hopt₀ := zero_le_deriv_mul_sub_of_isMinOn hΘ hx.1 hy.1 hx.2
      (hasDerivAt_empNegLogLik hl₁ x θ₀).differentiableAt
    have hopt₁ := zero_le_deriv_mul_sub_of_isMinOn hΘ hy.1 hx.1 hy.2
      (hasDerivAt_empNegLogLik hl₁ (Function.update x k y) θ₁).differentiableAt
    have hdiff_le : (deriv (empNegLogLik l n x) θ₁ - deriv (empNegLogLik l n x) θ₀) * (θ₁ - θ₀) ≤
        (deriv (empNegLogLik l n x) θ₁ -
          deriv (empNegLogLik l n (Function.update x k y)) θ₁) * (θ₁ - θ₀) := by
      linarith
    have hlip_le : (deriv (empNegLogLik l n x) θ₁ -
          deriv (empNegLogLik l n (Function.update x k y)) θ₁) * (θ₁ - θ₀) ≤
        (cl * dist (x k) y / (n : ℝ)) * |θ₁ - θ₀| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_deriv_empNegLogLik_sub_update_le hl x k y hy.1) (abs_nonneg _))
    have hsq : cH * |θ₁ - θ₀| * |θ₁ - θ₀| ≤ (cl * dist (x k) y / (n : ℝ)) * |θ₁ - θ₀| := by
      calc cH * |θ₁ - θ₀| * |θ₁ - θ₀| = cH * (|θ₁ - θ₀| ^ 2) := by ring
        _ = cH * (θ₁ - θ₀) ^ 2 := by rw [sq_abs]
        _ ≤ (cl * dist (x k) y / (n : ℝ)) * |θ₁ - θ₀| := hcurv.trans (hdiff_le.trans hlip_le)
    have hlin := le_of_mul_le_mul_right hsq hpos
    exact (div_le_div_of_nonneg_right hlin hcH.le).trans_eq' (by
      rw [mul_div_cancel_left₀ _ hcH.ne']) |>.trans_eq (by
      rw [div_div, mul_comm (n : ℝ) cH])

end MlePerturbation

/-! ### 2. Coordinate Replacement Stability and Conditional-Lipschitz Bridge -/

section CoordBridge

private lemma integrable_dist_prod_of_hasFiniteTheta1Norm {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {ν : Measure 𝒳}
    (hdist : HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) :=
  (((hasFiniteTheta1Norm_iff _ _).mp hdist).1 0).congr
    (.of_forall fun _ ↦ by simp [abs_of_nonneg dist_nonneg])

private lemma integrable_dist_prod_of_hasFiniteTheta2Norm {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {ν : Measure 𝒳} [IsProbabilityMeasure ν]
    (hdist : HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) := by
  have hsq := ((hasFiniteTheta2Norm_iff _ _).mp hdist).1 0
  have hd : AEStronglyMeasurable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ Real.sqrt_sq dist_nonneg)
  exact ((integrable_const (1 : ℝ)).add hsq).mono' hd (.of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply, show 2 * (0 + 1) = 2 by rfl]
    nlinarith [sq_nonneg (dist p.1 p.2 - 1)])

/-- Every coordinate slice `w ↦ f (Function.update z k w)` of a measurable MLE is `(μ k)`-integrable
whenever `dist` is `((μ k).prod (μ k))`-integrable. -/
theorem integrable_mle_update {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (k : Fin n)
    (hdist : Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    (z : Fin n → 𝒳) :
    Integrable (fun w ↦ f (Function.update z k w)) (μ k) := by
  obtain ⟨x₀, hx₀⟩ := hdist.prod_left_ae.exists
  have hx₀' : Integrable (fun w ↦ dist x₀ w) (μ k) :=
    hx₀.congr (.of_forall fun w ↦ dist_comm w x₀)
  have hsub_meas : Measurable fun w ↦
      f (Function.update z k w) - f (Function.update z k x₀) :=
    (hf_meas.comp (measurable_update z)).sub measurable_const
  have hsub_int : Integrable (fun w ↦
      f (Function.update z k w) - f (Function.update z k x₀)) (μ k) :=
    (hx₀'.const_mul (cl / (cH * (n : ℝ)))).mono' hsub_meas.aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs]
        have hpert := abs_mle_update_sub_le hΘ hl hf (Function.update z k x₀) k w
        rw [Function.update_idem, Function.update_self] at hpert
        exact hpert.trans_eq (by ring))
  exact (hsub_int.add (integrable_const (f (Function.update z k x₀)))).congr
    (.of_forall fun w ↦ by simp)

/-- Pointwise bound on the centered coordinate replacement difference of the MLE at any `y` where
`dist y ·` is `(μ k)`-integrable (`arXiv:2210.09398` Section 3, L400–401). -/
theorem abs_coordReplacementDiff_mle_le {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (k : Fin n) (z : Fin n → 𝒳) {y : 𝒳}
    (hy_int : Integrable (fun w ↦ dist y w) (μ k)) :
    |coordReplacementDiff μ f k z y| ≤ (cl / (cH * (n : ℝ))) * ∫ w, dist y w ∂(μ k) := by
  have hsub_meas : Measurable fun w ↦
      f (Function.update z k y) - f (Function.update z k w) :=
    measurable_const.sub (hf_meas.comp (measurable_update z))
  have hsub_int : Integrable (fun w ↦
      f (Function.update z k y) - f (Function.update z k w)) (μ k) :=
    (hy_int.const_mul (cl / (cH * (n : ℝ)))).mono' hsub_meas.aestronglyMeasurable
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        have hpert := abs_mle_update_sub_le hΘ hl hf (Function.update z k y) k w
        rw [Function.update_idem, Function.update_self] at hpert
        exact hpert.trans_eq (by ring))
  have hslice_int : Integrable (fun w ↦ f (Function.update z k w)) (μ k) :=
    ((integrable_const (f (Function.update z k y))).sub hsub_int).congr
      (.of_forall fun w ↦ by simp)
  rw [coordReplacementDiff_apply,
    show f (Function.update z k y) = ∫ _w, f (Function.update z k y) ∂(μ k) from by simp,
    ← integral_sub (integrable_const _) hslice_int]
  calc |∫ w, (f (Function.update z k y) - f (Function.update z k w)) ∂(μ k)|
      ≤ ∫ w, |f (Function.update z k y) - f (Function.update z k w)| ∂(μ k) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, (cl / (cH * (n : ℝ))) * dist y w ∂(μ k) := by
        refine integral_mono hsub_int.abs (hy_int.const_mul _) fun w ↦ ?_
        rw [abs_sub_comm]
        have hpert := abs_mle_update_sub_le hΘ hl hf (Function.update z k y) k w
        rw [Function.update_idem, Function.update_self] at hpert
        exact hpert.trans_eq (by ring)
    _ = (cl / (cH * (n : ℝ))) * ∫ w, dist y w ∂(μ k) := integral_const_mul _ _

/-- Almost-everywhere bound on `|coordReplacementDiff μ f k z y|` when `dist` is
`((μ k).prod (μ k))`-integrable. -/
theorem ae_abs_coordReplacementDiff_mle_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    {f : (Fin n → 𝒳) → ℝ} (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (k : Fin n)
    (hdist : Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    (z : Fin n → 𝒳) :
    ∀ᵐ y ∂(μ k),
      |coordReplacementDiff μ f k z y| ≤ (cl / (cH * (n : ℝ))) * ∫ w, dist y w ∂(μ k) :=
  hdist.prod_left_ae.mono fun y hy ↦
    abs_coordReplacementDiff_mle_le μ hΘ hl hf hf_meas k z
      (hy.congr (.of_forall fun w ↦ dist_comm w y))

private lemma measurable_coordDiff {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i)) {f : (∀ i, 𝒳 i) → ℝ}
    (hf : Measurable f) (k : ι) (z : ∀ i, 𝒳 i) : Measurable (coordReplacementDiff μ f k z) := by
  simp_rw [coordReplacementDiff_def]; exact (hf.comp (measurable_update z)).sub measurable_const

/-- Conditional Lipschitz condition (`\label{eq:CSLC}`) for the MLE in the $\theta_2$-Orlicz norm
with constant $L = c_l / (c_H n)$. -/
theorem mle_coordCondLipschitz_theta2 {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta2Norm (coordReplacementDiff μ f k z) (μ k) ∧
      orliczTheta2Norm (coordReplacementDiff μ f k z) (μ k) ≤
        (cl / (cH * (n : ℝ))) * orliczTheta2Norm (fun x ↦ ∫ y, dist x y ∂(μ k)) (μ k) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hL_nn : 0 ≤ cl / (cH * (n : ℝ)) := by positivity
  intro z k
  have hdist_int := integrable_dist_prod_of_hasFiniteTheta2Norm (hdist k)
  have hint_fn := hasFiniteTheta2Norm_integral_dist_le (μ k) (hdist k)
  have hdom := hasFiniteTheta2Norm_of_abs_le
    (measurable_coordDiff μ hf_meas k z).aestronglyMeasurable
    (hasFiniteTheta2Norm_const_mul hint_fn.1 (cl / (cH * (n : ℝ))))
    ((ae_abs_coordReplacementDiff_mle_le μ hΘ hl hf hf_meas k hdist_int z).mono fun _ hy ↦
      hy.trans (le_abs_self _))
  refine ⟨hdom.1, hdom.2.trans_eq ?_⟩
  rw [orliczTheta2Norm_const_mul, abs_of_nonneg hL_nn]

/-- Conditional Lipschitz condition (`\label{eq:CSLC}`) for the MLE in the $\theta_1$-Orlicz norm
with constant $L = c_l / (c_H n)$. -/
theorem mle_coordCondLipschitz_theta1 {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    ∀ (z : Fin n → 𝒳) (k : Fin n),
      HasFiniteTheta1Norm (coordReplacementDiff μ f k z) (μ k) ∧
      orliczTheta1Norm (coordReplacementDiff μ f k z) (μ k) ≤
        (cl / (cH * (n : ℝ))) * orliczTheta1Norm (fun x ↦ ∫ y, dist x y ∂(μ k)) (μ k) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hL_nn : 0 ≤ cl / (cH * (n : ℝ)) := by positivity
  intro z k
  have hdist_int := integrable_dist_prod_of_hasFiniteTheta1Norm (hdist k)
  have hint_fn := hasFiniteTheta1Norm_integral_dist_le (μ k) (hdist k)
  have hdom := hasFiniteTheta1Norm_of_abs_le
    (measurable_coordDiff μ hf_meas k z).aestronglyMeasurable
    (hasFiniteTheta1Norm_const_mul hint_fn.1 (cl / (cH * (n : ℝ))))
    ((ae_abs_coordReplacementDiff_mle_le μ hΘ hl hf hf_meas k hdist_int z).mono fun _ hy ↦
      hy.trans (le_abs_self _))
  refine ⟨hdom.1, hdom.2.trans_eq ?_⟩
  rw [orliczTheta1Norm_const_mul, abs_of_nonneg hL_nn]

end CoordBridge

/-! ### 3. Theorem 1 (`\label{thm:MLE}`) on Product Measures (`Measure.pi`) -/

section Theorem1Pi

private lemma coe_sup_toNNReal_eq_sup' {n : ℕ} [NeZero n] {g : Fin n → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ((Finset.univ.sup (fun k : Fin n ↦ Real.toNNReal (g k)) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty g := by
  refine le_antisymm ?_ ?_
  · have hle : Finset.univ.sup (fun k : Fin n ↦ Real.toNNReal (g k)) ≤
        Real.toNNReal (Finset.univ.sup' Finset.univ_nonempty g) :=
      Finset.sup_le fun k _ ↦ Real.toNNReal_le_toNNReal (Finset.le_sup' g (Finset.mem_univ k))
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
      (hg ⟨0, NeZero.pos n⟩).trans (Finset.le_sup' g (Finset.mem_univ _))
    exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ hsup_nn)
  · exact Finset.sup'_le Finset.univ_nonempty g fun k _ ↦
      (Real.coe_toNNReal (g k) (hg k)).symm.trans_le
        (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦ Real.toNNReal (g j))
          (Finset.mem_univ k)))

private lemma mle_isSubGaussianMGF_sixteen_of_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} {n : ℕ} {cH cl : ℝ} {d : Fin n → ℝ}
    (h : IsSubGaussianMGF g (8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2) P) :
    IsSubGaussianMGF g (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2) P := by
  rw [isSubGaussianMGF_iff] at h ⊢
  have hS_nn : 0 ≤ ∑ k : Fin n, d k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoeff : 8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) ≤ 16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg cl]) (by positivity)
  have hle : Real.toNNReal (8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2) ≤
      Real.toNNReal (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2) :=
    Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hcoeff hS_nn)
  refine ⟨by positivity, h.2.1, h.2.2.integrable_exp_mul, fun t ↦
    (h.2.2.mgf_le t).trans (Real.exp_le_exp.mpr (by gcongr))⟩

private lemma mle_subG_of_isSubGaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {n : ℕ} {cH cl : ℝ} {d : Fin n → ℝ}
    (h : IsSubGaussianMGF g (8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |g ω|} ≤
      2 * Real.exp (-t ^ 2 / (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2)) := by
  rw [isSubGaussianMGF_iff] at h
  exact (measureReal_mono (fun _ hω ↦ (lt_abs.mp (Set.mem_ofPred.mp hω)).imp
    le_of_lt le_of_lt)).trans ((measureReal_union_le _ _).trans ((add_le_add
      (h.2.2.measure_ge_le ht) (h.2.2.neg.measure_ge_le ht)).trans_eq (by
        rw [Real.coe_toNNReal _ h.1]; ring_nf)))

private lemma mle_isSubGammaMGF_of_hasTwoSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    (hcH : 0 < cH) (hcl : 0 < cl) {d : Fin n → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (hd_pos : ∃ k : Fin n, 0 < d k)
    (h : HasTwoSidedSubGammaMGF g
      (Real.toNNReal (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2))
      (Real.toNNReal (cl / (cH * (n : ℝ))) * Finset.univ.sup (fun k ↦ Real.toNNReal (d k))) P) :
    IsSubGammaMGF g (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2)
      ((cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty d) P := by
  obtain ⟨k₀, hk₀⟩ := hd_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hV_pos : 0 < 2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2 :=
    mul_pos (by positivity) (lt_of_lt_of_le (sq_pos_of_pos hk₀)
      (Finset.single_le_sum (f := fun k ↦ d k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)))
  have hM_pos : 0 < Real.toNNReal (cl / (cH * (n : ℝ))) *
      Finset.univ.sup (fun k ↦ Real.toNNReal (d k)) :=
    mul_pos (Real.toNNReal_pos.mpr (by positivity)) (lt_of_lt_of_le (Real.toNNReal_pos.mpr hk₀)
      (Finset.le_sup (f := fun k ↦ Real.toNNReal (d k)) (Finset.mem_univ k₀)))
  have hsub := isSubGammaMGF_of_hasTwoSidedSubGammaMGF (Real.toNNReal_pos.mpr hV_pos) hM_pos h
  rwa [Real.coe_toNNReal _ hV_pos.le, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    coe_sup_toNNReal_eq_sup' hd_nn] at hsub

private lemma mle_quantile_of_hasTwoSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} (hcH : 0 < cH) (hcl : 0 < cl)
    {d : Fin n → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (h : HasTwoSidedSubGammaMGF g
      (Real.toNNReal (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2))
      (Real.toNNReal (cl / (cH * (n : ℝ))) * Finset.univ.sup (fun k ↦ Real.toNNReal (d k))) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω |
        2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n, d k ^ 2) * t) +
        (cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty d * t < |g ω|} ≤
      2 * Real.exp (-t) := by
  have hq := h.measureReal_abs_gt_quantile_le ht
  have hV_nn : 0 ≤ 2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsqrt : Real.sqrt (2 * (2 * (cl / (cH * (n : ℝ))) ^ 2 * ∑ k : Fin n, d k ^ 2) * t) =
      2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n, d k ^ 2) * t) := by
    rw [show 2 * (2 * (cl / (cH * (n : ℝ))) ^ 2 * ∑ k : Fin n, d k ^ 2) * t =
        (2 * (cl / (cH * (n : ℝ)))) ^ 2 * ((∑ k : Fin n, d k ^ 2) * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [Real.coe_toNNReal _ hV_nn, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    coe_sup_toNNReal_eq_sup' hd_nn,
    show 2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) = 2 * (cl / (cH * (n : ℝ))) ^ 2 by ring,
    hsqrt] at hq
  exact hq

private lemma mle_subE_of_hasTwoSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    (hcH : 0 < cH) (hcl : 0 < cl) {d : Fin n → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (h : HasTwoSidedSubGammaMGF g
      (Real.toNNReal (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2))
      (Real.toNNReal (cl / (cH * (n : ℝ))) * Finset.univ.sup (fun k ↦ Real.toNNReal (d k))) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |g ω|} ≤
      2 * Real.exp (-t ^ 2 / (4 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2 +
        2 * cl / (cH * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty d * t)) := by
  have htail := (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (h.measureReal_abs_ge_le ht)
  have hV_nn : 0 ≤ 2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ k : Fin n, d k ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.coe_toNNReal _ hV_nn, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    coe_sup_toNNReal_eq_sup' hd_nn] at htail
  exact htail.trans_eq (by congr 3; ring)

private lemma measureReal_abs_le_of_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) {q B : ℝ}
    (hgt : P.real {ω | q < |g ω|} ≤ B) : 1 - B ≤ P.real {ω | |g ω| ≤ q} := by
  have hm : MeasurableSet {ω | q < |g ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have hcompl : {ω | |g ω| ≤ q} = {ω | q < |g ω|}ᶜ := by ext ω; simp [not_lt]
  rw [hcompl, measureReal_compl hm, probReal_univ]
  linarith

/-- Sharp sub-Gaussian MGF classification of the MLE on a product probability space
(`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_isSubGaussianMGF_pi {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    IsSubGaussianMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)
      (Measure.pi μ) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hres := isSubGaussianMGF_of_coordCondLipschitz_theta2 μ hf_meas (by positivity)
    (mle_coordCondLipschitz_theta2 μ hΘ hl hf hf_meas hdist) hdist
  simpa only [show 8 * (cl / (cH * (n : ℝ))) ^ 2 = 8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) by ring]
    using hres

/-- Literal sub-Gaussian variance parameter `16 * cl ^ 2 / (cH ^ 2 * n ^ 2) * ∑ d_k ^ 2`
for the MLE on a product probability space (`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_isSubGaussianMGF_pi_sixteen {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    IsSubGaussianMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)
      (Measure.pi μ) :=
  mle_isSubGaussianMGF_sixteen_of_eight (mle_isSubGaussianMGF_pi μ hΘ hl hf hf_meas hdist)

/-- Two-sided sub-Gaussian tail bound for the MLE on a product probability space
(`arXiv:2210.09398` Theorem 1, eq. `\label{eq:subG}`). -/
theorem mle_measureReal_abs_sub_gt_le_subG_pi {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    {f : (Fin n → 𝒳) → ℝ} (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t ^ 2 / (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)) :=
  mle_subG_of_isSubGaussianMGF (mle_isSubGaussianMGF_pi μ hΘ hl hf hf_meas hdist) ht

/-- Two-sided sub-Gamma MGF classification of the MLE on a product probability space
(`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_hasTwoSidedSubGammaMGF_pi {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    HasTwoSidedSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (Real.toNNReal (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2))
      (Real.toNNReal (cl / (cH * (n : ℝ))) * Finset.univ.sup (fun k : Fin n ↦
        Real.toNNReal (orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))))
      (Measure.pi μ) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hres := hasTwoSidedSubGammaMGF_of_coordCondLipschitz_theta1 μ hf_meas (by positivity)
    (mle_coordCondLipschitz_theta1 μ hΘ hl hf hf_meas hdist) hdist
  simpa only [show 2 * (cl / (cH * (n : ℝ))) ^ 2 = 2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) by ring]
    using hres

/-- Paper `IsSubGammaMGF` classification of the MLE on a product probability space when at least one
coordinate distance has positive $\theta_1$-norm (`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`).
-/
theorem mle_isSubGammaMGF_pi {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    (hdist_pos : ∃ k : Fin n,
      0 < orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) :
    IsSubGammaMGF (fun z ↦ f z - ∫ w, f w ∂(Measure.pi μ))
      (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2)
      ((cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))))
      (Measure.pi μ) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_isSubGammaMGF_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _) hdist_pos
    (mle_hasTwoSidedSubGammaMGF_pi μ hΘ hl hf hf_meas hdist)

/-- Two-sided sub-Gamma quantile tail bound for the MLE on a product probability space
(`arXiv:2210.09398` Corollary 1 & Theorem 1, eq. `\label{eq:SUBG}`). -/
theorem mle_measureReal_abs_sub_gt_quantile_le_pi {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    {f : (Fin n → 𝒳) → ℝ} (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z |
        2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n,
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2) * t) +
        (cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) * t <
          |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_quantile_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _)
    (mle_hasTwoSidedSubGammaMGF_pi μ hΘ hl hf hf_meas hdist) ht

/-- High-probability quantile bound for the MLE on a product probability space
(`arXiv:2210.09398` Corollary 1 & Theorem 1, eq. `\label{eq:SUBG}`). -/
theorem mle_measureReal_abs_sub_le_quantile_ge_pi {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    {f : (Fin n → 𝒳) → ℝ} (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤ (Measure.pi μ).real {z |
      |f z - ∫ w, f w ∂(Measure.pi μ)| ≤
        2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n,
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2) * t) +
        (cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) * t} :=
  measureReal_abs_le_of_gt_le (hf_meas.sub measurable_const)
    (mle_measureReal_abs_sub_gt_quantile_le_pi μ hΘ hl hf hf_meas hdist ht)

/-- Two-sided Bernstein-form sub-exponential tail bound for the MLE on a product probability space
(`arXiv:2210.09398` Theorem 1, eq. `\label{eq:subE}`). -/
theorem mle_measureReal_abs_sub_gt_le_subE_pi {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ}
    {f : (Fin n → 𝒳) → ℝ} (μ : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (μ k)]
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {z | t < |f z - ∫ w, f w ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-t ^ 2 / (4 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
          ∑ k : Fin n, orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k)) ^ 2 +
        2 * cl / (cH * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) ((μ k).prod (μ k))) * t)) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_subE_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _)
    (mle_hasTwoSidedSubGammaMGF_pi μ hΘ hl hf hf_meas hdist) ht

end Theorem1Pi

/-! ### 4. Theorem 1 (`\label{thm:MLE}`) for Independent Random Variables (`iIndepFun`) -/

section Theorem1Indep

private lemma map_pair_eq_prod_self {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → 𝒳}
    (hX : Measurable X) (hY : Measurable Y) (hind : X ⟂ᵢ[P] Y) (hlaw : P.map Y = P.map X) :
    P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map X) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind, hlaw]

/-- Sharp sub-Gaussian MGF classification of the MLE for independent random variables
(`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_isSubGaussianMGF_iIndepFun {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) :
    IsSubGaussianMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (8 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2) P := by
  let μ k := P.map (X k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas k).aemeasurable).mpr inferInstance
  have hT_meas : Measurable (fun ω k ↦ X k ω) := measurable_pi_iff.mpr hX_meas
  have hmap_pi : P.map (fun ω k ↦ X k ω) = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable
  have hint_eq : ∫ ω', f (fun k ↦ X k ω') ∂P = ∫ w, f w ∂(Measure.pi μ) := by
    rw [← hmap_pi, integral_map hT_meas.aemeasurable hf_meas.aestronglyMeasurable]
  have hc k := orliczTheta2Norm_comp_eq_map (μ := P)
    ((hX_meas k).prodMk (hY_meas k)).aemeasurable
    (h := fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) hdist_meas.aestronglyMeasurable
  have hpair k : P.map (fun ω ↦ (X k ω, Y k ω)) = (μ k).prod (μ k) :=
    map_pair_eq_prod_self (hX_meas k) (hY_meas k) (hXY_indep k) (hXY_law k)
  have hdist' k := hpair k ▸ hc k
  have hpi := mle_isSubGaussianMGF_pi μ hΘ hl hf hf_meas fun k ↦ (hdist' k).1.mp (hdist k)
  rw [isSubGaussianMGF_iff] at hpi ⊢
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  have hS_nn : 0 ≤ ∑ k : Fin n, orliczTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by positivity, ?_, ?_⟩
  · simpa only [hint_eq] using
      (integral_map hT_meas.aemeasurable (hf_meas.sub measurable_const).aestronglyMeasurable
        (f := fun w ↦ f w - ∫ w', f w' ∂(Measure.pi μ))).symm.trans (by
        rw [hmap_pi]; exact hpi.2.1)
  · rw [Finset.sum_congr rfl fun k _ ↦ by rw [(hdist' k).2]]
    simpa only [Function.comp_def, hint_eq] using
      HasSubgaussianMGF.of_map hT_meas.aemeasurable (by rw [hmap_pi]; exact hpi.2.2)

/-- Literal sub-Gaussian variance parameter `16 * cl ^ 2 / (cH ^ 2 * n ^ 2) * ∑ d_k ^ 2`
for the MLE with independent random variables (`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_isSubGaussianMGF_iIndepFun_sixteen {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) :
    IsSubGaussianMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2) P :=
  mle_isSubGaussianMGF_sixteen_of_eight (mle_isSubGaussianMGF_iIndepFun hΘ hl hf hf_meas X Y
    hX_meas hY_meas hX_indep hXY_indep hXY_law hdist_meas hdist)

/-- Two-sided sub-Gaussian tail bound for the MLE with independent random variables
(`arXiv:2210.09398` Theorem 1, eq. `\label{eq:subG}`). -/
theorem mle_measureReal_abs_sub_gt_le_subG {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta2Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2)) :=
  mle_subG_of_isSubGaussianMGF (mle_isSubGaussianMGF_iIndepFun hΘ hl hf hf_meas X Y hX_meas
    hY_meas hX_indep hXY_indep hXY_law hdist_meas hdist) ht

/-- Two-sided sub-Gamma MGF classification of the MLE for independent random variables
(`arXiv:2210.09398` Theorem 1, `\label{thm:MLE}`). -/
theorem mle_hasTwoSidedSubGammaMGF_iIndepFun {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (Real.toNNReal (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2))
      (Real.toNNReal (cl / (cH * (n : ℝ))) * Finset.univ.sup (fun k : Fin n ↦
        Real.toNNReal (orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P))) P := by
  let μ k := P.map (X k)
  have _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas k).aemeasurable).mpr inferInstance
  have hT_meas : Measurable (fun ω k ↦ X k ω) := measurable_pi_iff.mpr hX_meas
  have hmap_pi : P.map (fun ω k ↦ X k ω) = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun k ↦ (hX_meas k).aemeasurable
  have hint_eq : ∫ ω', f (fun k ↦ X k ω') ∂P = ∫ w, f w ∂(Measure.pi μ) := by
    rw [← hmap_pi, integral_map hT_meas.aemeasurable hf_meas.aestronglyMeasurable]
  have hc k := orliczTheta1Norm_comp_eq_map (μ := P)
    ((hX_meas k).prodMk (hY_meas k)).aemeasurable
    (h := fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) hdist_meas.aestronglyMeasurable
  have hpair k : P.map (fun ω ↦ (X k ω, Y k ω)) = (μ k).prod (μ k) :=
    map_pair_eq_prod_self (hX_meas k) (hY_meas k) (hXY_indep k) (hXY_law k)
  have hdist' k := hpair k ▸ hc k
  have hpi := mle_hasTwoSidedSubGammaMGF_pi μ hΘ hl hf hf_meas fun k ↦ (hdist' k).1.mp (hdist k)
  simp_rw [(hdist' _).2]
  simpa only [Function.comp_def, hint_eq] using
    HasTwoSidedSubGammaMGF.of_map hT_meas.aemeasurable (by rw [hmap_pi]; exact hpi)

/-- Paper `IsSubGammaMGF` classification of the MLE for independent random variables when at least
one coordinate distance has positive $\theta_1$-norm (`arXiv:2210.09398` Theorem 1,
`\label{thm:MLE}`). -/
theorem mle_isSubGammaMGF_iIndepFun {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)
    (hdist_pos : ∃ k : Fin n, 0 < orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) :
    IsSubGammaMGF (fun ω ↦ f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P)
      (2 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
        ∑ k : Fin n, orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2)
      ((cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)) P := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_isSubGammaMGF_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _) hdist_pos
    (mle_hasTwoSidedSubGammaMGF_iIndepFun hΘ hl hf hf_meas X Y hX_meas hY_meas hX_indep hXY_indep
      hXY_law hdist_meas hdist)

/-- Two-sided sub-Gamma quantile tail bound for the MLE with independent random variables
(`arXiv:2210.09398` Corollary 1 & Theorem 1, eq. `\label{eq:SUBG}`). -/
theorem mle_measureReal_abs_sub_gt_quantile_le {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω |
        2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n,
          orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2) * t) +
        (cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) * t <
          |f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P|} ≤
      2 * Real.exp (-t) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_quantile_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _)
    (mle_hasTwoSidedSubGammaMGF_iIndepFun hΘ hl hf hf_meas X Y hX_meas hY_meas hX_indep hXY_indep
      hXY_law hdist_meas hdist) ht

/-- High-probability quantile bound for the MLE with independent random variables
(`arXiv:2210.09398` Corollary 1 & Theorem 1, eq. `\label{eq:SUBG}`). -/
theorem mle_measureReal_abs_sub_le_quantile_ge {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : 𝒳 → ℝ → ℝ} {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      |f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P| ≤
        2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ k : Fin n,
          orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2) * t) +
        (cl / (cH * (n : ℝ))) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) * t} :=
  measureReal_abs_le_of_gt_le
    ((hf_meas.comp (measurable_pi_iff.mpr hX_meas)).sub measurable_const)
    (mle_measureReal_abs_sub_gt_quantile_le hΘ hl hf hf_meas X Y hX_meas hY_meas hX_indep
      hXY_indep hXY_law hdist_meas hdist ht)

/-- Two-sided Bernstein-form sub-exponential tail bound for the MLE with independent random
variables (`arXiv:2210.09398` Theorem 1, eq. `\label{eq:subE}`). -/
theorem mle_measureReal_abs_sub_gt_le_subE {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {Θ : Set ℝ} {n : ℕ} [NeZero n] {cH cl : ℝ} {f : (Fin n → 𝒳) → ℝ}
    (hΘ : Convex ℝ Θ) (hl : HasRegularScore l Θ cH cl) (hf : IsMleEstimator l Θ n f)
    (hf_meas : Measurable f) (X Y : Fin n → Ω → 𝒳)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_indep : iIndepFun X P) (hXY_indep : ∀ k, X k ⟂ᵢ[P] Y k)
    (hXY_law : ∀ k, P.map (Y k) = P.map (X k))
    (hdist_meas : Measurable fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2)
    (hdist : ∀ k : Fin n, HasFiniteTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |f (fun k ↦ X k ω) - ∫ ω', f (fun k ↦ X k ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (4 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) *
          ∑ k : Fin n, orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P ^ 2 +
        2 * cl / (cH * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
          orliczTheta1Norm (fun ω ↦ dist (X k ω) (Y k ω)) P) * t)) := by
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Θ cH cl).mp hl
  exact mle_subE_of_hasTwoSided hcH hcl (fun k ↦ orliczTheta1Norm_nonneg _ _)
    (mle_hasTwoSidedSubGammaMGF_iIndepFun hΘ hl hf hf_meas X Y hX_meas hY_meas hX_indep hXY_indep
      hXY_law hdist_meas hdist) ht

end Theorem1Indep

end Papers.arxiv_2210_09398
