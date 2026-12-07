module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08635.MomentsAndQuantiles

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Generalized Quantile Loss: Continuity, Convexity, and Coercivity

Supporting infrastructure for Example 4.2 (`main.tex`, lines 668–671): defines
`generalizedQuantileLoss` and its integrable domain `generalizedQuantileProbaSet`, and proves
continuity, convexity, and coercivity of the expected generalized quantile loss for convex,
strictly increasing functions `φ₁, φ₂ : [0, ∞) → [0, ∞)` normalized by `φ₁ 0 = φ₂ 0 = 0`
(deriving right-continuity at `0` from convexity).
-/

public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-- Generalized $\tau$-quantile loss $L_{\tau, \phi_1, \phi_2}(a, y) = \mathbf{1}\{y \le a\}
(1 - \tau) \phi_1(|a - y|) + \mathbf{1}\{y > a\} \tau \phi_2(|a - y|)$ (`main.tex`, line 669). -/
@[expose] noncomputable def generalizedQuantileLoss (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a y : ℝ) : ℝ :=
  Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
    Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y|

/-- Definitional unfolding of `generalizedQuantileLoss`. -/
theorem generalizedQuantileLoss_def (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    generalizedQuantileLoss τ φ₁ φ₂ = fun a y : ℝ ↦
      Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
        Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y| := rfl

/-- Evaluation formula for `generalizedQuantileLoss`. -/
@[simp, grind =]
theorem generalizedQuantileLoss_apply (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) (a y : ℝ) :
    generalizedQuantileLoss τ φ₁ φ₂ a y =
      Set.indicator (Set.Iic a) 1 y * (1 - τ) * φ₁ |a - y| +
        Set.indicator (Set.Ioi a) 1 y * τ * φ₂ |a - y| := rfl

/-- The natural domain of probability measures on `↥(Set.univ : Set ℝ)` for which
`generalizedQuantileLoss τ φ₁ φ₂ a` is integrable for every action `a : ℝ`. -/
@[expose] def generalizedQuantileProbaSet (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    Set (ProbabilityMeasure ↥(Set.univ : Set ℝ)) :=
  {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
    ∀ a : ℝ, Integrable (fun y : ↥(Set.univ : Set ℝ) ↦
      generalizedQuantileLoss τ φ₁ φ₂ a y.1) (P : Measure ↥(Set.univ : Set ℝ))}

/-- Definitional unfolding of `generalizedQuantileProbaSet`. -/
theorem generalizedQuantileProbaSet_def (τ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    generalizedQuantileProbaSet τ φ₁ φ₂ =
      {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        ∀ a : ℝ, Integrable (fun y : ↥(Set.univ : Set ℝ) ↦
          generalizedQuantileLoss τ φ₁ φ₂ a y.1) (P : Measure ↥(Set.univ : Set ℝ))} := rfl

/-- Membership characterization for `generalizedQuantileProbaSet`. -/
theorem mem_generalizedQuantileProbaSet_iff {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)} :
    P ∈ generalizedQuantileProbaSet τ φ₁ φ₂ ↔
      ∀ a : ℝ, Integrable (fun y : ↥(Set.univ : Set ℝ) ↦
        generalizedQuantileLoss τ φ₁ φ₂ a y.1) (P : Measure ↥(Set.univ : Set ℝ)) := Iff.rfl

lemma generalizedQuantileLoss_eq_max {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0) (a y : ℝ) :
    generalizedQuantileLoss τ φ₁ φ₂ a y =
      (1 - τ) * φ₁ (max (a - y) 0) + τ * φ₂ (max (y - a) 0) := by
  rw [generalizedQuantileLoss_apply]
  rcases le_or_gt y a with hy | hy
  · have h1 : Set.indicator (Set.Iic a) (1 : ℝ → ℝ) y = 1 := Set.indicator_of_mem hy _
    have h2 : Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) y = 0 :=
      Set.indicator_of_notMem (not_lt.mpr hy) _
    have hmax1 : max (a - y) 0 = a - y := max_eq_left (sub_nonneg.mpr hy)
    have hmax2 : max (y - a) 0 = 0 := max_eq_right (sub_nonpos.mpr hy)
    have habs : |a - y| = a - y := abs_of_nonneg (sub_nonneg.mpr hy)
    rw [h1, h2, hmax1, hmax2, habs, hφ₂_zero]
    ring
  · have h1 : Set.indicator (Set.Iic a) (1 : ℝ → ℝ) y = 0 :=
      Set.indicator_of_notMem (not_le.mpr hy) _
    have h2 : Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) y = 1 := Set.indicator_of_mem hy _
    have hmax1 : max (a - y) 0 = 0 := max_eq_right (sub_nonpos.mpr hy.le)
    have hmax2 : max (y - a) 0 = y - a := max_eq_left (sub_nonneg.mpr hy.le)
    have habs : |a - y| = y - a := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hy.le)
    rw [h1, h2, hmax1, hmax2, habs, hφ₁_zero]
    ring

lemma continuousOn_Ici_of_convexOn {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hcont0 : ContinuousWithinAt φ (Set.Ici (0 : ℝ)) 0) :
    ContinuousOn φ (Set.Ici (0 : ℝ)) := by
  have hIoi_cont : ContinuousOn φ (Set.Ioi (0 : ℝ)) :=
    (hconv.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).continuousOn isOpen_Ioi
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact hcont0
  · exact (hIoi_cont.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt

lemma continuousWithinAt_zero_of_convexOn_Ici {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hmono : MonotoneOn φ (Set.Ici (0 : ℝ)))
    (hzero : φ 0 = 0) :
    ContinuousWithinAt φ (Set.Ici (0 : ℝ)) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h01 : 0 ≤ φ 1 := hzero ▸ hmono le_rfl zero_le_one zero_le_one
  refine ⟨min 1 (ε / (φ 1 + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hy] at hdist
  have hy1 : y ≤ 1 := (hdist.trans_le (min_le_left _ _)).le
  have hconv_le := hconv.2 (x := 0) le_rfl (y := 1) zero_le_one (sub_nonneg.mpr hy1) hy (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hzero] at hconv_le
  have hφy_nn : 0 ≤ φ y := hzero ▸ hmono le_rfl hy hy
  rw [Real.dist_eq, hzero, sub_zero, abs_of_nonneg hφy_nn]
  have hmul : y * φ 1 ≤ (ε / (φ 1 + 1)) * φ 1 :=
    mul_le_mul_of_nonneg_right (hdist.le.trans (min_le_right _ _)) h01
  have hlt : (ε / (φ 1 + 1)) * φ 1 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  exact hconv_le.trans_lt (hmul.trans_lt hlt)

lemma continuous_generalizedQuantileLoss {τ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    (hφ₁_cont : ContinuousOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Ici (0 : ℝ))) (a : ℝ) :
    Continuous (fun y : ℝ ↦ generalizedQuantileLoss τ φ₁ φ₂ a y) := by
  have heq : (fun y : ℝ ↦ generalizedQuantileLoss τ φ₁ φ₂ a y) =
      fun y : ℝ ↦ (1 - τ) * φ₁ (max (a - y) 0) + τ * φ₂ (max (y - a) 0) :=
    funext (generalizedQuantileLoss_eq_max hφ₁_zero hφ₂_zero a)
  rw [heq]
  have hc₁ : Continuous (fun y : ℝ ↦ φ₁ (max (a - y) 0)) :=
    hφ₁_cont.comp_continuous ((continuous_const.sub continuous_id).max continuous_const)
      fun y ↦ le_max_right _ _
  have hc₂ : Continuous (fun y : ℝ ↦ φ₂ (max (y - a) 0)) :=
    hφ₂_cont.comp_continuous ((continuous_id.sub continuous_const).max continuous_const)
      fun y ↦ le_max_right _ _
  exact (continuous_const.mul hc₁).add (continuous_const.mul hc₂)

lemma convexOn_generalizedQuantileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : MonotoneOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : MonotoneOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun a : ℝ ↦ generalizedQuantileLoss τ φ₁ φ₂ a y) := by
  have heq : (fun a : ℝ ↦ generalizedQuantileLoss τ φ₁ φ₂ a y) =
      fun a : ℝ ↦ (1 - τ) * φ₁ (max (a - y) 0) + τ * φ₂ (max (y - a) 0) :=
    funext fun a ↦ generalizedQuantileLoss_eq_max hφ₁_zero hφ₂_zero a y
  rw [heq]
  have hc₁ : ConvexOn ℝ Set.univ (fun a : ℝ ↦ φ₁ (max (a - y) 0)) := by
    refine ⟨convex_univ, fun a₁ _ a₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    have hmax_le : max (t₁ * a₁ + t₂ * a₂ - y) 0 ≤
        t₁ * max (a₁ - y) 0 + t₂ * max (a₂ - y) 0 := by
      have h1 : t₁ * a₁ + t₂ * a₂ - y = t₁ * (a₁ - y) + t₂ * (a₂ - y) := by
        calc t₁ * a₁ + t₂ * a₂ - y
          _ = t₁ * a₁ + t₂ * a₂ - (t₁ + t₂) * y := by rw [hsum, one_mul]
          _ = t₁ * (a₁ - y) + t₂ * (a₂ - y) := by ring
      rw [h1]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
        (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))
    have hmono := hφ₁_mono (le_max_right _ _)
      (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _))) hmax_le
    exact hmono.trans (hφ₁_conv.2 (le_max_right _ _) (le_max_right _ _) ht₁ ht₂ hsum)
  have hc₂ : ConvexOn ℝ Set.univ (fun a : ℝ ↦ φ₂ (max (y - a) 0)) := by
    refine ⟨convex_univ, fun a₁ _ a₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    have hmax_le : max (y - (t₁ * a₁ + t₂ * a₂)) 0 ≤
        t₁ * max (y - a₁) 0 + t₂ * max (y - a₂) 0 := by
      have h1 : y - (t₁ * a₁ + t₂ * a₂) = t₁ * (y - a₁) + t₂ * (y - a₂) := by
        calc y - (t₁ * a₁ + t₂ * a₂)
          _ = (t₁ + t₂) * y - (t₁ * a₁ + t₂ * a₂) := by rw [hsum, one_mul]
          _ = t₁ * (y - a₁) + t₂ * (y - a₂) := by ring
      rw [h1]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
        (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))
    have hmono := hφ₂_mono (le_max_right _ _)
      (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _))) hmax_le
    exact hmono.trans (hφ₂_conv.2 (le_max_right _ _) (le_max_right _ _) ht₁ ht₂ hsum)
  exact (hc₁.smul (sub_pos.mpr hτ.2).le).add (hc₂.smul hτ.1.le)

lemma generalizedQuantileLoss_nonneg {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_mono : MonotoneOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : MonotoneOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0) (a y : ℝ) :
    0 ≤ generalizedQuantileLoss τ φ₁ φ₂ a y := by
  rw [generalizedQuantileLoss_eq_max hφ₁_zero hφ₂_zero]
  have h1 : 0 ≤ φ₁ (max (a - y) 0) := by
    conv_lhs => rw [← hφ₁_zero]
    exact hφ₁_mono le_rfl (le_max_right (a - y) 0) (le_max_right (a - y) 0)
  have h2 : 0 ≤ φ₂ (max (y - a) 0) := by
    conv_lhs => rw [← hφ₂_zero]
    exact hφ₂_mono le_rfl (le_max_right (y - a) 0) (le_max_right (y - a) 0)
  exact add_nonneg (mul_nonneg (sub_pos.mpr hτ.2).le h1) (mul_nonneg hτ.1.le h2)

private lemma linear_lower_bound_of_convexOn_Ici {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hzero : φ 0 = 0) {u : ℝ} (hu : 1 ≤ u) :
    φ 1 * u ≤ φ u := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : (1 - u⁻¹) + u⁻¹ = 1 := by ring
  have h0_nn : 0 ≤ 1 - u⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hu)
  have hu_inv_nn : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
  have hconv_ineq := hconv.2 (x := 0) le_rfl (y := u) hu_pos.le h0_nn hu_inv_nn h1
  have hcomb : (1 - u⁻¹) * 0 + u⁻¹ * u = 1 := by
    simp only [mul_zero, zero_add, inv_mul_cancel₀ hu_pos.ne']
  simp only [smul_eq_mul] at hconv_ineq
  rw [hcomb, hzero, mul_zero, zero_add] at hconv_ineq
  calc φ 1 * u
    _ ≤ (u⁻¹ * φ u) * u := mul_le_mul_of_nonneg_right hconv_ineq hu_pos.le
    _ = φ u := by field_simp [hu_pos.ne']

private lemma exists_Icc_measureReal_ge_half (P : ProbabilityMeasure ↥(Set.univ : Set ℝ)) :
    ∃ M : ℝ, 0 < M ∧
      (1 / 2 : ℝ) ≤ (P : Measure ↥(Set.univ : Set ℝ)).real
        {y : ↥(Set.univ : Set ℝ) | y.1 ∈ Set.Icc (-M) M} := by
  let E : ℕ → Set ↥(Set.univ : Set ℝ) := fun n ↦
    {y : ↥(Set.univ : Set ℝ) | y.1 ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)}
  have hE_mono : Monotone E := by
    intro m n hmn y hy
    have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hE_univ : ⋃ n : ℕ, E n = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |y.1|
    refine ⟨n, ?_⟩
    rw [abs_lt] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have htend : Tendsto (fun n : ℕ ↦ (P : Measure ↥(Set.univ : Set ℝ)) (E n))
      atTop (𝓝 ((P : Measure ↥(Set.univ : Set ℝ)) Set.univ)) := by
    rw [← hE_univ]
    exact tendsto_measure_iUnion_atTop hE_mono
  rw [measure_univ] at htend
  have htend_real : Tendsto (fun n : ℕ ↦ (P : Measure ↥(Set.univ : Set ℝ)).real (E n))
      atTop (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  exact ⟨(N : ℝ) + 1, by positivity, hN.le⟩

lemma tendsto_integral_generalizedQuantileLoss_atTop {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₁)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P ∈ generalizedQuantileProbaSet τ φ₁ φ₂) :
    Tendsto (fun a : ℝ ↦ ∫ y : ↥(Set.univ : Set ℝ),
      generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ))) atTop atTop := by
  obtain ⟨M, _, hM⟩ := exists_Icc_measureReal_ge_half P
  let E : Set ↥(Set.univ : Set ℝ) := {y | y.1 ∈ Set.Icc (-M) M}
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage measurable_subtype_coe
  have hφ₁_one : 0 < φ₁ 1 := hφ₁_zero ▸ hφ₁_mono le_rfl zero_le_one zero_lt_one
  have hc_pos : 0 < (1 / 2 : ℝ) * ((1 - τ) * φ₁ 1) :=
    mul_pos (by norm_num) (mul_pos (sub_pos.mpr hτ.2) hφ₁_one)
  have htend_rhs : Tendsto (fun a : ℝ ↦ (1 / 2 : ℝ) * ((1 - τ) * φ₁ 1) * (a - M)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc_pos
  refine tendsto_atTop_mono' atTop ?_ htend_rhs
  filter_upwards [eventually_ge_atTop (M + 1)] with a ha
  have h_pt : ∀ y ∈ E, (1 - τ) * φ₁ 1 * (a - M) ≤ generalizedQuantileLoss τ φ₁ φ₂ a y.1 := by
    intro y hy
    have hay : 1 ≤ a - y.1 := by linarith [hy.2]
    have hy_le : y.1 ≤ a := by linarith [hy.2]
    rw [generalizedQuantileLoss_eq_max hφ₁_zero hφ₂_zero,
      max_eq_left (sub_nonneg.mpr hy_le), max_eq_right (sub_nonpos.mpr hy_le),
      hφ₂_zero, mul_zero, add_zero]
    have hlin := linear_lower_bound_of_convexOn_Ici hφ₁_conv hφ₁_zero hay
    have hmono : φ₁ 1 * (a - M) ≤ φ₁ 1 * (a - y.1) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.2]) hφ₁_one.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono.trans hlin) (sub_pos.mpr hτ.2).le
  have h_const_int : IntegrableOn (fun _ : ↥(Set.univ : Set ℝ) ↦ (1 - τ) * φ₁ 1 * (a - M))
      E (P : Measure ↥(Set.univ : Set ℝ)) := integrableOn_const
  have h_set_le : (P : Measure ↥(Set.univ : Set ℝ)).real E * ((1 - τ) * φ₁ 1 * (a - M)) ≤
      ∫ y in E, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) := by
    have h1 := setIntegral_mono_on h_const_int (hP a).integrableOn hE_meas h_pt
    rwa [setIntegral_const, smul_eq_mul] at h1
  have h_all_le :
      ∫ y in E, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) ≤
      ∫ y, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) :=
    setIntegral_le_integral (hP a) (Eventually.of_forall fun y ↦
      generalizedQuantileLoss_nonneg hτ hφ₁_mono.monotoneOn hφ₂_mono.monotoneOn
        hφ₁_zero hφ₂_zero a y.1)
  have h_nonneg_factor : 0 ≤ (1 - τ) * φ₁ 1 * (a - M) :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hτ.2).le hφ₁_one.le) (by linarith)
  have h_half_le : (1 / 2 : ℝ) * ((1 - τ) * φ₁ 1) * (a - M) ≤
      (P : Measure ↥(Set.univ : Set ℝ)).real E * ((1 - τ) * φ₁ 1 * (a - M)) := by
    rw [mul_assoc (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hM h_nonneg_factor
  exact h_half_le.trans (h_set_le.trans h_all_le)

lemma tendsto_integral_generalizedQuantileLoss_atBot {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₂_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ₂)
    (hφ₁_mono : StrictMonoOn φ₁ (Set.Ici (0 : ℝ)))
    (hφ₂_mono : StrictMonoOn φ₂ (Set.Ici (0 : ℝ)))
    (hφ₁_zero : φ₁ 0 = 0) (hφ₂_zero : φ₂ 0 = 0)
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ)}
    (hP : P ∈ generalizedQuantileProbaSet τ φ₁ φ₂) :
    Tendsto (fun a : ℝ ↦ ∫ y : ↥(Set.univ : Set ℝ),
      generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ))) atBot atTop := by
  obtain ⟨M, _, hM⟩ := exists_Icc_measureReal_ge_half P
  let E : Set ↥(Set.univ : Set ℝ) := {y | y.1 ∈ Set.Icc (-M) M}
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage measurable_subtype_coe
  have hφ₂_one : 0 < φ₂ 1 := hφ₂_zero ▸ hφ₂_mono le_rfl zero_le_one zero_lt_one
  have hc_pos : 0 < (1 / 2 : ℝ) * (τ * φ₂ 1) := mul_pos (by norm_num) (mul_pos hτ.1 hφ₂_one)
  have htend_rhs : Tendsto (fun a : ℝ ↦ (1 / 2 : ℝ) * (τ * φ₂ 1) * (-M - a)) atBot atTop := by
    have hneg : Tendsto (fun a : ℝ ↦ -M + (-a)) atBot atTop :=
      tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
    have hneg' : Tendsto (fun a : ℝ ↦ -M - a) atBot atTop := by
      simpa only [sub_eq_add_neg] using hneg
    exact hneg'.const_mul_atTop hc_pos
  refine tendsto_atTop_mono' atBot ?_ htend_rhs
  filter_upwards [eventually_le_atBot (-M - 1)] with a ha
  have h_pt : ∀ y ∈ E, τ * φ₂ 1 * (-M - a) ≤ generalizedQuantileLoss τ φ₁ φ₂ a y.1 := by
    intro y hy
    have hya : 1 ≤ y.1 - a := by linarith [hy.1]
    have ha_le : a ≤ y.1 := by linarith [hy.1]
    rw [generalizedQuantileLoss_eq_max hφ₁_zero hφ₂_zero,
      max_eq_right (sub_nonpos.mpr ha_le), max_eq_left (sub_nonneg.mpr ha_le),
      hφ₁_zero, mul_zero, zero_add]
    have hlin := linear_lower_bound_of_convexOn_Ici hφ₂_conv hφ₂_zero hya
    have hmono : φ₂ 1 * (-M - a) ≤ φ₂ 1 * (y.1 - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) hφ₂_one.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono.trans hlin) hτ.1.le
  have h_const_int : IntegrableOn (fun _ : ↥(Set.univ : Set ℝ) ↦ τ * φ₂ 1 * (-M - a))
      E (P : Measure ↥(Set.univ : Set ℝ)) := integrableOn_const
  have h_set_le : (P : Measure ↥(Set.univ : Set ℝ)).real E * (τ * φ₂ 1 * (-M - a)) ≤
      ∫ y in E, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) := by
    have h1 := setIntegral_mono_on h_const_int (hP a).integrableOn hE_meas h_pt
    rwa [setIntegral_const, smul_eq_mul] at h1
  have h_all_le :
      ∫ y in E, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) ≤
      ∫ y, generalizedQuantileLoss τ φ₁ φ₂ a y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) :=
    setIntegral_le_integral (hP a) (Eventually.of_forall fun y ↦
      generalizedQuantileLoss_nonneg hτ hφ₁_mono.monotoneOn hφ₂_mono.monotoneOn
        hφ₁_zero hφ₂_zero a y.1)
  have h_nonneg_factor : 0 ≤ τ * φ₂ 1 * (-M - a) :=
    mul_nonneg (mul_nonneg hτ.1.le hφ₂_one.le) (by linarith)
  have h_half_le : (1 / 2 : ℝ) * (τ * φ₂ 1) * (-M - a) ≤
      (P : Measure ↥(Set.univ : Set ℝ)).real E * (τ * φ₂ 1 * (-M - a)) := by
    rw [mul_assoc (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hM h_nonneg_factor
  exact h_half_le.trans (h_set_le.trans h_all_le)

/-- Power-moment inclusion for `generalizedQuantileProbaSet`: for exponents `1 ≤ p, q`, any
distribution on `↥(Set.univ : Set ℝ)` whose real pushforward has finite `|·| ^ p` and `|·| ^ q`
moments belongs to `generalizedQuantileProbaSet τ (· ^ p) (· ^ q)`. -/
theorem momentProbaSet_rpow_subset_generalizedQuantileProbaSet (τ : ℝ) {p q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    {P : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ p) ∧
      P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ momentProbaSet (fun y : ℝ ↦ |y| ^ q)} ⊆
    generalizedQuantileProbaSet τ (fun u : ℝ ↦ u ^ p) (fun u : ℝ ↦ u ^ q) := by
  intro P ⟨hPp, hPq⟩ a
  have hp_meas : Measurable (fun y : ↥(Set.univ : Set ℝ) ↦ |a - y.1| ^ p) :=
    (continuous_abs.measurable.comp (measurable_const.sub measurable_subtype_coe)).pow_const p
  have hq_meas : Measurable (fun y : ↥(Set.univ : Set ℝ) ↦ |a - y.1| ^ q) :=
    (continuous_abs.measurable.comp (measurable_const.sub measurable_subtype_coe)).pow_const q
  have hPp_sub : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ |y.1| ^ p)
      (P : Measure ↥(Set.univ : Set ℝ)) :=
    (integrable_map_measure ((continuous_abs.measurable.comp measurable_id).pow_const
      p).aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hPp
  have hPq_sub : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ |y.1| ^ q)
      (P : Measure ↥(Set.univ : Set ℝ)) :=
    (integrable_map_measure ((continuous_abs.measurable.comp measurable_id).pow_const
      q).aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hPq
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hp_int : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ |a - y.1| ^ p)
      (P : Measure ↥(Set.univ : Set ℝ)) := by
    refine Integrable.mono'
      ((integrable_const (|a| ^ p) |>.add hPp_sub).const_mul ((2 : ℝ) ^ p))
      hp_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hle : |a - y.1| ≤ 2 * max |a| |y.1| := by
      have h1 : |a - y.1| ≤ |a| + |y.1| := abs_sub a y.1
      linarith [le_max_left |a| |y.1|, le_max_right |a| |y.1|]
    have hpow : |a - y.1| ^ p ≤ (2 * max |a| |y.1|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hle hp0
    rw [Real.mul_rpow zero_le_two (le_trans (abs_nonneg _) (le_max_left _ _))] at hpow
    have hmax : (max |a| |y.1|) ^ p ≤ |a| ^ p + |y.1| ^ p := by
      rcases le_total |a| |y.1| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _))
  have hq_int : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ |a - y.1| ^ q)
      (P : Measure ↥(Set.univ : Set ℝ)) := by
    refine Integrable.mono'
      ((integrable_const (|a| ^ q) |>.add hPq_sub).const_mul ((2 : ℝ) ^ q))
      hq_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hle : |a - y.1| ≤ 2 * max |a| |y.1| := by
      have h1 : |a - y.1| ≤ |a| + |y.1| := abs_sub a y.1
      linarith [le_max_left |a| |y.1|, le_max_right |a| |y.1|]
    have hpow : |a - y.1| ^ q ≤ (2 * max |a| |y.1|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) hle hq0
    rw [Real.mul_rpow zero_le_two (le_trans (abs_nonneg _) (le_max_left _ _))] at hpow
    have hmax : (max |a| |y.1|) ^ q ≤ |a| ^ q + |y.1| ^ q := by
      rcases le_total |a| |y.1| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two _))
  have hterm1 : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦
      Set.indicator (Set.Iic a) 1 y.1 * (1 - τ) * |a - y.1| ^ p)
      (P : Measure ↥(Set.univ : Set ℝ)) := by
    have heq : (fun y : ↥(Set.univ : Set ℝ) ↦
        Set.indicator (Set.Iic a) 1 y.1 * (1 - τ) * |a - y.1| ^ p) =
        Set.indicator {y : ↥(Set.univ : Set ℝ) | y.1 ≤ a}
          (fun y ↦ (1 - τ) * |a - y.1| ^ p) := by
      ext y
      by_cases hy : y.1 ≤ a
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy),
          Set.indicator_of_mem (s := {y : ↥(Set.univ : Set ℝ) | y.1 ≤ a}) hy]
        simp
      · rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr (not_le.mp hy)),
          Set.indicator_of_notMem (s := {y : ↥(Set.univ : Set ℝ) | y.1 ≤ a}) hy]
        simp
    rw [heq]
    exact (hp_int.const_mul (1 - τ)).indicator (measurableSet_Iic.preimage measurable_subtype_coe)
  have hterm2 : Integrable (fun y : ↥(Set.univ : Set ℝ) ↦
      Set.indicator (Set.Ioi a) 1 y.1 * τ * |a - y.1| ^ q)
      (P : Measure ↥(Set.univ : Set ℝ)) := by
    have heq : (fun y : ↥(Set.univ : Set ℝ) ↦
        Set.indicator (Set.Ioi a) 1 y.1 * τ * |a - y.1| ^ q) =
        Set.indicator {y : ↥(Set.univ : Set ℝ) | a < y.1}
          (fun y ↦ τ * |a - y.1| ^ q) := by
      ext y
      by_cases hy : a < y.1
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
          Set.indicator_of_mem (s := {y : ↥(Set.univ : Set ℝ) | a < y.1}) hy]
        simp
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hy)),
          Set.indicator_of_notMem (s := {y : ↥(Set.univ : Set ℝ) | a < y.1}) hy]
        simp
    rw [heq]
    exact (hq_int.const_mul τ).indicator (measurableSet_Ioi.preimage measurable_subtype_coe)
  refine (hterm1.add hterm2).congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, generalizedQuantileLoss_apply]

/-! ### Expectile loss helpers -/

/-- Asymmetric piecewise quadratic expectile loss $L_\tau(a, y) = |\mathbf{1}\{y \le a\} - \tau|
(a - y)^2$ (`main.tex`, line 665). -/
@[expose] noncomputable def expectileLoss (τ a y : ℝ) : ℝ :=
  |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2
/-- Definitional unfolding of `expectileLoss`. -/
theorem expectileLoss_def (τ : ℝ) :
    expectileLoss τ = fun a y : ℝ ↦ |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2 := rfl
/-- Evaluation formula for `expectileLoss`. -/
@[simp, grind =]
theorem expectileLoss_apply (τ a y : ℝ) :
    expectileLoss τ a y = |Set.indicator (Set.Iic a) 1 y - τ| * (a - y) ^ 2 := rfl

/-- Modified expectile loss $\widetilde{L}_\tau(a, y) = L_\tau(a, y) - L_\tau(0, y)$
(`main.tex`, line 666). -/
@[expose] noncomputable def modifiedExpectileLoss (τ a y : ℝ) : ℝ :=
  expectileLoss τ a y - expectileLoss τ 0 y
/-- Definitional unfolding of `modifiedExpectileLoss`. -/
theorem modifiedExpectileLoss_def (τ : ℝ) :
    modifiedExpectileLoss τ = fun a y : ℝ ↦ expectileLoss τ a y - expectileLoss τ 0 y := rfl
/-- Evaluation formula for `modifiedExpectileLoss`. -/
@[simp, grind =]
theorem modifiedExpectileLoss_apply (τ a y : ℝ) :
    modifiedExpectileLoss τ a y = expectileLoss τ a y - expectileLoss τ 0 y := rfl

lemma abs_ind_Iic_sub_le {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    |Set.indicator (Set.Iic a) 1 y - τ| ≤ 1 := by
  by_cases hya : y ∈ Set.Iic a
  · simp only [Set.indicator_of_mem hya, Pi.one_apply, abs_of_pos (sub_pos.mpr hτ.2)]
    linarith [hτ.1]
  · simp only [Set.indicator_of_notMem hya, zero_sub, abs_neg, abs_of_pos hτ.1]; exact hτ.2.le

lemma expectileLoss_of_le {τ a y : ℝ} (hτ : τ < 1) (hy : y ≤ a) :
    expectileLoss τ a y = (1 - τ) * (a - y) ^ 2 := by
  simp only [expectileLoss_apply, Set.indicator_of_mem (Set.mem_Iic.mpr hy), Pi.one_apply,
    abs_of_pos (sub_pos.mpr hτ)]

lemma expectileLoss_of_gt {τ a y : ℝ} (hτ : 0 < τ) (hy : a < y) :
    expectileLoss τ a y = τ * (a - y) ^ 2 := by
  simp only [expectileLoss_apply, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy),
    zero_sub, abs_neg, abs_of_pos hτ]

lemma measurable_expectileLoss (τ a : ℝ) : Measurable (fun y : ℝ ↦ expectileLoss τ a y) :=
  (continuous_abs.measurable.comp
    ((measurable_const.indicator measurableSet_Iic).sub measurable_const)).mul
    ((measurable_const.sub measurable_id).pow_const 2)

lemma abs_modifiedExpectileLoss_le {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    |modifiedExpectileLoss τ a y| ≤ 2 * a ^ 2 + 2 * |a| * |y| := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h_le_abs : -(|a| * |y|) ≤ a * y ∧ a * y ≤ |a| * |y| := by
    rw [← abs_mul a y]; exact ⟨neg_abs_le _, le_abs_self _⟩
  have habs_quad : |a ^ 2 - 2 * a * y| ≤ 2 * a ^ 2 + 2 * |a| * |y| := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, abs_nonneg a, abs_nonneg y]
  rcases le_or_gt y a with hya | hya <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_le hτ.2 hy0,
      show (1 - τ) * (a - y) ^ 2 - (1 - τ) * (0 - y) ^ 2 = (1 - τ) * (a ^ 2 - 2 * a * y) by ring,
      abs_mul, abs_of_pos h1τ]
    nlinarith [hτ.1, abs_nonneg (a ^ 2 - 2 * a * y)]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_gt hτ.1 hy0,
      show (1 - τ) * (a - y) ^ 2 - τ * (0 - y) ^ 2 =
        (1 - τ) * (a ^ 2 - 2 * a * y) + (1 - 2 * τ) * y ^ 2 by ring, abs_le]
    have hy_sq : y ^ 2 ≤ a ^ 2 := by nlinarith
    constructor <;> nlinarith [hτ.1, sq_nonneg a, sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_le hτ.2 hy0,
      show τ * (a - y) ^ 2 - (1 - τ) * (0 - y) ^ 2 =
        τ * (a ^ 2 - 2 * a * y) - (1 - 2 * τ) * y ^ 2 by ring, abs_le]
    have hy_sq : y ^ 2 ≤ a ^ 2 := by nlinarith
    constructor <;> nlinarith [hτ.1, sq_nonneg a, sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_gt hτ.1 hy0,
      show τ * (a - y) ^ 2 - τ * (0 - y) ^ 2 = τ * (a ^ 2 - 2 * a * y) by ring,
      abs_mul, abs_of_pos hτ.1]
    nlinarith [hτ.2, abs_nonneg (a ^ 2 - 2 * a * y)]

lemma modifiedExpectileLoss_ge {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a y : ℝ) :
    min (1 - τ) τ * a ^ 2 - 3 * |a| * |y| ≤ modifiedExpectileLoss τ a y := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h1τ_le : 1 - τ ≤ 1 := by linarith [hτ.1]
  have hca1 : min (1 - τ) τ * a ^ 2 ≤ (1 - τ) * a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg a)
  have hca2 : min (1 - τ) τ * a ^ 2 ≤ τ * a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg a)
  have h_le_abs : a * y ≤ |a| * |y| := abs_mul a y ▸ le_abs_self _
  have hay1 : (1 - τ) * (a * y) ≤ |a| * |y| := by
    rcases le_or_gt (a * y) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos h1τ.le h).trans
        (mul_nonneg (abs_nonneg a) (abs_nonneg y))
    · exact (mul_le_mul_of_nonneg_right h1τ_le h.le).trans (by linarith)
  have hay2 : τ * (a * y) ≤ |a| * |y| := by
    rcases le_or_gt (a * y) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hτ.1.le h).trans
        (mul_nonneg (abs_nonneg a) (abs_nonneg y))
    · exact (mul_le_mul_of_nonneg_right hτ.2.le h.le).trans (by linarith)
  rcases le_or_gt y a with hya | hya <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_le hτ.2 hy0]
    nlinarith [abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 hya, expectileLoss_of_gt hτ.1 hy0]
    have hy_sq : y ^ 2 ≤ |a| * |y| := by
      rw [abs_of_pos (hy0.trans_le hya), abs_of_pos hy0]; nlinarith
    nlinarith [sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_le hτ.2 hy0]
    have hy_sq : y ^ 2 ≤ |a| * |y| := by
      rw [abs_of_neg (hya.trans_le hy0), abs_of_nonpos hy0]; nlinarith
    nlinarith [sq_nonneg y, abs_nonneg a, abs_nonneg y]
  · rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 hya, expectileLoss_of_gt hτ.1 hy0]
    nlinarith [abs_nonneg a, abs_nonneg y]

private lemma convexOn_sq_max_linear (k b : ℝ) :
    ConvexOn ℝ Set.univ (fun a : ℝ ↦ (max (k * a + b) 0) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : k * (α * u + β * v) + b = α * (k * u + b) + β * (k * v + b) := by
    calc k * (α * u + β * v) + b = k * (α * u + β * v) + (α + β) * b := by rw [hαβ, one_mul]
      _ = α * (k * u + b) + β * (k * v + b) := by ring
  have hmax : max (k * (α * u + β * v) + b) 0 ≤ α * max (k * u + b) 0 + β * max (k * v + b) 0 := by
    rw [hlin]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
      (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
  have h1 : (max (k * (α * u + β * v) + b) 0) ^ 2 ≤
      (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hdiff : (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
      (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 =
      α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 := by
    calc (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
          (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2
        = (α + β) * (α * (max (k * u + b) 0) ^ 2 + β * (max (k * v + b) 0) ^ 2) -
            (α * max (k * u + b) 0 + β * max (k * v + b) 0) ^ 2 := by rw [hαβ, one_mul]
      _ = α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 := by ring
  have hnn : 0 ≤ α * β * (max (k * u + b) 0 - max (k * v + b) 0) ^ 2 :=
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
  linarith

lemma modifiedExpectileLoss_strong_convex {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (a₁ a₂ y : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    modifiedExpectileLoss τ ((1 - t) * a₁ + t * a₂) y ≤
      (1 - t) * modifiedExpectileLoss τ a₁ y + t * modifiedExpectileLoss τ a₂ y -
        min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 := by
  set c := min (1 - τ) τ
  have hc1 : 0 ≤ (1 - τ) - c := sub_nonneg.mpr (min_le_left _ _)
  have hc2 : 0 ≤ τ - c := sub_nonneg.mpr (min_le_right _ _)
  let h : ℝ → ℝ := fun a ↦ modifiedExpectileLoss τ a y - c * (a - y) ^ 2
  have hh_eq : ∀ a : ℝ, h a + expectileLoss τ 0 y =
      max (((1 - τ) - c) * (max (1 * a + (-y)) 0) ^ 2)
        ((τ - c) * (max ((-1) * a + y) 0) ^ 2) := by
    intro a; dsimp only [h]; rw [modifiedExpectileLoss_apply]
    rw [show 1 * a + (-y) = a - y by ring, show (-1) * a + y = y - a by ring]
    rcases le_or_gt y a with hya | hya
    · rw [expectileLoss_of_le hτ.2 hya, max_eq_left (sub_nonneg.mpr hya),
        max_eq_right (sub_nonpos.mpr hya)]
      have hnn : 0 ≤ ((1 - τ) - c) * (a - y) ^ 2 := mul_nonneg hc1 (sq_nonneg _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      rw [max_eq_left hnn]; ring
    · rw [expectileLoss_of_gt hτ.1 hya, max_eq_right (sub_nonpos.mpr hya.le),
        max_eq_left (sub_nonneg.mpr hya.le)]
      have hnn : 0 ≤ (τ - c) * (y - a) ^ 2 := mul_nonneg hc2 (sq_nonneg _)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      rw [max_eq_right hnn]; ring
  have hh_conv := (((convexOn_sq_max_linear 1 (-y)).smul hc1).sup
    ((convexOn_sq_max_linear (-1) y).smul hc2)).2
      (Set.mem_univ a₁) (Set.mem_univ a₂) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [Pi.sup_apply, smul_eq_mul] at hh_conv
  rw [← hh_eq, ← hh_eq, ← hh_eq] at hh_conv; dsimp only [h] at hh_conv
  have hquad : c * ((1 - t) * a₁ + t * a₂ - y) ^ 2 =
      (1 - t) * (c * (a₁ - y) ^ 2) + t * (c * (a₂ - y) ^ 2) - c * t * (1 - t) * (a₁ - a₂) ^ 2 := by
    ring
  linarith

lemma integrable_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ integrableProbaSet ℝ) :
    Integrable (modifiedExpectileLoss τ a) (P : Measure ℝ) := by
  have h1 : Integrable id (P : Measure ℝ) := hP
  refine Integrable.mono' ((integrable_const (2 * a ^ 2)).add (h1.norm.const_mul (2 * |a|)))
    ((measurable_expectileLoss τ a).sub (measurable_expectileLoss τ 0)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  simpa only [Pi.add_apply, Real.norm_eq_abs, id_eq] using abs_modifiedExpectileLoss_le hτ a y

lemma hasDerivAt_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (y x : ℝ) :
    HasDerivAt (fun a ↦ modifiedExpectileLoss τ a y)
      (2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y)) x := by
  have hsq_d : HasDerivAt (fun a : ℝ ↦ (a - y) ^ 2) (2 * (x - y)) x := by
    have h1 : HasDerivAt (fun a : ℝ ↦ a - y) 1 x := (hasDerivAt_id x).sub_const y
    change HasDerivAt ((fun a : ℝ ↦ a - y) ^ 2) (2 * (x - y)) x
    exact (h1.pow 2).congr_deriv (by simp [two_mul])
  rcases lt_trichotomy y x with hyx | hyx | hxy
  · have h_ev : (fun a ↦ modifiedExpectileLoss τ a y) =ᶠ[𝓝 x]
        fun a ↦ (1 - τ) * (a - y) ^ 2 - expectileLoss τ 0 y := by
      filter_upwards [eventually_gt_nhds hyx] with a ha
      rw [modifiedExpectileLoss_apply, expectileLoss_of_le hτ.2 ha.le]
    have hd : HasDerivAt (fun a ↦ (1 - τ) * (a - y) ^ 2 - expectileLoss τ 0 y)
        (2 * (1 - τ) * (x - y)) x :=
      ((hsq_d.const_mul (1 - τ)).sub_const _).congr_deriv (by ring)
    have hval : 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y) = 2 * (1 - τ) * (x - y) := by
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hyx.le), Pi.one_apply,
        abs_of_pos (sub_pos.mpr hτ.2)]
    rw [hval]; exact hd.congr_of_eventuallyEq h_ev
  · subst hyx
    rw [hasDerivAt_iff_tendsto_slope_zero,
      show 2 * |Set.indicator (Set.Iic y) 1 y - τ| * (y - y) = 0 by simp]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hsub : modifiedExpectileLoss τ (y + t) y - modifiedExpectileLoss τ y y =
        |Set.indicator (Set.Iic (y + t)) 1 y - τ| * t ^ 2 := by
      simp [modifiedExpectileLoss_apply, expectileLoss_apply]
    rw [hsub, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (sq_nonneg t)]
    calc |t|⁻¹ * (|Set.indicator (Set.Iic (y + t)) 1 y - τ| * t ^ 2)
        ≤ |t|⁻¹ * (1 * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_ind_Iic_sub_le hτ (y + t) y) (sq_nonneg _))
            (inv_nonneg.mpr (abs_nonneg _))
      _ = |t| := by rw [← _root_.sq_abs]; field_simp [abs_ne_zero.mpr ht]
  · have h_ev : (fun a ↦ modifiedExpectileLoss τ a y) =ᶠ[𝓝 x]
        fun a ↦ τ * (a - y) ^ 2 - expectileLoss τ 0 y := by
      filter_upwards [eventually_lt_nhds hxy] with a ha
      rw [modifiedExpectileLoss_apply, expectileLoss_of_gt hτ.1 ha]
    have hd : HasDerivAt (fun a ↦ τ * (a - y) ^ 2 - expectileLoss τ 0 y)
        (2 * τ * (x - y)) x :=
      ((hsq_d.const_mul τ).sub_const _).congr_deriv (by ring)
    have hval : 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y) = 2 * τ * (x - y) := by
      simp only [Set.indicator_of_notMem (Set.notMem_Iic.mpr hxy), zero_sub, abs_neg,
        abs_of_pos hτ.1]
    rw [hval]; exact hd.congr_of_eventuallyEq h_ev

lemma diffQuot_modifiedExpectileLoss_bound {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {x h y : ℝ} (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
    |(modifiedExpectileLoss τ (x + h) y - modifiedExpectileLoss τ x y) / h| ≤
      2 * (|x| + 1 + |y|) := by
  have hbd : ∀ z ∈ Set.Icc (min x (x + h)) (max x (x + h)),
      ‖deriv (fun a ↦ modifiedExpectileLoss τ a y) z‖ ≤ 2 * (|x| + 1 + |y|) := by
    intro z hz
    rw [(hasDerivAt_modifiedExpectileLoss hτ y z).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
      Nat.abs_ofNat, abs_of_nonneg (abs_nonneg _)]
    have hz_abs : |z| ≤ |x| + 1 := by
      rw [abs_le]
      have : x - 1 ≤ min x (x + h) :=
        le_min (by linarith [abs_le.mp hh1]) (by linarith [abs_le.mp hh1])
      have : max x (x + h) ≤ x + 1 :=
        max_le (by linarith [abs_le.mp hh1]) (by linarith [abs_le.mp hh1])
      constructor <;> linarith [hz.1, hz.2, le_abs_self x, neg_abs_le x]
    calc 2 * |Set.indicator (Set.Iic z) 1 y - τ| * |z - y|
        ≤ 2 * 1 * (|x| + 1 + |y|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_ind_Iic_sub_le hτ z y) zero_le_two)
            ((abs_sub z y).trans (add_le_add hz_abs le_rfl)) (abs_nonneg _) (by positivity)
      _ = 2 * (|x| + 1 + |y|) := by ring
  have hmvt := (convex_Icc (min x (x + h)) (max x (x + h))).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_modifiedExpectileLoss hτ y z).differentiableAt) hbd
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  rwa [abs_div, div_le_iff₀ (abs_pos.mpr hh0)]

/-! ### Bridge, convexity, coercivity, and expectile first-order helpers -/

/-- Pushforward of a `ProbabilityMeasure ℝ` onto the subtype `↥(Set.univ : Set ℝ)`. -/
@[expose] noncomputable def toUnivProba (P : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ↥(Set.univ : Set ℝ) := P.map (MeasurableEquiv.Set.univ ℝ).symm

lemma toUnivProba_map_val (P : ProbabilityMeasure ℝ) :
    (toUnivProba P).map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toUnivProba, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe (MeasurableEquiv.Set.univ ℝ).symm.measurable]
  have : (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∘ (MeasurableEquiv.Set.univ ℝ).symm = id := by
    ext x; rfl
  rw [this, Measure.map_id]

lemma measurable_pullback_univ {S₀ : Set (ProbabilityMeasure ℝ)}
    {F : ProbabilityMeasure ↥(Set.univ : Set ℝ) → ℝ}
    (hF : Measurable (fun Q : ↥{Q : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
        Q.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ S₀} ↦ F Q.1))
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ S₀) :
    Measurable (fun P : ↥S ↦ F (toUnivProba P.1)) := by
  have hmeas_map : Measurable (fun P : ProbabilityMeasure ℝ ↦ toUnivProba P) := by
    refine measurable_probabilityMeasure_iff_forall_evalProba.mpr fun B hB ↦ ?_
    have heq : (fun P : ProbabilityMeasure ℝ ↦ evalProba B (toUnivProba P)) =
        fun P : ProbabilityMeasure ℝ ↦ evalProba ((MeasurableEquiv.Set.univ ℝ).symm ⁻¹' B) P := by
      ext P; simp only [toUnivProba, evalProba_apply, ProbabilityMeasure.toMeasure_map,
        Measure.real, Measure.map_apply (MeasurableEquiv.Set.univ ℝ).symm.measurable hB]
    rw [heq]; exact measurable_evalProba ((MeasurableEquiv.Set.univ ℝ).symm.measurable hB)
  have hmap : Measurable (fun P : ↥S ↦
      (⟨toUnivProba P.1, by
        change (toUnivProba P.1).map Subtype.val ∈ S₀
        rw [toUnivProba_map_val]; exact hS P.2⟩ :
        ↥{Q : ProbabilityMeasure ↥(Set.univ : Set ℝ) |
          Q.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) ∈ S₀})) :=
    Measurable.subtype_mk (hmeas_map.comp measurable_subtype_coe)
  exact hF.comp hmap

lemma integrable_univ_iff (P : ProbabilityMeasure ↥(Set.univ : Set ℝ)) (f : ℝ → ℝ) :
    Integrable (fun y : ↥(Set.univ : Set ℝ) ↦ f y.1) (P : Measure ↥(Set.univ : Set ℝ)) ↔
      Integrable f ((P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    (MeasurableEmbedding.subtype_coe MeasurableSet.univ).integrable_map_iff]; rfl

lemma integral_univ_eq (P : ProbabilityMeasure ↥(Set.univ : Set ℝ)) (f : ℝ → ℝ) :
    ∫ y : ↥(Set.univ : Set ℝ), f y.1 ∂(P : Measure ↥(Set.univ : Set ℝ)) =
      ∫ y : ℝ, f y ∂((P.map (Subtype.val : ↥(Set.univ : Set ℝ) → ℝ) : ProbabilityMeasure ℝ) :
        Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    (MeasurableEmbedding.subtype_coe MeasurableSet.univ).integral_map]

lemma integrable_id_of_sq {P : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun y : ℝ ↦ y ^ 2) (P : Measure ℝ)) :
    Integrable (fun y : ℝ ↦ y) (P : Measure ℝ) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2.norm)
    measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow]
  rcases le_total |y| 1 with hy | hy
  · exact hy.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have : |y| ≤ |y| ^ 2 := by nlinarith
    exact this.trans (le_add_of_nonneg_left zero_le_one)

lemma convex_antitone_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : Set ℝ} (hM_ne : M.Nonempty) (hM_min : ∀ m ∈ M, ∀ b : ℝ, f m ≤ f b)
    {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) (hleft : ∀ m ∈ M, a₂ ≤ m) : f a₂ ≤ f a₁ := by
  rcases hle.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨m₀, hm₀⟩ := hM_ne
  rcases (hleft m₀ hm₀).eq_or_lt with rfl | ha₂m; · exact hM_min a₂ hm₀ a₁
  have hden : 0 < m₀ - a₁ := by linarith
  set t : ℝ := (a₂ - a₁) / (m₀ - a₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlt.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * a₁ + t * m₀ = a₂ := by dsimp only [t]; field_simp [hden.ne']; ring
  have hconv := hf.2 (Set.mem_univ a₁) (Set.mem_univ m₀) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv; have := hM_min m₀ hm₀ a₁; nlinarith

lemma convex_monotone_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : Set ℝ} (hM_ne : M.Nonempty) (hM_min : ∀ m ∈ M, ∀ b : ℝ, f m ≤ f b)
    {a₁ a₂ : ℝ} (hle : a₁ ≤ a₂) (hright : ∀ m ∈ M, m ≤ a₁) : f a₁ ≤ f a₂ := by
  rcases hle.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨m₀, hm₀⟩ := hM_ne
  rcases (hright m₀ hm₀).eq_or_lt with rfl | hma₁; · exact hM_min m₀ hm₀ a₂
  have hden : 0 < a₂ - m₀ := by linarith
  set t : ℝ := (a₁ - m₀) / (a₂ - m₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hma₁.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcomb : (1 - t) * m₀ + t * a₂ = a₁ := by dsimp only [t]; field_simp [hden.ne']; ring
  have hconv := hf.2 (Set.mem_univ m₀) (Set.mem_univ a₂) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv; have := hM_min m₀ hm₀ a₂; nlinarith

lemma exists_minimizer_bounds_of_coercive {g : ℝ → ℝ} (hcont : Continuous g)
    (htop : Tendsto g atTop atTop) (hbot : Tendsto g atBot atTop) :
    (∃ m₀ : ℝ, ∀ b : ℝ, g m₀ ≤ g b) ∧
      ∃ L U : ℝ, (∀ m : ℝ, (∀ b : ℝ, g m ≤ g b) → L ≤ m) ∧
        (∀ m : ℝ, (∀ b : ℝ, g m ≤ g b) → m ≤ U) := by
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (htop.eventually (eventually_ge_atTop (g 0 + 1)))
  obtain ⟨A₂, hA₂⟩ := eventually_atBot.mp (hbot.eventually (eventually_ge_atTop (g 0 + 1)))
  set U : ℝ := max A₁ 1
  set L : ℝ := min A₂ (-1)
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_neg : L < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hgt₁ : ∀ a : ℝ, U ≤ a → g 0 < g a := fun a ha ↦ by
    have := hA₁ a ((le_max_left _ _).trans ha); linarith
  have hgt₂ : ∀ a : ℝ, a ≤ L → g 0 < g a := fun a ha ↦ by
    have := hA₂ a (ha.trans (min_le_left _ _)); linarith
  obtain ⟨m₀, _, hm₀⟩ := isCompact_Icc (a := L) (b := U).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) hcont.continuousOn
  refine ⟨⟨m₀, fun b ↦ ?_⟩, L, U, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · by_cases hb : b ∈ Set.Icc L U
    · exact hm₀ hb
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      have h0b : g 0 < g b := by
        rcases hb with hlt | hgt
        · exact hgt₂ b hlt.le
        · exact hgt₁ b hgt.le
      exact (hm₀ ⟨hL_neg.le, hU_pos.le⟩).trans h0b.le
  · by_contra hlt; push Not at hlt
    exact (hgt₂ m hlt.le).not_ge (hm 0)
  · by_contra hgt; push Not at hgt
    exact (hgt₁ m hgt.le).not_ge (hm 0)

lemma strong_convex_integral_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ integrableProbaSet ℝ) (a₁ a₂ t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ y, modifiedExpectileLoss τ ((1 - t) * a₁ + t * a₂) y ∂(Q : Measure ℝ) ≤
      (1 - t) * ∫ y, modifiedExpectileLoss τ a₁ y ∂(Q : Measure ℝ) +
        t * ∫ y, modifiedExpectileLoss τ a₂ y ∂(Q : Measure ℝ) -
        min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 := by
  have ha1 := (integrable_modifiedExpectileLoss hτ a₁ hQ).const_mul (1 - t)
  have ha2 := (integrable_modifiedExpectileLoss hτ a₂ hQ).const_mul t
  have hrhs : ((1 - t) * ∫ y, modifiedExpectileLoss τ a₁ y ∂(Q : Measure ℝ)) +
      (t * ∫ y, modifiedExpectileLoss τ a₂ y ∂(Q : Measure ℝ)) -
      min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2 =
      ∫ y, ((1 - t) * modifiedExpectileLoss τ a₁ y + t * modifiedExpectileLoss τ a₂ y -
        min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2) ∂(Q : Measure ℝ) := by
    rw [integral_sub (f := fun y ↦ (1 - t) * modifiedExpectileLoss τ a₁ y +
          t * modifiedExpectileLoss τ a₂ y)
        (g := fun _ ↦ min (1 - τ) τ * t * (1 - t) * (a₁ - a₂) ^ 2)
        (ha1.add ha2) (integrable_const _),
      integral_add ha1 ha2, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hrhs]
  exact integral_mono (integrable_modifiedExpectileLoss hτ _ hQ)
    ((ha1.add ha2).sub (integrable_const _))
    fun y ↦ modifiedExpectileLoss_strong_convex hτ a₁ a₂ y ht0 ht1

lemma coercive_integral_modifiedExpectileLoss {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ integrableProbaSet ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R < |a| →
      (0 : ℝ) < ∫ y, modifiedExpectileLoss τ a y ∂(Q : Measure ℝ) := by
  have h1 : Integrable id (Q : Measure ℝ) := hQ
  set c := min (1 - τ) τ
  have hc_pos : 0 < c := lt_min (sub_pos.mpr hτ.2) hτ.1
  set M₁ := ∫ y : ℝ, |y| ∂(Q : Measure ℝ)
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set R := (3 * M₁ + 1) / c
  have hR : 0 < R := div_pos (by linarith) hc_pos
  refine ⟨R, hR, fun a haR ↦ ?_⟩
  have hy_abs : Integrable (fun y : ℝ ↦ |y|) (Q : Measure ℝ) := h1.norm
  have hlin : ∫ y, (c * a ^ 2 - 3 * |a| * |y|) ∂(Q : Measure ℝ) = c * a ^ 2 - 3 * |a| * M₁ := by
    rw [integral_sub (integrable_const _) (hy_abs.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hlow : c * a ^ 2 - 3 * |a| * M₁ ≤ ∫ y, modifiedExpectileLoss τ a y ∂(Q : Measure ℝ) := by
    rw [← hlin]; exact integral_mono ((integrable_const _).sub (hy_abs.const_mul _))
      (integrable_modifiedExpectileLoss hτ a hQ) (modifiedExpectileLoss_ge hτ a)
  have ha_pos : 0 < |a| := hR.trans haR
  have hmul : 3 * M₁ + 1 < |a| * c := (div_lt_iff₀ hc_pos).mp haR
  have hsq_abs : a ^ 2 = |a| ^ 2 := (_root_.sq_abs a).symm
  nlinarith

lemma modifiedExpectileLoss_firstOrder_of_isMin {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {P : ProbabilityMeasure ℝ} (hP : P ∈ integrableProbaSet ℝ) {x : ℝ}
    (hx_min : ∀ b : ℝ,
      ∫ y : ℝ, modifiedExpectileLoss τ x y ∂(P : Measure ℝ) ≤
        ∫ y : ℝ, modifiedExpectileLoss τ b y ∂(P : Measure ℝ)) :
    τ * ∫ y in Set.Ioi x, (y - x) ∂(P : Measure ℝ) =
      (1 - τ) * ∫ y in Set.Iic x, (x - y) ∂(P : Measure ℝ) := by
  have h1 : Integrable id (P : Measure ℝ) := hP
  let g : ℝ → ℝ := fun a ↦ ∫ y : ℝ, modifiedExpectileLoss τ a y ∂(P : Measure ℝ)
  let d : ℝ → ℝ := fun y ↦ 2 * |Set.indicator (Set.Iic x) 1 y - τ| * (x - y)
  have hd_int : Integrable d (P : Measure ℝ) := by
    have hd_meas : Measurable d :=
      (Measurable.const_mul (continuous_abs.measurable.comp
        ((measurable_const.indicator measurableSet_Iic).sub measurable_const)) 2).mul
        (measurable_const.sub measurable_id)
    refine Integrable.mono' ((integrable_const (2 * |x|)).add (h1.norm.const_mul 2))
      hd_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp only [d, Pi.add_apply, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat,
      abs_of_nonneg (abs_nonneg _), id_eq]
    calc 2 * |Set.indicator (Set.Iic x) 1 y - τ| * |x - y|
        ≤ 2 * 1 * (|x| + |y|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_ind_Iic_sub_le hτ x y) zero_le_two)
            (abs_sub x y) (abs_nonneg _) (by positivity)
      _ = 2 * |x| + 2 * |y| := by ring
  have hlim_seq : ∀ u : ℕ → ℝ, (∀ n, u n ≠ 0) → (∀ n, |u n| ≤ 1) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n ↦ (g (x + u n) - g x) / u n) atTop (𝓝 (∫ y : ℝ, d y ∂(P : Measure ℝ))) := by
    intro u hu_ne hu_le1 hu_tend
    have heq : (fun n ↦ (g (x + u n) - g x) / u n) = fun n ↦
        ∫ y : ℝ, (modifiedExpectileLoss τ (x + u n) y - modifiedExpectileLoss τ x y) / u n
          ∂(P : Measure ℝ) := by
      ext n; dsimp only [g]
      rw [← integral_sub (integrable_modifiedExpectileLoss hτ _ hP)
        (integrable_modifiedExpectileLoss hτ _ hP), integral_div]
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ 2 * (|x| + 1 + |y|))
      (fun n ↦ (((measurable_expectileLoss τ (x + u n)).sub (measurable_expectileLoss τ 0)).sub
        ((measurable_expectileLoss τ x).sub (measurable_expectileLoss τ 0))).div_const
          (u n) |>.aestronglyMeasurable)
      (((integrable_const (|x| + 1)).add h1.norm).const_mul 2)
      (fun n ↦ ae_of_all _ fun y ↦ by
        simpa only [Real.norm_eq_abs] using
          diffQuot_modifiedExpectileLoss_bound hτ (hu_ne n) (hu_le1 n))
      (ae_of_all _ fun y ↦ ?_)
    have hslope := (hasDerivAt_modifiedExpectileLoss hτ y x).tendsto_slope_zero
    simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_tend (Eventually.of_forall hu_ne))
  let uPos : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have huPos_pos : ∀ n : ℕ, 0 < uPos n := fun _ ↦ by positivity
  have huPos_le1 : ∀ n : ℕ, |uPos n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (huPos_pos n)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have huPos_tend : Tendsto uPos atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hge0 : 0 ≤ ∫ y : ℝ, d y ∂(P : Measure ℝ) :=
    ge_of_tendsto (hlim_seq uPos (fun n ↦ (huPos_pos n).ne') huPos_le1 huPos_tend)
      (Eventually.of_forall fun n ↦ div_nonneg (sub_nonneg.mpr (hx_min _)) (huPos_pos n).le)
  have hle0 : ∫ y : ℝ, d y ∂(P : Measure ℝ) ≤ 0 :=
    le_of_tendsto (hlim_seq (fun n ↦ -uPos n) (fun n ↦ neg_ne_zero.mpr (huPos_pos n).ne')
        (fun n ↦ by simpa only [abs_neg] using huPos_le1 n)
        (by simpa only [neg_zero] using huPos_tend.neg))
      (Eventually.of_forall fun n ↦ div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx_min _))
        (neg_nonpos.mpr (huPos_pos n).le))
  have hd_zero : ∫ y : ℝ, d y ∂(P : Measure ℝ) = 0 := le_antisymm hle0 hge0
  have hsplit : d = fun y : ℝ ↦ Set.indicator (Set.Iic x) d y + Set.indicator (Set.Ioi x) d y := by
    ext y; by_cases hy : y ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hy), add_zero]
    · push Not at hy; rw [Set.indicator_of_notMem (Set.notMem_Iic.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hy), zero_add]
  rw [hsplit, integral_add (hd_int.indicator measurableSet_Iic)
      (hd_int.indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi] at hd_zero
  have hIic : ∫ y in Set.Iic x, d y ∂(P : Measure ℝ) =
      2 * (1 - τ) * ∫ y in Set.Iic x, (x - y) ∂(P : Measure ℝ) := by
    rw [setIntegral_congr_fun (g := fun y ↦ 2 * (1 - τ) * (x - y)) measurableSet_Iic
      (fun y hy ↦ by
        simp only [d, Set.indicator_of_mem hy, Pi.one_apply, abs_of_pos (sub_pos.mpr hτ.2)]),
      integral_const_mul]
  have hIoi : ∫ y in Set.Ioi x, d y ∂(P : Measure ℝ) =
      -(2 * τ * ∫ y in Set.Ioi x, (y - x) ∂(P : Measure ℝ)) := by
    rw [setIntegral_congr_fun (g := fun y ↦ -(2 * τ * (y - x))) measurableSet_Ioi
      (fun y hy ↦ by
        simp only [d, Set.indicator_of_notMem (Set.notMem_Iic.mpr hy), zero_sub, abs_neg,
          abs_of_pos hτ.1]; ring), integral_neg, integral_const_mul]
  rw [hIic, hIoi] at hd_zero; linarith

end Papers.arxiv_2203_08635
