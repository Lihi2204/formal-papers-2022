module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01748.DobrushinStability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dobrushin Grönwall Stability Inequality (`W₁` Bound)

Formalization of Section 3.3, Eq. (27) and Appendix A.1, Eq. (29) (`schneider_article.tex`,
lines 920–970 and 1650–1670) of Della Noce and Cournède (`arXiv:2207.01748`):

* `Papers.arxiv_2207_01748.dobrushinStabilityRhs` — deterministic right-hand side of the
  Dobrushin `W₁` stability inequality (Eq. (27)).
* `Papers.arxiv_2207_01748.dobrushin_gap_gronwall` — Grönwall bound on the coupled flow gap
  `D_N^{π₀}(t)` along any initial coupling `π₀ ∈ Π(μ̂_N(0), μ₀)` (Eq. (29)).
* `Papers.arxiv_2207_01748.dobrushin_coupling_wasserstein_bound` — `W₁(μ̂_N(t), μ_∞(t))` bound
  via the pushed-forward coupling `π_t` for any initial coupling `π₀ ∈ Π(μ̂_N(0), μ₀)`.
* `Papers.arxiv_2207_01748.dobrushin_wasserstein_bound` — intrinsic Dobrushin `W₁` stability
  bound in terms of the `2`-Wasserstein distance `W₂(μ̂_N(0), μ₀)` on `ℝ₊* × Θ`.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-- Deterministic right-hand side of the Dobrushin `W₁` stability bound
(`schneider_article.tex`, Section 3.3, Eq. (27)). -/
noncomputable def dobrushinStabilityRhs (N : ℕ)
    (sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t A_val B_val W_s W_x2 W_S W_gamma : ℝ) : ℝ :=
  let βN := dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM
  (Real.exp (2 * Rₘ) / sₘ) * W_s * Real.exp (βN * t) +
    (B_val / (sₘ * βN) * (Real.exp (βN * t) - 1) + 1 / ℓ) * Real.sqrt W_x2 +
    ((dobrushinAlphaS sₘ s₀Max * Real.exp (βN * t) + 1) / sₘ) * W_S +
    ((dobrushinAlphaGamma sₘ Rₘ s₀Max / (sₘ * βN)) * (Real.exp (βN * t) - 1) + τᵣ) * W_gamma +
    (1 / (sₘ * ((N : ℝ) - 1))) *
      ((A_val / βN) * (Real.exp (βN * t) - 1) +
        2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ * Real.exp (βN * t))

lemma dobrushinStabilityRhs_def (N : ℕ)
    (sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t A_val B_val W_s W_x2 W_S W_gamma : ℝ) :
    dobrushinStabilityRhs N sₘ Rₘ σᵣ ℓ τᵣ s₀Max γM t A_val B_val W_s W_x2 W_S W_gamma =
      let βN := dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM
      (Real.exp (2 * Rₘ) / sₘ) * W_s * Real.exp (βN * t) +
        (B_val / (sₘ * βN) * (Real.exp (βN * t) - 1) + 1 / ℓ) * Real.sqrt W_x2 +
        ((dobrushinAlphaS sₘ s₀Max * Real.exp (βN * t) + 1) / sₘ) * W_S +
        ((dobrushinAlphaGamma sₘ Rₘ s₀Max / (sₘ * βN)) * (Real.exp (βN * t) - 1) + τᵣ) * W_gamma +
        (1 / (sₘ * ((N : ℝ) - 1))) *
          ((A_val / βN) * (Real.exp (βN * t) - 1) +
            2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ * Real.exp (βN * t)) :=
  rfl

/-! ### Real Bochner Cauchy–Schwarz and integral Grönwall helpers -/

private lemma integral_abs_mul_sq_le {α : Type*} [MeasurableSpace α] {π : Measure α}
    {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f π) (hg_meas : AEStronglyMeasurable g π)
    (hf_sq : Integrable (fun w ↦ f w ^ 2) π) (hg_sq : Integrable (fun w ↦ g w ^ 2) π) :
    (∫ w, |f w * g w| ∂π) ^ 2 ≤ (∫ w, f w ^ 2 ∂π) * (∫ w, g w ^ 2 ∂π) := by
  have hfg_int : Integrable (fun w ↦ |f w * g w|) π := by
    simp_rw [← Real.norm_eq_abs]
    refine (hf_sq.add hg_sq).mono' (hf_meas.mul hg_meas).norm
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f w| - |g w|), sq_abs (f w), sq_abs (g w)]
  set A : ℝ := ∫ w, |f w * g w| ∂π
  set B : ℝ := ∫ w, f w ^ 2 ∂π
  set C : ℝ := ∫ w, g w ^ 2 ∂π
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hC0' : ∫ w, g w ^ 2 ∂π = 0 := hC0.symm
    have hg_ae : ∀ᵐ w ∂π, g w ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq).mp hC0'
    have hA0 : A = 0 := by
      refine integral_eq_zero_of_ae (hg_ae.mono fun w hw ↦ ?_)
      have hgw : g w = 0 := sq_eq_zero_iff.mp hw
      simp [hgw]
    rw [hA0, zero_pow two_ne_zero]
    exact mul_nonneg hB_nn hC_nn
  · let u : ℝ := A / C
    have hquad_int : Integrable (fun w ↦ (|f w| - u * |g w|) ^ 2) π := by
      have heq : (fun w ↦ (|f w| - u * |g w|) ^ 2) =
          fun w ↦ f w ^ 2 - (2 * u) * |f w * g w| + (u ^ 2) * g w ^ 2 := by
        ext w
        rw [abs_mul]
        nlinarith [sq_abs (f w), sq_abs (g w)]
      rw [heq]
      exact (hf_sq.sub (hfg_int.const_mul (2 * u))).add (hg_sq.const_mul (u ^ 2))
    have hquad_nn : 0 ≤ ∫ w, (|f w| - u * |g w|) ^ 2 ∂π :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have heval : ∫ w, (|f w| - u * |g w|) ^ 2 ∂π = B - 2 * u * A + u ^ 2 * C := by
      have heq : (fun w ↦ (|f w| - u * |g w|) ^ 2) =
          fun w ↦ f w ^ 2 - (2 * u) * |f w * g w| + (u ^ 2) * g w ^ 2 := by
        ext w
        rw [abs_mul]
        nlinarith [sq_abs (f w), sq_abs (g w)]
      rw [heq, integral_add _ (hg_sq.const_mul (u ^ 2)),
        integral_sub hf_sq (hfg_int.const_mul (2 * u)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      exact hf_sq.sub (hfg_int.const_mul (2 * u))
    rw [heval] at hquad_nn
    have hmul := mul_nonneg hquad_nn hC_pos.le
    have hid : (B - 2 * u * A + u ^ 2 * C) * C = B * C - A ^ 2 := by
      dsimp [u]
      field_simp [hC_pos.ne']
      ring
    linarith

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {π : Measure α}
    [IsProbabilityMeasure π] {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f π) (hf_sq : Integrable (fun w ↦ f w ^ 2) π) :
    ∫ w, |f w| ∂π ≤ Real.sqrt (∫ w, f w ^ 2 ∂π) := by
  have h1_sq : Integrable (fun _ : α ↦ (1 : ℝ) ^ 2) π := integrable_const _
  have hcs := integral_abs_mul_sq_le (g := fun _ ↦ (1 : ℝ)) hf_meas
    aestronglyMeasurable_const hf_sq h1_sq
  simp only [mul_one, one_pow, MeasureTheory.integral_const, probReal_univ, one_smul] at hcs
  calc ∫ w, |f w| ∂π ≤ Real.sqrt ((∫ w, |f w| ∂π) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm.le
    _ ≤ Real.sqrt (∫ w, f w ^ 2 ∂π) := Real.sqrt_le_sqrt hcs

private lemma gronwall_integral_linear_bound {D : ℝ → ℝ} (hD_cont : ContinuousOn D (Ici 0))
    {C₀ C₁ β : ℝ} (hβ : 0 < β)
    (hineq : ∀ t ≥ 0, D t ≤ C₀ + C₁ * t + β * ∫ τ in (0 : ℝ)..t, D τ)
    {t : ℝ} (ht : 0 ≤ t) :
    D t ≤ C₀ * Real.exp (β * t) + (C₁ / β) * (Real.exp (β * t) - 1) := by
  let D_ext : ℝ → ℝ := fun τ ↦ D (max 0 τ)
  have hD_ext_cont : Continuous D_ext :=
    hD_cont.comp_continuous (continuous_const.max continuous_id) fun τ ↦ le_max_left 0 τ
  have hD_ext_eq : ∀ τ ≥ 0, D_ext τ = D τ := fun τ hτ ↦ by simp [D_ext, max_eq_right hτ]
  let Y : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, D_ext τ
  let Z : ℝ → ℝ := fun u ↦ Y u + (C₁ / β) * u
  let Z' : ℝ → ℝ := fun u ↦ D_ext u + C₁ / β
  have hY_deriv : ∀ u : ℝ, HasDerivAt Y (D_ext u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hD_ext_cont.intervalIntegrable 0 u)
      (hD_ext_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hD_ext_cont.continuousAt
  have hZ_deriv : ∀ u ∈ Ico (0 : ℝ) (t + 1), HasDerivAt Z (Z' u) u := fun u _ ↦ by
    have hadd : (Y + fun y ↦ (C₁ / β) * y) = Z := by ext y; rfl
    have hlin : HasDerivAt (fun y : ℝ ↦ (C₁ / β) * y) (C₁ / β) u := by
      simpa using (hasDerivAt_id u).const_mul (C₁ / β)
    rw [← hadd]
    exact (hY_deriv u).add hlin
  have hZ_ineq : ∀ u ∈ Ico (0 : ℝ) (t + 1),
      Z' u ≤ (C₀ + C₁ / β) - (-β) * Z u := by
    intro u hu
    have hY_eq : Y u = ∫ τ in (0 : ℝ)..u, D τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hu.1] at hτ
        exact hD_ext_eq τ hτ.1
    have hDu := hineq u hu.1
    rw [← hY_eq] at hDu
    dsimp [Z', Z]
    rw [hD_ext_eq u hu.1]
    have halg : C₀ + C₁ * u + β * Y u + C₁ / β =
        (C₀ + C₁ / β) - (-β) * (Y u + (C₁ / β) * u) := by
      field_simp [hβ.ne']
      ring
    linarith
  have hgron := gronwall_linear_le (T := t + 1) (a := C₀ + C₁ / β) (b := -β)
    (neg_ne_zero.mpr hβ.ne') (fun u hu ↦ (hZ_deriv u hu).continuousAt.continuousWithinAt)
    hZ_deriv hZ_ineq ⟨ht, by linarith⟩
  have hZ0 : Z 0 = 0 := by simp [Z, Y]
  rw [hZ0, zero_sub, neg_neg] at hgron
  have hYt_eq : Y t = ∫ τ in (0 : ℝ)..t, D τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ
      exact hD_ext_eq τ hτ.1
  have hDt := hineq t ht
  rw [← hYt_eq] at hDt
  have hY_bound : β * Y t + C₁ * t ≤ (C₀ + C₁ / β) * (Real.exp (β * t) - 1) := by
    have hZ_bound : Y t + (C₁ / β) * t ≤ ((C₀ + C₁ / β) / β) * (Real.exp (β * t) - 1) := by
      dsimp [Z] at hgron
      have hrew : (C₀ + C₁ / β) / -β + -((C₀ + C₁ / β) / -β) * Real.exp (β * t) =
          ((C₀ + C₁ / β) / β) * (Real.exp (β * t) - 1) := by
        field_simp [hβ.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hZ_bound hβ.le
    have h1 : β * (Y t + (C₁ / β) * t) = β * Y t + C₁ * t := by
      field_simp [hβ.ne']
    have h2 : β * (((C₀ + C₁ / β) / β) * (Real.exp (β * t) - 1)) =
        (C₀ + C₁ / β) * (Real.exp (β * t) - 1) := by
      field_simp [hβ.ne']
    linarith
  have hfinal : C₀ + (C₀ + C₁ / β) * (Real.exp (β * t) - 1) =
      C₀ * Real.exp (β * t) + (C₁ / β) * (Real.exp (β * t) - 1) := by ring
  linarith

/-! ### Spatial double-integral bound under a coupling `π₀` -/

private lemma spatial_sq_diff_le' (x₁ x₂ x₁' x₂' : EuclideanSpace ℝ (Fin 2)) :
    |‖x₁ - x₁'‖ ^ 2 - ‖x₂ - x₂'‖ ^ 2| ≤
      ‖x₁ - x₂‖ ^ 2 + 2 * ‖x₁ - x₂‖ * (‖x₂‖ + ‖x₂'‖) +
        ‖x₁' - x₂'‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ := by
  let u := x₁ - x₂
  let v := x₁' - x₂'
  let w := x₂ - x₂'
  have huw : x₁ - x₁' = u - v + w := by dsimp [u, v, w]; abel
  have hvw : v - (2 : ℝ) • u - (2 : ℝ) • w = x₁' + x₂' - (2 : ℝ) • x₁ := by
    dsimp [u, v, w]; module
  have hid : ‖x₁ - x₁'‖ ^ 2 - ‖x₂ - x₂'‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * inner ℝ u w + inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁) := by
    simp only [huw, show (x₂ - x₂') = w from rfl, norm_add_sq_real (u - v) w,
      norm_sub_sq_real u v, inner_sub_left, ← hvw,
      inner_sub_right, inner_smul_right, real_inner_comm v u, ← real_inner_self_eq_norm_sq v]
    ring
  rw [hid]
  have hi1 : |2 * inner ℝ u w| ≤ 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |inner ℝ u w| ≤ 2 * (‖u‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm u w
      _ ≤ 2 * (‖u‖ * (‖x₂‖ + ‖x₂'‖)) := by gcongr; exact norm_sub_le x₂ x₂'
      _ = 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) := by ring
  have hi2 : |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| ≤ ‖v‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ :=
    abs_real_inner_le_norm _ _
  calc |‖u‖ ^ 2 + 2 * inner ℝ u w + inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)|
      ≤ |‖u‖ ^ 2 + 2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := abs_add_le _ _
    _ ≤ |‖u‖ ^ 2| + |2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := by
        gcongr; exact abs_add_le _ _
    _ = ‖u‖ ^ 2 + |2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := by
        rw [abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖u‖ ^ 2 + 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) + ‖v‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ := by linarith

private lemma integral_spatial_sq_diff_le {Rₘ σₓ s₀Max γM : ℝ}
    (hRₘ : 0 < Rₘ) (hσₓ : 0 < σₓ) (hs₀Max : 0 < s₀Max) (hγM : 0 < γM)
    {μ₁ μ₂ : Measure PhasePt} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_sq : Integrable (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2) μ₁)
    (hμ₂_sq : Integrable (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2) μ₂)
    {π₀ : Measure (PhasePt × PhasePt)} (hπ₀ : TauCeti.IsCoupling π₀ μ₁ μ₂) :
    (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
      ∫ w : PhasePt × PhasePt,
        (∫ w' : PhasePt × PhasePt,
          |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) ∂π₀ ≤
      3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
        (μ₁.map (fun z : PhasePt ↦ z.2.1)) (μ₂.map (fun z : PhasePt ↦ z.2.1)) *
        Real.sqrt (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) := by
  have hπ₀_prob : IsProbabilityMeasure π₀ := by
    refine ⟨?_⟩
    have := congrArg (fun m ↦ m univ) hπ₀.fst_eq
    simpa [Measure.fst_apply] using this
  let μ₁x : Measure (EuclideanSpace ℝ (Fin 2)) := μ₁.map (fun z : PhasePt ↦ z.2.1)
  let μ₂x : Measure (EuclideanSpace ℝ (Fin 2)) := μ₂.map (fun z : PhasePt ↦ z.2.1)
  have hm_x : Measurable (fun z : PhasePt ↦ z.2.1) := by fun_prop
  have hμ₁x_prob : IsProbabilityMeasure μ₁x :=
    ⟨by rw [Measure.map_apply hm_x MeasurableSet.univ]; simp⟩
  have hμ₂x_prob : IsProbabilityMeasure μ₂x :=
    ⟨by rw [Measure.map_apply hm_x MeasurableSet.univ]; simp⟩
  have hμ₁x_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₁x :=
    (integrable_map_measure (by fun_prop) hm_x.aemeasurable).mpr hμ₁_sq
  have hμ₂x_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₂x :=
    (integrable_map_measure (by fun_prop) hm_x.aemeasurable).mpr hμ₂_sq
  have hμ₂x_norm : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) μ₂x := by
    refine ((integrable_const (1 : ℝ)).add hμ₂x_sq).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hμ₁x_norm : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) μ₁x := by
    refine ((integrable_const (1 : ℝ)).add hμ₁x_sq).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hμ₁x_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) μ₁x :=
    hμ₁x_norm.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ le_rfl)
  have hμ₂x_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) μ₂x :=
    hμ₂x_norm.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ le_rfl)
  let πₓ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    π₀.map (fun w : PhasePt × PhasePt ↦ (w.1.2.1, w.2.2.1))
  have hm_proj : Measurable (fun w : PhasePt × PhasePt ↦ (w.1.2.1, w.2.2.1)) := by fun_prop
  have hπₓ : TauCeti.IsCoupling πₓ μ₁x μ₂x := by
    refine ⟨?_, ?_⟩
    · dsimp [πₓ, μ₁x]
      rw [Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
      have hcomp : (fun w : PhasePt × PhasePt ↦ w.1.2.1) =
          (fun z : PhasePt ↦ z.2.1) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_x measurable_fst]
      exact congrArg (Measure.map (fun z : PhasePt ↦ z.2.1)) hπ₀.fst_eq
    · dsimp [πₓ, μ₂x]
      rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
      have hcomp : (fun w : PhasePt × PhasePt ↦ w.2.2.1) =
          (fun z : PhasePt ↦ z.2.1) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map hm_x measurable_snd]
      exact congrArg (Measure.map (fun z : PhasePt ↦ z.2.1)) hπ₀.snd_eq
  have hw1_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1‖ ^ 2) π₀ :=
    hπ₀.integrable_comp_fst hμ₁_sq
  have hw2_sq : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖ ^ 2) π₀ :=
    hπ₀.integrable_comp_snd hμ₂_sq
  have hw2_norm : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖) π₀ :=
    hπ₀.integrable_comp_snd (hμ₂x_norm.comp_measurable hm_x)
  have hdiff_sq_int : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2) π₀ := by
    refine ((hw1_sq.const_mul 2).add (hw2_sq.const_mul 2)).mono' (by fun_prop)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖w.1.2.1 - w.2.2.1‖ ≤ ‖w.1.2.1‖ + ‖w.2.2.1‖ := norm_sub_le _ _
    have hsq : ‖w.1.2.1 - w.2.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w.2.2.1‖) ^ 2 := by gcongr
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w.2.2.1‖)]
  set Wx2 : ℝ := ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀
  have hWx2_nn : 0 ≤ Wx2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff_norm_int : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖) π₀ := by
    refine ((integrable_const (1 : ℝ)).add hdiff_sq_int).mono' (by fun_prop)
      (Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖w.1.2.1 - w.2.2.1‖ - 1)]
  have hdiff_mul_w2_int : Integrable
      (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖) π₀ := by
    refine (hdiff_sq_int.add hw2_sq).mono' (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖w.1.2.1 - w.2.2.1‖ - ‖w.2.2.1‖)]
  -- Step 1: Inner integral bound for fixed `w`
  have h_inner : ∀ w : PhasePt × PhasePt,
      ∫ w' : PhasePt × PhasePt,
        |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀ ≤
      ‖w.1.2.1 - w.2.2.1‖ ^ 2 +
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x) +
        Real.sqrt Wx2 * spatialQuadKernel w.1.2.1 μ₁x μ₂x := by
    intro w
    have h_int1 : Integrable (fun w' : PhasePt × PhasePt ↦
        |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2|) π₀ := by
      have ha : Integrable (fun w' : PhasePt × PhasePt ↦ ‖w.1.2.1 - w'.1.2.1‖ ^ 2) π₀ := by
        refine ((integrable_const (2 * ‖w.1.2.1‖ ^ 2)).add (hw1_sq.const_mul 2)).mono'
          (by fun_prop) (Eventually.of_forall fun w' ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖w.1.2.1 - w'.1.2.1‖ ≤ ‖w.1.2.1‖ + ‖w'.1.2.1‖ := norm_sub_le _ _
        have hsq : ‖w.1.2.1 - w'.1.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w'.1.2.1‖) ^ 2 := by gcongr
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w'.1.2.1‖)]
      have hb : Integrable (fun w' : PhasePt × PhasePt ↦ ‖w.2.2.1 - w'.2.2.1‖ ^ 2) π₀ := by
        refine ((integrable_const (2 * ‖w.2.2.1‖ ^ 2)).add (hw2_sq.const_mul 2)).mono'
          (by fun_prop) (Eventually.of_forall fun w' ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖w.2.2.1 - w'.2.2.1‖ ≤ ‖w.2.2.1‖ + ‖w'.2.2.1‖ := norm_sub_le _ _
        have hsq : ‖w.2.2.1 - w'.2.2.1‖ ^ 2 ≤ (‖w.2.2.1‖ + ‖w'.2.2.1‖) ^ 2 := by gcongr
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖w.2.2.1‖ - ‖w'.2.2.1‖)]
      exact (ha.sub hb).abs
    have h_int_quad : Integrable (fun w' : PhasePt × PhasePt ↦
        ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ^ 2) π₀ := by
      refine ((((hw1_sq.const_mul 4).add (hw2_sq.const_mul 4)).add
        (integrable_const (8 * ‖w.1.2.1‖ ^ 2)))).mono' (by fun_prop)
        (Eventually.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ≤
          ‖w'.1.2.1‖ + ‖w'.2.2.1‖ + 2 * ‖w.1.2.1‖ := by
        calc ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖
            ≤ ‖w'.1.2.1 + w'.2.2.1‖ + ‖(2 : ℝ) • w.1.2.1‖ := norm_sub_le _ _
          _ ≤ ‖w'.1.2.1‖ + ‖w'.2.2.1‖ + 2 * ‖w.1.2.1‖ := by
              rw [norm_smul, Real.norm_ofNat]
              gcongr
              exact norm_add_le _ _
      have hsq : ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ^ 2 ≤
          (‖w'.1.2.1‖ + ‖w'.2.2.1‖ + 2 * ‖w.1.2.1‖) ^ 2 := by gcongr
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖w'.1.2.1‖ - ‖w'.2.2.1‖),
        sq_nonneg (‖w'.1.2.1‖ - ‖w.1.2.1‖), sq_nonneg (‖w'.2.2.1‖ - ‖w.1.2.1‖)]
    have h_int_prod : Integrable (fun w' : PhasePt × PhasePt ↦
        ‖w'.1.2.1 - w'.2.2.1‖ * ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖) π₀ := by
      refine (hdiff_sq_int.add h_int_quad).mono' (by fun_prop) (Eventually.of_forall fun w' ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖w'.1.2.1 - w'.2.2.1‖ -
        ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖)]
    have h_rhs_int : Integrable (fun w' : PhasePt × PhasePt ↦
        ‖w.1.2.1 - w.2.2.1‖ ^ 2 +
          2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ‖w'.2.2.1‖) +
          ‖w'.1.2.1 - w'.2.2.1‖ * ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖) π₀ := by
      have hm2 : Integrable (fun w' : PhasePt × PhasePt ↦
          2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ‖w'.2.2.1‖)) π₀ :=
        ((integrable_const ‖w.2.2.1‖).add hw2_norm).const_mul (2 * ‖w.1.2.1 - w.2.2.1‖)
      exact ((integrable_const _).add hm2).add h_int_prod
    have h_mono := integral_mono h_int1 h_rhs_int fun w' ↦
      spatial_sq_diff_le' w.1.2.1 w.2.2.1 w'.1.2.1 w'.2.2.1
    have h_w2'_eval : ∫ w' : PhasePt × PhasePt, ‖w'.2.2.1‖ ∂π₀ = ∫ x, ‖x‖ ∂μ₂x := by
      dsimp [μ₂x]
      rw [integral_map hm_x.aemeasurable (by fun_prop)]
      exact hπ₀.integral_comp_snd (f := fun z : PhasePt ↦ ‖z.2.1‖) (by fun_prop)
    have h_cs : ∫ w' : PhasePt × PhasePt,
        ‖w'.1.2.1 - w'.2.2.1‖ * ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ∂π₀ ≤
        Real.sqrt Wx2 * spatialQuadKernel w.1.2.1 μ₁x μ₂x := by
      have hcs0 := integral_abs_mul_sq_le
        (f := fun w' : PhasePt × PhasePt ↦ ‖w'.1.2.1 - w'.2.2.1‖)
        (g := fun w' : PhasePt × PhasePt ↦ ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖)
        (by fun_prop) (by fun_prop) hdiff_sq_int h_int_quad
      simp only [abs_mul, abs_of_nonneg (norm_nonneg _)] at hcs0
      have hquad_eval : ∫ w' : PhasePt × PhasePt,
          ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ^ 2 ∂π₀ ≤
          (spatialQuadKernel w.1.2.1 μ₁x μ₂x) ^ 2 := by
        have hmap_eq : ∫ w' : PhasePt × PhasePt,
            ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ^ 2 ∂π₀ =
            ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
              ‖p.1 + p.2 - (2 : ℝ) • w.1.2.1‖ ^ 2 ∂πₓ := by
          dsimp [πₓ]
          rw [integral_map hm_proj.aemeasurable (by fun_prop)]
        rw [hmap_eq]
        exact integral_norm_add_sub_two_sq_le hμ₁x_sq hμ₂x_sq hμ₁x_id hμ₂x_id hπₓ w.1.2.1
      have hprod_le : (∫ w' : PhasePt × PhasePt,
          ‖w'.1.2.1 - w'.2.2.1‖ * ‖w'.1.2.1 + w'.2.2.1 - (2 : ℝ) • w.1.2.1‖ ∂π₀) ^ 2 ≤
          (Real.sqrt Wx2 * spatialQuadKernel w.1.2.1 μ₁x μ₂x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hWx2_nn]
        exact hcs0.trans (mul_le_mul_of_nonneg_left hquad_eval hWx2_nn)
      exact le_of_sq_le_sq hprod_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hm2 : Integrable (fun w' : PhasePt × PhasePt ↦
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ‖w'.2.2.1‖)) π₀ :=
      ((integrable_const ‖w.2.2.1‖).add hw2_norm).const_mul (2 * ‖w.1.2.1 - w.2.2.1‖)
    rw [integral_add _ h_int_prod,
      integral_add (integrable_const _) hm2,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const_mul,
      integral_add (integrable_const _) hw2_norm,
      MeasureTheory.integral_const, probReal_univ, one_smul, h_w2'_eval] at h_mono
    · linarith
    · exact (integrable_const _).add hm2
  -- Step 2: Integrate over `w ~ π₀`
  have h_ker_int_mu1 : Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
      spatialQuadKernel x' μ₁x μ₂x) μ₁x := by
    let Ck : ℝ := 2 * ∫ y, ‖y‖ ^ 2 ∂μ₁x + 2 * ∫ y, ‖y‖ ^ 2 ∂μ₂x + 4 +
      4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖
    have hker_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        spatialQuadKernel x' μ₁x μ₂x) := by
      simp_rw [spatialQuadKernel_def]; fun_prop
    refine ((integrable_const Ck).add ((hμ₁x_sq.const_mul 4).add
      (hμ₁x_norm.const_mul (4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖)))).mono'
      hker_cont.aestronglyMeasurable (Eventually.of_forall fun x' ↦ ?_)
    rw [spatialQuadKernel_def]
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    set rad : ℝ := 2 * ∫ y, ‖y‖ ^ 2 ∂μ₁x + 2 * ∫ y, ‖y‖ ^ 2 ∂μ₂x + 4 * ‖x'‖ ^ 2 -
      4 * inner ℝ x' ((∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x)
    have hcs : -inner ℝ x' ((∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x) ≤
        ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ * ‖x'‖ := by
      rw [mul_comm]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h_nn : 0 ≤ 4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ := by positivity
    have hrad_le : rad ≤ Ck + (4 * ‖x'‖ ^ 2 + 4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ * ‖x'‖) - 4 := by
      dsimp [rad, Ck]; linarith
    have hpos_rhs : 0 ≤ Ck + (4 * ‖x'‖ ^ 2 + 4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ * ‖x'‖) - 4 := by
      dsimp [Ck]
      have hsq1 : 0 ≤ ∫ y, ‖y‖ ^ 2 ∂μ₁x := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq2 : 0 ≤ ∫ y, ‖y‖ ^ 2 ∂μ₂x := integral_nonneg fun _ ↦ sq_nonneg _
      have hnx : 0 ≤ 4 * ‖x'‖ ^ 2 + 4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ * ‖x'‖ := by positivity
      linarith
    have hmax : max rad 0 ≤ Ck + (4 * ‖x'‖ ^ 2 + 4 * ‖(∫ y, y ∂μ₁x) + ∫ y, y ∂μ₂x‖ * ‖x'‖) - 4 :=
      max_le hrad_le hpos_rhs
    have hrad_bound : Real.sqrt rad ≤ 1 + max rad 0 := by
      have h0 : 0 ≤ Real.sqrt rad := Real.sqrt_nonneg _
      have hsq_le : Real.sqrt rad ^ 2 ≤ max rad 0 := by
        calc Real.sqrt rad ^ 2 ≤ Real.sqrt (max rad 0) ^ 2 := by
              gcongr; exact le_max_left rad 0
          _ = max rad 0 := Real.sq_sqrt (le_max_right rad 0)
      nlinarith
    linarith
  have h_ker_int_pi : Integrable (fun w : PhasePt × PhasePt ↦
      spatialQuadKernel w.1.2.1 μ₁x μ₂x) π₀ :=
    hπ₀.integrable_comp_fst (h_ker_int_mu1.comp_measurable hm_x)
  have h_outer_rhs_int : Integrable (fun w : PhasePt × PhasePt ↦
      ‖w.1.2.1 - w.2.2.1‖ ^ 2 +
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x) +
        Real.sqrt Wx2 * spatialQuadKernel w.1.2.1 μ₁x μ₂x) π₀ := by
    have h2 : Integrable (fun w : PhasePt × PhasePt ↦
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x)) π₀ := by
      have heq : (fun w : PhasePt × PhasePt ↦
          2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x)) =
          fun w ↦ 2 * (‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖) +
            (2 * ∫ x, ‖x‖ ∂μ₂x) * ‖w.1.2.1 - w.2.2.1‖ := by
        ext w; ring
      rw [heq]
      exact (hdiff_mul_w2_int.const_mul 2).add (hdiff_norm_int.const_mul _)
    exact (hdiff_sq_int.add h2).add (h_ker_int_pi.const_mul _)
  have h_outer_lhs_int : Integrable (fun w : PhasePt × PhasePt ↦
      ∫ w' : PhasePt × PhasePt,
        |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) π₀ := by
    refine h_outer_rhs_int.mono' ?_ (Eventually.of_forall fun w ↦ ?_)
    · have hmeas2 : Measurable (fun p : (PhasePt × PhasePt) × (PhasePt × PhasePt) ↦
          |‖p.1.1.2.1 - p.2.1.2.1‖ ^ 2 - ‖p.1.2.2.1 - p.2.2.2.1‖ ^ 2|) := by fun_prop
      exact hmeas2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact h_inner w
  have h_outer_mono := integral_mono h_outer_lhs_int h_outer_rhs_int h_inner
  have h_eval2 : ∫ w : PhasePt × PhasePt,
      2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x) ∂π₀ =
      2 * ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖ ∂π₀ +
        (2 * ∫ x, ‖x‖ ∂μ₂x) * ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀ := by
    have heq : (fun w : PhasePt × PhasePt ↦
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x)) =
        fun w ↦ 2 * (‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖) +
          (2 * ∫ x, ‖x‖ ∂μ₂x) * ‖w.1.2.1 - w.2.2.1‖ := by
      ext w; ring
    rw [heq, integral_add (hdiff_mul_w2_int.const_mul 2) (hdiff_norm_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have h_ker_eval : ∫ w : PhasePt × PhasePt, spatialQuadKernel w.1.2.1 μ₁x μ₂x ∂π₀ =
      ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x := by
    dsimp [μ₁x]
    rw [integral_map hm_x.aemeasurable (by
      simp_rw [spatialQuadKernel_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable)]
    exact hπ₀.integral_comp_fst (f := fun z : PhasePt ↦ spatialQuadKernel z.2.1 μ₁x μ₂x) (by
      simp_rw [spatialQuadKernel_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
  have h_outer_2 : Integrable (fun w : PhasePt × PhasePt ↦
      2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x)) π₀ := by
    have heq : (fun w : PhasePt × PhasePt ↦
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x)) =
        fun w ↦ 2 * (‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖) +
          (2 * ∫ x, ‖x‖ ∂μ₂x) * ‖w.1.2.1 - w.2.2.1‖ := by
      ext w; ring
    rw [heq]
    exact (hdiff_mul_w2_int.const_mul 2).add (hdiff_norm_int.const_mul _)
  rw [integral_add
      (f := fun w : PhasePt × PhasePt ↦
        ‖w.1.2.1 - w.2.2.1‖ ^ 2 + 2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x))
      (g := fun w : PhasePt × PhasePt ↦ Real.sqrt Wx2 * spatialQuadKernel w.1.2.1 μ₁x μ₂x)
      (hdiff_sq_int.add h_outer_2) (h_ker_int_pi.const_mul _),
    integral_add
      (f := fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖ ^ 2)
      (g := fun w : PhasePt × PhasePt ↦
        2 * ‖w.1.2.1 - w.2.2.1‖ * (‖w.2.2.1‖ + ∫ x, ‖x‖ ∂μ₂x))
      hdiff_sq_int h_outer_2,
    h_eval2, MeasureTheory.integral_const_mul, h_ker_eval] at h_outer_mono
  -- Step 3: Bound the three outer terms in terms of `Real.sqrt Wx2` and `dobrushinFunctionalB`
  set M2 : ℝ := 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂x + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₁x
  have hM2_nn : 0 ≤ M2 := by
    dsimp [M2]
    have := integral_nonneg (μ := μ₁x) fun x ↦ sq_nonneg ‖x‖
    have := integral_nonneg (μ := μ₂x) fun x ↦ sq_nonneg ‖x‖
    positivity
  have hWx2_le_M2 : Wx2 ≤ M2 := by
    dsimp [Wx2, M2]
    have h_pt : ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀ ≤
        ∫ w : PhasePt × PhasePt, (2 * ‖w.1.2.1‖ ^ 2 + 2 * ‖w.2.2.1‖ ^ 2) ∂π₀ := by
      refine integral_mono hdiff_sq_int ((hw1_sq.const_mul 2).add (hw2_sq.const_mul 2)) fun w ↦ ?_
      have htri : ‖w.1.2.1 - w.2.2.1‖ ≤ ‖w.1.2.1‖ + ‖w.2.2.1‖ := norm_sub_le _ _
      have hsq : ‖w.1.2.1 - w.2.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w.2.2.1‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w.2.2.1‖)]
    rw [integral_add (hw1_sq.const_mul 2) (hw2_sq.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_pt
    have he1 : ∫ w : PhasePt × PhasePt, ‖w.1.2.1‖ ^ 2 ∂π₀ = ∫ x, ‖x‖ ^ 2 ∂μ₁x := by
      dsimp [μ₁x]
      rw [integral_map hm_x.aemeasurable (by fun_prop)]
      exact hπ₀.integral_comp_fst (f := fun z : PhasePt ↦ ‖z.2.1‖ ^ 2) (by fun_prop)
    have he2 : ∫ w : PhasePt × PhasePt, ‖w.2.2.1‖ ^ 2 ∂π₀ = ∫ x, ‖x‖ ^ 2 ∂μ₂x := by
      dsimp [μ₂x]
      rw [integral_map hm_x.aemeasurable (by fun_prop)]
      exact hπ₀.integral_comp_snd (f := fun z : PhasePt ↦ ‖z.2.1‖ ^ 2) (by fun_prop)
    rw [he1, he2] at h_pt
    linarith
  have hterm1 : Wx2 ≤ Real.sqrt M2 * Real.sqrt Wx2 := by
    calc Wx2 = Real.sqrt Wx2 * Real.sqrt Wx2 := (Real.mul_self_sqrt hWx2_nn).symm
      _ ≤ Real.sqrt M2 * Real.sqrt Wx2 := by gcongr
  have hterm2a : ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖ ∂π₀ ≤
      Real.sqrt M2 * Real.sqrt Wx2 := by
    have hcs0 := integral_abs_mul_sq_le
      (f := fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖)
      (g := fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖)
      (by fun_prop) (by fun_prop) hdiff_sq_int hw2_sq
    simp only [abs_mul, abs_of_nonneg (norm_nonneg _)] at hcs0
    have he2 : ∫ w : PhasePt × PhasePt, ‖w.2.2.1‖ ^ 2 ∂π₀ = ∫ x, ‖x‖ ^ 2 ∂μ₂x := by
      dsimp [μ₂x]
      rw [integral_map hm_x.aemeasurable (by fun_prop)]
      exact hπ₀.integral_comp_snd (f := fun z : PhasePt ↦ ‖z.2.1‖ ^ 2) (by fun_prop)
    have he2_le_M2 : ∫ w : PhasePt × PhasePt, ‖w.2.2.1‖ ^ 2 ∂π₀ ≤ M2 := by
      rw [he2]; dsimp [M2]
      have h1 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂μ₁x := integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂μ₂x := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hsq_le : (∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖ ∂π₀) ^ 2 ≤
        (Real.sqrt M2 * Real.sqrt Wx2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM2_nn, Real.sq_sqrt hWx2_nn, mul_comm M2 Wx2]
      exact hcs0.trans (mul_le_mul_of_nonneg_left he2_le_M2 hWx2_nn)
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hterm2b : ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀ ≤ Real.sqrt Wx2 := by
    simpa only [Real.norm_eq_abs, abs_norm] using
      integral_abs_le_sqrt_integral_sq (f := fun w : PhasePt × PhasePt ↦ ‖w.1.2.1 - w.2.2.1‖)
        (by fun_prop) hdiff_sq_int
  have hnorm2_nn : 0 ≤ ∫ x, ‖x‖ ∂μ₂x := integral_nonneg fun _ ↦ norm_nonneg _
  have hker_nn : 0 ≤ ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have h_sum_le :
      ∫ w : PhasePt × PhasePt,
        (∫ w' : PhasePt × PhasePt,
          |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) ∂π₀ ≤
      3 * (4 * ∫ x, ‖x‖ ∂μ₂x + Real.sqrt M2 + ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x) *
        Real.sqrt Wx2 := by
    have h1 : 2 * ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖ ∂π₀ ≤
        2 * (Real.sqrt M2 * Real.sqrt Wx2) := by gcongr
    have h2 : (2 * ∫ x, ‖x‖ ∂μ₂x) * ∫ w : PhasePt × PhasePt, ‖w.1.2.1 - w.2.2.1‖ ∂π₀ ≤
        (2 * ∫ x, ‖x‖ ∂μ₂x) * Real.sqrt Wx2 := by gcongr
    have hsqrt_nn : 0 ≤ Real.sqrt Wx2 := Real.sqrt_nonneg _
    have hM2_sqrt_nn : 0 ≤ Real.sqrt M2 := Real.sqrt_nonneg _
    change ∫ w, (∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) ∂π₀ ≤ _
    calc _ ≤ Wx2 +
            (2 * ∫ w, ‖w.1.2.1 - w.2.2.1‖ * ‖w.2.2.1‖ ∂π₀ +
              (2 * ∫ x, ‖x‖ ∂μ₂x) * ∫ w, ‖w.1.2.1 - w.2.2.1‖ ∂π₀) +
            Real.sqrt Wx2 * ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x := h_outer_mono
      _ ≤ Real.sqrt M2 * Real.sqrt Wx2 +
            (2 * (Real.sqrt M2 * Real.sqrt Wx2) + (2 * ∫ x, ‖x‖ ∂μ₂x) * Real.sqrt Wx2) +
            Real.sqrt Wx2 * ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x := by linarith
      _ ≤ 3 * (4 * ∫ x, ‖x‖ ∂μ₂x + Real.sqrt M2 +
              ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x) *
            Real.sqrt Wx2 := by
          nlinarith
  have h_pref_nn : 0 ≤ s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2 := by positivity
  have hM2_comm : M2 = 2 * ∫ x, ‖x‖ ^ 2 ∂μ₁x + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂x := add_comm _ _
  calc (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
        ∫ w : PhasePt × PhasePt,
          (∫ w' : PhasePt × PhasePt,
            |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) ∂π₀
      ≤ (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
          (3 * (4 * ∫ x, ‖x‖ ∂μ₂x + Real.sqrt M2 +
              ∫ x', spatialQuadKernel x' μ₁x μ₂x ∂μ₁x) *
            Real.sqrt Wx2) := mul_le_mul_of_nonneg_left h_sum_le h_pref_nn
    _ = 3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM μ₁x μ₂x * Real.sqrt Wx2 := by
        rw [dobrushinFunctionalB_def, hM2_comm]; ring

/-! ### Grönwall bound on `coupledFlowGap` and Dobrushin `W₁` stability inequality -/

-- Integrating `dobrushin_pointwise_flow_gap` over `π₀` and solving the linear integral Grönwall
-- ODE.
/-- **Appendix A.1 (`schneider_article.tex`, Eq. (29))**: Grönwall upper bound on the integrated
coupling flow gap `D_N^{π₀}(t)` along any coupling `π₀` of `μ̂_N(0)` and `μ₀`. -/
theorem dobrushin_gap_gronwall {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ σᵣ σₓ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hs₀Max_gt : sₘ < s₀Max) (hγM : 0 < γM)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {s₀ S γ : Fin N → ℝ}
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_sMax : ∀ i, s₀ i ≤ s₀Max)
    (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧
        0 < z.2.2.2 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (hμ₀x_sq : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ‖z.2.1‖ ^ 2) μ₀)
    {π₀ : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))}
    (hπ₀ : TauCeti.IsCoupling π₀
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 :
        Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
      (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
        0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
      hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2.2.2⟩
    let s_inf := meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
    let βN := dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM
    let C₀ := (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
      Real.exp (2 * Rₘ) * ∫ w, |w.1.1 - w.2.1| ∂π₀ +
      dobrushinAlphaS sₘ s₀Max * ∫ w, |w.1.2.2.1 - w.2.2.2.1| ∂π₀
    let C₁ := dobrushinFunctionalA sₘ Rₘ s₀Max γM
        (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt) / ((N : ℝ) - 1) +
      3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
        ((populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1))
        ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) *
        Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) +
      dobrushinAlphaGamma sₘ Rₘ s₀Max * ∫ w, |w.1.2.2.2 - w.2.2.2.2| ∂π₀
    coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_inf π₀ t ≤
      C₀ * Real.exp (βN * t) + (C₁ / βN) * (Real.exp (βN * t) - 1) := by
  intro hsupp' s_inf βN C₀ C₁
  have hsupp_pt : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun _ hz ↦ ⟨hz.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩
  have hsupp_Ioo : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      z.1 ∈ Ioo sₘ (sₘ * Real.exp Rₘ) ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun z hz ↦ ⟨⟨hz.1, hz.2.2.1.trans hz.2.2.2.1⟩, hz.2.2.2.2.2⟩
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hs₀Max_pos : 0 < s₀Max := hsₘ.trans hs₀Max_gt
  have hπ₀_prob : IsProbabilityMeasure π₀ := by
    refine ⟨?_⟩
    have := congrArg (fun m ↦ m univ) hπ₀.fst_eq
    simpa [Measure.fst_apply] using this
  let μ_emp0 : Measure PhasePt :=
    (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt)
  have h_emp0_int : ∀ g : PhasePt → ℝ, Integrable g μ_emp0 := fun g ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hN0 : N ≠ 0 := by omega
    dsimp only [μ_emp0]; rw [populationEmpiricalMeasure_def]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    exact integrable_finsetSum_measure.mpr fun i _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp [hN0])
  have hae_w1 : ∀ᵐ w ∂π₀,
      sₘ < w.1.1 ∧ w.1.1 ≤ s₀Max ∧ w.1.1 < w.1.2.2.1 ∧
        w.1.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < w.1.2.2.2 := by
    have hae_emp : ∀ᵐ z ∂μ_emp0,
        sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧
          z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2 := by
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      dsimp only [μ_emp0]; rw [populationEmpiricalMeasure_def]
      rw [ae_iff, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
      simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero]
      intro i _
      simp [hs₀_low i, hs₀_sMax i, hs₀_high i, hS_high i, hγ i]
    exact hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae hae_emp
  have hae_w1_fin : ∀ᵐ w ∂π₀, ∃ i : Fin N, w.1 = (s₀ i, x i, S i, γ i) := by
    have hae_emp : ∀ᵐ z ∂μ_emp0, ∃ i : Fin N, z = (s₀ i, x i, S i, γ i) := by
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      dsimp only [μ_emp0]; rw [populationEmpiricalMeasure_def]
      rw [ae_iff, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
      simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero]
      intro i _
      simp only [Fintype.card_fin, not_exists, finitePlantSol_zero, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, indicator_apply_eq_zero, mem_ofPred_eq,
        Prod.mk.injEq, not_and, Pi.one_apply, one_ne_zero, imp_false, not_forall,
        Decidable.not_not, false_or]
      exact ⟨i, rfl, rfl, rfl, rfl⟩
    exact hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae hae_emp
  have hae_w2 : ∀ᵐ w ∂π₀,
      sₘ < w.2.1 ∧ w.2.1 ≤ s₀Max ∧ w.2.1 < w.2.2.2.1 ∧
        w.2.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < w.2.2.2.2 ∧ w.2.2.2.2 ≤ γM := by
    have hae_mu : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
        sₘ < z.1 ∧ z.1 ≤ s₀Max ∧ z.1 < z.2.2.1 ∧
          z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2 ∧ z.2.2.2 ≤ γM := by
      filter_upwards [hsupp] with z hz
      have hθ := hz.2.2.2.2.2; simp only [mem_thetaSet_iff] at hθ
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hθ.2.2⟩
    exact hπ₀.measurePreserving_snd.quasiMeasurePreserving.ae hae_mu
  have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by linarith
  -- Continuity of `coupledFlowGap` on `[0, ∞)`
  have hD_cont : ContinuousOn (coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_inf π₀) (Ici 0) := by
    refine continuousOn_of_dominated
      (bound := fun _ ↦ sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ)
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
    · have hint_emp : Integrable (fun w : PhasePt × PhasePt ↦
          empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) π₀ :=
        hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦
          empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z.1 z.2 τ))
      have hint_sinf : Integrable (fun w : PhasePt × PhasePt ↦ s_inf τ w.2.1 w.2.2) π₀ := by
        refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) ?_
        refine (integrable_const (sₘ * Real.exp Rₘ)).mono' ?_ ?_
        · classical
          let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
          have hU₀_meas : MeasurableSet U₀ :=
            (isOpen_lt continuous_const continuous_fst).measurableSet.inter
              ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
                measurable_snd)
          have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) U₀ := by
            have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
              hμ₀_int).choose_spec.1.1
            exact h1.comp
              (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
              fun z' hz' ↦ ⟨hτ, hz'.1, hz'.2⟩
          have heq_pw : (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) =
              U₀.piecewise (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) Prod.fst := by
            ext z'; by_cases hz' : z' ∈ U₀
            · simp [Set.piecewise, hz']
            · simp only [Set.piecewise, hz', ↓reduceIte]
              exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
                hμ₀_int).choose_spec.1.2.2.2.2.2 τ z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
          rw [heq_pw]
          exact (hcont_U₀.measurable_piecewise continuous_fst.continuousOn
            hU₀_meas).aestronglyMeasurable
        · filter_upwards [hsupp_pt] with z' ⟨hz'1, hz'2, _, hz'θ⟩
          obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
            hτ hz'1 hz'θ hz'2
          have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
          rw [Real.norm_of_nonneg (hsₘ.trans hlo).le]
          exact hhi.le.trans hθ'.1.2
      exact (hint_emp.sub hint_sinf).abs.aestronglyMeasurable
    · filter_upwards [hae_w1, hae_w2] with w hw1 hw2
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hb1 := empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1.1 hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2 hτ
      have hb1_le : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ ≤ sₘ * Real.exp (7 * Rₘ) := by
        refine hb1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsₘ.le)
        have hfrac : (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) ≤ 7 := by
          rw [div_le_iff₀ h2N3]; linarith
        nlinarith [hRₘ]
      have hw2_θ : w.2.2 ∈ ThetaSet sₘ Rₘ γM := by
        simp only [mem_thetaSet_iff]
        exact ⟨⟨(hw2.1.trans hw2.2.2.1).le, hw2.2.2.2.1.le⟩,
          hw2.2.2.2.2.1.le, hw2.2.2.2.2.2⟩
      obtain ⟨hb2_lo, hb2_hi⟩ := meanFieldFlow_mem_Ioo (μ₀ := μ₀) hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
        hτ hw2.1 hw2_θ hw2.2.2.1
      have hp1 : 0 ≤ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ :=
        (mul_pos hsₘ (Real.exp_pos _)).le.trans hb1.1
      have hp2 : 0 ≤ s_inf τ w.2.1 w.2.2 := (hsₘ.trans hb2_lo).le
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ := by
            rw [abs_of_nonneg hp1, abs_of_nonneg hp2]
            linarith [hb2_hi.le.trans hw2.2.2.2.1.le]
    · have hf_c : ContinuousOn (fun τ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) (Ici 0) := by
        by_cases hw1 : sₘ < w.1.1 ∧ w.1.1 < w.1.2.2.1 ∧
            w.1.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < w.1.2.2.2
        · intro τ hτ
          exact (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2 hτ
            ).continuousWithinAt
        · have heq : (fun τ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) = fun _ ↦ w.1.1 := by
            ext τ; exact empiricalFlow_of_not_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1 τ
          rw [heq]; exact continuousOn_const
      by_cases hw2 : 0 < w.2.1 ∧ w.2.2 ∈ ThetaSet sₘ Rₘ γM
      · have hs_c : ContinuousOn (fun τ ↦ s_inf τ w.2.1 w.2.2) (Ici 0) := fun τ hτ ↦
          (hasDerivWithinAt_meanFieldFlow hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
            hτ hw2.1 hw2.2).continuousWithinAt
        exact (hf_c.sub hs_c).abs
      · have hs_eq : ∀ τ : ℝ, s_inf τ w.2.1 w.2.2 = w.2.1 := fun τ ↦
          (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.2.2.2.2.2 τ w.2.1 w.2.2 fun h ↦ hw2 ⟨h.2.1, h.2.2⟩
        simp_rw [hs_eq]
        exact (hf_c.sub continuousOn_const).abs
  -- Establish the linear integral Grönwall inequality on `[0, ∞)`
  have hD_ineq : ∀ u : ℝ, 0 ≤ u →
      coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ s_inf π₀ u ≤
        C₀ + C₁ * u + βN * ∫ τ in (0 : ℝ)..u,
          coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by
    intro u hu
    have hint_emp : Integrable (fun w : PhasePt × PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 u) π₀ :=
      hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z.1 z.2 u))
    have hint_sinf : Integrable (fun w : PhasePt × PhasePt ↦ s_inf u w.2.1 w.2.2) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦ s_inf u z'.1 z'.2) ?_
      refine (integrable_const (sₘ * Real.exp Rₘ)).mono' ?_ ?_
      · classical
        let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
        have hU₀_meas : MeasurableSet U₀ :=
          (isOpen_lt continuous_const continuous_fst).measurableSet.inter
            ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
              measurable_snd)
        have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦ s_inf u z'.1 z'.2) U₀ := by
          have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.1
          exact h1.comp
            (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
            fun z' hz' ↦ ⟨hu, hz'.1, hz'.2⟩
        have heq_pw : (fun z' : PhasePt ↦ s_inf u z'.1 z'.2) =
            U₀.piecewise (fun z' : PhasePt ↦ s_inf u z'.1 z'.2) Prod.fst := by
          ext z'; by_cases hz' : z' ∈ U₀
          · simp [Set.piecewise, hz']
          · simp only [Set.piecewise, hz', ↓reduceIte]
            exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
              hμ₀_int).choose_spec.1.2.2.2.2.2 u z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
        rw [heq_pw]
        exact (hcont_U₀.measurable_piecewise continuous_fst.continuousOn
          hU₀_meas).aestronglyMeasurable
      · filter_upwards [hsupp_pt] with z' ⟨hz'1, hz'2, _, hz'θ⟩
        obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
          hu hz'1 hz'θ hz'2
        have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
        rw [Real.norm_of_nonneg (hsₘ.trans hlo).le]
        exact hhi.le.trans hθ'.1.2
    have hae_pt : ∀ᵐ w ∂π₀,
        |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 u - s_inf u w.2.1 w.2.2| ≤
          (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
            u * ((1 / (2 * Rₘ)) *
              (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
                Real.log (w.1.2.2.1 / sₘ) +
              s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
              ((N : ℝ) - 1) +
            u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
            Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
            (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
              (∫ _τ in (0 : ℝ)..u,
                ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) +
            dobrushinAlphaS sₘ s₀Max * |w.1.2.2.1 - w.2.2.2.1| +
            dobrushinAlphaGamma sₘ Rₘ s₀Max * u * |w.1.2.2.2 - w.2.2.2.2| +
            ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
              (∫ τ in (0 : ℝ)..u,
                |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                  hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) +
            ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) *
              ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by
      filter_upwards [hae_w1, hae_w2] with w hw1 hw2
      exact dobrushin_pointwise_flow_gap hN hsₘ hRₘ hσᵣ hσₓ hs₀Max_gt hγM
        hs₀_low hs₀_high hS_high hγ hsupp_pt hμ₀_int hμ₀x_sq hπ₀
        hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2
        hw2.1 hw2.2.1 hw2.2.2.1 hw2.2.2.2.1 hw2.2.2.2.2.1 hw2.2.2.2.2.2 hu
    -- Integrability of each term on the RHS over `π₀`
    have hint_A_term : Integrable (fun w : PhasePt × PhasePt ↦
        u * ((1 / (2 * Rₘ)) *
          (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
            Real.log (w.1.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
          ((N : ℝ) - 1)) π₀ :=
      hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦
        u * ((1 / (2 * Rₘ)) *
          (z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
            Real.log (z.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ))) /
          ((N : ℝ) - 1)))
    have hint_s_diff : Integrable (fun w : PhasePt × PhasePt ↦ |w.1.1 - w.2.1|) π₀ := by
      have hi1 : Integrable (fun w : PhasePt × PhasePt ↦ w.1.1) π₀ :=
        hπ₀.integrable_comp_fst (h_emp0_int _)
      have hi2 : Integrable (fun w : PhasePt × PhasePt ↦ w.2.1) π₀ := by
        refine hπ₀.integrable_comp_snd (f := fun z : PhasePt ↦ z.1) ?_
        refine (integrable_const (sₘ * Real.exp Rₘ)).mono' (by fun_prop) ?_
        filter_upwards [hsupp_pt] with z hz
        rw [Real.norm_of_nonneg (hsₘ.trans hz.1).le]
        exact (hz.2.1.trans hz.2.2.1).le
      exact (hi1.sub hi2).abs
    have hint_S_diff : Integrable (fun w : PhasePt × PhasePt ↦ |w.1.2.2.1 - w.2.2.2.1|) π₀ := by
      have hi1 : Integrable (fun w : PhasePt × PhasePt ↦ w.1.2.2.1) π₀ :=
        hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ z.2.2.1))
      have hi2 : Integrable (fun w : PhasePt × PhasePt ↦ w.2.2.2.1) π₀ := by
        refine hπ₀.integrable_comp_snd (f := fun z : PhasePt ↦ z.2.2.1) ?_
        refine (integrable_const (sₘ * Real.exp Rₘ)).mono' (by fun_prop) ?_
        filter_upwards [hsupp_pt] with z hz
        rw [Real.norm_of_nonneg (hsₘ.trans (hz.1.trans hz.2.1)).le]
        exact hz.2.2.1.le
      exact (hi1.sub hi2).abs
    have hint_gamma_diff : Integrable (fun w : PhasePt × PhasePt ↦
        |w.1.2.2.2 - w.2.2.2.2|) π₀ := by
      have hi1 : Integrable (fun w : PhasePt × PhasePt ↦ w.1.2.2.2) π₀ :=
        hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ z.2.2.2))
      have hi2 : Integrable (fun w : PhasePt × PhasePt ↦ w.2.2.2.2) π₀ := by
        refine hπ₀.integrable_comp_snd (f := fun z : PhasePt ↦ z.2.2.2) ?_
        refine (integrable_const γM).mono' (by fun_prop) ?_
        filter_upwards [hsupp_pt] with z hz
        have hθ := hz.2.2.2; simp only [mem_thetaSet_iff] at hθ
        rw [Real.norm_of_nonneg hθ.2.1]
        exact hθ.2.2
      exact (hi1.sub hi2).abs
    have hint_sp_inner : Integrable (fun w : PhasePt × PhasePt ↦
        ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) π₀ := by
      have hw1_sq' : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.1.2.1‖ ^ 2) π₀ :=
        hπ₀.integrable_comp_fst (h_emp0_int (fun z : PhasePt ↦ ‖z.2.1‖ ^ 2))
      have hw2_sq' : Integrable (fun w : PhasePt × PhasePt ↦ ‖w.2.2.1‖ ^ 2) π₀ :=
        hπ₀.integrable_comp_snd hμ₀x_sq
      have hdom : Integrable (fun w : PhasePt × PhasePt ↦
          2 * ‖w.1.2.1‖ ^ 2 + 2 * ‖w.2.2.1‖ ^ 2 +
            2 * (∫ w' : PhasePt × PhasePt, ‖w'.1.2.1‖ ^ 2 ∂π₀) +
            2 * (∫ w' : PhasePt × PhasePt, ‖w'.2.2.1‖ ^ 2 ∂π₀)) π₀ :=
        (((hw1_sq'.const_mul 2).add (hw2_sq'.const_mul 2)).add (integrable_const _)).add
          (integrable_const _)
      refine hdom.mono' ?_ (Eventually.of_forall fun w ↦ ?_)
      · have hmeas2 : Measurable (fun p : (PhasePt × PhasePt) × (PhasePt × PhasePt) ↦
            |‖p.1.1.2.1 - p.2.1.2.1‖ ^ 2 - ‖p.1.2.2.1 - p.2.2.2.1‖ ^ 2|) := by fun_prop
        exact hmeas2.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hi_a : Integrable (fun w' : PhasePt × PhasePt ↦ ‖w.1.2.1 - w'.1.2.1‖ ^ 2) π₀ := by
          refine ((integrable_const (2 * ‖w.1.2.1‖ ^ 2)).add (hw1_sq'.const_mul 2)).mono'
            (by fun_prop) (Eventually.of_forall fun w' ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖w.1.2.1 - w'.1.2.1‖ ≤ ‖w.1.2.1‖ + ‖w'.1.2.1‖ := norm_sub_le _ _
          have hsq : ‖w.1.2.1 - w'.1.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w'.1.2.1‖) ^ 2 := by gcongr
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w'.1.2.1‖)]
        have hi_b : Integrable (fun w' : PhasePt × PhasePt ↦ ‖w.2.2.1 - w'.2.2.1‖ ^ 2) π₀ := by
          refine ((integrable_const (2 * ‖w.2.2.1‖ ^ 2)).add (hw2_sq'.const_mul 2)).mono'
            (by fun_prop) (Eventually.of_forall fun w' ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖w.2.2.1 - w'.2.2.1‖ ≤ ‖w.2.2.1‖ + ‖w'.2.2.1‖ := norm_sub_le _ _
          have hsq : ‖w.2.2.1 - w'.2.2.1‖ ^ 2 ≤ (‖w.2.2.1‖ + ‖w'.2.2.1‖) ^ 2 := by gcongr
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖w.2.2.1‖ - ‖w'.2.2.1‖)]
        have h_mono := integral_mono (hi_a.sub hi_b).abs
          (((integrable_const (2 * ‖w.1.2.1‖ ^ 2)).add (hw1_sq'.const_mul 2)).add
            ((integrable_const (2 * ‖w.2.2.1‖ ^ 2)).add (hw2_sq'.const_mul 2)))
          fun w' ↦ by
            have h1 : ‖w.1.2.1 - w'.1.2.1‖ ^ 2 ≤ 2 * ‖w.1.2.1‖ ^ 2 + 2 * ‖w'.1.2.1‖ ^ 2 := by
              have htri := norm_sub_le w.1.2.1 w'.1.2.1
              have hsq : ‖w.1.2.1 - w'.1.2.1‖ ^ 2 ≤ (‖w.1.2.1‖ + ‖w'.1.2.1‖) ^ 2 := by gcongr
              nlinarith [sq_nonneg (‖w.1.2.1‖ - ‖w'.1.2.1‖)]
            have h2 : ‖w.2.2.1 - w'.2.2.1‖ ^ 2 ≤ 2 * ‖w.2.2.1‖ ^ 2 + 2 * ‖w'.2.2.1‖ ^ 2 := by
              have htri := norm_sub_le w.2.2.1 w'.2.2.1
              have hsq : ‖w.2.2.1 - w'.2.2.1‖ ^ 2 ≤ (‖w.2.2.1‖ + ‖w'.2.2.1‖) ^ 2 := by gcongr
              nlinarith [sq_nonneg (‖w.2.2.1‖ - ‖w'.2.2.1‖)]
            simp only [Pi.add_apply, Pi.sub_apply]
            rw [abs_le]
            constructor <;> linarith [sq_nonneg ‖w.1.2.1 - w'.1.2.1‖,
              sq_nonneg ‖w.2.2.1 - w'.2.2.1‖]
        simp only [Pi.add_apply, Pi.sub_apply] at h_mono
        rw [integral_add
            (f := fun w' : PhasePt × PhasePt ↦ 2 * ‖w.1.2.1‖ ^ 2 + 2 * ‖w'.1.2.1‖ ^ 2)
            (g := fun w' : PhasePt × PhasePt ↦ 2 * ‖w.2.2.1‖ ^ 2 + 2 * ‖w'.2.2.1‖ ^ 2)
            ((integrable_const _).add (hw1_sq'.const_mul 2))
            ((integrable_const _).add (hw2_sq'.const_mul 2)),
          integral_add
            (f := fun _ : PhasePt × PhasePt ↦ 2 * ‖w.1.2.1‖ ^ 2)
            (g := fun w' : PhasePt × PhasePt ↦ 2 * ‖w'.1.2.1‖ ^ 2)
            (integrable_const _) (hw1_sq'.const_mul 2),
          integral_add
            (f := fun _ : PhasePt × PhasePt ↦ 2 * ‖w.2.2.1‖ ^ 2)
            (g := fun w' : PhasePt × PhasePt ↦ 2 * ‖w'.2.2.1‖ ^ 2)
            (integrable_const _) (hw2_sq'.const_mul 2),
          MeasureTheory.integral_const, probReal_univ, one_smul,
          MeasureTheory.integral_const, probReal_univ, one_smul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_mono
        linarith
    -- Joint integrability on `π₀.prod (volume.restrict (Ioc 0 u))`
    let ν_u : Measure ℝ := volume.restrict (Ioc 0 u)
    have h_joint_int : Integrable (Function.uncurry fun (w : PhasePt × PhasePt) (τ : ℝ) ↦
        |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|)
        (π₀.prod ν_u) := by
      refine (integrable_const (sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ)).mono' ?_ ?_
      · classical
        let S_init : Finset PhasePt :=
          Finset.univ.image (fun i : Fin N ↦ (s₀ i, x i, S i, γ i))
        let g_emp : (PhasePt × PhasePt) × ℝ → ℝ := fun p ↦
          ∑ z ∈ S_init,
            ({w : PhasePt × PhasePt | w.1 = z}.indicator (fun _ ↦ (1 : ℝ)) p.1) *
            empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ z.1 z.2 p.2
        have hg_emp_meas : Measurable g_emp := by
          refine Finset.measurable_sum S_init fun z _ ↦ Measurable.mul ?_ ?_
          · have hset : MeasurableSet {w : PhasePt × PhasePt | w.1 = z} :=
              (isClosed_singleton.preimage continuous_fst).measurableSet
            exact (measurable_const.indicator hset).comp measurable_fst
          · have hcont_z : Continuous (fun τ : ℝ ↦
                empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                  hs₀_low hs₀_high hS_high hγ z.1 z.2 τ) := by
              by_cases hz : sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2
              · rw [continuous_iff_continuousAt]
                intro τ
                by_cases hτ0 : 0 ≤ τ
                · have hd := (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                    hs₀_low hs₀_high hS_high hγ z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
                    hτ0).continuousWithinAt
                  by_cases hτ_pos : 0 < τ
                  · exact hd.continuousAt (Ici_mem_nhds hτ_pos)
                  · push Not at hτ_pos
                    have hτ_eq : τ = 0 := le_antisymm hτ_pos hτ0
                    subst hτ_eq
                    rw [← continuousWithinAt_univ]
                    refine continuousWithinAt_iff_continuous_left'_right'.mpr
                      ⟨?_, hd.mono fun _ hy ↦ le_of_lt hy.2⟩
                    rw [univ_inter]
                    have hleft : (fun s : ℝ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                        hs₀_low hs₀_high hS_high hγ z.1 z.2 s) =ᶠ[𝓝[<] 0] fun _ ↦ z.1 := by
                      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
                      exact empiricalFlow_neg hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                        hs₀_low hs₀_high hS_high hγ z.1 z.2 hs
                    exact (continuousWithinAt_const (b := z.1)).congr_of_eventuallyEq hleft
                      (empiricalFlow_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                        hs₀_low hs₀_high hS_high hγ z.1 z.2)
                · push Not at hτ0
                  have hnhds : (fun s : ℝ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                      hs₀_low hs₀_high hS_high hγ z.1 z.2 s) =ᶠ[𝓝 τ] fun _ ↦ z.1 := by
                    filter_upwards [Iio_mem_nhds hτ0] with s (hs : s < 0)
                    exact empiricalFlow_neg hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                      hs₀_low hs₀_high hS_high hγ z.1 z.2 hs
                  exact Filter.EventuallyEq.continuousAt hnhds
              · have heq : (fun τ : ℝ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                    hs₀_low hs₀_high hS_high hγ z.1 z.2 τ) = fun _ ↦ z.1 := by
                  ext τ; exact empiricalFlow_of_not_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                    hs₀_low hs₀_high hS_high hγ z.1 z.2 hz τ
                rw [heq]; exact continuous_const
            exact hcont_z.measurable.comp measurable_snd
        let U_s : Set ((PhasePt × PhasePt) × ℝ) :=
          {p | 0 ≤ p.2 ∧ 0 < p.1.2.1 ∧ p.1.2.2 ∈ ThetaSet sₘ Rₘ γM}
        have hUs_meas : MeasurableSet U_s := by
          have h1 : MeasurableSet {p : (PhasePt × PhasePt) × ℝ | 0 ≤ p.2} :=
            (isClosed_Ici.preimage continuous_snd).measurableSet
          have h2 : MeasurableSet {p : (PhasePt × PhasePt) × ℝ | 0 < p.1.2.1} :=
            (isOpen_lt continuous_const (continuous_fst.comp
              (continuous_snd.comp continuous_fst))).measurableSet
          have h3 : MeasurableSet {p : (PhasePt × PhasePt) × ℝ |
              p.1.2.2 ∈ ThetaSet sₘ Rₘ γM} := by
            rw [show {p : (PhasePt × PhasePt) × ℝ | p.1.2.2 ∈ ThetaSet sₘ Rₘ γM} =
              (fun p : (PhasePt × PhasePt) × ℝ ↦ p.1.2.2) ⁻¹'
                (univ ×ˢ (Icc sₘ (sₘ * Real.exp Rₘ) ×ˢ Icc 0 γM)) by
              ext p; simp [ThetaSet_def]]
            exact (isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
              (measurable_snd.comp (measurable_snd.comp measurable_fst))
          have hUs_eq : U_s =
              {p : (PhasePt × PhasePt) × ℝ | 0 ≤ p.2} ∩
              {p : (PhasePt × PhasePt) × ℝ | 0 < p.1.2.1} ∩
              {p : (PhasePt × PhasePt) × ℝ | p.1.2.2 ∈ ThetaSet sₘ Rₘ γM} := by
            ext p; simp [U_s, and_assoc]
          rw [hUs_eq]
          exact (h1.inter h2).inter h3
        have hcont_Us : ContinuousOn (fun p : (PhasePt × PhasePt) × ℝ ↦
            s_inf p.2 p.1.2.1 p.1.2.2) U_s := by
          have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.1
          exact h1.comp
            (continuous_snd.prodMk
              ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_fst)))).continuousOn
            fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩
        let g_sinf : (PhasePt × PhasePt) × ℝ → ℝ :=
          U_s.piecewise (fun p : (PhasePt × PhasePt) × ℝ ↦ s_inf p.2 p.1.2.1 p.1.2.2)
            (fun p ↦ p.1.2.1)
        have hg_sinf_meas : Measurable g_sinf :=
          hcont_Us.measurable_piecewise
            (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn hUs_meas
        have hae_eq : (Function.uncurry fun (w : PhasePt × PhasePt) (τ : ℝ) ↦
            |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) =ᶠ[
            ae (π₀.prod ν_u)] fun p ↦ |g_emp p - g_sinf p| := by
          have hfst := MeasureTheory.QuasiMeasurePreserving.ae
            (Measure.quasiMeasurePreserving_fst (μ := π₀) (ν := ν_u)) hae_w1_fin
          filter_upwards [hfst] with p ⟨i, hi⟩
          dsimp [Function.uncurry, g_emp, g_sinf]
          have hsinf_p : U_s.piecewise (fun q : (PhasePt × PhasePt) × ℝ ↦
              s_inf q.2 q.1.2.1 q.1.2.2) (fun q ↦ q.1.2.1) p = s_inf p.2 p.1.2.1 p.1.2.2 := by
            by_cases hp : p ∈ U_s
            · simp [Set.piecewise, hp]
            · simp only [Set.piecewise, hp, ↓reduceIte]
              exact ((existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
                hμ₀_int).choose_spec.1.2.2.2.2.2 p.2 p.1.2.1 p.1.2.2 fun h ↦
                hp ⟨h.1, h.2.1, h.2.2⟩).symm
          have hp1_mem : p.1.1 ∈ S_init := by
            rw [hi]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hemp_p : ∑ z ∈ S_init,
              ({w : PhasePt × PhasePt | w.1 = z}.indicator (fun _ ↦ (1 : ℝ)) p.1) *
              empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ z.1 z.2 p.2 =
              empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ p.1.1.1 p.1.1.2 p.2 := by
            rw [Finset.sum_eq_single p.1.1]
            · simp
            · intro z _ hzp
              have hne : p.1.1 ≠ z := hzp.symm
              simp [hne]
            · intro hmem; exact absurd hp1_mem hmem
          rw [hsinf_p, hemp_p]
        have hg_diff_meas : AEStronglyMeasurable (fun p : (PhasePt × PhasePt) × ℝ ↦
            |g_emp p - g_sinf p|) (π₀.prod ν_u) := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            (hg_emp_meas.sub hg_sinf_meas).norm.aestronglyMeasurable
        exact hg_diff_meas.congr hae_eq.symm
      · have hfst1 := MeasureTheory.QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst (μ := π₀) (ν := ν_u)) hae_w1
        have hfst2 := MeasureTheory.QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst (μ := π₀) (ν := ν_u)) hae_w2
        have hsnd := MeasureTheory.QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd (μ := π₀) (ν := ν_u))
          (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hfst1, hfst2, hsnd] with p hw1 hw2 hp2
        dsimp [Function.uncurry]
        rw [abs_abs]
        have hb1 := empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ p.1.1.1 p.1.1.2
          hw1.1 hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2 hp2.1.le
        have hb1_le : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ p.1.1.1 p.1.1.2 p.2 ≤ sₘ * Real.exp (7 * Rₘ) := by
          refine hb1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsₘ.le)
          have hfrac : (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) ≤ 7 := by
            rw [div_le_iff₀ h2N3]; linarith
          nlinarith [hRₘ]
        have hw2_θ : p.1.2.2 ∈ ThetaSet sₘ Rₘ γM := by
          simp only [mem_thetaSet_iff]
          exact ⟨⟨(hw2.1.trans hw2.2.2.1).le, hw2.2.2.2.1.le⟩,
            hw2.2.2.2.2.1.le, hw2.2.2.2.2.2⟩
        obtain ⟨hb2_lo, hb2_hi⟩ := meanFieldFlow_mem_Ioo (μ₀ := μ₀) hsₘ hRₘ hσᵣ hγM hsupp_Ioo
          hμ₀_int hp2.1.le hw2.1 hw2_θ hw2.2.2.1
        have hp1 : 0 ≤ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ p.1.1.1 p.1.1.2 p.2 :=
          (mul_pos hsₘ (Real.exp_pos _)).le.trans hb1.1
        have hp2_nn : 0 ≤ s_inf p.2 p.1.2.1 p.1.2.2 := (hsₘ.trans hb2_lo).le
        calc |_ - _| ≤ |_| + |_| := abs_sub _ _
          _ ≤ sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ := by
              rw [abs_of_nonneg hp1, abs_of_nonneg hp2_nn]
              linarith [hb2_hi.le.trans hw2.2.2.2.1.le]
    have hint_int_gap : Integrable (fun w : PhasePt × PhasePt ↦
        ∫ τ in (0 : ℝ)..u,
          |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) π₀ := by
      have h1 := h_joint_int.integral_prod_left
      refine h1.congr (Eventually.of_forall fun w ↦ ?_)
      dsimp [Function.uncurry, ν_u]
      rw [intervalIntegral.integral_of_le hu]
    -- Integrate `hae_pt` over `π₀`
    have hsp_u_eq : (fun w : PhasePt × PhasePt ↦
        ∫ _τ in (0 : ℝ)..u,
          ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) =
        fun w ↦ u * ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀ := by
      ext w
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hsp_u : Integrable (fun w : PhasePt × PhasePt ↦
        ∫ _τ in (0 : ℝ)..u,
          ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) π₀ := by
      rw [hsp_u_eq]
      exact hint_sp_inner.const_mul u
    have h_int_rhs : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
            (∫ _τ in (0 : ℝ)..u,
              ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) +
          dobrushinAlphaS sₘ s₀Max * |w.1.2.2.1 - w.2.2.2.1| +
          dobrushinAlphaGamma sₘ Rₘ s₀Max * u * |w.1.2.2.2 - w.2.2.2.2| +
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
            (∫ τ in (0 : ℝ)..u,
              |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) +
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) *
            ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) π₀ := by
      exact ((((((((integrable_const _).add hint_A_term).add (integrable_const _)).add
        (hint_s_diff.const_mul _)).add (hsp_u.const_mul _)).add
        (hint_S_diff.const_mul _)).add (hint_gamma_diff.const_mul _)).add
        (hint_int_gap.const_mul _)).add (integrable_const _)
    have h_mono := integral_mono_ae (hint_emp.sub hint_sinf).abs h_int_rhs hae_pt
    -- Split the RHS integral linearly
    have hi1 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1)) π₀ := (integrable_const _).add hint_A_term
    have hi2 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1)) π₀ :=
      hi1.add (integrable_const _)
    have hi3 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1|) π₀ :=
      hi2.add (hint_s_diff.const_mul _)
    have hi4 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
            (∫ _τ in (0 : ℝ)..u,
              ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀)) π₀ :=
      hi3.add (hsp_u.const_mul _)
    have hi5 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
            (∫ _τ in (0 : ℝ)..u,
              ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) +
          dobrushinAlphaS sₘ s₀Max * |w.1.2.2.1 - w.2.2.2.1|) π₀ :=
      hi4.add (hint_S_diff.const_mul _)
    have hi6 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
            (∫ _τ in (0 : ℝ)..u,
              ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) +
          dobrushinAlphaS sₘ s₀Max * |w.1.2.2.1 - w.2.2.2.1| +
          dobrushinAlphaGamma sₘ Rₘ s₀Max * u * |w.1.2.2.2 - w.2.2.2.2|) π₀ :=
      hi5.add (hint_gamma_diff.const_mul _)
    have hi7 : Integrable (fun w : PhasePt × PhasePt ↦
        (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1) +
          u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) +
          Real.exp (2 * Rₘ) * |w.1.1 - w.2.1| +
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
            (∫ _τ in (0 : ℝ)..u,
              ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) +
          dobrushinAlphaS sₘ s₀Max * |w.1.2.2.1 - w.2.2.2.1| +
          dobrushinAlphaGamma sₘ Rₘ s₀Max * u * |w.1.2.2.2 - w.2.2.2.2| +
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
            (∫ τ in (0 : ℝ)..u,
              |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|)) π₀ :=
      hi6.add (hint_int_gap.const_mul _)
    rw [integral_add hi7 (integrable_const _),
      integral_add hi6 (hint_int_gap.const_mul _),
      integral_add hi5 (hint_gamma_diff.const_mul _),
      integral_add hi4 (hint_S_diff.const_mul _),
      integral_add hi3 (hsp_u.const_mul _),
      integral_add hi2 (hint_s_diff.const_mul _),
      integral_add hi1 (integrable_const _),
      integral_add (integrable_const _) hint_A_term,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h_mono
    -- Evaluate `A(μ̂_N(0))` via `hπ₀.integral_comp_fst`
    have hA_eval : ∫ w : PhasePt × PhasePt,
        u * ((1 / (2 * Rₘ)) *
          (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
            Real.log (w.1.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
          ((N : ℝ) - 1) ∂π₀ =
        u * ((1 / (2 * Rₘ)) * ∫ z : PhasePt,
          (z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
            Real.log (z.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ)) ∂μ_emp0) /
          ((N : ℝ) - 1) := by
      have hfst := hπ₀.integral_comp_fst (h_emp0_int (fun z : PhasePt ↦
        z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
          Real.log (z.2.2.1 / sₘ) +
        s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ))).aestronglyMeasurable
      have hrew : (fun w : PhasePt × PhasePt ↦
          u * ((1 / (2 * Rₘ)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ))) /
            ((N : ℝ) - 1)) =
          fun w ↦ (u * (1 / (2 * Rₘ)) / ((N : ℝ) - 1)) *
            (w.1.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (w.1.1 / sₘ) *
              Real.log (w.1.2.2.1 / sₘ) +
            s₀Max * Real.exp (2 * Rₘ) * Rₘ * w.1.2.2.2 * Real.log (w.1.2.2.1 / sₘ)) := by
        ext w; ring
      rw [hrew, MeasureTheory.integral_const_mul, hfst]
      ring
    -- Swap `∫ w, ∫ τ in 0..u` via Fubini (`MeasureTheory.integral_integral_swap`)
    have h_fubini : ∫ w : PhasePt × PhasePt,
        (∫ τ in (0 : ℝ)..u,
          |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) ∂π₀ =
        ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by
      simp_rw [intervalIntegral.integral_of_le hu]
      exact MeasureTheory.integral_integral_swap h_joint_int
    -- Spatial bound
    have h_sp_eval : (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
        ∫ w : PhasePt × PhasePt,
          (∫ _τ in (0 : ℝ)..u,
            ∫ w', |‖w.1.2.1 - w'.1.2.1‖ ^ 2 - ‖w.2.2.1 - w'.2.2.1‖ ^ 2| ∂π₀) ∂π₀ ≤
        3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
          (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
          ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) *
          Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) * u := by
      rw [hsp_u_eq, MeasureTheory.integral_const_mul]
      have hsp := integral_spatial_sq_diff_le hRₘ hσₓ hs₀Max_pos hγM
        (h_emp0_int _) hμ₀x_sq hπ₀
      calc (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) * (u * _)
          = u * ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) * _) := by ring
        _ ≤ u * (3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
              (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
              ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) *
              Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀)) :=
            mul_le_mul_of_nonneg_left hsp hu
        _ = 3 * dobrushinFunctionalB Rₘ σₓ s₀Max γM
              (μ_emp0.map (fun z : PhasePt ↦ z.2.1))
              ((μ₀ : Measure PhasePt).map (fun z : PhasePt ↦ z.2.1)) *
              Real.sqrt (∫ w, ‖w.1.2.1 - w.2.2.1‖ ^ 2 ∂π₀) * u := by ring
    -- Combine the two `∫ τ in 0..u, coupledFlowGap` coefficients into `βN`
    have h_beta_le :
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) +
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) ≤
        βN := by
      have hsmin_pos := empiricalMinSize_pos (N := N) sₘ Rₘ hsₘ
      have hsmin_le := empiricalMinSize_le hN hsₘ hRₘ
      have h1 : (2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ) ≤
          (2 * σᵣ + 2 * Rₘ) / (2 * Rₘ * empiricalMinSize N sₘ Rₘ * σᵣ) := by
        have h2Rσ : 0 < 2 * Rₘ * σᵣ := by positivity
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
        nlinarith
      have h2 : ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) ≤
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) *
            ((2 * σᵣ + 2 * Rₘ) / (2 * Rₘ * empiricalMinSize N sₘ Rₘ * σᵣ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have heq_beta :
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) +
          ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) *
            ((2 * σᵣ + 2 * Rₘ) / (2 * Rₘ * empiricalMinSize N sₘ Rₘ * σᵣ))) = βN := by
        dsimp only [βN]; rw [dobrushinBetaN_def]
        field_simp [hsmin_pos.ne', hσᵣ.ne', hRₘ.ne']
        ring
      linarith
    have h_int_gap_nn : 0 ≤ ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_inf π₀ τ :=
      intervalIntegral.integral_nonneg hu fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    rw [hA_eval, h_fubini] at h_mono
    have h_A_comb :
        u * ((1 / (2 * Rₘ)) * ∫ z : PhasePt,
          (z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) *
            Real.log (z.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ)) ∂μ_emp0) /
          ((N : ℝ) - 1) +
        u * (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / ((N : ℝ) - 1) =
        (dobrushinFunctionalA sₘ Rₘ s₀Max γM μ_emp0 / ((N : ℝ) - 1)) * u := by
      rw [dobrushinFunctionalA_def]
      ring
    have h_beta_term :
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
          (∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) +
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) *
          (∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) ≤
        βN * ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by
      calc _ = (((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) +
              ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)))) *
              ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by ring
        _ ≤ βN * ∫ τ in (0 : ℝ)..u, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ s_inf π₀ τ :=
            mul_le_mul_of_nonneg_right h_beta_le h_int_gap_nn
    have h_gamma_comm :
        dobrushinAlphaGamma sₘ Rₘ s₀Max * u * ∫ w : PhasePt × PhasePt, |w.1.2.2.2 - w.2.2.2.2| ∂π₀ =
        (dobrushinAlphaGamma sₘ Rₘ s₀Max *
          ∫ w : PhasePt × PhasePt, |w.1.2.2.2 - w.2.2.2.2| ∂π₀) * u := by ring
    dsimp only [Pi.sub_apply] at h_mono
    change coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_inf π₀ u ≤ _ at h_mono
    dsimp only [C₀, C₁]
    linarith [h_mono, h_sp_eval, h_A_comb, h_beta_term, h_gamma_comm]
  have hβN_pos : 0 < βN := dobrushinBetaN_pos hsₘ hRₘ hσᵣ hs₀Max_pos hγM
  exact gronwall_integral_linear_bound hD_cont hβN_pos hD_ineq ht


end

end Papers.arxiv_2207_01748
