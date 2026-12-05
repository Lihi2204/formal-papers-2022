module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.BoundaryTrace

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinearity Estimates, Bounded Projections, and Energy Lower Bound (Lemma 4.1)

This module establishes the nonlinearity consequences of `\eqref{2:1}`–`\eqref{2:2}`, constructs the
bounded linear coordinate projections on `ℋ` and the `q`-multiplier operator on `L²(0, 1)`, and
proves Lemma 4.1 (`\label{L:4:1}`, `\eqref{4:1}`) together with `half_coupled_energy_le`.

## Main declarations

* `nonlinearity_zero_eq_zero`, `integral_nonlinearity_mul_le`,
  `integral_nonlinearity_mul_ux_le`: pointwise and `H¹₀` estimates from `\eqref{2:1}`–`\eqref{2:2}`.
* `projU`, `projV`, `projPhi`, `projPsi`, `projZ`, `h10ValCLM`, `h10DerivCLM`, `mulQL2`:
  continuous linear coordinate and multiplier operators.
* `energy_le_delta0_mul_modified`: Lemma 4.1 (`\label{L:4:1}`, `\eqref{4:1}`).
* `half_coupled_energy_le`: coercive lower bound on `porousElasticEnergy` splitting out
  `(b / √ξ · u_x + √ξ · φ)²`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 4:
  Lemma 4.1 `\label{L:4:1}` (`\eqref{4:1}`).

## Formalization Notes

* Lemma 4.1 holds unconditionally given `\eqref{2:1}`–`\eqref{2:2}`; `\eqref{4:6a}` requires the
  `H¹₀` norm bound `‖φ_x‖ ≤ R₀` supplied along solutions by the initial energy, and `\eqref{4:18}`
  requires the corresponding `‖φ_x‖^{2θ}` growth factor restored in
  `integral_nonlinearity_mul_ux_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalELB :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareELB :
    IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

/-! ### Section 1: Nonlinearity estimates from `\eqref{2:1}` and `\eqref{2:2}` -/

/-- Under `\eqref{2:2}`, `f(x) ≥ 0` for `x > 0`. -/
theorem nonlinearity_nonneg_of_pos {f : ℝ → ℝ} (hf_pot : NonlinearityPotential f)
    {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  have h := (nonlinearityPotential_iff f).mp hf_pot x
  have hmul : 0 ≤ f x * x := h.1.trans h.2
  exact nonneg_of_mul_nonneg_left hmul hx

/-- Under `\eqref{2:2}`, `f(x) ≤ 0` for `x < 0`. -/
theorem nonlinearity_nonpos_of_neg {f : ℝ → ℝ} (hf_pot : NonlinearityPotential f)
    {x : ℝ} (hx : x < 0) : f x ≤ 0 := by
  have h := (nonlinearityPotential_iff f).mp hf_pot x
  have hmul : 0 ≤ (-f x) * (-x) := by
    have : (-f x) * (-x) = f x * x := by ring
    rw [this]
    exact h.1.trans h.2
  have hneg : 0 ≤ -f x := nonneg_of_mul_nonneg_left hmul (neg_pos.mpr hx)
  linarith

/-- Under `\eqref{2:1}` and `\eqref{2:2}`, `f(0) = 0`. -/
theorem nonlinearity_zero_eq_zero {f : ℝ → ℝ} {k₀ θ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) : f 0 = 0 := by
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  have hge : 0 ≤ f 0 := by
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonlinearity_nonneg_of_pos hf_pot hx
  have hle : f 0 ≤ 0 := by
    have ht : Tendsto f (𝓝[<] 0) (𝓝 (f 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonlinearity_nonpos_of_neg hf_pot hx
  exact le_antisymm hle hge

/-- Under `\eqref{2:1}` and `\eqref{2:2}`, `|f(x)| ≤ k₀ |x|^θ |x|` for all `x ∈ ℝ`. -/
theorem abs_nonlinearity_le_k0_rpow {f : ℝ → ℝ} {k₀ θ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) (x : ℝ) :
    |f x| ≤ k₀ * |x| ^ θ * |x| := by
  obtain ⟨_, hθ, hlip⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  have hf0 : f 0 = 0 := nonlinearity_zero_eq_zero hf hf_pot
  have h := hlip x 0
  rw [hf0, sub_zero, abs_zero, Real.zero_rpow hθ.ne', add_zero, sub_zero] at h
  exact h

/-- `L²` nonlinear pairing bound `\eqref{4:6a}` with Poincaré constant `c_p = 1`:
for `‖φ_x‖_{L²} ≤ R₀`, `∫₀¹ f(φ) φ dx ≤ (k₀ R₀^θ) ∫₀¹ φ_x² dx`. -/
theorem integral_nonlinearity_mul_le {f : ℝ → ℝ} {k₀ θ R₀ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    (hR₀ : 0 ≤ R₀) {φ : H10Space} (hφ : ‖h10Deriv φ‖ ≤ R₀) :
    ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x ≤
      (k₀ * R₀ ^ θ) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
  obtain ⟨hk₀, hθ, _⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  have hintL : Integrable (fun x => f (h10Val φ x) * h10Val φ x) unitIntervalMeasure :=
    (memLp_compH10 hcont φ).integrable_mul (Lp.memLp (h10Val φ))
  have hint_sq : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
  have hintR : Integrable (fun x => (k₀ * R₀ ^ θ) * (h10Val φ x) ^ 2) unitIntervalMeasure :=
    hint_sq.const_mul _
  have hae : (fun x => f (h10Val φ x) * h10Val φ x) ≤ᵐ[unitIntervalMeasure]
      fun x => (k₀ * R₀ ^ θ) * (h10Val φ x) ^ 2 := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    have hxR : |h10Val φ x| ≤ R₀ := hx.trans hφ
    have hrpow : |h10Val φ x| ^ θ ≤ R₀ ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _) hxR hθ.le
    have habs : |f (h10Val φ x)| ≤ k₀ * R₀ ^ θ * |h10Val φ x| := by
      calc |f (h10Val φ x)| ≤ k₀ * |h10Val φ x| ^ θ * |h10Val φ x| :=
            abs_nonlinearity_le_k0_rpow hf hf_pot _
        _ ≤ k₀ * R₀ ^ θ * |h10Val φ x| := by gcongr
    calc f (h10Val φ x) * h10Val φ x ≤ |f (h10Val φ x) * h10Val φ x| := le_abs_self _
      _ = |f (h10Val φ x)| * |h10Val φ x| := abs_mul _ _
      _ ≤ (k₀ * R₀ ^ θ * |h10Val φ x|) * |h10Val φ x| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = (k₀ * R₀ ^ θ) * |h10Val φ x| ^ 2 := by ring
      _ = (k₀ * R₀ ^ θ) * (h10Val φ x) ^ 2 := by rw [sq_abs]
  have h1 : ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x ≤
      (k₀ * R₀ ^ θ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    change ∫ x, _ ∂unitIntervalMeasure ≤ (k₀ * R₀ ^ θ) * ∫ x, _ ∂unitIntervalMeasure
    rw [← integral_const_mul]
    exact integral_mono_ae hintL hintR hae
  have h2 : (k₀ * R₀ ^ θ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 ≤
      (k₀ * R₀ ^ θ) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 :=
    mul_le_mul_of_nonneg_left (poincare_h10_sq φ) (by positivity)
  exact h1.trans h2

/-- Repaired cross-term nonlinearity bound `\eqref{4:18}` for Lemma 4.4:
when `‖φ_x‖_{L²} ≤ R₀`,
`-(b / √ξ) ∫₀¹ f(φ) u_x dx ≤ (√ξ / 8) ∫₀¹ ((b / √ξ) u_x + √ξ φ)² dx +`
`(ξ² / (12 √ξ) + 6 (k₀ R₀^θ)² / √ξ) ∫₀¹ φ_x² dx`. -/
theorem integral_nonlinearity_mul_ux_le {f : ℝ → ℝ} {k₀ θ R₀ ξ b : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    (hR₀ : 0 ≤ R₀) (hξ : 0 < ξ) (hb : b ≠ 0) (u φ : H10Space) (hφ : ‖h10Deriv φ‖ ≤ R₀) :
    -(b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) ≤
      (Real.sqrt ξ / 8) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (ξ ^ 2 / (12 * Real.sqrt ξ) + 6 * (k₀ * R₀ ^ θ) ^ 2 / Real.sqrt ξ) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
  obtain ⟨hk₀, hθ, _⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  set K : ℝ := k₀ * R₀ ^ θ
  have hK : 0 ≤ K := by positivity
  set α : ℝ := b ^ 2 / (24 * Real.sqrt ξ)
  have hα : 0 < α := by positivity
  have hsξ_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
  have hsξ_ne : Real.sqrt ξ ≠ 0 := hsξ_pos.ne'
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hint_prod : Integrable (fun x => f (h10Val φ x) * h10Deriv u x) unitIntervalMeasure :=
    (memLp_compH10 hcont φ).integrable_mul (Lp.memLp (h10Deriv u))
  have hint_ux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
  have hint_phi : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
  have hae :
      (fun x => -(b / Real.sqrt ξ) * (f (h10Val φ x) * h10Deriv u x)) ≤ᵐ[unitIntervalMeasure]
      fun x => α * (h10Deriv u x) ^ 2 + (6 * K ^ 2 / Real.sqrt ξ) * (h10Val φ x) ^ 2 := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    have hxR : |h10Val φ x| ≤ R₀ := hx.trans hφ
    have hrpow : |h10Val φ x| ^ θ ≤ R₀ ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _) hxR hθ.le
    have hf_le : |f (h10Val φ x)| ≤ K * |h10Val φ x| := by
      calc |f (h10Val φ x)| ≤ k₀ * |h10Val φ x| ^ θ * |h10Val φ x| :=
            abs_nonlinearity_le_k0_rpow hf hf_pot _
        _ ≤ K * |h10Val φ x| := by dsimp only [K]; gcongr
    have hcoeff : b ^ 2 * K ^ 2 / (4 * ξ * α) = 6 * K ^ 2 / Real.sqrt ξ := by
      dsimp only [α]
      field_simp [hb, hξ.ne', hsξ_ne, hsq]
      rw [hsq]
      ring
    have hsq_nonneg :
        0 ≤ (Real.sqrt α * |h10Deriv u x| -
          |b / Real.sqrt ξ| * K * |h10Val φ x| / (2 * Real.sqrt α)) ^ 2 := sq_nonneg _
    have hyoung :
        |b / Real.sqrt ξ| * K * |h10Val φ x| * |h10Deriv u x| ≤
          α * (h10Deriv u x) ^ 2 + (6 * K ^ 2 / Real.sqrt ξ) * (h10Val φ x) ^ 2 := by
      have hsa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hsa_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hexpand :
          |b / Real.sqrt ξ| * K * |h10Val φ x| * |h10Deriv u x| ≤
            Real.sqrt α ^ 2 * |h10Deriv u x| ^ 2 +
              (|b / Real.sqrt ξ| * K * |h10Val φ x|) ^ 2 / (4 * Real.sqrt α ^ 2) := by
        nlinarith [hsq_nonneg, show 2 * (Real.sqrt α * |h10Deriv u x|) *
            (|b / Real.sqrt ξ| * K * |h10Val φ x| / (2 * Real.sqrt α)) =
            |b / Real.sqrt ξ| * K * |h10Val φ x| * |h10Deriv u x| by
              field_simp [hsa_ne],
          show (|b / Real.sqrt ξ| * K * |h10Val φ x| / (2 * Real.sqrt α)) ^ 2 =
            (|b / Real.sqrt ξ| * K * |h10Val φ x|) ^ 2 / (4 * Real.sqrt α ^ 2) by ring]
      rw [hsa, sq_abs, mul_pow, mul_pow, abs_div, div_pow, sq_abs b, sq_abs (Real.sqrt ξ), hsq,
        sq_abs (h10Val φ x)] at hexpand
      have hdiv : |b / Real.sqrt ξ| = |b| / |Real.sqrt ξ| := abs_div _ _
      calc |b / Real.sqrt ξ| * K * |h10Val φ x| * |h10Deriv u x|
          = (|b| / |Real.sqrt ξ|) * K * |h10Val φ x| * |h10Deriv u x| := by rw [hdiv]
        _ ≤ α * (h10Deriv u x) ^ 2 +
              b ^ 2 / ξ * K ^ 2 * (h10Val φ x) ^ 2 / (4 * α) := hexpand
        _ = α * (h10Deriv u x) ^ 2 + (b ^ 2 * K ^ 2 / (4 * ξ * α)) * (h10Val φ x) ^ 2 := by
              ring
        _ = α * (h10Deriv u x) ^ 2 + (6 * K ^ 2 / Real.sqrt ξ) * (h10Val φ x) ^ 2 := by
              rw [hcoeff]
    calc -(b / Real.sqrt ξ) * (f (h10Val φ x) * h10Deriv u x)
        ≤ |-(b / Real.sqrt ξ) * (f (h10Val φ x) * h10Deriv u x)| := le_abs_self _
      _ = |b / Real.sqrt ξ| * |f (h10Val φ x)| * |h10Deriv u x| := by
            rw [abs_mul, abs_mul, abs_neg]; ring
      _ ≤ |b / Real.sqrt ξ| * (K * |h10Val φ x|) * |h10Deriv u x| := by
            gcongr
      _ = |b / Real.sqrt ξ| * K * |h10Val φ x| * |h10Deriv u x| := by ring
      _ ≤ α * (h10Deriv u x) ^ 2 + (6 * K ^ 2 / Real.sqrt ξ) * (h10Val φ x) ^ 2 := hyoung
  have hint_mono :
      -(b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) ≤
        α * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
          (6 * K ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := by
    change -(b / Real.sqrt ξ) * (∫ x, _ ∂unitIntervalMeasure) ≤
      α * (∫ x, _ ∂unitIntervalMeasure) + (6 * K ^ 2 / Real.sqrt ξ) * (∫ x, _ ∂unitIntervalMeasure)
    rw [← integral_const_mul, ← integral_const_mul α,
      ← integral_const_mul (6 * K ^ 2 / Real.sqrt ξ),
      ← integral_add (hint_ux.const_mul α) (hint_phi.const_mul _)]
    exact integral_mono_ae (hint_prod.const_mul _)
      ((hint_ux.const_mul α).add (hint_phi.const_mul _)) hae
  have hux := ux_sq_le_coupled_and_phix_sq hξ hb u φ
  have hpoin := poincare_h10_sq φ
  have hc1 : α * (3 * ξ / b ^ 2) = Real.sqrt ξ / 8 := by
    dsimp only [α]
    field_simp [hb, hsξ_ne]
    rw [hsq]
    ring
  have hc2 : α * (2 * ξ ^ 2 / b ^ 2) = ξ ^ 2 / (12 * Real.sqrt ξ) := by
    dsimp only [α]
    field_simp [hb, hsξ_ne]
    ring
  calc -(b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x)
      ≤ α * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
          (6 * K ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := hint_mono
    _ ≤ α * ((3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
            (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) +
          (6 * K ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
        have ht1 := mul_le_mul_of_nonneg_left hux hα.le
        have ht2 := mul_le_mul_of_nonneg_left hpoin (show 0 ≤ 6 * K ^ 2 / Real.sqrt ξ by positivity)
        exact add_le_add ht1 ht2
    _ = (Real.sqrt ξ / 8) *
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (ξ ^ 2 / (12 * Real.sqrt ξ) + 6 * (k₀ * R₀ ^ θ) ^ 2 / Real.sqrt ξ) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2]
        dsimp only [K]
        ring

/-! ### Section 2: Bounded coordinate projections and `L²` multiplier operators -/

/-- Lower coercivity constant `c₁ > 0` for `energyNormSq`. -/
private def energyCoercivityConst (ρ μ J δ ξ b η : ℝ)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : 0 < J) (hδ : 0 < δ) (hξ : 0 < ξ) (hη : 0 < η)
    (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) : ℝ :=
  Classical.choose (exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound)

private lemma energyCoercivityConst_pos (ρ μ J δ ξ b η : ℝ)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : 0 < J) (hδ : 0 < δ) (hξ : 0 < ξ) (hη : 0 < η)
    (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) :
    0 < energyCoercivityConst ρ μ J δ ξ b η hρ hμ hJ hδ hξ hη hb hb_bound :=
  (Classical.choose_spec
    (exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound)).choose_spec.1

private lemma energyCoercivityConst_le (ρ μ J δ ξ b η : ℝ)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : 0 < J) (hδ : 0 < δ) (hξ : 0 < ξ) (hη : 0 < η)
    (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) (U : PhaseState) :
    energyCoercivityConst ρ μ J δ ξ b η hρ hμ hJ hδ hξ hη hb hb_bound *
      (‖U.1‖ ^ 2 + ‖U.2.1‖ ^ 2 + ‖U.2.2.1‖ ^ 2 + ‖U.2.2.2.1‖ ^ 2 + ‖U.2.2.2.2‖ ^ 2) ≤
      energyNormSq ρ μ J δ ξ b η U :=
  ((Classical.choose_spec
    (exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound)).choose_spec.2.2 U).1

/-- Bounded linear projection from `EnergySpace` onto the first component `u ∈ H¹₀(0, 1)`. -/
def projU (ρ μ J δ ξ b η : ℝ)
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    EnergySpace ρ μ J δ ξ b η →L[ℝ] H10Space :=
  let c₁ := energyCoercivityConst ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out
  LinearMap.mkContinuous
    { toFun := fun W => W.toState.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (1 / Real.sqrt c₁) fun W => by
      have hc₁ := energyCoercivityConst_pos ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out
      have h1 := energyCoercivityConst_le ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out W.toState
      rw [← EnergySpace.norm_sq_eq] at h1
      have h2 : c₁ * ‖W.toState.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W.toState.2.1‖, sq_nonneg ‖W.toState.2.2.1‖,
          sq_nonneg ‖W.toState.2.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
      have h3 : (Real.sqrt c₁ * ‖W.toState.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
      have h4 : Real.sqrt c₁ * ‖W.toState.1‖ ≤ ‖W‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4

/-- Bounded linear projection from `EnergySpace` onto `v ∈ L²(0, 1)`. -/
def projV (ρ μ J δ ξ b η : ℝ)
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    EnergySpace ρ μ J δ ξ b η →L[ℝ] L2Space :=
  let c₁ := energyCoercivityConst ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out
  LinearMap.mkContinuous
    { toFun := fun W => W.toState.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (1 / Real.sqrt c₁) fun W => by
      have hc₁ := energyCoercivityConst_pos ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out
      have h1 := energyCoercivityConst_le ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out W.toState
      rw [← EnergySpace.norm_sq_eq] at h1
      have h2 : c₁ * ‖W.toState.2.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.2.1‖,
          sq_nonneg ‖W.toState.2.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
      have h3 : (Real.sqrt c₁ * ‖W.toState.2.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
      have h4 : Real.sqrt c₁ * ‖W.toState.2.1‖ ≤ ‖W‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4

/-- Bounded linear projection from `EnergySpace` onto `φ ∈ H¹₀(0, 1)`. -/
def projPhi (ρ μ J δ ξ b η : ℝ)
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    EnergySpace ρ μ J δ ξ b η →L[ℝ] H10Space :=
  let c₁ := energyCoercivityConst ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out
  LinearMap.mkContinuous
    { toFun := fun W => W.toState.2.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (1 / Real.sqrt c₁) fun W => by
      have hc₁ := energyCoercivityConst_pos ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out
      have h1 := energyCoercivityConst_le ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out W.toState
      rw [← EnergySpace.norm_sq_eq] at h1
      have h2 : c₁ * ‖W.toState.2.2.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.1‖,
          sq_nonneg ‖W.toState.2.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
      have h3 : (Real.sqrt c₁ * ‖W.toState.2.2.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
      have h4 : Real.sqrt c₁ * ‖W.toState.2.2.1‖ ≤ ‖W‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4

/-- Bounded linear projection from `EnergySpace` onto `ψ ∈ L²(0, 1)`. -/
def projPsi (ρ μ J δ ξ b η : ℝ)
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    EnergySpace ρ μ J δ ξ b η →L[ℝ] L2Space :=
  let c₁ := energyCoercivityConst ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out
  LinearMap.mkContinuous
    { toFun := fun W => W.toState.2.2.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (1 / Real.sqrt c₁) fun W => by
      have hc₁ := energyCoercivityConst_pos ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out
      have h1 := energyCoercivityConst_le ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out W.toState
      rw [← EnergySpace.norm_sq_eq] at h1
      have h2 : c₁ * ‖W.toState.2.2.2.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.1‖,
          sq_nonneg ‖W.toState.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
      have h3 : (Real.sqrt c₁ * ‖W.toState.2.2.2.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
      have h4 : Real.sqrt c₁ * ‖W.toState.2.2.2.1‖ ≤ ‖W‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4

/-- Bounded linear projection from `EnergySpace` onto `z ∈ L²((0, 1)²)`. -/
def projZ (ρ μ J δ ξ b η : ℝ)
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    EnergySpace ρ μ J δ ξ b η →L[ℝ] L2SquareSpace :=
  let c₁ := energyCoercivityConst ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
    Fact.out Fact.out Fact.out Fact.out
  LinearMap.mkContinuous
    { toFun := fun W => W.toState.2.2.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (1 / Real.sqrt c₁) fun W => by
      have hc₁ := energyCoercivityConst_pos ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out
      have h1 := energyCoercivityConst_le ρ μ J δ ξ b η Fact.out Fact.out Fact.out Fact.out
        Fact.out Fact.out Fact.out Fact.out W.toState
      rw [← EnergySpace.norm_sq_eq] at h1
      have h2 : c₁ * ‖W.toState.2.2.2.2‖ ^ 2 ≤ ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.1‖,
          sq_nonneg ‖W.toState.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.1‖]
      have h3 : (Real.sqrt c₁ * ‖W.toState.2.2.2.2‖) ^ 2 ≤ ‖W‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
      have h4 : Real.sqrt c₁ * ‖W.toState.2.2.2.2‖ ≤ ‖W‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4

@[simp]
theorem projU_apply {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (W : EnergySpace ρ μ J δ ξ b η) : projU ρ μ J δ ξ b η W = W.toState.1 := by
  rw [projU]
  rfl

@[simp]
theorem projV_apply {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (W : EnergySpace ρ μ J δ ξ b η) : projV ρ μ J δ ξ b η W = W.toState.2.1 := by
  rw [projV]
  rfl

@[simp]
theorem projPhi_apply {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (W : EnergySpace ρ μ J δ ξ b η) : projPhi ρ μ J δ ξ b η W = W.toState.2.2.1 := by
  rw [projPhi]
  rfl

@[simp]
theorem projPsi_apply {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (W : EnergySpace ρ μ J δ ξ b η) : projPsi ρ μ J δ ξ b η W = W.toState.2.2.2.1 := by
  rw [projPsi]
  rfl

@[simp]
theorem projZ_apply {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (W : EnergySpace ρ μ J δ ξ b η) : projZ ρ μ J δ ξ b η W = W.toState.2.2.2.2 := by
  rw [projZ]
  rfl

/-- Bounded linear embedding `h10Val : H¹₀(0, 1) →L[ℝ] L²(0, 1)`. -/
def h10ValCLM : H10Space →L[ℝ] L2Space :=
  LinearMap.mkContinuous
    { toFun := h10Val
      map_add' := h10Val_add
      map_smul' := h10Val_smul }
    1 fun u => by
      have hsq : ‖h10Val u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [one_mul, h10_norm_sq_eq]
        linarith [sq_nonneg ‖h10Deriv u‖]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Bounded linear weak derivative `h10Deriv : H¹₀(0, 1) →L[ℝ] L²(0, 1)`. -/
def h10DerivCLM : H10Space →L[ℝ] L2Space :=
  LinearMap.mkContinuous
    { toFun := h10Deriv
      map_add' := h10Deriv_add
      map_smul' := h10Deriv_smul }
    1 fun u => by
      have hsq : ‖h10Deriv u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [one_mul, h10_norm_sq_eq]
        linarith [sq_nonneg ‖h10Val u‖]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

@[simp]
theorem h10ValCLM_apply (u : H10Space) : h10ValCLM u = h10Val u := by
  rw [h10ValCLM]
  rfl

@[simp]
theorem h10DerivCLM_apply (u : H10Space) : h10DerivCLM u = h10Deriv u := by
  rw [h10DerivCLM]
  rfl

private lemma memLp_mulQ (g : L2Space) :
    MemLp (fun x : ℝ => multiplierQ x * g x) 2 unitIntervalMeasure := by
  have hc : Continuous multiplierQ := by
    simp only [show multiplierQ = fun x => 2 - 4 * x from funext multiplierQ_def]
    fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ => multiplierQ x * g x) unitIntervalMeasure :=
    hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).norm.const_mul 2 |>.mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hq : |multiplierQ x| ≤ 2 := abs_multiplierQ_le_two hx.1.le hx.2.le
  change ‖multiplierQ x * g x‖ ≤ ‖(2 : ℝ) * ‖g x‖‖
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (norm_nonneg _)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

/-- Bounded linear multiplication by `q(x) = 2 - 4x` on `L²(0, 1)`. -/
def mulQL2 : L2Space →L[ℝ] L2Space :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_mulQ g).toLp (fun x => multiplierQ x * g x)
      map_add' := fun g₁ g₂ => by
        ext
        filter_upwards [(memLp_mulQ (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulQ g₁).toLp (fun x => multiplierQ x * g₁ x))
            ((memLp_mulQ g₂).toLp (fun x => multiplierQ x * g₂ x)),
          (memLp_mulQ g₁).coeFn_toLp, (memLp_mulQ g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with x a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, Pi.add_apply, a3, a4]
        ring
      map_smul' := fun c g => by
        ext
        filter_upwards [(memLp_mulQ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulQ g).toLp (fun x => multiplierQ x * g x)),
          (memLp_mulQ g).coeFn_toLp, Lp.coeFn_smul c g] with x a1 a2 a3 a4
        simp only [RingHom.id_apply] at a2 ⊢
        rw [a1, a4, Pi.smul_apply, smul_eq_mul, a2, Pi.smul_apply, smul_eq_mul, a3]
        ring }
    2 fun g => by
      let w := (memLp_mulQ g).toLp (fun x => multiplierQ x * g x)
      have hsq : ‖w‖ ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
        rw [l2_norm_sq_eq_integral, mul_pow, l2_norm_sq_eq_integral]
        have hi1 : Integrable (fun x => (w x) ^ 2) unitIntervalMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).norm.integrable_sq
        have hig : Integrable (fun x => (g x) ^ 2) unitIntervalMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).norm.integrable_sq
        change ∫ x, (w x) ^ 2 ∂unitIntervalMeasure ≤
          (2 : ℝ) ^ 2 * ∫ x, (g x) ^ 2 ∂unitIntervalMeasure
        rw [← integral_const_mul ((2 : ℝ) ^ 2)]
        refine integral_mono_ae hi1 (hig.const_mul _) ?_
        filter_upwards [(memLp_mulQ g).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hI
        have hq : |multiplierQ x| ^ 2 ≤ (2 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (abs_multiplierQ_le_two hI.1.le hI.2.le) 2
          exact this
        rw [hx, mul_pow, ← sq_abs (multiplierQ x)]
        exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem mulQL2_ae_eq (g : L2Space) :
    mulQL2 g =ᵐ[unitIntervalMeasure] fun x => multiplierQ x * g x :=
  (memLp_mulQ g).coeFn_toLp

theorem inner_mulQL2_eq (g h : L2Space) :
    ⟪mulQL2 g, h⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * g x * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulQL2_ae_eq g] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

/-! ### Section 3: Lemma 4.1 (`\label{L:4:1}`, `\eqref{4:1}`) -/

private lemma integrable_coupled_sq (ξ b : ℝ) (u φ : H10Space) :
    Integrable (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
      unitIntervalMeasure := by
  have hlin : MemLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) 2
      unitIntervalMeasure := Lp.memLp _
  have hae : (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) =ᵐ[
      unitIntervalMeasure]
      fun x => ‖((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) x‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
      Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
      Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
  exact hlin.norm.integrable_sq.congr hae.symm

/-- **Lemma 4.1 (`\label{L:4:1}`, `\eqref{4:1}`)**: there exists `δ₀ > 0` depending only on the
system parameters `ρ, μ, J, δ, ξ, b, η` such that for every `U ∈ ℋ` (under `\eqref{2:1}` and
`\eqref{2:2}`),
`E(U) ≤ δ₀ { ∫₀¹ [v² + ψ² + φ_x² + ((b/√ξ) u_x + √ξ φ)² + \hat{f}(φ)] dx + ∫∫ z² dy dx }`. -/
theorem energy_le_delta0_mul_modified {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_cont : Continuous f) (hf_pot : NonlinearityPotential f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ U : EnergySpace ρ μ J δ ξ b η,
        let (u, v, φ, ψ, z) := U.toState
        porousElasticEnergy ρ μ J δ ξ b η f U ≤
          δ₀ *
            ((∫ x in Ioo (0 : ℝ) 1,
              ((v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2 +
                (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
                nonlinearityPotential f (h10Val φ x))) +
            ∫ p, (z p) ^ 2 ∂unitSquareMeasure) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hη : (0 : ℝ) < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  set c_φ : ℝ := δ / 2 + (μ - b ^ 2 / ξ) * ξ ^ 2 / b ^ 2
  set c_S : ℝ := 1 / 2 + (μ - b ^ 2 / ξ) * (3 * ξ) / (2 * b ^ 2)
  set δ₀ : ℝ := max 1 (max (ρ / 2) (max (J / 2) (max c_φ (max c_S (η / 2)))))
  have hδ₀ : 0 < δ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ₀, hδ₀, fun U => ?_⟩
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only
  set S_int := ∫ x in Ioo (0 : ℝ) 1,
    (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2
  set V_int := ∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2
  set Psi_int := ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2
  set PhiX_int := ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2
  set F_int := ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)
  set Z_int := ∫ p, (z p) ^ 2 ∂unitSquareMeasure
  have hiv : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have hipsi : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hiphix : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
  have hiS := integrable_coupled_sq ξ b u φ
  have hiux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
  have hIntF : Integrable (fun x => nonlinearityPotential f (h10Val φ x))
      unitIntervalMeasure := by
    have hpc : Continuous (fun x => nonlinearityPotential f x) := by
      simp only [nonlinearityPotential_eq]
      exact intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    obtain ⟨y₀, _, hmax⟩ :=
      (isCompact_Icc (a := -‖h10Deriv φ‖) (b := ‖h10Deriv φ‖)).exists_isMaxOn
        ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩ hpc.norm.continuousOn
    refine (integrable_const ‖nonlinearityPotential f y₀‖).mono'
      (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    exact hmax (abs_le.mp hx)
  have hE_split :
      porousElasticEnergy ρ μ J δ ξ b η f ⟨(u, v, φ, ψ, z)⟩ =
        (ρ / 2) * V_int + (J / 2) * Psi_int + (δ / 2) * PhiX_int +
          (1 / 2) * S_int + ((μ - b ^ 2 / ξ) / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
          (η / 2) * Z_int + F_int := by
    rw [porousElasticEnergy_eq_integral]
    dsimp only
    have hpt : (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
        μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val φ x + ξ * (h10Val φ x) ^ 2) =
        fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
          (μ - b ^ 2 / ξ) * (h10Deriv u x) ^ 2 := by
      ext x
      have hid := coupled_quadratic_identity (μ := μ) (b := b) hξ (h10Deriv u x) (h10Val φ x)
      linarith
    have h1 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2) unitIntervalMeasure :=
      (hiv.const_mul ρ).add (hipsi.const_mul J)
    have h2 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2)
        unitIntervalMeasure := h1.add (hiphix.const_mul δ)
    have h3 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
        unitIntervalMeasure := h2.add hiS
    have hint_eq :
        ∫ x in Ioo (0 : ℝ) 1,
          (ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
            μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val φ x +
            ξ * (h10Val φ x) ^ 2) =
          ρ * V_int + J * Psi_int + δ * PhiX_int + S_int +
            (μ - b ^ 2 / ξ) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
      rw [hpt]
      change ∫ x, _ ∂unitIntervalMeasure = _
      rw [integral_add h3 (hiux.const_mul _), integral_add h2 hiS,
        integral_add h1 (hiphix.const_mul δ), integral_add (hiv.const_mul ρ) (hipsi.const_mul J),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    rw [hint_eq]
    ring
  have hux := ux_sq_le_coupled_and_phix_sq hξ hb u φ
  have hcoeff_nn : 0 ≤ (μ - b ^ 2 / ξ) / 2 := by
    have : 0 ≤ μ - b ^ 2 / ξ := sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb_bound)
    linarith
  have hE_le :
      porousElasticEnergy ρ μ J δ ξ b η f ⟨(u, v, φ, ψ, z)⟩ ≤
        (ρ / 2) * V_int + (J / 2) * Psi_int + c_φ * PhiX_int +
          c_S * S_int + (η / 2) * Z_int + 1 * F_int := by
    rw [hE_split]
    have hmul := mul_le_mul_of_nonneg_left hux hcoeff_nn
    have hEqR :
        (μ - b ^ 2 / ξ) / 2 *
            ((3 * ξ / b ^ 2) * S_int + (2 * ξ ^ 2 / b ^ 2) * PhiX_int) =
          ((μ - b ^ 2 / ξ) * (3 * ξ) / (2 * b ^ 2)) * S_int +
            ((μ - b ^ 2 / ξ) * ξ ^ 2 / b ^ 2) * PhiX_int := by
      field_simp [hb]
    change _ ≤ _ at hmul
    dsimp only [c_φ, c_S]
    linarith [hmul, hEqR]
  have hF_nn : 0 ≤ F_int := integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf_pot _).1
  have hV_nn : 0 ≤ V_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hPsi_nn : 0 ≤ Psi_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hPhiX_nn : 0 ≤ PhiX_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hS_nn : 0 ≤ S_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hZ_nn : 0 ≤ Z_int := integral_nonneg (μ := unitSquareMeasure) fun _ => sq_nonneg _
  have hsum_eq :
      ∫ x in Ioo (0 : ℝ) 1,
        ((v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2 +
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
          nonlinearityPotential f (h10Val φ x)) =
        V_int + Psi_int + PhiX_int + S_int + F_int := by
    change ∫ x, _ ∂unitIntervalMeasure = _
    have ha1 := hiv.add hipsi
    have ha2 := ha1.add hiphix
    have ha3 := ha2.add hiS
    rw [integral_add
        (f := fun x => (v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2 +
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
        (g := fun x => nonlinearityPotential f (h10Val φ x)) ha3 hIntF,
      integral_add
        (f := fun x => (v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2)
        (g := fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) ha2 hiS,
      integral_add
        (f := fun x => (v x) ^ 2 + (ψ x) ^ 2)
        (g := fun x => (h10Deriv φ x) ^ 2) ha1 hiphix,
      integral_add (f := fun x => (v x) ^ 2) (g := fun x => (ψ x) ^ 2) hiv hipsi]
    rfl
  have hcV : ρ / 2 ≤ δ₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcPsi : J / 2 ≤ δ₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcPhi : c_φ ≤ δ₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcS : c_S ≤ δ₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hcZ : η / 2 ≤ δ₀ :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hcF : (1 : ℝ) ≤ δ₀ := le_max_left _ _
  have t1 : (ρ / 2) * V_int ≤ δ₀ * V_int := mul_le_mul_of_nonneg_right hcV hV_nn
  have t2 : (J / 2) * Psi_int ≤ δ₀ * Psi_int := mul_le_mul_of_nonneg_right hcPsi hPsi_nn
  have t3 : c_φ * PhiX_int ≤ δ₀ * PhiX_int := mul_le_mul_of_nonneg_right hcPhi hPhiX_nn
  have t4 : c_S * S_int ≤ δ₀ * S_int := mul_le_mul_of_nonneg_right hcS hS_nn
  have t5 : (η / 2) * Z_int ≤ δ₀ * Z_int := mul_le_mul_of_nonneg_right hcZ hZ_nn
  have t6 : 1 * F_int ≤ δ₀ * F_int := mul_le_mul_of_nonneg_right hcF hF_nn
  rw [hsum_eq]
  linarith

/-- Coercive lower bound on `porousElasticEnergy` splitting out `(b / √ξ u_x + √ξ φ)²`,
used in Lemma 4.7 (`\label{L:4:7}`). -/
theorem half_coupled_energy_le {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    [Fact (0 < μ)] [Fact (0 < ξ)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_pot : NonlinearityPotential f) (U : EnergySpace ρ μ J δ ξ b η) :
    let (u, v, φ, ψ, z) := U.toState
    (1 / 2 : ℝ) *
      (ρ * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        η * (∫ p, (z p) ^ 2 ∂unitSquareMeasure)) ≤
      porousElasticEnergy ρ μ J δ ξ b η f U := by
  have hμ : (0 : ℝ) < μ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only
  have hiv : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have hipsi : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hiphix : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
  have hiS := integrable_coupled_sq ξ b u φ
  have hiux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
  have hpt : (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
      μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val φ x + ξ * (h10Val φ x) ^ 2) =
      fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
        (μ - b ^ 2 / ξ) * (h10Deriv u x) ^ 2 := by
    ext x
    have hid := coupled_quadratic_identity (μ := μ) (b := b) hξ (h10Deriv u x) (h10Val φ x)
    linarith
  have h1 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2) unitIntervalMeasure :=
    (hiv.const_mul ρ).add (hipsi.const_mul J)
  have h2 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2)
      unitIntervalMeasure := h1.add (hiphix.const_mul δ)
  have h3 : Integrable (fun x => ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
      (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
      unitIntervalMeasure := h2.add hiS
  have hF_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) := by
    by_cases hIntF : Integrable (fun x => nonlinearityPotential f (h10Val φ x)) unitIntervalMeasure
    · exact integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf_pot _).1
    · rw [integral_undef]
      simpa [unitIntervalMeasure_def] using hIntF
  have hux_nn : 0 ≤ (μ - b ^ 2 / ξ) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb_bound))
      (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  rw [porousElasticEnergy_eq_integral]
  dsimp only
  have hint_eq :
      ∫ x in Ioo (0 : ℝ) 1,
        (ρ * (v x) ^ 2 + J * (ψ x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
          μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val φ x +
          ξ * (h10Val φ x) ^ 2) =
        ρ * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
          J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (μ - b ^ 2 / ξ) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
    rw [hpt]
    change ∫ x, _ ∂unitIntervalMeasure = _
    rw [integral_add h3 (hiux.const_mul _), integral_add h2 hiS,
      integral_add h1 (hiphix.const_mul δ), integral_add (hiv.const_mul ρ) (hipsi.const_mul J),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [hint_eq]
  linarith

end Papers.arxiv_2212_03585

end
