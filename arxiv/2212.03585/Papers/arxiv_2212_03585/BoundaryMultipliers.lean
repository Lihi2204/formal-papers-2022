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

public import Papers.arxiv_2212_03585.MultiplierDerivatives

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary and Delay Multiplier Estimates (Lemmas 4.4, 4.5, and 4.6)

This module proves the remaining Section 4 multiplier differential inequalities along strong
solutions of `\eqref{3:1}`:
* Lemma 4.4 (`\label{L:4:4}`, `\eqref{4:13}`–`\eqref{4:18}` repaired): exact time derivative and
  repaired inequality for `I₃(t)` under `\eqref{1:6}` (`ρ / μ = J / δ`).
* Lemma 4.5 (`\label{L:4:5}`, `\eqref{4:20}`–`\eqref{4:28}`): differential inequalities for the
  boundary multipliers `∫ q φ_t φ_x dx` and `∫ q u_t u_x dx`, yielding both the literal
  `\eqref{4:20}` bound on `δ [u_x φ_x]₀¹` and the `(b / √ξ)`-rescaled bound on
  `(b δ / √ξ) [u_x φ_x]₀¹` needed for Theorem 4.1.
* Lemma 4.6 (`\label{L:4:6}`, `\eqref{4:30}` repaired): exact time derivative of `I₄(t)` and its
  exponentially weighted lower bound.

## Main declarations

* `functionalI3_hasDerivWithinAt`: exact time derivative `\eqref{4:15}` (repaired) of `I₃(t)`.
* `functionalI3_hasDerivWithinAt_le`: Lemma 4.4 (`\label{L:4:4}`, `\eqref{4:13}` repaired).
* `boundaryMultPhi_hasDerivWithinAt_le`: `\eqref{4:27}` for `J δ ∫ q φ_t φ_x dx`.
* `boundaryMultU_hasDerivWithinAt_le`: `\eqref{4:28}` for `ρ ∫ q u_t u_x dx`.
* `boundary_bracket_le`: Lemma 4.5 (`\label{L:4:5}`, literal `\eqref{4:20}`).
* `boundary_bracket_rescaled_le`: `(b / √ξ)`-rescaled Lemma 4.5 for Theorem 4.1.
* `functionalI4_hasDerivWithinAt`: Lemma 4.6 (`\label{L:4:6}`, `\eqref{4:30}` repaired).
* `exp_neg_two_tau_mul_integral_le_functionalI4`: `e^{-2τ} ∫∫ z² dy dx ≤ I₄(U)`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 4:
  Lemma 4.4 `\label{L:4:4}` (`\eqref{4:13}`–`\eqref{4:18}`), Lemma 4.5 `\label{L:4:5}`
  (`\eqref{4:20}`–`\eqref{4:28}`), Lemma 4.6 `\label{L:4:6}` (`\eqref{4:30}`).

## Formalization Notes

* `\eqref{4:13}`/`\eqref{4:15}` (lines 615, 632) omit the `b / √ξ` factor on the boundary bracket
  `[u_x φ_x]₀¹`, `\eqref{4:15}` omits `-(δ / √ξ)(ξ - b²/μ) ∫ φ_x² dx ≤ 0`, and `\eqref{4:18}`
  (line 669) omits `‖φ_x‖^{2θ}`; all three are faithfully reflected in
  `functionalI3_hasDerivWithinAt` and `functionalI3_hasDerivWithinAt_le`.
* `\eqref{4:30}` (line 742) writes `-e^{2τ} / τ` instead of `-e^{-2τ} / τ` on the boundary delay
  integral; `functionalI4_hasDerivWithinAt` proves the exact identity with `-e^{-2τ} / τ`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalBM :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareBM :
    IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

private lemma l2_inner_eq_integralBM (g h : L2Space) :
    ⟪g, h⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, g x * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

private lemma inner_coupledS_eq (ξ b : ℝ) (u φ : H10Space) (g : L2Space) :
    ⟪(b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ, g⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1,
        g x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) := by
  rw [l2_inner_eq_integralBM]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
    Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
    Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma inner_coupledS_self_eq (ξ b : ℝ) (u φ : H10Space) :
    ⟪(b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ,
        (b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1,
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 := by
  rw [inner_coupledS_eq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
    Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
    Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma young_mul_le {α : ℝ} (hα : 0 < α) (c x y : ℝ) :
    c * (x * y) ≤ α * y ^ 2 + (c ^ 2 / (4 * α)) * x ^ 2 := by
  have h0 : 0 ≤ (2 * α * y - c * x) ^ 2 / (4 * α) := by positivity
  have hid : (2 * α * y - c * x) ^ 2 / (4 * α) =
      α * y ^ 2 + (c ^ 2 / (4 * α)) * x ^ 2 - c * (x * y) := by
    field_simp [hα.ne']; ring
  linarith

/-! ### Section 1: Derivative of `I₃(t)` and Lemma 4.4 (`\label{L:4:4}`) -/

/-- Exact time derivative `\eqref{4:15}` (repaired) of `I₃(t)` along a strong solution to
`\eqref{3:1}` under `\eqref{1:6}` (`ρ / μ = J / δ`). -/
theorem functionalI3_hasDerivWithinAt {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hsp : ρ / μ = J / δ) (hf_cont : Continuous f)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, _, φ, ψ, z) := (U t).toState
    HasDerivWithinAt (fun s => functionalI3 (U s))
      ((b * δ / Real.sqrt ξ) *
          (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) -
        (δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) -
        μ₁ * (∫ x in Ioo (0 : ℝ) 1,
          ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1,
          delayTraceOne z x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) -
        (b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) +
        J * Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2))
      (Ici 0) t := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hsξ_ne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  have hsqξ : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hsp_mul : ρ * δ = μ * J :=
    ((div_eq_div_iff hμ.ne' hδ.ne').mp hsp).trans (mul_comm J μ)
  obtain ⟨hdom, _, hdux, hdv, hdφ, hdφx, hdψ, _⟩ := strongSolution_component_derivs hU ht
  set u := (U t).toState.1
  set v := (U t).toState.2.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  have huH2 : IsH2Dirichlet u := hdom.1
  have hφH2 : IsH2Dirichlet φ := hdom.2.2.1
  let S_fn : ℝ → L2Space := fun s =>
    (b / Real.sqrt ξ) • h10Deriv (U s).toState.1 + Real.sqrt ξ • h10Val (U s).toState.2.2.1
  set S : L2Space := (b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ
  have hdS : HasDerivWithinAt S_fn
      ((b / Real.sqrt ξ) • h10Deriv (h10Lift v) + Real.sqrt ξ • ψ) (Ici 0) t :=
    (hdux.const_smul (b / Real.sqrt ξ)).add (hdφ.const_smul (Real.sqrt ξ))
  have h1 := (hdS.inner ℝ hdψ).const_mul J
  have h2 := (hdφx.inner ℝ hdv).const_mul (b * J / Real.sqrt ξ)
  have htot := h1.add h2
  have hfn :
      (fun s => J * ⟪S_fn s, (U s).toState.2.2.2.1⟫_ℝ +
        (b * J / Real.sqrt ξ) * ⟪h10Deriv (U s).toState.2.2.1, (U s).toState.2.1⟫_ℝ) =
      fun s => functionalI3 (U s) := by
    ext1 s
    exact (functionalI3_eq_inner (U s)).symm
  change HasDerivWithinAt
    (fun s => J * ⟪S_fn s, (U s).toState.2.2.2.1⟫_ℝ +
      (b * J / Real.sqrt ξ) * ⟪h10Deriv (U s).toState.2.2.1, (U s).toState.2.1⟫_ℝ)
    _ (Ici 0) t at htot
  rw [hfn] at htot
  change HasDerivWithinAt (fun s => functionalI3 (U s))
    (J * (⟪S, (δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ⟫_ℝ +
        ⟪(b / Real.sqrt ξ) • h10Deriv (h10Lift v) + Real.sqrt ξ • ψ, ψ⟫_ℝ) +
      (b * J / Real.sqrt ξ) *
        (⟪h10Deriv φ, (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ⟫_ℝ +
          ⟪h10Deriv (h10Lift ψ), v⟫_ℝ))
    (Ici 0) t at htot
  have h_vx_ψ : ⟪h10Deriv (h10Lift v), ψ⟫_ℝ = -⟪h10Deriv (h10Lift ψ), v⟫_ℝ := by
    have hψ_lift : h10Val (h10Lift ψ) = ψ := h10Val_h10Lift hdom.2.2.2.1
    have hv_lift : h10Val (h10Lift v) = v := h10Val_h10Lift hdom.2.1
    have hibp := h10_ibp_first (h10Lift v) (h10Lift ψ)
    rw [hv_lift, hψ_lift] at hibp
    rw [l2_inner_eq_integralBM, l2_inner_eq_integralBM]
    have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Deriv (h10Lift ψ) x * v x) =
        ∫ x in Ioo (0 : ℝ) 1, v x * h10Deriv (h10Lift ψ) x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    linarith [hibp, hcomm]
  have h_ibp2 :
      ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ + ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ =
        h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ := by
    rw [l2_inner_eq_integralBM, l2_inner_eq_integralBM, h2_ibp_first huH2 hφH2]
    have hi1 : Integrable (fun x => weakSecondDeriv u x * h10Deriv φ x) unitIntervalMeasure :=
      (Lp.memLp (weakSecondDeriv u)).integrable_mul (Lp.memLp (h10Deriv φ))
    have hi2 : Integrable (fun x => h10Deriv u x * weakSecondDeriv φ x) unitIntervalMeasure :=
      (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (weakSecondDeriv φ))
    change (∫ x, h10Deriv u x * weakSecondDeriv φ x ∂unitIntervalMeasure) +
        (∫ x, weakSecondDeriv u x * h10Deriv φ x ∂unitIntervalMeasure) =
      ∫ x, (weakSecondDeriv u x * h10Deriv φ x + h10Deriv u x * weakSecondDeriv φ x)
        ∂unitIntervalMeasure
    rw [integral_add hi1 hi2]
    ring
  have h_S_xx : ⟪S, weakSecondDeriv φ⟫_ℝ =
      (b / Real.sqrt ξ) * ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    dsimp only [S]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    have h_φxx : ⟪h10Val φ, weakSecondDeriv φ⟫_ℝ =
        -∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
      rw [l2_inner_eq_integralBM]
      have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * weakSecondDeriv φ x) =
          ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv φ x * h10Val φ x :=
        integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      rw [hcomm, weakSecondDeriv_spec hφH2 φ]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h_φxx]
    ring
  have h_S_ux_phi : -b * ⟪S, h10Deriv u⟫_ℝ - ξ * ⟪S, h10Val φ⟫_ℝ =
      -Real.sqrt ξ * ∫ x in Ioo (0 : ℝ) 1,
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 := by
    rw [← inner_coupledS_self_eq ξ b u φ]
    have hsplit : ⟪(b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ,
        (b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ⟫_ℝ =
        (b / Real.sqrt ξ) * ⟪S, h10Deriv u⟫_ℝ + Real.sqrt ξ * ⟪S, h10Val φ⟫_ℝ := by
      conv_lhs => rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hsplit]
    calc -b * ⟪S, h10Deriv u⟫_ℝ - ξ * ⟪S, h10Val φ⟫_ℝ
        = -(Real.sqrt ξ * ((b / Real.sqrt ξ) * ⟪S, h10Deriv u⟫_ℝ +
            Real.sqrt ξ * ⟪S, h10Val φ⟫_ℝ)) := by
          field_simp [hsξ_ne]
          rw [hsqξ]
          ring
      _ = -Real.sqrt ξ * ((b / Real.sqrt ξ) * ⟪S, h10Deriv u⟫_ℝ + Real.sqrt ξ * ⟪S, h10Val φ⟫_ℝ) :=
          by ring
  have h_S_f : ⟪S, compH10L2 f φ⟫_ℝ =
      (b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) +
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) := by
    dsimp only [S]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    have ha : ⟪h10Deriv u, compH10L2 f φ⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x := by
      rw [l2_inner_eq_integralBM]
      refine integral_congr_ae ?_
      filter_upwards [compH10L2_ae_eq hf_cont φ] with x hx
      rw [hx, mul_comm]
    have hb : ⟪h10Val φ, compH10L2 f φ⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
      rw [l2_inner_eq_integralBM]
      refine integral_congr_ae ?_
      filter_upwards [compH10L2_ae_eq hf_cont φ] with x hx
      rw [hx, mul_comm]
    rw [ha, hb]
  have h_ψsq : ⟪ψ, ψ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_φxsq : ⟪h10Deriv φ, h10Deriv φ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_S_ψ : ⟪S, ψ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) :=
    inner_coupledS_eq ξ b u φ ψ
  have h_S_z1 : ⟪S, delayTraceOne z⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1,
        delayTraceOne z x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) :=
    inner_coupledS_eq ξ b u φ (delayTraceOne z)
  have h_S_left :
      ⟪S, (δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ⟫_ℝ =
        (δ / J) * ((b / Real.sqrt ξ) * ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ -
            Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) -
          (b / J) * ⟪S, h10Deriv u⟫_ℝ - (ξ / J) * ⟪S, h10Val φ⟫_ℝ -
          (μ₁ / J) * ⟪S, ψ⟫_ℝ - (μ₂ / J) * ⟪S, delayTraceOne z⟫_ℝ +
          (-J⁻¹) * ((b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) +
            Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)) := by
    rw [inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h_S_xx, h_S_f]
  have h_S_vel :
      ⟪(b / Real.sqrt ξ) • h10Deriv (h10Lift v) + Real.sqrt ξ • ψ, ψ⟫_ℝ =
        (b / Real.sqrt ξ) * (-⟪h10Deriv (h10Lift ψ), v⟫_ℝ) +
          Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [h_vx_ψ, h_ψsq]
  have h_phi_vel :
      ⟪h10Deriv φ, (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ⟫_ℝ =
        (μ / ρ) * ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ +
          (b / ρ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (h10Deriv φ) (weakSecondDeriv u), h_φxsq]
  have hder_eq :
      J * (⟪S, (δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
            (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ⟫_ℝ +
          ⟪(b / Real.sqrt ξ) • h10Deriv (h10Lift v) + Real.sqrt ξ • ψ, ψ⟫_ℝ) +
        (b * J / Real.sqrt ξ) *
          (⟪h10Deriv φ, (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ⟫_ℝ +
            ⟪h10Deriv (h10Lift ψ), v⟫_ℝ) =
      (b * δ / Real.sqrt ξ) *
          (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) -
        (δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) -
        μ₁ * (∫ x in Ioo (0 : ℝ) 1,
          ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1,
          delayTraceOne z x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) -
        (b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) +
        J * Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [h_S_left, h_S_vel, h_phi_vel]
    have hpre :
        J * ((δ / J) * ((b / Real.sqrt ξ) * ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ -
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) -
            (b / J) * ⟪S, h10Deriv u⟫_ℝ -
            (ξ / J) * ⟪S, h10Val φ⟫_ℝ -
            (μ₁ / J) * ⟪S, ψ⟫_ℝ -
            (μ₂ / J) * ⟪S, delayTraceOne z⟫_ℝ +
            (-J⁻¹) * ((b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) +
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)) +
            ((b / Real.sqrt ξ) * -⟪h10Deriv (h10Lift ψ), v⟫_ℝ +
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2))) +
          (b * J / Real.sqrt ξ) * ((μ / ρ) * ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ +
            (b / ρ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
            ⟪h10Deriv (h10Lift ψ), v⟫_ℝ) =
        (b * δ / Real.sqrt ξ) *
            (⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ + ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ) -
          (δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (-b * ⟪S, h10Deriv u⟫_ℝ - ξ * ⟪S, h10Val φ⟫_ℝ) -
          μ₁ * ⟪S, ψ⟫_ℝ - μ₂ * ⟪S, delayTraceOne z⟫_ℝ -
          (b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) -
          Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) +
          J * Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
      have hsp1 : (b * J / Real.sqrt ξ) * (μ / ρ) = b * δ / Real.sqrt ξ := by
        calc (b * J / Real.sqrt ξ) * (μ / ρ) = b * (μ * J) / (Real.sqrt ξ * ρ) := by ring
          _ = b * (ρ * δ) / (Real.sqrt ξ * ρ) := by rw [hsp_mul]
          _ = b * δ / Real.sqrt ξ := by field_simp [hρ.ne', hsξ_ne]
      have hsp2 : (b * J / Real.sqrt ξ) * (b / ρ) - J * ((δ / J) * Real.sqrt ξ) =
          -(δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) := by
        calc (b * J / Real.sqrt ξ) * (b / ρ) - J * ((δ / J) * Real.sqrt ξ)
            = b ^ 2 * J / (Real.sqrt ξ * ρ) - δ * Real.sqrt ξ := by
              field_simp [hJ.ne', hρ.ne', hsξ_ne]
          _ = b ^ 2 * (μ * J) / (μ * (Real.sqrt ξ * ρ)) - δ * Real.sqrt ξ := by
              field_simp [hμ.ne', hρ.ne', hsξ_ne]
          _ = b ^ 2 * (ρ * δ) / (μ * (Real.sqrt ξ * ρ)) - δ * Real.sqrt ξ := by rw [hsp_mul]
          _ = -(δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) := by
              field_simp [hμ.ne', hρ.ne', hsξ_ne]
              rw [hsqξ]
              ring
      calc J * ((δ / J) * ((b / Real.sqrt ξ) * ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ -
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) -
            (b / J) * ⟪S, h10Deriv u⟫_ℝ - (ξ / J) * ⟪S, h10Val φ⟫_ℝ -
            (μ₁ / J) * ⟪S, ψ⟫_ℝ - (μ₂ / J) * ⟪S, delayTraceOne z⟫_ℝ +
            (-J⁻¹) * ((b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) +
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)) +
            ((b / Real.sqrt ξ) * -⟪h10Deriv (h10Lift ψ), v⟫_ℝ +
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2))) +
          (b * J / Real.sqrt ξ) * ((μ / ρ) * ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ +
            (b / ρ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
            ⟪h10Deriv (h10Lift ψ), v⟫_ℝ)
          = (b * δ / Real.sqrt ξ) * ⟪h10Deriv u, weakSecondDeriv φ⟫_ℝ +
              ((b * J / Real.sqrt ξ) * (μ / ρ)) * ⟪weakSecondDeriv u, h10Deriv φ⟫_ℝ +
              ((b * J / Real.sqrt ξ) * (b / ρ) - J * ((δ / J) * Real.sqrt ξ)) *
                (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
              (-b * ⟪S, h10Deriv u⟫_ℝ - ξ * ⟪S, h10Val φ⟫_ℝ) -
              μ₁ * ⟪S, ψ⟫_ℝ - μ₂ * ⟪S, delayTraceOne z⟫_ℝ -
              (b / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) -
              Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) +
              J * Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
            field_simp [hJ.ne', hsξ_ne]; ring
        _ = _ := by rw [hsp1, hsp2]; ring
    rw [hpre, h_ibp2, h_S_ux_phi, h_S_ψ, h_S_z1]
    ring
  rwa [hder_eq] at htot

/-- **Lemma 4.4 (`\label{L:4:4}`, `\eqref{4:13}` repaired)**: under `\eqref{1:6}` (`ρ / μ = J / δ`),
`\eqref{2:1}`, and `\eqref{2:2}`, for any strong solution with `‖φ_x(t)‖_{L²} ≤ R₀`,
`dI₃/dt ≤ (b δ / √ξ) [u_x φ_x]₀¹ - (3√ξ / 8) ∫₀¹ ((b/√ξ) u_x + √ξ φ)² dx`
`+ (J √ξ + μ₁² / √ξ) ∫₀¹ ψ² dx + (ξ² / (12 √ξ) + 6 (k₀ R₀^θ)² / √ξ) ∫₀¹ φ_x² dx`
`+ (μ₂² / √ξ) ∫₀¹ z(x, 1, t)² dx - √ξ ∫₀¹ \hat{f}(φ) dx`. -/
theorem functionalI3_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ R₀ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hsp : ρ / μ = J / δ)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) (hR₀ : 0 ≤ R₀)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) (hφ_bd : ‖h10Deriv (U t).toState.2.2.1‖ ≤ R₀) :
    let (u, _, φ, ψ, z) := (U t).toState
    ∃ dI₃ : ℝ,
      HasDerivWithinAt (fun s => functionalI3 (U s)) dI₃ (Ici 0) t ∧
      dI₃ ≤ (b * δ / Real.sqrt ξ) *
          (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) -
        (3 * Real.sqrt ξ / 8) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (J * Real.sqrt ξ + μ₁ ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (ξ ^ 2 / (12 * Real.sqrt ξ) + 6 * (k₀ * R₀ ^ θ) ^ 2 / Real.sqrt ξ) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (μ₂ ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        Real.sqrt ξ * (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)) := by
  have hμ : (0 : ℝ) < μ := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  have hsξ_pos : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
  have hf_cont : Continuous f := nonlinearityGrowth_continuous hf
  set u := (U t).toState.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  refine ⟨_, functionalI3_hasDerivWithinAt hsp hf_cont hU ht, ?_⟩
  have hi_S : Integrable
      (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
      unitIntervalMeasure := by
    have hlin : MemLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) 2
        unitIntervalMeasure := Lp.memLp _
    have hae : (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) =ᵐ[
        unitIntervalMeasure]
        fun x => ‖((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
    exact hlin.norm.integrable_sq.congr hae.symm
  have hi_ψ : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hi_z1 : Integrable (fun x => (delayTraceOne z x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceOne z)).norm.integrable_sq
  have hS_ψ :
      -μ₁ * (∫ x in Ioo (0 : ℝ) 1,
          ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) ≤
        (Real.sqrt ξ / 4) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (μ₁ ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    have hi_cross : Integrable
        (fun x => -μ₁ * (ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)))
        unitIntervalMeasure := by
      have hm := (Lp.memLp ψ).integrable_mul
        (Lp.memLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ))
      refine (hm.const_mul (-μ₁)).congr ?_
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
      dsimp only [Pi.mul_apply]
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpt : ∀ x,
        -μ₁ * (ψ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) ≤
          (Real.sqrt ξ / 4) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
            (μ₁ ^ 2 / Real.sqrt ξ) * (ψ x) ^ 2 := by
      intro x
      have hy := young_mul_le (show 0 < Real.sqrt ξ / 4 by positivity) (-μ₁) (ψ x)
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)
      have hcoeff : (-μ₁) ^ 2 / (4 * (Real.sqrt ξ / 4)) = μ₁ ^ 2 / Real.sqrt ξ := by
        field_simp [hsξ_pos.ne']
      rwa [hcoeff] at hy
    change (-μ₁) * (∫ x, _ ∂unitIntervalMeasure) ≤
      (Real.sqrt ξ / 4) * (∫ x, _ ∂unitIntervalMeasure) +
        (μ₁ ^ 2 / Real.sqrt ξ) * (∫ x, _ ∂unitIntervalMeasure)
    rw [← integral_const_mul (-μ₁), ← integral_const_mul (Real.sqrt ξ / 4),
      ← integral_const_mul (μ₁ ^ 2 / Real.sqrt ξ),
      ← integral_add (hi_S.const_mul _) (hi_ψ.const_mul _)]
    exact integral_mono hi_cross ((hi_S.const_mul _).add (hi_ψ.const_mul _)) hpt
  have hS_z1 :
      -μ₂ * (∫ x in Ioo (0 : ℝ) 1,
          delayTraceOne z x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) ≤
        (Real.sqrt ξ / 4) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (μ₂ ^ 2 / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
    have hi_cross : Integrable
        (fun x => -μ₂ * (delayTraceOne z x *
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)))
        unitIntervalMeasure := by
      have hm := (Lp.memLp (delayTraceOne z)).integrable_mul
        (Lp.memLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ))
      refine (hm.const_mul (-μ₂)).congr ?_
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
      dsimp only [Pi.mul_apply]
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpt : ∀ x,
        -μ₂ * (delayTraceOne z x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)) ≤
          (Real.sqrt ξ / 4) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
            (μ₂ ^ 2 / Real.sqrt ξ) * (delayTraceOne z x) ^ 2 := by
      intro x
      have hy := young_mul_le (show 0 < Real.sqrt ξ / 4 by positivity) (-μ₂) (delayTraceOne z x)
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x)
      have hcoeff : (-μ₂) ^ 2 / (4 * (Real.sqrt ξ / 4)) = μ₂ ^ 2 / Real.sqrt ξ := by
        field_simp [hsξ_pos.ne']
      rwa [hcoeff] at hy
    change (-μ₂) * (∫ x, _ ∂unitIntervalMeasure) ≤
      (Real.sqrt ξ / 4) * (∫ x, _ ∂unitIntervalMeasure) +
        (μ₂ ^ 2 / Real.sqrt ξ) * (∫ x, _ ∂unitIntervalMeasure)
    rw [← integral_const_mul (-μ₂), ← integral_const_mul (Real.sqrt ξ / 4),
      ← integral_const_mul (μ₂ ^ 2 / Real.sqrt ξ),
      ← integral_add (hi_S.const_mul _) (hi_z1.const_mul _)]
    exact integral_mono hi_cross ((hi_S.const_mul _).add (hi_z1.const_mul _)) hpt
  have hnonlin_ux := integral_nonlinearity_mul_ux_le hf hf_pot hR₀ hξ hb u φ hφ_bd
  have hf_pot_int : ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) ≤
      ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    have hi_pot : Integrable (fun x => nonlinearityPotential f (h10Val φ x))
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
    have hi_fx : Integrable (fun x => f (h10Val φ x) * h10Val φ x) unitIntervalMeasure :=
      (memLp_compH10 hf_cont φ).integrable_mul (Lp.memLp (h10Val φ))
    exact integral_mono hi_pot hi_fx fun x => ((nonlinearityPotential_iff f).mp hf_pot _).2
  have h_drop_pot := mul_le_mul_of_nonneg_left hf_pot_int hsξ_pos.le
  have h_drop_phix : 0 ≤ (δ / Real.sqrt ξ) * (ξ - b ^ 2 / μ) *
      (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    have hdiff_nn : 0 ≤ ξ - b ^ 2 / μ := sub_nonneg.mpr ((div_le_iff₀ hμ).mpr (by linarith))
    have hint_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 :=
      integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    positivity
  linarith

/-! ### Section 2: Boundary multiplier estimates and Lemma 4.5 (`\label{L:4:5}`) -/

private lemma integral_mulQ_mul_abs_le {c α : ℝ} (hα : 0 < α) (g h : L2Space) :
    c * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * g x * h x) ≤
      α * (∫ x in Ioo (0 : ℝ) 1, (h x) ^ 2) +
        (c ^ 2 / α) * (∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2) := by
  have hi0 : Integrable (fun x => multiplierQ x * g x * h x) unitIntervalMeasure := by
    have := (Lp.memLp (mulQL2 g)).integrable_mul (Lp.memLp h)
    refine this.congr ?_
    filter_upwards [mulQL2_ae_eq g] with x hx
    dsimp only [Pi.mul_apply]; rw [hx]
  have hi_cross : Integrable (fun x => c * (multiplierQ x * g x * h x)) unitIntervalMeasure :=
    hi0.const_mul c
  have hi_h : Integrable (fun x => (h x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp h).norm.integrable_sq
  have hi_g : Integrable (fun x => (g x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).norm.integrable_sq
  have hpt : ∀ᵐ x ∂unitIntervalMeasure,
      c * (multiplierQ x * g x * h x) ≤ α * (h x) ^ 2 + (c ^ 2 / α) * (g x) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hq : |multiplierQ x| ≤ 2 := abs_multiplierQ_le_two hx.1.le hx.2.le
    have hq_sq : (multiplierQ x) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hq 2
      rw [sq_abs] at this
      linarith
    have hy := young_mul_le hα (c * multiplierQ x) (g x) (h x)
    have heq : (c * multiplierQ x) * (g x * h x) = c * (multiplierQ x * g x * h x) := by ring
    have hc_le : (c * multiplierQ x) ^ 2 / (4 * α) * (g x) ^ 2 ≤ (c ^ 2 / α) * (g x) ^ 2 := by
      have h1 : (c * multiplierQ x) ^ 2 / (4 * α) ≤ c ^ 2 / α := by
        have hm : c ^ 2 * (multiplierQ x) ^ 2 ≤ c ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hq_sq (sq_nonneg c)
        calc (c * multiplierQ x) ^ 2 / (4 * α) = (c ^ 2 * (multiplierQ x) ^ 2) / (4 * α) := by ring
          _ ≤ (c ^ 2 * 4) / (4 * α) := div_le_div_of_nonneg_right hm (by positivity)
          _ = c ^ 2 / α := by field_simp [hα.ne']
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  change c * (∫ x, multiplierQ x * g x * h x ∂unitIntervalMeasure) ≤
    α * (∫ x, (h x) ^ 2 ∂unitIntervalMeasure) + (c ^ 2 / α) * (∫ x, (g x) ^ 2 ∂unitIntervalMeasure)
  rw [← integral_const_mul c, ← integral_const_mul α, ← integral_const_mul (c ^ 2 / α),
    ← integral_add (hi_h.const_mul α) (hi_g.const_mul _)]
  exact integral_mono_ae hi_cross ((hi_h.const_mul α).add (hi_g.const_mul _)) hpt

/-- Exact time derivative `\eqref{4:22}` and bound `\eqref{4:27}` for
`J δ ∫₀¹ q(x) φ_t φ_x dx` along a strong solution to `\eqref{3:1}`. -/
theorem boundaryMultPhi_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) {ε : ℝ} (hε : 0 < ε)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, _, φ, ψ, z) := (U t).toState
    ∃ dMφ : ℝ,
      HasDerivWithinAt (fun s => (J * δ) * boundaryMultPhi (U s)) dMφ (Ici 0) t ∧
      dMφ ≤ -δ ^ 2 * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) +
        (2 * δ ^ 2 + δ ^ 2 / ε ^ 2 + 2 * ε * δ ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (ξ * ε ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (2 * J * δ + μ₁ ^ 2 / ε) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (μ₂ ^ 2 / ε) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hsξ_ne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  have hsqξ : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hf_cont : Continuous f := nonlinearityGrowth_continuous hf
  obtain ⟨hdom, _, _, _, _, hdφx, hdψ, _⟩ := strongSolution_component_derivs hU ht
  set u := (U t).toState.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  have hφH2 : IsH2Dirichlet φ := hdom.2.2.1
  have hd_mulQ : HasDerivWithinAt (fun s => mulQL2 (U s).toState.2.2.2.1)
      (mulQL2 ((δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
        (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ))
      (Ici 0) t :=
    mulQL2.hasFDerivAt.comp_hasDerivWithinAt t hdψ
  have htot := (hd_mulQ.inner ℝ hdφx).const_mul (J * δ)
  have hfn :
      (fun s => (J * δ) * ⟪mulQL2 (U s).toState.2.2.2.1, h10Deriv (U s).toState.2.2.1⟫_ℝ) =
      fun s => (J * δ) * boundaryMultPhi (U s) := by
    ext1 s
    rw [boundaryMultPhi_eq_inner]
  change HasDerivWithinAt
    (fun s => (J * δ) * ⟪mulQL2 (U s).toState.2.2.2.1, h10Deriv (U s).toState.2.2.1⟫_ℝ)
    _ (Ici 0) t at htot
  rw [hfn] at htot
  change HasDerivWithinAt (fun s => (J * δ) * boundaryMultPhi (U s))
    ((J * δ) *
      (⟪mulQL2 ψ, h10Deriv (h10Lift ψ)⟫_ℝ +
        ⟪mulQL2 ((δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u -
            (ξ / J) • h10Val φ - (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z +
            (-J⁻¹) • compH10L2 f φ),
          h10Deriv φ⟫_ℝ))
    (Ici 0) t at htot
  have h_qφxx : ⟪mulQL2 (weakSecondDeriv φ), h10Deriv φ⟫_ℝ =
      -((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) +
        2 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
    rw [inner_mulQL2_eq, h2_multiplierQ_ibp hφH2]
  have h_qψψx : ⟪mulQL2 ψ, h10Deriv (h10Lift ψ)⟫_ℝ =
      2 * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    rw [inner_mulQL2_eq]
    have hψ_lift : h10Val (h10Lift ψ) = ψ := h10Val_h10Lift hdom.2.2.2.1
    have heq : (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * ψ x * h10Deriv (h10Lift ψ) x) =
        ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv (h10Lift ψ) x * h10Val (h10Lift ψ) x := by
      rw [hψ_lift]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [heq, h10_multiplierQ_ibp (h10Lift ψ), hψ_lift]
  have h_qf : ⟪mulQL2 (compH10L2 f φ), h10Deriv φ⟫_ℝ =
      4 * ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) := by
    rw [inner_mulQL2_eq, ← h10_multiplierQ_nonlinearity_ibp hf φ]
    refine integral_congr_ae ?_
    filter_upwards [compH10L2_ae_eq hf_cont φ] with x hx
    rw [hx]
  set S : L2Space := (b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ
  have h_qS : ⟪mulQL2 S, h10Deriv φ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) *
          h10Deriv φ x := by
    rw [inner_mulQL2_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
      Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
      Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
    dsimp only [S]
    rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h_S_comb :
      -b * δ * ⟪mulQL2 (h10Deriv u), h10Deriv φ⟫_ℝ -
        ξ * δ * ⟪mulQL2 (h10Val φ), h10Deriv φ⟫_ℝ =
      -(δ * Real.sqrt ξ) * ⟪mulQL2 S, h10Deriv φ⟫_ℝ := by
    dsimp only [S]
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hsξ_ne]
    rw [hsqξ]
    ring
  have hder_eq :
      (J * δ) *
          (⟪mulQL2 ψ, h10Deriv (h10Lift ψ)⟫_ℝ +
          ⟪mulQL2 ((δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u -
              (ξ / J) • h10Val φ - (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z +
              (-J⁻¹) • compH10L2 f φ),
            h10Deriv φ⟫_ℝ) =
        -δ ^ 2 * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) +
          2 * δ ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
          (δ * Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1,
            multiplierQ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) *
              h10Deriv φ x) -
          (δ * μ₁) * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * ψ x * h10Deriv φ x) -
          (δ * μ₂) * (∫ x in Ioo (0 : ℝ) 1,
            multiplierQ x * delayTraceOne z x * h10Deriv φ x) -
          (4 * δ) * (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)) +
          (2 * J * δ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [map_add, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      map_smul, map_smul, inner_add_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [h_qφxx, h_qψψx, h_qf, ← h_qS]
    rw [inner_mulQL2_eq (ψ) (h10Deriv φ), inner_mulQL2_eq (delayTraceOne z) (h10Deriv φ)]
    have hexp :
        (J * δ) * (2 * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
            ((δ / J) * (-((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) +
              2 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
            (b / J) * ⟪mulQL2 (h10Deriv u), h10Deriv φ⟫_ℝ -
            (ξ / J) * ⟪mulQL2 (h10Val φ), h10Deriv φ⟫_ℝ -
            (μ₁ / J) * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * ψ x * h10Deriv φ x) -
            (μ₂ / J) * (∫ x in Ioo (0 : ℝ) 1,
              multiplierQ x * delayTraceOne z x * h10Deriv φ x) +
            (-J⁻¹) * (4 * ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)))) =
          -δ ^ 2 * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) +
            2 * δ ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
            (-b * δ * ⟪mulQL2 (h10Deriv u), h10Deriv φ⟫_ℝ -
              ξ * δ * ⟪mulQL2 (h10Val φ), h10Deriv φ⟫_ℝ) -
            (δ * μ₁) * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * ψ x * h10Deriv φ x) -
            (δ * μ₂) * (∫ x in Ioo (0 : ℝ) 1,
              multiplierQ x * delayTraceOne z x * h10Deriv φ x) -
            (4 * δ) * (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)) +
            (2 * J * δ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
      field_simp [hJ.ne']
      ring
    rw [hexp, h_S_comb]
    ring
  rw [hder_eq] at htot
  refine ⟨_, htot, ?_⟩
  have h1_est : -(δ * Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1,
      multiplierQ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) *
        h10Deriv φ x) ≤
      (δ ^ 2 / ε ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (ξ * ε ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) := by
    have ha : -(δ * Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * S x * h10Deriv φ x) ≤
        (δ ^ 2 / ε ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          ((-(δ * Real.sqrt ξ)) ^ 2 / (δ ^ 2 / ε ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, (S x) ^ 2) :=
      integral_mulQ_mul_abs_le (show 0 < δ ^ 2 / ε ^ 2 by positivity) S (h10Deriv φ)
    have hcoeff : (-(δ * Real.sqrt ξ)) ^ 2 / (δ ^ 2 / ε ^ 2) = ξ * ε ^ 2 := by
      field_simp [hδ.ne', hε.ne']
      rw [hsqξ]
    rw [hcoeff] at ha
    have heq1 : ∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) *
          h10Deriv φ x =
        ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * S x * h10Deriv φ x := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
      dsimp only [S]
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have heq2 : ∫ x in Ioo (0 : ℝ) 1, (S x) ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
      dsimp only [S]
      rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [← heq1, heq2] at ha
    exact ha
  have h2_est : -(δ * μ₁) * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * ψ x * h10Deriv φ x) ≤
      (ε * δ ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (μ₁ ^ 2 / ε) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    have ha := integral_mulQ_mul_abs_le (show 0 < ε * δ ^ 2 by positivity)
      (c := -(δ * μ₁)) ψ (h10Deriv φ)
    have hcoeff : (-(δ * μ₁)) ^ 2 / (ε * δ ^ 2) = μ₁ ^ 2 / ε := by
      field_simp [hδ.ne', hε.ne']
    rwa [hcoeff] at ha
  have h3_est : -(δ * μ₂) * (∫ x in Ioo (0 : ℝ) 1,
      multiplierQ x * delayTraceOne z x * h10Deriv φ x) ≤
      (ε * δ ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (μ₂ ^ 2 / ε) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
    have ha := integral_mulQ_mul_abs_le (show 0 < ε * δ ^ 2 by positivity)
      (c := -(δ * μ₂)) (delayTraceOne z) (h10Deriv φ)
    have hcoeff : (-(δ * μ₂)) ^ 2 / (ε * δ ^ 2) = μ₂ ^ 2 / ε := by
      field_simp [hδ.ne', hε.ne']
    rwa [hcoeff] at ha
  have hpot_nn : 0 ≤ (4 * δ) * ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) :=
    mul_nonneg (by positivity)
      (integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf_pot _).1)
  linarith

/-- Exact time derivative and bound `\eqref{4:28}` for `ρ ∫₀¹ q(x) u_t u_x dx` along a strong
solution to `\eqref{3:1}`. -/
theorem boundaryMultU_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, v, φ, _, _) := (U t).toState
    ∃ dMu : ℝ,
      HasDerivWithinAt (fun s => ρ * boundaryMultU (U s)) dMu (Ici 0) t ∧
      dMu ≤ -μ * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
        (3 * ξ + 6 * μ * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (2 * ρ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  obtain ⟨hdom, _, hdux, hdv, _, hdφx, _, _⟩ := strongSolution_component_derivs hU ht
  set u := (U t).toState.1
  set v := (U t).toState.2.1
  set φ := (U t).toState.2.2.1
  have huH2 : IsH2Dirichlet u := hdom.1
  have hd_mulQ : HasDerivWithinAt (fun s => mulQL2 (U s).toState.2.1)
      (mulQL2 ((μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ)) (Ici 0) t :=
    mulQL2.hasFDerivAt.comp_hasDerivWithinAt t hdv
  have htot := (hd_mulQ.inner ℝ hdux).const_mul ρ
  have hfn :
      (fun s => ρ * ⟪mulQL2 (U s).toState.2.1, h10Deriv (U s).toState.1⟫_ℝ) =
      fun s => ρ * boundaryMultU (U s) := by
    ext1 s
    rw [boundaryMultU_eq_inner]
  change HasDerivWithinAt
    (fun s => ρ * ⟪mulQL2 (U s).toState.2.1, h10Deriv (U s).toState.1⟫_ℝ) _ (Ici 0) t at htot
  rw [hfn] at htot
  change HasDerivWithinAt (fun s => ρ * boundaryMultU (U s))
    (ρ * (⟪mulQL2 v, h10Deriv (h10Lift v)⟫_ℝ +
      ⟪mulQL2 ((μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ), h10Deriv u⟫_ℝ))
    (Ici 0) t at htot
  have h_quxx : ⟪mulQL2 (weakSecondDeriv u), h10Deriv u⟫_ℝ =
      -((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
        2 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
    rw [inner_mulQL2_eq, h2_multiplierQ_ibp huH2]
  have h_qvvx : ⟪mulQL2 v, h10Deriv (h10Lift v)⟫_ℝ =
      2 * ∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2 := by
    rw [inner_mulQL2_eq]
    have hv_lift : h10Val (h10Lift v) = v := h10Val_h10Lift hdom.2.1
    have heq : (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * v x * h10Deriv (h10Lift v) x) =
        ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv (h10Lift v) x * h10Val (h10Lift v) x := by
      rw [hv_lift]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [heq, h10_multiplierQ_ibp (h10Lift v), hv_lift]
  have hder_eq :
      ρ * (⟪mulQL2 v, h10Deriv (h10Lift v)⟫_ℝ +
          ⟪mulQL2 ((μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ), h10Deriv u⟫_ℝ) =
        -μ * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
          2 * μ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
          b * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv φ x * h10Deriv u x) +
          (2 * ρ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [h_quxx, h_qvvx, inner_mulQL2_eq (h10Deriv φ) (h10Deriv u)]
    field_simp [hρ.ne']
    ring
  rw [hder_eq] at htot
  refine ⟨_, htot, ?_⟩
  change _ ≤ -μ * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
    (3 * ξ + 6 * μ * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
      (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
    (1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2) *
      (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
    (2 * ρ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2)
  have h_cross : b * (∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv φ x * h10Deriv u x) ≤
      b ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    have ha := integral_mulQ_mul_abs_le (show 0 < b ^ 2 by positivity)
      (c := b) (h10Deriv φ) (h10Deriv u)
    have hcoeff : b ^ 2 / b ^ 2 = 1 := div_self (pow_ne_zero 2 hb)
    rw [hcoeff, one_mul] at ha
    linarith
  have hux := ux_sq_le_coupled_and_phix_sq hξ hb u φ
  have hux_mul := mul_le_mul_of_nonneg_left hux (show 0 ≤ 2 * μ + b ^ 2 by positivity)
  have hcoeff1 : (2 * μ + b ^ 2) * (3 * ξ / b ^ 2) = 3 * ξ + 6 * μ * ξ / b ^ 2 := by
    field_simp [hb]; ring
  have hcoeff2 : (2 * μ + b ^ 2) * (2 * ξ ^ 2 / b ^ 2) + 1 =
      1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2 := by
    field_simp [hb]; ring
  have hux_dist :
      (2 * μ + b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) ≤
      (3 * ξ + 6 * μ * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
      (1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2) *
        (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    calc (2 * μ + b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)
        ≤ (2 * μ + b ^ 2) *
            ((3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
            (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) +
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := add_le_add hux_mul le_rfl
      _ = ((2 * μ + b ^ 2) * (3 * ξ / b ^ 2)) * (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          ((2 * μ + b ^ 2) * (2 * ξ ^ 2 / b ^ 2) + 1) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by ring
      _ = _ := by rw [hcoeff1, hcoeff2]
  linarith [h_cross, hux_dist]

/-- **Lemma 4.5 (`\label{L:4:5}`, literal `\eqref{4:20}`)**: for any `ε > 0` and any strong
solution to `\eqref{3:1}`, `δ [u_x φ_x]₀¹` is absorbed by the boundary multiplier derivatives. -/
theorem boundary_bracket_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) {ε : ℝ} (hε : 0 < ε)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, v, φ, ψ, z) := (U t).toState
    ∃ dΦ dU : ℝ,
      HasDerivWithinAt (fun s => (J * δ / (4 * ε)) * boundaryMultPhi (U s)) dΦ (Ici 0) t ∧
      HasDerivWithinAt (fun s => (ρ * ε / μ) * boundaryMultU (U s)) dU (Ici 0) t ∧
      δ * (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) ≤
        -dΦ - dU + (2 * ρ * ε / μ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (δ ^ 2 / (2 * ε) + δ ^ 2 / (4 * ε ^ 3) + δ ^ 2 / 2 + ε / μ +
          2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (J * δ / (2 * ε) + μ₁ ^ 2 / (4 * ε ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (ξ * ε / 4 + 3 * ξ * ε / μ + 6 * ξ * ε / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (μ₂ ^ 2 / (4 * ε ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hb : b ≠ 0 := Fact.out
  obtain ⟨dMφ, hdMφ, hφ_le⟩ := boundaryMultPhi_hasDerivWithinAt_le hf hf_pot hε hU ht
  obtain ⟨dMu, hdMu, hu_le⟩ := boundaryMultU_hasDerivWithinAt_le hU ht
  refine ⟨(1 / (4 * ε)) * dMφ, (ε / μ) * dMu, ?_, ?_, ?_⟩
  · have h := hdMφ.const_mul (1 / (4 * ε))
    have hfn : (fun s => 1 / (4 * ε) * (J * δ * boundaryMultPhi (U s))) =
        fun s => J * δ / (4 * ε) * boundaryMultPhi (U s) := by
      ext1 s; ring
    rwa [hfn] at h
  · have h := hdMu.const_mul (ε / μ)
    have hfn : (fun s => ε / μ * (ρ * boundaryMultU (U s))) =
        fun s => ρ * ε / μ * boundaryMultU (U s) := by
      ext1 s; ring
    rwa [hfn] at h
  · set u := (U t).toState.1
    set v := (U t).toState.2.1
    set φ := (U t).toState.2.2.1
    set ψ := (U t).toState.2.2.2.1
    set z := (U t).toState.2.2.2.2
    have hbr : δ * (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) ≤
        ε * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
          (δ ^ 2 / (4 * ε)) * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) := by
      have h1 := young_mul_le hε δ (h10DerivTrace1 φ) (h10DerivTrace1 u)
      have h0 := young_mul_le hε (-δ) (h10DerivTrace0 φ) (h10DerivTrace0 u)
      have hsq : (-δ) ^ 2 = δ ^ 2 := by ring
      rw [hsq] at h0
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hφ_le (show 0 ≤ 1 / (4 * ε) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hu_le (show 0 ≤ ε / μ by positivity)
    have h_phix :
        (1 / (4 * ε)) * (2 * δ ^ 2 + δ ^ 2 / ε ^ 2 + 2 * ε * δ ^ 2) +
          (ε / μ) * (1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2) =
        δ ^ 2 / (2 * ε) + δ ^ 2 / (4 * ε ^ 3) + δ ^ 2 / 2 + ε / μ +
          2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2 := by
      field_simp [hε.ne', hμ.ne', hb]; ring
    have h_psi : (1 / (4 * ε)) * (2 * J * δ + μ₁ ^ 2 / ε) =
        J * δ / (2 * ε) + μ₁ ^ 2 / (4 * ε ^ 2) := by
      field_simp [hε.ne']; ring
    have h_S : (1 / (4 * ε)) * (ξ * ε ^ 2) + (ε / μ) * (3 * ξ + 6 * μ * ξ / b ^ 2) =
        ξ * ε / 4 + 3 * ξ * ε / μ + 6 * ξ * ε / b ^ 2 := by
      field_simp [hε.ne', hμ.ne', hb]; ring
    have h_z1 : (1 / (4 * ε)) * (μ₂ ^ 2 / ε) = μ₂ ^ 2 / (4 * ε ^ 2) := by
      field_simp [hε.ne']
    have hsum_le : (1 / (4 * ε)) * dMφ + (ε / μ) * dMu ≤
        -(δ ^ 2 / (4 * ε)) * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) -
          ε * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
          (2 * ρ * ε / μ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
          (δ ^ 2 / (2 * ε) + δ ^ 2 / (4 * ε ^ 3) + δ ^ 2 / 2 + ε / μ +
            2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (J * δ / (2 * ε) + μ₁ ^ 2 / (4 * ε ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          (ξ * ε / 4 + 3 * ξ * ε / μ + 6 * ξ * ε / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (μ₂ ^ 2 / (4 * ε ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
      calc (1 / (4 * ε)) * dMφ + (ε / μ) * dMu
          ≤ _ := add_le_add hm1 hm2
        _ = _ := by
          rw [← h_phix, ← h_psi, ← h_S, ← h_z1]
          field_simp [hμ.ne', hε.ne']
          ring
    linarith [hbr, hsum_le]

/-- **`(b / √ξ)`-rescaled Lemma 4.5** matching the repaired boundary bracket
`(b δ / √ξ) [u_x φ_x]₀¹` in Lemma 4.4, with `S²` coefficient linear in `ε`. -/
theorem boundary_bracket_rescaled_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) {ε : ℝ} (hε : 0 < ε)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, v, φ, ψ, z) := (U t).toState
    ∃ dΦ dU : ℝ,
      HasDerivWithinAt (fun s => (J * δ * b ^ 2 / (4 * ξ * ε)) * boundaryMultPhi (U s))
        dΦ (Ici 0) t ∧
      HasDerivWithinAt (fun s => (ρ * ε / μ) * boundaryMultU (U s)) dU (Ici 0) t ∧
      (b * δ / Real.sqrt ξ) *
          (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) ≤
        -dΦ - dU + (2 * ρ * ε / μ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
          b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2)) *
          (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (ε * (b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2)) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2)) *
          (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hsqξ : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  obtain ⟨dMφ, hdMφ, hφ_le⟩ := boundaryMultPhi_hasDerivWithinAt_le hf hf_pot hε hU ht
  obtain ⟨dMu, hdMu, hu_le⟩ := boundaryMultU_hasDerivWithinAt_le hU ht
  refine ⟨(b ^ 2 / (4 * ξ * ε)) * dMφ, (ε / μ) * dMu, ?_, ?_, ?_⟩
  · have h := hdMφ.const_mul (b ^ 2 / (4 * ξ * ε))
    have hfn : (fun s => b ^ 2 / (4 * ξ * ε) * (J * δ * boundaryMultPhi (U s))) =
        fun s => J * δ * b ^ 2 / (4 * ξ * ε) * boundaryMultPhi (U s) := by
      ext1 s; ring
    rwa [hfn] at h
  · have h := hdMu.const_mul (ε / μ)
    have hfn : (fun s => ε / μ * (ρ * boundaryMultU (U s))) =
        fun s => ρ * ε / μ * boundaryMultU (U s) := by
      ext1 s; ring
    rwa [hfn] at h
  · set u := (U t).toState.1
    set v := (U t).toState.2.1
    set φ := (U t).toState.2.2.1
    set ψ := (U t).toState.2.2.2.1
    set z := (U t).toState.2.2.2.2
    have hbr : (b * δ / Real.sqrt ξ) *
          (h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ) ≤
        ε * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
          (b ^ 2 * δ ^ 2 / (4 * ξ * ε)) *
            ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) := by
      have h1 := young_mul_le hε (b * δ / Real.sqrt ξ) (h10DerivTrace1 φ) (h10DerivTrace1 u)
      have h0 := young_mul_le hε (-(b * δ / Real.sqrt ξ)) (h10DerivTrace0 φ) (h10DerivTrace0 u)
      have hsq : (b * δ / Real.sqrt ξ) ^ 2 / (4 * ε) = b ^ 2 * δ ^ 2 / (4 * ξ * ε) := by
        rw [div_pow, mul_pow, hsqξ]
        ring
      have hsq' : (-(b * δ / Real.sqrt ξ)) ^ 2 / (4 * ε) = b ^ 2 * δ ^ 2 / (4 * ξ * ε) := by
        rw [neg_sq]; exact hsq
      rw [hsq] at h1
      rw [hsq'] at h0
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hφ_le (show 0 ≤ b ^ 2 / (4 * ξ * ε) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hu_le (show 0 ≤ ε / μ by positivity)
    have hcφ : (b ^ 2 / (4 * ξ * ε)) *
          (δ ^ 2 * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2)) =
        (b ^ 2 * δ ^ 2 / (4 * ξ * ε)) *
          ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) := by ring
    have hcu : (ε / μ) * (μ * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2)) =
        ε * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) := by
      field_simp [hμ.ne']
    have h_v : (ε / μ) * (2 * ρ) = 2 * ρ * ε / μ := by ring
    have h_phix :
        (b ^ 2 / (4 * ξ * ε)) * (2 * δ ^ 2 + δ ^ 2 / ε ^ 2 + 2 * ε * δ ^ 2) +
          (ε / μ) * (1 + 2 * ξ ^ 2 + 4 * μ * ξ ^ 2 / b ^ 2) =
        b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
          b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2 := by
      field_simp [hξ.ne', hε.ne', hμ.ne', hb]; ring
    have h_psi : (b ^ 2 / (4 * ξ * ε)) * (2 * J * δ + μ₁ ^ 2 / ε) =
        J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2) := by
      field_simp [hξ.ne', hε.ne']; ring
    have h_S : (b ^ 2 / (4 * ξ * ε)) * (ξ * ε ^ 2) +
          (ε / μ) * (3 * ξ + 6 * μ * ξ / b ^ 2) =
        ε * (b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2) := by
      field_simp [hξ.ne', hε.ne', hμ.ne', hb]; ring
    have h_z1 : (b ^ 2 / (4 * ξ * ε)) * (μ₂ ^ 2 / ε) =
        b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2) := by
      field_simp [hξ.ne', hε.ne']
    have hsum_le : (b ^ 2 / (4 * ξ * ε)) * dMφ + (ε / μ) * dMu ≤
        -(b ^ 2 * δ ^ 2 / (4 * ξ * ε)) * ((h10DerivTrace1 φ) ^ 2 + (h10DerivTrace0 φ) ^ 2) -
          ε * ((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
          (2 * ρ * ε / μ) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
          (b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
            b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2)) *
            (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          (ε * (b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2)) * (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2)) *
            (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
      calc (b ^ 2 / (4 * ξ * ε)) * dMφ + (ε / μ) * dMu
          ≤ _ := add_le_add hm1 hm2
        _ = _ := by
          rw [← h_phix, ← h_psi, ← h_S, ← h_z1]
          field_simp [hμ.ne', hξ.ne', hε.ne']
          ring
    linarith [hbr, hsum_le]

/-! ### Section 3: Derivative of `I₄(t)` and Lemma 4.6 (`\label{L:4:6}`) -/

/-- **Lemma 4.6 (`\label{L:4:6}`, `\eqref{4:30}` repaired)**: along any strong solution to
`\eqref{3:1}` (with `τ > 0`),
`dI₄/dt = -2 I₄(t) - (e^{-2τ} / τ) ∫₀¹ z(x, 1, t)² dx + (1 / τ) ∫₀¹ φ_t² dx`. -/
theorem functionalI4_hasDerivWithinAt {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (_, _, _, ψ, z) := (U t).toState
    HasDerivWithinAt (fun s => functionalI4 τ (U s))
      (-2 * functionalI4 τ (U t) -
        (Real.exp (-2 * τ) / τ) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) +
        (1 / τ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2))
      (Ici 0) t := by
  obtain ⟨hdom, _, _, _, _, _, _, hdz⟩ := strongSolution_component_derivs hU ht
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  have hzH1 : IsH1Delay z := hdom.2.2.2.2.1
  have hz0_eq : delayTraceZero z = ψ := hdom.2.2.2.2.2.symm
  have hd_w : HasDerivWithinAt (fun s => delayWeightL2 τ (U s).toState.2.2.2.2)
      (delayWeightL2 τ ((-τ⁻¹) • delayDerivY z)) (Ici 0) t :=
    (delayWeightL2 τ).hasFDerivAt.comp_hasDerivWithinAt t hdz
  have htot := hd_w.inner ℝ hd_w
  have hfn : (fun s => ⟪delayWeightL2 τ (U s).toState.2.2.2.2,
      delayWeightL2 τ (U s).toState.2.2.2.2⟫_ℝ) = fun s => functionalI4 τ (U s) := by
    ext1 s
    exact (functionalI4_eq_inner τ (U s)).symm
  rw [hfn] at htot
  have hibp := delay_weighted_ibp_y τ hzH1
  rw [hz0_eq] at hibp
  have hI4_eq : functionalI4 τ (U t) =
      ∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2 ∂unitSquareMeasure := by
    rw [functionalI4_eq_inner, real_inner_self_eq_norm_sq, norm_sq_delayWeightL2_eq]
  have hder_eq :
      ⟪delayWeightL2 τ z, delayWeightL2 τ ((-τ⁻¹) • delayDerivY z)⟫_ℝ +
        ⟪delayWeightL2 τ ((-τ⁻¹) • delayDerivY z), delayWeightL2 τ z⟫_ℝ =
      -2 * functionalI4 τ (U t) -
        (Real.exp (-2 * τ) / τ) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) +
        (1 / τ) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [map_smul, inner_smul_right, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [inner_delayWeightL2_eq, inner_delayWeightL2_eq]
    have hcomm : (∫ p, Real.exp (-2 * τ * p.2) * z p * delayDerivY z p ∂unitSquareMeasure) =
        ∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p ∂unitSquareMeasure :=
      integral_congr_ae (ae_of_all _ fun p => by ring)
    rw [hcomm]
    have h2 : (-τ⁻¹) * (∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p ∂unitSquareMeasure) +
        (-τ⁻¹) * (∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p ∂unitSquareMeasure) =
        (-τ⁻¹) * (2 * ∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p
          ∂unitSquareMeasure) := by ring
    rw [h2, hibp, ← hI4_eq]
    field_simp [hτ.ne']
    ring
  rwa [hder_eq] at htot

/-- Weighted lower bound on `I₄`: `e^{-2τ} ∫₀¹ ∫₀¹ z(x, y)² dy dx ≤ I₄(U)` for `τ ≥ 0`. -/
theorem exp_neg_two_tau_mul_integral_le_functionalI4 {ρ μ J δ ξ b η : ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (U : EnergySpace ρ μ J δ ξ b η) :
    Real.exp (-2 * τ) * ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure ≤
      functionalI4 τ U := by
  set z := U.toState.2.2.2.2
  have hi_z : Integrable (fun p : ℝ × ℝ => (z p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z).norm.integrable_sq
  have hi_w : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.2) * (z p) ^ 2)
      unitSquareMeasure := by
    have h := (Lp.memLp (delayWeightL2 τ z)).norm.integrable_sq
    refine h.congr ?_
    filter_upwards [delayWeightL2_ae_eq τ z] with p hp
    rw [Real.norm_eq_abs, sq_abs, hp, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have h2 : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ p ∂unitSquareMeasure, p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [unitSquareMeasure_def, unitIntervalMeasure_def]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
      (ae_of_all _ fun _ => h2)
  rw [functionalI4_eq_inner, real_inner_self_eq_norm_sq, norm_sq_delayWeightL2_eq]
  change Real.exp (-2 * τ) * (∫ p, (z p) ^ 2 ∂unitSquareMeasure) ≤
    ∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2 ∂unitSquareMeasure
  rw [← integral_const_mul]
  refine integral_mono_ae (hi_z.const_mul _) hi_w ?_
  filter_upwards [hae] with p hp
  have hexp : Real.exp (-2 * τ) ≤ Real.exp (-2 * τ * p.2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hp.2]
  exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

end Papers.arxiv_2212_03585

end
