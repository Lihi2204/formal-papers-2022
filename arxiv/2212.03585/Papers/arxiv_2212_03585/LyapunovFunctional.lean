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

public import Papers.arxiv_2212_03585.EnergyLowerBound

/-!
# Lyapunov Multiplier Functionals and Energy Equivalence (Lemma 4.7)

This module defines the Section 4 multiplier functionals `I₁, I₂, I₃, I₄` (`\eqref{4:2}`,
`\eqref{4:5}`, `\eqref{4:29}`), the boundary multiplier terms `∫ q φ_t φ_x` and `∫ q u_t u_x`,
and the total Lyapunov functional `ℒ(t)` (`\eqref{4:31}`), establishes their `L²` inner-product
representations, and proves Lemma 4.7 (`\label{L:4:7}`, `\eqref{4:32}`): for `M` sufficiently large,
there exist `γ₁, γ₂ > 0` such that `γ₁ E(U) ≤ ℒ(U) ≤ γ₂ E(U)` for all `U ∈ ℋ`.

## Main declarations

* `functionalI1`, `functionalI2`, `functionalI3`, `functionalI4`: the four multipliers
  `\eqref{4:2}`, `\eqref{4:5}`, `\eqref{4:29}`, and the `I_3` cross multiplier.
* `boundaryMultPhi`, `boundaryMultU`: boundary multiplier integrals `∫ q ψ φ_x` and `∫ q v u_x`.
* `lyapunovBeta`, `lyapunovFunctional`: the weight `β` and Lyapunov functional `ℒ` (`\eqref{4:31}`).
* `lyapunovFunctional_sub_energy_le`, `lyapunovFunctional_equiv`: Lemma 4.7 (`\label{L:4:7}`,
  `\eqref{4:32}`).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 4:
  `\eqref{4:2}`, `\eqref{4:5}`, `\eqref{4:29}`, `\eqref{4:31}`, Lemma 4.7 `\label{L:4:7}`
  (`\eqref{4:32}`–`\eqref{4:38A}`).

## Formalization notes

* `\eqref{4:6}` (line 531) is repaired in `functionalI2` using `ellipticMultiplierW b μ (h10Val φ)`.
* `lyapunovFunctional` is parameterized by arbitrary boundary-multiplier weights `(cφ, cu)` so that
  Lemma 4.7 covers both the paper's `cφ = J δ / (4 ε)` and the repaired weight `cφ = J b² / (4 ξ ε)`
  needed for Theorem 4.1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalLF :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareLF :
    IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

/-! ### Section 1: Multiplier functionals `I₁, I₂, I₃, I₄` and boundary terms -/

/-- Functional `I₁(U)` from `\eqref{4:2}`:
`-∫₀¹ (ρ u v + J φ ψ) dx - (μ₁ / 2) ∫₀¹ φ² dx`. -/
def functionalI1 {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  let (u, v, φ, ψ, _) := U.toState;
  -(∫ x in Ioo (0 : ℝ) 1, (ρ * h10Val u x * v x + J * h10Val φ x * ψ x)) -
    (μ₁ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2)

/-- Functional `I₂(U)` from `\eqref{4:5}` with repaired `\eqref{4:6}` (`w = ellipticMultiplierW`):
`∫₀¹ (J ψ φ + ρ v w) dx + (μ₁ / 2) ∫₀¹ φ² dx`. -/
def functionalI2 {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  let (_, v, φ, ψ, _) := U.toState
  let w := ellipticMultiplierW b μ (h10Val φ)
  (∫ x in Ioo (0 : ℝ) 1, (J * ψ x * h10Val φ x + ρ * v x * h10Val w x)) +
    (μ₁ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2)

/-- Functional `I₃(U)` from Section 4:
`J ∫₀¹ ((b / √ξ) u_x + √ξ φ) ψ dx + (b J / √ξ) ∫₀¹ φ_x v dx`. -/
def functionalI3 {ρ μ J δ ξ b η : ℝ} (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  let (u, v, φ, ψ, _) := U.toState
  J * (∫ x in Ioo (0 : ℝ) 1,
      (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) * ψ x) +
    (b * J / Real.sqrt ξ) * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * v x)

/-- Exponentially weighted delay functional `I₄(U)` from `\eqref{4:29}`:
`∫₀¹ ∫₀¹ e^{-2 τ y} z(x, y)² dy dx`. -/
def functionalI4 {ρ μ J δ ξ b η : ℝ} (τ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  ∫ p, Real.exp (-2 * τ * p.2) * (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure

/-- Boundary multiplier integral `∫₀¹ q(x) ψ(x) φ_x(x) dx` from Lemma 4.5 / `\eqref{4:31}`. -/
def boundaryMultPhi {ρ μ J δ ξ b η : ℝ} (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * U.toState.2.2.2.1 x * h10Deriv U.toState.2.2.1 x

/-- Boundary multiplier integral `∫₀¹ q(x) v(x) u_x(x) dx` from Lemma 4.5 / `\eqref{4:31}`. -/
def boundaryMultU {ρ μ J δ ξ b η : ℝ} (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * U.toState.2.1 x * h10Deriv U.toState.1 x

/-- Parameter `β := [3 (μ ξ / b² - 1) + 1]⁻¹` from `\eqref{4:31}`. -/
def lyapunovBeta (μ ξ b : ℝ) : ℝ := (3 * (μ * ξ / b ^ 2 - 1) + 1)⁻¹

/-- Total Lyapunov functional `ℒ(U)` from `\eqref{4:31}`, parameterized by boundary weights
`(cφ, cu)`:
`M E(U) + (√ξ / 8) β I₁(U) + N I₂(U) + I₃(U) + cφ ∫ q φ_t φ_x + cu ∫ q u_t u_x + I₄(U)`. -/
def lyapunovFunctional {ρ μ J δ ξ b η : ℝ} (τ μ₁ : ℝ) (f : ℝ → ℝ) (M N cφ cu : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  M * porousElasticEnergy ρ μ J δ ξ b η f U +
    (Real.sqrt ξ / 8) * lyapunovBeta μ ξ b * functionalI1 μ₁ U +
    N * functionalI2 μ₁ U +
    functionalI3 U +
    cφ * boundaryMultPhi U +
    cu * boundaryMultU U +
    functionalI4 τ U

theorem lyapunovBeta_def (μ ξ b : ℝ) :
    lyapunovBeta μ ξ b = (3 * (μ * ξ / b ^ 2 - 1) + 1)⁻¹ := by
  rw [lyapunovBeta]

theorem lyapunovBeta_pos {μ ξ b : ℝ} (hb : b ≠ 0)
    (hb_bound : b ^ 2 ≤ μ * ξ) : 0 < lyapunovBeta μ ξ b := by
  rw [lyapunovBeta]
  have hge : 1 ≤ μ * ξ / b ^ 2 := (one_le_div (sq_pos_iff.mpr hb)).mpr hb_bound
  have hden : 1 ≤ 3 * (μ * ξ / b ^ 2 - 1) + 1 := by linarith
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hden)

theorem lyapunovBeta_le_one {μ ξ b : ℝ} (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) :
    lyapunovBeta μ ξ b ≤ 1 := by
  rw [lyapunovBeta]
  have hge : 1 ≤ μ * ξ / b ^ 2 := (one_le_div (sq_pos_iff.mpr hb)).mpr hb_bound
  have hden : 1 ≤ 3 * (μ * ξ / b ^ 2 - 1) + 1 := by linarith
  exact inv_le_one_of_one_le₀ hden

theorem lyapunovFunctional_def {ρ μ J δ ξ b η : ℝ} (τ μ₁ : ℝ) (f : ℝ → ℝ) (M N cφ cu : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    lyapunovFunctional τ μ₁ f M N cφ cu U =
      M * porousElasticEnergy ρ μ J δ ξ b η f U +
        (Real.sqrt ξ / 8) * lyapunovBeta μ ξ b * functionalI1 μ₁ U +
        N * functionalI2 μ₁ U +
        functionalI3 U +
        cφ * boundaryMultPhi U +
        cu * boundaryMultU U +
        functionalI4 τ U := by
  rw [lyapunovFunctional]

private lemma l2_inner_eq_integralLF (g h : L2Space) :
    ⟪g, h⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, g x * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

theorem functionalI1_eq_inner {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    let (u, v, φ, ψ, _) := U.toState
    functionalI1 μ₁ U =
      -ρ * ⟪h10Val u, v⟫_ℝ - J * ⟪h10Val φ, ψ⟫_ℝ - (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only [functionalI1]
  have hi1 : Integrable (fun x => ρ * h10Val u x * v x) unitIntervalMeasure := by
    have h := ((Lp.memLp (h10Val u)).integrable_mul (Lp.memLp v)).const_mul ρ
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.mul_apply]; ring
  have hi2 : Integrable (fun x => J * h10Val φ x * ψ x) unitIntervalMeasure := by
    have h := ((Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp ψ)).const_mul J
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.mul_apply]; ring
  have h12 : (∫ x in Ioo (0 : ℝ) 1, (ρ * h10Val u x * v x + J * h10Val φ x * ψ x)) =
      ρ * ⟪h10Val u, v⟫_ℝ + J * ⟪h10Val φ, ψ⟫_ℝ := by
    change ∫ x, _ ∂unitIntervalMeasure = _
    rw [integral_add hi1 hi2]
    have ha : (∫ x, ρ * h10Val u x * v x ∂unitIntervalMeasure) = ρ * ⟪h10Val u, v⟫_ℝ := by
      have hae : (fun x => ρ * h10Val u x * v x) =ᵐ[unitIntervalMeasure]
          fun x => ρ * (h10Val u x * v x) := ae_of_all _ fun x => by ring
      rw [integral_congr_ae hae, integral_const_mul, l2_inner_eq_integralLF]; rfl
    have hb : (∫ x, J * h10Val φ x * ψ x ∂unitIntervalMeasure) = J * ⟪h10Val φ, ψ⟫_ℝ := by
      have hae : (fun x => J * h10Val φ x * ψ x) =ᵐ[unitIntervalMeasure]
          fun x => J * (h10Val φ x * ψ x) := ae_of_all _ fun x => by ring
      rw [integral_congr_ae hae, integral_const_mul, l2_inner_eq_integralLF]; rfl
    rw [ha, hb]
  have h3 : (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) = ⟪h10Val φ, h10Val φ⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  rw [h12, h3]
  ring

theorem functionalI2_eq_inner {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    let (_, v, φ, ψ, _) := U.toState
    let w := ellipticMultiplierW b μ (h10Val φ)
    functionalI2 μ₁ U =
      J * ⟪ψ, h10Val φ⟫_ℝ + ρ * ⟪v, h10Val w⟫_ℝ + (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only [functionalI2]
  set w := ellipticMultiplierW b μ (h10Val φ)
  have hi1 : Integrable (fun x => J * ψ x * h10Val φ x) unitIntervalMeasure := by
    have h := ((Lp.memLp ψ).integrable_mul (Lp.memLp (h10Val φ))).const_mul J
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.mul_apply]; ring
  have hi2 : Integrable (fun x => ρ * v x * h10Val w x) unitIntervalMeasure := by
    have h := ((Lp.memLp v).integrable_mul (Lp.memLp (h10Val w))).const_mul ρ
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.mul_apply]; ring
  have h12 : (∫ x in Ioo (0 : ℝ) 1, (J * ψ x * h10Val φ x + ρ * v x * h10Val w x)) =
      J * ⟪ψ, h10Val φ⟫_ℝ + ρ * ⟪v, h10Val w⟫_ℝ := by
    change ∫ x, _ ∂unitIntervalMeasure = _
    rw [integral_add hi1 hi2]
    have ha : (∫ x, J * ψ x * h10Val φ x ∂unitIntervalMeasure) = J * ⟪ψ, h10Val φ⟫_ℝ := by
      have hae : (fun x => J * ψ x * h10Val φ x) =ᵐ[unitIntervalMeasure]
          fun x => J * (ψ x * h10Val φ x) := ae_of_all _ fun x => by ring
      rw [integral_congr_ae hae, integral_const_mul, l2_inner_eq_integralLF]; rfl
    have hb : (∫ x, ρ * v x * h10Val w x ∂unitIntervalMeasure) = ρ * ⟪v, h10Val w⟫_ℝ := by
      have hae : (fun x => ρ * v x * h10Val w x) =ᵐ[unitIntervalMeasure]
          fun x => ρ * (v x * h10Val w x) := ae_of_all _ fun x => by ring
      rw [integral_congr_ae hae, integral_const_mul, l2_inner_eq_integralLF]; rfl
    rw [ha, hb]
  have h3 : (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) = ⟪h10Val φ, h10Val φ⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  rw [h12, h3]

theorem functionalI3_eq_inner {ρ μ J δ ξ b η : ℝ} (U : EnergySpace ρ μ J δ ξ b η) :
    let (u, v, φ, ψ, _) := U.toState
    functionalI3 U =
      J * ⟪(b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ, ψ⟫_ℝ +
        (b * J / Real.sqrt ξ) * ⟪h10Deriv φ, v⟫_ℝ := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only [functionalI3]
  have hS : ⟪(b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ, ψ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1,
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) * ψ x := by
    rw [l2_inner_eq_integralLF]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
      Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
      Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hS, ← l2_inner_eq_integralLF]

theorem functionalI4_eq_inner {ρ μ J δ ξ b η : ℝ} (τ : ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    functionalI4 τ U =
      ⟪delayWeightL2 τ U.toState.2.2.2.2, delayWeightL2 τ U.toState.2.2.2.2⟫_ℝ := by
  rw [functionalI4, real_inner_self_eq_norm_sq, norm_sq_delayWeightL2_eq]

theorem boundaryMultPhi_eq_inner {ρ μ J δ ξ b η : ℝ}
    (U : EnergySpace ρ μ J δ ξ b η) :
    boundaryMultPhi U = ⟪mulQL2 U.toState.2.2.2.1, h10Deriv U.toState.2.2.1⟫_ℝ := by
  rw [boundaryMultPhi, inner_mulQL2_eq]

theorem boundaryMultU_eq_inner {ρ μ J δ ξ b η : ℝ}
    (U : EnergySpace ρ μ J δ ξ b η) :
    boundaryMultU U = ⟪mulQL2 U.toState.2.1, h10Deriv U.toState.1⟫_ℝ := by
  rw [boundaryMultU, inner_mulQL2_eq]

/-! ### Section 2: Lemma 4.7 (`\label{L:4:7}`, `\eqref{4:32}`) — energy equivalence -/

private lemma abs_inner_le_half_sq_sum (g h : L2Space) :
    |⟪g, h⟫_ℝ| ≤
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2) +
        (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (h x) ^ 2) := by
  rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  have hcs := abs_real_inner_le_norm g h
  nlinarith [sq_nonneg (‖g‖ - ‖h‖)]

private lemma abs_inner_weighted_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (g h : L2Space) :
    a * |⟪g, h⟫_ℝ| ≤
      (a * c / 2) * (∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2) +
        (a / (2 * c)) * (∫ x in Ioo (0 : ℝ) 1, (h x) ^ 2) := by
  rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  have hcs := abs_real_inner_le_norm g h
  have hsq : ‖g‖ * ‖h‖ ≤ (c / 2) * ‖g‖ ^ 2 + (1 / (2 * c)) * ‖h‖ ^ 2 := by
    nlinarith [sq_nonneg (c * ‖g‖ - ‖h‖),
      show (c * ‖g‖ - ‖h‖) ^ 2 / (2 * c) ≥ 0 by positivity,
      show (c * ‖g‖ - ‖h‖) ^ 2 / (2 * c) =
        (c / 2) * ‖g‖ ^ 2 + (1 / (2 * c)) * ‖h‖ ^ 2 - ‖g‖ * ‖h‖ by
          field_simp [hc.ne']; ring]
  have hm := mul_le_mul_of_nonneg_left (hcs.trans hsq) ha
  linarith [show a * ((c / 2) * ‖g‖ ^ 2 + (1 / (2 * c)) * ‖h‖ ^ 2) =
    (a * c / 2) * ‖g‖ ^ 2 + (a / (2 * c)) * ‖h‖ ^ 2 by ring]

private lemma abs_functionalI1_le {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (hρ : 0 < ρ) (hJ : 0 < J) (hξ : 0 < ξ) (hb : b ≠ 0) (hμ₁ : 0 ≤ μ₁)
    (U : EnergySpace ρ μ J δ ξ b η) :
    let (u, v, φ, ψ, _) := U.toState
    |functionalI1 μ₁ U| ≤
      (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        ((J + μ₁) / 2 + ρ * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (3 * ρ * ξ / (2 * b ^ 2)) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  rw [functionalI1_eq_inner]
  dsimp only
  have h1 : |-ρ * ⟪h10Val u, v⟫_ℝ| ≤
      (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val u x) ^ 2) +
        (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos hρ]
    have hb := mul_le_mul_of_nonneg_left (abs_inner_le_half_sq_sum (h10Val u) v) hρ.le
    linarith
  have h2 : |J * ⟪h10Val φ, ψ⟫_ℝ| ≤
      (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [abs_mul, abs_of_pos hJ]
    have hb := mul_le_mul_of_nonneg_left (abs_inner_le_half_sq_sum (h10Val φ) ψ) hJ.le
    linarith
  have h3 : |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| =
      (μ₁ / 2) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral, abs_of_nonneg]
    exact mul_nonneg (by linarith) (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  have htri :
      |-ρ * ⟪h10Val u, v⟫_ℝ - J * ⟪h10Val φ, ψ⟫_ℝ - (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| ≤
        |-ρ * ⟪h10Val u, v⟫_ℝ| + |J * ⟪h10Val φ, ψ⟫_ℝ| +
          |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := by
    calc |-ρ * ⟪h10Val u, v⟫_ℝ - J * ⟪h10Val φ, ψ⟫_ℝ - (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ|
        ≤ |-ρ * ⟪h10Val u, v⟫_ℝ - J * ⟪h10Val φ, ψ⟫_ℝ| +
            |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := abs_sub _ _
      _ ≤ (|-ρ * ⟪h10Val u, v⟫_ℝ| + |J * ⟪h10Val φ, ψ⟫_ℝ|) +
            |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := add_le_add (abs_sub _ _) le_rfl
  have hu_le : ∫ x in Ioo (0 : ℝ) 1, (h10Val u x) ^ 2 ≤
      (3 * ξ / b ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) :=
    (poincare_h10_sq u).trans (ux_sq_le_coupled_and_phix_sq hξ hb u φ)
  have hp_phi := poincare_h10_sq φ
  have hpu := mul_le_mul_of_nonneg_left hu_le (show 0 ≤ ρ / 2 by positivity)
  have hpp := mul_le_mul_of_nonneg_left hp_phi (show 0 ≤ (J + μ₁) / 2 by linarith)
  have hpu' :
      (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val u x) ^ 2) ≤
        (3 * ρ * ξ / (2 * b ^ 2)) *
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (ρ * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    calc (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val u x) ^ 2)
        ≤ (ρ / 2) * ((3 * ξ / b ^ 2) *
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
            (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) := hpu
      _ = _ := by ring
  have hpp' :
      (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
          (μ₁ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) ≤
        ((J + μ₁) / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    calc (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
            (μ₁ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2)
        = ((J + μ₁) / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := by ring
      _ ≤ _ := hpp
  linarith

private lemma abs_functionalI2_le {ρ μ J δ ξ b η : ℝ} (μ₁ : ℝ)
    (hρ : 0 < ρ) (hμ : μ ≠ 0) (hJ : 0 < J) (hμ₁ : 0 ≤ μ₁)
    (U : EnergySpace ρ μ J δ ξ b η) :
    let (_, _, φ, ψ, _) := U.toState
    |functionalI2 μ₁ U| ≤
      (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (U.toState.2.1 x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        ((J + μ₁ + ρ * (b ^ 2 / μ ^ 2)) / 2) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  rw [functionalI2_eq_inner]
  dsimp only
  set w := ellipticMultiplierW b μ (h10Val φ)
  have h1 : |J * ⟪ψ, h10Val φ⟫_ℝ| ≤
      (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := by
    rw [abs_mul, abs_of_pos hJ]
    have hb := mul_le_mul_of_nonneg_left (abs_inner_le_half_sq_sum ψ (h10Val φ)) hJ.le
    linarith
  have h2 : |ρ * ⟪v, h10Val w⟫_ℝ| ≤
      (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (ρ / 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val w x) ^ 2) := by
    rw [abs_mul, abs_of_pos hρ]
    have hb := mul_le_mul_of_nonneg_left (abs_inner_le_half_sq_sum v (h10Val w)) hρ.le
    linarith
  have h3 : |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| =
      (μ₁ / 2) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral, abs_of_nonneg]
    exact mul_nonneg (by linarith) (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  have hw := integral_h10Val_ellipticMultiplierW_le b μ (h10Val φ)
  have hp := poincare_h10_sq φ
  have hw_phi : ∫ x in Ioo (0 : ℝ) 1, (h10Val w x) ^ 2 ≤
      (b ^ 2 / μ ^ 2) * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 :=
    hw.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have htri :
      |J * ⟪ψ, h10Val φ⟫_ℝ + ρ * ⟪v, h10Val w⟫_ℝ + (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| ≤
        |J * ⟪ψ, h10Val φ⟫_ℝ| + |ρ * ⟪v, h10Val w⟫_ℝ| +
          |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := by
    calc |J * ⟪ψ, h10Val φ⟫_ℝ + ρ * ⟪v, h10Val w⟫_ℝ + (μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ|
        ≤ |J * ⟪ψ, h10Val φ⟫_ℝ + ρ * ⟪v, h10Val w⟫_ℝ| +
            |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := abs_add_le _ _
      _ ≤ (|J * ⟪ψ, h10Val φ⟫_ℝ| + |ρ * ⟪v, h10Val w⟫_ℝ|) +
            |(μ₁ / 2) * ⟪h10Val φ, h10Val φ⟫_ℝ| := add_le_add (abs_add_le _ _) le_rfl
  have hmw := mul_le_mul_of_nonneg_left hw_phi (show 0 ≤ ρ / 2 by positivity)
  have hmp := mul_le_mul_of_nonneg_left hp (show 0 ≤ (J + μ₁) / 2 by linarith)
  linarith

private lemma abs_functionalI3_le {ρ μ J δ ξ b η : ℝ}
    (hJ : 0 < J) (hξ : 0 < ξ) (U : EnergySpace ρ μ J δ ξ b η) :
    let (u, v, φ, ψ, _) := U.toState
    |functionalI3 U| ≤
      (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (J * b ^ 2 / (2 * ξ)) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (J / 2) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) := by
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  rw [functionalI3_eq_inner]
  dsimp only
  set S : L2Space := (b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ
  have hS_sq : ‖S‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
      Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
      Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 : |J * ⟪S, ψ⟫_ℝ| ≤
      (J / 2) * ‖S‖ ^ 2 + (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    rw [abs_mul, abs_of_pos hJ, ← l2_norm_sq_eq_integral]
    have hcs := abs_real_inner_le_norm S ψ
    nlinarith [sq_nonneg (‖S‖ - ‖ψ‖)]
  have h2 : |(b * J / Real.sqrt ξ) * ⟪h10Deriv φ, v⟫_ℝ| ≤
      (J * b ^ 2 / (2 * ξ)) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (J / 2) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) := by
    rw [abs_mul, ← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
    have hsξ : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
    have hcs := abs_real_inner_le_norm (h10Deriv φ) v
    have habs_sq : |b * J / Real.sqrt ξ| ^ 2 = b ^ 2 * J ^ 2 / ξ := by
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hξ.le]
    have hmul : |b * J / Real.sqrt ξ| * |⟪h10Deriv φ, v⟫_ℝ| ≤
        |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have hsq : |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) ≤
        (J * b ^ 2 / (2 * ξ)) * ‖h10Deriv φ‖ ^ 2 + (J / 2) * ‖v‖ ^ 2 := by
      have h0 : 0 ≤ (|b * J / Real.sqrt ξ| * ‖h10Deriv φ‖ - J * ‖v‖) ^ 2 / (2 * J) := by positivity
      have hid : (|b * J / Real.sqrt ξ| * ‖h10Deriv φ‖ - J * ‖v‖) ^ 2 / (2 * J) =
          (J * b ^ 2 / (2 * ξ)) * ‖h10Deriv φ‖ ^ 2 + (J / 2) * ‖v‖ ^ 2 -
            |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) := by
        calc (|b * J / Real.sqrt ξ| * ‖h10Deriv φ‖ - J * ‖v‖) ^ 2 / (2 * J)
            = (|b * J / Real.sqrt ξ| ^ 2 * ‖h10Deriv φ‖ ^ 2 + J ^ 2 * ‖v‖ ^ 2) / (2 * J) -
                |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) := by
                  field_simp [hJ.ne']; ring
          _ = (b ^ 2 * J ^ 2 / ξ * ‖h10Deriv φ‖ ^ 2 + J ^ 2 * ‖v‖ ^ 2) / (2 * J) -
                |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) := by rw [habs_sq]
          _ = (J * b ^ 2 / (2 * ξ)) * ‖h10Deriv φ‖ ^ 2 + (J / 2) * ‖v‖ ^ 2 -
                |b * J / Real.sqrt ξ| * (‖h10Deriv φ‖ * ‖v‖) := by
                  field_simp [hJ.ne', hξ.ne']
      linarith
    exact hmul.trans hsq
  have htri : |J * ⟪S, ψ⟫_ℝ + (b * J / Real.sqrt ξ) * ⟪h10Deriv φ, v⟫_ℝ| ≤
      |J * ⟪S, ψ⟫_ℝ| + |(b * J / Real.sqrt ξ) * ⟪h10Deriv φ, v⟫_ℝ| := abs_add_le _ _
  rw [hS_sq] at h1
  linarith

private lemma norm_mulQL2_apply_le (g : L2Space) : ‖mulQL2 g‖ ≤ 2 * ‖g‖ := by
  have hsq : ‖mulQL2 g‖ ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
    rw [l2_norm_sq_eq_integral, mul_pow, l2_norm_sq_eq_integral]
    have hi1 : Integrable (fun x => (mulQL2 g x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (mulQL2 g)).norm.integrable_sq
    have hig : Integrable (fun x => (g x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).norm.integrable_sq
    change ∫ x, (mulQL2 g x) ^ 2 ∂unitIntervalMeasure ≤
      (2 : ℝ) ^ 2 * ∫ x, (g x) ^ 2 ∂unitIntervalMeasure
    rw [← integral_const_mul ((2 : ℝ) ^ 2)]
    refine integral_mono_ae hi1 (hig.const_mul _) ?_
    filter_upwards [mulQL2_ae_eq g, ae_restrict_mem measurableSet_Ioo] with x hx hI
    have hq : |multiplierQ x| ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_multiplierQ_le_two hI.1.le hI.2.le) 2
    rw [hx, mul_pow, ← sq_abs (multiplierQ x)]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma abs_boundaryMultPhi_le {ρ μ J δ ξ b η : ℝ} (U : EnergySpace ρ μ J δ ξ b η) :
    |boundaryMultPhi U| ≤
      (∫ x in Ioo (0 : ℝ) 1, (U.toState.2.2.2.1 x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, (h10Deriv U.toState.2.2.1 x) ^ 2) := by
  rw [boundaryMultPhi_eq_inner]
  have hcs := abs_real_inner_le_norm (mulQL2 U.toState.2.2.2.1) (h10Deriv U.toState.2.2.1)
  have hnorm : ‖mulQL2 U.toState.2.2.2.1‖ ≤ 2 * ‖U.toState.2.2.2.1‖ :=
    norm_mulQL2_apply_le _
  have hsq : 2 * ‖U.toState.2.2.2.1‖ * ‖h10Deriv U.toState.2.2.1‖ ≤
      ‖U.toState.2.2.2.1‖ ^ 2 + ‖h10Deriv U.toState.2.2.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U.toState.2.2.2.1‖ - ‖h10Deriv U.toState.2.2.1‖)]
  have h1 : ‖mulQL2 U.toState.2.2.2.1‖ * ‖h10Deriv U.toState.2.2.1‖ ≤
      ‖U.toState.2.2.2.1‖ ^ 2 + ‖h10Deriv U.toState.2.2.1‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans hsq
  rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  exact hcs.trans h1

private lemma abs_boundaryMultU_le {ρ μ J δ ξ b η : ℝ} (hξ : 0 < ξ) (hb : b ≠ 0)
    (U : EnergySpace ρ μ J δ ξ b η) :
    |boundaryMultU U| ≤
      (∫ x in Ioo (0 : ℝ) 1, (U.toState.2.1 x) ^ 2) +
        (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv U.toState.2.2.1 x) ^ 2) +
        (3 * ξ / b ^ 2) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv U.toState.1 x +
              Real.sqrt ξ * h10Val U.toState.2.2.1 x) ^ 2) := by
  rw [boundaryMultU_eq_inner]
  have hcs := abs_real_inner_le_norm (mulQL2 U.toState.2.1) (h10Deriv U.toState.1)
  have hnorm : ‖mulQL2 U.toState.2.1‖ ≤ 2 * ‖U.toState.2.1‖ :=
    norm_mulQL2_apply_le _
  have hsq : 2 * ‖U.toState.2.1‖ * ‖h10Deriv U.toState.1‖ ≤
      ‖U.toState.2.1‖ ^ 2 + ‖h10Deriv U.toState.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U.toState.2.1‖ - ‖h10Deriv U.toState.1‖)]
  have h1 : ‖mulQL2 U.toState.2.1‖ * ‖h10Deriv U.toState.1‖ ≤
      ‖U.toState.2.1‖ ^ 2 + ‖h10Deriv U.toState.1‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans hsq
  rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral] at h1
  have hux := ux_sq_le_coupled_and_phix_sq hξ hb U.toState.1 U.toState.2.2.1
  linarith [hcs.trans h1]

private lemma functionalI4_nonneg_and_le {ρ μ J δ ξ b η : ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    0 ≤ functionalI4 τ U ∧
      functionalI4 τ U ≤ ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure := by
  set z := U.toState.2.2.2.2
  rw [functionalI4_eq_inner, real_inner_self_eq_norm_sq, norm_sq_delayWeightL2_eq]
  have hi_w : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.2) * (z p) ^ 2)
      unitSquareMeasure := by
    have h := (Lp.memLp (delayWeightL2 τ z)).norm.integrable_sq
    refine h.congr ?_
    filter_upwards [delayWeightL2_ae_eq τ z] with p hp
    rw [Real.norm_eq_abs, sq_abs, hp, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hi_z : Integrable (fun p : ℝ × ℝ => (z p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z).norm.integrable_sq
  refine ⟨integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (sq_nonneg _), ?_⟩
  refine integral_mono_ae hi_w hi_z ?_
  have h2 : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ p ∂unitSquareMeasure, p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [unitSquareMeasure_def, unitIntervalMeasure_def]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
      (ae_of_all _ fun _ => h2)
  filter_upwards [hae] with p hp
  have hexp : Real.exp (-2 * τ * p.2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hp.1]
  exact mul_le_of_le_one_left (sq_nonneg _) hexp

/-- **Lemma 4.7 (`\label{L:4:7}`), upper perturbation bound**: under `\eqref{2:2}`, for any
nonnegative parameters `(N, cφ, cu)` and `τ > 0`, there exists `C̃ > 0` depending only on the
system parameters and `(N, cφ, cu)` such that `|ℒ(U) - M E(U)| ≤ C̃ E(U)` for all `U ∈ ℋ`. -/
theorem lyapunovFunctional_sub_energy_le {ρ μ J δ ξ b η τ μ₁ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hf_pot : NonlinearityPotential f)
    {N cφ cu : ℝ} (hN : 0 ≤ N) (hcφ : 0 ≤ cφ) (hcu : 0 ≤ cu) :
    ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ (M : ℝ) (U : EnergySpace ρ μ J δ ξ b η),
        |lyapunovFunctional τ μ₁ f M N cφ cu U -
            M * porousElasticEnergy ρ μ J δ ξ b η f U| ≤
          C_tilde * porousElasticEnergy ρ μ J δ ξ b η f U := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hη : (0 : ℝ) < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  set s := Real.sqrt ξ * lyapunovBeta μ ξ b / 8
  have hs_nn : 0 ≤ s := by
    have := (lyapunovBeta_pos hb hb_bound).le
    positivity
  set α₁ : ℝ := s + N + J / ρ + 2 * cu / ρ
  set α₂ : ℝ := s + N + 1 + 2 * cφ / J
  set α₃ : ℝ :=
    (2 * s / δ) * ((J + μ₁) / 2 + ρ * ξ ^ 2 / b ^ 2) +
      (N / δ) * (J + μ₁ + ρ * (b ^ 2 / μ ^ 2)) +
      J * b ^ 2 / (δ * ξ) + 2 * cφ / δ + 4 * cu * ξ ^ 2 / (δ * b ^ 2)
  set α₄ : ℝ := 3 * s * ρ * ξ / b ^ 2 + J + 6 * cu * ξ / b ^ 2
  set α₅ : ℝ := 2 / η
  set C_tilde : ℝ := max α₁ (max α₂ (max α₃ (max α₄ α₅)))
  have hCt_pos : 0 < C_tilde := by
    have hα₅ : 0 < α₅ := by positivity
    exact lt_of_lt_of_le hα₅ (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨C_tilde, hCt_pos, fun M U => ?_⟩
  have hdiff : lyapunovFunctional τ μ₁ f M N cφ cu U - M * porousElasticEnergy ρ μ J δ ξ b η f U =
      s * functionalI1 μ₁ U + N * functionalI2 μ₁ U + functionalI3 U +
        cφ * boundaryMultPhi U + cu * boundaryMultU U + functionalI4 τ U := by
    rw [lyapunovFunctional]
    dsimp only [s]
    ring
  rw [hdiff]
  have hI1 := mul_le_mul_of_nonneg_left (abs_functionalI1_le μ₁ hρ hJ hξ hb hμ₁.le U) hs_nn
  have hI2 := mul_le_mul_of_nonneg_left (abs_functionalI2_le μ₁ hρ hμ.ne' hJ hμ₁.le U) hN
  have hI3 := abs_functionalI3_le hJ hξ U
  have hbPhi := mul_le_mul_of_nonneg_left (abs_boundaryMultPhi_le U) hcφ
  have hbU := mul_le_mul_of_nonneg_left (abs_boundaryMultU_le hξ hb U) hcu
  have hI4 := functionalI4_nonneg_and_le hτ.le U
  have hI4_abs : |functionalI4 τ U| ≤ ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure := by
    rw [abs_of_nonneg hI4.1]; exact hI4.2
  have htri :
      |s * functionalI1 μ₁ U + N * functionalI2 μ₁ U + functionalI3 U +
          cφ * boundaryMultPhi U + cu * boundaryMultU U + functionalI4 τ U| ≤
        s * |functionalI1 μ₁ U| + N * |functionalI2 μ₁ U| + |functionalI3 U| +
          cφ * |boundaryMultPhi U| + cu * |boundaryMultU U| + |functionalI4 τ U| := by
    have hab1 : |s * functionalI1 μ₁ U| = s * |functionalI1 μ₁ U| := by
      rw [abs_mul, abs_of_nonneg hs_nn]
    have hab2 : |N * functionalI2 μ₁ U| = N * |functionalI2 μ₁ U| := by
      rw [abs_mul, abs_of_nonneg hN]
    have hab4 : |cφ * boundaryMultPhi U| = cφ * |boundaryMultPhi U| := by
      rw [abs_mul, abs_of_nonneg hcφ]
    have hab5 : |cu * boundaryMultU U| = cu * |boundaryMultU U| := by
      rw [abs_mul, abs_of_nonneg hcu]
    rw [← hab1, ← hab2, ← hab4, ← hab5]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  set V_int := ∫ x in Ioo (0 : ℝ) 1, (U.toState.2.1 x) ^ 2
  set Psi_int := ∫ x in Ioo (0 : ℝ) 1, (U.toState.2.2.2.1 x) ^ 2
  set PhiX_int := ∫ x in Ioo (0 : ℝ) 1, (h10Deriv U.toState.2.2.1 x) ^ 2
  set S_int := ∫ x in Ioo (0 : ℝ) 1,
    (b / Real.sqrt ξ * h10Deriv U.toState.1 x + Real.sqrt ξ * h10Val U.toState.2.2.1 x) ^ 2
  set Z_int := ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure
  have hV_nn : 0 ≤ V_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hPsi_nn : 0 ≤ Psi_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hPhiX_nn : 0 ≤ PhiX_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hS_nn : 0 ≤ S_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hZ_nn : 0 ≤ Z_int := integral_nonneg (μ := unitSquareMeasure) fun _ => sq_nonneg _
  have hsum_coeff :
      s * ((ρ / 2) * V_int + (J / 2) * Psi_int +
          ((J + μ₁) / 2 + ρ * ξ ^ 2 / b ^ 2) * PhiX_int + (3 * ρ * ξ / (2 * b ^ 2)) * S_int) +
        N * ((ρ / 2) * V_int + (J / 2) * Psi_int +
          ((J + μ₁ + ρ * (b ^ 2 / μ ^ 2)) / 2) * PhiX_int) +
        ((J / 2) * V_int + (J / 2) * Psi_int +
          (J * b ^ 2 / (2 * ξ)) * PhiX_int + (J / 2) * S_int) +
        cφ * (Psi_int + PhiX_int) +
        cu * (V_int + (2 * ξ ^ 2 / b ^ 2) * PhiX_int + (3 * ξ / b ^ 2) * S_int) +
        Z_int =
        α₁ * ((ρ / 2) * V_int) + α₂ * ((J / 2) * Psi_int) + α₃ * ((δ / 2) * PhiX_int) +
          α₄ * ((1 / 2) * S_int) + α₅ * ((η / 2) * Z_int) := by
    dsimp only [α₁, α₂, α₃, α₄, α₅]
    field_simp [hρ.ne', hJ.ne', hδ.ne', hη.ne', hξ.ne', hb]
    ring
  have hc1 : α₁ ≤ C_tilde := le_max_left _ _
  have hc2 : α₂ ≤ C_tilde := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : α₃ ≤ C_tilde :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc4 : α₄ ≤ C_tilde :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hc5 : α₅ ≤ C_tilde :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have he := half_coupled_energy_le hf_pot U
  have ht1 : α₁ * ((ρ / 2) * V_int) ≤ C_tilde * ((ρ / 2) * V_int) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have ht2 : α₂ * ((J / 2) * Psi_int) ≤ C_tilde * ((J / 2) * Psi_int) :=
    mul_le_mul_of_nonneg_right hc2 (by positivity)
  have ht3 : α₃ * ((δ / 2) * PhiX_int) ≤ C_tilde * ((δ / 2) * PhiX_int) :=
    mul_le_mul_of_nonneg_right hc3 (by positivity)
  have ht4 : α₄ * ((1 / 2) * S_int) ≤ C_tilde * ((1 / 2) * S_int) :=
    mul_le_mul_of_nonneg_right hc4 (by positivity)
  have ht5 : α₅ * ((η / 2) * Z_int) ≤ C_tilde * ((η / 2) * Z_int) :=
    mul_le_mul_of_nonneg_right hc5 (by positivity)
  have hE_mul := mul_le_mul_of_nonneg_left he hCt_pos.le
  change C_tilde * ((1 / 2 : ℝ) *
      (ρ * V_int + J * Psi_int + δ * PhiX_int + S_int + η * Z_int)) ≤
    C_tilde * porousElasticEnergy ρ μ J δ ξ b η f U at hE_mul
  linarith

/-- **Lemma 4.7 (`\label{L:4:7}`, `\eqref{4:32}`)**: for any `N, cφ, cu ≥ 0` and sufficiently
large `M`, there exist `γ₁, γ₂ > 0` such that `γ₁ E(U) ≤ ℒ(U) ≤ γ₂ E(U)` for all `U ∈ ℋ`. -/
theorem lyapunovFunctional_equiv {ρ μ J δ ξ b η τ μ₁ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hf_pot : NonlinearityPotential f)
    {N cφ cu : ℝ} (hN : 0 ≤ N) (hcφ : 0 ≤ cφ) (hcu : 0 ≤ cu) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M →
        ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ 0 < γ₂ ∧
          ∀ U : EnergySpace ρ μ J δ ξ b η,
            γ₁ * porousElasticEnergy ρ μ J δ ξ b η f U ≤
              lyapunovFunctional τ μ₁ f M N cφ cu U ∧
            lyapunovFunctional τ μ₁ f M N cφ cu U ≤
              γ₂ * porousElasticEnergy ρ μ J δ ξ b η f U := by
  obtain ⟨C_tilde, hCt, hsub⟩ := lyapunovFunctional_sub_energy_le
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) (f := f)
    hτ hμ₁ hf_pot hN hcφ hcu
  refine ⟨C_tilde + 1, by linarith, fun M hM => ?_⟩
  refine ⟨M - C_tilde, M + C_tilde, by linarith, by linarith, fun U => ?_⟩
  have h := abs_le.mp (hsub M U)
  constructor <;> linarith

end Papers.arxiv_2212_03585

end
