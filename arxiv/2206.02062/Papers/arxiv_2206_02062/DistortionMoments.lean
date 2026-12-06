module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.OpticalClippingAndPower
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Nonlinear Distortion Model, Bussgang Gain, and First Moment (`arXiv:2206.02062v1`)

Formalization of Section 3 (combined clipped PQ-SPAD nonlinearity, Bussgang decomposition,
Proposition 1 `spadGainClosed`, and Proposition 2 `spadMeanClosed`, Eqs. (20)–(37)) of
*Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*
(`arXiv:2206.02062v1`) under standard Lean axioms
(`SPAD_OFDM.tex`, Section 3, lines 158–257, Propositions 1–2, Eqs. (20)–(37)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. Combined Clipped PQ-SPAD Nonlinearity and Bussgang Model -/

section BussgangModel

/-- Linear photon-rate slope parameter $\psi_1 = \mathcal{C}_{\mathrm{s}} \delta$. -/
@[nolint defsWithUnderscore]
def spadCoeffPsi1 (cs δ : ℝ) : ℝ := cs * δ

/-- Definitional formula for `spadCoeffPsi1`. -/
theorem spadCoeffPsi1_def (cs δ : ℝ) : spadCoeffPsi1 cs δ = cs * δ := by rfl

/-- Constant photon-rate offset $\psi_2 = \mathcal{C}_{\mathrm{s}} P_{\mathrm{bias}} +
\mathcal{C}_{\mathrm{n}}$. -/
@[nolint defsWithUnderscore]
def spadCoeffPsi2 (cs pBias cn : ℝ) : ℝ := cs * pBias + cn

/-- Definitional formula for `spadCoeffPsi2`. -/
theorem spadCoeffPsi2_def (cs pBias cn : ℝ) : spadCoeffPsi2 cs pBias cn = cs * pBias + cn := by rfl

/-- Unclipped PQ-SPAD response kernel
$x \mapsto (\psi_1 x + \psi_2) T_{\mathrm{s}} \exp[-(\psi_1 x + \psi_2)\tau_{\mathrm{d}} /
N_{\mathrm{a}}]$. -/
@[nolint defsWithUnderscore]
def spadDistortCore (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) : ℝ :=
  (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na))

/-- Function-level definitional formula for `spadDistortCore`. -/
theorem spadDistortCore_def (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) :
    spadDistortCore ψ₁ ψ₂ Ts τd Na =
      fun x ↦ (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) := by rfl

/-- Pointwise evaluation formula for `spadDistortCore`. -/
@[simp, grind =]
theorem spadDistortCore_apply (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistortCore ψ₁ ψ₂ Ts τd Na x =
      (ψ₁ * x + ψ₂) * Ts * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) := by rfl

/-- Continuity of the unclipped PQ-SPAD response kernel `spadDistortCore`. -/
@[fun_prop]
theorem continuous_spadDistortCore (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) :
    Continuous (spadDistortCore ψ₁ ψ₂ Ts τd Na) := by rw [spadDistortCore_def]; fun_prop

/-- Combined transmitter-clipped and PQ-SPAD nonlinear distortion $\mu_{\mathrm{a}}(x)$. -/
@[nolint defsWithUnderscore]
def spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) : ℝ :=
  spadDistortCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x)

/-- Function-level definitional formula for `spadDistort`. -/
theorem spadDistort_def (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na =
      fun x ↦ spadDistortCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x) := by rfl

/-- Pointwise evaluation formula for `spadDistort`. -/
@[simp, grind =]
theorem spadDistort_apply (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      spadDistortCore ψ₁ ψ₂ Ts τd Na (ofdmClip κb κt hκ x) := by rfl

/-- Continuity of the combined nonlinear distortion `spadDistort`. -/
@[fun_prop]
theorem continuous_spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Continuous (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) :=
  (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).comp (continuous_ofdmClip κb κt hκ)

/-- Representation of `spadDistort` as the `clippedLift` of `spadDistortCore`. -/
theorem spadDistort_eq_clippedLift (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na = clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na) := by
  ext x; rw [spadDistort_apply]
  change _ = ProbabilityTheory.clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na) x
  rw [ProbabilityTheory.clippedLift_apply]
  split_ifs with h1 h2
  · rw [ofdmClip_of_le hκ h1]
  · rw [ofdmClip_of_ge hκ h2]
  · rw [ofdmClip_of_mem_Icc hκ ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩]

/-- Connection between `spadDistort` and `pqArraySpadMean ∘ incidentPhotonRate ∘
txOpticalSignal`. -/
theorem spadDistort_eq_pqArraySpadMean (cs cn pMin pMax κb κt : ℝ) (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistort (spadCoeffPsi1 cs (txScale pMin pMax κb κt))
        (spadCoeffPsi2 cs (txBias pMin pMax κb κt) cn) κb κt hκ Ts τd Na x =
      pqArraySpadMean
        (incidentPhotonRate cs cn (txOpticalSignal pMin pMax κb κt hκ x)) Ts τd Na := by
  rw [spadDistort_apply, spadDistortCore_apply, spadCoeffPsi1_def, spadCoeffPsi2_def,
    pqArraySpadMean_def, incidentPhotonRate_def, txOpticalSignal_apply]
  ring_nf

/-- Square-integrability of `spadDistort` under the standard Gaussian law `N(0, 1)`. -/
theorem memLp_two_spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    MemLp (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) 2 (gaussianReal 0 1) := by
  rw [spadDistort_eq_clippedLift]
  exact memLp_two_clippedLift_gaussianReal hκ
    (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).continuousOn

/-- Integrability of `spadDistort` under `N(0, 1)`. -/
theorem integrable_spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Integrable (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) (gaussianReal 0 1) :=
  (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na).integrable one_le_two

/-- Integrability of `x * spadDistort ... x` under `N(0, 1)`. -/
theorem integrable_mul_spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Integrable (fun x ↦ x * spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x) (gaussianReal 0 1) := by
  rw [spadDistort_eq_clippedLift]
  exact integrable_mul_clippedLift_gaussianReal hκ
    (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).continuousOn

/-- Integrability of `spadDistort ... x ^ 2` under `N(0, 1)`. -/
theorem integrable_sq_spadDistort (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Integrable (fun x ↦ spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x ^ 2) (gaussianReal 0 1) :=
  (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na).integrable_sq

/-- Bussgang linear gain factor $\alpha$ for the combined clipped PQ-SPAD nonlinearity. -/
@[nolint defsWithUnderscore]
def spadBussgangGain (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) : ℝ :=
  bussgangGain (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na)

/-- Definitional formula for `spadBussgangGain`. -/
theorem spadBussgangGain_def (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na =
      bussgangGain (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) := by rfl

/-- Bussgang distortion-induced noise $w_{\mathrm{d}}(x) = \mu_{\mathrm{a}}(x) - \alpha x$. -/
@[nolint defsWithUnderscore]
def spadDistortNoise (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) : ℝ :=
  bussgangNoise (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) x

/-- Function-level definitional formula for `spadDistortNoise`. -/
theorem spadDistortNoise_def (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na =
      bussgangNoise (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) := by rfl

/-- Pointwise evaluation formula for `spadDistortNoise`. -/
@[simp, grind =]
theorem spadDistortNoise_apply (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      bussgangNoise (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) x := by rfl

/-- Continuity of the Bussgang distortion noise `spadDistortNoise`. -/
@[fun_prop]
theorem continuous_spadDistortNoise (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    Continuous (spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na) := by
  have hfn : spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na =
      fun x ↦ spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x -
        spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na * x := by
    ext x
    rw [spadDistortNoise_apply]
    change ProbabilityTheory.bussgangNoise _ x = _
    rw [ProbabilityTheory.bussgangNoise_apply, spadBussgangGain_def]
  rw [hfn]
  exact (continuous_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na).sub (continuous_const.mul continuous_id)

/-- Square-integrability of `spadDistortNoise` under `N(0, 1)`. -/
theorem memLp_two_spadDistortNoise (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    MemLp (spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na) 2 (gaussianReal 0 1) := by
  rw [spadDistortNoise_def]
  exact memLp_two_bussgangNoise (memLp_two_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na)

/-- Bussgang decomposition $\mu_{\mathrm{a}}(x) = \alpha x + w_{\mathrm{d}}(x)$. -/
theorem spadDistort_eq_bussgang (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x =
      spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na * x +
        spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na x := by
  rw [spadDistortNoise_apply]
  change _ = _ + ProbabilityTheory.bussgangNoise _ x
  rw [ProbabilityTheory.bussgangNoise_apply, spadBussgangGain_def]; ring

/-- Bussgang orthogonality: $\mathbb{E}[x\,w_{\mathrm{d}}(x)] = 0$ under $x \sim N(0, 1)$. -/
theorem spadDistortNoise_orthogonal (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ) :
    ∫ x, x * spadDistortNoise ψ₁ ψ₂ κb κt hκ Ts τd Na x ∂(gaussianReal 0 1) = 0 := by
  rw [spadDistortNoise_def]
  exact bussgang_orthogonality (integrable_mul_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na)

/-- Uniqueness characterization of `spadBussgangGain`: $\mathbb{E}[x(\mu_{\mathrm{a}}(x) -
\alpha x)] = 0$ holds iff $\alpha = \text{spadBussgangGain}$. -/
theorem spadDistortNoise_orthogonal_iff (ψ₁ ψ₂ κb κt : ℝ) (hκ : κb ≤ κt) (Ts τd : ℝ) (Na : ℕ)
    (α : ℝ) :
    ∫ x, x * (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x - α * x) ∂(gaussianReal 0 1) = 0 ↔
      α = spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na := by
  rw [spadBussgangGain_def]
  exact bussgang_orthogonality_iff (integrable_mul_spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) α

end BussgangModel

/-! ### 2. Shared Exponential and Gaussian Density Helpers -/

section Helpers

private lemma sqrt_two_pi_ne_zero : Real.sqrt (2 * Real.pi) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma sqrt_two_pi_mul_stdGaussPDF (u : ℝ) :
    Real.sqrt (2 * Real.pi) * stdGaussPDF u = Real.exp (-(u ^ 2 / 2)) := by
  rw [stdGaussPDF_eq, ← mul_assoc, mul_inv_cancel₀ sqrt_two_pi_ne_zero, one_mul, neg_div]

private lemma exp_sq_div_two_eq (ψ₁ τd : ℝ) (Na : ℕ) :
    (ψ₁ * τd / Na) ^ 2 / 2 = ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2) := by
  rw [div_pow, mul_pow, div_div, mul_comm ((Na : ℝ) ^ 2) 2]

private lemma exp_add_sq_div_two (ψ₁ ψ₂ τd : ℝ) (Na : ℕ) :
    Real.exp (-(ψ₂ * τd / Na)) * Real.exp ((ψ₁ * τd / Na) ^ 2 / 2) =
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) := by
  rw [← Real.exp_add, exp_sq_div_two_eq]

private lemma exp_tilted_mul_pdf (ψ₁ ψ₂ κ τd : ℝ) (Na : ℕ) :
    Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 (κ + ψ₁ * τd / Na)) =
      Real.exp (-(κ ^ 2 / 2) - τd / Na * (ψ₁ * κ + ψ₂)) := by
  rw [← stdGaussPDF_apply, sqrt_two_pi_mul_stdGaussPDF, ← Real.exp_add]; congr 1; ring

private lemma exp_tilted_split (ψ₁ ψ₂ κ τd : ℝ) (Na : ℕ) :
    Real.exp (-(κ ^ 2 / 2) - τd / Na * (ψ₁ * κ + ψ₂)) =
      Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * κ ^ 2) - ψ₁ * τd * κ / Na) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma spadDistortCore_mul_stdGaussPDF (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (κ : ℝ) :
    spadDistortCore ψ₁ ψ₂ Ts τd Na κ * stdGaussPDF κ =
      (ψ₁ * κ + ψ₂) * Ts / Real.sqrt (2 * Real.pi) *
        Real.exp (-((ψ₁ * κ + ψ₂) * τd / Na) - 1 / 2 * κ ^ 2) := by
  rw [spadDistortCore_apply, stdGaussPDF_eq]
  have hexp : Real.exp (-((ψ₁ * κ + ψ₂) * τd / Na)) * Real.exp (-κ ^ 2 / 2) =
      Real.exp (-((ψ₁ * κ + ψ₂) * τd / Na) - 1 / 2 * κ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination ((ψ₁ * κ + ψ₂) * Ts * (Real.sqrt (2 * Real.pi))⁻¹) * hexp

private lemma exp_neg_tilted_mul_stdGaussPDF (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    spadDistortCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x =
      (Ts * ψ₁ / Real.sqrt (2 * Real.pi)) *
          (x * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2)) +
        (Ts * ψ₂ / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2) := by
  rw [spadDistortCore_mul_stdGaussPDF]
  have hexp : Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - 1 / 2 * x ^ 2) =
      Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2) := by congr 1; ring
  rw [hexp]; ring

private lemma intervalIntegral_add_const_mul {f g : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, c₁ * f x + c₂ * g x) = c₁ * (∫ x in a..b, f x) + c₂ * (∫ x in a..b, g x) := by
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable a b).const_mul c₁)
    ((hg.intervalIntegrable a b).const_mul c₂), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end Helpers

/-! ### 3. Proposition 1: Closed-Form Bussgang Gain Factor -/

section Proposition1

/-- Boundary auxiliary function $g(\kappa) = \sqrt{2\pi}(\kappa - \frac{\psi_1\tau_{\mathrm{d}}}
{N_{\mathrm{a}}}) f(\kappa + \frac{\psi_1\tau_{\mathrm{d}}}{N_{\mathrm{a}}})$. -/
@[nolint defsWithUnderscore]
def spadG (ψ₁ τd : ℝ) (Na : ℕ) (κ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (κ - ψ₁ * τd / Na) * stdGaussPDF (κ + ψ₁ * τd / Na)

/-- Definitional formula for `spadG`. -/
theorem spadG_def (ψ₁ τd : ℝ) (Na : ℕ) (κ : ℝ) :
    spadG ψ₁ τd Na κ =
      Real.sqrt (2 * Real.pi) * (κ - ψ₁ * τd / Na) * stdGaussPDF (κ + ψ₁ * τd / Na) := by rfl

/-- Exponential evaluation of `spadG`. -/
theorem spadG_eq_exp (ψ₁ τd : ℝ) (Na : ℕ) (κ : ℝ) :
    spadG ψ₁ τd Na κ = (κ - ψ₁ * τd / Na) * Real.exp (-(κ + ψ₁ * τd / Na) ^ 2 / 2) := by
  rw [spadG_def, mul_assoc, mul_comm (κ - ψ₁ * τd / Na), ← mul_assoc, sqrt_two_pi_mul_stdGaussPDF,
    mul_comm]; congr 2; ring

/-- Inner second-order tilted integral $\mathcal{W}_1$. -/
@[nolint defsWithUnderscore]
def spadW1 (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, x ^ 2 * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2)

/-- Definitional formula for `spadW1`. -/
theorem spadW1_def (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW1 ψ₁ ψ₂ κb κt τd Na =
      ∫ x in κb..κt, x ^ 2 * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2) := by rfl

/-- Reduction of `spadW1` to `expTiltedTwo`. -/
theorem spadW1_eq_expTiltedTwo (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW1 ψ₁ ψ₂ κb κt τd Na = Real.exp (-(ψ₂ * τd / Na)) * expTiltedTwo κb κt (ψ₁ * τd / Na) := by
  rw [spadW1_def]
  change _ = _ * ProbabilityTheory.expTiltedTwo κb κt (ψ₁ * τd / Na)
  rw [ProbabilityTheory.expTiltedTwo_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_left_comm (Real.exp (-(ψ₂ * τd / Na))), ← Real.exp_add]; congr 2; ring

/-- Closed form of `spadW1` in terms of `TauCeti.Real.erf` and `spadG`. -/
theorem spadW1_eq_erf (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW1 ψ₁ ψ₂ κb κt τd Na =
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (Real.sqrt (Real.pi / 2) * (1 + ψ₁ ^ 2 * τd ^ 2 / (Na : ℝ) ^ 2) *
            (TauCeti.Real.erf ((κt + ψ₁ * τd / Na) / Real.sqrt 2) -
              TauCeti.Real.erf ((κb + ψ₁ * τd / Na) / Real.sqrt 2)) +
          spadG ψ₁ τd Na κb - spadG ψ₁ τd Na κt) := by
  rw [spadW1_eq_expTiltedTwo]
  change _ * ProbabilityTheory.expTiltedTwo κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedTwo_eq_erf, ← mul_assoc, ← Real.exp_add,
    exp_sq_div_two_eq, spadG_eq_exp, spadG_eq_exp, div_pow, mul_pow]

/-- Closed form of `spadW1` in terms of `gaussianQ` and `Real.exp`. -/
theorem spadW1_eq (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW1 ψ₁ ψ₂ κb κt τd Na =
      Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
          (1 + (ψ₁ * τd / Na) ^ 2) *
          (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) +
        (κb - ψ₁ * τd / Na) * Real.exp (-(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂)) -
        (κt - ψ₁ * τd / Na) * Real.exp (-(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂)) := by
  rw [spadW1_eq_expTiltedTwo]
  change _ * ProbabilityTheory.expTiltedTwo κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedTwo_eq,
    ← exp_tilted_mul_pdf ψ₁ ψ₂ κb τd Na, ← exp_tilted_mul_pdf ψ₁ ψ₂ κt τd Na,
    ← exp_add_sq_div_two ψ₁ ψ₂ τd Na]
  ring

/-- Inner first-order tilted integral $\mathcal{W}_2$. -/
@[nolint defsWithUnderscore]
def spadW2 (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, x * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2)

/-- Definitional formula for `spadW2`. -/
theorem spadW2_def (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW2 ψ₁ ψ₂ κb κt τd Na =
      ∫ x in κb..κt, x * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2) := by rfl

/-- Reduction of `spadW2` to `expTiltedOne`. -/
theorem spadW2_eq_expTiltedOne (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW2 ψ₁ ψ₂ κb κt τd Na = Real.exp (-(ψ₂ * τd / Na)) * expTiltedOne κb κt (ψ₁ * τd / Na) := by
  rw [spadW2_def]
  change _ = _ * ProbabilityTheory.expTiltedOne κb κt (ψ₁ * τd / Na)
  rw [ProbabilityTheory.expTiltedOne_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_left_comm (Real.exp (-(ψ₂ * τd / Na))), ← Real.exp_add]; congr 2; ring

/-- Closed form of `spadW2` in terms of `stdGaussPDF` and `TauCeti.Real.erfc`. -/
theorem spadW2_eq_erfc (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW2 ψ₁ ψ₂ κb κt τd Na =
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (Real.sqrt (2 * Real.pi) * stdGaussPDF (κb + ψ₁ * τd / Na) -
          Real.sqrt (2 * Real.pi) * stdGaussPDF (κt + ψ₁ * τd / Na) +
          Real.sqrt (Real.pi / 2) * (ψ₁ * τd / Na) *
            TauCeti.Real.erfc ((κt + ψ₁ * τd / Na) / Real.sqrt 2) -
          Real.sqrt (Real.pi / 2) * (ψ₁ * τd / Na) *
            TauCeti.Real.erfc ((κb + ψ₁ * τd / Na) / Real.sqrt 2)) := by
  rw [spadW2_eq_expTiltedOne]
  change _ * ProbabilityTheory.expTiltedOne κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedOne_eq_erfc, ← mul_assoc, ← Real.exp_add,
    exp_sq_div_two_eq, sqrt_two_pi_mul_stdGaussPDF, sqrt_two_pi_mul_stdGaussPDF]
  congr 1
  rw [show -((κb + ψ₁ * τd / Na) ^ 2 / 2) = -(κb + ψ₁ * τd / Na) ^ 2 / 2 by ring,
    show -((κt + ψ₁ * τd / Na) ^ 2 / 2) = -(κt + ψ₁ * τd / Na) ^ 2 / 2 by ring]; ring

/-- Closed form of `spadW2` in terms of `Real.exp` and `gaussianQ`. -/
theorem spadW2_eq (ψ₁ ψ₂ κb κt τd : ℝ) (Na : ℕ) :
    spadW2 ψ₁ ψ₂ κb κt τd Na =
      Real.exp (-(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂)) -
        Real.exp (-(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂)) -
        Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na) +
          ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
          (ψ₁ * τd / Na) * (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) := by
  rw [spadW2_eq_expTiltedOne]
  change _ * ProbabilityTheory.expTiltedOne κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedOne_eq,
    ← exp_tilted_mul_pdf ψ₁ ψ₂ κb τd Na, ← exp_tilted_mul_pdf ψ₁ ψ₂ κt τd Na,
    ← exp_add_sq_div_two ψ₁ ψ₂ τd Na]
  ring

/-- Interior first-moment integral $\mathcal{W} = \int_{\kappa_{\mathrm{b}}}^{\kappa_{\mathrm{t}}}
x \mu_{\mathrm{a}}(x) f(x)\,\mathrm{d}x$. -/
@[nolint defsWithUnderscore]
def spadW (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, x * spadDistortCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x

/-- Definitional formula for `spadW`. -/
theorem spadW_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadW ψ₁ ψ₂ κb κt Ts τd Na =
      ∫ x in κb..κt, x * spadDistortCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x := by rfl

/-- Decomposition of $\mathcal{W}$ into $\mathcal{W}_1$ and $\mathcal{W}_2$. -/
theorem spadW_eq (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadW ψ₁ ψ₂ κb κt Ts τd Na =
      (Ts * ψ₁ / Real.sqrt (2 * Real.pi)) * spadW1 ψ₁ ψ₂ κb κt τd Na +
        (Ts * ψ₂ / Real.sqrt (2 * Real.pi)) * spadW2 ψ₁ ψ₂ κb κt τd Na := by
  rw [spadW_def, spadW1_def, spadW2_def, ← intervalIntegral_add_const_mul
    (by fun_prop : Continuous fun x ↦ x ^ 2 * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2))
    (by fun_prop : Continuous fun x ↦ x * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_assoc x, exp_neg_tilted_mul_stdGaussPDF]; ring

/-- Closed-form Bussgang linear gain factor $\alpha$ of the clipped PQ-SPAD nonlinearity. -/
@[nolint defsWithUnderscore]
def spadGainClosed (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  (ψ₁ ^ 2 * τd * Ts / (Real.sqrt (2 * Real.pi) * Na)) *
      (Real.exp (-(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂)) -
        Real.exp (-(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂))) +
    ψ₁ * Ts * Real.exp (-(ψ₂ * τd / Na) + (ψ₁ ^ 2 * τd ^ 2) / (2 * Na ^ 2)) *
      (1 + (ψ₁ ^ 2 * τd ^ 2) / Na ^ 2 - ψ₂ * τd / Na) *
      (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na))

/-- Definitional formula for `spadGainClosed`. -/
theorem spadGainClosed_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadGainClosed ψ₁ ψ₂ κb κt Ts τd Na =
      (ψ₁ ^ 2 * τd * Ts / (Real.sqrt (2 * Real.pi) * Na)) *
          (Real.exp (-(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂)) -
            Real.exp (-(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂))) +
        ψ₁ * Ts * Real.exp (-(ψ₂ * τd / Na) + (ψ₁ ^ 2 * τd ^ 2) / (2 * Na ^ 2)) *
          (1 + (ψ₁ ^ 2 * τd ^ 2) / Na ^ 2 - ψ₂ * τd / Na) *
          (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) := by rfl

/-- Intermediate reduction expressing `spadBussgangGain` in terms of boundary terms and `spadW`. -/
theorem spadBussgangGain_eq_add_spadW (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) :
    spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na =
      (ψ₁ * κt + ψ₂) * Ts / Real.sqrt (2 * Real.pi) *
          Real.exp (-((ψ₁ * κt + ψ₂) * τd / Na) - 1 / 2 * κt ^ 2) -
        (ψ₁ * κb + ψ₂) * Ts / Real.sqrt (2 * Real.pi) *
          Real.exp (-((ψ₁ * κb + ψ₂) * τd / Na) - 1 / 2 * κb ^ 2) +
        spadW ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [spadBussgangGain_def]
  change ProbabilityTheory.bussgangGain (spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na) = _
  rw [ProbabilityTheory.bussgangGain_def, spadDistort_eq_clippedLift]
  change ∫ x, x * ProbabilityTheory.clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na) x ∂_ = _
  rw [ProbabilityTheory.integral_mul_clippedLift_gaussianReal hκ
      (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).continuousOn,
    ← stdGaussPDF_apply κt, ← stdGaussPDF_apply κb, spadDistortCore_mul_stdGaussPDF,
    spadDistortCore_mul_stdGaussPDF, spadW_def]

private lemma hasDerivAt_spadDistortCore (ψ₁ ψ₂ Ts τd : ℝ) (Na : ℕ) (x : ℝ) :
    HasDerivAt (spadDistortCore ψ₁ ψ₂ Ts τd Na)
      (ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na))) x := by
  rw [spadDistortCore_def]
  have h1 := ((hasDerivAt_id x).const_mul ψ₁).add_const ψ₂
  exact ((h1.mul_const Ts).mul ((h1.mul_const τd).div_const (Na : ℝ)).neg.exp).congr_deriv
    (by simp [id_eq]; ring)

/-- Stein derivative integral formula for `spadBussgangGain`:
$\alpha = \int_{\kappa_{\mathrm{b}}}^{\kappa_{\mathrm{t}}} \mu_{\mathrm{a}}'(x) f(x)\,
\mathrm{d}x$. -/
theorem spadBussgangGain_eq_integral_deriv (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) :
    spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na =
      ∫ x in κb..κt,
        ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
          Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * stdGaussPDF x := by
  have hcont : Continuous (fun x ↦ ψ₁ * Ts * (1 - (ψ₁ * x + ψ₂) * τd / Na) *
      Real.exp (-((ψ₁ * x + ψ₂) * τd / Na)) * gaussianPDFReal 0 1 x) := by
    rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
  rw [spadBussgangGain_def, spadDistort_eq_clippedLift]
  change ProbabilityTheory.bussgangGain
      (ProbabilityTheory.clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na)) = _
  rw [ProbabilityTheory.bussgangGain_clippedLift_eq_integral_deriv
    hκ (fun x _ ↦ hasDerivAt_spadDistortCore ψ₁ ψ₂ Ts τd Na x) (hcont.intervalIntegrable κb κt)]

/-- Closed-form Bussgang linear gain factor $\alpha$ of the clipped PQ-SPAD nonlinearity under
standard Gaussian input $x \sim N(0, 1)$. -/
theorem spadBussgangGain_eq_spadGainClosed (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) {Na : ℕ} (hNa : 0 < Na) :
    spadBussgangGain ψ₁ ψ₂ κb κt hκ Ts τd Na = spadGainClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_ne_zero
  have hNaR : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNa.ne'
  rw [spadBussgangGain_eq_add_spadW, spadW_eq, spadW1_eq, spadW2_eq, spadGainClosed_def,
    show -((ψ₁ * κt + ψ₂) * τd / Na) - 1 / 2 * κt ^ 2 =
      -(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂) by ring,
    show -((ψ₁ * κb + ψ₂) * τd / Na) - 1 / 2 * κb ^ 2 =
      -(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂) by ring]
  field_simp [hs, hNaR]; ring

/-- Closed-form Bussgang gain factor $\alpha_{\mathrm{id}}$ for an ideal linear receiver
($\tau_{\mathrm{d}} = 0$). -/
@[nolint defsWithUnderscore]
def spadGainIdeal (ψ₁ Ts κb κt : ℝ) : ℝ := ψ₁ * Ts * (gaussianQ κb - gaussianQ κt)

/-- Definitional formula for `spadGainIdeal`. -/
theorem spadGainIdeal_def (ψ₁ Ts κb κt : ℝ) :
    spadGainIdeal ψ₁ Ts κb κt = ψ₁ * Ts * (gaussianQ κb - gaussianQ κt) := by rfl

/-- Specialization of `spadGainClosed` to $\tau_{\mathrm{d}} = 0$, recovering `spadGainIdeal`. -/
theorem spadGainClosed_ideal (ψ₁ ψ₂ κb κt Ts : ℝ) (Na : ℕ) :
    spadGainClosed ψ₁ ψ₂ κb κt Ts 0 Na = spadGainIdeal ψ₁ Ts κb κt := by
  rw [spadGainClosed_def, spadGainIdeal_def]; simp

end Proposition1

/-! ### 4. Proposition 2: Closed-Form First Moment -/

section Proposition2

/-- Inner integral $\mathcal{M}_1 = \int_{\kappa_{\mathrm{b}}}^{\kappa_{\mathrm{t}}}
e^{-\frac{1}{2}x^2 - \frac{\psi_1\tau_{\mathrm{d}}}{N_{\mathrm{a}}}x}\,\mathrm{d}x$. -/
@[nolint defsWithUnderscore]
def spadM1 (ψ₁ κb κt τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, Real.exp (-(1 / 2 * x ^ 2) - ψ₁ * τd / Na * x)

/-- Definitional formula for `spadM1`. -/
theorem spadM1_def (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadM1 ψ₁ κb κt τd Na = ∫ x in κb..κt, Real.exp (-(1 / 2 * x ^ 2) - ψ₁ * τd / Na * x) := by rfl

/-- Reduction of `spadM1` to `expTiltedZero`. -/
theorem spadM1_eq_expTiltedZero (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadM1 ψ₁ κb κt τd Na = expTiltedZero κb κt (ψ₁ * τd / Na) := by
  rw [spadM1_def]
  change _ = ProbabilityTheory.expTiltedZero κb κt (ψ₁ * τd / Na)
  rw [ProbabilityTheory.expTiltedZero_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; congr 1; ring

/-- Closed form of `spadM1` in terms of `TauCeti.Real.erf`. -/
theorem spadM1_eq_erf (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadM1 ψ₁ κb κt τd Na =
      Real.sqrt (Real.pi / 2) * Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (TauCeti.Real.erf ((κt + ψ₁ * τd / Na) / Real.sqrt 2) -
          TauCeti.Real.erf ((κb + ψ₁ * τd / Na) / Real.sqrt 2)) := by
  rw [spadM1_eq_expTiltedZero]
  change ProbabilityTheory.expTiltedZero κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedZero_eq_erf, exp_sq_div_two_eq]

/-- Closed form of `spadM1` in terms of `ProbabilityTheory.gaussianQ`. -/
theorem spadM1_eq (ψ₁ κb κt τd : ℝ) (Na : ℕ) :
    spadM1 ψ₁ κb κt τd Na =
      Real.sqrt (2 * Real.pi) * Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2)) *
        (gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)) := by
  rw [spadM1_eq_expTiltedZero]
  change ProbabilityTheory.expTiltedZero κb κt (ψ₁ * τd / Na) = _
  rw [ProbabilityTheory.expTiltedZero_eq, exp_sq_div_two_eq]

/-- Interior first-moment integral $\mathcal{M} = \int_{\kappa_{\mathrm{b}}}^{\kappa_{\mathrm{t}}}
\mu_{\mathrm{a}}(x) f(x)\,\mathrm{d}x$. -/
@[nolint defsWithUnderscore]
def spadM (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  ∫ x in κb..κt, spadDistortCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x

/-- Definitional formula for `spadM`. -/
theorem spadM_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadM ψ₁ ψ₂ κb κt Ts τd Na =
      ∫ x in κb..κt, spadDistortCore ψ₁ ψ₂ Ts τd Na x * stdGaussPDF x := by rfl

/-- Decomposition of $\mathcal{M}$ in terms of `spadW2` and `spadM1`. -/
theorem spadM_eq (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadM ψ₁ ψ₂ κb κt Ts τd Na =
      (Ts * ψ₁ / Real.sqrt (2 * Real.pi)) * spadW2 ψ₁ ψ₂ κb κt τd Na +
        (Ts * ψ₂ / Real.sqrt (2 * Real.pi)) * Real.exp (-(ψ₂ * τd / Na)) *
          spadM1 ψ₁ κb κt τd Na := by
  rw [spadM_def, spadW2_def, spadM1_def, mul_assoc (Ts * ψ₂ / Real.sqrt (2 * Real.pi)),
    ← intervalIntegral.integral_const_mul (Real.exp (-(ψ₂ * τd / Na))),
    ← intervalIntegral_add_const_mul
      (by fun_prop : Continuous fun x ↦ x * Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2))
      (by fun_prop : Continuous fun x ↦
        Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * x ^ 2) - ψ₁ * τd / Na * x))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [exp_neg_tilted_mul_stdGaussPDF]
  have hexp : Real.exp (-((ψ₁ * x + ψ₂) * τd / Na) - x ^ 2 / 2) =
      Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * x ^ 2) - ψ₁ * τd / Na * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]

/-- Closed-form first moment $\mathbb{E}[\mu_{\mathrm{a}}(x)]$ of the clipped PQ-SPAD output. -/
@[nolint defsWithUnderscore]
def spadMeanClosed (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) : ℝ :=
  (ψ₁ * κb + ψ₂) * Ts * Real.exp (-((ψ₁ * κb + ψ₂) * τd / Na)) * gaussianQ (-κb) +
    (ψ₁ * κt + ψ₂) * Ts * Real.exp (-((ψ₁ * κt + ψ₂) * τd / Na)) * gaussianQ κt +
    Ts * ψ₁ / Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na)) *
      (Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na) -
        Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na)) +
    Ts * (τd * ψ₁ ^ 2 / Na - ψ₂) *
      Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * Na ^ 2)) *
      (gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na))

/-- Definitional formula for `spadMeanClosed`. -/
theorem spadMeanClosed_def (ψ₁ ψ₂ κb κt Ts τd : ℝ) (Na : ℕ) :
    spadMeanClosed ψ₁ ψ₂ κb κt Ts τd Na =
      (ψ₁ * κb + ψ₂) * Ts * Real.exp (-((ψ₁ * κb + ψ₂) * τd / Na)) * gaussianQ (-κb) +
        (ψ₁ * κt + ψ₂) * Ts * Real.exp (-((ψ₁ * κt + ψ₂) * τd / Na)) * gaussianQ κt +
        Ts * ψ₁ / Real.sqrt (2 * Real.pi) * Real.exp (-(ψ₂ * τd / Na)) *
          (Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na) -
            Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na)) +
        Ts * (τd * ψ₁ ^ 2 / Na - ψ₂) *
          Real.exp (-(ψ₂ * τd / Na) + ψ₁ ^ 2 * τd ^ 2 / (2 * Na ^ 2)) *
          (gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na)) := by rfl

/-- Boundary plus interior decomposition of $\mathbb{E}[\mu_{\mathrm{a}}(x)]$ via `spadM`. -/
theorem integral_spadDistort_eq_add_spadM (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) (Na : ℕ) :
    ∫ x, spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x ∂(gaussianReal 0 1) =
      (ψ₁ * κb + ψ₂) * Ts * Real.exp (-((ψ₁ * κb + ψ₂) * τd / Na)) * gaussianQ (-κb) +
        (ψ₁ * κt + ψ₂) * Ts * Real.exp (-((ψ₁ * κt + ψ₂) * τd / Na)) * gaussianQ κt +
        spadM ψ₁ ψ₂ κb κt Ts τd Na := by
  rw [spadDistort_eq_clippedLift]
  change ∫ x, ProbabilityTheory.clippedLift κb κt (spadDistortCore ψ₁ ψ₂ Ts τd Na) x ∂_ = _
  rw [ProbabilityTheory.integral_clippedLift_gaussianReal hκ
      (continuous_spadDistortCore ψ₁ ψ₂ Ts τd Na).continuousOn,
    spadDistortCore_apply, spadDistortCore_apply, spadM_def]

/-- Closed-form first moment $\mathbb{E}[\mu_{\mathrm{a}}(x)]$ of the clipped PQ-SPAD
nonlinearity under standard Gaussian input $x \sim N(0, 1)$. -/
theorem integral_spadDistort_eq_spadMeanClosed (ψ₁ ψ₂ : ℝ) {κb κt : ℝ} (hκ : κb ≤ κt)
    (Ts τd : ℝ) {Na : ℕ} (hNa : 0 < Na) :
    ∫ x, spadDistort ψ₁ ψ₂ κb κt hκ Ts τd Na x ∂(gaussianReal 0 1) =
      spadMeanClosed ψ₁ ψ₂ κb κt Ts τd Na := by
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_ne_zero
  have hNaR : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNa.ne'
  have hre_b : Real.exp (-(κb ^ 2 / 2) - τd / Na * (ψ₁ * κb + ψ₂)) =
      Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na) := by
    rw [← Real.exp_add]; congr 1; ring
  have hre_t : Real.exp (-(κt ^ 2 / 2) - τd / Na * (ψ₁ * κt + ψ₂)) =
      Real.exp (-(ψ₂ * τd / Na)) * Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [integral_spadDistort_eq_add_spadM, spadM_eq, spadW2_eq, spadM1_eq, spadMeanClosed_def,
    hre_b, hre_t, ← exp_add_sq_div_two ψ₁ ψ₂ τd Na, exp_sq_div_two_eq]
  set E₁ := Real.exp (-(ψ₂ * τd / Na))
  set E₂ := Real.exp (ψ₁ ^ 2 * τd ^ 2 / (2 * (Na : ℝ) ^ 2))
  set Eb := Real.exp (-(1 / 2 * κb ^ 2) - ψ₁ * τd * κb / Na)
  set Et := Real.exp (-(1 / 2 * κt ^ 2) - ψ₁ * τd * κt / Na)
  set Qd := gaussianQ (κb + ψ₁ * τd / Na) - gaussianQ (κt + ψ₁ * τd / Na)
  have hQsub : gaussianQ (κt + ψ₁ * τd / Na) - gaussianQ (κb + ψ₁ * τd / Na) = -Qd := by
    dsimp [Qd]; ring
  rw [hQsub]
  field_simp [hs, hNaR]; ring

/-- Specialization of `spadMeanClosed` to zero dead time ($\tau_{\mathrm{d}} = 0$). -/
theorem spadMeanClosed_ideal (ψ₁ ψ₂ κb κt Ts : ℝ) (Na : ℕ) :
    spadMeanClosed ψ₁ ψ₂ κb κt Ts 0 Na =
      ψ₁ * Ts * (stdGaussPDF κb - stdGaussPDF κt + κt * gaussianQ κt + κb * gaussianQ (-κb)) +
        ψ₂ * Ts := by
  have hQ : gaussianQ (-κb) + gaussianQ κb = 1 := by
    rw [add_comm]; exact gaussianQ_add_gaussianQ_neg κb
  rw [spadMeanClosed_def, stdGaussPDF_eq κb, stdGaussPDF_eq κt]
  simp only [mul_zero, zero_mul, zero_div, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.exp_zero, mul_one]
  rw [show -(1 / 2 * κb ^ 2) - 0 = -κb ^ 2 / 2 by ring,
    show -(1 / 2 * κt ^ 2) - 0 = -κt ^ 2 / 2 by ring]
  linear_combination ψ₂ * Ts * hQ

end Proposition2

end Papers.arxiv_2206_02062
