module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2211_12895.OnePhaseReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Wronskian Phase-Amplitude Representation and Traveling-Wave Gauge Bridge

Establishes the Wronskian constancy, Ermakov–Pinney phase-amplitude differential identities, and
traveling-wave gauge bridge from `IsReducedLinearODE` to `IsKunduEckhausSolution`,
`IsManakovSolution`, and `IsDiagonalReduction` for `arXiv:2211.12895v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».wronskian`,
  `Papers.«arxiv-2211.12895».wronskian_const_of_same_second_deriv`: Wronskian of two solutions to
  the same second-order linear ODE and constancy on `ℝ`.
* `Papers.«arxiv-2211.12895».phaseAmplitudeP`, `Papers.«arxiv-2211.12895».phaseAmplitudeQ`,
  `Papers.«arxiv-2211.12895».contDiff_two_phaseAmplitude`,
  `Papers.«arxiv-2211.12895».phaseAmplitude_mul_and_wronskian`,
  `Papers.«arxiv-2211.12895».phaseAmplitude_second_deriv`,
  `Papers.«arxiv-2211.12895».phaseAmplitude_second_deriv_eq_iff`: phase-amplitude representation
  $\widehat p_j = \sqrt{u_j}\exp(-i W_j \int dt / u_j)$,
  $\widehat q_j = \sqrt{u_j}\exp(i W_j \int dt / u_j)$ and Ermakov–Pinney characterization of
  $W_j^2$.
* `Papers.«arxiv-2211.12895».travelingWavePhase`, `Papers.«arxiv-2211.12895».travelingWaveP`,
  `Papers.«arxiv-2211.12895».travelingWaveQ`: traveling-wave phase and two-component potentials.
* `Papers.«arxiv-2211.12895».isKunduEckhausSolution_travelingWave`,
  `Papers.«arxiv-2211.12895».isManakovSolution_travelingWave`,
  `Papers.«arxiv-2211.12895».isDiagonalReduction_travelingWave`: PDE verification and involution
  reduction for one-phase traveling-wave solutions.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`):
  * Section 3.1 (`\label{whpq.u}`–`\label{eq.Wj}`): `wronskian`,
    `wronskian_const_of_same_second_deriv`, `phaseAmplitudeP`, `phaseAmplitudeQ`,
    `phaseAmplitude_mul_and_wronskian`, `phaseAmplitude_second_deriv_eq_iff`.
  * Section 3 (`\label{sol.1}`–`\label{sol.g2}`): `travelingWavePhase`, `travelingWaveP`,
    `travelingWaveQ`, `isKunduEckhausSolution_travelingWave`, `isManakovSolution_travelingWave`,
    `isDiagonalReduction_travelingWave`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped ComplexConjugate

/-! ### Private calculus helpers -/

private theorem contDiff_succ_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private theorem contDiff_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : Differentiable ℝ f) (hdf : ContDiff ℝ n (deriv f)) :
    ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩

private theorem integral_hasDerivAt_right_cont {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hf.continuousAt

private theorem contDiff_intervalIntegral_right (f : ℝ → ℂ) {n : ℕ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1) (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
    fun t ↦ integral_hasDerivAt_right_cont hf.continuous t
  have hdiff : Differentiable ℝ (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) :=
    fun t ↦ (hderiv t).differentiableAt
  have heq : deriv (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) = f :=
    funext fun t ↦ (hderiv t).deriv
  exact contDiff_of_deriv hdiff (by rw [heq]; exact hf)

private theorem hasDerivAt_cexp_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ ↦ Complex.exp (f τ)) (Complex.exp (f t) * v) t :=
  (Complex.hasDerivAt_exp (f t)).comp t hf

private theorem dotProduct_fin2 (u v : Fin 2 → ℂ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem hasDerivAt_fin2 {f₀ f₁ : ℝ → ℂ} {v₀ v₁ : ℂ} {t : ℝ}
    (h0 : HasDerivAt f₀ v₀ t) (h1 : HasDerivAt f₁ v₁ t) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ]) ![v₀, v₁] t := by
  have h := (h0.smul_const (![1, 0] : Fin 2 → ℂ)).add
    (h1.smul_const (![0, 1] : Fin 2 → ℂ))
  convert h using 1
  · ext τ j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp

private theorem dotProduct_gauge {a₁ a₂ b₁ b₂ E₁p E₂p E₁m E₂m : ℂ}
    (h1 : E₁p * E₁m = 1) (h2 : E₂p * E₂m = 1) :
    dotProduct ![a₁ * E₁p, a₂ * E₂p] ![b₁ * E₁m, b₂ * E₂m] = a₁ * b₁ + a₂ * b₂ := by
  rw [dotProduct_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (a₁ * E₁p) * (b₁ * E₁m) + (a₂ * E₂p) * (b₂ * E₂m)
        = a₁ * b₁ * (E₁p * E₁m) + a₂ * b₂ * (E₂p * E₂m) := by ring
    _ = a₁ * b₁ + a₂ * b₂ := by rw [h1, h2, mul_one, mul_one]

/-! ### Wronskian constancy and Ermakov–Pinney phase-amplitude representation -/

/-- Wronskian `W[f, g](t) = f(t) g'(t) - f'(t) g(t)` of two complex-valued functions on `ℝ`. -/
noncomputable def wronskian (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t * deriv g t - deriv f t * g t

theorem wronskian_def (f g : ℝ → ℂ) :
    wronskian f g = fun t ↦ f t * deriv g t - deriv f t * g t := by rfl

@[simp, grind =]
theorem wronskian_apply (f g : ℝ → ℂ) (t : ℝ) :
    wronskian f g t = f t * deriv g t - deriv f t * g t := by rfl

/-- If `f` and `g` are $C^2$ solutions to the same second-order linear ODE `y'' = κ y`, then
their Wronskian `wronskian f g` is constant on `ℝ`. -/
theorem wronskian_const_of_same_second_deriv
    (f g κ : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf2 : ∀ t, deriv (deriv f) t = κ t * f t)
    (hg2 : ∀ t, deriv (deriv g) t = κ t * g t) (t : ℝ) :
    wronskian f g t = wronskian f g 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdf : Differentiable ℝ (deriv f) :=
    (contDiff_succ_deriv hf).differentiable (by norm_num)
  have hdg : Differentiable ℝ (deriv g) :=
    (contDiff_succ_deriv hg).differentiable (by norm_num)
  have hW : ∀ τ, HasDerivAt (wronskian f g) 0 τ := fun τ ↦ by
    rw [wronskian_def]
    have hd := ((hf1 τ).hasDerivAt.mul (hdg τ).hasDerivAt).sub
      ((hdf τ).hasDerivAt.mul (hg1 τ).hasDerivAt)
    have hzero : deriv f τ * deriv g τ + f τ * deriv (deriv g) τ -
        (deriv (deriv f) τ * g τ + deriv f τ * deriv g τ) = 0 := by
      rw [hf2 τ, hg2 τ]
      ring
    exact hzero ▸ hd
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hW τ).differentiableAt)
    (fun τ ↦ (hW τ).deriv) t 0

/-- Phase-amplitude function `√u(t) exp(-i W ∫₀ᵗ dτ / u(τ))` from `\eqref{whpq.u}`. -/
noncomputable def phaseAmplitudeP (u : ℝ → ℝ) (W : ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (u t) : ℂ) *
    Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))

/-- Conjugate phase-amplitude function `√u(t) exp(i W ∫₀ᵗ dτ / u(τ))` from `\eqref{whpq.u}`. -/
noncomputable def phaseAmplitudeQ (u : ℝ → ℝ) (W : ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (u t) : ℂ) *
    Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))

theorem phaseAmplitudeP_def (u : ℝ → ℝ) (W : ℂ) :
    phaseAmplitudeP u W = fun t ↦
      (Real.sqrt (u t) : ℂ) *
        Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) := by rfl

@[simp, grind =]
theorem phaseAmplitudeP_apply (u : ℝ → ℝ) (W : ℂ) (t : ℝ) :
    phaseAmplitudeP u W t =
      (Real.sqrt (u t) : ℂ) *
        Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) := by rfl

theorem phaseAmplitudeQ_def (u : ℝ → ℝ) (W : ℂ) :
    phaseAmplitudeQ u W = fun t ↦
      (Real.sqrt (u t) : ℂ) *
        Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) := by rfl

@[simp, grind =]
theorem phaseAmplitudeQ_apply (u : ℝ → ℝ) (W : ℂ) (t : ℝ) :
    phaseAmplitudeQ u W t =
      (Real.sqrt (u t) : ℂ) *
        Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) := by rfl

private theorem phaseAmplitude_component_calc
    (u : ℝ → ℝ) (W s : ℂ) (hu_pos : ∀ t, 0 < u t) (hu_cd : ContDiff ℝ 2 u)
    (hs : s ^ 2 = 1) :
    let g : ℝ → ℂ := fun t ↦
      (Real.sqrt (u t) : ℂ) *
        Complex.exp (s * Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))
    ContDiff ℝ 2 g ∧
    (∀ t,
      deriv g t =
        ((↑(deriv u t) + 2 * s * Complex.I * W) / (2 * (Real.sqrt (u t) : ℂ))) *
          Complex.exp (s * Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))) ∧
    (∀ t,
      deriv (deriv g) t =
        ((2 * (u t : ℂ) * ↑(deriv (deriv u) t) - (↑(deriv u t) : ℂ) ^ 2 - 4 * W ^ 2) /
          (4 * (u t : ℂ) ^ 2)) * g t) := by
  intro g
  have hu_ne : ∀ t, u t ≠ 0 := fun t ↦ (hu_pos t).ne'
  have huc_ne : ∀ t, (u t : ℂ) ≠ 0 := fun t ↦ Complex.ofReal_ne_zero.mpr (hu_ne t)
  have hsqrt_pos : ∀ t, 0 < Real.sqrt (u t) := fun t ↦ Real.sqrt_pos.mpr (hu_pos t)
  have hsqrt_ne : ∀ t, (Real.sqrt (u t) : ℂ) ≠ 0 :=
    fun t ↦ Complex.ofReal_ne_zero.mpr (hsqrt_pos t).ne'
  have hsqrt_sq : ∀ t, (Real.sqrt (u t) : ℂ) ^ 2 = (u t : ℂ) := fun t ↦ by
    exact_mod_cast Real.sq_sqrt (hu_pos t).le
  have hsqrt_cd : ContDiff ℝ 2 (fun t ↦ (Real.sqrt (u t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hu_cd.sqrt hu_ne)
  have hinv_eq : (fun τ : ℝ ↦ (1 / (u τ : ℂ))) = fun τ ↦ ((u τ : ℂ))⁻¹ :=
    funext fun τ ↦ one_div (u τ : ℂ)
  have hinv_cd : ContDiff ℝ 1 (fun τ : ℝ ↦ (1 / (u τ : ℂ))) := by
    rw [hinv_eq]
    exact (Complex.ofRealCLM.contDiff.comp (hu_cd.of_le (by norm_num))).inv huc_ne
  have hI_cd : ContDiff ℝ 2 (fun t ↦ ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) :=
    contDiff_intervalIntegral_right _ hinv_cd
  have hg_cd : ContDiff ℝ 2 g :=
    hsqrt_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul hI_cd))
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have hdu_diff : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu_cd).differentiable (by norm_num)
  let E : ℝ → ℂ := fun t ↦
    Complex.exp (s * Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))
  have hsqrt_deriv : ∀ τ,
      HasDerivAt (fun x ↦ (Real.sqrt (u x) : ℂ))
        (↑(deriv u τ) / (2 * (Real.sqrt (u τ) : ℂ))) τ := fun τ ↦ by
    have hr := (hu_diff τ).hasDerivAt.sqrt (hu_ne τ)
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hr
  have hE_deriv : ∀ τ,
      HasDerivAt E (E τ * (s * Complex.I * W * (1 / (u τ : ℂ)))) τ := fun τ ↦ by
    have hI := (integral_hasDerivAt_right_cont hinv_cd.continuous τ).const_mul
      (s * Complex.I * W)
    exact hasDerivAt_cexp_comp hI
  have hg_deriv : ∀ τ,
      HasDerivAt g
        (((↑(deriv u τ) + 2 * s * Complex.I * W) / (2 * (Real.sqrt (u τ) : ℂ))) *
          E τ) τ := fun τ ↦ by
    convert (hsqrt_deriv τ).mul (hE_deriv τ) using 1
    have hsq := hsqrt_sq τ
    have hne := hsqrt_ne τ
    rw [← hsq]
    field_simp
  have hdg_eq : deriv g = fun τ ↦
      ((↑(deriv u τ) + 2 * s * Complex.I * W) / (2 * (Real.sqrt (u τ) : ℂ))) * E τ :=
    funext fun τ ↦ (hg_deriv τ).deriv
  refine ⟨hg_cd, fun t ↦ congrFun hdg_eq t, fun t ↦ ?_⟩
  have hN_deriv : HasDerivAt (fun τ ↦ (↑(deriv u τ) : ℂ) + 2 * s * Complex.I * W)
      (↑(deriv (deriv u) t) : ℂ) t := by
    have hr : HasDerivAt (fun τ ↦ (↑(deriv u τ) : ℂ)) (↑(deriv (deriv u) t) : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdu_diff t).hasDerivAt
    exact hr.add_const (2 * s * Complex.I * W)
  have h2sqrt_ne : 2 * (Real.sqrt (u t) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (hsqrt_ne t)
  have hR_deriv : HasDerivAt (fun τ ↦ (2 * (Real.sqrt (u τ) : ℂ))⁻¹)
      (-(2 * (↑(deriv u t) / (2 * (Real.sqrt (u t) : ℂ)))) /
        (2 * (Real.sqrt (u t) : ℂ)) ^ 2) t :=
    ((hsqrt_deriv t).const_mul 2).inv h2sqrt_ne
  have hquot_eq :
      (fun τ ↦ ((↑(deriv u τ) + 2 * s * Complex.I * W) /
          (2 * (Real.sqrt (u τ) : ℂ))) * E τ) =
      (fun τ ↦ ((↑(deriv u τ) + 2 * s * Complex.I * W) *
          (2 * (Real.sqrt (u τ) : ℂ))⁻¹) * E τ) := by
    ext τ
    ring
  have h2_deriv : HasDerivAt
      (fun τ ↦ ((↑(deriv u τ) + 2 * s * Complex.I * W) *
          (2 * (Real.sqrt (u τ) : ℂ))⁻¹) * E τ)
      ((↑(deriv (deriv u) t) * (2 * (Real.sqrt (u t) : ℂ))⁻¹ +
          (↑(deriv u t) + 2 * s * Complex.I * W) *
            (-(2 * (↑(deriv u t) / (2 * (Real.sqrt (u t) : ℂ)))) /
              (2 * (Real.sqrt (u t) : ℂ)) ^ 2)) * E t +
        ((↑(deriv u t) + 2 * s * Complex.I * W) *
          (2 * (Real.sqrt (u t) : ℂ))⁻¹) *
          (E t * (s * Complex.I * W * (1 / (u t : ℂ))))) t :=
    ((hN_deriv.mul hR_deriv).mul (hE_deriv t))
  rw [hdg_eq, hquot_eq, h2_deriv.deriv]
  have hg_eq : g t = (Real.sqrt (u t) : ℂ) * E t := rfl
  rw [hg_eq]
  have hsq := hsqrt_sq t
  have hne := hsqrt_ne t
  rw [← hsq]
  field_simp
  ring_nf
  simp only [Complex.I_sq, hs]
  ring

/-- For any positive $C^2$ real function `u : ℝ → ℝ`, both `phaseAmplitudeP u W` and
`phaseAmplitudeQ u W` are $C^2$ on `ℝ`. -/
theorem contDiff_two_phaseAmplitude
    (u : ℝ → ℝ) (W : ℂ) (hu_pos : ∀ t, 0 < u t) (hu_cd : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (phaseAmplitudeP u W) ∧ ContDiff ℝ 2 (phaseAmplitudeQ u W) := by
  have hp := (phaseAmplitude_component_calc u W (-1) hu_pos hu_cd (by norm_num)).1
  have hq := (phaseAmplitude_component_calc u W 1 hu_pos hu_cd (by norm_num)).1
  have hm : ∀ z : ℂ, -1 * Complex.I * W * z = -Complex.I * W * z := fun z ↦ by ring
  have hp1 : ∀ z : ℂ, 1 * Complex.I * W * z = Complex.I * W * z := fun z ↦ by ring
  rw [phaseAmplitudeP_def, phaseAmplitudeQ_def]
  exact ⟨by simpa only [hm] using hp, by simpa only [hp1] using hq⟩

/-- Product and Wronskian identities `phaseAmplitudeP u W t * phaseAmplitudeQ u W t = u t`
and `wronskian (phaseAmplitudeP u W) (phaseAmplitudeQ u W) t = 2 * I * W` for `\eqref{whpq.u}`. -/
theorem phaseAmplitude_mul_and_wronskian
    (u : ℝ → ℝ) (W : ℂ) (hu_pos : ∀ t, 0 < u t) (hu_cd : ContDiff ℝ 2 u) :
    (∀ t, phaseAmplitudeP u W t * phaseAmplitudeQ u W t = (u t : ℂ)) ∧
    (∀ t, wronskian (phaseAmplitudeP u W) (phaseAmplitudeQ u W) t = 2 * Complex.I * W) := by
  have hp_d := (phaseAmplitude_component_calc u W (-1) hu_pos hu_cd (by norm_num)).2.1
  have hq_d := (phaseAmplitude_component_calc u W 1 hu_pos hu_cd (by norm_num)).2.1
  have hm : ∀ z : ℂ, -1 * Complex.I * W * z = -Complex.I * W * z := fun z ↦ by ring
  have hp1 : ∀ z : ℂ, 1 * Complex.I * W * z = Complex.I * W * z := fun z ↦ by ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [phaseAmplitudeP_apply, phaseAmplitudeQ_apply]
    have hexp :
        Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) *
          Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have harg :
          -Complex.I * W * (∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) +
            Complex.I * W * (∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) = 0 := by ring
      rw [harg, Complex.exp_zero]
    have hsq : (Real.sqrt (u t) : ℂ) ^ 2 = (u t : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hu_pos t).le
    calc
      (Real.sqrt (u t) : ℂ) *
          Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) *
        ((Real.sqrt (u t) : ℂ) *
          Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))))
          = (Real.sqrt (u t) : ℂ) ^ 2 *
              (Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) *
                Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))) := by ring
      _ = (u t : ℂ) := by rw [hsq, hexp, mul_one]
  · rw [wronskian_apply]
    have hpt := hp_d t
    have hqt := hq_d t
    simp only [hm, ← phaseAmplitudeP_def] at hpt
    simp only [hp1, ← phaseAmplitudeQ_def] at hqt
    rw [hpt, hqt, phaseAmplitudeP_apply, phaseAmplitudeQ_apply]
    have hexp :
        Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) *
          Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have harg :
          -Complex.I * W * (∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) +
            Complex.I * W * (∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ))) = 0 := by ring
      rw [harg, Complex.exp_zero]
    have hsqrt_ne : (Real.sqrt (u t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu_pos t)).ne'
    let Em := Complex.exp (-Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))
    let Ep := Complex.exp (Complex.I * W * ∫ τ in (0 : ℝ)..t, (1 / (u τ : ℂ)))
    change (Real.sqrt (u t) : ℂ) * Em *
        (((↑(deriv u t) + 2 * 1 * Complex.I * W) / (2 * (Real.sqrt (u t) : ℂ))) * Ep) -
      (((↑(deriv u t) + 2 * -1 * Complex.I * W) / (2 * (Real.sqrt (u t) : ℂ))) * Em) *
        ((Real.sqrt (u t) : ℂ) * Ep) = 2 * Complex.I * W
    have hexp' : Em * Ep = 1 := hexp
    field_simp
    linear_combination 4 * Complex.I * W * hexp'

/-- Exact second-derivative identity satisfied by `phaseAmplitudeP u W` and
`phaseAmplitudeQ u W`. -/
theorem phaseAmplitude_second_deriv
    (u : ℝ → ℝ) (W : ℂ) (hu_pos : ∀ t, 0 < u t) (hu_cd : ContDiff ℝ 2 u) (t : ℝ) :
    deriv (deriv (phaseAmplitudeP u W)) t =
      ((2 * (u t : ℂ) * ↑(deriv (deriv u) t) - (↑(deriv u t) : ℂ) ^ 2 - 4 * W ^ 2) /
        (4 * (u t : ℂ) ^ 2)) * phaseAmplitudeP u W t ∧
    deriv (deriv (phaseAmplitudeQ u W)) t =
      ((2 * (u t : ℂ) * ↑(deriv (deriv u) t) - (↑(deriv u t) : ℂ) ^ 2 - 4 * W ^ 2) /
        (4 * (u t : ℂ) ^ 2)) * phaseAmplitudeQ u W t := by
  have hp := (phaseAmplitude_component_calc u W (-1) hu_pos hu_cd (by norm_num)).2.2 t
  have hq := (phaseAmplitude_component_calc u W 1 hu_pos hu_cd (by norm_num)).2.2 t
  have hm : ∀ z : ℂ, -1 * Complex.I * W * z = -Complex.I * W * z := fun z ↦ by ring
  have hp1 : ∀ z : ℂ, 1 * Complex.I * W * z = Complex.I * W * z := fun z ↦ by ring
  simp only [hm, ← phaseAmplitudeP_def] at hp
  simp only [hp1, ← phaseAmplitudeQ_def] at hq
  exact ⟨hp, hq⟩

/-- Ermakov–Pinney characterization connecting `\eqref{whpq.u}`, `\eqref{eq.whp.sn}`, and
`\eqref{eq.Wj}`: for positive $C^2$ `u : ℝ → ℝ`, `phaseAmplitudeP u W` (and likewise
`phaseAmplitudeQ u W`) satisfies `y''(t) = κ(t) y(t)` if and only if
`W ^ 2 = (1 / 2) u(t) u''(t) - (1 / 4) u'(t) ^ 2 - κ(t) u(t) ^ 2`. -/
theorem phaseAmplitude_second_deriv_eq_iff
    (u : ℝ → ℝ) (W : ℂ) (κ : ℝ → ℂ)
    (hu_pos : ∀ t, 0 < u t) (hu_cd : ContDiff ℝ 2 u) (t : ℝ) :
    (deriv (deriv (phaseAmplitudeP u W)) t = κ t * phaseAmplitudeP u W t ↔
      W ^ 2 = (1 / 2 : ℂ) * (u t : ℂ) * ↑(deriv (deriv u) t) -
        (1 / 4 : ℂ) * (↑(deriv u t) : ℂ) ^ 2 - κ t * (u t : ℂ) ^ 2) ∧
    (deriv (deriv (phaseAmplitudeQ u W)) t = κ t * phaseAmplitudeQ u W t ↔
      W ^ 2 = (1 / 2 : ℂ) * (u t : ℂ) * ↑(deriv (deriv u) t) -
        (1 / 4 : ℂ) * (↑(deriv u t) : ℂ) ^ 2 - κ t * (u t : ℂ) ^ 2) := by
  obtain ⟨hp2, hq2⟩ := phaseAmplitude_second_deriv u W hu_pos hu_cd t
  have huc_ne : (u t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_pos t).ne'
  have hsqrt_ne : (Real.sqrt (u t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hu_pos t)).ne'
  have hp_ne : phaseAmplitudeP u W t ≠ 0 := by
    rw [phaseAmplitudeP_apply]
    exact mul_ne_zero hsqrt_ne (Complex.exp_ne_zero _)
  have hq_ne : phaseAmplitudeQ u W t ≠ 0 := by
    rw [phaseAmplitudeQ_apply]
    exact mul_ne_zero hsqrt_ne (Complex.exp_ne_zero _)
  have hcoeff_iff :
      (2 * (u t : ℂ) * ↑(deriv (deriv u) t) - (↑(deriv u t) : ℂ) ^ 2 - 4 * W ^ 2) /
          (4 * (u t : ℂ) ^ 2) = κ t ↔
        W ^ 2 = (1 / 2 : ℂ) * (u t : ℂ) * ↑(deriv (deriv u) t) -
          (1 / 4 : ℂ) * (↑(deriv u t) : ℂ) ^ 2 - κ t * (u t : ℂ) ^ 2 := by
    have h4u2_ne : 4 * (u t : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 huc_ne)
    rw [div_eq_iff h4u2_ne]
    constructor
    · intro h
      linear_combination -((1 / 4 : ℂ) * h)
    · intro h
      linear_combination -4 * h
  rw [hp2, hq2, mul_left_inj' hp_ne, mul_left_inj' hq_ne, hcoeff_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ### Traveling-wave gauge PDE bridge -/

/-- Traveling-wave gauge phase
`(c₁ / 2) t + (ω - c₁² / 2 + i α Wtot) z + α ∫₀^{t - c₁ z} S(τ) dτ`. -/
noncomputable def travelingWavePhase (c₁ : ℝ) (α ω : ℂ) (S : ℝ → ℂ) (Wtot : ℂ)
    (t z : ℝ) : ℂ :=
  ((c₁ : ℂ) / 2) * (t : ℂ) +
    (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot) * (z : ℂ) +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z), S τ

theorem travelingWavePhase_def (c₁ : ℝ) (α ω : ℂ) (S : ℝ → ℂ) (Wtot : ℂ) :
    travelingWavePhase c₁ α ω S Wtot = fun (t z : ℝ) ↦
      ((c₁ : ℂ) / 2) * (t : ℂ) +
        (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot) * (z : ℂ) +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z), S τ := by rfl

@[simp, grind =]
theorem travelingWavePhase_apply (c₁ : ℝ) (α ω : ℂ) (S : ℝ → ℂ) (Wtot : ℂ) (t z : ℝ) :
    travelingWavePhase c₁ α ω S Wtot t z =
      ((c₁ : ℂ) / 2) * (t : ℂ) +
        (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot) * (z : ℂ) +
        α * ∫ τ in (0 : ℝ)..(t - c₁ * z), S τ := by rfl

/-- First traveling-wave potential vector `p(t, z)` built from `hp₁, hp₂, hq₁, hq₂`. -/
noncomputable def travelingWaveP (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) : Fin 2 → ℂ :=
  let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
  let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
    (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
  let θ₁ := travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z
  let θ₂ := travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z
  ![hp₁ (t - c₁ * z) * Complex.exp (Complex.I * θ₁),
    hp₂ (t - c₁ * z) * Complex.exp (Complex.I * θ₂)]

/-- Second traveling-wave potential vector `q(t, z)` built from `hp₁, hp₂, hq₁, hq₂`. -/
noncomputable def travelingWaveQ (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) : Fin 2 → ℂ :=
  let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
  let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
    (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
  let θ₁ := travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z
  let θ₂ := travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z
  ![hq₁ (t - c₁ * z) * Complex.exp (-Complex.I * θ₁),
    hq₂ (t - c₁ * z) * Complex.exp (-Complex.I * θ₂)]

theorem travelingWaveP_def (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) :
    travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z =
      let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
      let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
        (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
      let θ₁ := travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z
      let θ₂ := travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z
      ![hp₁ (t - c₁ * z) * Complex.exp (Complex.I * θ₁),
        hp₂ (t - c₁ * z) * Complex.exp (Complex.I * θ₂)] := by rfl

@[simp, grind =]
theorem travelingWaveP_apply (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) (j : Fin 2) :
    travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z j =
      let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
      let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
        (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
      if j = 0 then
        hp₁ (t - c₁ * z) *
          Complex.exp (Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z)
      else
        hp₂ (t - c₁ * z) *
          Complex.exp (Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z) := by
  fin_cases j <;> rfl

theorem travelingWaveQ_def (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) :
    travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z =
      let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
      let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
        (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
      let θ₁ := travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z
      let θ₂ := travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z
      ![hq₁ (t - c₁ * z) * Complex.exp (-Complex.I * θ₁),
        hq₂ (t - c₁ * z) * Complex.exp (-Complex.I * θ₂)] := by rfl

@[simp, grind =]
theorem travelingWaveQ_apply (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (t z : ℝ) (j : Fin 2) :
    travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z j =
      let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
      let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
        (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
      if j = 0 then
        hq₁ (t - c₁ * z) *
          Complex.exp (-Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z)
      else
        hq₂ (t - c₁ * z) *
          Complex.exp (-Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z) := by
  fin_cases j <;> rfl

private theorem travelingWave_component_contDiff
    (c₁ : ℝ) (α ω Wtot s : ℂ) (a S : ℝ → ℂ)
    (ha : ContDiff ℝ 2 a) (hS : ContDiff ℝ 1 S) :
    ContDiff ℝ 2 (fun x : ℝ × ℝ ↦
      a (x.1 - c₁ * x.2) *
        Complex.exp (s * travelingWavePhase c₁ α ω S Wtot x.1 x.2)) := by
  let φ : ℝ × ℝ → ℝ := fun x ↦ x.1 - c₁ * x.2
  have hφ : ContDiff ℝ 2 φ := contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  have hIS : ContDiff ℝ 2 (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T, S τ) :=
    contDiff_intervalIntegral_right S hS
  have hr1 : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ (x.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hr2 : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ (x.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦
      travelingWavePhase c₁ α ω S Wtot x.1 x.2) := by
    simp only [travelingWavePhase_apply]
    exact ((contDiff_const.mul hr1).add (contDiff_const.mul hr2)).add
      (contDiff_const.mul (hIS.comp hφ))
  exact (ha.comp hφ).mul (Complex.contDiff_exp.comp (contDiff_const.mul hθ))

private theorem travelingWave_phase_hasDerivAt_t
    (c₁ : ℝ) (α ω Wtot : ℂ) (S : ℝ → ℂ) (hS : Continuous S) (t z : ℝ) :
    HasDerivAt (fun τ ↦ travelingWavePhase c₁ α ω S Wtot τ z)
      ((c₁ : ℂ) / 2 + α * S (t - c₁ * z)) t := by
  have hlint : HasDerivAt (fun τ : ℝ ↦ τ - c₁ * z) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (c₁ * z)
  have hcomp : HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..(τ - c₁ * z), S x)
      (S (t - c₁ * z)) t := by
    simpa [Function.comp_def] using
      (integral_hasDerivAt_right_cont hS (t - c₁ * z)).scomp t hlint
  have ht1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  convert (((ht1.const_mul ((c₁ : ℂ) / 2)).add_const
    ((ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot) * (z : ℂ))).add
    (hcomp.const_mul α)) using 1
  · ext τ; simp [travelingWavePhase_apply]
  · ring

private theorem travelingWave_phase_hasDerivAt_z
    (c₁ : ℝ) (α ω Wtot : ℂ) (S : ℝ → ℂ) (hS : Continuous S) (t z : ℝ) :
    HasDerivAt (fun ζ ↦ travelingWavePhase c₁ α ω S Wtot t ζ)
      (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot - (c₁ : ℂ) * α * S (t - c₁ * z)) z := by
  have hlin : HasDerivAt (fun ζ : ℝ ↦ t - c₁ * ζ) (-c₁) z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_sub t
  have hcomp : HasDerivAt (fun ζ ↦ ∫ x in (0 : ℝ)..(t - c₁ * ζ), S x)
      ((-c₁ : ℝ) • S (t - c₁ * z)) z := by
    simpa only [Function.comp_def] using
      (integral_hasDerivAt_right_cont hS (t - c₁ * z)).scomp z hlin
  have hz1 : HasDerivAt (fun ζ : ℝ ↦ (ζ : ℂ)) 1 z :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id z)
  convert (((hz1.const_mul (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot)).const_add
    (((c₁ : ℂ) / 2) * (t : ℂ))).add (hcomp.const_mul α)) using 1
  · ext ζ; simp [travelingWavePhase_apply]
  · simp [Complex.real_smul]; ring

private theorem travelingWave_component_hasDerivAt
    (c₁ : ℝ) (α ω Wtot s : ℂ) (a S : ℝ → ℂ)
    (ha : ContDiff ℝ 2 a) (hS : ContDiff ℝ 1 S) (t z : ℝ) :
    let T := t - c₁ * z
    let E := Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω S Wtot t z)
    HasDerivAt
      (fun τ ↦ a (τ - c₁ * z) *
        Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω S Wtot τ z))
      ((deriv a T + s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * a T) * E) t ∧
    HasDerivAt
      (fun τ ↦
        (deriv a (τ - c₁ * z) +
          s * Complex.I * ((c₁ : ℂ) / 2 + α * S (τ - c₁ * z)) * a (τ - c₁ * z)) *
        Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω S Wtot τ z))
      ((deriv (deriv a) T +
        2 * s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * deriv a T +
        (s * Complex.I * α * deriv S T - s ^ 2 * ((c₁ : ℂ) / 2 + α * S T) ^ 2) * a T) * E) t ∧
    HasDerivAt
      (fun ζ ↦ a (t - c₁ * ζ) *
        Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω S Wtot t ζ))
      ((-(c₁ : ℂ) * deriv a T +
        s * Complex.I *
          (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot - (c₁ : ℂ) * α * S T) * a T) * E) z := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have ha2 : Differentiable ℝ (deriv a) :=
    (contDiff_succ_deriv ha).differentiable (by norm_num)
  have hS1 : Differentiable ℝ S := hS.differentiable (by norm_num)
  have hlint : HasDerivAt (fun τ : ℝ ↦ τ - c₁ * z) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (c₁ * z)
  have hlinz : HasDerivAt (fun ζ : ℝ ↦ t - c₁ * ζ) (-c₁) z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_sub t
  have hat : HasDerivAt (fun τ ↦ a (τ - c₁ * z)) (deriv a (t - c₁ * z)) t := by
    simpa [Function.comp_def] using (ha1 (t - c₁ * z)).hasDerivAt.scomp t hlint
  have hdat : HasDerivAt (fun τ ↦ deriv a (τ - c₁ * z))
      (deriv (deriv a) (t - c₁ * z)) t := by
    simpa [Function.comp_def] using (ha2 (t - c₁ * z)).hasDerivAt.scomp t hlint
  have hSt : HasDerivAt (fun τ ↦ S (τ - c₁ * z)) (deriv S (t - c₁ * z)) t := by
    simpa [Function.comp_def] using (hS1 (t - c₁ * z)).hasDerivAt.scomp t hlint
  have haz : HasDerivAt (fun ζ ↦ a (t - c₁ * ζ)) ((-c₁ : ℝ) • deriv a (t - c₁ * z)) z := by
    simpa only [Function.comp_def] using (ha1 (t - c₁ * z)).hasDerivAt.scomp z hlinz
  have hEt := hasDerivAt_cexp_comp
    ((travelingWave_phase_hasDerivAt_t c₁ α ω Wtot S hS.continuous t z).const_mul (s * Complex.I))
  have hEz := hasDerivAt_cexp_comp
    ((travelingWave_phase_hasDerivAt_z c₁ α ω Wtot S hS.continuous t z).const_mul (s * Complex.I))
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · convert hat.mul hEt using 1
    ring
  · have hamp : HasDerivAt
        (fun τ ↦ deriv a (τ - c₁ * z) +
          s * Complex.I * ((c₁ : ℂ) / 2 + α * S (τ - c₁ * z)) * a (τ - c₁ * z))
        (deriv (deriv a) (t - c₁ * z) +
          ((s * Complex.I * (α * deriv S (t - c₁ * z))) * a (t - c₁ * z) +
            s * Complex.I * ((c₁ : ℂ) / 2 + α * S (t - c₁ * z)) *
              deriv a (t - c₁ * z))) t := by
      convert hdat.add
        ((((hSt.const_mul α).const_add ((c₁ : ℂ) / 2)).const_mul (s * Complex.I)).mul hat) using 1
    convert hamp.mul hEt using 1
    linear_combination
      -(s ^ 2 * a (t - c₁ * z) * ((c₁ : ℂ) / 2 + α * S (t - c₁ * z)) ^ 2 *
        Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω S Wtot t z) * hI2)
  · convert haz.mul hEz using 1
    simp [Complex.real_smul]; ring

private theorem travelingWave_pair_derivs
    (c₁ : ℝ) (c₂ c₃ α Wtot s : ℂ) (a₁ a₂ S : ℝ → ℂ)
    (ha1 : ContDiff ℝ 2 a₁) (ha2 : ContDiff ℝ 2 a₂) (hS : ContDiff ℝ 1 S) :
    let ω₁ := 2 * c₂ + c₃
    let ω₂ := c₂ + 2 * c₃
    let f : ℝ → ℝ → Fin 2 → ℂ := fun τ ζ ↦
      ![a₁ (τ - c₁ * ζ) *
          Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₁ S Wtot τ ζ),
        a₂ (τ - c₁ * ζ) *
          Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₂ S Wtot τ ζ)]
    ∀ t z,
      let T := t - c₁ * z
      let E₁ := Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₁ S Wtot t z)
      let E₂ := Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₂ S Wtot t z)
      dt f t z =
        ![(deriv a₁ T + s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * a₁ T) * E₁,
          (deriv a₂ T + s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * a₂ T) * E₂] ∧
      dtt f t z =
        ![(deriv (deriv a₁) T +
              2 * s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * deriv a₁ T +
              (s * Complex.I * α * deriv S T -
                s ^ 2 * ((c₁ : ℂ) / 2 + α * S T) ^ 2) * a₁ T) * E₁,
          (deriv (deriv a₂) T +
              2 * s * Complex.I * ((c₁ : ℂ) / 2 + α * S T) * deriv a₂ T +
              (s * Complex.I * α * deriv S T -
                s ^ 2 * ((c₁ : ℂ) / 2 + α * S T) ^ 2) * a₂ T) * E₂] ∧
      dz f t z =
        ![(-(c₁ : ℂ) * deriv a₁ T +
              s * Complex.I *
                (ω₁ - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot -
                  (c₁ : ℂ) * α * S T) * a₁ T) * E₁,
          (-(c₁ : ℂ) * deriv a₂ T +
              s * Complex.I *
                (ω₂ - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * Wtot -
                  (c₁ : ℂ) * α * S T) * a₂ T) * E₂] := by
  intro ω₁ ω₂ f
  have hdt : ∀ τ ζ, dt f τ ζ =
      ![(deriv a₁ (τ - c₁ * ζ) +
            s * Complex.I * ((c₁ : ℂ) / 2 + α * S (τ - c₁ * ζ)) * a₁ (τ - c₁ * ζ)) *
          Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₁ S Wtot τ ζ),
        (deriv a₂ (τ - c₁ * ζ) +
            s * Complex.I * ((c₁ : ℂ) / 2 + α * S (τ - c₁ * ζ)) * a₂ (τ - c₁ * ζ)) *
          Complex.exp (s * Complex.I * travelingWavePhase c₁ α ω₂ S Wtot τ ζ)] := fun τ ζ ↦ by
    rw [dt_def]
    exact (hasDerivAt_fin2
      (travelingWave_component_hasDerivAt c₁ α ω₁ Wtot s a₁ S ha1 hS τ ζ).1
      (travelingWave_component_hasDerivAt c₁ α ω₂ Wtot s a₂ S ha2 hS τ ζ).1).deriv
  intro t z
  refine ⟨hdt t z, ?_, ?_⟩
  · rw [dtt_def, funext fun τ ↦ hdt τ z]
    exact (hasDerivAt_fin2
      (travelingWave_component_hasDerivAt c₁ α ω₁ Wtot s a₁ S ha1 hS t z).2.1
      (travelingWave_component_hasDerivAt c₁ α ω₂ Wtot s a₂ S ha2 hS t z).2.1).deriv
  · rw [dz_def]
    exact (hasDerivAt_fin2
      (travelingWave_component_hasDerivAt c₁ α ω₁ Wtot s a₁ S ha1 hS t z).2.2
      (travelingWave_component_hasDerivAt c₁ α ω₂ Wtot s a₂ S ha2 hS t z).2.2).deriv

private theorem travelingWave_alg_p
    (c₁ : ℝ) (ω α hp dhp ddhp hq dhq hp₂ dhp₂ hq₂ dhq₂ W E : ℂ)
    (hdd : ddhp = (2 * (hp * hq + hp₂ * hq₂) + ω - (c₁ : ℂ) ^ 2 / 4) * hp)
    (hW : W = dhp * hq - hp * dhq + (dhp₂ * hq₂ - hp₂ * dhq₂)) :
    let S := hp * hq + hp₂ * hq₂
    let dS := dhp * hq + hp * dhq + dhp₂ * hq₂ + hp₂ * dhq₂
    Complex.I *
        ((-(c₁ : ℂ) * dhp +
          Complex.I * (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * W -
            (c₁ : ℂ) * α * S) * hp) * E) =
      -((ddhp + 2 * Complex.I * ((c₁ : ℂ) / 2 + α * S) * dhp +
          (Complex.I * α * dS - ((c₁ : ℂ) / 2 + α * S) ^ 2) * hp) * E) +
        2 * Complex.I * α * S *
          ((dhp + Complex.I * ((c₁ : ℂ) / 2 + α * S) * hp) * E) +
        (2 * S - α ^ 2 * S ^ 2 +
          2 * Complex.I * α *
            (hp * dhq + hp₂ * dhq₂ -
              Complex.I * ((c₁ : ℂ) / 2 + α * S) * S)) * (hp * E) := by
  subst hdd hW
  dsimp only
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [hI2, hI3]
  ring

private theorem travelingWave_alg_q
    (c₁ : ℝ) (ω α hp dhp hq dhq ddhq hp₂ dhp₂ hq₂ dhq₂ W E : ℂ)
    (hdd : ddhq = (2 * (hp * hq + hp₂ * hq₂) + ω - (c₁ : ℂ) ^ 2 / 4) * hq)
    (hW : W = dhp * hq - hp * dhq + (dhp₂ * hq₂ - hp₂ * dhq₂)) :
    let S := hp * hq + hp₂ * hq₂
    let dS := dhp * hq + hp * dhq + dhp₂ * hq₂ + hp₂ * dhq₂
    Complex.I *
        ((-(c₁ : ℂ) * dhq -
          Complex.I * (ω - (c₁ : ℂ) ^ 2 / 2 + Complex.I * α * W -
            (c₁ : ℂ) * α * S) * hq) * E) =
      (ddhq - 2 * Complex.I * ((c₁ : ℂ) / 2 + α * S) * dhq -
          (Complex.I * α * dS + ((c₁ : ℂ) / 2 + α * S) ^ 2) * hq) * E +
        2 * Complex.I * α * S *
          ((dhq - Complex.I * ((c₁ : ℂ) / 2 + α * S) * hq) * E) -
        (2 * S - α ^ 2 * S ^ 2 -
          2 * Complex.I * α *
            (dhp * hq + dhp₂ * hq₂ +
              Complex.I * ((c₁ : ℂ) / 2 + α * S) * S)) * (hq * E) := by
  subst hdd hW
  dsimp only
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [hI2, hI3]
  ring

/-- Traveling-wave gauge bridge: any solution of
`IsReducedLinearODE (c₁ : ℂ) c₂ c₃ hp₁ hp₂ hq₁ hq₂` with real velocity parameter `c₁ : ℝ`
generates a solution of the vector Kundu–Eckhaus PDE `IsKunduEckhausSolution α p q`. -/
theorem isKunduEckhausSolution_travelingWave
    (c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE (c₁ : ℂ) c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    IsKunduEckhausSolution α
      (travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂)
      (travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂) := by
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨hp1, hp2, hq1, hq2, hode⟩
  rw [isKunduEckhausSolution_def]
  let p := travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂
  let q := travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂
  let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
  let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
    (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
  have hS_cd : ContDiff ℝ 1 S :=
    ((hp1.mul hq1).add (hp2.mul hq2)).of_le (by norm_num)
  have hp_cd : ContDiff ℝ 2 (Function.uncurry p) := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact travelingWave_component_contDiff c₁ α (2 * c₂ + c₃) Wtot Complex.I hp₁ S hp1 hS_cd
    · exact travelingWave_component_contDiff c₁ α (c₂ + 2 * c₃) Wtot Complex.I hp₂ S hp2 hS_cd
  have hq_cd : ContDiff ℝ 2 (Function.uncurry q) := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact travelingWave_component_contDiff c₁ α (2 * c₂ + c₃) Wtot (-Complex.I) hq₁ S hq1 hS_cd
    · exact travelingWave_component_contDiff c₁ α (c₂ + 2 * c₃) Wtot (-Complex.I) hq₂ S hq2 hS_cd
  have hpeq : p = fun τ ζ ↦
      ![hp₁ (τ - c₁ * ζ) *
          Complex.exp (1 * Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot τ ζ),
        hp₂ (τ - c₁ * ζ) *
          Complex.exp (1 * Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot τ ζ)] := by
    ext τ ζ j
    fin_cases j <;> simp [p, travelingWaveP_apply, S, Wtot]
  have hqeq : q = fun τ ζ ↦
      ![hq₁ (τ - c₁ * ζ) *
          Complex.exp (-1 * Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot τ ζ),
        hq₂ (τ - c₁ * ζ) *
          Complex.exp (-1 * Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot τ ζ)] := by
    ext τ ζ j
    fin_cases j <;> simp [q, travelingWaveQ_apply, S, Wtot]
  refine ⟨hp_cd, hq_cd, fun t z ↦ ?_⟩
  obtain ⟨hp_dt, hp_dtt, hp_dz⟩ :=
    travelingWave_pair_derivs c₁ c₂ c₃ α Wtot 1 hp₁ hp₂ S hp1 hp2 hS_cd t z
  obtain ⟨hq_dt, hq_dtt, hq_dz⟩ :=
    travelingWave_pair_derivs c₁ c₂ c₃ α Wtot (-1) hq₁ hq₂ S hq1 hq2 hS_cd t z
  rw [← hpeq] at hp_dt hp_dtt hp_dz
  rw [← hqeq] at hq_dt hq_dtt hq_dz
  let T := t - c₁ * z
  let ω₁ := 2 * c₂ + c₃
  let ω₂ := c₂ + 2 * c₃
  let θ₁ := travelingWavePhase c₁ α ω₁ S Wtot t z
  let θ₂ := travelingWavePhase c₁ α ω₂ S Wtot t z
  let E₁p := Complex.exp (Complex.I * θ₁)
  let E₂p := Complex.exp (Complex.I * θ₂)
  let E₁m := Complex.exp (-Complex.I * θ₁)
  let E₂m := Complex.exp (-Complex.I * θ₂)
  have hexp1 : E₁p * E₁m = 1 := by
    have harg : Complex.I * θ₁ + -Complex.I * θ₁ = 0 := by ring
    dsimp only [E₁p, E₁m]
    rw [← Complex.exp_add, harg, Complex.exp_zero]
  have hexp2 : E₂p * E₂m = 1 := by
    have harg : Complex.I * θ₂ + -Complex.I * θ₂ = 0 := by ring
    dsimp only [E₂p, E₂m]
    rw [← Complex.exp_add, harg, Complex.exp_zero]
  have hp_vec : p t z = ![hp₁ T * E₁p, hp₂ T * E₂p] := by
    rw [hpeq]
    ext j
    fin_cases j <;> simp [T, E₁p, E₂p, θ₁, θ₂, ω₁, ω₂]
  have hq_vec : q t z = ![hq₁ T * E₁m, hq₂ T * E₂m] := by
    rw [hqeq]
    ext j
    fin_cases j <;> simp [T, E₁m, E₂m, θ₁, θ₂, ω₁, ω₂]
  have hpq_eq : dotProduct (p t z) (q t z) = S T := by
    rw [hp_vec, hq_vec, dotProduct_gauge hexp1 hexp2]
  have hpqt_eq : dotProduct (p t z) (dt q t z) =
      hp₁ T * deriv hq₁ T + hp₂ T * deriv hq₂ T -
        Complex.I * ((c₁ : ℂ) / 2 + α * S T) * S T := by
    rw [hp_vec, hq_dt]
    have hdg := dotProduct_gauge
      (a₁ := hp₁ T) (a₂ := hp₂ T)
      (b₁ := deriv hq₁ T - Complex.I * ((c₁ : ℂ) / 2 + α * S T) * hq₁ T)
      (b₂ := deriv hq₂ T - Complex.I * ((c₁ : ℂ) / 2 + α * S T) * hq₂ T)
      hexp1 hexp2
    convert hdg using 1
    · congr 1
      ext j
      fin_cases j <;> · simp [E₁m, E₂m, θ₁, θ₂, ω₁, ω₂, T]; ring
    · dsimp only [S]; ring
  have hptq_eq : dotProduct (dt p t z) (q t z) =
      deriv hp₁ T * hq₁ T + deriv hp₂ T * hq₂ T +
        Complex.I * ((c₁ : ℂ) / 2 + α * S T) * S T := by
    rw [hp_dt, hq_vec]
    have hdg := dotProduct_gauge
      (a₁ := deriv hp₁ T + Complex.I * ((c₁ : ℂ) / 2 + α * S T) * hp₁ T)
      (a₂ := deriv hp₂ T + Complex.I * ((c₁ : ℂ) / 2 + α * S T) * hp₂ T)
      (b₁ := hq₁ T) (b₂ := hq₂ T)
      hexp1 hexp2
    convert hdg using 1
    · congr 1
      ext j
      fin_cases j <;> simp [E₁p, E₂p, θ₁, θ₂, ω₁, ω₂, T]
    · dsimp only [S]; ring
  have hdS_eq : deriv S T =
      deriv hp₁ T * hq₁ T + hp₁ T * deriv hq₁ T +
        deriv hp₂ T * hq₂ T + hp₂ T * deriv hq₂ T := by
    have h1 := (hp1.differentiable (by norm_num) T).hasDerivAt.mul
      (hq1.differentiable (by norm_num) T).hasDerivAt
    have h2 := (hp2.differentiable (by norm_num) T).hasDerivAt.mul
      (hq2.differentiable (by norm_num) T).hasDerivAt
    have hd : HasDerivAt S
        (deriv hp₁ T * hq₁ T + hp₁ T * deriv hq₁ T +
          deriv hp₂ T * hq₂ T + hp₂ T * deriv hq₂ T) T := by
      convert h1.add h2 using 1
      ring
    exact hd.deriv
  have hW_eq : Wtot =
      deriv hp₁ T * hq₁ T - hp₁ T * deriv hq₁ T +
        (deriv hp₂ T * hq₂ T - hp₂ T * deriv hq₂ T) := by
    have hw1 := wronskian_const_of_same_second_deriv hp₁ hq₁
      (fun τ ↦ 2 * S τ + 2 * c₂ + c₃ - (c₁ : ℂ) ^ 2 / 4)
      hp1 hq1 (fun τ ↦ (hode τ).1) (fun τ ↦ (hode τ).2.2.1) T
    have hw2 := wronskian_const_of_same_second_deriv hp₂ hq₂
      (fun τ ↦ 2 * S τ + c₂ + 2 * c₃ - (c₁ : ℂ) ^ 2 / 4)
      hp2 hq2 (fun τ ↦ (hode τ).2.1) (fun τ ↦ (hode τ).2.2.2) T
    simp only [wronskian_apply] at hw1 hw2
    dsimp only [Wtot]
    linear_combination hw1 + hw2
  have hE1p : Complex.exp (1 * Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z) =
      E₁p := by dsimp only [E₁p, θ₁, ω₁]; rw [one_mul]
  have hE2p : Complex.exp (1 * Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z) =
      E₂p := by dsimp only [E₂p, θ₂, ω₂]; rw [one_mul]
  have hE1m : Complex.exp (-1 * Complex.I * travelingWavePhase c₁ α (2 * c₂ + c₃) S Wtot t z) =
      E₁m := by dsimp only [E₁m, θ₁, ω₁]; ring_nf
  have hE2m : Complex.exp (-1 * Complex.I * travelingWavePhase c₁ α (c₂ + 2 * c₃) S Wtot t z) =
      E₂m := by dsimp only [E₂m, θ₂, ω₂]; ring_nf
  have hTz : t - c₁ * z = T := rfl
  rw [hE1p, hE2p, hTz] at hp_dt hp_dtt hp_dz
  rw [hE1m, hE2m, hTz] at hq_dt hq_dtt hq_dz
  have hp_vec' : travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z =
      ![hp₁ T * E₁p, hp₂ T * E₂p] := hp_vec
  have hq_vec' : travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂ t z =
      ![hq₁ T * E₁m, hq₂ T * E₂m] := hq_vec
  rcases hode T with ⟨hp1_dd, hp2_dd, hq1_dd, hq2_dd⟩
  dsimp only
  rw [hpq_eq, hpqt_eq, hptq_eq, hp_dt, hp_dtt, hp_dz, hq_dt, hq_dtt, hq_dz, hp_vec', hq_vec']
  constructor
  · ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, one_mul, one_pow]
      rw [hdS_eq]
      have hp1_dd' : deriv (deriv hp₁) T =
          (2 * (hp₁ T * hq₁ T + hp₂ T * hq₂ T) + ω₁ - (c₁ : ℂ) ^ 2 / 4) * hp₁ T := by
        convert hp1_dd using 2; dsimp only [ω₁]; ring
      have halg := travelingWave_alg_p c₁ ω₁ α (hp₁ T) (deriv hp₁ T) (deriv (deriv hp₁) T)
        (hq₁ T) (deriv hq₁ T) (hp₂ T) (deriv hp₂ T) (hq₂ T) (deriv hq₂ T) Wtot E₁p
        hp1_dd' hW_eq
      dsimp only [S, ω₁] at halg ⊢
      linear_combination halg
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, one_pow]
      rw [hdS_eq]
      have hp2_dd' : deriv (deriv hp₂) T =
          (2 * (hp₂ T * hq₂ T + hp₁ T * hq₁ T) + ω₂ - (c₁ : ℂ) ^ 2 / 4) * hp₂ T := by
        convert hp2_dd using 2; dsimp only [ω₂]; ring
      have hW_eq' : Wtot =
          deriv hp₂ T * hq₂ T - hp₂ T * deriv hq₂ T +
            (deriv hp₁ T * hq₁ T - hp₁ T * deriv hq₁ T) := by rw [hW_eq]; ring
      have halg := travelingWave_alg_p c₁ ω₂ α (hp₂ T) (deriv hp₂ T) (deriv (deriv hp₂) T)
        (hq₂ T) (deriv hq₂ T) (hp₁ T) (deriv hp₁ T) (hq₁ T) (deriv hq₁ T) Wtot E₂p
        hp2_dd' hW_eq'
      dsimp only [S, ω₂] at halg ⊢
      linear_combination halg
  · ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, neg_mul, one_mul, even_two, Even.neg_pow, one_pow]
      rw [hdS_eq]
      have hq1_dd' : deriv (deriv hq₁) T =
          (2 * (hp₁ T * hq₁ T + hp₂ T * hq₂ T) + ω₁ - (c₁ : ℂ) ^ 2 / 4) * hq₁ T := by
        convert hq1_dd using 2; dsimp only [ω₁]; ring
      have halg := travelingWave_alg_q c₁ ω₁ α (hp₁ T) (deriv hp₁ T) (hq₁ T) (deriv hq₁ T)
        (deriv (deriv hq₁) T) (hp₂ T) (deriv hp₂ T) (hq₂ T) (deriv hq₂ T) Wtot E₁m
        hq1_dd' hW_eq
      dsimp only [S, ω₁] at halg ⊢
      linear_combination halg
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, neg_mul, one_mul, even_two,
        Even.neg_pow, one_pow]
      rw [hdS_eq]
      have hq2_dd' : deriv (deriv hq₂) T =
          (2 * (hp₂ T * hq₂ T + hp₁ T * hq₁ T) + ω₂ - (c₁ : ℂ) ^ 2 / 4) * hq₂ T := by
        convert hq2_dd using 2; dsimp only [ω₂]; ring
      have hW_eq' : Wtot =
          deriv hp₂ T * hq₂ T - hp₂ T * deriv hq₂ T +
            (deriv hp₁ T * hq₁ T - hp₁ T * deriv hq₁ T) := by rw [hW_eq]; ring
      have halg := travelingWave_alg_q c₁ ω₂ α (hp₂ T) (deriv hp₂ T) (hq₂ T) (deriv hq₂ T)
        (deriv (deriv hq₂) T) (hp₁ T) (deriv hp₁ T) (hq₁ T) (deriv hq₁ T) Wtot E₂m
        hq2_dd' hW_eq'
      dsimp only [S, ω₂] at halg ⊢
      linear_combination halg

/-- Specialization of `isKunduEckhausSolution_travelingWave` to `α = 0` yielding a solution of
the vector Manakov system `IsManakovSolution`. -/
theorem isManakovSolution_travelingWave
    (c₁ : ℝ) (c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE (c₁ : ℂ) c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    IsManakovSolution
      (travelingWaveP c₁ c₂ c₃ 0 hp₁ hp₂ hq₁ hq₂)
      (travelingWaveQ c₁ c₂ c₃ 0 hp₁ hp₂ hq₁ hq₂) := by
  rw [isManakovSolution_def]
  exact isKunduEckhausSolution_travelingWave c₁ c₂ c₃ 0 hp₁ hp₂ hq₁ hq₂ h

/-- Under the stationary involution `hq₁ = σ₁ * star hp₁`, `hq₂ = σ₂ * star hp₂` and real
parameters `c₂, c₃, α`, the traveling-wave phase is real-valued and `(travelingWaveP,
travelingWaveQ)` satisfies `IsDiagonalReduction σ₁ σ₂`. -/
theorem isDiagonalReduction_travelingWave
    (σ₁ σ₂ c₁ : ℝ) (c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (hp1_diff : DifferentiableAt ℝ hp₁ 0)
    (hp2_diff : DifferentiableAt ℝ hp₂ 0)
    (hc2 : star c₂ = c₂) (hc3 : star c₃ = c₃) (hα : star α = α)
    (hq1 : ∀ t, hq₁ t = (σ₁ : ℂ) * star (hp₁ t))
    (hq2 : ∀ t, hq₂ t = (σ₂ : ℂ) * star (hp₂ t)) :
    IsDiagonalReduction σ₁ σ₂
      (travelingWaveP c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂)
      (travelingWaveQ c₁ c₂ c₃ α hp₁ hp₂ hq₁ hq₂) := by
  rw [isDiagonalReduction_def]
  let S : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ + hp₂ τ * hq₂ τ
  let Wtot := deriv hp₁ 0 * hq₁ 0 - hp₁ 0 * deriv hq₁ 0 +
    (deriv hp₂ 0 * hq₂ 0 - hp₂ 0 * deriv hq₂ 0)
  have hS_star : ∀ τ, star (S τ) = S τ := fun τ ↦ by
    dsimp only [S]
    rw [hq1 τ, hq2 τ]
    simp only [star_add, star_mul, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hdhq1 : deriv hq₁ 0 = (σ₁ : ℂ) * star (deriv hp₁ 0) := by
    have hst : HasDerivAt (fun t ↦ star (hp₁ t)) (star (deriv hp₁ 0)) 0 := by
      simpa [Function.comp_def] using
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp1_diff.hasDerivAt
    rw [funext hq1]
    exact (hst.const_mul (σ₁ : ℂ)).deriv
  have hdhq2 : deriv hq₂ 0 = (σ₂ : ℂ) * star (deriv hp₂ 0) := by
    have hst : HasDerivAt (fun t ↦ star (hp₂ t)) (star (deriv hp₂ 0)) 0 := by
      simpa [Function.comp_def] using
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp2_diff.hasDerivAt
    rw [funext hq2]
    exact (hst.const_mul (σ₂ : ℂ)).deriv
  have hW_star : star Wtot = -Wtot := by
    dsimp only [Wtot]
    rw [hq1 0, hq2 0, hdhq1, hdhq2]
    simp only [star_add, star_sub, star_mul, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hIS_star : ∀ T : ℝ,
      star (∫ τ in (0 : ℝ)..T, S τ) = ∫ τ in (0 : ℝ)..T, S τ := fun T ↦ by
    simp only [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
    congr 1
    ext τ
    exact hS_star τ
  have hθ_star : ∀ (ω : ℂ), star ω = ω → ∀ t z,
      star (travelingWavePhase c₁ α ω S Wtot t z) =
        travelingWavePhase c₁ α ω S Wtot t z := fun ω hω t z ↦ by
    rw [travelingWavePhase_apply]
    have hc1_star : star (c₁ : ℂ) = (c₁ : ℂ) := by simp
    have ht_star : star (t : ℂ) = (t : ℂ) := by simp
    have hz_star : star (z : ℂ) = (z : ℂ) := by simp
    have hI_star : star Complex.I = -Complex.I := by simp
    simp only [star_add, star_sub, star_mul, star_div₀, star_pow, star_ofNat,
      hc1_star, ht_star, hz_star, hI_star, hω, hα, hW_star, hIS_star (t - c₁ * z)]
    ring
  have hω1 : star (2 * c₂ + c₃) = 2 * c₂ + c₃ := by
    simp only [star_add, star_mul, star_ofNat, hc2, hc3]; ring
  have hω2 : star (c₂ + 2 * c₃) = c₂ + 2 * c₃ := by
    simp only [star_add, star_mul, star_ofNat, hc2, hc3]; ring
  intro t z
  have hexp_star : ∀ θ : ℂ, star θ = θ →
      star (Complex.exp (Complex.I * θ)) = Complex.exp (-Complex.I * θ) := fun θ hθ ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
    have harg : star (Complex.I * θ) = -Complex.I * θ := by
      have hI_star : star Complex.I = -Complex.I := by simp
      rw [star_mul, hI_star, hθ]
      ring
    rw [harg]
  constructor
  · simp only [travelingWaveQ_apply, travelingWaveP_apply, ↓reduceIte, star_mul]
    rw [hq1 (t - c₁ * z), hexp_star _ (hθ_star (2 * c₂ + c₃) hω1 t z)]
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [travelingWaveQ_apply, travelingWaveP_apply, h10, ↓reduceIte, star_mul]
    rw [hq2 (t - c₁ * z), hexp_star _ (hθ_star (c₂ + 2 * c₃) hω2 t z)]
    ring

end Papers.arxiv_2211_12895
