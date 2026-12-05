module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14407.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import Mathlib.Analysis.RCLike.Sqrt
import PaperLib.MeasureTheory.Integral.IntegralGeometry.Kernels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Instantons, Zero Modes, and Dilute Gas Sums

Formalization of Sections 2.2, 5, and 6 of `arXiv:2207.14407v2` (*Instantons and transseries of
the Mathieu potential deformed by a $\mathcal{PT}$-symmetry parameter*).

## Main results

- **Sec 2.2 (`usualInstanton`, `usualInstantonWith`)**: `(0, π)` range, ODE `HasDerivAt`,
  limits `0`/`π`, general-`(m, g)` WKB and `ℝ` Euclidean action `2 * √(2 * m) / g`, and `(1, 1)`
  value `2 * √2`.
- **Sec 5 (`|δ| < 1`, `deformedInstanton`, `deformedInstantonComplete`)**: `arctan`-`exp`
  equivalence, `eq:completesol` identity `arctan_sub_sqrt_one_add_sq`, `C₁ = 0` specialization,
  `re`/`im`/`HasDerivAt`, quarter-integer `C₁` ODE vs. general `C₁ ∈ ℂ` counterexamples,
  ODE, monotonicity in `t` and `|δ|`, Fig. 2 witness, `δ → 1⁻` and `δ = 1` collapse to `π / 2`,
  WKB and Bogomolny Euclidean action `2 * √2 * (1 - δ^2)^(1/4)`, and `(1 - δ)` counterexamples.
- **Sec 5 (`δ = 1`, `deltaOneInstanton`)**: `ptMathieuPotential 1 z = exp (2 * I * z)`, no saddle
  points, ODE & principal square root branch on `t > 0`, `±π/2` jump discontinuity at `t = 0`,
  `t > 0` agreement vs `t < 0` disagreement with `deformedInstanton 1`, and literal refutations.
- **Sec 6 (`diluteGasSum`, zero mode)**: Pöschl–Teller curvature `ω^2 (1 - 2 / cosh^2(ωt))`,
  zero-mode ODE and $L^2(\mathbb{R})$ norm `S(δ)`, Poisson unimodality, double-series summability,
  `Real.besselI` evaluations, `ħ → 0⁺` density suppression, and sign-typo counterexample.
-/

public section

open scoped Real Topology
open Filter MeasureTheory PaperLib

namespace Papers.arxiv_2207_14407

/-! ### Private Trigonometric, Exponential, and Calculus Helpers -/

private lemma sin_two_mul_arctan_exp (z : ℝ) :
    Real.sin (2 * Real.arctan (Real.exp z)) = 1 / Real.cosh z := by
  have he : 0 < Real.exp z := Real.exp_pos z
  have hsq : Real.sqrt (1 + Real.exp z ^ 2) ^ 2 = 1 + Real.exp z ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (Real.exp z / Real.sqrt (1 + Real.exp z ^ 2)) * (1 / Real.sqrt (1 + Real.exp z ^ 2))
      = 2 * Real.exp z / Real.sqrt (1 + Real.exp z ^ 2) ^ 2 := by ring
    _ = 1 / Real.cosh z := by rw [hsq, Real.cosh_eq, Real.exp_neg]; field_simp [he.ne']; ring

private lemma hasDerivAt_two_mul_arctan_exp (ω t : ℝ) :
    HasDerivAt (fun s ↦ 2 * Real.arctan (Real.exp (ω * s)))
      (ω * Real.sin (2 * Real.arctan (Real.exp (ω * t)))) t := by
  have h1 : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  refine ((h1.exp.arctan).const_mul 2).congr_deriv ?_
  rw [sin_two_mul_arctan_exp, Real.cosh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos (ω * t)).ne']; ring

private lemma tendsto_two_mul_arctan_exp_atBot {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun t : ℝ ↦ 2 * Real.arctan (Real.exp (ω * t))) atBot (𝓝 0) := by
  have h := (Real.continuous_arctan.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hω))
  simpa [Function.comp_def, Real.arctan_zero] using h.const_mul 2

private lemma tendsto_two_mul_arctan_exp_atTop {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun t : ℝ ↦ 2 * Real.arctan (Real.exp (ω * t))) atTop (𝓝 Real.pi) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hω))
  simpa [Function.comp_def, mul_div_cancel₀] using h.const_mul 2

/-! ### Section 2.2: Usual Hermitian Instanton -/

/-- The usual Hermitian instanton stays strictly inside `(0, π)`. -/
theorem usualInstanton_mem_Ioo (t : ℝ) : usualInstanton t ∈ Set.Ioo 0 Real.pi := by
  rw [usualInstanton_apply]
  exact ⟨by linarith [Real.arctan_pos.mpr (Real.exp_pos (Real.sqrt 2 * t))],
    by linarith [Real.arctan_lt_pi_div_two (Real.exp (Real.sqrt 2 * t))]⟩

/-- At `t = 0`, the usual Hermitian instanton passes through `π / 2`. -/
theorem usualInstanton_zero : usualInstanton 0 = Real.pi / 2 := by
  rw [usualInstanton_apply, mul_zero, Real.exp_zero, Real.arctan_one]; ring

/-- Derivative of `usualInstanton` expressed in trigonometric form `√2 * sin(x_U(t))`. -/
theorem usualInstanton_hasDerivAt_sin (t : ℝ) :
    HasDerivAt usualInstanton (Real.sqrt 2 * Real.sin (usualInstanton t)) t := by
  rw [usualInstanton_def]; exact hasDerivAt_two_mul_arctan_exp (Real.sqrt 2) t

/-- The usual Hermitian instanton solves `ẋ = √(2 * V_U(x))`. -/
theorem usualInstanton_hasDerivAt (t : ℝ) :
    HasDerivAt usualInstanton
      (Real.sqrt (2 * hermitianMathieuPotentialReal (usualInstanton t))) t := by
  refine (usualInstanton_hasDerivAt_sin t).congr_deriv ?_
  have hsin : 0 ≤ Real.sin (usualInstanton t) :=
    (Real.sin_pos_of_pos_of_lt_pi (usualInstanton_mem_Ioo t).1 (usualInstanton_mem_Ioo t).2).le
  rw [hermitianMathieuPotentialReal_apply,
    show 2 * Real.sin (usualInstanton t) ^ 2 = (Real.sqrt 2 * Real.sin (usualInstanton t)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]]
  exact (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hsin)).symm

/-- As `t → -∞`, `usualInstanton t → 0`. -/
theorem usualInstanton_tendsto_atBot : Tendsto usualInstanton atBot (𝓝 0) := by
  rw [usualInstanton_def]
  exact tendsto_two_mul_arctan_exp_atBot (Real.sqrt_pos.mpr (by norm_num))

/-- As `t → +∞`, `usualInstanton t → π`. -/
theorem usualInstanton_tendsto_atTop : Tendsto usualInstanton atTop (𝓝 Real.pi) := by
  rw [usualInstanton_def]
  exact tendsto_two_mul_arctan_exp_atTop (Real.sqrt_pos.mpr (by norm_num))

/-- The repaired usual Hermitian instanton action equals `2 * √2`. -/
theorem usualInstantonAction_eq : usualInstantonAction = 2 * Real.sqrt 2 := by
  rw [usualInstantonAction_def]
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt (2 * hermitianMathieuPotentialReal x))
      (fun x ↦ Real.sqrt 2 * Real.sin x) (Set.uIcc 0 Real.pi) := by
    intro x hx; dsimp only; rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    rw [hermitianMathieuPotentialReal_apply,
      show 2 * Real.sin x ^ 2 = (Real.sqrt 2 * Real.sin x) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]]
    exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hsin)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_sin]
  simp [Real.cos_zero, Real.cos_pi]; ring

/-- For `m = 1` and `g = 1`, `usualInstantonWith 1 1` reduces to `usualInstanton`. -/
theorem usualInstantonWith_one_one (t : ℝ) :
    usualInstantonWith 1 1 t = usualInstanton t := by
  rw [usualInstantonWith_apply, usualInstanton_apply]; norm_num

/-- The general-parameter usual Hermitian instanton stays strictly inside `(0, π)`. -/
theorem usualInstantonWith_mem_Ioo (m g t : ℝ) :
    usualInstantonWith m g t ∈ Set.Ioo 0 Real.pi := by
  rw [usualInstantonWith_apply]
  exact ⟨by linarith [Real.arctan_pos.mpr (Real.exp_pos (Real.sqrt (2 / (m * g ^ 2)) * t))],
    by linarith [Real.arctan_lt_pi_div_two (Real.exp (Real.sqrt (2 / (m * g ^ 2)) * t))]⟩

private lemma usualInstantonWith_hasDerivAt_sin (m g t : ℝ) :
    HasDerivAt (usualInstantonWith m g)
      (Real.sqrt (2 / (m * g ^ 2)) * Real.sin (usualInstantonWith m g t)) t := by
  rw [usualInstantonWith_def]
  exact hasDerivAt_two_mul_arctan_exp (Real.sqrt (2 / (m * g ^ 2))) t

/-- For `m, g > 0`, `usualInstantonWith m g` solves `ẋ_U = √(2 V_U(x_U) / (m g^2))`. -/
theorem usualInstantonWith_hasDerivAt {m g : ℝ} (hm : 0 < m) (hg : 0 < g) (t : ℝ) :
    HasDerivAt (usualInstantonWith m g)
      (Real.sqrt (2 / (m * g ^ 2) * hermitianMathieuPotentialReal (usualInstantonWith m g t)))
      t := by
  refine (usualInstantonWith_hasDerivAt_sin m g t).congr_deriv ?_
  have hsin : 0 ≤ Real.sin (usualInstantonWith m g t) :=
    (Real.sin_pos_of_pos_of_lt_pi (usualInstantonWith_mem_Ioo m g t).1
      (usualInstantonWith_mem_Ioo m g t).2).le
  have hω : 0 ≤ 2 / (m * g ^ 2) := by positivity
  rw [hermitianMathieuPotentialReal_apply,
    show 2 / (m * g ^ 2) * Real.sin (usualInstantonWith m g t) ^ 2 =
        (Real.sqrt (2 / (m * g ^ 2)) * Real.sin (usualInstantonWith m g t)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hω]]
  exact (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hsin)).symm

/-- For `m, g > 0`, the general-`(m, g)` WKB instanton action equals `2 √(2 m) / g`. -/
theorem usualInstantonWith_wkb_action {m g : ℝ} (hm : 0 < m) (hg : 0 < g) :
    m * ∫ x in (0 : ℝ)..Real.pi, Real.sqrt (2 * hermitianMathieuPotentialReal x / (m * g ^ 2)) =
      2 * Real.sqrt (2 * m) / g := by
  have hω : 0 ≤ 2 / (m * g ^ 2) := by positivity
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt (2 * hermitianMathieuPotentialReal x / (m * g ^ 2)))
      (fun x ↦ Real.sqrt (2 / (m * g ^ 2)) * Real.sin x) (Set.uIcc 0 Real.pi) := by
    intro x hx; dsimp only; rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    rw [hermitianMathieuPotentialReal_apply,
      show 2 * Real.sin x ^ 2 / (m * g ^ 2) = (Real.sqrt (2 / (m * g ^ 2)) * Real.sin x) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hω]; ring]
    exact Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hsin)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_sin]
  have hcos : Real.cos 0 - Real.cos Real.pi = 2 := by simp [Real.cos_zero, Real.cos_pi]; norm_num
  have hscale : m * Real.sqrt (2 / (m * g ^ 2)) = Real.sqrt (2 * m) / g := by
    calc m * Real.sqrt (2 / (m * g ^ 2))
        = Real.sqrt (m ^ 2) * Real.sqrt (2 / (m * g ^ 2)) := by rw [Real.sqrt_sq hm.le]
      _ = Real.sqrt (m ^ 2 * (2 / (m * g ^ 2))) := (Real.sqrt_mul (sq_nonneg m) _).symm
      _ = Real.sqrt (2 * m / g ^ 2) := by congr 1; field_simp [hm.ne', hg.ne']
      _ = Real.sqrt (2 * m) / Real.sqrt (g ^ 2) := Real.sqrt_div (by positivity) _
      _ = Real.sqrt (2 * m) / g := by rw [Real.sqrt_sq hg.le]
  rw [hcos, ← mul_assoc, hscale]; ring

/-- For `m, g > 0`, the Euclidean action of `usualInstantonWith m g` over `ℝ` equals
`2 √(2 m) / g`. -/
theorem usualInstantonWith_euclidean_action {m g : ℝ} (hm : 0 < m) (hg : 0 < g) :
    ∫ t : ℝ,
      (m / 2 * deriv (usualInstantonWith m g) t ^ 2 +
        hermitianMathieuPotentialReal (usualInstantonWith m g t) / g ^ 2) =
      2 * Real.sqrt (2 * m) / g := by
  let ω : ℝ := Real.sqrt (2 / (m * g ^ 2))
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = 2 / (m * g ^ 2) := Real.sq_sqrt (by positivity)
  have hmω : m * ω = Real.sqrt (2 * m) / g := by
    calc m * ω = Real.sqrt (m ^ 2) * Real.sqrt (2 / (m * g ^ 2)) := by
          rw [Real.sqrt_sq hm.le]
      _ = Real.sqrt (m ^ 2 * (2 / (m * g ^ 2))) := (Real.sqrt_mul (sq_nonneg m) _).symm
      _ = Real.sqrt (2 * m / g ^ 2) := by congr 1; field_simp [hm.ne', hg.ne']
      _ = Real.sqrt (2 * m) / Real.sqrt (g ^ 2) := Real.sqrt_div (by positivity) _
      _ = Real.sqrt (2 * m) / g := by rw [Real.sqrt_sq hg.le]
  let f : ℝ → ℝ := fun t ↦ -(m * ω) * Real.cos (usualInstantonWith m g t)
  let f' : ℝ → ℝ := fun t ↦
    m / 2 * deriv (usualInstantonWith m g) t ^ 2 +
      hermitianMathieuPotentialReal (usualInstantonWith m g t) / g ^ 2
  have hf'_eq : ∀ t : ℝ, f' t = m * (ω * Real.sin (usualInstantonWith m g t)) ^ 2 := fun t ↦ by
    dsimp only [f']
    rw [(usualInstantonWith_hasDerivAt_sin m g t).deriv, hermitianMathieuPotentialReal_apply]
    change m / 2 * (ω * Real.sin (usualInstantonWith m g t)) ^ 2 +
        Real.sin (usualInstantonWith m g t) ^ 2 / g ^ 2 =
      m * (ω * Real.sin (usualInstantonWith m g t)) ^ 2
    rw [mul_pow, hω_sq]; field_simp [hm.ne', hg.ne']; ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    dsimp only [f]
    refine ((usualInstantonWith_hasDerivAt_sin m g t).cos.const_mul (-(m * ω))).congr_deriv ?_
    rw [hf'_eq t]; ring
  have hf'_nonneg : ∀ t : ℝ, 0 ≤ f' t := fun t ↦ by
    rw [hf'_eq t]; exact mul_nonneg hm.le (sq_nonneg _)
  have hbot_x : Tendsto (usualInstantonWith m g) atBot (𝓝 0) := by
    rw [usualInstantonWith_def]; exact tendsto_two_mul_arctan_exp_atBot hω
  have htop_x : Tendsto (usualInstantonWith m g) atTop (𝓝 Real.pi) := by
    rw [usualInstantonWith_def]; exact tendsto_two_mul_arctan_exp_atTop hω
  have hbot : Tendsto f atBot (𝓝 (-(m * ω))) := by
    simpa [f, Function.comp_def, Real.cos_zero] using
      ((Real.continuous_cos.tendsto 0).comp hbot_x).const_mul (-(m * ω))
  have htop : Tendsto f atTop (𝓝 (m * ω)) := by
    simpa [f, Function.comp_def, Real.cos_pi] using
      ((Real.continuous_cos.tendsto Real.pi).comp htop_x).const_mul (-(m * ω))
  have hIoi : IntegrableOn f' (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hf_deriv t) (fun t _ ↦ hf'_nonneg t) htop
  have hIio : IntegrableOn f' (Set.Iio (0 : ℝ)) := by
    have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ -f (-s)) (f' (-t)) t := fun t ↦ by
      refine (((hf_deriv (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv ?_; simp [mul_comm]
    have hg_top : Tendsto (fun s ↦ -f (-s)) atTop (𝓝 (m * ω)) := by
      simpa only [Function.comp_def, neg_neg] using (hbot.comp tendsto_neg_atTop_atBot).neg
    have hneg : IntegrableOn (fun t ↦ f' (-t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hg_deriv t) (fun t _ ↦ hf'_nonneg (-t)) hg_top
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f') (s := Set.Iio (0 : ℝ))
    rw [show (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) by ext t; simp] at hmp
    exact hmp.mp hneg
  have hint : Integrable f' := integrableOn_univ.mp <|
    (Set.Iic_union_Ioi (a := (0 : ℝ))).symm ▸ (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi
  have hval := integral_of_hasDerivAt_of_tendsto hf_deriv hint hbot htop
  change ∫ t : ℝ, f' t = 2 * Real.sqrt (2 * m) / g
  rw [hval, hmω]; ring

/-! ### Section 5 (`|δ| < 1`): Deformed Instanton Solution -/

/-- The deformed harmonic frequency `ω(δ)` is always nonnegative. -/
theorem instantonFreq_nonneg (δ : ℝ) : 0 ≤ instantonFreq δ := by
  rw [instantonFreq_apply]; exact Real.sqrt_nonneg _

/-- For `|δ| < 1`, the deformed harmonic frequency `ω(δ)` is strictly positive. -/
theorem instantonFreq_pos {δ : ℝ} (hδ : |δ| < 1) : 0 < instantonFreq δ := by
  rw [instantonFreq_apply]
  have hsq : δ ^ 2 < 1 := by simpa using sq_lt_sq' (abs_lt.mp hδ).1 (abs_lt.mp hδ).2
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))

/-- Parity of the harmonic frequency `ω(-δ) = ω(δ)`. -/
theorem instantonFreq_neg (δ : ℝ) : instantonFreq (-δ) = instantonFreq δ := by simp

/-- At `δ = 0`, `ω(0) = √2`. -/
theorem instantonFreq_zero : instantonFreq 0 = Real.sqrt 2 := by simp [instantonFreq_apply]

/-- Square identity `ω(δ)^2 = 2 * √(1 - δ^2)`. -/
theorem instantonFreq_sq (δ : ℝ) : instantonFreq δ ^ 2 = 2 * Real.sqrt (1 - δ ^ 2) := by
  rw [instantonFreq_apply]; exact Real.sq_sqrt (by positivity)

/-- Power form `ω(δ) = √2 * (1 - δ^2)^(1/4)` for `|δ| ≤ 1`. -/
theorem instantonFreq_eq_rpow {δ : ℝ} (hδ : |δ| ≤ 1) :
    instantonFreq δ = Real.sqrt 2 * (1 - δ ^ 2) ^ ((1 : ℝ) / 4) := by
  have h1 : 0 ≤ 1 - δ ^ 2 := by nlinarith [abs_le.mp hδ]
  rw [instantonFreq_apply, Real.sqrt_mul (by norm_num),
    Real.sqrt_eq_rpow (Real.sqrt (1 - δ ^ 2)), Real.sqrt_eq_rpow (1 - δ ^ 2), ← Real.rpow_mul h1]
  norm_num

/-- Equivalent `arctan(exp(ω t))` form of `deformedInstanton`. -/
theorem deformedInstanton_eq_arctan (δ t : ℝ) :
    deformedInstanton δ t = 2 * Real.arctan (Real.exp (instantonFreq δ * t)) := by
  rw [deformedInstanton_apply, Real.arccot_def,
    show Real.exp (-t * instantonFreq δ) = (Real.exp (instantonFreq δ * t))⁻¹ by
      rw [← Real.exp_neg]; ring_nf, Real.arctan_inv_of_pos (Real.exp_pos _)]; ring

/-- The deformed instanton takes values in `(0, π)`. -/
theorem deformedInstanton_mem_Ioo (δ t : ℝ) : deformedInstanton δ t ∈ Set.Ioo 0 Real.pi := by
  rw [deformedInstanton_eq_arctan]
  exact ⟨by linarith [Real.arctan_pos.mpr (Real.exp_pos (instantonFreq δ * t))],
    by linarith [Real.arctan_lt_pi_div_two (Real.exp (instantonFreq δ * t))]⟩

/-- At `t = 0`, `deformedInstanton δ 0 = π / 2`. -/
theorem deformedInstanton_zero (δ : ℝ) : deformedInstanton δ 0 = Real.pi / 2 := by
  rw [deformedInstanton_apply, neg_zero, zero_mul, Real.exp_zero, Real.arccot_def,
    Real.arctan_one]; ring

/-- At `δ = 0`, `deformedInstanton 0` reduces to `usualInstanton`. -/
theorem deformedInstanton_zero_delta (t : ℝ) : deformedInstanton 0 t = usualInstanton t := by
  rw [deformedInstanton_eq_arctan, instantonFreq_zero, usualInstanton_apply]

/-- For `|δ| < 1`, `deformedInstanton δ` is strictly increasing in `t`. -/
theorem deformedInstanton_strictMono {δ : ℝ} (hδ : |δ| < 1) :
    StrictMono (deformedInstanton δ) := by
  intro a b hab
  rw [deformedInstanton_eq_arctan, deformedInstanton_eq_arctan]
  linarith [Real.arctan_strictMono
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (instantonFreq_pos hδ)))]

/-- Derivative of `deformedInstanton δ` in hyperbolic form `ω / cosh(ω * t)`. -/
theorem deformedInstanton_hasDerivAt_cosh (δ t : ℝ) :
    HasDerivAt (deformedInstanton δ)
      (instantonFreq δ / Real.cosh (instantonFreq δ * t)) t := by
  rw [show deformedInstanton δ = fun s ↦ 2 * Real.arctan (Real.exp (instantonFreq δ * s)) from
    funext (deformedInstanton_eq_arctan δ)]
  refine (hasDerivAt_two_mul_arctan_exp (instantonFreq δ) t).congr_deriv ?_
  rw [sin_two_mul_arctan_exp]; ring

/-- Derivative of `deformedInstanton δ` in trigonometric form `ω * sin(x_I(t))`. -/
theorem deformedInstanton_hasDerivAt_sin (δ t : ℝ) :
    HasDerivAt (deformedInstanton δ)
      (instantonFreq δ * Real.sin (deformedInstanton δ t)) t := by
  refine (deformedInstanton_hasDerivAt_cosh δ t).congr_deriv ?_
  rw [deformedInstanton_eq_arctan, sin_two_mul_arctan_exp]; ring

/-- The deformed instanton satisfies `ẋ = √(2 * 𝒱(x, δ))`. -/
theorem deformedInstanton_hasDerivAt (δ t : ℝ) :
    HasDerivAt (deformedInstanton δ)
      (Real.sqrt (2 * deformedHermitianPotential δ (deformedInstanton δ t))) t := by
  refine (deformedInstanton_hasDerivAt_sin δ t).congr_deriv ?_
  have hsin : 0 ≤ Real.sin (deformedInstanton δ t) :=
    (Real.sin_pos_of_pos_of_lt_pi (deformedInstanton_mem_Ioo δ t).1
      (deformedInstanton_mem_Ioo δ t).2).le
  rw [deformedHermitianPotential_apply,
    show 2 * (Real.sqrt (1 - δ ^ 2) * Real.sin (deformedInstanton δ t) ^ 2) =
        (instantonFreq δ * Real.sin (deformedInstanton δ t)) ^ 2 by
      rw [mul_pow, instantonFreq_sq]; ring]
  exact (Real.sqrt_sq (mul_nonneg (instantonFreq_nonneg δ) hsin)).symm

/-- Explicit value of `deriv (deformedInstanton δ) t` as `ω / cosh(ω * t)`. -/
theorem deformedInstanton_deriv_eq_cosh (δ t : ℝ) :
    deriv (deformedInstanton δ) t = instantonFreq δ / Real.cosh (instantonFreq δ * t) :=
  (deformedInstanton_hasDerivAt_cosh δ t).deriv

/-- Explicit value of `deriv (deformedInstanton δ) t` as `ω * sin(x_I(t))`. -/
theorem deformedInstanton_deriv_eq_sin (δ t : ℝ) :
    deriv (deformedInstanton δ) t = instantonFreq δ * Real.sin (deformedInstanton δ t) :=
  (deformedInstanton_hasDerivAt_sin δ t).deriv

/-- For `|δ| < 1`, `deformedInstanton δ t → 0` as `t → -∞`. -/
theorem deformedInstanton_tendsto_atBot {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (deformedInstanton δ) atBot (𝓝 0) := by
  rw [show deformedInstanton δ = fun t ↦ 2 * Real.arctan (Real.exp (instantonFreq δ * t)) from
    funext (deformedInstanton_eq_arctan δ)]
  exact tendsto_two_mul_arctan_exp_atBot (instantonFreq_pos hδ)

/-- For `|δ| < 1`, `deformedInstanton δ t → π` as `t → +∞`. -/
theorem deformedInstanton_tendsto_atTop {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (deformedInstanton δ) atTop (𝓝 Real.pi) := by
  rw [show deformedInstanton δ = fun t ↦ 2 * Real.arctan (Real.exp (instantonFreq δ * t)) from
    funext (deformedInstanton_eq_arctan δ)]
  exact tendsto_two_mul_arctan_exp_atTop (instantonFreq_pos hδ)

/-- Exact half-angle arctangent identity relating Eq. (`eq:completesol`) to `2 * arccot u`
for `u > 0`. -/
theorem arctan_sub_sqrt_one_add_sq (u : ℝ) (hu : 0 < u) :
    -4 * Real.arctan (u - Real.sqrt (1 + u ^ 2)) = 2 * Real.arccot u := by
  let x : ℝ := Real.sqrt (1 + u ^ 2) - u
  have hx_pos : 0 < x := by
    have hlt : u < Real.sqrt (1 + u ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hu.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    dsimp only [x]; linarith
  have hx_lt_one : x < 1 := by
    have hlt : Real.sqrt (1 + u ^ 2) < u + 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ u + 1)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp only [x]; linarith
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 1 - x ^ 2 = 2 * u * x := by
    dsimp only [x]
    calc 1 - (Real.sqrt (1 + u ^ 2) - u) ^ 2
        = 1 - (Real.sqrt (1 + u ^ 2) ^ 2 - 2 * u * Real.sqrt (1 + u ^ 2) + u ^ 2) := by ring
      _ = 1 - (1 + u ^ 2 - 2 * u * Real.sqrt (1 + u ^ 2) + u ^ 2) := by rw [hsq]
      _ = 2 * u * (Real.sqrt (1 + u ^ 2) - u) := by ring
  have harc : 2 * Real.arctan x = Real.arccot u := by
    rw [Real.two_mul_arctan (by linarith) hx_lt_one, hden]
    have hrat : 2 * x / (2 * u * x) = u⁻¹ := by field_simp [hx_pos.ne', hu.ne']
    rw [hrat, Real.arctan_inv_of_pos hu, ← Real.arccot_def]
  rw [show u - Real.sqrt (1 + u ^ 2) = -x by dsimp only [x]; ring, Real.arctan_neg]
  linarith [harc]

/-- For `C₁ = 0`, Eq. (`eq:completesol`) specializes identically to `deformedInstanton δ t`. -/
theorem deformedInstantonComplete_zero_eq (δ t : ℝ) :
    deformedInstantonComplete δ 0 t = (deformedInstanton δ t : ℂ) := by
  rw [deformedInstantonComplete_apply, mul_zero, add_zero, deformedInstanton_apply]
  have hexp : Real.exp (-2 * t * instantonFreq δ) = Real.exp (-t * instantonFreq δ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  have hid := congrArg ((↑) : ℝ → ℂ)
    (arctan_sub_sqrt_one_add_sq (Real.exp (-t * instantonFreq δ)) (Real.exp_pos _))
  push_cast at hid ⊢
  exact hid

private lemma deformedInstantonComplete_eq_add (δ : ℝ) (C₁ : ℂ) (t : ℝ) :
    deformedInstantonComplete δ C₁ t = (deformedInstanton δ t : ℂ) + 4 * (Real.pi : ℂ) * C₁ := by
  have h0 := deformedInstantonComplete_zero_eq δ t
  rw [deformedInstantonComplete_apply, mul_zero, add_zero] at h0
  rw [deformedInstantonComplete_apply, h0]

/-- Real part of `deformedInstantonComplete δ C₁ t`. -/
theorem deformedInstantonComplete_re (δ : ℝ) (C₁ : ℂ) (t : ℝ) :
    (deformedInstantonComplete δ C₁ t).re = deformedInstanton δ t + 4 * Real.pi * C₁.re := by
  rw [deformedInstantonComplete_eq_add, Complex.add_re, Complex.ofReal_re,
    show (4 : ℂ) * (Real.pi : ℂ) * C₁ = ((4 * Real.pi : ℝ) : ℂ) * C₁ by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Imaginary part of `deformedInstantonComplete δ C₁ t`. -/
theorem deformedInstantonComplete_im (δ : ℝ) (C₁ : ℂ) (t : ℝ) :
    (deformedInstantonComplete δ C₁ t).im = 4 * Real.pi * C₁.im := by
  rw [deformedInstantonComplete_eq_add, Complex.add_im, Complex.ofReal_im, zero_add,
    show (4 : ℂ) * (Real.pi : ℂ) * C₁ = ((4 * Real.pi : ℝ) : ℂ) * C₁ by push_cast; ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Time derivative of `deformedInstantonComplete δ C₁`. -/
theorem deformedInstantonComplete_hasDerivAt (δ : ℝ) (C₁ : ℂ) (t : ℝ) :
    HasDerivAt (deformedInstantonComplete δ C₁)
      (instantonFreq δ * Real.sin (deformedInstanton δ t) : ℂ) t := by
  rw [show deformedInstantonComplete δ C₁ =
      fun s ↦ (deformedInstanton δ s : ℂ) + 4 * (Real.pi : ℂ) * C₁ from
    funext (deformedInstantonComplete_eq_add δ C₁)]
  refine (((deformedInstanton_hasDerivAt_sin δ t).ofReal_comp).add_const
    (4 * (Real.pi : ℂ) * C₁)).congr_deriv ?_
  push_cast; rfl

/-- For quarter-integer constants `C₁ = k / 4` (`k ∈ ℤ`), `deformedInstantonComplete` satisfies
the complex instanton ODE `ẋ^2 = 2 √(1 - δ^2) sin^2(x)` when `|δ| ≤ 1`. -/
theorem deformedInstantonComplete_ode_of_quarter_int {δ : ℝ} (hδ : |δ| ≤ 1) (k : ℤ) (t : ℝ) :
    deriv (deformedInstantonComplete δ ((k : ℂ) / 4)) t ^ 2 =
      2 * (Real.sqrt (1 - δ ^ 2) : ℂ) *
        Complex.sin (deformedInstantonComplete δ ((k : ℂ) / 4) t) ^ 2 := by
  rw [(deformedInstantonComplete_hasDerivAt δ ((k : ℂ) / 4) t).deriv,
    deformedInstantonComplete_eq_add]
  have h4 : 4 * (Real.pi : ℂ) * ((k : ℂ) / 4) = (k : ℂ) * (Real.pi : ℂ) := by ring
  have hsin_sq : Complex.sin ((deformedInstanton δ t : ℂ) + (k : ℂ) * (Real.pi : ℂ)) ^ 2 =
      Complex.sin (deformedInstanton δ t : ℂ) ^ 2 := by
    rw [Complex.sin_add, Complex.sin_int_mul_pi, mul_zero, add_zero, mul_pow]
    have hcos : Complex.cos ((k : ℂ) * (Real.pi : ℂ)) ^ 2 = 1 := by
      have hid := Complex.sin_sq_add_cos_sq ((k : ℂ) * (Real.pi : ℂ))
      rw [Complex.sin_int_mul_pi] at hid
      linear_combination hid
    rw [hcos, mul_one]
  rw [h4, hsin_sq]
  have h1 : 0 ≤ 1 - δ ^ 2 := by nlinarith [abs_le.mp hδ]
  have hfreq : (instantonFreq δ : ℂ) ^ 2 = 2 * (Real.sqrt (1 - δ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_pow, instantonFreq_eq_rpow hδ, mul_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul h1,
      show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    push_cast; rfl
  rw [show ((instantonFreq δ * Real.sin (deformedInstanton δ t) : ℂ)) ^ 2 =
      (instantonFreq δ : ℂ) ^ 2 * Complex.sin (deformedInstanton δ t : ℂ) ^ 2 by
    push_cast; ring, hfreq]

/-- Counterexample to arbitrary `C₁ ∈ ℂ` in Eq. (`eq:completesol`): for `δ = 0` and `C₁ = i`,
`deformedInstantonComplete 0 I` fails `ẋ^2 = 2 √(1 - δ^2) sin^2(x)` at `t = 0`. -/
theorem deformedInstantonComplete_I_ode_ne :
    deriv (deformedInstantonComplete 0 Complex.I) 0 ^ 2 ≠
      2 * (Real.sqrt (1 - (0 : ℝ) ^ 2) : ℂ) *
        Complex.sin (deformedInstantonComplete 0 Complex.I 0) ^ 2 := by
  rw [(deformedInstantonComplete_hasDerivAt 0 Complex.I 0).deriv,
    deformedInstantonComplete_eq_add, instantonFreq_zero, deformedInstanton_zero,
    Real.sin_pi_div_two]
  have hlhs : ((Real.sqrt 2 * (1 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
    push_cast; rw [mul_one, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin : Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + 4 * (Real.pi : ℂ) * Complex.I) =
      (Real.cosh (4 * Real.pi) : ℂ) := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) + 4 * (Real.pi : ℂ) * Complex.I =
        ((4 * Real.pi : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hcosh_gt : 1 < Real.cosh (4 * Real.pi) := Real.one_lt_cosh.mpr (by positivity)
  rw [hlhs, hsin, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, Complex.ofReal_one,
    mul_one]
  intro h
  have hre : (2 : ℝ) = 2 * Real.cosh (4 * Real.pi) ^ 2 := by exact_mod_cast h
  nlinarith

/-- Counterexample to the claim `Re x(t) ≡ x_I(t)` for arbitrary `C₁ ∈ ℂ` in Eq.
(`eq:completesol`): for `δ = 0`, `C₁ = 1`, `t = 0`, the real part differs by `4π`. -/
theorem deformedInstantonComplete_one_re_ne :
    (deformedInstantonComplete 0 1 0).re ≠ deformedInstanton 0 0 := by
  rw [deformedInstantonComplete_re, Complex.one_re]
  linarith [Real.pi_pos]

/-! ### Monotonicity in `|δ|`, `δ → 1⁻` Limit, and Bogomolny Euclidean Action -/

/-- Parity of the deformed Hermitian potential in `δ`. -/
theorem deformedHermitianPotential_neg (δ x : ℝ) :
    deformedHermitianPotential (-δ) x = deformedHermitianPotential δ x := by simp

/-- As `δ` increases on `[0, ∞)`, the deformed Hermitian potential amplitude decreases. -/
theorem deformedHermitianPotential_anti {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂) (x : ℝ) :
    deformedHermitianPotential δ₂ x ≤ deformedHermitianPotential δ₁ x := by
  rw [deformedHermitianPotential_apply, deformedHermitianPotential_apply]
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (sq_nonneg _)

/-- Strict decrease of the deformed Hermitian potential off its zeros for `0 ≤ δ₁ < δ₂ ≤ 1`. -/
theorem deformedHermitianPotential_strictAnti_of_sin_ne_zero {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁)
    (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ ≤ 1) {x : ℝ} (hx : Real.sin x ≠ 0) :
    deformedHermitianPotential δ₂ x < deformedHermitianPotential δ₁ x := by
  rw [deformedHermitianPotential_apply, deformedHermitianPotential_apply]
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_right
    (Real.sqrt_lt_sqrt (by nlinarith [h₂]) (by linarith)) (sq_pos_iff.mpr hx)

/-- The instanton frequency `ω(δ)` is strictly decreasing on `[0, 1]`. -/
theorem instantonFreq_strictAntiOn : StrictAntiOn instantonFreq (Set.Icc 0 1) := by
  intro δ₁ h₁ δ₂ h₂ h₁₂; rw [instantonFreq_apply, instantonFreq_apply]
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith [h₁.1, h₂.1]
  have hrt : Real.sqrt (1 - δ₂ ^ 2) < Real.sqrt (1 - δ₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith [h₂.1, h₂.2]) (by linarith)
  exact Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)

/-- For `|δ₁| < |δ₂| ≤ 1`, the harmonic frequency satisfies `ω(δ₂) < ω(δ₁)`. -/
theorem instantonFreq_lt_of_abs_lt {δ₁ δ₂ : ℝ} (hlt : |δ₁| < |δ₂|) (h₂ : |δ₂| ≤ 1) :
    instantonFreq δ₂ < instantonFreq δ₁ := by
  have heq : ∀ δ : ℝ, instantonFreq δ = instantonFreq |δ| := fun δ ↦ by
    simp only [instantonFreq_apply, sq_abs]
  rw [heq δ₁, heq δ₂]
  exact instantonFreq_strictAntiOn ⟨abs_nonneg δ₁, hlt.le.trans h₂⟩ ⟨abs_nonneg δ₂, h₂⟩ hlt

/-- Slope of the deformed instanton at the origin `t = 0`. -/
theorem deformedInstanton_deriv_zero (δ : ℝ) :
    deriv (deformedInstanton δ) 0 = instantonFreq δ := by
  rw [deformedInstanton_deriv_eq_cosh, mul_zero, Real.cosh_zero, div_one]

/-- Power formula `√2 * (1 - δ^2)^(1/4)` for the slope at `t = 0` when `|δ| ≤ 1`. -/
theorem deformedInstanton_deriv_zero_eq {δ : ℝ} (hδ : |δ| ≤ 1) :
    deriv (deformedInstanton δ) 0 = Real.sqrt 2 * (1 - δ ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [deformedInstanton_deriv_zero, instantonFreq_eq_rpow hδ]

/-- The slope at `t = 0` decreases strictly on `[0, 1]`. -/
theorem deformedInstanton_deriv_zero_strictAntiOn :
    StrictAntiOn (fun δ ↦ deriv (deformedInstanton δ) 0) (Set.Icc 0 1) := by
  intro δ₁ h₁ δ₂ h₂ h₁₂; dsimp only
  rw [deformedInstanton_deriv_zero, deformedInstanton_deriv_zero]
  exact instantonFreq_strictAntiOn h₁ h₂ h₁₂

/-- For `|δ₁| < |δ₂| ≤ 1`, the instanton slope at `t = 0` strictly decreases with `|δ|`. -/
theorem deformedInstanton_deriv_zero_lt_of_abs_lt {δ₁ δ₂ : ℝ}
    (hlt : |δ₁| < |δ₂|) (h₂ : |δ₂| ≤ 1) :
    deriv (deformedInstanton δ₂) 0 < deriv (deformedInstanton δ₁) 0 := by
  rw [deformedInstanton_deriv_zero, deformedInstanton_deriv_zero]
  exact instantonFreq_lt_of_abs_lt hlt h₂

/-- The instanton width `1 / ω(δ)` increases strictly on `[0, 1)`. -/
theorem deformedInstanton_width_strictMonoOn :
    StrictMonoOn (fun δ ↦ (instantonFreq δ)⁻¹) (Set.Ico 0 1) := by
  intro δ₁ h₁ δ₂ h₂ h₁₂
  have hω₂ : 0 < instantonFreq δ₂ := instantonFreq_pos (abs_lt.mpr ⟨by linarith [h₂.1], h₂.2⟩)
  exact inv_strictAnti₀ hω₂ (instantonFreq_strictAntiOn ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩ h₁₂)

/-- For `|δ₁| < |δ₂| < 1`, the instanton width `1 / ω(δ)` strictly increases with `|δ|`. -/
theorem deformedInstanton_width_lt_of_abs_lt {δ₁ δ₂ : ℝ}
    (hlt : |δ₁| < |δ₂|) (h₂ : |δ₂| < 1) :
    (instantonFreq δ₁)⁻¹ < (instantonFreq δ₂)⁻¹ :=
  inv_strictAnti₀ (instantonFreq_pos h₂) (instantonFreq_lt_of_abs_lt hlt h₂.le)

/-- Figure 2 quantitative comparison at `δ = 0`, `δ = 4 / 5` (`0.8`), and
`δ = 249 / 250` (`0.996`): barrier height `𝒱(π/2, δ)` and origin slope `ẋ_I(0)` strictly
decrease while instanton width `1 / ω(δ)` strictly increases, with all quantities positive. -/
theorem instanton_fig2_witness :
    0 < deformedHermitianPotential (249 / 250) (Real.pi / 2) ∧
      deformedHermitianPotential (249 / 250) (Real.pi / 2) <
        deformedHermitianPotential (4 / 5) (Real.pi / 2) ∧
      deformedHermitianPotential (4 / 5) (Real.pi / 2) <
        deformedHermitianPotential 0 (Real.pi / 2) ∧
      0 < (instantonFreq 0)⁻¹ ∧
      (instantonFreq 0)⁻¹ < (instantonFreq (4 / 5))⁻¹ ∧
      (instantonFreq (4 / 5))⁻¹ < (instantonFreq (249 / 250))⁻¹ ∧
      0 < deriv (deformedInstanton (249 / 250)) 0 ∧
      deriv (deformedInstanton (249 / 250)) 0 < deriv (deformedInstanton (4 / 5)) 0 ∧
      deriv (deformedInstanton (4 / 5)) 0 < deriv (deformedInstanton 0) 0 := by
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp [Real.sin_pi_div_two]
  have hV_pos : 0 < deformedHermitianPotential (249 / 250) (Real.pi / 2) := by
    rw [deformedHermitianPotential_apply, Real.sin_pi_div_two]; positivity
  have hV_1 : deformedHermitianPotential (249 / 250) (Real.pi / 2) <
      deformedHermitianPotential (4 / 5) (Real.pi / 2) :=
    deformedHermitianPotential_strictAnti_of_sin_ne_zero
      (by norm_num) (by norm_num) (by norm_num) hsin
  have hV_2 : deformedHermitianPotential (4 / 5) (Real.pi / 2) <
      deformedHermitianPotential 0 (Real.pi / 2) :=
    deformedHermitianPotential_strictAnti_of_sin_ne_zero
      (by norm_num) (by norm_num) (by norm_num) hsin
  have hw_pos : 0 < (instantonFreq 0)⁻¹ := inv_pos.mpr (instantonFreq_pos (by norm_num))
  have hw_1 : (instantonFreq 0)⁻¹ < (instantonFreq (4 / 5))⁻¹ :=
    deformedInstanton_width_lt_of_abs_lt (by norm_num) (by norm_num)
  have hw_2 : (instantonFreq (4 / 5))⁻¹ < (instantonFreq (249 / 250))⁻¹ :=
    deformedInstanton_width_lt_of_abs_lt (by norm_num) (by norm_num)
  have hs_pos : 0 < deriv (deformedInstanton (249 / 250)) 0 := by
    rw [deformedInstanton_deriv_zero]; exact instantonFreq_pos (by norm_num)
  have hs_1 : deriv (deformedInstanton (249 / 250)) 0 < deriv (deformedInstanton (4 / 5)) 0 :=
    deformedInstanton_deriv_zero_lt_of_abs_lt (by norm_num) (by norm_num)
  have hs_2 : deriv (deformedInstanton (4 / 5)) 0 < deriv (deformedInstanton 0) 0 :=
    deformedInstanton_deriv_zero_lt_of_abs_lt (by norm_num) (by norm_num)
  exact ⟨hV_pos, hV_1, hV_2, hw_pos, hw_1, hw_2, hs_pos, hs_1, hs_2⟩

/-- For `t > 0`, increasing `δ` on `[0, 1]` strictly lowers `x_I(t)`. -/
theorem deformedInstanton_anti_delta_of_pos {δ₁ δ₂ t : ℝ} (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂)
    (h₂ : δ₂ ≤ 1) (ht : 0 < t) : deformedInstanton δ₂ t < deformedInstanton δ₁ t := by
  rw [deformedInstanton_eq_arctan, deformedInstanton_eq_arctan]
  have hfreq := instantonFreq_strictAntiOn ⟨h₁, h₁₂.le.trans h₂⟩ ⟨h₁.trans h₁₂.le, h₂⟩ h₁₂
  linarith [Real.arctan_strictMono (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hfreq ht))]

/-- For `t < 0`, increasing `δ` on `[0, 1]` strictly raises `x_I(t)`. -/
theorem deformedInstanton_mono_delta_of_neg {δ₁ δ₂ t : ℝ} (h₁ : 0 ≤ δ₁) (h₁₂ : δ₁ < δ₂)
    (h₂ : δ₂ ≤ 1) (ht : t < 0) : deformedInstanton δ₁ t < deformedInstanton δ₂ t := by
  rw [deformedInstanton_eq_arctan, deformedInstanton_eq_arctan]
  have hfreq := instantonFreq_strictAntiOn ⟨h₁, h₁₂.le.trans h₂⟩ ⟨h₁.trans h₁₂.le, h₂⟩ h₁₂
  linarith [Real.arctan_strictMono (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hfreq ht))]

private lemma instantonFreq_tendsto_one : Tendsto instantonFreq (𝓝 (1 : ℝ)) (𝓝 0) := by
  rw [show instantonFreq = fun δ ↦ Real.sqrt (2 * Real.sqrt (1 - δ ^ 2)) from
    funext instantonFreq_apply]
  have h1 : Tendsto (fun δ : ℝ ↦ 1 - δ ^ 2) (𝓝 (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).pow 2)
  simpa using (h1.sqrt.const_mul 2).sqrt

/-- As `δ → 1⁻`, `deformedInstanton δ t` collapses to the constant `π / 2`. -/
theorem deformedInstanton_tendsto_one (t : ℝ) :
    Tendsto (fun δ ↦ deformedInstanton δ t) (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
  rw [show (fun δ ↦ deformedInstanton δ t) =
      fun δ ↦ 2 * Real.arctan (Real.exp (instantonFreq δ * t)) from
    funext fun δ ↦ deformedInstanton_eq_arctan δ t]
  have hexp : Tendsto (fun δ ↦ Real.exp (instantonFreq δ * t)) (𝓝 (1 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa using instantonFreq_tendsto_one.mul_const t)
  have hlim : Tendsto (fun δ ↦ 2 * Real.arctan (Real.exp (instantonFreq δ * t)))
      (𝓝 (1 : ℝ)) (𝓝 (Real.pi / 2)) := by
    simpa [Function.comp_def, Real.arctan_one, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]
      using ((Real.continuous_arctan.tendsto 1).comp hexp).const_mul 2
  exact hlim.mono_left nhdsWithin_le_nhds

/-- As `δ → 1⁻`, the instanton velocity `deriv (deformedInstanton δ) t` vanishes. -/
theorem deformedInstanton_deriv_tendsto_one (t : ℝ) :
    Tendsto (fun δ ↦ deriv (deformedInstanton δ) t) (𝓝[<] 1) (𝓝 0) := by
  rw [show (fun δ ↦ deriv (deformedInstanton δ) t) =
      fun δ ↦ instantonFreq δ / Real.cosh (instantonFreq δ * t) from
    funext fun δ ↦ deformedInstanton_deriv_eq_cosh δ t]
  have hcosh : Tendsto (fun δ ↦ Real.cosh (instantonFreq δ * t)) (𝓝 (1 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_cosh.tendsto 0).comp (by simpa using instantonFreq_tendsto_one.mul_const t)
  have hdiv := instantonFreq_tendsto_one.div hcosh one_ne_zero
  rw [zero_div] at hdiv
  exact hdiv.mono_left nhdsWithin_le_nhds

/-- At `δ = 1`, the deformed instanton formula collapses identically to the constant `π / 2`. -/
theorem deformedInstanton_one (t : ℝ) : deformedInstanton 1 t = Real.pi / 2 := by
  simp [deformedInstanton_apply, instantonFreq_apply, Real.arccot_def, Real.arctan_one]; ring

/-- Exact value of `deformedInstantonAction δ = 2 * √2 * (1 - δ^2)^(1/4)`. -/
theorem deformedInstantonAction_eq (δ : ℝ) :
    deformedInstantonAction δ = 2 * Real.sqrt 2 * (1 - δ ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [deformedInstantonAction_def, intervalIntegral.integral_const_mul, integral_sin]
  norm_num [Real.cos_zero, Real.cos_pi]; ring

/-- For `|δ| ≤ 1`, `deformedInstantonAction δ = 2 * instantonFreq δ`. -/
theorem deformedInstantonAction_eq_two_mul_freq {δ : ℝ} (hδ : |δ| ≤ 1) :
    deformedInstantonAction δ = 2 * instantonFreq δ := by
  rw [deformedInstantonAction_eq, instantonFreq_eq_rpow hδ]; ring

/-- Configuration-space WKB integral `∫ x in 0..π, √(2 * 𝒱(x, δ)) = S(δ)` for `|δ| ≤ 1`. -/
theorem deformedInstanton_wkb_action {δ : ℝ} (hδ : |δ| ≤ 1) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sqrt (2 * deformedHermitianPotential δ x) =
      deformedInstantonAction δ := by
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt (2 * deformedHermitianPotential δ x))
      (fun x ↦ instantonFreq δ * Real.sin x) (Set.uIcc 0 Real.pi) := by
    intro x hx; dsimp only; rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    rw [deformedHermitianPotential_apply,
      show 2 * (Real.sqrt (1 - δ ^ 2) * Real.sin x ^ 2) =
          (instantonFreq δ * Real.sin x) ^ 2 by
        rw [mul_pow, instantonFreq_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (instantonFreq_nonneg δ) hsin)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sin, deformedInstantonAction_eq_two_mul_freq hδ]
  simp [Real.cos_zero, Real.cos_pi]; ring

private lemma bogomolny_integrand_eq (δ t : ℝ) :
    deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t) =
      (instantonFreq δ * Real.sin (deformedInstanton δ t)) ^ 2 := by
  have hV : 0 ≤ deformedHermitianPotential δ (deformedInstanton δ t) := by
    rw [deformedHermitianPotential_apply]; exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hdsq : deriv (deformedInstanton δ) t ^ 2 =
      2 * deformedHermitianPotential δ (deformedInstanton δ t) := by
    rw [(deformedInstanton_hasDerivAt δ t).deriv, Real.sq_sqrt (mul_nonneg (by norm_num) hV)]
  rw [show deriv (deformedInstanton δ) t ^ 2 / 2 +
      deformedHermitianPotential δ (deformedInstanton δ t) =
      deriv (deformedInstanton δ) t ^ 2 by rw [hdsq]; ring, deformedInstanton_deriv_eq_sin]

private lemma bogomolny_antideriv_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun s ↦ -instantonFreq δ * Real.cos (deformedInstanton δ s))
      (deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t)) t := by
  refine ((deformedInstanton_hasDerivAt_sin δ t).cos.const_mul (-instantonFreq δ)).congr_deriv ?_
  rw [bogomolny_integrand_eq]; ring

private lemma bogomolny_intervalIntegral_antideriv (δ R : ℝ) :
    ∫ t in (-R)..R, (deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t)) =
      -instantonFreq δ * Real.cos (deformedInstanton δ R) -
        (-instantonFreq δ * Real.cos (deformedInstanton δ (-R))) := by
  have hcont : Continuous (fun t ↦ deriv (deformedInstanton δ) t ^ 2 / 2 +
      deformedHermitianPotential δ (deformedInstanton δ t)) := by
    rw [show (fun t ↦ deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t)) =
        fun t ↦ (instantonFreq δ / Real.cosh (instantonFreq δ * t)) ^ 2 from funext fun t ↦ by
      rw [bogomolny_integrand_eq, ← deformedInstanton_deriv_eq_sin,
        deformedInstanton_deriv_eq_cosh]]
    exact Continuous.pow (Continuous.div continuous_const
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun t ↦ (Real.cosh_pos _).ne')) 2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ bogomolny_antideriv_hasDerivAt δ t) (hcont.intervalIntegrable (-R) R)

/-- Equality between the Bogomolny Euclidean action integral over `[-R, R]` and the
configuration-space WKB integral from `x_I(-R)` to `x_I(R)`. -/
theorem deformedInstanton_intervalIntegral_eq (δ R : ℝ) :
    ∫ t in (-R)..R,
        (deriv (deformedInstanton δ) t ^ 2 / 2 +
          deformedHermitianPotential δ (deformedInstanton δ t)) =
      ∫ x in (deformedInstanton δ (-R))..(deformedInstanton δ R),
        Real.sqrt (2 * deformedHermitianPotential δ x) := by
  have ha := deformedInstanton_mem_Ioo δ (-R)
  have hb := deformedInstanton_mem_Ioo δ R
  have hcongr : Set.EqOn (fun x ↦ Real.sqrt (2 * deformedHermitianPotential δ x))
      (fun x ↦ instantonFreq δ * Real.sin x)
      (Set.uIcc (deformedInstanton δ (-R)) (deformedInstanton δ R)) := by
    intro x hx; dsimp only
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi
      ((le_min ha.1.le hb.1.le).trans hx.1) (hx.2.trans (max_le ha.2.le hb.2.le))
    rw [deformedHermitianPotential_apply,
      show 2 * (Real.sqrt (1 - δ ^ 2) * Real.sin x ^ 2) = (instantonFreq δ * Real.sin x) ^ 2 by
        rw [mul_pow, instantonFreq_sq]; ring]
    exact Real.sqrt_sq (mul_nonneg (instantonFreq_nonneg δ) hsin)
  rw [bogomolny_intervalIntegral_antideriv, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, integral_sin]; ring

private lemma bogomolny_antideriv_tendsto_atTop {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun t ↦ -instantonFreq δ * Real.cos (deformedInstanton δ t))
      atTop (𝓝 (instantonFreq δ)) := by
  simpa [Function.comp_def, Real.cos_pi] using
    ((Real.continuous_cos.tendsto Real.pi).comp
      (deformedInstanton_tendsto_atTop hδ)).const_mul (-instantonFreq δ)

private lemma bogomolny_antideriv_tendsto_atBot {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun t ↦ -instantonFreq δ * Real.cos (deformedInstanton δ t))
      atBot (𝓝 (-instantonFreq δ)) := by
  simpa [Function.comp_def, Real.cos_zero] using
    ((Real.continuous_cos.tendsto 0).comp
      (deformedInstanton_tendsto_atBot hδ)).const_mul (-instantonFreq δ)

/-- Convergence of the truncated Euclidean Bogomolny integral to `deformedInstantonAction δ`. -/
theorem deformedInstanton_euclidean_action_tendsto {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun R : ℝ ↦
      ∫ t in (-R)..R,
        (deriv (deformedInstanton δ) t ^ 2 / 2 +
          deformedHermitianPotential δ (deformedInstanton δ t)))
      atTop (𝓝 (deformedInstantonAction δ)) := by
  rw [show (fun R : ℝ ↦ ∫ t in (-R)..R, (deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t))) = fun R : ℝ ↦
      -instantonFreq δ * Real.cos (deformedInstanton δ R) -
        (-instantonFreq δ * Real.cos (deformedInstanton δ (-R))) from
      funext (bogomolny_intervalIntegral_antideriv δ),
    deformedInstantonAction_eq_two_mul_freq hδ.le]
  have hbot := (bogomolny_antideriv_tendsto_atBot hδ).comp tendsto_neg_atTop_atBot
  simpa [sub_neg_eq_add, two_mul] using (bogomolny_antideriv_tendsto_atTop hδ).sub hbot

/-- Integrability of the Euclidean Bogomolny action density on `ℝ` for `|δ| < 1`. -/
theorem deformedInstanton_euclidean_integrable {δ : ℝ} (hδ : |δ| < 1) :
    Integrable (fun t : ℝ ↦
      deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t)) := by
  let f : ℝ → ℝ := fun t ↦ -instantonFreq δ * Real.cos (deformedInstanton δ t)
  let f' : ℝ → ℝ := fun t ↦
    deriv (deformedInstanton δ) t ^ 2 / 2 + deformedHermitianPotential δ (deformedInstanton δ t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := bogomolny_antideriv_hasDerivAt δ
  have hf'_nonneg : ∀ t : ℝ, 0 ≤ f' t := fun t ↦ by
    change 0 ≤ deriv (deformedInstanton δ) t ^ 2 / 2 +
      deformedHermitianPotential δ (deformedInstanton δ t)
    rw [bogomolny_integrand_eq]; exact sq_nonneg _
  have hIoi : IntegrableOn f' (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hf_deriv t) (fun t _ ↦ hf'_nonneg t)
      (bogomolny_antideriv_tendsto_atTop hδ)
  have hIio : IntegrableOn f' (Set.Iio (0 : ℝ)) := by
    have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ -f (-s)) (f' (-t)) t := fun t ↦ by
      refine (((hf_deriv (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv ?_; simp [mul_comm]
    have hg_top : Tendsto (fun s ↦ -f (-s)) atTop (𝓝 (instantonFreq δ)) := by
      simpa only [f, Function.comp_def, neg_neg] using
        ((bogomolny_antideriv_tendsto_atBot hδ).comp tendsto_neg_atTop_atBot).neg
    have hneg : IntegrableOn (fun t ↦ f' (-t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hg_deriv t) (fun t _ ↦ hf'_nonneg (-t)) hg_top
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f') (s := Set.Iio (0 : ℝ))
    rw [show (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) by ext t; simp] at hmp
    exact hmp.mp hneg
  exact integrableOn_univ.mp <| (Set.Iic_union_Ioi (a := (0 : ℝ))).symm ▸
    (hIio.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi

/-- Exact Euclidean Bogomolny action over `ℝ`:
`∫ t : ℝ, (ẋ(t)^2 / 2 + 𝒱(x(t), δ)) = S(δ)`. -/
theorem deformedInstanton_euclidean_action {δ : ℝ} (hδ : |δ| < 1) :
    ∫ t : ℝ,
      (deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t)) =
      deformedInstantonAction δ := by
  have hint := integral_of_hasDerivAt_of_tendsto (bogomolny_antideriv_hasDerivAt δ)
    (deformedInstanton_euclidean_integrable hδ)
    (bogomolny_antideriv_tendsto_atBot hδ) (bogomolny_antideriv_tendsto_atTop hδ)
  rw [hint, deformedInstantonAction_eq_two_mul_freq hδ.le]; ring

/-- Usual Hermitian instanton Euclidean action over `ℝ`:
`∫ t : ℝ, (ẋ_U(t)^2 / 2 + V_U(x_U(t))) = S_{U,I}`. -/
theorem usualInstanton_euclidean_action :
    ∫ t : ℝ,
      (deriv usualInstanton t ^ 2 / 2 + hermitianMathieuPotentialReal (usualInstanton t)) =
      usualInstantonAction := by
  have h0 := deformedInstanton_euclidean_action (by norm_num : |(0 : ℝ)| < 1)
  have hfn : deformedInstanton 0 = usualInstanton := funext deformedInstanton_zero_delta
  have hpot : ∀ x : ℝ, deformedHermitianPotential 0 x = hermitianMathieuPotentialReal x := by
    intro x; simp [deformedHermitianPotential_apply, hermitianMathieuPotentialReal_apply]
  rw [hfn] at h0
  simp_rw [hpot] at h0
  rw [h0, deformedInstantonAction_eq, usualInstantonAction_eq]; norm_num

/-- Squared $L^2(\mathbb{R})$ norm of the translational zero mode `v(t) = ẋ_I(t)` equals the
deformed instanton action `S(δ)` for `|δ| < 1`. -/
theorem deformedInstanton_zero_mode_norm_sq {δ : ℝ} (hδ : |δ| < 1) :
    ∫ t : ℝ, deriv (deformedInstanton δ) t ^ 2 = deformedInstantonAction δ := by
  have hint : (fun t : ℝ ↦ deriv (deformedInstanton δ) t ^ 2) = fun t : ℝ ↦
      deriv (deformedInstanton δ) t ^ 2 / 2 +
        deformedHermitianPotential δ (deformedInstanton δ t) := funext fun t ↦ by
    rw [bogomolny_integrand_eq, ← deformedInstanton_deriv_eq_sin]
  rw [hint, deformedInstanton_euclidean_action hδ]

/-- Counterexample to the printed `(1 - δ)^(1/4)` action formula at `δ = -1/2`. -/
theorem deformedInstantonAction_ne_one_sub_typo :
    2 * Real.sqrt 2 * (1 - (-1 / 2 : ℝ)) ^ ((1 : ℝ) / 4) ≠
      deformedInstantonAction (-1 / 2) := by
  rw [deformedInstantonAction_eq]; intro h
  have hrpow : (1 - (-1 / 2 : ℝ)) ^ ((1 : ℝ) / 4) = (1 - (-1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
    simpa [mul_assoc, (by positivity : (0 : ℝ) < 2 * Real.sqrt 2).ne'] using
      congrArg (fun x ↦ (2 * Real.sqrt 2)⁻¹ * x) h
  have hpow := congrArg (fun x ↦ x ^ (4 : ℝ)) hrpow
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow; norm_num at hpow

/-- Counterexample to the printed `2^(-1/2) (1 - δ)^(-1/4)` width at `δ = -1/2`. -/
theorem instantonWidth_ne_one_sub_typo :
    (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 - (-1 / 2 : ℝ)) ^ (-(1 : ℝ) / 4) ≠
      (instantonFreq (-1 / 2))⁻¹ := by
  rw [instantonFreq_eq_rpow (by norm_num)]; intro h
  have hinv : (Real.sqrt 2 * (1 - (-1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 4))⁻¹ =
      (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 - (-1 / 2 : ℝ) ^ 2) ^ (-(1 : ℝ) / 4) := by
    rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  rw [hinv] at h
  have hrpow : (1 - (-1 / 2 : ℝ)) ^ (-(1 : ℝ) / 4) =
      (1 - (-1 / 2 : ℝ) ^ 2) ^ (-(1 : ℝ) / 4) := by
    simpa [mul_assoc, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 2)).ne'] using
      congrArg (fun x ↦ ((2 : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ * x) h
  have hpow := congrArg (fun x ↦ x ^ (-4 : ℝ)) hrpow
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow; norm_num at hpow

/-! ### Section 5 (`δ = 1`): Complex Instanton -/

private lemma sqrt_two_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- At `δ = 1`, the non-Hermitian Mathieu potential simplifies to `exp(2 * I * z)`. -/
theorem ptMathieuPotential_one (z : ℂ) :
    ptMathieuPotential 1 z = Complex.exp (2 * Complex.I * z) := by
  rw [ptMathieuPotential_apply, show 2 * Complex.I * z = (2 * z) * Complex.I by ring,
    Complex.exp_mul_I]; simp [mul_comm]

/-- Counterexample to the literal `V(z, 1) = exp(i z)` printed formula. -/
theorem ptMathieuPotential_one_ne_lit : ptMathieuPotential 1 1 ≠ Complex.exp Complex.I := by
  rw [ptMathieuPotential_one]; intro h
  have h2 : Complex.exp Complex.I = 1 := mul_left_cancel₀ (Complex.exp_ne_zero Complex.I)
    (by simpa [two_mul, mul_one, Complex.exp_add] using h)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
  have him : (1 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hk
  have hpi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) (by positivity)
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith

/-- Derivative of `ptMathieuPotential 1`. -/
theorem ptMathieuPotential_one_hasDerivAt (z : ℂ) :
    HasDerivAt (ptMathieuPotential 1) (2 * Complex.I * ptMathieuPotential 1 z) z := by
  rw [show ptMathieuPotential 1 = fun w ↦ Complex.exp (2 * Complex.I * w) from
    funext ptMathieuPotential_one]
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * Complex.I * w) (2 * Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Complex.I)
  refine h1.cexp.congr_deriv ?_; dsimp only; ring

/-- At `δ = 1`, `ptMathieuPotential 1` has no saddle points (`V'(z, 1) ≠ 0` everywhere). -/
theorem ptMathieuPotential_one_deriv_ne_zero (z : ℂ) : deriv (ptMathieuPotential 1) z ≠ 0 := by
  rw [(ptMathieuPotential_one_hasDerivAt z).deriv, ptMathieuPotential_one]
  simp [Complex.I_ne_zero, Complex.exp_ne_zero]

private lemma hasDerivAt_log_mul_ofReal {c : ℂ} (hc : c ≠ 0) {t : ℝ}
    (hslit : c * (t : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (c * (s : ℂ))) ((t : ℂ)⁻¹) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
  refine (HasDerivAt.scomp t (Complex.hasDerivAt_log hslit) hlin).congr_deriv ?_
  have ht : (t : ℂ) ≠ 0 := fun h0 ↦
    Complex.zero_notMem_slitPlane (by rwa [h0, mul_zero] at hslit)
  simp only [smul_eq_mul]; field_simp [hc, ht]

/-- For `t ≠ 0`, `deltaOneInstanton` has derivative `I / t`. -/
theorem deltaOneInstanton_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt deltaOneInstanton (Complex.I / (t : ℂ)) t := by
  rw [deltaOneInstanton_def]
  let c : ℂ := -Complex.I * (Real.sqrt 2 : ℂ)
  have hc : c ≠ 0 := by simp [c, Complex.I_ne_zero]
  have hslit : c * (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp [c, ht]
  rw [show (fun s : ℝ ↦ Complex.I * Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦ Complex.I * Complex.log (c * (s : ℂ)) from rfl]
  simpa [div_eq_mul_inv] using (hasDerivAt_log_mul_ofReal hc hslit).const_mul Complex.I

/-- The derivative `I / t` equals `√2 * exp(I * z_I(t))` for all `t ≠ 0`. -/
theorem deltaOneInstanton_deriv_eq {t : ℝ} (ht : t ≠ 0) :
    Complex.I / (t : ℂ) =
      (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * deltaOneInstanton t) := by
  rw [deltaOneInstanton_apply]
  have hne : -Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, ht]
  rw [show Complex.I * (Complex.I * Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ))) =
      -Complex.log (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul], Complex.exp_neg, Complex.exp_log hne]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt_two_ne
  field_simp [htC, hs2]; rw [Complex.I_sq]

/-- For `t ≠ 0`, `deltaOneInstanton` solves the complex instanton ODE `ż^2 = 2 * V(z, 1)`. -/
theorem deltaOneInstanton_ode {t : ℝ} (ht : t ≠ 0) :
    (Complex.I / (t : ℂ)) ^ 2 = 2 * ptMathieuPotential 1 (deltaOneInstanton t) := by
  rw [deltaOneInstanton_deriv_eq ht, ptMathieuPotential_one, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num), ← Complex.exp_nat_mul]; simp [mul_assoc, mul_left_comm, mul_comm]

/-- For `t ≠ 0`, `deriv deltaOneInstanton t ^ 2 = 2 * V(deltaOneInstanton t, 1)`. -/
theorem deriv_deltaOneInstanton_sq {t : ℝ} (ht : t ≠ 0) :
    deriv deltaOneInstanton t ^ 2 = 2 * ptMathieuPotential 1 (deltaOneInstanton t) := by
  rw [(deltaOneInstanton_hasDerivAt ht).deriv, deltaOneInstanton_ode ht]

/-- For `t > 0`, `deriv deltaOneInstanton t` matches the principal complex square root
`Complex.sqrt (2 * V(deltaOneInstanton t, 1))`. -/
theorem deriv_deltaOneInstanton_eq_sqrt_of_pos {t : ℝ} (ht : 0 < t) :
    deriv deltaOneInstanton t =
      Complex.sqrt (2 * ptMathieuPotential 1 (deltaOneInstanton t)) := by
  rw [(deltaOneInstanton_hasDerivAt ht.ne').deriv, ← deltaOneInstanton_ode ht.ne']
  have ha := (Complex.nonneg_iff (z := ((t⁻¹ ^ 2 : ℝ) : ℂ))).mpr ⟨sq_nonneg _, rfl⟩
  have hsq : (Complex.I / (t : ℂ)) ^ 2 = -((t⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [div_pow, Complex.I_sq]; ring
  rw [hsq, Complex.sqrt_neg_of_nonneg ha, Complex.sqrt_of_nonneg ha]
  simp only [Complex.ofReal_re, Real.sqrt_sq (inv_pos.mpr ht).le, Complex.ofReal_inv]
  ring

/-- For `t > 0`, the real part of `deltaOneInstanton t` equals `π / 2`. -/
theorem deltaOneInstanton_re_pos {t : ℝ} (ht : 0 < t) :
    (deltaOneInstanton t).re = Real.pi / 2 := by
  rw [deltaOneInstanton_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.log_im,
    show -Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ) = (-Complex.I) * ((Real.sqrt 2 * t : ℝ) : ℂ)
      by push_cast; ring,
    Complex.arg_mul_real (mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht), Complex.arg_neg_I]; ring

/-- For `t < 0`, the real part of `deltaOneInstanton t` equals `-π / 2`, exhibiting the jump
discontinuity at `t = 0`. -/
theorem deltaOneInstanton_re_neg {t : ℝ} (ht : t < 0) :
    (deltaOneInstanton t).re = -(Real.pi / 2) := by
  rw [deltaOneInstanton_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.log_im,
    show -Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ) = Complex.I * ((Real.sqrt 2 * (-t) : ℝ) : ℂ)
      by push_cast; ring,
    Complex.arg_mul_real (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (neg_pos.mpr ht)),
    Complex.arg_I]

/-- The real part of `deltaOneInstanton` has a jump discontinuity at `t = 0` and is not
continuous there. -/
theorem not_continuousAt_deltaOneInstanton_re_zero :
    ¬ ContinuousAt (fun t : ℝ ↦ (deltaOneInstanton t).re) 0 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (Real.pi / 2) (by positivity)
  have hd1 : ‖δ / 2 - 0‖ < δ := by
    rw [sub_zero, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ
  have hd2 : ‖-(δ / 2) - 0‖ < δ := by
    rw [sub_zero, norm_neg, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ
  have h1 : |(deltaOneInstanton (δ / 2)).re - (deltaOneInstanton 0).re| < Real.pi / 2 := hball hd1
  have h2 : |(deltaOneInstanton (-(δ / 2))).re - (deltaOneInstanton 0).re| < Real.pi / 2 :=
    hball hd2
  rw [deltaOneInstanton_re_pos (half_pos hδ)] at h1
  rw [deltaOneInstanton_re_neg (neg_neg_of_pos (half_pos hδ))] at h2
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

/-- On `t > 0`, the real part of the non-Hermitian `δ = 1` solution agrees with the Hermitian
limit `deformedInstanton 1 t = π / 2`. -/
theorem deltaOneInstanton_re_eq_limit_of_pos {t : ℝ} (ht : 0 < t) :
    (deltaOneInstanton t).re = deformedInstanton 1 t := by
  rw [deltaOneInstanton_re_pos ht, deformedInstanton_one]

/-- On `t < 0`, the real part of the non-Hermitian `δ = 1` solution (`-π / 2`) disagrees with
the Hermitian limit `deformedInstanton 1 t` (`π / 2`). -/
theorem deltaOneInstanton_re_ne_limit_of_neg {t : ℝ} (ht : t < 0) :
    (deltaOneInstanton t).re ≠ deformedInstanton 1 t := by
  rw [deltaOneInstanton_re_neg ht, deformedInstanton_one]; linarith [Real.pi_pos]

/-- For `t > 0`, `deltaOneInstantonLit t` has real part `π` rather than `π / 2`. -/
theorem deltaOneInstantonLit_re_pos {t : ℝ} (ht : 0 < t) :
    (deltaOneInstantonLit t).re = Real.pi := by
  rw [deltaOneInstantonLit_apply,
    show 2 * Complex.I * Complex.log (-Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2) =
      Complex.I * (2 * Complex.log (-Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2)) by ring,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.log_im,
    show -Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) / 2 =
      (-Complex.I) * ((t * Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.arg_mul_real (by positivity), Complex.arg_neg_I]; ring

/-- The literal formula `deltaOneInstantonLit` has derivative `2 * I / t`. -/
theorem deltaOneInstantonLit_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt deltaOneInstantonLit (2 * Complex.I / (t : ℂ)) t := by
  rw [deltaOneInstantonLit_def]
  let c : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) / 2
  have hc : c ≠ 0 := by simp [c, Complex.I_ne_zero]
  have hslit : c * (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp [c, ht]
  rw [show (fun s : ℝ ↦
        2 * Complex.I * Complex.log (-Complex.I * (s : ℂ) * (Real.sqrt 2 : ℂ) / 2)) =
      fun s : ℝ ↦ 2 * Complex.I * Complex.log (c * (s : ℂ)) from funext fun s ↦ by
    congr 2; simp [c]; ring]
  simpa [div_eq_mul_inv] using (hasDerivAt_log_mul_ofReal hc hslit).const_mul (2 * Complex.I)

/-- Counterexample: `deltaOneInstantonLit` fails `(ż)^2 = 2 * V(z, 1)` at `t = 1`. -/
theorem deltaOneInstantonLit_ode_false :
    (2 * Complex.I / (1 : ℂ)) ^ 2 ≠ 2 * ptMathieuPotential 1 (deltaOneInstantonLit 1) := by
  rw [deltaOneInstantonLit_apply, ptMathieuPotential_one]; simp only [Complex.ofReal_one, mul_one]
  set w : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) / 2
  have hw : w ≠ 0 := by simp [w, Complex.I_ne_zero]
  rw [show 2 * Complex.I * (2 * Complex.I * Complex.log w) = -((4 : ℕ) : ℂ) * Complex.log w by
      calc 2 * Complex.I * (2 * Complex.I * Complex.log w)
          = 4 * (Complex.I * Complex.I) * Complex.log w := by ring
        _ = -((4 : ℕ) : ℂ) * Complex.log w := by rw [Complex.I_mul_I]; norm_num,
    neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hw]
  have hw4 : w ^ 4 = (1 / 4 : ℂ) := by
    rw [show w ^ 4 = (Complex.I * Complex.I) ^ 2 * ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 / 16 by
        simp only [w]; ring, Complex.I_mul_I, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hw4, show (2 * Complex.I / (1 : ℂ)) ^ 2 = -4 by
    rw [div_one, mul_pow, Complex.I_sq]; norm_num]; norm_num

/-! ### Section 6: Pöschl–Teller Zero Mode and Dilute Gas Bessel Sum -/

private lemma deformedHermitianPotential_hasDerivAt (δ x : ℝ) :
    HasDerivAt (deformedHermitianPotential δ) (Real.sqrt (1 - δ ^ 2) * Real.sin (2 * x)) x := by
  rw [show deformedHermitianPotential δ = fun y ↦ Real.sqrt (1 - δ ^ 2) * Real.sin y ^ 2 from
    funext (deformedHermitianPotential_apply δ)]
  refine (((Real.hasDerivAt_sin x).fun_pow 2).const_mul (Real.sqrt (1 - δ ^ 2))).congr_deriv ?_
  rw [Real.sin_two_mul]; ring

private lemma deformedHermitianPotential_second_hasDerivAt (δ x : ℝ) :
    HasDerivAt (deriv (deformedHermitianPotential δ))
      (2 * Real.sqrt (1 - δ ^ 2) * Real.cos (2 * x)) x := by
  rw [show deriv (deformedHermitianPotential δ) = fun y ↦ Real.sqrt (1 - δ ^ 2) * Real.sin (2 * y)
    from funext fun y ↦ (deformedHermitianPotential_hasDerivAt δ y).deriv]
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine (((Real.hasDerivAt_sin (2 * x)).comp x h2).const_mul
    (Real.sqrt (1 - δ ^ 2))).congr_deriv ?_; ring

/-- Pöschl–Teller curvature along the deformed instanton:
`𝒱''(x_I(t), δ) = ω^2 (1 - 2 / cosh^2(ω * t))`. -/
theorem deformedInstanton_second_deriv_potential (δ t : ℝ) :
    deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t) =
      instantonFreq δ ^ 2 * (1 - 2 / Real.cosh (instantonFreq δ * t) ^ 2) := by
  rw [(deformedHermitianPotential_second_hasDerivAt δ (deformedInstanton δ t)).deriv,
    ← instantonFreq_sq, Real.cos_two_mul_eq_one_sub,
    show Real.sin (deformedInstanton δ t) = 1 / Real.cosh (instantonFreq δ * t) by
      rw [deformedInstanton_eq_arctan, sin_two_mul_arctan_exp], one_div_pow]; ring

private lemma tendsto_one_sub_two_div_cosh_sq :
    Tendsto (fun t : ℝ ↦ 1 - 2 / Real.cosh t ^ 2) atTop (𝓝 1) := by
  have hcosh : Tendsto Real.cosh atTop atTop := by
    rw [show Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq]
    exact (Filter.Tendsto.atTop_add Real.tendsto_exp_atTop
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).atTop_div_const (by norm_num)
  have hsq : Tendsto (fun t : ℝ ↦ Real.cosh t ^ 2) atTop atTop := by
    simpa [sq] using hcosh.atTop_mul_atTop₀ hcosh
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hsq)

/-- As `t → +∞`, the Pöschl–Teller potential along the instanton approaches `ω(δ)^2`. -/
theorem deformedInstanton_second_deriv_potential_tendsto_atTop {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun t ↦ deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t))
      atTop (𝓝 (instantonFreq δ ^ 2)) := by
  rw [show (fun t ↦ deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t)) =
      fun t ↦ instantonFreq δ ^ 2 * (1 - 2 / Real.cosh (instantonFreq δ * t) ^ 2) from
    funext (deformedInstanton_second_deriv_potential δ)]
  simpa [Function.comp_def] using (tendsto_one_sub_two_div_cosh_sq.comp
    (tendsto_id.const_mul_atTop (instantonFreq_pos hδ))).const_mul (instantonFreq δ ^ 2)

/-- As `t → -∞`, the Pöschl–Teller potential along the instanton approaches `ω(δ)^2`. -/
theorem deformedInstanton_second_deriv_potential_tendsto_atBot {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun t ↦ deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t))
      atBot (𝓝 (instantonFreq δ ^ 2)) := by
  rw [show (fun t ↦ deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t)) =
      fun t ↦ instantonFreq δ ^ 2 * (1 - 2 / Real.cosh (-(instantonFreq δ * t)) ^ 2) from
    funext fun t ↦ by rw [deformedInstanton_second_deriv_potential, Real.cosh_neg]]
  simpa [Function.comp_def] using (tendsto_one_sub_two_div_cosh_sq.comp
    (tendsto_neg_atBot_atTop.comp
      (tendsto_id.const_mul_atBot (instantonFreq_pos hδ)))).const_mul (instantonFreq δ ^ 2)

/-- Translational zero-mode ODE: `v(t) = ẋ_I(t)` solves
`-v''(t) + 𝒱''(x_I(t), δ) v(t) = 0`. -/
theorem deformedInstanton_zero_mode (δ t : ℝ) :
    let v := deriv (deformedInstanton δ);
    -deriv (deriv v) t +
      deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t) * v t = 0 := by
  intro v; let ω := instantonFreq δ
  have hv_eq : v = fun s ↦ ω / Real.cosh (ω * s) := funext (deformedInstanton_deriv_eq_cosh δ)
  have hcosh_ne : ∀ s : ℝ, Real.cosh (ω * s) ≠ 0 := fun s ↦ (Real.cosh_pos _).ne'
  have hlin : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ω * u) ω s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul ω
  have hd1 : ∀ s : ℝ,
      HasDerivAt v (-(ω ^ 2 * (Real.sinh (ω * s) / Real.cosh (ω * s) ^ 2))) s := fun s ↦ by
    rw [hv_eq]
    refine (((hlin s).cosh.inv (hcosh_ne s)).const_mul ω).congr_deriv ?_; ring
  have hv'_eq : deriv v = fun s ↦ -(ω ^ 2 * (Real.sinh (ω * s) / Real.cosh (ω * s) ^ 2)) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv v)
      (ω ^ 3 * (Real.cosh (ω * t) ^ 2 - 2) / Real.cosh (ω * t) ^ 3) t := by
    rw [hv'_eq]
    refine ((((hlin t).sinh.fun_div ((hlin t).cosh.fun_pow 2)
      (pow_ne_zero 2 (hcosh_ne t))).const_mul (ω ^ 2)).fun_neg).congr_deriv ?_
    have hhyp : Real.sinh (ω * t) ^ 2 = Real.cosh (ω * t) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (ω * t)]
    have hne := hcosh_ne t; field_simp [hne]; rw [hhyp]; ring
  rw [hd2.deriv, deformedInstanton_second_deriv_potential, show v t = ω / Real.cosh (ω * t) by
    rw [hv_eq]]
  have hne := hcosh_ne t; dsimp only [ω]; field_simp [hne]; ring

/-- Recurrence for the Poisson weight `y^(k+1) / (k+1)! = (y / (k + 1)) * (y^k / k!)`. -/
theorem poissonWeight_succ (y : ℝ) (k : ℕ) :
    poissonWeight y (k + 1) = (y / (k + 1 : ℝ)) * poissonWeight y k := by
  rw [poissonWeight_apply, poissonWeight_apply, pow_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (Nat.factorial k : ℝ) ≠ 0)]

/-- When `k + 1 ≤ y`, the Poisson weights increase: `poissonWeight y k ≤ poissonWeight y (k + 1)`.
-/
theorem poissonWeight_mono_of_le {y : ℝ} {k : ℕ} (hk : (k + 1 : ℝ) ≤ y) :
    poissonWeight y k ≤ poissonWeight y (k + 1) := by
  have hw : 0 ≤ poissonWeight y k := by
    rw [poissonWeight_apply]; exact div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _)
  rw [poissonWeight_succ]; nlinarith [(one_le_div (by positivity : (0 : ℝ) < k + 1)).mpr hk]

/-- When `0 ≤ y ≤ k + 1`, the Poisson weights decrease:
`poissonWeight y (k + 1) ≤ poissonWeight y k`. -/
theorem poissonWeight_anti_of_le {y : ℝ} {k : ℕ} (hy : 0 ≤ y) (hk : y ≤ (k + 1 : ℝ)) :
    poissonWeight y (k + 1) ≤ poissonWeight y k := by
  have hw : 0 ≤ poissonWeight y k := by rw [poissonWeight_apply]; positivity
  rw [poissonWeight_succ]; nlinarith [(div_le_one (by positivity : (0 : ℝ) < k + 1)).mpr hk]

private lemma diluteGasSum_hasSum (y : ℝ) (Δ : ℤ) :
    HasSum (fun p : ℕ × ℕ ↦
      if (p.1 : ℤ) - (p.2 : ℤ) = Δ then
        y ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))
      else 0)
      (Real.besselI Δ.natAbs (2 * y)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦ if (p.1 : ℤ) - (p.2 : ℤ) = Δ then
    y ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)) else 0
  let g : ℕ → ℕ × ℕ :=
    if 0 ≤ Δ then fun j ↦ (j + Δ.natAbs, j) else fun j ↦ (j, j + Δ.natAbs)
  have hg : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; split_ifs at hab <;> simp_all
  have hzero : ∀ p, p ∉ Set.range g → f p = 0 := fun p hp ↦ by
    have hne : (p.1 : ℤ) - (p.2 : ℤ) ≠ Δ := fun heq ↦ hp <| by
      dsimp [g]; split_ifs
      · exact ⟨p.2, Prod.ext (by dsimp only; omega) rfl⟩
      · exact ⟨p.1, Prod.ext rfl (by dsimp only; omega)⟩
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  have hsum : HasSum (f ∘ g) (Real.besselI Δ.natAbs (2 * y)) := by
    have hb : HasSum (fun j : ℕ ↦ y ^ (2 * j + Δ.natAbs) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (j + Δ.natAbs) : ℝ)))
        (Real.besselI Δ.natAbs (2 * y)) := by
      simpa [mul_div_cancel_left₀ _ two_ne_zero] using
        Real.hasSum_besselI_natCast Δ.natAbs (2 * y)
    refine hb.congr_fun fun j ↦ ?_
    have hif : ((g j).1 : ℤ) - ((g j).2 : ℤ) = Δ := by
      dsimp [g]; split_ifs <;> (dsimp only; omega)
    dsimp only [Function.comp_def, f]
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hif hc)]
    dsimp only [g]; split_ifs <;> ring_nf
  exact (hg.hasSum_iff hzero).mp hsum

/-- The dilute instanton gas double series over `(n, nbar) ∈ ℕ × ℕ` with fixed topological
charge `n - nbar = Δ` is summable for every `y ∈ ℝ` and `Δ ∈ ℤ`. -/
theorem diluteGasSum_summable (y : ℝ) (Δ : ℤ) :
    Summable fun p : ℕ × ℕ ↦
      if (p.1 : ℤ) - (p.2 : ℤ) = Δ then
        y ^ (p.1 + p.2) / ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))
      else 0 :=
  (diluteGasSum_hasSum y Δ).summable

/-- The dilute instanton gas sum evaluates exactly to `I_{|Δ|}(2 * y)`. -/
theorem diluteGasSum_eq_besselI (y : ℝ) (Δ : ℤ) :
    diluteGasSum y Δ = Real.besselI Δ.natAbs (2 * y) := by
  rw [diluteGasSum_def, (diluteGasSum_hasSum y Δ).tsum_eq]

/-- Closed-form modified Bessel representation of the dilute instanton gas Euclidean transition
amplitude `⟨j_+ | e^{-HT/ħ} | j_-⟩`. -/
theorem diluteGasTransitionAmp_eq_besselI (ω K S hbar T : ℝ) (jPlus jMinus : ℤ) :
    diluteGasTransitionAmp ω K S hbar T jPlus jMinus =
      Real.sqrt (ω / (Real.pi * hbar)) * Real.exp (-(ω * T / 2)) *
        Real.besselI (jPlus - jMinus).natAbs (2 * (K * Real.exp (-S / hbar) * T)) := by
  rw [diluteGasTransitionAmp_def, diluteGasSum_eq_besselI]

/-- Small-`ħ` exponential suppression of the dilute instanton gas density `K * exp(-S / ħ)` as
`ħ → 0⁺` for positive instanton action `S > 0`. -/
theorem diluteGas_density_tendsto_zero {K S : ℝ} (hS : 0 < S) :
    Tendsto (fun hbar : ℝ ↦ K * Real.exp (-S / hbar)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun hbar : ℝ ↦ -S / hbar) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hS)
  simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hneg).const_mul K

/-- Counterexample to the printed `δ_{n - nbar + j_+ + j_-}` sign typo at `j_+ = j_- = 1`,
`y = 1`. -/
theorem diluteGasSum_ne_plus_sign_typo : diluteGasSum 1 (-(1 + 1)) ≠ diluteGasSum 1 (1 - 1) := by
  rw [diluteGasSum_eq_besselI, diluteGasSum_eq_besselI]; norm_num
  have hsub := Real.besselI_sub_besselI 1 (by norm_num : (2 : ℝ) ≠ 0)
  have hpos : 0 < Real.besselI 1 2 :=
    Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  exact (by norm_num at hsub; linarith : Real.besselI 2 2 < Real.besselI 0 2).ne

end Papers.arxiv_2207_14407
