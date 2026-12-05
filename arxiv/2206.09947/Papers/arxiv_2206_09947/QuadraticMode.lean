module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.VolterraL2
public import Papers.arxiv_2206_09947.QuadraticFreq

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fundamental Modes and Eigenspace Equivalence for Real-Quadratic Volterra Polynomials

Formalization of the fourth-order ODE bootstrapping (`\eqref{E:evalueq}`, `\eqref{E:odeq}`,
`\eqref{E:bcq}`, `\eqref{E:odesolnq}`), explicit fundamental-mode integrals, and exact
eigenspace-to-determinant equivalence in Section 3 of Thomas Ransford and
Nathan Walsh, *Norms of polynomials of the Volterra operator* (`arXiv:2206.09947v2`,
`manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.eigenspace_volterraQuad_ne_bot_iff`.

## Source correspondence

- `manuscript2.tex`, Section 3 (,
  lines 379–505: `\eqref{E:evalueq}`, `\eqref{E:odeq}`, `\eqref{E:bcq}`,
  `\eqref{E:odesolnq}`, `\eqref{E:bigeqn}`).

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2206_09947

open MeasureTheory

section FundamentalModes

private noncomputable def quadMode (σ τ δ A₀ B₀ : ℝ) : ℝ → ℝ :=
  let ω₁ := volterraQuadHyperbolicFreq σ τ δ
  let ω₂ := volterraQuadTrigFreq σ τ δ
  ODE.biquadraticMode ω₁ ω₂ (A₀ * ω₁ ^ 2) (B₀ * ω₁) (A₀ * ω₂ ^ 2) (B₀ * ω₂)

private noncomputable def quadModeG (σ τ δ : ℝ) : ℝ → ℝ := fun x ↦
  volterraQuadHyperbolicFreq σ τ δ ^ 2 * Real.cosh (volterraQuadHyperbolicFreq σ τ δ * x) +
    volterraQuadTrigFreq σ τ δ ^ 2 * Real.cos (volterraQuadTrigFreq σ τ δ * x)

private noncomputable def quadModeH (σ τ δ : ℝ) : ℝ → ℝ := fun x ↦
  volterraQuadHyperbolicFreq σ τ δ * Real.sinh (volterraQuadHyperbolicFreq σ τ δ * x) +
    volterraQuadTrigFreq σ τ δ * Real.sin (volterraQuadTrigFreq σ τ δ * x)

private lemma quadMode_eq_linear_comb (σ τ δ A₀ B₀ x : ℝ) :
    quadMode σ τ δ A₀ B₀ x = A₀ * quadModeG σ τ δ x + B₀ * quadModeH σ τ δ x := by
  simp only [quadMode, ODE.biquadraticMode_apply, quadModeG, quadModeH, smul_eq_mul]; ring

private lemma isBiquadraticODESol_quadMode {σ τ δ : ℝ} (hδ : 0 < δ) (A₀ B₀ : ℝ) :
    ODE.IsBiquadraticODESol ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) (quadMode σ τ δ A₀ B₀) := by
  set ω₁ := volterraQuadHyperbolicFreq σ τ δ
  set ω₂ := volterraQuadTrigFreq σ τ δ
  have ha : ω₂ ^ 2 - ω₁ ^ 2 = (σ ^ 2 - 2 * τ) / δ := by
    have h := volterraQuadTrigFreq_sq_sub_hyperbolicFreq_sq (σ := σ) (τ := τ) hδ
    field_simp [hδ.ne'] at h ⊢; linarith
  have hb : -(ω₁ ^ 2 * ω₂ ^ 2) = -1 / δ := by
    have h := volterraQuadHyperbolicFreq_sq_mul_trigFreq_sq (σ := σ) (τ := τ) hδ
    field_simp [hδ.ne'] at h ⊢; linarith
  dsimp only [quadMode]
  simpa only [ha, hb] using
    ODE.isBiquadraticODESol_mode ω₁ ω₂ (A₀ * ω₁ ^ 2) (B₀ * ω₁) (A₀ * ω₂ ^ 2) (B₀ * ω₂)

private lemma quadMode_jet_zero (σ τ δ A₀ B₀ : ℝ) :
    let ω₁ := volterraQuadHyperbolicFreq σ τ δ
    let ω₂ := volterraQuadTrigFreq σ τ δ
    quadMode σ τ δ A₀ B₀ 0 = A₀ * (ω₁ ^ 2 + ω₂ ^ 2) ∧
      deriv (quadMode σ τ δ A₀ B₀) 0 = B₀ * (ω₁ ^ 2 + ω₂ ^ 2) ∧
      iteratedDeriv 2 (quadMode σ τ δ A₀ B₀) 0 = A₀ * (ω₁ ^ 4 - ω₂ ^ 4) ∧
      iteratedDeriv 3 (quadMode σ τ δ A₀ B₀) 0 = B₀ * (ω₁ ^ 4 - ω₂ ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quadMode, ODE.biquadraticMode_zero_eval]; ring
  · simp only [quadMode, ODE.deriv_biquadraticMode, ODE.biquadraticMode_zero_eval, smul_eq_mul]
    ring
  · simp only [quadMode, ODE.iteratedDeriv_two_biquadraticMode, ODE.biquadraticMode_zero_eval,
      smul_eq_mul]; ring
  · simp only [quadMode, ODE.iteratedDeriv_three_biquadraticMode, ODE.biquadraticMode_zero_eval,
      smul_eq_mul]; ring

private lemma quadMode_bc3_bc4 {σ τ δ : ℝ} (hδ : 0 < δ) (A₀ B₀ : ℝ) :
    (2 * τ - σ ^ 2) * quadMode σ τ δ A₀ B₀ 0 =
      δ * iteratedDeriv 2 (quadMode σ τ δ A₀ B₀) 0 ∧
    (2 * τ - σ ^ 2) * deriv (quadMode σ τ δ A₀ B₀) 0 =
      δ * iteratedDeriv 3 (quadMode σ τ δ A₀ B₀) 0 := by
  have hj := quadMode_jet_zero σ τ δ A₀ B₀
  have hω := volterraQuadTrigFreq_sq_sub_hyperbolicFreq_sq (σ := σ) (τ := τ) hδ
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  exact ⟨by linear_combination A₀ * (volterraQuadHyperbolicFreq σ τ δ ^ 2 +
      volterraQuadTrigFreq σ τ δ ^ 2) * hω,
    by linear_combination B₀ * (volterraQuadHyperbolicFreq σ τ δ ^ 2 +
      volterraQuadTrigFreq σ τ δ ^ 2) * hω⟩

private lemma quadMode_one_and_deriv_one (σ τ δ A₀ B₀ : ℝ) :
    quadMode σ τ δ A₀ B₀ 1 = A₀ * volterraQuadOmega2 σ τ δ + B₀ * volterraQuadOmega1 σ τ δ ∧
    deriv (quadMode σ τ δ A₀ B₀) 1 =
      A₀ * volterraQuadOmega3 σ τ δ + B₀ * volterraQuadOmega2 σ τ δ := by
  constructor
  · simp only [quadMode, ODE.biquadraticMode_apply, volterraQuadOmega2_apply,
      volterraQuadOmega1_apply, smul_eq_mul, mul_one]; ring
  · simp only [quadMode, ODE.deriv_biquadraticMode, ODE.biquadraticMode_apply,
      volterraQuadOmega3_apply, volterraQuadOmega2_apply, smul_eq_mul, mul_one]; ring

private lemma hasDerivAt_mul_sin_cos_hyp (ω x : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (ω * t)) (ω * Real.sinh (ω * x)) x ∧
      HasDerivAt (fun t ↦ Real.sinh (ω * t)) (ω * Real.cosh (ω * x)) x ∧
      HasDerivAt (fun t ↦ Real.cos (ω * t)) (-(ω * Real.sin (ω * x))) x ∧
      HasDerivAt (fun t ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
  have hω : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  exact ⟨by simpa [mul_comm] using hω.cosh, by simpa [mul_comm] using hω.sinh,
    by simpa [mul_comm, neg_mul] using hω.cos, by simpa [mul_comm] using hω.sin⟩

private lemma hasDerivAt_quadModeH (σ τ δ x : ℝ) :
    HasDerivAt (quadModeH σ τ δ) (quadModeG σ τ δ x) x := by
  obtain ⟨_, hsinh, _, _⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadHyperbolicFreq σ τ δ) x
  obtain ⟨_, _, _, hsin2⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadTrigFreq σ τ δ) x
  unfold quadModeH
  convert (hsinh.const_mul (volterraQuadHyperbolicFreq σ τ δ)).fun_add
    (hsin2.const_mul (volterraQuadTrigFreq σ τ δ)) using 1
  unfold quadModeG; ring

private lemma integral_quadModeG (σ τ δ : ℝ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), quadModeG σ τ δ t = volterraQuadOmega1 σ τ δ := by
  have hint : IntervalIntegrable (quadModeG σ τ δ) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeG; fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_quadModeH σ τ δ x) hint]
  simp [quadModeH]

private lemma integral_one_sub_mul_quadModeG (σ τ δ : ℝ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * quadModeG σ τ δ t = volterraQuadOmega0 σ τ δ := by
  let k : ℝ → ℝ := fun x ↦
    Real.cosh (volterraQuadHyperbolicFreq σ τ δ * x) - Real.cos (volterraQuadTrigFreq σ τ δ * x)
  let F : ℝ → ℝ := fun x ↦ (1 - x) * quadModeH σ τ δ x + k x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x) * quadModeG σ τ δ x) x :=
    fun x _ ↦ by
      obtain ⟨hcosh, _, _, _⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadHyperbolicFreq σ τ δ) x
      obtain ⟨_, _, hcos2, _⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadTrigFreq σ τ δ) x
      have hk : HasDerivAt k (quadModeH σ τ δ x) x := by
        convert hcosh.fun_sub hcos2 using 1
        simp only [quadModeH]; ring
      convert (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_mul
        (hasDerivAt_quadModeH σ τ δ x)).fun_add hk using 1
      ring
  have hint : IntervalIntegrable (fun t ↦ (1 - t) * quadModeG σ τ δ t) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeG; fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, k, quadModeH]

private lemma integral_quadModeH (σ τ δ : ℝ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), quadModeH σ τ δ t = volterraQuadOmega0 σ τ δ := by
  let k : ℝ → ℝ := fun x ↦
    Real.cosh (volterraQuadHyperbolicFreq σ τ δ * x) - Real.cos (volterraQuadTrigFreq σ τ δ * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt k (quadModeH σ τ δ x) x := fun x _ ↦ by
    obtain ⟨hcosh, _, _, _⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadHyperbolicFreq σ τ δ) x
    obtain ⟨_, _, hcos2, _⟩ := hasDerivAt_mul_sin_cos_hyp (volterraQuadTrigFreq σ τ δ) x
    convert hcosh.fun_sub hcos2 using 1
    simp only [quadModeH]; ring
  have hint : IntervalIntegrable (quadModeH σ τ δ) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeH; fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [k]

private lemma integral_one_sub_mul_quadModeH {σ τ δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * quadModeH σ τ δ t =
      (σ ^ 2 - 2 * τ) * volterraQuadOmega1 σ τ δ + δ * volterraQuadOmega3 σ τ δ := by
  set ω₁ := volterraQuadHyperbolicFreq σ τ δ
  set ω₂ := volterraQuadTrigFreq σ τ δ
  have hω₁_eq := (volterraQuadHyperbolicFreq_eq_iff (σ := σ) (τ := τ) hδ
    (volterraQuadHyperbolicFreq_pos hδ)).1 rfl
  have hω₂_eq := (volterraQuadTrigFreq_eq_iff (σ := σ) (τ := τ) hδ
    (volterraQuadTrigFreq_pos hδ)).1 rfl
  let c₁ : ℝ := δ * ω₁ ^ 3 + (σ ^ 2 - 2 * τ) * ω₁
  let c₂ : ℝ := δ * ω₂ ^ 3 - (σ ^ 2 - 2 * τ) * ω₂
  let k : ℝ → ℝ := fun x ↦ Real.cosh (ω₁ * x) - Real.cos (ω₂ * x)
  let j : ℝ → ℝ := fun x ↦ c₁ * Real.sinh (ω₁ * x) - c₂ * Real.sin (ω₂ * x)
  let F : ℝ → ℝ := fun x ↦ (1 - x) * k x + j x
  have hc₁ : c₁ * ω₁ = 1 := by dsimp [c₁]; linear_combination hω₁_eq
  have hc₂ : c₂ * ω₂ = 1 := by dsimp [c₂]; linear_combination hω₂_eq
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x) * quadModeH σ τ δ x) x :=
    fun x _ ↦ by
      obtain ⟨hcosh, hsinh, _, _⟩ := hasDerivAt_mul_sin_cos_hyp ω₁ x
      obtain ⟨_, _, hcos2, hsin2⟩ := hasDerivAt_mul_sin_cos_hyp ω₂ x
      have hk : HasDerivAt k (quadModeH σ τ δ x) x := by
        convert hcosh.fun_sub hcos2 using 1
        simp only [quadModeH, ω₁, ω₂]; ring
      have hj : HasDerivAt j (k x) x := by
        convert (hsinh.const_mul c₁).fun_sub (hsin2.const_mul c₂) using 1
        dsimp [k]; rw [← mul_assoc, ← mul_assoc, hc₁, hc₂, one_mul, one_mul]
      convert (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_mul hk).fun_add hj
        using 1
      ring
  have hint : IntervalIntegrable (fun t ↦ (1 - t) * quadModeH σ τ δ t) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeH; fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, j, k, c₁, c₂, sub_self, zero_mul, zero_add, mul_one, mul_zero,
    Real.sinh_zero, Real.sin_zero, Real.cosh_zero, Real.cos_zero, sub_zero,
    volterraQuadOmega1_apply, volterraQuadOmega3_apply]
  change (δ * ω₁ ^ 3 + (σ ^ 2 - 2 * τ) * ω₁) * Real.sinh ω₁ -
      (δ * ω₂ ^ 3 - (σ ^ 2 - 2 * τ) * ω₂) * Real.sin ω₂ =
    (σ ^ 2 - 2 * τ) * (ω₁ * Real.sinh ω₁ + ω₂ * Real.sin ω₂) +
      δ * (ω₁ ^ 3 * Real.sinh ω₁ - ω₂ ^ 3 * Real.sin ω₂)
  ring

private lemma quadMode_bc_matrix_system {σ τ δ : ℝ} (hδ : 0 < δ) (A₀ B₀ : ℝ) :
    let m := quadMode σ τ δ A₀ B₀
    let I₁ := ∫ t in (0 : ℝ)..(1 : ℝ), m t
    let I₂ := ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * m t
    let Ω₀ := volterraQuadOmega0 σ τ δ
    let Ω₁ := volterraQuadOmega1 σ τ δ
    let Ω₂ := volterraQuadOmega2 σ τ δ
    let Ω₃ := volterraQuadOmega3 σ τ δ
    (σ * τ * I₁ + τ * I₂ - δ * m 1 =
      (τ * Ω₀ + σ * τ * Ω₁ - δ * Ω₂) * A₀ +
        (σ * τ * Ω₀ + (σ ^ 2 * τ - 2 * τ ^ 2 - δ) * Ω₁ + τ * δ * Ω₃) * B₀) ∧
    ((τ - σ ^ 2) * I₁ - σ * I₂ - δ * deriv m 1 =
      (-σ * Ω₀ + (τ - σ ^ 2) * Ω₁ - δ * Ω₃) * A₀ +
        ((τ - σ ^ 2) * Ω₀ - σ * (σ ^ 2 - 2 * τ) * Ω₁ - δ * Ω₂ - σ * δ * Ω₃) * B₀) := by
  intro m I₁ I₂ Ω₀ Ω₁ Ω₂ Ω₃
  have hm_fun : m = fun t ↦ A₀ * quadModeG σ τ δ t + B₀ * quadModeH σ τ δ t :=
    funext (quadMode_eq_linear_comb σ τ δ A₀ B₀)
  have hG_int : IntervalIntegrable (quadModeG σ τ δ) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeG; fun_prop)).intervalIntegrable
  have hH_int : IntervalIntegrable (quadModeH σ τ δ) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeH; fun_prop)).intervalIntegrable
  have hwG_int : IntervalIntegrable (fun t ↦ (1 - t) * quadModeG σ τ δ t) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeG; fun_prop)).intervalIntegrable
  have hwH_int : IntervalIntegrable (fun t ↦ (1 - t) * quadModeH σ τ δ t) volume 0 1 :=
    (Continuous.continuousOn (by unfold quadModeH; fun_prop)).intervalIntegrable
  have hI₁ : I₁ = A₀ * Ω₁ + B₀ * Ω₀ := by
    change ∫ t in (0 : ℝ)..(1 : ℝ), m t = A₀ * Ω₁ + B₀ * Ω₀
    rw [hm_fun, intervalIntegral.integral_add (hG_int.const_mul A₀) (hH_int.const_mul B₀),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_quadModeG, integral_quadModeH]
  have hI₂ : I₂ = A₀ * Ω₀ + B₀ * ((σ ^ 2 - 2 * τ) * Ω₁ + δ * Ω₃) := by
    change ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * m t =
      A₀ * Ω₀ + B₀ * ((σ ^ 2 - 2 * τ) * Ω₁ + δ * Ω₃)
    have hfun : (fun t ↦ (1 - t) * m t) =
        fun t ↦ A₀ * ((1 - t) * quadModeG σ τ δ t) + B₀ * ((1 - t) * quadModeH σ τ δ t) := by
      ext t; rw [hm_fun]; ring
    rw [hfun, intervalIntegral.integral_add (hwG_int.const_mul A₀) (hwH_int.const_mul B₀),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_sub_mul_quadModeG, integral_one_sub_mul_quadModeH hδ]
  obtain ⟨hm1, hdm1⟩ := quadMode_one_and_deriv_one σ τ δ A₀ B₀
  rw [hI₁, hI₂, show m 1 = _ from hm1, show deriv m 1 = _ from hdm1]
  constructor <;> ring

end FundamentalModes

/-! ### 3. Integral-differential equivalence on $L^2([0, 1]; \mathbb{R})$ -/

section EigenspaceEquivalence

private lemma ae_restrict_uIoc_of_ae_unitIcc {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[unitIccMeasure] g) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t := by
  have hsub : Set.uIoc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
  exact (ae_restrict_iff' measurableSet_uIoc).1 (ae_restrict_of_ae_restrict_of_subset hsub h)

private lemma l2VolterraFun_congr_of_ae_eq {f g : ℝ → ℝ} (h : f =ᵐ[unitIccMeasure] g)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    l2VolterraFun f x = l2VolterraFun g x := by
  rw [l2VolterraFun_apply, l2VolterraFun_apply]
  exact intervalIntegral.integral_congr_ae
    (ae_restrict_uIoc_of_ae_unitIcc h ⟨le_rfl, zero_le_one⟩ hx)

private lemma l2VolterraAdjFun_congr_of_ae_eq {f g : ℝ → ℝ} (h : f =ᵐ[unitIccMeasure] g)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    l2VolterraAdjFun f x = l2VolterraAdjFun g x := by
  rw [l2VolterraAdjFun_apply, l2VolterraAdjFun_apply]
  exact intervalIntegral.integral_congr_ae
    (ae_restrict_uIoc_of_ae_unitIcc h hx ⟨zero_le_one, le_rfl⟩)

private lemma volterraL2CLM_apply_ae_eq_fun (u : Lp ℝ 2 unitIccMeasure) {f : ℝ → ℝ}
    (hf : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] f) :
    (volterraL2CLM ℝ u : ℝ → ℝ) =ᵐ[unitIccMeasure] l2VolterraFun f := by
  filter_upwards [coeFn_volterraL2CLM u,
    ae_restrict_mem measurableSet_Icc] with x hx hx_icc
  rw [hx, ← l2VolterraFun_apply, l2VolterraFun_congr_of_ae_eq hf hx_icc]

private lemma volterraL2CLMAdj_apply_ae_eq_fun (u : Lp ℝ 2 unitIccMeasure) {f : ℝ → ℝ}
    (hf : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] f) :
    ((volterraL2CLM ℝ).adjoint u : ℝ → ℝ) =ᵐ[unitIccMeasure] l2VolterraAdjFun f := by
  filter_upwards [coeFn_adjoint_volterraL2CLM u,
    ae_restrict_mem measurableSet_Icc] with x hx hx_icc
  rw [hx, ← l2VolterraAdjFun_apply, l2VolterraAdjFun_congr_of_ae_eq hf hx_icc]

private lemma lp_add_ae {x y : Lp ℝ 2 unitIccMeasure} {fx fy : ℝ → ℝ}
    (hx : (x : ℝ → ℝ) =ᵐ[unitIccMeasure] fx) (hy : (y : ℝ → ℝ) =ᵐ[unitIccMeasure] fy) :
    ((x + y : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) =ᵐ[unitIccMeasure] fun t ↦ fx t + fy t := by
  filter_upwards [Lp.coeFn_add x y, hx, hy] with t ht hxt hyt
  rw [ht, Pi.add_apply, hxt, hyt]

private lemma lp_smul_ae (c : ℝ) {x : Lp ℝ 2 unitIccMeasure} {fx : ℝ → ℝ}
    (hx : (x : ℝ → ℝ) =ᵐ[unitIccMeasure] fx) :
    ((c • x : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) =ᵐ[unitIccMeasure] fun t ↦ c * fx t := by
  filter_upwards [Lp.coeFn_smul c x, hx] with t ht hxt
  rw [ht, Pi.smul_apply, smul_eq_mul, hxt]

private lemma eq_zero_on_Icc_of_hasDerivWithinAt_zero {φ : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ 0 (Set.Icc 0 1) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (h0 : φ x₀ = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = 0 := fun x hx ↦ by
  have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hderiv (fun _ _ ↦ by rw [norm_zero]) hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.trans h0

private lemma l2VolterraFun_l2VolterraFun_eq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    l2VolterraFun (l2VolterraFun f) x = ∫ t in (0 : ℝ)..x, (x - t) * f t := by
  let v₁ : ℝ → ℝ := l2VolterraFun f
  let v₂ : ℝ → ℝ := l2VolterraFun v₁
  let k : ℝ → ℝ := l2VolterraFun (fun t ↦ t * f t)
  have hk_cont : ContinuousOn (fun t : ℝ ↦ t * f t) (Set.Icc 0 1) := continuousOn_id.mul hf
  have hv₁_cont : ContinuousOn v₁ (Set.Icc 0 1) := continuousOn_l2VolterraFun hf
  let φ : ℝ → ℝ := fun s ↦ v₂ s - (s * v₁ s - k s)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ 0 (Set.Icc 0 1) s := fun s hs ↦ by
    dsimp only [φ, v₂, v₁, k]
    convert (hasDerivWithinAt_l2VolterraFun hv₁_cont hs).fun_sub
      (((hasDerivAt_id' s).hasDerivWithinAt.fun_mul
        (hasDerivWithinAt_l2VolterraFun hf hs)).fun_sub
        (hasDerivWithinAt_l2VolterraFun hk_cont hs)) using 1
    ring
  have hφ : φ x = 0 := eq_zero_on_Icc_of_hasDerivWithinAt_zero hderiv ⟨le_rfl, zero_le_one⟩
    (by simp [φ, v₂, v₁, k, l2VolterraFun_zero]) x hx
  have hsub : v₂ x = x * v₁ x - k x := sub_eq_zero.mp hφ
  have hfi : IntervalIntegrable f volume 0 x :=
    (hf.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have htfi : IntervalIntegrable (fun t : ℝ ↦ t * f t) volume 0 x :=
    (hk_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have hmul : ∫ t in (0 : ℝ)..x, (x - t) * f t = x * v₁ x - k x := by
    have hfun : (fun t : ℝ ↦ (x - t) * f t) = fun t ↦ x * f t - t * f t := by ext t; ring
    rw [hfun, intervalIntegral.integral_sub (hfi.const_mul x) htfi,
      intervalIntegral.integral_const_mul, ← l2VolterraFun_apply, ← l2VolterraFun_apply]
  exact hsub.trans hmul.symm

private lemma quad_operator_adjoint_apply (σ τ : ℝ) (u : Lp ℝ 2 unitIccMeasure) :
    let V := volterraL2CLM ℝ
    let P := V ^ 2 + σ • V + τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
    (P.adjoint ∘L P) u =
      V.adjoint (V.adjoint (P u)) + σ • V.adjoint (P u) +
        τ • V (V u) + (σ * τ) • V u + (τ ^ 2) • u := by
  intro V P
  have hPadj : P.adjoint =
      V.adjoint ∘L V.adjoint + σ • V.adjoint +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) := by
    dsimp [P]
    rw [map_add ContinuousLinearMap.adjoint, map_add ContinuousLinearMap.adjoint,
      map_smulₛₗ ContinuousLinearMap.adjoint, map_smulₛₗ ContinuousLinearMap.adjoint,
      ContinuousLinearMap.adjoint_one, pow_two, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp]
    simp_rw [starRingEnd_apply, star_trivial]
  rw [ContinuousLinearMap.comp_apply, hPadj]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]
  have hP : P u = V (V u) + σ • V u + τ • u := by
    dsimp [P]
    simp only [add_apply, smul_apply, one_apply_eq_self, pow_two, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  nth_rw 3 [hP]
  simp only [smul_add, smul_smul, ← sq, mul_comm τ σ]
  abel

private lemma quad_poly_apply_ae (σ τ : ℝ) (u : Lp ℝ 2 unitIccMeasure) {f v₁ v₂ : ℝ → ℝ}
    (hf : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] f)
    (hv₁ : (volterraL2CLM ℝ u : ℝ → ℝ) =ᵐ[unitIccMeasure] v₁)
    (hv₂ : (volterraL2CLM ℝ (volterraL2CLM ℝ u) : ℝ → ℝ) =ᵐ[unitIccMeasure] v₂) :
    (((volterraL2CLM ℝ ^ 2 + σ • volterraL2CLM ℝ +
        τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)) u : Lp ℝ 2 unitIccMeasure) :
      ℝ → ℝ) =ᵐ[unitIccMeasure] fun x ↦ v₂ x + σ * v₁ x + τ * f x := by
  have hP : (volterraL2CLM ℝ ^ 2 + σ • volterraL2CLM ℝ +
      τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)) u =
      volterraL2CLM ℝ (volterraL2CLM ℝ u) + σ • volterraL2CLM ℝ u + τ • u := by
    simp only [add_apply, smul_apply, one_apply_eq_self, pow_two, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  rw [hP]
  exact lp_add_ae (lp_add_ae hv₂ (lp_smul_ae σ hv₁)) (lp_smul_ae τ hf)

private noncomputable def quadJetCLM (a b : ℝ) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let p0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p1 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p2 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let p3 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  (p1.prod p2).prod (p3.prod (-(a • p2) - b • p0))

private lemma quadJetCLM_apply (a b x₀ x₁ x₂ x₃ : ℝ) :
    quadJetCLM a b ((x₀, x₁), (x₂, x₃)) = ((x₁, x₂), (x₃, -(a * x₂) - b * x₀)) := by
  simp [quadJetCLM, smul_eq_mul]

private lemma contDiff_four_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f t) t ∧
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f t) t ∧
      HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f t) t := by
  refine ⟨((hf.differentiable_iteratedDeriv 0 (by decide)) t).hasDerivAt, ?_, ?_, ?_⟩
  · have hd := (hf.differentiable_iteratedDeriv 1 (by decide)) t
    rw [iteratedDeriv_one] at hd; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd.hasDerivAt
  · rw [iteratedDeriv_succ (n := 2)]
    exact ((hf.differentiable_iteratedDeriv 2 (by decide)) t).hasDerivAt
  · rw [iteratedDeriv_succ (n := 3)]
    exact ((hf.differentiable_iteratedDeriv 3 (by decide)) t).hasDerivAt

private lemma biquadratic_jet_hasDerivAt {a b : ℝ} {m : ℝ → ℝ}
    (hm : ODE.IsBiquadraticODESol a b m) (t : ℝ) :
    HasDerivAt (fun s ↦ ((m s, deriv m s), (iteratedDeriv 2 m s, iteratedDeriv 3 m s)))
      (quadJetCLM a b ((m t, deriv m t), (iteratedDeriv 2 m t, iteratedDeriv 3 m t))) t := by
  obtain ⟨hm_cd, hm_ode⟩ := ODE.isBiquadraticODESol_iff.1 hm
  obtain ⟨hd0, hd1, hd2, hd3⟩ := contDiff_four_derivs hm_cd t
  have heq4 : iteratedDeriv 4 m t = -(a * iteratedDeriv 2 m t) - b * m t := by
    have h4 := hm_ode t; rw [smul_eq_mul, smul_eq_mul] at h4; linarith
  rw [quadJetCLM_apply, ← heq4]
  exact (hd0.prodMk hd1).prodMk (hd2.prodMk hd3)

private lemma det_eq_zero_of_nontrivial_kernel {M₁₁ M₁₂ M₂₁ M₂₂ A₀ B₀ : ℝ}
    (hAB : A₀ ≠ 0 ∨ B₀ ≠ 0) (h1 : M₁₁ * A₀ + M₁₂ * B₀ = 0)
    (h2 : M₂₁ * A₀ + M₂₂ * B₀ = 0) : M₁₁ * M₂₂ - M₁₂ * M₂₁ = 0 := by
  rcases hAB with hA | hB
  · have hm : (M₁₁ * M₂₂ - M₁₂ * M₂₁) * A₀ = 0 := by
      calc (M₁₁ * M₂₂ - M₁₂ * M₂₁) * A₀
          = M₂₂ * (M₁₁ * A₀ + M₁₂ * B₀) - M₁₂ * (M₂₁ * A₀ + M₂₂ * B₀) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hm).resolve_right hA
  · have hm : (M₁₁ * M₂₂ - M₁₂ * M₂₁) * B₀ = 0 := by
      calc (M₁₁ * M₂₂ - M₁₂ * M₂₁) * B₀
          = -M₂₁ * (M₁₁ * A₀ + M₁₂ * B₀) + M₁₁ * (M₂₁ * A₀ + M₂₂ * B₀) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hm).resolve_right hB

private lemma eigenspace_volterraQuad_ne_bot_imp (σ τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Module.End.eigenspace
        ((((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
            τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)).adjoint ∘L
          ((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
            τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure))) :
          Module.End ℝ (Lp ℝ 2 unitIccMeasure))
        (τ ^ 2 + δ) ≠ ⊥ →
      volterraQuadDet σ τ δ = 0 := by
  intro hne
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let V := volterraL2CLM ℝ
  let P := V ^ 2 + σ • V + τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
  have hu_eig : (P.adjoint ∘L P) u = (τ ^ 2 + δ) • u := Module.End.mem_eigenspace_iff.1 hu_mem
  let y : Lp ℝ 2 unitIccMeasure := P u
  let v₁ : ℝ → ℝ := l2VolterraFun (u : ℝ → ℝ)
  let v₂ : ℝ → ℝ := l2VolterraFun v₁
  let w₁ : ℝ → ℝ := l2VolterraAdjFun (y : ℝ → ℝ)
  let w₂ : ℝ → ℝ := l2VolterraAdjFun w₁
  let f₀ : ℝ → ℝ := fun x ↦ δ⁻¹ * (w₂ x + σ * w₁ x + τ * v₂ x + σ * τ * v₁ x)
  let f₁ : ℝ → ℝ := fun x ↦ δ⁻¹ * (-w₁ x - σ * v₂ x + (τ - σ ^ 2) * v₁ x)
  let f₂ : ℝ → ℝ := fun x ↦ δ⁻¹ * (v₂ x + (2 * τ - σ ^ 2) * f₀ x)
  let f₃ : ℝ → ℝ := fun x ↦ δ⁻¹ * (v₁ x + (2 * τ - σ ^ 2) * f₁ x)
  have hv₁_cont : ContinuousOn v₁ (Set.Icc 0 1) := continuousOn_l2VolterraFun_lp u
  have hv₂_cont : ContinuousOn v₂ (Set.Icc 0 1) := continuousOn_l2VolterraFun hv₁_cont
  have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 1) := continuousOn_l2VolterraAdjFun_lp y
  have hw₂_cont : ContinuousOn w₂ (Set.Icc 0 1) := continuousOn_l2VolterraAdjFun hw₁_cont
  have hf₀_cont : ContinuousOn f₀ (Set.Icc 0 1) :=
    continuousOn_const.mul (((hw₂_cont.add (continuousOn_const.mul hw₁_cont)).add
      (continuousOn_const.mul hv₂_cont)).add (continuousOn_const.mul hv₁_cont))
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 1) :=
    continuousOn_const.mul ((hw₁_cont.neg.sub (continuousOn_const.mul hv₂_cont)).add
      (continuousOn_const.mul hv₁_cont))
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 1) :=
    continuousOn_const.mul (hv₂_cont.add (continuousOn_const.mul hf₀_cont))
  have hf₃_cont : ContinuousOn f₃ (Set.Icc 0 1) :=
    continuousOn_const.mul (hv₁_cont.add (continuousOn_const.mul hf₁_cont))
  have hVu_ae : (V u : ℝ → ℝ) =ᵐ[unitIccMeasure] v₁ := coeFn_volterraL2CLM u
  have hV2u_ae : (V (V u) : ℝ → ℝ) =ᵐ[unitIccMeasure] v₂ :=
    volterraL2CLM_apply_ae_eq_fun (V u) hVu_ae
  have hWy_ae : (V.adjoint y : ℝ → ℝ) =ᵐ[unitIccMeasure] w₁ :=
    coeFn_adjoint_volterraL2CLM y
  have hW2y_ae : (V.adjoint (V.adjoint y) : ℝ → ℝ) =ᵐ[unitIccMeasure] w₂ :=
    volterraL2CLMAdj_apply_ae_eq_fun (V.adjoint y) hWy_ae
  have hδu : δ • u = V.adjoint (V.adjoint y) + σ • V.adjoint y + τ • V (V u) + (σ * τ) • V u := by
    have hA : (P.adjoint ∘L P) u = (τ ^ 2 + δ) • u := hu_eig
    rw [quad_operator_adjoint_apply, add_smul] at hA
    exact (add_left_cancel (by rw [add_comm ((τ ^ 2) • u)]; exact hA)).symm
  have hδu_ae := lp_add_ae (lp_add_ae (lp_add_ae hW2y_ae (lp_smul_ae σ hWy_ae))
    (lp_smul_ae τ hV2u_ae)) (lp_smul_ae (σ * τ) hVu_ae)
  have hu_ae : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] f₀ := by
    have hδ_lhs := lp_smul_ae δ (Filter.EventuallyEq.rfl : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] u)
    rw [hδu] at hδ_lhs
    filter_upwards [hδ_lhs, hδu_ae] with x hx1 hx2
    dsimp [f₀]; rw [← hx1.symm.trans hx2, inv_mul_cancel_left₀ hδ.ne']
  have hv₁_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, v₁ x = l2VolterraFun f₀ x := fun x hx ↦
    l2VolterraFun_congr_of_ae_eq hu_ae hx
  let h : ℝ → ℝ := fun x ↦ v₂ x + σ * v₁ x + τ * f₀ x
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (hv₂_cont.add (continuousOn_const.mul hv₁_cont)).add (continuousOn_const.mul hf₀_cont)
  have hy_ae : (y : ℝ → ℝ) =ᵐ[unitIccMeasure] h := quad_poly_apply_ae σ τ u hu_ae hVu_ae hV2u_ae
  have hw₁_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, w₁ x = l2VolterraAdjFun h x := fun x hx ↦
    l2VolterraAdjFun_congr_of_ae_eq hy_ae hx
  have hv₁_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v₁ (f₀ x) (Set.Icc 0 1) x := fun x hx ↦
    (hasDerivWithinAt_l2VolterraFun hf₀_cont hx).congr hv₁_eq (hv₁_eq x hx)
  have hv₂_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v₂ (v₁ x) (Set.Icc 0 1) x := fun x hx ↦
    hasDerivWithinAt_l2VolterraFun hv₁_cont hx
  have hw₁_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w₁ (-h x) (Set.Icc 0 1) x := fun x hx ↦
    (hasDerivWithinAt_l2VolterraAdjFun hh_cont hx).congr hw₁_eq (hw₁_eq x hx)
  have hw₂_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w₂ (-w₁ x) (Set.Icc 0 1) x := fun x hx ↦
    hasDerivWithinAt_l2VolterraAdjFun hw₁_cont hx
  have hf₀_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f₀ (f₁ x) (Set.Icc 0 1) x := fun x hx ↦ by
    convert ((((hw₂_d x hx).fun_add ((hw₁_d x hx).const_mul σ)).fun_add
      ((hv₂_d x hx).const_mul τ)).fun_add ((hv₁_d x hx).const_mul (σ * τ))).const_mul δ⁻¹
      using 1
    dsimp [f₁, h]; ring
  have hf₁_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f₁ (f₂ x) (Set.Icc 0 1) x := fun x hx ↦ by
    convert (((hw₁_d x hx).fun_neg.fun_sub ((hv₂_d x hx).const_mul σ)).fun_add
      ((hv₁_d x hx).const_mul (τ - σ ^ 2))).const_mul δ⁻¹ using 1
    dsimp [f₂, h]; ring
  have hf₂_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f₂ (f₃ x) (Set.Icc 0 1) x := fun x hx ↦ by
    convert ((hv₂_d x hx).fun_add ((hf₀_d x hx).const_mul (2 * τ - σ ^ 2))).const_mul δ⁻¹ using 1
  have hf₃_d : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f₃ (-(((σ ^ 2 - 2 * τ) / δ) * f₂ x) - (-1 / δ) * f₀ x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      convert ((hv₁_d x hx).fun_add ((hf₁_d x hx).const_mul (2 * τ - σ ^ 2))).const_mul δ⁻¹
        using 1
      ring
  let a : ℝ := (σ ^ 2 - 2 * τ) / δ
  let b : ℝ := -1 / δ
  have hsum_pos : 0 < volterraQuadHyperbolicFreq σ τ δ ^ 2 + volterraQuadTrigFreq σ τ δ ^ 2 :=
    add_pos (sq_pos_of_pos (volterraQuadHyperbolicFreq_pos hδ))
      (sq_pos_of_pos (volterraQuadTrigFreq_pos hδ))
  let A₀ : ℝ := f₀ 0 / (volterraQuadHyperbolicFreq σ τ δ ^ 2 + volterraQuadTrigFreq σ τ δ ^ 2)
  let B₀ : ℝ := f₁ 0 / (volterraQuadHyperbolicFreq σ τ δ ^ 2 + volterraQuadTrigFreq σ τ δ ^ 2)
  let m : ℝ → ℝ := quadMode σ τ δ A₀ B₀
  have hm_sol : ODE.IsBiquadraticODESol a b m := isBiquadraticODESol_quadMode hδ A₀ B₀
  have hm_jet := quadMode_jet_zero σ τ δ A₀ B₀
  have hbc34 := quadMode_bc3_bc4 (σ := σ) (τ := τ) hδ A₀ B₀
  have hm0 : m 0 = f₀ 0 := by dsimp [m]; rw [hm_jet.1]; exact div_mul_cancel₀ _ hsum_pos.ne'
  have hm1 : deriv m 0 = f₁ 0 := by dsimp [m]; rw [hm_jet.2.1]; exact div_mul_cancel₀ _ hsum_pos.ne'
  have hm2 : iteratedDeriv 2 m 0 = f₂ 0 := by
    have h := hbc34.1; rw [show quadMode σ τ δ A₀ B₀ 0 = f₀ 0 from hm0] at h
    dsimp [f₂]; rw [show v₂ 0 = 0 from l2VolterraFun_zero v₁, zero_add]
    field_simp [hδ.ne'] at h ⊢; linarith
  have hm3 : iteratedDeriv 3 m 0 = f₃ 0 := by
    have h := hbc34.2; rw [show deriv (quadMode σ τ δ A₀ B₀) 0 = f₁ 0 from hm1] at h
    dsimp [f₃]; rw [show v₁ 0 = 0 from l2VolterraFun_zero (u : ℝ → ℝ), zero_add]
    field_simp [hδ.ne'] at h ⊢; linarith
  let F : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦ ((f₀ x, f₁ x), (f₂ x, f₃ x))
  let M : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x ↦
    ((m x, deriv m x), (iteratedDeriv 2 m x, iteratedDeriv 3 m x))
  have hF_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt F (quadJetCLM a b (F t)) (Set.Ici t) t := fun t ht ↦ by
    have ht_icc := Set.mem_Icc_of_Ico ht
    have hsub : HasDerivWithinAt F (quadJetCLM a b (F t)) (Set.Icc 0 1) t := by
      dsimp only [a, b]
      rw [quadJetCLM_apply]
      exact HasDerivWithinAt.prodMk
        (HasDerivWithinAt.prodMk (hf₀_d t ht_icc) (hf₁_d t ht_icc))
        (HasDerivWithinAt.prodMk (hf₂_d t ht_icc) (hf₃_d t ht_icc))
    exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hFM_eq : Set.EqOn F M (Set.Icc 0 1) :=
    ODE_solution_unique (v := fun _ ↦ quadJetCLM a b) (fun _ ↦ (quadJetCLM a b).lipschitzWith)
      ((hf₀_cont.prodMk hf₁_cont).prodMk (hf₂_cont.prodMk hf₃_cont)) hF_deriv
      (fun t _ ↦ (biquadratic_jet_hasDerivAt hm_sol t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (biquadratic_jet_hasDerivAt hm_sol t).hasDerivWithinAt)
      (by simp only [F, M, hm0, hm1, hm2, hm3])
  have hf₀_m : Set.EqOn f₀ m (Set.Icc 0 1) := fun x hx ↦
    congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) (hFM_eq hx)
  have hf₁_dm : Set.EqOn f₁ (deriv m) (Set.Icc 0 1) := fun x hx ↦
    congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) (hFM_eq hx)
  have hAB_ne : A₀ ≠ 0 ∨ B₀ ≠ 0 := by
    by_contra! hzero
    have hm_zero : ∀ x, m x = 0 := fun x ↦ by
      simp [m, quadMode, ODE.biquadraticMode_apply, hzero.1, hzero.2]
    have hu_zero_ae : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] (0 : ℝ → ℝ) := by
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with x hx hx_icc
      rw [hx, hf₀_m hx_icc, hm_zero, Pi.zero_apply]
    exact hu_ne (Lp.ext (hu_zero_ae.trans (Lp.coeFn_zero ℝ 2 unitIccMeasure).symm))
  have hv₁_1 : v₁ 1 = ∫ t in (0 : ℝ)..(1 : ℝ), m t := by
    rw [hv₁_eq 1 (Set.right_mem_Icc.2 zero_le_one), l2VolterraFun_apply]
    exact intervalIntegral.integral_congr (by simpa only [Set.uIcc_of_le zero_le_one] using hf₀_m)
  have hv₂_1 : v₂ 1 = ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * m t := by
    have hv₁_f₀ : v₂ 1 = l2VolterraFun (l2VolterraFun f₀) 1 :=
      l2VolterraFun_congr_of_ae_eq
        (ae_restrict_mem measurableSet_Icc |>.mono fun t ht ↦ hv₁_eq t ht)
        (Set.right_mem_Icc.2 zero_le_one)
    rw [hv₁_f₀, l2VolterraFun_l2VolterraFun_eq hf₀_cont (Set.right_mem_Icc.2 zero_le_one)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [hf₀_m ht]
  have hbc1 : σ * τ * (∫ t in (0 : ℝ)..(1 : ℝ), m t) +
      τ * (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * m t) - δ * m 1 = 0 := by
    rw [← hv₁_1, ← hv₂_1, ← hf₀_m (Set.right_mem_Icc.2 zero_le_one)]; dsimp [f₀]
    rw [show w₁ 1 = 0 from l2VolterraAdjFun_one _, show w₂ 1 = 0 from l2VolterraAdjFun_one _,
      mul_zero, zero_add, zero_add, mul_inv_cancel_left₀ hδ.ne']; ring
  have hbc2 : (τ - σ ^ 2) * (∫ t in (0 : ℝ)..(1 : ℝ), m t) -
      σ * (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * m t) - δ * deriv m 1 = 0 := by
    rw [← hv₁_1, ← hv₂_1, ← hf₁_dm (Set.right_mem_Icc.2 zero_le_one)]; dsimp [f₁]
    rw [show w₁ 1 = 0 from l2VolterraAdjFun_one _, neg_zero, zero_sub,
      mul_inv_cancel_left₀ hδ.ne']; ring
  obtain ⟨hs1, hs2⟩ := quadMode_bc_matrix_system hδ A₀ B₀
  rw [volterraQuadDet_apply]
  exact det_eq_zero_of_nontrivial_kernel hAB_ne (hs1.symm.trans hbc1) (hs2.symm.trans hbc2)

private lemma exists_nontrivial_kernel_of_det_eq_zero {M₁₁ M₁₂ M₂₁ M₂₂ : ℝ}
    (hdet : M₁₁ * M₂₂ - M₁₂ * M₂₁ = 0) :
    ∃ A₀ B₀ : ℝ, (A₀ ≠ 0 ∨ B₀ ≠ 0) ∧ M₁₁ * A₀ + M₁₂ * B₀ = 0 ∧ M₂₁ * A₀ + M₂₂ * B₀ = 0 := by
  by_cases h1 : M₁₁ = 0 ∧ M₁₂ = 0
  · by_cases h2 : M₂₁ = 0 ∧ M₂₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1], by simp [h2.1]⟩
    · refine ⟨-M₂₂, M₂₁, ?_, by simp [h1.1, h1.2], by ring⟩
      exact (not_and_or.1 h2).elim Or.inr (fun h22 ↦ Or.inl (neg_ne_zero.mpr h22))
  · refine ⟨-M₁₂, M₁₁, ?_, by ring, ?_⟩
    · exact (not_and_or.1 h1).elim Or.inr (fun h12 ↦ Or.inl (neg_ne_zero.mpr h12))
    · calc M₂₁ * (-M₁₂) + M₂₂ * M₁₁ = M₁₁ * M₂₂ - M₁₂ * M₂₁ := by ring
        _ = 0 := hdet

private lemma volterraQuadDet_eq_zero_imp (σ τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    volterraQuadDet σ τ δ = 0 →
      Module.End.eigenspace
          ((((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
              τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)).adjoint ∘L
            ((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
              τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure))) :
            Module.End ℝ (Lp ℝ 2 unitIccMeasure))
          (τ ^ 2 + δ) ≠ ⊥ := by
  intro hdet
  rw [volterraQuadDet_apply] at hdet
  obtain ⟨A₀, B₀, hAB_ne, hsys1, hsys2⟩ := exists_nontrivial_kernel_of_det_eq_zero hdet
  let f : ℝ → ℝ := quadMode σ τ δ A₀ B₀
  have hm_sol : ODE.IsBiquadraticODESol ((σ ^ 2 - 2 * τ) / δ) (-1 / δ) f :=
    isBiquadraticODESol_quadMode hδ A₀ B₀
  obtain ⟨hf_cd, hf_ode⟩ := ODE.isBiquadraticODESol_iff.1 hm_sol
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := hf_cd.continuous.continuousOn
  have hm_mem : MemLp f 2 unitIccMeasure := memLp_unitIcc_of_continuousOn hf_cont
  let u : Lp ℝ 2 unitIccMeasure := hm_mem.toLp f
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hae : f =ᵐ[unitIccMeasure] (0 : ℝ → ℝ) := by
      filter_upwards [hm_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 unitIccMeasure] with x hx1 hx2
      rw [← hx1, show hm_mem.toLp f = u from rfl, hu0, hx2]
    have heqOn := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hae hf_cont
      continuousOn_const
    have hev : f =ᶠ[𝓝 (1 / 2 : ℝ)] 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun t ht ↦
        heqOn (Set.Ioo_subset_Icc_self ht)
    have hf_glob : f = 0 :=
      ODE.eq_of_isBiquadraticODESol hm_sol
        (ODE.isBiquadraticODESol_iff.2 ⟨contDiff_const, fun x ↦ by simp⟩) (x₀ := 1 / 2)
        hev.eq_of_nhds (by simpa using hev.deriv_eq)
        (by simpa using hev.iteratedDeriv_eq 2) (by simpa using hev.iteratedDeriv_eq 3)
    have hcoeff := (ODE.biquadraticMode_eq_zero_iff (volterraQuadHyperbolicFreq_pos hδ).ne'
      (volterraQuadTrigFreq_pos hδ).ne').mp hf_glob
    have hω₁_ne : volterraQuadHyperbolicFreq σ τ δ ≠ 0 := (volterraQuadHyperbolicFreq_pos hδ).ne'
    rcases hAB_ne with hA | hB
    · exact hA ((mul_eq_zero.mp hcoeff.1).resolve_right (pow_ne_zero 2 hω₁_ne))
    · exact hB ((mul_eq_zero.mp hcoeff.2.1).resolve_right hω₁_ne)
  obtain ⟨hbc3, hbc4⟩ := quadMode_bc3_bc4 hδ A₀ B₀
  obtain ⟨hs1, hs2⟩ := quadMode_bc_matrix_system hδ A₀ B₀
  have hbc1 : σ * τ * (∫ t in (0 : ℝ)..(1 : ℝ), f t) +
      τ * (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * f t) - δ * f 1 = 0 := hs1.trans hsys1
  have hbc2 : (τ - σ ^ 2) * (∫ t in (0 : ℝ)..(1 : ℝ), f t) -
      σ * (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * f t) - δ * deriv f 1 = 0 := hs2.trans hsys2
  let v₁ : ℝ → ℝ := l2VolterraFun f
  let v₂ : ℝ → ℝ := l2VolterraFun v₁
  have hv₁_cont : ContinuousOn v₁ (Set.Icc 0 1) := continuousOn_l2VolterraFun hf_cont
  have hv₂_cont : ContinuousOn v₂ (Set.Icc 0 1) := continuousOn_l2VolterraFun hv₁_cont
  let φ₁ : ℝ → ℝ := fun x ↦ v₁ x + (2 * τ - σ ^ 2) * deriv f x - δ * iteratedDeriv 3 f x
  have hφ₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ₁ x = 0 :=
    eq_zero_on_Icc_of_hasDerivWithinAt_zero (fun x hx ↦ by
      have hode := hf_ode x; rw [smul_eq_mul, smul_eq_mul] at hode; field_simp [hδ.ne'] at hode
      convert ((hasDerivWithinAt_l2VolterraFun hf_cont hx).fun_add
        ((contDiff_four_derivs hf_cd x).2.1.hasDerivWithinAt.const_mul (2 * τ - σ ^ 2))).fun_sub
        ((contDiff_four_derivs hf_cd x).2.2.2.hasDerivWithinAt.const_mul δ) using 1
      linear_combination hode) ⟨le_rfl, zero_le_one⟩ (by
        dsimp [φ₁]; rw [show v₁ 0 = 0 from l2VolterraFun_zero f, zero_add, hbc4, sub_self])
  let φ₂ : ℝ → ℝ := fun x ↦ v₂ x + (2 * τ - σ ^ 2) * f x - δ * iteratedDeriv 2 f x
  have hφ₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ₂ x = 0 :=
    eq_zero_on_Icc_of_hasDerivWithinAt_zero (fun x hx ↦ by
      convert ((hasDerivWithinAt_l2VolterraFun hv₁_cont hx).fun_add
        ((contDiff_four_derivs hf_cd x).1.hasDerivWithinAt.const_mul (2 * τ - σ ^ 2))).fun_sub
        ((contDiff_four_derivs hf_cd x).2.2.1.hasDerivWithinAt.const_mul δ) using 1
      exact (hφ₁ x hx).symm) ⟨le_rfl, zero_le_one⟩ (by
        dsimp [φ₂]; rw [show v₂ 0 = 0 from l2VolterraFun_zero v₁, zero_add, hbc3, sub_self])
  let h : ℝ → ℝ := fun x ↦ v₂ x + σ * v₁ x + τ * f x
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (hv₂_cont.add (continuousOn_const.mul hv₁_cont)).add (continuousOn_const.mul hf_cont)
  let w₁ : ℝ → ℝ := l2VolterraAdjFun h
  let w₂ : ℝ → ℝ := l2VolterraAdjFun w₁
  have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 1) := continuousOn_l2VolterraAdjFun hh_cont
  have hv₁_1 : v₁ 1 = ∫ t in (0 : ℝ)..(1 : ℝ), f t := l2VolterraFun_apply f 1
  have hv₂_1 : v₂ 1 = ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * f t :=
    l2VolterraFun_l2VolterraFun_eq hf_cont (Set.right_mem_Icc.2 zero_le_one)
  let φ₃ : ℝ → ℝ := fun x ↦ -w₁ x - σ * v₂ x + (τ - σ ^ 2) * v₁ x - δ * deriv f x
  have hφ₃ : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ₃ x = 0 :=
    eq_zero_on_Icc_of_hasDerivWithinAt_zero (fun x hx ↦ by
      convert (((hasDerivWithinAt_l2VolterraAdjFun hh_cont hx).fun_neg.fun_sub
        ((hasDerivWithinAt_l2VolterraFun hv₁_cont hx).const_mul σ)).fun_add
        ((hasDerivWithinAt_l2VolterraFun hf_cont hx).const_mul (τ - σ ^ 2))).fun_sub
        ((contDiff_four_derivs hf_cd x).2.1.hasDerivWithinAt.const_mul δ) using 1
      have h2 := hφ₂ x hx; dsimp [φ₂] at h2; dsimp [h]; linear_combination -h2)
      ⟨zero_le_one, le_rfl⟩ (by
        dsimp [φ₃]; rw [show w₁ 1 = 0 from l2VolterraAdjFun_one h, hv₁_1, hv₂_1]
        linear_combination hbc2)
  let φ₄ : ℝ → ℝ := fun x ↦ w₂ x + σ * w₁ x + τ * v₂ x + σ * τ * v₁ x - δ * f x
  have hφ₄ : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ₄ x = 0 :=
    eq_zero_on_Icc_of_hasDerivWithinAt_zero (fun x hx ↦ by
      convert ((((hasDerivWithinAt_l2VolterraAdjFun hw₁_cont hx).fun_add
        ((hasDerivWithinAt_l2VolterraAdjFun hh_cont hx).const_mul σ)).fun_add
        ((hasDerivWithinAt_l2VolterraFun hv₁_cont hx).const_mul τ)).fun_add
        ((hasDerivWithinAt_l2VolterraFun hf_cont hx).const_mul (σ * τ))).fun_sub
        ((contDiff_four_derivs hf_cd x).1.hasDerivWithinAt.const_mul δ) using 1
      have h3 := hφ₃ x hx; dsimp [φ₃] at h3; dsimp [h]; linear_combination -h3)
      ⟨zero_le_one, le_rfl⟩ (by
        dsimp [φ₄]
        rw [show w₂ 1 = 0 from l2VolterraAdjFun_one w₁, show w₁ 1 = 0 from l2VolterraAdjFun_one h,
          hv₁_1, hv₂_1]
        linear_combination hbc1)
  have hVu_eq : volterraL2CLM ℝ u = (memLp_unitIcc_of_continuousOn hv₁_cont).toLp v₁ :=
    volterraL2CLM_toLp_eq hf_cont
  have hV2u_eq : volterraL2CLM ℝ (volterraL2CLM ℝ u) =
      (memLp_unitIcc_of_continuousOn hv₂_cont).toLp v₂ := hVu_eq ▸ volterraL2CLM_toLp_eq hv₁_cont
  let V := volterraL2CLM ℝ
  let P := V ^ 2 + σ • V + τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
  have hVu_ae : (V u : ℝ → ℝ) =ᵐ[unitIccMeasure] v₁ :=
    hVu_eq ▸ (memLp_unitIcc_of_continuousOn hv₁_cont).coeFn_toLp
  have hV2u_ae : (V (V u) : ℝ → ℝ) =ᵐ[unitIccMeasure] v₂ :=
    hV2u_eq ▸ (memLp_unitIcc_of_continuousOn hv₂_cont).coeFn_toLp
  have hu_ae : (u : ℝ → ℝ) =ᵐ[unitIccMeasure] f := hm_mem.coeFn_toLp
  have hWy_ae : (V.adjoint (P u) : ℝ → ℝ) =ᵐ[unitIccMeasure] w₁ :=
    volterraL2CLMAdj_apply_ae_eq_fun (P u) (quad_poly_apply_ae σ τ u hu_ae hVu_ae hV2u_ae)
  have hW2y_ae : (V.adjoint (V.adjoint (P u)) : ℝ → ℝ) =ᵐ[unitIccMeasure] w₂ :=
    volterraL2CLMAdj_apply_ae_eq_fun (V.adjoint (P u)) hWy_ae
  have hAu_ae : ((P.adjoint ∘L P) u : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun x ↦ w₂ x + σ * w₁ x + τ * v₂ x + σ * τ * v₁ x + τ ^ 2 * f x := by
    rw [quad_operator_adjoint_apply]
    exact lp_add_ae (lp_add_ae (lp_add_ae (lp_add_ae hW2y_ae (lp_smul_ae σ hWy_ae))
      (lp_smul_ae τ hV2u_ae)) (lp_smul_ae (σ * τ) hVu_ae)) (lp_smul_ae (τ ^ 2) hu_ae)
  have hAu_eig : (P.adjoint ∘L P) u = (τ ^ 2 + δ) • u := by
    refine Lp.ext ?_
    filter_upwards [hAu_ae, lp_smul_ae (τ ^ 2 + δ) hu_ae,
      ae_restrict_mem measurableSet_Icc] with x hlhs hrhs hx_icc
    rw [hlhs, hrhs]
    have h4 := hφ₄ x hx_icc; dsimp [φ₄] at h4; linear_combination h4
  intro hbot
  have hmem : u ∈ Module.End.eigenspace (P.adjoint ∘L P : Module.End ℝ (Lp ℝ 2 unitIccMeasure))
      (τ ^ 2 + δ) := Module.End.mem_eigenspace_iff.2 hAu_eig
  rw [hbot, Submodule.mem_bot] at hmem; exact hu_ne hmem

/-- **Exact eigenspace-to-determinant equivalence**: for all $\sigma, \tau \in \mathbb{R}$ and
$\delta > 0$, $\tau^2 + \delta$ is an eigenvalue of
$(V_{\mathbb{R}}^2 + \sigma V_{\mathbb{R}} + \tau I)^*
(V_{\mathbb{R}}^2 + \sigma V_{\mathbb{R}} + \tau I)$ on $L^2([0, 1]; \mathbb{R})$ if and only if
`volterraQuadDet σ τ δ = 0`. -/
theorem eigenspace_volterraQuad_ne_bot_iff (σ τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Module.End.eigenspace
        ((((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
            τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)).adjoint ∘L
          ((volterraL2CLM ℝ) ^ 2 + σ • volterraL2CLM ℝ +
            τ • (1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure))) :
          Module.End ℝ (Lp ℝ 2 unitIccMeasure))
        (τ ^ 2 + δ) ≠ ⊥ ↔
      volterraQuadDet σ τ δ = 0 :=
  ⟨eigenspace_volterraQuad_ne_bot_imp σ τ hδ, volterraQuadDet_eq_zero_imp σ τ hδ⟩

end EigenspaceEquivalence

end Papers.arxiv_2206_09947

end
