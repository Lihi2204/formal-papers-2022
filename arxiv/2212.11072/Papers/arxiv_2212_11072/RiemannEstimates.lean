module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.EulerSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Integrating-Factor Bounds and Riemann-Invariant Estimates (`arXiv:2212.11072v2`)

Automatic vacuum separation from the characteristic sound-speed enclosure, uniform positive upper
and lower bounds on the forward and backward integrating factors $A_\pm(\tau, t, x)$, guarded
exterior $L^\infty$ supremum functionals $\Phi_{\pm, x_0}(t)$ and $\Phi(t)$ with slab continuity,
and uniform $x_0$-independent exterior $L^\infty$ estimates for the Riemann invariants $(r, s)$ via
spatial-to-temporal damping conversion and the $L^1$ Grönwall inequality for `arXiv:2212.11072v2`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds`: global sound-speed
  enclosure $c(1)/4 \le c(u) \le 4 c(1)$ upgrades any classical non-vacuum Euler solution to
  `IsSeparatedVacuumEulerSolOn`.
- `Papers.arxiv_2212_11072.dampingFactorBound`,
  `Papers.arxiv_2212_11072.dampingFactorPlus_bounds_on_exteriorDomainPlus`,
  `Papers.arxiv_2212_11072.dampingFactorMinus_bounds_on_exteriorDomainPlus`,
  `Papers.arxiv_2212_11072.dampingFactorPlus_bounds_on_exteriorDomainMinus`,
  `Papers.arxiv_2212_11072.dampingFactorMinus_bounds_on_exteriorDomainMinus`,
  `Papers.arxiv_2212_11072.dampingFactorPlus_bounds_on_exteriorDomain`,
  `Papers.arxiv_2212_11072.dampingFactorMinus_bounds_on_exteriorDomain`,
  `Papers.arxiv_2212_11072.dampingFactorPlus_bounds`,
  `Papers.arxiv_2212_11072.dampingFactorMinus_bounds`: uniform $x_0$-independent bounds
  $C_A^{-1} \le |A_\pm(\tau, t, x)| \le C_A$ in regional and global sound-speed forms.
- `Papers.arxiv_2212_11072.setSupNorm`, `Papers.arxiv_2212_11072.riemannPhiPlus`,
  `Papers.arxiv_2212_11072.riemannPhiMinus`, `Papers.arxiv_2212_11072.riemannPhi`,
  `Papers.arxiv_2212_11072.continuousOn_riemannPhiPlus`,
  `Papers.arxiv_2212_11072.continuousOn_riemannPhiMinus`,
  `Papers.arxiv_2212_11072.continuousOn_riemannPhi`: guarded exterior supremum functionals and
  continuity on $[0, T]$.
- `Papers.arxiv_2212_11072.riemannBoundConst`,
  `Papers.arxiv_2212_11072.riemannPhiPlus_le_on_exteriorDomainPlus`,
  `Papers.arxiv_2212_11072.riemannPhiMinus_le_on_exteriorDomainMinus`,
  `Papers.arxiv_2212_11072.riemannPhi_le_on_exteriorDomain`,
  `Papers.arxiv_2212_11072.riemannPhiPlus_le`, `Papers.arxiv_2212_11072.riemannPhiMinus_le`,
  `Papers.arxiv_2212_11072.riemannPhi_le`: uniform $x_0$-independent exterior Riemann-invariant
  bounds in regional and global sound-speed forms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`), lines
665–668 (`\eqref{bo1}`), 669–695 (Lemma 2.2 `\label{esA}`), 728–733 (`\eqref{fact}`), and
936–1350 (Lemma 2.4 `\label{esP}`).

## Formalization notes

In `v2`, Lemma 2.4 corrected the initial-norm domain in `\eqref{mes}` and the $\tau/4$ ray bounds
in `\eqref{xtau1}`; for $\mu_0 \ge 0$ (`\eqref{A-1}` and `\eqref{b-in}` slips), see
`PerturbedEstimates.lean` and `IdentityCounterexamples.lean`. This module covers the $\mu_0 = 0$
case (`IsSeparatedDampingBound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Vacuum Separation from Sound-Speed Bounds -/

section VacuumSeparationFromSoundSpeed

/-- Pointwise specific-volume lower bound $u \ge 4^{-2/(\gamma + 1)}$ from the sound-speed upper
bound $c(u) \le 4 c(1)$ for $\gamma > 1$ and $u > 0$. -/
theorem u_ge_of_lagrangianSoundSpeed_le {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u)
    (hc : lagrangianSoundSpeed γ u ≤ 4 * lagrangianSoundSpeed γ 1) :
    (4 : ℝ) ^ (-2 / (γ + 1)) ≤ u := by
  have hγp : 0 < γ + 1 := by linarith
  have hexp : -2 / (γ + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hγp.le
  rw [lagrangianSoundSpeed_one, mul_one, lagrangianSoundSpeed_def] at hc
  have hc_pos : 0 < u ^ (-(γ + 1) / 2) := Real.rpow_pos_of_pos hu _
  calc (4 : ℝ) ^ (-2 / (γ + 1))
    _ ≤ (u ^ (-(γ + 1) / 2)) ^ (-2 / (γ + 1)) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc hexp
    _ = u := by
        rw [← Real.rpow_mul hu.le,
          show -(γ + 1) / 2 * (-2 / (γ + 1)) = 1 by field_simp [hγp.ne'], Real.rpow_one]

/-- Pointwise specific-volume upper bound $u \le 4^{2/(\gamma + 1)}$ from the sound-speed lower
bound $c(1)/4 \le c(u)$ for $\gamma > 1$ and $u > 0$. -/
theorem u_le_of_lagrangianSoundSpeed_ge {γ u : ℝ} (hγ : 1 < γ) (hu : 0 < u)
    (hc : lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ u) :
    u ≤ (4 : ℝ) ^ (2 / (γ + 1)) := by
  have hγp : 0 < γ + 1 := by linarith
  have hexp : -2 / (γ + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hγp.le
  rw [lagrangianSoundSpeed_one, lagrangianSoundSpeed_def] at hc
  calc u
    _ = (u ^ (-(γ + 1) / 2)) ^ (-2 / (γ + 1)) := by
        rw [← Real.rpow_mul hu.le,
          show -(γ + 1) / 2 * (-2 / (γ + 1)) = 1 by field_simp [hγp.ne'], Real.rpow_one]
    _ ≤ (1 / 4 : ℝ) ^ (-2 / (γ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hc hexp
    _ = (4 : ℝ) ^ (2 / (γ + 1)) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring

/-- Any classical $C^1_b$ non-vacuum Euler solution (`IsClassicalEulerDampedSolOn`, $\gamma > 1$)
satisfying $c(1)/4 \le c(u(t, x)) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$ is automatically
uniformly separated from vacuum (`IsSeparatedVacuumEulerSolOn`) with lower bound
$\delta_1 = 4^{-2/(\gamma + 1)} > 0$. -/
theorem isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u t x) ∧
        lagrangianSoundSpeed γ (u t x) ≤ 4 * lagrangianSoundSpeed γ 1) :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v := by
  rw [isSeparatedVacuumEulerSolOn_iff]
  exact ⟨hsol, (4 : ℝ) ^ (-2 / (γ + 1)), Real.rpow_pos_of_pos (by norm_num) _,
    fun t ht x ↦ u_ge_of_lagrangianSoundSpeed_le hγ (hsol.u_pos ht x) (hbo1 t ht x).2⟩

end VacuumSeparationFromSoundSpeed

/-! ### 2. Uniform Positive Bounds on Characteristic Integrating Factors -/

section DampingFactorBounds

/-- Explicit $x_0$-independent positive bound
$C_A(\gamma, C_a) = \exp\bigl((1 + 4 / c(1)) C_a / 2\bigr)$ controlling the characteristic
integrating factors $A_\pm(\tau, t, x)$. -/
def dampingFactorBound (γ Ca : ℝ) : ℝ :=
  Real.exp ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2)

/-- Defining equation for `dampingFactorBound`. -/
theorem dampingFactorBound_def (γ Ca : ℝ) :
    dampingFactorBound γ Ca = Real.exp ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2) := by rfl

/-- Strict positivity of `dampingFactorBound γ Ca`. -/
theorem dampingFactorBound_pos (γ Ca : ℝ) : 0 < dampingFactorBound γ Ca :=
  Real.exp_pos _

/-- Lower bound $1 \le \mathrm{dampingFactorBound}\,\gamma\,C_a$ whenever $C_a \ge 0$. -/
theorem one_le_dampingFactorBound (γ : ℝ) {Ca : ℝ} (hCa : 0 ≤ Ca) :
    1 ≤ dampingFactorBound γ Ca := by
  rw [dampingFactorBound_def]
  have hc : 0 ≤ 1 + 4 / lagrangianSoundSpeed γ 1 :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) (lagrangianSoundSpeed_pos one_pos).le)
  exact Real.one_le_exp (div_nonneg (mul_nonneg hc hCa) two_pos.le)

private lemma charCurvePlus_le_of_le {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T t τ₁ τ₂ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂T : τ₂ ≤ T) (x : ℝ) :
    charCurvePlus γ u t x τ₁ ≤ charCurvePlus γ u t x τ₂ := by
  rw [← charCurvePlus_comp hsol ht ⟨hτ₁0.trans hτ₁₂, hτ₂T⟩ ⟨hτ₁0, hτ₁₂.trans hτ₂T⟩ x]
  exact charCurvePlus_le_self_of_le hsol hτ₁0 hτ₁₂ hτ₂T _

private lemma charCurveMinus_le_of_le {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T t τ₁ τ₂ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂T : τ₂ ≤ T) (x : ℝ) :
    charCurveMinus γ u t x τ₂ ≤ charCurveMinus γ u t x τ₁ := by
  rw [← charCurveMinus_comp hsol ht ⟨hτ₁0.trans hτ₁₂, hτ₂T⟩ ⟨hτ₁0, hτ₁₂.trans hτ₂T⟩ x]
  exact self_le_charCurveMinus_of_le hsol hτ₁0 hτ₁₂ hτ₂T _

private lemma integral_a₂_curve_le_of_ftc {γ Ca τ : ℝ} {a₂ Φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ha₂_cont : Continuous a₂) (ha₂_nn : ∀ x : ℝ, 0 ≤ a₂ x) (hτ0 : 0 ≤ τ)
    (hΦ_cont : ContinuousOn Φ (Icc 0 τ))
    (hc_cont : ContinuousOn (fun σ ↦ lagrangianSoundSpeed γ (u σ (Φ σ))) (Icc 0 τ))
    (hc : ∀ σ ∈ Icc 0 τ, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (Φ σ)))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 τ))
    (hderiv : ∀ σ ∈ Ioo 0 τ, HasDerivAt F (a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ))) σ)
    (hspace_le : F τ - F 0 ≤ Ca) :
    (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca := by
  have hf_cont : ContinuousOn (fun σ ↦ a₂ (Φ σ)) (Icc 0 τ) := ha₂_cont.comp_continuousOn hΦ_cont
  have hg_cont := hf_cont.mul hc_cont
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hτ0 hF_cont hderiv
    (hg_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
  have hmono : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤
      ∫ σ in (0 : ℝ)..τ, a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτ0
      ((hf_cont.const_mul _).mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
      (hg_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
      fun σ hσ ↦ by have h1 := hc σ hσ; have h2 := ha₂_nn (Φ σ); nlinarith
  have hc1_pos : 0 < lagrangianSoundSpeed γ 1 := lagrangianSoundSpeed_pos one_pos
  have hle : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤ Ca :=
    hmono.trans (hftc.le.trans hspace_le)
  calc (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ))
    _ = 4 / lagrangianSoundSpeed γ 1 *
          (lagrangianSoundSpeed γ 1 / 4 * ∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) := by
        field_simp [hc1_pos.ne']
    _ ≤ 4 / lagrangianSoundSpeed γ 1 * Ca :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (by norm_num) hc1_pos.le)

private lemma integral_a₂_charCurvePlus_le_of_soundSpeed_ge {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T τ t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T)
    (hc : ∀ σ ∈ Icc 0 τ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (charCurvePlus γ u t x σ))) :
    (∫ σ in (0 : ℝ)..τ, a₂ (charCurvePlus γ u t x σ)) ≤
      4 / lagrangianSoundSpeed γ 1 * Ca := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  let Φ : ℝ → ℝ := charCurvePlus γ u t x
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hτT : τ ≤ T := hτt.trans htT
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have ha₂_cont : Continuous a₂ := ha.boundedC1Real.contDiff.continuous
  have hA₂_deriv : ∀ y : ℝ, HasDerivAt A₂ (a₂ y) y :=
    fun y ↦ (ha₂_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hA₂_cont : Continuous A₂ :=
    (show Differentiable ℝ A₂ from fun y ↦ (hA₂_deriv y).differentiableAt).continuous
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ) := (continuousOn_charCurvePlus hsol ht x).mono hsub
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ha₂_cont.intervalIntegrable (μ := volume) 0 (Φ 0))
    (ha₂_cont.intervalIntegrable (μ := volume) (Φ 0) (Φ τ))
  refine integral_a₂_curve_le_of_ftc ha₂_cont ha.a₂_nonneg hτ0 hΦ_cont
    ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      (hu_cont.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos (hsub hσ) (Φ σ)) hc (hA₂_cont.comp_continuousOn hΦ_cont)
    (fun σ hσ ↦ (hA₂_deriv (Φ σ)).comp σ
      ((hasDerivWithinAt_charCurvePlus hsol ht (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le hτT⟩)
        x).hasDerivAt (Icc_mem_nhds hσ.1 (hσ.2.trans_le hτT)))) ?_
  have hdiff_eq : A₂ (Φ τ) - A₂ (Φ 0) = ∫ ξ in (Φ 0)..(Φ τ), a₂ ξ := by
    dsimp only [A₂] at hadj ⊢; linarith
  change A₂ (Φ τ) - A₂ (Φ 0) ≤ Ca
  rw [hdiff_eq]
  exact ha.intervalIntegral_space_le (charCurvePlus_le_of_le hsol ht le_rfl hτ0 hτT x)

private lemma integral_a₂_charCurveMinus_le_of_soundSpeed_ge {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T τ t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T)
    (hc : ∀ σ ∈ Icc 0 τ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (charCurveMinus γ u t x σ))) :
    (∫ σ in (0 : ℝ)..τ, a₂ (charCurveMinus γ u t x σ)) ≤
      4 / lagrangianSoundSpeed γ 1 * Ca := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  let Ψ : ℝ → ℝ := charCurveMinus γ u t x
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hτT : τ ≤ T := hτt.trans htT
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have ha₂_cont : Continuous a₂ := ha.boundedC1Real.contDiff.continuous
  have hA₂_deriv : ∀ y : ℝ, HasDerivAt A₂ (a₂ y) y :=
    fun y ↦ (ha₂_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hA₂_cont : Continuous A₂ :=
    (show Differentiable ℝ A₂ from fun y ↦ (hA₂_deriv y).differentiableAt).continuous
  have hΨ_cont : ContinuousOn Ψ (Icc 0 τ) := (continuousOn_charCurveMinus hsol ht x).mono hsub
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ha₂_cont.intervalIntegrable (μ := volume) 0 (Ψ τ))
    (ha₂_cont.intervalIntegrable (μ := volume) (Ψ τ) (Ψ 0))
  refine integral_a₂_curve_le_of_ftc ha₂_cont ha.a₂_nonneg hτ0 hΨ_cont
    ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      (hu_cont.comp (continuousOn_id.prodMk hΨ_cont) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos (hsub hσ) (Ψ σ)) hc (hA₂_cont.comp_continuousOn hΨ_cont).neg
    (fun σ hσ ↦ (((hA₂_deriv (Ψ σ)).comp σ
      ((hasDerivWithinAt_charCurveMinus hsol ht (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le hτT⟩)
        x).hasDerivAt (Icc_mem_nhds hσ.1 (hσ.2.trans_le hτT)))).neg).congr_deriv
      (by dsimp only [Ψ, id_eq]; ring)) ?_
  have hdiff_eq : -A₂ (Ψ τ) - -A₂ (Ψ 0) = ∫ ξ in (Ψ τ)..(Ψ 0), a₂ ξ := by
    dsimp only [A₂] at hadj ⊢; linarith
  change -A₂ (Ψ τ) - -A₂ (Ψ 0) ≤ Ca
  rw [hdiff_eq]
  exact ha.intervalIntegral_space_le (charCurveMinus_le_of_le hsol ht le_rfl hτ0 hτT x)

private lemma exp_half_integral_bounds_of_space_integral_le {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {Φ : ℝ → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hΦ_cont : ContinuousOn Φ (Icc 0 τ))
    (hspace : (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |Real.exp (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2)| ∧
      |Real.exp (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2)| ≤ dampingFactorBound γ Ca := by
  have ha_cont : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ) :=
    (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  have ha₁_cont : ContinuousOn a₁ (Icc 0 τ) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.mono Icc_subset_Ici_self
  have ha₂_cont : ContinuousOn (fun σ ↦ a₂ (Φ σ)) (Icc 0 τ) :=
    ha.boundedC1Real.contDiff.continuous.comp_continuousOn hΦ_cont
  have hb_cont : ContinuousOn (fun σ ↦ a σ (Φ σ) / 2) (Icc 0 τ) :=
    (ha_cont.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩).div_const 2
  have hmaj_cont : ContinuousOn (fun σ ↦ (a₁ σ + a₂ (Φ σ)) / 2) (Icc 0 τ) :=
    (ha₁_cont.add ha₂_cont).div_const 2
  have habs_int : |∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2| ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2 := by
    calc |∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2|
      _ ≤ ∫ σ in (0 : ℝ)..τ, |a σ (Φ σ) / 2| :=
          intervalIntegral.abs_integral_le_integral_abs hτ0
      _ ≤ ∫ σ in (0 : ℝ)..τ, (a₁ σ + a₂ (Φ σ)) / 2 := by
          refine intervalIntegral.integral_mono_on hτ0
            (hb_cont.abs.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
            (hmaj_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable fun σ hσ ↦ ?_
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          have hpt := ha.pointwise_bound hσ.1 (Φ σ)
          have h1 := abs_nonneg (deriv (fun y ↦ a σ y) (Φ σ))
          have h2 := abs_nonneg (derivWithin (fun r ↦ a r (Φ σ)) (Ici 0) σ)
          linarith
      _ = ((∫ σ in (0 : ℝ)..τ, a₁ σ) + ∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) / 2 := by
          simp_rw [div_eq_mul_inv]
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_add
              (ha₁_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
              (ha₂_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable]
      _ ≤ (Ca + 4 / lagrangianSoundSpeed γ 1 * Ca) / 2 := by
          linarith [ha.intervalIntegral_time_le hτ0]
      _ = (1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2 := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_int
  rw [abs_of_pos (Real.exp_pos _), dampingFactorBound_def, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

/-- Regional uniform bounds on `dampingFactorPlus` over `exteriorDomainPlus`: assuming
`IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on $\Omega_{+, x_0}(\sigma)$, one
has $C_A^{-1} \le |A_+(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega_{+, x_0}(t)$. -/
theorem dampingFactorPlus_bounds_on_exteriorDomainPlus {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorPlus γ a u τ t x| ∧
      |dampingFactorPlus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  rw [dampingFactorPlus_def]
  exact exp_half_integral_bounds_of_space_integral_le ha hτ0
    ((continuousOn_charCurvePlus hsol ⟨hτ0.trans hτt, htT⟩ x).mono
      (Icc_subset_Icc_right (hτt.trans htT)))
    (integral_a₂_charCurvePlus_le_of_soundSpeed_ge ha hsol hτ0 hτt htT fun σ hσ ↦
      hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
        (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx))

/-- Regional uniform bounds on `dampingFactorMinus` over `exteriorDomainPlus`: assuming
`IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on $\Omega_{+, x_0}(\sigma)$, one
has $C_A^{-1} \le |A_-(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega_{+, x_0}(t)$. -/
theorem dampingFactorMinus_bounds_on_exteriorDomainPlus {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorMinus γ a u τ t x| ∧
      |dampingFactorMinus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  rw [dampingFactorMinus_def]
  exact exp_half_integral_bounds_of_space_integral_le ha hτ0
    ((continuousOn_charCurveMinus hsol ⟨hτ0.trans hτt, htT⟩ x).mono
      (Icc_subset_Icc_right (hτt.trans htT)))
    (integral_a₂_charCurveMinus_le_of_soundSpeed_ge ha hsol hτ0 hτt htT fun σ hσ ↦
      hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
        (charCurveMinus_mem_exteriorDomainPlus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx))

/-- Regional uniform bounds on `dampingFactorPlus` over `exteriorDomainMinus`: assuming
`IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on $\Omega_{-, x_0}(\sigma)$, one
has $C_A^{-1} \le |A_+(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega_{-, x_0}(t)$. -/
theorem dampingFactorPlus_bounds_on_exteriorDomainMinus {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorPlus γ a u τ t x| ∧
      |dampingFactorPlus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  rw [dampingFactorPlus_def]
  exact exp_half_integral_bounds_of_space_integral_le ha hτ0
    ((continuousOn_charCurvePlus hsol ⟨hτ0.trans hτt, htT⟩ x).mono
      (Icc_subset_Icc_right (hτt.trans htT)))
    (integral_a₂_charCurvePlus_le_of_soundSpeed_ge ha hsol hτ0 hτt htT fun σ hσ ↦
      hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
        (charCurvePlus_mem_exteriorDomainMinus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx))

/-- Regional uniform bounds on `dampingFactorMinus` over `exteriorDomainMinus`: assuming
`IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on $\Omega_{-, x_0}(\sigma)$, one
has $C_A^{-1} \le |A_-(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega_{-, x_0}(t)$. -/
theorem dampingFactorMinus_bounds_on_exteriorDomainMinus {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorMinus γ a u τ t x| ∧
      |dampingFactorMinus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  rw [dampingFactorMinus_def]
  exact exp_half_integral_bounds_of_space_integral_le ha hτ0
    ((continuousOn_charCurveMinus hsol ⟨hτ0.trans hτt, htT⟩ x).mono
      (Icc_subset_Icc_right (hτt.trans htT)))
    (integral_a₂_charCurveMinus_le_of_soundSpeed_ge ha hsol hτ0 hτt htT fun σ hσ ↦
      hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
        (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx))

/-- Regional uniform bounds on `dampingFactorPlus` over the two-sided exterior domain
`exteriorDomain`: assuming `IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on
$\Omega(\sigma)$, one has $C_A^{-1} \le |A_+(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega(t)$. -/
theorem dampingFactorPlus_bounds_on_exteriorDomain {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomain γ u σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomain γ u t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorPlus γ a u τ t x| ∧
      |dampingFactorPlus γ a u τ t x| ≤ dampingFactorBound γ Ca :=
  (mem_exteriorDomain_iff.mp hx).elim
    (fun h ↦ dampingFactorPlus_bounds_on_exteriorDomainPlus ha hsol
      (fun σ hσ y hy ↦ hc_lo σ hσ y
        (mem_exteriorDomain_iff.mpr (Or.inl (mem_exteriorDomainPlus_iff.mp hy))))
      hτ0 hτt htT (mem_exteriorDomainPlus_iff.mpr h))
    (fun h ↦ dampingFactorPlus_bounds_on_exteriorDomainMinus ha hsol
      (fun σ hσ y hy ↦ hc_lo σ hσ y
        (mem_exteriorDomain_iff.mpr (Or.inr (mem_exteriorDomainMinus_iff.mp hy))))
      hτ0 hτt htT (mem_exteriorDomainMinus_iff.mpr h))

/-- Regional uniform bounds on `dampingFactorMinus` over the two-sided exterior domain
`exteriorDomain`: assuming `IsSeparatedVacuumEulerSolOn` and $c(1)/4 \le c(u(\sigma, y))$ on
$\Omega(\sigma)$, one has $C_A^{-1} \le |A_-(\tau, t, x)| \le C_A$ for $0 \le \tau \le t \le T$ and
$x \in \Omega(t)$. -/
theorem dampingFactorMinus_bounds_on_exteriorDomain {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomain γ u σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomain γ u t) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorMinus γ a u τ t x| ∧
      |dampingFactorMinus γ a u τ t x| ≤ dampingFactorBound γ Ca :=
  (mem_exteriorDomain_iff.mp hx).elim
    (fun h ↦ dampingFactorMinus_bounds_on_exteriorDomainPlus ha hsol
      (fun σ hσ y hy ↦ hc_lo σ hσ y
        (mem_exteriorDomain_iff.mpr (Or.inl (mem_exteriorDomainPlus_iff.mp hy))))
      hτ0 hτt htT (mem_exteriorDomainPlus_iff.mpr h))
    (fun h ↦ dampingFactorMinus_bounds_on_exteriorDomainMinus ha hsol
      (fun σ hσ y hy ↦ hc_lo σ hσ y
        (mem_exteriorDomain_iff.mpr (Or.inr (mem_exteriorDomainMinus_iff.mp hy))))
      hτ0 hτt htT (mem_exteriorDomainMinus_iff.mpr h))

/-- Uniform positive bounds on `dampingFactorPlus` for any classical $C^1_b$ Euler solution
($\gamma > 1$) satisfying $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$: for all
$0 \le \tau \le t \le T$ and $x \in \mathbb{R}$ (in particular $x \in \Omega(t)$ or
$x \in \Omega_{\pm, x_0}(t)$), $C_A^{-1} \le |A_+(\tau, t, x)| \le C_A$ with $C_A$ independent of
$x_0$. -/
theorem dampingFactorPlus_bounds {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorPlus γ a u τ t x| ∧
      |dampingFactorPlus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  have hsep := isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hx_mem : x ∈ exteriorDomainPlus γ u (charCurvePlus γ u t x 0) t := by
    rw [mem_exteriorDomainPlus_iff, charCurvePlus_comp hsep ht ⟨le_rfl, hsol.nonneg⟩ ht x,
      charCurvePlus_self γ u ht.1 x]
  exact dampingFactorPlus_bounds_on_exteriorDomainPlus ha hsep
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) hτ0 hτt htT hx_mem

/-- Uniform positive bounds on `dampingFactorMinus` for any classical $C^1_b$ Euler solution
($\gamma > 1$) satisfying $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$: for all
$0 \le \tau \le t \le T$ and $x \in \mathbb{R}$ (in particular $x \in \Omega(t)$ or
$x \in \Omega_{\pm, x_0}(t)$), $C_A^{-1} \le |A_-(\tau, t, x)| \le C_A$ with $C_A$ independent of
$x_0$. -/
theorem dampingFactorMinus_bounds {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorMinus γ a u τ t x| ∧
      |dampingFactorMinus γ a u τ t x| ≤ dampingFactorBound γ Ca := by
  have hsep := isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hx_mem : x ∈ exteriorDomainPlus γ u (charCurvePlus γ u t x 0) t := by
    rw [mem_exteriorDomainPlus_iff, charCurvePlus_comp hsep ht ⟨le_rfl, hsol.nonneg⟩ ht x,
      charCurvePlus_self γ u ht.1 x]
  exact dampingFactorMinus_bounds_on_exteriorDomainPlus ha hsep
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) hτ0 hτt htT hx_mem

end DampingFactorBounds

/-! ### 3. Guarded Exterior Supremum Functionals and Slab Continuity -/

section ExteriorSupremumFunctionals

/-- Uniform supremum seminorm $\|f\|_{L^\infty(S)} = \sup_{x \in S} |f(x)|$ over a spatial subset
$S \subseteq \mathbb{R}$. -/
def setSupNorm (S : Set ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' S)

/-- Defining equation for `setSupNorm`. -/
theorem setSupNorm_def (S : Set ℝ) (f : ℝ → ℝ) :
    setSupNorm S f = sSup ((fun x ↦ |f x|) '' S) := by rfl

/-- Nonnegativity of `setSupNorm S f`. -/
theorem setSupNorm_nonneg (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ setSupNorm S f := by
  rw [setSupNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (f x))

/-- `BddAbove` certificate for $\{|f(x)| : x \in S\}$ from a pointwise bound on $S$. -/
theorem bddAbove_abs_image_of_forall_le {S : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ S, |f x| ≤ M) : BddAbove ((fun x ↦ |f x|) '' S) :=
  ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩

/-- Pointwise bound $|f(x)| \le \mathrm{setSupNorm}\,S\,f$ for $x \in S$ when
$\{|f(y)| : y \in S\}$ is bounded above. -/
theorem abs_le_setSupNorm {S : Set ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' S)) {x : ℝ} (hx : x ∈ S) :
    |f x| ≤ setSupNorm S f := by
  rw [setSupNorm_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Least-upper-bound bound $\mathrm{setSupNorm}\,S\,f \le M$ when $S$ is nonempty and
$|f(x)| \le M$ for all $x \in S$. -/
theorem setSupNorm_le_of_forall_le {S : Set ℝ} (hS : S.Nonempty) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ S, |f x| ≤ M) : setSupNorm S f ≤ M := by
  rw [setSupNorm_def]
  exact csSup_le (hS.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Set-monotonicity of `setSupNorm` across nonempty subsets $S_1 \subseteq S_2$. -/
theorem setSupNorm_mono_set {S₁ S₂ : Set ℝ} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' S₂)) : setSupNorm S₁ f ≤ setSupNorm S₂ f :=
  setSupNorm_le_of_forall_le hS₁ fun _ hx ↦ abs_le_setSupNorm hbdd (hsub hx)

/-- Exact union formula $\mathrm{setSupNorm}\,(S_1 \cup S_2)\,f =
\max(\mathrm{setSupNorm}\,S_1\,f, \mathrm{setSupNorm}\,S_2\,f)$ for nonempty bounded-above sets. -/
theorem setSupNorm_union_eq_max {S₁ S₂ : Set ℝ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    {f : ℝ → ℝ} (hbdd₁ : BddAbove ((fun x ↦ |f x|) '' S₁))
    (hbdd₂ : BddAbove ((fun x ↦ |f x|) '' S₂)) :
    setSupNorm (S₁ ∪ S₂) f = max (setSupNorm S₁ f) (setSupNorm S₂ f) := by
  have hbdd_u : BddAbove ((fun x ↦ |f x|) '' (S₁ ∪ S₂)) := by
    rw [image_union]; exact hbdd₁.union hbdd₂
  refine le_antisymm ?_
    (max_le (setSupNorm_mono_set hS₁ subset_union_left hbdd_u)
      (setSupNorm_mono_set hS₂ subset_union_right hbdd_u))
  exact setSupNorm_le_of_forall_le (hS₁.mono subset_union_left) fun x hx ↦
    hx.elim (fun h ↦ (abs_le_setSupNorm hbdd₁ h).trans (le_max_left _ _))
      (fun h ↦ (abs_le_setSupNorm hbdd₂ h).trans (le_max_right _ _))

@[simp, grind =]
theorem setSupNorm_univ (f : ℝ → ℝ) : setSupNorm univ f = linfRealNorm f := by
  rw [setSupNorm_def, linfRealNorm_def, image_univ]

/-- Nonemptiness of the right exterior acoustic domain $\Omega_{+, x_0}(t)$, witnessed by its
boundary characteristic $x_+(t; 0, x_0)$. -/
theorem exteriorDomainPlus_nonempty (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    (exteriorDomainPlus γ u x₀ t).Nonempty :=
  ⟨charCurvePlus γ u 0 x₀ t, mem_exteriorDomainPlus_iff.mpr le_rfl⟩

/-- Nonemptiness of the left exterior acoustic domain $\Omega_{-, x_0}(t)$, witnessed by its
boundary characteristic $x_-(t; 0, x_0)$. -/
theorem exteriorDomainMinus_nonempty (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    (exteriorDomainMinus γ u x₀ t).Nonempty :=
  ⟨charCurveMinus γ u 0 x₀ t, mem_exteriorDomainMinus_iff.mpr le_rfl⟩

/-- Nonemptiness of the two-sided exterior acoustic domain $\Omega(t)$, witnessed by
$x_+(t; 0, 0)$. -/
theorem exteriorDomain_nonempty (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    (exteriorDomain γ u t).Nonempty :=
  ⟨charCurvePlus γ u 0 0 t, mem_exteriorDomain_iff.mpr (Or.inl le_rfl)⟩

/-- Right exterior Riemann-invariant supremum functional
$\Phi_{+, x_0}(t) = \|r(t)\|_{L^\infty(\Omega_{+, x_0}(t))} +
\|s(t)\|_{L^\infty(\Omega_{+, x_0}(t))}$. -/
def riemannPhiPlus (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  setSupNorm (exteriorDomainPlus γ u x₀ t) (fun x ↦ riemannR γ (u t x) (v t x)) +
    setSupNorm (exteriorDomainPlus γ u x₀ t) (fun x ↦ riemannS γ (u t x) (v t x))

/-- Left exterior Riemann-invariant supremum functional
$\Phi_{-, x_0}(t) = \|r(t)\|_{L^\infty(\Omega_{-, x_0}(t))} +
\|s(t)\|_{L^\infty(\Omega_{-, x_0}(t))}$. -/
def riemannPhiMinus (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  setSupNorm (exteriorDomainMinus γ u x₀ t) (fun x ↦ riemannR γ (u t x) (v t x)) +
    setSupNorm (exteriorDomainMinus γ u x₀ t) (fun x ↦ riemannS γ (u t x) (v t x))

/-- Two-sided exterior Riemann-invariant supremum functional
$\Phi(t) = \|r(t)\|_{L^\infty(\Omega(t))} + \|s(t)\|_{L^\infty(\Omega(t))}$. -/
def riemannPhi (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  setSupNorm (exteriorDomain γ u t) (fun x ↦ riemannR γ (u t x) (v t x)) +
    setSupNorm (exteriorDomain γ u t) (fun x ↦ riemannS γ (u t x) (v t x))

/-- Defining equation for `riemannPhiPlus`. -/
theorem riemannPhiPlus_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    riemannPhiPlus γ u v x₀ t =
      setSupNorm (exteriorDomainPlus γ u x₀ t) (fun x ↦ riemannR γ (u t x) (v t x)) +
        setSupNorm (exteriorDomainPlus γ u x₀ t) (fun x ↦ riemannS γ (u t x) (v t x)) := by rfl

/-- Defining equation for `riemannPhiMinus`. -/
theorem riemannPhiMinus_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    riemannPhiMinus γ u v x₀ t =
      setSupNorm (exteriorDomainMinus γ u x₀ t) (fun x ↦ riemannR γ (u t x) (v t x)) +
        setSupNorm (exteriorDomainMinus γ u x₀ t) (fun x ↦ riemannS γ (u t x) (v t x)) := by rfl

/-- Defining equation for `riemannPhi`. -/
theorem riemannPhi_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    riemannPhi γ u v t =
      setSupNorm (exteriorDomain γ u t) (fun x ↦ riemannR γ (u t x) (v t x)) +
        setSupNorm (exteriorDomain γ u t) (fun x ↦ riemannS γ (u t x) (v t x)) := by rfl

@[simp, grind =]
theorem riemannPhiPlus_zero (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    riemannPhiPlus γ u v x₀ 0 =
      setSupNorm (Ici x₀) (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
        setSupNorm (Ici x₀) (fun x ↦ riemannS γ (u 0 x) (v 0 x)) := by
  rw [riemannPhiPlus_def, exteriorDomainPlus_zero]

@[simp, grind =]
theorem riemannPhiMinus_zero (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    riemannPhiMinus γ u v x₀ 0 =
      setSupNorm (Iic x₀) (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
        setSupNorm (Iic x₀) (fun x ↦ riemannS γ (u 0 x) (v 0 x)) := by
  rw [riemannPhiMinus_def, exteriorDomainMinus_zero]

@[simp, grind =]
theorem riemannPhi_zero (γ : ℝ) (u v : ℝ → ℝ → ℝ) :
    riemannPhi γ u v 0 =
      linfRealNorm (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
        linfRealNorm (fun x ↦ riemannS γ (u 0 x) (v 0 x)) := by
  rw [riemannPhi_def, exteriorDomain_zero, setSupNorm_univ, setSupNorm_univ]

/-- Nonnegativity of `riemannPhiPlus`. -/
theorem riemannPhiPlus_nonneg (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    0 ≤ riemannPhiPlus γ u v x₀ t :=
  add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _)

/-- Nonnegativity of `riemannPhiMinus`. -/
theorem riemannPhiMinus_nonneg (γ : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    0 ≤ riemannPhiMinus γ u v x₀ t :=
  add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _)

/-- Nonnegativity of `riemannPhi`. -/
theorem riemannPhi_nonneg (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ riemannPhi γ u v t :=
  add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _)

private lemma riemannField_bdd_and_lip {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (i : Fin 2) :
    ∃ M ≥ 0, (∀ t ∈ Icc 0 T, ∀ x : ℝ, |riemannField γ u v t x i| ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : ℝ,
        |riemannField γ u v t x i - riemannField γ u v s y i| ≤ M * (|t - s| + |x - y|) := by
  have hce := isCompactlyEnclosedDiagSolOn_riemannField hγ hsol
  have hw_cl := hce.isClassicalDiagSolOn
  obtain ⟨M, hM0, hM⟩ := hce.isBoundedC1Slab.exists_bound
  refine ⟨M, hM0, fun t ht x ↦ (hM t ht x i).1, fun t ht s hs x y ↦ ?_⟩
  have hspace : |riemannField γ u v s x i - riemannField γ u v s y i| ≤ M * |x - y| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hw_cl.hasDerivAt_space hs z i).hasDerivWithinAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using (hM s hs z i).2.2)
      (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  have htime : |riemannField γ u v t x i - riemannField γ u v s x i| ≤ M * |t - s| := by
    rcases eq_or_lt_of_le hsol.isClassicalEulerDampedSolOn.nonneg with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      simp
    · have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ hw_cl.hasDerivWithinAt_time hT_pos hτ x i)
        (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hM τ hτ x i).2.1) hs ht
      simpa only [Real.norm_eq_abs] using hmvt
  calc |riemannField γ u v t x i - riemannField γ u v s y i|
    _ = |(riemannField γ u v t x i - riemannField γ u v s x i) +
          (riemannField γ u v s x i - riemannField γ u v s y i)| := by ring_nf
    _ ≤ |riemannField γ u v t x i - riemannField γ u v s x i| +
          |riemannField γ u v s x i - riemannField γ u v s y i| := abs_add_le _ _
    _ ≤ M * |t - s| + M * |x - y| := add_le_add htime hspace
    _ = M * (|t - s| + |x - y|) := by ring

private lemma bddAbove_riemannR_image {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (S : Set ℝ) : BddAbove ((fun x ↦ |riemannR γ (u t x) (v t x)|) '' S) := by
  obtain ⟨M, _, hM, _⟩ := riemannField_bdd_and_lip hγ hsol 0
  exact bddAbove_abs_image_of_forall_le fun x _ ↦ by
    simpa only [riemannField_zero] using hM t ht x

private lemma bddAbove_riemannS_image {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (S : Set ℝ) : BddAbove ((fun x ↦ |riemannS γ (u t x) (v t x)|) '' S) := by
  obtain ⟨M, _, hM, _⟩ := riemannField_bdd_and_lip hγ hsol 1
  exact bddAbove_abs_image_of_forall_le fun x _ ↦ by
    simpa only [riemannField_one] using hM t ht x

/-- Pointwise bound $|r(t, x)| + |s(t, x)| \le \Phi_{+, x_0}(t)$ for $x \in \Omega_{+, x_0}(t)$
under `IsSeparatedVacuumEulerSolOn` ($\gamma > 1$). -/
theorem abs_riemannR_add_abs_riemannS_le_riemannPhiPlus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ t x : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤ riemannPhiPlus γ u v x₀ t :=
  add_le_add (abs_le_setSupNorm (bddAbove_riemannR_image hγ hsol ht _) hx)
    (abs_le_setSupNorm (bddAbove_riemannS_image hγ hsol ht _) hx)

/-- Pointwise bound $|r(t, x)| + |s(t, x)| \le \Phi_{-, x_0}(t)$ for $x \in \Omega_{-, x_0}(t)$
under `IsSeparatedVacuumEulerSolOn` ($\gamma > 1$). -/
theorem abs_riemannR_add_abs_riemannS_le_riemannPhiMinus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ t x : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤ riemannPhiMinus γ u v x₀ t :=
  add_le_add (abs_le_setSupNorm (bddAbove_riemannR_image hγ hsol ht _) hx)
    (abs_le_setSupNorm (bddAbove_riemannS_image hγ hsol ht _) hx)

/-- Pointwise bound $|r(t, x)| + |s(t, x)| \le \Phi(t)$ for $x \in \Omega(t)$ under
`IsSeparatedVacuumEulerSolOn` ($\gamma > 1$). -/
theorem abs_riemannR_add_abs_riemannS_le_riemannPhi {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {t x : ℝ} (ht : t ∈ Icc 0 T)
    (hx : x ∈ exteriorDomain γ u t) :
    |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤ riemannPhi γ u v t :=
  add_le_add (abs_le_setSupNorm (bddAbove_riemannR_image hγ hsol ht _) hx)
    (abs_le_setSupNorm (bddAbove_riemannS_image hγ hsol ht _) hx)

private lemma continuousOn_of_lip_along_curve {F α : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hα : ContinuousOn α (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, |F t - F s| ≤ M * (|t - s| + |α t - α s|)) :
    ContinuousOn F (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hM1_pos : 0 < M + 1 := by linarith
  let δ₁ : ℝ := ε / (2 * (M + 1))
  have hδ₁_pos : 0 < δ₁ := div_pos hε (mul_pos two_pos hM1_pos)
  obtain ⟨δ₂, hδ₂_pos, hα_δ⟩ := Metric.continuousOn_iff.mp hα s hs δ₁ hδ₁_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hts : |t - s| < δ₁ := by
    simpa only [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
  have hαts : |α t - α s| < δ₁ := by
    simpa only [Real.dist_eq] using hα_δ t ht (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq]
  calc |F t - F s|
    _ ≤ M * (|t - s| + |α t - α s|) := hlip t ht s hs
    _ ≤ M * (2 * δ₁) := mul_le_mul_of_nonneg_left (by linarith) hM
    _ < (M + 1) * (2 * δ₁) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by dsimp only [δ₁]; field_simp [hM1_pos.ne']

private lemma continuousOn_setSupNorm_Ici {g : ℝ → ℝ → ℝ} {α : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |g t x| ≤ M)
    (hlip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : ℝ, |g t x - g s y| ≤ M * (|t - s| + |x - y|))
    (hα : ContinuousOn α (Icc 0 T)) :
    ContinuousOn (fun t ↦ setSupNorm (Ici (α t)) (g t)) (Icc 0 T) := by
  have hsub_le {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
      setSupNorm (Ici (α t)) (g t) - setSupNorm (Ici (α s)) (g s) ≤
        M * (|t - s| + |α t - α s|) := by
    rw [sub_le_iff_le_add']
    refine setSupNorm_le_of_forall_le nonempty_Ici fun x hx ↦ ?_
    have hx' : α t ≤ x := mem_Ici.mp hx
    have hy_mem : α s + (x - α t) ∈ Ici (α s) := mem_Ici.mpr (by linarith)
    have hy_le := abs_le_setSupNorm (bddAbove_abs_image_of_forall_le fun z _ ↦ hbdd s hs z) hy_mem
    have hdiff := hlip t ht s hs x (α s + (x - α t))
    rw [show x - (α s + (x - α t)) = α t - α s by ring] at hdiff
    have habs : |g t x| ≤ |g s (α s + (x - α t))| + |g t x - g s (α s + (x - α t))| := by
      calc |g t x|
        _ = |g s (α s + (x - α t)) + (g t x - g s (α s + (x - α t)))| := by ring_nf
        _ ≤ |g s (α s + (x - α t))| + |g t x - g s (α s + (x - α t))| := abs_add_le _ _
    linarith
  refine continuousOn_of_lip_along_curve hM hα fun t ht s hs ↦
    abs_sub_le_iff.mpr ⟨hsub_le ht hs, ?_⟩
  simpa only [abs_sub_comm s t, abs_sub_comm (α s) (α t)] using hsub_le hs ht

private lemma continuousOn_setSupNorm_Iic {g : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |g t x| ≤ M)
    (hlip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : ℝ, |g t x - g s y| ≤ M * (|t - s| + |x - y|))
    (hβ : ContinuousOn β (Icc 0 T)) :
    ContinuousOn (fun t ↦ setSupNorm (Iic (β t)) (g t)) (Icc 0 T) := by
  have hc := continuousOn_setSupNorm_Ici (g := fun t x ↦ g t (-x)) hM
    (fun t ht x ↦ hbdd t ht (-x))
    (fun t ht s hs x y ↦ by
      simpa only [show -x - -y = -(x - y) by ring, abs_neg] using hlip t ht s hs (-x) (-y))
    hβ.neg
  refine hc.congr fun t _ ↦ ?_
  dsimp only [setSupNorm, Pi.neg_apply]
  congr 1; ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, mem_Ici.mpr (neg_le_neg (mem_Iic.mp hx)), by simp⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, mem_Iic.mpr (by linarith [mem_Ici.mp hx]), rfl⟩

private lemma continuousOn_setSupNorm_exteriorDomainPlus_riemannField {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) (i : Fin 2) :
    ContinuousOn
      (fun t ↦ setSupNorm (exteriorDomainPlus γ u x₀ t) (fun x ↦ riemannField γ u v t x i))
      (Icc 0 T) := by
  obtain ⟨M, hM0, hbdd, hlip⟩ := riemannField_bdd_and_lip hγ hsol i
  have heq (t : ℝ) : exteriorDomainPlus γ u x₀ t = Ici (charCurvePlus γ u 0 x₀ t) := by
    ext x; simp [mem_exteriorDomainPlus_iff]
  simp_rw [heq]
  exact continuousOn_setSupNorm_Ici hM0 hbdd hlip
    (continuousOn_charCurvePlus hsol ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩ x₀)

private lemma continuousOn_setSupNorm_exteriorDomainMinus_riemannField {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) (i : Fin 2) :
    ContinuousOn
      (fun t ↦ setSupNorm (exteriorDomainMinus γ u x₀ t) (fun x ↦ riemannField γ u v t x i))
      (Icc 0 T) := by
  obtain ⟨M, hM0, hbdd, hlip⟩ := riemannField_bdd_and_lip hγ hsol i
  have heq (t : ℝ) : exteriorDomainMinus γ u x₀ t = Iic (charCurveMinus γ u 0 x₀ t) := by
    ext x; simp [mem_exteriorDomainMinus_iff]
  simp_rw [heq]
  exact continuousOn_setSupNorm_Iic hM0 hbdd hlip
    (continuousOn_charCurveMinus hsol ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩ x₀)

/-- Continuity of $t \mapsto \Phi_{+, x_0}(t)$ on $[0, T]$ for any vacuum-separated classical
Euler solution ($\gamma > 1$). -/
theorem continuousOn_riemannPhiPlus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    ContinuousOn (riemannPhiPlus γ u v x₀) (Icc 0 T) := by
  have h0 := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol x₀ 0
  have h1 := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol x₀ 1
  simp_rw [riemannField_zero] at h0
  simp_rw [riemannField_one] at h1
  exact (h0.add h1).congr fun t _ ↦ riemannPhiPlus_def γ u v x₀ t

/-- Continuity of $t \mapsto \Phi_{-, x_0}(t)$ on $[0, T]$ for any vacuum-separated classical
Euler solution ($\gamma > 1$). -/
theorem continuousOn_riemannPhiMinus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    ContinuousOn (riemannPhiMinus γ u v x₀) (Icc 0 T) := by
  have h0 := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol x₀ 0
  have h1 := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol x₀ 1
  simp_rw [riemannField_zero] at h0
  simp_rw [riemannField_one] at h1
  exact (h0.add h1).congr fun t _ ↦ riemannPhiMinus_def γ u v x₀ t

/-- Continuity of $t \mapsto \Phi(t)$ on $[0, T]$ for any vacuum-separated classical Euler
solution ($\gamma > 1$). -/
theorem continuousOn_riemannPhi {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ContinuousOn (riemannPhi γ u v) (Icc 0 T) := by
  have hr_plus := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol 0 0
  have hr_minus := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol 0 0
  have hs_plus := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol 0 1
  have hs_minus := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol 0 1
  simp_rw [riemannField_zero] at hr_plus hr_minus
  simp_rw [riemannField_one] at hs_plus hs_minus
  refine ((hr_plus.sup hr_minus).add (hs_plus.sup hs_minus)).congr fun t ht ↦ ?_
  rw [riemannPhi_def, exteriorDomain_eq_union,
    setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
      (exteriorDomainMinus_nonempty γ u 0 t)
      (bddAbove_riemannR_image hγ hsol ht _) (bddAbove_riemannR_image hγ hsol ht _),
    setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
      (exteriorDomainMinus_nonempty γ u 0 t)
      (bddAbove_riemannS_image hγ hsol ht _) (bddAbove_riemannS_image hγ hsol ht _)]
  rfl

end ExteriorSupremumFunctionals

/-! ### 4. Uniform Exterior Riemann-Invariant Estimates -/

section RiemannInvariantEstimates

/-- Explicit $x_0$-independent positive constant
$C_\Phi(\gamma, C_a) = 2 C_A(\gamma, C_a) \exp\bigl(\frac{1}{2} C_A(\gamma, C_a)^2
(1 + 4 / c(1)) C_a\bigr) > 0$ controlling $\Phi_{\pm, x_0}(t)$ and $\Phi(t)$ in terms of their
initial values. -/
def riemannBoundConst (γ Ca : ℝ) : ℝ :=
  2 * dampingFactorBound γ Ca *
    Real.exp ((dampingFactorBound γ Ca) ^ 2 / 2 * ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca))

/-- Defining equation for `riemannBoundConst`. -/
theorem riemannBoundConst_def (γ Ca : ℝ) :
    riemannBoundConst γ Ca =
      2 * dampingFactorBound γ Ca *
        Real.exp
          ((dampingFactorBound γ Ca) ^ 2 / 2 * ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca)) := by rfl

/-- Strict positivity of `riemannBoundConst γ Ca`. -/
theorem riemannBoundConst_pos (γ Ca : ℝ) : 0 < riemannBoundConst γ Ca := by
  rw [riemannBoundConst_def]
  exact mul_pos (mul_pos two_pos (dampingFactorBound_pos γ Ca)) (Real.exp_pos _)

/-- Lower bound $1 \le \mathrm{riemannBoundConst}\,\gamma\,C_a$ whenever $C_a \ge 0$. -/
theorem one_le_riemannBoundConst (γ : ℝ) {Ca : ℝ} (hCa : 0 ≤ Ca) :
    1 ≤ riemannBoundConst γ Ca := by
  rw [riemannBoundConst_def]
  have hCA : 1 ≤ dampingFactorBound γ Ca := one_le_dampingFactorBound γ hCa
  have hc : 0 ≤ 1 + 4 / lagrangianSoundSpeed γ 1 :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) (lagrangianSoundSpeed_pos one_pos).le)
  have hexp : 1 ≤ Real.exp
      ((dampingFactorBound γ Ca) ^ 2 / 2 * ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca)) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (sq_nonneg _) two_pos.le) (mul_nonneg hc hCa))
  nlinarith

private def riemannHalfBoundConst (γ Ca : ℝ) : ℝ :=
  dampingFactorBound γ Ca *
    Real.exp ((dampingFactorBound γ Ca) ^ 2 / 2 * ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca))

private lemma riemannBoundConst_eq_two_mul (γ Ca : ℝ) :
    riemannBoundConst γ Ca = 2 * riemannHalfBoundConst γ Ca := by
  rw [riemannBoundConst_def]; dsimp only [riemannHalfBoundConst]; ring

private lemma riemannHalfBoundConst_pos (γ Ca : ℝ) : 0 < riemannHalfBoundConst γ Ca :=
  mul_pos (dampingFactorBound_pos γ Ca) (Real.exp_pos _)

private lemma charCurvePlus_ge_quarter_soundSpeed_on_exteriorDomainPlus {γ : ℝ}
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t τ x : ℝ} (ht : t ∈ Icc 0 T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    lagrangianSoundSpeed γ 1 * τ / 4 ≤ charCurvePlus γ u t x τ := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans ht.2⟩
  let x₁ : ℝ := charCurvePlus γ u t x 0
  have hx₁ : x₀ ≤ x₁ := by
    have hmem := charCurvePlus_mem_exteriorDomainPlus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainPlus_zero, mem_Ici] at hmem
  rw [← charCurvePlus_comp hsol ht h0T hτ x, charCurvePlus_eq_integral hsol h0T hτ x₁]
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have hΦ_cont := continuousOn_charCurvePlus hsol h0T x₁
  have hc_cont : ContinuousOn (fun σ ↦ lagrangianSoundSpeed γ (u σ (charCurvePlus γ u 0 x₁ σ)))
      (Icc 0 τ) :=
    ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      (hu_cont.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos hσ _).mono (Icc_subset_Icc_right hτ.2)
  have hint_ge : lagrangianSoundSpeed γ 1 * τ / 4 ≤
      ∫ σ in (0 : ℝ)..τ, lagrangianSoundSpeed γ (u σ (charCurvePlus γ u 0 x₁ σ)) := by
    calc lagrangianSoundSpeed γ 1 * τ / 4
      _ = ∫ _ in (0 : ℝ)..τ, lagrangianSoundSpeed γ 1 / 4 := by simp; ring
      _ ≤ ∫ σ in (0 : ℝ)..τ, lagrangianSoundSpeed γ (u σ (charCurvePlus γ u 0 x₁ σ)) := by
          refine intervalIntegral.integral_mono_on hτ0 intervalIntegrable_const
            (hc_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable fun σ hσ ↦ ?_
          have hσT : σ ∈ Icc 0 T := ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩
          rw [charCurvePlus_comp hsol ht h0T hσT x]
          exact hc_lo σ hσT _
            (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hσ.1 (hσ.2.trans hτt) ht.2 hx)
  linarith

private lemma charCurveMinus_le_neg_quarter_soundSpeed_on_exteriorDomainMinus {γ : ℝ}
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t τ x : ℝ} (ht : t ∈ Icc 0 T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    charCurveMinus γ u t x τ ≤ -lagrangianSoundSpeed γ 1 * τ / 4 := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans ht.2⟩
  let x₁ : ℝ := charCurveMinus γ u t x 0
  have hx₁ : x₁ ≤ x₀ := by
    have hmem := charCurveMinus_mem_exteriorDomainMinus_of_mem hsol le_rfl ht.1 ht.2 hx
    rwa [exteriorDomainMinus_zero, mem_Iic] at hmem
  rw [← charCurveMinus_comp hsol ht h0T hτ x, charCurveMinus_eq_integral hsol h0T hτ x₁]
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have hΨ_cont := continuousOn_charCurveMinus hsol h0T x₁
  have hc_cont : ContinuousOn (fun σ ↦ -lagrangianSoundSpeed γ (u σ (charCurveMinus γ u 0 x₁ σ)))
      (Icc 0 τ) :=
    (((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      (hu_cont.comp (continuousOn_id.prodMk hΨ_cont) fun _ hσ ↦ ⟨hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos hσ _).neg).mono (Icc_subset_Icc_right hτ.2)
  have hint_le : (∫ σ in (0 : ℝ)..τ, -lagrangianSoundSpeed γ (u σ (charCurveMinus γ u 0 x₁ σ))) ≤
      -lagrangianSoundSpeed γ 1 * τ / 4 := by
    calc (∫ σ in (0 : ℝ)..τ, -lagrangianSoundSpeed γ (u σ (charCurveMinus γ u 0 x₁ σ)))
      _ ≤ ∫ _ in (0 : ℝ)..τ, -(lagrangianSoundSpeed γ 1 / 4) := by
          refine intervalIntegral.integral_mono_on hτ0
            (hc_cont.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable intervalIntegrable_const
            fun σ hσ ↦ ?_
          have hσT : σ ∈ Icc 0 T := ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩
          rw [charCurveMinus_comp hsol ht h0T hσT x]
          exact neg_le_neg (hc_lo σ hσT _
            (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hσ.1 (hσ.2.trans hτt) ht.2 hx))
      _ = -lagrangianSoundSpeed γ 1 * τ / 4 := by simp; ring
  linarith

private lemma integrableOn_and_integral_damping_ray {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}
    {Ca R : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hR : R ≠ 0) :
    IntegrableOn (fun τ ↦ a₁ τ + a₂ (R * τ)) (Ici 0) ∧
      (∫ τ in Ici (0 : ℝ), (a₁ τ + a₂ (R * τ))) ≤ (1 + |R|⁻¹) * Ca := by
  have ha₂_scaled : Integrable (fun τ ↦ a₂ (R * τ)) :=
    (MeasureTheory.integrable_comp_mul_left_iff a₂ hR).mpr ha.integrable_a₂
  have ha₂_on : IntegrableOn (fun τ ↦ a₂ (R * τ)) (Ici 0) := ha₂_scaled.integrableOn
  refine ⟨ha.integrableOn_a₁.add ha₂_on, ?_⟩
  rw [integral_add ha.integrableOn_a₁ ha₂_on]
  have h1 : (∫ τ in Ici (0 : ℝ), a₁ τ) ≤ Ca := by
    have ha₂_int_nn : 0 ≤ ∫ x : ℝ, a₂ x := integral_nonneg ha.a₂_nonneg
    rw [← ha.integral_add_eq]
    linarith
  have h2_set : (∫ τ in Ici (0 : ℝ), a₂ (R * τ)) ≤ ∫ τ : ℝ, a₂ (R * τ) := by
    calc (∫ τ in Ici (0 : ℝ), a₂ (R * τ))
      _ ≤ ∫ τ in univ, a₂ (R * τ) :=
          setIntegral_mono_set ha₂_scaled.integrableOn
            (Filter.Eventually.of_forall fun τ ↦ ha.a₂_nonneg (R * τ))
            (Filter.Eventually.of_forall (subset_univ _))
      _ = ∫ τ : ℝ, a₂ (R * τ) := setIntegral_univ
  have h2_scale : (∫ τ : ℝ, a₂ (R * τ)) = |R|⁻¹ * ∫ x : ℝ, a₂ x := by
    rw [MeasureTheory.Measure.integral_comp_mul_left a₂ R, abs_inv, smul_eq_mul]
  have ha₂_le_Ca : (∫ x : ℝ, a₂ x) ≤ Ca := by
    have ha₁_int_nn : 0 ≤ ∫ τ in Ici (0 : ℝ), a₁ τ :=
      setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht)
    rw [← ha.integral_add_eq]
    linarith
  have h2 : (∫ τ in Ici (0 : ℝ), a₂ (R * τ)) ≤ |R|⁻¹ * Ca :=
    h2_set.trans (h2_scale.le.trans
      (mul_le_mul_of_nonneg_left ha₂_le_Ca (inv_nonneg.mpr (abs_nonneg R))))
  linarith

private lemma continuousOn_intervalIntegral_zero {k : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hk : ContinuousOn k (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, k τ) (Icc 0 T) := by
  let k_ext : ℝ → ℝ := fun r ↦ k (Set.projIcc 0 T hT r)
  have hk_ext : Continuous k_ext :=
    hk.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun r ↦ (Set.projIcc 0 T hT r).2
  have hint_diff : Differentiable ℝ (fun r ↦ ∫ τ in (0 : ℝ)..r, k_ext τ) :=
    fun r ↦ (hk_ext.integral_hasStrictDerivAt 0 r).hasDerivAt.differentiableAt
  exact hint_diff.continuous.continuousOn.congr fun t ht ↦
    integral_congr fun τ hτ ↦ by
      simp [k_ext, Set.projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hτ)]

private lemma gronwall_linear_majorant {T C₁ C₂ M_b : ℝ} {Φ b : ℝ → ℝ}
    (hT : 0 ≤ T) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hΦ_nn : ∀ t ∈ Icc 0 T, 0 ≤ Φ t)
    (hb_cont : ContinuousOn b (Ici 0)) (hb_int : IntegrableOn b (Ici 0))
    (hb_nn : ∀ t ≥ 0, 0 ≤ b t) (hb_mass : (∫ τ in Ici (0 : ℝ), b τ) ≤ M_b)
    (hΦ_le : ∀ t ∈ Icc 0 T, Φ t ≤ C₁ * Φ 0 + C₂ * ∫ τ in (0 : ℝ)..t, b τ * Φ τ) :
    ∀ t ∈ Icc 0 T, Φ t ≤ C₁ * Real.exp (C₂ * M_b) * Φ 0 := by
  have hbΦ_cont : ContinuousOn (fun τ ↦ b τ * Φ τ) (Icc 0 T) :=
    (hb_cont.mono Icc_subset_Ici_self).mul hΦ_cont
  let H : ℝ → ℝ := fun t ↦ C₁ * Φ 0 + C₂ * ∫ τ in (0 : ℝ)..t, b τ * Φ τ
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_intervalIntegral_zero hT hbΦ_cont))
  have hH0 : H 0 = C₁ * Φ 0 := by simp [H]
  have hH_nn : ∀ t ∈ Icc 0 T, 0 ≤ H t := fun t ht ↦ (hΦ_nn t ht).trans (hΦ_le t ht)
  have hH_step : ∀ t ∈ Icc 0 T, H t ≤ H 0 + C₂ * ∫ τ in (0 : ℝ)..t, b τ * H τ := fun t ht ↦ by
    rw [hH0]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC₂) (C₁ * Φ 0)
    have hbH_cont : ContinuousOn (fun τ ↦ b τ * H τ) (Icc 0 t) :=
      ((hb_cont.mono Icc_subset_Ici_self).mul hH_cont).mono (Icc_subset_Icc_right ht.2)
    exact intervalIntegral.integral_mono_on ht.1
      (hbΦ_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      (hbH_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      fun τ hτ ↦ mul_le_mul_of_nonneg_left (hΦ_le τ ⟨hτ.1, hτ.2.trans ht.2⟩) (hb_nn τ hτ.1)
  have hgr := gronwall_of_nonneg_integrable_bound_of_nonneg hC₂ hH_cont hH_nn hb_int hb_nn hH_step
  intro t ht
  have hΦ0 : 0 ≤ Φ 0 := hΦ_nn 0 ⟨le_rfl, hT⟩
  calc Φ t
    _ ≤ H t := hΦ_le t ht
    _ ≤ Real.exp (C₂ * ∫ τ in Ici (0 : ℝ), b τ) * H 0 := hgr t ht
    _ = C₁ * Real.exp (C₂ * ∫ τ in Ici (0 : ℝ), b τ) * Φ 0 := by rw [hH0]; ring
    _ ≤ C₁ * Real.exp (C₂ * M_b) * Φ 0 := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb_mass hC₂)) hC₁) hΦ0

private lemma duhamel_pointwise_bound {A a_c g_c b G : ℝ → ℝ} {f_t f_0 G_0 s C_A : ℝ}
    (hs0 : 0 ≤ s) (hCA : 0 < C_A) (hAs_pos : 0 < A s) (hAs_lo : C_A⁻¹ ≤ |A s|)
    (hduh : A s * f_t = f_0 - ∫ τ in (0 : ℝ)..s, A τ * a_c τ * g_c τ / 2)
    (hlhs_cont : ContinuousOn (fun τ ↦ A τ * a_c τ * g_c τ / 2) (Icc 0 s))
    (hrhs_cont : ContinuousOn (fun τ ↦ b τ * G τ) (Icc 0 s))
    (hf0 : |f_0| ≤ G_0)
    (hA_hi : ∀ τ ∈ Icc 0 s, |A τ| ≤ C_A)
    (ha_hi : ∀ τ ∈ Icc 0 s, |a_c τ| ≤ b τ)
    (hb_nn : ∀ τ ∈ Icc 0 s, 0 ≤ b τ)
    (hg_hi : ∀ τ ∈ Icc 0 s, |g_c τ| ≤ G τ) :
    |f_t| ≤ C_A * G_0 + C_A ^ 2 / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ := by
  have hint_le : |∫ τ in (0 : ℝ)..s, A τ * a_c τ * g_c τ / 2| ≤
      C_A / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hs0).trans
      (intervalIntegral.integral_mono_on hs0
        (hlhs_cont.abs.mono (by rw [uIcc_of_le hs0])).intervalIntegrable
        ((hrhs_cont.const_mul (C_A / 2)).mono (by rw [uIcc_of_le hs0])).intervalIntegrable
        fun τ hτ ↦ ?_)
    rw [abs_div, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hp1 : |A τ| * |a_c τ| ≤ C_A * b τ :=
      mul_le_mul (hA_hi τ hτ) (ha_hi τ hτ) (abs_nonneg _) hCA.le
    have hp2 : |A τ| * |a_c τ| * |g_c τ| ≤ C_A * b τ * G τ :=
      mul_le_mul hp1 (hg_hi τ hτ) (abs_nonneg _) (mul_nonneg hCA.le (hb_nn τ hτ))
    linarith
  have hAs_lo' : C_A⁻¹ ≤ A s := by rwa [abs_of_pos hAs_pos] at hAs_lo
  have hprod : C_A⁻¹ * |f_t| ≤ G_0 + C_A / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ := by
    calc C_A⁻¹ * |f_t|
      _ ≤ A s * |f_t| := mul_le_mul_of_nonneg_right hAs_lo' (abs_nonneg _)
      _ = |A s * f_t| := by rw [abs_mul, abs_of_pos hAs_pos]
      _ ≤ |f_0| + |∫ τ in (0 : ℝ)..s, A τ * a_c τ * g_c τ / 2| := by
          rw [hduh]; exact abs_sub _ _
      _ ≤ G_0 + C_A / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ := add_le_add hf0 hint_le
  calc |f_t|
    _ = C_A * (C_A⁻¹ * |f_t|) := by field_simp [hCA.ne']
    _ ≤ C_A * (G_0 + C_A / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ) :=
        mul_le_mul_of_nonneg_left hprod hCA.le
    _ = C_A * G_0 + C_A ^ 2 / 2 * ∫ τ in (0 : ℝ)..s, b τ * G τ := by ring

private lemma continuousOn_riemannRS_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    ContinuousOn (Function.uncurry fun τ y ↦ riemannR γ (u τ y) (v τ y)) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun τ y ↦ riemannS γ (u τ y) (v τ y)) (Icc 0 T ×ˢ univ) := by
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  let π₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let π₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  rw [← DiagonalHyperbolic.spaceTimeSlab_def]
  exact ⟨(π₀.continuous.comp_continuousOn hdiag.contDiffOn.continuousOn).congr
      fun p _ ↦ (riemannField_zero γ u v p.1 p.2).symm,
    (π₁.continuous.comp_continuousOn hdiag.contDiffOn.continuousOn).congr
      fun p _ ↦ (riemannField_one γ u v p.1 p.2).symm⟩

private lemma riemannPhi_domain_le_half {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {D : ℝ → Set ℝ} (hD_ne : ∀ s, (D s).Nonempty)
    (hr_sup_cont : ContinuousOn
      (fun s ↦ setSupNorm (D s) (fun x ↦ riemannR γ (u s x) (v s x))) (Icc 0 T))
    (hs_sup_cont : ContinuousOn
      (fun s ↦ setSupNorm (D s) (fun x ↦ riemannS γ (u s x) (v s x))) (Icc 0 T))
    {R : ℝ} (hR : R ≠ 0) (hR_inv : |R|⁻¹ = 4 / lagrangianSoundSpeed γ 1)
    (hmem_minus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      charCurveMinus γ u s x τ ∈ D τ)
    (hmem_plus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      charCurvePlus γ u s x τ ∈ D τ)
    (hA_minus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorMinus γ a u τ s x| ∧
        |dampingFactorMinus γ a u τ s x| ≤ dampingFactorBound γ Ca)
    (hA_plus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      (dampingFactorBound γ Ca)⁻¹ ≤ |dampingFactorPlus γ a u τ s x| ∧
        |dampingFactorPlus γ a u τ s x| ≤ dampingFactorBound γ Ca)
    (ha_minus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      |a τ (charCurveMinus γ u s x τ)| ≤ a₁ τ + a₂ (R * τ))
    (ha_plus : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      |a τ (charCurvePlus γ u s x τ)| ≤ a₁ τ + a₂ (R * τ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    setSupNorm (D t) (fun x ↦ riemannR γ (u t x) (v t x)) +
        setSupNorm (D t) (fun x ↦ riemannS γ (u t x) (v t x)) ≤
      riemannHalfBoundConst γ Ca *
        (setSupNorm (D 0) (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
          setSupNorm (D 0) (fun x ↦ riemannS γ (u 0 x) (v 0 x))) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  let C_A : ℝ := dampingFactorBound γ Ca
  have hCA_pos : 0 < C_A := dampingFactorBound_pos γ Ca
  let b : ℝ → ℝ := fun τ ↦ a₁ τ + a₂ (R * τ)
  have hb_cont : ContinuousOn b (Ici 0) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.add
      (ha.boundedC1Real.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨hb_int, hb_mass⟩ := integrableOn_and_integral_damping_ray ha hR
  rw [hR_inv] at hb_mass
  have hb_nn : ∀ τ ≥ 0, 0 ≤ b τ := fun τ hτ ↦ add_nonneg (ha.a₁_nonneg hτ) (ha.a₂_nonneg _)
  have ha_cont := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  obtain ⟨hr_slab, hs_slab⟩ := continuousOn_riemannRS_slab hγ hcl
  let Φ_D : ℝ → ℝ := fun s ↦
    setSupNorm (D s) (fun x ↦ riemannR γ (u s x) (v s x)) +
      setSupNorm (D s) (fun x ↦ riemannS γ (u s x) (v s x))
  have hstep : ∀ s ∈ Icc 0 T, Φ_D s ≤
      C_A * Φ_D 0 + C_A ^ 2 / 2 * ∫ τ in (0 : ℝ)..s, b τ * Φ_D τ := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hr_le : setSupNorm (D s) (fun x ↦ riemannR γ (u s x) (v s x)) ≤
        C_A * setSupNorm (D 0) (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
          C_A ^ 2 / 2 * ∫ τ in (0 : ℝ)..s, b τ *
            setSupNorm (D τ) (fun y ↦ riemannS γ (u τ y) (v τ y)) :=
      setSupNorm_le_of_forall_le (hD_ne s) fun x hx ↦ by
        have hduh := dampingFactorMinus_mul_riemannR_of_boundedC1 hγ hsol ha.boundedC1HalfSpace hs x
        rw [← hcl.init_u, ← hcl.init_v] at hduh
        have hΨ_cont := continuousOn_charCurveMinus hsol hs x
        have hA_cont := ContinuousOn.mono (fun τ hτ ↦
          (hasDerivWithinAt_dampingFactorMinus hsol ha_cont hs hτ x).continuousWithinAt) hsub
        exact duhamel_pointwise_bound hs.1 hCA_pos (dampingFactorMinus_pos γ a u s s x)
          (hA_minus hs ⟨hs.1, le_rfl⟩ hx).1 hduh
          (((hA_cont.mul ((ha_cont.comp ((continuousOn_id' (Icc 0 T)).prodMk hΨ_cont)
            fun _ hτ ↦ ⟨hτ.1, mem_univ _⟩).mono hsub)).mul
            ((hs_slab.comp ((continuousOn_id' (Icc 0 T)).prodMk hΨ_cont)
              fun _ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub)).div_const 2)
          (((hb_cont.mono Icc_subset_Ici_self).mul hs_sup_cont).mono hsub)
          (abs_le_setSupNorm (bddAbove_riemannR_image hγ hsol ⟨le_rfl, hcl.nonneg⟩ _)
            (hmem_minus hs ⟨le_rfl, hs.1⟩ hx))
          (fun τ hτ ↦ (hA_minus hs hτ hx).2) (fun τ hτ ↦ ha_minus hs hτ hx)
          (fun τ hτ ↦ hb_nn τ hτ.1)
          (fun τ hτ ↦ abs_le_setSupNorm (bddAbove_riemannS_image hγ hsol (hsub hτ) _)
            (hmem_minus hs hτ hx))
    have hs_le : setSupNorm (D s) (fun x ↦ riemannS γ (u s x) (v s x)) ≤
        C_A * setSupNorm (D 0) (fun x ↦ riemannS γ (u 0 x) (v 0 x)) +
          C_A ^ 2 / 2 * ∫ τ in (0 : ℝ)..s, b τ *
            setSupNorm (D τ) (fun y ↦ riemannR γ (u τ y) (v τ y)) :=
      setSupNorm_le_of_forall_le (hD_ne s) fun x hx ↦ by
        have hduh := dampingFactorPlus_mul_riemannS_of_boundedC1 hγ hsol ha.boundedC1HalfSpace hs x
        rw [← hcl.init_u, ← hcl.init_v] at hduh
        have hΦc_cont := continuousOn_charCurvePlus hsol hs x
        have hA_cont := ContinuousOn.mono (fun τ hτ ↦
          (hasDerivWithinAt_dampingFactorPlus hsol ha_cont hs hτ x).continuousWithinAt) hsub
        exact duhamel_pointwise_bound hs.1 hCA_pos (dampingFactorPlus_pos γ a u s s x)
          (hA_plus hs ⟨hs.1, le_rfl⟩ hx).1 hduh
          (((hA_cont.mul ((ha_cont.comp ((continuousOn_id' (Icc 0 T)).prodMk hΦc_cont)
            fun _ hτ ↦ ⟨hτ.1, mem_univ _⟩).mono hsub)).mul
            ((hr_slab.comp ((continuousOn_id' (Icc 0 T)).prodMk hΦc_cont)
              fun _ hτ ↦ ⟨hτ, mem_univ _⟩).mono hsub)).div_const 2)
          (((hb_cont.mono Icc_subset_Ici_self).mul hr_sup_cont).mono hsub)
          (abs_le_setSupNorm (bddAbove_riemannS_image hγ hsol ⟨le_rfl, hcl.nonneg⟩ _)
            (hmem_plus hs ⟨le_rfl, hs.1⟩ hx))
          (fun τ hτ ↦ (hA_plus hs hτ hx).2) (fun τ hτ ↦ ha_plus hs hτ hx)
          (fun τ hτ ↦ hb_nn τ hτ.1)
          (fun τ hτ ↦ abs_le_setSupNorm (bddAbove_riemannR_image hγ hsol (hsub hτ) _)
            (hmem_plus hs hτ hx))
    have hb_s_int : IntervalIntegrable
        (fun τ ↦ b τ * setSupNorm (D τ) (fun y ↦ riemannS γ (u τ y) (v τ y))) volume 0 s :=
      (((hb_cont.mono Icc_subset_Ici_self).mul hs_sup_cont).mono
        (by rw [uIcc_of_le hs.1]; exact hsub)).intervalIntegrable
    have hb_r_int : IntervalIntegrable
        (fun τ ↦ b τ * setSupNorm (D τ) (fun y ↦ riemannR γ (u τ y) (v τ y))) volume 0 s :=
      (((hb_cont.mono Icc_subset_Ici_self).mul hr_sup_cont).mono
        (by rw [uIcc_of_le hs.1]; exact hsub)).intervalIntegrable
    have hsum_int :
        (∫ τ in (0 : ℝ)..s, b τ * setSupNorm (D τ) (fun y ↦ riemannS γ (u τ y) (v τ y))) +
          (∫ τ in (0 : ℝ)..s, b τ * setSupNorm (D τ) (fun y ↦ riemannR γ (u τ y) (v τ y))) =
          ∫ τ in (0 : ℝ)..s, b τ * Φ_D τ := by
      rw [← intervalIntegral.integral_add hb_s_int hb_r_int]
      exact integral_congr fun τ _ ↦ by dsimp only [Φ_D]; ring
    dsimp only [Φ_D]
    rw [← hsum_int, mul_add, mul_add]
    linarith [hr_le, hs_le]
  exact gronwall_linear_majorant hcl.nonneg hCA_pos.le (div_nonneg (sq_nonneg C_A) two_pos.le)
    (hr_sup_cont.add hs_sup_cont)
    (fun _ _ ↦ add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _))
    hb_cont hb_int hb_nn hb_mass hstep t ht

private lemma riemannPhiPlus_le_half_on_exteriorDomainPlus {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ riemannHalfBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 := by
  let R : ℝ := lagrangianSoundSpeed γ 1 / 4
  have hc1_pos : 0 < lagrangianSoundSpeed γ 1 := lagrangianSoundSpeed_pos one_pos
  have hR_pos : 0 < R := div_pos hc1_pos (by norm_num)
  have hR_mul (τ : ℝ) : R * τ = lagrangianSoundSpeed γ 1 * τ / 4 := by dsimp only [R]; ring
  have hanti := antitoneOn_Ici_of_isSeparatedDampingBound ha
  have ha_ray {y τ : ℝ} (hτ0 : 0 ≤ τ) (hy : R * τ ≤ y) : |a τ y| ≤ a₁ τ + a₂ (R * τ) := by
    have ha₂_le := hanti (mul_nonneg hR_pos.le hτ0) ((mul_nonneg hR_pos.le hτ0).trans hy) hy
    have hpt := ha.pointwise_bound hτ0 y
    have h1 := abs_nonneg (deriv (fun z ↦ a τ z) y)
    have h2 := abs_nonneg (derivWithin (fun r ↦ a r y) (Ici 0) τ)
    linarith
  have hr_sup := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol x₀ 0
  have hs_sup := continuousOn_setSupNorm_exteriorDomainPlus_riemannField hγ hsol x₀ 1
  simp_rw [riemannField_zero] at hr_sup
  simp_rw [riemannField_one] at hs_sup
  rw [riemannPhiPlus_def, riemannPhiPlus_def]
  exact riemannPhi_domain_le_half hγ ha hsol (exteriorDomainPlus_nonempty γ u x₀)
    hr_sup hs_sup hR_pos.ne'
    (by rw [abs_of_pos hR_pos]; dsimp only [R]; field_simp [hc1_pos.ne'])
    (fun hs hτ hx ↦ charCurveMinus_mem_exteriorDomainPlus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ dampingFactorMinus_bounds_on_exteriorDomainPlus ha hsol hc_lo hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ dampingFactorPlus_bounds_on_exteriorDomainPlus ha hsol hc_lo hτ.1 hτ.2 hs.2 hx)
    (fun {s τ x} hs hτ hx ↦ ha_ray hτ.1 (((hR_mul τ).le.trans
      (charCurvePlus_ge_quarter_soundSpeed_on_exteriorDomainPlus hsol hx₀ hc_lo hs
        hτ.1 hτ.2 hx)).trans (charCurvePlus_le_charCurveMinus_of_le hsol hτ.1 hτ.2 hs.2 x)))
    (fun {s τ x} hs hτ hx ↦ ha_ray hτ.1 ((hR_mul τ).le.trans
      (charCurvePlus_ge_quarter_soundSpeed_on_exteriorDomainPlus hsol hx₀ hc_lo hs
        hτ.1 hτ.2 hx))) ht

private lemma riemannPhiMinus_le_half_on_exteriorDomainMinus {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ riemannHalfBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 := by
  let R : ℝ := -(lagrangianSoundSpeed γ 1 / 4)
  have hc1_pos : 0 < lagrangianSoundSpeed γ 1 := lagrangianSoundSpeed_pos one_pos
  have hR_neg : R < 0 := neg_neg_of_pos (div_pos hc1_pos (by norm_num))
  have hR_mul (τ : ℝ) : -lagrangianSoundSpeed γ 1 * τ / 4 = R * τ := by dsimp only [R]; ring
  have hmono := monotoneOn_Iic_of_isSeparatedDampingBound ha
  have ha_ray {y τ : ℝ} (hτ0 : 0 ≤ τ) (hy : y ≤ R * τ) : |a τ y| ≤ a₁ τ + a₂ (R * τ) := by
    have hRτ_np : R * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR_neg.le hτ0
    have ha₂_le := hmono (hy.trans hRτ_np) hRτ_np hy
    have hpt := ha.pointwise_bound hτ0 y
    have h1 := abs_nonneg (deriv (fun z ↦ a τ z) y)
    have h2 := abs_nonneg (derivWithin (fun r ↦ a r y) (Ici 0) τ)
    linarith
  have hr_sup := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol x₀ 0
  have hs_sup := continuousOn_setSupNorm_exteriorDomainMinus_riemannField hγ hsol x₀ 1
  simp_rw [riemannField_zero] at hr_sup
  simp_rw [riemannField_one] at hs_sup
  rw [riemannPhiMinus_def, riemannPhiMinus_def]
  exact riemannPhi_domain_le_half hγ ha hsol (exteriorDomainMinus_nonempty γ u x₀)
    hr_sup hs_sup hR_neg.ne
    (by rw [abs_of_neg hR_neg]; dsimp only [R]; rw [neg_neg]; field_simp [hc1_pos.ne'])
    (fun hs hτ hx ↦ charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ charCurvePlus_mem_exteriorDomainMinus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ dampingFactorMinus_bounds_on_exteriorDomainMinus ha hsol hc_lo
      hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ dampingFactorPlus_bounds_on_exteriorDomainMinus ha hsol hc_lo
      hτ.1 hτ.2 hs.2 hx)
    (fun {s τ x} hs hτ hx ↦ ha_ray hτ.1
      ((charCurveMinus_le_neg_quarter_soundSpeed_on_exteriorDomainMinus hsol hx₀ hc_lo hs
        hτ.1 hτ.2 hx).trans (hR_mul τ).le))
    (fun {s τ x} hs hτ hx ↦ ha_ray hτ.1 ((charCurvePlus_le_charCurveMinus_of_le hsol hτ.1 hτ.2
      hs.2 x).trans ((charCurveMinus_le_neg_quarter_soundSpeed_on_exteriorDomainMinus hsol hx₀
        hc_lo hs hτ.1 hτ.2 hx).trans (hR_mul τ).le))) ht

/-- Regional right-exterior Riemann-invariant estimate: for any vacuum-separated classical Euler
solution ($\gamma > 1$), any $x_0 \ge 0$, and $c(1)/4 \le c(u(\sigma, y))$ on
$\Omega_{+, x_0}(\sigma)$, one has $\Phi_{+, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{+, x_0}(0)$ for
all $t \in [0, T]$. -/
theorem riemannPhiPlus_le_on_exteriorDomainPlus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 := by
  have hle := riemannPhiPlus_le_half_on_exteriorDomainPlus hγ ha hsol hx₀ hc_lo ht
  have hK := (riemannHalfBoundConst_pos γ Ca).le
  have hΦ0 := riemannPhiPlus_nonneg γ u v x₀ 0
  rw [riemannBoundConst_eq_two_mul]
  nlinarith

/-- Regional left-exterior Riemann-invariant estimate: for any vacuum-separated classical Euler
solution ($\gamma > 1$), any $x_0 \le 0$, and $c(1)/4 \le c(u(\sigma, y))$ on
$\Omega_{-, x_0}(\sigma)$, one has $\Phi_{-, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{-, x_0}(0)$ for
all $t \in [0, T]$. -/
theorem riemannPhiMinus_le_on_exteriorDomainMinus {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 := by
  have hle := riemannPhiMinus_le_half_on_exteriorDomainMinus hγ ha hsol hx₀ hc_lo ht
  have hK := (riemannHalfBoundConst_pos γ Ca).le
  have hΦ0 := riemannPhiMinus_nonneg γ u v x₀ 0
  rw [riemannBoundConst_eq_two_mul]
  nlinarith

/-- Regional two-sided exterior Riemann-invariant estimate: for any vacuum-separated classical
Euler solution ($\gamma > 1$) satisfying $c(1)/4 \le c(u(\sigma, y))$ on $\Omega(\sigma)$, one has
$\Phi(t) \le C_\Phi(\gamma, C_a) \Phi(0)$ for all $t \in [0, T]$. -/
theorem riemannPhi_le_on_exteriorDomain {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomain γ u σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhi γ u v t ≤ riemannBoundConst γ Ca * riemannPhi γ u v 0 := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hplus := riemannPhiPlus_le_half_on_exteriorDomainPlus hγ ha hsol le_rfl
    (fun σ hσ y hy ↦ hc_lo σ hσ y
      (mem_exteriorDomain_iff.mpr (Or.inl (mem_exteriorDomainPlus_iff.mp hy)))) ht
  have hminus := riemannPhiMinus_le_half_on_exteriorDomainMinus hγ ha hsol le_rfl
    (fun σ hσ y hy ↦ hc_lo σ hσ y
      (mem_exteriorDomain_iff.mpr (Or.inr (mem_exteriorDomainMinus_iff.mp hy)))) ht
  have hr_u := setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
    (exteriorDomainMinus_nonempty γ u 0 t)
    (bddAbove_riemannR_image hγ hsol ht _) (bddAbove_riemannR_image hγ hsol ht _)
  have hs_u := setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
    (exteriorDomainMinus_nonempty γ u 0 t)
    (bddAbove_riemannS_image hγ hsol ht _) (bddAbove_riemannS_image hγ hsol ht _)
  have hmax_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : max p q ≤ p + q :=
    max_le (le_add_of_nonneg_right hq) (le_add_of_nonneg_left hp)
  have hΦt_le : riemannPhi γ u v t ≤ riemannPhiPlus γ u v 0 t + riemannPhiMinus γ u v 0 t := by
    rw [riemannPhi_def, exteriorDomain_eq_union, hr_u, hs_u, riemannPhiPlus_def,
      riemannPhiMinus_def]
    linarith [hmax_le (setSupNorm_nonneg (exteriorDomainPlus γ u 0 t)
        (fun x ↦ riemannR γ (u t x) (v t x)))
      (setSupNorm_nonneg (exteriorDomainMinus γ u 0 t)
        (fun x ↦ riemannR γ (u t x) (v t x))),
      hmax_le (setSupNorm_nonneg (exteriorDomainPlus γ u 0 t)
        (fun x ↦ riemannS γ (u t x) (v t x)))
      (setSupNorm_nonneg (exteriorDomainMinus γ u 0 t)
        (fun x ↦ riemannS γ (u t x) (v t x)))]
  have hplus0_le : riemannPhiPlus γ u v 0 0 ≤ riemannPhi γ u v 0 := by
    rw [riemannPhiPlus_def, riemannPhi_def, exteriorDomain_zero]
    exact add_le_add
      (setSupNorm_mono_set (exteriorDomainPlus_nonempty γ u 0 0) (subset_univ _)
        (bddAbove_riemannR_image hγ hsol h0T univ))
      (setSupNorm_mono_set (exteriorDomainPlus_nonempty γ u 0 0) (subset_univ _)
        (bddAbove_riemannS_image hγ hsol h0T univ))
  have hminus0_le : riemannPhiMinus γ u v 0 0 ≤ riemannPhi γ u v 0 := by
    rw [riemannPhiMinus_def, riemannPhi_def, exteriorDomain_zero]
    exact add_le_add
      (setSupNorm_mono_set (exteriorDomainMinus_nonempty γ u 0 0) (subset_univ _)
        (bddAbove_riemannR_image hγ hsol h0T univ))
      (setSupNorm_mono_set (exteriorDomainMinus_nonempty γ u 0 0) (subset_univ _)
        (bddAbove_riemannS_image hγ hsol h0T univ))
  have hK := (riemannHalfBoundConst_pos γ Ca).le
  rw [riemannBoundConst_eq_two_mul]
  nlinarith

/-- Uniform right-exterior Riemann-invariant estimate for any classical $C^1_b$ Euler solution
($\gamma > 1$) satisfying $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$: for any
$x_0 \ge 0$ and $t \in [0, T]$, $\Phi_{+, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{+, x_0}(0)$. -/
theorem riemannPhiPlus_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 :=
  riemannPhiPlus_le_on_exteriorDomainPlus hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1) hx₀
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

/-- Uniform left-exterior Riemann-invariant estimate for any classical $C^1_b$ Euler solution
($\gamma > 1$) satisfying $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$: for any
$x_0 \le 0$ and $t \in [0, T]$, $\Phi_{-, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{-, x_0}(0)$. -/
theorem riemannPhiMinus_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 :=
  riemannPhiMinus_le_on_exteriorDomainMinus hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1) hx₀
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

/-- Uniform two-sided exterior Riemann-invariant estimate for any classical $C^1_b$ Euler solution
($\gamma > 1$) satisfying $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$: for all
$t \in [0, T]$, $\Phi(t) \le C_\Phi(\gamma, C_a) \Phi(0)$. -/
theorem riemannPhi_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhi γ u v t ≤ riemannBoundConst γ Ca * riemannPhi γ u v 0 :=
  riemannPhi_le_on_exteriorDomain hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1)
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

end RiemannInvariantEstimates

end Papers.arxiv_2212_11072
