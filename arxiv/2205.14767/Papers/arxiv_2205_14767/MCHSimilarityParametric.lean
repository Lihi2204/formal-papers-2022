module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2205_14767.MCHSimilarityBacklund
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parametric Tau-Function Solutions of the mCH Scaling Similarity ODE (Theorem 2.6)

This module formalizes Theorem 2.6 from Section 2.3 of Barnes, Hone,
Senthilvelan, and Stalin (`arXiv:2205.14767v1`): parametric representations in terms of Bäcklund
tau functions $\sigma_a, \sigma_{a-2}$, ODE satisfaction, and smooth local-inverse spacetime mCH
solutions, under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2205_14767.mchSimProfileUFromF`,
  `Papers.arxiv_2205_14767.mchSimCoordZFromTau`,
  `Papers.arxiv_2205_14767.deriv_mchSimVtildeFromP_eq_log_tau_deriv2`,
  `Papers.arxiv_2205_14767.mchSimParametric_solves_thirdOrderODE`,
  `Papers.arxiv_2205_14767.mchSimParametric_tau_solves_thirdOrderODE`,
  `Papers.arxiv_2205_14767.mchSimParametric_localInverse_solves_mch`.

## Source correspondence
* Section 2.3, (2.68)–(2.71), Theorem 2.6: `mchSimProfileUFromF`,
  `mchSimCoordZFromTau`, `deriv_mchSimVtildeFromP_eq_log_tau_deriv2`,
  `hasDerivAt_mchSimCoordZFromTau_of_tau_logDeriv`, `mchSimParametric_solves_thirdOrderODE`,
  `mchSimParametric_tau_solves_thirdOrderODE`, `mchSimParametric_localInverse_solves_mch`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2205_14767
open Filter Topology
open scoped ContDiff

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by convert hf.pow 2 using 1; ring
private theorem hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x := hf.neg
private theorem hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private theorem hasDerivAt_comp' (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := hf.comp x hg
private theorem eq_of_hasDerivAt_eventuallyEq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f =ᶠ[𝓝 x] g) : f' = g' :=
  hf.unique (hg.congr_of_eventuallyEq h)
private theorem diffAt_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hf.of_le hn).differentiableAt one_ne_zero
private theorem diffAt_deriv_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.of_le hn).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero
private theorem diffAt_deriv2_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 3 ≤ n) : DifferentiableAt ℝ (deriv (deriv f)) x :=
  (((hf.of_le hn).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem contDiffAt_three_diffs {U : ℝ → ℝ} {z : ℝ} (h : ContDiffAt ℝ 3 U z) :
    DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z :=
  ⟨diffAt_of_contDiffAt h (by norm_num), diffAt_deriv_of_contDiffAt h (by norm_num),
    diffAt_deriv2_of_contDiffAt h le_rfl⟩
private theorem contDiffAt_eventually_three_diffs {U : ℝ → ℝ} {z₀ : ℝ}
    (h : ContDiffAt ℝ ∞ U z₀) :
    ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z :=
  ((h.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hz ↦
    ⟨diffAt_of_contDiffAt hz (by norm_num), diffAt_deriv_of_contDiffAt hz (by norm_num),
      diffAt_deriv2_of_contDiffAt hz le_rfl⟩

/-- Parametric similarity profile $U(Z) = \frac{Z}{2(F(Z) + \alpha)}(\tfrac{1}{2}F''(Z) + 1)$. -/
@[expose, simp, grind =] noncomputable def mchSimProfileUFromF (α : ℝ) (F : ℝ → ℝ)
    (Z : ℝ) : ℝ :=
  Z / (2 * (F Z + α)) * (1 / 2 * deriv (deriv F) Z + 1)
/-- Definitional formula for `mchSimProfileUFromF`. -/
@[simp, grind =] theorem mchSimProfileUFromF_def (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) :
    mchSimProfileUFromF α F Z =
      Z / (2 * (F Z + α)) * (1 / 2 * deriv (deriv F) Z + 1) := rfl
/-- Identity $P(Z) = U(Z) - \tfrac{1}{2}F'(Z)$ for `mchSimPFromF` and `mchSimProfileUFromF`. -/
theorem mchSimPFromF_eq_mchSimProfileUFromF_sub (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) :
    mchSimPFromF α F Z = mchSimProfileUFromF α F Z - 1 / 2 * deriv F Z := by simp
/-- Parametric similarity coordinate $z(Z) = 2\log\sigma_a(Z) - 2\log\sigma_{a-2}(Z) + c_0$. -/
@[expose, simp, grind =] noncomputable def mchSimCoordZFromTau (σ_a σ_am2 : ℝ → ℝ)
    (c₀ Z : ℝ) : ℝ :=
  2 * Real.log (σ_a Z) - 2 * Real.log (σ_am2 Z) + c₀
/-- Definitional formula for `mchSimCoordZFromTau`. -/
@[simp, grind =] theorem mchSimCoordZFromTau_def (σ_a σ_am2 : ℝ → ℝ) (c₀ Z : ℝ) :
    mchSimCoordZFromTau σ_a σ_am2 c₀ Z =
      2 * Real.log (σ_a Z) - 2 * Real.log (σ_am2 Z) + c₀ := rfl
/-- Derivative of `mchSimCoordZFromTau` as the scaled tau-ratio logarithmic derivative. -/
theorem deriv_mchSimCoordZFromTau (σ_a σ_am2 : ℝ → ℝ) (c₀ Z : ℝ)
    (hσa : σ_a Z ≠ 0) (hσam2 : σ_am2 Z ≠ 0)
    (hda : DifferentiableAt ℝ σ_a Z) (hdam2 : DifferentiableAt ℝ σ_am2 Z) :
    deriv (mchSimCoordZFromTau σ_a σ_am2 c₀) Z =
      2 * (deriv σ_a Z / σ_a Z - deriv σ_am2 Z / σ_am2 Z) := by
  have h := (hasDerivAt_sub' ((hda.hasDerivAt.log hσa).const_mul 2)
    ((hdam2.hasDerivAt.log hσam2).const_mul 2)).add_const c₀
  rw [show mchSimCoordZFromTau σ_a σ_am2 c₀ =
    fun W ↦ 2 * Real.log (σ_a W) - 2 * Real.log (σ_am2 W) + c₀ from rfl, h.deriv]; ring
/-- Second-derivative tau identity (`\label{vtau}` differentiated): when $\bar{V}$ and $\bar{V}_-$
are given by tau functions $\sigma_a$ and $\sigma_{a-2}$,
$\tilde{v}'(Z) = \frac{\mathrm{d}^2}{\mathrm{d}Z^2}\big(2\log(\sigma_a(Z)/\sigma_{a-2}(Z))\big)$. -/
theorem deriv_mchSimVtildeFromP_eq_log_tau_deriv2 (a : ℝ) (P σ_a σ_am2 : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hPmZ : mchSimBacklundMinus a P Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0) (hPODE : mchSimPainleveIIIODE a P Z)
    (hσaZ : σ_a Z ≠ 0) (hσam2Z : σ_am2 Z ≠ 0)
    (hσa1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ σ_a Y)
    (hσam21 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ σ_am2 Y)
    (hσa2 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (σ_a Y))) Z)
    (hσam22 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (σ_am2 Y))) Z)
    (hτa : IsMCHKdVTau (mchSimReducedKdVField a P) σ_a Z)
    (hτam2 : IsMCHKdVTau (mchSimReducedKdVField (a - 2) (mchSimBacklundMinus a P)) σ_am2 Z) :
    deriv (mchSimVtildeFromP P) Z =
      deriv (deriv (fun Y ↦ 2 * Real.log (σ_a Y / σ_am2 Y))) Z := by
  have hrel := deriv_mchSimVtildeFromP_eq_sub_reducedKdVField a P Z hZ hPZ hPmZ hP hP1 hPm hODE
    hPODE
  rw [isMCHKdVTau_iff] at hτa hτam2
  have hσa_ev := hσa1.self_of_nhds.continuousAt.eventually_ne hσaZ
  have hσam2_ev := hσam21.self_of_nhds.continuousAt.eventually_ne hσam2Z
  have hd1 : deriv (fun Y ↦ 2 * Real.log (σ_a Y / σ_am2 Y)) =ᶠ[𝓝 Z]
      fun W ↦ 2 * deriv (fun Y ↦ Real.log (σ_a Y)) W -
        2 * deriv (fun Y ↦ Real.log (σ_am2 Y)) W := by
    filter_upwards [hσa_ev.eventually_nhds, hσam2_ev.eventually_nhds, hσa1, hσam21] with
      W hWa hWam2 hWda hWdam2
    have hlog_ev : (fun Y ↦ 2 * Real.log (σ_a Y / σ_am2 Y)) =ᶠ[𝓝 W]
        fun Y ↦ 2 * Real.log (σ_a Y) - 2 * Real.log (σ_am2 Y) := by
      filter_upwards [hWa, hWam2] with Y hYa hYam2; rw [Real.log_div hYa hYam2]; ring
    rw [hlog_ev.deriv_eq]
    have hd_a := hWda.hasDerivAt.log hWa.self_of_nhds
    have hd_am2 := hWdam2.hasDerivAt.log hWam2.self_of_nhds
    exact (hasDerivAt_sub' ((hd_a.congr_deriv hd_a.deriv.symm).const_mul 2)
      ((hd_am2.congr_deriv hd_am2.deriv.symm).const_mul 2)).deriv
  rw [hd1.deriv_eq, (hasDerivAt_sub' (hσa2.hasDerivAt.const_mul 2)
    (hσam22.hasDerivAt.const_mul 2)).deriv]; linarith
/-- Hodograph coordinate derivative $\frac{\mathrm{d}z}{\mathrm{d}Z} = \tilde{v}(Z)$ from the
tau-function logarithmic derivative relation. -/
theorem hasDerivAt_mchSimCoordZFromTau_of_tau_logDeriv (α : ℝ) (P σ_a σ_am2 : ℝ → ℝ)
    (c₀ Z : ℝ) (hZ : Z ≠ 0) (hσa : σ_a Z ≠ 0) (hσam2 : σ_am2 Z ≠ 0)
    (hdσa : DifferentiableAt ℝ σ_a Z) (hdσam2 : DifferentiableAt ℝ σ_am2 Z)
    (hvt : mchSimVtildeFromP P Z = 2 * deriv (fun W ↦ Real.log (σ_a W / σ_am2 W)) Z) :
    HasDerivAt (mchSimCoordZFromTau σ_a σ_am2 c₀) (mchSimVtildeFromP P Z) Z ∧
      mchSimVtildeFromF α (mchSimFFromP α P) Z = mchSimVtildeFromP P Z := by
  have hd_ratio : deriv (fun W ↦ Real.log (σ_a W / σ_am2 W)) Z =
      deriv σ_a Z / σ_a Z - deriv σ_am2 Z / σ_am2 Z := by
    have hdiv := hasDerivAt_div' hdσa.hasDerivAt hdσam2.hasDerivAt hσam2
    rw [(hdiv.log (div_ne_zero hσa hσam2)).deriv]; field_simp [hσa, hσam2]
  have hdz : HasDerivAt (mchSimCoordZFromTau σ_a σ_am2 c₀) (mchSimVtildeFromP P Z) Z := by
    rw [show mchSimCoordZFromTau σ_a σ_am2 c₀ =
      fun W ↦ 2 * Real.log (σ_a W) - 2 * Real.log (σ_am2 W) + c₀ from rfl]
    refine ((hasDerivAt_sub' ((hdσa.hasDerivAt.log hσa).const_mul 2)
      ((hdσam2.hasDerivAt.log hσam2).const_mul 2)).add_const c₀).congr_deriv ?_
    rw [hvt, hd_ratio]; ring
  exact ⟨hdz, mchSimVtildeFromF_mchSimFFromP α P hZ⟩
/-- Parametric solution theorem for the mCH scaling similarity ODE: if $F$ solves
`mchSimSecondDegreeFODE α F` near $Z$ and $(U(z), z(Z))$ is given by `mchSimProfileUFromF` and
`mchSimVtildeFromF`, then $U$ solves both mCH similarity ODEs at $z(Z)$. -/
theorem mchSimParametric_solves_thirdOrderODE (α : ℝ) (F U z : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hFα : F Z + α ≠ 0) (hU : DifferentiableAt ℝ U (z Z))
    (hU1 : DifferentiableAt ℝ (deriv U) (z Z)) (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (z Z))
    (hz : DifferentiableAt ℝ z Z)
    (hparam : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ F W + α ≠ 0 ∧ 1 / 2 * deriv (deriv F) W + 1 ≠ 0 ∧
      DifferentiableAt ℝ F W ∧ DifferentiableAt ℝ (deriv F) W ∧
      DifferentiableAt ℝ (mchSimPFromF α F) W ∧ DifferentiableAt ℝ z W ∧
      DifferentiableAt ℝ U (z W) ∧ DifferentiableAt ℝ (deriv U) (z W) ∧
      U (z W) = mchSimProfileUFromF α F W ∧ deriv z W = mchSimVtildeFromF α F W ∧
      mchSimSecondDegreeFODE α F W) :
    mchSimMomentumResidual α U (z Z) = 0 ∧ mchSimThirdOrderResidual α U (z Z) = 0 := by
  have hvt_ne : ∀ {W : ℝ}, W ≠ 0 → F W + α ≠ 0 → mchSimVtildeFromF α F W ≠ 0 := fun hW hFWα ↦
    mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hW)) hFWα
  have hU'_ev : ∀ᶠ W in 𝓝 Z, deriv U (z W) = 1 / 2 * deriv F W := by
    filter_upwards [hparam, hparam.eventually_nhds] with W
      ⟨hW, hFWα, hF2W, hFd, hF1d, hPd, hzd, hUd, _, _, hzW, _⟩ hW_ev
    have hP'W := deriv_mchSimPFromF_of_secondDegreeFODE α F W hW hFWα hF2W hFd hF1d hPd
      (hW_ev.mono fun X hX ↦ ⟨hX.1, hX.2.1, hX.2.2.2.2.2.2.2.2.2.2.2⟩)
    have h_rhs : HasDerivAt (mchSimProfileUFromF α F)
        (deriv (mchSimPFromF α F) W + 1 / 2 * deriv (deriv F) W) W := by
      rw [show mchSimProfileUFromF α F = fun X ↦ mchSimPFromF α F X + 1 / 2 * deriv F X by
        ext X; simp [mchSimProfileUFromF]]
      exact hasDerivAt_add' hPd.hasDerivAt (hF1d.hasDerivAt.const_mul (1 / 2))
    have h_eq_d := eq_of_hasDerivAt_eventuallyEq
      (hasDerivAt_comp' W hUd.hasDerivAt hzd.hasDerivAt) h_rhs
      (hW_ev.mono fun X hX ↦ hX.2.2.2.2.2.2.2.2.2.1)
    apply mul_right_cancel₀ (hzW ▸ hvt_ne hW hFWα)
    rw [h_eq_d, show deriv (mchSimPFromF α F) W =
      1 + (-2 * mchSimPFromF α F W * (F W + α) / W) by linarith [hP'W], hzW]
    simp only [mchSimPFromF_def, mchSimVtildeFromF_def]; field_simp [hW, hFWα]; ring
  have h_ev : ∀ᶠ W in 𝓝 Z,
      U (z W) - deriv (deriv U) (z W) = W / (2 * (F W + α)) ∧
      (U (z W) - deriv (deriv U) (z W)) * (U (z W) ^ 2 - deriv U (z W) ^ 2 + α) = 1 / 2 * W := by
    filter_upwards [hparam, hU'_ev, hU'_ev.eventually_nhds] with W
      ⟨hW, hFWα, _, _, hF1d, _, hzd, _, hU1d, hUW, hzW, hFODE⟩ hU'W hU'W_ev
    have hU''W := eq_of_hasDerivAt_eventuallyEq
      (hasDerivAt_comp' W hU1d.hasDerivAt hzd.hasDerivAt)
      (hF1d.hasDerivAt.const_mul (1 / 2 : ℝ)) hU'W_ev
    have hMW : U (z W) - deriv (deriv U) (z W) = W / (2 * (F W + α)) := by
      apply mul_right_cancel₀ (hzW ▸ hvt_ne hW hFWα)
      rw [sub_mul, hUW, hU''W, hzW]; simp only [mchSimProfileUFromF, mchSimVtildeFromF_def]
      field_simp [hW, hFWα]; ring
    have hFW_eq : U (z W) ^ 2 - deriv U (z W) ^ 2 = F W := by
      rw [mchSimSecondDegreeFODE_def] at hFODE; rw [hUW, hU'W]; dsimp [mchSimProfileUFromF]
      rw [mul_pow, hFODE]; field_simp [hW, hFWα]; ring
    refine ⟨hMW, ?_⟩; rw [hMW, hFW_eq]; field_simp [hFWα]
  have hG : DifferentiableAt ℝ
      (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 + α)) (z Z) :=
    (hU.sub hU2).mul (((hU.pow 2).sub (hU1.pow 2)).add (differentiableAt_const α))
  have h_dG := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_comp' Z hG.hasDerivAt hz.hasDerivAt)
    ((hasDerivAt_id' Z).const_mul (1 / 2 : ℝ)) (h_ev.mono fun W hW ↦ hW.2)
  have hzZ_eq : deriv z Z = mchSimVtildeFromF α F Z := hparam.self_of_nhds.2.2.2.2.2.2.2.2.2.2.1
  have h_mom : mchSimMomentumResidual α U (z Z) = 0 := by
    rw [← mchSimMomentumResidual_eq_deriv_compact α U (z Z) hU hU1 hU2]
    apply mul_right_cancel₀ (hzZ_eq ▸ hvt_ne hZ hFα)
    rw [sub_mul, h_dG, h_ev.self_of_nhds.1, hzZ_eq, mchSimVtildeFromF_def]
    field_simp [hZ, hFα]; ring
  exact ⟨h_mom, (mchSimThirdOrderResidual_eq_mchSimMomentumResidual α U (z Z) hU hU2).trans h_mom⟩
private theorem mchSimParametric_of_painleveIII_solves_thirdOrderODE (α : ℝ) (P U z : ℝ → ℝ)
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hPZ₀ : P Z₀ ≠ 0) (hP'Z₀ : deriv P Z₀ ≠ 1)
    (hP1 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ P W)
    (hP2 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv P) W)
    (hode : ∀ᶠ W in 𝓝 Z₀, mchSimPainleveIIIODE (mchSimParamA α) P W)
    (hz : ∀ᶠ W in 𝓝 Z₀, HasDerivAt z (mchSimVtildeFromP P W) W)
    (hU1 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ U (z W))
    (hU2 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (z W))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (z Z₀))
    (hparam : ∀ᶠ W in 𝓝 Z₀, U (z W) = mchSimProfileUFromF α (mchSimFFromP α P) W) :
    mchSimMomentumResidual α U (z Z₀) = 0 ∧ mchSimThirdOrderODE α U (z Z₀) := by
  set F := mchSimFFromP α P
  have hP_ne : ∀ᶠ W in 𝓝 Z₀, P W ≠ 0 := hP1.self_of_nhds.continuousAt.eventually_ne hPZ₀
  have hP'1_ne : ∀ᶠ W in 𝓝 Z₀, deriv P W ≠ 1 := hP2.self_of_nhds.continuousAt.eventually_ne hP'Z₀
  have hP_all : ∀ᶠ Y in 𝓝 Z₀, Y ≠ 0 ∧ P Y ≠ 0 ∧ DifferentiableAt ℝ P Y ∧
      DifferentiableAt ℝ (deriv P) Y ∧ mchSimPainleveIIIODE (2 * α + 1) P Y := by
    filter_upwards [eventually_ne_nhds hZ₀, hP_ne, hP1, hP2, hode] with Y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, by rwa [← mchSimParamA_def]⟩
  have hF_diff : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ F W := by
    filter_upwards [hP_ne, hP1, hP2] with W hPW hPd hP1d
    rw [show F = fun Y ↦ (-Y * (deriv P Y - 1)) / (2 * P Y) - α by
      ext Y; simp [F, div_mul_eq_mul_div]]
    exact ((differentiableAt_id.neg.mul (hP1d.sub (differentiableAt_const 1))).div
      (hPd.const_mul 2) (mul_ne_zero two_ne_zero hPW)).sub (differentiableAt_const α)
  have hF'_eq : ∀ᶠ W in 𝓝 Z₀, deriv F W = F W / P W - P W := by
    filter_upwards [hP_all] with W ⟨hW, hPW, hPd, hP1d, hPODE⟩
    rw [deriv_mchSimFFromP_of_painleveIIIODE α (2 * α + 1) P W hW hPW hPd hP1d hPODE]; ring
  have hF1_diff : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv F) W := by
    filter_upwards [hP_ne, hP1, hF_diff, hF'_eq.eventually_nhds] with W hPW hPd hFd hFeq
    exact ((hFd.div hPd hPW).sub hPd).congr_of_eventuallyEq hFeq
  have hU_ev : ∀ᶠ W in 𝓝 Z₀, U (z W) = P W + 1 / 2 * deriv F W := by
    filter_upwards [hP_all, hP'1_ne, hP_all.eventually_nhds, hparam] with
      W ⟨hW, hPW, hPd, hP1d, _⟩ hP'W hPW_ev hUW
    rw [hUW, eq_add_of_sub_eq (mchSimPFromF_eq_mchSimProfileUFromF_sub α F W).symm,
      mchSimPFromF_mchSimFFromP α (2 * α + 1) P W hW hPW hP'W hPd hP1d hPW_ev]
  have hU'_ev : ∀ᶠ W in 𝓝 Z₀, deriv U (z W) = 1 / 2 * deriv F W := by
    filter_upwards [hP_all, hP'1_ne, hP_all.eventually_nhds, hF1_diff,
      hF'_eq, hz, hU1, hU_ev.eventually_nhds] with
      W ⟨hW, hPW, hPd, hP1d, _⟩ hP'W hPW_ev hF1d hF'W hzW hUd hUWev
    have hF2 := deriv_deriv_mchSimFFromP_of_painleveIIIODE α (2 * α + 1) P W hW hPW hPd hP1d
      hPW_ev
    change 1 / 2 * deriv (deriv F) W + 1 =
      2 * (F W + α) / W * (P W + 1 / 2 * deriv F W) at hF2
    have h_eq := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_comp' W hUd.hasDerivAt hzW)
      (hasDerivAt_add' hPd.hasDerivAt (hF1d.hasDerivAt.const_mul (1 / 2))) hUWev
    have hFα : F W + α = -W * (deriv P W - 1) / (2 * P W) := by
      simp only [F, mchSimFFromP_def]; field_simp [hPW]; ring
    have hF2' : deriv (deriv F) W = 4 * (F W + α) / W * (P W + 1 / 2 * deriv F W) - 2 := by
      linear_combination 2 * hF2
    rw [hF2', hFα, hF'W, mchSimVtildeFromP_def] at h_eq
    field_simp [hW, hPW] at h_eq
    have h_eq' : (2 * deriv U (z W) * P W) * (deriv P W - 1) =
        (F W - P W ^ 2) * (deriv P W - 1) := by
      linear_combination -h_eq / 4
    have h_eq'' := mul_right_cancel₀ (sub_ne_zero.mpr hP'W) h_eq'
    rw [hF'W]; field_simp [hPW]; linear_combination h_eq''
  have hvt_aux : ∀ {W : ℝ}, W ≠ 0 → P W ≠ 0 → deriv P W ≠ 1 →
      F W + α ≠ 0 ∧ mchSimVtildeFromP P W = 2 * (F W + α) / W ∧ mchSimVtildeFromP P W ≠ 0 := by
    intro W hW hPW hP'W
    have h1 : F W + α ≠ 0 := by
      simp only [F, mchSimFFromP_def, sub_add_cancel]
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hW) (mul_ne_zero two_ne_zero hPW))
        (sub_ne_zero.mpr hP'W)
    have h2 : mchSimVtildeFromP P W = 2 * (F W + α) / W := by
      simp only [F, mchSimVtildeFromP_def, mchSimFFromP_def]; field_simp [hW, hPW]; ring
    exact ⟨h1, h2, h2 ▸ div_ne_zero (mul_ne_zero two_ne_zero h1) hW⟩
  have h_ev : ∀ᶠ W in 𝓝 Z₀,
      U (z W) - deriv (deriv U) (z W) = W / (2 * (F W + α)) ∧
      (U (z W) - deriv (deriv U) (z W)) * (U (z W) ^ 2 - deriv U (z W) ^ 2 + α) = 1 / 2 * W := by
    filter_upwards [hP_all, hP'1_ne, hP_all.eventually_nhds, hF1_diff,
      hF'_eq, hz, hU2, hU_ev, hU'_ev, hU'_ev.eventually_nhds] with
      W ⟨hW, hPW, hPd, hP1d, _⟩ hP'W hPW_ev hF1d hF'W hzW hU2d hUW hU'W hU'Wev
    have hF2 := deriv_deriv_mchSimFFromP_of_painleveIIIODE α (2 * α + 1) P W hW hPW hPd hP1d
      hPW_ev
    change 1 / 2 * deriv (deriv F) W + 1 =
      2 * (F W + α) / W * (P W + 1 / 2 * deriv F W) at hF2
    have h_eq := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_comp' W hU2d.hasDerivAt hzW)
      (hF1d.hasDerivAt.const_mul (1 / 2)) hU'Wev
    obtain ⟨hFα_ne, hvt_eq, hvt_ne⟩ := hvt_aux hW hPW hP'W
    have hMW : U (z W) - deriv (deriv U) (z W) = W / (2 * (F W + α)) := by
      apply mul_right_cancel₀ hvt_ne
      rw [sub_mul, h_eq, hvt_eq,
        show 1 / 2 * deriv (deriv F) W = 2 * (F W + α) / W * (P W + 1 / 2 * deriv F W) - 1 by
          linarith [hF2], ← hUW]
      field_simp [hW, hFα_ne]; ring
    have hFW_eq : U (z W) ^ 2 - deriv U (z W) ^ 2 + α = F W + α := by
      rw [hUW, hU'W, hF'W]; field_simp [hPW]; ring
    refine ⟨hMW, ?_⟩; rw [hMW, hFW_eq]; field_simp [hFα_ne]
  have hG : DifferentiableAt ℝ
      (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 + α)) (z Z₀) :=
    ((hU1.self_of_nhds).sub hU3).mul
      ((((hU1.self_of_nhds).pow 2).sub ((hU2.self_of_nhds).pow 2)).add (differentiableAt_const α))
  have h_dG := eq_of_hasDerivAt_eventuallyEq
    (hasDerivAt_comp' Z₀ hG.hasDerivAt hz.self_of_nhds)
    ((hasDerivAt_id' Z₀).const_mul (1 / 2 : ℝ)) (h_ev.mono fun W hW ↦ hW.2)
  obtain ⟨hFα₀, hvt₀, hvt₀_ne⟩ := hvt_aux hZ₀ hPZ₀ hP'Z₀
  have h_mom : mchSimMomentumResidual α U (z Z₀) = 0 := by
    rw [← mchSimMomentumResidual_eq_deriv_compact α U (z Z₀) hU1.self_of_nhds
      hU2.self_of_nhds hU3]
    apply mul_right_cancel₀ hvt₀_ne
    rw [sub_mul, h_dG, h_ev.self_of_nhds.1, hvt₀]; field_simp [hZ₀, hFα₀]; ring
  exact ⟨h_mom,
    (mchSimThirdOrderResidual_eq_mchSimMomentumResidual α U (z Z₀) hU1.self_of_nhds hU3).trans
      h_mom⟩
/-- Theorem 2.6 (`\label{mchmain}`, `\label{vtau}`–`\label{zsimmch}`): for any parameter
$\alpha \in \mathbb{R}$, Painlevé III transcendent $P$ with $a = 2\alpha + 1$ near $Z_0 \neq 0$,
and Bäcklund-related tau functions $\sigma_a, \sigma_{a-2}$ with
$\tilde{v}(Z) = \frac{\mathrm{d}}{\mathrm{d}Z}(2\log(\sigma_a(Z)/\sigma_{a-2}(Z)))$, a profile
$U(z(Z)) = \mathrm{mchSimProfileUFromF}(\alpha, \mathrm{mchSimFFromP}(\alpha, P), Z)$ along
$z(Z) = 2\log\sigma_a(Z) - 2\log\sigma_{a-2}(Z) + c_0$ solves both mCH similarity ODEs at
$z(Z_0)$. -/
theorem mchSimParametric_tau_solves_thirdOrderODE (α : ℝ) (P U σ_a σ_am2 : ℝ → ℝ) (c₀ : ℝ)
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hPZ₀ : P Z₀ ≠ 0) (hP'Z₀ : deriv P Z₀ ≠ 1)
    (hP1 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ P W)
    (hP2 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv P) W)
    (hode : ∀ᶠ W in 𝓝 Z₀, mchSimPainleveIIIODE (mchSimParamA α) P W)
    (hτ : ∀ᶠ W in 𝓝 Z₀, σ_a W ≠ 0 ∧ σ_am2 W ≠ 0 ∧
      DifferentiableAt ℝ σ_a W ∧ DifferentiableAt ℝ σ_am2 W ∧
      mchSimVtildeFromP P W = deriv (fun Y ↦ 2 * Real.log (σ_a Y / σ_am2 Y)) W)
    (hU1 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ U (mchSimCoordZFromTau σ_a σ_am2 c₀ W))
    (hU2 : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (mchSimCoordZFromTau σ_a σ_am2 c₀ W))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (mchSimCoordZFromTau σ_a σ_am2 c₀ Z₀))
    (hparam : ∀ᶠ W in 𝓝 Z₀,
      U (mchSimCoordZFromTau σ_a σ_am2 c₀ W) =
        mchSimProfileUFromF α (mchSimFFromP α P) W) :
    mchSimMomentumResidual α U (mchSimCoordZFromTau σ_a σ_am2 c₀ Z₀) = 0 ∧
      mchSimThirdOrderODE α U (mchSimCoordZFromTau σ_a σ_am2 c₀ Z₀) := by
  have hz : ∀ᶠ W in 𝓝 Z₀,
      HasDerivAt (mchSimCoordZFromTau σ_a σ_am2 c₀) (mchSimVtildeFromP P W) W := by
    filter_upwards [eventually_ne_nhds hZ₀, hτ] with W hW ⟨h1, h2, hd1, hd2, hvt⟩
    rw [deriv_const_mul_field] at hvt
    exact (hasDerivAt_mchSimCoordZFromTau_of_tau_logDeriv α P σ_a σ_am2 c₀ W hW h1 h2 hd1 hd2
      hvt).1
  exact mchSimParametric_of_painleveIII_solves_thirdOrderODE α P U
    (mchSimCoordZFromTau σ_a σ_am2 c₀) hZ₀ hPZ₀ hP'Z₀ hP1 hP2 hode hz hU1 hU2 hU3 hparam
private theorem contDiffAt_infty_of_hasDerivAt_smooth {f g : ℝ → ℝ} {Z₀ : ℝ}
    (hderiv : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt f (g Y) Y) (hg : ContDiffAt ℝ ∞ g Z₀) :
    ContDiffAt ℝ ∞ f Z₀ := by
  rw [contDiffAt_infty]; intro n
  have hsucc : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f Z₀ := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun Y ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (g Y),
      ⟨{Y | HasDerivAt f (g Y) Y}, hderiv, fun Y hY ↦ hY.hasFDerivAt⟩, ?_⟩
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp Z₀
      (hg.of_le (by simp))
  exact hsucc.of_le le_self_add
/-- Smooth local-inverse corollary of Theorem 2.6: given a local $C^\infty$ Painlevé III
solution $P$ with $a = 2\alpha + 1$ near $Z_0 \neq 0$ ($P(Z_0) \neq 0$, $P'(Z_0) \neq 1$) and a
hodograph map $z_{\mathrm{param}}$ with $z_{\mathrm{param}}'(Y) = \tilde{v}(Y)$ near $Z_0$,
local coordinate inversion (`ContDiffAt.to_localInverse`) constructs a $C^\infty$ profile $U$
near $z_0 = z_{\mathrm{param}}(Z_0)$ solving `mchSimThirdOrderODE α U` and both mCH PDE forms. -/
theorem mchSimParametric_localInverse_solves_mch (α : ℝ) (P z_param : ℝ → ℝ) {Z₀ : ℝ}
    (hZ₀ : Z₀ ≠ 0) (hPZ₀ : P Z₀ ≠ 0) (hP'Z₀ : deriv P Z₀ ≠ 1)
    (hP_smooth : ContDiffAt ℝ ∞ P Z₀)
    (hode : ∀ᶠ Y in 𝓝 Z₀, mchSimPainleveIIIODE (mchSimParamA α) P Y)
    (hz : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt z_param (mchSimVtildeFromP P Y) Y) :
    ∃ (U : ℝ → ℝ) (V : Set ℝ),
      V ∈ 𝓝 (z_param Z₀) ∧
      ContDiffAt ℝ ∞ U (z_param Z₀) ∧
      (∀ᶠ Z in 𝓝 Z₀, U (z_param Z) = mchSimProfileUFromF α (mchSimFFromP α P) Z) ∧
      (∀ z ∈ V, mchSimThirdOrderODE α U z) ∧
      (∀ x t : ℝ, 0 < t → mchSimCoord α x t ∈ V →
        mchMomentumResidual (mchSimAnsatz α U) x t = 0 ∧
          mchExpandedResidual (mchSimAnsatz α U) x t = 0) := by
  have hP'_smooth : ContDiffAt ℝ ∞ (deriv P) Z₀ :=
    hP_smooth.derivWithin (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hvt_smooth : ContDiffAt ℝ ∞ (mchSimVtildeFromP P) Z₀ := by
    rw [show mchSimVtildeFromP P = fun Y ↦ -(deriv P Y - 1) / P Y from rfl]
    exact ((hP'_smooth.sub contDiffAt_const).neg).div hP_smooth hPZ₀
  have hvt₀ : mchSimVtildeFromP P Z₀ ≠ 0 := by
    rw [mchSimVtildeFromP_def]; exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hP'Z₀)) hPZ₀
  have hz_smooth : ContDiffAt ℝ ∞ z_param Z₀ :=
    contDiffAt_infty_of_hasDerivAt_smooth hz hvt_smooth
  set f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (mchSimVtildeFromP P Z₀) hvt₀)
  have hf' : HasFDerivAt z_param (f' : ℝ →L[ℝ] ℝ) Z₀ := by
    refine hz.self_of_nhds.hasFDerivAt.congr_fderiv ?_
    ext; simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set z_inv := hz_smooth.localInverse hf' hn0
  have hz_inv_smooth : ContDiffAt ℝ ∞ z_inv (z_param Z₀) := hz_smooth.to_localInverse hf' hn0
  have hz_inv_at : z_inv (z_param Z₀) = Z₀ := hz_smooth.localInverse_apply_image hf' hn0
  have hstrict := hz_smooth.hasStrictFDerivAt hf' hn0
  have hF_smooth : ContDiffAt ℝ ∞ (mchSimFFromP α P) Z₀ := by
    rw [show mchSimFFromP α P = fun Y ↦ (-Y * (deriv P Y - 1)) / (2 * P Y) - α by
      ext Y; simp [div_mul_eq_mul_div]]
    exact ((contDiffAt_id.neg.mul (hP'_smooth.sub contDiffAt_const)).div
      (contDiffAt_const.mul hP_smooth) (mul_ne_zero two_ne_zero hPZ₀)).sub contDiffAt_const
  have hP2_ev : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ P Y ∧ DifferentiableAt ℝ (deriv P) Y :=
    ((hP_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h ↦
      ⟨diffAt_of_contDiffAt h (by norm_num), diffAt_deriv_of_contDiffAt h le_rfl⟩
  have hP_all : ∀ᶠ Y in 𝓝 Z₀, Y ≠ 0 ∧ P Y ≠ 0 ∧ DifferentiableAt ℝ P Y ∧
      DifferentiableAt ℝ (deriv P) Y ∧ mchSimPainleveIIIODE (2 * α + 1) P Y := by
    filter_upwards [eventually_ne_nhds hZ₀, hP_smooth.continuousAt.eventually_ne hPZ₀,
      hP2_ev, hode] with Y h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, by rwa [← mchSimParamA_def]⟩
  have hU_prof_eq : mchSimProfileUFromF α (mchSimFFromP α P) =ᶠ[𝓝 Z₀]
      fun Y ↦ P Y + 1 / 2 * (mchSimFFromP α P Y / P Y - P Y) := by
    filter_upwards [hP_all, hP'_smooth.continuousAt.eventually_ne hP'Z₀,
      hP_all.eventually_nhds] with W ⟨hW, hPW, hPd, hP1d, hPODE⟩ hP'W hPW_ev
    rw [eq_add_of_sub_eq (mchSimPFromF_eq_mchSimProfileUFromF_sub α (mchSimFFromP α P) W).symm,
      mchSimPFromF_mchSimFFromP α (2 * α + 1) P W hW hPW hP'W hPd hP1d hPW_ev,
      deriv_mchSimFFromP_of_painleveIIIODE α (2 * α + 1) P W hW hPW hPd hP1d hPODE]; ring
  have hU_prof_smooth : ContDiffAt ℝ ∞ (mchSimProfileUFromF α (mchSimFFromP α P)) Z₀ :=
    (hP_smooth.add (contDiffAt_const.mul
      ((hF_smooth.div hP_smooth hPZ₀).sub hP_smooth))).congr_of_eventuallyEq hU_prof_eq
  set U : ℝ → ℝ := fun z ↦ mchSimProfileUFromF α (mchSimFFromP α P) (z_inv z)
  have hU_smooth : ContDiffAt ℝ ∞ U (z_param Z₀) :=
    (hz_inv_at ▸ hU_prof_smooth).comp (z_param Z₀) hz_inv_smooth
  have hparam : ∀ᶠ Z in 𝓝 Z₀, U (z_param Z) = mchSimProfileUFromF α (mchSimFFromP α P) Z := by
    filter_upwards [hstrict.eventually_left_inverse] with Z hZ
      using congrArg (mchSimProfileUFromF α (mchSimFFromP α P)) hZ
  have hU3_nhds : ∀ᶠ z in 𝓝 (z_param Z₀), ContDiffAt ℝ 3 U z :=
    (hU_smooth.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hU_ev_Z :=
    hz.self_of_nhds.continuousAt.eventually (contDiffAt_eventually_three_diffs hU_smooth)
  have hode_Z : ∀ᶠ Y in 𝓝 Z₀, mchSimThirdOrderODE α U (z_param Y) := by
    filter_upwards [eventually_ne_nhds hZ₀, hP_smooth.continuousAt.eventually_ne hPZ₀,
      hP'_smooth.continuousAt.eventually_ne hP'Z₀, hP2_ev.eventually_nhds,
      hode.eventually_nhds, hz.eventually_nhds, hU_ev_Z.eventually_nhds,
      hparam.eventually_nhds] with Y hY0 hPY hP'Y hPYd hodeY hzY hUY hpY
    exact (mchSimParametric_of_painleveIII_solves_thirdOrderODE α P U z_param hY0 hPY hP'Y
      (hPYd.mono fun _ h ↦ h.1) (hPYd.mono fun _ h ↦ h.2) hodeY hzY
      (hUY.mono fun _ h ↦ h.1) (hUY.mono fun _ h ↦ h.2.1) hUY.self_of_nhds.2.2 hpY).2
  have hode_z : ∀ᶠ z in 𝓝 (z_param Z₀), mchSimThirdOrderODE α U z := by
    rw [← hstrict.map_nhds_eq_of_equiv]; exact hode_Z
  set S : Set ℝ := {z | ContDiffAt ℝ 3 U z ∧ mchSimThirdOrderODE α U z}
  have hV_nhds : interior S ∈ 𝓝 (z_param Z₀) := interior_mem_nhds.mpr (hU3_nhds.and hode_z)
  refine ⟨U, interior S, hV_nhds, hU_smooth, hparam, fun z hzV ↦ (interior_subset hzV).2,
    fun x t ht hmem ↦ ?_⟩
  have hS_xt : ∀ᶠ z in 𝓝 (mchSimCoord α x t),
      ContDiffAt ℝ 3 U z ∧ mchSimThirdOrderODE α U z :=
    mem_of_superset (isOpen_interior.mem_nhds hmem) interior_subset
  obtain ⟨hd0, hd1, hd2⟩ := contDiffAt_three_diffs hS_xt.self_of_nhds.1
  have h3rd := (mchSimThirdOrderODE_iff _ _ _).mp hS_xt.self_of_nhds.2
  exact ⟨by rw [mchMomentumResidual_mchSimAnsatz α U x t ht hd0 hd1 hd2,
      ← mchSimThirdOrderResidual_eq_mchSimMomentumResidual α U _ hd0 hd2, h3rd, mul_zero],
    by rw [mchExpandedResidual_mchSimAnsatz α U x t ht hd0 hd1 hd2, h3rd, mul_zero]⟩

end Papers.arxiv_2205_14767
