module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.SpectralProjector

import PaperLib.Analysis.Sobolev.TorusChannel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spectral Energy Budget, Energy Fluxes, and `\label{eq:enonlin}` Counterexample

Sections 6.2.1–6.2.2 of `arXiv:2206.00414v2` on `V_d = [0, 1]^d` under
standard Lean axioms: spectral energy budget ODEs (`hasDerivAt_modeEnergy`,
`hasDerivAt_shellEnergy`), fluxes `advectiveFlux` and `cubicFlux`
(`tendsto_advectiveFlux_atTop_zero`, `tendsto_cubicFlux_atTop_neg`), time-averaged budget and
flux limits (`timeAvg_shell_budget`, `tendsto_timeAvgAdvectiveFlux_atTop_zero`,
`tendsto_timeAvgCubicFlux_atTop`), and `not_spectralBudget_of_neg_activity_sign`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  `\label{subsec:seb}`, `\label{eq:flux}`.

## Formalization Notes

* `\label{eq:enonlin}` (`arxiv-2.tex:454`) prints `T_\alpha = -2\alpha \mathcal{E}(k)` with a
  minus sign, conflicting with `+\alpha \mathbf{u}`, `+T_\alpha(k)` in `\label{eq:enbudget}`
  (`arxiv-2.tex:447`), the prose, and Fig. 6(a). The exact budget has
  `T_\alpha(k) = +2 \alpha_0 \mathcal{E}(k)`, and `not_spectralBudget_of_neg_activity_sign`
  disproves the minus sign on `uniformFrozenVelocity d P e₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 5. Exact Spectral Energy Budget, Fluxes, and Time Averages -/

private lemma hasDerivAt_norm_sq_euclideanℂ {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin d)} {f' : EuclideanSpace ℂ (Fin d)} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hcomp : ∀ i : Fin d,
      HasDerivAt (fun τ ↦ ‖f τ i‖ ^ 2) (2 * (f' i * starRingEnd ℂ (f t i)).re) t := fun i ↦ by
    have hfi : HasDerivAt (fun τ ↦ f τ i) (f' i) t :=
      (PiLp.proj 2 (fun _ : Fin d ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt t hf
    have hsum := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfi).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hfi).pow 2)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    · simp [Complex.mul_re]; ring
  refine ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [EuclideanSpace.norm_sq_eq])).congr_deriv ?_
  rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply]

private lemma isSpatiallyPeriodic_directionalConvection {d : ℕ}
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsSpatiallyPeriodic 1 v) (hw : IsSpatiallyPeriodic 1 w) :
    IsSpatiallyPeriodic 1 (TauCeti.PDE.directionalConvection v w) := fun x j ↦ by
  rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply]
  have hfd : fderiv ℝ w (x + (1 : ℝ) • EuclideanSpace.single j 1) = fderiv ℝ w x := by
    have heq : (fun y ↦ w (y + (1 : ℝ) • EuclideanSpace.single j 1)) = w :=
      funext fun y ↦ hw y j
    simpa [fderiv_comp_add_right] using congrArg
      (fun g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ g x) heq
  rw [hfd, hv x j]

private lemma isSpatiallyPeriodic_gradient {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSpatiallyPeriodic 1 p) : IsSpatiallyPeriodic 1 (∇ p) := fun x j ↦ by
  ext i; rw [gradient_apply_eq_coordPartial, gradient_apply_eq_coordPartial]
  exact (hp.coordPartial i) x j

private lemma isSpatiallyPeriodic_cubic {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsSpatiallyPeriodic 1 v) :
    IsSpatiallyPeriodic 1 (fun x ↦ ‖v x‖ ^ 2 • v x) := fun x j ↦ by dsimp only; rw [hv x j]

private lemma continuous_directionalConvection_self {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 1 v) :
    Continuous (TauCeti.PDE.directionalConvection v v) := by
  have hfun : TauCeti.PDE.directionalConvection v v = fun x ↦ fderiv ℝ v x (v x) :=
    funext fun x ↦ TauCeti.PDE.directionalConvection_apply _ _ x
  rw [hfun]
  exact ((hv.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hv.continuous

/-- Modewise spectral energy balance ODE along a smooth periodic dimensionless ITT solution. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_modeEnergy {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) (n : Fin d → ℤ) :
    HasDerivAt (fun τ ↦ modeEnergy (u τ) n)
      (modeAdvectiveTransfer (u t) n - modeCubicDamping P (u t) n +
        2 * P.α₀ * modeEnergy (u t) n -
        2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2 * kModSq n * modeEnergy (u t) n) t := by
  refine (((hasDerivAt_norm_sq_euclideanℂ
    (hsol.hasDerivAt_vecMFourierCoeff hU ht n)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ modeEnergy_apply (u τ) n)).congr_deriv ?_
  have hu_per := hsol.u_periodic t ht; have hp_per := hsol.p_periodic t ht
  have hu_cd := hsol.u_spatial_smooth t ht; have hp_cd := hsol.p_spatial_smooth t ht
  have hu_cont : Continuous (u t) := hu_cd.continuous
  have hconv_per := isSpatiallyPeriodic_directionalConvection hu_per hu_per
  have hconv_cont := continuous_directionalConvection_self (hu_cd.of_le (by norm_num))
  have hgrad_per := isSpatiallyPeriodic_gradient hp_per
  have hgrad_cont : Continuous (∇ (p t)) := by
    rw [show ∇ (p t) = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (p t) x) from funext fun x ↦ by simp [gradient]]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hp_cd.fderiv_right (m := 1) (by norm_num)).continuous)
  have hp0 := hu_per.const_smul P.α₀
  have hp1 := hu_per.laplacian.const_smul P.Re_ν⁻¹
  have hp2 := (isSpatiallyPeriodic_cubic hu_per).const_smul P.Re_β
  have hc0 := hu_cont.const_smul P.α₀
  have hc1 := (hu_cd.of_le (by norm_num)).continuous_laplacian.const_smul P.Re_ν⁻¹
  have hc2 := ((hu_cont.norm.pow 2).smul hu_cont).const_smul P.Re_β
  have hpde_eq : timeDerivVec u t = fun x ↦
      (P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x)) -
        TauCeti.PDE.directionalConvection (u t) (u t) x - ∇ (p t) x := funext fun x ↦ by
    have hpde := hsol.pde t ht x; abel_nf at hpde ⊢; rw [← hpde]; abel
  have hdt_coeff : vecMFourierCoeff (timeDerivVec u t) n =
      P.α₀ • vecMFourierCoeff (u t) n + P.Re_ν⁻¹ • vecMFourierCoeff (Δ (u t)) n -
        P.Re_β • vecMFourierCoeff (fun x ↦ ‖u t x‖ ^ 2 • u t x) n -
        vecMFourierCoeff (TauCeti.PDE.directionalConvection (u t) (u t)) n -
        vecMFourierCoeff (∇ (p t)) n := by
    rw [hpde_eq,
      vecMFourierCoeff_sub (((hp0.add hp1).sub hp2).sub hconv_per) hgrad_per
        (((hc0.add hc1).sub hc2).sub hconv_cont) hgrad_cont,
      vecMFourierCoeff_sub ((hp0.add hp1).sub hp2) hconv_per ((hc0.add hc1).sub hc2) hconv_cont,
      vecMFourierCoeff_sub (hp0.add hp1) hp2 (hc0.add hc1) hc2,
      vecMFourierCoeff_add hp0 hp1 hc0 hc1,
      vecMFourierCoeff_smul, vecMFourierCoeff_smul, vecMFourierCoeff_smul]
  have hproj : ∀ w : EuclideanSpace ℂ (Fin d),
      ⟪vecMFourierCoeff (u t) n, w⟫_ℂ = ⟪vecMFourierCoeff (u t) n, transverseProj n w⟫_ℂ := by
    have hP_u := transverseProj_vecMFourierCoeff_eq_self hu_per (hu_cd.of_le (by norm_num))
      (hsol.div_free t ht) n
    exact fun w ↦ by rw [← hP_u, transverseProj_inner_left n, hP_u]
  have h_grad : ⟪vecMFourierCoeff (u t) n, vecMFourierCoeff (∇ (p t)) n⟫_ℂ = 0 := by
    rw [hproj, transverseProj_gradient_eq_zero hp_per (hp_cd.of_le (by norm_num)) n,
      inner_zero_right]
  have hsmul_r : ∀ (r : ℝ) (w : EuclideanSpace ℂ (Fin d)),
      ⟪vecMFourierCoeff (u t) n, r • w⟫_ℂ = (r : ℂ) * ⟪vecMFourierCoeff (u t) n, w⟫_ℂ :=
    fun r w ↦ by rw [← Complex.coe_smul, inner_smul_right]
  have hself : ⟪vecMFourierCoeff (u t) n, vecMFourierCoeff (u t) n⟫_ℂ =
      ((‖vecMFourierCoeff (u t) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  rw [hdt_coeff, inner_sub_right, inner_sub_right, inner_sub_right, inner_add_right, h_grad,
    sub_zero, hsmul_r, hsmul_r, hsmul_r,
    vecMFourierCoeff_laplacian hu_per (hu_cd.of_le (by norm_num)) n, hsmul_r, hself]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [hproj (vecMFourierCoeff (TauCeti.PDE.directionalConvection (u t) (u t)) n),
    hproj (vecMFourierCoeff (fun x ↦ ‖u t x‖ ^ 2 • u t x) n)]
  simp only [modeAdvectiveTransfer_apply, modeCubicDamping_apply, modeEnergy_apply]; ring

/-- Exact shellwise spectral energy budget ODE:
`\partial_t \mathcal{E}(k) = T(k) - T_\beta(k) + T_\alpha(k) - D_\nu(k)` with
`T_\alpha(k) = +2 \alpha_0 \mathcal{E}(k)`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_shellEnergy {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) (k : ℕ) :
    HasDerivAt (fun τ ↦ shellEnergy (u τ) k)
      (shellAdvectiveTransfer (u t) k - shellCubicDamping P (u t) k +
        shellActivitySource P (u t) k - shellViscousDissipation P (u t) k) t := by
  refine ((HasDerivAt.sum fun n (_ : n ∈ shellFinset d k) ↦
    hsol.hasDerivAt_modeEnergy hU ht n).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    rw [Finset.sum_apply, shellEnergy_apply])).congr_deriv ?_
  simp only [shellAdvectiveTransfer_apply, shellCubicDamping_apply, shellActivitySource_apply,
    shellViscousDissipation_apply, shellEnergy_apply, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
    exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Advective energy flux `\Pi(K) = -\sum_{k=0}^{K} T(k)`. -/
def advectiveFlux {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (K + 1), shellAdvectiveTransfer u k
theorem advectiveFlux_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    advectiveFlux u K = -∑ k ∈ Finset.range (K + 1), shellAdvectiveTransfer u k := by rfl
@[simp, grind =] theorem advectiveFlux_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    advectiveFlux u K = -∑ k ∈ Finset.range (K + 1), shellAdvectiveTransfer u k := by rfl

/-- Cubic-friction energy flux `\Pi_\beta(K) = -\sum_{k=0}^{K} T_\beta(k)`. -/
def cubicFlux {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (K + 1), shellCubicDamping P u k
theorem cubicFlux_def {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    cubicFlux P u K = -∑ k ∈ Finset.range (K + 1), shellCubicDamping P u k := by rfl
@[simp, grind =] theorem cubicFlux_apply {d : ℕ} (P : DimensionlessITT)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    cubicFlux P u K = -∑ k ∈ Finset.range (K + 1), shellCubicDamping P u k := by rfl

/-- Energy conservation by advection: `\sum_{k=0}^\infty T(k) = 0`. -/
theorem hasSum_shellAdvectiveTransfer_eq_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    HasSum (shellAdvectiveTransfer u) 0 := by
  have hparse := hasSum_inner_vecMFourierCoeff hu_per
    (isSpatiallyPeriodic_directionalConvection hu_per hu_per) hu_cd.continuous
    (continuous_directionalConvection_self hu_cd)
  have hint0 : ∫ x in unitPeriodicBox d, ⟪u x, TauCeti.PDE.directionalConvection u u x⟫_ℝ = 0 := by
    have h0 := setIntegral_inner_convective_periodicBox_eq_zero zero_lt_one hu_per hu_per
      hu_cd hu_cd hdiv
    rw [periodicBox_one] at h0
    exact (setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦
      real_inner_comm _ _).trans h0
  rw [hint0] at hparse
  have hmode : HasSum (modeAdvectiveTransfer u) 0 := by
    have hneg := hparse.neg; rw [neg_zero] at hneg
    refine hneg.congr_fun fun n ↦ ?_
    rw [modeAdvectiveTransfer_apply, ← transverseProj_inner_left,
      transverseProj_vecMFourierCoeff_eq_self hu_per hu_cd hdiv n]
  exact (hasSum_shellFinset_of_hasSum hmode).congr_fun fun k ↦ shellAdvectiveTransfer_apply u k

/-- Zero asymptotic advective flux `\lim_{K \to \infty} \Pi(K) = 0`. -/
theorem tendsto_advectiveFlux_atTop_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    Tendsto (advectiveFlux u) Filter.atTop (𝓝 0) := by
  have hlim := ((hasSum_shellAdvectiveTransfer_eq_zero hu_per hu_cd hdiv).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).neg
  rw [neg_zero] at hlim
  exact hlim.congr fun K ↦ (advectiveFlux_apply u K).symm

/-- Total cubic-friction sink
`\sum_{k=0}^\infty T_\beta(k) = \mathrm{Re}_\beta \int_{V_d} |u|^4`. -/
theorem hasSum_shellCubicDamping_eq {d : ℕ} (P : DimensionlessITT)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    HasSum (shellCubicDamping P u) (P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)) := by
  have hparse := hasSum_inner_vecMFourierCoeff hu_per (isSpatiallyPeriodic_cubic hu_per)
    hu_cd.continuous ((hu_cd.continuous.norm.pow 2).smul hu_cd.continuous)
  have hint_eq : ∫ x in unitPeriodicBox d, ⟪u x, ‖u x‖ ^ 2 • u x⟫_ℝ =
      ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
    rw [inner_smul_right, real_inner_self_eq_norm_sq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; ring
  rw [hint_eq] at hparse
  have hmode : HasSum (modeCubicDamping P u)
      (P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)) := by
    refine (hparse.mul_left P.Re_β).congr_fun fun n ↦ ?_
    rw [modeCubicDamping_apply, ← transverseProj_inner_left,
      transverseProj_vecMFourierCoeff_eq_self hu_per hu_cd hdiv n]
  exact (hasSum_shellFinset_of_hasSum hmode).congr_fun fun k ↦ shellCubicDamping_apply P u k

/-- Asymptotic negative cubic-friction flux:
`\lim_{K \to \infty} \Pi_\beta(K) = -\mathrm{Re}_\beta \int_{V_d} |u|^4 \le 0`, strictly `< 0`
whenever `E_{tot}(u) > 0`. -/
theorem tendsto_cubicFlux_atTop_neg {d : ℕ} (P : DimensionlessITT)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 1 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    Tendsto (cubicFlux P u) Filter.atTop
        (𝓝 (-(P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)))) ∧
      -(P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)) ≤ 0 ∧
      (0 < totalKineticEnergy u →
        -(P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ)) < 0) := by
  have hlim := ((hasSum_shellCubicDamping_eq P hu_per hu_cd hdiv).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).neg
  have hnonneg : 0 ≤ P.Re_β * ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ) :=
    mul_nonneg P.Re_β_pos.le (setIntegral_nonneg (measurableSet_unitPeriodicBox d)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hlim.congr fun K ↦ (cubicFlux_apply P u K).symm, neg_nonpos.mpr hnonneg, fun hE ↦ ?_⟩
  have hH0 : 0 < sobolevH 0 u := by rw [totalKineticEnergy_apply] at hE; linarith
  have hl4 : 0 < ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ) :=
    lt_of_lt_of_le (sq_pos_of_pos hH0) (sobolevH_zero_sq_le_integral_norm_pow_four hu_cd.continuous)
  linarith [mul_pos P.Re_β_pos hl4]

/-- Finite-`T` time-averaged shell energy spectrum `\langle \mathcal{E}(k)\rangle_T`. -/
def timeAvgShellEnergy {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  timeAvg T (fun t ↦ shellEnergy (u t) k)
@[simp, grind =] theorem timeAvgShellEnergy_apply {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    timeAvgShellEnergy T u k = timeAvg T (fun t ↦ shellEnergy (u t) k) := by rfl

/-- Finite-`T` time-averaged advective shell transfer `\langle T(k)\rangle_T`. -/
def timeAvgShellAdvectiveTransfer {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  timeAvg T (fun t ↦ shellAdvectiveTransfer (u t) k)
@[simp, grind =] theorem timeAvgShellAdvectiveTransfer_apply {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    timeAvgShellAdvectiveTransfer T u k =
      timeAvg T (fun t ↦ shellAdvectiveTransfer (u t) k) := by rfl

/-- Finite-`T` time-averaged cubic-friction shell transfer `\langle T_\beta(k)\rangle_T`. -/
def timeAvgShellCubicDamping {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  timeAvg T (fun t ↦ shellCubicDamping P (u t) k)
@[simp, grind =] theorem timeAvgShellCubicDamping_apply {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    timeAvgShellCubicDamping P T u k = timeAvg T (fun t ↦ shellCubicDamping P (u t) k) := by rfl

/-- Finite-`T` time-averaged activity shell source `\langle T_\alpha(k)\rangle_T`. -/
def timeAvgShellActivitySource {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  timeAvg T (fun t ↦ shellActivitySource P (u t) k)
@[simp, grind =] theorem timeAvgShellActivitySource_apply {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    timeAvgShellActivitySource P T u k =
      timeAvg T (fun t ↦ shellActivitySource P (u t) k) := by rfl

/-- Finite-`T` time-averaged viscous shell dissipation `\langle D_\nu(k)\rangle_T`. -/
def timeAvgShellViscousDissipation {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  timeAvg T (fun t ↦ shellViscousDissipation P (u t) k)
@[simp, grind =] theorem timeAvgShellViscousDissipation_apply {d : ℕ} (P : DimensionlessITT)
    (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    timeAvgShellViscousDissipation P T u k =
      timeAvg T (fun t ↦ shellViscousDissipation P (u t) k) := by rfl

/-- Finite-`T` time-averaged advective flux `\langle \Pi(K)\rangle_T`. -/
def timeAvgAdvectiveFlux {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (K + 1), timeAvgShellAdvectiveTransfer T u k
@[simp, grind =] theorem timeAvgAdvectiveFlux_apply {d : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    timeAvgAdvectiveFlux T u K =
      -∑ k ∈ Finset.range (K + 1), timeAvgShellAdvectiveTransfer T u k := by rfl

/-- Finite-`T` time-averaged cubic-friction flux `\langle \Pi_\beta(K)\rangle_T`. -/
def timeAvgCubicFlux {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) : ℝ :=
  -∑ k ∈ Finset.range (K + 1), timeAvgShellCubicDamping P T u k
@[simp, grind =] theorem timeAvgCubicFlux_apply {d : ℕ} (P : DimensionlessITT) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    timeAvgCubicFlux P T u K =
      -∑ k ∈ Finset.range (K + 1), timeAvgShellCubicDamping P T u k := by rfl

private lemma IsPeriodicITTSolutionOn.continuousOn_joint_multiPartialDeriv {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U)
    {n : ℕ} (α : Fin n → Fin d) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := by
  intro q hq
  have hsp : Continuous (multiPartialDeriv α (u q.1)) :=
    ((hsol.u_spatial_smooth q.1 (hsub hq.1)).boxMultiPartialDeriv (m := ∞) α).continuous
  obtain ⟨hdt_cont, hdt⟩ := hsol.u_time_diff n α
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
    (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn
    (hdt_cont.mono (prod_mono ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
      (subset_univ _)))
  let M' : ℝ := max M 1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hsp.continuousAt (x := q.2))
    (ε / 2) (half_pos hε)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min (min (r / 2) 1) (min δ₁ ((ε / 2) / M')),
    lt_min (lt_min (half_pos hr_pos) zero_lt_one)
      (lt_min hδ₁_pos (div_pos (half_pos hε) hM'_pos)), fun p hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hsub1 := (convex_closedBall q.1 (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hdt s (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hs))
      p.2).hasDerivWithinAt)
    (fun s hs ↦ (hM (s, p.2) ⟨hs, Metric.mem_closedBall.mpr ((le_max_right _ _).trans
      (hp.le.trans ((min_le_left _ _).trans (min_le_right _ _))))⟩).trans (le_max_left M 1))
    (Metric.mem_closedBall_self (half_pos hr_pos).le) (Metric.mem_closedBall.mpr
      ((le_max_left _ _).trans (hp.le.trans ((min_le_left _ _).trans (min_le_left _ _)))))
  have hdx : ‖p.1 - q.1‖ < (ε / 2) / M' := by
    simpa [Real.dist_eq] using (le_max_left _ _).trans_lt
      (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine (dist_eq_norm _ _).trans_lt ((norm_sub_le_norm_sub_add_norm_sub _
    (multiPartialDeriv α (u q.1) p.2) _).trans_lt ?_)
  rw [← add_halves ε]
  refine add_lt_add
    (hsub1.trans_lt ((mul_lt_mul_of_pos_left hdx hM'_pos).trans_eq (mul_div_cancel₀ _ hM'_pos.ne')))
    (by simpa [dist_eq_norm] using hδ₁ ((le_max_right _ _).trans_lt
      (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))

private lemma IsPeriodicITTSolutionOn.continuousOn_joint_u {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := by
  simpa only [multiPartialDeriv_zero] using
    hsol.continuousOn_joint_multiPartialDeriv hU hsub (default : Fin 0 → Fin d)

private lemma IsPeriodicITTSolutionOn.continuousOn_joint_directionalConvection {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.PDE.directionalConvection (u q.1) (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := by
  have h0 := hsol.continuousOn_joint_multiPartialDeriv hU hsub (default : Fin 0 → Fin d)
  have hsum : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ((EuclideanSpace.proj (𝕜 := ℝ) j)
        (multiPartialDeriv (default : Fin 0 → Fin d) (u q.1) q.2)) •
        multiPartialDeriv (fun _ : Fin 1 ↦ j) (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn h0).smul
        (hsol.continuousOn_joint_multiPartialDeriv hU hsub (fun _ ↦ j))
  refine hsum.congr fun q _ ↦ Eq.symm ?_
  rw [TauCeti.PDE.directionalConvection_apply]
  have hx : u q.1 q.2 = ∑ j : Fin d, (u q.1 q.2 j) • EuclideanSpace.single j (1 : ℝ) := by
    ext j; exact (coord_sum_smul_single (fun i ↦ u q.1 q.2 i) j).symm
  calc ∑ j : Fin d, ((EuclideanSpace.proj (𝕜 := ℝ) j)
          (multiPartialDeriv (default : Fin 0 → Fin d) (u q.1) q.2)) •
          multiPartialDeriv (fun _ : Fin 1 ↦ j) (u q.1) q.2
      = ∑ j : Fin d, (u q.1 q.2 j) • fderiv ℝ (u q.1) q.2 (EuclideanSpace.single j (1 : ℝ)) := rfl
    _ = fderiv ℝ (u q.1) q.2 (u q.1 q.2) := by simp_rw [← map_smul, ← map_sum, ← hx]

private lemma continuousOn_vecMFourierCoeff_of_joint {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_per : ∀ t ∈ Set.Icc 0 T, IsSpatiallyPeriodic 1 (f t))
    (hf_cont : ∀ t ∈ Set.Icc 0 T, Continuous (f t))
    (hf_joint : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d))
    (n : Fin d → ℤ) :
    ContinuousOn (fun t ↦ vecMFourierCoeff (f t) n) (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | _
  · rw [Set.Icc_eq_empty_of_lt hT_neg]; exact continuousOn_empty _
  have hcomp : ∀ i : Fin d,
      ContinuousOn (fun t ↦ vecMFourierCoeff (f t) n i) (Set.Icc 0 T) := fun i ↦ by
    let E : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))
    have hE_cont : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (continuousOn_univ.mp (continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).continuousOn)))
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun t x ↦ E x * (f t x i : ℂ)
    have hF_joint : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2)
        (Set.Icc 0 T ×ˢ unitPeriodicBox d) :=
      (hE_cont.comp continuous_snd).continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf_joint)
        (Set.mapsTo_univ _ _))
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hF_joint
    have hint_dom : ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox d, F t x) (Set.Icc 0 T) :=
      MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
        (fun t ht ↦ (hE_cont.mul (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hf_cont t ht)))).aestronglyMeasurable)
        (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
          (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
        (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
        ((ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr (Eventually.of_forall fun x hx ↦
          fun t ht ↦ hF_joint.comp (Continuous.prodMk_left x).continuousOn
            (fun τ hτ ↦ ⟨hτ, hx⟩) t ht))
    refine hint_dom.congr fun t ht ↦ ?_
    change vecMFourierCoeff (f t) n i = ∫ x in unitPeriodicBox d, E x * (f t x i : ℂ)
    rw [vecMFourierCoeff_apply, ← scalarMFourierCoeff_apply (fun x ↦ f t x i)]
    exact scalarMFourierCoeff_eq_setIntegral ((hf_per t ht).comp (EuclideanSpace.proj (𝕜 := ℝ) i))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hf_cont t ht)) n
  exact ((EuclideanSpace.equiv (Fin d) ℂ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcomp)).congr fun t _ ↦ by ext i; rfl

private lemma IsPeriodicITTSolutionOn.continuousOn_shell_terms {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (k : ℕ) :
    ContinuousOn (fun t ↦ shellAdvectiveTransfer (u t) k) (Set.Icc 0 T) ∧
      ContinuousOn (fun t ↦ shellCubicDamping P (u t) k) (Set.Icc 0 T) ∧
      ContinuousOn (fun t ↦ shellActivitySource P (u t) k) (Set.Icc 0 T) ∧
      ContinuousOn (fun t ↦ shellViscousDissipation P (u t) k) (Set.Icc 0 T) := by
  have hu_joint := hsol.continuousOn_joint_u hU hsub
  have hu_per : ∀ t ∈ Set.Icc 0 T, IsSpatiallyPeriodic 1 (u t) := fun t ht ↦
    hsol.u_periodic t (hsub ht)
  have hu_cont : ∀ t ∈ Set.Icc 0 T, Continuous (u t) := fun t ht ↦
    (hsol.u_spatial_smooth t (hsub ht)).continuous
  have hu_c := continuousOn_vecMFourierCoeff_of_joint hu_per hu_cont hu_joint
  have hconv_c := continuousOn_vecMFourierCoeff_of_joint
    (fun t ht ↦ isSpatiallyPeriodic_directionalConvection (hu_per t ht) (hu_per t ht))
    (fun t ht ↦ continuous_directionalConvection_self
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num)))
    (hsol.continuousOn_joint_directionalConvection hU hsub)
  have hcub_c := continuousOn_vecMFourierCoeff_of_joint
    (fun t ht ↦ isSpatiallyPeriodic_cubic (hu_per t ht))
    (fun t ht ↦ ((hu_cont t ht).norm.pow 2).smul (hu_cont t ht))
    ((hu_joint.norm.pow 2).smul hu_joint)
  have hmodeE : ∀ n : Fin d → ℤ, ContinuousOn (fun t ↦ modeEnergy (u t) n) (Set.Icc 0 T) :=
    fun n ↦ ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hu_c n).norm.pow 2)).congr
      fun t _ ↦ modeEnergy_apply (u t) n
  have hshellE : ContinuousOn (fun t ↦ shellEnergy (u t) k) (Set.Icc 0 T) :=
    (continuousOn_finsetSum (shellFinset d k) fun n _ ↦ hmodeE n).congr fun t _ ↦
      shellEnergy_apply (u t) k
  have hmodeAdv : ∀ n : Fin d → ℤ,
      ContinuousOn (fun t ↦ modeAdvectiveTransfer (u t) n) (Set.Icc 0 T) := fun n ↦
    (Complex.reCLM.continuous.comp_continuousOn ((hu_c n).inner
      ((transverseProj n).continuous.comp_continuousOn (hconv_c n)))).neg.congr
      fun t _ ↦ modeAdvectiveTransfer_apply (u t) n
  have hmodeCub : ∀ n : Fin d → ℤ,
      ContinuousOn (fun t ↦ modeCubicDamping P (u t) n) (Set.Icc 0 T) := fun n ↦
    ((continuousOn_const (c := P.Re_β)).mul (Complex.reCLM.continuous.comp_continuousOn
      ((hu_c n).inner ((transverseProj n).continuous.comp_continuousOn (hcub_c n))))).congr
      fun t _ ↦ modeCubicDamping_apply P (u t) n
  refine ⟨(continuousOn_finsetSum (shellFinset d k) fun n _ ↦ hmodeAdv n).congr
      fun t _ ↦ shellAdvectiveTransfer_apply (u t) k,
    (continuousOn_finsetSum (shellFinset d k) fun n _ ↦ hmodeCub n).congr
      fun t _ ↦ shellCubicDamping_apply P (u t) k,
    ((continuousOn_const (c := 2 * P.α₀)).mul hshellE).congr
      fun t _ ↦ shellActivitySource_apply P (u t) k,
    ((continuousOn_const (c := 2 * P.Re_ν⁻¹ * (2 * Real.pi) ^ 2)).mul
      (continuousOn_finsetSum (shellFinset d k) fun n _ ↦
        (continuousOn_const (c := kModSq n)).mul (hmodeE n))).congr
      fun t _ ↦ shellViscousDissipation_apply P (u t) k⟩

/-- Finite-horizon time-averaged spectral energy budget on `[0, T]`. -/
theorem IsPeriodicITTSolutionOn.timeAvg_shell_budget {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) (k : ℕ) :
    (shellEnergy (u T) k - shellEnergy (u 0) k) / T =
      timeAvgShellAdvectiveTransfer T u k - timeAvgShellCubicDamping P T u k +
        timeAvgShellActivitySource P T u k - timeAvgShellViscousDissipation P T u k := by
  obtain ⟨hTc, hTbc, hTac, hDc⟩ := hsol.continuousOn_shell_terms hU hsub k
  let hi := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) ↦
    hf.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hftc := timeAvg_deriv hT (fun t ht ↦ hsol.hasDerivAt_shellEnergy hU (hsub ht) k)
    ((((hi hTc).sub (hi hTbc)).add (hi hTac)).sub (hi hDc))
  rw [timeAvg_sub (((hi hTc).sub (hi hTbc)).add (hi hTac)) (hi hDc),
    timeAvg_add ((hi hTc).sub (hi hTbc)) (hi hTac), timeAvg_sub (hi hTc) (hi hTbc)] at hftc
  exact hftc.symm

private lemma abs_sum_shell_inner_le {d : ℕ}
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_per : IsSpatiallyPeriodic 1 v) (hv_cd : ContDiff ℝ 1 v)
    (hv_div : ∀ x, TauCeti.PDE.pointwiseDiv v x = 0)
    (hw_per : IsSpatiallyPeriodic 1 w) (hw_cont : Continuous w) (K : ℕ) :
    |∑ k ∈ Finset.range (K + 1), ∑ n ∈ shellFinset d k,
        (⟪vecMFourierCoeff v n, transverseProj n (vecMFourierCoeff w n)⟫_ℂ).re| ≤
      (1 / 2 : ℝ) * (sobolevH 0 v + sobolevH 0 w) := by
  let S : Finset (Fin d → ℤ) := (Finset.range (K + 1)).biUnion (shellFinset d)
  have hinner : ∀ n : Fin d → ℤ,
      ⟪vecMFourierCoeff v n, transverseProj n (vecMFourierCoeff w n)⟫_ℂ =
        ⟪vecMFourierCoeff v n, vecMFourierCoeff w n⟫_ℂ := fun n ↦ by
    rw [← transverseProj_inner_left, transverseProj_vecMFourierCoeff_eq_self hv_per hv_cd hv_div n]
  simp_rw [hinner]; rw [← Finset.sum_biUnion fun _ _ _ _ hab ↦ disjoint_shellFinset hab]
  have hsum_v := hasSum_norm_sq_vecMFourierCoeff hv_per hv_cd.continuous
  have hsum_w := hasSum_norm_sq_vecMFourierCoeff hw_per hw_cont
  have hv_le : ∑ n ∈ S, ‖vecMFourierCoeff v n‖ ^ 2 ≤ sobolevH 0 v := by
    simpa only [hsum_v.tsum_eq] using hsum_v.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
  have hw_le : ∑ n ∈ S, ‖vecMFourierCoeff w n‖ ^ 2 ≤ sobolevH 0 w := by
    simpa only [hsum_w.tsum_eq] using hsum_w.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
  calc |∑ n ∈ S, (⟪vecMFourierCoeff v n, vecMFourierCoeff w n⟫_ℂ).re|
      ≤ ∑ n ∈ S, |(⟪vecMFourierCoeff v n, vecMFourierCoeff w n⟫_ℂ).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, (1 / 2 : ℝ) * (‖vecMFourierCoeff v n‖ ^ 2 + ‖vecMFourierCoeff w n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ by
          have h1 := (Complex.abs_re_le_norm (⟪vecMFourierCoeff v n, vecMFourierCoeff w n⟫_ℂ)).trans
            (norm_inner_le_norm _ _)
          linarith [two_mul_le_add_sq ‖vecMFourierCoeff v n‖ ‖vecMFourierCoeff w n‖]
    _ = (1 / 2 : ℝ) * (∑ n ∈ S, ‖vecMFourierCoeff v n‖ ^ 2 +
          ∑ n ∈ S, ‖vecMFourierCoeff w n‖ ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 2 : ℝ) * (sobolevH 0 v + sobolevH 0 w) :=
        mul_le_mul_of_nonneg_left (add_le_add hv_le hw_le) (by norm_num)

private lemma sobolevH_zero_bdd_of_joint {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ∀ t ∈ Set.Icc 0 T, Continuous (f t))
    (hf_joint : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d)) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, sobolevH 0 (f t) ≤ C := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hf_joint
  refine ⟨(max M 0) ^ 2, fun t ht ↦ ?_⟩
  rw [sobolevH_zero]
  calc ∫ x in unitPeriodicBox d, ‖f t x‖ ^ 2
      ≤ ∫ _ in unitPeriodicBox d, (max M 0) ^ 2 :=
        MeasureTheory.setIntegral_mono_on
          (((hf_cont t ht).norm.pow 2).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
          (measurableSet_unitPeriodicBox d) fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((hM (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)) 2
    _ = (max M 0) ^ 2 := by rw [setIntegral_const, volume_unitPeriodicBox d, smul_eq_mul, one_mul]

private lemma tendsto_timeAvg_flux_aux {T C : ℝ} (hT : 0 < T)
    (g : ℝ → ℕ → ℝ) (F : ℝ → ℕ → ℝ) (L : ℝ → ℝ)
    (hF_def : ∀ t K, F t K = -∑ k ∈ Finset.range (K + 1), g t k)
    (hg_cont : ∀ k : ℕ, ContinuousOn (fun t ↦ g t k) (Set.Icc 0 T))
    (hbound : ∀ K : ℕ, ∀ t ∈ Set.Icc 0 T, ‖F t K‖ ≤ C)
    (hlim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun K ↦ F t K) Filter.atTop (𝓝 (L t))) :
    Tendsto (fun K : ℕ ↦ -∑ k ∈ Finset.range (K + 1), timeAvg T (fun t ↦ g t k))
      Filter.atTop (𝓝 (T⁻¹ * ∫ t in Set.Ioc 0 T, L t)) := by
  have hF_meas : ∀ K : ℕ, AEStronglyMeasurable (fun t ↦ F t K) (volume.restrict (Set.Ioc 0 T)) :=
    fun K ↦ (((continuousOn_finsetSum (Finset.range (K + 1)) fun k _ ↦ hg_cont k).neg.congr
      fun t _ ↦ hF_def t K).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine ((MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C) hF_meas
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun K ↦ (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ hbound K t (Set.Ioc_subset_Icc_self ht)))
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ hlim t (Set.Ioc_subset_Icc_self ht)))).const_mul T⁻¹).congr
    fun K ↦ ?_
  simp_rw [timeAvg_apply]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ ↦
      (hg_cont k).intervalIntegrable_of_Icc hT.le,
    ← mul_neg, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hT.le]
  congr 2; ext t; exact hF_def t K

/-- Zero asymptotic time-averaged advective flux
`\lim_{K \to \infty} \langle \Pi(K)\rangle_T = 0`. -/
theorem IsPeriodicITTSolutionOn.tendsto_timeAvgAdvectiveFlux_atTop_zero {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    Tendsto (timeAvgAdvectiveFlux T u) Filter.atTop (𝓝 0) := by
  have hconv_cont : ∀ t ∈ Set.Icc 0 T,
      Continuous (TauCeti.PDE.directionalConvection (u t) (u t)) := fun t ht ↦
    continuous_directionalConvection_self ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num))
  obtain ⟨C₁, hC₁⟩ := sobolevH_zero_bdd_of_joint
    (fun t ht ↦ (hsol.u_spatial_smooth t (hsub ht)).continuous) (hsol.continuousOn_joint_u hU hsub)
  obtain ⟨C₂, hC₂⟩ := sobolevH_zero_bdd_of_joint hconv_cont
    (hsol.continuousOn_joint_directionalConvection hU hsub)
  have haux := tendsto_timeAvg_flux_aux hT (C := (1 / 2 : ℝ) * (C₁ + C₂))
    (fun t k ↦ shellAdvectiveTransfer (u t) k) (fun t K ↦ advectiveFlux (u t) K) (fun _ ↦ 0)
    (fun t K ↦ advectiveFlux_apply (u t) K) (fun k ↦ (hsol.continuousOn_shell_terms hU hsub k).1)
    (fun K t ht ↦ by
      have hu_per := hsol.u_periodic t (hsub ht)
      rw [Real.norm_eq_abs, show advectiveFlux (u t) K = ∑ k ∈ Finset.range (K + 1),
          ∑ n ∈ shellFinset d k, (⟪vecMFourierCoeff (u t) n, transverseProj n
            (vecMFourierCoeff (TauCeti.PDE.directionalConvection (u t) (u t)) n)⟫_ℂ).re by
          simp [advectiveFlux_apply, shellAdvectiveTransfer_apply, modeAdvectiveTransfer_apply]]
      exact (abs_sum_shell_inner_le hu_per ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num))
        (hsol.div_free t (hsub ht)) (isSpatiallyPeriodic_directionalConvection hu_per hu_per)
        (hconv_cont t ht) K).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hC₁ t ht) (hC₂ t ht)) (by norm_num)))
    (fun t ht ↦ tendsto_advectiveFlux_atTop_zero (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num)) (hsol.div_free t (hsub ht)))
  rw [integral_zero, mul_zero] at haux
  exact haux.congr fun K ↦ (timeAvgAdvectiveFlux_apply T u K).symm

/-- Asymptotic nonpositive time-averaged cubic-friction flux
`\lim_{K \to \infty} \langle \Pi_\beta(K)\rangle_T`
`= -\mathrm{Re}_\beta \langle \int |u|^4 \rangle_T \le 0`. -/
theorem IsPeriodicITTSolutionOn.tendsto_timeAvgCubicFlux_atTop {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hT : 0 < T)
    (hsub : Set.Icc 0 T ⊆ U) :
    Tendsto (timeAvgCubicFlux P T u) Filter.atTop
        (𝓝 (-(P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))))) ∧
      -(P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))) ≤ 0 := by
  have hu_joint := hsol.continuousOn_joint_u hU hsub
  have hcub_cont : ∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ ‖u t x‖ ^ 2 • u t x) := fun t ht ↦
    ((hsol.u_spatial_smooth t (hsub ht)).continuous.norm.pow 2).smul
      (hsol.u_spatial_smooth t (hsub ht)).continuous
  obtain ⟨C₁, hC₁⟩ := sobolevH_zero_bdd_of_joint
    (fun t ht ↦ (hsol.u_spatial_smooth t (hsub ht)).continuous) hu_joint
  obtain ⟨C₃, hC₃⟩ := sobolevH_zero_bdd_of_joint hcub_cont ((hu_joint.norm.pow 2).smul hu_joint)
  have haux := tendsto_timeAvg_flux_aux hT (C := P.Re_β * ((1 / 2 : ℝ) * (C₁ + C₃)))
    (fun t k ↦ shellCubicDamping P (u t) k) (fun t K ↦ cubicFlux P (u t) K)
    (fun t ↦ -(P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)))
    (fun t K ↦ cubicFlux_apply P (u t) K) (fun k ↦ (hsol.continuousOn_shell_terms hU hsub k).2.1)
    (fun K t ht ↦ by
      have hu_per := hsol.u_periodic t (hsub ht)
      rw [Real.norm_eq_abs, show cubicFlux P (u t) K = -(P.Re_β * ∑ k ∈ Finset.range (K + 1),
          ∑ n ∈ shellFinset d k, (⟪vecMFourierCoeff (u t) n, transverseProj n
            (vecMFourierCoeff (fun x ↦ ‖u t x‖ ^ 2 • u t x) n)⟫_ℂ).re) by
          simp [cubicFlux_apply, shellCubicDamping_apply, modeCubicDamping_apply, Finset.mul_sum],
        abs_neg, abs_mul, abs_of_pos P.Re_β_pos]
      refine mul_le_mul_of_nonneg_left ((abs_sum_shell_inner_le hu_per
        ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num)) (hsol.div_free t (hsub ht))
        (isSpatiallyPeriodic_cubic hu_per) (hcub_cont t ht) K).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hC₁ t ht) (hC₃ t ht)) (by norm_num)))
        P.Re_β_pos.le)
    (fun t ht ↦ (tendsto_cubicFlux_atTop_neg P (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by norm_num)) (hsol.div_free t (hsub ht))).1)
  have hlim_eq : T⁻¹ * ∫ t in Set.Ioc 0 T,
      -(P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ)) =
      -(P.Re_β * timeAvg T (fun t ↦ ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))) := by
    rw [integral_neg, integral_const_mul, ← intervalIntegral.integral_of_le hT.le, timeAvg_apply]
    ring
  rw [hlim_eq] at haux
  exact ⟨haux.congr fun K ↦ (timeAvgCubicFlux_apply P T u K).symm,
    neg_nonpos.mpr (mul_nonneg P.Re_β_pos.le (timeAvg_nonneg hT fun _ _ ↦
      setIntegral_nonneg (measurableSet_unitPeriodicBox d)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))⟩

/-! ### 6. Counterexample to `\label{eq:enonlin}` (`T_\alpha = -2\alpha \mathcal{E}(k)`) -/

/-- The `k = 0` shell energy of `uniformFrozenVelocity d P e₀` equals `\mathcal{A}_0 / 2 > 0`. -/
theorem shellEnergy_uniformFrozenVelocity_zero {d : ℕ} (P : DimensionlessITT)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) (t : ℝ) :
    shellEnergy (uniformFrozenVelocity d P e₀ t) 0 = P.activityParam / 2 := by
  rw [shellEnergy_zero, modeEnergy_apply, uniformFrozenVelocity_def, vecMFourierCoeff_const,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hnorm : ‖WithLp.toLp 2 (fun i ↦ ((Real.sqrt P.activityParam • e₀) i : ℂ))‖ ^ 2 =
      P.activityParam := by
    have hcomp : ∀ i : Fin d,
        ‖(WithLp.toLp 2 (fun j ↦ ((Real.sqrt P.activityParam • e₀) j : ℂ))) i‖ ^ 2 =
          (Real.sqrt P.activityParam * e₀ i) ^ 2 := fun i ↦ by
      change ‖((Real.sqrt P.activityParam • e₀) i : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul]
    have he2 : ∑ i : Fin d, e₀ i ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) he₀; rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hcomp, mul_pow, Real.sq_sqrt P.activityParam_pos.le, ← Finset.mul_sum, he2, mul_one]
  rw [hnorm]; ring

/-- Counterexample disproving `\label{eq:enonlin}` (`arxiv-2.tex:454`,
`T_\alpha = -2 \alpha \mathcal{E}(k)`): on `uniformFrozenVelocity d P e₀`, every `k = 0` spectral
budget quantity is constant with `\mathcal{E}(0) = \mathcal{A}_0 / 2 > 0`,
`\partial_t \mathcal{E}(0) = 0`, `T(0) = 0`, `D_\nu(0) = 0`, and
`T_\beta(0) = 2 \alpha_0 \mathcal{E}(0) > 0`, so substituting `-2 \alpha_0 \mathcal{E}(0)` into
`\label{eq:enbudget}` (`arxiv-2.tex:447`) yields `-4 \alpha_0 \mathcal{E}(0) < 0 \ne 0`, whereas
`+2 \alpha_0 \mathcal{E}(0)` holds identically. -/
theorem not_spectralBudget_of_neg_activity_sign {d : ℕ} (hd : 0 < d) (P : DimensionlessITT) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsPeriodicITTSolutionOn d P Set.univ u (fun _ _ ↦ 0) ∧
        ∀ t : ℝ,
          0 < shellEnergy (u t) 0 ∧
            deriv (fun τ ↦ shellEnergy (u τ) 0) t = 0 ∧
            shellAdvectiveTransfer (u t) 0 = 0 ∧
            shellViscousDissipation P (u t) 0 = 0 ∧
            shellCubicDamping P (u t) 0 = 2 * P.α₀ * shellEnergy (u t) 0 ∧
            shellAdvectiveTransfer (u t) 0 - shellCubicDamping P (u t) 0 +
                (-2 * P.α₀ * shellEnergy (u t) 0) - shellViscousDissipation P (u t) 0 < 0 ∧
            deriv (fun τ ↦ shellEnergy (u τ) 0) t ≠
              shellAdvectiveTransfer (u t) 0 - shellCubicDamping P (u t) 0 +
                (-2 * P.α₀ * shellEnergy (u t) 0) - shellViscousDissipation P (u t) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨uniformFrozenVelocity d P e₀, isPeriodicITTSolutionOn_uniformFrozenVelocity P he₀,
    fun t ↦ ?_⟩
  have hE_pos : 0 < shellEnergy (uniformFrozenVelocity d P e₀ t) 0 := by
    rw [shellEnergy_uniformFrozenVelocity_zero P he₀ t]; exact half_pos P.activityParam_pos
  have hdt : deriv (fun τ ↦ shellEnergy (uniformFrozenVelocity d P e₀ τ) 0) t = 0 := by
    rw [show (fun τ ↦ shellEnergy (uniformFrozenVelocity d P e₀ τ) 0) =
        fun _ ↦ P.activityParam / 2 from
      funext fun τ ↦ shellEnergy_uniformFrozenVelocity_zero P he₀ τ, deriv_const]
  have hT : shellAdvectiveTransfer (uniformFrozenVelocity d P e₀ t) 0 = 0 := by
    rw [shellAdvectiveTransfer_apply, shellFinset_zero, Finset.sum_singleton,
      modeAdvectiveTransfer_apply, show TauCeti.PDE.directionalConvection
        (uniformFrozenVelocity d P e₀ t) (uniformFrozenVelocity d P e₀ t) = 0 from funext fun x ↦
        by rw [TauCeti.PDE.directionalConvection_apply, uniformFrozenVelocity_def]; simp,
      vecMFourierCoeff_zero, map_zero, inner_zero_right, Complex.zero_re, neg_zero]
  have hD := shellViscousDissipation_zero P (uniformFrozenVelocity d P e₀ t)
  have hTβ : shellCubicDamping P (uniformFrozenVelocity d P e₀ t) 0 =
      2 * P.α₀ * shellEnergy (uniformFrozenVelocity d P e₀ t) 0 := by
    rw [shellCubicDamping_apply, shellFinset_zero, Finset.sum_singleton, modeCubicDamping_apply,
      transverseProj_zero, ContinuousLinearMap.id_apply]
    have hcub : (fun x ↦ ‖uniformFrozenVelocity d P e₀ t x‖ ^ 2 •
        uniformFrozenVelocity d P e₀ t x) =
        fun x ↦ P.activityParam • uniformFrozenVelocity d P e₀ t x := funext fun x ↦ by
      rw [uniformFrozenVelocity_apply, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt P.activityParam_pos.le]
    have hself : ⟪vecMFourierCoeff (uniformFrozenVelocity d P e₀ t) 0,
        vecMFourierCoeff (uniformFrozenVelocity d P e₀ t) 0⟫_ℂ =
        ((‖vecMFourierCoeff (uniformFrozenVelocity d P e₀ t) 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [hcub, vecMFourierCoeff_smul, ← Complex.coe_smul, inner_smul_right, hself, shellEnergy_zero,
      modeEnergy_apply]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [P.reBeta_mul_activityParam]
  have hneg : shellAdvectiveTransfer (uniformFrozenVelocity d P e₀ t) 0 -
      shellCubicDamping P (uniformFrozenVelocity d P e₀ t) 0 +
      (-2 * P.α₀ * shellEnergy (uniformFrozenVelocity d P e₀ t) 0) -
      shellViscousDissipation P (uniformFrozenVelocity d P e₀ t) 0 < 0 := by
    rw [hT, hD, hTβ]; nlinarith [mul_pos P.α₀_pos hE_pos]
  exact ⟨hE_pos, hdt, hT, hD, hTβ, hneg, by rw [hdt]; exact hneg.ne'⟩

end Papers.arxiv_2206_00414

end
