module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, Linjie Song, "Comment on the
   Uniqueness of the Ground State Solutions of a Fractional NLS with a Harmonic Potential",
   arXiv:2209.05389v1, https://arxiv.org/abs/2209.05389v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05389.WeightedSobolev

import PaperLib.Analysis.FractionalSobolev.HarmonicTrappingPillars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dilation Scaling, Action Functional $\Phi_\lambda$, Nehari Identity, and Lemma 2.1 (Pohožaev)

Develops the action functional $\Phi_\lambda : W \to \mathbb{R}$ for the fractional NLS with
harmonic potential
$$(-\Delta)^s u + |x|^2 u = \lambda u + |u|^{q-2}u \quad \text{in } \mathbb{R}^N,$$
establishes exact dilation scaling identities under $u_\tau(x) = u(x/\tau)$ ($\tau > 0$) for the
kinetic, harmonic-potential, mass, and nonlinear energies, proves the Nehari identity for weak
solutions in $W$, and establishes Lemma 2.1 (the Pohožaev identity).

## Main declarations

* `WeightedHs.powerEnergy`: the nonlinear potential integral $\int_{\mathbb{R}^N} |u(x)|^q \, dx$.
* `actionFunctional`: the energy-action functional $\Phi_\lambda(u)$ on $W$.
* `dilateLp`, `dilateWeightedHs`, `mass_dilateWeightedHs`, `potentialEnergy_dilateWeightedHs`,
  `powerEnergy_dilateWeightedHs`, `kineticEnergy_dilateWeightedHs`,
  `actionFunctional_dilateWeightedHs`: exact scaling laws under $u_\tau(x) = u(\tau^{-1} x)$.
* `IsWeakSolution`, `nehari_identity`: weak solutions of (2.1) in $W$ and the Nehari identity.
* `PohozaevIdentity`, `pohozaev_identity`: Lemma 2.1 (Pohožaev identity, eq. (2.2)).

## Source correspondence

Corresponds to Section 2 (`arXiv:2209.05389v1`, lines 85–99 and 106–110):
* Action functional $\Phi_\lambda$: `actionFunctional`.
* Lemma 2.1 (Pohožaev identity): `PohozaevIdentity`, `pohozaev_identity`.
* Weak solution Nehari identity (line 108): `IsWeakSolution`, `nehari_identity`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace ContDiff ENNReal FourierTransform
  InnerProductSpace NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2209_05389

/-! ### Change of Variables for Positive Dilations on $\mathbb{R}^N$ -/

section DilationCalculus

variable {N : ℕ}

/-- Change of variables `∫ x, f (τ⁻¹ • x) = τ^N * ∫ y, f y` on `ℝ^N` for `τ > 0`. -/
theorem integral_comp_inv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : ℝ} (hτ : 0 < τ) (f : EuclideanSpace ℝ (Fin N) → F) :
    (∫ x : EuclideanSpace ℝ (Fin N), f (τ⁻¹ • x)) =
      (τ ^ (N : ℝ)) • ∫ y : EuclideanSpace ℝ (Fin N), f y := by
  let E := EuclideanSpace ℝ (Fin N)
  have hinv : τ⁻¹ ≠ 0 := inv_ne_zero hτ.ne'
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero τ⁻¹ hinv).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal (τ ^ (N : ℝ)) • (volume : Measure E) := by
    have h1 : Measure.map e volume = Measure.map (fun x : E ↦ τ⁻¹ • x) volume := rfl
    rw [h1, Measure.map_addHaar_smul volume hinv, finrank_euclideanSpace_fin]
    congr 1
    rw [abs_inv, abs_pow, abs_inv, abs_of_pos hτ, inv_pow, inv_inv, Real.rpow_natCast]
  calc (∫ x : E, f (τ⁻¹ • x)) = ∫ x : E, f (e x) := rfl
    _ = ∫ y : E, f y ∂(Measure.map e volume) := (integral_map_equiv e f).symm
    _ = ∫ y : E, f y ∂(ENNReal.ofReal (τ ^ (N : ℝ)) • (volume : Measure E)) := by rw [hmap]
    _ = (τ ^ (N : ℝ)) • ∫ y : E, f y := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hτ.le _)]

/-- Change of variables `∫ x, f (τ • x) = τ^(-N) * ∫ y, f y` on `ℝ^N` for `τ > 0`. -/
theorem integral_comp_smul_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : ℝ} (hτ : 0 < τ) (f : EuclideanSpace ℝ (Fin N) → F) :
    (∫ x : EuclideanSpace ℝ (Fin N), f (τ • x)) =
      (τ ^ (-(N : ℝ))) • ∫ y : EuclideanSpace ℝ (Fin N), f y := by
  have h := integral_comp_inv_smul (N := N) (inv_pos.mpr hτ) f
  simp only [inv_inv] at h
  rw [h, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]

/-- Unnormalized `L²` dilation `u_τ(x) = u(τ⁻¹ • x)` for `τ > 0`. -/
def dilateLp (τ : ℝ) (hτ : 0 < τ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  (τ ^ ((N : ℝ) / 2)) •
    Complex.reCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin N)) ℂ τ⁻¹
        (inv_ne_zero hτ.ne') (toComplexL2 u))

theorem coeFn_dilateLp_ae {τ : ℝ} (hτ : 0 < τ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (dilateLp τ hτ u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x ↦ u (τ⁻¹ • x) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hinv : τ⁻¹ ≠ 0 := inv_ne_zero hτ.ne'
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) hinv
  have hd := Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) τ⁻¹ hinv (toComplexL2 u)
  have hre := Complex.reCLM.coeFn_compLp
    (Lp.dilateLinearIsometryEquiv E ℂ τ⁻¹ hinv (toComplexL2 u))
  have hs := Lp.coeFn_smul (τ ^ ((N : ℝ) / 2))
    (Complex.reCLM.compLpL 2 (volume : Measure E)
      (Lp.dilateLinearIsometryEquiv E ℂ τ⁻¹ hinv (toComplexL2 u)))
  have hu := hqmp.ae_eq_comp (coeFn_toComplexL2_ae u)
  filter_upwards [hs, hre, hd, hu] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx4
  rw [dilateLp, hx1, Pi.smul_apply]
  change (τ ^ ((N : ℝ) / 2)) •
    (Complex.reCLM.compLp (Lp.dilateLinearIsometryEquiv E ℂ τ⁻¹ hinv (toComplexL2 u))) x = _
  rw [hx2, hx3, hx4, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, abs_inv, abs_of_pos hτ, Complex.real_smul, Real.inv_rpow hτ.le,
    Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ _).ne', one_mul]

/-- Dilation operator on `L²(ℝ^N; ℝ)` as a continuous real-linear map. -/
def dilateLpCLM (τ : ℝ) (hτ : 0 < τ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  (τ ^ ((N : ℝ) / 2)) •
    ((Complex.reCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))).comp
      (((Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin N)) ℂ τ⁻¹
        (inv_ne_zero hτ.ne')).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))))

theorem dilateLpCLM_apply (τ : ℝ) (hτ : 0 < τ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    dilateLpCLM τ hτ u = dilateLp τ hτ u := by
  rfl

private lemma bochnerFourier_comp_inv_smul {τ : ℝ} (hτ : 0 < τ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ) (ξ : EuclideanSpace ℝ (Fin N)) :
    bochnerFourier (fun x : EuclideanSpace ℝ (Fin N) ↦ f (τ⁻¹ • x)) ξ =
      ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourier f (τ • ξ) := by
  simp only [bochnerFourier_apply]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin N),
      ⟪τ • y, ξ⟫_ℝ = ⟪y, τ • ξ⟫_ℝ := fun y ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]
  have h1 : (∫ x : EuclideanSpace ℝ (Fin N),
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (τ⁻¹ • x)) =
      (τ ^ (N : ℝ)) • ∫ y : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(⟪y, τ • ξ⟫_ℝ : ℂ) * Complex.I) • f y := by
    have hch := integral_comp_inv_smul (N := N) hτ
      (fun y : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (-(⟪τ • y, ξ⟫_ℝ : ℂ) * Complex.I) • f y)
    have heq1 : (∫ x : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (τ⁻¹ • x)) =
        ∫ x : EuclideanSpace ℝ (Fin N),
          Complex.exp (-(⟪τ • (τ⁻¹ • x), ξ⟫_ℝ : ℂ) * Complex.I) • f (τ⁻¹ • x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    have heq2 : (∫ y : EuclideanSpace ℝ (Fin N),
        Complex.exp (-(⟪τ • y, ξ⟫_ℝ : ℂ) * Complex.I) • f y) =
        ∫ y : EuclideanSpace ℝ (Fin N),
          Complex.exp (-(⟪y, τ • ξ⟫_ℝ : ℂ) * Complex.I) • f y := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [hinner]
    rw [heq1, hch, heq2]
  rw [h1]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

private lemma bochnerFourierReal_dilateLp_schwartz {τ : ℝ} (hτ : 0 < τ)
    (f : 𝓢(EuclideanSpace ℝ (Fin N), ℝ)) :
    bochnerFourierReal (dilateLp τ hτ (f.toLp 2 volume)) =
      ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) •
        Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin N)) ℂ τ hτ.ne'
          (bochnerFourierReal (f.toLp 2 volume)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let fℂ : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f
  let gℂ : 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 τ⁻¹ (inv_ne_zero hτ.ne'))) fℂ
  have hgℂ_apply : ∀ x : E, gℂ x = (f (τ⁻¹ • x) : ℂ) := fun _ ↦ rfl
  have hL : toComplexL2 (dilateLp τ hτ (f.toLp 2 volume)) = (gℂ.memLp 2 volume).toLp gℂ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_toComplexL2_ae (dilateLp τ hτ (f.toLp 2 volume)),
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hτ.ne')).ae_eq_comp
        (f.coeFn_toLp (p := 2) (μ := volume)),
      coeFn_dilateLp_ae hτ (f.toLp 2 volume),
      (gℂ.memLp 2 volume).coeFn_toLp] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx3, hx2, hx4, hgℂ_apply]
  have hR : toComplexL2 (f.toLp 2 volume) = (fℂ.memLp 2 volume).toLp fℂ := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_toComplexL2_ae (f.toLp 2 volume),
      f.coeFn_toLp (p := 2) (μ := volume),
      (fℂ.memLp 2 volume).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    rfl
  apply Lp.ext_iff.mpr
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) τ hτ.ne'
    (bochnerFourierReal (f.toLp 2 volume))
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) hτ.ne'
  have hfb_f := (fℂ.integrable (μ := volume)).coeFn_bochnerPlancherelEquiv_toLp
    (fℂ.memLp 2 volume)
  have hfb_g := (gℂ.integrable (μ := volume)).coeFn_bochnerPlancherelEquiv_toLp
    (gℂ.memLp 2 volume)
  have hsmul := Lp.coeFn_smul ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ)
    (Lp.dilateLinearIsometryEquiv E ℂ τ hτ.ne' (bochnerFourierReal (f.toLp 2 volume)))
  filter_upwards [hsmul, hdil, hqmp.ae_eq_comp hfb_f, hfb_g] with ξ hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx3
  change (Lp.bochnerPlancherelEquiv E ℂ (toComplexL2 (dilateLp τ hτ (f.toLp 2 volume)))) ξ =
    (((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) •
      Lp.dilateLinearIsometryEquiv E ℂ τ hτ.ne' (bochnerFourierReal (f.toLp 2 volume))) ξ
  rw [hL, hx4, hx1, Pi.smul_apply, hx2, finrank_euclideanSpace_fin]
  have hbf_f : (bochnerFourierReal (f.toLp 2 volume)) (τ • ξ) =
      bochnerFourier (fℂ : E → ℂ) (τ • ξ) := by
    change (Lp.bochnerPlancherelEquiv E ℂ (toComplexL2 (f.toLp 2 volume))) (τ • ξ) = _
    rw [hR]
    exact hx3
  rw [hbf_f]
  have hbf : bochnerFourier (gℂ : E → ℂ) ξ =
      ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourier (fℂ : E → ℂ) (τ • ξ) := by
    change bochnerFourier (fun y : E ↦ (f (τ⁻¹ • y) : ℂ)) ξ =
      ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourier (fun y : E ↦ (f y : ℂ)) (τ • ξ)
    exact bochnerFourier_comp_inv_smul (N := N) hτ (fun y : E ↦ (f y : ℂ)) ξ
  rw [hbf]
  simp only [Complex.real_smul, smul_eq_mul, abs_of_pos hτ]
  have hpow : ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) =
      ((τ ^ (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hτ]
    congr 2
    ring
  calc ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourier (fℂ : E → ℂ) (τ • ξ)
      = (((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ)) *
          bochnerFourier (fℂ : E → ℂ) (τ • ξ) := by rw [hpow]
    _ = ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
          (((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier (fℂ : E → ℂ) (τ • ξ)) := by ring

/-- Fourier scaling identity `(𝓕_B(u_τ))(ξ) = τ^N (𝓕_B u)(τ • ξ)` a.e. for `u ∈ L²(ℝ^N; ℝ)`
and `τ > 0`. -/
theorem bochnerFourierReal_dilateLp_ae {τ : ℝ} (hτ : 0 < τ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (bochnerFourierReal (dilateLp τ hτ u) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourierReal u (τ • ξ) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Fb : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let Dilℂ : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (τ ^ ((N : ℝ) / 2)) •
      ((Lp.dilateLinearIsometryEquiv E ℂ τ
        hτ.ne').toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
  let L : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Fb.comp ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp (dilateLpCLM τ hτ))
  let R : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    Dilℂ.comp (Fb.comp (Complex.ofRealCLM.compLpL 2 (volume : Measure E)))
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have heq : L u = R u := by
    have hfun : L ∘ SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E) =
        R ∘ SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E) := by
      ext1 f
      exact bochnerFourierReal_dilateLp_schwartz hτ f
    exact congrFun (hd.equalizer L.continuous R.continuous hfun) u
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) τ hτ.ne' (bochnerFourierReal u)
  have hsmul := Lp.coeFn_smul ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ)
    (Lp.dilateLinearIsometryEquiv E ℂ τ hτ.ne' (bochnerFourierReal u))
  have hL_apply : L u = bochnerFourierReal (dilateLp τ hτ u) := rfl
  rw [← hL_apply, heq]
  filter_upwards [hsmul, hdil] with ξ hx1 hx2
  have hR_apply : R u = ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) •
      Lp.dilateLinearIsometryEquiv E ℂ τ hτ.ne' (bochnerFourierReal u) := rfl
  rw [hR_apply, hx1, Pi.smul_apply, hx2, finrank_euclideanSpace_fin]
  simp only [Complex.real_smul, smul_eq_mul, abs_of_pos hτ]
  have hpow : ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) =
      ((τ ^ (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hτ]
    congr 2
    ring
  calc ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
        (((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * bochnerFourierReal u (τ • ξ))
      = (((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((τ ^ ((N : ℝ) / 2) : ℝ) : ℂ)) *
          bochnerFourierReal u (τ • ξ) := by ring
    _ = ((τ ^ (N : ℝ) : ℝ) : ℂ) * bochnerFourierReal u (τ • ξ) := by rw [hpow]

/-- Dilation preserves `H^s(ℝ^N)` membership for `0 ≤ s` and `τ > 0`. -/
theorem memHs_dilateLp {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))} (hu : MemHs s u) :
    MemHs s (dilateLp τ hτ u) := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [memHs_iff_memLp_rpow_mul_bochnerFourier hs] at hu ⊢
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal (dilateLp τ hτ u) ξ) volume := by
    have hcont : Continuous (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hs)
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq_u : Integrable (fun η : E ↦ ‖η‖ ^ (2 * s) * ‖bochnerFourierReal u η‖ ^ 2) volume := by
    refine hu.norm.integrable_sq.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg η) s),
      mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg η), Nat.cast_ofNat,
      mul_comm s 2]
  have hae : (fun ξ : E ↦ ‖((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal (dilateLp τ hτ u) ξ‖ ^ 2)
      =ᵐ[volume]
      fun ξ : E ↦ (τ ^ (2 * (N : ℝ) - 2 * s)) *
        (‖τ • ξ‖ ^ (2 * s) * ‖bochnerFourierReal u (τ • ξ)‖ ^ 2) := by
    filter_upwards [bochnerFourierReal_dilateLp_ae hτ u] with ξ hξ
    rw [hξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
      Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _), mul_pow, mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm s 2,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le, Nat.cast_ofNat, norm_smul,
      Real.norm_of_nonneg hτ.le, Real.mul_rpow hτ.le (norm_nonneg ξ)]
    have hpow_ne : τ ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    have hsub : τ ^ (2 * (N : ℝ) - 2 * s) = τ ^ ((N : ℝ) * 2) * (τ ^ (2 * s))⁻¹ := by
      rw [Real.rpow_sub hτ, div_eq_mul_inv]
      congr 2
      ring
    calc (‖ξ‖ ^ (2 * s) * (τ ^ ((N : ℝ) * 2) * ‖bochnerFourierReal u (τ • ξ)‖ ^ 2))
        = (τ ^ ((N : ℝ) * 2) * (τ ^ (2 * s))⁻¹) *
            ((τ ^ (2 * s) * ‖ξ‖ ^ (2 * s)) * ‖bochnerFourierReal u (τ • ξ)‖ ^ 2) := by
          field_simp [hpow_ne]
      _ = (τ ^ (2 * (N : ℝ) - 2 * s)) *
            ((τ ^ (2 * s) * ‖ξ‖ ^ (2 * s)) * ‖bochnerFourierReal u (τ • ξ)‖ ^ 2) := by
          rw [← hsub]
  rw [integrable_congr hae]
  exact (hsq_u.comp_smul hτ.ne').const_mul (τ ^ (2 * (N : ℝ) - 2 * s))

/-- Dilation `u_τ(x) = u(τ⁻¹ • x)` on the weighted Sobolev space `WeightedHs N s`. -/
def dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) (hτ : 0 < τ) (u : WeightedHs N s) :
    WeightedHs N s where
  val := dilateLp τ hτ u.val
  mem_sobolev := memHs_dilateLp hs hτ u.mem_sobolev
  integrable_weight_sq := by
    let E := EuclideanSpace ℝ (Fin N)
    have hae : (fun x : E ↦ ‖x‖ ^ 2 * ((dilateLp τ hτ u.val) x) ^ 2) =ᵐ[volume]
        fun x : E ↦ τ ^ 2 * (‖τ⁻¹ • x‖ ^ 2 * (u.val (τ⁻¹ • x)) ^ 2) := by
      filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
      rw [hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), mul_pow, inv_pow]
      have hτ0 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
      field_simp [hτ0]
    rw [integrable_congr hae]
    exact (u.integrable_weight_sq.comp_smul (inv_ne_zero hτ.ne')).const_mul (τ ^ 2)

@[simp]
theorem dilateWeightedHs_val {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) (hτ : 0 < τ) (u : WeightedHs N s) :
    (dilateWeightedHs hs τ hτ u).val = dilateLp τ hτ u.val := by
  rfl

end DilationCalculus

/-! ### Action Functional $\Phi_\lambda$, Dilation Scaling Laws, and Lemma 2.1 -/

section ActionAndPohozaev

variable {N : ℕ}

namespace WeightedHs

/-- Nonlinear `L^q(ℝ^N)` potential integral `∫_{ℝ^N} |u(x)|^q dx`. -/
def powerEnergy {s : ℝ} (q : ℝ) (u : WeightedHs N s) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ q

theorem powerEnergy_def {s : ℝ} (q : ℝ) (u : WeightedHs N s) :
    u.powerEnergy q = ∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ q := by
  rfl

theorem powerEnergy_nonneg {s : ℝ} (q : ℝ) (u : WeightedHs N s) : 0 ≤ u.powerEnergy q :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q

end WeightedHs

/-- Action functional
`Φ_λ(u) = (1/2) ∫ [|(-Δ)^{s/2} u|^2 + |x|^2 u^2 - λ u^2] dx - (1/q) ∫ |u|^q dx`. -/
def actionFunctional {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : ℝ :=
  (1 / 2) * (u.kineticEnergy + u.potentialEnergy - lam * u.mass) - (1 / q) * u.powerEnergy q

theorem actionFunctional_def {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) :
    actionFunctional q lam u =
      (1 / 2) * (u.kineticEnergy + u.potentialEnergy - lam * u.mass) -
        (1 / q) * u.powerEnergy q := by
  rfl

/-- Exact scaling of `L²` mass under dilation `u_τ(x) = u(τ⁻¹ • x)`:
`∫ |u_τ|^2 dx = τ^N ∫ |u|^2 dx`. -/
theorem mass_dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ) (u : WeightedHs N s) :
    (dilateWeightedHs hs τ hτ u).mass = τ ^ (N : ℝ) * u.mass := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [WeightedHs.mass_def, WeightedHs.mass_def]
  have hae : (fun x : E ↦ ((dilateWeightedHs hs τ hτ u).val x) ^ 2) =ᵐ[volume]
      fun x : E ↦ (u.val (τ⁻¹ • x)) ^ 2 := by
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx]
  rw [integral_congr_ae hae, integral_comp_inv_smul (N := N) hτ (fun y : E ↦ (u.val y) ^ 2),
    smul_eq_mul]

/-- Exact scaling of harmonic potential energy under dilation `u_τ(x) = u(τ⁻¹ • x)`:
`∫ ‖x‖² |u_τ(x)|^2 dx = τ^{N+2} ∫ ‖x‖² |u(x)|^2 dx`. -/
theorem potentialEnergy_dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ)
    (u : WeightedHs N s) :
    (dilateWeightedHs hs τ hτ u).potentialEnergy = τ ^ ((N : ℝ) + 2) * u.potentialEnergy := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [WeightedHs.potentialEnergy_def, WeightedHs.potentialEnergy_def]
  have hae : (fun x : E ↦ ‖x‖ ^ 2 * ((dilateWeightedHs hs τ hτ u).val x) ^ 2) =ᵐ[volume]
      fun x : E ↦ τ ^ 2 * (‖τ⁻¹ • x‖ ^ 2 * (u.val (τ⁻¹ • x)) ^ 2) := by
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le),
      mul_pow, inv_pow]
    have hτ0 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
    field_simp [hτ0]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_inv_smul (N := N) hτ (fun y : E ↦ ‖y‖ ^ 2 * (u.val y) ^ 2), smul_eq_mul,
    ← mul_assoc, Real.rpow_add hτ, Real.rpow_two, mul_comm (τ ^ (N : ℝ)) (τ ^ 2)]

/-- Exact scaling of nonlinear `L^q` potential under dilation `u_τ(x) = u(τ⁻¹ • x)`:
`∫ |u_τ(x)|^q dx = τ^N ∫ |u(x)|^q dx`. -/
theorem powerEnergy_dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ) (q : ℝ)
    (u : WeightedHs N s) :
    (dilateWeightedHs hs τ hτ u).powerEnergy q = τ ^ (N : ℝ) * u.powerEnergy q := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [WeightedHs.powerEnergy_def, WeightedHs.powerEnergy_def]
  have hae : (fun x : E ↦ |(dilateWeightedHs hs τ hτ u).val x| ^ q) =ᵐ[volume]
      fun x : E ↦ |u.val (τ⁻¹ • x)| ^ q := by
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx]
  rw [integral_congr_ae hae, integral_comp_inv_smul (N := N) hτ (fun y : E ↦ |u.val y| ^ q),
    smul_eq_mul]

/-- Exact scaling of fractional kinetic energy under dilation `u_τ(x) = u(τ⁻¹ • x)`:
`∫ |(-Δ)^{s/2} u_τ|^2 dx = τ^{N - 2s} ∫ |(-Δ)^{s/2} u|^2 dx`. -/
theorem kineticEnergy_dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ)
    (u : WeightedHs N s) :
    (dilateWeightedHs hs τ hτ u).kineticEnergy = τ ^ ((N : ℝ) - 2 * s) * u.kineticEnergy := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [WeightedHs.kineticEnergy_def, WeightedHs.kineticEnergy_def,
    fracDirichletForm_self_eq_integral hs (dilateWeightedHs hs τ hτ u).mem_sobolev,
    fracDirichletForm_self_eq_integral hs u.mem_sobolev]
  have hae : (fun ξ : E ↦
      ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal (dilateWeightedHs hs τ hτ u).val ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ (τ ^ (2 * (N : ℝ) - 2 * s)) *
        (‖τ • ξ‖ ^ (2 * s) * ‖bochnerFourierReal u.val (τ • ξ)‖ ^ 2) := by
    filter_upwards [bochnerFourierReal_dilateLp_ae hτ u.val] with ξ hξ
    dsimp only [dilateWeightedHs]
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _),
      mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le, Nat.cast_ofNat, norm_smul,
      Real.norm_of_nonneg hτ.le, Real.mul_rpow hτ.le (norm_nonneg ξ)]
    have hpow_ne : τ ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
    have hsub : τ ^ (2 * (N : ℝ) - 2 * s) = τ ^ ((N : ℝ) * 2) * (τ ^ (2 * s))⁻¹ := by
      rw [Real.rpow_sub hτ, div_eq_mul_inv]
      congr 2
      ring
    calc (‖ξ‖ ^ (2 * s) * (τ ^ ((N : ℝ) * 2) * ‖bochnerFourierReal u.val (τ • ξ)‖ ^ 2))
        = (τ ^ ((N : ℝ) * 2) * (τ ^ (2 * s))⁻¹) *
            ((τ ^ (2 * s) * ‖ξ‖ ^ (2 * s)) * ‖bochnerFourierReal u.val (τ • ξ)‖ ^ 2) := by
          field_simp [hpow_ne]
      _ = (τ ^ (2 * (N : ℝ) - 2 * s)) *
            ((τ ^ (2 * s) * ‖ξ‖ ^ (2 * s)) * ‖bochnerFourierReal u.val (τ • ξ)‖ ^ 2) := by
          rw [← hsub]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_pos (N := N) hτ
      (fun η : E ↦ ‖η‖ ^ (2 * s) * ‖bochnerFourierReal u.val η‖ ^ 2),
    smul_eq_mul, ← mul_assoc, ← Real.rpow_add hτ]
  congr 2
  ring

/-- Exact scaling expansion of `Φ_λ(u_τ)` for `τ > 0`. -/
theorem actionFunctional_dilateWeightedHs {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ)
    (q lam : ℝ) (u : WeightedHs N s) :
    actionFunctional q lam (dilateWeightedHs hs τ hτ u) =
      (1 / 2) * (τ ^ ((N : ℝ) - 2 * s) * u.kineticEnergy +
        τ ^ ((N : ℝ) + 2) * u.potentialEnergy - lam * (τ ^ (N : ℝ) * u.mass)) -
        (1 / q) * (τ ^ (N : ℝ) * u.powerEnergy q) := by
  rw [actionFunctional, kineticEnergy_dilateWeightedHs hs hτ u,
    potentialEnergy_dilateWeightedHs hs hτ u, mass_dilateWeightedHs hs hτ u,
    powerEnergy_dilateWeightedHs hs hτ q u]

/-- Derivative of the dilation action curve `τ ↦ Φ_λ(u_τ)` at `τ = 1`. -/
theorem hasDerivAt_actionFunctional_dilateWeightedHs_one {s : ℝ}
    (q lam : ℝ) (u : WeightedHs N s) :
    HasDerivAt
      (fun τ : ℝ ↦
        (1 / 2) * (τ ^ ((N : ℝ) - 2 * s) * u.kineticEnergy +
          τ ^ ((N : ℝ) + 2) * u.potentialEnergy - lam * (τ ^ (N : ℝ) * u.mass)) -
          (1 / q) * (τ ^ (N : ℝ) * u.powerEnergy q))
      ((1 / 2) * (((N : ℝ) - 2 * s) * u.kineticEnergy +
        ((N : ℝ) + 2) * u.potentialEnergy - (N : ℝ) * lam * u.mass) -
        ((N : ℝ) / q) * u.powerEnergy q)
      1 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ ((N : ℝ) - 2 * s)) ((N : ℝ) - 2 * s) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := (N : ℝ) - 2 * s)
      (Or.inl one_ne_zero))
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ ((N : ℝ) + 2)) ((N : ℝ) + 2) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := (N : ℝ) + 2) (Or.inl one_ne_zero))
  have h3 : HasDerivAt (fun τ : ℝ ↦ τ ^ (N : ℝ)) (N : ℝ) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := (N : ℝ)) (Or.inl one_ne_zero))
  have hcomb := (((h1.mul_const u.kineticEnergy).add (h2.mul_const u.potentialEnergy)).sub
    ((h3.mul_const u.mass).const_mul lam)).const_mul (1 / 2) |>.sub
    (((h3.mul_const (u.powerEnergy q)).const_mul (1 / q)))
  refine hcomb.congr_deriv ?_
  ring

/-- Weak solution predicate for `(-Δ)^s u + |x|^2 u = λ u + |u|^{q-2} u` in `W`:
`u ∈ L^q(ℝ^N)` and for all test functions `v ∈ W ∩ L^q(ℝ^N)`,
`⟪(-Δ)^{s/2} u, (-Δ)^{s/2} v⟫ + ∫ ‖x‖² u v = λ ∫ u v + ∫ |u|^{q-2} u v`. -/
@[expose]
def IsWeakSolution {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u.val x| ^ q) volume ∧
  ∀ v : WeightedHs N s,
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume →
    fracDirichletForm s u.val v.val +
      (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x)) =
      lam * (∫ x : EuclideanSpace ℝ (Fin N), u.val x * v.val x) +
        ∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ (q - 2) * u.val x * v.val x

/-- **Nehari identity**: any weak solution `u ∈ W` of (2.1) satisfies
`∫ |(-Δ)^{s/2} u|^2 dx + ∫ |x|^2 u^2 dx = λ ∫ u^2 dx + ∫ |u|^q dx`. -/
theorem nehari_identity {s q lam : ℝ} (hq : 0 < q) {u : WeightedHs N s}
    (hu : IsWeakSolution q lam u) :
    u.kineticEnergy + u.potentialEnergy = lam * u.mass + u.powerEnergy q := by
  have htest := hu.2 u hu.1
  have hpot :
      (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * u.val x)) = u.potentialEnergy := by
    rw [WeightedHs.potentialEnergy_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hmass : (∫ x : EuclideanSpace ℝ (Fin N), u.val x * u.val x) = u.mass := by
    rw [WeightedHs.mass_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hpow : (∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ (q - 2) * u.val x * u.val x) =
      u.powerEnergy q := by
    rw [WeightedHs.powerEnergy_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : u.val x = 0
    · simp [hx, Real.zero_rpow hq.ne']
    · have habs : 0 < |u.val x| := abs_pos.mpr hx
      calc |u.val x| ^ (q - 2) * u.val x * u.val x
          = |u.val x| ^ (q - 2) * |u.val x| ^ (2 : ℝ) := by
            rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
        _ = |u.val x| ^ (q - 2 + 2) := (Real.rpow_add habs (q - 2) 2).symm
        _ = |u.val x| ^ q := by ring_nf
  rw [WeightedHs.kineticEnergy_def, ← hpot, ← hmass, ← hpow]
  exact htest

/-- Pohožaev integral identity (2.2):
`(N - 2s) ∫ |(-Δ)^{s/2} u|^2 dx + (N + 2) ∫ |x|^2 u^2 dx = N λ ∫ u^2 dx + (2N / q) ∫ |u|^q dx`. -/
def PohozaevIdentity {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  ((N : ℝ) - 2 * s) * u.kineticEnergy + ((N : ℝ) + 2) * u.potentialEnergy =
    (N : ℝ) * lam * u.mass + (2 * (N : ℝ) / q) * u.powerEnergy q

theorem PohozaevIdentity_def {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) :
    PohozaevIdentity q lam u ↔
      ((N : ℝ) - 2 * s) * u.kineticEnergy + ((N : ℝ) + 2) * u.potentialEnergy =
        (N : ℝ) * lam * u.mass + (2 * (N : ℝ) / q) * u.powerEnergy q := by
  rfl

/-- Symmetry derivative identity: if `F : ℝ → ℝ` is differentiable at `1` with derivative `d`
and satisfies `F(τ) = τ^α F(τ⁻¹)` for all `τ > 0`, then `d = (α / 2) F(1)`. -/
theorem deriv_at_one_of_inv_rpow_symm {F : ℝ → ℝ} {d α : ℝ}
    (hd : HasDerivAt F d 1)
    (hsym : ∀ τ : ℝ, 0 < τ → F τ = τ ^ α * F τ⁻¹) :
    d = (α / 2) * F 1 := by
  have hinv : HasDerivAt (fun τ : ℝ ↦ τ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hd' : HasDerivAt F d (1 : ℝ)⁻¹ := by simpa using hd
  have hcomp : HasDerivAt (fun τ : ℝ ↦ F τ⁻¹) (d * (-1)) 1 := hd'.comp (1 : ℝ) hinv
  have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ α) α 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α) (Or.inl one_ne_zero)
  have hprod : HasDerivAt (fun τ : ℝ ↦ τ ^ α * F τ⁻¹)
      (α * F (1 : ℝ)⁻¹ + (1 : ℝ) ^ α * (d * (-1))) 1 :=
    hpow.mul hcomp
  have hev : F =ᶠ[nhds (1 : ℝ)] fun τ : ℝ ↦ τ ^ α * F τ⁻¹ := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with τ hτ
    exact hsym τ hτ
  have heq := hd.unique (hprod.congr_of_eventuallyEq hev)
  simp only [inv_one, Real.one_rpow] at heq
  linarith

/-- Inversion symmetry of the `L²` dilation pairing `M(τ) = ∫ u(x) u_τ(x) dx`:
`M(τ) = τ^N M(τ⁻¹)` for all `τ > 0`. -/
theorem mass_pair_inv_symm {s : ℝ} (hs : 0 ≤ s) (u : WeightedHs N s) {τ : ℝ} (hτ : 0 < τ) :
    (∫ x : EuclideanSpace ℝ (Fin N), u.val x * (dilateWeightedHs hs τ hτ u).val x) =
      τ ^ (N : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          u.val x * (dilateWeightedHs hs τ⁻¹ (inv_pos.mpr hτ) u).val x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hlhs :
      (∫ x : E, u.val x * (dilateWeightedHs hs τ hτ u).val x) =
        ∫ x : E, u.val x * u.val (τ⁻¹ • x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx]
  have hrhs :
      (∫ x : E, u.val x * (dilateWeightedHs hs τ⁻¹ (inv_pos.mpr hτ) u).val x) =
        ∫ x : E, u.val x * u.val (τ • x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilateLp_ae (inv_pos.mpr hτ) u.val] with x hx
    rw [dilateWeightedHs_val, hx, inv_inv]
  rw [hlhs, hrhs]
  have hch := integral_comp_smul_pos (N := N) hτ (fun y : E ↦ u.val y * u.val (τ⁻¹ • y))
  have hcongr :
      (∫ x : E, u.val (τ • x) * u.val (τ⁻¹ • (τ • x))) =
        ∫ x : E, u.val x * u.val (τ • x) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    ring
  rw [hcongr, smul_eq_mul] at hch
  have hpow : τ ^ (N : ℝ) * τ ^ (-(N : ℝ)) = 1 := by
    rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
  calc (∫ y : E, u.val y * u.val (τ⁻¹ • y))
      = τ ^ (N : ℝ) * (τ ^ (-(N : ℝ)) * ∫ y : E, u.val y * u.val (τ⁻¹ • y)) := by
        rw [← mul_assoc, hpow, one_mul]
    _ = τ ^ (N : ℝ) * ∫ x : E, u.val x * u.val (τ • x) := by rw [hch]

/-- Inversion symmetry of the harmonic potential dilation pairing `P(τ) = ∫ ‖x‖² u(x) u_τ(x) dx`:
`P(τ) = τ^{N+2} P(τ⁻¹)` for all `τ > 0`. -/
theorem potential_pair_inv_symm {s : ℝ} (hs : 0 ≤ s) (u : WeightedHs N s) {τ : ℝ} (hτ : 0 < τ) :
    (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * (dilateWeightedHs hs τ hτ u).val x)) =
      τ ^ ((N : ℝ) + 2) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          ‖x‖ ^ 2 * (u.val x * (dilateWeightedHs hs τ⁻¹ (inv_pos.mpr hτ) u).val x) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hlhs :
      (∫ x : E, ‖x‖ ^ 2 * (u.val x * (dilateWeightedHs hs τ hτ u).val x)) =
        ∫ x : E, ‖x‖ ^ 2 * (u.val x * u.val (τ⁻¹ • x)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx]
  have hrhs :
      (∫ x : E, ‖x‖ ^ 2 * (u.val x * (dilateWeightedHs hs τ⁻¹ (inv_pos.mpr hτ) u).val x)) =
        ∫ x : E, ‖x‖ ^ 2 * (u.val x * u.val (τ • x)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilateLp_ae (inv_pos.mpr hτ) u.val] with x hx
    rw [dilateWeightedHs_val, hx, inv_inv]
  rw [hlhs, hrhs]
  have hch := integral_comp_smul_pos (N := N) hτ
    (fun y : E ↦ ‖y‖ ^ 2 * (u.val y * u.val (τ⁻¹ • y)))
  have hcongr :
      (∫ x : E, ‖τ • x‖ ^ 2 * (u.val (τ • x) * u.val (τ⁻¹ • (τ • x)))) =
        τ ^ 2 * ∫ x : E, ‖x‖ ^ 2 * (u.val x * u.val (τ • x)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg hτ.le, mul_pow, smul_smul,
      inv_mul_cancel₀ hτ.ne', one_smul]
    ring
  rw [hcongr, smul_eq_mul] at hch
  have hpow : τ ^ ((N : ℝ) + 2) * τ ^ (-(N : ℝ)) = τ ^ 2 := by
    have hsub : (N : ℝ) + 2 + -(N : ℝ) = (2 : ℝ) := by ring
    rw [← Real.rpow_add hτ, hsub, Real.rpow_two]
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
  calc (∫ y : E, ‖y‖ ^ 2 * (u.val y * u.val (τ⁻¹ • y)))
      = (τ ^ ((N : ℝ) + 2) * τ ^ (-(N : ℝ)) *
          ∫ y : E, ‖y‖ ^ 2 * (u.val y * u.val (τ⁻¹ • y))) / τ ^ 2 := by
        rw [hpow, mul_div_cancel_left₀ _ hτ2]
    _ = (τ ^ ((N : ℝ) + 2) *
          (τ ^ 2 * ∫ x : E, ‖x‖ ^ 2 * (u.val x * u.val (τ • x)))) / τ ^ 2 := by
        rw [mul_assoc, ← hch]
    _ = τ ^ ((N : ℝ) + 2) * ∫ x : E, ‖x‖ ^ 2 * (u.val x * u.val (τ • x)) := by
        field_simp [hτ2]

/-- Inversion symmetry of the fractional kinetic dilation pairing
`K(τ) = ⟪(-Δ)^{s/2} u, (-Δ)^{s/2} u_τ⟫`: `K(τ) = τ^{N - 2s} K(τ⁻¹)` for all `τ > 0`. -/
theorem kinetic_pair_inv_symm {s : ℝ} (hs : 0 ≤ s) (u : WeightedHs N s) {τ : ℝ} (hτ : 0 < τ) :
    fracDirichletForm s u.val (dilateWeightedHs hs τ hτ u).val =
      τ ^ ((N : ℝ) - 2 * s) *
        fracDirichletForm s u.val (dilateWeightedHs hs τ⁻¹ (inv_pos.mpr hτ) u).val := by
  let E := EuclideanSpace ℝ (Fin N)
  have hinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ
  rw [fracDirichletForm_eq_integral hs u.mem_sobolev (dilateWeightedHs hs τ hτ u).mem_sobolev,
    fracDirichletForm_eq_integral hs u.mem_sobolev
      (dilateWeightedHs hs τ⁻¹ hinv_pos u).mem_sobolev]
  have hlhs :
      (∫ ξ : E, ‖ξ‖ ^ (2 * s) *
          inner ℝ (bochnerFourierReal u.val ξ)
            (bochnerFourierReal (dilateWeightedHs hs τ hτ u).val ξ)) =
        τ ^ (N : ℝ) *
          ∫ ξ : E, ‖ξ‖ ^ (2 * s) *
            inner ℝ (bochnerFourierReal u.val ξ) (bochnerFourierReal u.val (τ • ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bochnerFourierReal_dilateLp_ae hτ u.val] with ξ hξ
    rw [dilateWeightedHs_val, hξ, ← Complex.real_smul, inner_smul_right]
    ring
  have hrhs :
      (∫ η : E, ‖η‖ ^ (2 * s) *
          inner ℝ (bochnerFourierReal u.val η)
            (bochnerFourierReal (dilateWeightedHs hs τ⁻¹ hinv_pos u).val η)) =
        τ ^ (-(N : ℝ)) *
          ∫ η : E, ‖η‖ ^ (2 * s) *
            inner ℝ (bochnerFourierReal u.val η) (bochnerFourierReal u.val (τ⁻¹ • η)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bochnerFourierReal_dilateLp_ae hinv_pos u.val] with η hη
    rw [dilateWeightedHs_val, hη, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le,
      ← Complex.real_smul, inner_smul_right]
    ring
  rw [hlhs, hrhs]
  have hch := integral_comp_smul_pos (N := N) hτ
    (fun η : E ↦ ‖η‖ ^ (2 * s) *
      inner ℝ (bochnerFourierReal u.val η) (bochnerFourierReal u.val (τ⁻¹ • η)))
  have hcongr :
      (∫ ξ : E, ‖τ • ξ‖ ^ (2 * s) *
          inner ℝ (bochnerFourierReal u.val (τ • ξ))
            (bochnerFourierReal u.val (τ⁻¹ • (τ • ξ)))) =
        τ ^ (2 * s) *
          ∫ ξ : E, ‖ξ‖ ^ (2 * s) *
            inner ℝ (bochnerFourierReal u.val ξ) (bochnerFourierReal u.val (τ • ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg hτ.le, Real.mul_rpow hτ.le (norm_nonneg ξ),
      smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [real_inner_comm (bochnerFourierReal u.val (τ • ξ)) (bochnerFourierReal u.val ξ)]
    ring
  rw [hcongr, smul_eq_mul] at hch
  set I₁ := ∫ ξ : E, ‖ξ‖ ^ (2 * s) *
    inner ℝ (bochnerFourierReal u.val ξ) (bochnerFourierReal u.val (τ • ξ))
  set I₂ := ∫ η : E, ‖η‖ ^ (2 * s) *
    inner ℝ (bochnerFourierReal u.val η) (bochnerFourierReal u.val (τ⁻¹ • η))
  have hrel : τ ^ (2 * s) * I₁ = τ ^ (-(N : ℝ)) * I₂ := hch
  have hpow : τ ^ ((N : ℝ) - 2 * s) * (τ ^ (2 * s) * I₁) = τ ^ (N : ℝ) * I₁ := by
    rw [← mul_assoc, ← Real.rpow_add hτ]
    congr 2
    ring
  rw [← hpow, hrel]

/-- Subcritical Sobolev embedding integrability `|u|^q ∈ L¹(ℝ^N)` for every `u ∈ WeightedHs N s`
(`N ≥ 1`, `0 < s`, `2 < q < 2_s^*`). -/
theorem integrable_rpow_of_subcritical (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) (u : WeightedHs N s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u.val x| ^ q) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  exact PaperLib.RealFracSobolev.integrable_abs_rpow_of_harmonicSubcritical hs hqh.1.le hqh.2
    (u.toHarmonic hs)

theorem powerEnergy_eq_harmonic {s q : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    u.powerEnergy q =
      ∫ x : EuclideanSpace ℝ (Fin N), |(u.toHarmonic hs).toFracSobolev.toLp x| ^ q := by
  rw [WeightedHs.powerEnergy_def, WeightedHs.toLp_toHarmonic]

theorem actionFunctional_eq_harmonic {s : ℝ} (hs : 0 < s) (q lam : ℝ) (u : WeightedHs N s) :
    actionFunctional q lam u =
      PaperLib.RealFracSobolev.harmonicActionFunctional q lam (u.toHarmonic hs) := by
  rw [actionFunctional_def, PaperLib.RealFracSobolev.harmonicActionFunctional_def,
    PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
    WeightedHs.harmonicKineticEnergy_toHarmonic, WeightedHs.harmonicPotentialEnergy_toHarmonic,
    WeightedHs.harmonicMass_toHarmonic, powerEnergy_eq_harmonic hs]

/-- Equivalence between `IsWeakSolution q lam u` on `WeightedHs N s` and
`PaperLib.RealFracSobolev.IsHarmonicWeakSolution q lam (u.toHarmonic hs)` (`N ≥ 1`, `0 < s`,
`2 < q < 2_s^*`). -/
theorem isWeakSolution_iff_harmonic (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) (u : WeightedHs N s) :
    IsWeakSolution q lam u ↔
      PaperLib.RealFracSobolev.IsHarmonicWeakSolution q lam (u.toHarmonic hs) := by
  constructor
  · intro hu w
    let v : WeightedHs N s := WeightedHs.ofHarmonic w
    have hvw : v.toHarmonic hs = w := WeightedHs.toHarmonic_ofHarmonic w
    have htest := hu.2 v (integrable_rpow_of_subcritical hN hs hq v)
    rw [← hvw, WeightedHs.harmonicSchrodingerForm_toHarmonic,
      PaperLib.RealFracSobolev.inner_toLp_eq_integral, WeightedHs.toLp_toHarmonic,
      WeightedHs.toLp_toHarmonic]
    linarith
  · intro hu
    refine ⟨integrable_rpow_of_subcritical hN hs hq u, fun v _ ↦ ?_⟩
    have htest := hu (v.toHarmonic hs)
    rw [WeightedHs.harmonicSchrodingerForm_toHarmonic,
      PaperLib.RealFracSobolev.inner_toLp_eq_integral, WeightedHs.toLp_toHarmonic,
      WeightedHs.toLp_toHarmonic] at htest
    linarith

/-- Equivalence between `PohozaevIdentity q lam u` and
`PaperLib.RealFracSobolev.HarmonicPohozaevIdentity q lam (u.toHarmonic hs)`. -/
theorem pohozaevIdentity_iff_harmonic {s q lam : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    PohozaevIdentity q lam u ↔
      PaperLib.RealFracSobolev.HarmonicPohozaevIdentity q lam (u.toHarmonic hs) := by
  rw [PohozaevIdentity_def, PaperLib.RealFracSobolev.HarmonicPohozaevIdentity_def,
    finrank_euclideanSpace_fin, WeightedHs.harmonicKineticEnergy_toHarmonic,
    WeightedHs.harmonicPotentialEnergy_toHarmonic, WeightedHs.harmonicMass_toHarmonic,
    ← powerEnergy_eq_harmonic hs]
  constructor <;> intro h <;> linarith

/-- **Lemma 2.1 (Pohožaev identity)**: for `N ≥ 1`, `0 < s ≤ 1`, and `2 < q < 2_s^*`, every weak
solution `u ∈ W` of (2.1) satisfies the Pohožaev identity (2.2):
`(N - 2s) ∫ |(-Δ)^{s/2} u|^2 dx + (N + 2) ∫ |x|^2 u^2 dx = N λ ∫ u^2 dx + (2N / q) ∫ |u|^q dx`. -/
theorem pohozaev_identity (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsSobolevSubcritical N s q) {u : WeightedHs N s}
    (hu : IsWeakSolution q lam u) :
    PohozaevIdentity q lam u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [pohozaevIdentity_iff_harmonic hs]
  exact PaperLib.RealFracSobolev.harmonicFracSchrodinger_pohozaev hs₁
    ((isSobolevSubcritical_iff_harmonic hN).mp hq)
    ((isWeakSolution_iff_harmonic hN hs hq u).mp hu)

end ActionAndPohozaev

end Papers.arxiv_2209_05389
