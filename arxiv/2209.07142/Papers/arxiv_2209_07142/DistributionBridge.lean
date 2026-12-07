module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.DistributionalLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mathlib Distribution Bridge for Two-Delta Density Limits

This module lifts the spacetime distributional pairings and dominated convergence theorems of
`Papers.arxiv_2209_07142.DistributionalLimit` to Mathlib's bundled spaces `𝓓(Ω, ℝ)` and
`𝓓'(Ω, ℝ)` on the open upper half-plane `ℝ × (0, ∞)` (and on `⊤`), and provides a smooth
`arctan`-mollified non-vacuity witness.

## Main declarations

* `Papers.arxiv_2209_07142.upperHalfPlane`: open upper half-plane `ℝ × (0, ∞)` in `ℝ × ℝ`.
* `Papers.arxiv_2209_07142.curveDiracDist`,
  `Papers.arxiv_2209_07142.twoDeltaDensityDist`: spacetime Dirac and two-delta density
  distributions in `𝓓'(upperHalfPlane, ℝ)`, with evaluation lemmas.
* `Papers.arxiv_2209_07142.tendsto_twoDeltaDensity_testFunction`: specialization of
  `tendsto_twoDeltaDensity_of_tendsto_potential` to `φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)`.
* `Papers.arxiv_2209_07142.lineDeriv_ofFun_eq_integral_deriv`,
  `Papers.arxiv_2209_07142.tendsto_lineDeriv_ofFun_twoDeltaDensity`: identification of the
  distributional `x`-derivative `Distribution.lineDerivCLM (1, 0) (Distribution.ofFun ...)` on
  `upperHalfPlane` and its vanishing viscosity limit to `twoDeltaDensityDist`.
* `Papers.arxiv_2209_07142.tendsto_twoDeltaDensity_arctan_witness`: smooth `arctan`-mollified
  two-jump potential witness establishing joint non-vacuity.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): distributional formulation on `ℝ × (0, ∞)` following eqs.
  `(intro-1)`–`(intro-2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Distributions BoundedContinuousFunction

namespace Papers.arxiv_2209_07142

/-! ### 1. Upper Half-Plane and Bundled Two-Delta Distributions -/

section Distributions

/-- Open upper half-plane `ℝ × (0, ∞)` in `ℝ × ℝ`. -/
def upperHalfPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨Set.univ ×ˢ Set.Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩

/-- Unfolding lemma for `upperHalfPlane`. -/
theorem upperHalfPlane_def :
    upperHalfPlane = ⟨Set.univ ×ˢ Set.Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩ := by
  rfl

/-- Underlying set of `upperHalfPlane`. -/
@[simp, grind =]
theorem coe_upperHalfPlane : (upperHalfPlane : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  rfl

private lemma integrableOn_curve_of_bounded {γ : ℝ → ℝ} (hγ : Measurable γ) {g : ℝ × ℝ →ᵇ ℝ}
    {R : ℝ} : IntegrableOn (fun t : ℝ ↦ g (γ t, t)) (Ioc 0 R) := by
  have hmeas : Measurable (fun t : ℝ ↦ g (γ t, t)) :=
    g.continuous.measurable.comp (hγ.prodMk measurable_id)
  have hconst : IntegrableOn (fun _ : ℝ ↦ ‖g‖) (Ioc 0 R) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  exact hconst.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun t ↦ g.norm_coe_le_norm (γ t, t))

private lemma integrableOn_curve_testFun {γ : ℝ → ℝ} (hγ : Measurable γ)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    IntegrableOn (fun t : ℝ ↦ φ (γ t, t)) (Ioi 0) := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 0
  have hsub : (tsupport (φ : ℝ × ℝ → ℝ)) ⊆ Metric.closedBall (0 : ℝ × ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hmeas : Measurable (fun t : ℝ ↦ φ (γ t, t)) :=
    φ.continuous.measurable.comp (hγ.prodMk measurable_id)
  have hdom : IntegrableOn (fun _ : ℝ ↦ ‖(φ : ℝ × ℝ →ᵇ ℝ)‖) (Ioc 0 R) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ φ (γ t, t)) (Ioc 0 R) :=
    hdom.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (φ : ℝ × ℝ →ᵇ ℝ).norm_coe_le_norm (γ t, t))
  have hint_ind : IntegrableOn ((Ioc 0 R).indicator fun t : ℝ ↦ φ (γ t, t)) (Ioi 0) :=
    (hint_ioc.integrable_indicator measurableSet_Ioc).integrableOn
  refine hint_ind.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  by_cases htR : t ≤ R
  · rw [indicator_of_mem (⟨ht, htR⟩ : t ∈ Ioc 0 R)]
  · have hR_lt : R < t := not_le.mp htR
    have hnot : (γ t, t) ∉ tsupport (φ : ℝ × ℝ → ℝ) := fun hmem ↦ by
      have hle : dist (γ t, t) (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp (hsub hmem)
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht] at hle
      exact not_lt_of_ge (le_trans (le_max_right _ _) hle) hR_lt
    rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ htR h.2),
      image_eq_zero_of_notMem_tsupport hnot]

private def curveBoundedIntegralCLM (γ : ℝ → ℝ) (hγ : Measurable γ) (R : ℝ) :
    (ℝ × ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in Ioc 0 R, g (γ t, t)
      map_add' := fun g₁ g₂ ↦ by
        simp only [add_apply]
        exact integral_add (integrableOn_curve_of_bounded hγ) (integrableOn_curve_of_bounded hγ)
      map_smul' := fun c g ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    (max R 0) fun g ↦ by
      have hle : ∀ t ∈ Ioc 0 R, ‖g (γ t, t)‖ ≤ ‖g‖ := fun t _ ↦ g.norm_coe_le_norm _
      have hint : IntegrableOn (fun _ : ℝ ↦ ‖g‖) (Ioc 0 R) :=
        integrableOn_const (by simp [Real.volume_Ioc])
      calc
        ‖∫ t in Ioc 0 R, g (γ t, t)‖
            ≤ ∫ t in Ioc 0 R, ‖g (γ t, t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc 0 R, ‖g‖ := setIntegral_mono_on
              (integrableOn_curve_of_bounded hγ).norm hint measurableSet_Ioc hle
        _ = (volume.real (Ioc 0 R)) * ‖g‖ := by rw [setIntegral_const, smul_eq_mul]
        _ = max R 0 * ‖g‖ := by
              rw [Measure.real_def, Real.volume_Ioc, sub_zero]
              cases le_total R 0 with
              | inl h => simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
              | inr h => simp [ENNReal.toReal_ofReal h, max_eq_left h]

private lemma curveBoundedIntegralCLM_apply (γ : ℝ → ℝ) (hγ : Measurable γ) (R : ℝ)
    (g : ℝ × ℝ →ᵇ ℝ) :
    curveBoundedIntegralCLM γ hγ R g = ∫ t in Ioc 0 R, g (γ t, t) :=
  rfl

/-- Spacetime Dirac distribution along a measurable curve `x = γ(t)` on `upperHalfPlane`, pairing
`φ : 𝓓(upperHalfPlane, ℝ)` with `∫ t in Ioi 0, φ (γ t, t)`. -/
def curveDiracDist (γ : ℝ → ℝ) (hγ : Measurable γ) : 𝓓'(upperHalfPlane, ℝ) :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ spacetimeDiracPairing γ (fun x t ↦ φ (x, t)))
    (fun φ ψ ↦ by
      simp only [spacetimeDiracPairing_def]
      exact integral_add (integrableOn_curve_testFun hγ φ) (integrableOn_curve_testFun hγ ψ))
    (fun c φ ↦ by
      simp only [spacetimeDiracPairing_def, smul_eq_mul]
      exact integral_const_mul c _)
    (fun K K_sub_Ω ↦ by
      obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
      set R : ℝ := max R₀ 0
      have hK_sub : (K : Set (ℝ × ℝ)) ⊆ Metric.closedBall (0 : ℝ × ℝ) R :=
        hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
      let L : 𝓓_{K}(ℝ × ℝ, ℝ) →L[ℝ] ℝ :=
        (curveBoundedIntegralCLM γ hγ R).comp
          (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ)
      refine L.continuous.congr fun f ↦ ?_
      rw [Function.comp_apply, spacetimeDiracPairing_def]
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply,
        ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM_apply,
        curveBoundedIntegralCLM_apply]
      have hcoe_lhs : (fun t : ℝ ↦ ((f : ℝ × ℝ →ᵇ ℝ) (γ t, t))) = fun t : ℝ ↦ f (γ t, t) := rfl
      have hcoe_rhs : (fun t : ℝ ↦ (TestFunction.ofSupportedIn K_sub_Ω f) (γ t, t)) =
          fun t : ℝ ↦ f (γ t, t) := rfl
      rw [hcoe_lhs, hcoe_rhs]
      have heq : EqOn (fun t : ℝ ↦ f (γ t, t))
          ((Ioc 0 R).indicator fun t : ℝ ↦ f (γ t, t)) (Ioi 0) := fun t ht ↦ by
        by_cases htR : t ≤ R
        · rw [indicator_of_mem (⟨ht, htR⟩ : t ∈ Ioc 0 R)]
        · have hR_lt : R < t := not_le.mp htR
          have hnotK : (γ t, t) ∉ (K : Set (ℝ × ℝ)) := fun hmem ↦ by
            have hle : dist (γ t, t) (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp (hK_sub hmem)
            rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos ht] at hle
            exact not_lt_of_ge (le_trans (le_max_right _ _) hle) hR_lt
          rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ htR h.2)]
          exact f.zero_on_compl hnotK
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self])

/-- Evaluation of `curveDiracDist` against `φ : 𝓓(upperHalfPlane, ℝ)`. -/
@[simp, grind =]
theorem curveDiracDist_apply (γ : ℝ → ℝ) (hγ : Measurable γ) (φ : 𝓓(upperHalfPlane, ℝ)) :
    curveDiracDist γ hγ φ = spacetimeDiracPairing γ (fun x t ↦ φ (x, t)) := by
  rfl

/-- Two-delta density distribution `ρc • δ_{x = γc(t)} + ρd • δ_{x = γd(t)}` in
`𝓓'(upperHalfPlane, ℝ)`. -/
def twoDeltaDensityDist (ρc ρd : ℝ) (γc γd : ℝ → ℝ)
    (hγc : Measurable γc) (hγd : Measurable γd) : 𝓓'(upperHalfPlane, ℝ) :=
  ρc • curveDiracDist γc hγc + ρd • curveDiracDist γd hγd

/-- Unfolding lemma for `twoDeltaDensityDist`. -/
theorem twoDeltaDensityDist_def (ρc ρd : ℝ) (γc γd : ℝ → ℝ)
    (hγc : Measurable γc) (hγd : Measurable γd) :
    twoDeltaDensityDist ρc ρd γc γd hγc hγd =
      ρc • curveDiracDist γc hγc + ρd • curveDiracDist γd hγd := by
  rfl

/-- Evaluation of `twoDeltaDensityDist` against `φ : 𝓓(upperHalfPlane, ℝ)`. -/
@[simp, grind =]
theorem twoDeltaDensityDist_apply (ρc ρd : ℝ) (γc γd : ℝ → ℝ)
    (hγc : Measurable γc) (hγd : Measurable γd) (φ : 𝓓(upperHalfPlane, ℝ)) :
    twoDeltaDensityDist ρc ρd γc γd hγc hγd φ =
      twoDeltaDensityPairing ρc ρd γc γd (fun x t ↦ φ (x, t)) := by
  simp [twoDeltaDensityDist_def, twoDeltaDensityPairing_def, smul_eq_mul]

end Distributions

/-! ### 2. Distributional Limits on Mathlib Test Functions and Distributions -/

section DistributionalConvergence

/-- Specialization of `tendsto_twoDeltaDensity_of_tendsto_potential` to Mathlib bundled test
functions `φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × ℝ)), ℝ)`. -/
theorem tendsto_twoDeltaDensity_testFunction
    {ρc ρd : ℝ} {γc γd : ℝ → ℝ}
    (hγc_meas : Measurable γc) (hγd_meas : Measurable γd) (hγ_le : ∀ t > 0, γc t ≤ γd t)
    {Rε : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {M : ℝ}
    (hRε_meas : ∀ ε > 0,
      AEStronglyMeasurable (Function.uncurry (Rε ε)) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hRε_cd : ∀ ε > 0, ∀ t > 0, ContDiff ℝ 1 (fun x ↦ Rε ε x t))
    (hRε_bdd : ∀ ε > 0, ∀ x t, 0 < t → |Rε ε x t| ≤ M)
    (hRε_lim : ∀ t > 0, ∀ᵐ x : ℝ, Tendsto (fun ε ↦ Rε ε x t) (𝓝[>] 0) (𝓝 (R x t)))
    (hR_eq : ∀ t > 0,
      ∀ᵐ x : ℝ, R x t = if x < γc t then 0 else if x < γd t then ρc else ρc + ρd)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × ℝ)), ℝ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, deriv (fun y ↦ Rε ε y t) x * φ (x, t))
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing ρc ρd γc γd (fun x t ↦ φ (x, t)))) := by
  have huncurry : Function.uncurry (fun x t ↦ φ (x, t)) = (φ : ℝ × ℝ → ℝ) := by
    ext ⟨x, t⟩; rfl
  have hcd : ContDiff ℝ 1 (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.contDiff.of_le (by simp)
  have hsupp : HasCompactSupport (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.hasCompactSupport
  exact tendsto_twoDeltaDensity_of_tendsto_potential hγc_meas hγd_meas hγ_le
    hRε_meas hRε_cd hRε_bdd hRε_lim hR_eq hcd hsupp

private lemma locallyIntegrableOn_upperHalfPlane_of_bounded {F : ℝ → ℝ → ℝ} {M : ℝ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hF_bdd : ∀ x t, 0 < t → |F x t| ≤ M) :
    LocallyIntegrableOn (Function.uncurry F) upperHalfPlane volume := by
  have hloc : LocallyIntegrable (Function.uncurry F) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) := by
    refine (locallyIntegrable_const (max M 0)).mono hF_meas ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)]
      with p hp
    have hnorm : |F p.1 p.2| ≤ M := hF_bdd p.1 p.2 hp.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    exact le_trans hnorm (le_max_left M 0)
  rw [coe_upperHalfPlane]
  exact locallyIntegrableOn_of_locallyIntegrable_restrict hloc

/-- Identification of the distributional spatial derivative `Distribution.lineDerivCLM (1, 0)`
of `Distribution.ofFun upperHalfPlane (Function.uncurry F) volume ⊤` with
`∫ t in Ioi 0, ∫ x, deriv (fun y ↦ F y t) x * φ (x, t)` for any bounded, measurable,
spatially `C¹` potential `F`. -/
theorem lineDeriv_ofFun_eq_integral_deriv {F : ℝ → ℝ → ℝ} {M : ℝ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hF_cd : ∀ t > 0, ContDiff ℝ 1 (fun x ↦ F x t))
    (hF_bdd : ∀ x t, 0 < t → |F x t| ≤ M)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
      (Distribution.ofFun upperHalfPlane (Function.uncurry F) volume ⊤) φ =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, deriv (fun y ↦ F y t) x * φ (x, t) := by
  have hF_loc := locallyIntegrableOn_upperHalfPlane_of_bounded hF_meas hF_bdd
  let ψ : 𝓓(upperHalfPlane, ℝ) := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
  have hψ_eq : ∀ x t : ℝ, ψ (x, t) = deriv (fun y ↦ φ (y, t)) x := fun x t ↦ by
    change (TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ) (x, t) = _
    rw [TestFunction.lineDerivCLM_apply_of_le (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    have hdiff : HasFDerivAt (φ : ℝ × ℝ → ℝ) (fderiv ℝ (φ : ℝ × ℝ → ℝ) (x, t)) (x, t) :=
      ((φ.contDiff.differentiable (by simp)) (x, t)).hasFDerivAt
    have hline : HasFDerivAt (fun y : ℝ ↦ (y, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hcomp : HasDerivAt (fun y : ℝ ↦ φ (y, t))
        ((fderiv ℝ (φ : ℝ × ℝ → ℝ) (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) x := by
      change HasDerivAt ((φ : ℝ × ℝ → ℝ) ∘ fun y : ℝ ↦ (y, t)) _ x
      exact (hdiff.comp x hline).hasDerivAt
    have hld : lineDeriv ℝ (φ : ℝ × ℝ → ℝ) (x, t) (1, 0) =
        fderiv ℝ (φ : ℝ × ℝ → ℝ) (x, t) (1, 0) :=
      (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
    rw [hld]
    simpa [ContinuousLinearMap.inl_apply] using hcomp.deriv.symm
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ψ p * Function.uncurry F p)
      (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) := by
    simpa [smul_eq_mul] using (ψ.integrable_smul hF_loc).restrict (s := univ ×ˢ Ioi (0 : ℝ))
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint_vol : Integrable (fun p : ℝ × ℝ ↦ ψ p * Function.uncurry F p)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← hvol]; exact hint_prod
  have hcompl : ∀ p ∉ (upperHalfPlane : Set (ℝ × ℝ)), ψ p • Function.uncurry F p = 0 := by
    intro p hp
    simp [ψ.zero_on_compl hp]
  have hderiv_eq :
      Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane (Function.uncurry F) volume ⊤) φ =
          spatialDerivPairing F (fun x t ↦ φ (x, t)) := by
    rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hF_loc]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall hcompl)]
    rw [coe_upperHalfPlane, hvol]
    simp_rw [smul_eq_mul]
    rw [integral_prod_symm _ hint_vol, spatialDerivPairing_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.uncurry]
    rw [hψ_eq x t, mul_comm]
  have huncurry : Function.uncurry (fun x t ↦ φ (x, t)) = (φ : ℝ × ℝ → ℝ) := by
    ext ⟨x, t⟩; rfl
  have hφ_cd : ContDiff ℝ 1 (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.contDiff.of_le (by simp)
  have hφ_supp : HasCompactSupport (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.hasCompactSupport
  rw [hderiv_eq, ← integral_deriv_mul_eq_spatialDerivPairing hF_cd hφ_cd hφ_supp]

/-- Vanishing viscosity convergence in Mathlib's distribution space `𝓓'(upperHalfPlane, ℝ)`:
the distributional spatial derivative `Distribution.lineDerivCLM (1, 0)` of `Rε ε` converges
pointwise on every `φ : 𝓓(upperHalfPlane, ℝ)` as `ε → 0⁺` to `twoDeltaDensityDist`. -/
theorem tendsto_lineDeriv_ofFun_twoDeltaDensity
    {ρc ρd : ℝ} {γc γd : ℝ → ℝ}
    (hγc_meas : Measurable γc) (hγd_meas : Measurable γd) (hγ_le : ∀ t > 0, γc t ≤ γd t)
    {Rε : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {M : ℝ}
    (hRε_meas : ∀ ε > 0,
      AEStronglyMeasurable (Function.uncurry (Rε ε)) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hRε_cd : ∀ ε > 0, ∀ t > 0, ContDiff ℝ 1 (fun x ↦ Rε ε x t))
    (hRε_bdd : ∀ ε > 0, ∀ x t, 0 < t → |Rε ε x t| ≤ M)
    (hRε_lim : ∀ t > 0, ∀ᵐ x : ℝ, Tendsto (fun ε ↦ Rε ε x t) (𝓝[>] 0) (𝓝 (R x t)))
    (hR_eq : ∀ t > 0,
      ∀ᵐ x : ℝ, R x t = if x < γc t then 0 else if x < γd t then ρc else ρc + ρd)
    (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane (Function.uncurry (Rε ε)) volume ⊤) φ)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityDist ρc ρd γc γd hγc_meas hγd_meas φ)) := by
  have huncurry : Function.uncurry (fun x t ↦ φ (x, t)) = (φ : ℝ × ℝ → ℝ) := by
    ext ⟨x, t⟩; rfl
  have hφ_cd : ContDiff ℝ 1 (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.contDiff.of_le (by simp)
  have hφ_supp : HasCompactSupport (Function.uncurry (fun x t ↦ φ (x, t))) := by
    rw [huncurry]; exact φ.hasCompactSupport
  rw [twoDeltaDensityDist_apply]
  have hbase := tendsto_twoDeltaDensity_of_tendsto_potential hγc_meas hγd_meas hγ_le
    hRε_meas hRε_cd hRε_bdd hRε_lim hR_eq hφ_cd hφ_supp
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (lineDeriv_ofFun_eq_integral_deriv (hRε_meas ε hε) (hRε_cd ε hε)
    (hRε_bdd ε hε) φ).symm

end DistributionalConvergence

/-! ### 3. Non-Vacuity Witness -/

section Witness

private def arctanStep (z : ℝ) : ℝ :=
  1 / 2 + Real.arctan z / Real.pi

private lemma arctanStep_contDiff : ContDiff ℝ 1 arctanStep := by
  change ContDiff ℝ 1 fun z ↦ 1 / 2 + Real.arctan z / Real.pi
  exact contDiff_const.add (Real.contDiff_arctan.div_const Real.pi)

private lemma abs_arctanStep_le_one (z : ℝ) : |arctanStep z| ≤ 1 := by
  have h1 : -(Real.pi / 2) < Real.arctan z := Real.neg_pi_div_two_lt_arctan z
  have h2 : Real.arctan z < Real.pi / 2 := Real.arctan_lt_pi_div_two z
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ arctanStep z := by
    dsimp only [arctanStep]
    have : -(1 / 2) < Real.arctan z / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
    linarith
  have hle : arctanStep z ≤ 1 := by
    dsimp only [arctanStep]
    have : Real.arctan z / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
    linarith
  rwa [abs_of_nonneg hnonneg]

private lemma tendsto_arctanStep_neg {u : ℝ} (hu : u < 0) :
    Tendsto (fun ε : ℝ ↦ arctanStep (u / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ u / ε) (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro b
    have hpos : 0 < (-u) / max (-b) 1 := div_pos (neg_pos.mpr hu) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hmax : -b ≤ max (-b) 1 := le_max_left _ _
    have hε' : ε < (-u) / max (-b) 1 := hε.2
    rw [lt_div_iff₀ (by positivity : 0 < max (-b) 1)] at hε'
    have h1 : (-max (-b) 1) * ε ≤ b * ε := by nlinarith [hε.1]
    rw [div_le_iff₀ hε.1]
    linarith
  have harc : Tendsto (fun ε : ℝ ↦ Real.arctan (u / ε)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (harc.div_const Real.pi)
  have hval : (1 / 2 : ℝ) + -(Real.pi / 2) / Real.pi = 0 := by
    field_simp [Real.pi_ne_zero]; ring
  rwa [hval] at hlim

private lemma tendsto_arctanStep_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ε : ℝ ↦ arctanStep (u / ε)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ u / ε) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro b
    have hpos : 0 < u / max b 1 := div_pos hu (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hmax : b ≤ max b 1 := le_max_left _ _
    have hε' : ε < u / max b 1 := hε.2
    rw [lt_div_iff₀ (by positivity : 0 < max b 1)] at hε'
    rw [le_div_iff₀ hε.1]
    nlinarith [hε.1]
  have harc : Tendsto (fun ε : ℝ ↦ Real.arctan (u / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (harc.div_const Real.pi)
  have hval : (1 / 2 : ℝ) + Real.pi / 2 / Real.pi = 1 := by
    field_simp [Real.pi_ne_zero]; ring
  rwa [hval] at hlim

/-- Smooth `arctan`-mollified two-jump potential witness on `ℝ × (0, ∞)` with jumps at `c₁ = 0`
and `c₂ = 1` and weights `ρc = 1`, `ρd = 2`, establishing joint non-vacuity of
`tendsto_twoDeltaDensity_of_tendsto_potential`. -/
theorem tendsto_twoDeltaDensity_arctan_witness {φ : ℝ → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      deriv (fun y ↦ (1 / 2 + Real.arctan (y / ε) / Real.pi) +
        2 * (1 / 2 + Real.arctan ((y - 1) / ε) / Real.pi)) x * φ x t)
      (𝓝[>] 0)
      (𝓝 (twoDeltaDensityPairing 1 2 (fun _ ↦ 0) (fun _ ↦ 1) φ)) := by
  let Rε : ℝ → ℝ → ℝ → ℝ := fun ε x _ ↦ arctanStep (x / ε) + 2 * arctanStep ((x - 1) / ε)
  let R : ℝ → ℝ → ℝ := fun x _ ↦ if x < 0 then 0 else if x < 1 then 1 else 3
  have hres : Tendsto
      (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, deriv (fun y ↦ Rε ε y t) x * φ x t)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing 1 2 (fun _ ↦ 0) (fun _ ↦ 1) φ)) := by
    refine tendsto_twoDeltaDensity_of_tendsto_potential (ρc := 1) (ρd := 2)
      (γc := fun _ ↦ 0) (γd := fun _ ↦ 1) measurable_const measurable_const
      (fun _ _ ↦ zero_le_one) (Rε := Rε) (R := R) (M := 3) ?_ ?_ ?_ ?_ ?_ hφ_cd hφ_supp
    · intro ε _
      have hcont : Continuous (Function.uncurry (Rε ε)) := by
        have h1 : Continuous (fun p : ℝ × ℝ ↦ arctanStep (p.1 / ε)) :=
          arctanStep_contDiff.continuous.comp (continuous_fst.div_const ε)
        have h2 : Continuous (fun p : ℝ × ℝ ↦ 2 * arctanStep ((p.1 - 1) / ε)) :=
          continuous_const.mul
            (arctanStep_contDiff.continuous.comp
              ((continuous_fst.sub continuous_const).div_const ε))
        exact h1.add h2
      exact hcont.aestronglyMeasurable
    · intro ε _ _ _
      have h1 : ContDiff ℝ 1 (fun x : ℝ ↦ arctanStep (x / ε)) :=
        arctanStep_contDiff.comp (contDiff_id.div_const ε)
      have h2 : ContDiff ℝ 1 (fun x : ℝ ↦ 2 * arctanStep ((x - 1) / ε)) :=
        contDiff_const.mul
          (arctanStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε))
      exact h1.add h2
    · intro ε _ x _ _
      have h1 := abs_arctanStep_le_one (x / ε)
      have h2 := abs_arctanStep_le_one ((x - 1) / ε)
      calc
        |Rε ε x 0| ≤ |arctanStep (x / ε)| + |2 * arctanStep ((x - 1) / ε)| := abs_add_le _ _
        _ = |arctanStep (x / ε)| + 2 * |arctanStep ((x - 1) / ε)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 1 + 2 * 1 := by linarith
        _ = 3 := by norm_num
    · intro t _
      refine ae_of_finite_exceptions (S := ({0, 1} : Set ℝ)) (Set.toFinite _) fun x hx ↦ ?_
      have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
      have hx1 : x ≠ 1 := fun h ↦ hx (Or.inr h)
      rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
      · have hlt1 : x - 1 < 0 := by linarith
        have hval : R x t = 0 := by simp [R, hlt0]
        rw [hval]
        simpa [Rε] using (tendsto_arctanStep_neg hlt0).add
          ((tendsto_arctanStep_neg hlt1).const_mul 2)
      · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
        · have hval : R x t = 1 := by simp [R, not_lt.mpr hgt0.le, hlt1]
          rw [hval]
          simpa [Rε] using (tendsto_arctanStep_pos hgt0).add
            ((tendsto_arctanStep_neg (sub_neg.mpr hlt1)).const_mul 2)
        · have hval : R x t = 3 := by simp [R, not_lt.mpr hgt0.le, not_lt.mpr hgt1.le]
          rw [hval]
          have h3 : (1 : ℝ) + 2 * 1 = 3 := by norm_num
          rw [← h3]
          exact (tendsto_arctanStep_pos hgt0).add
            ((tendsto_arctanStep_pos (sub_pos.mpr hgt1)).const_mul 2)
    · intro t _
      exact ae_of_all _ fun x ↦ by norm_num [R]
  simpa [Rε, arctanStep] using hres

end Witness

end Papers.arxiv_2209_07142

end
