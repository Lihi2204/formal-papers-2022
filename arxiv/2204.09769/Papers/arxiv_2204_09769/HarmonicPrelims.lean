module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Harmonic Preliminaries, Jacobian Determinants, and Local Homeomorphisms

Foundational results on planar harmonic mappings `F : ℂ → ℂ`, connecting the real Jacobian
determinant `(fderiv ℝ F z).det` to `Complex.complexJacobian F z` and directional projections
`f_α(z) = cos α * (F z).re + sin α * (F z).im`, establishing the local homeomorphism and smooth
diffeomorphism criteria from nonvanishing Jacobian determinant, proving the identity principle for
planar harmonic functions, and verifying the global non-injectivity counterexample
`F(x, y) = (e^{x/2} cos(y e^{-x}), e^{x/2} sin(y e^{-x}))`.

## Main declarations

* `Papers.«arxiv-2204.09769».det_fderiv_real_eq_complexJacobian`: real Jacobian determinant equals
  `Complex.complexJacobian`.
* `Papers.«arxiv-2204.09769».harmonicOnNhd_complex_iff`,
  `Papers.«arxiv-2204.09769».contDiffAt_top_of_harmonicAt`,
  `Papers.«arxiv-2204.09769».eqOn_const_of_harmonicOnNhd_of_eqOn_open`: componentwise
  harmonicity, $C^\infty$ regularity, and the identity principle for planar harmonic functions.
* `Papers.«arxiv-2204.09769».dirProj`,
  `Papers.«arxiv-2204.09769».det_fderiv_real_eq_zero_iff_exists_dirProj`: directional projection
  `f_α` and vanishing-Jacobian characterization.
* `Papers.«arxiv-2204.09769».isLocalHomeomorphOn_of_contDiffOn_of_det_ne_zero`,
  `Papers.«arxiv-2204.09769».isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero`,
  `Papers.«arxiv-2204.09769».contDiffOn_top_invFunOn_of_harmonicOnNhd`: local homeomorphism and
  smooth inverse diffeomorphism from nonvanishing Jacobian determinant.
* `Papers.«arxiv-2204.09769».expTwistExample`,
  `Papers.«arxiv-2204.09769».det_fderiv_expTwistExample`,
  `Papers.«arxiv-2204.09769».not_injective_expTwistExample`: example with Jacobian determinant
  `1 / 2` everywhere that fails global injectivity.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Section 2 (`lines 269-277`): harmonic identity principle
    (`eqOn_const_of_harmonicOnNhd_of_eqOn_open`).
  - Lemma 2.4 (`lines 397-403`):
    `isLocalHomeomorphOn_of_contDiffOn_of_det_ne_zero`,
    `isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero`.
  - Example 2.5 (`lines 408-413`): `expTwistExample`, `det_fderiv_expTwistExample`,
    `expTwistExample_zero_eq`, `not_injective_expTwistExample`.
  - Section 2 (`lines 722-730`): `dirProj`, `det_fderiv_real_eq_zero_iff_exists_dirProj`.
  - Section 3, item 2 (`lines 774-776`): `contDiffOn_top_of_harmonicOnNhd`,
    `contDiffOn_top_invFunOn_of_harmonicOnNhd`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set Topology
open scoped ContDiff Laplacian

section JacobianAndWirtinger

/-- For any `F : ℂ → ℂ` and `z : ℂ`, the real Fréchet Jacobian determinant
`(fderiv ℝ F z).det` equals `Complex.complexJacobian F z`. -/
theorem det_fderiv_real_eq_complexJacobian (F : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ F z).det = Complex.complexJacobian F z := by
  let a := Complex.planarWirtingerDeriv F z
  let b := Complex.planarWirtingerDerivBar F z
  let T : ℂ →ₗ[ℝ] ℂ := (fderiv ℝ F z).toLinearMap
  have hT1 : T 1 = a + b := by
    change fderiv ℝ F z 1 = a + b
    rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
    simp [a, b]
  have hTI : T I = (a - b) * I := by
    change fderiv ℝ F z I = (a - b) * I
    rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
    simp [a, b]; ring
  let M := LinearMap.toMatrix Complex.basisOneI Complex.basisOneI T
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    show LinearMap.toMatrix Complex.basisOneI Complex.basisOneI T = M from rfl,
    Matrix.det_fin_two]
  have h00 : M 0 0 = a.re + b.re := by
    simp [M, LinearMap.toMatrix_apply, hT1]
  have h10 : M 1 0 = a.im + b.im := by
    simp [M, LinearMap.toMatrix_apply, hT1]
  have h01 : M 0 1 = -(a.im - b.im) := by
    simp [M, LinearMap.toMatrix_apply, hTI]
  have h11 : M 1 1 = a.re - b.re := by
    simp [M, LinearMap.toMatrix_apply, hTI]
  rw [h00, h01, h10, h11, Complex.complexJacobian_apply,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  change (a.re + b.re) * (a.re - b.re) - -(a.im - b.im) * (a.im + b.im) =
    (a.re * a.re + a.im * a.im) - (b.re * b.re + b.im * b.im)
  ring

end JacobianAndWirtinger

section HarmonicRegularity

private lemma harmonicAt_complex_iff_re_im {F : ℂ → ℂ} {z : ℂ} :
    HarmonicAt F z ↔ HarmonicAt (fun w ↦ (F w).re) z ∧ HarmonicAt (fun w ↦ (F w).im) z := by
  constructor
  · intro hF
    exact ⟨hF.comp_CLM Complex.reCLM, hF.comp_CLM Complex.imCLM⟩
  · rintro ⟨hre', him'⟩
    let e1 : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)
    let eI : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
    have hF_eq : F = fun w ↦ e1 (F w).re + eI (F w).im := by
      refine funext fun w ↦ Complex.ext ?_ ?_ <;> simp [e1, eI]
    rw [hF_eq]
    exact (hre'.comp_CLM e1).add (him'.comp_CLM eI)

/-- A complex-valued mapping `F : ℂ → ℂ` is harmonic on `U` if and only if both its real and
imaginary parts are harmonic on `U`. -/
theorem harmonicOnNhd_complex_iff {F : ℂ → ℂ} {U : Set ℂ} :
    HarmonicOnNhd F U ↔ HarmonicOnNhd (fun w ↦ (F w).re) U ∧ HarmonicOnNhd (fun w ↦ (F w).im) U :=
  ⟨fun h ↦ ⟨fun z hz ↦ (harmonicAt_complex_iff_re_im.mp (h z hz)).1,
    fun z hz ↦ (harmonicAt_complex_iff_re_im.mp (h z hz)).2⟩,
   fun ⟨h1, h2⟩ z hz ↦ harmonicAt_complex_iff_re_im.mpr ⟨h1 z hz, h2 z hz⟩⟩

/-- Any real-valued harmonic function `u` at `z : ℂ` is smooth (`ContDiffAt ℝ ⊤ u z`). -/
theorem contDiffAt_top_of_harmonicAt {u : ℂ → ℝ} {z : ℂ} (hu : HarmonicAt u z) :
    ContDiffAt ℝ ⊤ u z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) z hu
  obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  have hg_cd : ContDiffAt ℝ ⊤ (fun w ↦ (g w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z
      ((hga z (mem_ball_self hr)).contDiffAt.restrict_scalars ℝ)
  exact hg_cd.congr_of_eventuallyEq
    (eventually_of_mem (ball_mem_nhds z hr) fun w hw ↦ (hgre hw).symm)

/-- Any planar harmonic map `F : ℂ → ℂ` at `z` is smooth (`ContDiffAt ℝ ⊤ F z`). -/
theorem contDiffAt_top_complex_of_harmonicAt {F : ℂ → ℂ} {z : ℂ} (hF : HarmonicAt F z) :
    ContDiffAt ℝ ⊤ F z := by
  obtain ⟨hre, him⟩ := harmonicAt_complex_iff_re_im.mp hF
  have hF_eq : F = fun w ↦ (F w).re • (1 : ℂ) + (F w).im • I := by
    refine funext fun w ↦ Complex.ext ?_ ?_ <;> simp
  rw [hF_eq]
  exact ((contDiffAt_top_of_harmonicAt hre).smul contDiffAt_const).add
    ((contDiffAt_top_of_harmonicAt him).smul contDiffAt_const)

/-- Any planar harmonic map `F : ℂ → ℂ` on an open set `U` is smooth (`ContDiffOn ℝ ⊤ F U`). -/
theorem contDiffOn_top_of_harmonicOnNhd {F : ℂ → ℂ} {U : Set ℂ} (hF : HarmonicOnNhd F U) :
    ContDiffOn ℝ ⊤ F U :=
  fun z hz ↦ (contDiffAt_top_complex_of_harmonicAt (hF z hz)).contDiffWithinAt

/-- **Identity principle for planar harmonic functions**: if `u : ℂ → ℝ` is harmonic on a
connected open set `U ⊆ ℂ` and equals a constant `c` on a nonempty open subset `V ⊆ U`, then
`u` equals `c` on all of `U`. -/
theorem eqOn_const_of_harmonicOnNhd_of_eqOn_open {u : ℂ → ℝ} {U V : Set ℂ} {c : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : HarmonicOnNhd u U)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) (huc : ∀ z ∈ V, u z = c) :
    ∀ z ∈ U, u z = c := by
  let S : Set ℂ := {z ∈ U | ∀ᶠ w in 𝓝 z, u w = c}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hz⟩
    filter_upwards [hU.mem_nhds hzU, hz.eventually_nhds] with w hwU hw
    exact ⟨hwU, hw⟩
  have hS_ne : (U ∩ S).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hVne
    exact ⟨z₀, hVU hz₀, hVU hz₀, eventually_of_mem (hV.mem_nhds hz₀) huc⟩
  have hS_cl : U ∩ closure S ⊆ S := by
    intro z ⟨hzU, hzcl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu.mono hball)
    obtain ⟨w, hwS, hwb⟩ := Metric.mem_closure_iff.mp hzcl r hr
    have hwB : w ∈ ball z r := by simpa [mem_ball, dist_comm] using hwb
    have hwloc : ∀ᶠ y in 𝓝 w, u y = c := hwS.2
    have hre_const : ∀ᶠ y in 𝓝 w, (g y).re = c := by
      filter_upwards [isOpen_ball.mem_nhds hwB, hwloc] with y hyB hy
      have hgre_y : (g y).re = u y := hgre hyB
      rw [hgre_y, hy]
    have hg'_loc : ∀ᶠ y in 𝓝 w, deriv g y = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hwB, hre_const.eventually_nhds] with y hyB hy
      have hdy : DifferentiableAt ℂ g y := (hga y hyB).differentiableAt
      have hre_zero : fderiv ℝ (fun t ↦ (g t).re) y = 0 :=
        ((hasFDerivAt_const (𝕜 := ℝ) c y).congr_of_eventuallyEq hy).fderiv
      have hcauchy : deriv g y = ((fderiv ℝ (fun t ↦ (g t).re) y 1 : ℝ) : ℂ) -
          ((fderiv ℝ (fun t ↦ (g t).re) y I : ℝ) : ℂ) * I := by
        have hd1 : fderiv ℝ g y 1 = deriv g y := by
          rw [hdy.hasDerivAt.complexToReal_fderiv.fderiv]; simp
        have hdI : fderiv ℝ g y I = deriv g y * I := by
          rw [hdy.hasDerivAt.complexToReal_fderiv.fderiv]; simp [smul_eq_mul]
        have hre1 : fderiv ℝ (fun t ↦ (g t).re) y 1 = (fderiv ℝ g y 1).re := by
          change fderiv ℝ (Complex.reCLM ∘ g) y 1 = _
          rw [(Complex.reCLM.hasFDerivAt.comp y (hdy.hasFDerivAt.restrictScalars ℝ)).fderiv,
            (hdy.hasFDerivAt.restrictScalars ℝ).fderiv]
          rfl
        have hreI : fderiv ℝ (fun t ↦ (g t).re) y I = (fderiv ℝ g y I).re := by
          change fderiv ℝ (Complex.reCLM ∘ g) y I = _
          rw [(Complex.reCLM.hasFDerivAt.comp y (hdy.hasFDerivAt.restrictScalars ℝ)).fderiv,
            (hdy.hasFDerivAt.restrictScalars ℝ).fderiv]
          rfl
        apply Complex.ext
        · simp [hre1, hd1]
        · simp [hreI, hdI]
      rw [hcauchy, hre_zero]; simp
    have hg'_zero : EqOn (deriv g) 0 (ball z r) :=
      hga.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball z r).isPreconnected
        hwB hg'_loc
    have hg_const : ∀ y ∈ ball z r, g y = g w := fun y hy ↦
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected hga.differentiableOn
        hg'_zero hy hwB
    refine ⟨hzU, eventually_of_mem (ball_mem_nhds z hr) fun y hy ↦ ?_⟩
    have hgy : (g y).re = u y := hgre hy
    rw [← hgy, hg_const y hy]
    exact hre_const.self_of_nhds
  have hU_sub : U ⊆ S :=
    hUc.subset_of_closure_inter_subset hS_open hS_ne fun x hx ↦ hS_cl ⟨hx.2, hx.1⟩
  exact fun z hz ↦ (hU_sub hz).2.self_of_nhds

end HarmonicRegularity

section DirectionalProjection

/-- The directional real projection `w ↦ cos α * w.re + sin α * w.im` of `w : ℂ`. -/
noncomputable def dirProj (α : ℝ) (w : ℂ) : ℝ :=
  Real.cos α * w.re + Real.sin α * w.im

/-- Definitional unfolding of `dirProj`. -/
theorem dirProj_def (α : ℝ) (w : ℂ) :
    dirProj α w = Real.cos α * w.re + Real.sin α * w.im := rfl

/-- Pointwise evaluation of `dirProj`. -/
@[simp, grind =]
theorem dirProj_apply (α : ℝ) (w : ℂ) :
    dirProj α w = Real.cos α * w.re + Real.sin α * w.im := rfl

/-- `dirProj α` is continuous `ℝ`-linear, packaged via `Complex.reCLM` and `Complex.imCLM`. -/
noncomputable def dirProjCLM (α : ℝ) : ℂ →L[ℝ] ℝ :=
  Real.cos α • Complex.reCLM + Real.sin α • Complex.imCLM

@[simp]
theorem dirProjCLM_apply (α : ℝ) (w : ℂ) : dirProjCLM α w = dirProj α w := by
  simp [dirProjCLM, smul_eq_mul]

/-- The directional projection `z ↦ dirProj α (F z)` of a planar harmonic map `F` is harmonic. -/
theorem harmonicOnNhd_dirProj_comp {F : ℂ → ℂ} {U : Set ℂ} (hF : HarmonicOnNhd F U) (α : ℝ) :
    HarmonicOnNhd (fun z ↦ dirProj α (F z)) U := by
  have heq : (fun z ↦ dirProj α (F z)) = dirProjCLM α ∘ F := by
    ext z; simp
  rw [heq]
  exact fun z hz ↦ (hF z hz).comp_CLM (dirProjCLM α)

/-- At any `ℝ`-differentiable point `z` of `F : ℂ → ℂ`, the real Jacobian determinant
`(fderiv ℝ F z).det` vanishes if and only if there is an angle `α ∈ [0, π)` for which the
directional projection `z ↦ dirProj α (F z)` has zero derivative at `z`. -/
theorem det_fderiv_real_eq_zero_iff_exists_dirProj {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) :
    (fderiv ℝ F z).det = 0 ↔
      ∃ α ∈ Set.Ico (0 : ℝ) Real.pi, fderiv ℝ (fun w ↦ dirProj α (F w)) z = 0 := by
  have hcomp (α : ℝ) :
      fderiv ℝ (fun w ↦ dirProj α (F w)) z = (dirProjCLM α).comp (fderiv ℝ F z) := by
    change fderiv ℝ (dirProjCLM α ∘ F) z = _
    exact ((dirProjCLM α).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  constructor
  · intro hdet
    let R := LinearMap.range (fderiv ℝ F z).toLinearMap
    have hR_ne : R ≠ ⊤ := by
      intro htop
      have hunit : IsUnit (fderiv ℝ F z).toLinearMap :=
        (LinearMap.isUnit_iff_range_eq_top _).mpr htop
      have hdet_u : IsUnit (fderiv ℝ F z).det :=
        (LinearMap.isUnit_iff_isUnit_det _).mp hunit
      exact hdet_u.ne_zero hdet
    have hR_orth_ne : Rᗮ ≠ ⊥ := by
      intro hbot
      have hbot' := congrArg Submodule.orthogonal hbot
      rw [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] at hbot'
      exact hR_ne hbot'
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_orth_ne
    have hu_orth : ∀ v : ℂ, ⟪u, fderiv ℝ F z v⟫_ℝ = 0 := fun v ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal R u).mp hu_mem (fderiv ℝ F z v) ⟨v, rfl⟩
    let θ := Complex.arg u
    have hθ_range : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    have hu_polar : (‖u‖ : ℂ) * Complex.exp ((θ : ℂ) * I) = u :=
      Complex.norm_mul_exp_arg_mul_I u
    have hproj_polar (β : ℝ) (s : ℝ) (hs : s ≠ 0)
        (hβ : u = (s : ℂ) * Complex.exp ((β : ℂ) * I)) :
        fderiv ℝ (fun w ↦ dirProj β (F w)) z = 0 := by
      rw [hcomp]
      ext v
      simp only [ContinuousLinearMap.comp_apply, dirProjCLM_apply, dirProj_apply,
        zero_apply]
      have h0 := hu_orth v
      have hcexp : Complex.exp ((β : ℂ) * I) = ⟨Real.cos β, Real.sin β⟩ := by
        apply Complex.ext
        · simp [Complex.exp_ofReal_mul_I_re]
        · simp [Complex.exp_ofReal_mul_I_im]
      rw [hβ, hcexp] at h0
      have hinner : ⟪(s : ℂ) * ⟨Real.cos β, Real.sin β⟩, fderiv ℝ F z v⟫_ℝ =
          s * (Real.cos β * (fderiv ℝ F z v).re + Real.sin β * (fderiv ℝ F z v).im) := by
        rw [Complex.inner]
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
        ring
      rw [hinner] at h0
      exact (mul_eq_zero.mp h0).resolve_left hs
    by_cases hθ0 : 0 ≤ θ
    · by_cases hθpi : θ = Real.pi
      · refine ⟨0, ⟨le_rfl, Real.pi_pos⟩, hproj_polar 0 (-‖u‖) (neg_ne_zero.mpr
          (norm_ne_zero_iff.mpr hu_ne)) ?_⟩
        conv_lhs => rw [← hu_polar]
        rw [hθpi]
        push_cast
        rw [Complex.exp_pi_mul_I, zero_mul, Complex.exp_zero]
        ring
      · refine ⟨θ, ⟨hθ0, lt_of_le_of_ne hθ_range.2 hθpi⟩,
          hproj_polar θ ‖u‖ (norm_ne_zero_iff.mpr hu_ne) hu_polar.symm⟩
    · refine ⟨θ + Real.pi, ⟨by linarith [hθ_range.1], by linarith [not_le.mp hθ0]⟩,
        hproj_polar (θ + Real.pi) (-‖u‖) (neg_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)) ?_⟩
      conv_lhs => rw [← hu_polar]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  · rintro ⟨α, -, hzero⟩
    rw [hcomp] at hzero
    let u : ℂ := ⟨Real.cos α, Real.sin α⟩
    have hnot_surj : ¬ Function.Surjective (fderiv ℝ F z) := by
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj u
      have hv0 := DFunLike.congr_fun hzero v
      simp only [ContinuousLinearMap.comp_apply, dirProjCLM_apply, dirProj_apply,
        zero_apply, hv] at hv0
      have hre : u.re = Real.cos α := rfl
      have him : u.im = Real.sin α := rfl
      rw [hre, him] at hv0
      have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      nlinarith
    by_contra hdet
    have hunit : IsUnit (fderiv ℝ F z).toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hsurj : Function.Surjective (fderiv ℝ F z) :=
      LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hunit)
    exact hnot_surj hsurj

end DirectionalProjection

section LocalHomeomorphismAndDiffeomorphism

/-- **Lemma (`localinjection`)**: if `U ⊆ ℂ` is open, `F : ℂ → ℂ` is `C¹` on `U`, and the real
Jacobian determinant `(fderiv ℝ F z).det` is nonzero everywhere on `U`, then `F` is a local
homeomorphism on `U` (`IsLocalHomeomorphOn F U`). -/
theorem isLocalHomeomorphOn_of_contDiffOn_of_det_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hdet : ∀ z ∈ U, (fderiv ℝ F z).det ≠ 0) :
    IsLocalHomeomorphOn F U := by
  intro z hz
  have hcd : ContDiffAt ℝ 1 F z := hF.contDiffAt (hU.mem_nhds hz)
  have hunit : IsUnit (fderiv ℝ F z).toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet z hz))
  have hbij : Function.Bijective (fderiv ℝ F z).toLinearMap :=
    ⟨LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit),
      LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hunit)⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hbij).toContinuousLinearEquiv
  have he_eq : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := by
    ext v; rfl
  have hstrict : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) z :=
    hcd.hasStrictFDerivAt
      (he_eq ▸ (hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).hasFDerivAt)
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  let φ := hstrict.toOpenPartialHomeomorph F
  let ψ := φ.restr U
  refine ⟨ψ, ?_, rfl⟩
  exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, mem_interior_iff_mem_nhds.mpr (hU.mem_nhds hz)⟩

/-- Harmonic specialization of `isLocalHomeomorphOn_of_contDiffOn_of_det_ne_zero`. -/
theorem isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : HarmonicOnNhd F U) (hdet : ∀ z ∈ U, (fderiv ℝ F z).det ≠ 0) :
    IsLocalHomeomorphOn F U :=
  isLocalHomeomorphOn_of_contDiffOn_of_det_ne_zero hU
    ((contDiffOn_top_of_harmonicOnNhd hF).of_le le_top) hdet

/-- **Smooth inverse diffeomorphism (Remark 2)**: if `F : ℂ → ℂ` is harmonic on an open set `U`
with nonvanishing Jacobian determinant on `U` and injective on `U`, then `F '' U` is open and
the inverse `Function.invFunOn F U` is smooth (`ContDiffOn ℝ ⊤`) on `F '' U`. -/
theorem contDiffOn_top_invFunOn_of_harmonicOnNhd {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : HarmonicOnNhd F U) (hdet : ∀ z ∈ U, (fderiv ℝ F z).det ≠ 0)
    (hinj : InjOn F U) :
    IsOpen (F '' U) ∧ ContDiffOn ℝ ⊤ (Function.invFunOn F U) (F '' U) := by
  have hloc := isLocalHomeomorphOn_of_harmonicOnNhd_of_det_ne_zero hU hF hdet
  have hopen : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, hze, rfl⟩ := hloc z hz
    refine Filter.mem_of_superset ?_ (image_mono (inter_subset_right : e.source ∩ U ⊆ U))
    exact (e.isOpen_image_source_inter hU).mem_nhds ⟨z, ⟨hze, hz⟩, rfl⟩
  refine ⟨hopen, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hw
  have hcd : ContDiffAt ℝ ⊤ F z := contDiffAt_top_complex_of_harmonicAt (hF z hz)
  have hunit : IsUnit (fderiv ℝ F z).toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet z hz))
  have hbij : Function.Bijective (fderiv ℝ F z).toLinearMap :=
    ⟨LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit),
      LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hunit)⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hbij).toContinuousLinearEquiv
  have he_eq : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := by ext v; rfl
  have hf' : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z :=
    he_eq ▸ (hcd.differentiableAt (by simp)).hasFDerivAt
  have hstrict : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) z :=
    hcd.hasStrictFDerivAt hf' (by simp)
  let φ := hstrict.toOpenPartialHomeomorph F
  have hzφ : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hinv_eq : Function.invFunOn F U =ᶠ[𝓝 (F z)] φ.symm := by
    have hFV : F '' (φ.source ∩ U) ∈ 𝓝 (F z) := by
      have hsub : φ.target ∩ φ.symm ⁻¹' U ⊆ F '' (φ.source ∩ U) := by
        intro y ⟨hyT, hyU⟩
        refine ⟨φ.symm y, ⟨φ.map_target hyT, hyU⟩, ?_⟩
        exact φ.right_inv hyT
      refine Filter.mem_of_superset ?_ hsub
      exact Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hzφ))
        ((φ.continuousAt_symm (φ.map_source hzφ)).preimage_mem_nhds
          (by simpa [φ.left_inv hzφ] using hU.mem_nhds hz))
    filter_upwards [hFV] with y hy
    obtain ⟨x, ⟨hxφ, hxU⟩, rfl⟩ := hy
    have hφx : φ x = F x := rfl
    rw [hinj.leftInvOn_invFunOn hxU, ← hφx, φ.left_inv hxφ]
  have hsymm_cd : ContDiffAt ℝ ⊤ φ.symm (F z) :=
    hcd.to_localInverse hf' (by simp)
  exact (hsymm_cd.congr_of_eventuallyEq hinv_eq).contDiffWithinAt

end LocalHomeomorphismAndDiffeomorphism

section ExpTwistExample

/-- Counterexample from Section 2: `F(x, y) = (e^{x/2} cos(y e^{-x}), e^{x/2} sin(y e^{-x}))`
has Jacobian determinant `1 / 2` everywhere on `ℂ`, yet `F 0 = F (2π i)`. -/
noncomputable def expTwistExample (z : ℂ) : ℂ :=
  (Real.exp (z.re / 2) : ℂ) * Complex.exp (((z.im * Real.exp (-z.re) : ℝ) : ℂ) * I)

/-- Explicit formula for `expTwistExample`. -/
theorem expTwistExample_def (z : ℂ) :
    expTwistExample z =
      (Real.exp (z.re / 2) : ℂ) * Complex.exp (((z.im * Real.exp (-z.re) : ℝ) : ℂ) * I) :=
  rfl

/-- `expTwistExample` is smooth on all of `ℂ`. -/
theorem contDiff_expTwistExample : ContDiff ℝ ⊤ expTwistExample := by
  have h1 : ContDiff ℝ ⊤ (fun z : ℂ ↦ (Real.exp (z.re / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp).comp (Complex.reCLM.contDiff.div_const 2))
  let g : ℂ → ℂ := fun z ↦ ((z.im * Real.exp (-z.re) : ℝ) : ℂ) * I
  have hg : ContDiff ℝ ⊤ g :=
    (Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.mul
      (Real.contDiff_exp.comp Complex.reCLM.contDiff.neg))).mul contDiff_const
  have hexp : ContDiff ℝ ⊤ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ
  exact h1.mul (hexp.comp hg)

/-- The real Jacobian determinant of `expTwistExample` equals `1 / 2` at every `z : ℂ`. -/
theorem det_fderiv_expTwistExample (z : ℂ) :
    (fderiv ℝ expTwistExample z).det = 1 / 2 := by
  let x := z.re
  let y := z.im
  let θ : ℂ → ℝ := fun w ↦ w.im * Real.exp (-w.re)
  let ρ : ℂ → ℝ := fun w ↦ Real.exp (w.re / 2)
  let ζ : ℂ := Complex.exp (((θ z : ℝ) : ℂ) * I)
  have hρ : HasFDerivAt ρ ((Real.exp (x / 2) / 2) • Complex.reCLM) z := by
    have hlin_eq : (fun w : ℂ ↦ w.re / 2) = (1 / 2 : ℝ) • ⇑Complex.reCLM := by
      funext w
      simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hlin : HasFDerivAt (fun w : ℂ ↦ w.re / 2) ((1 / 2 : ℝ) • Complex.reCLM) z :=
      hlin_eq ▸ (Complex.reCLM.hasFDerivAt (x := z)).const_smul (1 / 2 : ℝ)
    have hρ_eq : ρ = Real.exp ∘ (fun w : ℂ ↦ w.re / 2) := rfl
    rw [hρ_eq]
    convert (Real.hasDerivAt_exp (x / 2)).comp_hasFDerivAt z hlin using 1
    ext v
    have hsm : ((Real.exp (x / 2) / 2) • Complex.reCLM) v = (Real.exp (x / 2) / 2) * v.re := rfl
    have hsm' : (Real.exp (x / 2) • (1 / 2 : ℝ) • Complex.reCLM) v =
        Real.exp (x / 2) * ((1 / 2 : ℝ) * v.re) := rfl
    rw [hsm, hsm']
    ring
  have hθ : HasFDerivAt θ
      ((-y * Real.exp (-x)) • Complex.reCLM + Real.exp (-x) • Complex.imCLM) z := by
    have hexp : HasFDerivAt (fun w : ℂ ↦ Real.exp (-w.re))
        ((-Real.exp (-x)) • Complex.reCLM) z := by
      have hexp_eq : (fun w : ℂ ↦ Real.exp (-w.re)) = Real.exp ∘ (-⇑Complex.reCLM) := rfl
      rw [hexp_eq]
      convert (Real.hasDerivAt_exp (-x)).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt.neg using 1
      ext v
      have h1 : ((-Real.exp (-x)) • Complex.reCLM) v = (-Real.exp (-x)) * v.re := rfl
      have h2 : (Real.exp (-x) • (-Complex.reCLM)) v = Real.exp (-x) * (-v.re) := rfl
      rw [h1, h2]
      ring
    have hθ_eq : θ = ⇑Complex.imCLM * (fun w : ℂ ↦ Real.exp (-w.re)) := rfl
    rw [hθ_eq]
    convert Complex.imCLM.hasFDerivAt.mul hexp using 1
    ext v
    have h1 : ((-y * Real.exp (-x)) • Complex.reCLM + Real.exp (-x) • Complex.imCLM) v =
        (-y * Real.exp (-x)) * v.re + Real.exp (-x) * v.im := rfl
    have h2 : (Complex.imCLM z • (-Real.exp (-x)) • Complex.reCLM +
        Real.exp (-z.re) • Complex.imCLM) v =
        y * ((-Real.exp (-x)) * v.re) + Real.exp (-x) * v.im := rfl
    rw [h1, h2]
    ring
  have hζ : HasFDerivAt (fun w ↦ Complex.exp (((θ w : ℝ) : ℂ) * I))
      (((ζ * I) : ℂ) • (Complex.ofRealCLM.comp
        ((-y * Real.exp (-x)) • Complex.reCLM + Real.exp (-x) • Complex.imCLM))) z := by
    have hcexp := (Complex.hasDerivAt_exp (((θ z : ℝ) : ℂ) * I)).hasFDerivAt.restrictScalars ℝ
    have harg : HasFDerivAt (fun w ↦ ((θ w : ℝ) : ℂ) * I)
        (I • (Complex.ofRealCLM.comp
          ((-y * Real.exp (-x)) • Complex.reCLM + Real.exp (-x) • Complex.imCLM))) z := by
      have h0 := (Complex.ofRealCLM.hasFDerivAt.comp z hθ).mul_const I
      convert h0 using 1
      ext v; simp
    have hcomp := hcexp.comp z harg
    have hζ_fun : (fun w ↦ Complex.exp (((θ w : ℝ) : ℂ) * I)) =
        Complex.exp ∘ (fun w ↦ ((θ w : ℝ) : ℂ) * I) := rfl
    rw [hζ_fun]
    convert hcomp using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    dsimp [ζ]
    ring
  let L : ℂ →L[ℝ] ℂ :=
    (((ρ z / 2) • Complex.reCLM).smulRight ζ) +
    ((ρ z : ℂ) * ζ * I) • (Complex.ofRealCLM.comp
      ((-y * Real.exp (-x)) • Complex.reCLM + Real.exp (-x) • Complex.imCLM))
  have hexp_eq : expTwistExample =
      (Complex.ofRealCLM ∘ ρ) * (fun w ↦ Complex.exp (((θ w : ℝ) : ℂ) * I)) := rfl
  have hF : HasFDerivAt expTwistExample L z := by
    rw [hexp_eq]
    have hprod := (Complex.ofRealCLM.hasFDerivAt.comp z hρ).mul hζ
    convert hprod using 1
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hρz : ρ z = Real.exp (x / 2) := rfl
    change (((ρ z / 2) * v.re : ℝ) : ℂ) * ζ +
        ((ρ z : ℂ) * ζ * I) * (((-y * Real.exp (-x)) * v.re + Real.exp (-x) * v.im : ℝ) : ℂ) =
      (ρ z : ℂ) * ((ζ * I) * (((-y * Real.exp (-x)) * v.re + Real.exp (-x) * v.im : ℝ) : ℂ)) +
        ζ * (((Real.exp (x / 2) / 2 * v.re : ℝ) : ℂ))
    rw [hρz]
    ring
  rw [hF.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  let M := LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap
  change Matrix.det M = 1 / 2
  rw [Matrix.det_fin_two]
  have hL1 : L 1 = ((ρ z / 2 : ℝ) : ℂ) * ζ - ((ρ z * y * Real.exp (-x) : ℝ) : ℂ) * (ζ * I) := by
    simp [L, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    ring
  have hLI : L I = ((ρ z * Real.exp (-x) : ℝ) : ℂ) * (ζ * I) := by
    simp [L, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    ring
  have h00 : M 0 0 = (L 1).re := by simp [M, LinearMap.toMatrix_apply]
  have h10 : M 1 0 = (L 1).im := by simp [M, LinearMap.toMatrix_apply]
  have h01 : M 0 1 = (L I).re := by simp [M, LinearMap.toMatrix_apply]
  have h11 : M 1 1 = (L I).im := by simp [M, LinearMap.toMatrix_apply]
  rw [h00, h01, h10, h11, hL1, hLI]
  have hζ_norm : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    calc ζ.re ^ 2 + ζ.im ^ 2 = Complex.normSq ζ := by rw [Complex.normSq_apply]; ring
      _ = ‖ζ‖ ^ 2 := Complex.normSq_eq_norm_sq ζ
      _ = 1 := by simp [ζ]
  have hexp_mul : Real.exp (x / 2) * Real.exp (x / 2) * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    simp [add_halves]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_sub]
  have hρ_eq : ρ z = Real.exp (x / 2) := rfl
  rw [hρ_eq]
  nlinarith [hζ_norm, hexp_mul]

/-- `expTwistExample 0 = expTwistExample (2π i)`. -/
theorem expTwistExample_zero_eq :
    expTwistExample 0 = expTwistExample ((2 * Real.pi : ℝ) * Complex.I) := by
  simp [expTwistExample_def]

/-- `expTwistExample` is not globally injective despite having Jacobian determinant `1 / 2`
everywhere on `ℂ`. -/
theorem not_injective_expTwistExample : ¬ Function.Injective expTwistExample := by
  intro hinj
  have h0 := hinj expTwistExample_zero_eq
  have him := congrArg Complex.im h0
  simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
  linarith [Real.pi_pos]

end ExpTwistExample

end Papers.arxiv_2204_09769

