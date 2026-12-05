module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ChartPartition
public import Papers.arxiv_2210_17413.HomogeneousSolution
public import Papers.arxiv_2210_17413.MorseStationaryPhase

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Timelike Asymptotics for the Homogeneous Mass-Shell Solution

Formalizes `homogeneousSolution_timelike_asymp` (using standard Lean axioms) for the homogeneous
mass-shell layer solution $u^a(s\theta, s w)$ with density
$a \in \mathcal{S}(\Sigma_m)$, matching $U_\pm(\theta, w)$ in `\label{ampl}`.

## Main declarations

- `homogeneousSolution_timelike_asymp`: timelike asymptotics of `homogeneousSolution m a` along
  $(s\theta, s w)$ as $s \to +\infty$ for $\theta \in B^d$, $w \in S^{n-1}$, $n \ge 1$, $m > 0$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), Section 6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section SmoothRadialExtension

private noncomputable def lpFstCLM (d n : ℕ) (u : sphere (0 : TimeVec n) 1) :
    WithLp 2 (SpaceVec d × SphereTangent n u) →L[ℝ] SpaceVec d :=
  (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap

private noncomputable def lpSndCLM (d n : ℕ) (u : sphere (0 : TimeVec n) 1) :
    WithLp 2 (SpaceVec d × SphereTangent n u) →L[ℝ] SphereTangent n u :=
  (ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u)).comp
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap

private noncomputable def homogBump : ContDiffBump (0 : ℝ) :=
  ⟨49 / 64, 55 / 64, by norm_num, by norm_num⟩

private noncomputable def homogRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : ℝ :=
  if ‖γ‖ < 15 / 16 then homogBump (‖γ‖ ^ 2) * Real.sqrt (1 - ‖γ‖ ^ 2) else 0

private lemma homogRadCap_eq_sqrt_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) :
    homogRadCap u γ = Real.sqrt (1 - ‖γ‖ ^ 2) := by
  have hb1 : homogBump (‖γ‖ ^ 2) = 1 := homogBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    change ‖γ‖ ^ 2 ≤ (49 / 64 : ℝ); nlinarith [norm_nonneg γ])
  rw [homogRadCap, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : ‖γ‖ < 15 / 16) h, hb1, one_mul]

private lemma contDiff_homogRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    ContDiff ℝ ∞ (homogRadCap u) := by
  rw [contDiff_iff_contDiffAt]; intro γ₀
  by_cases hγ₀ : ‖γ₀‖ < 15 / 16
  · have hev : homogRadCap u =ᶠ[𝓝 γ₀]
        fun γ : SphereTangent n u ↦ homogBump (‖γ‖ ^ 2) * Real.sqrt (1 - ‖γ‖ ^ 2) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hγ₀] with γ hγ
      dsimp only [homogRadCap]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
    exact ((homogBump.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt.mul
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.sqrt
        (by nlinarith [norm_nonneg γ₀]))).congr_of_eventuallyEq hev
  · push Not at hγ₀
    have hgt : (221 / 256 : ℝ) < ‖γ₀‖ ^ 2 :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hγ₀ 2)
    have hev : homogRadCap u =ᶠ[𝓝 γ₀] 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hgt] with
        γ (hγ : 221 / 256 < ‖γ‖ ^ 2)
      have hb0 : homogBump (‖γ‖ ^ 2) = 0 := homogBump.zero_of_le_dist (by
        rw [Real.dist_eq, le_abs]; left; change (55 / 64 : ℝ) ≤ ‖γ‖ ^ 2 - 0; linarith)
      dsimp only [homogRadCap]; split_ifs
      · rw [hb0, zero_mul]; rfl
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hasCompactSupport_homogRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    HasCompactSupport (homogRadCap u) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ 1) fun γ hγ ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hnot; push Not at hnot
    exact hγ (by dsimp only [homogRadCap]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)])

private noncomputable def homogSphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : TimeVec n := (γ : TimeVec n) + homogRadCap u γ • (u : TimeVec n)

private lemma homogSphereGraph_eq_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) : homogSphereGraph u γ = sphereGraph u γ := by
  dsimp only [homogSphereGraph]; rw [sphereGraph_def, homogRadCap_eq_sqrt_of_le u hγ]

private lemma norm_le_norm_homogSphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : ‖γ‖ ≤ ‖homogSphereGraph u γ‖ := by
  have horth : ⟪(γ : TimeVec n), homogRadCap u γ • (u : TimeVec n)⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm, inner_unit_sphereTangent, mul_zero]
  have hsq : ‖homogSphereGraph u γ‖ ^ 2 = ‖γ‖ ^ 2 + (homogRadCap u γ) ^ 2 := by
    rw [homogSphereGraph, norm_add_sq_real, horth, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, sq_abs, Submodule.norm_coe]; ring
  exact (sq_le_sq₀ (norm_nonneg γ) (norm_nonneg _)).mp (by linarith [sq_nonneg (homogRadCap u γ)])

private lemma hasTemperateGrowth_homogSphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    (homogSphereGraph u).HasTemperateGrowth := by
  have hcap := ((hasCompactSupport_homogRadCap u).toSchwartzMap
    (contDiff_homogRadCap u)).hasTemperateGrowth
  rw [show homogSphereGraph u = (fun γ : SphereTangent n u ↦ (SphereTangent n u).subtypeL γ) +
      fun γ : SphereTangent n u ↦
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (u : TimeVec n)) (homogRadCap u γ) by
    ext γ; simp [homogSphereGraph]]
  exact (SphereTangent n u).subtypeL.hasTemperateGrowth.add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (u : TimeVec n)).hasTemperateGrowth.comp hcap)

private noncomputable def homogPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : WithLp 2 (SpaceVec d × SphereTangent n u)) : ℝ :=
  ⟪θ, p.ofLp.1⟫_ℝ - ⟪(w : TimeVec n), homogSphereGraph u p.ofLp.2⟫_ℝ * energyFactor m p.ofLp.1

private lemma homogPhaseLp_eq_chartPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) {p : WithLp 2 (SpaceVec d × SphereTangent n u)}
    (hp : ‖p.ofLp.2‖ ≤ 7 / 8) : homogPhaseLp m θ w u p = chartPhaseLp m θ w u p := by
  rw [homogPhaseLp, chartPhaseLp_def, chartPhase_def, energyFactor_def,
    homogSphereGraph_eq_of_le u hp]

private lemma hasPolyDerivativeBound_homogPhaseLp {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1) :
    HasPolyDerivativeBound (homogPhaseLp m θ w u) := by
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  rw [show homogPhaseLp m θ w u = (fun p : E ↦ ⟪θ, p.ofLp.1⟫_ℝ) -
      (fun p : E ↦ ⟪(w : TimeVec n), homogSphereGraph u p.ofLp.2⟫_ℝ) *
        fun p : E ↦ energyFactor m p.ofLp.1 by ext p; rfl]
  exact hasPolyDerivativeBound_of_hasTemperateGrowth
    (((innerSL ℝ θ).comp (lpFstCLM d n u)).hasTemperateGrowth.sub
      (((innerSL ℝ (w : TimeVec n)).hasTemperateGrowth.comp
        ((hasTemperateGrowth_homogSphereGraph u).comp (lpSndCLM d n u).hasTemperateGrowth)).mul
        ((hasTemperateGrowth_energyFactor hm).comp (lpFstCLM d n u).hasTemperateGrowth)))

private lemma integrable_mul_exp_homogPhaseLp {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (s : ℝ)
    (ψ : 𝓢(WithLp 2 (SpaceVec d × SphereTangent n u), ℂ)) :
    Integrable (fun p : WithLp 2 (SpaceVec d × SphereTangent n u) ↦
      ψ p * Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) volume := by
  have hc : Continuous (fun p : WithLp 2 (SpaceVec d × SphereTangent n u) ↦
      Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (hasPolyDerivativeBound_homogPhaseLp hm θ w u).1.continuous)))
  refine ψ.integrable.norm.mono' (ψ.continuous.mul hc).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, show Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ) =
    ((s * homogPhaseLp m θ w u p : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_fderiv_chartPhase_le_two_mul_norm_grad {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {p : WithLp 2 (SpaceVec d × SphereTangent n u)} (hp : ‖p.ofLp.2‖ < 7 / 8) :
    ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖ ≤ 2 * ‖∇ (homogPhaseLp m θ w u) p‖ := by
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L : E ≃L[ℝ] SpaceVec d × SphereTangent n u :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
  let L_symm : SpaceVec d × SphereTangent n u →L[ℝ] E := L.symm
  have hL_norm : ‖L_symm‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q ↦ ?_
    have hsq : ‖L_symm q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      rw [show L_symm q = L.symm q from rfl, WithLp.prodContinuousLinearEquiv_symm_apply,
        WithLp.prod_norm_sq_eq_of_L2]; rfl
    have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _; have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [norm_nonneg q, norm_nonneg q.1, norm_nonneg q.2])
  have hev : homogPhaseLp m θ w u =ᶠ[𝓝 p] chartPhaseLp m θ w u := by
    filter_upwards [(isOpen_lt (continuous_norm.comp (lpSndCLM d n u).continuous)
      continuous_const).mem_nhds hp] with q (hq : ‖q.ofLp.2‖ < 7 / 8)
    exact homogPhaseLp_eq_chartPhaseLp m θ w u hq.le
  have hdiff_lp : DifferentiableAt ℝ (chartPhaseLp m θ w u) p :=
    (((contDiffOn_chartPhase hm θ w u).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ _, mem_ball_zero_iff.mpr (by linarith)⟩)).comp
      p L.toContinuousLinearMap.differentiableAt
  have hfd_eq : fderiv ℝ (chartPhase m θ w u) p.ofLp =
      (fderiv ℝ (chartPhaseLp m θ w u) p).comp L_symm := by
    have hcomp_eq : chartPhase m θ w u = chartPhaseLp m θ w u ∘ L.symm := by
      ext q; change chartPhase m θ w u q = chartPhase m θ w u (L (L.symm q))
      rw [L.apply_symm_apply]
    have hsymm : L.symm p.ofLp = p := L.symm_apply_apply p
    have hc := (by rw [hsymm]; exact hdiff_lp :
      DifferentiableAt ℝ (chartPhaseLp m θ w u) (L.symm p.ofLp)).hasFDerivAt.comp p.ofLp
        L_symm.hasFDerivAt
    rw [hsymm] at hc; rw [hcomp_eq, hc.fderiv]
  calc ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖
      ≤ ‖fderiv ℝ (chartPhaseLp m θ w u) p‖ * ‖L_symm‖ := by
        rw [hfd_eq]; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖∇ (homogPhaseLp m θ w u) p‖ * ‖L_symm‖ := by
        rw [← hev.fderiv_eq, ← toDual_gradient, LinearIsometryEquiv.norm_map]
    _ ≤ ‖∇ (homogPhaseLp m θ w u) p‖ * 2 := by gcongr
    _ = 2 * ‖∇ (homogPhaseLp m θ w u) p‖ := by ring

private noncomputable def chartJacS {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) : 𝓢(SphereTangent n u, ℝ) :=
  (hasCompactSupport_chartJacobianCut u hχ_supp).toSchwartzMap
    (contDiff_chartJacobianCut u hχ_cd hχ_supp)

private noncomputable def chartHomogAmp {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    𝓢(WithLp 2 (SpaceVec d × SphereTangent n u), ℂ) := by
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  let g : E → SpacetimeVec d n := fun p ↦ (p.ofLp.1, homogSphereGraph u p.ofLp.2)
  have hg_tg : g.HasTemperateGrowth := by
    rw [show g = ((ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).comp (lpFstCLM d n u) :
          E → SpacetimeVec d n) + fun p : E ↦ ContinuousLinearMap.inr ℝ (SpaceVec d)
          (TimeVec n) (homogSphereGraph u (lpSndCLM d n u p)) by
        ext p <;> simp [g, lpFstCLM, lpSndCLM]]
    exact ((ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).comp
        (lpFstCLM d n u)).hasTemperateGrowth.add
      ((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth.comp
        ((hasTemperateGrowth_homogSphereGraph u).comp (lpSndCLM d n u).hasTemperateGrowth))
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ p : E, ‖p‖ ≤ C * (1 + ‖g p‖) ^ k := by
    refine ⟨1, 2, fun p ↦ ?_⟩; rw [pow_one]
    have h1 : ‖p.ofLp.1‖ ≤ ‖g p‖ := le_max_left _ _
    have h2 : ‖p.ofLp.2‖ ≤ ‖g p‖ :=
      (norm_le_norm_homogSphereGraph u p.ofLp.2).trans (le_max_right _ _)
    have hsq : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
    have hle : ‖p‖ ≤ 2 * ‖g p‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [norm_nonneg (g p), norm_nonneg p.ofLp.1, norm_nonneg p.ofLp.2])
    linarith
  exact SchwartzMap.smulLeftCLM ℂ
    (fun p : E ↦ ((chartJacS u hχ_cd hχ_supp p.ofLp.2 : ℝ) : ℂ)) (A.compCLM ℂ hg_tg hg_up)

private lemma chartHomogAmp_apply {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (p : WithLp 2 (SpaceVec d × SphereTangent n u)) :
    chartHomogAmp A u hχ_cd hχ_supp p =
      ((chartJacobianCut u χ p.ofLp.2 : ℝ) : ℂ) * A (p.ofLp.1, homogSphereGraph u p.ofLp.2) := by
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  have hc_tg : (fun p : E ↦ ((chartJacS u hχ_cd hχ_supp p.ofLp.2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((chartJacS u hχ_cd hχ_supp).hasTemperateGrowth.comp (lpSndCLM d n u).hasTemperateGrowth)
  dsimp only [chartHomogAmp]
  rw [SchwartzMap.smulLeftCLM_apply_apply hc_tg, SchwartzMap.compCLM_apply]; rfl

private lemma tsupport_chartHomogAmp_subset {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    tsupport (chartHomogAmp A u hχ_cd hχ_supp :
      WithLp 2 (SpaceVec d × SphereTangent n u) → ℂ) ⊆ {p | p.ofLp.2 ∈ tsupport χ} := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_closure.preimage (lpSndCLM d n u).continuous)
  rw [Function.mem_support, chartHomogAmp_apply] at hp
  exact tsupport_chartJacobianCut_subset u χ (subset_tsupport _ fun h0 ↦ hp (by rw [h0]; simp))

end SmoothRadialExtension

section HomogeneousPartition

private instance instIsFiniteMeasureUnitSphereHomog (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by rw [unitSphereMeasure_def]; infer_instance

private lemma integral_subsingleton_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hH : Module.finrank ℝ H = 0) (g : H → ℂ) : ∫ x : H, g x = g 0 := by
  have hsub : Subsingleton H := Module.finrank_zero_iff.mp hH
  have hvol_univ : (volume : Measure H) univ = 1 := by
    have hpre : (volume : Measure H) univ =
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ H)))) univ := by
      have h1 := (stdOrthonormalBasis ℝ H).measurePreserving_repr_symm.measure_preimage
        (MeasurableSet.univ (α := H))
      rw [preimage_univ] at h1
      have hb_eq : (‹MeasurableSpace H›) = borel H := BorelSpace.measurable_eq
      subst hb_eq; exact h1.symm
    rw [hpre]; generalize Module.finrank ℝ H = k at hH ⊢; subst hH
    have h3 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ =
        (volume : Measure (Fin 0 → ℝ)) univ := by
      simpa using ((PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin 0)))).symm
    rw [h3, show (univ : Set (Fin 0 → ℝ)) = Set.pi univ (fun _ ↦ univ) by ext; simp, volume_pi_pi]
    simp
  rw [show g = fun _ : H ↦ g 0 from funext fun x ↦ by rw [Subsingleton.elim x 0], integral_const]
  simp [Measure.real, hvol_univ]

private lemma continuous_of_chart_cutoff {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (φ_sph : sphere (0 : TimeVec n) 1 → ℝ)
    (hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
      sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)))
    (hφ_supp : tsupport φ_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}) :
    Continuous φ_sph := by
  rw [continuous_iff_continuousAt]; intro σ₀
  by_cases hσ₀ : 1 / 2 < ⟪(u : TimeVec n), (σ₀ : TimeVec n)⟫_ℝ
  · let proj_u : sphere (0 : TimeVec n) 1 → SphereTangent n u := fun σ ↦
      ⟨(σ : TimeVec n) - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ • (u : TimeVec n), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp [inner_sub_left, inner_smul_left, norm_eq_of_mem_sphere, real_inner_comm]⟩
    have hproj_cont : Continuous proj_u := Continuous.subtype_mk ((continuous_subtype_val).sub
      (((innerSL ℝ (u : TimeVec n)).continuous.comp continuous_subtype_val).smul continuous_const))
      _
    refine (hφ_cd.continuous.comp hproj_cont).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const ((innerSL ℝ (u : TimeVec n)).continuous.comp
      continuous_subtype_val)).mem_nhds hσ₀] with σ
      (hσ : 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ)
    have hle1 : ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ≤ 1 := by
      simpa [norm_eq_of_mem_sphere] using real_inner_le_norm (u : TimeVec n) (σ : TimeVec n)
    have hnorm_sq : ‖proj_u σ‖ ^ 2 = 1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2 := by
      dsimp [proj_u]; rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere σ,
        norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right,
        real_inner_comm (σ : TimeVec n)]; ring
    have hγ_le : ‖proj_u σ‖ ≤ Real.sqrt 3 / 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith)
    have hγ_le1 : ‖proj_u σ‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)
    have hsg_eq : sphereGraphPt u (proj_u σ) = σ := by
      ext i; rw [sphereGraphPt_coe_of_le u hγ_le1, sphereGraph_def]; dsimp only [proj_u]
      rw [hnorm_sq, show 1 - (1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2) =
        ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ^ 2 by ring, Real.sqrt_sq (by linarith)]; simp
    simp [sphereChartCutoff_eq_one_of_norm_le u hγ_le, hsg_eq]
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦ hσ₀ (hφ_supp hm'))

private lemma shellIntegrand_norm_le {d n : ℕ} (m : ℝ) (A : 𝓢(SpacetimeVec d n, ℂ))
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (s : ℝ) (ξ : SpaceVec d)
    (σ : sphere (0 : TimeVec n) 1) :
    ‖Complex.exp (Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) * A (ξ, (σ : TimeVec n))‖ ≤
      schwartzFunctional 0 (Module.finrank ℝ (SpaceVec d) + 1) A *
        (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) := by
  let p₀ := Module.finrank ℝ (SpaceVec d) + 1
  rw [norm_mul, show Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ) =
    ((s * shellPhase m θ w ξ σ : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
    one_mul, mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
    Real.rpow_natCast]
  have h1 : (1 + ‖ξ‖) ^ p₀ ≤ (1 + ‖(ξ, (σ : TimeVec n))‖) ^ p₀ := by gcongr; exact le_max_left _ _
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
    (norm_apply_le_schwartzFunctional A 0 p₀ (ξ, (σ : TimeVec n)))

private lemma continuous_shellSliceIntegral {d n : ℕ} (m : ℝ) (A : 𝓢(SpacetimeVec d n, ℂ))
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (s : ℝ) :
    Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
      ∫ ξ : SpaceVec d, Complex.exp (Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) *
        A (ξ, (σ : TimeVec n))) := by
  let p₀ := Module.finrank ℝ (SpaceVec d) + 1
  refine continuous_of_dominated
    (bound := fun ξ : SpaceVec d ↦ schwartzFunctional 0 p₀ A * (1 + ‖ξ‖) ^ (-(p₀ : ℝ)))
    (fun σ ↦ ?_) (fun σ ↦ ae_of_all _ fun ξ ↦ shellIntegrand_norm_le m A θ w s ξ σ)
    ((integrable_one_add_norm_rpow_neg (SpaceVec d)).const_mul _) (ae_of_all _ fun ξ ↦ ?_)
  · have hph : Continuous (fun ξ : SpaceVec d ↦ shellPhase m θ w ξ σ) := by
      simp_rw [shellPhase_def]; exact (innerSL ℝ θ).continuous.sub
        (continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).sqrt))
    exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hph)))).mul
      (A.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · have hph : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ shellPhase m θ w ξ σ) := by
      simp_rw [shellPhase_def]; exact continuous_const.sub
        (((innerSL ℝ (w : TimeVec n)).continuous.comp continuous_subtype_val).mul continuous_const)
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hph)))).mul
      (A.continuous.comp (continuous_const.prodMk continuous_subtype_val))

private lemma homogeneousSolution_chart_transfer {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (A : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    (φ_sph : sphere (0 : TimeVec n) 1 → ℝ)
    (hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
      sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)))
    (hφ_supp : tsupport φ_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ})
    (s : ℝ) :
    let χ_loc : SphereTangent n u → ℝ :=
      fun γ ↦ sphereChartCutoff u γ * φ_sph (sphereGraphPt u γ)
    let hχ_supp : tsupport χ_loc ⊆ ball (0 : SphereTangent n u) (7 / 8) :=
      (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset u)
    (∫ σ : sphere (0 : TimeVec n) 1,
      ((φ_sph σ : ℝ) : ℂ) *
        (∫ ξ : SpaceVec d, Complex.exp (Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) *
          A (ξ, (σ : TimeVec n))) ∂(unitSphereMeasure n)) =
      ∫ p : WithLp 2 (SpaceVec d × SphereTangent n u),
        chartHomogAmp A u hφ_cd hχ_supp p *
          Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ)) := by
  intro χ_loc hχ_supp
  let J_s : sphere (0 : TimeVec n) 1 → ℂ := fun σ ↦
    ∫ ξ : SpaceVec d,
      Complex.exp (Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) * A (ξ, (σ : TimeVec n))
  have hstep1 : (∫ σ : sphere (0 : TimeVec n) 1,
      ((φ_sph σ : ℝ) : ℂ) * J_s σ ∂(unitSphereMeasure n)) =
      ∫ γ : SphereTangent n u,
        ((chartJacobianCut u χ_loc γ : ℝ) : ℂ) * J_s (sphereGraphPt u γ) := by
    by_cases hn2 : 2 ≤ n
    · rw [integral_sphere_chart_of_tsupport_subset (g := fun σ ↦ ((φ_sph σ : ℝ) : ℂ) * J_s σ)
        hn2 u ((Complex.continuous_ofReal.comp
          (continuous_of_chart_cutoff u φ_sph hφ_cd hφ_supp)).mul
            (continuous_shellSliceIntegral m A θ w s))
        (fun σ hσ ↦ hφ_supp (closure_minimal (fun τ hτ ↦ subset_tsupport φ_sph fun h0 ↦
          (Function.mem_support.mp hτ) (by simp [h0])) isClosed_closure hσ))]
      refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_); dsimp only
      by_cases hγ : ‖γ‖ ≤ 7 / 8
      · rw [chartJacobianCut_eq_of_le u χ_loc hγ]; dsimp only [χ_loc]; push_cast; ring
      · push Not at hγ
        have hc0 : sphereChartCutoff u γ = 0 := image_eq_zero_of_notMem_tsupport fun hm' ↦ by
          have hb := tsupport_sphereChartCutoff_subset u hm'; rw [mem_ball_zero_iff] at hb; linarith
        have hj0 : chartJacobianCut u χ_loc γ = 0 := by
          rw [chartJacobianCut_def]; split_ifs <;> simp [χ_loc, hc0]
        simp [hc0, hj0]
    · have hn1 : n = 1 := by omega
      subst hn1; rw [integral_sphere_one_dim u]
      have hneg_zero : φ_sph (-u) = 0 := image_eq_zero_of_notMem_tsupport fun hm' ↦ by
        have hlt := hφ_supp hm'; dsimp only [mem_ofPred_eq] at hlt
        rw [show ((-u : sphere (0 : TimeVec 1) 1) : TimeVec 1) = -(u : TimeVec 1) from rfl,
          inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at hlt
        linarith
      simp only [hneg_zero, Complex.ofReal_zero, zero_mul, add_zero]
      rw [integral_subsingleton_innerProductSpace (finrank_sphereTangent u),
        chartJacobianCut_eq_of_le u χ_loc (by norm_num)]
      simp [χ_loc, sphereChartCutoff_zero, sphereGraphPt_zero]
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  let F_lp : E → ℂ := fun p ↦ chartHomogAmp A u hφ_cd hχ_supp p *
    Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))
  let F_prod : SpaceVec d × SphereTangent n u → ℂ := fun q ↦ F_lp (WithLp.toLp 2 q)
  have hF_prod_int : Integrable F_prod (volume.prod volume) := by
    have h1 := ((WithLp.volume_preserving_toLp (SpaceVec d) (SphereTangent n u)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (SpaceVec d × SphereTangent n u)).measurableEmbedding).mpr
      (integrable_mul_exp_homogPhaseLp hm θ w u s (chartHomogAmp A u hφ_cd hχ_supp))
    simpa [F_prod, F_lp, Function.comp_def, Measure.volume_eq_prod] using h1
  have hvol : (∫ p : E, F_lp p) = ∫ q : SpaceVec d × SphereTangent n u, F_prod q :=
    (WithLp.volume_preserving_ofLp (SpaceVec d) (SphereTangent n u)).integral_comp
      (MeasurableEquiv.toLp 2 (SpaceVec d × SphereTangent n u)).symm.measurableEmbedding F_prod
  rw [hstep1, hvol, Measure.volume_eq_prod, integral_prod_symm F_prod hF_prod_int]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only [J_s]; rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F_prod, F_lp]; rw [chartHomogAmp_apply]
  by_cases hγ : ‖γ‖ ≤ 7 / 8
  · have hsg : (sphereGraphPt u γ : TimeVec n) = homogSphereGraph u γ := by
      rw [sphereGraphPt_coe_of_le u (by linarith), homogSphereGraph_eq_of_le u hγ]
    have hph : shellPhase m θ w ξ (sphereGraphPt u γ) =
        homogPhaseLp m θ w u (WithLp.toLp 2 (ξ, γ)) := by
      rw [shellPhase_def, homogPhaseLp, WithLp.ofLp_toLp, hsg, energyFactor_def]
    dsimp only [WithLp.ofLp_toLp]; rw [hsg, hph]; ring
  · push Not at hγ
    have hχ0 : χ_loc γ = 0 := image_eq_zero_of_notMem_tsupport fun hm' ↦ by
      have hb := hχ_supp hm'; rw [mem_ball_zero_iff] at hb; linarith
    have hc0 : chartJacobianCut u χ_loc γ = 0 := by
      rw [chartJacobianCut_def]; split_ifs <;> simp [hχ0]
    rw [hc0]; simp

private lemma sphereGraphPt_mem_tsupport_of_mem_tsupport_cutoff {n : ℕ}
    (u : sphere (0 : TimeVec n) 1) (φ_sph : sphere (0 : TimeVec n) 1 → ℝ) {γ : SphereTangent n u}
    (hγ : γ ∈ tsupport (fun η : SphereTangent n u ↦
      sphereChartCutoff u η * φ_sph (sphereGraphPt u η))) :
    sphereGraphPt u γ ∈ tsupport φ_sph := by
  by_contra hnot
  have hγ_lt : ‖γ‖ < 1 := by
    have hb := tsupport_sphereChartCutoff_subset u (tsupport_mul_subset_left hγ)
    rw [mem_ball_zero_iff] at hb; linarith
  exact notMem_tsupport_iff_eventuallyEq.mpr (by
    filter_upwards [((continuousOn_sphereGraphPt u).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hγ_lt))).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hnot)] with η hη
    simp [hη]) hγ

private lemma homogeneousSolution_eq_sphere_integral {d n : ℕ} (m : ℝ)
    (a : SpacetimeVec d n → ℂ) (A : 𝓢(SpacetimeVec d n, ℂ))
    (hA : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      A (ξ, (σ : TimeVec n)) = sphericalDensity m a ξ σ)
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (s : ℝ) :
    homogeneousSolution m a (s • θ, s • (w : TimeVec n)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        ∫ σ : sphere (0 : TimeVec n) 1, (∫ ξ : SpaceVec d,
          Complex.exp (Complex.I * ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) *
            A (ξ, (σ : TimeVec n))) ∂(unitSphereMeasure n) := by
  have hint_prod : Integrable
      (fun q : SpaceVec d × sphere (0 : TimeVec n) 1 ↦
        Complex.exp (Complex.I * ((s * shellPhase m θ w q.1 q.2 : ℝ) : ℂ)) *
          A (q.1, (q.2 : TimeVec n)))
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := by
    refine (((integrable_one_add_norm_rpow_neg (SpaceVec d)).const_mul
        (schwartzFunctional 0 (Module.finrank ℝ (SpaceVec d) + 1) A)).mul_prod
        (integrable_const (1 : ℝ))).mono' ?_ (ae_of_all _ fun q ↦ by
        simpa [mul_one] using shellIntegrand_norm_le m A θ w s q.1 q.2)
    have hph : Continuous (fun q : SpaceVec d × sphere (0 : TimeVec n) 1 ↦
        shellPhase m θ w q.1 q.2) := by
      simp_rw [shellPhase_def]; exact ((innerSL ℝ θ).continuous.comp continuous_fst).sub
        ((((innerSL ℝ (w : TimeVec n)).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).mul
          ((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt)
    exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hph)))).mul (A.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable
  rw [homogeneousSolution_def]; congr 1; rw [← integral_prod_symm _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only; rw [hA q.1 q.2, shellPhase_def, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]; ring_nf

private lemma sphere_integral_partition_sum {n : ℕ} {J : sphere (0 : TimeVec n) 1 → ℂ}
    (hJ : Continuous J) {χp χm : sphere (0 : TimeVec n) 1 → ℝ} {k : ℕ}
    {ψ : Fin k → sphere (0 : TimeVec n) 1 → ℝ}
    (hχp : Continuous χp) (hχm : Continuous χm) (hψ : ∀ i, Continuous (ψ i))
    (hsum : ∀ σ, χp σ + χm σ + ∑ i : Fin k, ψ i σ = 1) :
    (∫ σ : sphere (0 : TimeVec n) 1, J σ ∂(unitSphereMeasure n)) =
      (∫ σ : sphere (0 : TimeVec n) 1, ((χp σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n)) +
        (∫ σ : sphere (0 : TimeVec n) 1, ((χm σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n)) +
        ∑ i : Fin k,
          ∫ σ : sphere (0 : TimeVec n) 1, ((ψ i σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n) := by
  have hint_sph : ∀ φ : sphere (0 : TimeVec n) 1 → ℝ, Continuous φ →
      Integrable (fun σ : sphere (0 : TimeVec n) 1 ↦ ((φ σ : ℝ) : ℂ) * J σ)
        (unitSphereMeasure n) := fun φ hφ ↦
    ((Complex.continuous_ofReal.comp hφ).mul hJ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint : J = fun σ ↦ (((χp σ : ℝ) : ℂ) * J σ + ((χm σ : ℝ) : ℂ) * J σ) +
      ∑ i : Fin k, ((ψ i σ : ℝ) : ℂ) * J σ := by
    ext σ; have h1 := congrArg (fun r : ℝ ↦ (r : ℂ) * J σ) (hsum σ)
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one,
      add_mul, Finset.sum_mul, one_mul] at h1; exact h1.symm
  have hint_pm : Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦ ((χp σ : ℝ) : ℂ) * J σ + ((χm σ : ℝ) : ℂ) * J σ)
      (unitSphereMeasure n) := (hint_sph χp hχp).add (hint_sph χm hχm)
  have hint_finset : ∀ s' : Finset (Fin k), Integrable
      (fun σ : sphere (0 : TimeVec n) 1 ↦ ∑ i ∈ s', ((ψ i σ : ℝ) : ℂ) * J σ)
      (unitSphereMeasure n) := fun s' ↦ by
    classical
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (hint_sph (ψ i) (hψ i)).add ih
  have hintegral_sum :
      (∫ σ : sphere (0 : TimeVec n) 1,
        ∑ i : Fin k, ((ψ i σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n)) =
        ∑ i : Fin k,
          ∫ σ : sphere (0 : TimeVec n) 1, ((ψ i σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n) := by
    classical
    induction Finset.univ (α := Fin k) using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hint_sph (ψ i) (hψ i)) (hint_finset t), ih]
  conv_lhs => rw [hpoint]; dsimp only
  rw [integral_add hint_pm (hint_finset Finset.univ),
    integral_add (hint_sph χp hχp) (hint_sph χm hχm), hintegral_sum]

end HomogeneousPartition

section AwayChartDecay

private lemma rpow_neg_nat_le_rem {d n : ℕ} :
    (fun s : ℝ ↦ |s| ^ (-((d + n + 1 : ℕ) : ℝ))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    abs_of_pos (by linarith : 0 < s), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast; linarith)

private lemma away_chart_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (A : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    {δ_cap : ℝ} (hδ0 : 0 < δ_cap)
    (haway : ∀ γ ∈ tsupport χ,
      |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ| ≤ 1 - δ_cap / 2) :
    (fun s : ℝ ↦ ∫ p : WithLp 2 (SpaceVec d × SphereTangent n u),
      chartHomogAmp A u hχ_cd hχ_supp p *
        Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  let E := WithLp 2 (SpaceVec d × SphereTangent n u)
  let F := chartHomogAmp A u hχ_cd hχ_supp
  let Φ := homogPhaseLp m θ w u
  by_cases hχ_empty : (tsupport χ).Nonempty
  · let g_ang : SphereTangent n u → ℝ :=
      fun γ ↦ ‖fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ‖
    have hg_cont : ContinuousOn g_ang (tsupport χ) :=
      (((innerSL ℝ (w : TimeVec n)).contDiff.comp_contDiffOn
        (contDiffOn_sphereGraph u)).fderiv_of_isOpen (m := 1) isOpen_ball (by simp)).continuousOn
        |>.norm.mono (hχ_supp.trans (ball_subset_ball (by norm_num)))
    have hK_comp : IsCompact (tsupport χ) :=
      (isCompact_closedBall (0 : SphereTangent n u) 1).of_isClosed_subset isClosed_closure
        (hχ_supp.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
    obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ := hK_comp.exists_isMinOn hχ_empty hg_cont
    have hγ₀_lt : ‖γ₀‖ < 1 := by
      have hb := hχ_supp hγ₀_mem; rw [mem_ball_zero_iff] at hb; linarith
    have haway0 := haway γ₀ hγ₀_mem; rw [sphereGraphPt_coe_of_le u hγ₀_lt.le] at haway0
    have hne_pos : sphereGraph u γ₀ ≠ (w : TimeVec n) := fun heq ↦ by
      rw [heq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, abs_one] at haway0
      linarith
    have hne_neg : sphereGraph u γ₀ ≠ -(w : TimeVec n) := fun heq ↦ by
      rw [heq, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
        abs_neg, abs_one] at haway0; linarith
    have hc_ang_pos : 0 < g_ang γ₀ :=
      norm_pos_iff.mpr (fderiv_inner_sphereGraph_ne_zero u w hγ₀_lt hne_pos hne_neg)
    have hgrad_lb : ∀ p ∈ tsupport (F : E → ℂ),
        (m * g_ang γ₀) / 2 * (1 + ‖p‖) ^ (-((0 : ℕ) : ℝ)) ≤ ‖∇ Φ p‖ := fun p hp ↦ by
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      have hγ_mem : p.ofLp.2 ∈ tsupport χ := tsupport_chartHomogAmp_subset A u hχ_cd hχ_supp hp
      have hγ_lt78 : ‖p.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hγ_mem)
      let L_grad := ∇ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
        p.ofLp.2
      have hL_norm : ‖L_grad‖ = g_ang p.ofLp.2 := by
        dsimp only [L_grad, g_ang, gradient]; rw [LinearIsometryEquiv.norm_map]
      have hL_ne : L_grad ≠ 0 := by
        rw [← norm_ne_zero_iff, hL_norm]
        exact ne_of_gt (lt_of_lt_of_le hc_ang_pos (hγ₀_min hγ_mem))
      let η : SphereTangent n u := ‖L_grad‖⁻¹ • L_grad
      have hη_norm : ‖((0 : SpaceVec d), η)‖ = 1 := by
        have hL_pos : 0 < ‖L_grad‖ := norm_pos_iff.mpr hL_ne
        have hη_n : ‖η‖ = 1 := by
          simpa [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)] using
            inv_mul_cancel₀ hL_pos.ne'
        rw [Prod.norm_def, norm_zero, hη_n]; norm_num
      have hfd_η : fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ)
          p.ofLp.2 η = g_ang p.ofLp.2 := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
        change ⟪L_grad, ‖L_grad‖⁻¹ • L_grad⟫_ℝ = g_ang p.ofLp.2
        rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hL_ne), hL_norm]
      have hfd_eval : fderiv ℝ (chartPhase m θ w u) p.ofLp (0, η) =
          -Real.sqrt (‖p.ofLp.1‖ ^ 2 + m ^ 2) * g_ang p.ofLp.2 := by
        rw [fderiv_chartPhase_snd hm θ w u p.ofLp.1 (by linarith) η, hfd_η]
      have hm_le : m ≤ Real.sqrt (‖p.ofLp.1‖ ^ 2 + m ^ 2) :=
        Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖p.ofLp.1‖])
      have hg_ge : g_ang γ₀ ≤ g_ang p.ofLp.2 := hγ₀_min hγ_mem
      have hch_ge : m * g_ang γ₀ ≤ ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖ := by
        calc m * g_ang γ₀ ≤ Real.sqrt (‖p.ofLp.1‖ ^ 2 + m ^ 2) * g_ang p.ofLp.2 := by gcongr
          _ = ‖fderiv ℝ (chartPhase m θ w u) p.ofLp (0, η)‖ := by
              rw [hfd_eval, Real.norm_eq_abs, abs_mul, abs_neg,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)]
          _ ≤ ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖ * ‖((0 : SpaceVec d), η)‖ :=
              (fderiv ℝ (chartPhase m θ w u) p.ofLp).le_opNorm _
          _ = ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖ := by rw [hη_norm, mul_one]
      linarith [hch_ge.trans (norm_fderiv_chartPhase_le_two_mul_norm_grad hm θ w u hγ_lt78)]
    exact (nonstationaryPhase_schwartz_decay F (hasPolyDerivativeBound_homogPhaseLp hm θ w u)
      (by positivity) (M := 0) hgrad_lb (d + n + 1)).trans rpow_neg_nat_le_rem
  · rw [not_nonempty_iff_eq_empty] at hχ_empty
    refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    have hF0 : (fun p : E ↦ F p * Complex.exp (Complex.I * ((s * Φ p : ℝ) : ℂ))) = 0 := by
      ext p; have hp : p ∉ tsupport (F : E → ℂ) := fun hmem ↦ by
        have h1 := tsupport_chartHomogAmp_subset A u hχ_cd hχ_supp hmem
        rw [hχ_empty] at h1; exact h1
      simp [image_eq_zero_of_notMem_tsupport hp]
    change (0 : ℂ) = ∫ p : E, F p * Complex.exp (Complex.I * ((s * Φ p : ℝ) : ℂ))
    rw [hF0]; exact (integral_zero E ℂ).symm

end AwayChartDecay

section PoleChartAsymptotics

private lemma pole_chart_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (A : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) (hχ0 : χ 0 = 1)
    (hcap : ∀ γ ∈ tsupport χ, 1 - (1 - ‖θ‖) / 4 ≤ |⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ|)
    {ξ₀ : SpaceVec d} {r_large : ℝ} (hr_pos : 0 < r_large)
    (hr_ge : m * (1 - (1 - ‖θ‖) / 4) / Real.sqrt (1 - (1 - (1 - ‖θ‖) / 4) ^ 2) ≤ r_large)
    (hξ₀_lt : ‖ξ₀‖ < r_large) (hcrit : fderiv ℝ (chartPhase m θ w u) (ξ₀, 0) = 0)
    (huniq_ball : ∀ (ξ : SpaceVec d) (γ : SphereTangent n u), ‖γ‖ < 1 →
      fderiv ℝ (chartPhase m θ w u) (ξ, γ) = 0 → ξ = ξ₀ ∧ γ = 0)
    (hnondeg : (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w u))
      (WithLp.toLp 2 (ξ₀, (0 : SphereTangent n u)))).IsInvertible) :
    let E := WithLp 2 (SpaceVec d × SphereTangent n u)
    let a₀ : E := WithLp.toLp 2 (ξ₀, (0 : SphereTangent n u))
    (fun s : ℝ ↦
      (∫ p : E, chartHomogAmp A u hχ_cd hχ_supp p *
          Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) -
        ((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
          ((|hessianDet (chartPhaseLp m θ w u) a₀| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * chartPhaseLp m θ w u a₀ +
              Real.pi * (hessianSignature (chartPhaseLp m θ w u) a₀ : ℝ) / 4 : ℝ) : ℂ)) *
          A (ξ₀, (u : TimeVec n))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  intro E a₀
  let L : E →L[ℝ] SpaceVec d × SphereTangent n u :=
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
  let φ : 𝓢(E, ℂ) := chartHomogAmp A u hχ_cd hχ_supp
  let η : ContDiffBump (0 : SpaceVec d) := ⟨r_large, r_large + 1, hr_pos, by linarith⟩
  let η_E : E → ℂ := fun p ↦ (η p.ofLp.1 : ℂ)
  have hη_tg : η_E.HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp
    ((η.hasCompactSupport.toSchwartzMap η.contDiff).hasTemperateGrowth.comp
      (lpFstCLM d n u).hasTemperateGrowth)
  let φ_near : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ η_E φ
  let φ_far : 𝓢(E, ℂ) := φ - φ_near
  have hφ_near_apply : ∀ p : E, φ_near p = (η p.ofLp.1 : ℂ) * φ p := fun p ↦ by
    change (SchwartzMap.smulLeftCLM ℂ η_E φ) p = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hη_tg]; rfl
  have hφ_far_apply : ∀ p : E, φ_far p = ((1 - η p.ofLp.1 : ℝ) : ℂ) * φ p := fun p ↦ by
    change φ p - φ_near p = _; rw [hφ_near_apply]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hc_pos : 0 < (1 - ‖θ‖) / 4 := by linarith
  have hfar : (fun s : ℝ ↦
      ∫ p : E, φ_far p * Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
    refine (nonstationaryPhase_schwartz_decay φ_far (hasPolyDerivativeBound_homogPhaseLp hm θ w u)
      hc_pos (M := 0) (fun p hp ↦ ?_) (d + n + 1)).trans rpow_neg_nat_le_rem
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have hts_sub : tsupport (φ_far : E → ℂ) ⊆ tsupport (φ : E → ℂ) := by
      rw [funext hφ_far_apply]; exact tsupport_mul_subset_right
    have hγ_mem : p.ofLp.2 ∈ tsupport χ :=
      tsupport_chartHomogAmp_subset A u hχ_cd hχ_supp (hts_sub hp)
    have hγ_lt78 : ‖p.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hγ_mem)
    have hξ_ge : r_large ≤ ‖p.ofLp.1‖ := by
      by_contra hnot; rw [not_le] at hnot
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
      filter_upwards [(isOpen_lt (continuous_norm.comp (lpFstCLM d n u).continuous)
        continuous_const).mem_nhds hnot] with q (hq : ‖q.ofLp.1‖ < r_large)
      rw [hφ_far_apply, η.one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff] using hq.le)]
      simp
    have hch_ge : (1 - ‖θ‖) / 2 ≤ ‖fderiv ℝ (chartPhase m θ w u) p.ofLp‖ :=
      norm_fderiv_chartPhase_fst_pos_of_large hm hθ w u (by linarith) (hcap p.ofLp.2 hγ_mem)
        (hr_ge.trans hξ_ge)
    linarith [hch_ge.trans (norm_fderiv_chartPhase_le_two_mul_norm_grad hm θ w u hγ_lt78)]
  have hnear : (fun s : ℝ ↦
      (∫ p : E, φ_near p * Complex.exp (Complex.I * ((s * homogPhaseLp m θ w u p : ℝ) : ℂ))) -
        ((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
          ((|hessianDet (chartPhaseLp m θ w u) a₀| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * chartPhaseLp m θ w u a₀ +
              Real.pi * (hessianSignature (chartPhaseLp m θ w u) a₀ : ℝ) / 4 : ℝ) : ℂ)) *
          A (ξ₀, (u : TimeVec n))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
    let S : Set E := {p : E | ‖p.ofLp.2‖ < 7 / 8}
    let K : Set E := {p : E | ‖p.ofLp.1‖ ≤ r_large + 1 ∧ p.ofLp.2 ∈ tsupport χ}
    have hS : IsOpen S :=
      isOpen_lt (continuous_norm.comp (lpSndCLM d n u).continuous) continuous_const
    have hK : IsCompact K := by
      let Le : E ≃L[ℝ] SpaceVec d × SphereTangent n u :=
        WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
      have hK_eq : K = Le.toHomeomorph ⁻¹'
          (closedBall (0 : SpaceVec d) (r_large + 1) ×ˢ tsupport χ) := by
        ext p; simp only [K, mem_ofPred_eq, mem_preimage, mem_prod, mem_closedBall_zero_iff]; rfl
      rw [hK_eq, Le.toHomeomorph.isCompact_preimage]
      exact (isCompact_closedBall (0 : SpaceVec d) (r_large + 1)).prod
        ((isCompact_closedBall (0 : SphereTangent n u) 1).of_isClosed_subset isClosed_closure
          (hχ_supp.trans
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))))
    have hKS : K ⊆ S := fun p hp ↦ mem_ball_zero_iff.mp (hχ_supp hp.2)
    have hcd_lp : ContDiffOn ℝ ∞ (chartPhaseLp m θ w u) S :=
      (contDiffOn_chartPhase hm θ w u).comp L.contDiff.contDiffOn fun p hp ↦
        ⟨mem_univ _, mem_ball_zero_iff.mpr (lt_trans hp (by norm_num))⟩
    have hdiff_on := (contDiffOn_chartPhase hm θ w u).differentiableOn (by simp)
    have hopen_dom : IsOpen ((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) :=
      isOpen_univ.prod isOpen_ball
    have hcrit_lp : fderiv ℝ (chartPhaseLp m θ w u) a₀ = 0 := by
      have ha₀_dom : a₀.ofLp ∈ (univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1 :=
        ⟨mem_univ _, mem_ball_zero_iff.mpr (by change ‖(0 : SphereTangent n u)‖ < 1; simp)⟩
      have hcomp := ((hdiff_on.differentiableAt
        (hopen_dom.mem_nhds ha₀_dom)).hasFDerivAt.comp a₀ L.hasFDerivAt).fderiv
      change fderiv ℝ (chartPhaseLp m θ w u) a₀ =
        (fderiv ℝ (chartPhase m θ w u) a₀.ofLp).comp L at hcomp
      rw [hcomp]; change (fderiv ℝ (chartPhase m θ w u) (ξ₀, 0)).comp L = 0
      rw [hcrit, ContinuousLinearMap.zero_comp]
    have huniq_lp : ∀ x ∈ K, x ≠ a₀ → fderiv ℝ (chartPhaseLp m θ w u) x ≠ 0 := by
      intro x hx hx_ne hfd0; apply hx_ne
      have hx_lt1 : ‖x.ofLp.2‖ < 1 := lt_trans (hKS hx) (by norm_num)
      have hfd_ch0 : fderiv ℝ (chartPhase m θ w u) x.ofLp = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hv := congrArg (fun M : E →L[ℝ] ℝ ↦ M (WithLp.toLp 2 v)) hfd0
        have hcomp := ((hdiff_on.differentiableAt (hopen_dom.mem_nhds
          ⟨mem_univ _, mem_ball_zero_iff.mpr hx_lt1⟩)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
        change fderiv ℝ (chartPhaseLp m θ w u) x =
          (fderiv ℝ (chartPhase m θ w u) x.ofLp).comp L at hcomp
        rw [hcomp] at hv; exact hv
      obtain ⟨h1, h2⟩ := huniq_ball x.ofLp.1 x.ofLp.2 hx_lt1 hfd_ch0
      exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)
    have hφK : tsupport (φ_near : E → ℂ) ⊆ K := by
      refine closure_minimal (fun p hp ↦ ?_)
        ((isClosed_le (continuous_norm.comp (lpFstCLM d n u).continuous) continuous_const).inter
          (isClosed_closure.preimage (lpSndCLM d n u).continuous))
      rw [Function.mem_support, hφ_near_apply] at hp
      have h1 : p.ofLp.1 ∈ ball (0 : SpaceVec d) (r_large + 1) := by
        rw [← η.support_eq]; exact fun h0 ↦ hp (by rw [h0]; simp)
      exact ⟨(mem_ball_zero_iff.mp h1).le, tsupport_chartHomogAmp_subset A u hχ_cd hχ_supp
        (subset_tsupport _ fun h0 ↦ hp (by rw [h0]; simp))⟩
    have ha₀_val : φ_near a₀ = A (ξ₀, (u : TimeVec n)) := by
      have hη1 : η ξ₀ = 1 :=
        η.one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff] using hξ₀_lt.le)
      have hJ0 : chartJacobianCut u χ (0 : SphereTangent n u) = 1 := by
        rw [chartJacobianCut_eq_of_le u χ (by norm_num), hχ0]; simp
      have hsg0 : homogSphereGraph u 0 = (u : TimeVec n) := by
        rw [homogSphereGraph_eq_of_le u (by norm_num), sphereGraph_def]; simp
      rw [hφ_near_apply]
      change (η ξ₀ : ℂ) * chartHomogAmp A u hχ_cd hχ_supp (WithLp.toLp 2 (ξ₀, 0)) = _
      rw [chartHomogAmp_apply, hη1]; simp [hJ0, hsg0]
    have hfin_E : Module.finrank ℝ E = d + (n - 1) := by
      rw [(WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).finrank_eq,
        Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, finrank_sphereTangent u]
    have hstat := regularStationaryPhase_asymp hS hK hKS hcd_lp (by simp [S, a₀]) hcrit_lp
      hnondeg huniq_lp φ_near hφK
    rw [show (Module.finrank ℝ E : ℂ) = (d : ℂ) + (n : ℂ) - 1 by rw [hfin_E]; push_cast [hn]; ring,
      show (Module.finrank ℝ E : ℝ) = (d : ℝ) + (n : ℝ) - 1 by rw [hfin_E]; push_cast [hn]; ring,
      ha₀_val, show -(d + n - 1 : ℝ) / 2 - 1 = -(((d : ℝ) + (n : ℝ) + 1) / 2) by ring] at hstat
    refine hstat.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; congr 1; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ tsupport (φ_near : E → ℂ)
    · dsimp only; rw [homogPhaseLp_eq_chartPhaseLp m θ w u (hKS (hφK hp)).le]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine (hnear.add hfar).congr'
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← add_sub_right_comm, ← integral_add (integrable_mul_exp_homogPhaseLp hm θ w u s φ_near)
    (integrable_mul_exp_homogPhaseLp hm θ w u s φ_far)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [φ_far, sub_apply]; ring

private lemma rpow_coeff_simplify {d n : ℕ} {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) * (2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) *
      (α ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) *
      (1 / 2) * (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) =
      (4 * Real.pi * m)⁻¹ * (m / (2 * Real.pi * Real.sqrt α)) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2 : (α ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) =
      α ^ ((((d : ℝ) - (n : ℝ) + 3) / 2) * (-1 / 2)) *
        m ^ (-((d : ℝ) - (n : ℝ) + 1) * (-1 / 2)) := by
    rw [Real.div_rpow (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hm.le _),
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hm.le, div_eq_mul_inv (α ^ _) (m ^ _),
      ← Real.rpow_neg hm.le, neg_mul]
  have h3 : (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) =
      m ^ (2 * (((n : ℝ) / 2) - 1)) * α ^ (-(((n : ℝ) / 2) - 1)) := by
    rw [Real.div_rpow (sq_nonneg m) hα.le, show m ^ 2 = m ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hm.le, div_eq_mul_inv (m ^ _) (α ^ _), ← Real.rpow_neg hα.le]
  have h4 : (m / (2 * Real.pi * Real.sqrt α)) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) =
      m ^ (((d : ℝ) + (n : ℝ) - 1) / 2) * (2 * Real.pi) ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) *
        α ^ (-(1 / 2 * (((d : ℝ) + (n : ℝ) - 1) / 2))) := by
    rw [Real.sqrt_eq_rpow α, Real.div_rpow hm.le (by positivity),
      Real.mul_rpow hpi.le (Real.rpow_nonneg hα.le _), ← Real.rpow_mul hα.le,
      div_eq_mul_inv (m ^ _) (_ * _), mul_inv, ← Real.rpow_neg hpi.le, ← Real.rpow_neg hα.le]
    ring
  have hpi_eq : (2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) *
      (2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) =
      (2 * Real.pi) ^ (-1 : ℝ) * (2 * Real.pi) ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) := by
    rw [← Real.rpow_add hpi, ← Real.rpow_add hpi]; congr 1; ring
  have hm_eq : m ^ (-((d : ℝ) - (n : ℝ) + 1) * (-1 / 2)) * m ^ (2 * (((n : ℝ) / 2) - 1)) =
      m ^ (-1 : ℝ) * m ^ (((d : ℝ) + (n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hm, ← Real.rpow_add hm]; congr 1; ring
  have hα_eq : α ^ ((((d : ℝ) - (n : ℝ) + 3) / 2) * (-1 / 2)) * α ^ (-(((n : ℝ) / 2) - 1)) =
      α ^ (-(1 / 2 * (((d : ℝ) + (n : ℝ) - 1) / 2))) := by
    rw [← Real.rpow_add hα]; congr 1; ring
  have hinv_eq : (4 * Real.pi * m)⁻¹ = (1 / 2 : ℝ) * (2 * Real.pi) ^ (-1 : ℝ) * m ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp [hpi.ne', hm.ne']; ring
  rw [h2, h3, h4, hinv_eq]
  calc _ =
      ((2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) * (2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2)) *
      (m ^ (-((d : ℝ) - (n : ℝ) + 1) * (-1 / 2)) * m ^ (2 * (((n : ℝ) / 2) - 1))) *
      (α ^ ((((d : ℝ) - (n : ℝ) + 3) / 2) * (-1 / 2)) * α ^ (-(((n : ℝ) / 2) - 1))) *
      (1 / 2) := by ring
    _ = _ := by rw [hpi_eq, hm_eq, hα_eq]; ring

private lemma leading_pole_core {d n : ℕ} {m α s : ℝ} (ε : ℝ) (hm : 0 < m) (hα : 0 < α)
    (hs : 0 < s) (a_pt : ℂ) :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
      (((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
        (((α ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
          m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((s * (ε * m * Real.sqrt α) +
            Real.pi * (ε * ((d : ℝ) - (n : ℝ) + 1)) / 4 : ℝ) : ℂ)) *
        ((((1 / 2 : ℝ) * (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ) * a_pt)) =
      ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        ((Complex.exp ((ε : ℂ) * Complex.I *
            ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
          ((4 * Real.pi * m : ℝ) : ℂ) *
          (((m / (2 * Real.pi * Real.sqrt α) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) * a_pt) *
          Complex.exp ((ε : ℂ) * Complex.I * ((s * m * Real.sqrt α : ℝ) : ℂ))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2pi_zpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) =
      (((2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_zpow, ← Real.rpow_intCast]; congr 2; push_cast; ring
  have hexp_d : (((d : ℂ) + (n : ℂ) - 1) / 2) = ((((d : ℝ) + (n : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hs_cpow : ((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) =
      ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        (((2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    rw [hexp_d, ← Complex.ofReal_cpow (by positivity),
      show -((((d : ℝ) + (n : ℝ) - 1) / 2 : ℝ) : ℂ) =
        (((-(((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul]
    congr 1; rw [Real.div_rpow hpi.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le, mul_comm]
  have hrhs_cpow : (((m / (2 * Real.pi * Real.sqrt α) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) =
      (((m / (2 * Real.pi * Real.sqrt α)) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    rw [hexp_d, ← Complex.ofReal_cpow (by positivity)]
  have hexp_split : Complex.exp (Complex.I *
      ((s * (ε * m * Real.sqrt α) + Real.pi * (ε * ((d : ℝ) - (n : ℝ) + 1)) / 4 : ℝ) : ℂ)) =
      Complex.exp ((ε : ℂ) * Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
        Complex.exp ((ε : ℂ) * Complex.I * ((s * m * Real.sqrt α : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsc := congrArg (fun r : ℝ ↦ (r : ℂ)) (rpow_coeff_simplify (d := d) (n := n) hm hα)
  rw [h2pi_zpow, hs_cpow, hrhs_cpow, hexp_split, div_eq_mul_inv _ ((4 * Real.pi * m : ℝ) : ℂ),
    ← Complex.ofReal_inv]
  have hre : (((2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) : ℝ) : ℂ) *
      ((((2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (((α ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
          m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (((1 / 2 : ℝ) * (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ)) =
      (((4 * Real.pi * m)⁻¹ : ℝ) : ℂ) *
        (((m / (2 * Real.pi * Real.sqrt α)) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul]; convert hsc using 2; ring
  calc _ = (((2 * Real.pi) ^ (-((d : ℝ) + (n : ℝ))) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) *
          (((α ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
            m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (((1 / 2 : ℝ) * (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ)) *
        ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        Complex.exp ((ε : ℂ) * Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
        Complex.exp ((ε : ℂ) * Complex.I * ((s * m * Real.sqrt α : ℝ) : ℂ)) * a_pt := by ring
    _ = _ := by rw [hre]; ring

private lemma sphericalDensity_eq_of_norm_sq {d n : ℕ} {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (a : SpacetimeVec d n → ℂ) {ξ : SpaceVec d} (hnorm : ‖ξ‖ ^ 2 + m ^ 2 = m ^ 2 / α)
    (σ : sphere (0 : TimeVec n) 1) :
    sphericalDensity m a ξ σ =
      (((1 / 2 : ℝ) * (m ^ 2 / α) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ) * a (shellPoint m ξ σ) := by
  rw [sphericalDensity_def, hnorm,
    show (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul]

private lemma paperFourierTransform_zero_schwartz {d n : ℕ} (q : SpacetimeVec d n) :
    paperFourierTransform (0 : 𝓢(SpacetimeVec d n, ℂ)) q = 0 := by
  rw [paperFourierTransform_def]; simp

private lemma leading_plus_eq {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (a : SpacetimeVec d n → ℂ) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) {s : ℝ} (hs : 0 < s) :
    let q₀ := WithLp.toLp 2 (critXiPlus m θ, (0 : SphereTangent n (-w)))
    ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
      (((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
        ((|hessianDet (chartPhaseLp m θ w (-w)) q₀| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((s * chartPhaseLp m θ w (-w) q₀ +
            Real.pi * (hessianSignature (chartPhaseLp m θ w (-w)) q₀ : ℝ) / 4 : ℝ) : ℂ)) *
        sphericalDensity m a (critXiPlus m θ) (-w)) =
      ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        (asymptoticCoeffPlus m 0 a θ w *
          Complex.exp (Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ))) := by
  intro q₀
  have hα : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  obtain ⟨_, hdet, hsig⟩ := hessian_chartPhase_minus hn hm hθ w
  have hph : chartPhaseLp m θ w (-w) q₀ = 1 * m * Real.sqrt (1 - ‖θ‖ ^ 2) := by
    rw [chartPhaseLp_def, WithLp.ofLp_toLp, chartPhase_crit_minus hm hθ w, one_mul]
  have hnorm_rad : ‖critXiPlus m θ‖ ^ 2 + m ^ 2 = m ^ 2 / (1 - ‖θ‖ ^ 2) := by
    rw [critXiPlus_norm_sq hm hθ]; field_simp [hα.ne']; ring
  have hshell : shellPoint m (critXiPlus m θ) (-w) =
      ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ, (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) := by
    rw [shellPoint_def, sqrt_critXiPlus_sq_add_m_sq hm hθ, critXiPlus_def]
    congr 1; rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
      smul_neg, ← neg_smul, neg_div]
  rw [hdet, hph, hsig, show (((d : ℤ) - (n : ℤ) + 1 : ℤ) : ℝ) = 1 * ((d : ℝ) - (n : ℝ) + 1) by
      push_cast; ring, sphericalDensity_eq_of_norm_sq hm hα a hnorm_rad (-w), hshell,
    asymptoticCoeffPlus_def, paperFourierTransform_zero_schwartz, mul_zero, sub_zero]
  simpa using leading_pole_core (d := d) (n := n) 1 hm hα hs
    (a ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ, (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)))

private lemma leading_minus_eq {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (a : SpacetimeVec d n → ℂ) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) {s : ℝ} (hs : 0 < s) :
    let q₀ := WithLp.toLp 2 (critXiMinus m θ, (0 : SphereTangent n w))
    ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
      (((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
        ((|hessianDet (chartPhaseLp m θ w w) q₀| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((s * chartPhaseLp m θ w w q₀ +
            Real.pi * (hessianSignature (chartPhaseLp m θ w w) q₀ : ℝ) / 4 : ℝ) : ℂ)) *
        sphericalDensity m a (critXiMinus m θ) w) =
      ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        (asymptoticCoeffMinus m 0 a θ w *
          Complex.exp (-Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ))) := by
  intro q₀
  have hα : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  obtain ⟨_, hdet, hsig⟩ := hessian_chartPhase_plus hn hm hθ w
  have hph : chartPhaseLp m θ w w q₀ = (-1) * m * Real.sqrt (1 - ‖θ‖ ^ 2) := by
    rw [chartPhaseLp_def, WithLp.ofLp_toLp, chartPhase_crit_plus hm hθ w]; ring
  have hnorm_rad : ‖critXiMinus m θ‖ ^ 2 + m ^ 2 = m ^ 2 / (1 - ‖θ‖ ^ 2) := by
    rw [critXiMinus_norm_sq hm hθ]; field_simp [hα.ne']; ring
  have hshell : shellPoint m (critXiMinus m θ) w =
      ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) := by
    rw [shellPoint_def, sqrt_critXiMinus_sq_add_m_sq hm hθ, critXiMinus_def]
  rw [hdet, hph, hsig,
    show (((n : ℤ) - 1 - (d : ℤ) : ℤ) : ℝ) = (-1) * ((d : ℝ) - (n : ℝ) + 1) by push_cast; ring,
    sphericalDensity_eq_of_norm_sq hm hα a hnorm_rad w, hshell,
    asymptoticCoeffMinus_def, paperFourierTransform_zero_schwartz, mul_zero, add_zero]
  simpa using leading_pole_core (d := d) (n := n) (-1) hm hα hs
    (a ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)))

end PoleChartAsymptotics

section HomogeneousSolutionAsymptotics

/-- Timelike asymptotic expansion of the homogeneous mass-shell layer solution $u^a(s\theta, s w)$
(`Theorem 1`, homogeneous case) for any
$a \in \mathcal{S}(\Sigma_m)$, $n \ge 1$, and $m > 0$. -/
theorem homogeneousSolution_timelike_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    HasTimelikeAsymptotics m (homogeneousSolution m a)
      (fun q ↦ asymptoticCoeffPlus m 0 a q.1 q.2)
      (fun q ↦ asymptoticCoeffMinus m 0 a q.1 q.2) := by
  obtain ⟨A, hA⟩ := ha
  rw [hasTimelikeAsymptotics_iff]; intro θ w
  have hθ : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
  let δ : ℝ := (1 - ‖θ.1‖) / 4; let δ_cap : ℝ := (1 - ‖θ.1‖) / 16
  have hδcap_pos : 0 < δ_cap := by dsimp [δ_cap]; linarith
  have hδcap_lt : δ_cap < 1 / 4 := by dsimp [δ_cap]; linarith [norm_nonneg θ.1]
  obtain ⟨χp_sph, χm_sph, k, u_away, ψ_sph,
    hχp_cd, hχm_cd, hψ_cd, hsum, hχp_one, hχm_one, hχp_s, hχm_s, hψ_s⟩ :=
    exists_sphere_chart_partition w hδcap_pos hδcap_lt
  let χ_plus : SphereTangent n w → ℝ := fun γ ↦ sphereChartCutoff w γ * χp_sph (sphereGraphPt w γ)
  let χ_minus : SphereTangent n (-w) → ℝ :=
    fun γ ↦ sphereChartCutoff (-w) γ * χm_sph (sphereGraphPt (-w) γ)
  let ψ_away : ∀ i : Fin k, SphereTangent n (u_away i) → ℝ :=
    fun i γ ↦ sphereChartCutoff (u_away i) γ * ψ_sph i (sphereGraphPt (u_away i) γ)
  have hχp_supp : tsupport χ_plus ⊆ ball (0 : SphereTangent n w) (7 / 8) :=
    (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset w)
  have hχm_supp : tsupport χ_minus ⊆ ball (0 : SphereTangent n (-w)) (7 / 8) :=
    (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset (-w))
  have hψ_supp : ∀ i, tsupport (ψ_away i) ⊆ ball (0 : SphereTangent n (u_away i)) (7 / 8) :=
    fun i ↦ (tsupport_mul_subset_left).trans (tsupport_sphereChartCutoff_subset (u_away i))
  have hχp_supp' : tsupport χp_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ} :=
    fun σ hσ ↦ by have h1 := hχp_s hσ; dsimp only [mem_ofPred_eq] at h1 ⊢; linarith
  have hχm_supp' : tsupport χm_sph ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n),
        (σ : TimeVec n)⟫_ℝ} := fun σ hσ ↦ by
    have h1 := hχm_s hσ; dsimp only [mem_ofPred_eq] at h1 ⊢
    rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl]; linarith
  let r_large : ℝ := max (‖critXiMinus m θ.1‖ + 1)
    (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)
  have hr_pos : 0 < r_large := lt_of_lt_of_le zero_lt_one
    ((by linarith [norm_nonneg (critXiMinus m θ.1)] : 1 ≤ ‖critXiMinus m θ.1‖ + 1).trans
      (le_max_left _ _))
  have hr_ge : m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) ≤ r_large := by
    linarith [le_max_right (‖critXiMinus m θ.1‖ + 1)
      (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)]
  have hξm_lt : ‖critXiMinus m θ.1‖ < r_large := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hξp_lt : ‖critXiPlus m θ.1‖ < r_large := by
    have hsq : ‖critXiPlus m θ.1‖ ^ 2 = ‖critXiMinus m θ.1‖ ^ 2 := by
      rw [critXiPlus_norm_sq hm hθ, critXiMinus_norm_sq hm hθ]
    rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
  have hcap_p : ∀ γ ∈ tsupport χ_plus,
      1 - (1 - ‖θ.1‖) / 4 ≤ |⟪(w : TimeVec n), sphereGraph w γ⟫_ℝ| := fun γ hγ ↦ by
    have hγ1 : ‖γ‖ ≤ 1 := (mem_ball_zero_iff.mp (hχp_supp hγ)).le.trans (by norm_num)
    have h1 := hχp_s (sphereGraphPt_mem_tsupport_of_mem_tsupport_cutoff w χp_sph hγ)
    dsimp only [mem_ofPred_eq] at h1; rw [sphereGraphPt_coe_of_le w hγ1] at h1
    exact (by dsimp [δ_cap]; linarith : 1 - (1 - ‖θ.1‖) / 4 ≤ 1 - δ_cap).trans
      (h1.trans (le_abs_self _))
  have hcap_m : ∀ γ ∈ tsupport χ_minus,
      1 - (1 - ‖θ.1‖) / 4 ≤ |⟪(w : TimeVec n), sphereGraph (-w) γ⟫_ℝ| := fun γ hγ ↦ by
    have hγ1 : ‖γ‖ ≤ 1 := (mem_ball_zero_iff.mp (hχm_supp hγ)).le.trans (by norm_num)
    have h1 := hχm_s (sphereGraphPt_mem_tsupport_of_mem_tsupport_cutoff (-w) χm_sph hγ)
    dsimp only [mem_ofPred_eq] at h1; rw [sphereGraphPt_coe_of_le (-w) hγ1, inner_neg_left] at h1
    exact (by dsimp [δ_cap]; linarith : 1 - (1 - ‖θ.1‖) / 4 ≤ 1 - δ_cap).trans
      (h1.trans (neg_le_abs _))
  have hplus_tot := pole_chart_asymp hn hm A hθ w w hχp_cd hχp_supp
    (by simp [sphereChartCutoff_zero, sphereGraphPt_zero, hχp_one]) hcap_p hr_pos hr_ge hξm_lt
    ((fderiv_chartPhase_eq_zero_iff_plus hm hθ w (critXiMinus m θ.1) (by simp)).mpr ⟨rfl, rfl⟩)
    (fun ξ γ hγ hfd ↦ (fderiv_chartPhase_eq_zero_iff_plus hm hθ w ξ hγ).mp hfd)
    (hessian_chartPhase_plus hn hm hθ w).1
  have hminus_tot := pole_chart_asymp hn hm A hθ w (-w) hχm_cd hχm_supp
    (by simp [sphereChartCutoff_zero, sphereGraphPt_zero, hχm_one]) hcap_m hr_pos hr_ge hξp_lt
    ((fderiv_chartPhase_eq_zero_iff_minus hm hθ w (critXiPlus m θ.1) (by simp)).mpr ⟨rfl, rfl⟩)
    (fun ξ γ hγ hfd ↦ (fderiv_chartPhase_eq_zero_iff_minus hm hθ w ξ hγ).mp hfd)
    (hessian_chartPhase_minus hn hm hθ w).1
  let f_away : Fin k → ℝ → ℂ := fun i s ↦
    ∫ p : WithLp 2 (SpaceVec d × SphereTangent n (u_away i)),
      chartHomogAmp A (u_away i) (hψ_cd i) (hψ_supp i) p *
        Complex.exp (Complex.I * ((s * homogPhaseLp m θ.1 w (u_away i) p : ℝ) : ℂ))
  have haway_sum : (fun s : ℝ ↦ ∑ i : Fin k, f_away i s) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
    rw [show (fun s : ℝ ↦ ∑ i : Fin k, f_away i s) = ∑ i ∈ Finset.univ, f_away i by ext s; simp]
    exact Asymptotics.IsBigO.sum fun i _ ↦ away_chart_decay hm A θ.1 w (u_away i) (hψ_cd i)
      (hψ_supp i) hδcap_pos fun γ hγ ↦
        (hψ_s i (sphereGraphPt_mem_tsupport_of_mem_tsupport_cutoff (u_away i) (ψ_sph i) hγ)).2
  refine (((hplus_tot.add hminus_tot).add haway_sum).const_mul_left
    (((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))))).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
  have hlead_m := leading_minus_eq hn hm a hθ w hs
  have hlead_p := leading_plus_eq hn hm a hθ w hs
  rw [← hA (critXiMinus m θ.1) w] at hlead_m
  rw [← hA (critXiPlus m θ.1) (-w)] at hlead_p
  rw [homogeneousSolution_eq_sphere_integral m a A hA θ.1 w s,
    sphere_integral_partition_sum (continuous_shellSliceIntegral m A θ.1 w s)
      (continuous_of_chart_cutoff w χp_sph hχp_cd hχp_supp')
      (continuous_of_chart_cutoff (-w) χm_sph hχm_cd hχm_supp')
      (fun i ↦ continuous_of_chart_cutoff (u_away i) (ψ_sph i) (hψ_cd i) fun σ hσ ↦ (hψ_s i hσ).1)
      hsum,
    homogeneousSolution_chart_transfer hn hm A θ.1 w w χp_sph hχp_cd hχp_supp' s,
    homogeneousSolution_chart_transfer hn hm A θ.1 w (-w) χm_sph hχm_cd hχm_supp' s,
    Finset.sum_congr rfl fun i _ ↦ homogeneousSolution_chart_transfer hn hm A θ.1 w
      (u_away i) (ψ_sph i) (hψ_cd i) (fun σ hσ ↦ (hψ_s i hσ).1) s]
  linear_combination -hlead_p - hlead_m

end HomogeneousSolutionAsymptotics

end Papers.arxiv_2210_17413
