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

public import Papers.arxiv_2210_17413.PVStationaryPhaseAt
public import Papers.arxiv_2210_17413.ParticularSolutionSmoothness
public import Papers.arxiv_2210_17413.PhaseHessian

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Chart Localization and Non-Stationary Decay for the Particular Solution

Formalizes the away-from-shell decay and local spherical chart principal-value reduction for the
particular inhomogeneous solution $u^f(s\theta, s w)$ in Section 5 of M. N. Demchenko,
*Asymptotic properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`):

- `particularFar_timelike_decay`: rapid $O(|s|^{-N})$ decay of `particularFar m f (s • θ, s • w)`
  along timelike rays ($\|\theta\| < 1$, $w \in S^{n-1}$).
- `nearChartAmpSchwartz`, `nearChartPrincipalValue`: Schwartz-space realization and principal
  value integral on `WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ` in a local sphere chart.
- `integral_sphere_chart_pv_eq`: local chart equality between sphere-tangent integral and
  `nearChartPrincipalValue`.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 660–746.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section ParticularFarDecay

/-- Timelike phase function $\Phi_{\mathrm{far}}(\xi, \tau) = \langle \theta, \xi \rangle -
\langle w, \tau \rangle \sqrt{\|\xi\|^2 + m^2}$ on $\mathbb{R}^d \times \mathbb{R}^n$. -/
private noncomputable def farTimelikePhase {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w : sphere (0 : TimeVec n) 1) (q : SpacetimeVec d n) : ℝ :=
  ⟪θ, q.1⟫_ℝ - ⟪(w : TimeVec n), q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)

private lemma hasPolyDerivativeBound_farTimelikePhase {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    HasPolyDerivativeBound (farTimelikePhase m θ w) := by
  have heq : farTimelikePhase m θ w =
      (fun q : SpacetimeVec d n ↦ ⟪θ, q.1⟫_ℝ) -
        ((fun q : SpacetimeVec d n ↦ ⟪(w : TimeVec n), q.2⟫_ℝ) *
          fun q : SpacetimeVec d n ↦ energyFactor m q.1) := by
    ext q; simp only [Pi.sub_apply, Pi.mul_apply, farTimelikePhase, energyFactor_def]
  have h1 : (fun q : SpacetimeVec d n ↦ ⟪θ, q.1⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))).hasTemperateGrowth
  have h2 : (fun q : SpacetimeVec d n ↦ ⟪(w : TimeVec n), q.2⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ (w : TimeVec n)).comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n))).hasTemperateGrowth
  have h3 : (fun q : SpacetimeVec d n ↦ energyFactor m q.1).HasTemperateGrowth :=
    (hasTemperateGrowth_energyFactor hm).comp
      (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
  rw [heq]
  exact hasPolyDerivativeBound_of_hasTemperateGrowth (h1.sub (h2.mul h3))

private lemma hasFDerivAt_farTimelikePhase {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (q : SpacetimeVec d n) :
    HasFDerivAt (farTimelikePhase m θ w)
      (((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
        (⟪(w : TimeVec n), q.2⟫_ℝ •
            (((Real.sqrt (‖q.1‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ q.1).comp
              (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) +
          Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) •
            ((innerSL ℝ (w : TimeVec n)).comp
              (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n))))) q := by
  have hd1 : HasFDerivAt (fun p : SpacetimeVec d n ↦ ⟪θ, p.1⟫_ℝ)
      ((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) q :=
    (innerSL ℝ θ).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ))
  have hd2 : HasFDerivAt (fun p : SpacetimeVec d n ↦ ⟪(w : TimeVec n), p.2⟫_ℝ)
      ((innerSL ℝ (w : TimeVec n)).comp (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n))) q :=
    (innerSL ℝ (w : TimeVec n)).hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))
  have hd3 : HasFDerivAt (fun p : SpacetimeVec d n ↦ Real.sqrt (‖p.1‖ ^ 2 + m ^ 2))
      (((Real.sqrt (‖q.1‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ q.1).comp
        (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) q :=
    (hasFDerivAt_energy hm q.1).comp q (hasFDerivAt_fst (𝕜 := ℝ))
  exact hd1.sub (hd2.mul hd3)

/-- Rapid $O(|s|^{-N})$ decay of the away-from-shell component `particularFar m f (s • θ, s • w)`
along any timelike direction ($\|\theta\| < 1$, $w \in S^{n-1}$). -/
theorem particularFar_timelike_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (N : ℕ) :
    (fun s : ℝ ↦ particularFar m f (s • θ, s • (w : TimeVec n))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let L : WithLp 2 (SpacetimeVec d n) ≃L[ℝ] SpacetimeVec d n :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (TimeVec n)
  let F_lp : 𝓢(WithLp 2 (SpacetimeVec d n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L (farAmplitudeSchwartz hm f)
  let Φ_lp : WithLp 2 (SpacetimeVec d n) → ℝ := farTimelikePhase m θ w ∘ L
  have hΦ := hasPolyDerivativeBound_farTimelikePhase hm θ w
  have hΦ_tg : (farTimelikePhase m θ w).HasTemperateGrowth :=
    ⟨hΦ.1, fun k ↦ let ⟨C₀, M₀, _, hb⟩ := hΦ.2 k; ⟨M₀, C₀, hb⟩⟩
  have hΦ_lp : HasPolyDerivativeBound Φ_lp :=
    hasPolyDerivativeBound_of_hasTemperateGrowth
      (hΦ_tg.comp L.toContinuousLinearMap.hasTemperateGrowth)
  have hL_norm : ‖(L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n))‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q ↦ ?_
    have hsq : ‖(L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n)) q‖ ^ 2 =
        ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      simpa [L] using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 q)
    have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
    have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
    have h4 : ‖(L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n)) q‖ ^ 2 ≤
        (2 * ‖q‖) ^ 2 := by
      nlinarith [norm_nonneg q, norm_nonneg q.1, norm_nonneg q.2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
  have hgrad_lb : ∀ x ∈ tsupport (F_lp : WithLp 2 (SpacetimeVec d n) → ℂ),
      (m / 2) * (1 + ‖x‖) ^ (-((0 : ℕ) : ℝ)) ≤ ‖∇ Φ_lp x‖ := by
    intro x _
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have hfd_eq : fderiv ℝ (farTimelikePhase m θ w) (L x) =
        (fderiv ℝ Φ_lp x).comp (L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n)) := by
      have hd : DifferentiableAt ℝ Φ_lp x :=
        (hΦ_lp.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have heq : farTimelikePhase m θ w = Φ_lp ∘ L.symm := by ext q; simp [Φ_lp, L]
      have hsymm : L.symm (L x) = x := L.symm_apply_apply x
      have hd' : DifferentiableAt ℝ Φ_lp (L.symm (L x)) := by rw [hsymm]; exact hd
      have hc := hd'.hasFDerivAt.comp (L x)
        (L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n)).hasFDerivAt
      rw [hsymm] at hc
      rw [heq, hc.fderiv]
    have hm_le : m ≤ ‖fderiv ℝ (farTimelikePhase m θ w) (L x)‖ := by
      have hvec_norm : ‖((0 : SpaceVec d), (w : TimeVec n))‖ = 1 := by
        rw [Prod.norm_def, norm_zero, norm_eq_of_mem_sphere]
        simp
      have heval : fderiv ℝ (farTimelikePhase m θ w) (L x) ((0 : SpaceVec d), (w : TimeVec n)) =
          -Real.sqrt (‖(L x).1‖ ^ 2 + m ^ 2) := by
        rw [(hasFDerivAt_farTimelikePhase hm θ w (L x)).fderiv]
        simp [norm_eq_of_mem_sphere]
      calc m ≤ Real.sqrt (‖(L x).1‖ ^ 2 + m ^ 2) :=
            Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖(L x).1‖])
        _ = ‖fderiv ℝ (farTimelikePhase m θ w) (L x) ((0 : SpaceVec d), (w : TimeVec n))‖ := by
            rw [heval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ ‖fderiv ℝ (farTimelikePhase m θ w) (L x)‖ *
              ‖((0 : SpaceVec d), (w : TimeVec n))‖ :=
            (fderiv ℝ (farTimelikePhase m θ w) (L x)).le_opNorm _
        _ = ‖fderiv ℝ (farTimelikePhase m θ w) (L x)‖ := by rw [hvec_norm, mul_one]
    have hnorm_fd : ‖fderiv ℝ (farTimelikePhase m θ w) (L x)‖ ≤ ‖∇ Φ_lp x‖ * 2 := by
      rw [hfd_eq]
      calc ‖(fderiv ℝ Φ_lp x).comp (L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n))‖
          ≤ ‖fderiv ℝ Φ_lp x‖ *
              ‖(L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖∇ Φ_lp x‖ *
              ‖(L.symm : SpacetimeVec d n →L[ℝ] WithLp 2 (SpacetimeVec d n))‖ := by
            rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
        _ ≤ ‖∇ Φ_lp x‖ * 2 := by gcongr
    linarith
  have hdec := nonstationaryPhase_schwartz_decay F_lp hΦ_lp (half_pos hm) (M := 0) hgrad_lb N
  refine hdec.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [particularFar_eq_integral hm f]
  have hvol := (WithLp.volume_preserving_ofLp (SpaceVec d) (TimeVec n)).integral_comp
    (MeasurableEquiv.toLp 2 (SpacetimeVec d n)).symm.measurableEmbedding
    (fun q : SpacetimeVec d n ↦
      farAmplitudeSchwartz hm f q *
        Complex.exp (Complex.I * ((s * farTimelikePhase m θ w q : ℝ) : ℂ)))
  have hlhs : (∫ x : WithLp 2 (SpacetimeVec d n),
      F_lp x * Complex.exp (Complex.I * ((s * Φ_lp x : ℝ) : ℂ))) =
      ∫ x : WithLp 2 (SpacetimeVec d n),
        farAmplitudeSchwartz hm f x.ofLp *
          Complex.exp (Complex.I * ((s * farTimelikePhase m θ w x.ofLp : ℝ) : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rfl
  rw [hlhs, hvol]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hphase : fullPhaseForm m q (s • θ, s • (w : TimeVec n)) =
      s * farTimelikePhase m θ w q := by
    rw [fullPhaseForm_apply]
    dsimp only [farTimelikePhase]; rw [energyFactor_def]
    rw [inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  dsimp only
  rw [hphase]
  ring

end ParticularFarDecay

section LocalSphereChartNearIntegral

private instance instIsFiniteMeasureUnitSphereChart (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

/-- Radial bump equal to `1` on `[0, 49/64]` and `0` outside `(-55/64, 55/64)`. -/
private noncomputable def radCapBump : ContDiffBump (0 : ℝ) :=
  ⟨49 / 64, 55 / 64, by norm_num, by norm_num⟩

/-- Smooth compactly supported radial cap factor equal to $\sqrt{1 - \|\gamma\|^2}$ for
$\|\gamma\| \le 7/8$ and $0$ for $\|\gamma\| \ge 15/16$. -/
private noncomputable def sphereRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : ℝ :=
  if ‖γ‖ < 15 / 16 then radCapBump (‖γ‖ ^ 2) * Real.sqrt (1 - ‖γ‖ ^ 2) else 0

private lemma sphereRadCap_eq_sqrt_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) :
    sphereRadCap u γ = Real.sqrt (1 - ‖γ‖ ^ 2) := by
  have hlt : ‖γ‖ < 15 / 16 := by linarith
  have hsq : ‖γ‖ ^ 2 ≤ 49 / 64 := by nlinarith [norm_nonneg γ]
  have hb1 : radCapBump (‖γ‖ ^ 2) = 1 := radCapBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    simpa [radCapBump] using hsq)
  dsimp only [sphereRadCap]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hb1, one_mul]

private lemma contDiff_sphereRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    ContDiff ℝ ∞ (sphereRadCap u) := by
  rw [contDiff_iff_contDiffAt]; intro γ₀
  by_cases hγ₀ : ‖γ₀‖ < 15 / 16
  · have hev : sphereRadCap u =ᶠ[𝓝 γ₀]
        fun γ : SphereTangent n u ↦ radCapBump (‖γ‖ ^ 2) * Real.sqrt (1 - ‖γ‖ ^ 2) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hγ₀] with γ hγ
      dsimp only [sphereRadCap]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
    have hsub : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦ 1 - ‖γ‖ ^ 2) :=
      contDiff_const.sub (contDiff_norm_sq ℝ)
    have hrad : ContDiffAt ℝ ∞ (fun γ : SphereTangent n u ↦ Real.sqrt (1 - ‖γ‖ ^ 2)) γ₀ :=
      hsub.contDiffAt.sqrt (by nlinarith [norm_nonneg γ₀])
    exact ((radCapBump.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt.mul
      hrad).congr_of_eventuallyEq hev
  · push Not at hγ₀
    have hgt : (221 / 256 : ℝ) < ‖γ₀‖ ^ 2 := by
      calc (221 / 256 : ℝ) < (15 / 16) ^ 2 := by norm_num
        _ ≤ ‖γ₀‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hγ₀ 2
    have hev : sphereRadCap u =ᶠ[𝓝 γ₀] 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hgt] with
        γ (hγ : 221 / 256 < ‖γ‖ ^ 2)
      have hle : (55 / 64 : ℝ) ≤ ‖γ‖ ^ 2 := by linarith
      have hb0 : radCapBump (‖γ‖ ^ 2) = 0 := radCapBump.zero_of_le_dist (by
        rw [Real.dist_eq, le_abs]; left; simpa [radCapBump] using hle)
      dsimp only [sphereRadCap]
      split_ifs
      · rw [hb0, zero_mul]; rfl
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hasCompactSupport_sphereRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    HasCompactSupport (sphereRadCap u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : SphereTangent n u) 1) fun γ hγ ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hnot
  push Not at hnot
  have hge : ¬ ‖γ‖ < 15 / 16 := by linarith
  exact hγ (by dsimp only [sphereRadCap]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge])

private lemma hasTemperateGrowth_sphereRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    (sphereRadCap u).HasTemperateGrowth :=
  ((hasCompactSupport_sphereRadCap u).toSchwartzMap (contDiff_sphereRadCap u)).hasTemperateGrowth

/-- Globally smooth sphere-graph map coinciding with `sphereGraph u` on `‖γ‖ ≤ 7/8`. -/
noncomputable def sphereGraphGlobal {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : TimeVec n :=
  (γ : TimeVec n) + sphereRadCap u γ • (u : TimeVec n)

lemma sphereGraphGlobal_eq_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) :
    sphereGraphGlobal u γ = sphereGraph u γ := by
  dsimp only [sphereGraphGlobal]; rw [sphereGraph_def, sphereRadCap_eq_sqrt_of_le u hγ]

private lemma norm_sphereGraphGlobal_ge {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) :
    1 / 4 ≤ ‖sphereGraphGlobal u γ‖ := by
  have horth : ⟪(γ : TimeVec n), sphereRadCap u γ • (u : TimeVec n)⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm, inner_unit_sphereTangent, mul_zero]
  have hsq : ‖sphereGraphGlobal u γ‖ ^ 2 = ‖γ‖ ^ 2 + (sphereRadCap u γ) ^ 2 := by
    dsimp only [sphereGraphGlobal]
    rw [norm_add_sq_real, horth, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, sq_abs, Submodule.norm_coe]
    ring
  by_cases hγ : ‖γ‖ ≤ 7 / 8
  · rw [sphereRadCap_eq_sqrt_of_le u hγ, Real.sq_sqrt (by nlinarith [norm_nonneg γ])] at hsq
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ ‖sphereGraphGlobal u γ‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h4
  · push Not at hγ
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ ‖sphereGraphGlobal u γ‖ ^ 2 := by
      nlinarith [sq_nonneg (sphereRadCap u γ)]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp h4

private lemma hasTemperateGrowth_sphereGraphGlobal {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    (sphereGraphGlobal u).HasTemperateGrowth := by
  have heq : sphereGraphGlobal u =
      (fun γ : SphereTangent n u ↦ (SphereTangent n u).subtypeL γ) +
        fun γ : SphereTangent n u ↦
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (u : TimeVec n)) (sphereRadCap u γ) := by
    ext γ; simp [sphereGraphGlobal]
  rw [heq]
  exact (SphereTangent n u).subtypeL.hasTemperateGrowth.add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (u : TimeVec n)).hasTemperateGrowth.comp
      (hasTemperateGrowth_sphereRadCap u))

/-- Smooth compactly supported Jacobian-cutoff product
$\chi(\gamma) (1 - \|\gamma\|^2)^{-1/2}$ on $(\mathbb{R} u)^\perp$. -/
@[expose] noncomputable def chartJacobianCut {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (χ : SphereTangent n u → ℝ) (γ : SphereTangent n u) : ℝ :=
  if ‖γ‖ < 15 / 16 then χ γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) else 0

lemma chartJacobianCut_def {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (χ : SphereTangent n u → ℝ) (γ : SphereTangent n u) :
    chartJacobianCut u χ γ =
      if ‖γ‖ < 15 / 16 then χ γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) else 0 := rfl

lemma chartJacobianCut_eq_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (χ : SphereTangent n u → ℝ) {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) :
    chartJacobianCut u χ γ = χ γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
  have hlt : ‖γ‖ < 15 / 16 := by linarith
  dsimp only [chartJacobianCut]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

lemma contDiff_chartJacobianCut {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    ContDiff ℝ ∞ (chartJacobianCut u χ) := by
  rw [contDiff_iff_contDiffAt]; intro γ₀
  by_cases hγ₀ : ‖γ₀‖ < 15 / 16
  · have hev : chartJacobianCut u χ =ᶠ[𝓝 γ₀]
        fun γ : SphereTangent n u ↦ χ γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hγ₀] with γ hγ
      dsimp only [chartJacobianCut]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
    have hsub : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦ 1 - ‖γ‖ ^ 2) :=
      contDiff_const.sub (contDiff_norm_sq ℝ)
    have hrpow : ContDiffAt ℝ ∞
        (fun γ : SphereTangent n u ↦ (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ)) γ₀ :=
      hsub.contDiffAt.rpow_const_of_ne (by nlinarith [norm_nonneg γ₀])
    exact (hχ_cd.contDiffAt.mul hrpow).congr_of_eventuallyEq hev
  · push Not at hγ₀
    have hev : chartJacobianCut u χ =ᶠ[𝓝 γ₀] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (by linarith : (7 / 8 : ℝ) < ‖γ₀‖)] with γ (hγ : 7 / 8 < ‖γ‖)
      have hnot_mem : γ ∉ tsupport χ := fun hm ↦ by
        have hb := hχ_supp hm; rw [mem_ball_zero_iff] at hb; linarith
      have hχ0 : χ γ = 0 := image_eq_zero_of_notMem_tsupport hnot_mem
      dsimp only [chartJacobianCut]; split_ifs <;> simp [hχ0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma hasCompactSupport_chartJacobianCut {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ}
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    HasCompactSupport (chartJacobianCut u χ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : SphereTangent n u) 1) fun γ hγ ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hnot
  push Not at hnot
  have hnot_mem : γ ∉ tsupport χ := fun hm ↦ by
    have hb := hχ_supp hm; rw [mem_ball_zero_iff] at hb; linarith
  exact hγ (by simp [chartJacobianCut, image_eq_zero_of_notMem_tsupport hnot_mem])

lemma tsupport_chartJacobianCut_subset {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (χ : SphereTangent n u → ℝ) :
    tsupport (chartJacobianCut u χ) ⊆ tsupport χ := by
  refine closure_minimal (fun γ hγ ↦ subset_tsupport χ fun hχ0 ↦ hγ ?_) isClosed_closure
  dsimp only [chartJacobianCut]; split_ifs <;> simp [hχ0]

/-- Smooth phase function on `WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ` coinciding with
`pvChartPhaseLp m θ w u` for `‖γ‖ ≤ 7/8` and `|y| ≤ 1/4`. -/
@[expose] noncomputable def nearChartPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) : ℝ :=
  ⟪θ, q.1.ofLp.1⟫_ℝ -
    ⟪(w : TimeVec n), sphereGraphGlobal u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
      energyFactor m q.1.ofLp.1

lemma nearChartPhaseLp_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    nearChartPhaseLp m θ w u q =
      ⟪θ, q.1.ofLp.1⟫_ℝ -
        ⟪(w : TimeVec n), sphereGraphGlobal u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
          energyFactor m q.1.ofLp.1 := rfl

lemma nearChartPhaseLp_eq_of_le {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ} (hγ : ‖q.1.ofLp.2‖ ≤ 7 / 8) :
    nearChartPhaseLp m θ w u q =
      ⟪θ, q.1.ofLp.1⟫_ℝ -
        ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
          energyFactor m q.1.ofLp.1 := by
  dsimp only [nearChartPhaseLp]; rw [sphereGraphGlobal_eq_of_le u hγ]

lemma nearChartPhaseLp_eq_pvChartPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ}
    (hγ : ‖q.1.ofLp.2‖ ≤ 7 / 8) (hy : |q.2| ≤ 1 / 4) :
    nearChartPhaseLp m θ w u q = pvChartPhaseLp m θ w u q := by
  dsimp only [nearChartPhaseLp]; rw [pvChartPhaseLp_def, pvChartPhase_def, energyFactor_def]
  rw [sphereGraphGlobal_eq_of_le u hγ, radialBridge_eq_one_sub_of_abs_le hy]

lemma hasPolyDerivativeBound_nearChartPhaseLp {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1) :
    HasPolyDerivativeBound (nearChartPhaseLp m θ w u) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L : E' →L[ℝ] SpaceVec d × SphereTangent n u :=
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
  have h1 : (fun q : E' × ℝ ↦ ⟪θ, q.1.ofLp.1⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ θ).comp ((ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
      (L.comp (ContinuousLinearMap.fst ℝ E' ℝ)))).hasTemperateGrowth
  have h2 : (fun q : E' × ℝ ↦
      ⟪(w : TimeVec n), sphereGraphGlobal u q.1.ofLp.2⟫_ℝ).HasTemperateGrowth :=
    (innerSL ℝ (w : TimeVec n)).hasTemperateGrowth.comp
      ((hasTemperateGrowth_sphereGraphGlobal u).comp
        ((ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u)).comp
          (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))).hasTemperateGrowth)
  have h3 : (fun q : E' × ℝ ↦ radialBridge q.2).HasTemperateGrowth :=
    hasTemperateGrowth_radialBridge.comp (ContinuousLinearMap.snd ℝ E' ℝ).hasTemperateGrowth
  have h4 : (fun q : E' × ℝ ↦ energyFactor m q.1.ofLp.1).HasTemperateGrowth :=
    (hasTemperateGrowth_energyFactor hm).comp
      ((ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
        (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))).hasTemperateGrowth
  have heq : nearChartPhaseLp m θ w u =
      (fun q : E' × ℝ ↦ ⟪θ, q.1.ofLp.1⟫_ℝ) -
        ((fun q : E' × ℝ ↦ ⟪(w : TimeVec n), sphereGraphGlobal u q.1.ofLp.2⟫_ℝ) *
          (fun q : E' × ℝ ↦ radialBridge q.2) *
          (fun q : E' × ℝ ↦ energyFactor m q.1.ofLp.1)) := by
    ext q; dsimp only [nearChartPhaseLp]; simp only [Pi.sub_apply, Pi.mul_apply]
  rw [heq]
  exact hasPolyDerivativeBound_of_hasTemperateGrowth (h1.sub ((h2.mul h3).mul h4))

/-- Product of `paperFourierTransformSchwartz f` on `SpacetimeVec d n` and
`chartJacobianCut u χ` on `SphereTangent n u`, packaged as a Schwartz map on
`SpacetimeVec d n × SphereTangent n u`. -/
private noncomputable def fHatCutSchwartz {d n : ℕ} (f : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    𝓢(SpacetimeVec d n × SphereTangent n u, ℂ) :=
  let fHat := paperFourierTransformSchwartz f
  let cS : 𝓢(SphereTangent n u, ℝ) :=
    (hasCompactSupport_chartJacobianCut u hχ_supp).toSchwartzMap
      (contDiff_chartJacobianCut u hχ_cd hχ_supp)
  let p₁ : SpacetimeVec d n × SphereTangent n u →L[ℝ] SpacetimeVec d n :=
    ContinuousLinearMap.fst ℝ (SpacetimeVec d n) (SphereTangent n u)
  let p₂ : SpacetimeVec d n × SphereTangent n u →L[ℝ] SphereTangent n u :=
    ContinuousLinearMap.snd ℝ (SpacetimeVec d n) (SphereTangent n u)
  let cC : SphereTangent n u → ℂ := fun γ ↦ ((cS γ : ℝ) : ℂ)
  let F : SpacetimeVec d n × SphereTangent n u → ℂ := fun z ↦ fHat (p₁ z) * cC (p₂ z)
  have hcC_cd : ContDiff ℝ ∞ cC := Complex.ofRealCLM.contDiff.comp (cS.smooth ⊤)
  have hF_cd : ContDiff ℝ ∞ F :=
    ((fHat.smooth ⊤).comp p₁.contDiff).mul (hcC_cd.comp p₂.contDiff)
  { toFun := F
    smooth' := hF_cd
    decay' := fun k m' ↦ by
      choose C₀' hC₀' using fun i ↦ fHat.decay' 0 i
      choose Ck' hCk' using fun i ↦ fHat.decay' k i
      choose D' hD' using fun j ↦ cS.decay' 0 j
      let C₀ : ℕ → ℝ := fun i ↦ max (C₀' i) 0
      let Ck : ℕ → ℝ := fun i ↦ max (Ck' i) 0
      let D : ℕ → ℝ := fun j ↦ max (D' j) 0
      let B : ℝ := ∑ i ∈ Finset.range (m' + 1),
        ((m'.choose i : ℝ) * (2 ^ k * (C₀ i + Ck i) * ‖p₁‖ ^ i)) *
          (‖Complex.ofRealCLM‖ * D (m' - i) * ‖p₂‖ ^ (m' - i))
      refine ⟨max B 0, fun z ↦ ?_⟩
      by_cases hz : 1 < ‖z.2‖
      · have hev : F =ᶠ[𝓝 z] 0 := by
          have hopen : IsOpen {w : SpacetimeVec d n × SphereTangent n u | 1 < ‖w.2‖} :=
            isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
          filter_upwards [hopen.mem_nhds hz] with w (hw : 1 < ‖w.2‖)
          have hnot : w.2 ∉ tsupport χ := fun hm' ↦ by
            have hb := hχ_supp hm'; rw [mem_ball_zero_iff] at hb; linarith
          have hχ0 : χ w.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
          have hc0 : chartJacobianCut u χ w.2 = 0 := by
            dsimp only [chartJacobianCut]; split_ifs <;> simp [hχ0]
          have hcs0 : cS w.2 = 0 := by
            change chartJacobianCut u χ w.2 = 0; exact hc0
          simp [F, cC, hcs0, p₂]
        have hfd0 : iteratedFDeriv ℝ m' F z = 0 := by
          rw [(hev.iteratedFDeriv ℝ m').eq_of_nhds]; simp
        rw [hfd0, norm_zero, mul_zero]
        exact le_max_right B 0
      · push Not at hz
        have hzk : ‖z‖ ^ k ≤ 2 ^ k * (1 + ‖z.1‖ ^ k) := by
          have hz_le : ‖z‖ ≤ 2 * max 1 ‖z.1‖ := by
            rw [Prod.norm_def, max_le_iff]
            exact ⟨by linarith [le_max_left (1 : ℝ) ‖z.1‖, le_max_right (1 : ℝ) ‖z.1‖],
              by linarith [le_max_left (1 : ℝ) ‖z.1‖]⟩
          have hmax_le : (max (1 : ℝ) ‖z.1‖) ^ k ≤ 1 + ‖z.1‖ ^ k := by
            rcases le_total (1 : ℝ) ‖z.1‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z.1) k]
          calc ‖z‖ ^ k ≤ (2 * max 1 ‖z.1‖) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz_le k
            _ = 2 ^ k * (max 1 ‖z.1‖) ^ k := mul_pow _ _ _
            _ ≤ 2 ^ k * (1 + ‖z.1‖ ^ k) := by gcongr
        have hmul := norm_iteratedFDeriv_mul_le ((fHat.smooth ⊤).comp p₁.contDiff)
          (hcC_cd.comp p₂.contDiff) z (n := m') (by simp)
        calc ‖z‖ ^ k * ‖iteratedFDeriv ℝ m' F z‖
            ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (m' + 1),
                (m'.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fHat ∘ p₁) z‖ *
                  ‖iteratedFDeriv ℝ (m' - i) (cC ∘ p₂) z‖ := by
              gcongr; exact hmul
          _ = ∑ i ∈ Finset.range (m' + 1),
                (m'.choose i : ℝ) * (‖z‖ ^ k * ‖iteratedFDeriv ℝ i (fHat ∘ p₁) z‖) *
                  ‖iteratedFDeriv ℝ (m' - i) (cC ∘ p₂) z‖ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ ≤ B := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := p₁.norm_iteratedFDeriv_comp_right_le (fHat.smooth ⊤) z (i := i) (by simp)
              have h2 := p₂.norm_iteratedFDeriv_comp_right_le hcC_cd z (i := m' - i) (by simp)
              have h3 : ‖iteratedFDeriv ℝ (m' - i) cC z.2‖ ≤
                  ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ (m' - i) cS z.2‖ := by
                have hc : cC = Complex.ofRealCLM ∘ cS := rfl
                rw [hc]
                exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
                  ((cS.smooth ⊤).contDiffAt) (by simp)
              have hf0 : ‖iteratedFDeriv ℝ i fHat z.1‖ ≤ C₀ i := by
                have h := hC₀' i z.1
                simp only [pow_zero, one_mul] at h
                exact h.trans (le_max_left (C₀' i) (0 : ℝ))
              have hfk : ‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i fHat z.1‖ ≤ Ck i :=
                (hCk' i z.1).trans (le_max_left (Ck' i) (0 : ℝ))
              have hcs : ‖iteratedFDeriv ℝ (m' - i) cS z.2‖ ≤ D (m' - i) := by
                have h := hD' (m' - i) z.2
                simp only [pow_zero, one_mul] at h
                exact h.trans (le_max_left (D' (m' - i)) (0 : ℝ))
              have hA_le : ‖z‖ ^ k * ‖iteratedFDeriv ℝ i (fHat ∘ p₁) z‖ ≤
                  2 ^ k * (C₀ i + Ck i) * ‖p₁‖ ^ i := by
                have hsum_f : (1 + ‖z.1‖ ^ k) * ‖iteratedFDeriv ℝ i fHat z.1‖ ≤
                    C₀ i + Ck i := by
                  rw [add_mul, one_mul]; exact add_le_add hf0 hfk
                calc ‖z‖ ^ k * ‖iteratedFDeriv ℝ i (fHat ∘ p₁) z‖
                    ≤ (2 ^ k * (1 + ‖z.1‖ ^ k)) * (‖iteratedFDeriv ℝ i fHat z.1‖ * ‖p₁‖ ^ i) :=
                      mul_le_mul hzk h1 (norm_nonneg _) (by positivity)
                  _ = 2 ^ k * ((1 + ‖z.1‖ ^ k) * ‖iteratedFDeriv ℝ i fHat z.1‖) * ‖p₁‖ ^ i := by
                      ring
                  _ ≤ 2 ^ k * (C₀ i + Ck i) * ‖p₁‖ ^ i := by
                      have hC₀_nn : 0 ≤ C₀ i := le_max_right _ _
                      have hCk_nn : 0 ≤ Ck i := le_max_right _ _
                      gcongr
              have hB_le : ‖iteratedFDeriv ℝ (m' - i) (cC ∘ p₂) z‖ ≤
                  ‖Complex.ofRealCLM‖ * D (m' - i) * ‖p₂‖ ^ (m' - i) := by
                calc ‖iteratedFDeriv ℝ (m' - i) (cC ∘ p₂) z‖
                    ≤ ‖iteratedFDeriv ℝ (m' - i) cC z.2‖ * ‖p₂‖ ^ (m' - i) := h2
                  _ ≤ (‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ (m' - i) cS z.2‖) *
                        ‖p₂‖ ^ (m' - i) := by gcongr
                  _ ≤ (‖Complex.ofRealCLM‖ * D (m' - i)) * ‖p₂‖ ^ (m' - i) := by gcongr
              have hA_nn : 0 ≤ 2 ^ k * (C₀ i + Ck i) * ‖p₁‖ ^ i := by
                have := le_max_right (C₀' i) (0 : ℝ)
                have := le_max_right (Ck' i) (0 : ℝ)
                positivity
              have hB_nn : 0 ≤ ‖Complex.ofRealCLM‖ * D (m' - i) * ‖p₂‖ ^ (m' - i) := by
                have := le_max_right (D' (m' - i)) (0 : ℝ)
                positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg _)) hB_le
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA_nn)
          _ ≤ max B 0 := le_max_left B 0 }

private lemma fHatCutSchwartz_apply {d n : ℕ} (f : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (z : SpacetimeVec d n × SphereTangent n u) :
    fHatCutSchwartz f u hχ_cd hχ_supp z =
      paperFourierTransform f z.1 * ((chartJacobianCut u χ z.2 : ℝ) : ℂ) := by
  have h0 : fHatCutSchwartz f u hχ_cd hχ_supp z =
      paperFourierTransformSchwartz f z.1 * ((chartJacobianCut u χ z.2 : ℝ) : ℂ) := rfl
  rw [h0, paperFourierTransformSchwartz_apply]

private noncomputable def nearChartMult {d n : ℕ} (m : ℝ) (u : sphere (0 : TimeVec n) 1)
    (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) : ℂ :=
  (((‖q.1.ofLp.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
    ((nearFactor q.2 : ℝ) : ℂ) *
    ((radialBridge q.2 ^ (n - 1) : ℝ) : ℂ)

private lemma hasTemperateGrowth_nearChartMult {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (u : sphere (0 : TimeVec n) 1) :
    (nearChartMult (d := d) (n := n) m u).HasTemperateGrowth := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L : E' →L[ℝ] SpaceVec d × SphereTangent n u :=
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
  let pξ : E' × ℝ →L[ℝ] SpaceVec d :=
    (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
      (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))
  let py : E' × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E' ℝ
  have hpow : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hm1 : (fun q : E' × ℝ ↦
      (((‖q.1.ofLp.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))).HasTemperateGrowth := by
    have heq : (fun q : E' × ℝ ↦
        (((‖q.1.ofLp.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
        fun q : E' × ℝ ↦
          (((‖q.1.ofLp.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((((n : ℝ) / 2) - 1 : ℝ) : ℂ)) := by
      ext q; rw [hpow]
    rw [heq]
    exact (hasTemperateGrowth_energyFactor_cpow hm (((n : ℝ) / 2) - 1)).comp
      pξ.hasTemperateGrowth
  have hm3 : (fun q : E' × ℝ ↦ ((nearFactor q.2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasTemperateGrowth_nearFactor.comp py.hasTemperateGrowth)
  have hm4 : (fun q : E' × ℝ ↦ ((radialBridge q.2 ^ (n - 1) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((hasTemperateGrowth_radialBridge.pow (n - 1)).comp py.hasTemperateGrowth)
  exact (hm1.mul hm3).mul hm4

/-- Schwartz-space amplitude on `WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ` for the local
spherical chart cutoff `χ`. -/
noncomputable def nearChartAmpSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    𝓢(WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ, ℂ) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L : E' →L[ℝ] SpaceVec d × SphereTangent n u :=
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
  let pξ : E' × ℝ →L[ℝ] SpaceVec d :=
    (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
      (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))
  let pγ : E' × ℝ →L[ℝ] SphereTangent n u :=
    (ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u)).comp
      (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))
  let py : E' × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E' ℝ
  let g_aug : E' × ℝ → SpacetimeVec d n × SphereTangent n u :=
    fun q ↦
      ((q.1.ofLp.1, (radialBridge q.2 * energyFactor m q.1.ofLp.1) •
        sphereGraphGlobal u q.1.ofLp.2), q.1.ofLp.2)
  have hg_eq : g_aug =
      (fun q : E' × ℝ ↦
        (ContinuousLinearMap.inl ℝ (SpacetimeVec d n) (SphereTangent n u)).comp
          (ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)) (pξ q)) +
      ((fun q : E' × ℝ ↦
        (ContinuousLinearMap.inl ℝ (SpacetimeVec d n) (SphereTangent n u)).comp
          (ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n))
          ((radialBridge (py q) * energyFactor m (pξ q)) • sphereGraphGlobal u (pγ q))) +
       fun q : E' × ℝ ↦
        ContinuousLinearMap.inr ℝ (SpacetimeVec d n) (SphereTangent n u) (pγ q)) := by
    funext q
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [g_aug, pξ, pγ, py, L] <;> rfl
  have hg_tg : g_aug.HasTemperateGrowth := by
    rw [hg_eq]
    have h1 := ((ContinuousLinearMap.inl ℝ (SpacetimeVec d n) (SphereTangent n u)).comp
      (ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n))).hasTemperateGrowth.comp
      pξ.hasTemperateGrowth
    have hsc :
        (fun q : E' × ℝ ↦ radialBridge (py q) * energyFactor m (pξ q)).HasTemperateGrowth :=
      (hasTemperateGrowth_radialBridge.comp py.hasTemperateGrowth).mul
        ((hasTemperateGrowth_energyFactor hm).comp pξ.hasTemperateGrowth)
    have hvec : (fun q : E' × ℝ ↦ sphereGraphGlobal u (pγ q)).HasTemperateGrowth :=
      (hasTemperateGrowth_sphereGraphGlobal u).comp pγ.hasTemperateGrowth
    have h2 := ((ContinuousLinearMap.inl ℝ (SpacetimeVec d n) (SphereTangent n u)).comp
      (ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n))).hasTemperateGrowth.comp
      (hsc.smul hvec)
    have h3 :=
      (ContinuousLinearMap.inr ℝ (SpacetimeVec d n) (SphereTangent n u)).hasTemperateGrowth.comp
        pγ.hasTemperateGrowth
    exact h1.add (h2.add h3)
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ q : E' × ℝ, ‖q‖ ≤ C * (1 + ‖g_aug q‖) ^ k := by
    refine ⟨1, 2 + (m * (1 / 4))⁻¹, fun q ↦ ?_⟩
    rw [pow_one, Prod.norm_def, max_le_iff]
    have hξ_le : ‖q.1.ofLp.1‖ ≤ ‖g_aug q‖ :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hγ_le : ‖q.1.ofLp.2‖ ≤ ‖g_aug q‖ := le_max_right _ _
    have hm_le : m ≤ energyFactor m q.1.ofLp.1 :=
      Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖q.1.ofLp.1‖])
    have hsg_le : 1 / 4 ≤ ‖sphereGraphGlobal u q.1.ofLp.2‖ :=
      norm_sphereGraphGlobal_ge u q.1.ofLp.2
    have hrb_le : |radialBridge q.2| ≤ (m * (1 / 4))⁻¹ * ‖g_aug q‖ := by
      have hc_pos : 0 < m * (1 / 4) := by positivity
      have he_nn : 0 ≤ energyFactor m q.1.ofLp.1 := (energyFactor_pos hm q.1.ofLp.1).le
      have hstep : (m * (1 / 4)) * |radialBridge q.2| ≤ ‖g_aug q‖ := by
        calc (m * (1 / 4)) * |radialBridge q.2|
            ≤ (energyFactor m q.1.ofLp.1 * ‖sphereGraphGlobal u q.1.ofLp.2‖) *
                |radialBridge q.2| :=
              mul_le_mul (mul_le_mul hm_le hsg_le (by norm_num) he_nn) le_rfl (abs_nonneg _)
                (by positivity)
          _ = ‖(radialBridge q.2 * energyFactor m q.1.ofLp.1) •
                sphereGraphGlobal u q.1.ofLp.2‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_pos (energyFactor_pos hm q.1.ofLp.1)]
              ring
          _ ≤ ‖(g_aug q).1‖ := le_max_right _ _
          _ ≤ ‖g_aug q‖ := le_max_left _ _
      rw [inv_mul_eq_div, le_div_iff₀' hc_pos]; exact hstep
    have hq1_le : ‖q.1‖ ≤ 2 * ‖g_aug q‖ := by
      have hsq : ‖q.1‖ ^ 2 = ‖q.1.ofLp.1‖ ^ 2 + ‖q.1.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 q.1
      have h4 : ‖q.1‖ ^ 2 ≤ (2 * ‖g_aug q‖) ^ 2 := by
        nlinarith [norm_nonneg q.1, norm_nonneg q.1.ofLp.1, norm_nonneg q.1.ofLp.2,
          norm_nonneg (g_aug q)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
    have hq2_le : ‖q.2‖ ≤ 1 / 2 + (m * (1 / 4))⁻¹ * ‖g_aug q‖ := by
      rw [Real.norm_eq_abs]; linarith [abs_le_half_add_abs_radialBridge q.2]
    exact ⟨by nlinarith [norm_nonneg (g_aug q), inv_pos.mpr (show 0 < m * (1 / 4) by positivity)],
      by nlinarith [norm_nonneg (g_aug q), inv_pos.mpr (show 0 < m * (1 / 4) by positivity)]⟩
  exact SchwartzMap.smulLeftCLM ℂ (nearChartMult m u)
    ((fHatCutSchwartz f u hχ_cd hχ_supp).compCLM ℂ hg_tg hg_up)

lemma nearChartAmpSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    nearChartAmpSchwartz hm f u hχ_cd hχ_supp q =
      ((chartJacobianCut u χ q.1.ofLp.2 : ℝ) : ℂ) *
        (((‖q.1.ofLp.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f
          (q.1.ofLp.1, (radialBridge q.2 * energyFactor m q.1.ofLp.1) •
            sphereGraphGlobal u q.1.ofLp.2) *
        ((nearFactor q.2 : ℝ) : ℂ) * ((radialBridge q.2 ^ (n - 1) : ℝ) : ℂ) := by
  unfold nearChartAmpSchwartz
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_nearChartMult hm u),
    SchwartzMap.compCLM_apply]
  dsimp only [Function.comp_apply, nearChartMult]
  rw [fHatCutSchwartz_apply, smul_eq_mul]
  ring

lemma tsupport_nearChartAmpSchwartz_subset {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    tsupport (nearChartAmpSchwartz hm f u hχ_cd hχ_supp :
      WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ → ℂ) ⊆
      {q | q.1.ofLp.2 ∈ tsupport χ ∧ |q.2| ≤ 1 / 8} := by
  have hcl : IsClosed {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ |
      q.1.ofLp.2 ∈ tsupport χ ∧ |q.2| ≤ 1 / 8} :=
    (isClosed_closure.preimage (by fun_prop)).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  refine closure_minimal (fun q hq ↦ ?_) hcl
  rw [Function.mem_support, nearChartAmpSchwartz_apply hm] at hq
  refine ⟨tsupport_chartJacobianCut_subset u χ (subset_tsupport _ fun h0 ↦ ?_), ?_⟩
  · simp only [h0, Complex.ofReal_zero, zero_mul, ne_eq, not_true_eq_false] at hq
  · by_contra hnot
    rw [not_le] at hnot
    have hnf0 : nearFactor q.2 = 0 := nearFactor_eq_zero_of_abs_ge hnot.le
    exact hq (by simp [hnf0])

/-- Continuity of `sphereGraphPt u` on the open unit ball `ball 0 1`. -/
lemma continuousOn_sphereGraphPt {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    ContinuousOn (sphereGraphPt u) (ball (0 : SphereTangent n u) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  exact (continuousOn_iff_continuous_domRestrict.mp (contDiffOn_sphereGraph u).continuousOn).congr
    fun γ ↦ (sphereGraphPt_coe_of_le u (mem_ball_zero_iff.mp γ.2).le).symm

/-- Local chart Cauchy principal-value oscillatory integral on
`WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ`. -/
@[expose] noncomputable def nearChartPrincipalValue {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) (s : ℝ) : ℂ :=
  pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
    nearChartAmpSchwartz hm f u hχ_cd hχ_supp q *
      Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ)))

lemma nearChartPrincipalValue_def {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) (s : ℝ) :
    nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s =
      pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
        nearChartAmpSchwartz hm f u hχ_cd hχ_supp q *
          Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ))) := rfl

/-- Equality between a local spherical chart integral of `pvIntegral (nearKernelSchwartz ...)` and
`nearChartPrincipalValue`. -/
lemma integral_sphere_chart_pv_eq {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) (s : ℝ) :
    ∫ γ : SphereTangent n u,
      ((chartJacobianCut u χ γ : ℝ) : ℂ) *
        pvIntegral (nearKernelSchwartz hm f (s • θ, s • (w : TimeVec n))
          (sphereGraphPt u γ)) =
      nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s := by
  let p : SpacetimeVec d n := (s • θ, s • (w : TimeVec n))
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let A : 𝓢(E' × ℝ, ℂ) := nearChartAmpSchwartz hm f u hχ_cd hχ_supp
  let Φ : E' × ℝ → ℝ := nearChartPhaseLp m θ w u
  have hΦ : HasPolyDerivativeBound Φ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  let F_s : 𝓢(E' × ℝ, ℂ) := cexpPhaseMulSchwartz hΦ s A
  have hF_s_apply : ∀ q : E' × ℝ,
      F_s q = A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) := fun q ↦ by
    change Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) * A q = _
    ring
  have htrunc_eq : ∀ ε : ℝ, 0 < ε →
      (∫ γ : SphereTangent n u,
        ((chartJacobianCut u χ γ : ℝ) : ℂ) *
          pvTruncated (nearKernelSchwartz hm f p (sphereGraphPt u γ)) ε) =
      pvTruncated F_s ε := by
    intro ε hε
    let L : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
      WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
    let e_all : (E' × ℝ) ≃ᵐ ((SpaceVec d × SphereTangent n u) × ℝ) :=
      L.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    have hmp_all : MeasurePreserving e_all volume volume :=
      (WithLp.volume_preserving_ofLp (SpaceVec d) (SphereTangent n u)).prod
        (MeasurePreserving.id volume)
    let e_swap : ((SpaceVec d × SphereTangent n u) × ℝ) ≃ᵐ
        (SphereTangent n u × (SpaceVec d × ℝ)) :=
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc
    have hmp_swap : MeasurePreserving e_swap
        ((volume.prod volume).prod volume)
        (volume.prod (volume.prod volume)) :=
      (((Measure.measurePreserving_swap (μ := (volume : Measure (SpaceVec d)))
        (ν := (volume : Measure (SphereTangent n u)))).prod
        (MeasurePreserving.id volume)).trans
        (MeasureTheory.measurePreserving_prodAssoc volume volume volume))
    let h_ind : E' × ℝ → ℂ :=
      {q : E' × ℝ | ε < |q.2|}.indicator (fun q ↦ ((q.2 : ℂ))⁻¹ * F_s q)
    have hmeas_set : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have hint_h : Integrable h_ind volume :=
      MeasureTheory.IntegrableOn.integrable_indicator
        ((schwartz_integrable_prod F_s).integrableOn.bdd_mul (c := ε⁻¹)
          (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem hmeas_set] with q hq
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε hq.le))
        hmeas_set
    have hpt : ∀ r : SphereTangent n u × (SpaceVec d × ℝ),
        h_ind (e_all.symm (e_swap.symm r)) =
          {r' : SphereTangent n u × (SpaceVec d × ℝ) | ε < |r'.2.2|}.indicator
            (fun r' ↦ ((chartJacobianCut u χ r'.1 : ℝ) : ℂ) *
              (((r'.2.2 : ℂ))⁻¹ * nearKernelSchwartz hm f p (sphereGraphPt u r'.1) r'.2)) r := by
      rintro ⟨γ, ⟨ξ, y⟩⟩
      have heq : e_all.symm (e_swap.symm (γ, (ξ, y))) = (WithLp.toLp 2 (ξ, γ), y) := rfl
      dsimp only [h_ind, indicator_apply, mem_ofPred_eq]
      rw [heq]
      by_cases hy : ε < |y|
      · rw [indicator_of_mem hy, indicator_of_mem hy, hF_s_apply,
          nearKernelSchwartz_apply_explicit hm, nearPhaseForm_apply]
        dsimp only [A, Φ]
        by_cases hγ : ‖γ‖ ≤ 7 / 8
        · have hsg_pt : (sphereGraphPt u γ : TimeVec n) = sphereGraph u γ :=
            sphereGraphPt_coe_of_le u (by linarith : ‖γ‖ ≤ 1)
          have hsg_gl : sphereGraphGlobal u γ = sphereGraph u γ :=
            sphereGraphGlobal_eq_of_le u hγ
          rw [nearChartAmpSchwartz_apply hm]
          dsimp only
          rw [hsg_pt, hsg_gl]
          have hph : s * nearChartPhaseLp m θ w u (WithLp.toLp 2 (ξ, γ), y) =
              ⟪p.1, ξ⟫_ℝ - ⟪p.2, sphereGraph u γ⟫_ℝ * radialBridge y * energyFactor m ξ := by
            rw [nearChartPhaseLp_def]
            dsimp only [p]
            rw [hsg_gl, inner_smul_left, inner_smul_left]
            simp only [starRingEnd_apply, star_trivial]
            ring
          rw [hph]
          ring
        · push Not at hγ
          have hnot_mem : γ ∉ tsupport χ := fun hm' ↦ by
            have hb := hχ_supp hm'; rw [mem_ball_zero_iff] at hb; linarith
          have hχ0 : χ γ = 0 := image_eq_zero_of_notMem_tsupport hnot_mem
          have hc0 : chartJacobianCut u χ γ = 0 := by
            rw [chartJacobianCut_def]; split_ifs <;> simp [hχ0]
          rw [nearChartAmpSchwartz_apply hm]
          simp [hc0]
      · simp [hy]
    rw [pvTruncated_def]
    rw [← integral_indicator hmeas_set]
    change _ = ∫ q : E' × ℝ, h_ind q
    rw [← hmp_all.symm.integral_comp e_all.symm.measurableEmbedding h_ind]
    have hvol2 : (volume : Measure ((SpaceVec d × SphereTangent n u) × ℝ)) =
        (volume.prod volume).prod volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    rw [hvol2, ← hmp_swap.symm.integral_comp e_swap.symm.measurableEmbedding
      (fun w ↦ h_ind (e_all.symm w))]
    have hint_sw : Integrable (fun r : SphereTangent n u × (SpaceVec d × ℝ) ↦
        h_ind (e_all.symm (e_swap.symm r))) (volume.prod (volume.prod volume)) := by
      have h1 := (hmp_all.symm.integrable_comp_emb e_all.symm.measurableEmbedding).mpr hint_h
      rw [hvol2] at h1
      exact (hmp_swap.symm.integrable_comp_emb e_swap.symm.measurableEmbedding).mpr h1
    rw [integral_prod _ hint_sw]
    refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
    dsimp only
    have hmeas_y : MeasurableSet {w : SpaceVec d × ℝ | ε < |w.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    rw [pvTruncated_def, ← integral_indicator hmeas_y, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hpt (γ, w)]
    by_cases hw : ε < |w.2|
    · rw [indicator_of_mem hw, indicator_of_mem hw]
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]
  obtain ⟨C₀, _, hC₀⟩ := schwartzFunctional_nearKernelDeriv_le hm f 0 (d + 3)
  let G : sphere (0 : TimeVec n) 1 → 𝓢(SpaceVec d × ℝ, ℂ) := nearKernelSchwartz hm f p
  have hsf_unif : ∀ σ : sphere (0 : TimeVec n) 1,
      schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3) (G σ) ≤ C₀ * (1 + ‖p‖) := by
    intro σ
    have h1 := hC₀ p Fin.elim0 σ
    simp only [Fin.prod_univ_zero, mul_one] at h1
    have h0 : nearKernelDerivSchwartz hm f σ 0 p Fin.elim0 = G σ := by
      ext x; rw [← iteratedFDeriv_nearKernelSchwartz hm]; simp [G]
    rw [h0] at h1
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using h1
  let C_pv : ℝ := (2 * ∫ x' : SpaceVec d,
      (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) +
    (∫ x' : SpaceVec d, (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) *
      (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))
  have hC_pv_nn : 0 ≤ C_pv := by
    dsimp only [C_pv]
    have hi1 : 0 ≤ ∫ x' : SpaceVec d,
        (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) :=
      integral_nonneg fun _ ↦ by positivity
    have hi2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    positivity
  have hJ_cont : Continuous (chartJacobianCut u χ) :=
    (contDiff_chartJacobianCut u hχ_cd hχ_supp).continuous
  have hJ_supp : HasCompactSupport (chartJacobianCut u χ) :=
    hasCompactSupport_chartJacobianCut u hχ_supp
  obtain ⟨C_J, hC_J⟩ := hJ_cont.norm.bddAbove_range_of_hasCompactSupport hJ_supp.norm
  let dom : SphereTangent n u → ℝ :=
    (closedBall (0 : SphereTangent n u) 1).indicator
      (fun _ ↦ max C_J 0 * (C_pv * (C₀ * (1 + ‖p‖))))
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hcont_trunc : ∀ {ε : ℝ}, 0 < ε →
      Continuous (fun γ : SphereTangent n u ↦
        ((chartJacobianCut u χ γ : ℝ) : ℂ) *
          pvTruncated (G (sphereGraphPt u γ)) ε) := by
    intro ε hε
    have hCJ_nn : 0 ≤ max C_J 0 := le_max_right _ _
    let dom_w : SpaceVec d × ℝ → ℝ := fun w ↦
      (max C_J 0 * ε⁻¹ * (C₀ * (1 + ‖p‖))) *
        ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
          (1 + ‖w.2‖) ^ (-2 : ℝ))
    have h1d : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    have hdom_w : Integrable dom_w volume :=
      (((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod h1d).const_mul _)
    have hmeas_w : MeasurableSet {w : SpaceVec d × ℝ | ε < |w.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have heq_w : (fun γ : SphereTangent n u ↦
        ((chartJacobianCut u χ γ : ℝ) : ℂ) * pvTruncated (G (sphereGraphPt u γ)) ε) =
        fun γ : SphereTangent n u ↦
          ∫ w : SpaceVec d × ℝ,
            {q : SpaceVec d × ℝ | ε < |q.2|}.indicator
              (fun q ↦ ((chartJacobianCut u χ γ : ℝ) : ℂ) *
                (((q.2 : ℂ))⁻¹ * G (sphereGraphPt u γ) q)) w := by
      ext γ
      rw [pvTruncated_def, ← integral_const_mul, integral_indicator hmeas_w]
    rw [heq_w]
    refine continuous_of_dominated (bound := dom_w)
      (fun γ ↦ (aestronglyMeasurable_const.mul
        (((Complex.continuous_ofReal.comp
          continuous_snd).measurable.inv.aestronglyMeasurable).mul
          (G (sphereGraphPt u γ)).continuous.aestronglyMeasurable)).indicator hmeas_w)
      (fun γ ↦ ae_of_all _ fun w ↦ ?_)
      hdom_w
      (ae_of_all _ fun w ↦ ?_)
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs]
        have hJ_le : |chartJacobianCut u χ γ| ≤ max C_J 0 :=
          (hC_J ⟨γ, rfl⟩).trans (le_max_left _ _)
        have hinv : |w.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw.le
        have hsf0 : schwartzFunctional 0 (d + 3) (G (sphereGraphPt u γ)) ≤ C₀ * (1 + ‖p‖) := by
          refine (ciSup_le fun j ↦ ciSup_le fun x ↦ ?_).trans (hsf_unif (sphereGraphPt u γ))
          simpa only [finrank_euclideanSpace, Fintype.card_fin] using
            norm_iteratedFDeriv_le_schwartzFunctional (G (sphereGraphPt u γ))
              (by omega) (d + 3) x
        have hnk : ‖G (sphereGraphPt u γ) w‖ ≤
            (C₀ * (1 + ‖p‖)) * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) := by
          rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div,
            le_div_iff₀' (by positivity), Real.rpow_natCast]
          exact (norm_apply_le_schwartzFunctional _ 0 (d + 3) w).trans (by gcongr)
        have hprod : (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2 ≤
            (1 + ‖w‖) ^ (d + 3) := by
          have ha : 1 + ‖w.1‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_left _ _
          have hb : 1 + ‖w.2‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_right _ _
          calc (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2
              ≤ (1 + ‖w‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w‖) ^ 2 := by gcongr
            _ = (1 + ‖w‖) ^ (d + 3) := by rw [← pow_add]; congr 1; simp
        have hrpow : (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) ≤
            (1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
              (1 + ‖w.2‖) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity),
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_two]
          exact hprod
        dsimp only [dom_w]
        calc |chartJacobianCut u χ γ| * (|w.2|⁻¹ * ‖G (sphereGraphPt u γ) w‖)
            ≤ max C_J 0 * (ε⁻¹ * (C₀ * (1 + ‖p‖) * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)))) := by
              gcongr
          _ ≤ max C_J 0 * (ε⁻¹ * (C₀ * (1 + ‖p‖) *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ)))) := by gcongr
          _ = max C_J 0 * ε⁻¹ * (C₀ * (1 + ‖p‖)) *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ)) := by ring
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem, norm_zero]
        dsimp only [dom_w]; positivity
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem]
        rw [continuous_iff_continuousAt]
        intro γ₀
        by_cases hγ₀ : ‖γ₀‖ < 1
        · have hsg_at : ContinuousAt (sphereGraphPt u) γ₀ :=
            (continuousOn_sphereGraphPt u).continuousAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hγ₀))
          have hG_at : ContinuousAt (fun σ : sphere (0 : TimeVec n) 1 ↦ G σ w)
              (sphereGraphPt u γ₀) :=
            ((continuous_nearKernel_sphere hm f p).comp
              (f := fun σ : sphere (0 : TimeVec n) 1 ↦ (σ, w))
              (continuous_id.prodMk continuous_const)).continuousAt
          exact (Complex.continuous_ofReal.comp hJ_cont).continuousAt.mul
            (continuousAt_const.mul (hG_at.comp hsg_at))
        · have hev : (fun γ : SphereTangent n u ↦
              ((chartJacobianCut u χ γ : ℝ) : ℂ) *
                (((w.2 : ℂ))⁻¹ * G (sphereGraphPt u γ) w)) =ᶠ[𝓝 γ₀] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
              (by linarith : (7 / 8 : ℝ) < ‖γ₀‖)] with γ (hγ : 7 / 8 < ‖γ‖)
            have hnot : γ ∉ tsupport χ := fun hm' ↦ by
              have hb := hχ_supp hm'; rw [mem_ball_zero_iff] at hb; linarith
            have hc0 : chartJacobianCut u χ γ = 0 := by
              rw [chartJacobianCut_def]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot]
            simp [hc0]
          exact continuousAt_const.congr_of_eventuallyEq hev
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem]
        exact continuous_const
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦
        ∫ γ : SphereTangent n u,
          ((chartJacobianCut u χ γ : ℝ) : ℂ) *
            pvTruncated (G (sphereGraphPt u γ)) ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ γ : SphereTangent n u,
        ((chartJacobianCut u χ γ : ℝ) : ℂ) *
          pvIntegral (G (sphereGraphPt u γ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (γ : SphereTangent n u) ↦
        ((chartJacobianCut u χ γ : ℝ) : ℂ) * pvTruncated (G (sphereGraphPt u γ)) ε)
      (f := fun γ : SphereTangent n u ↦
        ((chartJacobianCut u χ γ : ℝ) : ℂ) * pvIntegral (G (sphereGraphPt u γ)))
      (l := 𝓝[>] (0 : ℝ))
      dom
      (eventually_nhdsWithin_of_forall fun _ hε ↦ (hcont_trunc hε).aestronglyMeasurable)
      ?_
      hdom_int
      (ae_of_all _ fun γ ↦ tendsto_const_nhds.mul (tendsto_pvTruncated (G (sphereGraphPt u γ))))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    refine ae_of_all _ fun γ ↦ ?_
    by_cases hγ : γ ∈ closedBall (0 : SphereTangent n u) 1
    · rw [norm_mul, Complex.norm_real]
      have hJ_le : ‖chartJacobianCut u χ γ‖ ≤ max C_J 0 :=
        (hC_J ⟨γ, rfl⟩).trans (le_max_left _ _)
      have hpv_le := (norm_pvTruncated_le (G (sphereGraphPt u γ)) hε0 hε1.le).trans
        (mul_le_mul_of_nonneg_left (hsf_unif (sphereGraphPt u γ)) hC_pv_nn)
      dsimp only [dom]
      rw [indicator_of_mem hγ]
      exact mul_le_mul hJ_le hpv_le (norm_nonneg _) (le_max_right _ _)
    · have hnot1 : ¬ ‖γ‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hγ
      have hnot_mem : γ ∉ tsupport χ := fun hm' ↦ by
        have hb := hχ_supp hm'; rw [mem_ball_zero_iff] at hb; linarith
      have hc0 : chartJacobianCut u χ γ = 0 := by
        rw [chartJacobianCut_def]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnot_mem]
      simp [dom, hγ, hc0]
  have hlim_rhs : Tendsto (pvTruncated F_s) (𝓝[>] (0 : ℝ))
      (𝓝 (nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s)) := by
    have heq_f : (F_s : E' × ℝ → ℂ) = fun q : E' × ℝ ↦
        A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) := funext hF_s_apply
    simpa only [nearChartPrincipalValue, heq_f] using tendsto_pvTruncated F_s
  refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact htrunc_eq ε hε

end LocalSphereChartNearIntegral

end Papers.arxiv_2210_17413
