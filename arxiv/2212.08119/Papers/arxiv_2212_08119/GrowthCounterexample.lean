module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2212_08119.GrowthLyapunov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Formalization Note 3 Counterexample: Sobolev $H$-Norm Growth Under the Full LPI Hypotheses

This module completes the Sobolev $H$-norm blowup counterexample for Theorem 6 when $n_1 + n_2 >
0$. In `GrowthLyapunov.lean`, the PDE
$\dot{x}(t, s) = 2s\,\partial_s x(t, s)$ on $[0, 1]$ with $n = (0, 1, 0)$ and $x(t, 1) = 0$ is
shown to satisfy every LPI hypothesis of Theorem 6 (yielding exponential $L_2$-decay via
`expGrowth_lpi_L2_decay`). Here we verify that $x(t, s) = (\max(0, 1 - s e^{2t}))^3$ solves the
PDE classically with everywhere regular time derivative $\dot{x}(t) \in X$, while its Sobolev
$H$-norm satisfies $\|x(t)\|_H \ge e^t$ for all $t \ge 0$, refuting `IsClassicalExpStablePDE`,
`IsExpStablePDE`, `IsClassicalRegularExpStablePDE`, and `IsRegularExpStablePDE`.

## Main declarations

- `expGrowthGrad`, `expGrowthDeriv`, `expGrowthState`.
- `expGrowth_isClassicalPDESolution`, `expGrowth_isPDESolution`, `expGrowthState_normH_lower`.
- `expGrowth_not_classicalExpStablePDE`, `expGrowth_not_expStablePDE`,
  `expGrowth_not_classicalRegularExpStablePDE`, `expGrowth_not_regularExpStablePDE`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VI (`\label{sec:stab_pde}`, Definition 6; `\label{thm:LPI_stability}`, Theorem 6).

## Formalization notes

Formalizes the Sobolev $H$-norm blowup trajectory for Note 3 in
`Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`) (using the LPI operator
verification from `GrowthLyapunov.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### Explicit blowup trajectory $x(t, s) = (\max(0, 1 - s e^{2t}))^3$ -/

private def posCube (r : ℝ) : ℝ := (max 0 r) ^ 3

private def posCubeDeriv (r : ℝ) : ℝ := 3 * (max 0 r) ^ 2

private lemma continuous_posCubeDeriv : Continuous posCubeDeriv := by
  unfold posCubeDeriv
  fun_prop

private lemma hasDerivAt_posCube (r : ℝ) : HasDerivAt posCube (posCubeDeriv r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hval : posCubeDeriv r = 0 := by simp [posCubeDeriv, max_eq_left hr.le]
    rw [hval]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hr] with y hy
    simp [posCube, max_eq_left (Set.mem_Iio.mp hy).le]
  · have hval : posCubeDeriv 0 = 0 := by simp [posCubeDeriv]
    rw [hval, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 c, lt_min one_pos hc, fun {h} hh ↦ ?_⟩
    simp only [Real.dist_eq, sub_zero] at hh
    have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have hhc : |h| ≤ c := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have h0 : posCube 0 = 0 := by simp [posCube]
    rw [zero_add, h0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmax : 0 ≤ max 0 h ∧ max 0 h ≤ |h| :=
      ⟨le_max_left _ _, max_le (abs_nonneg h) (le_abs_self h)⟩
    have hcube : |posCube h| ≤ |h| ^ 3 := by
      rw [posCube, abs_of_nonneg (pow_nonneg hmax.1 3)]
      exact pow_le_pow_left₀ hmax.1 hmax.2 3
    have h3 : |h| ^ 3 ≤ c * |h| := by
      have hsq : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
      calc
        |h| ^ 3 = |h| ^ 2 * |h| := by ring
        _ ≤ |h| * |h| := mul_le_mul_of_nonneg_right hsq (abs_nonneg h)
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right hhc (abs_nonneg h)
    exact le_trans hcube h3
  · have hval : posCubeDeriv r = 3 * r ^ 2 := by simp [posCubeDeriv, max_eq_right hr.le]
    rw [hval]
    refine (hasDerivAt_pow 3 r).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hr] with y hy
    simp [posCube, max_eq_right (Set.mem_Ioi.mp hy).le]

private def expGrowthFun (t s : ℝ) : ℝ := posCube (1 - s * Real.exp (2 * t))

private def expGrowthGradScalar (t s : ℝ) : ℝ :=
  posCubeDeriv (1 - s * Real.exp (2 * t)) * (-Real.exp (2 * t))

private def expGrowthDtScalar (t s : ℝ) : ℝ :=
  posCubeDeriv (1 - s * Real.exp (2 * t)) * (-2 * s * Real.exp (2 * t))

private lemma expGrowthGradScalar_continuous (t : ℝ) : Continuous (expGrowthGradScalar t) := by
  unfold expGrowthGradScalar
  exact (continuous_posCubeDeriv.comp (continuous_const.sub
    (continuous_id'.mul continuous_const))).mul continuous_const

private lemma expGrowthDtScalar_continuous :
    Continuous (fun p : ℝ × ℝ ↦ expGrowthDtScalar p.1 p.2) := by
  unfold expGrowthDtScalar
  have h1 : Continuous (fun p : ℝ × ℝ ↦ 1 - p.2 * Real.exp (2 * p.1)) :=
    continuous_const.sub (continuous_snd.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)))
  have h2 : Continuous (fun p : ℝ × ℝ ↦ -2 * p.2 * Real.exp (2 * p.1)) :=
    (continuous_const.mul continuous_snd).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))
  exact (continuous_posCubeDeriv.comp h1).mul h2

private lemma expGrowthFun_hasDerivAt_s (t s : ℝ) :
    HasDerivAt (fun θ ↦ expGrowthFun t θ) (expGrowthGradScalar t s) s := by
  have hlin : HasDerivAt (fun θ : ℝ ↦ 1 - θ * Real.exp (2 * t)) (-Real.exp (2 * t)) s := by
    simpa using ((hasDerivAt_id s).mul_const (Real.exp (2 * t))).const_sub 1
  exact (hasDerivAt_posCube (1 - s * Real.exp (2 * t))).comp s hlin

private lemma expGrowthFun_hasDerivAt_t (t s : ℝ) :
    HasDerivAt (fun τ ↦ expGrowthFun τ s) (expGrowthDtScalar t s) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) (Real.exp (2 * t) * 2) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul 2).exp
  have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - s * Real.exp (2 * τ))
      (-2 * s * Real.exp (2 * t)) t := by
    convert (hexp.const_mul s).const_sub 1 using 1
    ring
  exact (hasDerivAt_posCube (1 - s * Real.exp (2 * t))).comp t hlin

/-- Spatial weak derivative $\partial_s x(t, s) = -3 e^{2t}(\max(0, 1 - s e^{2t}))^2$ in
$L_2[0, 1]$. -/
def expGrowthGrad (t : ℝ) : IntervalL2 0 1 1 :=
  IntervalL2.ofContinuousOn (fun s ↦ EuclideanSpace.single 0 (expGrowthGradScalar t s))
    (by
      have hfn : (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthGradScalar t s)) =
          fun s ↦ euclidSingleCLM (0 : Fin 1) (expGrowthGradScalar t s) := by
        funext s; simp [euclidSingleCLM_apply]
      rw [hfn]
      exact ((euclidSingleCLM (0 : Fin 1)).continuous.comp
        (expGrowthGradScalar_continuous t)).continuousOn)

/-- Time derivative $\partial_t x(t, s) = 2s\,\partial_s x(t, s)$ in $L_2[0, 1]$. -/
def expGrowthDeriv (t : ℝ) : IntervalL2 0 1 1 :=
  IntervalL2.ofContinuousOn (fun s ↦ EuclideanSpace.single 0 (expGrowthDtScalar t s))
    (by
      have hfn : (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtScalar t s)) =
          fun s ↦ euclidSingleCLM (0 : Fin 1) (expGrowthDtScalar t s) := by
        funext s; simp [euclidSingleCLM_apply]
      rw [hfn]
      exact ((euclidSingleCLM (0 : Fin 1)).continuous.comp
        (expGrowthDtScalar_continuous.comp (continuous_const.prodMk continuous_id'))).continuousOn)

/-- Sobolev state trajectory $\mathbf{x}(t, s) = (\max(0, 1 - s e^{2t}))^3$ in $W^n[0, 1]$ for
$n = (0, 1, 0)$. -/
def expGrowthState (t : ℝ) : SobolevState 0 1 0 1 0 where
  x0 := 0
  x1 := IntervalH1.ofPrimitive zero_le_one (EuclideanSpace.single 0 1) (expGrowthGrad t)
  x2 := 0

private lemma expGrowth_ftc (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 + ∫ θ in (0 : ℝ)..s, expGrowthGrad t θ 0 = expGrowthFun t s := by
  have hae : (fun θ ↦ expGrowthGrad t θ 0) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      expGrowthGradScalar t := by
    filter_upwards [IntervalL2.coeFn_ofContinuousOn
      (fun θ ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthGradScalar t θ)) _] with θ hθ
    dsimp only [expGrowthGrad]
    rw [hθ]
    simp
  have hint : ∫ θ in (0 : ℝ)..s, expGrowthGrad t θ 0 =
      ∫ θ in (0 : ℝ)..s, expGrowthGradScalar t θ :=
    intervalIntegral_congr_ae_Ioo (Set.left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩ hae
  have hftc : ∫ θ in (0 : ℝ)..s, expGrowthGradScalar t θ =
      expGrowthFun t s - expGrowthFun t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ expGrowthFun_hasDerivAt_s t θ)
      ((expGrowthGradScalar_continuous t).intervalIntegrable 0 s)
  have h0 : expGrowthFun t 0 = 1 := by simp [expGrowthFun, posCube]
  linarith [hint, hftc, h0]

private lemma expGrowthState_toL2_ae (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      SobolevState.toL2 (expGrowthState t) s = EuclideanSpace.single 0 (expGrowthFun t s) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  filter_upwards [Lp.coeFn_add
      (IntervalL2.incl30 (expGrowthState t).x0 +
        IntervalL2.incl31 (IntervalH1.value (expGrowthState t).x1))
      (IntervalL2.incl32 (IntervalH2.value (expGrowthState t).x2)),
    Lp.coeFn_add (IntervalL2.incl30 (expGrowthState t).x0)
      (IntervalL2.incl31 (IntervalH1.value (expGrowthState t).x1)),
    IntervalL2.coeFn_incl30 (expGrowthState t).x0,
    IntervalL2.coeFn_incl31 (IntervalH1.value (expGrowthState t).x1),
    IntervalL2.coeFn_incl32 (IntervalH2.value (expGrowthState t).x2),
    IntervalH1.value_ofPrimitive_ae zero_le_one (EuclideanSpace.single 0 1) (expGrowthGrad t),
    ae_restrict_mem measurableSet_Ioo] with s ha1 ha2 hi0 hi1 hi2 hprim hmem
  rw [SobolevState.toL2_def, ha1, Pi.add_apply, ha2, Pi.add_apply, hi0, hi1, hi2]
  dsimp only [expGrowthState] at hprim ⊢
  rw [hprim]
  have hx0 : (0 : IntervalH0 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
  have hx2 : IntervalH2.value (0 : IntervalH2 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
  have hsum : euclidIncl30 (m₁ := 1) (m₂ := 0) ((0 : IntervalH0 0 1 0) s) +
      euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
        (EuclideanSpace.single (0 : Fin 1) 1 + ∫ θ in (0 : ℝ)..s, expGrowthGrad t θ) +
      euclidIncl32 (m₀ := 0) (m₁ := 1) (IntervalH2.value (0 : IntervalH2 0 1 0) s) =
      euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
        (EuclideanSpace.single (0 : Fin 1) 1 + ∫ θ in (0 : ℝ)..s, expGrowthGrad t θ) := by
    rw [hx0, hx2, map_zero, map_zero]
    ext i; fin_cases i; simp
  rw [hsum]
  have hint : EuclideanSpace.single (0 : Fin 1) 1 + ∫ θ in (0 : ℝ)..s, expGrowthGrad t θ =
      EuclideanSpace.single (0 : Fin 1) (expGrowthFun t s) := by
    have hint01 : IntervalIntegrable (expGrowthGrad t) volume 0 1 :=
      IntervalL2.intervalIntegrable zero_le_one _
    have hint0s : IntervalIntegrable (expGrowthGrad t) volume 0 s := hint01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.1.le]
      exact Set.Icc_subset_Icc le_rfl hmem.2.le)
    have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint0s).symm
    simp_rw [euclidCoordCLM_apply] at hcomm
    ext i; rw [Fin.eq_zero i]
    rw [PiLp.add_apply, PiLp.ofLp_single, Pi.single_eq_same, hcomm,
      expGrowth_ftc t s hmem.1.le hmem.2.le]
    simp
  rw [hint]
  ext i; rw [Fin.eq_zero i]
  have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
  change (euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
    (EuclideanSpace.single (0 : Fin 1) (expGrowthFun t s)))
      (Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1))) = _
  rw [← euclidProj31_apply, euclidProj31_euclidIncl31]

private lemma expGrowth_in_domain_of_evalRight_zero {y : SobolevState 0 1 0 1 0}
    (hr : IntervalH1.evalRight y.x1 = 0) (hy2 : y.x2 = 0) :
    inPDEDomain expGrowthBoundaryParams y := by
  rw [inPDEDomain_iff]
  have hBI : (∫ s in (0 : ℝ)..1, expGrowthBoundaryParams.BI s (y.allDerivs s)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hae : (fun s ↦ expGrowthBoundaryParams.BI s (y.allDerivs s)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [IntervalLinfty.coeFn_const 0 1
        (0 : EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1))] with s hs
      rw [expGrowthBoundaryParams_BI, hs]
      simp
    rw [integral_congr_ae hae]
    simp
  rw [hBI, expGrowthBoundaryParams_B, SobolevState.boundaryVec_def,
    matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply,
    matrixToEuclideanCLM_one_apply, zero_add, SobolevState.contTraceAt_def]
  have hx1 : IntervalH1.contRep y.x1 1 = 0 := by rwa [← IntervalH1.evalRight_def]
  have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder y.x2) 1 = 0 := by
    rw [hy2, IntervalH2.lowerOrder_zero]; ext i; exact Fin.elim0 i
  have hx2b : IntervalH1.contRep (IntervalH2.derivH1 y.x2) 1 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hx1, hx2a, hx2b, map_zero, map_zero, map_zero, add_zero, add_zero]

private lemma expGrowthState_in_domain {t : ℝ} (ht : 0 ≤ t) :
    inPDEDomain expGrowthBoundaryParams (expGrowthState t) := by
  refine expGrowth_in_domain_of_evalRight_zero ?_ rfl
  rw [IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one]
  dsimp only [expGrowthState]
  rw [IntervalH1.evalLeft_ofPrimitive zero_lt_one, IntervalH1.deriv_ofPrimitive]
  have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm
    (IntervalL2.intervalIntegrable zero_le_one (expGrowthGrad t))).symm
  simp_rw [euclidCoordCLM_apply] at hcomm
  ext i; rw [Fin.eq_zero i]
  rw [PiLp.zero_apply]
  have h0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) +
      ∫ θ in (0 : ℝ)..1, expGrowthGrad t θ) 0 =
      1 + ∫ θ in (0 : ℝ)..1, expGrowthGrad t θ 0 := by
    simp [hcomm]
  rw [h0, expGrowth_ftc t 1 zero_le_one le_rfl]
  simp [expGrowthFun, posCube, ht]

private lemma expGrowthState_pdeRHS (t : ℝ) :
    pdeRHS expGrowthDynamicsParams (expGrowthState t) = expGrowthDeriv t := by
  apply Lp.ext_iff.mpr
  have hgrad : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      expGrowthGrad t s 0 = expGrowthGradScalar t s := by
    filter_upwards [IntervalL2.coeFn_ofContinuousOn
      (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthGradScalar t s)) _] with s hs
    dsimp only [expGrowthGrad]
    rw [hs]
    simp
  have hdt : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      expGrowthDeriv t s 0 = expGrowthDtScalar t s := by
    filter_upwards [IntervalL2.coeFn_ofContinuousOn
      (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtScalar t s)) _] with s hs
    dsimp only [expGrowthDeriv]
    rw [hs]
    simp
  filter_upwards [expGrowth_pdeRHS_ae (expGrowthState t), hgrad, hdt] with s hrhs hg hd
  ext i; fin_cases i
  have hderiv : IntervalH1.deriv (expGrowthState t).x1 = expGrowthGrad t := by
    dsimp only [expGrowthState]
    rw [IntervalH1.deriv_ofPrimitive]
  rw [hderiv] at hrhs
  change pdeRHS expGrowthDynamicsParams (expGrowthState t) s 0 = expGrowthDeriv t s 0
  rw [hrhs, hg, hd]
  dsimp only [expGrowthGradScalar, expGrowthDtScalar]
  ring

private lemma expGrowthState_hasDerivAt (t : ℝ) :
    HasDerivAt (fun τ ↦ SobolevState.toL2 (expGrowthState τ)) (expGrowthDeriv t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous expGrowthDtScalar_continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun {h} hh ↦ ?_⟩
  simp only [dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hhδ : |h| < δ := lt_of_lt_of_le hh (min_le_right _ _)
  let err : IntervalL2 0 1 1 :=
    SobolevState.toL2 (expGrowthState (t + h)) - SobolevState.toL2 (expGrowthState t) -
      h • expGrowthDeriv t
  have hmvt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |expGrowthFun (t + h) s - expGrowthFun t s - h * expGrowthDtScalar t s| ≤ c * |h| := by
    intro s hs
    let g : ℝ → ℝ := fun τ ↦ expGrowthFun τ s - τ * expGrowthDtScalar t s
    let g' : ℝ → ℝ := fun τ ↦ expGrowthDtScalar τ s - expGrowthDtScalar t s
    have hderiv : ∀ τ ∈ Set.uIcc t (t + h),
        HasDerivWithinAt g (g' τ) (Set.uIcc t (t + h)) τ := fun τ _ ↦ by
      have hd := (expGrowthFun_hasDerivAt_t τ s).fun_sub
        ((hasDerivAt_id' τ).mul_const (expGrowthDtScalar t s))
      simpa only [g, g', one_mul] using hd.hasDerivWithinAt
    have hbound : ∀ τ ∈ Set.uIcc t (t + h), ‖g' τ‖ ≤ c := by
      intro τ hτ
      have hτ_abs : |τ - t| ≤ |h| := by
        rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]; constructor <;> linarith [neg_abs_le h, le_abs_self h]
        · rw [abs_le]; constructor <;> linarith [neg_abs_le h, le_abs_self h]
      have hτ_Icc : τ ∈ Set.Icc (t - 1) (t + 1) := by
        have habs := abs_le.mp (hτ_abs.trans hh1.le)
        exact ⟨by linarith, by linarith⟩
      have ht_Icc : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
      have hdist : dist (τ, s) (t, s) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (τ - t))]
        exact lt_of_le_of_lt hτ_abs hhδ
      have hval := hδ (τ, s) ⟨hτ_Icc, hs⟩ (t, s) ⟨ht_Icc, hs⟩ hdist
      simpa [g', Real.dist_eq, Real.norm_eq_abs] using hval.le
    have hle := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    have heq1 : g (t + h) - g t =
        expGrowthFun (t + h) s - expGrowthFun t s - h * expGrowthDtScalar t s := by
      dsimp only [g]; ring
    have heq2 : t + h - t = h := by ring
    rwa [heq1, heq2, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  have hdt : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      expGrowthDeriv t s = EuclideanSpace.single 0 (expGrowthDtScalar t s) :=
    IntervalL2.coeFn_ofContinuousOn
      (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtScalar t s)) _
  have hae_norm : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖err s‖ ^ 2 ≤ (c * |h|) ^ 2 := by
    filter_upwards [Lp.coeFn_sub
        (SobolevState.toL2 (expGrowthState (t + h)) - SobolevState.toL2 (expGrowthState t))
        (h • expGrowthDeriv t),
      Lp.coeFn_sub (SobolevState.toL2 (expGrowthState (t + h)))
        (SobolevState.toL2 (expGrowthState t)),
      Lp.coeFn_smul h (expGrowthDeriv t),
      expGrowthState_toL2_ae (t + h), expGrowthState_toL2_ae t, hdt,
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsm hst1 hst0 hdts hmem
    have herr_s : err s = EuclideanSpace.single 0
        (expGrowthFun (t + h) s - expGrowthFun t s - h * expGrowthDtScalar t s) := by
      dsimp only [err]
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm, Pi.smul_apply, hst1, hst0, hdts]
      ext i; fin_cases i; simp
    rw [herr_s, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [PiLp.ofLp_single, Pi.single_eq_same, Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (expGrowthFun (t + h) s - expGrowthFun t s - h * expGrowthDtScalar t s),
      ← sq_abs (c * |h|), abs_of_nonneg (mul_nonneg hc.le (abs_nonneg h))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmvt s (Set.Ioo_subset_Icc_self hmem)) 2
  have hint_norm : Integrable (fun s ↦ ‖err s‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hae_eq : (fun s ↦ ‖err s‖ ^ 2) = fun s ↦ inner ℝ (err s) (err s) := by
      funext s; exact (real_inner_self_eq_norm_sq (err s)).symm
    rw [hae_eq]
    exact L2.integrable_inner err err
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hint_c : Integrable (fun _ : ℝ ↦ (c * |h|) ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := integrable_const _
  have hsq : ‖err‖ ^ 2 ≤ (c * |h|) ^ 2 := by
    calc
      ‖err‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖err s‖ ^ 2 :=
        IntervalL2.norm_sq_eq_intervalIntegral zero_le_one err
      _ = ∫ s in Set.Ioo (0 : ℝ) 1, ‖err s‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (c * |h|) ^ 2 :=
            integral_mono_ae hint_norm hint_c hae_norm
      _ = (c * |h|) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal zero_le_one, one_mul]
  have hnorm : ‖err‖ ≤ c * |h| :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (abs_nonneg h))).mp hsq
  simpa only [err, Real.norm_eq_abs, zero_add] using hnorm

private def posQuadDeriv (r : ℝ) : ℝ := 6 * max 0 r

private lemma hasDerivAt_posCubeDeriv (r : ℝ) :
    HasDerivAt posCubeDeriv (posQuadDeriv r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hval : posQuadDeriv r = 0 := by simp [posQuadDeriv, max_eq_left hr.le]
    rw [hval]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hr] with y hy
    simp [posCubeDeriv, max_eq_left (Set.mem_Iio.mp hy).le]
  · have hval : posQuadDeriv 0 = 0 := by simp [posQuadDeriv]
    rw [hval, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / 4, by positivity, fun {h} hh ↦ ?_⟩
    simp only [Real.dist_eq, sub_zero] at hh
    have h0 : posCubeDeriv 0 = 0 := by simp [posCubeDeriv]
    rw [zero_add, h0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmax : 0 ≤ max 0 h ∧ max 0 h ≤ |h| :=
      ⟨le_max_left _ _, max_le (abs_nonneg h) (le_abs_self h)⟩
    have hsq : |posCubeDeriv h| ≤ 3 * |h| ^ 2 := by
      rw [posCubeDeriv, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      have := pow_le_pow_left₀ hmax.1 hmax.2 2
      linarith
    have h3 : 3 * |h| ^ 2 ≤ c * |h| := by
      have hh4 : 3 * |h| ≤ c := by linarith
      calc
        3 * |h| ^ 2 = (3 * |h|) * |h| := by ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh4 (abs_nonneg h)
    exact le_trans hsq h3
  · have hval : posQuadDeriv r = 3 * (2 * r) := by
      simp [posQuadDeriv, max_eq_right hr.le]; ring
    rw [hval]
    have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (3 * (2 * r)) r := by
      convert (hasDerivAt_pow 2 r).const_mul 3 using 1
      norm_num
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hr] with y hy
    simp [posCubeDeriv, max_eq_right (Set.mem_Ioi.mp hy).le]

private def expGrowthDtGradScalar (t s : ℝ) : ℝ :=
  posQuadDeriv (1 - s * Real.exp (2 * t)) * (-Real.exp (2 * t)) * (-2 * s * Real.exp (2 * t)) +
    posCubeDeriv (1 - s * Real.exp (2 * t)) * (-2 * Real.exp (2 * t))

private lemma expGrowthDtGradScalar_continuous (t : ℝ) :
    Continuous (expGrowthDtGradScalar t) := by
  unfold expGrowthDtGradScalar posQuadDeriv posCubeDeriv
  fun_prop

private lemma expGrowthDtScalar_hasDerivAt_s (t s : ℝ) :
    HasDerivAt (fun θ ↦ expGrowthDtScalar t θ) (expGrowthDtGradScalar t s) s := by
  have h1 : HasDerivAt (fun θ ↦ 1 - θ * Real.exp (2 * t)) (-Real.exp (2 * t)) s := by
    simpa using ((hasDerivAt_id' s).mul_const (Real.exp (2 * t))).const_sub 1
  have h2 : HasDerivAt (fun θ ↦ -2 * θ * Real.exp (2 * t)) (-2 * Real.exp (2 * t)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (-2 : ℝ)).mul_const (Real.exp (2 * t))
  have hA := (hasDerivAt_posCubeDeriv (1 - s * Real.exp (2 * t))).comp s h1
  exact hA.fun_mul h2

private def expGrowthDtGrad (t : ℝ) : IntervalL2 0 1 1 :=
  IntervalL2.ofContinuousOn (fun s ↦ EuclideanSpace.single 0 (expGrowthDtGradScalar t s))
    (by
      have hfn : (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtGradScalar t s)) =
          fun s ↦ euclidSingleCLM (0 : Fin 1) (expGrowthDtGradScalar t s) := by
        funext s; simp [euclidSingleCLM_apply]
      rw [hfn]
      exact ((euclidSingleCLM (0 : Fin 1)).continuous.comp
        (expGrowthDtGradScalar_continuous t)).continuousOn)

private def expGrowthDtState (t : ℝ) : SobolevState 0 1 0 1 0 where
  x0 := 0
  x1 := IntervalH1.ofPrimitive zero_le_one 0 (expGrowthDtGrad t)
  x2 := 0

private lemma expGrowth_dt_ftc (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ θ in (0 : ℝ)..s, expGrowthDtGrad t θ 0 = expGrowthDtScalar t s := by
  have hae : (fun θ ↦ expGrowthDtGrad t θ 0) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      expGrowthDtGradScalar t := by
    filter_upwards [IntervalL2.coeFn_ofContinuousOn
      (fun θ ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtGradScalar t θ)) _] with θ hθ
    dsimp only [expGrowthDtGrad]
    rw [hθ]
    simp
  have hint : ∫ θ in (0 : ℝ)..s, expGrowthDtGrad t θ 0 =
      ∫ θ in (0 : ℝ)..s, expGrowthDtGradScalar t θ :=
    intervalIntegral_congr_ae_Ioo (Set.left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩ hae
  have hftc : ∫ θ in (0 : ℝ)..s, expGrowthDtGradScalar t θ =
      expGrowthDtScalar t s - expGrowthDtScalar t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ expGrowthDtScalar_hasDerivAt_s t θ)
      ((expGrowthDtGradScalar_continuous t).intervalIntegrable 0 s)
  have h0 : expGrowthDtScalar t 0 = 0 := by simp [expGrowthDtScalar]
  linarith [hint, hftc, h0]

private lemma expGrowth_hasEverywherePDEDomainDeriv :
    HasEverywherePDEDomainDeriv expGrowthBoundaryParams expGrowthDeriv := by
  rw [hasEverywherePDEDomainDeriv_iff]
  intro t ht
  refine ⟨expGrowthDtState t, ?_, ?_⟩
  · refine expGrowth_in_domain_of_evalRight_zero ?_ rfl
    rw [IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one]
    dsimp only [expGrowthDtState]
    rw [IntervalH1.evalLeft_ofPrimitive zero_lt_one, IntervalH1.deriv_ofPrimitive, zero_add]
    have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm
      (IntervalL2.intervalIntegrable zero_le_one (expGrowthDtGrad t))).symm
    simp_rw [euclidCoordCLM_apply] at hcomm
    ext i; rw [Fin.eq_zero i]
    rw [PiLp.zero_apply, hcomm, expGrowth_dt_ftc t 1 zero_le_one le_rfl]
    simp [expGrowthDtScalar, posCubeDeriv, ht]
  · apply Lp.ext_iff.mpr
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    filter_upwards [Lp.coeFn_add
        (IntervalL2.incl30 (expGrowthDtState t).x0 +
          IntervalL2.incl31 (IntervalH1.value (expGrowthDtState t).x1))
        (IntervalL2.incl32 (IntervalH2.value (expGrowthDtState t).x2)),
      Lp.coeFn_add (IntervalL2.incl30 (expGrowthDtState t).x0)
        (IntervalL2.incl31 (IntervalH1.value (expGrowthDtState t).x1)),
      IntervalL2.coeFn_incl30 (expGrowthDtState t).x0,
      IntervalL2.coeFn_incl31 (IntervalH1.value (expGrowthDtState t).x1),
      IntervalL2.coeFn_incl32 (IntervalH2.value (expGrowthDtState t).x2),
      IntervalH1.value_ofPrimitive_ae zero_le_one 0 (expGrowthDtGrad t),
      IntervalL2.coeFn_ofContinuousOn
        (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthDtScalar t s)) _,
      ae_restrict_mem measurableSet_Ioo] with s ha1 ha2 hi0 hi1 hi2 hprim hdt hmem
    rw [SobolevState.toL2_def, ha1, Pi.add_apply, ha2, Pi.add_apply, hi0, hi1, hi2]
    dsimp only [expGrowthDtState] at hprim ⊢
    rw [hprim]
    have hx0 : (0 : IntervalH0 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
    have hx2 : IntervalH2.value (0 : IntervalH2 0 1 0) s = 0 := by ext i; exact Fin.elim0 i
    have hsum : euclidIncl30 (m₁ := 1) (m₂ := 0) ((0 : IntervalH0 0 1 0) s) +
        euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
          ((0 : EuclideanSpace ℝ (Fin 1)) + ∫ θ in (0 : ℝ)..s, expGrowthDtGrad t θ) +
        euclidIncl32 (m₀ := 0) (m₁ := 1) (IntervalH2.value (0 : IntervalH2 0 1 0) s) =
        euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (∫ θ in (0 : ℝ)..s, expGrowthDtGrad t θ) := by
      rw [hx0, hx2, map_zero, map_zero]
      ext i; fin_cases i; simp
    rw [hsum]
    have hint01 : IntervalIntegrable (expGrowthDtGrad t) volume 0 1 :=
      IntervalL2.intervalIntegrable zero_le_one _
    have hint0s : IntervalIntegrable (expGrowthDtGrad t) volume 0 s := hint01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.1.le]
      exact Set.Icc_subset_Icc le_rfl hmem.2.le)
    have hcomm := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint0s).symm
    simp_rw [euclidCoordCLM_apply] at hcomm
    dsimp only [expGrowthDeriv]
    rw [hdt]
    ext i; rw [Fin.eq_zero i]
    have hidx : (0 : Fin (0 + 1 + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := rfl
    change (euclidIncl31 (m₀ := 0) (m₁ := 1) (m₂ := 0)
      (∫ θ in (0 : ℝ)..s, expGrowthDtGrad t θ)) (Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1))) = _
    rw [← euclidProj31_apply, euclidProj31_euclidIncl31, hcomm,
      expGrowth_dt_ftc t s hmem.1.le hmem.2.le]
    simp

/-- The explicit trajectory `expGrowthState` satisfies `IsClassicalPDESolution` for the PDE
$\dot{x} = 2s\,\partial_s x$, $x(t, 1) = 0$. -/
theorem expGrowth_isClassicalPDESolution :
    IsClassicalPDESolution expGrowthBoundaryParams expGrowthDynamicsParams
      (expGrowthState 0) expGrowthState expGrowthDeriv where
  in_domain := fun _t ht ↦ expGrowthState_in_domain ht
  ic := rfl
  everywhere_diff := fun t _ ↦ (expGrowthState_hasDerivAt t).hasDerivWithinAt
  everywhere_eq := fun t _ ↦ (expGrowthState_pdeRHS t).symm

/-- The explicit trajectory `expGrowthState` satisfies `IsPDESolution` for the PDE
$\dot{x} = 2s\,\partial_s x$, $x(t, 1) = 0$. -/
theorem expGrowth_isPDESolution :
    IsPDESolution expGrowthBoundaryParams expGrowthDynamicsParams
      (expGrowthState 0) expGrowthState expGrowthDeriv where
  in_domain := fun _t ht ↦ expGrowthState_in_domain ht
  ic := rfl
  ae_diff := Filter.Eventually.of_forall expGrowthState_hasDerivAt
  ae_eq := Filter.Eventually.of_forall fun t ↦ (expGrowthState_pdeRHS t).symm

/-- Exponential growth of the Sobolev $H$-norm: $e^t \le \|\mathbf{x}(t)\|_H$ for all $t \ge 0$. -/
theorem expGrowthState_normH_lower {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t ≤ SobolevState.normH (expGrowthState t) := by
  let b₀ : ℝ := Real.exp (-2 * t)
  have hb0 : 0 ≤ b₀ := (Real.exp_pos _).le
  have hb1 : b₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let F : ℝ → ℝ := fun s ↦ -(9 / 5 : ℝ) * Real.exp (2 * t) * (1 - s * Real.exp (2 * t)) ^ 5
  have hF_deriv : ∀ s ∈ Set.uIcc 0 b₀,
      HasDerivAt F (expGrowthGradScalar t s ^ 2) s := by
    intro s hs
    have hs_le : s ≤ b₀ := by
      rw [Set.uIcc_of_le hb0] at hs
      exact hs.2
    have hexp_inv : b₀ * Real.exp (2 * t) = 1 := by
      dsimp only [b₀]
      rw [← Real.exp_add]
      simp
    have hnonneg : 0 ≤ 1 - s * Real.exp (2 * t) := by
      have : s * Real.exp (2 * t) ≤ b₀ * Real.exp (2 * t) :=
        mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le
      linarith
    have hlin : HasDerivAt (fun θ : ℝ ↦ 1 - θ * Real.exp (2 * t)) (-Real.exp (2 * t)) s := by
      simpa using ((hasDerivAt_id s).mul_const (Real.exp (2 * t))).const_sub 1
    have hmul : HasDerivAt F
        (-(9 / 5 : ℝ) * Real.exp (2 * t) *
          ((5 : ℕ) * (1 - s * Real.exp (2 * t)) ^ (5 - 1) * (-Real.exp (2 * t)))) s :=
      ((hasDerivAt_pow 5 (1 - s * Real.exp (2 * t))).comp s hlin).const_mul
        (-(9 / 5 : ℝ) * Real.exp (2 * t))
    refine hmul.congr_deriv ?_
    dsimp only [expGrowthGradScalar, posCubeDeriv]
    rw [max_eq_right hnonneg]
    norm_num
    ring
  have hint_b0 : ∫ s in (0 : ℝ)..b₀, expGrowthGradScalar t s ^ 2 =
      (9 / 5 : ℝ) * Real.exp (2 * t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((expGrowthGradScalar_continuous t).pow 2).intervalIntegrable 0 b₀)]
    have hb_cancel : 1 - b₀ * Real.exp (2 * t) = 0 := by
      dsimp only [b₀]
      rw [← Real.exp_add]
      simp
    change (-(9 / 5 : ℝ) * Real.exp (2 * t) * (1 - b₀ * Real.exp (2 * t)) ^ 5) -
        (-(9 / 5 : ℝ) * Real.exp (2 * t) * (1 - 0 * Real.exp (2 * t)) ^ 5) = _
    rw [hb_cancel]
    ring
  have hmono : ∫ s in (0 : ℝ)..b₀, expGrowthGradScalar t s ^ 2 ≤
      ∫ s in (0 : ℝ)..1, expGrowthGradScalar t s ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hb0 hb1
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((expGrowthGradScalar_continuous t).pow 2).intervalIntegrable 0 1)
  have hnorm_sq : ∫ s in (0 : ℝ)..1, expGrowthGradScalar t s ^ 2 = ‖expGrowthGrad t‖ ^ 2 := by
    rw [IntervalL2.norm_sq_eq_intervalIntegral zero_le_one (expGrowthGrad t)]
    refine (intervalIntegral_congr_ae_Ioo (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) ?_).symm
    filter_upwards [IntervalL2.coeFn_ofContinuousOn
      (fun s ↦ EuclideanSpace.single (0 : Fin 1) (expGrowthGradScalar t s)) _] with s hs
    dsimp only [expGrowthGrad]
    rw [hs, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hexp_sq : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [← Real.exp_nat_mul]
    simp
  have hsq_le : Real.exp t ^ 2 ≤ ‖expGrowthGrad t‖ ^ 2 := by
    have h95 : Real.exp (2 * t) ≤ (9 / 5 : ℝ) * Real.exp (2 * t) := by
      linarith [Real.exp_pos (2 * t)]
    linarith [hexp_sq, hint_b0, hmono, hnorm_sq]
  have hexp_le_grad : Real.exp t ≤ ‖expGrowthGrad t‖ :=
    (sq_le_sq₀ (Real.exp_pos t).le (norm_nonneg _)).mp hsq_le
  have hderiv_eq : IntervalH1.deriv (expGrowthState t).x1 = expGrowthGrad t := by
    dsimp only [expGrowthState]
    rw [IntervalH1.deriv_ofPrimitive]
  rw [SobolevState.normH_def, hderiv_eq]
  linarith [norm_nonneg (expGrowthState t).x0,
    norm_nonneg (IntervalH1.value (expGrowthState t).x1),
    norm_nonneg (IntervalH2.value (expGrowthState t).x2),
    norm_nonneg (IntervalH2.deriv (expGrowthState t).x2),
    norm_nonneg (IntervalH2.deriv2 (expGrowthState t).x2)]

private lemma not_exp_bound_expGrowth {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hbound : ∀ t : ℝ, 0 ≤ t →
      SobolevState.normH (expGrowthState t) ≤
        M * SobolevState.normH (expGrowthState 0) * Real.exp (-α * t)) : False := by
  let C : ℝ := M * SobolevState.normH (expGrowthState 0)
  have hC : 0 ≤ C := mul_nonneg hM.le (by
    rw [SobolevState.normH_def]
    positivity)
  let t : ℝ := C + 1
  have ht : 0 ≤ t := by linarith
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := hbound t ht
  have h2 : C * Real.exp (-α * t) ≤ C := mul_le_of_le_one_right hC hexp_le
  have h3 := expGrowthState_normH_lower ht
  have h4 := Real.add_one_le_exp t
  linarith

/-- Refutation of `IsClassicalExpStablePDE` for $\dot{x} = 2s\,\partial_s x$, $x(t, 1) = 0$,
despite every Lyapunov LPI hypothesis (`expGrowth_lpi_L2_decay`) holding. -/
theorem expGrowth_not_classicalExpStablePDE :
    ¬ IsClassicalExpStablePDE expGrowthBoundaryParams expGrowthDynamicsParams := by
  intro h
  rw [isClassicalExpStablePDE_iff] at h
  obtain ⟨M, α, hM, hα, hbound⟩ := h
  exact not_exp_bound_expGrowth hM hα fun t ht ↦
    hbound (expGrowthState 0) expGrowthState expGrowthDeriv
      (expGrowthState_in_domain le_rfl) expGrowth_isClassicalPDESolution t ht

/-- Refutation of `IsExpStablePDE` for $\dot{x} = 2s\,\partial_s x$, $x(t, 1) = 0$. -/
theorem expGrowth_not_expStablePDE :
    ¬ IsExpStablePDE expGrowthBoundaryParams expGrowthDynamicsParams := by
  intro h
  rw [isExpStablePDE_iff] at h
  obtain ⟨M, α, hM, hα, hbound⟩ := h
  exact not_exp_bound_expGrowth hM hα fun t ht ↦
    hbound (expGrowthState 0) expGrowthState (expGrowthState_in_domain le_rfl)
      ((satisfiesPDE_iff _ _ _ _).mpr ⟨expGrowthDeriv, expGrowth_isPDESolution⟩) t ht

/-- Refutation of `IsClassicalRegularExpStablePDE` for $\dot{x} = 2s\,\partial_s x$,
$x(t, 1) = 0$, showing that $L_2$ coercivity of $\mathcal{T}$ (and not merely
$\dot{\mathbf{x}}(t) \in X$) is essential for Lyapunov-based Sobolev $H$-norm decay. -/
theorem expGrowth_not_classicalRegularExpStablePDE :
    ¬ IsClassicalRegularExpStablePDE expGrowthBoundaryParams expGrowthDynamicsParams := by
  intro h
  rw [isClassicalRegularExpStablePDE_iff] at h
  obtain ⟨M, α, hM, hα, hbound⟩ := h
  exact not_exp_bound_expGrowth hM hα fun t ht ↦
    hbound (expGrowthState 0) expGrowthState expGrowthDeriv
      (expGrowthState_in_domain le_rfl) expGrowth_isClassicalPDESolution
      expGrowth_hasEverywherePDEDomainDeriv t ht

/-- Refutation of `IsRegularExpStablePDE` for $\dot{x} = 2s\,\partial_s x$, $x(t, 1) = 0$. -/
theorem expGrowth_not_regularExpStablePDE :
    ¬ IsRegularExpStablePDE expGrowthBoundaryParams expGrowthDynamicsParams := by
  intro h
  rw [isRegularExpStablePDE_iff] at h
  obtain ⟨M, α, hM, hα, hbound⟩ := h
  have hreg : HasPDEDomainDeriv expGrowthBoundaryParams expGrowthDeriv := by
    rw [hasPDEDomainDeriv_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact (hasEverywherePDEDomainDeriv_iff _ _).mp expGrowth_hasEverywherePDEDomainDeriv t ht
  exact not_exp_bound_expGrowth hM hα fun t ht ↦
    hbound (expGrowthState 0) expGrowthState (expGrowthState_in_domain le_rfl)
      ((satisfiesRegularPDE_iff _ _ _ _).mpr ⟨expGrowthDeriv, expGrowth_isPDESolution, hreg⟩)
      t ht

end Papers.arxiv_2212_08119
