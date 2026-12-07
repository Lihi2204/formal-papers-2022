module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Terry Haut, Beth
   Wingate, "Multilevel Parareal Algorithm with Averaging for Oscillatory Problems",
   arXiv:2211.17239, https://arxiv.org/abs/2211.17239, DOI: https://doi.org/10.1137/23m1547123.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17239.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.OscillatoryDamping
public import PaperLib.NumericalAnalysis.TimeIntegration.ModulationAveraging
public import Mathlib.LinearAlgebra.Trace

import PaperLib.NumericalAnalysis.TimeIntegration.ModulationStability
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Analysis.ODE.Gronwall
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Modulation Bounds, Complexity Optimality, and Model Equations (`arXiv:2211.17239v4`)

Formalization of Sections 4–5 and Appendix B (Lemmas B.1–B.2) of Rosemeier, Haut, and Wingate,
*"Multilevel Parareal Algorithm with Averaging for Oscillatory Problems"* (`arXiv:2211.17239v4`),
under standard Lean axioms:

1. **Appendix B Lemma B.1 (`M₀` Lipschitz bound)**: spatial Lipschitz and `fderiv` norm
   preservation under smooth-kernel averaging (`averagedVecField_sub_norm_le`,
   `averagedVecField_fderiv_norm_le`, `hasFDerivAt_averagedVecField`, `contDiff_averagedVecField`),
   variational-equation bound `‖fderiv ℝ (averagedModulationFlow ...) x‖ ≤ exp (M * t)` via
   `TauCeti.hasDerivAt_fderiv_timeDependentFlow` and Grönwall
   (`norm_fderiv_timeDependentFlow_averaged_le`), exact flow Lipschitz estimate
   `averaged_flow_lipschitz`, and `lemma_10_M0_lipschitz`.
2. **Appendix B Lemma B.2 (`M₁` `O(ε η)` Lipschitz bound)**: slow-time `[0, 1 / ε]` estimate
   `lemma_11_M1_lipschitz_slow` via `NumericalAnalysis.norm_timeDependentFlow_averaged_diff_le`
   with constant independent of `ε` and `η`, and physical-time `[0, 1]` estimate
   `lemma_11_M1_lipschitz_unit`.
3. **Section 4 complexity & optimality**: derivative `hasDerivAt_vCycleStepsReal`, critical-point
   characterization `vCycleStepsReal_deriv_eq_zero_iff`, global minimization
   `vCycleStepsReal_optimal_le`, and total V-cycle RHS evaluation bound
   `vCycleLevelRhsEvals_sum_le`.
4. **Section 5 benchmark ODE/PDE systems**: exact solutions (`hasDerivAt_singleScaleExact`,
   `hasDerivAt_oscScalarExact`), averaged damping factorization and decay
   (`averagedVecField_oscScalarRHS`, `norm_averagedVecField_oscScalarRHS_le_pow`), three-scale
   modulation equivalence (`threeScale_modulation_equiv`), swinging spring trace/spectrum/Table 4
   complexity (`trace_swingingSpringLinear_eq_zero`, `swingingSpringLinear_sq_apply`,
   `swingingSpring_threeLevel_lt_twoLevel`), and 1D RSWE initial-height normalization and
   two- vs. three-level complexity comparisons (`rswe_exists_normalized_init`,
   `rswe_F1_complexity_advantage`, `rswe_F001_complexity_advantage`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2211_17239

/-! ### 1. Appendix B Lemma B.1: `M₀` Lipschitz Continuity via the Variational Equation -/

section AppendixBLemma10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma slowRescaledAvgVecField_one (N : ℝ → E → E) (η : ℝ) :
    slowRescaledAvgVecField N 1 η = NumericalAnalysis.averagedVecField N η := by
  ext τ x
  simp only [slowRescaledAvgVecField_apply, one_smul]

/-- Spatial Lipschitz bound preserved by `NumericalAnalysis.averagedVecField` from a uniform bound
on the spatial Fréchet derivative `DN` of `N`. -/
theorem averagedVecField_sub_norm_le {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {M : ℝ}
    (hcont : Continuous fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) (η t : ℝ) (x y : E) :
    ‖NumericalAnalysis.averagedVecField N η t x - NumericalAnalysis.averagedVecField N η t y‖ ≤
      M * ‖x - y‖ := by
  have hlip_pt : ∀ τ u v, ‖N τ u - N τ v‖ ≤ M * ‖u - v‖ := fun τ u v ↦
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ ↦ (hfderiv τ w).hasFDerivWithinAt) (fun w _ ↦ hDN_bnd τ w)
      (Set.mem_univ v) (Set.mem_univ u)
  by_cases hη : 0 ≤ η
  · exact NumericalAnalysis.norm_averagedVecField_sub_le (a := t - η / 2) (b := t + η / 2)
      hcont.continuousOn (fun τ _ u _ v _ ↦ hlip_pt τ u v) hη (by linarith) le_rfl
      (Set.mem_univ x) (Set.mem_univ y)
  · have hη_lt : η < 0 := lt_of_not_ge hη
    simp only [NumericalAnalysis.averagedVecField_def, not_lt.mpr hη_lt.le, ↓reduceIte]
    exact hlip_pt t x y

/-- Operator norm bound `‖fderiv ℝ (averagedVecField N η t) x‖ ≤ M` under a uniform spatial
derivative bound `‖DN τ x‖ ≤ M`. -/
theorem averagedVecField_fderiv_norm_le {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {M : ℝ}
    (hcont : Continuous fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) (η t : ℝ) (x : E) :
    ‖fderiv ℝ (NumericalAnalysis.averagedVecField N η t) x‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (DN 0 (0 : E))).trans (hDN_bnd 0 0)
  have hlip : LipschitzWith (Real.toNNReal M) (NumericalAnalysis.averagedVecField N η t) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa only [dist_eq_norm, Real.coe_toNNReal M hM] using
      averagedVecField_sub_norm_le hcont hfderiv hDN_bnd η t u v
  simpa only [Real.coe_toNNReal M hM] using norm_fderiv_le_of_lipschitz ℝ hlip

/-- Exact spatial Fréchet derivative under the averaging integral (`0 < η`):
`∂₂ N_η(t, x) = ∫ u in (-1 / 2)..(1 / 2), avgBump u • DN (t + η * u) x`. -/
theorem hasFDerivAt_averagedVecField {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {η : ℝ}
    (hη : 0 < η) (hcont : Continuous fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : Continuous fun p : ℝ × E ↦ DN p.1 p.2) (t : ℝ) (x : E) :
    HasFDerivAt (NumericalAnalysis.averagedVecField N η t)
      (∫ u in (-1 / 2 : ℝ)..(1 / 2), NumericalAnalysis.avgBump u • DN (t + η * u) x) x := by
  let F : E → ℝ → E := fun y u ↦ NumericalAnalysis.avgBump u • N (t + η * u) y
  have hF_deriv : ∀ y u, HasFDerivAt (fun z ↦ F z u)
      (NumericalAnalysis.avgBump u • DN (t + η * u) y) y := fun y u ↦
    (hfderiv (t + η * u) y).const_smul (NumericalAnalysis.avgBump u)
  have hF_fderiv : ∀ y u, fderiv ℝ (fun z ↦ F z u) y =
      NumericalAnalysis.avgBump u • DN (t + η * u) y := fun y u ↦ (hF_deriv y u).fderiv
  have hF_cont : ContinuousOn (Function.uncurry F)
      ((Set.univ : Set E) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine Continuous.continuousOn ?_
    refine (NumericalAnalysis.continuous_avgBump.comp continuous_snd).smul ?_
    exact hcont.comp ((continuous_const.add (continuous_const.mul continuous_snd)).prodMk
      continuous_fst)
  have hF_diff : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      DifferentiableOn ℝ (fun y ↦ F y u) Set.univ := fun u _ y _ ↦
    (hF_deriv y u).differentiableAt.differentiableWithinAt
  have hF'_cont : ContinuousOn (fun p : E × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      ((Set.univ : Set E) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine Continuous.continuousOn ?_
    have heq : (fun p : E × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) =
        fun p : E × ℝ ↦ NumericalAnalysis.avgBump p.2 • DN (t + η * p.2) p.1 := by
      funext p; exact hF_fderiv p.1 p.2
    rw [heq]
    exact (NumericalAnalysis.continuous_avgBump.comp continuous_snd).smul
      (hDN_cont.comp ((continuous_const.add (continuous_const.mul continuous_snd)).prodMk
        continuous_fst))
  have hmain := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) (x₀ := x) (u := Set.univ) Filter.univ_mem isCompact_Icc
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self hF_cont hF_diff hF'_cont
  have hrew₁ : (fun y : E ↦ ∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2), F y u) =
      NumericalAnalysis.averagedVecField N η t := by
    ext y
    rw [NumericalAnalysis.averagedVecField_eq_normalized N hη,
      intervalIntegral.integral_of_le (by norm_num)]
  have hrew₂ : (∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2), fderiv ℝ (fun y ↦ F y u) x) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), NumericalAnalysis.avgBump u • DN (t + η * u) x := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact hF_fderiv x u
  rwa [hrew₁, hrew₂] at hmain

/-- `C¹` regularity is preserved by `NumericalAnalysis.averagedVecField`. -/
theorem contDiff_averagedVecField {N : ℝ → E → E} (η : ℝ)
    (hN : ContDiff ℝ 1 fun p : ℝ × E ↦ N p.1 p.2) :
    ContDiff ℝ 1 fun p : ℝ × E ↦ NumericalAnalysis.averagedVecField N η p.1 p.2 := by
  by_cases hη : 0 < η
  · have heq : (fun p : ℝ × E ↦ NumericalAnalysis.averagedVecField N η p.1 p.2) =
        fun p : ℝ × E ↦ ∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          NumericalAnalysis.avgBump u • N (p.1 + η * u) p.2 := by
      ext p
      rw [NumericalAnalysis.averagedVecField_eq_normalized N hη,
        intervalIntegral.integral_of_le (by norm_num)]
    rw [heq]
    have hf : ContDiff ℝ 1
        (Function.uncurry fun (p : ℝ × E) (u : ℝ) ↦
          NumericalAnalysis.avgBump u • N (p.1 + η * u) p.2) := by
      have hbump : ContDiff ℝ 1 fun q : (ℝ × E) × ℝ ↦ NumericalAnalysis.avgBump q.2 :=
        (NumericalAnalysis.contDiff_avgBump (n := (1 : ℕ∞))).comp contDiff_snd
      have harg : ContDiff ℝ 1 fun q : (ℝ × E) × ℝ ↦ (q.1.1 + η * q.2, q.1.2) := by
        have hp : ContDiff ℝ 1 fun q : (ℝ × E) × ℝ ↦ q.1 := contDiff_fst
        have hq1 : ContDiff ℝ 1 fun q : (ℝ × E) × ℝ ↦ q.1.1 :=
          (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).comp hp
        have hq2 : ContDiff ℝ 1 fun q : (ℝ × E) × ℝ ↦ q.1.2 :=
          (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).comp hp
        exact (hq1.add (contDiff_const.mul contDiff_snd)).prodMk hq2
      exact hbump.smul (hN.comp harg)
    exact hf.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  · have heq : (fun p : ℝ × E ↦ NumericalAnalysis.averagedVecField N η p.1 p.2) =
        fun p : ℝ × E ↦ N p.1 p.2 := by
      ext p
      simp [NumericalAnalysis.averagedVecField_def, hη]
    rw [heq]
    exact hN

private lemma norm_fderiv_timeDependentFlow_le [CompleteSpace E]
    {v : ℝ → E → E} {M : ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)
    (hbnd : ∀ τ x, ‖fderiv ℝ (v τ) x‖ ≤ M) {s t : ℝ} (hst : s ≤ t) (x : E) :
    ‖fderiv ℝ (TauCeti.timeDependentFlow v hv s t) x‖ ≤ Real.exp (M * (t - s)) := by
  let F : ℝ → (E →L[ℝ] E) := fun u ↦ fderiv ℝ (TauCeti.timeDependentFlow v hv s u) x
  let F' : ℝ → (E →L[ℝ] E) := fun u ↦
    (fderiv ℝ (v u) (TauCeti.timeDependentFlow v hv s u x)).comp (F u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦
    TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hvs s u x
  have hcontF : ContinuousOn F (Set.Icc s t) := fun u _ ↦
    (hderiv u).continuousAt.continuousWithinAt
  have hderivW : ∀ u ∈ Set.Ico s t, HasDerivWithinAt F (F' u) (Set.Ici u) u := fun u _ ↦
    (hderiv u).hasDerivWithinAt
  have hinit : ‖F s‖ ≤ 1 := by
    have hself : TauCeti.timeDependentFlow v hv s s = id :=
      funext (TauCeti.timeDependentFlow_self v hv s)
    dsimp only [F]
    rw [hself, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  have hbound : ∀ u ∈ Set.Ico s t, ‖F' u‖ ≤ M * ‖F u‖ + 0 := fun u _ ↦ by
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hbnd u _) (norm_nonneg _))
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcontF hderivW hinit hbound t
    ⟨hst, le_rfl⟩
  simpa only [gronwallBound_ε0, one_mul] using hgr

/-- Variational-equation Grönwall bound for general `TauCeti.timeDependentFlow`:
for `s ≤ t`,
`‖fderiv ℝ (timeDependentFlow (averagedVecField N η) hNavg s t) x‖ ≤ exp (M * (t - s))`,
depending only on the spatial bound `M` (independent of `η` and `K`). -/
theorem norm_fderiv_timeDependentFlow_averagedVecField_le [CompleteSpace E]
    {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {η M : ℝ} {K : ℝ≥0}
    (hNavg : LipschitzWith K
      (TauCeti.timeDependentSuspension (NumericalAnalysis.averagedVecField N η)))
    (hN_cd : ContDiff ℝ 1 fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) {s t : ℝ} (hst : s ≤ t) (x : E) :
    ‖fderiv ℝ (TauCeti.timeDependentFlow (NumericalAnalysis.averagedVecField N η) hNavg s t) x‖ ≤
      Real.exp (M * (t - s)) :=
  norm_fderiv_timeDependentFlow_le hNavg (contDiff_averagedVecField η hN_cd)
    (fun τ y ↦ averagedVecField_fderiv_norm_le hN_cd.continuous hfderiv hDN_bnd η τ y) hst x

/-- Variational-equation initial-data bound for the slow-time averaged modulation flow:
for `0 ≤ t`, `‖fderiv ℝ (averagedModulationFlow N 1 η hNavg 0 t) x‖ ≤ Real.exp (M * t)`. -/
theorem norm_fderiv_timeDependentFlow_averaged_le [CompleteSpace E]
    {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {η M : ℝ} {K : ℝ≥0}
    (hNavg : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N 1 η)))
    (hN_cd : ContDiff ℝ 1 fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖fderiv ℝ (averagedModulationFlow N 1 η hNavg 0 t) x‖ ≤ Real.exp (M * t) := by
  have hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ slowRescaledAvgVecField N 1 η p.1 p.2 := by
    rw [slowRescaledAvgVecField_one]
    exact contDiff_averagedVecField η hN_cd
  have hbnd : ∀ τ y, ‖fderiv ℝ (slowRescaledAvgVecField N 1 η τ) y‖ ≤ M := fun τ y ↦ by
    have heq : slowRescaledAvgVecField N 1 η τ = NumericalAnalysis.averagedVecField N η τ := by
      ext z; simp only [slowRescaledAvgVecField_apply, one_smul]
    rw [heq]
    exact averagedVecField_fderiv_norm_le hN_cd.continuous hfderiv hDN_bnd η τ y
  have hfun : averagedModulationFlow N 1 η hNavg 0 t =
      TauCeti.timeDependentFlow (slowRescaledAvgVecField N 1 η) hNavg 0 t :=
    funext fun y ↦ averagedModulationFlow_def N 1 η hNavg 0 t y
  rw [hfun]
  simpa only [sub_zero] using
    norm_fderiv_timeDependentFlow_le hNavg hvs hbnd ht x

/-- Initial-data divergence bound for the slow-time averaged modulation flow:
`‖φ̄_t(v₀) - φ̄_t(w₀)‖ ≤ exp (M * t) * ‖v₀ - w₀‖` for `0 ≤ t`. -/
theorem averaged_flow_lipschitz [CompleteSpace E]
    {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {η M : ℝ} {K : ℝ≥0}
    (hNavg : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N 1 η)))
    (hN_cd : ContDiff ℝ 1 fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (v₀ w₀ : E) :
    ‖averagedModulationFlow N 1 η hNavg 0 t v₀ -
        averagedModulationFlow N 1 η hNavg 0 t w₀‖ ≤
      Real.exp (M * t) * ‖v₀ - w₀‖ := by
  have hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ slowRescaledAvgVecField N 1 η p.1 p.2 := by
    rw [slowRescaledAvgVecField_one]
    exact contDiff_averagedVecField η hN_cd
  have hfun : averagedModulationFlow N 1 η hNavg 0 t =
      TauCeti.timeDependentFlow (slowRescaledAvgVecField N 1 η) hNavg 0 t :=
    funext fun y ↦ averagedModulationFlow_def N 1 η hNavg 0 t y
  have hdiff : Differentiable ℝ (averagedModulationFlow N 1 η hNavg 0 t) := by
    rw [hfun]; exact TauCeti.differentiable_timeDependentFlow hNavg hvs 0 t
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ ↦ norm_fderiv_timeDependentFlow_averaged_le hNavg hN_cd hfderiv hDN_bnd ht x)
    (Set.mem_univ w₀) (Set.mem_univ v₀)

/-- Combining the coarse-solver defect bound
`‖M₀(v₀) - M₀(w₀)‖ ≤ ΔT^(p+1) * L * ‖φ̄_t(v₀) - φ̄_t(w₀)‖` with `averaged_flow_lipschitz`,
`modErrorM0` is Lipschitz continuous in the first argument with constant
`ΔT^(p+1) * L * exp (M * t)`. -/
theorem lemma_10_M0_lipschitz [CompleteSpace E]
    {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {η M ΔT L : ℝ} {p : ℕ} {K : ℝ≥0}
    (hNavg : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N 1 η)))
    (hN_cd : ContDiff ℝ 1 fun p : ℝ × E ↦ N p.1 p.2)
    (hfderiv : ∀ τ x, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_bnd : ∀ τ x, ‖DN τ x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (hΔT : 0 ≤ ΔT) (hL : 0 ≤ L) (Gbar : E → E) {v₀ w₀ : E}
    (hGbar : ‖modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar v₀ -
        modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar w₀‖ ≤
      ΔT ^ (p + 1) * L *
        ‖averagedModulationFlow N 1 η hNavg 0 t v₀ -
          averagedModulationFlow N 1 η hNavg 0 t w₀‖) :
    ‖modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar v₀ -
        modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar w₀‖ ≤
      ΔT ^ (p + 1) * L * Real.exp (M * t) * ‖v₀ - w₀‖ := by
  have hflow := averaged_flow_lipschitz hNavg hN_cd hfderiv hDN_bnd ht v₀ w₀
  have hcoeff : 0 ≤ ΔT ^ (p + 1) * L := mul_nonneg (pow_nonneg hΔT _) hL
  calc
    ‖modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar v₀ -
        modErrorM0 (averagedModulationFlow N 1 η hNavg 0 t) Gbar w₀‖
        ≤ ΔT ^ (p + 1) * L *
            ‖averagedModulationFlow N 1 η hNavg 0 t v₀ -
              averagedModulationFlow N 1 η hNavg 0 t w₀‖ := hGbar
    _ ≤ ΔT ^ (p + 1) * L * (Real.exp (M * t) * ‖v₀ - w₀‖) :=
          mul_le_mul_of_nonneg_left hflow hcoeff
    _ = ΔT ^ (p + 1) * L * Real.exp (M * t) * ‖v₀ - w₀‖ := by ring

end AppendixBLemma10

/-! ### 2. Appendix B Lemma B.2: `O(ε η)` Lipschitz Continuity of `M₁` -/

section AppendixBLemma11

/-- Uniform `ε`- and `η`-independent constant `C(M, K₁, K₂)` for the `O(ε η)` Lipschitz
estimate of `modErrorM1` on `t ∈ [0, 1 / ε]` (slow time) / `t ∈ [0, 1]` (physical time). -/
noncomputable def modErrorM1LipschitzConst (M K₁ K₂ : ℝ) : ℝ :=
  Real.exp (2 * K₁) *
    (K₁ + (1 / 2 : ℝ) * (K₁ ^ 2 + 2 * K₂ * M) +
      2 * K₂ * M * (1 + (1 / 2 : ℝ) * K₁) * Real.exp K₁)

lemma modErrorM1LipschitzConst_def (M K₁ K₂ : ℝ) :
    modErrorM1LipschitzConst M K₁ K₂ =
      Real.exp (2 * K₁) *
        (K₁ + (1 / 2 : ℝ) * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * K₂ * M * (1 + (1 / 2 : ℝ) * K₁) * Real.exp K₁) := by rfl

lemma modErrorM1LipschitzConst_nonneg {M K₁ K₂ : ℝ} (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    0 ≤ modErrorM1LipschitzConst M K₁ K₂ := by
  dsimp only [modErrorM1LipschitzConst]
  positivity

/-- Slow-time `O(ε η)` Lipschitz bound for `modErrorM1` on `t ∈ [0, 1 / ε]`: since
`ε * K₁ * (1 / ε) = K₁` for `ε > 0`, the prefactor `modErrorM1LipschitzConst M K₁ K₂` is
independent of `ε` and `η`. -/
theorem lemma_11_M1_lipschitz_slow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {ε η M K₁ K₂ : ℝ}
    {K_susp K_avg : ℝ≥0}
    (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hN : LipschitzWith K_susp (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (hNavg : LipschitzWith K_avg (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (1 / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2),
      ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (v₀ w₀ : E) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / ε),
      ‖modErrorM1 (modulationFlow N ε hN 0 t) (averagedModulationFlow N ε η hNavg 0 t) v₀ -
          modErrorM1 (modulationFlow N ε hN 0 t) (averagedModulationFlow N ε η hNavg 0 t) w₀‖ ≤
        modErrorM1LipschitzConst M K₁ K₂ * ε * η * ‖v₀ - w₀‖ := by
  intro t ht
  have hT : 0 ≤ (1 / ε : ℝ) := by positivity
  have hdiff := NumericalAnalysis.norm_timeDependentFlow_averaged_diff_le
    hT hε.le hη hM hK₁ hK₂ hN hNavg hcont hbnd hfderiv hDN_cont hDN_bnd hDN_lip v₀ w₀ t ht
  have hεT : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
  have hεKT : ε * K₁ * (1 / ε) = K₁ := by
    rw [mul_right_comm, hεT, one_mul]
  have hεKt : ε * K₁ * t ≤ K₁ := by
    calc ε * K₁ * t ≤ ε * K₁ * (1 / ε) :=
          mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hε.le hK₁)
      _ = K₁ := hεKT
  have hexp_le : Real.exp (ε * K₁ * t) ≤ Real.exp K₁ := Real.exp_le_exp.mpr hεKt
  have hlhs : modErrorM1 (modulationFlow N ε hN 0 t)
        (averagedModulationFlow N ε η hNavg 0 t) v₀ -
      modErrorM1 (modulationFlow N ε hN 0 t)
        (averagedModulationFlow N ε η hNavg 0 t) w₀ =
      (TauCeti.timeDependentFlow (fun τ x ↦ ε • N τ x) hN 0 t v₀ -
          TauCeti.timeDependentFlow
            (fun τ x ↦ ε • NumericalAnalysis.averagedVecField N η τ x) hNavg 0 t v₀) -
        (TauCeti.timeDependentFlow (fun τ x ↦ ε • N τ x) hN 0 t w₀ -
          TauCeti.timeDependentFlow
            (fun τ x ↦ ε • NumericalAnalysis.averagedVecField N η τ x) hNavg 0 t w₀) := by
    simp only [modErrorM1_apply, modulationFlow_def, averagedModulationFlow_def]; rfl
  rw [hlhs]
  refine hdiff.trans ?_
  have hC_eq : Real.exp (ε * K₁ * (1 / ε)) *
      (K₁ + (1 / 2 : ℝ) * ε * (1 / ε) * (K₁ ^ 2 + 2 * K₂ * M) +
        2 * ε * (1 / ε) * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * (1 / ε)) *
          Real.exp (ε * K₁ * (1 / ε))) * Real.exp K₁ =
      modErrorM1LipschitzConst M K₁ K₂ := by
    dsimp only [modErrorM1LipschitzConst]
    rw [show (2 : ℝ) * K₁ = K₁ + K₁ by ring, Real.exp_add]
    field_simp [hε.ne']
  have hC_nn : 0 ≤ ε * η * ‖v₀ - w₀‖ * Real.exp (ε * K₁ * (1 / ε)) *
      (K₁ + (1 / 2 : ℝ) * ε * (1 / ε) * (K₁ ^ 2 + 2 * K₂ * M) +
        2 * ε * (1 / ε) * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * (1 / ε)) *
          Real.exp (ε * K₁ * (1 / ε))) := by positivity
  calc
    ε * η * ‖v₀ - w₀‖ * Real.exp (ε * K₁ * (1 / ε)) *
        (K₁ + (1 / 2 : ℝ) * ε * (1 / ε) * (K₁ ^ 2 + 2 * K₂ * M) +
          2 * ε * (1 / ε) * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * (1 / ε)) *
            Real.exp (ε * K₁ * (1 / ε))) *
        Real.exp (ε * K₁ * t)
        ≤ ε * η * ‖v₀ - w₀‖ * Real.exp (ε * K₁ * (1 / ε)) *
            (K₁ + (1 / 2 : ℝ) * ε * (1 / ε) * (K₁ ^ 2 + 2 * K₂ * M) +
              2 * ε * (1 / ε) * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * (1 / ε)) *
                Real.exp (ε * K₁ * (1 / ε))) *
            Real.exp K₁ := mul_le_mul_of_nonneg_left hexp_le hC_nn
    _ = (Real.exp (ε * K₁ * (1 / ε)) *
          (K₁ + (1 / 2 : ℝ) * ε * (1 / ε) * (K₁ ^ 2 + 2 * K₂ * M) +
            2 * ε * (1 / ε) * K₂ * M * (1 + (1 / 2 : ℝ) * ε * K₁ * (1 / ε)) *
              Real.exp (ε * K₁ * (1 / ε))) * Real.exp K₁) * ε * η * ‖v₀ - w₀‖ := by ring
    _ = modErrorM1LipschitzConst M K₁ K₂ * ε * η * ‖v₀ - w₀‖ := by rw [hC_eq]

private lemma lipschitzWith_timeDependentSuspension_slow_of_physical {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℝ → E → E} {ε : ℝ} (hε : ε ≠ 0)
    {K_phys : ℝ≥0}
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x)) :
    LipschitzWith (Real.toNNReal |ε| * K_phys * max (Real.toNNReal |ε|) 1)
      (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
    slowRescaledVecField_apply, slowRescaledVecField_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  have hdist := hphys.dist_le_mul (ε * τ₁, x₁) (ε * τ₂, x₂)
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hdist
  dsimp only at hdist
  rw [mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε] at hdist
  have hmax : dist (ε * τ₁, x₁) (ε * τ₂, x₂) ≤ max |ε| 1 * dist (τ₁, x₁) (τ₂, x₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) (by positivity)
    · exact (le_max_right |τ₁ - τ₂| (dist x₁ x₂)).trans
        (le_mul_of_one_le_left (le_trans dist_nonneg (le_max_right _ _)) (le_max_right _ _))
  have hmul : |ε| * ‖N τ₁ x₁ - N τ₂ x₂‖ ≤
      |ε| * ((K_phys : ℝ) * (max |ε| 1 * dist (τ₁, x₁) (τ₂, x₂))) :=
    mul_le_mul_of_nonneg_left
      (hdist.trans (mul_le_mul_of_nonneg_left hmax K_phys.2)) (abs_nonneg ε)
  refine hmul.trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_max, Real.coe_toNNReal |ε| (abs_nonneg ε),
    NNReal.coe_one]
  ring

/-- Physical-time `[0, 1]` `O(ε η)` Lipschitz bound for `modErrorM1` via
`timeDependentFlow_physical_eq_slow` and `timeDependentFlow_avg_physical_eq_slow`. -/
theorem lemma_11_M1_lipschitz_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℝ → E → E} {DN : ℝ → E → E →L[ℝ] E} {ε η M K₁ K₂ : ℝ}
    {K_phys K_phys_avg : ℝ≥0}
    (hε : 0 < ε) (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hphys_avg : LipschitzWith K_phys_avg
      (TauCeti.timeDependentSuspension fun t x ↦ NumericalAnalysis.averagedVecField N η (t / ε) x))
    (hcont : ContinuousOn (fun p : ℝ × E ↦ N p.1 p.2)
      (Set.Icc (-η / 2) (1 / ε + η / 2) ×ˢ Set.univ))
    (hbnd : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, ‖N τ x‖ ≤ M)
    (hfderiv : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, HasFDerivAt (N τ) (DN τ x) x)
    (hDN_cont : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), Continuous (DN τ))
    (hDN_bnd : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2), ∀ x : E, ‖DN τ x‖ ≤ K₁)
    (hDN_lip : ∀ τ ∈ Set.Icc (-η / 2) (1 / ε + η / 2),
      ∀ u v : E, ‖DN τ u - DN τ v‖ ≤ K₂ * ‖u - v‖)
    (v₀ w₀ : E) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖modErrorM1
            (TauCeti.timeDependentFlow (fun τ x ↦ N (τ / ε) x) hphys 0 t)
            (TauCeti.timeDependentFlow
              (fun τ x ↦ NumericalAnalysis.averagedVecField N η (τ / ε) x) hphys_avg 0 t) v₀ -
          modErrorM1
            (TauCeti.timeDependentFlow (fun τ x ↦ N (τ / ε) x) hphys 0 t)
            (TauCeti.timeDependentFlow
              (fun τ x ↦ NumericalAnalysis.averagedVecField N η (τ / ε) x) hphys_avg 0 t) w₀‖ ≤
        modErrorM1LipschitzConst M K₁ K₂ * ε * η * ‖v₀ - w₀‖ := by
  intro t ht
  have hslow := lipschitzWith_timeDependentSuspension_slow_of_physical hε.ne' hphys
  have hslow_avg :
      LipschitzWith (Real.toNNReal |ε| * K_phys * max (Real.toNNReal |ε|) 1)
        (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)) :=
    NumericalAnalysis.lipschitzWith_timeDependentSuspension_smul_averagedVecField N ε η hslow
  have ht_slow : t / ε ∈ Set.Icc (0 : ℝ) (1 / ε) :=
    ⟨div_nonneg ht.1 hε.le, div_le_div_of_nonneg_right ht.2 hε.le⟩
  have hbound := lemma_11_M1_lipschitz_slow hε hη hM hK₁ hK₂ hslow hslow_avg hcont hbnd
    hfderiv hDN_cont hDN_bnd hDN_lip v₀ w₀ (t / ε) ht_slow
  have h1 : ∀ u : E, TauCeti.timeDependentFlow (fun τ x ↦ N (τ / ε) x) hphys 0 t u =
      modulationFlow N ε hslow 0 (t / ε) u := fun u ↦ by
    rw [modulationFlow_def]
    simpa only [zero_div] using timeDependentFlow_physical_eq_slow N hε.ne' hphys hslow 0 t u
  have h2 : ∀ u : E, TauCeti.timeDependentFlow
        (fun τ x ↦ NumericalAnalysis.averagedVecField N η (τ / ε) x) hphys_avg 0 t u =
      averagedModulationFlow N ε η hslow_avg 0 (t / ε) u := fun u ↦ by
    rw [averagedModulationFlow_def]
    simpa only [zero_div] using
      timeDependentFlow_avg_physical_eq_slow N hε.ne' η hphys_avg hslow_avg 0 t u
  simpa only [modErrorM1_apply, h1, h2] using hbound

end AppendixBLemma11

/-! ### 3. Section 4: V-Cycle Complexity Optimization and RHS Evaluation Bounds -/

section ComplexityOptimality

/-- Derivative of the continuous V-cycle step count `vCycleStepsReal L X̃` with respect to the
coarsening factor `N ≠ 0` (`L ≥ 2`). -/
theorem hasDerivAt_vCycleStepsReal {L : ℕ} (hL : 2 ≤ L) (Xtilde : ℝ) {N : ℝ} (hN : N ≠ 0) :
    HasDerivAt (vCycleStepsReal L Xtilde)
      (2 * (L : ℝ) - 3 - 2 * ((L : ℝ) - 1) * Xtilde / N ^ L) N := by
  have hL_not_le : ¬ L ≤ 1 := by omega
  let m : ℕ := L - 1
  have hm_eq : m + 1 = L := Nat.sub_add_cancel (by omega)
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ m) ((m : ℝ) * N ^ (m - 1)) N := by
    simpa only [Nat.cast_id] using hasDerivAt_pow m N
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ m)⁻¹)
      (-((m : ℝ) * N ^ (m - 1)) / (N ^ m) ^ 2) N :=
    hpow.inv (pow_ne_zero m hN)
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 * (L : ℝ) - 3) * x) (2 * (L : ℝ) - 3) N := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id' N).const_mul (2 * (L : ℝ) - 3)
  have hsum := hlin.add (hinv.const_mul (2 * Xtilde))
  have hsum' : HasDerivAt (vCycleStepsReal L Xtilde)
      (2 * (L : ℝ) - 3 + 2 * Xtilde * (-((m : ℝ) * N ^ (m - 1)) / (N ^ m) ^ 2)) N := by
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [vCycleStepsReal_of_two_le hL, div_eq_mul_inv]
    ring
  refine hsum'.congr_deriv ?_
  have hm_cast : (m : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow_sq : (N ^ m) ^ 2 = N ^ (m - 1) * N ^ L := by
    calc (N ^ m) ^ 2 = N ^ m * N ^ m := sq (N ^ m)
      _ = N ^ (m + m) := (pow_add N m m).symm
      _ = N ^ ((m - 1) + (m + 1)) := by congr 1; omega
      _ = N ^ (m - 1) * N ^ L := by rw [pow_add, hm_eq]
  have hm1_ne : N ^ (m - 1) ≠ 0 := pow_ne_zero _ hN
  have hL_ne : N ^ L ≠ 0 := pow_ne_zero _ hN
  rw [hm_cast, hpow_sq]
  field_simp
  ring

/-- Positivity of `optimalCoarseningFactor L Xtilde` for `L ≥ 2` and `Xtilde > 0`. -/
theorem optimalCoarseningFactor_pos {L : ℕ} (hL : 2 ≤ L) {Xtilde : ℝ} (hX : 0 < Xtilde) :
    0 < optimalCoarseningFactor L Xtilde := by
  rw [optimalCoarseningFactor_def]
  have h2L3 : (0 : ℝ) < 2 * (L : ℝ) - 3 := by
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  exact Real.rpow_pos_of_pos (add_pos hX (div_pos hX h2L3)) _

private lemma optimalCoarseningFactor_apply (L : ℕ) (Xtilde : ℝ) :
    optimalCoarseningFactor L Xtilde =
      (Xtilde + Xtilde / (2 * (L : ℝ) - 3)) ^ ((1 : ℝ) / (L : ℝ)) :=
  optimalCoarseningFactor_def L Xtilde

/-- Power identity `(optimalCoarseningFactor L Xtilde) ^ L = Xtilde + Xtilde / (2 * L - 3)`. -/
theorem optimalCoarseningFactor_pow {L : ℕ} (hL : 2 ≤ L) {Xtilde : ℝ} (hX : 0 < Xtilde) :
    optimalCoarseningFactor L Xtilde ^ L = Xtilde + Xtilde / (2 * (L : ℝ) - 3) := by
  have h2L3 : (0 : ℝ) < 2 * (L : ℝ) - 3 := by
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hbase : 0 ≤ Xtilde + Xtilde / (2 * (L : ℝ) - 3) := (add_pos hX (div_pos hX h2L3)).le
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [optimalCoarseningFactor_apply, ← Real.rpow_natCast, ← Real.rpow_mul hbase,
    one_div_mul_cancel hL_ne, Real.rpow_one]

/-- Critical-point characterization: for `L ≥ 2`, `X̃ > 0`, `N > 0`, `f_L'(N) = 0` holds if and
only if `N = optimalCoarseningFactor L X̃`. -/
theorem vCycleStepsReal_deriv_eq_zero_iff {L : ℕ} (hL : 2 ≤ L) {Xtilde N : ℝ}
    (hX : 0 < Xtilde) (hN : 0 < N) :
    2 * (L : ℝ) - 3 - 2 * ((L : ℝ) - 1) * Xtilde / N ^ L = 0 ↔
      N = optimalCoarseningFactor L Xtilde := by
  have h2L3 : (0 : ℝ) < 2 * (L : ℝ) - 3 := by
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hNL_ne : N ^ L ≠ 0 := (pow_pos hN L).ne'
  have hopt_pos : 0 < optimalCoarseningFactor L Xtilde := optimalCoarseningFactor_pos hL hX
  have hopt_pow : optimalCoarseningFactor L Xtilde ^ L = Xtilde + Xtilde / (2 * (L : ℝ) - 3) :=
    optimalCoarseningFactor_pow hL hX
  have hcoeff_pow : (2 * (L : ℝ) - 3) * optimalCoarseningFactor L Xtilde ^ L =
      2 * ((L : ℝ) - 1) * Xtilde := by
    rw [hopt_pow]
    field_simp
    ring
  constructor
  · intro hzero
    have hmul : (2 * (L : ℝ) - 3) * N ^ L = 2 * ((L : ℝ) - 1) * Xtilde := by
      have hsub := sub_eq_zero.mp hzero
      rw [eq_div_iff hNL_ne] at hsub
      exact hsub
    have hpow_eq : N ^ L = optimalCoarseningFactor L Xtilde ^ L := by
      apply mul_left_cancel₀ h2L3.ne'
      rw [hmul, hcoeff_pow]
    exact (pow_left_inj₀ hN.le hopt_pos.le (by omega)).mp hpow_eq
  · intro hEq
    subst hEq
    rw [sub_eq_zero, eq_div_iff (pow_pos hopt_pos L).ne']
    exact hcoeff_pow

/-- Global optimality of `optimalCoarseningFactor L X̃`: for `L ≥ 2`, `X̃ > 0`, and all `N > 0`,
`f_L(N_opt) ≤ f_L(N)`. -/
theorem vCycleStepsReal_optimal_le {L : ℕ} (hL : 2 ≤ L) {Xtilde N : ℝ}
    (hX : 0 < Xtilde) (hN : 0 < N) :
    vCycleStepsReal L Xtilde (optimalCoarseningFactor L Xtilde) ≤
      vCycleStepsReal L Xtilde N := by
  let Nopt : ℝ := optimalCoarseningFactor L Xtilde
  have hopt_pos : 0 < Nopt := optimalCoarseningFactor_pos hL hX
  have h2L3 : (0 : ℝ) < 2 * (L : ℝ) - 3 := by
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hcoeff_pow : (2 * (L : ℝ) - 3) * Nopt ^ L = 2 * ((L : ℝ) - 1) * Xtilde := by
    rw [optimalCoarseningFactor_pow hL hX]
    field_simp
    ring
  let f' : ℝ → ℝ := fun x ↦ 2 * (L : ℝ) - 3 - 2 * ((L : ℝ) - 1) * Xtilde / x ^ L
  have hf'_sign : ∀ {x : ℝ}, 0 < x →
      f' x = (2 * (L : ℝ) - 3) * (x ^ L - Nopt ^ L) / x ^ L := fun {x} hx ↦ by
    dsimp only [f']
    have hxL_ne : x ^ L ≠ 0 := (pow_pos hx L).ne'
    rw [← hcoeff_pow]
    field_simp
  rcases le_or_gt N Nopt with hle | hlt
  · have hanti : AntitoneOn (vCycleStepsReal L Xtilde) (Set.Ioc 0 Nopt) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ioc 0 Nopt) ?_ ?_ ?_
      · intro x hx
        exact (hasDerivAt_vCycleStepsReal hL Xtilde hx.1.ne').continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_vCycleStepsReal hL Xtilde hx.1.ne').hasDerivWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [hf'_sign hx.1]
        have hpow_le : x ^ L ≤ Nopt ^ L := pow_le_pow_left₀ hx.1.le hx.2.le L
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos h2L3.le (sub_nonpos.mpr hpow_le))
          (pow_pos hx.1 L).le
    exact hanti ⟨hN, hle⟩ ⟨hopt_pos, le_rfl⟩ hle
  · have hmono : MonotoneOn (vCycleStepsReal L Xtilde) (Set.Ici Nopt) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici Nopt) ?_ ?_ ?_
      · intro x hx
        have hx_pos : 0 < x := hopt_pos.trans_le hx
        exact (hasDerivAt_vCycleStepsReal hL Xtilde hx_pos.ne').continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := hopt_pos.trans hx
        exact (hasDerivAt_vCycleStepsReal hL Xtilde hx_pos.ne').hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx_pos : 0 < x := hopt_pos.trans hx
        rw [hf'_sign hx_pos]
        have hpow_le : Nopt ^ L ≤ x ^ L := pow_le_pow_left₀ hopt_pos.le hx.le L
        exact div_nonneg (mul_nonneg h2L3.le (sub_nonneg.mpr hpow_le)) (pow_pos hx_pos L).le
    exact hmono le_rfl hlt.le hlt.le

private lemma geom_sum_inv_lt {N : ℝ} (hN : 1 < N) (m : ℕ) :
    ∑ l ∈ Finset.range m, (N⁻¹) ^ l < N / (N - 1) := by
  have hN_pos : 0 < N := by linarith
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hinv_lt : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  have h1m_pos : 0 < 1 - N⁻¹ := sub_pos.mpr hinv_lt
  rw [geom_sum_eq hinv_lt.ne m]
  have hrew : ((N⁻¹) ^ m - 1) / (N⁻¹ - 1) = (1 - (N⁻¹) ^ m) / (1 - N⁻¹) := by
    calc ((N⁻¹) ^ m - 1) / (N⁻¹ - 1)
        = -((N⁻¹) ^ m - 1) / -(N⁻¹ - 1) := (neg_div_neg_eq _ _).symm
      _ = (1 - (N⁻¹) ^ m) / (1 - N⁻¹) := by ring
  rw [hrew]
  calc (1 - (N⁻¹) ^ m) / (1 - N⁻¹)
      < 1 / (1 - N⁻¹) :=
        div_lt_div_of_pos_right (sub_lt_self 1 (pow_pos hinv_pos m)) h1m_pos
    _ = N / (N - 1) := by field_simp

/-- Geometric right-hand-side evaluation bound for V-cycle multilevel Parareal: for `N > 1` and
`X̃ ≥ 0`, `∑ l < L, vCycleLevelRhsEvals X̃ N l ≤ X̃ * (1 + 2 / (N - 1))`. -/
theorem vCycleLevelRhsEvals_sum_le {Xtilde N : ℝ} (hX : 0 ≤ Xtilde) (hN : 1 < N) (L : ℕ) :
    ∑ l ∈ Finset.range L, vCycleLevelRhsEvals Xtilde N l ≤
      Xtilde * (1 + 2 / (N - 1)) := by
  have hN_pos : 0 < N := by linarith
  have hNm1_pos : 0 < N - 1 := sub_pos.mpr hN
  cases L with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
  | succ m =>
      rw [Finset.sum_range_succ', vCycleLevelRhsEvals_zero]
      have hrew : ∑ l ∈ Finset.range m, vCycleLevelRhsEvals Xtilde N (l + 1) =
          (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [vCycleLevelRhsEvals_succ, pow_succ', inv_pow]
        ring
      rw [hrew]
      have hmul : (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l ≤
          2 * Xtilde / (N - 1) := by
        calc (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l
            ≤ (2 * Xtilde / N) * (N / (N - 1)) :=
              mul_le_mul_of_nonneg_left (geom_sum_inv_lt hN m).le (by positivity)
          _ = 2 * Xtilde / (N - 1) := by field_simp
      linarith [show Xtilde + 2 * Xtilde / (N - 1) = Xtilde * (1 + 2 / (N - 1)) by ring]

/-- Strict `< 3 * X̃` V-cycle RHS evaluation bound for coarsening factor `N ≥ 2` and `X̃ > 0`. -/
theorem vCycleLevelRhsEvals_sum_lt_three_mul {Xtilde N : ℝ} (hX : 0 < Xtilde) (hN : 2 ≤ N)
    (L : ℕ) :
    ∑ l ∈ Finset.range L, vCycleLevelRhsEvals Xtilde N l < 3 * Xtilde := by
  have h1N : 1 < N := by linarith
  have hN_pos : 0 < N := by linarith
  have hNm1_ge : 1 ≤ N - 1 := by linarith
  cases L with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith
  | succ m =>
      rw [Finset.sum_range_succ', vCycleLevelRhsEvals_zero]
      have hrew : ∑ l ∈ Finset.range m, vCycleLevelRhsEvals Xtilde N (l + 1) =
          (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [vCycleLevelRhsEvals_succ, pow_succ', inv_pow]
        ring
      rw [hrew]
      have hstrict : (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l < 2 * Xtilde := by
        calc (2 * Xtilde / N) * ∑ l ∈ Finset.range m, (N⁻¹) ^ l
            < (2 * Xtilde / N) * (N / (N - 1)) :=
              mul_lt_mul_of_pos_left (geom_sum_inv_lt h1N m) (by positivity)
          _ = 2 * Xtilde / (N - 1) := by field_simp
          _ ≤ 2 * Xtilde := div_le_self (by positivity) hNm1_ge
      linarith

end ComplexityOptimality

/-! ### 4. Section 5: Model Equations, Averaging Factors, and Efficiency Comparisons -/

section ModelExamples

private lemma singleScaleRHS_apply (x : ℝ) : singleScaleRHS x = -x := singleScaleRHS_def x
private lemma singleScaleExact_apply (t : ℝ) : singleScaleExact t = Real.exp (-t) :=
  singleScaleExact_def t
private lemma oscScalarExact_apply (r : ℝ) (w₀ : ℂ) (t : ℝ) :
    oscScalarExact r w₀ t =
      (r : ℂ) * w₀ / (-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
        Complex.I * w₀ + (r : ℂ)) := oscScalarExact_def r w₀ t
private lemma threeScaleRHS_apply (ω : Fin 3 → ℝ) (u : Fin 3 → ℂ) (j : Fin 3) :
    threeScaleRHS ω u j = -(Complex.I * (ω j : ℂ) * u j + u j ^ 2) := threeScaleRHS_def ω u j
private lemma threeScaleModulationRHS_apply (ω : Fin 3 → ℝ) (t : ℝ) (w : Fin 3 → ℂ) (j : Fin 3) :
    threeScaleModulationRHS ω t w j =
      -Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * w j ^ 2 :=
  threeScaleModulationRHS_def ω t w j
private lemma swingingSpringLinear_apply (ωR ωZ : ℝ) (w : Fin 6 → ℝ) :
    swingingSpringLinear ωR ωZ w =
      ![w 1, -(ωR ^ 2) * w 0, w 3, -(ωR ^ 2) * w 2, w 5, -(ωZ ^ 2) * w 4] :=
  swingingSpringLinear_def ωR ωZ w
private lemma rsweRawHeight_apply (x : ℝ) :
    rsweRawHeight x =
      Real.exp (-4 * (x - Real.pi / 4) ^ 2) * Real.sin (3 * (x - Real.pi / 2)) +
        Real.exp (-2 * (x - Real.pi) ^ 2) * Real.sin (8 * (x - Real.pi)) := rsweRawHeight_def x
private lemma rsweInitHeight_apply (c₁ c₀ x : ℝ) :
    rsweInitHeight c₁ c₀ x = c₁ * rsweRawHeight x + c₀ := rsweInitHeight_def c₁ c₀ x

/-- Initial value `singleScaleExact 0 = 1`. -/
@[simp]
theorem singleScaleExact_zero : singleScaleExact 0 = 1 := by
  rw [singleScaleExact_apply, neg_zero, Real.exp_zero]

/-- Exact ODE solution for the single-scale exponential decay problem:
`d/dt (exp (-t)) = -exp (-t)`. -/
theorem hasDerivAt_singleScaleExact (t : ℝ) :
    HasDerivAt singleScaleExact (singleScaleRHS (singleScaleExact t)) t := by
  refine (((hasDerivAt_neg t).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [singleScaleRHS_apply, singleScaleExact_apply]
  ring

/-- Initial value `oscScalarExact r w₀ 0 = w₀` for `r ≠ 0`. -/
@[simp]
theorem oscScalarExact_zero {r : ℝ} (hr : r ≠ 0) (w₀ : ℂ) :
    oscScalarExact r w₀ 0 = w₀ := by
  rw [oscScalarExact_apply]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp [hrC]

/-- Sufficient norm bound `‖w₀‖ < r / 2` guaranteeing the denominator of `oscScalarExact` never
vanishes for any `t : ℝ`. -/
theorem oscScalarExact_denom_ne_zero {r : ℝ} {w₀ : ℂ} (hw₀ : ‖w₀‖ < r / 2) (t : ℝ) :
    -Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
      Complex.I * w₀ + (r : ℂ) ≠ 0 := by
  have hr_pos : 0 < r := by linarith [norm_nonneg w₀]
  have hexp : ‖Complex.exp (Complex.I * ((r * t : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((r * t : ℝ) : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_lt : ‖-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
      Complex.I * w₀‖ < r := by
    calc ‖-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) + Complex.I * w₀‖
        ≤ ‖-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ))‖ +
            ‖Complex.I * w₀‖ := norm_add_le _ _
      _ = ‖w₀‖ + ‖w₀‖ := by
            simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, hexp, mul_one]
      _ < r := by linarith
  intro hzero
  have heq : -Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
      Complex.I * w₀ = -(r : ℂ) := eq_neg_of_add_eq_zero_left hzero
  have hnorm_eq : ‖-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
      Complex.I * w₀‖ = r := by
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  linarith

/-- Exact ODE solution of the oscillatory scalar modulation equation: `oscScalarExact r w₀`
satisfies `dw/dt = -exp (i * r * t) * w^2` wherever its denominator is nonzero. -/
theorem hasDerivAt_oscScalarExact {r : ℝ} {w₀ : ℂ} {t : ℝ}
    (hden : -Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
      Complex.I * w₀ + (r : ℂ) ≠ 0) :
    HasDerivAt (oscScalarExact r w₀) (oscScalarRHS r t (oscScalarExact r w₀ t)) t := by
  let D : ℝ → ℂ := fun τ ↦
    -Complex.I * w₀ * Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) + Complex.I * w₀ + (r : ℂ)
  have harg : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((r * τ : ℝ) : ℂ))
      (Complex.I * (r : ℂ)) t := by
    have hmul : HasDerivAt (fun τ : ℝ ↦ ((r * τ : ℝ) : ℂ)) (r : ℂ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).ofReal_comp
    exact hmul.const_mul Complex.I
  have hexp := harg.cexp
  have hD : HasDerivAt D
      (-Complex.I * w₀ * (Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * (Complex.I * (r : ℂ))))
      t := by
    simpa only [D] using
      ((hexp.const_mul (-Complex.I * w₀)).add_const (Complex.I * w₀)).add_const (r : ℂ)
  have hD' : HasDerivAt D ((r : ℂ) * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ))) t := by
    refine hD.congr_deriv ?_
    calc -Complex.I * w₀ * (Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * (Complex.I * (r : ℂ)))
        = (-(Complex.I * Complex.I)) * (r : ℂ) * w₀ *
            Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) := by ring
      _ = (r : ℂ) * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
  have hdiv := ((hasDerivAt_const t ((r : ℂ) * w₀)).div hD' hden).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine hdiv.congr_deriv ?_
  rw [oscScalarRHS_apply, oscScalarExact_apply]
  dsimp only [D]
  field_simp [hden]
  ring

/-- Exact ODE solution of the oscillatory scalar modulation equation under the global sufficient
condition `‖w₀‖ < r / 2`. -/
theorem hasDerivAt_oscScalarExact_of_norm_lt {r : ℝ} {w₀ : ℂ} (hw₀ : ‖w₀‖ < r / 2) (t : ℝ) :
    HasDerivAt (oscScalarExact r w₀) (oscScalarRHS r t (oscScalarExact r w₀ t)) t :=
  hasDerivAt_oscScalarExact (oscScalarExact_denom_ne_zero hw₀ t)

/-- Exact averaging factorization for the oscillatory scalar modulation right-hand side:
`averagedVecField (oscScalarRHS r) η t w = avgDamping r η * oscScalarRHS r t w`. -/
theorem averagedVecField_oscScalarRHS (r η t : ℝ) (w : ℂ) :
    NumericalAnalysis.averagedVecField (oscScalarRHS r) η t w =
      NumericalAnalysis.avgDamping r η * oscScalarRHS r t w := by
  have heq : oscScalarRHS r =
      fun τ z ↦ (-1 : ℂ) * Complex.exp (Complex.I * ((r * τ : ℝ) : ℂ)) * (z ^ 2) := by
    ext τ z; simp only [oscScalarRHS_apply]; ring
  rw [heq]
  exact NumericalAnalysis.averagedVecField_smul_osc (-1 : ℂ) (fun z ↦ z ^ 2) t w

/-- High-frequency damping decay bound for `averagedVecField (oscScalarRHS r)`:
for `r ≠ 0`, `η > 0`, and any `k : ℕ`,
`‖averagedVecField (oscScalarRHS r) η t w‖ ≤ (avgDampingConst k / (|r| * η) ^ k) * ‖w‖ ^ 2`. -/
theorem norm_averagedVecField_oscScalarRHS_le_pow {r η : ℝ} (hr : r ≠ 0) (hη : 0 < η)
    (k : ℕ) (t : ℝ) (w : ℂ) :
    ‖NumericalAnalysis.averagedVecField (oscScalarRHS r) η t w‖ ≤
      (NumericalAnalysis.avgDampingConst k / (|r| * η) ^ k) * ‖w‖ ^ 2 := by
  rw [averagedVecField_oscScalarRHS, norm_mul]
  have hrhs : ‖oscScalarRHS r t w‖ = ‖w‖ ^ 2 := by
    rw [oscScalarRHS_apply, norm_mul, norm_neg,
      show Complex.I * ((r * t : ℝ) : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_right (NumericalAnalysis.norm_avgDamping_le_pow hr hη k) (sq_nonneg _)

/-- Modulation transformation equivalence for the three-scale quadratic system
`u' = -(i ω u + u²)` (`threeScaleRHS`) and `w_j(t) = exp (i ω_j t) u_j(t)`:
`w' = threeScaleModulationRHS (-ω) t w`. -/
theorem threeScale_modulation_equiv (ω : Fin 3 → ℝ) (u : ℝ → Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt u (threeScaleRHS ω (u t)) t ↔
      HasDerivAt (fun τ j ↦ Complex.exp (Complex.I * ((ω j * τ : ℝ) : ℂ)) * u τ j)
        (threeScaleModulationRHS (-ω) t
          (fun j ↦ Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j)) t := by
  let e : Fin 3 → ℝ → ℂ := fun j τ ↦ Complex.exp (Complex.I * ((ω j * τ : ℝ) : ℂ))
  let em : Fin 3 → ℝ → ℂ := fun j τ ↦ Complex.exp (-Complex.I * ((ω j * τ : ℝ) : ℂ))
  have he_deriv : ∀ j : Fin 3,
      HasDerivAt (e j) (e j t * (Complex.I * (ω j : ℂ))) t := fun j ↦ by
    have hmul : HasDerivAt (fun τ : ℝ ↦ ((ω j * τ : ℝ) : ℂ)) (ω j : ℂ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (ω j)).ofReal_comp
    exact (hmul.const_mul Complex.I).cexp
  have hem_deriv : ∀ j : Fin 3,
      HasDerivAt (em j) (em j t * (-(Complex.I * (ω j : ℂ)))) t := fun j ↦ by
    have hmul : HasDerivAt (fun τ : ℝ ↦ ((ω j * τ : ℝ) : ℂ)) (ω j : ℂ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (ω j)).ofReal_comp
    have hneg : HasDerivAt (fun τ : ℝ ↦ -Complex.I * ((ω j * τ : ℝ) : ℂ))
        (-(Complex.I * (ω j : ℂ))) t :=
      (hmul.const_mul (-Complex.I)).congr_deriv (by ring)
    exact hneg.cexp
  have hee : ∀ j τ, e j τ * em j τ = 1 := fun j τ ↦ by
    dsimp only [e, em]
    rw [← Complex.exp_add, show Complex.I * ((ω j * τ : ℝ) : ℂ) +
      -Complex.I * ((ω j * τ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  constructor
  · intro hu
    rw [hasDerivAt_pi]
    intro j
    have huj : HasDerivAt (fun τ ↦ u τ j) (threeScaleRHS ω (u t) j) t :=
      (hasDerivAt_pi.mp hu) j
    have hprod := ((he_deriv j).mul huj).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hprod.congr_deriv ?_
    rw [threeScaleRHS_apply, threeScaleModulationRHS_apply]
    dsimp only [e, Pi.neg_apply]
    have hexp_neg : Complex.exp (Complex.I * ((-ω j * t : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_neg]
    calc Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * (Complex.I * (ω j : ℂ)) * u t j +
          Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) *
            -(Complex.I * (ω j : ℂ) * u t j + u t j ^ 2)
        = -((1 : ℂ) * Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j ^ 2) := by ring
      _ = -(e j t * em j t * Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j ^ 2) := by
            rw [hee j t]
      _ = -Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j) ^ 2 := by
            dsimp only [e, em]; ring
  · intro hw
    rw [hasDerivAt_pi]
    intro j
    have hwj : HasDerivAt (fun τ ↦ e j τ * u τ j)
        (threeScaleModulationRHS (-ω) t (fun k ↦ e k t * u t k) j) t :=
      (hasDerivAt_pi.mp hw) j
    have hrew : (fun τ ↦ u τ j) =ᶠ[𝓝 t] (em j * fun τ ↦ e j τ * u τ j) :=
      Eventually.of_forall fun τ ↦ by
        dsimp only [Pi.mul_apply]
        rw [← mul_assoc, mul_comm (em j τ) (e j τ), hee j τ, one_mul]
    have hprod := ((hem_deriv j).mul hwj).congr_of_eventuallyEq hrew
    refine hprod.congr_deriv ?_
    rw [threeScaleRHS_apply, threeScaleModulationRHS_apply]
    dsimp only [e, em, Pi.neg_apply]
    have hexp_neg : Complex.exp (Complex.I * ((-ω j * t : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_neg]
    have hcancel : Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) = 1 := by
      rw [mul_comm]; exact hee j t
    calc Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) * -(Complex.I * (ω j : ℂ)) *
          (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j) +
        Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
          (-Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * u t j) ^ 2)
        = -(Complex.I * (ω j : ℂ)) *
            (Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))) * u t j -
            (Complex.exp (-Complex.I * ((ω j * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))) ^ 2 * u t j ^ 2 := by ring
      _ = -(Complex.I * (ω j : ℂ) * u t j + u t j ^ 2) := by
            rw [hcancel]; ring

/-- Exact componentwise averaging formula for `threeScaleModulationRHS ω`:
`(averagedVecField (threeScaleModulationRHS ω) η t w) j = avgDamping (ω j) η * ...`. -/
theorem averagedVecField_threeScaleModulationRHS (ω : Fin 3 → ℝ) (η t : ℝ)
    (w : Fin 3 → ℂ) (j : Fin 3) :
    NumericalAnalysis.averagedVecField (threeScaleModulationRHS ω) η t w j =
      NumericalAnalysis.avgDamping (ω j) η * threeScaleModulationRHS ω t w j := by
  by_cases hη : 0 < η
  · let pj : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ NumericalAnalysis.avgBump u • threeScaleModulationRHS ω (t + η * u) w)
        volume (-1 / 2 : ℝ) (1 / 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine NumericalAnalysis.continuous_avgBump.smul ?_
      rw [continuous_pi_iff]
      intro k
      simp_rw [threeScaleModulationRHS_apply]
      fun_prop
    rw [NumericalAnalysis.averagedVecField_eq_normalized _ hη]
    change pj (∫ u in (-1 / 2 : ℝ)..(1 / 2),
        NumericalAnalysis.avgBump u • threeScaleModulationRHS ω (t + η * u) w) = _
    rw [← pj.intervalIntegral_comp_comm hint]
    have hcomp : (fun u : ℝ ↦
          pj (NumericalAnalysis.avgBump u • threeScaleModulationRHS ω (t + η * u) w)) =
        fun u : ℝ ↦ NumericalAnalysis.avgBump u •
          ((-1 : ℂ) * Complex.exp (Complex.I * ((ω j * (t + η * u) : ℝ) : ℂ)) * w j ^ 2) := by
      ext u
      simp only [pj, ContinuousLinearMap.proj_apply, Pi.smul_apply]
      rw [threeScaleModulationRHS_apply]
      ring_nf
    rw [hcomp, ← NumericalAnalysis.averagedVecField_eq_normalized
      (fun τ z ↦ (-1 : ℂ) * Complex.exp (Complex.I * ((ω j * τ : ℝ) : ℂ)) * z ^ 2) hη,
      threeScaleModulationRHS_apply]
    simpa only [neg_one_mul] using
      NumericalAnalysis.averagedVecField_smul_osc (r := ω j) (η := η) (-1 : ℂ)
        (fun z ↦ z ^ 2) t (w j)
  · simp [NumericalAnalysis.averagedVecField_def, NumericalAnalysis.avgDamping_def, hη]

/-- Componentwise averaging formula for `threeScaleModulationRHS (-ω)` using evenness of
`avgDamping` (`avgDamping (-ω j) η = avgDamping (ω j) η`). -/
theorem averagedVecField_threeScaleModulationRHS_neg (ω : Fin 3 → ℝ) (η t : ℝ)
    (w : Fin 3 → ℂ) (j : Fin 3) :
    NumericalAnalysis.averagedVecField (threeScaleModulationRHS (-ω)) η t w j =
      NumericalAnalysis.avgDamping (ω j) η * threeScaleModulationRHS (-ω) t w j := by
  rw [averagedVecField_threeScaleModulationRHS (-ω) η t w j, Pi.neg_apply,
    NumericalAnalysis.avgDamping_neg_freq]

/-- The swinging spring linear operator is traceless (`tr = 0`). -/
theorem trace_swingingSpringLinear_eq_zero (ωR ωZ : ℝ) :
    LinearMap.trace ℝ (Fin 6 → ℝ) (swingingSpringLinear ωR ωZ) = 0 := by
  let b := Pi.basisFun ℝ (Fin 6)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  have hdiag : ∀ i : Fin 6, LinearMap.toMatrix b b (swingingSpringLinear ωR ωZ) i i = 0 := by
    intro i
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, swingingSpringLinear_apply]
    fin_cases i <;> simp
  simp [hdiag]

/-- Swinging spring linear operator square action:
`L² = diag(-ωR², -ωR², -ωR², -ωR², -ωZ², -ωZ²)`. -/
theorem swingingSpringLinear_sq_apply (ωR ωZ : ℝ) (w : Fin 6 → ℝ) :
    (swingingSpringLinear ωR ωZ ^ 2) w =
      ![-(ωR ^ 2) * w 0, -(ωR ^ 2) * w 1, -(ωR ^ 2) * w 2, -(ωR ^ 2) * w 3,
        -(ωZ ^ 2) * w 4, -(ωZ ^ 2) * w 5] := by
  rw [sq, mul_apply_eq_comp]
  ext i
  rw [swingingSpringLinear_apply, swingingSpringLinear_apply]
  fin_cases i <;> simp

/-- Eigenvalue action of `(swingingSpringLinear ωR ωZ)^2` on the `(x, y)` oscillatory subspace. -/
theorem swingingSpringLinear_sq_xy_eig (ωR ωZ : ℝ) {w : Fin 6 → ℝ}
    (hz : w 4 = 0 ∧ w 5 = 0) :
    (swingingSpringLinear ωR ωZ ^ 2) w = (-(ωR ^ 2)) • w := by
  rw [swingingSpringLinear_sq_apply]
  ext i
  fin_cases i <;> simp [hz.1, hz.2, smul_eq_mul]

/-- Eigenvalue action of `(swingingSpringLinear ωR ωZ)^2` on the `z` oscillatory subspace. -/
theorem swingingSpringLinear_sq_z_eig (ωR ωZ : ℝ) {w : Fin 6 → ℝ}
    (hxy : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0) :
    (swingingSpringLinear ωR ωZ ^ 2) w = (-(ωZ ^ 2)) • w := by
  rw [swingingSpringLinear_sq_apply]
  ext i
  fin_cases i <;> simp [hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2, smul_eq_mul]

/-- Linearized quadratic energy conservation / weighted skew-symmetry of `swingingSpringLinear`. -/
theorem swingingSpringLinear_energy_skew (ωR ωZ : ℝ) (w : Fin 6 → ℝ) :
    ωR ^ 2 * (w 0 * swingingSpringLinear ωR ωZ w 0) +
      w 1 * swingingSpringLinear ωR ωZ w 1 +
      ωR ^ 2 * (w 2 * swingingSpringLinear ωR ωZ w 2) +
      w 3 * swingingSpringLinear ωR ωZ w 3 +
      ωZ ^ 2 * (w 4 * swingingSpringLinear ωR ωZ w 4) +
      w 5 * swingingSpringLinear ωR ωZ w 5 = 0 := by
  rw [swingingSpringLinear_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Three-level versus two-level serial step complexity advantage for the swinging spring
parameters (`N₀ = N₁ = N₂ = 10, k₁ = 2` vs `N₀ = 100, N₁ = 10`):
`threeLevelComplexity 2 k 10 10 10 < twoLevelComplexity 100 10 k` for all `k ≥ 1`. -/
theorem swingingSpring_threeLevel_lt_twoLevel {k : ℕ} (hk : 1 ≤ k) :
    threeLevelComplexity 2 k 10 10 10 < twoLevelComplexity 100 10 k := by
  simp only [threeLevelComplexity_apply, twoLevelComplexity_apply]
  omega

/-- Exact serial step counts comparing two-level `(100, 10, k)` and three-level
`(2, k, 10, 10, 10)` Parareal on the swinging spring benchmark for `k = 1, 2, 3, 4, 5`. -/
theorem swingingSpring_table4 :
    (threeLevelComplexity 2 1 10 10 10 = 70 ∧ twoLevelComplexity 100 10 1 = 120 ∧ 70 < 120) ∧
    (threeLevelComplexity 2 2 10 10 10 = 130 ∧ twoLevelComplexity 100 10 2 = 230 ∧ 130 < 230) ∧
    (threeLevelComplexity 2 3 10 10 10 = 190 ∧ twoLevelComplexity 100 10 3 = 340 ∧ 190 < 340) ∧
    (threeLevelComplexity 2 4 10 10 10 = 250 ∧ twoLevelComplexity 100 10 4 = 450 ∧ 250 < 450) ∧
    (threeLevelComplexity 2 5 10 10 10 = 310 ∧ twoLevelComplexity 100 10 5 = 560 ∧ 310 < 560) := by
  norm_num [threeLevelComplexity_apply, twoLevelComplexity_apply]

/-- Continuity of the raw RSWE height profile `rsweRawHeight`. -/
theorem continuous_rsweRawHeight : Continuous rsweRawHeight := by
  have heq : rsweRawHeight = fun x ↦
      Real.exp (-4 * (x - Real.pi / 4) ^ 2) * Real.sin (3 * (x - Real.pi / 2)) +
        Real.exp (-2 * (x - Real.pi) ^ 2) * Real.sin (8 * (x - Real.pi)) := rfl
  rw [heq]
  fun_prop

/-- Existence of scaling constants normalizing the RSWE initial height on `[0, 2π]` to zero
mean and unit supremum norm: `∫ x in 0..(2 * π), rsweInitHeight c₁ c₀ x = 0`,
`|rsweInitHeight c₁ c₀ x| ≤ 1` on `[0, 2π]`, and `max_{[0, 2π]} |rsweInitHeight c₁ c₀| = 1`. -/
theorem rswe_exists_normalized_init :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi), rsweInitHeight c₁ c₀ x = 0) ∧
      (∃ x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |rsweInitHeight c₁ c₀ x₀| = 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |rsweInitHeight c₁ c₀ x| ≤ 1) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hne_Icc : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, h2pi_pos.le⟩
  let μ : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), rsweRawHeight x
  let g : ℝ → ℝ := fun x ↦ rsweRawHeight x - μ
  have hg_cont : Continuous fun x ↦ |g x| := (continuous_rsweRawHeight.sub continuous_const).abs
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne_Icc hg_cont.continuousOn
  have hval_pi2 : rsweRawHeight (Real.pi / 2) = 0 := by
    rw [rsweRawHeight_apply]
    have h1 : 3 * (Real.pi / 2 - Real.pi / 2) = 0 := by ring
    have h2 : 8 * (Real.pi / 2 - Real.pi) = -(4 * Real.pi) := by ring
    rw [h1, Real.sin_zero, mul_zero, zero_add, h2, Real.sin_neg,
      show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi, neg_zero, mul_zero]
  have hval_pi : rsweRawHeight Real.pi = -Real.exp (-4 * (Real.pi - Real.pi / 4) ^ 2) := by
    rw [rsweRawHeight_apply]
    have h1 : 3 * (Real.pi - Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
    have h2 : 8 * (Real.pi - Real.pi) = 0 := by ring
    rw [h1, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one, h2, Real.sin_zero, mul_zero,
      add_zero]
  have hne_raw : rsweRawHeight Real.pi ≠ rsweRawHeight (Real.pi / 2) := by
    rw [hval_pi, hval_pi2]
    exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hg_pos : 0 < |g x₀| := by
    by_contra hle
    have hx₀_zero : |g x₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hpi_pos.le, by linarith⟩
    have hpi2_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by positivity, by linarith⟩
    have hg1 : g Real.pi = 0 :=
      abs_eq_zero.mp (le_antisymm ((hx₀_max hpi_mem).trans_eq hx₀_zero) (abs_nonneg _))
    have hg2 : g (Real.pi / 2) = 0 :=
      abs_eq_zero.mp (le_antisymm ((hx₀_max hpi2_mem).trans_eq hx₀_zero) (abs_nonneg _))
    have h1 : rsweRawHeight Real.pi = μ := sub_eq_zero.mp hg1
    have h2 : rsweRawHeight (Real.pi / 2) = μ := sub_eq_zero.mp hg2
    exact hne_raw (h1.trans h2.symm)
  let c₁ : ℝ := (|g x₀|)⁻¹
  let c₀ : ℝ := -(c₁ * μ)
  refine ⟨c₁, c₀, inv_pos.mpr hg_pos, ?_, ⟨x₀, hx₀_mem, ?_⟩, ?_⟩
  · have hrew : (fun x : ℝ ↦ rsweInitHeight c₁ c₀ x) = fun x : ℝ ↦ c₁ * rsweRawHeight x + c₀ :=
      rfl
    rw [hrew, intervalIntegral.integral_add
        ((continuous_rsweRawHeight.const_mul c₁).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    dsimp only [c₀, μ]
    field_simp [h2pi_pos.ne']
    ring
  · have hinit : rsweInitHeight c₁ c₀ x₀ = c₁ * g x₀ := by
      rw [rsweInitHeight_apply]; dsimp only [c₀, g]; ring
    rw [hinit, abs_mul, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
  · intro x hx
    have hinit : rsweInitHeight c₁ c₀ x = c₁ * g x := by
      rw [rsweInitHeight_apply]; dsimp only [c₀, g]; ring
    rw [hinit, abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
    exact (mul_le_mul_of_nonneg_left (hx₀_max hx) (inv_pos.mpr hg_pos).le).trans_eq
      (inv_mul_cancel₀ hg_pos.ne')

/-- Exact two-level serial step count `7280` for the RSWE `F = 1` configuration
(`N₀ = 40, N₁ = 2400, k₁ = 2`). -/
theorem rswe_F1_twoLevel_steps : twoLevelComplexity 40 2400 2 = 7280 := by
  norm_num [twoLevelComplexity_apply]

/-- Exact three-level serial step count formula for the RSWE `F = 1` configuration
(`k₁ = 3, N₀ = N₁ = 20, N₂ = 240`). -/
theorem rswe_F1_threeLevel_formula (k₂ : ℕ) :
    threeLevelComplexity 3 k₂ 20 20 240 = 380 * k₂ + 240 := by
  simp only [threeLevelComplexity_apply]
  ring

/-- Strict three-level versus two-level serial complexity advantage for the RSWE `F = 1`
configuration: `threeLevelComplexity 3 k₂ 20 20 240 < twoLevelComplexity 40 2400 2` for all
`k₂ ≤ 18` (covering the observed `k₂ = 13` accuracy crossover). -/
theorem rswe_F1_complexity_advantage {k₂ : ℕ} (hk : k₂ ≤ 18) :
    threeLevelComplexity 3 k₂ 20 20 240 < twoLevelComplexity 40 2400 2 := by
  simp only [threeLevelComplexity_apply, twoLevelComplexity_apply]
  omega

/-- Exact two-level serial step count `4620` for the RSWE `F = 1 / 100` configuration
(`N₀ = 60, N₁ = 1500, k₁ = 2`). -/
theorem rswe_F001_twoLevel_steps : twoLevelComplexity 60 1500 2 = 4620 := by
  norm_num [twoLevelComplexity_apply]

/-- Exact three-level serial step count formula for the RSWE `F = 1 / 100` configuration
(`k₁ = 3, N₀ = N₁ = 30, N₂ = 100`). -/
theorem rswe_F001_threeLevel_formula (k₂ : ℕ) :
    threeLevelComplexity 3 k₂ 30 30 100 = 310 * k₂ + 100 := by
  simp only [threeLevelComplexity_apply]
  ring

/-- Strict three-level complexity advantage for the RSWE `F = 1 / 100` configuration:
for `k₂ ≤ 13`, `threeLevelComplexity 3 k₂ 30 30 100` is strictly below both `4560` and
`twoLevelComplexity 60 1500 2`. -/
theorem rswe_F001_complexity_advantage {k₂ : ℕ} (hk : k₂ ≤ 13) :
    threeLevelComplexity 3 k₂ 30 30 100 < 4560 ∧
      threeLevelComplexity 3 k₂ 30 30 100 < twoLevelComplexity 60 1500 2 := by
  simp only [threeLevelComplexity_apply, twoLevelComplexity_apply]
  omega

end ModelExamples

end Papers.arxiv_2211_17239
