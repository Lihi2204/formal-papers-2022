module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2212_09178.FormulationsAndExistence

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Equivalence of `ε`-SVR and `ν`-SVR

Formalizes Section 4.1 (Proposition 4.3 and Remark 4.4) and Appendix A.3 of Anton Malandii and
Stan Uryasev, *Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`),
together with the repaired closed-interval saddle-point characterization, the atomless zero-boundary
specialization, and a finite counterexample at the lower endpoint `α = P(|Z*| < ε) = 0`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.nuSVRSaddleLagrangian`: tail-ES saddle-point Lagrangian for
  Proposition 4.3(ii).
* `Papers.arxiv_2212_09178.nonlinear_nuSVR_imp_epsSVR`,
  `Papers.arxiv_2212_09178.nonlinear_epsSVR_saddlePoint`: nonlinear `ν`-SVR to `ε`-SVR
  implication and Sion minimax saddle-point theorem (Remark 4.4).
* `Papers.arxiv_2212_09178.nuSVR_imp_epsSVR`: linear `ν`-SVR to `ε`-SVR equivalence
  (Proposition 4.3(i)).
* `Papers.arxiv_2212_09178.epsSVR_exists_saddlePoint`,
  `Papers.arxiv_2212_09178.epsSVR_imp_nuSVR_of_lt_essSup_sub_essInf`,
  `Papers.arxiv_2212_09178.epsSVR_imp_nuSVR_of_measure_eq_zero`: saddle-point characterization
  and repaired `ε`-SVR to `ν`-SVR equivalence (Proposition 4.3(ii)).
* `Papers.arxiv_2212_09178.errata3_epsSVR_not_nuSVR_at_lower_endpoint`: finite discrete
  counterexample showing failure at the lower endpoint `α = P(|Z(w*, b*)| < ε) = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 4.1 (`\label{dual svr connection}`, Remark 4.4).
* Appendix A.3.

## Formalization notes

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for the Proposition 4.3(ii)
universal quantifier and half-open interval boundary discussion.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

section Equivalence
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Minimax Lagrangian `L((w, b), α) = ∫_{α}^1 q_u(|Z(w, b)|) du - (1 - α) ε + (λ/2) ‖w‖^2`
for Proposition 4.3(ii). -/
noncomputable def nuSVRSaddleLagrangian
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) (α : ℝ) : ℝ :=
  tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α -
    (1 - α) * ε + (lam / 2) * ‖p.1‖ ^ 2

theorem nuSVRSaddleLagrangian_def
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) (α : ℝ) :
    nuSVRSaddleLagrangian P X Y ε lam p α =
      tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α -
        (1 - α) * ε + (lam / 2) * ‖p.1‖ ^ 2 := by rfl

@[simp, grind =]
theorem nuSVRSaddleLagrangian_apply
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) (α : ℝ) :
    nuSVRSaddleLagrangian P X Y ε lam p α =
      tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α -
        (1 - α) * ε + (lam / 2) * ‖p.1‖ ^ 2 := by rfl

/-- **Remark 4.4 (Nonlinear `ν`-SVR → `ε`-SVR)**: over an arbitrary predictor family
`{f : W → Ω → ℝ}` and regularizer `R : W → ℝ`, any minimizer `w*` of the `ν`-SVR objective at
`α ∈ [0, 1)` also minimizes the `ε`-SVR objective for every `ε ∈ q_α(|Y - f(w*)|)`. -/
theorem nonlinear_nuSVR_imp_epsSVR {W : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : W → Ω → ℝ} {Y : Ω → ℝ} (hZ : ∀ w : W, Integrable (fun ω ↦ Y ω - f w ω) P)
    (R : W → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {wStar : W}
    (hmin : IsMinOn (fun w : W ↦ cvarNorm P α (fun ω ↦ Y ω - f w ω) + R w) univ wStar)
    {ε : ℝ} (hε : ε ∈ rvQuantileInterval P α (fun ω ↦ |Y ω - f wStar ω|)) :
    IsMinOn (fun w : W ↦ vapnikErrorReal P ε (fun ω ↦ Y ω - f w ω) + R w) univ wStar := by
  have hν : 1 - α ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_le_self 1 hα.1⟩
  have h1α : 1 - (1 - α) = α := sub_sub_cancel 1 α
  have hleastStar := isLeast_vapnikErrorReal_add_mul (hZ wStar) hν
  have heps_min : IsMinOn (fun t : ℝ ↦
      vapnikErrorReal P t (fun ω ↦ Y ω - f wStar ω) + t * (1 - α)) univ ε :=
    rvQuantileInterval_subset_argmin_vapnikErrorReal_add_mul (hZ wStar) hν (h1α.symm ▸ hε)
  have heqStar : vapnikErrorReal P ε (fun ω ↦ Y ω - f wStar ω) + ε * (1 - α) =
      cvarNorm P α (fun ω ↦ Y ω - f wStar ω) := by
    rw [h1α] at hleastStar
    rcases hleastStar.1 with ⟨t₀, ht₀⟩
    exact le_antisymm ((isMinOn_univ_iff.mp heps_min t₀).trans_eq ht₀) (hleastStar.2 ⟨ε, rfl⟩)
  rw [isMinOn_univ_iff]
  intro w
  have hle_w := (isLeast_vapnikErrorReal_add_mul (hZ w) hν).2 ⟨ε, rfl⟩
  rw [h1α] at hle_w
  have hmin_w := isMinOn_univ_iff.mp hmin w
  dsimp only at hle_w hmin_w
  linarith

/-- **Remark 4.4 (Nonlinear `ε`-SVR Saddle-Point Theorem)**: via Sion's minimax theorem on
`S × [0, 1]`, if `w* ∈ S` minimizes the `ε`-SVR objective over a convex set `S`, then there
exists `α* ∈ [P(|Z(w*)| < ε), P(|Z(w*)| ≤ ε)]` forming a saddle point of the tail-ES Lagrangian
`L(w, α)`; whenever `α* < 1`, `w*` minimizes the `ν`-SVR objective at `α*`. -/
theorem nonlinear_epsSVR_saddlePoint {W : Type*}
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set W}
    {f : W → Ω → ℝ} {Y : Ω → ℝ} (hZ : ∀ w ∈ S, Integrable (fun ω ↦ Y ω - f w ω) P)
    (R : W → ℝ) (ε : ℝ)
    (hlsc : ∀ α ∈ Icc (0 : ℝ) 1, LowerSemicontinuousOn (fun w : W ↦
      tailExpectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) α - (1 - α) * ε + R w) S)
    (hqconv : ∀ α ∈ Icc (0 : ℝ) 1, QuasiconvexOn ℝ S (fun w : W ↦
      tailExpectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) α - (1 - α) * ε + R w))
    {wStar : W} (hwStar : wStar ∈ S)
    (hmin : IsMinOn (fun w : W ↦ vapnikErrorReal P ε (fun ω ↦ Y ω - f w ω) + R w) S wStar) :
    let L : W → ℝ → ℝ := fun w α ↦
      tailExpectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) α - (1 - α) * ε + R w
    ∃ αStar ∈ Icc (P.real {ω | |Y ω - f wStar ω| < ε}) (P.real {ω | |Y ω - f wStar ω| ≤ ε}),
      IsSaddlePointOn S (Icc 0 1) L wStar αStar ∧
        (αStar < 1 →
          IsMinOn (fun w : W ↦ cvarNorm P αStar (fun ω ↦ Y ω - f w ω) + R w) S wStar) := by
  intro L
  let K : ℝ → W → ℝ := fun α w ↦ - L w α
  have hS_conv : Convex ℝ S := (hqconv 0 ⟨le_rfl, zero_le_one⟩).convex
  have hlsc_K : ∀ w ∈ S, LowerSemicontinuousOn (fun α ↦ K α w) (Icc 0 1) := by
    intro w hw
    let μw := P.map (fun ω ↦ |Y ω - f w ω|)
    let _ : IsProbabilityMeasure μw :=
      (Measure.isProbabilityMeasure_map_iff (hZ w hw).abs.aemeasurable).mpr ‹_›
    have hcont_tes : ContinuousOn (tailExpectedShortfall μw) (Icc 0 1) :=
      continuousOn_tailExpectedShortfall (integrable_id_map_abs (hZ w hw))
    have hcont_L : ContinuousOn (fun α ↦ L w α) (Icc 0 1) :=
      (hcont_tes.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).add
        continuousOn_const
    exact hcont_L.neg.lowerSemicontinuousOn
  have hqconv_K : ∀ w ∈ S, QuasiconvexOn ℝ (Icc 0 1) (fun α ↦ K α w) := by
    intro w hw
    let μw := P.map (fun ω ↦ |Y ω - f w ω|)
    let _ : IsProbabilityMeasure μw :=
      (Measure.isProbabilityMeasure_map_iff (hZ w hw).abs.aemeasurable).mpr ‹_›
    have hconc_tes : ConcaveOn ℝ (Icc 0 1) (tailExpectedShortfall μw) :=
      concaveOn_tailExpectedShortfall (integrable_id_map_abs (hZ w hw))
    have hconc_aff : ConcaveOn ℝ (Icc 0 1) (fun α ↦ -((1 - α) * ε) + R w) := by
      have haff : (fun α : ℝ ↦ -((1 - α) * ε) + R w) = fun α ↦ ε * α + (R w - ε) := by
        ext α; ring
      rw [haff]
      exact (LinearMap.mul ℝ ℝ ε).concaveOn (convex_Icc 0 1) |>.add
        (concaveOn_const (R w - ε) (convex_Icc 0 1))
    have hconc_L : ConcaveOn ℝ (Icc 0 1) (fun α ↦ L w α) := by
      have heq : (fun α ↦ L w α) = fun α ↦
          tailExpectedShortfall μw α + (-((1 - α) * ε) + R w) := by
        ext α; dsimp only [L]; ring
      rw [heq]
      exact hconc_tes.add hconc_aff
    exact hconc_L.neg.quasiconvexOn
  have husc_K : ∀ α ∈ Icc (0 : ℝ) 1, UpperSemicontinuousOn (fun w ↦ K α w) S := by
    intro α hα
    simpa only [K, Pi.neg_def] using (hlsc α hα).neg
  have hqconc_K : ∀ α ∈ Icc (0 : ℝ) 1, QuasiconcaveOn ℝ S (fun w ↦ K α w) := by
    intro α hα c
    have hconv_c := hqconv α hα (-c)
    have heq : {w ∈ S | c ≤ K α w} = {w ∈ S | L w α ≤ -c} := by
      ext w
      simp only [mem_ofPred_eq, K, le_neg]
    rw [heq]
    exact hconv_c
  obtain ⟨αStar, hαStar, hSion⟩ :=
    Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
      (nonempty_Icc.mpr zero_le_one) (convex_Icc 0 1) isCompact_Icc hlsc_K hqconv_K husc_K hqconc_K
  have hdual_eq : ∀ w ∈ S, ∀ α ∈ Icc (0 : ℝ) 1,
      L w α = (1 - α) * (expectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) α - ε) + R w := by
    intro w _ α hα
    dsimp only [L]
    rw [tailExpectedShortfall_eq_one_sub_mul _ hα]
    ring
  have hdual_greatest : ∀ w ∈ S,
      ∃ α_w ∈ Icc (0 : ℝ) 1, L w α_w = vapnikErrorReal P ε (fun ω ↦ Y ω - f w ω) + R w := by
    intro w hw
    let μw := P.map (fun ω ↦ |Y ω - f w ω|)
    let _ : IsProbabilityMeasure μw :=
      (Measure.isProbabilityMeasure_map_iff (hZ w hw).abs.aemeasurable).mpr ‹_›
    have hgr := isGreatest_dual_expectedShortfall (integrable_id_map_abs (hZ w hw)) ε
    rcases hgr.1 with ⟨α_w, hα_w, hα_eq⟩
    dsimp only at hα_eq
    refine ⟨α_w, hα_w, ?_⟩
    rw [hdual_eq w hw α_w hα_w, hα_eq, vapnikErrorReal_eq_integral_map (hZ w hw) ε]
  have hdual_le : ∀ w ∈ S, ∀ α ∈ Icc (0 : ℝ) 1,
      L w α ≤ vapnikErrorReal P ε (fun ω ↦ Y ω - f w ω) + R w := by
    intro w hw α hα
    let μw := P.map (fun ω ↦ |Y ω - f w ω|)
    let _ : IsProbabilityMeasure μw :=
      (Measure.isProbabilityMeasure_map_iff (hZ w hw).abs.aemeasurable).mpr ‹_›
    have hle := one_sub_mul_expectedShortfall_sub_le (integrable_id_map_abs (hZ w hw)) hα ε
    rw [hdual_eq w hw α hα, vapnikErrorReal_eq_integral_map (hZ w hw) ε]
    linarith
  let Vstar : ℝ := vapnikErrorReal P ε (fun ω ↦ Y ω - f wStar ω) + R wStar
  have hsup_le : (⨆ w ∈ S, (K αStar w : EReal)) ≤ ((-Vstar : ℝ) : EReal) := by
    rw [hSion]
    refine iSup₂_le fun w hw ↦ ?_
    obtain ⟨α_w, hα_w, hL_eq⟩ := hdual_greatest w hw
    have hV_le : Vstar ≤ L w α_w := by
      rw [hL_eq]
      simpa only [mem_ofPred_eq] using hmin hw
    exact (iInf₂_le α_w hα_w).trans (EReal.coe_le_coe_iff.mpr (neg_le_neg hV_le))
  have hV_le_L : ∀ w ∈ S, Vstar ≤ L w αStar := by
    intro w hw
    have h1 : (K αStar w : EReal) ≤ ((-Vstar : ℝ) : EReal) :=
      (le_iSup₂_of_le w hw le_rfl).trans hsup_le
    exact neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp h1)
  have hL_star_eq : L wStar αStar = Vstar :=
    le_antisymm (hdual_le wStar hwStar αStar hαStar) (hV_le_L wStar hwStar)
  have hsaddle : IsSaddlePointOn S (Icc 0 1) L wStar αStar := fun w hw α hα ↦
    (hdual_le wStar hwStar α hα).trans (hV_le_L w hw)
  have hα_mem : αStar ∈ Icc (P.real {ω | |Y ω - f wStar ω| < ε})
      (P.real {ω | |Y ω - f wStar ω| ≤ ε}) := by
    let μstar := P.map (fun ω ↦ |Y ω - f wStar ω|)
    let _ : IsProbabilityMeasure μstar :=
      (Measure.isProbabilityMeasure_map_iff (hZ wStar hwStar).abs.aemeasurable).mpr ‹_›
    have heq_sub : (1 - αStar) * (expectedShortfall μstar αStar - ε) =
        ∫ x, max (x - ε) 0 ∂μstar := by
      have h1 := hdual_eq wStar hwStar αStar hαStar
      rw [hL_star_eq] at h1
      dsimp only [Vstar] at h1
      rw [vapnikErrorReal_eq_integral_map (hZ wStar hwStar) ε] at h1
      linarith
    have hmem_μ := (one_sub_mul_expectedShortfall_sub_eq_iff
      (integrable_id_map_abs (hZ wStar hwStar)) hαStar).mp heq_sub
    have hleft : μstar.real (Iio ε) = P.real {ω | |Y ω - f wStar ω| < ε} := by
      simp only [μstar, Measure.real,
        Measure.map_apply_of_aemeasurable (hZ wStar hwStar).abs.aemeasurable measurableSet_Iio]
      rfl
    have hright : cdf μstar ε = P.real {ω | |Y ω - f wStar ω| ≤ ε} := by
      rw [cdf_eq_real]
      simp only [μstar, Measure.real,
        Measure.map_apply_of_aemeasurable (hZ wStar hwStar).abs.aemeasurable measurableSet_Iic]
      rfl
    rwa [← hleft, ← hright]
  refine ⟨αStar, hα_mem, hsaddle, fun hα_lt w hw ↦ ?_⟩
  have hL_le := hsaddle w hw αStar hαStar
  have h1 := hdual_eq wStar hwStar αStar hαStar
  have h2 := hdual_eq w hw αStar hαStar
  rw [h1, h2] at hL_le
  have hc1 : (1 - αStar) * expectedShortfall (P.map (fun ω ↦ |Y ω - f wStar ω|)) αStar =
      cvarNorm P αStar (fun ω ↦ Y ω - f wStar ω) := by
    rw [cvarNorm_apply, rvExpectedShortfall_apply]
  have hc2 : (1 - αStar) * expectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) αStar =
      cvarNorm P αStar (fun ω ↦ Y ω - f w ω) := by
    rw [cvarNorm_apply, rvExpectedShortfall_apply]
  have heq1 : (1 - αStar) * (expectedShortfall (P.map (fun ω ↦ |Y ω - f wStar ω|)) αStar - ε) =
      cvarNorm P αStar (fun ω ↦ Y ω - f wStar ω) - (1 - αStar) * ε := by rw [mul_sub, hc1]
  have heq2 : (1 - αStar) * (expectedShortfall (P.map (fun ω ↦ |Y ω - f w ω|)) αStar - ε) =
      cvarNorm P αStar (fun ω ↦ Y ω - f w ω) - (1 - αStar) * ε := by rw [mul_sub, hc2]
  simp only [mem_ofPred_eq]
  linarith

/-- **Proposition 4.3(i)**: any minimizer `(w*, b*)` of `ν`-SVR
at `α ∈ [0, 1)` also minimizes `ε`-SVR for every `ε ∈ q_α(|Z(w*, b*)|)`. -/
theorem nuSVR_imp_epsSVR {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (lam : ℝ)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj P X Y α lam p.1 p.2) univ (wStar, bStar))
    {ε : ℝ} (hε : ε ∈ rvQuantileInterval P α (fun ω ↦ |linearResidual X Y wStar bStar ω|)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) := by
  have hZ : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      Integrable (fun ω ↦ Y ω - (⟪p.1, X ω⟫ + p.2)) P := fun p ↦ by
    rw [← linearResidual_def]
    exact integrable_linearResidual hX hY p.1 p.2
  have hmin' : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      cvarNorm P α (fun ω ↦ Y ω - (⟪p.1, X ω⟫ + p.2)) + (lam / 2) * ‖p.1‖ ^ 2) univ
      (wStar, bStar) := by
    simpa only [stochNuSVRObj_apply, linearResidual_def] using hmin
  have hε' : ε ∈ rvQuantileInterval P α (fun ω ↦ |Y ω - (⟪wStar, X ω⟫ + bStar)|) := by
    simpa only [linearResidual_apply] using hε
  simpa only [stochEpsSVRObj_apply, linearResidual_def] using
    nonlinear_nuSVR_imp_epsSVR hZ (fun p ↦ (lam / 2) * ‖p.1‖ ^ 2) hα hmin' hε'

private lemma tailExpectedShortfall_linearResidual_convexOn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α) := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) 1) =
        fun _ ↦ 0 := by
      ext p; simp [tailExpectedShortfall_apply]
    rw [heq]
    exact convexOn_const 0 convex_univ
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [tailExpectedShortfall_eq_one_sub_mul _ hα, tailExpectedShortfall_eq_one_sub_mul _ hα,
    tailExpectedShortfall_eq_one_sub_mul _ hα]
  have haff : ∀ ω, linearResidual X Y (s • p + t • q).1 (s • p + t • q).2 ω =
      s * linearResidual X Y p.1 p.2 ω + t * linearResidual X Y q.1 q.2 ω := fun ω ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      linearResidual_apply, inner_add_left, real_inner_smul_left]
    have hYeq : Y ω = (s + t) * Y ω := by rw [hst, one_mul]
    linarith
  have hpt : ∀ ω, |linearResidual X Y (s • p + t • q).1 (s • p + t • q).2 ω| ≤
      s * |linearResidual X Y p.1 p.2 ω| + t * |linearResidual X Y q.1 q.2 ω| := fun ω ↦ by
    rw [haff ω]
    calc
      |s * linearResidual X Y p.1 p.2 ω + t * linearResidual X Y q.1 q.2 ω|
          ≤ |s * linearResidual X Y p.1 p.2 ω| + |t * linearResidual X Y q.1 q.2 ω| :=
        abs_add_le _ _
      _ = s * |linearResidual X Y p.1 p.2 ω| + t * |linearResidual X Y q.1 q.2 ω| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hes_le : expectedShortfall (P.map (fun ω ↦ |linearResidual X Y (s • p + t • q).1
        (s • p + t • q).2 ω|)) α ≤
      s * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α +
        t * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y q.1 q.2 ω|)) α := by
    rcases hα.1.eq_or_lt with rfl | hα_pos
    · have hp_int := integrable_linearResidual hX hY p.1 p.2
      have hq_int := integrable_linearResidual hX hY q.1 q.2
      have hspq_int := integrable_linearResidual hX hY (s • p + t • q).1 (s • p + t • q).2
      have hmap : ∀ Z : Ω → ℝ, Integrable Z P →
          (∫ x, x ∂(P.map (fun ω ↦ |Z ω|))) = ∫ ω, |Z ω| ∂P :=
        fun _ hZ ↦ integral_map hZ.abs.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
      rw [expectedShortfall_zero, expectedShortfall_zero, expectedShortfall_zero,
        hmap _ hspq_int, hmap _ hp_int, hmap _ hq_int]
      calc
        ∫ ω, |linearResidual X Y (s • p + t • q).1 (s • p + t • q).2 ω| ∂P
            ≤ ∫ ω, (s * |linearResidual X Y p.1 p.2 ω| +
              t * |linearResidual X Y q.1 q.2 ω|) ∂P :=
          integral_mono hspq_int.abs ((hp_int.abs.const_mul s).add (hq_int.abs.const_mul t)) hpt
        _ = s * ∫ ω, |linearResidual X Y p.1 p.2 ω| ∂P +
              t * ∫ ω, |linearResidual X Y q.1 q.2 ω| ∂P := by
          rw [integral_add (hp_int.abs.const_mul s) (hq_int.abs.const_mul t),
            integral_const_mul, integral_const_mul]
    · have hα_oo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
      have hp_int := (integrable_linearResidual hX hY p.1 p.2).abs
      have hq_int := (integrable_linearResidual hX hY q.1 q.2).abs
      have hspq_int := (integrable_linearResidual hX hY (s • p + t • q).1 (s • p + t • q).2).abs
      simp only [← rvExpectedShortfall_apply]
      calc
        rvExpectedShortfall P α (fun ω ↦ |linearResidual X Y (s • p + t • q).1
            (s • p + t • q).2 ω|)
            ≤ rvExpectedShortfall P α (fun ω ↦ s * |linearResidual X Y p.1 p.2 ω| +
                t * |linearResidual X Y q.1 q.2 ω|) :=
          rvExpectedShortfall_mono_ae hα_oo hspq_int ((hp_int.const_mul s).add (hq_int.const_mul t))
            (Eventually.of_forall hpt)
        _ ≤ rvExpectedShortfall P α (fun ω ↦ s * |linearResidual X Y p.1 p.2 ω|) +
              rvExpectedShortfall P α (fun ω ↦ t * |linearResidual X Y q.1 q.2 ω|) :=
          rvExpectedShortfall_add_le hα_oo (hp_int.const_mul s) (hq_int.const_mul t)
        _ = s * rvExpectedShortfall P α (fun ω ↦ |linearResidual X Y p.1 p.2 ω|) +
              t * rvExpectedShortfall P α (fun ω ↦ |linearResidual X Y q.1 q.2 ω|) := by
          rw [rvExpectedShortfall_const_mul_of_nonneg hα_oo hp_int hs,
            rvExpectedShortfall_const_mul_of_nonneg hα_oo hq_int ht]
  calc
    (1 - α) * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y (s • p + t • q).1
        (s • p + t • q).2 ω|)) α
        ≤ (1 - α) * (s * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α +
            t * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y q.1 q.2 ω|)) α) :=
      mul_le_mul_of_nonneg_left hes_le h1α
    _ = s * ((1 - α) * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α) +
          t * ((1 - α) * expectedShortfall (P.map (fun ω ↦ |linearResidual X Y q.1 q.2 ω|)) α) :=
      by ring

/-- **Proposition 4.3(ii)(a) (`\label{dual svr connection}` Saddle-Point Characterization)**:
if `(w*, b*)` minimizes stochastic `ε`-SVR (`lam ≥ 0`), then there exists
`α* ∈ [P(|Z(w*, b*)| < ε), P(|Z(w*, b*)| ≤ ε)]` such that `((w*, b*), α*)` is a saddle point of
`nuSVRSaddleLagrangian P X Y ε lam` on `univ × [0, 1]`. -/
theorem epsSVR_exists_saddlePoint {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar)) :
    ∃ αStar ∈ Icc (P.real {ω | |linearResidual X Y wStar bStar ω| < ε})
        (P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε}),
      IsSaddlePointOn univ (Icc 0 1) (nuSVRSaddleLagrangian P X Y ε lam) (wStar, bStar) αStar := by
  have hZ : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      Integrable (fun ω ↦ Y ω - (⟪p.1, X ω⟫ + p.2)) P := fun p ↦ by
    rw [← linearResidual_def]
    exact integrable_linearResidual hX hY p.1 p.2
  have hlsc : ∀ α ∈ Icc (0 : ℝ) 1, LowerSemicontinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      tailExpectedShortfall (P.map (fun ω ↦ |Y ω - (⟪p.1, X ω⟫ + p.2)|)) α - (1 - α) * ε +
        (lam / 2) * ‖p.1‖ ^ 2) univ := by
    intro α hα
    have hcont_tes : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        tailExpectedShortfall (P.map (fun ω ↦ |Y ω - (⟪p.1, X ω⟫ + p.2)|)) α) := by
      refine continuous_of_lipschitz_residual P X fun p q ↦ ?_
      have h1 := tailExpectedShortfall_abs_sub_le hα (hZ p) (hZ q)
      have h2 := integral_abs_linearResidual_sub_le Y hX p q
      simp only [linearResidual_apply, probReal_univ, mul_one] at h2
      exact h1.trans h2
    exact ((hcont_tes.sub continuous_const).add
      (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))).continuousOn
      |>.lowerSemicontinuousOn
  have hqconv : ∀ α ∈ Icc (0 : ℝ) 1, QuasiconvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      tailExpectedShortfall (P.map (fun ω ↦ |Y ω - (⟪p.1, X ω⟫ + p.2)|)) α - (1 - α) * ε +
        (lam / 2) * ‖p.1‖ ^ 2) := by
    intro α hα
    have hconv_tes := tailExpectedShortfall_linearResidual_convexOn hX hY hα
    have hconv_norm : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖p.1‖) :=
      convexOn_univ_norm.comp_linearMap (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
    have hconv_reg : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (lam / 2) * ‖p.1‖ ^ 2) := by
      simpa only [Pi.pow_apply, smul_eq_mul] using
        (hconv_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by linarith)
    have hconv_L : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        tailExpectedShortfall (P.map (fun ω ↦ |Y ω - (⟪p.1, X ω⟫ + p.2)|)) α - (1 - α) * ε +
          (lam / 2) * ‖p.1‖ ^ 2) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          tailExpectedShortfall (P.map (fun ω ↦ |Y ω - (⟪p.1, X ω⟫ + p.2)|)) α - (1 - α) * ε +
            (lam / 2) * ‖p.1‖ ^ 2) =
          fun p ↦ (tailExpectedShortfall (P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)) α +
            -((1 - α) * ε)) + (lam / 2) * ‖p.1‖ ^ 2 := by
        ext p; simp only [linearResidual_apply]; ring
      rw [heq]
      exact (hconv_tes.add (convexOn_const (-((1 - α) * ε)) convex_univ)).add hconv_reg
    exact hconv_L.quasiconvexOn
  have hmin' : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      vapnikErrorReal P ε (fun ω ↦ Y ω - (⟪p.1, X ω⟫ + p.2)) + (lam / 2) * ‖p.1‖ ^ 2)
      univ (wStar, bStar) := by
    simpa only [stochEpsSVRObj_apply, linearResidual_def] using hmin
  obtain ⟨αStar, hα_mem, hsaddle, _⟩ :=
    nonlinear_epsSVR_saddlePoint (fun p _ ↦ hZ p) (fun p ↦ (lam / 2) * ‖p.1‖ ^ 2) ε
      hlsc hqconv (mem_univ (wStar, bStar)) hmin'
  refine ⟨αStar, ?_, ?_⟩
  · simpa only [linearResidual_apply] using hα_mem
  · intro p hp α hα
    simpa only [nuSVRSaddleLagrangian_apply, linearResidual_apply] using hsaddle p hp α hα

/-- **Proposition 4.3(ii)(b) (`\label{dual svr connection}` Range-Condition Repair)**:
whenever `0 < lam` and `2 * ε < essSup Y - essInf Y` (in `EReal`), any minimizer `(w*, b*)` of
`ε`-SVR admits `α* ∈ [P(|Z(w*, b*)| < ε), P(|Z(w*, b*)| ≤ ε)] ∩ [0, 1)` such that
`((w*, b*), α*)` is a saddle point of `nuSVRSaddleLagrangian` and `(w*, b*)` minimizes `ν`-SVR
at `α*`. -/
theorem epsSVR_imp_nuSVR_of_lt_essSup_sub_essInf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hrange : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar)) :
    ∃ αStar ∈ Icc (P.real {ω | |linearResidual X Y wStar bStar ω| < ε})
        (P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε}),
      αStar ∈ Ico (0 : ℝ) 1 ∧
        IsSaddlePointOn univ (Icc 0 1) (nuSVRSaddleLagrangian P X Y ε lam) (wStar, bStar) αStar ∧
        IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochNuSVRObj P X Y αStar lam p.1 p.2) univ (wStar, bStar) := by
  obtain ⟨αStar, hα_mem, hsaddle⟩ := epsSVR_exists_saddlePoint hX hY ε hlam.le hmin
  have hZp := integrable_linearResidual hX hY wStar bStar
  let μstar := P.map (fun ω ↦ |linearResidual X Y wStar bStar ω|)
  let _ : IsProbabilityMeasure μstar :=
    (Measure.isProbabilityMeasure_map_iff hZp.abs.aemeasurable).mpr ‹_›
  have hα_Icc : αStar ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ P.real {ω | |linearResidual X Y wStar bStar ω| < ε} := measureReal_nonneg
    have h1 : P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε} ≤ 1 := by
      have : P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε} = cdf μstar ε := by
        rw [cdf_eq_real]
        simp only [μstar, Measure.real,
          Measure.map_apply_of_aemeasurable hZp.abs.aemeasurable measurableSet_Iic]
        rfl
      rw [this]
      exact cdf_le_one μstar ε
    exact ⟨h0.trans hα_mem.1, hα_mem.2.trans h1⟩
  have hα_lt_one : αStar < 1 := by
    by_contra hge
    have hα1 : αStar = 1 := le_antisymm hα_Icc.2 (not_lt.mp hge)
    have hw_zero : wStar = 0 := by
      have hle := hsaddle (0, bStar) (mem_univ _) 1 ⟨zero_le_one, le_rfl⟩
      rw [hα1] at hle
      simp only [nuSVRSaddleLagrangian_apply, tailExpectedShortfall_apply, Ioo_self,
        setIntegral_empty, sub_self, zero_mul, zero_add, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
      have hsq : ‖wStar‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hreal_ge : 1 ≤ P.real {ω | |Y ω - bStar| ≤ ε} := by
      have h := hα_mem.2
      rw [hα1, hw_zero] at h
      simpa only [linearResidual_apply, inner_zero_left, zero_add] using h
    let g := (hY.sub (integrable_const bStar)).abs.aemeasurable.mk
      (fun ω ↦ |Y ω - bStar|)
    have hg_ae : (fun ω ↦ |Y ω - bStar|) =ᵐ[P] g :=
      (hY.sub (integrable_const bStar)).abs.aemeasurable.ae_eq_mk
    have hg_meas : MeasurableSet {ω | g ω ≤ ε} :=
      (hY.sub (integrable_const bStar)).abs.aemeasurable.measurable_mk measurableSet_Iic
    have hset_ae : {ω | |Y ω - bStar| ≤ ε} =ᵐ[P] {ω | g ω ≤ ε} :=
      Eventually.mono hg_ae fun ω hω ↦ by simp [hω]
    have hreal_g : P.real {ω | g ω ≤ ε} = P.real {ω | |Y ω - bStar| ≤ ε} :=
      congrArg ENNReal.toReal (measure_congr hset_ae.symm)
    have hnull_compl : P {ω | g ω ≤ ε}ᶜ = 0 := by
      have hsub : P.real {ω | g ω ≤ ε}ᶜ = P.real univ - P.real {ω | g ω ≤ ε} :=
        measureReal_compl hg_meas
      rw [probReal_univ] at hsub
      have h0 : P.real {ω | g ω ≤ ε}ᶜ = 0 := by
        have hle1 : P.real {ω | g ω ≤ ε} ≤ 1 := measureReal_le_one
        linarith
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      rcases h0 with hzero | htop
      · exact hzero
      · exact absurd htop (measure_ne_top P _)
    have hae_le : ∀ᵐ ω ∂P, |Y ω - bStar| ≤ ε := by
      have hg_le : ∀ᵐ ω ∂P, g ω ≤ ε :=
        ae_iff.mpr (by simpa only [Set.compl_ofPred] using hnull_compl)
      filter_upwards [hg_ae, hg_le] with ω h1 h2
      exact h1.symm ▸ h2
    have hsup : essSup (fun ω ↦ (Y ω : EReal)) P ≤ ((bStar + ε : ℝ) : EReal) :=
      limsup_le_of_le (by isBoundedDefault) (hae_le.mono fun ω hω ↦
        EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp hω).2]))
    have hinf : ((bStar - ε : ℝ) : EReal) ≤ essInf (fun ω ↦ (Y ω : EReal)) P :=
      le_liminf_of_le (by isBoundedDefault) (hae_le.mono fun ω hω ↦
        EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp hω).1]))
    have hdiff : essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P ≤
        ((2 * ε : ℝ) : EReal) := by
      have hneg : - essInf (fun ω ↦ (Y ω : EReal)) P ≤ - ((bStar - ε : ℝ) : EReal) :=
        EReal.neg_le_neg_iff.mpr hinf
      calc
        essSup (fun ω ↦ (Y ω : EReal)) P - essInf (fun ω ↦ (Y ω : EReal)) P
            = essSup (fun ω ↦ (Y ω : EReal)) P + (- essInf (fun ω ↦ (Y ω : EReal)) P) := rfl
        _ ≤ ((bStar + ε : ℝ) : EReal) + (- ((bStar - ε : ℝ) : EReal)) := add_le_add hsup hneg
        _ = ((2 * ε : ℝ) : EReal) := by
          rw [← EReal.coe_neg, ← EReal.coe_add]
          congr 1
          ring
    exact (hrange.not_ge hdiff).elim
  have hα_Ico : αStar ∈ Ico (0 : ℝ) 1 := ⟨hα_Icc.1, hα_lt_one⟩
  refine ⟨αStar, hα_mem, hα_Ico, hsaddle, isMinOn_univ_iff.mpr fun p ↦ ?_⟩
  have hle := hsaddle p (mem_univ p) αStar hα_Icc
  simp only [nuSVRSaddleLagrangian_apply] at hle
  rw [tailExpectedShortfall_eq_one_sub_mul _ hα_Icc,
    tailExpectedShortfall_eq_one_sub_mul _ hα_Icc] at hle
  simp only [stochNuSVRObj_apply, cvarNorm_apply, rvExpectedShortfall_apply]
  linarith

/-- **Proposition 4.3(ii)(c) (Atomless / Zero-Boundary Specialization)**: when
`P {ω | |Z(w*, b*)| = ε} = 0` and `P.real {ω | |Z(w*, b*)| < ε} < 1`, the saddle-point
interval `[P(|Z*| < ε), P(|Z*| ≤ ε)]` collapses to the singleton `{P(|Z*| < ε)}` (so the
half-open interval `[P(|Z*| < ε), P(|Z*| ≤ ε))` is empty), and `(w*, b*)` minimizes `ν`-SVR at
the unique level `α* = P(|Z*| < ε) ∈ [0, 1)`. -/
theorem epsSVR_imp_nuSVR_of_measure_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar))
    (hzero : P {ω | |linearResidual X Y wStar bStar ω| = ε} = 0)
    (hlt : P.real {ω | |linearResidual X Y wStar bStar ω| < ε} < 1) :
    let αStar := P.real {ω | |linearResidual X Y wStar bStar ω| < ε}
    Icc αStar (P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε}) = {αStar} ∧
      Ico αStar (P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε}) = ∅ ∧
      αStar ∈ Ico (0 : ℝ) 1 ∧
      IsSaddlePointOn univ (Icc 0 1) (nuSVRSaddleLagrangian P X Y ε lam) (wStar, bStar) αStar ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj P X Y αStar lam p.1 p.2) univ (wStar, bStar) := by
  intro αStar
  have hle_meas : P {ω | |linearResidual X Y wStar bStar ω| < ε} ≤
      P {ω | |linearResidual X Y wStar bStar ω| ≤ ε} :=
    measure_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
  have hge_meas : P {ω | |linearResidual X Y wStar bStar ω| ≤ ε} ≤
      P {ω | |linearResidual X Y wStar bStar ω| < ε} := by
    have hsub : {ω | |linearResidual X Y wStar bStar ω| ≤ ε} ⊆
        {ω | |linearResidual X Y wStar bStar ω| < ε} ∪
          {ω | |linearResidual X Y wStar bStar ω| = ε} := fun _ h ↦ by
      simpa only [mem_ofPred_eq, mem_union] using (mem_ofPred_eq.mp h).lt_or_eq
    calc
      P {ω | |linearResidual X Y wStar bStar ω| ≤ ε}
          ≤ P ({ω | |linearResidual X Y wStar bStar ω| < ε} ∪
              {ω | |linearResidual X Y wStar bStar ω| = ε}) := measure_mono hsub
      _ ≤ P {ω | |linearResidual X Y wStar bStar ω| < ε} +
            P {ω | |linearResidual X Y wStar bStar ω| = ε} := measure_union_le _ _
      _ = P {ω | |linearResidual X Y wStar bStar ω| < ε} := by rw [hzero, add_zero]
  have heq_real : P.real {ω | |linearResidual X Y wStar bStar ω| ≤ ε} = αStar := by
    simp only [αStar, Measure.real, le_antisymm hge_meas hle_meas]
  obtain ⟨α₀, hα₀_mem, hsaddle₀⟩ := epsSVR_exists_saddlePoint hX hY ε hlam hmin
  rw [heq_real, Icc_self, mem_singleton_iff] at hα₀_mem
  rw [hα₀_mem] at hsaddle₀
  have hα_Ico : αStar ∈ Ico (0 : ℝ) 1 := ⟨measureReal_nonneg, hlt⟩
  have hα_Icc : αStar ∈ Icc (0 : ℝ) 1 := ⟨hα_Ico.1, hα_Ico.2.le⟩
  refine ⟨by rw [heq_real, Icc_self], by rw [heq_real, Ico_self], hα_Ico, hsaddle₀,
    isMinOn_univ_iff.mpr fun p ↦ ?_⟩
  have hle := hsaddle₀ p (mem_univ p) αStar hα_Icc
  simp only [nuSVRSaddleLagrangian_apply] at hle
  rw [tailExpectedShortfall_eq_one_sub_mul _ hα_Icc,
    tailExpectedShortfall_eq_one_sub_mul _ hα_Icc] at hle
  simp only [stochNuSVRObj_apply, cvarNorm_apply, rvExpectedShortfall_apply]
  linarith

/-- **Errata Witness (Proposition 4.3(ii) Lower Endpoint Failure)**: on the uniform distribution
over `Fin 10` with `X = 0`, `Y i = if i.val < 7 then 0 else 2`, `ε = 1 / 2`, and any `lam > 0`,
`(w*, b*) = (0, 1 / 2)` minimizes stochastic `ε`-SVR (and satisfies the range condition
`2 * ε < essSup Y - essInf Y`), the lower endpoint `α = 0` belongs to
`[P(|Z*| < ε), P(|Z*| ≤ ε)) = [0, 7 / 10)`, yet `(0, 1 / 2)` fails to minimize `ν`-SVR at
`α = 0` because `stochNuSVRObj P X Y 0 lam 0 0 = 3 / 5 < 4 / 5`. -/
theorem errata3_epsSVR_not_nuSVR_at_lower_endpoint {lam : ℝ} (hlam : 0 < lam) :
    let P : Measure (Fin 10) := uniformOn (univ : Set (Fin 10))
    let X : Fin 10 → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    let Y : Fin 10 → ℝ := fun i ↦ if i.val < 7 then 0 else 2
    let wStar : EuclideanSpace ℝ (Fin n) := 0
    let bStar : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochEpsSVRObj P X Y ε lam p.1 p.2)
      univ (wStar, bStar) ∧
      ((2 * ε : ℝ) : EReal) <
        essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P ∧
      Ico (P.real {i | |linearResidual X Y wStar bStar i| < ε})
        (P.real {i | |linearResidual X Y wStar bStar i| ≤ ε}) = Ico (0 : ℝ) (7 / 10) ∧
      (0 : ℝ) ∈ Ico (P.real {i | |linearResidual X Y wStar bStar i| < ε})
        (P.real {i | |linearResidual X Y wStar bStar i| ≤ ε}) ∧
      stochNuSVRObj P X Y 0 lam 0 0 < stochNuSVRObj P X Y 0 lam wStar bStar ∧
      ¬ IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y 0 lam p.1 p.2)
        univ (wStar, bStar) := by
  intro P X Y wStar bStar ε
  have hP : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hcard_lt : (Finset.univ.filter fun i : Fin 10 ↦ i.val < 7).card = 7 := by decide
  have hcard_ge : (Finset.univ.filter fun i : Fin 10 ↦ ¬ i.val < 7).card = 3 := by decide
  have hsum_ite : ∀ a c : ℝ,
      (∑ i : Fin 10, (if i.val < 7 then a else c)) = 7 * a + 3 * c := by
    intro a c
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
      nsmul_eq_mul, nsmul_eq_mul]
    norm_num
  have heps_eval : ∀ w : EuclideanSpace ℝ (Fin n), ∀ b : ℝ,
      stochEpsSVRObj P X Y ε lam w b =
        (7 / 10 : ℝ) * max (|b| - 1 / 2) 0 + (3 / 10 : ℝ) * max (|2 - b| - 1 / 2) 0 +
          (lam / 2) * ‖w‖ ^ 2 := by
    intro w b
    rw [stochEpsSVRObj_apply, vapnikErrorReal_apply, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_fin, smul_eq_mul]
    have hcongr : ∑ i : Fin 10, vapnikLoss ε (linearResidual X Y w b i) =
        ∑ i : Fin 10, (if i.val < 7 then max (|b| - 1 / 2) 0 else max (|2 - b| - 1 / 2) 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [X, Y, ε]
      simp only [linearResidual_apply, inner_zero_right, zero_add, vapnikLoss_apply]
      split_ifs <;> simp
    rw [hcongr, hsum_ite]
    ring
  have hmin_eps : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochEpsSVRObj P X Y ε lam p.1 p.2) univ (wStar, bStar) := by
    rw [isMinOn_univ_iff]
    rintro ⟨w, b⟩
    dsimp only [wStar, bStar]
    rw [heps_eval 0 (1 / 2), heps_eval w b]
    have hval : (7 / 10 : ℝ) * max (|(1 / 2 : ℝ)| - 1 / 2) 0 +
        (3 / 10 : ℝ) * max (|2 - (1 / 2 : ℝ)| - 1 / 2) 0 +
        (lam / 2) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 3 / 10 := by norm_num
    rw [hval]
    have h0 : 0 ≤ max (|b| - 1 / 2) 0 := le_max_right _ _
    have h1 : b - 1 / 2 ≤ max (|b| - 1 / 2) 0 :=
      (sub_le_sub_right (le_abs_self b) _).trans (le_max_left _ _)
    have h2 : 3 / 2 - b ≤ max (|2 - b| - 1 / 2) 0 :=
      (show 3 / 2 - b ≤ |2 - b| - 1 / 2 by linarith [le_abs_self (2 - b)]).trans (le_max_left _ _)
    have hreg : 0 ≤ (lam / 2) * ‖w‖ ^ 2 := by positivity
    linarith
  have hP_sing : ∀ i : Fin 10, P {i} ≠ 0 := fun i ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Fintype.card_fin, Measure.count_singleton]; simp
  have hinf : essInf (fun i ↦ (Y i : EReal)) P ≤ ((0 : ℝ) : EReal) := by
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ i ∂P, ((0 : ℝ) : EReal) < (Y i : EReal) :=
      (ae_essInf_le (f := fun i ↦ (Y i : EReal)) (μ := P)).mono fun i hi ↦ hlt.trans_le hi
    have hnull : P {i : Fin 10 | ¬ ((0 : ℝ) : EReal) < (Y i : EReal)} = 0 := ae_iff.mp hae
    have h0 : (0 : Fin 10) ∈ {i : Fin 10 | ¬ ((0 : ℝ) : EReal) < (Y i : EReal)} := by simp [Y]
    exact hP_sing 0 (measure_mono_null (singleton_subset_iff.mpr h0) hnull)
  have hsup : ((2 : ℝ) : EReal) ≤ essSup (fun i ↦ (Y i : EReal)) P := by
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ i ∂P, (Y i : EReal) < ((2 : ℝ) : EReal) :=
      (ae_le_essSup (f := fun i ↦ (Y i : EReal)) (μ := P)).mono fun i hi ↦ hi.trans_lt hlt
    have hnull : P {i : Fin 10 | ¬ (Y i : EReal) < ((2 : ℝ) : EReal)} = 0 := ae_iff.mp hae
    have h9 : (9 : Fin 10) ∈ {i : Fin 10 | ¬ (Y i : EReal) < ((2 : ℝ) : EReal)} := by simp [Y]
    exact hP_sing 9 (measure_mono_null (singleton_subset_iff.mpr h9) hnull)
  have hrange : ((2 * ε : ℝ) : EReal) <
      essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P := by
    have hneg : - ((0 : ℝ) : EReal) ≤ - essInf (fun i ↦ (Y i : EReal)) P :=
      EReal.neg_le_neg_iff.mpr hinf
    have h2 : ((2 : ℝ) : EReal) ≤
        essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P := by
      calc
        ((2 : ℝ) : EReal) = ((2 : ℝ) : EReal) + (- ((0 : ℝ) : EReal)) := by simp
        _ ≤ essSup (fun i ↦ (Y i : EReal)) P + (- essInf (fun i ↦ (Y i : EReal)) P) :=
          add_le_add hsup hneg
    have h12 : ((2 * ε : ℝ) : EReal) < ((2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; norm_num)
    exact h12.trans_le h2
  have hset_lt : {i : Fin 10 | |linearResidual X Y wStar bStar i| < ε} = ∅ := by
    ext i
    dsimp only [X, Y, wStar, bStar, ε]
    simp only [linearResidual_apply, inner_zero_right, zero_add, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_lt]
    split_ifs <;> norm_num
  have hset_le : {i : Fin 10 | |linearResidual X Y wStar bStar i| ≤ ε} =
      ↑(Finset.univ.filter fun i : Fin 10 ↦ i.val < 7) := by
    ext i
    dsimp only [X, Y, wStar, bStar, ε]
    simp only [linearResidual_apply, inner_zero_right, zero_add, mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.val < 7 <;> simp [h]; norm_num
  have hreal_le : P.real {i | |linearResidual X Y wStar bStar i| ≤ ε} = 7 / 10 := by
    rw [hset_le, measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
      Measure.count_apply_finset, hcard_lt, ENNReal.toReal_div]
    norm_num
  have hIco_eq : Ico (P.real {i | |linearResidual X Y wStar bStar i| < ε})
      (P.real {i | |linearResidual X Y wStar bStar i| ≤ ε}) = Ico (0 : ℝ) (7 / 10) := by
    rw [hset_lt, measureReal_empty, hreal_le]
  have h0_mem : (0 : ℝ) ∈ Ico (P.real {i | |linearResidual X Y wStar bStar i| < ε})
      (P.real {i | |linearResidual X Y wStar bStar i| ≤ ε}) := by
    rw [hIco_eq]; exact ⟨le_rfl, by norm_num⟩
  have hnu_eval : ∀ b : ℝ, stochNuSVRObj P X Y 0 lam 0 b =
      (7 / 10 : ℝ) * |b| + (3 / 10 : ℝ) * |2 - b| := by
    intro b
    have hZ : Integrable (linearResidual X Y (0 : EuclideanSpace ℝ (Fin n)) b) P :=
      Integrable.of_finite
    have : IsProbabilityMeasure
        (P.map (fun i ↦ |linearResidual X Y (0 : EuclideanSpace ℝ (Fin n)) b i|)) :=
      (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr hP
    rw [stochNuSVRObj_apply, cvarNorm_apply, sub_zero, one_mul, rvExpectedShortfall_apply,
      expectedShortfall_zero, integral_map hZ.abs.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
    have hcongr : ∑ i : Fin 10, |linearResidual X Y (0 : EuclideanSpace ℝ (Fin n)) b i| =
        ∑ i : Fin 10, (if i.val < 7 then |b| else |2 - b|) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [X, Y]
      simp only [linearResidual_apply, inner_zero_left, zero_add]
      split_ifs <;> simp
    rw [hcongr, hsum_ite]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    ring
  have hnu_0 : stochNuSVRObj P X Y 0 lam 0 0 = 3 / 5 := by rw [hnu_eval 0]; norm_num
  have hnu_star : stochNuSVRObj P X Y 0 lam wStar bStar = 4 / 5 := by
    dsimp only [wStar, bStar]; rw [hnu_eval (1 / 2)]; norm_num
  have hlt_nu : stochNuSVRObj P X Y 0 lam 0 0 < stochNuSVRObj P X Y 0 lam wStar bStar := by
    rw [hnu_0, hnu_star]; norm_num
  refine ⟨hmin_eps, hrange, hIco_eq, h0_mem, hlt_nu, fun hmin ↦ ?_⟩
  exact absurd (isMinOn_univ_iff.mp hmin (0, 0)) (not_le_of_gt hlt_nu)

end Equivalence

end Papers.arxiv_2212_09178
