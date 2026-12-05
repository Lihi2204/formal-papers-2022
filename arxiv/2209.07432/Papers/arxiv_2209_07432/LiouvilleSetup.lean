module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2209_07432.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2209_07432.Method
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Cutoff Flows, Pushforward Curves, Occupation Measures, and Forward Liouville Identities

This module sets up the measure-theoretic reformulation of the deterministic optimal-expectation
problem from Section 5 of Covella and Fantuzzi (`arXiv:2209.07432`), working in Lean with
standard axioms:

- Smooth spatial cutoff vector fields on compact trajectory sets `X` and their globally Lipschitz
  nonautonomous flows agreeing with `odeFlow f` on `[0, T] × X₀`.
- The pushforward time-marginal curve `pushforwardCurve`, the space-time occupation measure
  `occupationMeasure`, the relaxed Liouville identity `IsRelaxedMeasuresIdentity`, and the
  measure optimization problem
  `primalMeasureMaxExpectation`.
- Forward proofs of `\label{e:pushforward-conditions}`, and admissibility of `(μ₀,
  occupationMeasure f T μ₀, μ_T)`.

## Main declarations

- `Papers.arxiv_2209_07432.exists_cutoff_velocity_and_flow`: smooth compactly supported
  cutoff velocity field agreeing with `f` on `[0, T] × X` and globally Lipschitz flow agreeing
  with `odeFlow f` on `[0, T] × X₀`.
- `Papers.arxiv_2209_07432.pushforwardCurve`,
  `Papers.arxiv_2209_07432.occupationMeasure`: pushforward state laws `μ_t` and occupation
  measure `μ`.
- `Papers.arxiv_2209_07432.IsRelaxedMeasuresIdentity`,
  `Papers.arxiv_2209_07432.IsPrimalMeasureAdmissible`,
  `Papers.arxiv_2209_07432.primalMeasureMaxExpectation`: measure-theoretic primal problem.
- `Papers.arxiv_2209_07432.integral_pushforwardCurve`,
  `Papers.arxiv_2209_07432.isContinuityEquation_pushforwardCurve`,
  `Papers.arxiv_2209_07432.measures_identity_of_pushforward`,
  `Papers.arxiv_2209_07432.isPrimalMeasureAdmissible_occupationMeasure`,
  `Papers.arxiv_2209_07432.primalMaxExpectation_le_primalMeasureMaxExpectation`: forward
  identities and relaxation lower bound.

## Source correspondence

- `\label{e:pushforward-conditions}` (`Sections/05-proofs.tex:8–12`): `pushforwardCurve`,
  `integral_pushforwardCurve`.
- `\label{e:setup:weak-liouville}` (`Sections/05-proofs.tex:22–26`):
  `isContinuityEquation_pushforwardCurve`.
- `\label{e:measures-identity}` (`Sections/05-proofs.tex:46–53`):
  `measures_identity_of_pushforward`.
- `\label{e:relaxed-measures-identity}` (`Sections/05-proofs.tex:114–119`):
  `IsRelaxedMeasuresIdentity`, `isRelaxedMeasuresIdentity_occupationMeasure`.
- `\label{e:setup:max-expectation-measures}` (`Sections/05-proofs.tex:150–160`):
  `IsPrimalMeasureAdmissible`, `primalMeasureMaxExpectation`,
  `primalMaxExpectation_le_primalMeasureMaxExpectation`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2209_07432

section CutoffAndFlow

private lemma continuous_nonautFlowGlobal_zero {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0} {M : ℝ}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hM : 0 ≤ M) (hv_bd : ∀ t x, ‖v t x‖ ≤ M) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.nonautFlowGlobal v 0 p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a : ℝ := min 0 t₀ - 1
  let b : ℝ := max 0 t₀ + 1
  have h0_mem : (0 : ℝ) ∈ Icc a b :=
    ⟨by linarith [min_le_left 0 t₀], by linarith [le_max_left 0 t₀]⟩
  let C₁ : ℝ := Real.exp ((L : ℝ) * (|t₀| + 1))
  have hC₁ : 0 < C₁ := Real.exp_pos _
  let δ : ℝ := min 1 (min (ε / (2 * C₁)) (ε / (2 * (M + 1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨t, x⟩ hdist
  have ht_sub : |t - t₀| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
  have hx_dist : dist x x₀ < δ := by
    simpa [Prod.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
  have ht_lt1 : |t - t₀| < 1 := ht_sub.trans_le (min_le_left _ _)
  have ht_mem : t ∈ Icc a b := by
    have h1 := (abs_lt.mp ht_lt1).1
    have h2 := (abs_lt.mp ht_lt1).2
    exact ⟨by linarith [min_le_right 0 t₀], by linarith [le_max_right 0 t₀]⟩
  have hv_lip_all : ∀ τ : ℝ, ∀ y z, ‖v τ y - v τ z‖ ≤ (L : ℝ) * ‖y - z‖ := fun τ y z ↦ by
    simpa [dist_eq_norm] using (hv_lip τ).dist_le_mul y z
  have hv_lip' : ∀ τ ∈ Icc a b, ∀ y z, ‖v τ y - v τ z‖ ≤ (L : ℝ) * ‖y - z‖ := fun τ _ ↦
    hv_lip_all τ
  have hdx : dist (ODE.nonautFlowGlobal v 0 x t) (ODE.nonautFlowGlobal v 0 x₀ t) ≤
      dist x x₀ * Real.exp ((L : ℝ) * |t - 0|) := by
    rw [ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht_mem hv_cont.continuousOn hv_lip' x,
      ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht_mem hv_cont.continuousOn hv_lip' x₀]
    exact ODE.dist_nonautFlow_self_le h0_mem ht_mem hv_cont.continuousOn hv_lip' x x₀
  have htabs : |t - 0| ≤ |t₀| + 1 := by
    have ht_eq : t - 0 = (t - t₀) + t₀ := by ring
    rw [ht_eq]
    exact (abs_add_le _ _).trans (by linarith [ht_lt1])
  have hdx' : dist (ODE.nonautFlowGlobal v 0 x t) (ODE.nonautFlowGlobal v 0 x₀ t) < ε / 2 := by
    have h1 : dist x x₀ * Real.exp ((L : ℝ) * |t - 0|) ≤ dist x x₀ * C₁ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs L.coe_nonneg))
        dist_nonneg
    have hδx : dist x x₀ < ε / (2 * C₁) :=
      hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : dist x x₀ * C₁ < ε / 2 := by
      calc dist x x₀ * C₁ < (ε / (2 * C₁)) * C₁ := mul_lt_mul_of_pos_right hδx hC₁
        _ = ε / 2 := by field_simp [hC₁.ne']
    exact (hdx.trans h1).trans_lt h3
  have hdt : dist (ODE.nonautFlowGlobal v 0 x₀ t) (ODE.nonautFlowGlobal v 0 x₀ t₀) < ε / 2 := by
    have hmv : ‖ODE.nonautFlowGlobal v 0 x₀ t - ODE.nonautFlowGlobal v 0 x₀ t₀‖ ≤ M * ‖t - t₀‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun τ _ ↦ (ODE.hasDerivAt_nonautFlowGlobal hv_cont hv_lip_all 0 x₀ τ).differentiableAt)
        (fun τ _ ↦ by
          rw [(ODE.hasDerivAt_nonautFlowGlobal hv_cont hv_lip_all 0 x₀ τ).deriv]
          exact hv_bd τ _)
        (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs] at hmv
    rw [dist_eq_norm]
    have hδt : |t - t₀| < ε / (2 * (M + 1)) :=
      ht_sub.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hM1 : 0 < M + 1 := by linarith
    calc ‖ODE.nonautFlowGlobal v 0 x₀ t - ODE.nonautFlowGlobal v 0 x₀ t₀‖
        ≤ M * |t - t₀| := hmv
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hδt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Given compact `X`, `0 ≤ T`, and `f ∈ C¹`, there exists a smooth compactly supported cutoff
`χ` equal to `1` on `X`, a bounded globally Lipschitz cutoff velocity `v` agreeing with `f` on
`[0, T] × X`, and a global jointly continuous flow `Φ` agreeing with `odeFlow f` on `[0, T] × X₀`
for any trajectory-invariant set `X₀` under `IsUniqueForwardODE f`. -/
theorem exists_cutoff_velocity_and_flow {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    ∃ (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ≥0) (M : ℝ)
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (χ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ range χ ⊆ Icc 0 1 ∧ HasCompactSupport χ ∧ (∀ x ∈ X, χ x = 1) ∧
      Continuous (Function.uncurry v) ∧ (∀ t, LipschitzWith L (v t)) ∧
      0 ≤ M ∧ (∀ t x, ‖v t x‖ ≤ M) ∧ (∀ t ∈ Icc 0 T, ∀ x ∈ X, v t x = f t x) ∧
      (∀ s x, Φ s s x = x) ∧
      (∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ 0 p.1 p.2) ∧
      ∀ {X₀ : Set (EuclideanSpace ℝ (Fin n))}, IsUniqueForwardODE f →
        (∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) →
        ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t = Φ 0 t x₀ := by
  obtain ⟨χ, hχ_cd, hχ_range, hχ_int, hχ_supp, _⟩ :=
    hX.exists_contDiff_cutoff isOpen_univ (subset_univ X)
  have hχ_one : ∀ x ∈ X, χ x = 1 := fun x hx ↦ mem_preimage.mp (interior_subset (hχ_int hx))
  have hχ_mem : ∀ x, χ x ∈ Icc 0 1 := fun x ↦ hχ_range (mem_range_self x)
  let v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ χ x • f (projIcc 0 T hT t) x
  have hv_cont : Continuous (Function.uncurry v) := by
    have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((projIcc 0 T hT p.1 : ℝ), p.2) :=
      (continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp continuous_fst)).prodMk
        continuous_snd
    exact (hχ_cd.continuous.comp continuous_snd).smul (hf.continuous.comp h1)
  have hKχ : IsCompact (tsupport χ) := hχ_supp
  have hS : IsCompact (Icc 0 T ×ˢ tsupport χ) := isCompact_Icc.prod hKχ
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hM_f : ∀ t ∈ Icc 0 T, ∀ x ∈ tsupport χ, ‖f t x‖ ≤ M := fun t ht x hx ↦ by
    have hb : ‖‖Function.uncurry f (t, x)‖‖ ≤ M₀ := hM₀ (t, x) ⟨ht, hx⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left M₀ 0)
  have hv_bd : ∀ t x, ‖v t x‖ ≤ M := fun t x ↦ by
    by_cases hx : x ∈ tsupport χ
    · have hp : (projIcc 0 T hT t : ℝ) ∈ Icc 0 T := (projIcc 0 T hT t).2
      calc ‖v t x‖ = |χ x| * ‖f (projIcc 0 T hT t) x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * M := by
          gcongr
          · rw [abs_of_nonneg (hχ_mem x).1]
            exact (hχ_mem x).2
          · exact hM_f _ hp x hx
        _ = M := one_mul M
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simpa [v, h0] using hM
  obtain ⟨Lχ₀, hLχ₀⟩ := (hχ_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ_supp.fderiv ℝ)
  have hdf : Continuous (fderiv ℝ (Function.uncurry f)) := hf.continuous_fderiv one_ne_zero
  obtain ⟨Lf₀, hLf₀⟩ := hS.exists_bound_of_continuousOn hdf.norm.continuousOn
  let L_real : ℝ := max (max Lχ₀ 0 * M + max Lf₀ 0) 0
  let L : ℝ≥0 := ⟨L_real, le_max_right _ 0⟩
  have hv_lip : ∀ t, LipschitzWith L (v t) := fun t ↦ by
    let t' : ℝ := (projIcc 0 T hT t : ℝ)
    have ht' : t' ∈ Icc 0 T := (projIcc 0 T hT t).2
    have hft'_cd : ContDiff ℝ 1 (f t') := hf.comp (contDiff_const.prodMk contDiff_id)
    have hχ_cd1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
    have hdiff : Differentiable ℝ (v t) :=
      (hχ_cd1.differentiable one_ne_zero).smul (hft'_cd.differentiable one_ne_zero)
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
    change ‖fderiv ℝ (v t) x‖ ≤ L_real
    by_cases hx : x ∈ tsupport χ
    · have hfd : fderiv ℝ (v t) x =
          χ x • fderiv ℝ (f t') x + (fderiv ℝ χ x).smulRight (f t' x) :=
        fderiv_smul (hχ_cd1.differentiable one_ne_zero x) (hft'_cd.differentiable one_ne_zero x)
      have hcomp : fderiv ℝ (f t') x =
          (fderiv ℝ (Function.uncurry f) (t', x)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) := by
        have h1 := ((hf.differentiable one_ne_zero) (t', x)).hasFDerivAt
        have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (t', w))
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) x :=
          (hasFDerivAt_const t' x).prodMk (hasFDerivAt_id x)
        exact (h1.comp x h2).fderiv
      have hfd_f : ‖fderiv ℝ (f t') x‖ ≤ max Lf₀ 0 := by
        rw [hcomp]
        have hb : ‖‖fderiv ℝ (Function.uncurry f) (t', x)‖‖ ≤ Lf₀ := hLf₀ (t', x) ⟨ht', hx⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
        calc ‖(fderiv ℝ (Function.uncurry f) (t', x)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖
            ≤ ‖fderiv ℝ (Function.uncurry f) (t', x)‖ *
                ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ max Lf₀ 0 * 1 := mul_le_mul (hb.trans (le_max_left Lf₀ 0))
              (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (EuclideanSpace ℝ (Fin n)))
              (norm_nonneg _) (le_max_right _ 0)
          _ = max Lf₀ 0 := mul_one _
      have hfd_χ : ‖fderiv ℝ χ x‖ ≤ max Lχ₀ 0 := (hLχ₀ x).trans (le_max_left Lχ₀ 0)
      rw [hfd]
      calc ‖χ x • fderiv ℝ (f t') x + (fderiv ℝ χ x).smulRight (f t' x)‖
          ≤ ‖χ x • fderiv ℝ (f t') x‖ + ‖(fderiv ℝ χ x).smulRight (f t' x)‖ := norm_add_le _ _
        _ ≤ |χ x| * ‖fderiv ℝ (f t') x‖ + ‖fderiv ℝ χ x‖ * ‖f t' x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
          rw [ContinuousLinearMap.smulRight_apply, norm_smul]
          exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w)
            (norm_nonneg _)).trans_eq (by ring)
        _ ≤ 1 * max Lf₀ 0 + max Lχ₀ 0 * M := by
          have hχ1 : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ_mem x).1]; exact (hχ_mem x).2
          have h1 : |χ x| * ‖fderiv ℝ (f t') x‖ ≤ 1 * max Lf₀ 0 :=
            mul_le_mul hχ1 hfd_f (norm_nonneg _) zero_le_one
          have h2 : ‖fderiv ℝ χ x‖ * ‖f t' x‖ ≤ max Lχ₀ 0 * M :=
            mul_le_mul hfd_χ (hM_f t' ht' x hx) (norm_nonneg _) (le_max_right _ 0)
          exact add_le_add h1 h2
        _ ≤ L_real := by rw [one_mul, add_comm]; exact le_max_left _ _
    · have hev : v t =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        simp [v, image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq]
      simp [L_real]
  let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun s r x ↦ ODE.nonautFlowGlobal v s x r
  have hv_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ X, v t x = f t x := fun t ht x hx ↦ by
    simp [v, projIcc_of_mem hT ht, hχ_one x hx]
  have hv_lip' : ∀ τ : ℝ, ∀ y z, ‖v τ y - v τ z‖ ≤ (L : ℝ) * ‖y - z‖ := fun τ y z ↦ by
    simpa [dist_eq_norm] using (hv_lip τ).dist_le_mul y z
  refine ⟨v, L, M, Φ, χ, hχ_cd, hχ_range, hχ_supp, hχ_one, hv_cont, hv_lip, hM, hv_bd, hv_eq,
    fun s x ↦ ODE.nonautFlowGlobal_init v s x,
    fun s x τ ↦ ODE.hasDerivAt_nonautFlowGlobal hv_cont hv_lip' s x τ,
    continuous_nonautFlowGlobal_zero hv_cont hv_lip hM hv_bd, ?_⟩
  intro X₀ huniq hinv x₀ hx₀ t ht
  obtain ⟨γ₀, hγ₀, _⟩ := huniq x₀
  have hsol : IsODESolution f x₀ (odeFlow f x₀) := isODESolution_odeFlow ⟨γ₀, hγ₀⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hflow_eq : EqOn (odeFlow f x₀) (ODE.nonautFlow v 0 T 0 x₀) (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt h0_mem hv_cont.continuousOn (fun τ _ ↦ hv_lip' τ)
      (hsol.continuousOn.mono Icc_subset_Ici_self) (odeFlow_zero f x₀) fun τ hτ ↦ by
        have hd := hsol.hasDerivWithinAt_Icc T hτ
        rwa [← hv_eq τ hτ _ (hinv x₀ hx₀ τ hτ)] at hd
  rw [hflow_eq ht, ← ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht hv_cont.continuousOn
    (fun τ _ ↦ hv_lip' τ) x₀]

end CutoffAndFlow

section MeasureReformulationDefs

variable {n m : ℕ}

/-- Pushforward state distribution `μ_t := (x(t; ·))_* μ₀` along `odeFlow f · t`. -/
@[expose] noncomputable def pushforwardCurve
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  μ₀.map (fun x₀ ↦ odeFlow f x₀ t)

/-- Definitional unfolding of `pushforwardCurve`. -/
theorem pushforwardCurve_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    pushforwardCurve f μ₀ t = μ₀.map (fun x₀ ↦ odeFlow f x₀ t) :=
  rfl

/-- Space-time occupation measure `μ := (t, x₀) ↦ (t, odeFlow f x₀ t)_* (dt|_{[0,T]} ⊗ μ₀)`
in `FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))`. -/
@[expose] noncomputable def occupationMeasure
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  let base : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)) :=
    ⟨(volume.restrict (Icc 0 T)).prod (μ₀ : Measure _), by
      have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
      infer_instance⟩
  base.map (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, odeFlow f p.2 p.1))

/-- Definitional unfolding of `occupationMeasure`. -/
theorem occupationMeasure_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (occupationMeasure f T μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) =
      ((volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, odeFlow f p.2 p.1)) :=
  rfl

/-- Relaxed weak Liouville identity `\label{e:relaxed-measures-identity}`:
`∫ ℒv dμ = ∫ v(T, ·) dν - ∫ v(0, ·) dλ` for all `v ∈ C¹`. -/
@[expose] def IsRelaxedMeasuresIdentity
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (lam : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 v →
    ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(mu : Measure _) =
      ∫ x, v (T, x) ∂(nu : Measure _) - ∫ x, v (0, x) ∂(lam : Measure _)

/-- Definitional unfolding of `IsRelaxedMeasuresIdentity`. -/
theorem isRelaxedMeasuresIdentity_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (lam : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsRelaxedMeasuresIdentity f T lam mu nu =
      (∀ v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 v →
        ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(mu : Measure _) =
          ∫ x, v (T, x) ∂(nu : Measure _) - ∫ x, v (0, x) ∂(lam : Measure _)) :=
  rfl

/-- Characterization of `IsRelaxedMeasuresIdentity`. -/
@[simp, grind =]
theorem isRelaxedMeasuresIdentity_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} {lam : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {mu : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    {nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    IsRelaxedMeasuresIdentity f T lam mu nu ↔
      ∀ v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 v →
        ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(mu : Measure _) =
          ∫ x, v (T, x) ∂(nu : Measure _) - ∫ x, v (0, x) ∂(lam : Measure _) :=
  Iff.rfl

/-- Admissibility of `(μ₀, μ, ν)` for the relaxed measure linear program. -/
@[expose] def IsPrimalMeasureAdmissible
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ₀ ∈ probMeasuresOn X₀ ∧ ν ∈ probMeasuresOn X ∧ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X) ∧
    IsRelaxedMeasuresIdentity f T μ₀ μ ν ∧ InitialMomentsLe μ₀ h c

/-- Definitional unfolding of `IsPrimalMeasureAdmissible`. -/
theorem isPrimalMeasureAdmissible_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν =
      (μ₀ ∈ probMeasuresOn X₀ ∧ ν ∈ probMeasuresOn X ∧ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X) ∧
        IsRelaxedMeasuresIdentity f T μ₀ μ ν ∧ InitialMomentsLe μ₀ h c) :=
  rfl

/-- Characterization of `IsPrimalMeasureAdmissible`. -/
@[simp, grind =]
theorem isPrimalMeasureAdmissible_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν ↔
      μ₀ ∈ probMeasuresOn X₀ ∧ ν ∈ probMeasuresOn X ∧ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X) ∧
        IsRelaxedMeasuresIdentity f T μ₀ μ ν ∧ InitialMomentsLe μ₀ h c :=
  Iff.rfl

/-- Maximal expectation over relaxed measure triples `(μ₀, μ, ν)`. -/
@[expose] noncomputable def primalMeasureMaxExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sSup {val : EReal | ∃ μ₀ μ ν, IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν ∧
    val = ((∫ x, g x ∂(ν : Measure _) : ℝ) : EReal)}

/-- Definitional unfolding of `primalMeasureMaxExpectation`. -/
theorem primalMeasureMaxExpectation_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    primalMeasureMaxExpectation f X₀ X T g h c =
      sSup {val : EReal | ∃ μ₀ μ ν, IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν ∧
        val = ((∫ x, g x ∂(ν : Measure _) : ℝ) : EReal)} :=
  rfl

/-- Upper-bound characterization for `primalMeasureMaxExpectation`. -/
theorem primalMeasureMaxExpectation_le_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {b : EReal} :
    primalMeasureMaxExpectation f X₀ X T g h c ≤ b ↔
      ∀ μ₀ μ ν, IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν →
        ((∫ x, g x ∂(ν : Measure _) : ℝ) : EReal) ≤ b := by
  rw [primalMeasureMaxExpectation_def, sSup_le_iff]
  exact ⟨fun H μ₀ μ ν hadm ↦ H _ ⟨μ₀, μ, ν, hadm, rfl⟩,
    fun H _ ⟨μ₀, μ, ν, hadm, hval⟩ ↦ hval ▸ H μ₀ μ ν hadm⟩

/-- Witness lower bound for `primalMeasureMaxExpectation`. -/
theorem le_primalMeasureMaxExpectation_of_admissible
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hadm : IsPrimalMeasureAdmissible f X₀ X T h c μ₀ μ ν) :
    ((∫ x, g x ∂(ν : Measure _) : ℝ) : EReal) ≤ primalMeasureMaxExpectation f X₀ X T g h c :=
  le_sSup ⟨μ₀, μ, ν, hadm, rfl⟩

end MeasureReformulationDefs

section ForwardPushforward

variable {n m : ℕ}

private lemma aemeasurable_odeFlow_at_time
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEMeasurable (fun x₀ ↦ odeFlow f x₀ t) (μ₀ : Measure _) := by
  obtain ⟨_, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_cont, hagree⟩ :=
    exists_cutoff_velocity_and_flow hX hT hf
  have hcont : Continuous (fun x₀ ↦ Φ 0 t x₀) :=
    hΦ_cont.comp (continuous_const.prodMk continuous_id)
  have hmem : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hae : (fun x₀ ↦ Φ 0 t x₀) =ᵐ[(μ₀ : Measure _)] (fun x₀ ↦ odeFlow f x₀ t) :=
    hmem.mono fun x₀ hx₀ ↦ (hagree huniq hinv x₀ hx₀ t ht).symm
  exact hcont.aemeasurable.congr hae

private lemma aemeasurable_odeFlow_prod
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀) :
    AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, odeFlow f p.2 p.1))
      ((volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)) := by
  obtain ⟨_, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_cont, hagree⟩ :=
    exists_cutoff_velocity_and_flow hX hT hf
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, Φ 0 p.1 p.2)) :=
    continuous_fst.prodMk hΦ_cont
  have hmem1 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  have hmem2 : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hmem : ∀ᵐ p ∂((volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)),
      p.1 ∈ Icc 0 T ∧ p.2 ∈ X₀ :=
    (Measure.quasiMeasurePreserving_fst.ae hmem1).and
      (Measure.quasiMeasurePreserving_snd.ae hmem2)
  have hae : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, Φ 0 p.1 p.2)) =ᵐ[
      (volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)]
      (fun p ↦ (p.1, odeFlow f p.2 p.1)) :=
    hmem.mono fun p hp ↦ Prod.ext rfl (hagree huniq hinv p.2 hp.2 p.1 hp.1).symm
  exact hcont.aemeasurable.congr hae

/-- Pushforward formula `\label{e:pushforward-conditions}`: integrating a continuous observable
`Ψ` against `pushforwardCurve f μ₀ t` equals `∫ x₀, Ψ (odeFlow f x₀ t) dμ₀`. -/
theorem integral_pushforwardCurve
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    ∫ x, Ψ x ∂(pushforwardCurve f μ₀ t : Measure _) =
      ∫ x₀, Ψ (odeFlow f x₀ t) ∂(μ₀ : Measure _) := by
  rw [pushforwardCurve_def, ProbabilityMeasure.toMeasure_map]
  exact integral_map (aemeasurable_odeFlow_at_time hT hf huniq hX hinv hμ₀ ht)
    hΨ.aestronglyMeasurable

/-- Along invariant trajectories, `pushforwardCurve f μ₀ t` belongs to `probMeasuresOn X` for
every `t ∈ [0, T]`. -/
theorem pushforwardCurve_mem_probMeasuresOn
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    pushforwardCurve f μ₀ t ∈ probMeasuresOn X := by
  rw [mem_probMeasuresOn_iff, pushforwardCurve_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable
      (aemeasurable_odeFlow_at_time hT hf huniq hX hinv hμ₀ ht) hX.measurableSet.compl]
  have hnull : (μ₀ : Measure _) X₀ᶜ = 0 := mem_probMeasuresOn_iff.mp hμ₀
  exact measure_mono_null (t := X₀ᶜ) (fun x₀ hx₀ hx₀_in ↦ hx₀ (hinv x₀ hx₀_in t ht)) hnull

private lemma lieDerivative_continuous_on_spaceTime
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) =
      fun p ↦ fderiv ℝ v p (1, f p.1 p.2) := funext fun p ↦
    lieDerivative_eq_fderiv ((hv.differentiable one_ne_zero).differentiableAt)
  rw [heq]
  exact (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk hf.continuous)

private lemma integral_lieDerivative_pushforward_and_occupation
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2
        ∂(occupationMeasure f T μ₀ : Measure _) =
      ∫ t in (0 : ℝ)..T,
        ∫ x, lieDerivative f v t x ∂(pushforwardCurve f μ₀ t : Measure _) ∧
      ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2
        ∂(occupationMeasure f T μ₀ : Measure _) =
      ∫ x, v (T, x) ∂(pushforwardCurve f μ₀ T : Measure _) -
        ∫ x, v (0, x) ∂(μ₀ : Measure _) := by
  obtain ⟨_, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_cont, hagree⟩ :=
    exists_cutoff_velocity_and_flow hX hT hf
  have hL_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) :=
    lieDerivative_continuous_on_spaceTime hf hv
  let K : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ X
  have hK : IsCompact K := isCompact_Icc.prod hX
  have hK_bd : ∃ C : ℝ, ∀ p ∈ K, ‖lieDerivative f v p.1 p.2‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hL_cont.continuousOn
    exact ⟨max C 0, fun p hp ↦ (hC p hp).trans (le_max_left C 0)⟩
  obtain ⟨C, hC⟩ := hK_bd
  have hC0 : 0 ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨p, hp⟩ := hne
      exact (norm_nonneg _).trans (hC p hp)
    · exfalso
      have hsub : X₀ = ∅ := by
        by_contra hX₀
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hX₀
        exact hne ⟨(0, x₀), ⟨le_rfl, hT⟩, by simpa using hinv x₀ hx₀ 0 ⟨le_rfl, hT⟩⟩
      have h0 := mem_probMeasuresOn_iff.mp hμ₀
      rw [hsub, compl_empty] at h0
      simp at h0
  let base : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)
  have hbase_fin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hae_prod := aemeasurable_odeFlow_prod hT hf huniq hX hinv hμ₀
  have hmem1 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T :=
    ae_restrict_mem measurableSet_Icc
  have hmem2 : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hmem_base : ∀ᵐ p ∂base, p.1 ∈ Icc 0 T ∧ p.2 ∈ X₀ :=
    (Measure.quasiMeasurePreserving_fst.ae hmem1).and
      (Measure.quasiMeasurePreserving_snd.ae hmem2)
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ lieDerivative f v p.1 (Φ 0 p.1 p.2)
  have hF_cont : Continuous F := hL_cont.comp (continuous_fst.prodMk hΦ_cont)
  have hF_ae : F =ᵐ[base] fun p ↦ lieDerivative f v p.1 (odeFlow f p.2 p.1) :=
    hmem_base.mono fun p hp ↦ by simp only [F, hagree huniq hinv p.2 hp.2 p.1 hp.1]
  have hF_bd : ∀ᵐ p ∂base, ‖F p‖ ≤ C :=
    hmem_base.mono fun p hp ↦ by
      have hpX : Φ 0 p.1 p.2 ∈ X := by
        rw [← hagree huniq hinv p.2 hp.2 p.1 hp.1]
        exact hinv p.2 hp.2 p.1 hp.1
      exact hC (p.1, Φ 0 p.1 p.2) ⟨hp.1, hpX⟩
  have hF_int : Integrable F base := (integrable_const C).mono' hF_cont.aestronglyMeasurable hF_bd
  have hocc_eq : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2
      ∂(occupationMeasure f T μ₀ : Measure _) = ∫ p, F p ∂base := by
    rw [occupationMeasure_def, integral_map hae_prod hL_cont.aestronglyMeasurable]
    exact integral_congr_ae hF_ae.symm
  have hstep1 : ∫ p, F p ∂base = ∫ t in (0 : ℝ)..T,
      ∫ x, lieDerivative f v t x ∂(pushforwardCurve f μ₀ t : Measure _) := by
    rw [integral_prod F hF_int, intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc (Eventually.of_forall fun t ht ↦ ?_)
    have hΨ : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v t x :=
      hL_cont.comp (continuous_const.prodMk continuous_id)
    rw [integral_pushforwardCurve hT hf huniq hX hinv hμ₀ ht hΨ]
    refine integral_congr_ae (hmem2.mono fun x₀ hx₀ ↦ ?_)
    dsimp [F]
    rw [hagree huniq hinv x₀ hx₀ t ht]
  have hstep2 : ∫ p, F p ∂base = ∫ x, v (T, x) ∂(pushforwardCurve f μ₀ T : Measure _) -
      ∫ x, v (0, x) ∂(μ₀ : Measure _) := by
    rw [integral_prod_symm F hF_int]
    have hftc : ∀ᵐ x₀ ∂(μ₀ : Measure _),
        ∫ t in (0 : ℝ)..T, F (t, x₀) = v (T, odeFlow f x₀ T) - v (0, x₀) := by
      refine hmem2.mono fun x₀ hx₀ ↦ ?_
      obtain ⟨γ₀, hγ₀, _⟩ := huniq x₀
      have hsol : IsODESolution f x₀ (odeFlow f x₀) := isODESolution_odeFlow ⟨γ₀, hγ₀⟩
      have hEq : EqOn (fun t ↦ F (t, x₀)) (fun t ↦ lieDerivative f v t (odeFlow f x₀ t))
          (Icc 0 T) := fun t ht ↦ by
        dsimp [F]
        rw [hagree huniq hinv x₀ hx₀ t ht]
      rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Icc hEq, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT]
      have hderiv : ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun τ ↦ v (τ, odeFlow f x₀ τ)) (lieDerivative f v t (odeFlow f x₀ t)) t :=
        fun t ht ↦ (hasDerivWithinAt_comp_lieDerivative hv
          (hsol.hasDerivWithinAt_Icc T (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
      have hcont_v : ContinuousOn (fun τ ↦ v (τ, odeFlow f x₀ τ)) (Icc 0 T) :=
        hv.continuous.comp_continuousOn
          (continuousOn_id.prodMk (hsol.continuousOn.mono Icc_subset_Ici_self))
      have hint_d : IntervalIntegrable (fun t ↦ lieDerivative f v t (odeFlow f x₀ t))
          volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
        have hcont_l : ContinuousOn (fun t ↦ lieDerivative f v t (odeFlow f x₀ t)) (Icc 0 T) :=
          hL_cont.comp_continuousOn
            (continuousOn_id.prodMk (hsol.continuousOn.mono Icc_subset_Ici_self))
        exact hcont_l.integrableOn_Icc
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_v hderiv hint_d
      simpa only [odeFlow_zero] using hres
    have hcongr : ∫ x₀, (∫ t in Icc 0 T, F (t, x₀)) ∂(μ₀ : Measure _) =
        ∫ x₀, (v (T, odeFlow f x₀ T) - v (0, x₀)) ∂(μ₀ : Measure _) := by
      refine integral_congr_ae (hftc.mono fun x₀ hx₀ ↦ ?_)
      rwa [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hx₀
    have hintT : Integrable (fun x₀ ↦ v (T, odeFlow f x₀ T)) (μ₀ : Measure _) := by
      obtain ⟨CT, hCT⟩ := hX.exists_bound_of_continuousOn
        (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have haeT : ∀ᵐ x₀ ∂(μ₀ : Measure _), ‖v (T, odeFlow f x₀ T)‖ ≤ CT :=
        hmem2.mono fun x₀ hx₀ ↦ hCT _ (hinv x₀ hx₀ T ⟨hT, le_rfl⟩)
      have hcontT : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ v (T, x) :=
        hv.continuous.comp (continuous_const.prodMk continuous_id)
      have hmeasT : AEStronglyMeasurable (fun x₀ ↦ v (T, odeFlow f x₀ T)) (μ₀ : Measure _) :=
        hcontT.aestronglyMeasurable.comp_aemeasurable
          (aemeasurable_odeFlow_at_time hT hf huniq hX hinv hμ₀ ⟨hT, le_rfl⟩)
      exact (integrable_const CT).mono' hmeasT haeT
    have hint0 : Integrable (fun x₀ ↦ v (0, x₀)) (μ₀ : Measure _) := by
      obtain ⟨C0, hC0v⟩ := hX.exists_bound_of_continuousOn
        (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hae0 : ∀ᵐ x₀ ∂(μ₀ : Measure _), ‖v (0, x₀)‖ ≤ C0 :=
        hmem2.mono fun x₀ hx₀ ↦
          hC0v _ (by simpa using hinv x₀ hx₀ 0 ⟨le_rfl, hT⟩)
      exact (integrable_const C0).mono'
        (hv.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hae0
    have hΨT : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ v (T, x) :=
      hv.continuous.comp (continuous_const.prodMk continuous_id)
    rw [hcongr, integral_sub hintT hint0,
      integral_pushforwardCurve hT hf huniq hX hinv hμ₀ ⟨hT, le_rfl⟩ hΨT]
  exact ⟨hocc_eq.trans hstep1, hocc_eq.trans hstep2⟩

/-- **Integrated Liouville identity**: for every `v ∈ C¹`,
`∫_0^T ∫_X ℒv(t, x) dμ_t(x) dt = ∫_X v(T, x) dμ_T(x) - ∫_{X₀} v(0, x) dμ₀(x)`. -/
theorem measures_identity_of_pushforward
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ t in (0 : ℝ)..T, ∫ x, lieDerivative f v t x ∂(pushforwardCurve f μ₀ t : Measure _) =
      ∫ x, v (T, x) ∂(pushforwardCurve f μ₀ T : Measure _) -
        ∫ x, v (0, x) ∂(μ₀ : Measure _) := by
  obtain ⟨h1, h2⟩ := integral_lieDerivative_pushforward_and_occupation hT hf huniq hX hinv hμ₀ hv
  exact h1.symm.trans h2

/-- **Weak Liouville equation**: restricting the pushforward
curve `pushforwardCurve f μ₀` to `[0, T]` via `projIcc 0 T hT` yields a Borel measurable curve
solving `TauCeti.IsContinuityEquation` with velocity `f` on `(0, T)`. -/
theorem isContinuityEquation_pushforwardCurve
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀) :
    TauCeti.IsContinuityEquation
      (fun t ↦ (pushforwardCurve f μ₀ (projIcc 0 T hT t) : Measure _)) f 0 T := by
  obtain ⟨_, _, _, Φ, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_cont, hagree⟩ :=
    exists_cutoff_velocity_and_flow hX hT hf
  let μ_t : ℝ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ (pushforwardCurve f μ₀ (projIcc 0 T hT t) : Measure _)
  have hmem_μ₀ : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hμ_eq : ∀ t : ℝ, μ_t t = (μ₀ : Measure _).map (Φ 0 (projIcc 0 T hT t)) := fun t ↦ by
    simp only [μ_t, pushforwardCurve_def, ProbabilityMeasure.toMeasure_map]
    refine Measure.map_congr ?_
    exact hmem_μ₀.mono fun x₀ hx₀ ↦ hagree huniq hinv x₀ hx₀ _ (projIcc 0 T hT t).2
  have hmeas : Measurable μ_t := by
    have hfun : μ_t = fun t ↦ (μ₀ : Measure _).map (Φ 0 (projIcc 0 T hT t)) := funext hμ_eq
    rw [hfun]
    refine TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry ?_
    have hcont_t : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (projIcc 0 T hT p.1 : ℝ) :=
      continuous_subtype_val.comp ((continuous_projIcc (h := hT)).comp continuous_fst)
    have hcont_u : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Φ 0 (projIcc 0 T hT p.1) p.2 :=
      hΦ_cont.comp (hcont_t.prodMk continuous_snd)
    exact hcont_u.measurable
  have hmass_top : ∫⁻ t in Ioo 0 T, μ_t t univ < (⊤ : ℝ≥0∞) := by
    have hle : ∀ t ∈ Ioo 0 T, μ_t t univ = 1 := fun t _ ↦ by
      dsimp [μ_t]
      exact measure_univ
    rw [setLIntegral_congr_fun measurableSet_Ioo hle, setLIntegral_const, one_mul]
    exact measure_Ioo_lt_top
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod hX).exists_bound_of_continuousOn hf.continuous.norm.continuousOn
  have hen_top : ∫⁻ t in Ioo 0 T, ∫⁻ x, ‖f t x‖ₑ ∂μ_t t < (⊤ : ℝ≥0∞) := by
    let C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right C 0
    have hbound : ∀ t ∈ Ioo 0 T, ∫⁻ x, ‖f t x‖ₑ ∂μ_t t ≤ ENNReal.ofReal C' := fun t ht ↦ by
      have ht_icc : (projIcc 0 T hT t : ℝ) ∈ Icc 0 T := (projIcc 0 T hT t).2
      have hsupp : μ_t t Xᶜ = 0 :=
        mem_probMeasuresOn_iff.mp
          (pushforwardCurve_mem_probMeasuresOn hT hf huniq hX hinv hμ₀ ht_icc)
      have hae_mem : ∀ᵐ x ∂μ_t t, x ∈ X := mem_ae_iff.mpr hsupp
      have haeX : ∀ᵐ x ∂μ_t t, ‖f t x‖ₑ ≤ ENNReal.ofReal C' := by
        refine hae_mem.mono fun x hx ↦ ?_
        have hle₀ : ‖‖Function.uncurry f (t, x)‖‖ ≤ C := hC (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle₀
        have hle : ‖f t x‖ ≤ C' := hle₀.trans (le_max_left C 0)
        rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hC', ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe]
        exact hle
      calc ∫⁻ x, ‖f t x‖ₑ ∂μ_t t ≤ ∫⁻ _, ENNReal.ofReal C' ∂μ_t t := lintegral_mono_ae haeX
        _ = ENNReal.ofReal C' * μ_t t univ := lintegral_const _
        _ = ENNReal.ofReal C' := by
          have : IsProbabilityMeasure (μ_t t) := by dsimp [μ_t]; infer_instance
          simp [measure_univ]
    calc ∫⁻ t in Ioo 0 T, ∫⁻ x, ‖f t x‖ₑ ∂μ_t t
        ≤ ∫⁻ _ in Ioo 0 T, ENNReal.ofReal C' := setLIntegral_mono_ae' measurableSet_Ioo
          (Eventually.of_forall fun t ht ↦ hbound t ht)
      _ = ENNReal.ofReal C' * volume (Ioo 0 T) := setLIntegral_const _ _
      _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  refine ⟨hmeas, hf.continuous.measurable, hmass_top, hen_top, fun φ hφ hφc hφs ↦ ?_⟩
  have hφ0 : ∀ x, φ (0, x) = 0 := fun x ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.1.false
  have hφT : ∀ x, φ (T, x) = 0 := fun x ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφs hmem).1.2.false
  have hid := measures_identity_of_pushforward hT hf huniq hX hinv hμ₀ (hφ.of_le (by simp))
  simp_rw [hφT, hφ0, integral_zero, sub_zero] at hid
  have hcongr : ∀ t ∈ Ioo 0 T,
      ∫ x, fderiv ℝ φ (t, x) (1, f t x) ∂μ_t t =
        ∫ x, lieDerivative f φ t x ∂(pushforwardCurve f μ₀ t : Measure _) := by
    intro t ht
    have ht_eq : projIcc 0 T hT t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hT (Ioo_subset_Icc_self ht)
    dsimp [μ_t]
    rw [ht_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hdiff := ((hφ.of_le (by simp)).differentiable one_ne_zero).differentiableAt
      (x := (t, x))
    exact (lieDerivative_eq_fderiv hdiff).symm
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT, hid]

/-- The occupation measure `occupationMeasure f T μ₀` has mass `T` and is supported on
`[0, T] × X`. -/
theorem occupationMeasure_mem_massMeasuresOn
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀) :
    occupationMeasure f T μ₀ ∈ massMeasuresOn T (Icc 0 T ×ˢ X) := by
  rw [mem_massMeasuresOn_iff]
  have hae := aemeasurable_odeFlow_prod hT hf huniq hX hinv hμ₀
  have hbase_fin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  refine ⟨?_, ?_⟩
  · rw [occupationMeasure_def, Measure.map_apply_of_aemeasurable hae MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, sub_zero, measure_univ, mul_one]
  · rw [occupationMeasure_def, Measure.map_apply_of_aemeasurable hae
      (measurableSet_Icc.prod hX.measurableSet).compl]
    have hmem1 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T :=
      ae_restrict_mem measurableSet_Icc
    have hmem2 : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ :=
      mem_ae_iff.mpr (mem_probMeasuresOn_iff.mp hμ₀)
    have hmem : ∀ᵐ p ∂((volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)),
        p.1 ∈ Icc 0 T ∧ p.2 ∈ X₀ :=
      (Measure.quasiMeasurePreserving_fst.ae hmem1).and
        (Measure.quasiMeasurePreserving_snd.ae hmem2)
    let G : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | p.1 ∈ Icc 0 T ∧ p.2 ∈ X₀}
    have hnull : ((volume.restrict (Icc 0 T)).prod (μ₀ : Measure _)) Gᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hmem.mono fun p hp hnot ↦ hnot hp)
    exact measure_mono_null (t := Gᶜ)
      (fun p hp hgood ↦ hp ⟨hgood.1, hinv p.2 hgood.2 p.1 hgood.1⟩) hnull

/-- The occupation measure `occupationMeasure f T μ₀` together with `μ₀` and
`pushforwardCurve f μ₀ T` satisfies `\label{e:relaxed-measures-identity}`. -/
theorem isRelaxedMeasuresIdentity_occupationMeasure
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀) :
    IsRelaxedMeasuresIdentity f T μ₀ (occupationMeasure f T μ₀) (pushforwardCurve f μ₀ T) := by
  intro v hv
  exact (integral_lieDerivative_pushforward_and_occupation hT hf huniq hX hinv hμ₀ hv).2

/-- Every primal-admissible initial measure `μ₀` yields a primal-measure-admissible triple
`(μ₀, occupationMeasure f T μ₀, pushforwardCurve f μ₀ T)` with matching objective expectation. -/
theorem isPrimalMeasureAdmissible_occupationMeasure
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hadm : IsPrimalAdmissible f X₀ T g h c μ₀) :
    IsPrimalMeasureAdmissible f X₀ X T h c μ₀ (occupationMeasure f T μ₀)
        (pushforwardCurve f μ₀ T) ∧
      ∫ x, g x ∂(pushforwardCurve f μ₀ T : Measure _) =
        ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) := by
  rcases hadm with ⟨hμ₀, hmom, _⟩
  refine ⟨⟨hμ₀, pushforwardCurve_mem_probMeasuresOn hT hf huniq hX hinv hμ₀ ⟨hT, le_rfl⟩,
    occupationMeasure_mem_massMeasuresOn hT hf huniq hX hinv hμ₀,
    isRelaxedMeasuresIdentity_occupationMeasure hT hf huniq hX hinv hμ₀, hmom⟩, ?_⟩
  rw [pushforwardCurve_def, ProbabilityMeasure.toMeasure_map]
  have haeT := aemeasurable_odeFlow_at_time hT hf huniq hX hinv hμ₀ ⟨hT, le_rfl⟩
  have hg_ae : AEStronglyMeasurable g ((μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T)) := by
    have hrest := hg.aestronglyMeasurable (μ := (μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T))
      hX.measurableSet
    have hνX : ((μ₀ : Measure _).map (fun x₀ ↦ odeFlow f x₀ T)) Xᶜ = 0 := by
      rw [← ProbabilityMeasure.toMeasure_map, ← pushforwardCurve_def]
      exact mem_probMeasuresOn_iff.mp
        (pushforwardCurve_mem_probMeasuresOn hT hf huniq hX hinv hμ₀ ⟨hT, le_rfl⟩)
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hνX)] at hrest
  exact integral_map haeT hg_ae

/-- Forward direction of `\label{prop:max-expectation-measures}`: `p⋆` is bounded above by
`primalMeasureMaxExpectation`. -/
theorem primalMaxExpectation_le_primalMeasureMaxExpectation
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} :
    primalMaxExpectation f X₀ T g h c ≤ primalMeasureMaxExpectation f X₀ X T g h c := by
  rw [primalMaxExpectation_le_iff]
  intro μ₀ hμ₀
  obtain ⟨hm, heq⟩ := isPrimalMeasureAdmissible_occupationMeasure hT hf huniq hX hinv hg hμ₀
  rw [← heq]
  exact le_primalMeasureMaxExpectation_of_admissible hm

end ForwardPushforward

end Papers.arxiv_2209_07432
