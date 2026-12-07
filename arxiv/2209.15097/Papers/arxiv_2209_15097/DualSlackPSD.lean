module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.CenterSeparation
public import Papers.arxiv_2209_15097.DualNoiseConcentration

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Dual Slack Positive Semidefiniteness and High-Probability Exact Recovery for LA-SDP

Combined high-probability concentration event, dual spectral shift lower bound, quadratic-form
bounds on `S_k(v)`, `T_k^{diag}(v)`, and `T_k^{off}(v)`, dual slack positive semidefiniteness
and strict definiteness on `Γ \ {0}`, and conditional-to-unconditional exact recovery for
*Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (Yubo Zhuang,
Xiaohui Chen, Yun Yang, `arXiv:2209.15097v2`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Combined high-probability event**: `dualSlackGoodEvent`,
   `measureReal_dualSlackGoodEvent_compl_le`, `measureReal_dualSlackGoodEvent_ge`, and
   `measureReal_dualSlackGoodEvent_ge_cubic`.
2. **Spectral KL separation and dual shift lower bound**: `covRatioOpNorm_ge_of_klSep` and
   `chosenDualLambda_ge_of_snr`.
3. **Orthogonal-span quadratic form bounds**: `dotProduct_laSimMatrix_mulVec_le`,
   `dotProduct_blockRankOneB_diag_le`, `abs_sum_v_mul_blockTargetVec_offDiag_sq_div_le`, and
   `dotProduct_blockRankOneB_offDiag_le`.
4. **Dual slack PSD, strict PD on `Γ \ {0}`, and exact recovery**:
   `blockTargetVec_pos_on_dualSlackGoodEvent`,
   `dotProduct_dualSlackMatrix_mulVec_ge_on_dualSlackGoodEvent`,
   `dualSlackMatrix_posSemidef_and_pos_on_goodEvent`,
   `isDualCertificate_of_mem_dualSlackGoodEvent`, and
   `lasdp_exact_recovery_of_mem_dualSlackGoodEvent`.

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 576–592)
  and Appendix A.5.3 (lines 1244–1309).

## Formalization notes

None in this module (see `Papers/arxiv-2209.15097/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Combined High-Probability Concentration Event -/

section CombinedGoodEvent

/-- Combined high-probability event intersecting covariance separation, center separation,
truncated quadratic Bernstein concentration, cluster noise operator-norm control, and sample-mean
norm control. -/
def dualSlackGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) : Set Ω :=
  covSepGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∩
    centerSepGoodEvent z μ Sigma Z delta ∩
    quadSqTruncGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∩
    clusterNoiseGoodEvent z Z delta ∩
    meanNormGoodEvent z Z delta

/-- Definitional unfolding of `dualSlackGoodEvent`. -/
lemma dualSlackGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) :
    dualSlackGoodEvent z μ Sigma Z delta =
      covSepGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∩
        centerSepGoodEvent z μ Sigma Z delta ∩
        quadSqTruncGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∩
        clusterNoiseGoodEvent z Z delta ∩
        meanNormGoodEvent z Z delta := by rfl

/-- Membership characterization for `dualSlackGoodEvent`. -/
@[grind =]
lemma mem_dualSlackGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) (ω : Ω) :
    ω ∈ dualSlackGoodEvent z μ Sigma Z delta ↔
      ω ∈ covSepGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∧
        ω ∈ centerSepGoodEvent z μ Sigma Z delta ∧
        ω ∈ quadSqTruncGoodEventAt z Sigma Z ((1 + delta) * Real.log n) ∧
        ω ∈ clusterNoiseGoodEvent z Z delta ∧
        ω ∈ meanNormGoodEvent z Z delta := by
  simp only [dualSlackGoodEvent_def, Set.mem_inter_iff, and_assoc]

private lemma nullMeasurableSet_centerSepGoodEvent {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (delta : ℝ) :
    NullMeasurableSet (centerSepGoodEvent z μ Sigma Z delta) P := by
  let E := Fin n → EuclideanSpace ℝ (Fin p)
  let Z₀ : Fin n → E → EuclideanSpace ℝ (Fin p) := fun i y ↦ y i
  let t : ℝ := (1 + delta) * Real.log n
  let S₁ : Set E := ⋂ k : Fin K, ⋂ l : Fin K, ⋂ j : Fin n,
    {x | centerSepLinGood z μ Sigma Z₀ t k l j x}
  let S₂ : Set E := ⋂ k : Fin K, ⋂ l : Fin K, ⋂ j : Fin n,
    {x | centerSepCrossGood z Sigma Z₀ t k l j x}
  let S₃ : Set E := ⋂ j : Fin n, {x | centerSepSameGood z Z₀ t j x}
  let S₄ : Set E := ⋂ l : Fin K, {x | centerSepMeanGood z Z₀ t l x}
  let S₅ : Set E := ⋂ k : Fin K, ⋂ j : Fin n, {x | centerSepQuadGood z Sigma Z₀ t k j x}
  let S₆ : Set E := ⋂ k : Fin K, ⋂ l : Fin K, {x | centerSepWishGood z Sigma Z₀ t k l x}
  let S₀ : Set E := S₁ ∩ (S₂ ∩ (S₃ ∩ (S₄ ∩ (S₅ ∩ S₆))))
  have hS₁ : MeasurableSet S₁ := MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
    MeasurableSet.iInter fun j ↦ by
      by_cases hlj : l = z j
      · exact (Set.eq_univ_of_forall (s := {x : E | centerSepLinGood z μ Sigma Z₀ t k l j x})
          fun _ h ↦ absurd hlj h) ▸ MeasurableSet.univ
      · have heq : {x : E | centerSepLinGood z μ Sigma Z₀ t k l j x} =
            {x : E | |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j)),
              (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
                (clusterSampleMean (clusterFiber z l)
                  (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z₀ i ω')) x -
                (CFC.sqrt (Sigma (z j))).toEuclideanLin (x j))⟫| ≤
              √(8 * covRatioOpNorm Sigma * (1 + ((clusterFiber z l).card : ℝ)⁻¹) * t) *
                ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j))‖} :=
          Set.ext fun x ↦ ⟨fun h ↦ h hlj, fun h _ ↦ h⟩
        rw [heq]; refine (isClosed_le ?_ continuous_const).measurableSet
        simp only [clusterSampleMean_def, Z₀]; fun_prop
  have hS₂ : MeasurableSet S₂ := MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
    MeasurableSet.iInter fun j ↦ by
      by_cases hlj : l = z j
      · exact (Set.eq_univ_of_forall (s := {x : E | centerSepCrossGood z Sigma Z₀ t k l j x})
          fun _ h ↦ absurd hlj h) ▸ MeasurableSet.univ
      · have heq : {x : E | centerSepCrossGood z Sigma Z₀ t k l j x} =
            {x : E | |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
                (clusterSampleMean (clusterFiber z l)
                  (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z₀ i ω')) x),
              (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
                ((CFC.sqrt (Sigma (z j))).toEuclideanLin (x j))⟫| ≤
              2 * (√(2 * (((clusterFiber z l).card : ℝ)⁻¹ *
                  ((p : ℝ) * covRatioOpNorm Sigma ^ 2)) * t) +
                √(((clusterFiber z l).card : ℝ)⁻¹) * covRatioOpNorm Sigma * t)} :=
          Set.ext fun x ↦ ⟨fun h ↦ h hlj, fun h _ ↦ h⟩
        rw [heq]; refine (isClosed_le ?_ continuous_const).measurableSet
        simp only [clusterSampleMean_def, Z₀]; fun_prop
  have hS₃ : MeasurableSet S₃ := MeasurableSet.iInter fun j ↦ by
    change MeasurableSet {x : E |
      |⟪clusterSampleMean (clusterFiber z (z j)) Z₀ x, Z₀ j x⟫ -
          ((clusterFiber z (z j)).card : ℝ)⁻¹ * (p : ℝ)| ≤
        ((clusterFiber z (z j)).card : ℝ)⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) +
          (√(2 * (((clusterFiber z (z j)).card : ℝ)⁻¹ * (p : ℝ)) * t) +
            √(((clusterFiber z (z j)).card : ℝ)⁻¹) * t)}
    refine (isClosed_le ?_ continuous_const).measurableSet
    simp only [clusterSampleMean_def, Z₀]; fun_prop
  have hS₄ : MeasurableSet S₄ := MeasurableSet.iInter fun l ↦ by
    by_cases hne : (clusterFiber z l).Nonempty
    · have heq : {x : E | centerSepMeanGood z Z₀ t l x} =
          {x : E | |‖clusterSampleMean (clusterFiber z l) Z₀ x‖ ^ 2 -
              ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ)| ≤
            ((clusterFiber z l).card : ℝ)⁻¹ * (2 * √((p : ℝ) * t) + 2 * t)} :=
        Set.ext fun x ↦ ⟨fun h ↦ h hne, fun h _ ↦ h⟩
      rw [heq]; refine (isClosed_le ?_ continuous_const).measurableSet
      simp only [clusterSampleMean_def, Z₀]; fun_prop
    · exact (Set.eq_univ_of_forall (s := {x : E | centerSepMeanGood z Z₀ t l x})
        fun _ h ↦ absurd h hne) ▸ MeasurableSet.univ
  have hS₅ : MeasurableSet S₅ := MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ by
    change MeasurableSet {x : E |
      |⟪Z₀ j x, (relCovDiff (Sigma k) (Sigma (z j))).toEuclideanLin (Z₀ j x)⟫ -
          (relCovDiff (Sigma k) (Sigma (z j))).trace| ≤
        2 * √((p : ℝ) * t) * ‖relCovDiff (Sigma k) (Sigma (z j))‖ +
          2 * ‖relCovDiff (Sigma k) (Sigma (z j))‖ * t}
    refine (isClosed_le ?_ continuous_const).measurableSet; simp only [Z₀]; fun_prop
  have hS₆ : MeasurableSet S₆ := MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ by
    by_cases hne : (clusterFiber z l).Nonempty
    · have heq : {x : E | centerSepWishGood z Sigma Z₀ t k l x} =
          {x : E | |((clusterFiber z l).card : ℝ)⁻¹ *
              (∑ b ∈ clusterFiber z l,
                ⟪Z₀ b x, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z₀ b x)⟫) -
              (relCovDiff (Sigma k) (Sigma l)).trace| ≤
            2 * √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ) * t) *
                ‖relCovDiff (Sigma k) (Sigma l)‖ +
              2 * ((clusterFiber z l).card : ℝ)⁻¹ * ‖relCovDiff (Sigma k) (Sigma l)‖ * t} :=
        Set.ext fun x ↦ ⟨fun h ↦ h hne, fun h _ ↦ h⟩
      rw [heq]; refine (isClosed_le ?_ continuous_const).measurableSet; simp only [Z₀]; fun_prop
    · exact (Set.eq_univ_of_forall (s := {x : E | centerSepWishGood z Sigma Z₀ t k l x})
        fun _ h ↦ absurd h hne) ▸ MeasurableSet.univ
  have hS₀ : MeasurableSet S₀ :=
    hS₁.inter (hS₂.inter (hS₃.inter (hS₄.inter (hS₅.inter hS₆))))
  have hpre : centerSepGoodEvent z μ Sigma Z delta = (fun ω i ↦ Z i ω) ⁻¹' S₀ := by
    ext ω
    simp only [S₀, S₁, S₂, S₃, S₄, S₅, S₆, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  exact hpre ▸ (aemeasurable_pi_iff.mpr fun i ↦ (hZ i).aemeasurable).nullMeasurableSet_preimage hS₀

private lemma measureReal_centerSepGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {p n K : ℕ} {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hK : 2 ≤ K) {delta : ℝ} (hdelta : 0 < delta) :
    P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ ≤
      10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [probReal_compl_eq_one_sub₀ (nullMeasurableSet_centerSepGoodEvent z μ Sigma hZ delta)]
  linarith [measureReal_centerSepGoodEvent_ge z μ hSigma hindep hZ hn hK hdelta]

/-- Complement failure probability bound for `dualSlackGoodEvent`: for `2 ≤ n`, `2 ≤ K`, and
`0 < delta`, `P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ ≤ 16 * K ^ 2 * n ^ (-delta)`. -/
theorem measureReal_dualSlackGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hK : 2 ≤ K) {delta : ℝ} (hdelta_pos : 0 < delta) :
    P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ ≤
      16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hdelta1 : 0 ≤ 1 + delta := by linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  set t : ℝ := (1 + delta) * Real.log n
  have ht_nn : 0 ≤ t := mul_nonneg hdelta1 hlog_nn
  have hexp : ∀ {c : ℝ}, c ≤ -delta → Real.exp (c * Real.log n) ≤ (n : ℝ) ^ (-delta) := fun hc ↦ by
    rw [mul_comm _ (Real.log n), ← Real.rpow_def_of_pos hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hc
  have hn_exp : (n : ℝ) * Real.exp (-t) = (n : ℝ) ^ (-delta) := by
    rw [show -t = (-(1 + delta)) * Real.log n by dsimp [t]; ring,
      mul_comm _ (Real.log n), ← Real.rpow_def_of_pos hn_pos]
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; ring_nf
  have hexp2 : Real.exp (-(2 * t)) ≤ (n : ℝ) ^ (-delta) :=
    (show -(2 * t) = (-2 * (1 + delta)) * Real.log n by dsimp [t]; ring) ▸ hexp (by linarith)
  have hexp1 : Real.exp (-(1 + delta) * Real.log n) ≤ (n : ℝ) ^ (-delta) := hexp (by linarith)
  have h1 : P.real (covSepGoodEventAt z Sigma Z t)ᶜ ≤ 8 * (K : ℝ) * (n : ℝ) ^ (-delta) := by
    calc P.real (covSepGoodEventAt z Sigma Z t)ᶜ
        ≤ 8 * (K : ℝ) * (n : ℝ) * Real.exp (-t) :=
          measureReal_covSepGoodEventAt_compl_le z hSigma hindep hZ ht_nn
      _ = 8 * (K : ℝ) * (n : ℝ) ^ (-delta) := by rw [mul_assoc, hn_exp]
  have h2 := measureReal_centerSepGoodEvent_compl_le z μ hSigma hindep hZ hn hK hdelta_pos
  have h3 : P.real (quadSqTruncGoodEventAt z Sigma Z t)ᶜ ≤ (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) :=
    (measureReal_quadSqTruncGoodEventAt_compl_le z hSigma hindep hZ ht_nn).trans
      (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg _))
  have h4 : P.real (clusterNoiseGoodEvent z Z delta)ᶜ ≤ (K : ℝ) * (n : ℝ) ^ (-delta) :=
    (measureReal_clusterNoiseGoodEvent_compl_le z hindep hZ (by omega) hdelta1).trans
      (mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _))
  have h5 : P.real (meanNormGoodEvent z Z delta)ᶜ ≤ (K : ℝ) * (n : ℝ) ^ (-delta) :=
    (measureReal_meanNormGoodEvent_compl_le z hindep hZ (by omega) hdelta1).trans
      (mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _))
  have hsub : (dualSlackGoodEvent z μ Sigma Z delta)ᶜ ⊆
      (covSepGoodEventAt z Sigma Z t)ᶜ ∪ ((centerSepGoodEvent z μ Sigma Z delta)ᶜ ∪
        ((quadSqTruncGoodEventAt z Sigma Z t)ᶜ ∪
          ((clusterNoiseGoodEvent z Z delta)ᶜ ∪ (meanNormGoodEvent z Z delta)ᶜ))) := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_dualSlackGoodEvent_iff, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    exact hω ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2⟩
  have hunion : P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ ≤
      P.real (covSepGoodEventAt z Sigma Z t)ᶜ + P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ +
        P.real (quadSqTruncGoodEventAt z Sigma Z t)ᶜ + P.real (clusterNoiseGoodEvent z Z delta)ᶜ +
        P.real (meanNormGoodEvent z Z delta)ᶜ := by
    let A₁ := (covSepGoodEventAt z Sigma Z t)ᶜ
    let A₂ := (centerSepGoodEvent z μ Sigma Z delta)ᶜ
    let A₃ := (quadSqTruncGoodEventAt z Sigma Z t)ᶜ
    let A₄ := (clusterNoiseGoodEvent z Z delta)ᶜ
    let A₅ := (meanNormGoodEvent z Z delta)ᶜ
    calc P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ
        ≤ P.real (A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ A₅)))) := measureReal_mono hsub
      _ ≤ P.real A₁ + P.real (A₂ ∪ (A₃ ∪ (A₄ ∪ A₅))) := measureReal_union_le _ _
      _ ≤ P.real A₁ + (P.real A₂ + P.real (A₃ ∪ (A₄ ∪ A₅))) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ P.real A₁ + (P.real A₂ + (P.real A₃ + P.real (A₄ ∪ A₅))) :=
          add_le_add le_rfl (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ P.real A₁ + (P.real A₂ + (P.real A₃ + (P.real A₄ + P.real A₅))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (measureReal_union_le _ _)))
      _ = P.real A₁ + P.real A₂ + P.real A₃ + P.real A₄ + P.real A₅ := by ring
  have hcoef : 11 * (K : ℝ) ^ 2 + 10 * (K : ℝ) ≤ 16 * (K : ℝ) ^ 2 := by nlinarith
  exact (by linarith : P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ ≤
      (11 * (K : ℝ) ^ 2 + 10 * (K : ℝ)) * (n : ℝ) ^ (-delta)).trans
    ((mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring))

/-- **High-probability measure bound for `dualSlackGoodEvent`**: for `2 ≤ n`, `2 ≤ K`, and
`0 < delta`, `1 - 16 * K ^ 2 * n ^ (-delta) ≤ P.real (dualSlackGoodEvent z μ Sigma Z delta)`. -/
theorem measureReal_dualSlackGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hK : 2 ≤ K) {delta : ℝ} (hdelta_pos : 0 < delta) :
    1 - 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤
      P.real (dualSlackGoodEvent z μ Sigma Z delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have huniv : (1 : ℝ) ≤ P.real (dualSlackGoodEvent z μ Sigma Z delta) +
      P.real (dualSlackGoodEvent z μ Sigma Z delta)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith [measureReal_dualSlackGoodEvent_compl_le z μ hSigma hindep hZ hn hK hdelta_pos]

/-- Cubic high-probability measure corollary for `dualSlackGoodEvent`: for `2 ≤ n`, `2 ≤ K`, and
`0 < delta`, `1 - 28 * K ^ 3 * n ^ (-delta) ≤ P.real (dualSlackGoodEvent z μ Sigma Z delta)`. -/
theorem measureReal_dualSlackGoodEvent_ge_cubic {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hK : 2 ≤ K) {delta : ℝ} (hdelta_pos : 0 < delta) :
    1 - 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) ≤
      P.real (dualSlackGoodEvent z μ Sigma Z delta) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pow : 16 * (K : ℝ) ^ 2 ≤ 28 * (K : ℝ) ^ 3 := by nlinarith
  have hmono : 16 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤ 28 * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) :=
    mul_le_mul_of_nonneg_right hK_pow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  linarith [measureReal_dualSlackGoodEvent_ge z μ hSigma hindep hZ hn hK hdelta_pos]

end CombinedGoodEvent

/-! ### 2. Spectral KL Separation and Dual Spectral Shift Lower Bound -/

section DualShiftLowerBound

private lemma kl_ge_ninety_nine_div_hundred {p n K : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    {k l : Fin K} (hkl : k ≠ l) :
    (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 : (1 : ℝ) ≤ 1 + Real.log n / p + (p : ℝ) / n := by
    linarith [div_nonneg hlog_nn hp_pos.le, div_nonneg hp_pos.le hn_pos.le]
  have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 99 / 100)
  linarith [hsep k l hkl]

/-- Under `0 < p`, `2 ≤ n`, `2 ≤ K`, positive-definite `Sigma`, and the `(99 / 100)` spectral KL
separation assumption, `(149 / 100 : ℝ) ≤ covRatioOpNorm Sigma`. -/
theorem covRatioOpNorm_ge_of_klSep {p n K : ℕ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    (149 / 100 : ℝ) ≤ covRatioOpNorm Sigma := by
  have hmin := min_half_le_covRatioOpNorm_sub_one hp hK hSigma
    fun _ _ hkl ↦ kl_ge_ninety_nine_div_hundred hp hn hsep hkl
  have hval : (49 / 100 : ℝ) ≤ min (1 / 2 : ℝ) ((99 / 100 : ℝ) / 2) := by norm_num
  linarith

private lemma regime_pos_bounds {p n K : ℕ} (z : Fin n → Fin K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) {delta : ℝ} (hdelta_pos : 0 < delta)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    (4 : ℝ) ≤ covRatioOpNorm Sigma ∧ 0 < minHarmonicClusterSize z ∧
      0 < minClusterSize z ∧ ∀ m' : Fin K, (clusterFiber z m').Nonempty := by
  have hM := four_le_covRatioOpNorm_of_klDivEigRatio_ge hp hK hSigma
    fun k l hkl ↦ by linarith [kl_ge_ninety_nine_div_hundred hp hn hsep hkl]
  have hm_pos : 0 < minHarmonicClusterSize z := by
    linarith [four_lt_minHarmonicClusterSize hdelta_pos hm]
  have hnMin_pos : 0 < minClusterSize z := by
    linarith [minHarmonicClusterSize_le_two_mul_minClusterSize hK z]
  exact ⟨hM, hm_pos, hnMin_pos, clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK hm_pos⟩

private lemma snrThresholdE1_pos {p n : ℕ} {delta beta eta M m nMin C4 : ℝ}
    (hdelta_pos : 0 < delta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta)
    (hM_pos : 0 < M) (hm_pos : 0 < m) (hnMin_pos : 0 < nMin) (hC4 : 0 ≤ C4) (hn : 2 ≤ n) :
    0 < snrThresholdE1 p n delta beta eta M m nMin C4 := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  rw [snrThresholdE1_def]; dsimp only
  have hMp_pos : 0 < M ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hM_pos _
  have hsum_pos : 0 < M + √(M ^ 2 +
      ((1 - beta) ^ 2 / (1 + delta)) * ((p : ℝ) / (m * Real.log n)) +
      C4 * (((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
        (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin))) :=
    lt_of_lt_of_le hM_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  positivity

private lemma snrThresholdE2_ge_first {p n K : ℕ} {beta eta M m C5 C6 : ℝ}
    (hp : 0 < p) (hn : 2 ≤ n) (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1)
    (hM_ge : (149 / 100 : ℝ) ≤ M) (hm_pos : 0 < m) (hC6 : 0 ≤ C6) :
    (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) / Real.log n + 1) ≤
      snrThresholdE2 p n K beta eta M m C5 C6 := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have hM1_pos : 0 < M - 1 := by linarith
  have hmin_nn : 0 ≤ min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / m) *
        (1 + Real.log p / Real.log n) * ((p : ℝ) / Real.log n))
      (((M - 1) * M ^ 2 / beta) *
        (√((p : ℝ) ^ 3 / Real.log n) + √((p : ℝ) * Real.log n)) * ((n : ℝ) / √m)) :=
    le_min (by positivity) (by positivity)
  rw [snrThresholdE2_def]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hmin_nn)

private lemma mul_cube_sub_one_div_max_ge {M : ℝ} (hM : (149 / 100 : ℝ) ≤ M) :
    ((49 / 100 : ℝ) ^ 3 / 2) * M ^ 2 ≤ M * ((M - 1) ^ 3 / max ((M - 1) ^ 2) 1) := by
  have hM1 : (49 / 100 : ℝ) ≤ M - 1 := by linarith
  have hM_pos : 0 < M := by linarith
  rcases le_total ((M - 1) ^ 2) 1 with hle | hge
  · have hM2 : M ≤ 2 := by nlinarith [sq_nonneg (M - 1)]
    have hM_sq : M ^ 2 / 2 ≤ M := by nlinarith
    have hcube : (49 / 100 : ℝ) ^ 3 ≤ (M - 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hM1 3
    rw [max_eq_right hle, div_one]
    exact (by ring : ((49 / 100 : ℝ) ^ 3 / 2) * M ^ 2 = (M ^ 2 / 2) * (49 / 100 : ℝ) ^ 3).trans_le
      (mul_le_mul hM_sq hcube (by positivity) hM_pos.le)
  · have hM_ge2 : 2 ≤ M := by nlinarith
    have hM1_ne : M - 1 ≠ 0 := by linarith
    have hhalf : M / 2 ≤ M - 1 := by linarith
    rw [max_eq_left hge, show (M - 1) ^ 3 / (M - 1) ^ 2 = M - 1 by field_simp [hM1_ne]]
    calc ((49 / 100 : ℝ) ^ 3 / 2) * M ^ 2 ≤ M * (M / 2) := by nlinarith [sq_nonneg M]
      _ ≤ M * (M - 1) := mul_le_mul_of_nonneg_left hhalf hM_pos.le

/-- **Dual spectral shift lower bound (`thm:main_thm`)**: under the `(99 / 100)` spectral KL
separation, branch-2 log-sample regime `hH1_branch2`, and SNR threshold `hSNR` with `(C4, C5, C6) =
(10, 100, 100)`, `735 * (K ^ 2 * covRatioOpNorm Sigma ^ 2 / beta) * n ≤ chosenDualLambda ...`. -/
theorem chosenDualLambda_ge_of_snr {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {delta beta eta : ℝ} (hdelta_pos : 0 < delta)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma) :
    735 * ((K : ℝ) ^ 2 * (covRatioOpNorm Sigma) ^ 2 / beta) * (n : ℝ) ≤
      chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
        (centroidSepSq μ Sigma) := by
  obtain ⟨hM_4, hm_pos, hnMin_pos, _⟩ :=
    regime_pos_bounds z hp hn hK hSigma hdelta_pos hm hsep
  set M := covRatioOpNorm Sigma
  set m := minHarmonicClusterSize z
  set nMin := minClusterSize z
  have hM_ge : (149 / 100 : ℝ) ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have h1e_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have hE1_pos := snrThresholdE1_pos (p := p) (n := n) (C4 := 10)
    hdelta_pos hbeta_lt heta_pos hM_pos hm_pos hnMin_pos (by norm_num) hn
  have hE2_ge := snrThresholdE2_ge_first (K := K) (eta := eta) (C5 := 100) (C6 := 100)
    hp hn hbeta_pos hbeta_lt hM_ge hm_pos (by norm_num)
  have hpn_nn : 0 ≤ (p : ℝ) / Real.log n := by positivity
  have hE2_coef : 100 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta)) ≤
      snrThresholdE2 p n K beta eta M m 100 100 :=
    (le_mul_of_one_le_right (by positivity) (by linarith)).trans hE2_ge
  have hDelta_log : (100 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * Real.log n ≤
      centroidSepSq μ Sigma :=
    (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le).trans hSNR
  have hDelta_ge : (100 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
      (((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / (beta ^ 2 * max ((M - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / m)) ≤ centroidSepSq μ Sigma :=
    (mul_le_mul_of_nonneg_left hH1_branch2 (by positivity)).trans hDelta_log
  have hmax_pos : 0 < max ((M - 1) ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlam_term : 12500 * (M * ((M - 1) ^ 3 / max ((M - 1) ^ 2) 1)) *
      ((K : ℝ) ^ 2 / beta) * (n : ℝ) ≤ (beta / (4 * M)) * m * centroidSepSq μ Sigma := by
    have hmul := mul_le_mul_of_nonneg_left hDelta_ge (by positivity : 0 ≤ (beta / (4 * M)) * m)
    have hid : (beta / (4 * M)) * m *
        ((100 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
          (((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 / (beta ^ 2 * max ((M - 1) ^ 2) 1)) *
            (500 * (n : ℝ) / m))) =
        12500 * (M * ((M - 1) ^ 3 / max ((M - 1) ^ 2) 1)) *
          ((K : ℝ) ^ 2 / beta) * (n : ℝ) := by
      field_simp [hM_pos.ne', h1b_pos.ne', h1e_pos.ne', hbeta_pos.ne', hm_pos.ne', hmax_pos.ne']
      ring
    linarith
  have hM_bound := mul_cube_sub_one_div_max_ge hM_ge
  have hge_num : (735 : ℝ) * ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ) ≤
      12500 * (((49 / 100 : ℝ) ^ 3 / 2) * M ^ 2) * ((K : ℝ) ^ 2 / beta) * (n : ℝ) := by
    have hconst : (735 : ℝ) ≤ 12500 * ((49 / 100 : ℝ) ^ 3 / 2) := by norm_num
    exact (by ring : (735 : ℝ) * ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ) =
        735 * (M ^ 2 * ((K : ℝ) ^ 2 / beta) * (n : ℝ))).trans_le
      ((mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq (by ring))
  have hge_mid : 12500 * (((49 / 100 : ℝ) ^ 3 / 2) * M ^ 2) * ((K : ℝ) ^ 2 / beta) * (n : ℝ) ≤
      12500 * (M * ((M - 1) ^ 3 / max ((M - 1) ^ 2) 1)) * ((K : ℝ) ^ 2 / beta) * (n : ℝ) := by
    gcongr
  rw [chosenDualLambda_def]
  linarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]

end DualShiftLowerBound

/-! ### 3. Quadratic Form Bounds on the Orthogonal Complement -/

section QuadraticFormBounds

private lemma opNorm_inv_sqrt_mul_sqrt_le {p K : ℕ} (hK : 2 ≤ K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (k l : Fin K) :
    ‖(CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)‖ ≤ √(covRatioOpNorm Sigma) := by
  have hadj : ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l))ᴴ =
      CFC.sqrt (Sigma l) * (CFC.sqrt (Sigma k))⁻¹ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma l))).isHermitian.eq,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma k))).isHermitian.eq]
  rw [← Matrix.l2_opNorm_conjTranspose, hadj]
  exact opNorm_sqrt_mul_inv_sqrt_le hK hSigma k l

private lemma opNorm_relCovDiff_pos {p K : ℕ} (hp : 0 < p)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {k l : Fin K} (hkl_pos : 0 < klDivEigRatio (Sigma k) (Sigma l)) :
    0 < ‖relCovDiff (Sigma k) (Sigma l)‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun hm0 ↦ ?_
  have hle := klDivEigRatio_le_two_mul_opNorm hp (hSigma k) (S₂ := Sigma l) (by linarith)
  linarith

private lemma mahalanobisInner_inv_eq_inner_inv_sqrt {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (u v : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner S⁻¹ u v =
      ⟪(CFC.sqrt S)⁻¹.toEuclideanLin u, (CFC.sqrt S)⁻¹.toEuclideanLin v⟫ := by
  have hH : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hS_inv : S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    exact Matrix.mul_inv_rev (CFC.sqrt S) (CFC.sqrt S)
  rw [mahalanobisInner_apply, hS_inv]
  have hmul : ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹).toEuclideanLin v =
      (CFC.sqrt S)⁻¹.toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin v) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul]
  nth_rewrite 1 [← hH]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma mahalanobisInner_inv_sqrt_left_right {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (u v : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner S⁻¹ ((CFC.sqrt S).toEuclideanLin u)
      ((CFC.sqrt S).toEuclideanLin v) = ⟪u, v⟫ := by
  rw [mahalanobisInner_apply]
  have hH : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hmul : (CFC.sqrt S * S⁻¹ * CFC.sqrt S).toEuclideanLin v =
      (CFC.sqrt S).toEuclideanLin (S⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin v)) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  nth_rewrite 1 [← hH]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    ← hmul, sqrt_mul_inv_mul_sqrt_self hS, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_inv_sqrt_sub_comm {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (a b : EuclideanSpace ℝ (Fin p)) :
    ‖(CFC.sqrt S)⁻¹.toEuclideanLin (a - b)‖ = ‖(CFC.sqrt S)⁻¹.toEuclideanLin (b - a)‖ := by
  rw [← neg_sub b a, map_neg, norm_neg]

/-- **Signal-block quadratic bound `S_k(v)` on `Γ`**: for `ω ∈ dualSlackGoodEvent` and
`InOrthogonalSpan (clusterFiber z) v`,
`dotProduct v ((laSimMatrix (Sigma k) (gmmSample z μ Sigma Z ω)).mulVec v) ≤
  3 * K * covRatioOpNorm Sigma * n * ∑ i, v i ^ 2`. -/
theorem dotProduct_laSimMatrix_mulVec_le {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) (k : Fin K)
    {v : Fin n → ℝ} (hv : InOrthogonalSpan (clusterFiber z) v) :
    dotProduct v ((laSimMatrix (Sigma k) (gmmSample z μ Sigma Z ω)).mulVec v) ≤
      3 * (K : ℝ) * covRatioOpNorm Sigma * (n : ℝ) * (∑ i : Fin n, v i ^ 2) := by
  have hnoise := ((mem_dualSlackGoodEvent_iff z μ Sigma Z delta ω).mp hω).2.2.2.1
  have hp_n : (p : ℝ) ≤ (n : ℝ) / 99 := dim_le_div_ninety_nine hp hn hK hSigma hsep
  have ht_p : 8 * ((1 + delta) * Real.log n) ≤ (p : ℝ) := by
    linarith [ht_le.trans (min_le_left _ _)]
  set M := covRatioOpNorm Sigma
  have hM_nn : 0 ≤ M := covRatioOpNorm_nonneg Sigma
  set X := gmmSample z μ Sigma Z ω
  have hquad := dotProduct_laSimMatrix_mulVec_eq_of_inOrthogonalSpan
    (isLabelPartition_fiber z) (Sigma k) X hv
  rw [hquad, ← norm_sq_inv_sqrt_toEuclideanLin (hSigma k)]
  have hsumX : ∑ i : Fin n, v i • X i =
      ∑ l : Fin K, (CFC.sqrt (Sigma l)).toEuclideanLin (∑ j ∈ clusterFiber z l, v j • Z j ω) := by
    rw [← (isLabelPartition_fiber z).1, Finset.sum_biUnion (isLabelPartition_fiber z).2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpt : ∀ j ∈ clusterFiber z l,
        v j • X j = v j • μ l + (CFC.sqrt (Sigma l)).toEuclideanLin (v j • Z j ω) := by
      intro j hj
      simp only [X, gmmSample_apply, (mem_clusterFiber_iff z l j).mp hj, smul_add, map_smul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_smul, hv l, zero_smul,
      zero_add, map_sum]
  have hlin : (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (∑ i : Fin n, v i • X i) =
      ∑ l : Fin K, ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin
        (∑ j ∈ clusterFiber z l, v j • Z j ω) := by
    rw [hsumX, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let w : Fin K → EuclideanSpace ℝ (Fin p) := fun l ↦
    ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin
      (∑ j ∈ clusterFiber z l, v j • Z j ω)
  have hcs : ‖∑ l : Fin K, w l‖ ^ 2 ≤ (K : ℝ) * ∑ l : Fin K, ‖w l‖ ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l ↦ ‖w l‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hsq
  have hw_sq : ∀ l : Fin K, ‖w l‖ ^ 2 ≤
      M * (3 * (n : ℝ) * ∑ j ∈ clusterFiber z l, v j ^ 2) := fun l ↦ by
    have hop : ‖w l‖ ≤ √M * ‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ :=
      (Matrix.l2_opNorm_mulVec ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l))
        (∑ j ∈ clusterFiber z l, v j • Z j ω)).trans
        (mul_le_mul_of_nonneg_right (opNorm_inv_sqrt_mul_sqrt_le hK hSigma k l) (norm_nonneg _))
    have hsq1 : ‖w l‖ ^ 2 ≤ M * ‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hM_nn])
    have hZ_sq := norm_sq_sum_smul_stdGaussian_le_of_le z Z (by linarith) hn ht_p hnoise l v
    have hcard_le : ((clusterFiber z l).card : ℝ) ≤ n := by
      exact_mod_cast (clusterFiber z l).card_le_univ.trans_eq (Fintype.card_fin n)
    have hcoef : 2 * ((clusterFiber z l).card : ℝ) + 5 * (p : ℝ) ≤ 3 * (n : ℝ) := by linarith
    have hv_nn : 0 ≤ ∑ j ∈ clusterFiber z l, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hsq1.trans (mul_le_mul_of_nonneg_left
      (hZ_sq.trans (mul_le_mul_of_nonneg_right hcoef hv_nn)) hM_nn)
  rw [hlin]
  calc ‖∑ l : Fin K, w l‖ ^ 2 ≤ (K : ℝ) * ∑ l : Fin K, ‖w l‖ ^ 2 := hcs
    _ ≤ (K : ℝ) * ∑ l : Fin K, M * (3 * (n : ℝ) * ∑ j ∈ clusterFiber z l, v j ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hw_sq l) (Nat.cast_nonneg K)
    _ = 3 * (K : ℝ) * M * (n : ℝ) * ∑ i : Fin n, v i ^ 2 := by
        simp_rw [← Finset.mul_sum]
        rw [sum_clusterFiber z fun i ↦ v i ^ 2]; ring

/-- **Diagonal-block dual quadratic bound `T_k^{diag}(v)` on `Γ`**: for `ω ∈ dualSlackGoodEvent`
and `InOrthogonalSpan (clusterFiber z) v`, the sum over `l ∈ Finset.univ.erase k` is at most
`10 * covRatioOpNorm Sigma * n * ∑ i, v i ^ 2`. -/
theorem dotProduct_blockRankOneB_diag_le {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) (lam : ℝ) (k : Fin K)
    {v : Fin n → ℝ} (hv : InOrthogonalSpan (clusterFiber z) v) :
    ∑ l ∈ Finset.univ.erase k,
      (∑ i ∈ clusterFiber z l, v i * blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l l i) ^ 2 /
        (∑ i ∈ clusterFiber z l, blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l l i) ≤
      10 * covRatioOpNorm Sigma * (n : ℝ) * (∑ i : Fin n, v i ^ 2) := by
  obtain ⟨hcov, _, htrunc, hnoise, hmean⟩ := (mem_dualSlackGoodEvent_iff z μ Sigma Z delta ω).mp hω
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK
      (by linarith [four_lt_minHarmonicClusterSize hdelta_pos hm])
  have hp_n : (p : ℝ) ≤ (n : ℝ) / 99 := dim_le_div_ninety_nine hp hn hK hSigma hsep
  have hn_ge99 : (99 : ℝ) ≤ (n : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht_nn : 0 ≤ (1 + delta) * Real.log n := mul_nonneg (by linarith) hlog_nn
  have ht_p : 2000 * ((1 + delta) * Real.log n) ≤ (p : ℝ) := by
    linarith [ht_le.trans (min_le_left _ _)]
  have ht_sq : ((1 + delta) * Real.log n) ^ 2 ≤ (1 / 49 : ℝ) * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ ht_nn (ht_le.trans (min_le_right _ _)) 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1; linarith
  have hquad := mem_quadSqGoodEventAt_of_trunc z hSigma Z ht_nn (by linarith) hcov htrunc
  set M := covRatioOpNorm Sigma
  have hM_ge1 : 1 ≤ M := one_le_covRatioOpNorm hp hK hSigma
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set A : Fin K → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)
  have hterm : ∀ l ∈ Finset.univ.erase k,
      (∑ i ∈ clusterFiber z l, v i * blockTargetVec (clusterFiber z) A lam k l l i) ^ 2 /
        (∑ i ∈ clusterFiber z l, blockTargetVec (clusterFiber z) A lam k l l i) ≤
      10 * M * (n : ℝ) * (∑ i ∈ clusterFiber z l, v i ^ 2) := fun l hl ↦ by
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    set G := clusterFiber z
    set nl : ℝ := ((G l).card : ℝ)
    have hnl3 : (3 : ℝ) ≤ nl := three_le_card_clusterFiber hK hdelta_pos hm l
    have hnl_pos : 0 < nl := by linarith
    set B := relCovDiff (Sigma k) (Sigma l)
    have hD_ge := kl_ge_ninety_nine_div_hundred hp hn hsep hkl
    have hB_pos : 0 < ‖B‖ := opNorm_relCovDiff_pos hp hSigma (by linarith)
    have hB_le : ‖B‖ ≤ M := by linarith [opNorm_relCovDiff_le hp hK hSigma k l]
    have hpt_den : ∀ i ∈ G l, (1 / 2 : ℝ) * nl * (p : ℝ) * ‖B‖ * (99 / 100 : ℝ) ≤
        blockTargetVec G A lam k l l i := fun i hi ↦ by
      rw [blockTargetVec_diag_eq (isLabelPartition_fiber z) hne A lam k l hi,
        ← withinBlockSimDiff_apply]
      have hwb := withinBlockSimDiff_ge_of_mem_covSepGoodEventAt' z μ hSigma Z hp hn ht_nn
        (by linarith) hsep hcov hkl hnl3 hi
      exact (by gcongr : (1 / 2 : ℝ) * nl * (p : ℝ) * ‖B‖ * (99 / 100 : ℝ) ≤
        (1 / 2 : ℝ) * nl * (p : ℝ) * ‖B‖ * klDivEigRatio (Sigma k) (Sigma l)).trans hwb
    have hden_ge : (99 / 200 : ℝ) * nl ^ 2 * (p : ℝ) * ‖B‖ ≤
        ∑ i ∈ G l, blockTargetVec G A lam k l l i :=
      (Finset.sum_le_sum hpt_den).trans_eq' (by
        simp only [Finset.sum_const, nsmul_eq_mul]; dsimp only [nl]; ring)
    have hden_pos : 0 < ∑ i ∈ G l, blockTargetVec G A lam k l l i :=
      lt_of_lt_of_le (by positivity) hden_ge
    set vSq := ∑ j ∈ G l, v j ^ 2
    have hvSq_nn : 0 ≤ vSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set U₁ := ⟪clusterSampleMean (G l) Z ω, B.toEuclideanLin (∑ j ∈ G l, v j • Z j ω)⟫
    set U₂ := ∑ j ∈ G l, v j * (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace)
    have hnum_eq : ∑ j ∈ G l, v j * blockTargetVec G A lam k l l j =
        nl * (-U₁ + (1 / 2 : ℝ) * U₂) :=
      sum_v_mul_blockTargetVec_diag_gmmSample_eq z hne μ hSigma Z ω lam k l (hv l)
    have hU₁_sq : U₁ ^ 2 ≤ (22 / 297 : ℝ) * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq := by
      have hcs : |U₁| ≤ ‖clusterSampleMean (G l) Z ω‖ * (‖B‖ * ‖∑ j ∈ G l, v j • Z j ω‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec B (∑ j ∈ G l, v j • Z j ω))
            (norm_nonneg _))
      have hsq1 : U₁ ^ 2 ≤ ‖clusterSampleMean (G l) Z ω‖ ^ 2 *
          ‖B‖ ^ 2 * ‖∑ j ∈ G l, v j • Z j ω‖ ^ 2 :=
        (sq_abs U₁).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (by ring))
      have hmean_l := norm_sq_clusterSampleMean_le_of_le z Z (by linarith) hmean l
      have hnoise_l :=
        norm_sq_sum_smul_stdGaussian_le_of_le z Z (by linarith) hn (by linarith) hnoise l v
      have hp_nl : 2 + 5 * ((p : ℝ) / nl) ≤ (11 / 297 : ℝ) * (n : ℝ) := by
        have h1 : (2 : ℝ) ≤ (2 / 99 : ℝ) * (n : ℝ) := by linarith
        have h2 : (p : ℝ) / nl ≤ ((n : ℝ) / 99) / 3 :=
          div_le_div₀ (by positivity) hp_n (by positivity) hnl3
        linarith
      calc U₁ ^ 2 ≤ ‖clusterSampleMean (G l) Z ω‖ ^ 2 * ‖B‖ ^ 2 *
              ‖∑ j ∈ G l, v j • Z j ω‖ ^ 2 := hsq1
        _ ≤ (2 * nl⁻¹ * (p : ℝ)) * ‖B‖ ^ 2 * ((2 * nl + 5 * (p : ℝ)) * vSq) := by gcongr
        _ = 2 * (p : ℝ) * (2 + 5 * ((p : ℝ) / nl)) * (‖B‖ ^ 2 * vSq) := by
            field_simp [hnl_pos.ne']
        _ ≤ 2 * (p : ℝ) * ((11 / 297 : ℝ) * (n : ℝ)) * (‖B‖ ^ 2 * vSq) := by gcongr
        _ = (22 / 297 : ℝ) * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq := by ring
    have hU₂_sq : U₂ ^ 2 ≤ 5 * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G l) v
        fun j ↦ ⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace
      have hq5 := sum_sq_quad_sub_trace_at_le_five_mul z Sigma Z hquad ht_sq hkl
      exact hcs.trans ((mul_le_mul_of_nonneg_left hq5 hvSq_nn).trans_eq (mul_comm _ _))
    have hnum_sq : (∑ j ∈ G l, v j * blockTargetVec G A lam k l l j) ^ 2 ≤
        nl ^ 2 * ((1573 / 594 : ℝ) * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq) := by
      have hsplit : (-U₁ + (1 / 2 : ℝ) * U₂) ^ 2 ≤ 2 * U₁ ^ 2 + (1 / 2 : ℝ) * U₂ ^ 2 := by
        nlinarith [sq_nonneg (U₁ + (1 / 2 : ℝ) * U₂)]
      rw [hnum_eq, mul_pow]
      exact mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) (sq_nonneg nl)
    rw [div_le_iff₀ hden_pos]
    have hnum_lt : (1573 / 594 : ℝ) ≤ 99 / 20 := by norm_num
    calc (∑ j ∈ G l, v j * blockTargetVec G A lam k l l j) ^ 2
        ≤ nl ^ 2 * ((1573 / 594 : ℝ) * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq) := hnum_sq
      _ ≤ nl ^ 2 * ((99 / 20 : ℝ) * (n : ℝ) * (p : ℝ) * ‖B‖ ^ 2 * vSq) := by gcongr
      _ = 10 * ‖B‖ * (n : ℝ) * vSq * ((99 / 200 : ℝ) * nl ^ 2 * (p : ℝ) * ‖B‖) := by ring
      _ ≤ 10 * M * (n : ℝ) * vSq * (∑ i ∈ G l, blockTargetVec G A lam k l l i) := by gcongr
  calc ∑ l ∈ Finset.univ.erase k,
        (∑ i ∈ clusterFiber z l, v i * blockTargetVec (clusterFiber z) A lam k l l i) ^ 2 /
          (∑ i ∈ clusterFiber z l, blockTargetVec (clusterFiber z) A lam k l l i)
      ≤ ∑ l ∈ Finset.univ.erase k, 10 * M * (n : ℝ) * (∑ i ∈ clusterFiber z l, v i ^ 2) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ l : Fin K, 10 * M * (n : ℝ) * (∑ i ∈ clusterFiber z l, v i ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = 10 * M * (n : ℝ) * (∑ i : Fin n, v i ^ 2) := by
        rw [← Finset.mul_sum, sum_clusterFiber z fun i ↦ v i ^ 2]

private lemma snr_e2_p_bound {p n K : ℕ} {delta beta eta M m nMin ΔSq : ℝ}
    (hp : 0 < p) (hn : 2 ≤ n) (hdelta_pos : 0 < delta) (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1)
    (heta_pos : 0 < eta) (heta_lt : eta < 1) (hM_ge : (149 / 100 : ℝ) ≤ M)
    (hm_pos : 0 < m) (hnMin_pos : 0 < nMin)
    (hSNR : (snrThresholdE1 p n delta beta eta M m nMin 10 +
        snrThresholdE2 p n K beta eta M m 100 100) * Real.log n ≤ ΔSq) :
    0 < ΔSq ∧ 100 * (M - 1) ^ 3 * M ^ 2 * (p : ℝ) ≤ ΔSq := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have h1e_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have hE1_pos := snrThresholdE1_pos (p := p) (n := n) (C4 := 10)
    hdelta_pos hbeta_lt heta_pos hM_pos hm_pos hnMin_pos (by norm_num) hn
  have hE2_ge := snrThresholdE2_ge_first (K := K) (eta := eta) (C5 := 100) (C6 := 100)
    hp hn hbeta_pos hbeta_lt hM_ge hm_pos (by norm_num)
  have h1be : (1 - beta) * (1 - eta) ≤ 1 := by nlinarith
  set coef := 100 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))
  have hcoef_nn : 0 ≤ coef := by positivity
  have hfirst_nn : 0 ≤ coef * ((p : ℝ) / Real.log n + 1) := by positivity
  have hpos : 0 < ΔSq := lt_of_lt_of_le (mul_pos (by linarith) hlog_pos) hSNR
  have hE2_mul : coef * (p : ℝ) ≤ snrThresholdE2 p n K beta eta M m 100 100 * Real.log n := by
    have hp_le : (p : ℝ) ≤ ((p : ℝ) / Real.log n + 1) * Real.log n := by
      field_simp [hlog_pos.ne']; linarith
    calc coef * (p : ℝ)
        ≤ (coef * ((p : ℝ) / Real.log n + 1)) * Real.log n := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp_le hcoef_nn
      _ ≤ snrThresholdE2 p n K beta eta M m 100 100 * Real.log n :=
          mul_le_mul_of_nonneg_right hE2_ge hlog_pos.le
  have hle_p : 100 * (M - 1) ^ 3 * M ^ 2 * (p : ℝ) ≤ coef * (p : ℝ) := by
    have hdiv : 1 ≤ ((1 - beta) * (1 - eta))⁻¹ := one_le_inv₀ (by positivity) |>.mpr h1be
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity :
      0 ≤ 100 * (M - 1) ^ 3 * M ^ 2 * (p : ℝ))).trans_eq' (by ring) |>.trans_eq
      (by dsimp only [coef]; ring)
  exact ⟨hpos, hle_p.trans (hE2_mul.trans (by nlinarith [hE1_pos, hlog_pos]))⟩

private lemma norm_clusterSampleMean_le_five_sixths_sqrt_p {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta : ℝ} {ω : Ω} (ht_p : 32 * ((1 + delta) * Real.log n) ≤ (p : ℝ))
    (hmean : ω ∈ meanNormGoodEvent z Z delta)
    {l : Fin K} (hnl3 : (3 : ℝ) ≤ ((clusterFiber z l).card : ℝ)) :
    ‖clusterSampleMean (clusterFiber z l) Z ω‖ ≤ (5 / 6 : ℝ) * √(p : ℝ) := by
  have h1 := norm_sq_clusterSampleMean_le_of_le z Z ht_p hmean l
  have hnl_pos : (0 : ℝ) < (clusterFiber z l).card := by linarith
  have hinv : ((clusterFiber z l).card : ℝ)⁻¹ ≤ 1 / 3 :=
    (inv_le_comm₀ hnl_pos (by norm_num)).mpr (by linarith)
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2 : 2 * ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ) ≤ ((5 / 6 : ℝ) * √(p : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp_nn]; nlinarith
  exact (Real.le_sqrt_of_sq_le (h1.trans h2)).trans_eq (Real.sqrt_sq (by positivity))

private lemma sq_add3_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ (5 / 4 : ℝ) * a ^ 2 + 10 * b ^ 2 + 10 * c ^ 2 := by
  nlinarith [sq_nonneg (a - 4 * (b + c)), sq_nonneg (b - c)]

/-- Per-factor off-diagonal target fluctuation bound on `dualSlackGoodEvent`: for `l' ≠ l`,
`d := ‖(CFC.sqrt (Sigma k))⁻¹ (μ l - μ l')‖`, and `InOrthogonalSpan (clusterFiber z) v`,
`(∑ j ∈ G_{l'}, v j * blockTargetVec ... k l' l j) ^ 2 / (|G_l| ^ 2 * ((1 / 4) * beta * d ^ 2))
  ≤ 38 * (M / beta) * n * ∑ j ∈ G_{l'}, v j ^ 2`. -/
theorem abs_sum_v_mul_blockTargetVec_offDiag_sq_div_le {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) (lam : ℝ) (k : Fin K)
    {l' l : Fin K} (hll : l' ≠ l) {v : Fin n → ℝ} (hv : InOrthogonalSpan (clusterFiber z) v) :
    (∑ j ∈ clusterFiber z l', v j * blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j) ^ 2 /
      (((clusterFiber z l).card : ℝ) ^ 2 * ((1 / 4 : ℝ) * beta *
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)) ≤
      38 * (covRatioOpNorm Sigma / beta) * (n : ℝ) * (∑ j ∈ clusterFiber z l', v j ^ 2) := by
  obtain ⟨hcov, _, htrunc, hnoise, hmean⟩ := (mem_dualSlackGoodEvent_iff z μ Sigma Z delta ω).mp hω
  obtain ⟨hM_4, hm_pos, hnMin_pos, hne⟩ :=
    regime_pos_bounds z hp hn hK hSigma hdelta_pos hm hsep
  set M := covRatioOpNorm Sigma
  have hM_ge : (149 / 100 : ℝ) ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht_nn : 0 ≤ (1 + delta) * Real.log n := mul_nonneg (by linarith) hlog_nn
  have ht_p : 2000 * ((1 + delta) * Real.log n) ≤ (p : ℝ) := by
    linarith [ht_le.trans (min_le_left _ _)]
  have ht_sq : ((1 + delta) * Real.log n) ^ 2 ≤ (1 / 49 : ℝ) * (n : ℝ) := by
    have h1 := pow_le_pow_left₀ ht_nn (ht_le.trans (min_le_right _ _)) 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1; linarith
  have hquad := mem_quadSqGoodEventAt_of_trunc z hSigma Z ht_nn (by linarith) hcov htrunc
  obtain ⟨hDelta_pos, hDelta_p⟩ := snr_e2_p_bound hp hn hdelta_pos hbeta_pos hbeta_lt heta_pos
    heta_lt hM_ge hm_pos hnMin_pos hSNR
  set G := clusterFiber z
  set d := ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖
  have hd_sq_ge : centroidSepSq μ Sigma / M ≤ d ^ 2 :=
    centroidSepSq_div_covRatioOpNorm_le hp hK hSigma μ k hll
  have hd_sq_pos : 0 < d ^ 2 := lt_of_lt_of_le (div_pos hDelta_pos hM_pos) hd_sq_ge
  set q := (1 / 4 : ℝ) * beta * d ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_ge : 25 * beta * M * (M - 1) ^ 3 * (p : ℝ) ≤ q := by
    calc 25 * beta * M * (M - 1) ^ 3 * (p : ℝ)
        = (1 / 4 : ℝ) * beta * ((100 * (M - 1) ^ 3 * M ^ 2 * (p : ℝ)) / M) := by
          field_simp [hM_pos.ne']; ring
      _ ≤ (1 / 4 : ℝ) * beta * (centroidSepSq μ Sigma / M) := by gcongr
      _ ≤ q := mul_le_mul_of_nonneg_left hd_sq_ge (by positivity)
  have hnl3 : (3 : ℝ) ≤ ((G l).card : ℝ) := three_le_card_clusterFiber hK hdelta_pos hm l
  have hnl'3 : (3 : ℝ) ≤ ((G l').card : ℝ) := three_le_card_clusterFiber hK hdelta_pos hm l'
  have hnl_pos : (0 : ℝ) < (G l).card := by linarith
  set sumZ := ∑ j ∈ G l', v j • Z j ω
  set vSq := ∑ j ∈ G l', v j ^ 2
  have hvSq_nn : 0 ≤ vSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsumZ_sq : ‖sumZ‖ ^ 2 ≤ 3 * (n : ℝ) * vSq := by
    have hZ_sq :=
      norm_sq_sum_smul_stdGaussian_le_of_le z Z (by linarith) hn (by linarith) hnoise l' v
    have hcard_le : ((G l').card : ℝ) ≤ n := by
      exact_mod_cast (G l').card_le_univ.trans_eq (Fintype.card_fin n)
    have hp_n : (p : ℝ) ≤ (n : ℝ) / 99 := dim_le_div_ninety_nine hp hn hK hSigma hsep
    have hcoef : 2 * ((G l').card : ℝ) + 5 * (p : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact hZ_sq.trans (mul_le_mul_of_nonneg_right hcoef hvSq_nn)
  have hsum_eps : (∑ j ∈ G l', v j • (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω)) =
      (CFC.sqrt (Sigma l')).toEuclideanLin sumZ := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(mem_clusterFiber_iff z l' j).mp hj, ← map_smul],
      ← map_sum]
  set Zbar_l := clusterSampleMean (G l) Z ω
  set Zbar_l' := clusterSampleMean (G l') Z ω
  set W1 := mahalanobisInner (Sigma k)⁻¹ (μ l' - μ l) ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ)
  set W2 := mahalanobisInner (Sigma l')⁻¹ ((CFC.sqrt (Sigma l')).toEuclideanLin Zbar_l')
      ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ) -
    mahalanobisInner (Sigma k)⁻¹ ((CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l)
      ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ)
  set W3 := (1 / 2 : ℝ) * ∑ j ∈ G l', v j *
    (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
      (relCovDiff (Sigma k) (Sigma l')).trace)
  have hdecomp : ∑ j ∈ G l', v j * blockTargetVec G
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j =
      ((G l).card : ℝ) * (W1 + W2 + W3) := by
    have h := sum_v_mul_blockTargetVec_gmmSample_eq z hne μ hSigma Z ω lam k l' l (hv l')
    rw [hsum_eps, clusterSampleMean_toEuclideanLin (G l') (CFC.sqrt (Sigma l')) Z ω,
      clusterSampleMean_toEuclideanLin (G l) (CFC.sqrt (Sigma l)) Z ω] at h
    exact h
  have hW1_sq : W1 ^ 2 / q ≤ 12 * (M / beta) * (n : ℝ) * vSq := by
    have hW1_eq : W1 = ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l' - μ l),
        ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')).toEuclideanLin sumZ⟫ := by
      dsimp only [W1]
      rw [mahalanobisInner_inv_eq_inner_inv_sqrt (hSigma k)]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hW1_abs : |W1| ≤ d * (√M * ‖sumZ‖) := by
      rw [hW1_eq]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_inv_sqrt_sub_comm (Sigma k) (μ l') (μ l)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (Matrix.l2_opNorm_mulVec ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')) sumZ).trans
        (mul_le_mul_of_nonneg_right (opNorm_inv_sqrt_mul_sqrt_le hK hSigma k l') (norm_nonneg _))
    have hW1_sq' : W1 ^ 2 ≤ d ^ 2 * M * (3 * (n : ℝ) * vSq) := by
      calc W1 ^ 2 = |W1| ^ 2 := (sq_abs W1).symm
        _ ≤ (d * (√M * ‖sumZ‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hW1_abs 2
        _ = d ^ 2 * M * ‖sumZ‖ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le]; ring
        _ ≤ d ^ 2 * M * (3 * (n : ℝ) * vSq) := by gcongr
    rw [div_le_iff₀ hq_pos]
    exact hW1_sq'.trans_eq (by dsimp only [q]; field_simp [hbeta_pos.ne']; ring)
  have hW2_sq : W2 ^ 2 / q ≤ (26 / 25 : ℝ) * (M / beta) * (n : ℝ) * vSq := by
    have hZbar_l : ‖Zbar_l‖ ≤ (5 / 6 : ℝ) * √(p : ℝ) :=
      norm_clusterSampleMean_le_five_sixths_sqrt_p z Z (by linarith) hmean hnl3
    have hZbar_l' : ‖Zbar_l'‖ ≤ (5 / 6 : ℝ) * √(p : ℝ) :=
      norm_clusterSampleMean_le_five_sixths_sqrt_p z Z (by linarith) hmean hnl'3
    have ht1_eq : mahalanobisInner (Sigma l')⁻¹ ((CFC.sqrt (Sigma l')).toEuclideanLin Zbar_l')
        ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ) = ⟪Zbar_l', sumZ⟫ :=
      mahalanobisInner_inv_sqrt_left_right (hSigma l') Zbar_l' sumZ
    have ht2_eq : mahalanobisInner (Sigma k)⁻¹ ((CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l)
        ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ) =
        ⟪((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l,
          ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')).toEuclideanLin sumZ⟫ := by
      rw [mahalanobisInner_inv_eq_inner_inv_sqrt (hSigma k)]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have ht2_abs : |mahalanobisInner (Sigma k)⁻¹ ((CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l)
        ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ)| ≤ M * ‖Zbar_l‖ * ‖sumZ‖ := by
      rw [ht2_eq]
      have hcs := abs_real_inner_le_norm
        (((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l)
        (((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')).toEuclideanLin sumZ)
      have ha : ‖((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l‖ ≤
          √M * ‖Zbar_l‖ :=
        (Matrix.l2_opNorm_mulVec ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)) Zbar_l).trans
          (mul_le_mul_of_nonneg_right (opNorm_inv_sqrt_mul_sqrt_le hK hSigma k l) (norm_nonneg _))
      have hb : ‖((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')).toEuclideanLin sumZ‖ ≤
          √M * ‖sumZ‖ :=
        (Matrix.l2_opNorm_mulVec ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')) sumZ).trans
          (mul_le_mul_of_nonneg_right (opNorm_inv_sqrt_mul_sqrt_le hK hSigma k l') (norm_nonneg _))
      calc |⟪((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l,
              ((CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma l')).toEuclideanLin sumZ⟫|
          ≤ (√M * ‖Zbar_l‖) * (√M * ‖sumZ‖) :=
            hcs.trans (mul_le_mul ha hb (norm_nonneg _) (by positivity))
        _ = (√M * √M) * ‖Zbar_l‖ * ‖sumZ‖ := by ring
        _ = M * ‖Zbar_l‖ * ‖sumZ‖ := by rw [Real.mul_self_sqrt hM_pos.le]
    have hW2_abs : |W2| ≤ (25 / 24 : ℝ) * M * √(p : ℝ) * ‖sumZ‖ := by
      have ht1_abs : |⟪Zbar_l', sumZ⟫| ≤ ‖Zbar_l'‖ * ‖sumZ‖ := abs_real_inner_le_norm _ _
      have htri : |W2| ≤ (‖Zbar_l'‖ + M * ‖Zbar_l‖) * ‖sumZ‖ := by
        dsimp only [W2]; rw [ht1_eq]
        linarith [abs_sub ⟪Zbar_l', sumZ⟫
          (mahalanobisInner (Sigma k)⁻¹ ((CFC.sqrt (Sigma l)).toEuclideanLin Zbar_l)
            ((CFC.sqrt (Sigma l')).toEuclideanLin sumZ))]
      have hmean_sum : ‖Zbar_l'‖ + M * ‖Zbar_l‖ ≤ (25 / 24 : ℝ) * M * √(p : ℝ) := by
        have h1 : ‖Zbar_l'‖ + M * ‖Zbar_l‖ ≤
            (5 / 6 : ℝ) * √(p : ℝ) + M * ((5 / 6 : ℝ) * √(p : ℝ)) := by gcongr
        have hM12 : (5 / 6 : ℝ) * (1 + M) ≤ (25 / 24 : ℝ) * M := by linarith
        linarith [mul_le_mul_of_nonneg_right hM12 (Real.sqrt_nonneg (p : ℝ))]
      exact htri.trans (mul_le_mul_of_nonneg_right hmean_sum (norm_nonneg _))
    have hW2_sq' : W2 ^ 2 ≤ (625 / 192 : ℝ) * M ^ 2 * (p : ℝ) * (n : ℝ) * vSq := by
      calc W2 ^ 2 = |W2| ^ 2 := (sq_abs W2).symm
        _ ≤ ((25 / 24 : ℝ) * M * √(p : ℝ) * ‖sumZ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hW2_abs 2
        _ = (625 / 576 : ℝ) * M ^ 2 * (p : ℝ) * ‖sumZ‖ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
        _ ≤ (625 / 576 : ℝ) * M ^ 2 * (p : ℝ) * (3 * (n : ℝ) * vSq) := by gcongr
        _ = (625 / 192 : ℝ) * M ^ 2 * (p : ℝ) * (n : ℝ) * vSq := by ring
    have hconst : (625 / 192 : ℝ) ≤ (26 / 25 : ℝ) * (25 * (M - 1) ^ 3) := by
      have hcube : (3 : ℝ) ^ 3 ≤ (M - 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    rw [div_le_iff₀ hq_pos]
    calc W2 ^ 2 ≤ (625 / 192 : ℝ) * (M ^ 2 * (p : ℝ) * (n : ℝ) * vSq) := hW2_sq'.trans_eq (by ring)
      _ ≤ ((26 / 25 : ℝ) * (25 * (M - 1) ^ 3)) * (M ^ 2 * (p : ℝ) * (n : ℝ) * vSq) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (26 / 25 : ℝ) * (M / beta) * (n : ℝ) * vSq * (25 * beta * M * (M - 1) ^ 3 * (p : ℝ)) := by
          field_simp [hbeta_pos.ne']
      _ ≤ (26 / 25 : ℝ) * (M / beta) * (n : ℝ) * vSq * q := by gcongr
  have hW3_sq : W3 ^ 2 / q ≤ (1 / 21 : ℝ) * (M / beta) * (n : ℝ) * vSq := by
    by_cases hkl' : k = l'
    · subst hkl'
      have hB0 : relCovDiff (Sigma k) (Sigma k) = 0 := by
        rw [relCovDiff_def, sqrt_mul_inv_mul_sqrt_self (hSigma k), sub_self]
      have hW3_zero : W3 = 0 := by
        dsimp only [W3]
        rw [hB0, Finset.sum_eq_zero fun _ _ ↦ by
          rw [map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.trace_zero, sub_zero,
            mul_zero], mul_zero]
      rw [hW3_zero, zero_pow two_ne_zero, zero_div]; positivity
    · set B' := relCovDiff (Sigma k) (Sigma l')
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G l') v
        fun j ↦ ⟪Z j ω, B'.toEuclideanLin (Z j ω)⟫ - B'.trace
      have hq5 := sum_sq_quad_sub_trace_at_le_five_mul z Sigma Z hquad ht_sq hkl'
      have hB'_le : ‖B'‖ ≤ M - 1 := opNorm_relCovDiff_le hp hK hSigma k l'
      have hW3_sq' : W3 ^ 2 ≤ (5 / 4 : ℝ) * (n : ℝ) * (p : ℝ) * (M - 1) ^ 2 * vSq := by
        have h1 : W3 ^ 2 = (1 / 4 : ℝ) * (∑ j ∈ G l', v j *
            (⟪Z j ω, B'.toEuclideanLin (Z j ω)⟫ - B'.trace)) ^ 2 := by dsimp only [W3]; ring
        have h2 : ‖B'‖ ^ 2 ≤ (M - 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB'_le 2
        calc W3 ^ 2 ≤ (1 / 4 : ℝ) * (vSq * (5 * (n : ℝ) * (p : ℝ) * ‖B'‖ ^ 2)) :=
              h1 ▸ mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_left hq5 hvSq_nn)) (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (vSq * (5 * (n : ℝ) * (p : ℝ) * (M - 1) ^ 2)) := by gcongr
          _ = (5 / 4 : ℝ) * (n : ℝ) * (p : ℝ) * (M - 1) ^ 2 * vSq := by ring
      have hconst : (5 / 4 : ℝ) ≤ (1 / 21 : ℝ) * (25 * M ^ 2 * (M - 1)) := by
        have hM_sq : (4 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM_4 2
        have hM_sub : (3 : ℝ) ≤ M - 1 := by linarith
        calc (5 / 4 : ℝ) ≤ (1 / 21 : ℝ) * (25 * (4 : ℝ) ^ 2 * 3) := by norm_num
          _ ≤ (1 / 21 : ℝ) * (25 * M ^ 2 * (M - 1)) := by gcongr
      rw [div_le_iff₀ hq_pos]
      calc W3 ^ 2 ≤ (5 / 4 : ℝ) * ((n : ℝ) * (p : ℝ) * (M - 1) ^ 2 * vSq) :=
            hW3_sq'.trans_eq (by ring)
        _ ≤ ((1 / 21 : ℝ) * (25 * M ^ 2 * (M - 1))) * ((n : ℝ) * (p : ℝ) * (M - 1) ^ 2 * vSq) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (1 / 21 : ℝ) * (M / beta) * (n : ℝ) * vSq *
              (25 * beta * M * (M - 1) ^ 3 * (p : ℝ)) := by field_simp [hbeta_pos.ne']
        _ ≤ (1 / 21 : ℝ) * (M / beta) * (n : ℝ) * vSq * q := by gcongr
  have hsum_sq := sq_add3_le W1 W2 W3
  have hcomb : (W1 + W2 + W3) ^ 2 / q ≤ 38 * (M / beta) * (n : ℝ) * vSq := by
    have hq_sum : ((5 / 4 : ℝ) * W1 ^ 2 + 10 * W2 ^ 2 + 10 * W3 ^ 2) / q =
        (5 / 4 : ℝ) * (W1 ^ 2 / q) + 10 * (W2 ^ 2 / q) + 10 * (W3 ^ 2 / q) := by ring
    have h1 := (div_le_div_of_nonneg_right hsum_sq hq_pos.le).trans_eq hq_sum
    have hnn : 0 ≤ (M / beta) * (n : ℝ) * vSq := by positivity
    linarith [mul_le_mul_of_nonneg_right (by norm_num : (5 / 4 : ℝ) * 12 +
      10 * (26 / 25 : ℝ) + 10 * (1 / 21 : ℝ) ≤ 38) hnn]
  have hid_div : (∑ j ∈ G l', v j * blockTargetVec G
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j) ^ 2 /
      (((G l).card : ℝ) ^ 2 * q) = (W1 + W2 + W3) ^ 2 / q := by
    rw [hdecomp, mul_pow, mul_div_mul_left _ _ (sq_pos_of_pos hnl_pos).ne']
  exact hid_div ▸ hcomb

/-- **Off-diagonal-block dual quadratic bound `T_k^{off}(v)` on `Γ`**: for `ω ∈ dualSlackGoodEvent`,
`lam = chosenDualLambda ...`, and `InOrthogonalSpan (clusterFiber z) v`, the off-diagonal sum in
`dotProduct_blockRankOneB_mulVec_eq` is at most
`38 * (K * covRatioOpNorm Sigma / beta) * n * ∑ i, v i ^ 2`. -/
theorem dotProduct_blockRankOneB_offDiag_le {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) (k : Fin K)
    {v : Fin n → ℝ} (hv : InOrthogonalSpan (clusterFiber z) v) :
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
      ((∑ i ∈ clusterFiber z l', v i * blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l i) *
        (∑ j ∈ clusterFiber z l, v j * blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l l' j)) /
        (∑ i ∈ clusterFiber z l', blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l i) ≤
      38 * ((K : ℝ) * covRatioOpNorm Sigma / beta) * (n : ℝ) * (∑ i : Fin n, v i ^ 2) := by
  intro lam
  have hcen := ((mem_dualSlackGoodEvent_iff z μ Sigma Z delta ω).mp hω).2.1
  obtain ⟨hM_4, hm_pos, hnMin_pos, hne⟩ :=
    regime_pos_bounds z hp hn hK hSigma hdelta_pos hm hsep
  set M := covRatioOpNorm Sigma
  have hM_ge : (149 / 100 : ℝ) ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  obtain ⟨hDelta_pos, _⟩ := snr_e2_p_bound hp hn hdelta_pos hbeta_pos hbeta_lt heta_pos heta_lt
    hM_ge hm_pos hnMin_pos hSNR
  set G := clusterFiber z
  set A : Fin K → Matrix (Fin n) (Fin n) ℝ :=
    fun r ↦ laSimMatrix (Sigma r) (gmmSample z μ Sigma Z ω)
  set C := 38 * (M / beta) * (n : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hterm : ∀ l' : Fin K, ∀ l ∈ Finset.univ.erase l',
      ((∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i) *
        (∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j)) /
        (∑ i ∈ G l', blockTargetVec G A lam k l' l i) ≤
      C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2)) := by
    intro l' l hl
    have hll : l' ≠ l := (Finset.ne_of_mem_erase hl).symm
    set d := ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖
    have hd_sq_pos : 0 < d ^ 2 :=
      lt_of_lt_of_le (div_pos hDelta_pos hM_pos)
        (centroidSepSq_div_covRatioOpNorm_le hp hK hSigma μ k hll)
    have hnl_pos : (0 : ℝ) < (G l).card := Nat.cast_pos.mpr (hne l).card_pos
    have hnl'_pos : (0 : ℝ) < (G l').card := Nat.cast_pos.mpr (hne l').card_pos
    set q := (1 / 4 : ℝ) * beta * d ^ 2
    have hq_pos : 0 < q := by positivity
    have hpt_den : ∀ i ∈ G l', ((G l).card : ℝ) * q ≤ blockTargetVec G A lam k l' l i := by
      intro i hi
      have hge := blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent z μ hSigma Z hp hn hK hne
        hdelta_pos hbeta_pos hbeta_lt heta_pos heta_lt (by norm_num : (0 : ℝ) ≤ 10)
        (by norm_num : (8 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) ≤ 100) hM_4 hSNR hcen k hll hi
      have hpt_eq : ((G l).card : ℝ) * q = ((clusterFiber z l).card : ℝ) / 4 * beta *
          ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
        dsimp only [G, q, d]; ring
      exact hpt_eq ▸ hge
    have hden_ge : ((G l).card : ℝ) * ((G l').card : ℝ) * q ≤
        ∑ i ∈ G l', blockTargetVec G A lam k l' l i :=
      (Finset.sum_le_sum hpt_den).trans_eq' (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
    have hden_pos : 0 < ∑ i ∈ G l', blockTargetVec G A lam k l' l i :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hb1 := abs_sum_v_mul_blockTargetVec_offDiag_sq_div_le z μ Z hp hn hK hSigma hdelta_pos
      ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω lam k hll hv
    have hb2 := abs_sum_v_mul_blockTargetVec_offDiag_sq_div_le z μ Z hp hn hK hSigma hdelta_pos
      ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω lam k hll.symm hv
    have hU1_sq : (∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i) ^ 2 ≤
        ((G l).card : ℝ) ^ 2 * q * (C * (∑ i ∈ G l', v i ^ 2)) :=
      ((div_le_iff₀ (by positivity : 0 < ((G l).card : ℝ) ^ 2 * q)).mp hb1).trans_eq (by ring)
    have hU2_sq : (∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j) ^ 2 ≤
        ((G l').card : ℝ) ^ 2 * q * (C * (∑ j ∈ G l, v j ^ 2)) := by
      rw [norm_inv_sqrt_sub_comm (Sigma k) (μ l') (μ l)] at hb2
      exact ((div_le_iff₀ (by positivity : 0 < ((G l').card : ℝ) ^ 2 * q)).mp hb2).trans_eq
        (by ring)
    set U1 := ∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i
    set U2 := ∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j
    set D := ∑ i ∈ G l', blockTargetVec G A lam k l' l i
    have hv1_nn : 0 ≤ ∑ i ∈ G l', v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hv2_nn : 0 ≤ ∑ j ∈ G l, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD_sq : (((G l).card : ℝ) * ((G l').card : ℝ) * q) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    have hrt_sq : (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2))) ^ 2 =
        C ^ 2 * ((∑ i ∈ G l', v i ^ 2) * (∑ j ∈ G l, v j ^ 2)) := by
      rw [mul_pow, mul_pow (√(∑ i ∈ G l', v i ^ 2)), Real.sq_sqrt hv1_nn, Real.sq_sqrt hv2_nn]
    have hprod_sq : (U1 * U2) ^ 2 ≤
        (D * (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2)))) ^ 2 := by
      calc (U1 * U2) ^ 2 = U1 ^ 2 * U2 ^ 2 := by ring
        _ ≤ (((G l).card : ℝ) ^ 2 * q * (C * (∑ i ∈ G l', v i ^ 2))) *
              (((G l').card : ℝ) ^ 2 * q * (C * (∑ j ∈ G l, v j ^ 2))) :=
            mul_le_mul hU1_sq hU2_sq (sq_nonneg _) (by positivity)
        _ = (((G l).card : ℝ) * ((G l').card : ℝ) * q) ^ 2 *
              (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2))) ^ 2 := by rw [hrt_sq]; ring
        _ ≤ D ^ 2 * (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2))) ^ 2 := by gcongr
        _ = (D * (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2)))) ^ 2 := by ring
    have hdiv_sq : (|U1 * U2| / D) ^ 2 ≤
        (C * (√(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2))) ^ 2 := by
      rw [div_pow, sq_abs, div_le_iff₀ (sq_pos_of_pos hden_pos)]
      exact hprod_sq.trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le).trans
      ((sq_le_sq₀ (by positivity) (by positivity)).mp hdiv_sq)
  have hsum_rt : ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
        √(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2) ≤ (K : ℝ) * (∑ i : Fin n, v i ^ 2) := by
    have hsub_le : ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
          √(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2) ≤
        ∑ l' : Fin K, ∑ l : Fin K, √(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2) :=
      Finset.sum_le_sum fun l' _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun l : Fin K ↦ √(∑ i ∈ G l, v i ^ 2))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_sum : ∑ l : Fin K, (√(∑ i ∈ G l, v i ^ 2)) ^ 2 = ∑ i : Fin n, v i ^ 2 := by
      rw [Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact sum_clusterFiber z fun i ↦ v i ^ 2
    exact (hsub_le.trans_eq (by rw [sq, Finset.sum_mul_sum])).trans (hcs.trans_eq (by rw [hsq_sum]))
  calc ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
        ((∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i) *
          (∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j)) /
          (∑ i ∈ G l', blockTargetVec G A lam k l' l i)
      ≤ C * ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
          √(∑ i ∈ G l', v i ^ 2) * √(∑ j ∈ G l, v j ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l' _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l hl ↦ hterm l' l hl
    _ ≤ 38 * ((K : ℝ) * M / beta) * (n : ℝ) * (∑ i : Fin n, v i ^ 2) :=
        (mul_le_mul_of_nonneg_left hsum_rt hC_nn).trans_eq (by dsimp only [C]; ring)

end QuadraticFormBounds

/-! ### 4. Dual Slack PSD, Strict Definiteness, and Exact Recovery -/

section DualSlackPSDAndExactRecovery

/-- **All-block target strict positivity on `dualSlackGoodEvent`**: under the `thm:main_thm` regime,
for every `(l', l) ≠ (k, k)` and every `j ∈ clusterFiber z l'`,
`0 < blockTargetVec (clusterFiber z) A lam k l' l j`. -/
theorem blockTargetVec_pos_on_dualSlackGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) :
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    ∀ k l' l : Fin K, (l', l) ≠ (k, k) → ∀ j ∈ clusterFiber z l',
      0 < blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
  intro lam k l' l hkk j hj
  obtain ⟨hcov, hcen, _, _, _⟩ := (mem_dualSlackGoodEvent_iff z μ Sigma Z delta ω).mp hω
  obtain ⟨hM_4, _, _, hne⟩ := regime_pos_bounds z hp hn hK hSigma hdelta_pos hm hsep
  by_cases hll : l' = l
  · subst hll
    have hkl : k ≠ l' := fun heq ↦ hkk (Prod.ext heq.symm heq.symm)
    have hnl3 : (3 : ℝ) ≤ ((clusterFiber z l').card : ℝ) :=
      three_le_card_clusterFiber hK hdelta_pos hm l'
    have hD_ge := kl_ge_ninety_nine_div_hundred hp hn hsep hkl
    have hB_pos : 0 < ‖relCovDiff (Sigma k) (Sigma l')‖ :=
      opNorm_relCovDiff_pos hp hSigma (by linarith)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have ht_nn : 0 ≤ (1 + delta) * Real.log n := mul_nonneg (by linarith) hlog_nn
    have ht_p : 1000 * ((1 + delta) * Real.log n) ≤ (p : ℝ) := by
      linarith [ht_le.trans (min_le_left _ _)]
    have hwb := withinBlockSimDiff_ge_of_mem_covSepGoodEventAt' z μ hSigma Z hp hn ht_nn ht_p
      hsep hcov hkl hnl3 hj
    rw [blockTargetVec_diag_eq (isLabelPartition_fiber z) hne _ lam k l' hj,
      ← withinBlockSimDiff_apply]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hnl_pos : (0 : ℝ) < (clusterFiber z l').card := by linarith
    have hkl_pos : 0 < klDivEigRatio (Sigma k) (Sigma l') := by linarith
    exact lt_of_lt_of_le (by positivity) hwb
  · exact (blockTargetVec_pos_and_sum_ge_on_goodEvent z μ hSigma Z hp hn hK hne hdelta_pos
      hbeta_pos hbeta_lt heta_pos heta_lt (by norm_num : (0 : ℝ) ≤ 10)
      (by norm_num : (8 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) ≤ 100) hM_4 hSNR hcen k
      hll).1 j hj

/-- **Main orthogonal-span lower bound for `W_k`**: under the `thm:main_thm` regime and
`ω ∈ dualSlackGoodEvent`, for every `k : Fin K` and `v` with `InOrthogonalSpan (clusterFiber z) v`,
`(1 / 2) * lam * ∑ i, v i ^ 2 ≤ dotProduct v ((dualSlackMatrix ...).mulVec v)`. -/
theorem dotProduct_dualSlackMatrix_mulVec_ge_on_dualSlackGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) (k : Fin K)
    {v : Fin n → ℝ} (hv : InOrthogonalSpan (clusterFiber z) v) :
    let X := gmmSample z μ Sigma Z ω
    let A := fun m ↦ laSimMatrix (Sigma m) X
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    (1 / 2 : ℝ) * lam * (∑ i : Fin n, v i ^ 2) ≤
      dotProduct v ((dualSlackMatrix (A k) lam (dualAlpha (clusterFiber z) A lam)
        (blockRankOneB (clusterFiber z) A lam k)).mulVec v) := by
  intro X A lam
  set M := covRatioOpNorm Sigma
  set V := ∑ i : Fin n, v i ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_ge1 : 1 ≤ M := one_le_covRatioOpNorm hp hK hSigma
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hS := dotProduct_laSimMatrix_mulVec_le z μ Z hp hn hK hSigma hdelta_pos ht_le hsep hω k hv
  have hTd := dotProduct_blockRankOneB_diag_le z μ Z hp hn hK hSigma hdelta_pos ht_le hm hsep hω
    lam k hv
  have hTo := dotProduct_blockRankOneB_offDiag_le z μ Z hp hn hK hSigma hdelta_pos ht_le hbeta_pos
    hbeta_lt heta_pos heta_lt hm hsep hSNR hω k hv
  have hT_exp := dotProduct_blockRankOneB_mulVec_eq (isLabelPartition_fiber z) A lam k v
  have hW_exp := dotProduct_dualSlackMatrix_mulVec_eq (isLabelPartition_fiber z) A lam k hv
  have hlam := chosenDualLambda_ge_of_snr z μ hp hn hK hSigma hdelta_pos hbeta_pos hbeta_lt heta_pos
    heta_lt hm hsep hH1_branch2 hSNR
  have hS_le : 3 * (K : ℝ) * M * (n : ℝ) * V ≤ 3 * ((K : ℝ) * M / beta) * (n : ℝ) * V :=
    (mul_le_mul_of_nonneg_left ((one_le_inv₀ hbeta_pos).mpr hbeta_lt.le) (by positivity)).trans_eq
      (by ring) |>.trans_eq' (mul_one _)
  have hTd_le : 10 * M * (n : ℝ) * V ≤ 10 * ((K : ℝ) * M / beta) * (n : ℝ) * V := by
    have hKdiv : (1 : ℝ) ≤ (K : ℝ) / beta := (one_le_div hbeta_pos (a := (K : ℝ))).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hKdiv (by positivity :
      0 ≤ 10 * M * (n : ℝ) * V)).trans_eq (by ring) |>.trans_eq' (mul_one _)
  have h51_le : 51 * ((K : ℝ) * M / beta) * (n : ℝ) ≤ (1 / 2 : ℝ) * lam := by
    have hK_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hM_sq : M ≤ M ^ 2 := by nlinarith
    have hKM : (K : ℝ) * M / beta * (n : ℝ) ≤ ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ) := by
      gcongr
    have h51 : 51 * ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ) ≤
        (1 / 2 : ℝ) * (735 * ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ)) := by
      have hnn : 0 ≤ ((K : ℝ) ^ 2 * M ^ 2 / beta) * (n : ℝ) := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left hKM (by norm_num : (0 : ℝ) ≤ 51)]
  have hST_le : dotProduct v ((A k).mulVec v) +
      dotProduct v ((blockRankOneB (clusterFiber z) A lam k).mulVec v) ≤
      (1 / 2 : ℝ) * lam * V :=
    (by linarith : dotProduct v ((A k).mulVec v) +
        dotProduct v ((blockRankOneB (clusterFiber z) A lam k).mulVec v) ≤
      (51 * ((K : ℝ) * M / beta) * (n : ℝ)) * V).trans
      ((mul_le_mul_of_nonneg_right h51_le hV_nn).trans_eq (by ring))
  linarith

/-- **Dual slack PSD and strict definiteness on `Γ \ {0}`**: under the `thm:main_thm` regime and
`ω ∈ dualSlackGoodEvent`, every dual slack matrix `W_k` is positive semidefinite and strictly
positive definite on `InOrthogonalSpan (clusterFiber z) v` for `v ≠ 0`. -/
theorem dualSlackMatrix_posSemidef_and_pos_on_goodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) :
    let X := gmmSample z μ Sigma Z ω
    let A := fun m ↦ laSimMatrix (Sigma m) X
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    (∀ k : Fin K, (dualSlackMatrix (A k) lam (dualAlpha (clusterFiber z) A lam)
      (blockRankOneB (clusterFiber z) A lam k)).PosSemidef) ∧
    (∀ k : Fin K, ∀ v : Fin n → ℝ, InOrthogonalSpan (clusterFiber z) v → v ≠ 0 →
      0 < dotProduct v ((dualSlackMatrix (A k) lam (dualAlpha (clusterFiber z) A lam)
        (blockRankOneB (clusterFiber z) A lam k)).mulVec v)) := by
  intro X A lam
  have hG := isLabelPartition_fiber z
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK
      (by linarith [four_lt_minHarmonicClusterSize hdelta_pos hm])
  have hA : ∀ m : Fin K, (A m).IsHermitian := fun m ↦
    isHermitian_laSimMatrix (hSigma m).isHermitian X
  have hpos := blockTargetVec_pos_on_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
    hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω
  have hsum_ne : ∀ k l' l : Fin K, (l', l) ≠ (k, k) →
      ∑ i ∈ clusterFiber z l', blockTargetVec (clusterFiber z) A lam k l' l i ≠ 0 :=
    fun k l' l hkk ↦ (Finset.sum_pos (fun i hi ↦ hpos k l' l hkk i hi) (hne l')).ne'
  have hlam_pos : 0 < lam := by
    have hlam_ge := chosenDualLambda_ge_of_snr z μ hp hn hK hSigma hdelta_pos hbeta_pos
      hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR
    have hM_ge : 1 ≤ covRatioOpNorm Sigma := one_le_covRatioOpNorm hp hK hSigma
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact lt_of_lt_of_le (by positivity :
      0 < 735 * ((K : ℝ) ^ 2 * (covRatioOpNorm Sigma) ^ 2 / beta) * (n : ℝ)) hlam_ge
  refine ⟨fun k ↦ ?_, fun k v hv hv0 ↦ ?_⟩
  · set W := dualSlackMatrix (A k) lam (dualAlpha (clusterFiber z) A lam)
      (blockRankOneB (clusterFiber z) A lam k)
    have hW_herm : W.IsHermitian := isHermitian_dualSlackMatrix (hA k)
      (isHermitian_blockRankOneB hG hA lam k) lam (dualAlpha (clusterFiber z) A lam)
    have hW_ind : ∀ l : Fin K, W.mulVec (clusterIndicator (clusterFiber z) l) = 0 :=
      dualSlackMatrix_mulVec_indicator_eq_zero hG hne hA lam k (hsum_ne k)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hW_herm fun x ↦ ?_
    simp only [star_trivial]
    let c : Fin K → ℝ := fun l ↦ ((clusterFiber z l).card : ℝ)⁻¹ * ∑ i ∈ clusterFiber z l, x i
    let xpar : Fin n → ℝ := ∑ l : Fin K, c l • clusterIndicator (clusterFiber z) l
    let xperp : Fin n → ℝ := x - xpar
    have hxpar_mem : ∀ l : Fin K, ∀ i ∈ clusterFiber z l, xpar i = c l := fun l i hi ↦ by
      simp only [xpar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l
        (fun l' _ hl' ↦ by
          have hil' : i ∉ clusterFiber z l' := fun h ↦ hl' ((hG.existsUnique i).unique h hi)
          simp [clusterIndicator_apply, hil'])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      simp [clusterIndicator_apply, hi]
    have hxperp_orth : InOrthogonalSpan (clusterFiber z) xperp := fun l ↦ by
      have hcard_ne : ((clusterFiber z l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l).card_ne_zero
      have hsum_par : ∑ i ∈ clusterFiber z l, xpar i = ∑ i ∈ clusterFiber z l, x i := by
        rw [Finset.sum_congr rfl fun i hi ↦ hxpar_mem l i hi, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        dsimp only [c]; field_simp [hcard_ne]
      simp only [xperp, Pi.sub_apply, Finset.sum_sub_distrib, hsum_par, sub_self]
    have hWxpar : W.mulVec xpar = 0 := by
      dsimp only [xpar]; rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [Matrix.mulVec_smul, hW_ind l, smul_zero]
    have hWT : Wᵀ = W :=
      Matrix.conjTranspose_eq_transpose_of_trivial W ▸ hW_herm.eq
    have hcross1 : dotProduct xpar (W.mulVec xperp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT, hWxpar, zero_dotProduct]
    have hquad_eq : dotProduct x (W.mulVec x) = dotProduct xperp (W.mulVec xperp) := by
      conv_lhs => rw [show x = xpar + xperp by simp [xperp]]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hWxpar,
        dotProduct_zero, dotProduct_zero, hcross1, zero_add, zero_add, zero_add]
    have hge := dotProduct_dualSlackMatrix_mulVec_ge_on_dualSlackGoodEvent z μ Z hp hn hK hSigma
      hdelta_pos ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω k
      hxperp_orth
    exact (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) :
        0 ≤ (1 / 2 : ℝ) * lam * ∑ i : Fin n, xperp i ^ 2).trans (hquad_eq ▸ hge)
  · have hge := dotProduct_dualSlackMatrix_mulVec_ge_on_dualSlackGoodEvent z μ Z hp hn hK hSigma
      hdelta_pos ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω k hv
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    have hsum_pos : 0 < ∑ i : Fin n, v i ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    exact lt_of_lt_of_le (by positivity : 0 < (1 / 2 : ℝ) * lam * ∑ i : Fin n, v i ^ 2) hge

/-- **KKT Dual Certificate on `dualSlackGoodEvent`**: under the `thm:main_thm` regime and
`ω ∈ dualSlackGoodEvent`, `(lam, dualAlpha, blockRankOneB)` is a valid KKT dual certificate. -/
theorem isDualCertificate_of_mem_dualSlackGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta) :
    let X := gmmSample z μ Sigma Z ω
    let A := fun m ↦ laSimMatrix (Sigma m) X
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    IsDualCertificate (clusterFiber z) A lam (dualAlpha (clusterFiber z) A lam)
      (blockRankOneB (clusterFiber z) A lam) := by
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK
      (by linarith [four_lt_minHarmonicClusterSize hdelta_pos hm])
  have hA : ∀ m : Fin K, (laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)).IsHermitian :=
    fun m ↦ isHermitian_laSimMatrix (hSigma m).isHermitian _
  have hpos := blockTargetVec_pos_on_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
    hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω
  have hpsd := (dualSlackMatrix_posSemidef_and_pos_on_goodEvent z μ Z hp hn hK hSigma hdelta_pos
    ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω).1
  exact isDualCertificate_of_blockTargetVec_pos (isLabelPartition_fiber z) hne hA _ hpos hpsd

/-- **Deterministic LA-SDP exact recovery on `dualSlackGoodEvent`**: under the `thm:main_thm`
regime, every sample realization `ω ∈ dualSlackGoodEvent` makes
`clusterLiftedMatrix (clusterFiber z)` the unique global maximizer of the LA-SDP over
`IsLASDPFeasible n K` (hence `∑ k, Zhat k` equals `liftedPartitionMatrix (clusterFiber z)`). -/
theorem lasdp_exact_recovery_of_mem_dualSlackGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {delta beta eta : ℝ} {ω : Ω} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ m : Fin K, (Sigma m).PosDef) (hdelta_pos : 0 < delta)
    (ht_le : (1 + delta) * Real.log n ≤ min ((p : ℝ) / 2000) (√(n : ℝ) / 7))
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hm : 4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hH1_branch2 : ((1 - beta) * (1 - eta) * (K : ℝ) ^ 2 /
        (beta ^ 2 * max ((covRatioOpNorm Sigma - 1) ^ 2) 1)) *
        (500 * (n : ℝ) / minHarmonicClusterSize z) ≤ Real.log n)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) 10 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) 100 100) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ dualSlackGoodEvent z μ Sigma Z delta)
    {Zhat : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZhat : IsLASDPFeasible n K Zhat)
    (hmax : lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω))
        (clusterLiftedMatrix (clusterFiber z)) ≤
      lasdpObjective (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) Zhat) :
    Zhat = clusterLiftedMatrix (clusterFiber z) ∧
      ∑ k : Fin K, Zhat k = liftedPartitionMatrix (clusterFiber z) := by
  have hG := isLabelPartition_fiber z
  have hne : ∀ m : Fin K, (clusterFiber z m).Nonempty :=
    clusterFiber_nonempty_of_minHarmonicClusterSize_pos hK
      (by linarith [four_lt_minHarmonicClusterSize hdelta_pos hm])
  have hA : ∀ m : Fin K, (laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)).IsHermitian :=
    fun m ↦ isHermitian_laSimMatrix (hSigma m).isHermitian _
  have hpos := blockTargetVec_pos_on_dualSlackGoodEvent z μ Z hp hn hK hSigma hdelta_pos ht_le
    hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hSNR hω
  obtain ⟨hWpsd, hW_strict⟩ := dualSlackMatrix_posSemidef_and_pos_on_goodEvent z μ Z hp hn hK
    hSigma hdelta_pos ht_le hbeta_pos hbeta_lt heta_pos heta_lt hm hsep hH1_branch2 hSNR hω
  have hZeq := lasdp_exact_recovery_of_blockTargetVec_pos hG hne hA _ hpos hWpsd hW_strict hZhat
    hmax
  exact ⟨hZeq, hZeq ▸ (liftedPartitionMatrix_def (clusterFiber z)).symm⟩

end DualSlackPSDAndExactRecovery

end Papers.arxiv_2209_15097

end
