module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2203_03075.SignCube
public import TauCeti.Probability.Independence.CondExp

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic

/-!
# SPSA1-A Algorithm, Lemma 1, Bias, Martingale Noise, and `(GRM)` Decomposition

Formalization of Equation `(grad)`, Algorithm 1, Lemma 1,
the bias `b_k`, the martingale-difference noise `e_k`, and the stochastic
approximation recursion `(GRM)` from Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation
stochastic approximation: towards one-measurement per iteration* (arXiv:2203.03075v1, Section 2 and
Appendix A).

## Main declarations

* `Papers.arxiv_2203_03075.spsaGradEst`, `Papers.arxiv_2203_03075.spsa1AHalfStep`,
  `Papers.arxiv_2203_03075.spsa1AStep`, `Papers.arxiv_2203_03075.spsa1ADir`: Equation `(grad)`
  and Algorithm 1 updates `x̂_{k+1/2}`, `x̂_{k+1}`.
* `Papers.arxiv_2203_03075.condExp_xiHat_given_gHat`,
  `Papers.arxiv_2203_03075.condExp_xiHat_given_xHat`,
  `Papers.arxiv_2203_03075.condExp_xiHat_given_filtration`,
  `Papers.arxiv_2203_03075.condExp_dir_given_xHat`,
  `Papers.arxiv_2203_03075.condExp_dir_given_filtration`: Lemma 1 and its
  normalized `(1 + ρ_k)⁻¹` corollaries.
* `Papers.arxiv_2203_03075.spsaDetGradAvg`, `Papers.arxiv_2203_03075.spsaBias`,
  `Papers.arxiv_2203_03075.spsaNoise`,
  `Papers.arxiv_2203_03075.isMartingaleDifference_spsaNoise`,
  `Papers.arxiv_2203_03075.spsa1AStep_decomposition`: deterministic smoothed gradient, bias
  `b_k`, martingale-difference noise `e_k`, and `(GRM)` recursion.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2203_03075

/-! ### 1. Equation `(grad)` and Algorithm 1 Updates -/

/-- Simultaneous perturbation gradient estimator `ĝ_k` from Equation `(grad)`:
`((y⁺ - y⁻) / (2 c)) * (ξ i)⁻¹` coordinatewise. -/
@[expose] noncomputable def spsaGradEst {n : ℕ} (yPlus yMinus c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((yPlus - yMinus) / (2 * c)) * (ξ i)⁻¹

/-- Definitional formula for `spsaGradEst`. -/
lemma spsaGradEst_def {n : ℕ} (yPlus yMinus c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    spsaGradEst yPlus yMinus c ξ =
      WithLp.toLp 2 fun i ↦ ((yPlus - yMinus) / (2 * c)) * (ξ i)⁻¹ :=
  rfl

/-- Coordinatewise evaluation of `spsaGradEst`. -/
@[simp] lemma spsaGradEst_apply {n : ℕ} (yPlus yMinus c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    spsaGradEst yPlus yMinus c ξ i = ((yPlus - yMinus) / (2 * c)) * (ξ i)⁻¹ :=
  rfl

/-- When every entry of `ξ` lies in `{-1, 1}`, `ξ i = (ξ i)⁻¹` and `spsaGradEst` is a scalar
multiple of `ξ`. -/
theorem spsaGradEst_eq_smul {n : ℕ} (yPlus yMinus c : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i = 1 ∨ ξ i = -1) :
    spsaGradEst yPlus yMinus c ξ = ((yPlus - yMinus) / (2 * c)) • ξ := by
  ext i
  rw [spsaGradEst_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hξ i with hi | hi <;> simp [hi]

/-- Algorithm 1 half-step update `x̂_{k+1/2} = x̂_k - a_k ĝ_k / (1 + ρ_k)` (Step 5). -/
@[expose] noncomputable def spsa1AHalfStep {n : ℕ}
    (xHat gHat : EuclideanSpace ℝ (Fin n)) (a : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xHat - (a / (1 + spsa1ARhoK gHat)) • gHat

/-- Definitional formula for `spsa1AHalfStep`. -/
lemma spsa1AHalfStep_def {n : ℕ}
    (xHat gHat : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    spsa1AHalfStep xHat gHat a = xHat - (a / (1 + spsa1ARhoK gHat)) • gHat :=
  rfl

/-- Normalized one-step SPSA1-A search direction `(1 + ρ_k)⁻¹ • (ĝ_k + ξ̂_k)`. -/
@[expose] noncomputable def spsa1ADir {n : ℕ}
    (gHat ξHat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 + spsa1ARhoK gHat)⁻¹ • (gHat + ξHat)

/-- Definitional formula for `spsa1ADir`. -/
lemma spsa1ADir_def {n : ℕ} (gHat ξHat : EuclideanSpace ℝ (Fin n)) :
    spsa1ADir gHat ξHat = (1 + spsa1ARhoK gHat)⁻¹ • (gHat + ξHat) :=
  rfl

/-- Algorithm 1 full-step update `x̂_{k+1} = x̂_{k+1/2} - a_k ξ̂_k / (1 + ρ_k)` (Step 7). -/
@[expose] noncomputable def spsa1AStep {n : ℕ}
    (xHat gHat ξHat : EuclideanSpace ℝ (Fin n)) (a : ℝ) : EuclideanSpace ℝ (Fin n) :=
  spsa1AHalfStep xHat gHat a - (a / (1 + spsa1ARhoK gHat)) • ξHat

/-- Definitional formula for `spsa1AStep`. -/
lemma spsa1AStep_def {n : ℕ}
    (xHat gHat ξHat : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    spsa1AStep xHat gHat ξHat a =
      spsa1AHalfStep xHat gHat a - (a / (1 + spsa1ARhoK gHat)) • ξHat :=
  rfl

/-- Combined form `x̂_{k+1} = x̂_k - a_k • spsa1ADir ĝ_k ξ̂_k`. -/
theorem spsa1AStep_eq {n : ℕ}
    (xHat gHat ξHat : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    spsa1AStep xHat gHat ξHat a = xHat - a • spsa1ADir gHat ξHat := by
  rw [spsa1AStep_def, spsa1AHalfStep_def, spsa1ADir_def, sub_sub, div_eq_mul_inv,
    mul_smul, mul_smul, ← smul_add, ← smul_add]

/-! ### 2. Lemma 1 and Normalized Conditional Expectations -/

private lemma halfSpaceSigns_condExp_aux {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {gHat ξHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hξHat_meas : StronglyMeasurable[mΩ] ξHat)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat ω).ofLp ∈ halfSpaceSigns n (gHat ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat ω').ofLp = d then (1 : ℝ) else 0 | m] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat ω) then
          ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ else 0)
    (φ : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) → E)
    (hφ_meas : ∀ d ∈ signVectors n, StronglyMeasurable[m] (fun ω ↦ φ (gHat ω) d))
    (hφ_int : ∀ d ∈ signVectors n, Integrable (fun ω ↦ φ (gHat ω) d) P) :
    P[fun ω ↦ φ (gHat ω) (ξHat ω).ofLp | m] =ᵐ[P]
      fun ω ↦ ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ •
        ∑ d ∈ halfSpaceSigns n (gHat ω), φ (gHat ω) d := by
  classical
  have hsum_ae : ∀ᵐ ω ∂P, φ (gHat ω) (ξHat ω).ofLp =
      ∑ d ∈ signVectors n,
        (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d := by
    filter_upwards [hξHat_supp] with ω hω
    have hd_mem : (ξHat ω).ofLp ∈ signVectors n := (mem_halfSpaceSigns_iff.mp hω).1
    symm
    refine (Finset.sum_eq_single (ξHat ω).ofLp
      (fun d _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd hd_mem hnot)).trans ?_
    simp
  have hξHat_m : Measurable[mΩ] ξHat := hξHat_meas.measurable
  have hterm_int : ∀ d ∈ signVectors n,
      Integrable (fun ω ↦ (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d) P := by
    intro d hd
    refine (hφ_int d hd).mono ?_ ?_
    · have hind_meas : Measurable[mΩ] (fun ω ↦ if (ξHat ω).ofLp = d then (1 : ℝ) else 0) :=
        Measurable.ite (β := ℝ) (measurableSet_eq_fun
          ((PiLp.continuous_ofLp 2 _).measurable.comp hξHat_m)
          measurable_const) measurable_const measurable_const
      exact hind_meas.stronglyMeasurable.aestronglyMeasurable.smul
        ((hφ_meas d hd).mono hm).aestronglyMeasurable
    · refine ae_of_all P fun ω ↦ ?_
      by_cases heq : (ξHat ω).ofLp = d <;> simp [heq]
  have hce_sum_aux : ∀ S : Finset (Fin n → ℝ),
      (∀ d ∈ S, Integrable (fun ω ↦ (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d) P) →
      Integrable (fun ω ↦ ∑ d ∈ S, (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d) P ∧
      P[fun ω ↦ ∑ d ∈ S, (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d | m] =ᵐ[P]
        fun ω ↦ ∑ d ∈ S,
          P[fun ω' ↦ (if (ξHat ω').ofLp = d then (1 : ℝ) else 0) • φ (gHat ω') d | m] ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ P, EventuallyEq.of_eq condExp_zero⟩
    | insert a s ha ih =>
      intro hS
      have ha_int := hS a (Finset.mem_insert_self a s)
      have hs := ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)
      simp_rw [Finset.sum_insert ha]
      refine ⟨ha_int.add hs.1, ?_⟩
      have hadd := condExp_add ha_int hs.1 m
      filter_upwards [hadd, hs.2] with ω h1 h2
      change P[(fun ω' ↦ (if (ξHat ω').ofLp = a then (1 : ℝ) else 0) • φ (gHat ω') a) +
        (fun ω' ↦ ∑ d ∈ s, (if (ξHat ω').ofLp = d then (1 : ℝ) else 0) • φ (gHat ω') d) | m] ω = _
      rw [h1]
      change P[fun ω' ↦ (if (ξHat ω').ofLp = a then (1 : ℝ) else 0) • φ (gHat ω') a | m] ω +
        P[fun ω' ↦ ∑ d ∈ s, (if (ξHat ω').ofLp = d then (1 : ℝ) else 0) • φ (gHat ω') d | m] ω = _
      rw [h2]
  have hce_sum := (hce_sum_aux (signVectors n) hterm_int).2
  have hpull : ∀ d ∈ signVectors n,
      P[fun ω ↦ (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d | m] =ᵐ[P]
        fun ω ↦ (if d ∈ halfSpaceSigns n (gHat ω) then
          ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ else 0) • φ (gHat ω) d := by
    intro d hd
    have hind_meas : Measurable[mΩ] (fun ω ↦ if (ξHat ω).ofLp = d then (1 : ℝ) else 0) :=
      Measurable.ite (β := ℝ) (measurableSet_eq_fun
        ((PiLp.continuous_ofLp 2 _).measurable.comp hξHat_m)
        measurable_const) measurable_const measurable_const
    have hind_int : Integrable (fun ω ↦ if (ξHat ω).ofLp = d then (1 : ℝ) else 0) P :=
      Integrable.of_bound hind_meas.stronglyMeasurable.aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    have hp := condExp_smul_of_aestronglyMeasurable_right hind_int (hterm_int d hd)
      (hφ_meas d hd).aestronglyMeasurable
    refine hp.trans ?_
    filter_upwards [hξHat_cond d hd] with ω hω
    change P[fun ω' ↦ if (ξHat ω').ofLp = d then (1 : ℝ) else 0 | m] ω • φ (gHat ω) d = _
    rw [hω]
  have hce_congr : P[fun ω ↦ φ (gHat ω) (ξHat ω).ofLp | m] =ᵐ[P]
      P[fun ω ↦ ∑ d ∈ signVectors n,
        (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d | m] :=
    condExp_congr_ae hsum_ae
  have hall_aux : ∀ S : Finset (Fin n → ℝ),
      (∀ d ∈ S, P[fun ω ↦ (if (ξHat ω).ofLp = d then (1 : ℝ) else 0) • φ (gHat ω) d | m] =ᵐ[P]
        fun ω ↦ (if d ∈ halfSpaceSigns n (gHat ω) then
          ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ else 0) • φ (gHat ω) d) →
      ∀ᵐ ω ∂P, ∀ d ∈ S,
        P[fun ω' ↦ (if (ξHat ω').ofLp = d then (1 : ℝ) else 0) • φ (gHat ω') d | m] ω =
          (if d ∈ halfSpaceSigns n (gHat ω) then
            ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ else 0) • φ (gHat ω) d := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ae_of_all P fun _ _ hd ↦ absurd hd (Finset.notMem_empty _)
    | insert a s ha ih =>
      intro hS
      filter_upwards [hS a (Finset.mem_insert_self a s),
        ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)] with ω ha' hs' d hd
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact ha'
      · exact hs' d hd'
  have hall := hall_aux (signVectors n) hpull
  filter_upwards [hce_congr, hce_sum, hall] with ω h1 h2 h3
  rw [h1, h2]
  calc ∑ d ∈ signVectors n,
        P[fun ω' ↦ (if (ξHat ω').ofLp = d then (1 : ℝ) else 0) • φ (gHat ω') d | m] ω
      = ∑ d ∈ signVectors n,
          (if d ∈ halfSpaceSigns n (gHat ω) then
            ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ else 0) • φ (gHat ω) d :=
        Finset.sum_congr rfl fun d hd ↦ h3 d hd
    _ = ∑ d ∈ signVectors n,
          if d ∈ halfSpaceSigns n (gHat ω) then
            ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ • φ (gHat ω) d else 0 :=
        Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
    _ = ((halfSpaceSigns n (gHat ω)).card : ℝ)⁻¹ •
          ∑ d ∈ halfSpaceSigns n (gHat ω), φ (gHat ω) d := by
        rw [← Finset.sum_filter]
        have hfilt : (signVectors n).filter (fun d ↦ d ∈ halfSpaceSigns n (gHat ω)) =
            halfSpaceSigns n (gHat ω) := by
          ext d; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hd ↦ (mem_halfSpaceSigns_iff.mp hd).1
        rw [hfilt, Finset.smul_sum]

/-- **Lemma 1 (conditioned on `ℱ_k ⊔ σ(ĝ_k)`)**: when `ĝ_k = s_k • ξ_k` a.s. with
`ξ_k ∈ {-1, 1}^n` a.s. and `ξ̂_k` is conditionally uniform on `halfSpaceSigns n (ĝ_k)`,
`E[ξ̂_k | ℱ_k, ĝ_k] = ρ_k ĝ_k` a.s. -/
theorem condExp_xiHat_given_gHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k)) (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[ξHat k | ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
      fun ω ↦ spsa1ARhoK (gHat k ω) • gHat k ω := by
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  have haux := halfSpaceSigns_condExp_aux (m := 𝒢) h𝒢_le hξHat_meas hξHat_supp hξHat_cond
    (fun _ d ↦ (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)))
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ integrable_const _)
  filter_upwards [haux, hξ_sign, hg_form] with ω hω hξω ⟨s, hs⟩
  rw [hω, hs]; exact inv_card_smul_sum_halfSpaceSigns_eq hξω s

/-- **Lemma 1 (, conditioned on `x̂_k`)**:
`E[ξ̂_k | x̂_k] = E[ρ_k ĝ_k | x̂_k]` a.s. -/
theorem condExp_xiHat_given_xHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hx_meas : StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : Measurable (gHat k)) (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[ξHat k | MeasurableSpace.comap (xHat k) inferInstance] =ᵐ[P]
      P[fun ω ↦ spsa1ARhoK (gHat k ω) • gHat k ω |
        MeasurableSpace.comap (xHat k) inferInstance] := by
  let mx := MeasurableSpace.comap (xHat k) inferInstance
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have hmx_le : mx ≤ 𝒢 := le_trans hx_meas.measurable.comap_le le_sup_left
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  exact (condExp_condExp_of_le (μ := P) hmx_le h𝒢_le (f := ξHat k)).symm.trans
    (condExp_congr_ae (condExp_xiHat_given_gHat (P := P) (ℱ := ℱ) k hg_meas hξHat_meas hξ_sign
      hg_form hξHat_supp hξHat_cond))

/-- **Lemma 1 (conditioned on `ℱ_k`)**: `E[ξ̂_k | ℱ_k] = E[ρ_k ĝ_k | ℱ_k]` a.s. -/
theorem condExp_xiHat_given_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k)) (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[ξHat k | ℱ k] =ᵐ[P] P[fun ω ↦ spsa1ARhoK (gHat k ω) • gHat k ω | ℱ k] := by
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  exact (condExp_condExp_of_le (μ := P) (le_sup_left : ℱ k ≤ 𝒢) h𝒢_le (f := ξHat k)).symm.trans
    (condExp_congr_ae (condExp_xiHat_given_gHat (P := P) (ℱ := ℱ) k hg_meas hξHat_meas hξ_sign
      hg_form hξHat_supp hξHat_cond))

private lemma integrable_xiHat_of_supp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {gHat ξHat : Ω → EuclideanSpace ℝ (Fin n)} (hξHat_meas : StronglyMeasurable ξHat)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat ω).ofLp ∈ halfSpaceSigns n (gHat ω)) :
    Integrable ξHat P := by
  refine Integrable.of_bound hξHat_meas.aestronglyMeasurable (Real.sqrt n) ?_
  filter_upwards [hξHat_supp] with ω hω
  rw [show ξHat ω = WithLp.toLp 2 (ξHat ω).ofLp from rfl,
    norm_toLp_signVectors (mem_halfSpaceSigns_iff.mp hω).1]

/-- Weighted conditional expectation identity from Appendix B:
`E[(1 + ρ_k)⁻¹ • ξ̂_k | ℱ_k, ĝ_k] = (ρ_k / (1 + ρ_k)) • ĝ_k` a.s. -/
theorem condExp_inv_one_add_rhoK_smul_xiHat_given_gHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k)) (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • ξHat k ω |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
      fun ω ↦ (spsa1ARhoK (gHat k ω) / (1 + spsa1ARhoK (gHat k ω))) • gHat k ω := by
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  have hg_meas𝒢 : Measurable[𝒢] (gHat k) := measurable_iff_comap_le.mpr le_sup_right
  have hw_meas : Measurable[𝒢] (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    exact ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_meas𝒢
  have hξHat_int : Integrable (ξHat k) P := integrable_xiHat_of_supp hξHat_meas hξHat_supp
  have hprod_int : Integrable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • ξHat k ω) P := by
    refine hξHat_int.mono ?_ (ae_of_all P fun ω ↦ ?_)
    · exact ((hw_meas.mono h𝒢_le le_rfl).aestronglyMeasurable).smul
        hξHat_meas.aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))
  have hp := condExp_smul_of_aestronglyMeasurable_left hw_meas.aestronglyMeasurable hprod_int
    hξHat_int
  have hbase := condExp_xiHat_given_gHat (P := P) (ℱ := ℱ) k hg_meas hξHat_meas hξ_sign hg_form
    hξHat_supp hξHat_cond
  filter_upwards [hp, hbase] with ω hω1 hω2
  change P[(fun ω' ↦ (1 + spsa1ARhoK (gHat k ω'))⁻¹) • ξHat k | 𝒢] ω = _
  rw [hω1]; change (1 + spsa1ARhoK (gHat k ω))⁻¹ • P[ξHat k | 𝒢] ω = _
  rw [hω2, smul_smul, div_eq_inv_mul]

/-- Key Appendix B identity: `E[spsa1ADir ĝ_k ξ̂_k | ℱ_k, ĝ_k] = ĝ_k` a.s. when
`ĝ_k` is integrable. -/
theorem condExp_dir_given_gHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P] gHat k := by
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  have hg_meas𝒢 : Measurable[𝒢] (gHat k) := measurable_iff_comap_le.mpr le_sup_right
  have hw_meas : Measurable[𝒢] (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    exact ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_meas𝒢
  have hleft_int : Integrable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • gHat k ω) P := by
    refine hg_int.mono ?_ (ae_of_all P fun ω ↦ ?_)
    · exact ((hw_meas.mono h𝒢_le le_rfl).aestronglyMeasurable).smul hg_meas.aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))
  have hξHat_int : Integrable (ξHat k) P := integrable_xiHat_of_supp hξHat_meas hξHat_supp
  have hright_int : Integrable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • ξHat k ω) P := by
    refine hξHat_int.mono ?_ (ae_of_all P fun ω ↦ ?_)
    · exact ((hw_meas.mono h𝒢_le le_rfl).aestronglyMeasurable).smul
        hξHat_meas.aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))
  have hsplit : (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) =
      (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • gHat k ω) +
        (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • ξHat k ω) := by
    ext ω; simp [spsa1ADir_def, smul_add]
  have hadd := condExp_add hleft_int hright_int 𝒢
  have hleft_ce : P[fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • gHat k ω | 𝒢] =ᵐ[P]
      fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹ • gHat k ω :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable h𝒢_le
      (hw_meas.stronglyMeasurable.smul hg_meas𝒢.stronglyMeasurable) hleft_int)
  have hright_ce := condExp_inv_one_add_rhoK_smul_xiHat_given_gHat (P := P) (ℱ := ℱ) k
    hg_meas hξHat_meas hξ_sign hg_form hξHat_supp hξHat_cond
  rw [hsplit]
  filter_upwards [hadd, hleft_ce, hright_ce] with ω hω hL hR
  rw [hω]
  change P[fun ω' ↦ (1 + spsa1ARhoK (gHat k ω'))⁻¹ • gHat k ω' | 𝒢] ω +
      P[fun ω' ↦ (1 + spsa1ARhoK (gHat k ω'))⁻¹ • ξHat k ω' | 𝒢] ω = gHat k ω
  rw [hL, hR, ← add_smul]
  have h1 : (1 + spsa1ARhoK (gHat k ω)) ≠ 0 := by linarith [spsa1ARhoK_nonneg (gHat k ω)]
  have hsum1 : (1 + spsa1ARhoK (gHat k ω))⁻¹ +
      spsa1ARhoK (gHat k ω) / (1 + spsa1ARhoK (gHat k ω)) = 1 := by field_simp [h1]
  rw [hsum1, one_smul]

/-- `E[spsa1ADir ĝ_k ξ̂_k | ℱ_k] = E[ĝ_k | ℱ_k]` a.s. -/
theorem condExp_dir_given_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) | ℱ k] =ᵐ[P] P[gHat k | ℱ k] := by
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  exact (condExp_condExp_of_le (μ := P) (le_sup_left : ℱ k ≤ 𝒢) h𝒢_le
    (f := fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω))).symm.trans (condExp_congr_ae
      (condExp_dir_given_gHat k hg_meas hg_int hξHat_meas hξ_sign hg_form hξHat_supp hξHat_cond))

/-- `E[spsa1ADir ĝ_k ξ̂_k | x̂_k] = E[ĝ_k | x̂_k]` a.s. (Appendix B proof of Lemma 2). -/
theorem condExp_dir_given_xHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hx_meas : StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : Measurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω)
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) | MeasurableSpace.comap (xHat k) inferInstance] =ᵐ[P]
      P[gHat k | MeasurableSpace.comap (xHat k) inferInstance] := by
  let mx := MeasurableSpace.comap (xHat k) inferInstance
  let 𝒢 := ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance
  have hmx_le : mx ≤ 𝒢 := le_trans hx_meas.measurable.comap_le le_sup_left
  have h𝒢_le : 𝒢 ≤ mΩ := sup_le (ℱ.le k) hg_meas.comap_le
  exact (condExp_condExp_of_le (μ := P) hmx_le h𝒢_le
    (f := fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω))).symm.trans (condExp_congr_ae
      (condExp_dir_given_gHat k hg_meas hg_int hξHat_meas hξ_sign hg_form hξHat_supp hξHat_cond))

/-! ### 3. Bias `b_k`, Noise `e_k`, Martingale-Difference Property, and `(GRM)` Recursion -/

/-- Deterministic SPSA smoothed gradient average at `x` with step `c`:
`2⁻ⁿ ∑_{d ∈ {-1, 1}^n} ((f(x + c d) - f(x - c d)) / (2 c)) • d`. -/
@[expose] noncomputable def spsaDetGradAvg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
    ((f (x + c • WithLp.toLp 2 d) - f (x - c • WithLp.toLp 2 d)) / (2 * c)) •
      WithLp.toLp 2 d

/-- Definitional formula for `spsaDetGradAvg`. -/
lemma spsaDetGradAvg_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spsaDetGradAvg f c x = (2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
      ((f (x + c • WithLp.toLp 2 d) - f (x - c • WithLp.toLp 2 d)) / (2 * c)) •
        WithLp.toLp 2 d :=
  rfl

/-- SPSA1-A bias `b_k(x̂_k) = E[(ĝ_k + ξ̂_k) / (1 + ρ_k) - g(x̂_k) | x̂_k]` from Lemma 2. -/
@[expose] noncomputable def spsaBias {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω)
    (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
    MeasurableSpace.comap (xHat k) inferInstance] ω - gradient f (xHat k ω)

/-- Definitional formula for `spsaBias`. -/
lemma spsaBias_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω)
    (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    spsaBias f P xHat gHat ξHat k ω =
      P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
        MeasurableSpace.comap (xHat k) inferInstance] ω - gradient f (xHat k ω) :=
  rfl

/-- SPSA1-A solution error / noise `e_k(x̂_k) = (ĝ_k + ξ̂_k)/(1 + ρ_k) - E[... | x̂_k]` from
Equation `(GRM)`. -/
@[expose] noncomputable def spsaNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  spsa1ADir (gHat k ω) (ξHat k ω) -
    P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
      MeasurableSpace.comap (xHat k) inferInstance] ω

/-- Definitional formula for `spsaNoise`. -/
lemma spsaNoise_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure Ω) (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    spsaNoise P xHat gHat ξHat k ω =
      spsa1ADir (gHat k ω) (ξHat k ω) -
        P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
          MeasurableSpace.comap (xHat k) inferInstance] ω :=
  rfl

/-- Exact algebraic recursion `(GRM)` for Algorithm 1:
`x̂_{k+1} = x̂_k - a_k • (gradient f (x̂_k) + b_k + e_k)`. -/
theorem spsa1AStep_decomposition {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Measure Ω) (a : ℕ → ℝ)
    (xHat gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    spsa1AStep (xHat k ω) (gHat k ω) (ξHat k ω) (a k) =
      xHat k ω - a k • (gradient f (xHat k ω) + spsaBias f P xHat gHat ξHat k ω +
        spsaNoise P xHat gHat ξHat k ω) := by
  rw [spsa1AStep_eq, spsaBias_def, spsaNoise_def]; congr 2; abel

/-- Conditional expectation of `ĝ_k` given `ℱ_k` equals `spsaDetGradAvg f (c k) (x̂_k)` a.s.,
whenever `ξ_k ⟂ ℱ_k` is Rademacher and `E[ε⁺_k - ε⁻_k | ℱ_k, ξ_k] = 0` a.s. -/
theorem condExp_gHat_given_filtration_eq_detGradAvg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ} {gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hx_meas : StronglyMeasurable[ℱ k] (xHat k)) (hξ_meas : Measurable (ξ k))
    (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hf_plus_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hf_minus_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hε_plus_int : Integrable (εPlus k) P) (hε_minus_int : Integrable (εMinus k) P)
    (hε_cond : P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω)) :
    P[gHat k | ℱ k] =ᵐ[P] fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) := by
  have hξ_sign := ae_mem_signVectors_of_map_eq hξ_meas hξ_law
  have hξ_ofLp_meas : Measurable (fun ω ↦ (ξ k ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp hξ_meas
  let sigX : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x d ↦ ((f (x + c k • WithLp.toLp 2 d) - f (x - c k • WithLp.toLp 2 d)) /
      (2 * c k)) • WithLp.toLp 2 d
  let sigVec : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ sigX (xHat k ω) (ξ k ω).ofLp
  let noiseVec : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ ((εPlus k ω - εMinus k ω) / (2 * c k)) • ξ k ω
  have hsplit_ae : gHat k =ᵐ[P] sigVec + noiseVec := by
    filter_upwards [hξ_sign] with ω hω
    rw [hg_eq ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hω)]
    dsimp only [Pi.add_apply, sigVec, sigX, noiseVec]
    rw [show (WithLp.toLp 2 (ξ k ω).ofLp : EuclideanSpace ℝ (Fin n)) = ξ k ω from rfl,
      ← add_smul]
    congr 1; ring
  have hsig_meas : StronglyMeasurable (Function.uncurry sigX) := by
    refine Measurable.stronglyMeasurable ?_
    have htoLp : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        c k • WithLp.toLp 2 p.2) :=
      (((PiLp.continuous_toLp 2 _).measurable).comp measurable_snd).const_smul (c k)
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        p.1 + c k • WithLp.toLp 2 p.2) := measurable_fst.add htoLp
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        p.1 - c k • WithLp.toLp 2 p.2) := measurable_fst.sub htoLp
    exact (((hf_meas.comp h1).sub (hf_meas.comp h2)).div_const (2 * c k)).smul
      ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd)
  have hsig_int : Integrable sigVec P := by
    have hdiff_int : Integrable (fun ω ↦
        (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) / (2 * c k)) P :=
      (hf_plus_int.sub hf_minus_int).div_const (2 * c k)
    refine (hdiff_int.abs.mul_const (Real.sqrt n)).mono ?_ ?_
    · exact (hsig_meas.comp_measurable ((hx_meas.measurable.mono (ℱ.le k) le_rfl).prodMk
        hξ_ofLp_meas)).aestronglyMeasurable
    · filter_upwards [hξ_sign] with ω hω
      dsimp only [sigVec, sigX]
      rw [show (WithLp.toLp 2 (ξ k ω).ofLp : EuclideanSpace ℝ (Fin n)) = ξ k ω from rfl,
        norm_smul, norm_toLp_signVectors hω, Real.norm_eq_abs]
      exact Real.le_norm_self _
  have hnoise_int : Integrable noiseVec P := by
    have hdiff_int : Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) / (2 * c k)) P :=
      (hε_plus_int.sub hε_minus_int).div_const (2 * c k)
    refine (hdiff_int.abs.mul_const (Real.sqrt n)).mono ?_ ?_
    · exact (hdiff_int.aestronglyMeasurable (μ := P)).smul hξ_meas.aestronglyMeasurable
    · filter_upwards [hξ_sign] with ω hω
      dsimp only [noiseVec]; rw [norm_smul, norm_toLp_signVectors hω, Real.norm_eq_abs]
      exact Real.le_norm_self _
  have hce_sig : P[sigVec | ℱ k] =ᵐ[P] fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) := by
    have hind := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) hx_meas.measurable hξ_ofLp_meas hξ_indep hsig_meas hsig_int
    filter_upwards [hind] with ω hω
    change P[fun ω' ↦ Function.uncurry sigX (xHat k ω', (ξ k ω').ofLp) | ℱ k] ω =
      spsaDetGradAvg f (c k) (xHat k ω)
    rw [hω, hξ_law, integral_rademacherSignVecMeasure, spsaDetGradAvg_def]
    rfl
  have hce_noise : P[noiseVec | ℱ k] =ᵐ[P] 0 := by
    let ℋ := ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance
    have hℋ_le : ℋ ≤ mΩ := sup_le (ℱ.le k) hξ_ofLp_meas.comap_le
    have hξ_measℋ : Measurable[ℋ] (ξ k) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_iff_comap_le.mpr le_sup_right)
    have hscal_measℋ : Measurable[ℋ] (fun ω ↦ (2 * c k)⁻¹ • ξ k ω) :=
      hξ_measℋ.const_smul (2 * c k)⁻¹
    have hnoise_eq : noiseVec = (εPlus k - εMinus k) • (fun ω ↦ (2 * c k)⁻¹ • ξ k ω) := by
      funext ω; dsimp only [noiseVec, Pi.smul_apply, Pi.sub_apply]
      rw [div_eq_mul_inv, mul_smul]; rfl
    have hp := condExp_smul_of_aestronglyMeasurable_right (m := ℋ) (μ := P)
      (hε_plus_int.sub hε_minus_int) (hnoise_eq ▸ hnoise_int) hscal_measℋ.aestronglyMeasurable
    have hℋ_zero : P[noiseVec | ℋ] =ᵐ[P] 0 := by
      rw [hnoise_eq]
      filter_upwards [hp, hε_cond] with ω hω1 hω2
      rw [hω1]
      change P[fun ω' ↦ εPlus k ω' - εMinus k ω' | ℋ] ω • ((2 * c k)⁻¹ • ξ k ω) = 0
      rw [hω2]; simp
    exact (condExp_condExp_of_le (μ := P) (le_sup_left : ℱ k ≤ ℋ) hℋ_le
      (f := noiseVec)).symm.trans
        ((condExp_congr_ae hℋ_zero).trans (EventuallyEq.of_eq condExp_zero))
  have hce_add := condExp_add hsig_int hnoise_int (ℱ k)
  filter_upwards [condExp_congr_ae hsplit_ae, hce_add, hce_sig, hce_noise] with ω h1 h2 h3 h4
  rw [h1, h2]
  change P[sigVec | ℱ k] ω + P[noiseVec | ℱ k] ω = _
  rw [h3, h4, Pi.zero_apply, add_zero]

/-- **Equivalence between `| x̂_k` and `| ℱ_k` conditioning** (L287–288 & L295):
`E[spsa1ADir ĝ_k ξ̂_k | ℱ_k] = E[spsa1ADir ĝ_k ξ̂_k | x̂_k] = spsaDetGradAvg f (c k) (x̂_k)`
a.s. -/
theorem condExp_dir_given_xHat_eq_detGradAvg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ} (k : ℕ)
    (hx_meas : StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : Measurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξ_meas : Measurable (ξ k))
    (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hf_plus_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hf_minus_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hε_plus_int : Integrable (εPlus k) P) (hε_minus_int : Integrable (εMinus k) P)
    (hε_cond : P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) | ℱ k] =ᵐ[P]
      (fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω)) ∧
    P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) |
        MeasurableSpace.comap (xHat k) inferInstance] =ᵐ[P]
      (fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω)) := by
  have hξ_sign := ae_mem_signVectors_of_map_eq hξ_meas hξ_law
  have hg_form : ∀ᵐ ω ∂P, ∃ s : ℝ, gHat k ω = s • ξ k ω :=
    hξ_sign.mono fun ω hω ↦ ⟨_, by
      rw [hg_eq ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hω)]⟩
  have hℱ : P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) | ℱ k] =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) :=
    (condExp_dir_given_filtration k hg_meas hg_int hξHat_meas hξ_sign hg_form hξHat_supp
      hξHat_cond).trans (condExp_gHat_given_filtration_eq_detGradAvg hf_meas k hx_meas hξ_meas
        hξ_indep hξ_law hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq)
  have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ ℱ k := hx_meas.measurable.comap_le
  have hdet_meas : StronglyMeasurable[MeasurableSpace.comap (xHat k) inferInstance]
      (fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω)) := by
    have hdet_raw : Measurable (spsaDetGradAvg f (c k)) := by
      refine Measurable.const_smul
        (Finset.measurable_sum (M := EuclideanSpace ℝ (Fin n)) (signVectors n) fun d _ ↦ ?_)
        ((2 ^ n : ℝ)⁻¹)
      refine Measurable.smul_const ?_ _
      exact ((hf_meas.comp ((measurable_id (α := EuclideanSpace ℝ (Fin n))).add
          (measurable_const (a := c k • WithLp.toLp 2 d)))).sub
        (hf_meas.comp ((measurable_id (α := EuclideanSpace ℝ (Fin n))).sub
          (measurable_const (a := c k • WithLp.toLp 2 d))))).div_const _
    exact (hdet_raw.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hdet_int : Integrable (fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω)) P :=
    integrable_condExp.congr hℱ
  have hx : P[fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω) |
        MeasurableSpace.comap (xHat k) inferInstance] =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) := by
    have htower := condExp_condExp_of_le (μ := P) hmx_le (ℱ.le k)
      (f := fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω))
    have hself := condExp_of_stronglyMeasurable (hmx_le.trans (ℱ.le k)) hdet_meas hdet_int
    exact htower.symm.trans ((condExp_congr_ae hℱ).trans (EventuallyEq.of_eq hself))
  exact ⟨hℱ, hx⟩

/-- Almost-sure deterministic representation of the bias `b_k(x̂_k)`:
`spsaBias f P xHat gHat ξHat k ω = spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω)`
a.s. -/
theorem spsaBias_ae_eq_detGradAvg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ} (k : ℕ)
    (hx_meas : StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : Measurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξ_meas : Measurable (ξ k))
    (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hf_plus_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hf_minus_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hε_plus_int : Integrable (εPlus k) P) (hε_minus_int : Integrable (εMinus k) P)
    (hε_cond : P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    spsaBias f P xHat gHat ξHat k =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω) := by
  have hx := (condExp_dir_given_xHat_eq_detGradAvg hf_meas k hx_meas hg_meas hg_int hξ_meas
    hξ_indep hξ_law hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq
    hξHat_meas hξHat_supp hξHat_cond).2
  filter_upwards [hx] with ω hω
  rw [spsaBias_def, hω]

/-- Measurability and integrability of the gradient estimator `ĝ_k` from integrability of
noisy measurements `f(x̂_k ± c_k ξ_k)` and `ε_k^±`. -/
theorem integrable_spsaGradEst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℕ → ℝ} {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ} {gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : Measurable (gHat k))
    (hξ_sign : ∀ᵐ ω ∂P, (ξ k ω).ofLp ∈ signVectors n)
    (hf_plus_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hf_minus_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hε_plus_int : Integrable (εPlus k) P) (hε_minus_int : Integrable (εMinus k) P)
    (hg_eq : ∀ ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω)) :
    Integrable (gHat k) P := by
  let num : Ω → ℝ := fun ω ↦
    ((f (xHat k ω + c k • ξ k ω) + εPlus k ω) -
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω)) / (2 * c k)
  have hnum_int : Integrable num P :=
    ((hf_plus_int.add hε_plus_int).sub (hf_minus_int.add hε_minus_int)).div_const (2 * c k)
  refine (hnum_int.abs.mul_const (Real.sqrt n)).mono hg_meas.aestronglyMeasurable ?_
  filter_upwards [hξ_sign] with ω hω
  rw [hg_eq ω, spsaGradEst_eq_smul _ _ (c k) (mem_signVectors_iff.mp hω), norm_smul,
    Real.norm_eq_abs, norm_toLp_signVectors hω]
  exact le_abs_self _

/-- Integrability of the normalized SPSA1-A search direction `spsa1ADir (ĝ_k) (ξ̂_k)` given
integrability of `ĝ_k`. -/
theorem integrable_spsa1ADir {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {gHat ξHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (k : ℕ)
    (hg_meas : StronglyMeasurable (gHat k)) (hg_int : Integrable (gHat k) P)
    (hξHat_meas : StronglyMeasurable (ξHat k))
    (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω)) :
    Integrable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) P := by
  have hξHat_int : Integrable (ξHat k) P := integrable_xiHat_of_supp hξHat_meas hξHat_supp
  have hw_meas : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) := by
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    exact ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp
      hg_meas.measurable
  refine (hg_int.add hξHat_int).mono ?_ (ae_of_all P fun ω ↦ ?_)
  · exact hw_meas.aestronglyMeasurable.smul (hg_meas.add hξHat_meas).aestronglyMeasurable
  · rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [spsa1ARhoK_nonneg (gHat k ω)]))

/-- **Martingale-difference property of `spsaNoise`** (`e_k`) with respect to `(ℱ, P)`, as used in
the proof of Proposition 1 (, Eq. `(p2)`). -/
theorem isMartingaleDifference_spsaNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hf_plus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
    (hf_minus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
    (hε_plus_int : ∀ k, Integrable (εPlus k) P)
    (hε_minus_int : ∀ k, Integrable (εMinus k) P)
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0) :
    IsMartingaleDifference (spsaNoise P xHat gHat ξHat) ℱ P := by
  have hg_int : ∀ k, Integrable (gHat k) P := fun k ↦
    integrable_spsaGradEst k ((hg_meas k).mono (ℱ.le (k + 1))).measurable
      (ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k))
      (hf_plus_int k) (hf_minus_int k) (hε_plus_int k) (hε_minus_int k) (hg_eq k)
  have hD_int : ∀ k, Integrable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) P := fun k ↦
    integrable_spsa1ADir k ((hg_meas k).mono (ℱ.le (k + 1))) (hg_int k)
      ((hξHat_meas k).mono (ℱ.le (k + 1))) (hξHat_supp k)
  refine isMartingaleDifference_iff.mpr ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw_meas : Measurable[ℱ (k + 1)] (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp
        (hg_meas k).measurable
    have hD_sm : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) := by
      simp only [spsa1ADir_def]
      exact hw_meas.stronglyMeasurable.smul ((hg_meas k).add (hξHat_meas k))
    have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ ℱ (k + 1) :=
      (hx_meas k).measurable.comap_le.trans (ℱ.mono (Nat.le_succ k))
    exact hD_sm.sub (stronglyMeasurable_condExp.mono hmx_le)
  · exact (hD_int k).sub integrable_condExp
  · have hsub := condExp_sub (hD_int k) (integrable_condExp :
      Integrable (P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
        MeasurableSpace.comap (xHat k) inferInstance]) P) (ℱ k)
    have hmx_le : MeasurableSpace.comap (xHat k) inferInstance ≤ ℱ k :=
      (hx_meas k).measurable.comap_le
    have hself := condExp_of_stronglyMeasurable (ℱ.le k)
      (stronglyMeasurable_condExp.mono hmx_le) (integrable_condExp :
      Integrable (P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') |
        MeasurableSpace.comap (xHat k) inferInstance]) P)
    have hpair := condExp_dir_given_xHat_eq_detGradAvg hf_meas k (hx_meas k)
      ((hg_meas k).mono (ℱ.le (k + 1))).measurable (hg_int k) (hξ_meas k)
      (hξ_indep k) (hξ_law k) (hf_plus_int k) (hf_minus_int k) (hε_plus_int k)
      (hε_minus_int k) (hε_cond k) (hg_eq k) ((hξHat_meas k).mono (ℱ.le (k + 1)))
      (hξHat_supp k) (hξHat_cond k)
    filter_upwards [hsub, hpair.1, hpair.2] with ω h1 h2 h3
    change P[(fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω')) -
      P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
        MeasurableSpace.comap (xHat k) inferInstance] | ℱ k] ω = 0
    rw [h1]
    change P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') | ℱ k] ω -
      P[P[fun ω'' ↦ spsa1ADir (gHat k ω'') (ξHat k ω'') |
        MeasurableSpace.comap (xHat k) inferInstance] | ℱ k] ω = 0
    rw [hself, h2, h3, sub_self]

end Papers.arxiv_2203_03075
