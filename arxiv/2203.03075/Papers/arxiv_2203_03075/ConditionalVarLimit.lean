/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

public import Papers.arxiv_2203_03075.AsymptoticNormalityPrep

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Equicontinuous Conditional Noise Variance and Raw SPSA Noise Covariance Limit

Formalization of the equicontinuous conditional-variance hypothesis (, L346–347)
and the conditional expectation limit for `(ε_k^+ - ε_k^-)² (ξ_k i)⁻¹ (ξ_k j)⁻¹` and deterministic
finite-difference increments `f(x̂_k + c_k ξ_k) - f(x̂_k - c_k ξ_k)` (Appendix D, L675–709) of
Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration* (`arXiv:2203.03075v1`).

## Main declarations

* `Papers.arxiv_2203_03075.HasEquicontinuousSpsaCondVar`: equicontinuity at `0` and continuity
  on a compact connected set containing `c_k ξ_k` a.s. for `E[(ε⁺ - ε⁻)² | ℱ_k, c_k ξ_k = η]`.
* `Papers.arxiv_2203_03075.condExp_deltaEps_sq_mul_inv_xi_tendsto`: almost-sure limit
  `P[(ε_k^+ - ε_k^-)² (ξ_k i)⁻¹ (ξ_k j)⁻¹ | ℱ_k] → if i = j then σ² else 0`.
* `Papers.arxiv_2203_03075.condExp_deltaF_abs_and_sq_tendsto_zero`: almost-sure vanishing of
  conditional `L¹` and `L²` function increments `|f(x̂_k + c_k ξ_k) - f(x̂_k - c_k ξ_k)|`.

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L345–352) and Appendix D (, L675–709).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-! ### 1. Equicontinuous Conditional Variance Hypothesis -/

/-- **Equicontinuous conditional variance assumption (, L346–347)**: there exist
regular conditional versions `v k ω η` of `E[(ε_k^+ - ε_k^-)² | ℱ_k, c_k ξ_k = η]` and a compact
connected set `S` eventually containing `c_k ξ_k` a.s. such that almost surely, for sufficiently
large `k`, `v k ω` is continuous on `S` and equicontinuous at `η = 0` on `S`. -/
@[expose] def HasEquicontinuousSpsaCondVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) {n : ℕ}
    (c : ℕ → ℝ) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (εPlus εMinus : ℕ → Ω → ℝ) : Prop :=
  ∃ (v : ℕ → Ω → EuclideanSpace ℝ (Fin n) → ℝ) (S : Set (EuclideanSpace ℝ (Fin n))),
    IsCompact S ∧ IsConnected S ∧ (∀ᶠ k in atTop, ∀ᵐ ω ∂P, c k • ξ k ω ∈ S) ∧
      (∀ k η, StronglyMeasurable[ℱ k] (fun ω ↦ v k ω η)) ∧
      (∀ k, P[fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 |
          ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P]
        fun ω ↦ v k ω (c k • ξ k ω)) ∧
      ∀ᵐ ω ∂P, ∃ K : ℕ, (∀ k ≥ K, ContinuousOn (v k ω) S) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ k ≥ K, ∀ η ∈ S, dist η 0 < δ → |v k ω η - v k ω 0| < ε

/-- Characterization of `HasEquicontinuousSpsaCondVar`. -/
@[simp] lemma hasEquicontinuousSpsaCondVar_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {c : ℕ → ℝ} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ} :
    HasEquicontinuousSpsaCondVar P ℱ c ξ εPlus εMinus ↔
      ∃ (v : ℕ → Ω → EuclideanSpace ℝ (Fin n) → ℝ) (S : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact S ∧ IsConnected S ∧ (∀ᶠ k in atTop, ∀ᵐ ω ∂P, c k • ξ k ω ∈ S) ∧
          (∀ k η, StronglyMeasurable[ℱ k] (fun ω ↦ v k ω η)) ∧
          (∀ k, P[fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 |
              ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P]
            fun ω ↦ v k ω (c k • ξ k ω)) ∧
          ∀ᵐ ω ∂P, ∃ K : ℕ, (∀ k ≥ K, ContinuousOn (v k ω) S) ∧
            ∀ ε > 0, ∃ δ > 0, ∀ k ≥ K, ∀ η ∈ S, dist η 0 < δ → |v k ω η - v k ω 0| < ε :=
  Iff.rfl

/-! ### 2. Raw Noise Conditional Variance Orthogonalization Over `signVectors` -/

private lemma condExp_finset_sum_real {Ω ι : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (S : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ d ∈ S, Integrable (g d) P) :
    Integrable (fun ω ↦ ∑ d ∈ S, g d ω) P ∧
      P[fun ω ↦ ∑ d ∈ S, g d ω | m] =ᵐ[P] fun ω ↦ ∑ d ∈ S, P[g d | m] ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero _ _ P, EventuallyEq.of_eq condExp_zero⟩
  | insert a s ha ih =>
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hs := ih fun d hd ↦ hg d (Finset.mem_insert_of_mem hd)
    simp_rw [Finset.sum_insert ha]
    refine ⟨ha_int.add hs.1, ?_⟩
    have hadd := condExp_add ha_int hs.1 m
    filter_upwards [hadd, hs.2] with ω h1 h2
    change P[g a + (fun ω' ↦ ∑ d ∈ s, g d ω') | m] ω = _
    rw [h1]
    change P[g a | m] ω + P[fun ω' ↦ ∑ d ∈ s, g d ω' | m] ω = _
    rw [h2]

private lemma rademacher_preimage_eq_inv_two_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ_meas : Measurable ξ)
    (hξ_law : P.map (fun ω ↦ (ξ ω).ofLp) = rademacherSignVecMeasure n)
    {d : Fin n → ℝ} (hd : d ∈ signVectors n) :
    P {ω | (ξ ω).ofLp = d} = (2 ^ n : ℝ≥0∞)⁻¹ := by
  have hξ_ofLp_m : Measurable (fun ω ↦ (ξ ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp hξ_meas
  rw [show {ω | (ξ ω).ofLp = d} = (fun ω ↦ (ξ ω).ofLp) ⁻¹' {d} from rfl,
    ← Measure.map_apply hξ_ofLp_m (MeasurableSet.singleton d), hξ_law,
    rademacherSignVecMeasure_def, Measure.pi_singleton]
  have hfac : ∀ i : Fin n,
      TauCeti.Probability.rademacherMeasure {d i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    rcases mem_signVectors_iff.mp hd i with h | h <;>
      simp [TauCeti.Probability.rademacherMeasure_singleton, h]
  simp [hfac, ENNReal.inv_pow]

private lemma integrable_condVar_eval_signVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {c : ℕ → ℝ} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n) → ℝ} (k : ℕ)
    (hξ_meas : Measurable (ξ k))
    (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hv_meas : ∀ η, StronglyMeasurable[ℱ k] (fun ω ↦ v k ω η))
    (hv_int : Integrable (fun ω ↦ v k ω (c k • ξ k ω)) P)
    {d : Fin n → ℝ} (hd : d ∈ signVectors n) :
    Integrable (fun ω ↦ v k ω (c k • WithLp.toLp 2 d)) P := by
  have hξ_ofLp_m : Measurable[mΩ] (fun ω ↦ (ξ k ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp hξ_meas
  have hmξ_le : MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance ≤ mΩ :=
    hξ_ofLp_m.comap_le
  have hξ_mξ : Measurable[MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
      (fun ω ↦ (ξ k ω).ofLp) :=
    measurable_iff_comap_le.mpr le_rfl
  let ind : Ω → ℝ≥0∞ := fun ω ↦ if (ξ k ω).ofLp = d then 1 else 0
  have hind_set : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
      {ω | (ξ k ω).ofLp = d} :=
    measurableSet_eq_fun hξ_mξ measurable_const
  have hind_meas : Measurable[MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] ind :=
    Measurable.ite hind_set measurable_const measurable_const
  let g_norm : Ω → ℝ≥0∞ := fun ω ↦ ‖v k ω (c k • WithLp.toLp 2 d)‖ₑ
  have hg_sm : StronglyMeasurable[ℱ k] (fun ω ↦ v k ω (c k • WithLp.toLp 2 d)) :=
    hv_meas (c k • WithLp.toLp 2 d)
  have hg_norm_meas : Measurable[ℱ k] g_norm :=
    continuous_eNorm.measurable.comp hg_sm.measurable
  have hmul :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hmξ_le (ℱ.le k) hξ_indep hind_meas hg_norm_meas
  have hprod_lt_top : ∫⁻ ω, ind ω * g_norm ω ∂P < ⊤ := by
    have hle : ∀ ω, ind ω * g_norm ω ≤ ‖v k ω (c k • ξ k ω)‖ₑ := fun ω ↦ by
      dsimp only [ind, g_norm]
      by_cases hω : (ξ k ω).ofLp = d
      · have hξeq : (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) = ξ k ω :=
          WithLp.ofLp_injective 2 hω.symm
        rw [ite_eq_left hω, one_mul, hξeq]
      · rw [ite_eq_right hω, zero_mul]; exact bot_le
    exact (lintegral_mono hle).trans_lt hv_int.hasFiniteIntegral
  have hind_eq : ∫⁻ ω, ind ω ∂P = (2 ^ n : ℝ≥0∞)⁻¹ := by
    have hind_fn : ind = {ω | (ξ k ω).ofLp = d}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext ω; by_cases h : (ξ k ω).ofLp = d <;> simp [ind, Set.indicator, h]
    rw [hind_fn, lintegral_indicator (hmξ_le _ hind_set), lintegral_const,
      Measure.restrict_apply_univ,
      rademacher_preimage_eq_inv_two_pow hξ_meas hξ_law hd, one_mul]
  have hind_ne0 : ∫⁻ ω, ind ω ∂P ≠ 0 := by
    rw [hind_eq]
    exact ENNReal.inv_ne_zero.mpr (by simp)
  have hg_lt_top : ∫⁻ ω, g_norm ω ∂P < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [hmul, htop, ENNReal.mul_top hind_ne0] at hprod_lt_top
    exact lt_irrefl ⊤ hprod_lt_top
  exact ⟨(hg_sm.mono (ℱ.le k)).aestronglyMeasurable, hg_lt_top⟩

private lemma condExp_deltaEps_sq_mul_inv_xi_proj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {c : ℕ → ℝ} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n) → ℝ} (k : ℕ) (i j : Fin n)
    (hξ_meas : Measurable (ξ k))
    (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hΔε_sq_int : Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2) P)
    (hv_meas : ∀ η, StronglyMeasurable[ℱ k] (fun ω ↦ v k ω η))
    (h_ce_v : P[fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P]
      fun ω ↦ v k ω (c k • ξ k ω)) :
    P[fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹) | ℱ k] =ᵐ[P]
      fun ω ↦ (2 ^ n : ℝ)⁻¹ * ∑ d ∈ signVectors n,
        (d i * d j) * v k ω (c k • WithLp.toLp 2 d) := by
  have hξ_ofLp_m : Measurable (fun ω ↦ (ξ k ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp hξ_meas
  have hmξ_le : MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance ≤ mΩ :=
    hξ_ofLp_m.comap_le
  have h𝒢_le : ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance ≤ mΩ :=
    sup_le (ℱ.le k) hmξ_le
  have hv_int : Integrable (fun ω ↦ v k ω (c k • ξ k ω)) P :=
    integrable_condExp.congr h_ce_v
  have hξ_sign := ae_mem_signVectors_of_map_eq hξ_meas hξ_law
  have hinv_ae : (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω i)⁻¹ * (ξ k ω j)⁻¹)) =ᵐ[P]
      fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω).ofLp i * (ξ k ω).ofLp j) := by
    filter_upwards [hξ_sign] with ω hω
    have hxi : (ξ k ω i)⁻¹ = (ξ k ω).ofLp i := by
      rcases mem_signVectors_iff.mp hω i with h | h <;> simp [h]
    have hxj : (ξ k ω j)⁻¹ = (ξ k ω).ofLp j := by
      rcases mem_signVectors_iff.mp hω j with h | h <;> simp [h]
    rw [hxi, hxj]
  have hofLp_𝒢 : Measurable[ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
      (fun ω ↦ (ξ k ω).ofLp) :=
    measurable_iff_comap_le.mpr le_sup_right
  have hcoord_𝒢 : ∀ l : Fin n,
      Measurable[ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
        (fun ω ↦ (ξ k ω).ofLp l) := fun l ↦
    (continuous_apply l : Continuous (fun v : Fin n → ℝ ↦ v l)).measurable.comp hofLp_𝒢
  have hprod_meas : Measurable[ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
      (fun ω ↦ (ξ k ω).ofLp i * (ξ k ω).ofLp j) :=
    (hcoord_𝒢 i).mul (hcoord_𝒢 j)
  have hprod_int : Integrable
      (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω).ofLp i * (ξ k ω).ofLp j)) P := by
    refine hΔε_sq_int.mono ?_ ?_
    · exact hΔε_sq_int.aestronglyMeasurable.mul
        (hprod_meas.mono h𝒢_le le_rfl).aestronglyMeasurable
    · filter_upwards [hξ_sign] with ω hω
      have hi : |(ξ k ω).ofLp i| = 1 := by
        rcases mem_signVectors_iff.mp hω i with h | h <;> simp [h]
      have hj : |(ξ k ω).ofLp j| = 1 := by
        rcases mem_signVectors_iff.mp hω j with h | h <;> simp [h]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hi, hj, mul_one, mul_one,
        abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hpull𝒢 : P[fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 *
        ((ξ k ω).ofLp i * (ξ k ω).ofLp j) |
        ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P]
      fun ω ↦ v k ω (c k • ξ k ω) * ((ξ k ω).ofLp i * (ξ k ω).ofLp j) := by
    have hp := condExp_smul_of_aestronglyMeasurable_right
      (m := ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (μ := P)
      hΔε_sq_int hprod_int hprod_meas.aestronglyMeasurable
    filter_upwards [hp, h_ce_v] with ω hω1 hω2
    change P[(fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2) •
      (fun ω' ↦ (ξ k ω').ofLp i * (ξ k ω').ofLp j) |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] ω = _
    rw [hω1]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    change P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] ω *
      ((ξ k ω).ofLp i * (ξ k ω).ofLp j) = _
    rw [hω2]
  have hdecomp_ae : (fun ω ↦ v k ω (c k • ξ k ω) * ((ξ k ω).ofLp i * (ξ k ω).ofLp j)) =ᵐ[P]
      fun ω ↦ ∑ d ∈ signVectors n,
        (if (ξ k ω).ofLp = d then (1 : ℝ) else 0) *
          ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) := by
    filter_upwards [hξ_sign] with ω hω
    symm
    refine (Finset.sum_eq_single (ξ k ω).ofLp
      (fun d _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd hω hnot)).trans ?_
    have hξeq : (WithLp.toLp 2 (ξ k ω).ofLp : EuclideanSpace ℝ (Fin n)) = ξ k ω := rfl
    simp only [↓reduceIte, one_mul, hξeq]; ring
  have hterm_int : ∀ d ∈ signVectors n,
      Integrable (fun ω ↦ (if (ξ k ω).ofLp = d then (1 : ℝ) else 0) *
        ((d i * d j) * v k ω (c k • WithLp.toLp 2 d))) P := fun d hd ↦ by
    have hvd := (integrable_condVar_eval_signVec k hξ_meas hξ_indep hξ_law
      hv_meas hv_int hd).const_mul (d i * d j)
    refine hvd.mono ?_ (ae_of_all P fun ω ↦ ?_)
    · have hind_m : Measurable (fun ω ↦ if (ξ k ω).ofLp = d then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_eq_fun hξ_ofLp_m measurable_const)
          measurable_const measurable_const
      exact hind_m.aestronglyMeasurable.mul hvd.aestronglyMeasurable
    · by_cases hω : (ξ k ω).ofLp = d
      · simp only [hω, ↓reduceIte, one_mul, le_refl]
      · simp only [hω, ↓reduceIte, zero_mul, norm_zero, norm_nonneg]
  have hsum_ce := (condExp_finset_sum_real (m := ℱ k) (signVectors n) hterm_int).2
  have hpull_each : ∀ d ∈ signVectors n,
      P[fun ω ↦ (if (ξ k ω).ofLp = d then (1 : ℝ) else 0) *
          ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) | ℱ k] =ᵐ[P]
        fun ω ↦ (2 ^ n : ℝ)⁻¹ * ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) := fun d hd ↦ by
    have hind_mξ : Measurable[MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance]
        (fun ω ↦ if (ξ k ω).ofLp = d then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (measurable_iff_comap_le.mpr le_rfl) measurable_const)
        measurable_const measurable_const
    have hind_int : Integrable (fun ω ↦ if (ξ k ω).ofLp = d then (1 : ℝ) else 0) P :=
      Integrable.of_bound (hind_mξ.mono hmξ_le le_rfl).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    have hv_sm : StronglyMeasurable[ℱ k]
        (fun ω ↦ (d i * d j) * v k ω (c k • WithLp.toLp 2 d)) :=
      (hv_meas (c k • WithLp.toLp 2 d)).const_mul (d i * d j)
    have hp := condExp_smul_of_aestronglyMeasurable_right (m := ℱ k) (μ := P)
      hind_int (hterm_int d hd) hv_sm.aestronglyMeasurable
    have hind_ce := condExp_indep_eq hmξ_le (ℱ.le k) hind_mξ.stronglyMeasurable hξ_indep
    have hind_exp : P[fun ω ↦ if (ξ k ω).ofLp = d then (1 : ℝ) else 0] = (2 ^ n : ℝ)⁻¹ := by
      have hind_fn : (fun ω ↦ if (ξ k ω).ofLp = d then (1 : ℝ) else 0) =
          {ω | (ξ k ω).ofLp = d}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω; by_cases h : (ξ k ω).ofLp = d <;> simp [Set.indicator, h]
      rw [hind_fn, integral_indicator (hmξ_le _ (measurableSet_eq_fun
          (measurable_iff_comap_le.mpr le_rfl) measurable_const)),
        setIntegral_const, Measure.real,
        rademacher_preimage_eq_inv_two_pow hξ_meas hξ_law hd,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, mul_one]
    filter_upwards [hp, hind_ce] with ω h1 h2
    change P[(fun ω' ↦ if (ξ k ω').ofLp = d then (1 : ℝ) else 0) •
      (fun ω' ↦ (d i * d j) * v k ω' (c k • WithLp.toLp 2 d)) | ℱ k] ω = _
    rw [h1]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    change P[fun ω' ↦ if (ξ k ω').ofLp = d then (1 : ℝ) else 0 | ℱ k] ω *
      ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) = _
    rw [h2, hind_exp]
  have hall_pull : ∀ᵐ ω ∂P, ∀ d ∈ signVectors n,
      P[fun ω' ↦ (if (ξ k ω').ofLp = d then (1 : ℝ) else 0) *
          ((d i * d j) * v k ω' (c k • WithLp.toLp 2 d)) | ℱ k] ω =
        (2 ^ n : ℝ)⁻¹ * ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) :=
    (ae_ball_iff (Finset.countable_toSet (signVectors n))).mpr hpull_each
  have htower := (condExp_condExp_of_le (μ := P) (le_sup_left :
      ℱ k ≤ ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) h𝒢_le
    (f := fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2 * ((ξ k ω).ofLp i * (ξ k ω).ofLp j))).symm
  have hstep1 := (condExp_congr_ae hinv_ae).trans htower
  have hstep2 := hstep1.trans (condExp_congr_ae (hpull𝒢.trans hdecomp_ae))
  filter_upwards [hstep2, hsum_ce, hall_pull] with ω h1 h2 h3
  rw [h1, h2]
  calc ∑ d ∈ signVectors n,
        P[fun ω' ↦ (if (ξ k ω').ofLp = d then (1 : ℝ) else 0) *
          ((d i * d j) * v k ω' (c k • WithLp.toLp 2 d)) | ℱ k] ω
      = ∑ d ∈ signVectors n, (2 ^ n : ℝ)⁻¹ * ((d i * d j) * v k ω (c k • WithLp.toLp 2 d)) :=
        Finset.sum_congr rfl fun d hd ↦ h3 d hd
    _ = (2 ^ n : ℝ)⁻¹ * ∑ d ∈ signVectors n, (d i * d j) * v k ω (c k • WithLp.toLp 2 d) := by
        rw [← Finset.mul_sum]

/-- Almost-sure convergence of `P[(ε_k^+ - ε_k^-)² (ξ_k i)⁻¹ (ξ_k j)⁻¹ | ℱ_k]` to
`if i = j then σSq else 0` under `HasEquicontinuousSpsaCondVar`, `E[(ε⁺ - ε⁻)² | ℱ_k] → σSq`,
and `c_k → 0`. -/
theorem condExp_deltaEps_sq_mul_inv_xi_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℕ → ℝ}
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ} {σSq : ℝ}
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hc_zero : Tendsto c atTop (𝓝 0))
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus)
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq))
    (h_condVar : HasEquicontinuousSpsaCondVar P ℱ c ξ εPlus εMinus) :
    ∀ i j : Fin n, ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 * ((ξ k ω' i)⁻¹ * (ξ k ω' j)⁻¹) | ℱ k] ω)
      atTop (𝓝 (if i = j then σSq else 0)) := by
  obtain ⟨_, _, _, _, hbdd⟩ := h_noise
  obtain ⟨v, S, _, _, hS_ev, hv_meas, h_ce_v, hv_eq⟩ := h_condVar
  have hΔε_sq_int : ∀ k, Integrable (fun ω ↦ (εPlus k ω - εMinus k ω) ^ 2) P := fun k ↦ by
    obtain ⟨hεp_sq, hεm_sq, _, _, _⟩ := hbdd k
    refine ((hεp_sq.const_mul 2).add (hεm_sq.const_mul 2)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
    · exact (((hε_plus_meas k).sub (hε_minus_meas k)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (εPlus k ω + εMinus k ω)]
  have hS_d : ∀ᶠ k in atTop, ∀ d ∈ signVectors n, c k • WithLp.toLp 2 d ∈ S := by
    filter_upwards [hS_ev] with k hk d hd
    have hpos : 0 < P {ω | (ξ k ω).ofLp = d} := by
      rw [rademacher_preimage_eq_inv_two_pow (hξ_meas k) (hξ_law k) hd]
      exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (by simp))
    have hne : ({ω | (ξ k ω).ofLp = d} ∩ {ω | c k • ξ k ω ∈ S}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : {ω | (ξ k ω).ofLp = d} ⊆ {ω | c k • ξ k ω ∈ S}ᶜ := fun ω h1 h2 ↦
        Set.eq_empty_iff_forall_notMem.mp hempty ω ⟨h1, h2⟩
      have hle := measure_mono hsub (μ := P)
      rw [show {ω | c k • ξ k ω ∈ S}ᶜ = {ω | c k • ξ k ω ∉ S} from rfl, ae_iff.mp hk] at hle
      exact (lt_of_lt_of_le hpos hle).false
    obtain ⟨ω₀, hω₀⟩ := hne
    have hω1 : (ξ k ω₀).ofLp = d := hω₀.1
    have hω2 : c k • ξ k ω₀ ∈ S := hω₀.2
    have hξ₀ : (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) = ξ k ω₀ :=
      WithLp.ofLp_injective 2 hω1.symm
    rwa [← hξ₀] at hω2
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hcongr_k : ∀ k,
        P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 * ((ξ k ω' i)⁻¹ * (ξ k ω' i)⁻¹) | ℱ k] =ᵐ[P]
          P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] := fun k ↦ by
      refine condExp_congr_ae ?_
      filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)] with ω hω
      have hsq : (ξ k ω i)⁻¹ * (ξ k ω i)⁻¹ = 1 := by
        rcases mem_signVectors_iff.mp hω i with h | h <;> simp [h]
      rw [hsq, mul_one]
    filter_upwards [ae_all_iff.mpr hcongr_k, hσ_lim] with ω hω hlim
    exact hlim.congr fun k ↦ (hω k).symm
  · rw [ite_eq_right hij]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hS_d
    filter_upwards [ae_all_iff.mpr fun k ↦
        condExp_deltaEps_sq_mul_inv_xi_proj k i j (hξ_meas k) (hξ_indep k) (hξ_law k)
          (hΔε_sq_int k) (hv_meas k) (h_ce_v k),
      hv_eq] with ω hω_ce ⟨K₁, _, h_eq⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h_eq ε hε
    have hc_dist : Tendsto (fun k ↦ |c k| * Real.sqrt n) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hc_zero).mul_const (Real.sqrt n)
    filter_upwards [eventually_ge_atTop (max K₀ K₁), hc_dist.eventually (gt_mem_nhds hδ_pos)]
      with k hk hck
    have hk0 : K₀ ≤ k := (le_max_left K₀ K₁).trans hk
    have hk1 : K₁ ≤ k := (le_max_right K₀ K₁).trans hk
    rw [hω_ce k, Real.dist_eq, sub_zero]
    have hzero : ∑ d ∈ signVectors n, (d i * d j) * v k ω 0 = 0 := by
      rw [← Finset.sum_mul, sum_signVectors_mul_eq i j, ite_eq_right hij, zero_mul]
    have hdiff : ∑ d ∈ signVectors n, (d i * d j) * v k ω (c k • WithLp.toLp 2 d) =
        ∑ d ∈ signVectors n, (d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0) := by
      calc ∑ d ∈ signVectors n, (d i * d j) * v k ω (c k • WithLp.toLp 2 d)
          = ∑ d ∈ signVectors n, (d i * d j) * v k ω (c k • WithLp.toLp 2 d) -
              ∑ d ∈ signVectors n, (d i * d j) * v k ω 0 := by rw [hzero, sub_zero]
        _ = ∑ d ∈ signVectors n, (d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)]
    have hsum_lt : |∑ d ∈ signVectors n,
        (d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0)| < (2 ^ n : ℝ) * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have hterm_lt : ∀ d ∈ signVectors n,
          |(d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0)| < ε := fun d hd ↦ by
        have hd_abs : |d i * d j| = 1 := by
          rcases mem_signVectors_iff.mp hd i with hi | hi <;>
            rcases mem_signVectors_iff.mp hd j with hj | hj <;>
            simp [hi, hj]
        have hdist_d : dist (c k • WithLp.toLp 2 d) 0 < δ := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, norm_toLp_signVectors hd]
          exact hck
        rw [abs_mul, hd_abs, one_mul]
        exact hδ k hk1 (c k • WithLp.toLp 2 d) (hK₀ k hk0 d hd) hdist_d
      calc ∑ d ∈ signVectors n, |(d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0)|
          < ∑ _d ∈ signVectors n, ε :=
            Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ 1, mem_signVectors_iff.mpr fun _ ↦ Or.inl rfl⟩
              hterm_lt
        _ = (2 ^ n : ℝ) * ε := by
            rw [Finset.sum_const, card_signVectors, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (2 ^ n : ℝ)⁻¹ * |∑ d ∈ signVectors n,
          (d i * d j) * (v k ω (c k • WithLp.toLp 2 d) - v k ω 0)|
        < (2 ^ n : ℝ)⁻¹ * ((2 ^ n : ℝ) * ε) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ε := inv_mul_cancel_left₀ h2n_pos.ne' ε

/-! ### 3. Conditional Function-Difference Limits -/

private lemma condExp_deltaF_transform_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} (hc_zero : Tendsto c atTop (𝓝 0))
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar))
    (hf_cont : ContinuousAt f xStar)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hψ_int : ∀ k, Integrable
      (fun ω ↦ ψ (f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ ψ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) | ℱ k] ω)
      atTop (𝓝 0) := by
  have hce : ∀ k, P[fun ω' ↦
        ψ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) | ℱ k] =ᵐ[P]
      fun ω ↦ (2 ^ n : ℝ)⁻¹ * ∑ d ∈ signVectors n,
        ψ (f (xHat k ω + c k • WithLp.toLp 2 d) - f (xHat k ω - c k • WithLp.toLp 2 d)) := by
    intro k
    let φ : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ := fun p ↦
      ψ (f (p.1 + c k • WithLp.toLp 2 p.2) - f (p.1 - c k • WithLp.toLp 2 p.2))
    have hφ_sm : StronglyMeasurable φ := by
      refine Measurable.stronglyMeasurable ?_
      have htoLp : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
          c k • WithLp.toLp 2 p.2) :=
        (((PiLp.continuous_toLp 2 _).measurable).comp measurable_snd).const_smul (c k)
      exact hψ_cont.measurable.comp
        ((hf_meas.comp (measurable_fst.add htoLp)).sub (hf_meas.comp (measurable_fst.sub htoLp)))
    have hξ_ofLp_m : Measurable (fun ω ↦ (ξ k ω).ofLp) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (hξ_meas k)
    have hind := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le k) (hx_meas k).measurable hξ_ofLp_m (hξ_indep k) hφ_sm (hψ_int k)
    filter_upwards [hind] with ω hω
    change P[fun ω' ↦ φ (xHat k ω', (ξ k ω').ofLp) | ℱ k] ω = _
    rw [hω, hξ_law k, integral_rademacherSignVecMeasure, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hce, hx_conv] with ω hω hxω
  have hterm : ∀ d ∈ signVectors n, Tendsto (fun k ↦
      ψ (f (xHat k ω + c k • WithLp.toLp 2 d) - f (xHat k ω - c k • WithLp.toLp 2 d)))
      atTop (𝓝 0) := fun d _ ↦ by
    have hp : Tendsto (fun k ↦ f (xHat k ω + c k • WithLp.toLp 2 d)) atTop (𝓝 (f xStar)) :=
      hf_cont.tendsto.comp (by
        simpa only [zero_smul, add_zero] using hxω.add (hc_zero.smul_const (WithLp.toLp 2 d)))
    have hm : Tendsto (fun k ↦ f (xHat k ω - c k • WithLp.toLp 2 d)) atTop (𝓝 (f xStar)) :=
      hf_cont.tendsto.comp (by
        simpa only [zero_smul, sub_zero] using hxω.sub (hc_zero.smul_const (WithLp.toLp 2 d)))
    have hsub : Tendsto (fun k ↦
        f (xHat k ω + c k • WithLp.toLp 2 d) - f (xHat k ω - c k • WithLp.toLp 2 d))
        atTop (𝓝 0) := by
      simpa only [sub_self] using hp.sub hm
    have hcomp : Tendsto (fun k ↦
        ψ (f (xHat k ω + c k • WithLp.toLp 2 d) - f (xHat k ω - c k • WithLp.toLp 2 d)))
        atTop (𝓝 (ψ 0)) := (hψ_cont.tendsto 0).comp hsub
    simpa only [hψ0] using hcomp
  have hsum : Tendsto (fun k ↦ (2 ^ n : ℝ)⁻¹ * ∑ d ∈ signVectors n,
      ψ (f (xHat k ω + c k • WithLp.toLp 2 d) - f (xHat k ω - c k • WithLp.toLp 2 d)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero, mul_zero] using
      (tendsto_finsetSum (signVectors n) hterm).const_mul (2 ^ n : ℝ)⁻¹
  exact hsum.congr fun k ↦ (hω k).symm

/-- Almost-sure convergence of `P[|Δf_k| | ℱ_k]` and `P[(Δf_k)² | ℱ_k]` to `0` for
`Δf_k = f(x̂_k + c_k ξ_k) - f(x̂_k - c_k ξ_k)`. -/
theorem condExp_deltaF_abs_and_sq_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} (hc_zero : Tendsto c atTop (𝓝 0))
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hf_sq_int : ∀ k,
      Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P ∧
      Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P)
    (hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar))
    (hf_cont : ContinuousAt f xStar) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ |f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')| | ℱ k] ω)
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (f (xHat k ω' + c k • ξ k ω') - f (xHat k ω' - c k • ξ k ω')) ^ 2 | ℱ k] ω)
      atTop (𝓝 0)) := by
  have hΔf_L2 : ∀ k, MemLp (fun ω ↦
      f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)) 2 P := fun k ↦ by
    have hfp_m : Measurable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) :=
      hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add ((hξ_meas k).const_smul (c k)))
    have hfm_m : Measurable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) :=
      hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub ((hξ_meas k).const_smul (c k)))
    exact ((memLp_two_iff_integrable_sq hfp_m.aestronglyMeasurable).mpr (hf_sq_int k).1).sub
      ((memLp_two_iff_integrable_sq hfm_m.aestronglyMeasurable).mpr (hf_sq_int k).2)
  have habs := condExp_deltaF_transform_tendsto_zero hf_meas hc_zero hx_meas hξ_meas hξ_indep
    hξ_law hx_conv hf_cont continuous_abs abs_zero fun k ↦ ((hΔf_L2 k).integrable one_le_two).norm
  have hsq := condExp_deltaF_transform_tendsto_zero hf_meas hc_zero hx_meas hξ_meas hξ_indep
    hξ_law hx_conv hf_cont (continuous_pow 2) (by norm_num) fun k ↦
      (memLp_two_iff_integrable_sq (hΔf_L2 k).aestronglyMeasurable).mp (hΔf_L2 k)
  exact ⟨habs, hsq⟩

end Papers.arxiv_2203_03075
