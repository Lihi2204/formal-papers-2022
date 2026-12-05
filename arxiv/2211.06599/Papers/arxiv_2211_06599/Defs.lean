module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ergodic Averages, $L^1$ Convergence Rate, and Birkhoff Preliminaries

This module defines the paper's notation for time averages
$$f_N(T, x) := \frac{1}{N} \sum_{i=1}^N T^i f(x),$$
the $L^1$ deviation $\|f_N - a\|_{L^1}$, and positive rate sequences $\psi(N) \to +0$, and proves
pointwise Birkhoff convergence, convergence in measure on measurable subsets, and finite-horizon
stability under small-measure perturbations of `T`.

## Main declarations

- `Papers.«arxiv-2211.06599».ergodicAverage`: `f_N(T, x) = (1 / N) ∑_{i=1}^N f(T^[i] x)`.
- `Papers.«arxiv-2211.06599».ergodicAverageL1Error`: `∫ x, |ergodicAverage T f N x - a| ∂μ`.
- `Papers.«arxiv-2211.06599».IsPositiveNullSeq`: positive sequence tending to `0` (`ψ(N) → +0`).
- `Papers.«arxiv-2211.06599».ae_tendsto_ergodicAverage_indicator`: Birkhoff's pointwise ergodic
  theorem for `ergodicAverage` of an indicator.
- `Papers.«arxiv-2211.06599».tendsto_measure_ergodicAverage_indicator`: convergence in measure on
  any measurable subset `U`.
- `Papers.«arxiv-2211.06599».ergodicAverage_eq_of_iterates_notMem`: invariance of `f_N` outside the
  preimage orbit tube of the perturbation locus.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2211_06599

/-! ### 1. Ergodic Averages and Rate Sequences -/

section CoreDefs

/-- The `N`-th ergodic time average `f_N(T, x) := (1 / N) * ∑_{i=1}^N f(T^[i] x)` from Section 1
of `arXiv:2211.06599` (lines 54–57). -/
noncomputable def ergodicAverage {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x)

lemma ergodicAverage_def {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    ergodicAverage T f N x = (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) :=
  rfl

@[simp] lemma ergodicAverage_apply {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    ergodicAverage T f N x = (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) :=
  rfl

lemma ergodicAverage_zero {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    ergodicAverage T f 0 x = 0 := by
  simp [ergodicAverage]

/-- The $L^1$ norm `‖f_N - a‖_{L^1} = ∫ x, |f_N(T, x) - a| dμ` appearing in Theorem 1. -/
noncomputable def ergodicAverageL1Error {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → X) (f : X → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∫ x, |ergodicAverage T f N x - a| ∂μ

lemma ergodicAverageL1Error_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → X) (f : X → ℝ) (a : ℝ) (N : ℕ) :
    ergodicAverageL1Error μ T f a N = ∫ x, |ergodicAverage T f N x - a| ∂μ :=
  rfl

@[simp] lemma ergodicAverageL1Error_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → X) (f : X → ℝ) (a : ℝ) (N : ℕ) :
    ergodicAverageL1Error μ T f a N = ∫ x, |ergodicAverage T f N x - a| ∂μ :=
  rfl

/-- A positive rate sequence `ψ : ℕ → ℝ` converging to `+0` (`ψ(N) → +0`). -/
def IsPositiveNullSeq (ψ : ℕ → ℝ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → 0 < ψ N) ∧ Tendsto ψ atTop (𝓝 0)

lemma isPositiveNullSeq_def (ψ : ℕ → ℝ) :
    IsPositiveNullSeq ψ ↔ (∀ N : ℕ, 1 ≤ N → 0 < ψ N) ∧ Tendsto ψ atTop (𝓝 0) :=
  Iff.rfl

@[simp] lemma isPositiveNullSeq_iff {ψ : ℕ → ℝ} :
    IsPositiveNullSeq ψ ↔ (∀ N : ℕ, 1 ≤ N → 0 < ψ N) ∧ Tendsto ψ atTop (𝓝 0) :=
  Iff.rfl

end CoreDefs

/-! ### 2. Comparison with `birkhoffAverage` and Indicator Bounds -/

section BirkhoffBridge

/-- `ergodicAverage T f N x` equals Mathlib's `birkhoffAverage ℝ T f N (T x)`. -/
theorem ergodicAverage_eq_birkhoffAverage_apply {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ)
    (x : X) :
    ergodicAverage T f N x = birkhoffAverage ℝ T f N (T x) := by
  rw [ergodicAverage_apply, birkhoffAverage, birkhoffSum, smul_eq_mul, one_div]
  congr 1
  refine Finset.sum_nbij (fun i ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (Finset.mem_Icc.mp hi₁).1
    have h2 := (Finset.mem_Icc.mp hi₂).1
    dsimp only at hEq
    omega
  · intro k hk
    have hkN := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
    rw [Nat.add_comm 1 k, Nat.add_sub_cancel, iterate_succ_apply]

lemma measurable_ergodicAverage {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (ergodicAverage T f N) := by
  unfold ergodicAverage
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact hf.comp (hT.iterate i)

lemma ergodicAverage_indicator_nonneg {X : Type*} (T : X → X) (A : Set X) (N : ℕ) (x : X) :
    0 ≤ ergodicAverage T (A.indicator (1 : X → ℝ)) N x := by
  rw [ergodicAverage_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

lemma ergodicAverage_indicator_le_one {X : Type*} (T : X → X) (A : Set X) (N : ℕ) (x : X) :
    ergodicAverage T (A.indicator (1 : X → ℝ)) N x ≤ 1 := by
  rw [ergodicAverage_apply]
  by_cases hN : N = 0
  · simp [hN]
  · have hsum : ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : X → ℝ) (T^[i] x) ≤ (N : ℝ) := by
      calc
        ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : X → ℝ) (T^[i] x)
            ≤ ∑ _i ∈ Finset.Icc 1 N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        _ = (N : ℝ) := by simp [Nat.card_Icc]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc
      (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, A.indicator (1 : X → ℝ) (T^[i] x)
          ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hNpos.ne'

lemma integrable_ergodicAverage_indicator_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : Measurable T)
    {A : Set X} (hA : MeasurableSet A) (c : ℝ) (N : ℕ) :
    Integrable (fun x ↦ ergodicAverage T (A.indicator (1 : X → ℝ)) N x - c) μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ergodicAverage T (A.indicator (1 : X → ℝ)) N x - c) μ :=
    ((measurable_ergodicAverage hT (measurable_const.indicator hA) N).sub
      measurable_const).aestronglyMeasurable
  refine Integrable.of_bound hmeas (1 + |c|) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 := ergodicAverage_indicator_nonneg T A N x
  have h1 := ergodicAverage_indicator_le_one T A N x
  have habs : |ergodicAverage T (A.indicator (1 : X → ℝ)) N x| ≤ 1 :=
    (abs_of_nonneg h0).trans_le h1
  have htri : |ergodicAverage T (A.indicator (1 : X → ℝ)) N x - c| ≤
      |ergodicAverage T (A.indicator (1 : X → ℝ)) N x| + |c| := abs_sub _ _
  linarith

/-- Birkhoff's pointwise ergodic theorem for `ergodicAverage` of an indicator on a probability
space: for a.e. `x`, `f_N(T, x) → μ.real A`. -/
theorem ae_tendsto_ergodicAverage_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ ergodicAverage T (A.indicator (1 : X → ℝ)) N x)
      atTop (𝓝 (μ.real A)) := by
  have h_ae : ∀ᵐ y ∂μ, Tendsto (fun N ↦ birkhoffAverage ℝ T (A.indicator (1 : X → ℝ)) N y)
      atTop (𝓝 (μ.real A)) :=
    hT.ae_tendsto_birkhoffAverage_indicator_prob hA
  have h_pre : ∀ᵐ x ∂μ, Tendsto (fun N ↦ birkhoffAverage ℝ T (A.indicator (1 : X → ℝ)) N (T x))
      atTop (𝓝 (μ.real A)) :=
    hT.toMeasurePreserving.quasiMeasurePreserving.ae h_ae
  filter_upwards [h_pre] with x hx
  simpa only [ergodicAverage_eq_birkhoffAverage_apply] using hx

/-- Convergence in measure of `ergodicAverage` of an indicator on any measurable subset `U`:
for every `ε > 0`, for all sufficiently large `N`,
`μ U < μ {x ∈ U | |f_N(T, x) - μ.real A| < ε} + ENNReal.ofReal ε` (and when
`ENNReal.ofReal ε ≤ μ U`, `μ U - ENNReal.ofReal ε < μ {x ∈ U | |f_N(T, x) - μ.real A| < ε}`). -/
theorem tendsto_measure_ergodicAverage_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    {A : Set X} (hA : MeasurableSet A) {U : Set X} (hU : MeasurableSet U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      μ U < μ {x ∈ U | |ergodicAverage T (A.indicator (1 : X → ℝ)) N x - μ.real A| < ε} +
        ENNReal.ofReal ε := by
  let c : ℝ := μ.real A
  let fN : ℕ → X → ℝ := fun N x ↦ ergodicAverage T (A.indicator (1 : X → ℝ)) N x
  have hmeas_fN : ∀ N, Measurable (fN N) := fun N ↦
    measurable_ergodicAverage hT.toMeasurePreserving.measurable (measurable_const.indicator hA) N
  have hae : ∀ᵐ x ∂μ, Tendsto (fun N ↦ fN N x) atTop (𝓝 c) :=
    ae_tendsto_ergodicAverage_indicator hT hA
  let bad : ℕ → Set X := fun n ↦ ⋃ N ≥ n, {x ∈ U | ε ≤ |fN N x - c|}
  have hbad_meas : ∀ n, MeasurableSet (bad n) := fun n ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun _ ↦
      hU.inter (measurableSet_le measurable_const ((hmeas_fN N).sub measurable_const).norm)
  have hbad_anti : Antitone bad := fun m n hmn x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨N, hN⟩
    rcases mem_iUnion.mp hN with ⟨hNm, hxN⟩
    exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨le_trans hmn hNm, hxN⟩⟩
  have hbad_iInter_null : μ (⋂ n, bad n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx hmem
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx ε hε
    have hxM := mem_iInter.mp hmem M
    rcases mem_iUnion.mp hxM with ⟨N, hN⟩
    rcases mem_iUnion.mp hN with ⟨hNM, _, hge⟩
    have hlt := hM N hNM
    rw [Real.dist_eq] at hlt
    linarith
  have htend_bad : Tendsto (fun n ↦ μ (bad n)) atTop (𝓝 (μ (⋂ n, bad n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hbad_meas n).nullMeasurableSet) hbad_anti
      ⟨0, measure_ne_top μ _⟩
  rw [hbad_iInter_null] at htend_bad
  have hev_lt : ∀ᶠ n in atTop, μ (bad n) < ENNReal.ofReal ε :=
    (tendsto_order.mp htend_bad).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [hev_lt] with N hN_bad
  let E_bad : Set X := {x ∈ U | ε ≤ |fN N x - c|}
  let E_good : Set X := {x ∈ U | |fN N x - c| < ε}
  have hE_bad_sub : E_bad ⊆ bad N := fun x hx ↦
    mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  have hE_bad_lt : μ E_bad < ENNReal.ofReal ε :=
    lt_of_le_of_lt (measure_mono hE_bad_sub) hN_bad
  have hU_eq : U = E_good ∪ E_bad := by
    ext x
    simp only [E_good, E_bad, mem_union, mem_sep_iff]
    constructor
    · intro hxU
      by_cases hlt : |fN N x - c| < ε
      · exact Or.inl ⟨hxU, hlt⟩
      · exact Or.inr ⟨hxU, le_of_not_gt hlt⟩
    · rintro (⟨hxU, _⟩ | ⟨hxU, _⟩) <;> exact hxU
  have hμU_le : μ U ≤ μ E_good + μ E_bad := by
    conv_lhs => rw [hU_eq]
    exact measure_union_le E_good E_bad
  exact lt_of_le_of_lt hμU_le
    (ENNReal.add_lt_add_left (measure_ne_top μ E_good) hE_bad_lt)

end BirkhoffBridge

/-! ### 3. Finite-Horizon Perturbation Stability -/

section PerturbationStability

/-- If `T₁` and `T₂` agree outside `Δ`, then for any `N ≥ 1` and any `x` whose iterates
`T₁^[k] x` (`0 ≤ k < N`) avoid `Δ`, we have `T₂^[i] x = T₁^[i] x` for all `i ≤ N` and hence
`ergodicAverage T₂ f N x = ergodicAverage T₁ f N x`. -/
theorem ergodicAverage_eq_of_iterates_notMem {X : Type*} {T₁ T₂ : X → X} {Δ : Set X}
    (hagree : ∀ y, y ∉ Δ → T₂ y = T₁ y) (f : X → ℝ) (N : ℕ) {x : X}
    (havoid : ∀ k < N, T₁^[k] x ∉ Δ) :
    ergodicAverage T₂ f N x = ergodicAverage T₁ f N x := by
  have hiter : ∀ i ≤ N, T₂^[i] x = T₁^[i] x := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
      exact hagree (T₁^[k] x) (havoid k (Nat.lt_of_succ_le hi))
  rw [ergodicAverage_apply, ergodicAverage_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hiter i (Finset.mem_Icc.mp hi).2]

/-- Measure bound for the finite-horizon bad tube `⋃ k ∈ Finset.range N, T₁^[k] ⁻¹' Δ`:
when `T₁` is measure-preserving, its measure is at most `N * μ Δ`. -/
theorem measure_badTube_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T₁ : X → X} (hT₁ : MeasurePreserving T₁ μ μ) {Δ : Set X} (hΔ : MeasurableSet Δ) (N : ℕ) :
    μ (⋃ k ∈ Finset.range N, T₁^[k] ⁻¹' Δ) ≤ (N : ℝ≥0∞) * μ Δ := by
  calc
    μ (⋃ k ∈ Finset.range N, T₁^[k] ⁻¹' Δ)
        ≤ ∑ k ∈ Finset.range N, μ (T₁^[k] ⁻¹' Δ) := measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range N, μ Δ :=
        Finset.sum_congr rfl fun k _ ↦ (hT₁.iterate k).measure_preimage hΔ.nullMeasurableSet
    _ = (N : ℝ≥0∞) * μ Δ := by simp

end PerturbationStability

end Papers.arxiv_2211_06599
