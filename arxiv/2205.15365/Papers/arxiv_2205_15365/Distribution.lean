module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.CDF
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Cdf

/-!
# Preliminaries: Distribution Functions, Weyl Criterion, and Statistical Independence

Formalization of Section 2.2 (lines 206–302) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations

- `HasAsymptoticDistFun`, `HasWeakAsymptoticDistFun`,
  `HasAsymptoticDistFun.hasWeakAsymptoticDistFun`, `toStieltjesFun`: asymptotic and weak
  asymptotic distribution functions of bounded real sequences.
- `hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral`,
  `hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral_Icc`: Theorem 1 (`\ref{wk}`), Weyl's
  integral criterion for continuous asymptotic distribution functions.
- `IsUniformlyDistributedModOne`, `isUniformlyDistributedModOne_iff_tendsto_pow`:
  uniform distribution modulo `1` and polynomial criterion (`\ref{wkpolynom}`).
- `AreStatisticallyIndependent`, `HasJointAsymptoticDistFun`,
  `hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent`,
  `areStatisticallyIndependent_iff_joint_eq_prod`,
  `hasAsymptoticDistFun_sum_of_areStatisticallyIndependent`: statistical independence
  (`\ref{INDEP}`, Point 4) and repaired Point 5 on sums of independent sequences.

## Source correspondence

- `main.tex` (Section 2, lines 206–302):
  - Asymptotic and weak asymptotic distribution functions: `HasAsymptoticDistFun`,
    `HasWeakAsymptoticDistFun`.
  - Theorem 1 (`\ref{wk}`): `hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral`,
    `hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral_Icc`.
  - Uniform distribution mod 1 and `\ref{wkpolynom}`: `IsUniformlyDistributedModOne`,
    `isUniformlyDistributedModOne_iff_tendsto_pow`.
  - Statistical independence and `\ref{INDEP}`: `AreStatisticallyIndependent`,
    `HasJointAsymptoticDistFun`, `areStatisticallyIndependent_iff_joint_eq_prod`,
    `hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent`.
  - Repaired Point 5 (sum of independent sequences):
    `hasAsymptoticDistFun_sum_of_areStatisticallyIndependent`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Polynomial
  ProbabilityTheory Topology

namespace Papers.arxiv_2205_15365

/-! ### Empirical Probability Measures and Stieltjes Bridges -/

/-- The empirical probability measure of the first `n + 1` terms of a sequence `v : ℕ+ → M`. -/
def empProb {M : Type*} [MeasurableSpace M] (v : ℕ+ → M) (n : ℕ) :
    ProbabilityMeasure M :=
  TauCeti.Probability.empiricalMeasure (fun k ↦ v ⟨k + 1, Nat.succ_pos k⟩) n

lemma empProb_apply_real {M : Type*} [MeasurableSpace M] (v : ℕ+ → M) (n : ℕ)
    {S : Set M} (hS : MeasurableSet S) :
    (empProb v n : Measure M).real S =
      cesaroAvg ((v ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) (n + 1) := by
  rw [empProb, Measure.real, TauCeti.Probability.empiricalMeasure_apply_toReal hS, cesaroAvg_def]
  rfl

lemma integral_empProb {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (v : ℕ+ → M) (n : ℕ) (f : C(M, ℝ)) :
    ∫ x, f x ∂(empProb v n : Measure M) = cesaroAvg (fun m ↦ f (v m)) (n + 1) := by
  rw [empProb, TauCeti.Probability.integral_empiricalMeasure f.continuous.stronglyMeasurable,
    cesaroAvg_def, smul_eq_mul]

/-- A bounded sequence `v : ℕ+ → ℝ` has asymptotic distribution function `F` if for every
`x : ℝ`, `v ⁻¹' Set.Iio x ∈ asymptoticDensitySystem` and
`asymptoticDensity (v ⁻¹' Set.Iio x) = F x`.

Note: line 208 of `main.tex` wrote `v⁻¹([0, x))` instead of `v⁻¹((-∞, x))`; we use `Set.Iio x`
in accordance with lines 120 and 267. -/
def HasAsymptoticDistFun (v : ℕ+ → ℝ) (F : ℝ → ℝ) : Prop :=
  BddBelow (Set.range v) ∧ BddAbove (Set.range v) ∧
    ∀ x : ℝ, v ⁻¹' Set.Iio x ∈ asymptoticDensitySystem ∧
      asymptoticDensity (v ⁻¹' Set.Iio x) = F x

/-- A bounded sequence `v : ℕ+ → ℝ` has weak asymptotic distribution function `F` if `F` is a
monotone `[0, 1]`-valued distribution function with limits `0` at `-∞` and `1` at `+∞` whose
values agree with the asymptotic density of `v ⁻¹' Set.Iio x` at every continuity point `x` of
`F`. -/
def HasWeakAsymptoticDistFun (v : ℕ+ → ℝ) (F : ℝ → ℝ) : Prop :=
  BddBelow (Set.range v) ∧ BddAbove (Set.range v) ∧
    Monotone F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
    ∀ x : ℝ, ContinuousAt F x →
      v ⁻¹' Set.Iio x ∈ asymptoticDensitySystem ∧ asymptoticDensity (v ⁻¹' Set.Iio x) = F x

/-- Every asymptotic distribution function of a bounded sequence is also a weak asymptotic
distribution function. -/
theorem HasAsymptoticDistFun.hasWeakAsymptoticDistFun {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (h : HasAsymptoticDistFun v F) : HasWeakAsymptoticDistFun v F := by
  rcases h with ⟨hbb, hba, hF⟩
  refine ⟨hbb, hba, ?_, ?_, ?_, ?_, fun x _ ↦ hF x⟩
  · intro x y hxy
    rw [← (hF x).2, ← (hF y).2]
    exact upperAsymptoticDensity_mono (fun n hn ↦ lt_of_lt_of_le hn hxy)
  · intro x
    rw [← (hF x).2]
    exact ⟨upperAsymptoticDensity_nonneg _, upperAsymptoticDensity_le_one _⟩
  · rcases hbb with ⟨a, ha⟩
    refine tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨a, fun x hx ↦ ?_⟩)
    have hpre : v ⁻¹' Set.Iio x = ∅ := by
      ext n
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hx.trans (ha ⟨n, rfl⟩)
    rw [← (hF x).2, hpre, asymptoticDensity_def, upperAsymptoticDensity_empty]
  · rcases hba with ⟨b, hb⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨b + 1, fun x hx ↦ ?_⟩)
    have hpre : v ⁻¹' Set.Iio x = Set.univ := by
      ext n
      simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact (hb ⟨n, rfl⟩).trans_lt (by linarith)
    rw [← (hF x).2, hpre, asymptoticDensity_def, upperAsymptoticDensity_univ]

/-- Package a continuous monotone real function `F : ℝ → ℝ` as a `StieltjesFunction ℝ`. -/
def toStieltjesFun (F : ℝ → ℝ) (hF_mono : Monotone F) (hF_cont : Continuous F) :
    StieltjesFunction ℝ where
  toFun := F
  mono' := hF_mono
  right_continuous' _ := hF_cont.continuousAt.continuousWithinAt

@[simp]
lemma toStieltjesFun_apply (F : ℝ → ℝ) (hF_mono : Monotone F) (hF_cont : Continuous F) (x : ℝ) :
    toStieltjesFun F hF_mono hF_cont x = F x :=
  rfl

private lemma toStieltjesFun_leftLim (F : ℝ → ℝ) (hF_mono : Monotone F)
    (hF_cont : Continuous F) (x : ℝ) :
    Function.leftLim (toStieltjesFun F hF_mono hF_cont) x = F x :=
  hF_cont.continuousAt.continuousWithinAt.leftLim_eq

private lemma toStieltjesFun_tendsto_atBot {a : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0) :
    Tendsto (toStieltjesFun F hF_mono hF_cont) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨a, fun x hx ↦ (hF_le x hx).symm⟩)

private lemma toStieltjesFun_tendsto_atTop {b : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_ge : ∀ x ≥ b, F x = 1) :
    Tendsto (toStieltjesFun F hF_mono hF_cont) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨b, fun x hx ↦ (hF_ge x hx).symm⟩)

private lemma isProbabilityMeasure_toStieltjesFun {a b : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0) (hF_ge : ∀ x ≥ b, F x = 1) :
    IsProbabilityMeasure (toStieltjesFun F hF_mono hF_cont).measure :=
  (toStieltjesFun F hF_mono hF_cont).isProbabilityMeasure
    (toStieltjesFun_tendsto_atBot hF_mono hF_cont hF_le)
    (toStieltjesFun_tendsto_atTop hF_mono hF_cont hF_ge)

private lemma toStieltjesFun_measure_singleton {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (x : ℝ) :
    (toStieltjesFun F hF_mono hF_cont).measure {x} = 0 := by
  rw [StieltjesFunction.measure_singleton, toStieltjesFun_leftLim, toStieltjesFun_apply,
    sub_self, ENNReal.ofReal_zero]

private lemma toStieltjesFun_measure_Iio {a : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0) (x : ℝ) :
    (toStieltjesFun F hF_mono hF_cont).measure (Set.Iio x) = ENNReal.ofReal (F x) := by
  rw [(toStieltjesFun F hF_mono hF_cont).measure_Iio
    (toStieltjesFun_tendsto_atBot hF_mono hF_cont hF_le) x,
    toStieltjesFun_leftLim, sub_zero]

private lemma toStieltjesFun_measureReal_Iio {a : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0) (x : ℝ) :
    (toStieltjesFun F hF_mono hF_cont).measure.real (Set.Iio x) = F x := by
  have hnonneg : 0 ≤ F x := by
    rcases le_or_gt x a with hxa | hax
    · rw [hF_le x hxa]
    · rw [← hF_le a le_rfl]; exact hF_mono hax.le
  rw [Measure.real, toStieltjesFun_measure_Iio hF_mono hF_cont hF_le x,
    ENNReal.toReal_ofReal hnonneg]

private lemma toStieltjesFun_measureReal_Ico {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) {c d : ℝ} (hcd : c ≤ d) :
    (toStieltjesFun F hF_mono hF_cont).measure.real (Set.Ico c d) = F d - F c := by
  rw [Measure.real, StieltjesFunction.measure_Ico, toStieltjesFun_leftLim,
    toStieltjesFun_leftLim, ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono hcd))]

private lemma toStieltjesFun_measure_Icc_eq_one {a b : ℝ} {F : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0)
    (hF_ge : ∀ x ≥ b, F x = 1) :
    (toStieltjesFun F hF_mono hF_cont).measure (Set.Icc a b) = 1 := by
  have hIcc : Set.Icc a b = (Set.Iio a ∪ Set.Ioi b)ᶜ := by ext x; simp
  have : IsProbabilityMeasure (toStieltjesFun F hF_mono hF_cont).measure :=
    isProbabilityMeasure_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  have hIio : (toStieltjesFun F hF_mono hF_cont).measure (Set.Iio a) = 0 := by
    rw [toStieltjesFun_measure_Iio hF_mono hF_cont hF_le a, hF_le a le_rfl, ENNReal.ofReal_zero]
  have hIoi : (toStieltjesFun F hF_mono hF_cont).measure (Set.Ioi b) = 0 := by
    rw [(toStieltjesFun F hF_mono hF_cont).measure_Ioi
      (toStieltjesFun_tendsto_atTop hF_mono hF_cont hF_ge) b,
      toStieltjesFun_apply, hF_ge b le_rfl, sub_self, ENNReal.ofReal_zero]
  rw [hIcc, prob_compl_eq_one_sub (measurableSet_Iio.union measurableSet_Ioi),
    measure_union_null hIio hIoi]
  simp

private def clampIccBCF (a b : ℝ) (hab : a ≤ b) (f : C(ℝ, ℝ)) : ℝ →ᵇ ℝ where
  toContinuousMap :=
    (⟨fun x : Set.Icc a b ↦ f x.1, f.continuous.comp continuous_subtype_val⟩ :
      C(Set.Icc a b, ℝ)).comp ⟨Set.projIcc a b hab, continuous_projIcc⟩
  map_bounded' := by
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).bddAbove_image
      f.continuous.norm.continuousOn
    refine ⟨2 * C, fun x y ↦ ?_⟩
    have hx : ‖f (Set.projIcc a b hab x).1‖ ≤ C :=
      hC ⟨(Set.projIcc a b hab x : ℝ), (Set.projIcc a b hab x).2, rfl⟩
    have hy : ‖f (Set.projIcc a b hab y).1‖ ≤ C :=
      hC ⟨(Set.projIcc a b hab y : ℝ), (Set.projIcc a b hab y).2, rfl⟩
    calc dist (f (Set.projIcc a b hab x).1) (f (Set.projIcc a b hab y).1)
        ≤ ‖f (Set.projIcc a b hab x).1‖ + ‖f (Set.projIcc a b hab y).1‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * C := by linarith

private lemma clampIccBCF_of_mem {a b : ℝ} (hab : a ≤ b) (f : C(ℝ, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : clampIccBCF a b hab f x = f x := by
  change f (Set.projIcc a b hab x).1 = f x
  rw [Set.projIcc_of_mem hab hx]

private lemma ae_mem_Icc_of_toStieltjesFun {a b : ℝ} {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_cont : Continuous F) (hF_le : ∀ x ≤ a, F x = 0) (hF_ge : ∀ x ≥ b, F x = 1) :
    ∀ᵐ x ∂(toStieltjesFun F hF_mono hF_cont).measure, x ∈ Set.Icc a b := by
  have : IsProbabilityMeasure (toStieltjesFun F hF_mono hF_cont).measure :=
    isProbabilityMeasure_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  rw [ae_iff]
  change (toStieltjesFun F hF_mono hF_cont).measure (Set.Icc a b)ᶜ = 0
  rw [prob_compl_eq_zero_iff measurableSet_Icc]
  exact toStieltjesFun_measure_Icc_eq_one hF_mono hF_cont hF_le hF_ge

/-! ### Theorem 1 (Weyl Criterion) and Uniform Distribution Modulo 1 -/

/-- Theorem 1 (`\ref{wk}`, Weyl criterion): Let `v : ℕ+ → ℝ` take values in `[a, b]` with `a < b`,
and let `F : ℝ → ℝ` be continuous, monotone, `0` on `(-∞, a]`, and `1` on `[b, ∞)`. Then `F` is
the asymptotic distribution function of `v` if and only if for every `f : C(ℝ, ℝ)`,
`E_N(f(v)) → ∫ f dλ_F`. -/
theorem hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral {a b : ℝ} (hab : a < b)
    {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_mono : Monotone F)
    (hF_le : ∀ x ≤ a, F x = 0) (hF_ge : ∀ x ≥ b, F x = 1) :
    HasAsymptoticDistFun v F ↔
      ∀ f : C(ℝ, ℝ),
        Tendsto (fun N ↦ cesaroAvg (fun n ↦ f (v n)) N) atTop
          (𝓝 (∫ x, f x ∂(toStieltjesFun F hF_mono hF_cont).measure)) := by
  let P : Measure ℝ := (toStieltjesFun F hF_mono hF_cont).measure
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  let Pprob : ProbabilityMeasure ℝ := P.toProbabilityMeasure
  have hP_ae_Icc : ∀ᵐ x ∂P, x ∈ Set.Icc a b :=
    ae_mem_Icc_of_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  have h_emp_tendsto_iff : Tendsto (empProb v) atTop (𝓝 Pprob) ↔
      ∀ f : C(ℝ, ℝ), Tendsto (fun N ↦ cesaroAvg (fun n ↦ f (v n)) N) atTop (𝓝 (∫ x, f x ∂P)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    constructor
    · intro h f
      let g := clampIccBCF a b hab.le f
      have hint_eq : ∫ x, (g : ℝ → ℝ) x ∂P = ∫ x, f x ∂P :=
        integral_congr_ae (hP_ae_Icc.mono fun x hx ↦ clampIccBCF_of_mem hab.le f hx)
      have hces_eq : ∀ n, ∫ x, (g : ℝ → ℝ) x ∂(empProb v n : Measure ℝ) =
          cesaroAvg (fun m ↦ f (v m)) (n + 1) := fun n ↦ by
        change ∫ x, (g : C(ℝ, ℝ)) x ∂(empProb v n : Measure ℝ) = _
        rw [integral_empProb v n (g : C(ℝ, ℝ))]
        congr 1; ext m; exact clampIccBCF_of_mem hab.le f (hv m)
      have hg_lim := h g
      simp only [Pprob, Measure.coe_toProbabilityMeasure] at hg_lim
      simp_rw [hces_eq, hint_eq] at hg_lim
      exact (tendsto_cesaroAvg_iff_succ _ _).mpr hg_lim
    · intro h g
      have hg_lim := h (g : C(ℝ, ℝ))
      rw [tendsto_cesaroAvg_iff_succ] at hg_lim
      have heq : ∀ n, ∫ x, (g : ℝ → ℝ) x ∂(empProb v n : Measure ℝ) =
          cesaroAvg (fun m ↦ (g : C(ℝ, ℝ)) (v m)) (n + 1) := fun n ↦
        integral_empProb v n (g : C(ℝ, ℝ))
      simp_rw [Pprob, Measure.coe_toProbabilityMeasure, heq]
      exact hg_lim
  rw [← h_emp_tendsto_iff]
  constructor
  · intro hdist
    let S : Set (Set ℝ) := Set.range (fun p : ℝ × ℝ ↦ Set.Ico p.1 p.2)
    have hS_pi : IsPiSystem S := by
      rintro _ ⟨⟨c₁, d₁⟩, rfl⟩ _ ⟨⟨c₂, d₂⟩, rfl⟩ _
      refine ⟨(max c₁ c₂, min d₁ d₂), ?_⟩
      ext x; simp only [mem_inter_iff, mem_Ico, lt_min_iff, max_le_iff]; tauto
    have hS_meas : ∀ s ∈ S, MeasurableSet s := by
      rintro _ ⟨⟨c, d⟩, rfl⟩; exact measurableSet_Ico
    have hS_nhds : ∀ (u : Set ℝ), IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
      intro u hu x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hx
      refine ⟨Set.Ico (x - ε / 2) (x + ε / 2), ⟨(x - ε / 2, x + ε / 2), rfl⟩, ?_, ?_⟩
      · exact mem_nhds_iff.mpr ⟨Set.Ioo (x - ε / 2) (x + ε / 2), Set.Ioo_subset_Ico_self,
          isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      · intro y hy; refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hS_pi hS_meas hS_nhds ?_
    rintro _ ⟨⟨c, d⟩, rfl⟩
    rcases le_or_gt d c with hdc | hcd
    · simp [Set.Ico_eq_empty (not_lt.mpr hdc)]
    · have hsub : v ⁻¹' Set.Iio c ⊆ v ⁻¹' Set.Iio d := fun n hn ↦ lt_trans hn hcd
      have hsdiff := mem_asymptoticDensitySystem_sdiff (hdist.2.2 c).1 (hdist.2.2 d).1 hsub
      have hpre : v ⁻¹' Set.Ico c d = v ⁻¹' Set.Iio d \ v ⁻¹' Set.Iio c := by
        ext n; simp [and_comm]
      have ht := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem hsdiff.1
      rw [← hpre] at ht
      have hlim_val : asymptoticDensity (v ⁻¹' Set.Ico c d) = F d - F c := by
        rw [hpre, hsdiff.2, (hdist.2.2 c).2, (hdist.2.2 d).2]
      rw [hlim_val, tendsto_cesaroAvg_iff_succ] at ht
      have hP_Ico : (Pprob (Set.Ico c d) : ℝ) = F d - F c :=
        toStieltjesFun_measureReal_Ico hF_mono hF_cont hcd.le
      rw [← NNReal.tendsto_coe, hP_Ico]
      refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
      have he := empProb_apply_real v n (S := Set.Ico c d) measurableSet_Ico
      change cesaroAvg ((v ⁻¹' Set.Ico c d).indicator (fun _ ↦ (1 : ℝ))) (n + 1) =
        ((empProb v n : Measure ℝ).real (Set.Ico c d))
      exact he.symm
  · intro hlim
    refine ⟨⟨a, fun _ ⟨n, hn⟩ ↦ hn ▸ (hv n).1⟩, ⟨b, fun _ ⟨n, hn⟩ ↦ hn ▸ (hv n).2⟩, fun x ↦ ?_⟩
    have hfront : Pprob (frontier (Set.Iio x)) = 0 := by
      change (P (frontier (Set.Iio x))).toNNReal = 0
      rw [frontier_Iio, toStieltjesFun_measure_singleton hF_mono hF_cont x, ENNReal.toNNReal_zero]
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim hfront
    have hreal : Tendsto (fun n ↦ (empProb v n : Measure ℝ).real (Set.Iio x))
        atTop (𝓝 (P.real (Set.Iio x))) := by
      have ht := NNReal.tendsto_coe.mpr hprob
      have heq_l : (fun n ↦ ((empProb v n) (Set.Iio x) : ℝ)) =
          fun n ↦ (empProb v n : Measure ℝ).real (Set.Iio x) := by
        ext n; exact (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
      have heq_r : (Pprob (Set.Iio x) : ℝ) = P.real (Set.Iio x) :=
        (ProbabilityMeasure.measureReal_eq_coe_coeFn Pprob (Set.Iio x)).symm
      rwa [heq_l, heq_r] at ht
    have hreal' :
        Tendsto (fun n ↦ cesaroAvg ((v ⁻¹' Set.Iio x).indicator (fun _ ↦ (1 : ℝ))) (n + 1))
          atTop (𝓝 (F x)) := by
      rw [toStieltjesFun_measureReal_Iio hF_mono hF_cont hF_le x] at hreal
      refine hreal.congr' (Eventually.of_forall fun n ↦ ?_)
      exact empProb_apply_real v n measurableSet_Iio
    rw [← tendsto_cesaroAvg_iff_succ] at hreal'
    exact mem_asymptoticDensitySystem_and_eq_of_tendsto hreal'

/-- Theorem 1 (`\ref{wk}`), formulated for continuous functions `f : C(Set.Icc a b, ℝ)`. -/
theorem hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral_Icc {a b : ℝ} (hab : a < b)
    {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_mono : Monotone F)
    (hF_le : ∀ x ≤ a, F x = 0) (hF_ge : ∀ x ≥ b, F x = 1) :
    HasAsymptoticDistFun v F ↔
      ∀ f : C(Set.Icc a b, ℝ),
        Tendsto (fun N ↦ cesaroAvg (fun n ↦ f ⟨v n, hv n⟩) N) atTop
          (𝓝 (∫ x, f (Set.projIcc a b hab.le x)
            ∂(toStieltjesFun F hF_mono hF_cont).measure)) := by
  rw [hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral hab hv hF_cont hF_mono hF_le hF_ge]
  let P : Measure ℝ := (toStieltjesFun F hF_mono hF_cont).measure
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  have hP_ae_Icc : ∀ᵐ x ∂P, x ∈ Set.Icc a b :=
    ae_mem_Icc_of_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  constructor
  · intro h f
    have : Fact (a ≤ b) := ⟨hab.le⟩
    have hf := h (ContinuousMap.IccExtendCM f)
    simpa [ContinuousMap.IccExtendCM, ContinuousMap.projIccCM,
      fun n ↦ Set.projIcc_of_mem hab.le (hv n)] using hf
  · intro h f
    let f_res : C(Set.Icc a b, ℝ) := ⟨fun x ↦ f x.1, f.continuous.comp continuous_subtype_val⟩
    have hf := h f_res
    have hint : ∫ x, f_res (Set.projIcc a b hab.le x) ∂P = ∫ x, f x ∂P := by
      refine integral_congr_ae (hP_ae_Icc.mono fun x hx ↦ ?_)
      simp [f_res, Set.projIcc_of_mem hab.le hx]
    rwa [hint] at hf

/-- A sequence `v : ℕ+ → ℝ` is uniformly distributed modulo `1` if `v n ∈ [0, 1]` for all `n`
and `v` has asymptotic distribution function `x ↦ max 0 (min x 1)`. -/
def IsUniformlyDistributedModOne (v : ℕ+ → ℝ) : Prop :=
  (∀ n, v n ∈ Set.Icc 0 1) ∧ HasAsymptoticDistFun v (fun x ↦ max 0 (min x 1))

private lemma unitDistFun_measure_eq :
    (toStieltjesFun (fun x : ℝ ↦ max 0 (min x 1))
      (fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy))
      (continuous_const.max (continuous_id.min continuous_const))).measure =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hF_mono : Monotone F := fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy)
  have hF_cont : Continuous F := continuous_const.max (continuous_id.min continuous_const)
  have hF_le : ∀ x ≤ 0, F x = 0 := fun x hx ↦ by simp [F, hx, hx.trans zero_le_one]
  have hF_ge : ∀ x ≥ 1, F x = 1 := fun x hx ↦ by simp [F, hx]
  have : IsProbabilityMeasure (toStieltjesFun F hF_mono hF_cont).measure :=
    isProbabilityMeasure_toStieltjesFun hF_mono hF_cont hF_le hF_ge
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [StieltjesFunction.measure_Iic _ (toStieltjesFun_tendsto_atBot hF_mono hF_cont hF_le),
    sub_zero, toStieltjesFun_apply, Measure.restrict_apply measurableSet_Iic]
  have hIic_inter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by
    ext y; simp [and_left_comm]
  rw [hIic_inter, Real.volume_Icc]
  rcases le_total x 0 with hx0 | hx0
  · have hmin : min x 1 ≤ 0 := (min_le_left x 1).trans hx0
    rw [sub_zero, ENNReal.ofReal_of_nonpos hmin]
    simp [F, hx0]
  · simp [F, hx0]

/-- Polynomial Weyl criterion (`\ref{wkpolynom}`): a sequence `v : ℕ+ → ℝ` in `[0, 1]` is
uniformly distributed modulo `1` if and only if for every `h : ℕ`,
`E_N(v ^ h) → 1 / (h + 1)`. -/
theorem isUniformlyDistributedModOne_iff_tendsto_pow {v : ℕ+ → ℝ}
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) :
    IsUniformlyDistributedModOne v ↔
      ∀ h : ℕ, Tendsto (fun N ↦ cesaroAvg (fun n ↦ (v n) ^ h) N) atTop
        (𝓝 (1 / ((h : ℝ) + 1))) := by
  let F : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hF_mono : Monotone F := fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy)
  have hF_cont : Continuous F := continuous_const.max (continuous_id.min continuous_const)
  have hF_le : ∀ x ≤ 0, F x = 0 := fun x hx ↦ by simp [F, hx, hx.trans zero_le_one]
  have hF_ge : ∀ x ≥ 1, F x = 1 := fun x hx ↦ by simp [F, hx]
  have hw := hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral (zero_lt_one' ℝ) hv
    hF_cont hF_mono hF_le hF_ge
  have hmeas_eq : (toStieltjesFun F hF_mono hF_cont).measure =
      volume.restrict (Set.Icc (0 : ℝ) 1) := unitDistFun_measure_eq
  have hint_pow (h : ℕ) :
      ∫ x, x ^ h ∂volume.restrict (Set.Icc (0 : ℝ) 1) = 1 / ((h : ℝ) + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [integral_pow, one_div]
  change ((∀ n, v n ∈ Set.Icc 0 1) ∧ HasAsymptoticDistFun v F) ↔ _
  rw [and_iff_right hv, hw]
  simp_rw [hmeas_eq]
  constructor
  · intro h_all h
    have hf := h_all ⟨fun x ↦ x ^ h, by fun_prop⟩
    change Tendsto (fun N ↦ cesaroAvg (fun n ↦ (v n) ^ h) N) atTop
      (𝓝 (∫ x in Set.Icc (0 : ℝ) 1, x ^ h)) at hf
    rwa [hint_pow h] at hf
  · intro h_pow f
    have hpoly : ∀ p : ℝ[X],
        Tendsto (fun N ↦ cesaroAvg (fun n ↦ p.eval (v n)) N) atTop
          (𝓝 (∫ x in Set.Icc (0 : ℝ) 1, p.eval x)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp_rw [Polynomial.eval_add, cesaroAvg_add]
        rw [integral_add p.continuous.continuousOn.integrableOn_Icc
          q.continuous.continuousOn.integrableOn_Icc]
        exact hp.add hq
      | monomial h c =>
        simp_rw [Polynomial.eval_monomial, cesaroAvg_smul]
        have heq : (∫ x in Set.Icc (0 : ℝ) 1, c * x ^ h) =
            c * ∫ x in Set.Icc (0 : ℝ) 1, x ^ h := integral_const_mul c _
        rw [heq]
        change Tendsto (fun N ↦ c * cesaroAvg (fun n ↦ (v n) ^ h) N) atTop
          (𝓝 (c * ∫ x in Set.Icc (0 : ℝ) 1, x ^ h))
        rw [hint_pow h]
        exact (h_pow h).const_mul c
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
      (ε / 3) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hpoly p) (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have h1 : |cesaroAvg (fun n ↦ f (v n)) N - cesaroAvg (fun n ↦ p.eval (v n)) N| ≤ ε / 3 := by
      rw [← cesaroAvg_sub]
      calc |cesaroAvg (fun n ↦ f (v n) - p.eval (v n)) N|
          ≤ cesaroAvg (fun n ↦ |f (v n) - p.eval (v n)|) N := by
            rw [cesaroAvg_def, cesaroAvg_def, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ε / 3 := by
            refine cesaroAvg_le_const (by positivity) (fun n ↦ ?_) N
            rw [abs_sub_comm]; exact (hp (v n) (hv n)).le
    have h2 : |cesaroAvg (fun n ↦ p.eval (v n)) N -
        ∫ x in Set.Icc (0 : ℝ) 1, p.eval x| < ε / 3 :=
      Real.dist_eq _ _ ▸ hN₀ N ((le_max_left N₀ 1).trans hN)
    have h3 : |(∫ x in Set.Icc (0 : ℝ) 1, p.eval x) - (∫ x in Set.Icc (0 : ℝ) 1, f x)| ≤
        ε / 3 := by
      rw [← integral_sub p.continuous.continuousOn.integrableOn_Icc
        f.continuous.continuousOn.integrableOn_Icc]
      calc |∫ x in Set.Icc (0 : ℝ) 1, p.eval x - f x|
          ≤ ∫ x in Set.Icc (0 : ℝ) 1, |p.eval x - f x| := abs_integral_le_integral_abs
        _ ≤ ∫ _x in Set.Icc (0 : ℝ) 1, ε / 3 := by
            refine setIntegral_mono_on
              (p.continuous.sub f.continuous).abs.continuousOn.integrableOn_Icc
              (integrableOn_const (hs := by simp [Real.volume_Icc]))
              measurableSet_Icc fun x hx ↦ (hp x hx).le
        _ = ε / 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0)]
            ring
    rw [Real.dist_eq]
    have htri : |cesaroAvg (fun n ↦ f (v n)) N - ∫ x in Set.Icc (0 : ℝ) 1, f x| ≤
        |cesaroAvg (fun n ↦ f (v n)) N - cesaroAvg (fun n ↦ p.eval (v n)) N| +
          |cesaroAvg (fun n ↦ p.eval (v n)) N - ∫ x in Set.Icc (0 : ℝ) 1, p.eval x| +
          |(∫ x in Set.Icc (0 : ℝ) 1, p.eval x) - (∫ x in Set.Icc (0 : ℝ) 1, f x)| := by
      have h12 := abs_sub_le (cesaroAvg (fun n ↦ f (v n)) N)
        (cesaroAvg (fun n ↦ p.eval (v n)) N) (∫ x in Set.Icc (0 : ℝ) 1, f x)
      have h23 := abs_sub_le (cesaroAvg (fun n ↦ p.eval (v n)) N)
        (∫ x in Set.Icc (0 : ℝ) 1, p.eval x) (∫ x in Set.Icc (0 : ℝ) 1, f x)
      linarith
    exact lt_of_le_of_lt htri (by linarith)

/-! ### Statistical Independence and Joint Distribution Functions -/

/-- A finite family of sequences `v : Fin k → ℕ+ → ℝ` is *statistically independent* if for all
continuous functions `f : Fin k → C(ℝ, ℝ)`,
`E_N(∏ j, f j (v j)) - ∏ j, E_N(f j (v j)) → 0` as `N → ∞`. -/
def AreStatisticallyIndependent {k : ℕ} (v : Fin k → ℕ+ → ℝ) : Prop :=
  ∀ f : Fin k → C(ℝ, ℝ),
    Tendsto (fun N ↦ cesaroAvg (fun n ↦ ∏ j, f j (v j n)) N -
      ∏ j, cesaroAvg (fun n ↦ f j (v j n)) N) atTop (𝓝 0)

/-- A finite family of bounded sequences `v : Fin k → ℕ+ → ℝ` has joint asymptotic distribution
function `F : (Fin k → ℝ) → ℝ` if for every `x : Fin k → ℝ`, the set
`⋂ j, (v j) ⁻¹' Set.Iio (x j)` lies in `asymptoticDensitySystem` with density `F x`. -/
def HasJointAsymptoticDistFun {k : ℕ} (v : Fin k → ℕ+ → ℝ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ j, BddBelow (Set.range (v j)) ∧ BddAbove (Set.range (v j))) ∧
    ∀ x : Fin k → ℝ,
      (⋂ j, (v j) ⁻¹' Set.Iio (x j)) ∈ asymptoticDensitySystem ∧
        asymptoticDensity (⋂ j, (v j) ⁻¹' Set.Iio (x j)) = F x

private lemma tendsto_finset_prod' {ι α : Type*} {L : Filter α} (s : Finset ι)
    (u : ι → α → ℝ) (l : ι → ℝ) (hu : ∀ i ∈ s, Tendsto (u i) L (𝓝 (l i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, u i a) L (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α : Type*} {L : Filter α} (s : Finset ι)
    (u : ι → α → ℝ) (l : ι → ℝ) (hu : ∀ i ∈ s, Tendsto (u i) L (𝓝 (l i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, u i a) L (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma marginals_bounds_of_Icc {u : ℕ+ → ℝ} {a b : ℝ}
    (hu : ∀ n, u n ∈ Set.Icc a b) {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG : HasAsymptoticDistFun u G) :
    Monotone G ∧ (∀ x ≤ a, G x = 0) ∧ (∀ x ≥ b, G x = 1) := by
  have hmono : Monotone G := hG.hasWeakAsymptoticDistFun.2.2.1
  have hle : ∀ x ≤ a, G x = 0 := by
    intro x hx
    have hpre : u ⁻¹' Set.Iio x = ∅ := by
      ext n; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hx.trans (hu n).1
    rw [← (hG.2.2 x).2, hpre, asymptoticDensity_def, upperAsymptoticDensity_empty]
  have hge : ∀ x ≥ b, G x = 1 := by
    intro x hx
    rcases lt_or_eq_of_le hx with hbx | rfl
    · have hpre : u ⁻¹' Set.Iio x = Set.univ := by
        ext n; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
        exact (hu n).2.trans_lt hbx
      rw [← (hG.2.2 x).2, hpre, asymptoticDensity_def, upperAsymptoticDensity_univ]
    · have ht : Tendsto (fun t : ℝ ↦ G t) (𝓝[>] b) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hpre : u ⁻¹' Set.Iio t = Set.univ := by
          ext n; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
          exact (hu n).2.trans_lt ht
        rw [← (hG.2.2 t).2, hpre, asymptoticDensity_def, upperAsymptoticDensity_univ]
      exact tendsto_nhds_unique (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  exact ⟨hmono, hle, hge⟩

private def margMeas {k : ℕ} {a b : ℝ} {v : Fin k → ℕ+ → ℝ}
    (hv : ∀ j n, v j n ∈ Set.Icc a b) {F_marg : Fin k → ℝ → ℝ}
    (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j)) (j : Fin k) : Measure ℝ :=
  (toStieltjesFun (F_marg j) (marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)).1
    (hFj_cont j)).measure

private lemma isProb_margMeas {k : ℕ} {a b : ℝ} {v : Fin k → ℕ+ → ℝ}
    (hv : ∀ j n, v j n ∈ Set.Icc a b) {F_marg : Fin k → ℝ → ℝ}
    (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j)) (j : Fin k) :
    IsProbabilityMeasure (margMeas hv hFj hFj_cont j) :=
  let hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
  isProbabilityMeasure_toStieltjesFun hb.1 (hFj_cont j) hb.2.1 hb.2.2

private lemma nullSing_margMeas {k : ℕ} {a b : ℝ} {v : Fin k → ℕ+ → ℝ}
    (hv : ∀ j n, v j n ∈ Set.Icc a b) {F_marg : Fin k → ℝ → ℝ}
    (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j)) (j : Fin k) :
    NullSingletonClass (margMeas hv hFj hFj_cont j) :=
  ⟨fun x ↦ toStieltjesFun_measure_singleton _ (hFj_cont j) x⟩

private lemma pi_ae_Icc_margMeas {k : ℕ} {a b : ℝ} {v : Fin k → ℕ+ → ℝ}
    (hv : ∀ j n, v j n ∈ Set.Icc a b) {F_marg : Fin k → ℝ → ℝ}
    (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j)) :
    ∀ᵐ y ∂Measure.pi (margMeas hv hFj hFj_cont),
      y ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc a b := by
  have : ∀ j, IsProbabilityMeasure (margMeas hv hFj hFj_cont j) :=
    isProb_margMeas hv hFj hFj_cont
  have : IsProbabilityMeasure (Measure.pi (margMeas hv hFj hFj_cont)) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [ae_iff]
  change (Measure.pi (margMeas hv hFj hFj_cont))
    (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc a b)ᶜ = 0
  rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc), Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
  exact toStieltjesFun_measure_Icc_eq_one hb.1 (hFj_cont j) hb.2.1 hb.2.2

private lemma pi_measure_Iio_and_frontier {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, NullSingletonClass (μ j)] (x : Fin k → ℝ) :
    (Measure.pi μ) (Set.pi Set.univ fun j ↦ Set.Iio (x j)) = ∏ j, μ j (Set.Iio (x j)) ∧
      (Measure.pi μ) (frontier (Set.pi Set.univ fun j ↦ Set.Iio (x j))) = 0 := by
  refine ⟨Measure.pi_pi μ _, ?_⟩
  have hfront : frontier (Set.pi Set.univ fun j ↦ Set.Iio (x j)) ⊆
      ⋃ j : Fin k, {y : Fin k → ℝ | y j = x j} := by
    intro y hy
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
    by_cases hlt : ∀ j, y j < x j
    · have hopen : IsOpen (Set.pi Set.univ fun j ↦ Set.Iio (x j)) :=
        isOpen_set_pi Set.finite_univ fun j _ ↦ isOpen_Iio
      have hint : y ∈ interior (Set.pi Set.univ fun j ↦ Set.Iio (x j)) := by
        rw [hopen.interior_eq]; exact fun j _ ↦ hlt j
      exact hy.2 hint
    · push Not at hlt
      obtain ⟨j, hj⟩ := hlt
      have hgt : x j < y j := lt_of_le_of_ne hj (Ne.symm (hnot j))
      have hdisj : Disjoint ((fun z : Fin k → ℝ ↦ z j) ⁻¹' Set.Ioi (x j))
          (Set.pi Set.univ fun i ↦ Set.Iio (x i)) := by
        rw [Set.disjoint_left]; intro z hz1 hz2
        exact absurd (hz2 j (Set.mem_univ j)) (not_lt.mpr (le_of_lt hz1))
      have hnhds : ((fun z : Fin k → ℝ ↦ z j) ⁻¹' Set.Ioi (x j)) ∈ 𝓝 y :=
        (isOpen_Ioi.preimage (continuous_apply j)).mem_nhds hgt
      have hcl : y ∈ closure (Set.pi Set.univ fun j ↦ Set.Iio (x j)) := hy.1
      rw [mem_closure_iff_nhds] at hcl
      obtain ⟨z, hz1, hz2⟩ := hcl _ hnhds
      exact Set.disjoint_left.mp hdisj hz1 hz2
  refine measure_mono_null hfront (measure_iUnion_null fun j ↦ ?_)
  have hpre : {y : Fin k → ℝ | y j = x j} = (fun y : Fin k → ℝ ↦ y j) ⁻¹' {x j} := rfl
  rw [hpre, ← Measure.map_apply (continuous_apply j).measurable (measurableSet_singleton (x j)),
    Measure.pi_map_eval]
  simp [measure_singleton]

private lemma prod_algebra_dense_Icc {k : ℕ} {a b : ℝ}
    (g : C((Fin k → Set.Icc a b), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Fin k → C(ℝ, ℝ)),
      ∀ y : Fin k → Set.Icc a b,
        |g y - ∑ i : Fin m, c i * ∏ j : Fin k, f i j (y j : ℝ)| < ε := by
  let K := (Fin k → Set.Icc a b)
  let evalProd : (Fin k → C(ℝ, ℝ)) → C(K, ℝ) := fun fs ↦
    ⟨fun y ↦ ∏ j : Fin k, fs j (y j : ℝ), by fun_prop⟩
  let S : Set C(K, ℝ) := Set.range evalProd
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ S
  have hsep : A.SeparatesPoints := by
    intro y₁ y₂ hne
    have hcoord : ∃ j : Fin k, (y₁ j : ℝ) ≠ (y₂ j : ℝ) := by
      by_contra h; push Not at h; exact hne (funext fun j ↦ Subtype.ext (h j))
    obtain ⟨j, hj⟩ := hcoord
    classical
    let fs : Fin k → C(ℝ, ℝ) := fun i ↦ if i = j then ContinuousMap.id ℝ else 1
    refine ⟨evalProd fs, ⟨evalProd fs, Algebra.subset_adjoin (Set.mem_range.mpr ⟨fs, rfl⟩), rfl⟩,
      ?_⟩
    have hneq : evalProd fs y₁ ≠ evalProd fs y₂ := by
      have heval (y : K) : evalProd fs y = (y j : ℝ) := by
        change (∏ i : Fin k, fs i (y i : ℝ)) = (y j : ℝ)
        rw [Finset.prod_eq_single j]
        · simp [fs]
        · intro i _ hi; simp [fs, hi]
        · simp
      rw [heval y₁, heval y₂]
      exact hj
    exact hneq
  have hclosure := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hg_mem : g ∈ A.topologicalClosure := hclosure ▸ Algebra.mem_top
  obtain ⟨h, hhA, hdist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  have hS_mul : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ * s₂ ∈ S := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
    refine ⟨fun j ↦ f₁ j * f₂ j, ?_⟩
    ext y; simp [evalProd, Finset.prod_mul_distrib]
  have hS_one : (1 : C(K, ℝ)) ∈ S := ⟨fun _ ↦ 1, by ext y; simp [evalProd]⟩
  have hspan_mem : ∀ p ∈ A, ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Fin k → C(ℝ, ℝ)),
      p = ∑ i : Fin m, c i • evalProd (f i) := by
    intro p hp
    let B : Subalgebra ℝ C(K, ℝ) := (Submodule.span ℝ S).toSubalgebra (Submodule.subset_span hS_one)
      (by
        intro x y hx hy
        induction hx using Submodule.span_induction generalizing y with
        | mem u hu =>
          induction hy using Submodule.span_induction with
          | mem v hv => exact Submodule.subset_span (hS_mul u hu v hv)
          | zero => simp
          | add v₁ v₂ _ _ hv₁ hv₂ => rw [mul_add]; exact Submodule.add_mem _ hv₁ hv₂
          | smul r v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
        | zero => simp
        | add u₁ u₂ _ _ hu₁ hu₂ => rw [add_mul]; exact Submodule.add_mem _ (hu₁ y hy) (hu₂ y hy)
        | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (hu y hy))
    have hA_le_B : A ≤ B := Algebra.adjoin_le fun s hs ↦ Submodule.subset_span hs
    have hpB : p ∈ Submodule.span ℝ S := hA_le_B hp
    obtain ⟨t, htS, rfl⟩ := Submodule.mem_span_set.mp hpB
    let e := t.support.equivFin
    refine ⟨t.support.card, fun i ↦ t (e.symm i), fun i ↦ Classical.choose (htS (e.symm i).2), ?_⟩
    rw [Finsupp.sum, ← Finset.sum_coe_sort t.support]
    refine (Fintype.sum_equiv e.symm _ (fun i ↦ t i • (i : C(K, ℝ))) fun i ↦ ?_).symm
    dsimp only
    let x := e.symm i
    have hx : evalProd (Classical.choose (htS x.2)) = (x : C(K, ℝ)) :=
      Classical.choose_spec (htS x.2)
    change t x • evalProd (Classical.choose (htS x.2)) = t x • (x : C(K, ℝ))
    rw [hx]
  obtain ⟨m, c, f, rfl⟩ := hspan_mem h hhA
  refine ⟨m, c, f, fun y ↦ ?_⟩
  have hpt := ContinuousMap.norm_coe_le_norm (g - ∑ i : Fin m, c i • evalProd (f i)) y
  have hlt : ‖g - ∑ i : Fin m, c i • evalProd (f i)‖ < ε := by rwa [← dist_eq_norm]
  simpa [Real.dist_eq, evalProd, smul_eq_mul] using hpt.trans_lt hlt

private lemma empirical_joint_tendsto_of_independent {k : ℕ} {a b : ℝ} (hab : a < b)
    {v : Fin k → ℕ+ → ℝ} (hv : ∀ j n, v j n ∈ Set.Icc a b)
    {F_marg : Fin k → ℝ → ℝ} (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j))
    (hind : AreStatisticallyIndependent v) :
    let _ : ∀ j, IsProbabilityMeasure (margMeas hv hFj hFj_cont j) :=
      isProb_margMeas hv hFj hFj_cont
    Tendsto (empProb (fun n j ↦ v j n)) atTop
      (𝓝 ((Measure.pi (margMeas hv hFj hFj_cont)).toProbabilityMeasure)) := by
  intro _
  let μ := margMeas hv hFj hFj_cont
  let μprod : Measure (Fin k → ℝ) := Measure.pi μ
  have : IsProbabilityMeasure μprod := Measure.pi.instIsProbabilityMeasure μ
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc a b
  have hμprod_ae_K : ∀ᵐ y ∂μprod, y ∈ K := pi_ae_Icc_margMeas hv hFj hFj_cont
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hprod_tendsto : ∀ (f : Fin k → C(ℝ, ℝ)),
      Tendsto (fun N ↦ cesaroAvg (fun n ↦ ∏ j, f j (v j n)) N) atTop
        (𝓝 (∫ y, (∏ j, clampIccBCF a b hab.le (f j) (y j)) ∂μprod)) := by
    intro f
    have hmarg : ∀ j, Tendsto (fun N ↦ cesaroAvg (fun n ↦ f j (v j n)) N) atTop
        (𝓝 (∫ x, clampIccBCF a b hab.le (f j) x ∂(μ j))) := by
      intro j
      have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
      have h_ae : ∀ᵐ x ∂(μ j), x ∈ Set.Icc a b :=
        ae_mem_Icc_of_toStieltjesFun hb.1 (hFj_cont j) hb.2.1 hb.2.2
      rw [integral_congr_ae (h_ae.mono fun x hx ↦ clampIccBCF_of_mem hab.le (f j) hx)]
      exact (hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral hab (hv j) (hFj_cont j)
        hb.1 hb.2.1 hb.2.2).mp (hFj j) (f j)
    have hprod_ces : Tendsto (fun N ↦ ∏ j, cesaroAvg (fun n ↦ f j (v j n)) N) atTop
        (𝓝 (∏ j, ∫ x, clampIccBCF a b hab.le (f j) x ∂(μ j))) :=
      tendsto_finset_prod' Finset.univ _ _ fun j _ ↦ hmarg j
    have hint_eq : ∫ y, (∏ j, clampIccBCF a b hab.le (f j) (y j)) ∂μprod =
        ∏ j, ∫ x, clampIccBCF a b hab.le (f j) x ∂(μ j) :=
      integral_fintype_prod_eq_prod (fun j x ↦ clampIccBCF a b hab.le (f j) x)
    have hsum := (hind f).add hprod_ces
    simp only [sub_add_cancel, zero_add] at hsum
    rwa [hint_eq]
  have hlin_tendsto : ∀ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Fin k → C(ℝ, ℝ)),
      Tendsto (fun N ↦ cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N) atTop
        (𝓝 (∫ y, (∑ i, c i * ∏ j, clampIccBCF a b hab.le (f i j) (y j)) ∂μprod)) := by
    intro m c f
    have hces_eq : (fun N ↦ cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N) =
        fun N ↦ ∑ i : Fin m, c i * cesaroAvg (fun n ↦ ∏ j, f i j (v j n)) N := by
      ext N; simp_rw [cesaroAvg_def, Finset.sum_comm (s := Finset.range N), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [← Finset.mul_sum]; ring
    have hint_eq : ∫ y, (∑ i, c i * ∏ j, clampIccBCF a b hab.le (f i j) (y j)) ∂μprod =
        ∑ i, c i * ∫ y, (∏ j, clampIccBCF a b hab.le (f i j) (y j)) ∂μprod := by
      have hint_term : ∀ i,
          Integrable (fun y : Fin k → ℝ ↦ c i * ∏ j, clampIccBCF a b hab.le (f i j) (y j))
            μprod := fun i ↦
        Integrable.const_mul
          (Integrable.fintype_prod fun j ↦ (clampIccBCF a b hab.le (f i j)).integrable (μ j)) _
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hces_eq, hint_eq]
    exact tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ (hprod_tendsto (f i)).const_mul (c i)
  have h_emp_ces : ∀ n, ∫ y, (g : (Fin k → ℝ) → ℝ) y
      ∂(empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)) =
      cesaroAvg (fun m ↦ g (fun j ↦ v j m)) (n + 1) := fun n ↦
    integral_empProb (fun m j ↦ v j m) n (g : C(Fin k → ℝ, ℝ))
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [h_emp_ces]
  rw [← tendsto_cesaroAvg_iff_succ, Metric.tendsto_atTop]
  intro ε hε
  let g_K : C((Fin k → Set.Icc a b), ℝ) :=
    ⟨fun y ↦ g (fun j ↦ (y j : ℝ)),
      g.continuous.comp (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))⟩
  obtain ⟨m, c, f, happrox⟩ := prod_algebra_dense_Icc g_K (by positivity : (0 : ℝ) < ε / 3)
  let Φ : (Fin k → ℝ) → ℝ := fun y ↦ ∑ i, c i * ∏ j, clampIccBCF a b hab.le (f i j) (y j)
  have hΦ_K : ∀ y ∈ K, |g y - Φ y| < ε / 3 := by
    intro y hy
    let y' : Fin k → Set.Icc a b := fun j ↦ ⟨y j, hy j (Set.mem_univ j)⟩
    have hΦ_eq : Φ y = ∑ i : Fin m, c i * ∏ j : Fin k, f i j (y' j : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
      refine Finset.prod_congr rfl fun j _ ↦
        clampIccBCF_of_mem hab.le (f i j) (hy j (Set.mem_univ j))
    simpa [g_K, y', hΦ_eq] using happrox y'
  have hΦ_int : Integrable Φ μprod :=
    integrable_finsetSum _ fun i _ ↦ Integrable.const_mul
      (Integrable.fintype_prod fun j ↦ (clampIccBCF a b hab.le (f i j)).integrable (μ j)) _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hlin_tendsto m c f) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hΦ_v : ∀ n, ∑ i, c i * ∏ j, f i j (v j n) = Φ (fun j ↦ v j n) := fun n ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
    refine Finset.prod_congr rfl fun j _ ↦ (clampIccBCF_of_mem hab.le (f i j) (hv j n)).symm
  have h1 : |cesaroAvg (fun n ↦ g (fun j ↦ v j n)) N -
      cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N| ≤ ε / 3 := by
    rw [← cesaroAvg_sub]
    calc |cesaroAvg (fun n ↦ g (fun j ↦ v j n) - ∑ i, c i * ∏ j, f i j (v j n)) N|
        ≤ cesaroAvg (fun n ↦ |g (fun j ↦ v j n) - ∑ i, c i * ∏ j, f i j (v j n)|) N := by
          rw [cesaroAvg_def, cesaroAvg_def, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ε / 3 := by
          refine cesaroAvg_le_const (by positivity) (fun n ↦ ?_) N
          rw [hΦ_v n]; exact (hΦ_K _ fun j _ ↦ hv j n).le
  have h2 : |cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N - ∫ y, Φ y ∂μprod| < ε / 3 :=
    Real.dist_eq _ _ ▸ hN₀ N ((le_max_left N₀ 1).trans hN)
  have h3 : |(∫ y, Φ y ∂μprod) - (∫ y, (g : (Fin k → ℝ) → ℝ) y ∂μprod)| ≤ ε / 3 := by
    rw [← integral_sub hΦ_int (g.integrable μprod)]
    calc |∫ y, Φ y - g y ∂μprod|
        ≤ ∫ y, |Φ y - g y| ∂μprod := abs_integral_le_integral_abs
      _ ≤ ∫ _y, ε / 3 ∂μprod := by
          refine integral_mono_ae (hΦ_int.sub (g.integrable μprod)).abs (integrable_const _) ?_
          filter_upwards [hμprod_ae_K] with y hy
          rw [abs_sub_comm]; exact (hΦ_K y hy).le
      _ = ε / 3 := by simp
  rw [Real.dist_eq]
  have htri : |cesaroAvg (fun n ↦ g (fun j ↦ v j n)) N - ∫ y, (g : (Fin k → ℝ) → ℝ) y ∂μprod| ≤
      |cesaroAvg (fun n ↦ g (fun j ↦ v j n)) N -
          cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N| +
        |cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N - ∫ y, Φ y ∂μprod| +
        |(∫ y, Φ y ∂μprod) - (∫ y, (g : (Fin k → ℝ) → ℝ) y ∂μprod)| := by
    have h12 := abs_sub_le (cesaroAvg (fun n ↦ g (fun j ↦ v j n)) N)
      (cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N) (∫ y, (g : (Fin k → ℝ) → ℝ) y ∂μprod)
    have h23 := abs_sub_le (cesaroAvg (fun n ↦ ∑ i, c i * ∏ j, f i j (v j n)) N)
      (∫ y, Φ y ∂μprod) (∫ y, (g : (Fin k → ℝ) → ℝ) y ∂μprod)
    linarith
  exact lt_of_le_of_lt htri (by linarith)

/-- If sequences `v : Fin k → ℕ+ → ℝ` in `[a, b]` (`a < b`) have continuous asymptotic
distribution functions `F_marg` and are statistically independent, then they have joint
asymptotic distribution function `x ↦ ∏ j, F_marg j (x j)`. -/
theorem hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent {k : ℕ} {a b : ℝ}
    (hab : a < b) {v : Fin k → ℕ+ → ℝ} (hv : ∀ j n, v j n ∈ Set.Icc a b)
    {F_marg : Fin k → ℝ → ℝ} (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j))
    (hind : AreStatisticallyIndependent v) :
    HasJointAsymptoticDistFun v (fun x ↦ ∏ j, F_marg j (x j)) := by
  let μ := margMeas hv hFj hFj_cont
  have : ∀ j, IsProbabilityMeasure (μ j) := isProb_margMeas hv hFj hFj_cont
  have : ∀ j, NullSingletonClass (μ j) := nullSing_margMeas hv hFj hFj_cont
  let μprod : Measure (Fin k → ℝ) := Measure.pi μ
  have : IsProbabilityMeasure μprod := Measure.pi.instIsProbabilityMeasure μ
  have hlim := empirical_joint_tendsto_of_independent hab hv hFj hFj_cont hind
  refine ⟨fun j ↦ ⟨⟨a, fun _ ⟨n, hn⟩ ↦ hn ▸ (hv j n).1⟩,
    ⟨b, fun _ ⟨n, hn⟩ ↦ hn ▸ (hv j n).2⟩⟩, fun x ↦ ?_⟩
  let B : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦ Set.Iio (x j)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have hB_pi := pi_measure_Iio_and_frontier μ x
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim
    (by simpa [μprod] using hB_pi.2)
  have hreal : Tendsto (fun n ↦ (empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)).real B)
      atTop (𝓝 (μprod.real B)) := by
    have ht := NNReal.tendsto_coe.mpr hprob
    have hL : (fun n ↦ ((empProb (fun m j ↦ v j m) n) B : ℝ)) =
        fun n ↦ (empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)).real B := by
      ext n; exact (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
    have hR : ((μprod.toProbabilityMeasure) B : ℝ) = μprod.real B :=
      (ProbabilityMeasure.measureReal_eq_coe_coeFn μprod.toProbabilityMeasure B).symm
    rwa [hL, hR] at ht
  have hpre : (fun n j ↦ v j n) ⁻¹' B = ⋂ j, (v j) ⁻¹' Set.Iio (x j) := by ext n; simp [B]
  have hμB_real : μprod.real B = ∏ j, F_marg j (x j) := by
    rw [Measure.real, hB_pi.1, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
    exact toStieltjesFun_measureReal_Iio hb.1 (hFj_cont j) hb.2.1 (x j)
  simp_rw [empProb_apply_real (fun m j ↦ v j m) _ hB_meas, hpre, hμB_real] at hreal
  rw [← tendsto_cesaroAvg_iff_succ] at hreal
  exact mem_asymptoticDensitySystem_and_eq_of_tendsto hreal

private lemma rect_density_of_joint_eq_prod {k : ℕ} {v : Fin k → ℕ+ → ℝ}
    {F : (Fin k → ℝ) → ℝ} (hF : HasJointAsymptoticDistFun v F)
    {F_marg : Fin k → ℝ → ℝ} (hprod : ∀ x : Fin k → ℝ, F x = ∏ j, F_marg j (x j))
    {c d : Fin k → ℝ} (hcd : ∀ j, c j ≤ d j) :
    (⋂ j, (v j) ⁻¹' Set.Ico (c j) (d j)) ∈ asymptoticDensitySystem ∧
      asymptoticDensity (⋂ j, (v j) ⁻¹' Set.Ico (c j) (d j)) =
        ∏ j, (F_marg j (d j) - F_marg j (c j)) := by
  let E (s : Finset (Fin k)) (e : Fin k → ℝ) : Set ℕ+ :=
    {n | (∀ j ∈ s, v j n ∈ Set.Ico (c j) (d j)) ∧ (∀ j ∉ s, v j n < e j)}
  have h_ind : ∀ (s : Finset (Fin k)) (e : Fin k → ℝ),
      E s e ∈ asymptoticDensitySystem ∧
        asymptoticDensity (E s e) =
          (∏ j ∈ s, (F_marg j (d j) - F_marg j (c j))) * ∏ j ∉ s, F_marg j (e j) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      intro e
      have hE : E ∅ e = ⋂ j, (v j) ⁻¹' Set.Iio (e j) := by ext n; simp [E]
      rw [hE]; simpa [hprod e] using hF.2 e
    | @insert j₀ s hj₀ ih =>
      intro e
      let ed := Function.update e j₀ (d j₀)
      let ec := Function.update e j₀ (c j₀)
      have hed := ih ed; have hec := ih ec
      have hsub : E s ec ⊆ E s ed := by
        intro n ⟨h1, h2⟩; refine ⟨h1, fun j hj ↦ ?_⟩
        by_cases hjj : j = j₀
        · subst hjj
          have hj_c : v j n < c j := by
            have := h2 j hj
            simpa only [ec, Function.update_self] using this
          have hj_d : v j n < d j := lt_of_lt_of_le hj_c (hcd j)
          simpa only [ed, Function.update_self]
        · have hj_e : v j n < e j := by
            have := h2 j hj
            simpa only [ec, Function.update_of_ne hjj] using this
          simpa only [ed, Function.update_of_ne hjj]
      have hsdiff_eq : E s ed \ E s ec = E (insert j₀ s) e := by
        ext n; simp only [E, Set.mem_sdiff, mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          refine ⟨?_, fun j hj ↦ ?_⟩
          · rintro j (rfl | hj)
            · refine ⟨?_, by simpa only [ed, Function.update_self] using h2 j hj₀⟩
              by_contra hlt; apply hnot
              refine ⟨h1, fun i hi ↦ ?_⟩
              by_cases hii : i = j
              · subst hii; simpa only [ec, Function.update_self] using not_le.mp hlt
              · have := h2 i hi
                simpa only [ed, Function.update_of_ne hii, ec] using this
            · exact h1 j hj
          · have hjj : j ≠ j₀ := fun h ↦ hj (Or.inl h)
            have hjns : j ∉ s := fun h ↦ hj (Or.inr h)
            simpa only [ed, Function.update_of_ne hjj] using h2 j hjns
        · rintro ⟨h1, h2⟩
          have hj0_mem := h1 j₀ (Or.inl rfl)
          refine ⟨⟨fun j hj ↦ h1 j (Or.inr hj), fun j hj ↦ ?_⟩, ?_⟩
          · by_cases hjj : j = j₀
            · subst hjj; simpa only [ed, Function.update_self] using hj0_mem.2
            · simpa only [ed, Function.update_of_ne hjj] using h2 j (by simp [hjj, hj])
          · rintro ⟨_, h2c⟩
            have := h2c j₀ hj₀; simp only [ec, Function.update_self] at this
            exact not_lt.mpr hj0_mem.1 this
      have hsdiff := mem_asymptoticDensitySystem_sdiff hec.1 hed.1 hsub
      rw [hsdiff_eq] at hsdiff
      refine ⟨hsdiff.1, ?_⟩
      rw [hsdiff.2, hed.2, hec.2]
      have huniv : Finset.univ \ s = insert j₀ (Finset.univ \ insert j₀ s) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
        constructor
        · intro hj; by_cases h : j = j₀ <;> simp [h, hj]
        · rintro (rfl | ⟨_, hj⟩); · exact hj₀
          · exact hj
      have hprod_upd (val : ℝ) : ∏ j ∉ s, F_marg j (Function.update e j₀ val j) =
          F_marg j₀ val * ∏ j ∉ insert j₀ s, F_marg j (e j) := by
        change (∏ j ∈ Finset.univ \ s, F_marg j (Function.update e j₀ val j)) =
          F_marg j₀ val * ∏ j ∈ Finset.univ \ insert j₀ s, F_marg j (e j)
        rw [huniv, Finset.prod_insert (by simp)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjj : j ≠ j₀ := (Finset.mem_sdiff.mp hj).2 |> fun h ↦ fun heq ↦ h (by simp [heq])
          simp [hjj]
      rw [hprod_upd (d j₀), hprod_upd (c j₀), Finset.prod_insert hj₀]
      ring
  have hE_univ : E Finset.univ (fun _ ↦ 0) = ⋂ j, (v j) ⁻¹' Set.Ico (c j) (d j) := by
    ext n; simp [E]
  simpa [hE_univ] using h_ind Finset.univ (fun _ ↦ 0)

/-- Characterization of statistical independence (`\ref{INDEP}`, Point 4):
If `v : Fin k → ℕ+ → ℝ` take values in `[a, b]` (`a < b`), have continuous marginal asymptotic
distribution functions `F_marg j`, and have joint asymptotic distribution function `F`, then `v`
is statistically independent if and only if `F x = ∏ j, F_marg j (x j)` for all `x`. -/
theorem areStatisticallyIndependent_iff_joint_eq_prod {k : ℕ} {a b : ℝ} (hab : a < b)
    {v : Fin k → ℕ+ → ℝ} (hv : ∀ j n, v j n ∈ Set.Icc a b)
    {F : (Fin k → ℝ) → ℝ} (hF : HasJointAsymptoticDistFun v F)
    {F_marg : Fin k → ℝ → ℝ} (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j)) :
    AreStatisticallyIndependent v ↔ ∀ x : Fin k → ℝ, F x = ∏ j, F_marg j (x j) := by
  constructor
  · intro hind x
    have hj :=
      hasJointAsymptoticDistFun_prod_of_areStatisticallyIndependent hab hv hFj hFj_cont hind
    rw [← (hF.2 x).2, (hj.2 x).2]
  · intro hprod
    let μ := margMeas hv hFj hFj_cont
    have : ∀ j, IsProbabilityMeasure (μ j) := isProb_margMeas hv hFj hFj_cont
    let μprod : Measure (Fin k → ℝ) := Measure.pi μ
    have : IsProbabilityMeasure μprod := Measure.pi.instIsProbabilityMeasure μ
    let μprodProb : ProbabilityMeasure (Fin k → ℝ) := μprod.toProbabilityMeasure
    let S : Set (Set (Fin k → ℝ)) := Set.range
      (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ Set.pi Set.univ fun j ↦ Set.Ico (p.1 j) (p.2 j))
    have hS_pi : IsPiSystem S := by
      rintro _ ⟨⟨c₁, d₁⟩, rfl⟩ _ ⟨⟨c₂, d₂⟩, rfl⟩ _
      refine ⟨(fun j ↦ max (c₁ j) (c₂ j), fun j ↦ min (d₁ j) (d₂ j)), ?_⟩
      ext y; simp only [mem_inter_iff, Set.mem_pi, mem_univ, mem_Ico, forall_true_left,
        lt_min_iff, max_le_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ ⟨(h j).1.1, (h j).2.1⟩, fun j ↦ ⟨(h j).1.2, (h j).2.2⟩⟩,
        fun h j ↦ ⟨⟨(h.1 j).1, (h.2 j).1⟩, ⟨(h.1 j).2, (h.2 j).2⟩⟩⟩
    have hS_meas : ∀ s ∈ S, MeasurableSet s := by
      rintro _ ⟨⟨c, d⟩, rfl⟩; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hS_nhds : ∀ (u : Set (Fin k → ℝ)), IsOpen u → ∀ y ∈ u,
        ∃ s ∈ S, s ∈ 𝓝 y ∧ s ⊆ u := by
      intro u hu y hy
      rw [Metric.isOpen_iff] at hu
      obtain ⟨ε, hε, hball⟩ := hu y hy
      refine ⟨Set.pi Set.univ fun j ↦ Set.Ico (y j - ε / 2) (y j + ε / 2),
        ⟨(fun j ↦ y j - ε / 2, fun j ↦ y j + ε / 2), rfl⟩, ?_, ?_⟩
      · exact mem_nhds_iff.mpr ⟨Set.pi Set.univ fun j ↦ Set.Ioo (y j - ε / 2) (y j + ε / 2),
          fun z hz j hj ↦ Set.Ioo_subset_Ico_self (hz j hj),
          isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
          fun j _ ↦ ⟨by linarith, by linarith⟩⟩
      · intro z hz; refine hball ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro j; rw [Real.dist_eq, abs_lt]
        have hzj := hz j (Set.mem_univ j)
        exact ⟨by linarith [hzj.1], by linarith [hzj.2]⟩
    have hconv : Tendsto (empProb (fun n j ↦ v j n)) atTop (𝓝 μprodProb) := by
      refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hS_pi hS_meas hS_nhds ?_
      rintro _ ⟨⟨c, d⟩, rfl⟩
      by_cases hcd : ∀ j, c j ≤ d j
      · have hrect := rect_density_of_joint_eq_prod hF hprod hcd
        have ht := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem hrect.1
        have hpre : (fun n j ↦ v j n) ⁻¹' (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)) =
            ⋂ j, (v j) ⁻¹' Set.Ico (c j) (d j) := by ext n; simp
        rw [← hpre] at ht
        have hdens_val : asymptoticDensity ((fun n j ↦ v j n) ⁻¹'
            (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j))) =
            ∏ j, (F_marg j (d j) - F_marg j (c j)) := by
          rw [hpre, hrect.2]
        rw [hdens_val, tendsto_cesaroAvg_iff_succ] at ht
        have hμ_rect : (μprodProb (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)) : ℝ) =
            ∏ j, (F_marg j (d j) - F_marg j (c j)) := by
          have h1 : (μprodProb (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)) : ℝ) =
              μprod.real (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)) := rfl
          rw [h1, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
          exact toStieltjesFun_measureReal_Ico hb.1 (hFj_cont j) (hcd j)
        rw [← NNReal.tendsto_coe, hμ_rect]
        refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
        have he := empProb_apply_real (fun m j ↦ v j m) n
          (S := Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j))
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
        change cesaroAvg (((fun n j ↦ v j n) ⁻¹'
          Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)).indicator
          (fun _ ↦ (1 : ℝ))) (n + 1) =
          (empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)).real
            (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j))
        exact he.symm
      · push Not at hcd
        obtain ⟨j₀, hj₀⟩ := hcd
        have hemp : (Set.pi Set.univ fun j ↦ Set.Ico (c j) (d j)) = ∅ := by
          ext y
          simp only [Set.mem_pi, mem_empty_iff_false, iff_false]
          intro h
          have hmem := h j₀ (Set.mem_univ j₀)
          exact not_lt.mpr (hmem.1.trans_lt hmem.2).le hj₀
        simp [hemp]
    intro f
    let g_bcf : (Fin k → ℝ) →ᵇ ℝ :=
      ⟨⟨fun y ↦ ∏ j, clampIccBCF a b hab.le (f j) (y j), by fun_prop⟩, by
        let M : Fin k → ℝ := fun j ↦ ‖clampIccBCF a b hab.le (f j)‖
        refine ⟨2 * ∏ j, M j, fun x y ↦ ?_⟩
        have hbd (z : Fin k → ℝ) : |∏ j, clampIccBCF a b hab.le (f j) (z j)| ≤ ∏ j, M j := by
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          exact BoundedContinuousFunction.norm_coe_le_norm (clampIccBCF a b hab.le (f j)) (z j)
        calc dist (∏ j, clampIccBCF a b hab.le (f j) (x j))
              (∏ j, clampIccBCF a b hab.le (f j) (y j))
            ≤ |∏ j, clampIccBCF a b hab.le (f j) (x j)| +
              |∏ j, clampIccBCF a b hab.le (f j) (y j)| := dist_le_norm_add_norm _ _
          _ ≤ 2 * ∏ j, M j := by linarith [hbd x, hbd y]⟩
    have hg_tendsto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) g_bcf
    have h_lhs : ∀ n, ∫ y, (g_bcf : (Fin k → ℝ) → ℝ) y
        ∂(empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)) =
        cesaroAvg (fun m ↦ ∏ j, f j (v j m)) (n + 1) := fun n ↦ by
      change ∫ y, (g_bcf : C(Fin k → ℝ, ℝ)) y
        ∂(empProb (fun m j ↦ v j m) n : Measure (Fin k → ℝ)) = _
      rw [integral_empProb (fun m j ↦ v j m) n (g_bcf : C(Fin k → ℝ, ℝ))]
      congr 1; ext m
      change ∏ j, clampIccBCF a b hab.le (f j) (v j m) = ∏ j, f j (v j m)
      refine Finset.prod_congr rfl fun j _ ↦ clampIccBCF_of_mem hab.le (f j) (hv j m)
    have h_rhs : ∫ y, (g_bcf : (Fin k → ℝ) → ℝ) y ∂μprod = ∏ j, ∫ x, f j x ∂(μ j) := by
      calc ∫ y, (g_bcf : (Fin k → ℝ) → ℝ) y ∂μprod
          = ∏ j, ∫ x, clampIccBCF a b hab.le (f j) x ∂(μ j) :=
            integral_fintype_prod_eq_prod (fun j x ↦ clampIccBCF a b hab.le (f j) x)
        _ = ∏ j, ∫ x, f j x ∂(μ j) := by
            refine Finset.prod_congr rfl fun j _ ↦ integral_congr_ae ?_
            have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
            exact (ae_mem_Icc_of_toStieltjesFun hb.1 (hFj_cont j) hb.2.1 hb.2.2).mono
              fun x hx ↦ clampIccBCF_of_mem hab.le (f j) hx
    simp only [μprodProb, Measure.coe_toProbabilityMeasure] at hg_tendsto
    simp_rw [h_lhs, h_rhs] at hg_tendsto
    rw [← tendsto_cesaroAvg_iff_succ] at hg_tendsto
    have h_marg_prod : Tendsto (fun N ↦ ∏ j, cesaroAvg (fun n ↦ f j (v j n)) N) atTop
        (𝓝 (∏ j, ∫ x, f j x ∂(μ j))) := by
      refine tendsto_finset_prod' Finset.univ _ _ fun j _ ↦ ?_
      have hb := marginals_bounds_of_Icc (hv j) (hFj_cont j) (hFj j)
      exact (hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral hab (hv j) (hFj_cont j)
        hb.1 hb.2.1 hb.2.2).mp (hFj j) (f j)
    simpa using hg_tendsto.sub h_marg_prod

/-- Repaired Point 5: If `k ≥ 1` and `v : Fin k → ℕ+ → ℝ` take values in `[a, b]` (`a < b`),
have continuous asymptotic distribution functions `F_marg j`, and are statistically independent,
then the sum sequence `n ↦ ∑ j, v j n` has a continuous asymptotic distribution function. -/
theorem hasAsymptoticDistFun_sum_of_areStatisticallyIndependent {k : ℕ} (hk : 0 < k)
    {a b : ℝ} (hab : a < b) {v : Fin k → ℕ+ → ℝ} (hv : ∀ j n, v j n ∈ Set.Icc a b)
    {F_marg : Fin k → ℝ → ℝ} (hFj : ∀ j, HasAsymptoticDistFun (v j) (F_marg j))
    (hFj_cont : ∀ j, Continuous (F_marg j))
    (hind : AreStatisticallyIndependent v) :
    ∃ F_sum : ℝ → ℝ, Continuous F_sum ∧ HasAsymptoticDistFun (fun n ↦ ∑ j, v j n) F_sum := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  let μ := margMeas hv hFj hFj_cont
  have : ∀ j, IsProbabilityMeasure (μ j) := isProb_margMeas hv hFj hFj_cont
  have : ∀ j, NullSingletonClass (μ j) := nullSing_margMeas hv hFj hFj_cont
  let μprod : Measure (Fin (m + 1) → ℝ) := Measure.pi μ
  have : IsProbabilityMeasure μprod := Measure.pi.instIsProbabilityMeasure μ
  let S : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ ∑ j, y j
  have hS_cont : Continuous S := by fun_prop
  let μsum : Measure ℝ := μprod.map S
  have : IsProbabilityMeasure μsum := inferInstance
  have : NullSingletonClass μsum := by
    refine ⟨fun x ↦ ?_⟩
    rw [Measure.map_apply hS_cont.measurable (measurableSet_singleton x)]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hpre : S ⁻¹' {x} =
        e '' {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_image, Prod.exists, mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨y 0, fun i ↦ y i.succ, ?_, ?_⟩
        · simpa [S, Fin.sum_univ_succ] using hy
        · ext j; cases j using Fin.cases with
          | zero => simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          | succ i => simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · rintro ⟨y₀, yrest, hsum, rfl⟩
        simpa [S, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ] using hsum
    dsimp only [μprod]
    rw [hpre, ← hmp.map_eq, Measure.map_apply e.measurable (by
      rw [← hpre]; exact hS_cont.measurable (measurableSet_singleton x))]
    have himg : e ⁻¹' (e '' {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x}) =
        {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x} :=
      e.injective.preimage_image _
    have hmeas_set : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x} := by
      have hc : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ p.1 + ∑ i : Fin m, p.2 i) := by fun_prop
      exact hc.measurable (measurableSet_singleton x)
    rw [himg, Measure.prod_apply_symm hmeas_set]
    have hzero : ∀ yrest : Fin m → ℝ,
        μ 0 ((fun y₀ : ℝ ↦ (y₀, yrest)) ⁻¹'
          {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x}) = 0 := by
      intro yrest
      have hslice : (fun y₀ : ℝ ↦ (y₀, yrest)) ⁻¹'
          {p : ℝ × (Fin m → ℝ) | p.1 + ∑ i : Fin m, p.2 i = x} =
          {x - ∑ i : Fin m, yrest i} := by
        ext y₀; simp [eq_sub_iff_add_eq]
      rw [hslice]; exact measure_singleton _
    exact (lintegral_eq_zero_iff (_root_.measurable_measure_prodMk_right hmeas_set)).mpr
      (Eventually.of_forall hzero)
  have hF_cont : Continuous (ProbabilityTheory.cdf μsum) := Measure.continuous_cdf_of_noAtoms μsum
  refine ⟨ProbabilityTheory.cdf μsum, hF_cont, ?_⟩
  have hlim_joint := empirical_joint_tendsto_of_independent hab hv hFj hFj_cont hind
  have hlim_map : Tendsto (fun n ↦ (empProb (fun k j ↦ v j k) n).map S)
      atTop (𝓝 (μprod.toProbabilityMeasure.map S)) :=
    (ProbabilityMeasure.continuous_map hS_cont).continuousAt.tendsto.comp hlim_joint
  have h_emp_eq : ∀ n, (empProb (fun k j ↦ v j k) n).map S =
      empProb (fun k ↦ ∑ j, v j k) n := by
    intro n; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    ext s hs
    rw [Measure.map_apply hS_cont.measurable hs,
      empProb, empProb, TauCeti.Probability.empiricalMeasure_apply (hs.preimage hS_cont.measurable),
      TauCeti.Probability.empiricalMeasure_apply hs]
    rfl
  simp_rw [h_emp_eq] at hlim_map
  refine ⟨⟨(m + 1 : ℝ) * a, fun _ ⟨n, hn⟩ ↦ ?_⟩, ⟨(m + 1 : ℝ) * b, fun _ ⟨n, hn⟩ ↦ ?_⟩, ?_⟩
  · rw [← hn]
    calc (m + 1 : ℝ) * a = ∑ _j : Fin (m + 1), a := by simp
      _ ≤ ∑ j : Fin (m + 1), v j n := Finset.sum_le_sum fun j _ ↦ (hv j n).1
  · rw [← hn]
    calc ∑ j : Fin (m + 1), v j n ≤ ∑ _j : Fin (m + 1), b :=
          Finset.sum_le_sum fun j _ ↦ (hv j n).2
      _ = (m + 1 : ℝ) * b := by simp
  · intro x
    have hfront : μprod.toProbabilityMeasure.map S (frontier (Set.Iio x)) = 0 := by
      change (μsum (frontier (Set.Iio x))).toNNReal = 0
      rw [frontier_Iio, measure_singleton x, ENNReal.toNNReal_zero]
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim_map hfront
    have hreal : Tendsto (fun n ↦ (empProb (fun k ↦ ∑ j, v j k) n : Measure ℝ).real (Set.Iio x))
        atTop (𝓝 (μsum.real (Set.Iio x))) := by
      have ht := NNReal.tendsto_coe.mpr hprob
      have hL : (fun n ↦ ((empProb (fun k ↦ ∑ j, v j k) n) (Set.Iio x) : ℝ)) =
          fun n ↦ (empProb (fun k ↦ ∑ j, v j k) n : Measure ℝ).real (Set.Iio x) := by
        ext n; exact (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
      have hR : ((μprod.toProbabilityMeasure.map S) (Set.Iio x) : ℝ) = μsum.real (Set.Iio x) := by
        simpa [μsum] using
          (ProbabilityMeasure.measureReal_eq_coe_coeFn (μprod.toProbabilityMeasure.map S)
            (Set.Iio x)).symm
      rwa [hL, hR] at ht
    have hcdf : μsum.real (Set.Iio x) = ProbabilityTheory.cdf μsum x := by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
    simp_rw [empProb_apply_real (fun k ↦ ∑ j, v j k) _ measurableSet_Iio, hcdf] at hreal
    rw [← tendsto_cesaroAvg_iff_succ] at hreal
    exact mem_asymptoticDensitySystem_and_eq_of_tendsto hreal

end Papers.arxiv_2205_15365
