module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2202_03858.AdmissiblePortfolios

/-!
# Expected and Worst-Case Logarithmic Growth and Proportional Transaction-Cost Reduction

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
one-period and multi-period expected logarithmic growth rate, worst-case expected log-growth over
distributional ambiguity sets, concavity, continuity, Weierstrass attainment on compact strictly
solvent domains, and the $2n$-asset split-variable reduction for proportional transaction costs
from Section 2.5 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting
Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `scenarioLogReturn`, `expectedLogGrowthRate`, `worstCaseLogGrowth`,
  `bddBelow_image_expectedLogGrowthRate`, `worstCaseLogGrowth_le_of_mem`, `le_worstCaseLogGrowth`.
- `samplePathReturns`, `expectedLogGrowthRate_eq_samplePath_mean`,
  `integrable_realizedLogWealthGrowth_of_identDistrib`,
  `expectedLogGrowthRate_eq_integral_of_identDistrib`, `expectedLogGrowthRate_eq_integral_of_pmf`.
- `concaveOn_scenarioLogReturn`, `concaveOn_expectedLogGrowthRate`, `concaveOn_worstCaseLogGrowth`,
  `abs_worstCaseLogGrowth_sub_le`, `continuousOn_scenarioLogReturn`,
  `continuousOn_expectedLogGrowthRate`, `continuousOn_worstCaseLogGrowth`,
  `exists_isMaxOn_worstCaseLogGrowth`.
- `feeAdjustedLogGrowthRate`, `transaction_cost_shifts_optimum_counterexample`,
  `splitFeeScenarios`, `sum_mul_feeAdjustedReturn_eq_sum_splitFeeScenarios`,
  `feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios`,
  `exists_twoAsset_admissible_robust_maximizer`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 2.5 (, Footnote 5, and Remark 2.2,
    `lines 480–517`): `scenarioLogReturn`, `expectedLogGrowthRate`, `worstCaseLogGrowth`,
    `expectedLogGrowthRate_eq_samplePath_mean`, `expectedLogGrowthRate_eq_integral_of_identDistrib`,
    `expectedLogGrowthRate_eq_integral_of_pmf`, `concaveOn_expectedLogGrowthRate`,
    `concaveOn_worstCaseLogGrowth`, `continuousOn_worstCaseLogGrowth`,
    `exists_isMaxOn_worstCaseLogGrowth`, `feeAdjustedLogGrowthRate`,
    `transaction_cost_shifts_optimum_counterexample`, `splitFeeScenarios`,
    `feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios`.

## Formalization Notes

- Footnote 5 (`main.tex:484`) and Remark 2.2(iv) (`main.tex:515`) state that proportional
  transaction costs leave the optimal portfolio weight vector $K$ unchanged;
  `transaction_cost_shifts_optimum_counterexample` proves that positive transaction costs can
  strictly shift the unique log-optimal weight, while
  `feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios` establishes the exact
  $2n$-asset split-coordinate equivalence.
-/

open MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 4. Expected Log-Growth, Worst-Case Log-Growth, and Transaction-Cost Reduction -/

/-- Logarithmic gross portfolio return `log (1 + ∑ i, K i * x j i)` in market scenario `j`. -/
noncomputable def scenarioLogReturn {m n : ℕ} (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ)
    (j : Fin m) : ℝ := Real.log (1 + ∑ i, K i * x j i)

theorem scenarioLogReturn_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (j : Fin m) :
    scenarioLogReturn x K j = Real.log (1 + ∑ i, K i * x j i) := rfl

@[simp, grind =] theorem scenarioLogReturn_zero {m n : ℕ} (x : Fin m → Fin n → ℝ) (j : Fin m) :
    scenarioLogReturn x 0 j = 0 := by simp [scenarioLogReturn]

/-- Expected one-period logarithmic growth rate `∑ j, p j * scenarioLogReturn x K j` under
discrete scenario distribution `p`. -/
noncomputable def expectedLogGrowthRate {m n : ℕ} (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    (K : Fin n → ℝ) : ℝ := ∑ j, p j * scenarioLogReturn x K j

theorem expectedLogGrowthRate_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    (K : Fin n → ℝ) : expectedLogGrowthRate x p K = ∑ j, p j * scenarioLogReturn x K j := rfl

@[simp, grind =] theorem expectedLogGrowthRate_zero {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (p : Fin m → ℝ) : expectedLogGrowthRate x p 0 = 0 := by simp [expectedLogGrowthRate]

/-- Worst-case expected logarithmic growth rate `inf_{p ∈ Pset} expectedLogGrowthRate x p K`
over a distributional ambiguity set `Pset`. -/
noncomputable def worstCaseLogGrowth {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (Pset : Set (Fin m → ℝ)) (K : Fin n → ℝ) : ℝ :=
  sInf ((fun p ↦ expectedLogGrowthRate x p K) '' Pset)

theorem worstCaseLogGrowth_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (Pset : Set (Fin m → ℝ))
    (K : Fin n → ℝ) :
    worstCaseLogGrowth x Pset K = sInf ((fun p ↦ expectedLogGrowthRate x p K) '' Pset) := rfl

/-- When `Pset ⊆ Optimization.probSimplex m`, `(fun p ↦ expectedLogGrowthRate x p K) '' Pset` is
bounded below. -/
theorem bddBelow_image_expectedLogGrowthRate {m n : ℕ} (x : Fin m → Fin n → ℝ)
    {Pset : Set (Fin m → ℝ)} (hPsub : Pset ⊆ Optimization.probSimplex m) (K : Fin n → ℝ) :
    BddBelow ((fun p ↦ expectedLogGrowthRate x p K) '' Pset) := by
  refine ⟨-∑ j, |scenarioLogReturn x K j|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp_mem := hPsub hp
  refine neg_le_of_abs_le ?_; dsimp only; rw [expectedLogGrowthRate_def]
  calc
    |∑ j, p j * scenarioLogReturn x K j|
        ≤ ∑ j, |p j * scenarioLogReturn x K j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, p j * |scenarioLogReturn x K j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp_mem.1 j)]
    _ ≤ ∑ j, 1 * |scenarioLogReturn x K j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Optimization.probSimplex_le_one hp_mem j) (abs_nonneg _)
    _ = ∑ j, |scenarioLogReturn x K j| := by simp

/-- For every `p ∈ Pset` with `Pset ⊆ Optimization.probSimplex m`, `worstCaseLogGrowth x Pset K`
bounds `expectedLogGrowthRate x p K` from below. -/
theorem worstCaseLogGrowth_le_of_mem {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {Pset : Set (Fin m → ℝ)} (hPsub : Pset ⊆ Optimization.probSimplex m) {p : Fin m → ℝ}
    (hp : p ∈ Pset) (K : Fin n → ℝ) :
    worstCaseLogGrowth x Pset K ≤ expectedLogGrowthRate x p K :=
  csInf_le (bddBelow_image_expectedLogGrowthRate x hPsub K) ⟨p, hp, rfl⟩

/-- Greatest-lower-bound characterization for `worstCaseLogGrowth` on a nonempty `Pset`. -/
theorem le_worstCaseLogGrowth {m n : ℕ} {x : Fin m → Fin n → ℝ} {Pset : Set (Fin m → ℝ)}
    (hPne : Pset.Nonempty) {K : Fin n → ℝ} {c : ℝ}
    (hc : ∀ p ∈ Pset, c ≤ expectedLogGrowthRate x p K) :
    c ≤ worstCaseLogGrowth x Pset K := by
  rw [worstCaseLogGrowth_def]
  refine le_csInf (hPne.image _) ?_; rintro _ ⟨p, hp, rfl⟩; exact hc p hp

/-- Return sequence on `ℕ` induced by a finite-horizon discrete sample path `ω : Fin N → Fin m`,
padded with `0` beyond stage `N`. -/
def samplePathReturns {m n N : ℕ} (x : Fin m → Fin n → ℝ) (ω : Fin N → Fin m) (t : ℕ) :
    Fin n → ℝ := if ht : t < N then x (ω ⟨t, ht⟩) else 0

theorem samplePathReturns_def {m n N : ℕ} (x : Fin m → Fin n → ℝ) (ω : Fin N → Fin m) (t : ℕ) :
    samplePathReturns x ω t = if ht : t < N then x (ω ⟨t, ht⟩) else 0 := rfl

@[simp, grind =] theorem samplePathReturns_of_lt {m n N : ℕ} (x : Fin m → Fin n → ℝ)
    (ω : Fin N → Fin m) {t : ℕ} (ht : t < N) :
    samplePathReturns x ω t = x (ω ⟨t, ht⟩) := by simp only [samplePathReturns_def, ht, ↓reduceDIte]

/-- Multi-period identically distributed log-growth expectation identity on discrete sample paths
`Fin N → Fin m` under product probability `∏ k : Fin N, p (ω k)`. -/
theorem expectedLogGrowthRate_eq_samplePath_mean {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {p : Fin m → ℝ} {K : Fin n → ℝ} {v₀ : ℝ}
    (hp : p ∈ Optimization.probSimplex m) (hN : 0 < N) (hv₀ : 0 < v₀)
    (hsolv : ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i) :
    (1 / (N : ℝ)) *
        ∑ ω : Fin N → Fin m,
          (∏ k : Fin N, p (ω k)) *
            realizedLogWealthGrowth 0 K v₀ (samplePathReturns x ω) N =
      expectedLogGrowthRate x p K := by
  have hpath : ∀ ω : Fin N → Fin m,
      realizedLogWealthGrowth 0 K v₀ (samplePathReturns x ω) N =
        ∑ k : Fin N, scenarioLogReturn x K (ω k) := fun ω ↦ by
    rw [realizedLogWealthGrowth_zero_cost_eq_sum hv₀ (fun t ht ↦ by
      rw [samplePathReturns_of_lt x ω ht]; exact hsolv (ω ⟨t, ht⟩)),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [scenarioLogReturn_def]
  have hterm : ∀ t : Fin N,
      ∑ ω : Fin N → Fin m, (∏ k : Fin N, p (ω k)) * scenarioLogReturn x K (ω t) =
        expectedLogGrowthRate x p K := fun t ↦ by
    let g : Fin N → Fin m → ℝ := fun k j ↦
      p j * if k = t then scenarioLogReturn x K j else 1
    have hprod_g : ∀ ω : Fin N → Fin m,
        (∏ k : Fin N, p (ω k)) * scenarioLogReturn x K (ω t) = ∏ k : Fin N, g k (ω k) :=
      fun ω ↦ by
        simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hprod_g]
    have hpi := (Finset.prod_univ_sum (fun _ : Fin N ↦ (Finset.univ : Finset (Fin m))) g).symm
    rw [Fintype.piFinset_univ] at hpi
    rw [hpi]
    have hfac : ∀ k : Fin N,
        ∑ j : Fin m, g k j = if k = t then expectedLogGrowthRate x p K else 1 := fun k ↦ by
      by_cases hkt : k = t
      · subst hkt; simp [g, expectedLogGrowthRate_def]
      · simp [g, hkt, hp.2]
    simp [hfac]
  have hsum :
      ∑ ω : Fin N → Fin m,
          (∏ k : Fin N, p (ω k)) *
            realizedLogWealthGrowth 0 K v₀ (samplePathReturns x ω) N =
        (N : ℝ) * expectedLogGrowthRate x p K := by
    simp_rw [hpath, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hterm]; simp
  rw [hsum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

private lemma scenarioLogReturn_comp_eq_sum_indicator {Ω : Type*} {m n : ℕ}
    (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (idx : Ω → Fin m) (ω : Ω) :
    scenarioLogReturn x K (idx ω) =
      ∑ j : Fin m, ({ω' : Ω | idx ω' = j}.indicator (fun _ ↦ scenarioLogReturn x K j)) ω := by
  rw [Finset.sum_eq_single (idx ω)]
  · exact (Set.indicator_of_mem (Set.mem_ofPred.mpr rfl) _).symm
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h : ω ∈ {ω' : Ω | idx ω' = j} ↦ hj h.symm)
      (fun _ ↦ scenarioLogReturn x K j)
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
  exact zero_ne_one h1

private lemma integrable_scenarioLogReturn_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (K : Fin n → ℝ) {idx : Ω → Fin m} (hmeas : ∀ j : Fin m, MeasurableSet {ω | idx ω = j}) :
    Integrable (fun ω ↦ scenarioLogReturn x K (idx ω)) μ := by
  have hind : (fun ω ↦ scenarioLogReturn x K (idx ω)) =
      fun ω ↦ ∑ j : Fin m,
        ({ω' : Ω | idx ω' = j}.indicator (fun _ ↦ scenarioLogReturn x K j)) ω :=
    funext (scenarioLogReturn_comp_eq_sum_indicator x K idx)
  rw [hind]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hmeas j)

/-- Integrability of multi-period `realizedLogWealthGrowth` on `(Ω, μ)` for measurable
finite-scenario random indices `idx` when `0 < v₀` and `K` is strictly solvent. -/
theorem integrable_realizedLogWealthGrowth_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {K : Fin n → ℝ} {v₀ : ℝ} {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k < N, ∀ j : Fin m, MeasurableSet {ω | idx k ω = j})
    (hv₀ : 0 < v₀) (hsolv : ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i) :
    Integrable (fun ω ↦ realizedLogWealthGrowth 0 K v₀ (fun k ↦ x (idx k ω)) N) μ := by
  have heq : (fun ω ↦ realizedLogWealthGrowth 0 K v₀ (fun k ↦ x (idx k ω)) N) =
      fun ω ↦ ∑ k ∈ Finset.range N, scenarioLogReturn x K (idx k ω) := by
    ext ω; rw [realizedLogWealthGrowth_zero_cost_eq_sum hv₀ (fun k _ ↦ hsolv (idx k ω))]; rfl
  rw [heq]
  exact integrable_finsetSum _ fun k hk ↦
    integrable_scenarioLogReturn_of_measurable μ x K (hmeas k (Finset.mem_range.mp hk))

/-- Multi-period identically distributed log-growth expectation identity on a general probability
space `(Ω, μ)`: if each period's scenario event `idx k` has marginal probabilities `p j`, then
`(1 / N) * ∫ log(V_K(N)/v₀) dμ = expectedLogGrowthRate x p K`. -/
theorem expectedLogGrowthRate_eq_integral_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {p : Fin m → ℝ} {K : Fin n → ℝ} {v₀ : ℝ} {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k < N, ∀ j : Fin m, MeasurableSet {ω | idx k ω = j})
    (hpmf : ∀ k < N, ∀ j : Fin m, μ.real {ω | idx k ω = j} = p j)
    (hN : 0 < N) (hv₀ : 0 < v₀) (hsolv : ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i) :
    (1 / (N : ℝ)) *
        (∫ ω, realizedLogWealthGrowth 0 K v₀ (fun k ↦ x (idx k ω)) N ∂μ) =
      expectedLogGrowthRate x p K := by
  have heq : (fun ω ↦ realizedLogWealthGrowth 0 K v₀ (fun k ↦ x (idx k ω)) N) =
      fun ω ↦ ∑ k ∈ Finset.range N, scenarioLogReturn x K (idx k ω) := by
    ext ω; rw [realizedLogWealthGrowth_zero_cost_eq_sum hv₀ (fun k _ ↦ hsolv (idx k ω))]; rfl
  rw [heq, integral_finsetSum _ fun k hk ↦
    integrable_scenarioLogReturn_of_measurable μ x K (hmeas k (Finset.mem_range.mp hk))]
  have hstep_eq : ∀ k ∈ Finset.range N,
      (∫ ω, scenarioLogReturn x K (idx k ω) ∂μ) = expectedLogGrowthRate x p K := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hind : (fun ω ↦ scenarioLogReturn x K (idx k ω)) =
        fun ω ↦ ∑ j : Fin m,
          ({ω' : Ω | idx k ω' = j}.indicator (fun _ ↦ scenarioLogReturn x K j)) ω :=
      funext (scenarioLogReturn_comp_eq_sum_indicator x K (idx k))
    rw [hind, integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hmeas k hk_lt j),
      expectedLogGrowthRate_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ (hmeas k hk_lt j), smul_eq_mul, hpmf k hk_lt j]
  rw [Finset.sum_congr rfl hstep_eq]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Return-vector PMF specialization of `expectedLogGrowthRate_eq_integral_of_identDistrib` for a
random return process `X : ℕ → Ω → Fin n → ℝ` supported on distinct scenario points `x j` with
marginal probabilities `P(X(k) = x^j) = p_j`. -/
theorem expectedLogGrowthRate_eq_integral_of_pmf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {p : Fin m → ℝ} {K : Fin n → ℝ} {v₀ : ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hinj : Function.Injective x) (hsupp : ∀ k < N, ∀ ω, X k ω ∈ Set.range x)
    (hmeas : ∀ k < N, ∀ j : Fin m, MeasurableSet {ω | X k ω = x j})
    (hpmf : ∀ k < N, ∀ j : Fin m, μ.real {ω | X k ω = x j} = p j)
    (hN : 0 < N) (hv₀ : 0 < v₀) (hsolv : ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i) :
    (1 / (N : ℝ)) *
        (∫ ω, realizedLogWealthGrowth 0 K v₀ (fun k ↦ X k ω) N ∂μ) =
      expectedLogGrowthRate x p K := by
  classical
  have hm : 0 < m := by
    rcases hsupp 0 hN (nonempty_of_isProbabilityMeasure μ).some with ⟨j, _⟩
    exact j.pos
  let idx : ℕ → Ω → Fin m := fun k ω ↦
    if hk : k < N then (hsupp k hk ω).choose else ⟨0, hm⟩
  have hidx_spec : ∀ {k : ℕ} (hk : k < N) (ω : Ω), x (idx k ω) = X k ω := fun hk ω ↦ by
    simp only [idx, hk, ↓reduceDIte]; exact (hsupp _ hk ω).choose_spec
  have hidx_set : ∀ {k : ℕ} (hk : k < N) (j : Fin m),
      {ω | idx k ω = j} = {ω | X k ω = x j} := fun hk j ↦ by
    ext ω; simp only [Set.mem_ofPred]
    exact ⟨fun h ↦ by rw [← hidx_spec hk ω, h], fun h ↦ hinj (by rw [hidx_spec hk ω, h])⟩
  have hsame : (fun ω ↦ realizedLogWealthGrowth 0 K v₀ (fun k ↦ X k ω) N) =
      fun ω ↦ realizedLogWealthGrowth 0 K v₀ (fun k ↦ x (idx k ω)) N := by
    ext ω
    rw [realizedLogWealthGrowth_zero_cost_eq_sum hv₀ (fun k hk ↦ by
        rcases hsupp k hk ω with ⟨j, hj⟩; rw [← hj]; exact hsolv j),
      realizedLogWealthGrowth_zero_cost_eq_sum hv₀ (fun k _ ↦ hsolv (idx k ω))]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hidx_spec (Finset.mem_range.mp hk) ω]
  rw [hsame]
  exact expectedLogGrowthRate_eq_integral_of_identDistrib μ
    (fun k hk j ↦ by rw [hidx_set hk j]; exact hmeas k hk j)
    (fun k hk j ↦ by rw [hidx_set hk j]; exact hpmf k hk j) hN hv₀ hsolv

/-- Concavity of `scenarioLogReturn x · j` on any convex set `Kset` where scenario `j` is strictly
solvent. -/
theorem concaveOn_scenarioLogReturn {m n : ℕ} (x : Fin m → Fin n → ℝ)
    {Kset : Set (Fin n → ℝ)} (hKconv : Convex ℝ Kset) (j : Fin m)
    (hsolv : ∀ K ∈ Kset, 0 < 1 + ∑ i, K i * x j i) :
    ConcaveOn ℝ Kset (fun K ↦ scenarioLogReturn x K j) := by
  refine ⟨hKconv, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  have haff : 1 + ∑ i, (a • K₁ + b • K₂) i * x j i =
      a * (1 + ∑ i, K₁ i * x j i) + b * (1 + ∑ i, K₂ i * x j i) := by
    have hsum : ∑ i, (a • K₁ + b • K₂) i * x j i =
        a * (∑ i, K₁ i * x j i) + b * ∑ i, K₂ i * x j i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    calc
      1 + (a * (∑ i, K₁ i * x j i) + b * ∑ i, K₂ i * x j i)
          = (a + b) + (a * (∑ i, K₁ i * x j i) + b * ∑ i, K₂ i * x j i) := by rw [hab]
      _ = a * (1 + ∑ i, K₁ i * x j i) + b * (1 + ∑ i, K₂ i * x j i) := by ring
  simp only [scenarioLogReturn_def, smul_eq_mul]
  rw [haff]
  exact strictConcaveOn_log_Ioi.concaveOn.2 (hsolv K₁ hK₁) (hsolv K₂ hK₂) ha hb hab

/-- Concavity of `expectedLogGrowthRate x p` on any convex strictly solvent domain `Kset` when
`0 ≤ p`. -/
theorem concaveOn_expectedLogGrowthRate {m n : ℕ} {x : Fin m → Fin n → ℝ} {p : Fin m → ℝ}
    {Kset : Set (Fin n → ℝ)} (hp : ∀ j, 0 ≤ p j) (hKconv : Convex ℝ Kset)
    (hsolv : IsStrictlySolventOn x Kset) :
    ConcaveOn ℝ Kset (expectedLogGrowthRate x p) := by
  refine ⟨hKconv, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  simp only [expectedLogGrowthRate_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (concaveOn_scenarioLogReturn x hKconv j (fun K hK ↦ hsolv K hK j)).2
    hK₁ hK₂ ha hb hab
  simp only [smul_eq_mul] at hj
  linarith [mul_le_mul_of_nonneg_left hj (hp j)]

/-- Concavity of `worstCaseLogGrowth x Pset` on any convex strictly solvent domain `Kset` when
`Pset` is a nonempty subset of `Optimization.probSimplex m`. -/
theorem concaveOn_worstCaseLogGrowth {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {Pset : Set (Fin m → ℝ)} {Kset : Set (Fin n → ℝ)}
    (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m)
    (hKconv : Convex ℝ Kset) (hsolv : IsStrictlySolventOn x Kset) :
    ConcaveOn ℝ Kset (worstCaseLogGrowth x Pset) := by
  refine ⟨hKconv, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_worstCaseLogGrowth hPne fun p hp ↦ ?_
  have hp_mem := hPsub hp
  have hconc := (concaveOn_expectedLogGrowthRate hp_mem.1 hKconv hsolv).2 hK₁ hK₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (worstCaseLogGrowth_le_of_mem hPsub hp K₁) ha)
    (mul_le_mul_of_nonneg_left (worstCaseLogGrowth_le_of_mem hPsub hp K₂) hb)).trans hconc

/-- Uniform Lipschitz bound on `worstCaseLogGrowth x Pset` in terms of scenario log-return
differences whenever `Pset` is a nonempty subset of `Optimization.probSimplex m`. -/
theorem abs_worstCaseLogGrowth_sub_le {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {Pset : Set (Fin m → ℝ)} (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m)
    (K₁ K₂ : Fin n → ℝ) :
    |worstCaseLogGrowth x Pset K₁ - worstCaseLogGrowth x Pset K₂| ≤
      ∑ j, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j| := by
  have hexp_diff : ∀ p ∈ Pset, ∀ A B : Fin n → ℝ,
      expectedLogGrowthRate x p A - expectedLogGrowthRate x p B ≤
        ∑ j, |scenarioLogReturn x A j - scenarioLogReturn x B j| := fun p hp A B ↦ by
    have hp_mem := hPsub hp
    calc
      expectedLogGrowthRate x p A - expectedLogGrowthRate x p B
          = ∑ j, p j * (scenarioLogReturn x A j - scenarioLogReturn x B j) := by
              simp only [expectedLogGrowthRate_def, mul_sub, Finset.sum_sub_distrib]
      _ ≤ |∑ j, p j * (scenarioLogReturn x A j - scenarioLogReturn x B j)| := le_abs_self _
      _ ≤ ∑ j, |p j * (scenarioLogReturn x A j - scenarioLogReturn x B j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, p j * |scenarioLogReturn x A j - scenarioLogReturn x B j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp_mem.1 j)]
      _ ≤ ∑ j, 1 * |scenarioLogReturn x A j - scenarioLogReturn x B j| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (Optimization.probSimplex_le_one hp_mem j) (abs_nonneg _)
      _ = ∑ j, |scenarioLogReturn x A j - scenarioLogReturn x B j| := by simp
  have hhalf : ∀ A B : Fin n → ℝ,
      worstCaseLogGrowth x Pset A -
          ∑ j, |scenarioLogReturn x A j - scenarioLogReturn x B j| ≤
        worstCaseLogGrowth x Pset B := fun A B ↦
    le_worstCaseLogGrowth hPne fun p hp ↦ by
      linarith [worstCaseLogGrowth_le_of_mem (x := x) hPsub hp A, hexp_diff p hp A B]
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hhalf K₁ K₂], ?_⟩
  have hsymm : ∑ j, |scenarioLogReturn x K₂ j - scenarioLogReturn x K₁ j| =
      ∑ j, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j| :=
    Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  linarith [hhalf K₂ K₁, hsymm]

/-- Continuity of `scenarioLogReturn x · j` on any set `Kset` where scenario `j` is strictly
solvent. -/
theorem continuousOn_scenarioLogReturn {m n : ℕ} (x : Fin m → Fin n → ℝ)
    {Kset : Set (Fin n → ℝ)} (j : Fin m)
    (hsolv : ∀ K ∈ Kset, 0 < 1 + ∑ i, K i * x j i) :
    ContinuousOn (fun K ↦ scenarioLogReturn x K j) Kset := by
  intro K hK
  have hcont_aff : Continuous (fun K' : Fin n → ℝ ↦ 1 + ∑ i, K' i * x j i) :=
    continuous_const.add
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
  have hcomp : ContinuousAt (fun K' : Fin n → ℝ ↦ Real.log (1 + ∑ i, K' i * x j i)) K :=
    (Real.continuousAt_log (hsolv K hK).ne').comp_of_eq hcont_aff.continuousAt rfl
  exact hcomp.continuousWithinAt

/-- Continuity of `expectedLogGrowthRate x p` on any strictly solvent portfolio set `Kset`. -/
theorem continuousOn_expectedLogGrowthRate {m n : ℕ} (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    {Kset : Set (Fin n → ℝ)} (hsolv : IsStrictlySolventOn x Kset) :
    ContinuousOn (expectedLogGrowthRate x p) Kset := by
  rw [show expectedLogGrowthRate x p = fun K ↦ ∑ j, p j * scenarioLogReturn x K j from rfl]
  exact continuousOn_finsetSum _ fun j _ ↦
    continuousOn_const.mul (continuousOn_scenarioLogReturn x j fun K hK ↦ hsolv K hK j)

/-- Continuity of `worstCaseLogGrowth x Pset` on any strictly solvent portfolio domain `Kset`
whenever `Pset` is a nonempty subset of `Optimization.probSimplex m`. -/
theorem continuousOn_worstCaseLogGrowth {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {Pset : Set (Fin m → ℝ)} {Kset : Set (Fin n → ℝ)}
    (hsolv : IsStrictlySolventOn x Kset) (hPne : Pset.Nonempty)
    (hPsub : Pset ⊆ Optimization.probSimplex m) :
    ContinuousOn (worstCaseLogGrowth x Pset) Kset := by
  intro K₀ hK₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hupper : ContinuousOn
      (fun K ↦ ∑ j, |scenarioLogReturn x K j - scenarioLogReturn x K₀ j|) Kset :=
    continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_scenarioLogReturn x j fun K hK ↦ hsolv K hK j).sub
        continuousOn_const).abs
  have h0 : ∑ j, |scenarioLogReturn x K₀ j - scenarioLogReturn x K₀ j| = 0 := by simp
  rcases Metric.continuousWithinAt_iff.mp (hupper K₀ hK₀) ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun K hK hdist ↦ ?_⟩
  have hbound := hball hK hdist
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    at hbound
  rw [Real.dist_eq]
  exact (abs_worstCaseLogGrowth_sub_le hPne hPsub K K₀).trans_lt hbound

/-- **Weierstrass attainment** for distributionally robust log-optimal portfolios: on any nonempty
compact strictly solvent weight set `Kset` and nonempty ambiguity set
`Pset ⊆ Optimization.probSimplex m`, there exists `K* ∈ Kset` maximizing
`worstCaseLogGrowth x Pset`. -/
theorem exists_isMaxOn_worstCaseLogGrowth {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {Pset : Set (Fin m → ℝ)} {Kset : Set (Fin n → ℝ)}
    (hKne : Kset.Nonempty) (hKcomp : IsCompact Kset) (hsolv : IsStrictlySolventOn x Kset)
    (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m) :
    ∃ Kstar ∈ Kset, IsMaxOn (worstCaseLogGrowth x Pset) Kset Kstar :=
  hKcomp.exists_isMaxOn hKne (continuousOn_worstCaseLogGrowth hsolv hPne hPsub)

/-- Expected one-period logarithmic growth rate with proportional transaction costs `c`:
`∑ j, p j * log (1 + ∑ i, K i * feeAdjustedReturn c K (x j) i)`. -/
noncomputable def feeAdjustedLogGrowthRate {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (p : Fin m → ℝ) (K : Fin n → ℝ) : ℝ :=
  ∑ j, p j * Real.log (1 + ∑ i, K i * feeAdjustedReturn c K (x j) i)

theorem feeAdjustedLogGrowthRate_def {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (p : Fin m → ℝ) (K : Fin n → ℝ) :
    feeAdjustedLogGrowthRate c x p K =
      ∑ j, p j * Real.log (1 + ∑ i, K i * feeAdjustedReturn c K (x j) i) := rfl

@[simp, grind =]
theorem feeAdjustedLogGrowthRate_zero_cost {m n : ℕ} (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ)
    (K : Fin n → ℝ) :
    feeAdjustedLogGrowthRate 0 x p K = expectedLogGrowthRate x p K := by
  simp [feeAdjustedLogGrowthRate_def, expectedLogGrowthRate_def, scenarioLogReturn_def]

/-- Counterexample showing that proportional transaction costs strictly shift the optimal constant
portfolio weight vector: for `n = 1, m = 2`, `c = ![1/10]`, `x_0 = ![1/5]`, `x_1 = ![-1/10]`,
`p = ![1/2, 1/2] ∈ Optimization.probSimplex 2`, and `Kset = {K : Fin 1 → ℝ | K 0 ∈ Set.Icc 0 1}`,
`![1]` uniquely maximizes `expectedLogGrowthRate x p` on `Kset` whereas `![0] ≠ ![1]` uniquely
maximizes `feeAdjustedLogGrowthRate c x p` on `Kset`. -/
theorem transaction_cost_shifts_optimum_counterexample :
    let c : Fin 1 → ℝ := ![1 / 10]
    let x : Fin 2 → Fin 1 → ℝ := ![![1 / 5], ![-1 / 10]]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Kset : Set (Fin 1 → ℝ) := {K | K 0 ∈ Set.Icc 0 1}
    (∀ i, 0 < c i ∧ c i < 1) ∧
      (∀ j i, -1 < x j i) ∧
      p ∈ Optimization.probSimplex 2 ∧
      Kset = admissibleWeightSet Nat.zero_lt_two x 1 ![0] ![1] ∧
      IsStrictlySolventOn x Kset ∧
      ![1] ∈ Kset ∧ ![0] ∈ Kset ∧ (![0] : Fin 1 → ℝ) ≠ ![1] ∧
      (∀ K ∈ Kset, K ≠ ![1] → expectedLogGrowthRate x p K < expectedLogGrowthRate x p ![1]) ∧
      (∀ K ∈ Kset, K ≠ ![0] →
        feeAdjustedLogGrowthRate c x p K < feeAdjustedLogGrowthRate c x p ![0]) := by
  dsimp only
  let c : Fin 1 → ℝ := ![1 / 10]
  let x : Fin 2 → Fin 1 → ℝ := ![![1 / 5], ![-1 / 10]]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Kset : Set (Fin 1 → ℝ) := {K | K 0 ∈ Set.Icc 0 1}
  have hc : ∀ i, 0 < c i ∧ c i < 1 := fun i ↦ by fin_cases i; norm_num [c]
  have hx : ∀ j i, -1 < x j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [x]
  have hp : p ∈ Optimization.probSimplex 2 := by
    rw [Optimization.mem_probSimplex_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hmin : scenarioMin Nat.zero_lt_two x 0 = -1 / 10 := by
    refine le_antisymm (scenarioMin_le _ _ 1 0) ?_
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  have hKset_eq : Kset = admissibleWeightSet Nat.zero_lt_two x 1 ![0] ![1] := by
    ext K
    rw [mem_admissibleWeightSet_iff]
    simp only [Kset, Set.mem_ofPred, Set.mem_Icc, Fin.sum_univ_one, Fin.forall_fin_one,
      Matrix.cons_val_zero, survivalLossExpr_def, posWeight_apply, negWeight_apply, hmin]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by rw [abs_of_nonneg h0]; exact h1, ⟨h0, h1⟩, ?_⟩,
      fun ⟨_, ⟨h0, h1⟩, _⟩ ↦ ⟨h0, h1⟩⟩
    rw [max_eq_left h0, min_eq_right h0]; norm_num; linarith
  have hsolv : IsStrictlySolventOn x Kset := fun K ⟨h0, h1⟩ j ↦ by
    fin_cases j <;> rw [Fin.sum_univ_one] <;> norm_num [x] <;> linarith
  have hne01 : (![0] : Fin 1 → ℝ) ≠ ![1] := fun h ↦ by
    have hval := congr_fun h 0; norm_num at hval
  refine ⟨hc, hx, hp, hKset_eq, hsolv, by simp, by simp, hne01, ?_, ?_⟩
  · intro K ⟨hw0, hw1⟩ hKne
    have hw_ne : K 0 ≠ 1 := fun hw ↦ hKne (by ext i; fin_cases i; simpa using hw)
    have hw_lt : K 0 < 1 := lt_of_le_of_ne hw1 hw_ne
    have hu1 : 0 < 1 + K 0 * (1 / 5) := by linarith
    have hu2 : 0 < 1 + K 0 * (-1 / 10) := by linarith
    have hexp_K : expectedLogGrowthRate x p K =
        (1 / 2) * Real.log ((1 + K 0 * (1 / 5)) * (1 + K 0 * (-1 / 10))) := by
      simp only [expectedLogGrowthRate_def, scenarioLogReturn_def, Fin.sum_univ_two,
        Fin.sum_univ_one, p, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.log_mul hu1.ne' hu2.ne']; ring
    have hexp_1 : expectedLogGrowthRate x p ![1] = (1 / 2) * Real.log (27 / 25) := by
      simp only [expectedLogGrowthRate_def, scenarioLogReturn_def, Fin.sum_univ_two,
        Fin.sum_univ_one, p, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hexp_K, hexp_1]
    have hprod_lt : (1 + K 0 * (1 / 5)) * (1 + K 0 * (-1 / 10)) < 27 / 25 := by
      have hfac : 27 / 25 - (1 + K 0 * (1 / 5)) * (1 + K 0 * (-1 / 10)) =
          (1 - K 0) * (4 - K 0) / 50 := by ring
      nlinarith
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (mul_pos hu1 hu2) hprod_lt) (by norm_num)
  · intro K ⟨hw0, hw1⟩ hKne
    have hw_ne : K 0 ≠ 0 := fun hw ↦ hKne (by ext i; fin_cases i; simpa using hw)
    have hw_pos : 0 < K 0 := lt_of_le_of_ne hw0 hw_ne.symm
    have hfee_K : feeAdjustedLogGrowthRate c x p K =
        (1 / 2) * Real.log ((1 + K 0 * (1 / 10)) * (1 - K 0 * (1 / 5))) := by
      simp only [feeAdjustedLogGrowthRate_def, Fin.sum_univ_two, Fin.sum_univ_one,
        feeAdjustedReturn_of_nonneg c K _ hw0, p, x, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha : 1 + K 0 * (1 / 5 - 1 / 10) = 1 + K 0 * (1 / 10) := by ring
      have hb : 1 + K 0 * (-1 / 10 - 1 / 10) = 1 - K 0 * (1 / 5) := by ring
      rw [ha, hb, ← mul_add, ← Real.log_mul (by linarith) (by linarith)]
    have hfee_0 : feeAdjustedLogGrowthRate c x p ![0] = 0 := by simp [feeAdjustedLogGrowthRate_def]
    rw [hfee_K, hfee_0]
    have hprod_pos : 0 < (1 + K 0 * (1 / 10)) * (1 - K 0 * (1 / 5)) := by nlinarith
    have hprod_lt : (1 + K 0 * (1 / 10)) * (1 - K 0 * (1 / 5)) < 1 := by
      have hfac : 1 - (1 + K 0 * (1 / 10)) * (1 - K 0 * (1 / 5)) =
          K 0 * (5 + K 0) / 50 := by ring
      nlinarith
    have hlog_neg : Real.log ((1 + K 0 * (1 / 10)) * (1 - K 0 * (1 / 5))) < 0 := by
      simpa using Real.log_lt_log hprod_pos hprod_lt
    linarith

/-- Expanded `2n`-asset scenario matrix `j ↦ Fin.append (x j - c) (x j + c)` pairing long
fee-adjusted scenario returns `x j - c` with short fee-adjusted scenario returns `x j + c`. -/
def splitFeeScenarios {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) :
    Fin m → Fin (n + n) → ℝ :=
  fun j ↦ Fin.append (x j - c) (x j + c)

theorem splitFeeScenarios_def {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) :
    splitFeeScenarios c x = fun j ↦ Fin.append (x j - c) (x j + c) := rfl

@[simp, grind =]
theorem splitFeeScenarios_castAdd {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m)
    (i : Fin n) :
    splitFeeScenarios c x j (Fin.castAdd n i) = x j i - c i := by
  change Fin.append (x j - c) (x j + c) (Fin.castAdd n i) = x j i - c i
  rw [Fin.append_left]; rfl

theorem splitFeeScenarios_natAdd {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m)
    (i : Fin n) :
    splitFeeScenarios c x j (Fin.natAdd n i) = x j i + c i := by
  change Fin.append (x j - c) (x j + c) (Fin.natAdd n i) = x j i + c i
  rw [Fin.append_right]; rfl

@[simp, grind =]
theorem splitFeeScenarios_addNat {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m)
    (i : Fin n) :
    splitFeeScenarios c x j (i.addNat n) = x j i + c i := by
  rw [← Fin.natAdd_eq_addNat, splitFeeScenarios_natAdd]

/-- Exact inner-product reduction from `n`-asset fee-adjusted returns to `2n`-asset linear returns
on `(posWeight K, negWeight K)` and `splitFeeScenarios c x`. -/
theorem sum_mul_feeAdjustedReturn_eq_sum_splitFeeScenarios {m n : ℕ} (c : Fin n → ℝ)
    (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (j : Fin m) :
    ∑ i : Fin n, K i * feeAdjustedReturn c K (x j) i =
      ∑ k : Fin (n + n), Fin.append (posWeight K) (negWeight K) k * splitFeeScenarios c x j k := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, splitFeeScenarios_castAdd, splitFeeScenarios_natAdd,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_feeAdjustedReturn]
  have hsum : posWeight K i + negWeight K i = K i := by
    simp [max_add_min]
  have hdiff : posWeight K i - negWeight K i = |K i| := posWeight_sub_negWeight_eq_abs K i
  calc
    K i * x j i - |K i| * c i
        = (posWeight K i + negWeight K i) * x j i - (posWeight K i - negWeight K i) * c i := by
            rw [hsum, hdiff]
    _ = posWeight K i * (x j i - c i) + negWeight K i * (x j i + c i) := by ring

/-- Structural reduction of `feeAdjustedLogGrowthRate` to a zero-cost `expectedLogGrowthRate`
evaluated on `splitFeeScenarios c x` and `Fin.append (posWeight K) (negWeight K)`. -/
theorem feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios {m n : ℕ}
    (c : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (K : Fin n → ℝ) :
    feeAdjustedLogGrowthRate c x p K =
      expectedLogGrowthRate (splitFeeScenarios c x) p (Fin.append (posWeight K) (negWeight K)) := by
  simp only [feeAdjustedLogGrowthRate_def, expectedLogGrowthRate_def, scenarioLogReturn_def,
    sum_mul_feeAdjustedReturn_eq_sum_splitFeeScenarios]

/-- Concrete two-asset (`n = 2, m = 2`) intended-domain sanity witness jointly inhabiting leveraged
long-short `admissibleWeightSet`, `IsStrictlySolventOn`, and robust log-optimal attainment over
`Optimization.probSimplex 2`. -/
theorem exists_twoAsset_admissible_robust_maximizer :
    let x : Fin 2 → Fin 2 → ℝ := ![![1 / 4, -1 / 10], ![-1 / 5, 3 / 10]]
    let Kset := admissibleWeightSet Nat.zero_lt_two x (3 / 2) ![-1 / 2, -1 / 2] ![1, 1]
    (∀ j i, -1 < x j i) ∧
      ![1, -1 / 2] ∈ Kset ∧
      IsStrictlySolventOn x Kset ∧
      ∃ Kstar ∈ Kset, IsMaxOn (worstCaseLogGrowth x (Optimization.probSimplex 2)) Kset Kstar := by
  dsimp only
  let x : Fin 2 → Fin 2 → ℝ := ![![1 / 4, -1 / 10], ![-1 / 5, 3 / 10]]
  let hm : 0 < 2 := Nat.zero_lt_two
  let Kset := admissibleWeightSet hm x (3 / 2) ![-1 / 2, -1 / 2] ![1, 1]
  have hx : ∀ j i, -1 < x j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [x]
  have hmin0 : -1 / 5 ≤ scenarioMin hm x 0 := by
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  have hmax1 : scenarioMax hm x 1 ≤ 3 / 10 := by
    rw [scenarioMax_le_iff]; intro j; fin_cases j <;> norm_num [x]
  have hK_mem : (![1, -1 / 2] : Fin 2 → ℝ) ∈ Kset := by
    rw [mem_admissibleWeightSet_iff]
    refine ⟨by rw [Fin.sum_univ_two]; norm_num, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [survivalLossExpr_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [posWeight_apply, negWeight_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha : |min (scenarioMin hm x 0) 0| ≤ 1 / 5 := by
      rw [abs_of_nonpos (min_le_right _ 0)]
      linarith [le_min hmin0 (by norm_num : (-1 / 5 : ℝ) ≤ 0)]
    have hb : max 0 (scenarioMax hm x 1) ≤ 3 / 10 := max_le (by norm_num) hmax1
    have hp0 : max (1 : ℝ) 0 = 1 := by norm_num
    have hp1 : max (-1 / 2 : ℝ) 0 = 0 := by norm_num
    have hn0 : min (1 : ℝ) 0 = 0 := by norm_num
    have hn1 : min (-1 / 2 : ℝ) 0 = -1 / 2 := by norm_num
    rw [hp0, hp1, hn0, hn1]; linarith
  have hsolv : IsStrictlySolventOn x Kset := fun K hK j ↦ by
    have hbox := (mem_admissibleWeightSet_iff.mp hK).2.1
    have hb0 := hbox 0; have hb1 := hbox 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
    fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [x] <;> linarith
  exact ⟨hx, hK_mem, hsolv, exists_isMaxOn_worstCaseLogGrowth ⟨![1, -1 / 2], hK_mem⟩
    (isCompact_admissibleWeightSet hm x _ _ _) hsolv
    (Optimization.probSimplex_nonempty hm) Subset.rfl⟩

end Papers.arxiv_2202_03858
