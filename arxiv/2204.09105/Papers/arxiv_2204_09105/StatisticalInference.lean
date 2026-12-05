module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.CentralLimitTheorem
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw

/-!
# Statistical Inference and Asymptotic Confidence Intervals (**Sections 3.2 & 6**)

Formalization of empirical variance estimators, plug-in Studentized central limit theorems, and
asymptotic $1 - \alpha$ confidence intervals (`sinkhornFINAL.tex:469–486`, `1088–1107`) of
`arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.empiricalSampleVariance`,
  `Papers.arxiv_2204_09105.empiricalVarianceOneSample` (`\eqref{estimated_variance}`),
  `Papers.arxiv_2204_09105.empiricalVarianceTwoSample` (`\eqref{estimated_variance2}`).
- `Papers.arxiv_2204_09105.tendsto_empiricalVarianceOneSample`,
  `Papers.arxiv_2204_09105.tendsto_empiricalVarianceTwoSample`: almost-sure and in-probability
  consistency of one- and two-sample plug-in variance estimators.
- `Papers.arxiv_2204_09105.studentized_clt_oneSample` (`sinkhornFINAL.tex:480`),
  `Papers.arxiv_2204_09105.studentized_population_clt_twoSample` (`\eqref{empirical_tcl}`),
  `Papers.arxiv_2204_09105.studentized_clt_twoSample`.
- `Papers.arxiv_2204_09105.normalQuantile`,
  `Papers.arxiv_2204_09105.confidenceIntervalOneSample` (`\eqref{ref3.10}`),
  `Papers.arxiv_2204_09105.confidenceIntervalTwoSample` ($CI^{n,m}_\alpha$),
  `Papers.arxiv_2204_09105.asymptotic_coverage_confidenceIntervalOneSample`,
  `Papers.arxiv_2204_09105.asymptotic_coverage_confidenceIntervalTwoSample`.

## Source correspondence

- `\eqref{estimated_variance}`, `\eqref{ref3.10}` (`sinkhornFINAL.tex:469–486`):
  `empiricalVarianceOneSample`, `tendsto_empiricalVarianceOneSample`, `studentized_clt_oneSample`,
  `confidenceIntervalOneSample`, `asymptotic_coverage_confidenceIntervalOneSample`.
- `\eqref{empirical_tcl}`, `\eqref{estimated_variance2}`, $CI^{n,m}_\alpha$
  (`sinkhornFINAL.tex:1094–1107`): `studentized_population_clt_twoSample`,
  `empiricalVarianceTwoSample`, `tendsto_empiricalVarianceTwoSample`, `studentized_clt_twoSample`,
  `confidenceIntervalTwoSample`, `asymptotic_coverage_confidenceIntervalTwoSample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Function NNReal RealInnerProductSpace Topology

/-! ### 1. Empirical Potential Variance Estimators and Consistency -/

/-- Sample variance $\frac{1}{n+1}\sum_{i=0}^n f(x_i)^2 -
\bigl(\frac{1}{n+1}\sum_{i=0}^n f(x_i)\bigr)^2$ of `f` on the first `n + 1` observations of `x`. -/
def empiricalSampleVariance {α : Type*} (x : ℕ → α) (n : ℕ) (f : α → ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), (f (x i)) ^ 2) -
    (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i)) ^ 2

theorem empiricalSampleVariance_def {α : Type*} (x : ℕ → α) (n : ℕ) (f : α → ℝ) :
    empiricalSampleVariance x n f =
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), (f (x i)) ^ 2) -
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i)) ^ 2 := by
  rfl

/-- Sum-of-squares identity $\widehat{\mathrm{Var}}(f) = \frac{1}{n+1} \sum_{i=0}^n
(f(x_i) - \bar{f}_n)^2$, yielding nonnegativity and shift invariance. -/
theorem empiricalSampleVariance_eq_sum_sq_sub_mean {α : Type*} (x : ℕ → α) (n : ℕ) (f : α → ℝ) :
    let m := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (x j);
    empiricalSampleVariance x n f =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), (f (x i) - m) ^ 2 := by
  dsimp only
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := by
    dsimp only [N]
    positivity
  let S₁ := ∑ i ∈ Finset.range (n + 1), f (x i)
  let m := N⁻¹ * S₁
  have hexp : ∑ i ∈ Finset.range (n + 1), (f (x i) - m) ^ 2 =
      (∑ i ∈ Finset.range (n + 1), (f (x i)) ^ 2) - 2 * m * S₁ + N * m ^ 2 := by
    have h1 : ∀ i, (f (x i) - m) ^ 2 = (f (x i)) ^ 2 - 2 * m * f (x i) + m ^ 2 := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rfl
  rw [empiricalSampleVariance_def]
  change N⁻¹ * (∑ i ∈ Finset.range (n + 1), (f (x i)) ^ 2) - m ^ 2 =
    N⁻¹ * ∑ i ∈ Finset.range (n + 1), (f (x i) - m) ^ 2
  rw [hexp]
  dsimp only [m]
  field_simp [hN]
  ring

/-- Nonnegativity of `empiricalSampleVariance`. -/
theorem empiricalSampleVariance_nonneg {α : Type*} (x : ℕ → α) (n : ℕ) (f : α → ℝ) :
    0 ≤ empiricalSampleVariance x n f := by
  rw [empiricalSampleVariance_eq_sum_sq_sub_mean]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Constant-shift invariance of `empiricalSampleVariance`. -/
theorem empiricalSampleVariance_add_const {α : Type*} (x : ℕ → α) (n : ℕ) (f : α → ℝ) (c : ℝ) :
    empiricalSampleVariance x n (fun z ↦ f z + c) = empiricalSampleVariance x n f := by
  rw [empiricalSampleVariance_eq_sum_sq_sub_mean, empiricalSampleVariance_eq_sum_sq_sub_mean]
  have hmean : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ j ∈ Finset.range (n + 1), (f (x j) + c)) =
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (x j)) + c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [hmean]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Equivalence of `empiricalSampleVariance` with measure-theoretic variance
$\mathrm{Var}_{P_n}(f)$ (`\eqref{estimated_variance}`, `sinkhornFINAL.tex:471`). -/
theorem empiricalSampleVariance_eq_variance {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : ℕ → α) (n : ℕ) {f : α → ℝ} (hf : Measurable f) :
    empiricalSampleVariance x n f =
      Var[f; (TauCeti.Probability.empiricalMeasure x n : Measure α)] := by
  rw [variance_eq_integral hf.aemeasurable,
    integral_empiricalMeasure_eq_empiricalExpectation,
    integral_empiricalMeasure_eq_empiricalExpectation,
    ProbabilityTheory.empiricalExpectation_def, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin, empiricalSampleVariance_eq_sum_sq_sub_mean]
  have hm : ∑ i : Fin (n + 1), f (x i) = ∑ j ∈ Finset.range (n + 1), f (x j) :=
    Fin.sum_univ_eq_sum_range (fun j ↦ f (x j)) (n + 1)
  simp_rw [hm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (f (x k) - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (x j)) ^ 2) (n + 1)]

/-- One-sample empirical variance estimator $\hat{\sigma}_n^2 := \mathrm{Var}_{P_n}
(f_{n,\varepsilon})$ (`\eqref{estimated_variance}`, `sinkhornFINAL.tex:471`). -/
def empiricalVarianceOneSample {d : ℕ} (ε : ℝ≥0)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (Q : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  empiricalSampleVariance x n
    (normalizedPotentialLeft ε
      (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) Q)

theorem empiricalVarianceOneSample_def {d : ℕ} (ε : ℝ≥0)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (Q : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    empiricalVarianceOneSample ε x Q n =
      empiricalSampleVariance x n
        (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) Q) := by
  rfl

/-- Two-sample empirical variance estimator $\hat{\sigma}_{n,m}^2$ (`\eqref{estimated_variance2}`,
`sinkhornFINAL.tex:1100`). -/
def empiricalVarianceTwoSample {d : ℕ} (ε : ℝ≥0)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) : ℝ :=
  (((m + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
      empiricalSampleVariance x n
        (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d)))) +
    (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
      empiricalSampleVariance y m
        (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d))))

theorem empiricalVarianceTwoSample_def {d : ℕ} (ε : ℝ≥0)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) :
    empiricalVarianceTwoSample ε x y n m =
      (((m + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
          empiricalSampleVariance x n
            (normalizedPotentialLeft ε
              (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
              (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d)))) +
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
          empiricalSampleVariance y m
            (normalizedPotentialRight ε
              (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
              (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Invariance of `empiricalVarianceOneSample` under arbitrary optimal potential pairs $(f_n, g_n)$
for $(P_n, Q)$ (`sinkhornFINAL.tex:471–473`). -/
theorem empiricalVarianceOneSample_eq_of_isOptimalPotentialPair {d : ℕ} [NeZero d]
    {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) (n : ℕ)
    {fn gn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair ε
      (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) Q fn gn) :
    empiricalSampleVariance x n fn = empiricalVarianceOneSample ε x Q n ∧
    Var[fn; (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))] =
      empiricalVarianceOneSample ε x Q n := by
  obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [empiricalMeasure_eq_fintype]
    exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i)⟩
  obtain ⟨_, _, hnorm⟩ := normalizedPotentialPair_spec hε hPn_sub hQ
  obtain ⟨c, hfn_c, _⟩ := eq_add_const_of_isOptimalPotentialPair hε
    (hnorm.isOptimalPotentialPair hε) hfg
  have hfn_eq : fn = fun z ↦ normalizedPotentialLeft ε
      (TauCeti.Probability.empiricalMeasure x n : Measure _) Q z + c := funext hfn_c
  have hopt := (isOptimalPotentialPair_iff _ _ _ _ _).1 hfg
  have h1 : empiricalSampleVariance x n fn = empiricalVarianceOneSample ε x Q n := by
    rw [hfn_eq, empiricalSampleVariance_add_const, empiricalVarianceOneSample_def]
  exact ⟨h1, (empiricalSampleVariance_eq_variance x n hopt.1).symm.trans h1⟩

/-- Invariance of `empiricalVarianceTwoSample` under arbitrary optimal potential pairs
$(f_{n,m}, g_{n,m})$ for $(P_n, Q_m)$ (`sinkhornFINAL.tex:1100–1102`). -/
theorem empiricalVarianceTwoSample_eq_of_isOptimalPotentialPair {d : ℕ} [NeZero d]
    {ε : ℝ≥0} (hε : ε ≠ 0) (x y : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ)
    {fnm gnm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair ε
      (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d))) fnm gnm) :
    (((m + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        empiricalSampleVariance x n fnm +
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        empiricalSampleVariance y m gnm =
      empiricalVarianceTwoSample ε x y n m := by
  obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [empiricalMeasure_eq_fintype]
    exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i)⟩
  obtain ⟨_, hQm_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [empiricalMeasure_eq_fintype]
    exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ y j)⟩
  obtain ⟨_, _, hnorm⟩ := normalizedPotentialPair_spec hε hPn_sub hQm_sub
  obtain ⟨c, hfn_c, hgn_c⟩ := eq_add_const_of_isOptimalPotentialPair hε
    (hnorm.isOptimalPotentialPair hε) hfg
  have hfn_eq : fnm = fun z ↦ normalizedPotentialLeft ε
      (TauCeti.Probability.empiricalMeasure x n : Measure _)
      (TauCeti.Probability.empiricalMeasure y m : Measure _) z + c := funext hfn_c
  have hgn_eq : gnm = fun z ↦ normalizedPotentialRight ε
      (TauCeti.Probability.empiricalMeasure x n : Measure _)
      (TauCeti.Probability.empiricalMeasure y m : Measure _) z + (-c) :=
    funext fun z ↦ by rw [hgn_c z, sub_eq_add_neg]
  rw [hfn_eq, hgn_eq, empiricalSampleVariance_add_const, empiricalSampleVariance_add_const,
    empiricalVarianceTwoSample_def]

private lemma measurable_empiricalVarianceOneSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_m : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (fun ω ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_f, -⟩ := continuous_partialDeriv_empiricalPotential_oneSample
    (κ := Fin (n + 1)) hε hQ (0 : Fin d → ℕ)
  have hval_c : ∀ i : Fin (n + 1), Continuous (fun w : Fin (n + 1) → E ↦
      normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q (w i)) :=
    fun i ↦ by
      have h := hc_f.comp (continuous_id.prodMk (continuous_apply i))
      simpa only [Function.comp_def, id_eq, Analysis.euclideanPartialDeriv_zero] using h
  let G : (Fin (n + 1) → E) → ℝ := fun w ↦
    ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1),
        (normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q (w i)) ^ 2) -
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        normalizedPotentialLeft ε (TauCeti.Probability.empiricalMeasureOfFintype w) Q (w i)) ^ 2
  have hG_c : Continuous G :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (hval_c i).pow 2)).sub
      ((continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hval_c i)).pow 2)
  have heq : (fun ω ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n) =
      G ∘ (fun ω (i : Fin (n + 1)) ↦ X i ω) := funext fun ω ↦ by
    dsimp only [G, Function.comp_apply]
    rw [empiricalVarianceOneSample_def, empiricalSampleVariance_def, empiricalMeasure_eq_fintype,
      ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω)) Q
          (X i ω)) ^ 2) (n + 1),
      ← Fin.sum_univ_eq_sum_range
        (fun i ↦ normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω)) Q
          (X i ω)) (n + 1)]
  rw [heq]
  exact hG_c.measurable.comp (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)

private lemma measurable_empiricalVarianceTwoSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hY_m : ∀ j, Measurable (Y j)) (n m : ℕ) :
    Measurable (fun ω ↦
      empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n m) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_f, hc_g⟩ := continuous_partialDeriv_empiricalPotential_twoSample (d := d)
    (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε (0 : Fin d → ℕ)
  have hval_f : ∀ i : Fin (n + 1), Continuous (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦
      normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.1 i)) := fun i ↦ by
    have h := hc_f.comp (continuous_id.prodMk ((continuous_apply i).comp continuous_fst))
    simpa only [Function.comp_def, id_eq, Analysis.euclideanPartialDeriv_zero] using h
  have hval_g : ∀ j : Fin (m + 1), Continuous (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦
      normalizedPotentialRight ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.2 j)) := fun j ↦ by
    have h := hc_g.comp (continuous_id.prodMk ((continuous_apply j).comp continuous_snd))
    simpa only [Function.comp_def, id_eq, Analysis.euclideanPartialDeriv_zero] using h
  let G : (Fin (n + 1) → E) × (Fin (m + 1) → E) → ℝ := fun uv ↦
    (((m + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
      (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1),
          (normalizedPotentialLeft ε
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.1 i)) ^ 2) -
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          normalizedPotentialLeft ε
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.1 i)) ^ 2) +
    (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
      (((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
          (normalizedPotentialRight ε
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.2 j)) ^ 2) -
        (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
          normalizedPotentialRight ε
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2) (uv.2 j)) ^ 2)
  have hG_c : Continuous G :=
    (continuous_const.mul
      ((continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (hval_f i).pow 2)).sub
        ((continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hval_f i)).pow 2))).add
    (continuous_const.mul
      ((continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ (hval_g j).pow 2)).sub
        ((continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hval_g j)).pow 2)))
  have heq : (fun ω ↦ empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n m) =
      G ∘ (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
    funext fun ω ↦ by
      dsimp only [G, Function.comp_apply]
      rw [empiricalVarianceTwoSample_def, empiricalSampleVariance_def, empiricalSampleVariance_def,
        empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype,
        ← Fin.sum_univ_eq_sum_range
          (fun i ↦ (normalizedPotentialLeft ε
            (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun l : Fin (m + 1) ↦ Y l ω))
            (X i ω)) ^ 2) (n + 1),
        ← Fin.sum_univ_eq_sum_range
          (fun i ↦ normalizedPotentialLeft ε
            (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun l : Fin (m + 1) ↦ Y l ω))
            (X i ω)) (n + 1),
        ← Fin.sum_univ_eq_sum_range
          (fun j ↦ (normalizedPotentialRight ε
            (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun l : Fin (m + 1) ↦ Y l ω))
            (Y j ω)) ^ 2) (m + 1),
        ← Fin.sum_univ_eq_sum_range
          (fun j ↦ normalizedPotentialRight ε
            (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ X k ω))
            (TauCeti.Probability.empiricalMeasureOfFintype (fun l : Fin (m + 1) ↦ Y l ω))
            (Y j ω)) (m + 1)]
  rw [heq]
  exact hG_c.measurable.comp
    ((Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i).prodMk
      (Measurable.of_eval fun j : Fin (m + 1) ↦ hY_m j))

private lemma normalizedPotential_mem_weightedSpaceGs_zero {d : ℕ} [NeZero d] {ε : ℝ≥0}
    (hε : ε ≠ 0) {σ₁ σ₂ : ℝ} {M₁ M₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (hM₁ : IsEuclideanSubgaussian σ₁ M₁) (hM₂ : IsEuclideanSubgaussian σ₂ M₂) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x, |normalizedPotentialLeft ε M₁ M₂ x| ≤ B * (1 + ‖x‖ ^ 3) ∧
            |normalizedPotentialRight ε M₁ M₂ x| ≤ B * (1 + ‖x‖ ^ 3)) ∧
      normalizedPotentialLeft ε M₁ M₂ ∈ weightedSpaceGs d 0 ∧
      normalizedPotentialRight ε M₁ M₂ ∈ weightedSpaceGs d 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let τ := max σ₁ σ₂
  have hM₁_τ : IsEuclideanSubgaussian τ M₁ := hM₁.mono (le_max_left σ₁ σ₂)
  have hM₂_τ : IsEuclideanSubgaussian τ M₂ := hM₂.mono (le_max_right σ₁ σ₂)
  have hM₁' := isEuclideanSubgaussian_rescaledMeasure hε hM₁_τ
  have hM₂' := isEuclideanSubgaussian_rescaledMeasure hε hM₂_τ
  obtain ⟨hf_resc, hg_resc⟩ := normalizedPotential_rescaled_eq hε hM₁_τ hM₂_τ
  obtain ⟨hf_c, hg_c, _⟩ := normalizedPotentialPair_spec hε hM₁_τ hM₂_τ
  obtain ⟨C₀, _, hC₀_pos, _, hgl⟩ := global_potential_bounds_subgaussian (d := d) 0
  obtain ⟨_, _, hbd0, -⟩ := hgl hM₁' hM₂'
    (normalizedPotentialPair_spec one_ne_zero hM₁' hM₂').2.2
  let B : ℝ := 2 * (ε : ℝ) * (C₀ * (1 + (a * τ) ^ 4)) * (1 + a ^ 2)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hpow23 : ∀ x : E, 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 3) := fun x ↦ by
    by_cases hx1 : ‖x‖ ≤ 1
    · have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
      have : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
      linarith
    · push Not at hx1
      have : ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := pow_le_pow_right₀ hx1.le (by omega)
      have : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg x) 3
      linarith
  have hpt : ∀ x : E, |normalizedPotentialLeft ε M₁ M₂ x| ≤ B * (1 + ‖x‖ ^ 3) ∧
      |normalizedPotentialRight ε M₁ M₂ x| ≤ B * (1 + ‖x‖ ^ 3) := fun x ↦ by
    obtain ⟨hb1, hb2⟩ := hbd0 (a • x)
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb1 hb2
    have h1 : 1 + a ^ 2 * ‖x‖ ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + ‖x‖ ^ 3) := by
      have hp := hpow23 x
      nlinarith [sq_nonneg a, pow_nonneg (norm_nonneg x) 2, pow_nonneg (norm_nonneg x) 3]
    refine ⟨?_, ?_⟩
    · rw [hf_resc, abs_mul, abs_of_nonneg hε_pos.le]
      refine (mul_le_mul_of_nonneg_left
        (hb1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hε_pos.le).trans_eq ?_
      dsimp only [B]
      ring
    · rw [hg_resc, abs_mul, abs_of_nonneg hε_pos.le]
      refine (mul_le_mul_of_nonneg_left
        (hb2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hε_pos.le).trans_eq ?_
      dsimp only [B]
      ring
  have hmem : ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → (∀ x, |u x| ≤ B * (1 + ‖x‖ ^ 3)) →
      u ∈ weightedSpaceGs d 0 := fun {u} hu hbu ↦ by
    rw [weightedSpaceGs_def]
    refine mem_iUnion₂.2 ⟨B, hB_nn, ?_⟩
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    exact ⟨hu.of_le (WithTop.coe_le_coe.2 le_top), hbu, fun _ h1 h0 _ ↦ by omega⟩
  exact ⟨B, hB_nn, hpt, hmem hf_c (fun x ↦ (hpt x).1), hmem hg_c (fun x ↦ (hpt x).2)⟩

private lemma tendsto_empiricalSampleVariance_of_normGs_zero {d : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {k_seq : ℕ → ℕ}
    {f_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f_pop : EuclideanSpace ℝ (Fin d) → ℝ}
    {B m₁ m₂ m₆ : ℝ} (hB : 0 ≤ B)
    (hf_pop : ∀ z, |f_pop z| ≤ B * (1 + ‖z‖ ^ 3))
    (hdiff_mem : ∀ n, f_seq n - f_pop ∈ weightedSpaceGs d 0)
    (hnorm_lim : Tendsto (fun n ↦ normGs 0 (f_seq n - f_pop)) atTop (𝓝 0))
    (hlln1 : Tendsto (fun n ↦ ((k_seq n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (k_seq n + 1), f_pop (x i)) atTop (𝓝 m₁))
    (hlln2 : Tendsto (fun n ↦ ((k_seq n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (k_seq n + 1), (f_pop (x i)) ^ 2) atTop (𝓝 m₂))
    (hlln6 : Tendsto (fun n ↦ ((k_seq n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (k_seq n + 1), (1 + ‖x i‖ ^ 6)) atTop (𝓝 m₆)) :
    Tendsto (fun n ↦ empiricalSampleVariance x (k_seq n) (f_seq n)) atTop (𝓝 (m₂ - m₁ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpow36 : ∀ z : E, (1 + ‖z‖ ^ 3) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 6) := fun z ↦ by
    nlinarith [sq_nonneg (1 - ‖z‖ ^ 3), show (‖z‖ ^ 3) ^ 2 = ‖z‖ ^ 6 by ring]
  have hpow3_le : ∀ z : E, 1 + ‖z‖ ^ 3 ≤ 2 * (1 + ‖z‖ ^ 6) := fun z ↦ by
    by_cases hz : ‖z‖ ≤ 1
    · have : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      have : 0 ≤ ‖z‖ ^ 6 := pow_nonneg (norm_nonneg z) 6
      linarith
    · push Not at hz
      have : ‖z‖ ^ 3 ≤ ‖z‖ ^ 6 := pow_le_pow_right₀ hz.le (by omega)
      have : 0 ≤ ‖z‖ ^ 6 := pow_nonneg (norm_nonneg z) 6
      linarith
  have hpt_diff : ∀ (n : ℕ) (z : E),
      |f_seq n z - f_pop z| ≤ 2 * normGs 0 (f_seq n - f_pop) * (1 + ‖z‖ ^ 6) ∧
      |(f_seq n z) ^ 2 - (f_pop z) ^ 2| ≤
        2 * (normGs 0 (f_seq n - f_pop) ^ 2 + 2 * B * normGs 0 (f_seq n - f_pop)) *
          (1 + ‖z‖ ^ 6) := fun n z ↦ by
    have hcls := mem_weightedClassGs_normGs (hdiff_mem n)
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff] at hcls
    have hd : |f_seq n z - f_pop z| ≤ normGs 0 (f_seq n - f_pop) * (1 + ‖z‖ ^ 3) := hcls.2.1 z
    have hη_nn : 0 ≤ normGs 0 (f_seq n - f_pop) := normGs_nonneg 0 _
    refine ⟨hd.trans ((mul_le_mul_of_nonneg_left (hpow3_le z) hη_nn).trans_eq (by ring)), ?_⟩
    have hsq_id : (f_seq n z) ^ 2 - (f_pop z) ^ 2 =
        (f_seq n z - f_pop z) ^ 2 + 2 * f_pop z * (f_seq n z - f_pop z) := by ring
    have hsq_tri : |(f_seq n z) ^ 2 - (f_pop z) ^ 2| ≤
        |f_seq n z - f_pop z| ^ 2 + 2 * |f_pop z| * |f_seq n z - f_pop z| := by
      rw [hsq_id]
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_pow]) ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    have ht1 : |f_seq n z - f_pop z| ^ 2 ≤
        normGs 0 (f_seq n - f_pop) ^ 2 * (1 + ‖z‖ ^ 3) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rwa [mul_pow] at this
    have ht2 : 2 * |f_pop z| * |f_seq n z - f_pop z| ≤
        2 * B * normGs 0 (f_seq n - f_pop) * (1 + ‖z‖ ^ 3) ^ 2 := by
      have hm := mul_le_mul (hf_pop z) hd (abs_nonneg _) (by positivity)
      calc 2 * |f_pop z| * |f_seq n z - f_pop z|
        _ = 2 * (|f_pop z| * |f_seq n z - f_pop z|) := by ring
        _ ≤ 2 * ((B * (1 + ‖z‖ ^ 3)) * (normGs 0 (f_seq n - f_pop) * (1 + ‖z‖ ^ 3))) :=
            mul_le_mul_of_nonneg_left hm zero_le_two
        _ = 2 * B * normGs 0 (f_seq n - f_pop) * (1 + ‖z‖ ^ 3) ^ 2 := by ring
    calc |(f_seq n z) ^ 2 - (f_pop z) ^ 2|
      _ ≤ (normGs 0 (f_seq n - f_pop) ^ 2 + 2 * B * normGs 0 (f_seq n - f_pop)) *
            (1 + ‖z‖ ^ 3) ^ 2 := by linarith
      _ ≤ (normGs 0 (f_seq n - f_pop) ^ 2 + 2 * B * normGs 0 (f_seq n - f_pop)) *
            (2 * (1 + ‖z‖ ^ 6)) :=
          mul_le_mul_of_nonneg_left (hpow36 z) (by positivity)
      _ = 2 * (normGs 0 (f_seq n - f_pop) ^ 2 + 2 * B * normGs 0 (f_seq n - f_pop)) *
            (1 + ‖z‖ ^ 6) := by ring
  -- Mean 1 convergence
  have hm1_diff : Tendsto (fun n ↦
      (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), f_seq n (x i)) -
      (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), f_pop (x i)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcoef1 : Tendsto (fun n ↦
        (2 * normGs 0 (f_seq n - f_pop)) *
          (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), (1 + ‖x i‖ ^ 6)))
        atTop (𝓝 0) := by
      have h0 := (hnorm_lim.const_mul 2).mul hlln6
      rwa [mul_zero, zero_mul] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcoef1
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hpt_diff n (x i)).1)) (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  have hm1_seq : Tendsto (fun n ↦
      ((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), f_seq n (x i))
      atTop (𝓝 m₁) := by
    simpa only [zero_add] using (hm1_diff.add hlln1).congr (fun _ ↦ sub_add_cancel _ _)
  -- Mean 2 convergence
  have hm2_diff : Tendsto (fun n ↦
      (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), (f_seq n (x i)) ^ 2) -
      (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), (f_pop (x i)) ^ 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcoef0 : Tendsto (fun n ↦
        (2 * (normGs 0 (f_seq n - f_pop) ^ 2 + 2 * B * normGs 0 (f_seq n - f_pop))) *
          (((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), (1 + ‖x i‖ ^ 6)))
        atTop (𝓝 0) := by
      have hp2 : Tendsto (fun n ↦ normGs 0 (f_seq n - f_pop) ^ 2) atTop (𝓝 0) := by
        simpa using hnorm_lim.pow 2
      have hp1 : Tendsto (fun n ↦ 2 * B * normGs 0 (f_seq n - f_pop)) atTop (𝓝 0) := by
        simpa using hnorm_lim.const_mul (2 * B)
      have h0 := ((hp2.add hp1).const_mul 2).mul hlln6
      rwa [zero_add, mul_zero, zero_mul] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcoef0
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (hpt_diff n (x i)).2)) (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  have hm2_seq : Tendsto (fun n ↦
      ((k_seq n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k_seq n + 1), (f_seq n (x i)) ^ 2)
      atTop (𝓝 m₂) := by
    simpa only [zero_add] using (hm2_diff.add hlln2).congr (fun _ ↦ sub_add_cancel _ _)
  exact hm2_seq.sub (hm1_seq.pow 2)

private lemma strong_law_succ_ae {Ω₀ E : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [MeasurableSpace E] {P : Measure E}
    {X : ℕ → Ω₀ → E} (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ)
    (hX_law : ∀ i, HasLaw (X i) P μ) {φ : E → ℝ} (hφ_m : Measurable φ) (hφ_i : Integrable φ P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), φ (X i ω)) atTop (𝓝 (∫ z, φ z ∂P)) := by
  let Z : ℕ → Ω₀ → ℝ := fun i ω ↦ φ (X i ω)
  have hZ_ind : iIndepFun Z μ := hX_ind.comp (fun _ ↦ φ) (fun _ ↦ hφ_m)
  have hZ_id : ∀ i, IdentDistrib (Z i) (Z 0) μ μ :=
    fun i ↦ ((hX_law i).identDistrib (hX_law 0)).comp hφ_m
  have hZ_int : Integrable (Z 0) μ := by
    have hi : Integrable φ (μ.map (X 0)) := by
      rw [(hX_law 0).map_eq]
      exact hφ_i
    exact (integrable_map_measure hφ_m.aestronglyMeasurable (hX_m 0).aemeasurable).1 hi
  have hZ_mean : μ[Z 0] = ∫ z, φ z ∂P :=
    (integral_map (hX_m 0).aemeasurable hφ_m.aestronglyMeasurable).symm.trans
      (by rw [(hX_law 0).map_eq])
  filter_upwards [ProbabilityTheory.strong_law_ae Z hZ_int
    (fun i j hij ↦ hZ_ind.indepFun hij) hZ_id] with ω hω
  rw [← hZ_mean]
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Z]
  rw [smul_eq_mul]

private lemma measurable_entropicCost_oneSample_seq {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_m : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (EuclideanSpace ℝ (Fin d)))
      Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q) =
      (fun w : Fin (n + 1) → E ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q) ∘
      (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
    funext fun _ ↦ by rw [Function.comp_apply, empiricalMeasure_eq_fintype]
  rw [heq]
  exact (continuous_entropicCost_empirical_oneSample (κ := Fin (n + 1)) hε hQ).measurable.comp
    (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)

private lemma measurable_entropicCost_twoSample_seq {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hY_m : ∀ j, Measurable (Y j)) (n k : ℕ) :
    Measurable (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) k :
        Measure (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) k : Measure E)) =
      (fun uv : (Fin (n + 1) → E) × (Fin (k + 1) → E) ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) ∘
      (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (k + 1) ↦ Y j ω))) :=
    funext fun _ ↦ by
      rw [Function.comp_apply, empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
  rw [heq]
  exact (continuous_entropicCost_empirical_twoSample (d := d)
    (κ := Fin (n + 1)) (ι := Fin (k + 1)) hε).measurable.comp
    ((Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i).prodMk
      (Measurable.of_eval fun j : Fin (k + 1) ↦ hY_m j))

private lemma oneSample_normGs_ae_and_natural_clt {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ normGs 0
      (normalizedPotentialLeft ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d))) Q -
        normalizedPotentialLeft ε P Q)) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d))) Q - entropicCost ε P Q))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ω₁ := Ω₀ × (ℕ → E)
  let νQ : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ Q
  let μ₁ : Measure Ω₁ := μ.prod νQ
  let X₁ : ℕ → Ω₁ → E := fun i p ↦ X i p.1
  let Y₁ : ℕ → Ω₁ → E := fun j p ↦ p.2 j
  have hX₁_m : ∀ i, Measurable (X₁ i) := fun i ↦ (hX_m i).comp measurable_fst
  have hY₁_m : ∀ j, Measurable (Y₁ j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hX₁_law : ∀ i, HasLaw (X₁ i) P μ₁ := fun i ↦
    ⟨(hX₁_m i).aemeasurable, by
      change (μ.prod νQ).map (X i ∘ Prod.fst) = P
      rw [← Measure.map_map (hX_m i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
        (hX_law i).map_eq]⟩
  have hY₁_law : ∀ j, HasLaw (Y₁ j) Q μ₁ := fun j ↦
    ⟨(hY₁_m j).aemeasurable, by
      change (μ.prod νQ).map ((fun w : ℕ → E ↦ w j) ∘ Prod.snd) = Q
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) j]⟩
  have hX₁_ind : iIndepFun X₁ μ₁ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX₁_m]
    have hcomp : (fun (p : Ω₁) (i : ℕ) ↦ X₁ i p) = (fun ω i ↦ X i ω) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_iff.2 hX_m) measurable_fst,
      show μ₁ = μ.prod νQ from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hX_m).1 hX_ind]
    congr 1
    funext i
    exact (hX_law i).map_eq.trans (hX₁_law i).map_eq.symm
  have hY₁_ind : iIndepFun Y₁ μ₁ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY₁_m]
    have hcomp : (fun (p : Ω₁) (j : ℕ) ↦ Y₁ j p) = Prod.snd := rfl
    rw [hcomp, show μ₁ = μ.prod νQ from rfl, Measure.map_snd_prod, measure_univ, one_smul]
    dsimp only [νQ]
    congr 1
    funext j
    exact (hY₁_law j).map_eq.symm
  have hae_μ₁ := tendsto_normGs_empiricalPotentials_ae 0 hε hP hQ
    hX₁_m hX₁_ind hX₁_law hY₁_m hY₁_ind hY₁_law
  let S_good : Set Ω₀ := {ω | Tendsto (fun n ↦ normGs 0
    (normalizedPotentialLeft ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
      normalizedPotentialLeft ε P Q)) atTop (𝓝 0)}
  have hS_ae : ∀ᵐ ω ∂μ, ω ∈ S_good := by
    have hprod_ae : ∀ᵐ p : Ω₁ ∂(μ.prod νQ), p.1 ∈ S_good := hae_μ₁.mono fun p hp ↦ hp.1
    rw [ae_iff] at hprod_ae ⊢
    have hpre : {p : Ω₁ | p.1 ∉ S_good} = S_goodᶜ ×ˢ univ := by
      ext ⟨ω, w⟩
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [hpre, Measure.prod_prod, measure_univ, mul_one] at hprod_ae
    exact hprod_ae
  have hnat1 := (entropicCost_natural_clt hε hP hQ hX₁_m hX₁_ind hX₁_law
    hY₁_m hY₁_ind hY₁_law hfg_star).1
  have hm_Z : ∀ n, Measurable (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      (entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        entropicCost ε P Q)) :=
    fun n ↦ measurable_const.mul ((measurable_entropicCost_oneSample_seq hε hQ hX_m n).sub
      measurable_const)
  refine ⟨hS_ae, fun n ↦ (hm_Z n).aemeasurable, aemeasurable_id, hnat1.tendsto.congr fun n ↦ ?_⟩
  apply Subtype.ext
  change μ₁.map ((fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
    (entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
      entropicCost ε P Q)) ∘ Prod.fst) = _
  rw [← Measure.map_map (hm_Z n) measurable_fst, show μ₁ = μ.prod νQ from rfl,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Almost-sure and in-probability consistency of the one-sample empirical variance estimator
$\hat{\sigma}_n^2 \to \mathrm{Var}_P(f^*_\varepsilon)$ (`\eqref{estimated_variance}`,
`sinkhornFINAL.tex:471–478`). -/
theorem tendsto_empiricalVarianceOneSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    (∀ n, Measurable (fun ω ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)
      atTop (𝓝 (Var[f_star; P]))) ∧
    TendstoInMeasure μ (fun n ω ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)
      atTop (fun _ ↦ Var[f_star; P]) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm_n : ∀ n, Measurable (fun ω ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n) :=
    fun n ↦ measurable_empiricalVarianceOneSample hε hQ hX_m n
  obtain ⟨hf0_c, _, hnorm0⟩ := normalizedPotentialPair_spec hε hP hQ
  have hvar_eq : Var[f_star; P] = Var[normalizedPotentialLeft ε P Q; P] :=
    (variance_optimalPotential_eq hε hfg_star (hnorm0.isOptimalPotentialPair hε)).1
  have hS_ae := (oneSample_normGs_ae_and_natural_clt hε hP hQ hX_m hX_ind hX_law hfg_star).1
  obtain ⟨B, hB_nn, hpt_pop, hmem_pop_f, _⟩ :=
    normalizedPotential_mem_weightedSpaceGs_zero hε hP hQ
  let f₀ := normalizedPotentialLeft ε P Q
  have hf₀_lp := (memLp_two_optimalPotential hε hP hQ (hnorm0.isOptimalPotentialPair hε)).1
  have hf₀_i : Integrable f₀ P :=
    ((isOptimalPotentialPair_iff ε P Q _ _).1 (hnorm0.isOptimalPotentialPair hε)).2.2.1
  have hf₀2_i : Integrable (fun z ↦ (f₀ z) ^ 2) P :=
    (memLp_two_iff_integrable_sq hf0_c.continuous.aestronglyMeasurable).1 hf₀_lp
  have hvar_sub : Var[f₀; P] = (∫ z, (f₀ z) ^ 2 ∂P) - (∫ z, f₀ z ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hf₀_lp
  have hlln1 := strong_law_succ_ae hX_m hX_ind hX_law hf0_c.continuous.measurable hf₀_i
  have hlln2 := strong_law_succ_ae hX_m hX_ind hX_law
    (hf0_c.continuous.pow 2).measurable hf₀2_i
  have hlln6 := strong_law_succ_ae hX_m hX_ind hX_law
    (continuous_const.add (continuous_norm.pow 6)).measurable
    ((integrable_const 1).add (hP.integrable_norm_pow 6))
  have hae_var : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)
      atTop (𝓝 (Var[f_star; P])) := by
    filter_upwards [hS_ae, hlln1, hlln2, hlln6] with ω hnorm h1 h2 h6
    rw [hvar_eq, hvar_sub]
    refine tendsto_empiricalSampleVariance_of_normGs_zero (k_seq := id) hB_nn
      (fun z ↦ (hpt_pop z).1) (fun n ↦ ?_) hnorm h1 h2 h6
    obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
    obtain ⟨B_n, hBn_nn, hpt_n, _, _⟩ :=
      normalizedPotential_mem_weightedSpaceGs_zero hε hPn_sub hQ
    obtain ⟨hfn_c, _, _⟩ := normalizedPotentialPair_spec hε hPn_sub hQ
    rw [weightedSpaceGs_def]
    refine mem_iUnion₂.2 ⟨B_n + B, add_nonneg hBn_nn hB_nn, ?_⟩
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨(hfn_c.sub hf0_c).of_le (WithTop.coe_le_coe.2 le_top), fun z ↦ ?_,
      fun _ ha hb _ ↦ by omega⟩
    dsimp only [Pi.sub_apply]
    linarith [abs_sub (normalizedPotentialLeft ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q z) (f₀ z),
      (hpt_n z).1, (hpt_pop z).1]
  exact ⟨hm_n, hae_var,
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_n n).aestronglyMeasurable) hae_var⟩

/-- Almost-sure and in-probability consistency of the two-sample empirical variance estimator
$\hat{\sigma}_{n,m_n}^2 \to (1 - \lambda)\mathrm{Var}_P(f^*_\varepsilon) +
\lambda\mathrm{Var}_Q(g^*_\varepsilon)$ (`\eqref{estimated_variance2}`,
`sinkhornFINAL.tex:1100–1102`). -/
theorem tendsto_empiricalVarianceTwoSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    {m : ℕ → ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (hlam_lim : Tendsto (fun n ↦
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop (𝓝 lam)) :
    (∀ n, Measurable (fun ω ↦
      empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦
        empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))
      atTop (𝓝 ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]))) ∧
    TendstoInMeasure μ
      (fun n ω ↦ empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))
      atTop (fun _ ↦ (1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm_nm : ∀ n, Measurable (fun ω ↦
      empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n)) :=
    fun n ↦ measurable_empiricalVarianceTwoSample hε hX_m hY_m n (m n)
  -- `m n → ∞` since `(n + 1) / (n + m n + 2) → lam < 1`
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let mid := (1 + lam) / 2
    have hlam_lt_mid : lam < mid := by
      dsimp only [mid]
      linarith
    have hmid_lt1 : mid < 1 := by
      dsimp only [mid]
      linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlam_lim).2 mid hlam_lt_mid)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ))
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hr : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) < mid :=
      hN₀ n ((le_max_left N₀ N₁).trans hn)
    have hn_gt : (mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) :=
      hN₁.trans_le (by exact_mod_cast ((le_max_right N₀ N₁).trans hn).trans (Nat.le_succ n))
    rw [div_lt_iff₀ (by positivity)] at hr
    have h1m : 0 < 1 - mid := by linarith
    have hmul1 : (1 - mid) * ((n + 1 : ℕ) : ℝ) < mid * ((m n + 1 : ℕ) : ℝ) := by linarith
    have hmul0 := mul_lt_mul_of_pos_left hn_gt h1m
    rw [show (1 - mid) * ((mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ)) =
      mid * ((M + 1 : ℕ) : ℝ) by field_simp [h1m.ne']] at hmul0
    have hmid_pos : 0 < mid := by
      dsimp only [mid]
      linarith
    have hlt_real : ((M + 1 : ℕ) : ℝ) < ((m n + 1 : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_left (hmul0.trans hmul1) hmid_pos.le
    have hlt_nat : M + 1 < m n + 1 := by exact_mod_cast hlt_real
    omega
  have h1m_lim : Tendsto (fun n ↦
      ((m n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop (𝓝 (1 - lam)) := by
    refine (tendsto_const_nhds.sub hlam_lim).congr fun n ↦ ?_
    have hpos : (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  obtain ⟨hf0_c, hg0_c, hnorm0⟩ := normalizedPotentialPair_spec hε hP hQ
  obtain ⟨hvar_f_eq, hvar_g_eq⟩ :=
    variance_optimalPotential_eq hε hfg_star (hnorm0.isOptimalPotentialPair hε)
  obtain ⟨B, hB_nn, hpt_pop, _, _⟩ :=
    normalizedPotential_mem_weightedSpaceGs_zero hε hP hQ
  let f₀ := normalizedPotentialLeft ε P Q
  let g₀ := normalizedPotentialRight ε P Q
  obtain ⟨hf₀_lp, hg₀_lp⟩ := memLp_two_optimalPotential hε hP hQ
    (hnorm0.isOptimalPotentialPair hε)
  have hopt0 := (isOptimalPotentialPair_iff ε P Q _ _).1 (hnorm0.isOptimalPotentialPair hε)
  have hf₀2_i : Integrable (fun z ↦ (f₀ z) ^ 2) P :=
    (memLp_two_iff_integrable_sq hf0_c.continuous.aestronglyMeasurable).1 hf₀_lp
  have hg₀2_i : Integrable (fun z ↦ (g₀ z) ^ 2) Q :=
    (memLp_two_iff_integrable_sq hg0_c.continuous.aestronglyMeasurable).1 hg₀_lp
  have hvar_f_sub : Var[f₀; P] = (∫ z, (f₀ z) ^ 2 ∂P) - (∫ z, f₀ z ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hf₀_lp
  have hvar_g_sub : Var[g₀; Q] = (∫ z, (g₀ z) ^ 2 ∂Q) - (∫ z, g₀ z ∂Q) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hg₀_lp
  have hae_pot := tendsto_normGs_empiricalPotentials_ae 0 hε hP hQ
    hX_m hX_ind hX_law hY_m hY_ind hY_law
  have hlln_X1 := strong_law_succ_ae hX_m hX_ind hX_law hf0_c.continuous.measurable hopt0.2.2.1
  have hlln_X2 := strong_law_succ_ae hX_m hX_ind hX_law (hf0_c.continuous.pow 2).measurable hf₀2_i
  have hlln_X6 := strong_law_succ_ae hX_m hX_ind hX_law
    (continuous_const.add (continuous_norm.pow 6)).measurable
    ((integrable_const 1).add (hP.integrable_norm_pow 6))
  have hlln_Y1 := strong_law_succ_ae hY_m hY_ind hY_law hg0_c.continuous.measurable hopt0.2.2.2.1
  have hlln_Y2 := strong_law_succ_ae hY_m hY_ind hY_law (hg0_c.continuous.pow 2).measurable hg₀2_i
  have hlln_Y6 := strong_law_succ_ae hY_m hY_ind hY_law
    (continuous_const.add (continuous_norm.pow 6)).measurable
    ((integrable_const 1).add (hQ.integrable_norm_pow 6))
  have hae_var2 : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))
      atTop (𝓝 ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q])) := by
    filter_upwards [hae_pot, hlln_X1, hlln_X2, hlln_X6, hlln_Y1, hlln_Y2, hlln_Y6]
      with ω hpot hx1 hx2 hx6 hy1 hy2 hy6
    have hnorm_f : Tendsto (fun n ↦ normGs 0
        (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) - f₀))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := hpot.2.2.2.2 δ hδ
      obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.1 hm_top) N₀
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg _ _)]
      exact (hN₀ n (m n) (le_min ((le_max_left N₀ N₁).trans hn)
        (hN₁ n ((le_max_right N₀ N₁).trans hn)))).1
    have hnorm_g : Tendsto (fun n ↦ normGs 0
        (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) - g₀))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := hpot.2.2.2.2 δ hδ
      obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.1 hm_top) N₀
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (normGs_nonneg _ _)]
      exact (hN₀ n (m n) (le_min ((le_max_left N₀ N₁).trans hn)
        (hN₁ n ((le_max_right N₀ N₁).trans hn)))).2
    have hmem_nm : ∀ n,
        normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) - f₀ ∈
          weightedSpaceGs d 0 ∧
        normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) - g₀ ∈
          weightedSpaceGs d 0 := fun n ↦ by
      obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
      obtain ⟨_, hQm_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype
          (fun j : Fin (m n + 1) ↦ Y j ω)⟩
      obtain ⟨B_n, hBn_nn, hpt_n, _, _⟩ :=
        normalizedPotential_mem_weightedSpaceGs_zero hε hPn_sub hQm_sub
      obtain ⟨hfn_c, hgn_c, _⟩ := normalizedPotentialPair_spec hε hPn_sub hQm_sub
      refine ⟨?_, ?_⟩
      · rw [weightedSpaceGs_def]
        refine mem_iUnion₂.2 ⟨B_n + B, add_nonneg hBn_nn hB_nn, ?_⟩
        rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
        refine ⟨(hfn_c.sub hf0_c).of_le (WithTop.coe_le_coe.2 le_top), fun z ↦ ?_,
          fun _ ha hb _ ↦ by omega⟩
        dsimp only [Pi.sub_apply]
        linarith [abs_sub (normalizedPotentialLeft ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) z) (f₀ z),
          (hpt_n z).1, (hpt_pop z).1]
      · rw [weightedSpaceGs_def]
        refine mem_iUnion₂.2 ⟨B_n + B, add_nonneg hBn_nn hB_nn, ?_⟩
        rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
        refine ⟨(hgn_c.sub hg0_c).of_le (WithTop.coe_le_coe.2 le_top), fun z ↦ ?_,
          fun _ ha hb _ ↦ by omega⟩
        dsimp only [Pi.sub_apply]
        linarith [abs_sub (normalizedPotentialRight ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) z) (g₀ z),
          (hpt_n z).2, (hpt_pop z).2]
    have hv_f := tendsto_empiricalSampleVariance_of_normGs_zero (k_seq := id) hB_nn
      (fun z ↦ (hpt_pop z).1) (fun n ↦ (hmem_nm n).1) hnorm_f hx1 hx2 hx6
    have hv_g := tendsto_empiricalSampleVariance_of_normGs_zero (k_seq := m) hB_nn
      (fun z ↦ (hpt_pop z).2) (fun n ↦ (hmem_nm n).2) hnorm_g
      (hy1.comp hm_top) (hy2.comp hm_top) (hy6.comp hm_top)
    rw [hvar_f_eq, hvar_g_eq, hvar_f_sub, hvar_g_sub]
    exact (h1m_lim.mul hv_f).add (hlam_lim.mul hv_g)
  exact ⟨hm_nm, hae_var2,
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_nm n).aestronglyMeasurable) hae_var2⟩


/-! ### 2. Plug-In Studentized CLTs and Asymptotic Confidence Intervals -/

private lemma tendstoInDistribution_div_of_tendstoInMeasure_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Z S : ℕ → Ω₀ → ℝ} {v : ℝ} (hv : 0 < v)
    (hZ_m : ∀ n, Measurable (Z n)) (hS_m : ∀ n, Measurable (S n))
    (hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v.toNNReal))
    (hS : TendstoInMeasure μ S atTop (fun _ ↦ Real.sqrt v)) :
    TendstoInDistribution (fun n ω ↦ Z n ω / S n ω) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 1) := by
  let c := Real.sqrt v
  have hc : 0 < c := Real.sqrt_pos.2 hv
  let ψ : ℝ × ℝ → ℝ := fun p ↦ p.1 / max (c / 2) p.2
  have hψ_c : Continuous ψ :=
    continuous_fst.div (continuous_const.max continuous_snd) fun p ↦
      ne_of_gt (lt_of_lt_of_le (half_pos hc) (le_max_left _ _))
  have hslut := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    hψ_c hS (fun n ↦ (hS_m n).aemeasurable)
  have hmap_law : (gaussianReal 0 v.toNNReal).map (ψ ∘ fun x ↦ (x, c)) = gaussianReal 0 1 := by
    have hfn : (ψ ∘ fun x : ℝ ↦ (x, c)) = (· / c) := funext fun x ↦ by
      dsimp only [ψ, Function.comp_apply]
      rw [max_eq_right (by linarith : c / 2 ≤ c)]
    rw [hfn, gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le,
      div_self hv.ne', NNReal.coe_one]
  have hlim_eq :
      (⟨(gaussianReal 0 v.toNNReal).map (fun ω ↦ ψ (id ω, Real.sqrt v)),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, Measure.map_id]
      exact hmap_law)
  have hslut' : TendstoInDistribution (fun n ω ↦ ψ (Z n ω, S n ω)) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) :=
    ⟨hslut.forall_aemeasurable, aemeasurable_id, by
      rw [← hlim_eq]
      exact hslut.tendsto⟩
  have hdiff_prob : TendstoInMeasure μ (fun n ω ↦ Z n ω / S n ω - ψ (Z n ω, S n ω))
      atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ _
    have hS_half := (tendstoInMeasure_iff_measureReal_norm.1 hS) (c / 2) (half_pos hc)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hS_half
    intro ω hω
    change δ ≤ ‖Z n ω / S n ω - ψ (Z n ω, S n ω) - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs] at hω
    change c / 2 ≤ ‖S n ω - c‖
    rw [Real.norm_eq_abs]
    by_contra hlt
    push Not at hlt
    have hge : c / 2 ≤ S n ω := by linarith [(abs_lt.1 hlt).1]
    have heq : ψ (Z n ω, S n ω) = Z n ω / S n ω := by
      dsimp only [ψ]
      rw [max_eq_right hge]
    rw [heq, sub_self, abs_zero] at hω
    linarith [‹0 < δ›]
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ Z n ω / S n ω) (id : ℝ → ℝ) hslut' hdiff_prob
    (fun n ↦ ((hZ_m n).div (hS_m n)).aemeasurable)

/-- Studentized one-sample central limit theorem (`sinkhornFINAL.tex:480`): when
$\mathrm{Var}_P(f^*_\varepsilon) > 0$,
$\frac{\sqrt{n + 1}}{\hat{\sigma}_n}(S_\varepsilon(P_n, Q) - S_\varepsilon(P, Q))
\xrightarrow{w} \mathcal{N}(0, 1)$. -/
theorem studentized_clt_oneSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    (hvar_pos : 0 < Var[f_star; P]) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (Real.sqrt ((n + 1 : ℕ) : ℝ) * (entropicCost ε (Pn ω n) Q - entropicCost ε P Q)) /
          Real.sqrt (empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
  have hZ_clt := (oneSample_normGs_ae_and_natural_clt hε hP hQ hX_m hX_ind hX_law hfg_star).2
  have hm_Z : ∀ n, Measurable (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      (entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d))) Q - entropicCost ε P Q)) :=
    fun n ↦ measurable_const.mul ((measurable_entropicCost_oneSample_seq hε hQ hX_m n).sub
      measurable_const)
  obtain ⟨hm_var, hae_var, _⟩ := tendsto_empiricalVarianceOneSample hε hP hQ
    hX_m hX_ind hX_law hfg_star
  have hm_S : ∀ n, Measurable (fun ω ↦
      Real.sqrt (empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)) :=
    fun n ↦ Real.continuous_sqrt.measurable.comp (hm_var n)
  have hS_prob : TendstoInMeasure μ
      (fun n ω ↦ Real.sqrt (empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n))
      atTop (fun _ ↦ Real.sqrt (Var[f_star; P])) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_S n).aestronglyMeasurable)
      (hae_var.mono fun _ hω ↦ (Real.continuous_sqrt.tendsto _).comp hω)
  exact tendstoInDistribution_div_of_tendstoInMeasure_pos hvar_pos hm_Z hm_S hZ_clt hS_prob

/-- Population-standardized two-sample central limit theorem `\eqref{empirical_tcl}`
(`sinkhornFINAL.tex:1096`). -/
theorem studentized_population_clt_twoSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    (hXY_ind : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    {m : ℕ → ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (hlam_lim : Tendsto (fun n ↦
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop (𝓝 lam))
    (hvar_pos : 0 < (1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω k ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) k :
        Measure (EuclideanSpace ℝ (Fin d)));
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          (entropicCost ε (Pn ω n) (Qm ω (m n)) - entropicCost ε P Q)) /
          Real.sqrt ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hZ := (entropicCost_natural_clt hε hP hQ hX_m hX_ind hX_law hY_m hY_ind hY_law
    hfg_star).2 hXY_ind hlam_pos hlam_lt1 hlam_lim
  have hm_Z : ∀ n, Measurable (fun ω ↦
      Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
        (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) -
          entropicCost ε P Q)) :=
    fun n ↦ measurable_const.mul
      ((measurable_entropicCost_twoSample_seq hε hX_m hY_m n (m n)).sub measurable_const)
  exact tendstoInDistribution_div_of_tendstoInMeasure_pos hvar_pos hm_Z
    (fun _ ↦ measurable_const) hZ
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds))

/-- Plug-in Studentized two-sample central limit theorem (`sinkhornFINAL.tex:1096–1106`):
$\sqrt{\frac{(n+1)(m_n+1)}{n+m_n+2}} \frac{1}{\hat{\sigma}_{n,m_n}}
(S_\varepsilon(P_n, Q_{m_n}) - S_\varepsilon(P, Q)) \xrightarrow{w} \mathcal{N}(0, 1)$. -/
theorem studentized_clt_twoSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    (hXY_ind : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    {m : ℕ → ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (hlam_lim : Tendsto (fun n ↦
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop (𝓝 lam))
    (hvar_pos : 0 < (1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω k ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) k :
        Measure (EuclideanSpace ℝ (Fin d)));
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          (entropicCost ε (Pn ω n) (Qm ω (m n)) - entropicCost ε P Q)) /
          Real.sqrt (empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n)))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hZ := (entropicCost_natural_clt hε hP hQ hX_m hX_ind hX_law hY_m hY_ind hY_law
    hfg_star).2 hXY_ind hlam_pos hlam_lt1 hlam_lim
  have hm_Z : ∀ n, Measurable (fun ω ↦
      Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
        (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) -
          entropicCost ε P Q)) :=
    fun n ↦ measurable_const.mul
      ((measurable_entropicCost_twoSample_seq hε hX_m hY_m n (m n)).sub measurable_const)
  obtain ⟨hm_var2, hae_var2, _⟩ := tendsto_empiricalVarianceTwoSample hε hP hQ
    hX_m hX_ind hX_law hY_m hY_ind hY_law hfg_star hlam_pos hlam_lt1 hlam_lim
  have hm_S : ∀ n, Measurable (fun ω ↦
      Real.sqrt (empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))) :=
    fun n ↦ Real.continuous_sqrt.measurable.comp (hm_var2 n)
  have hS_prob : TendstoInMeasure μ
      (fun n ω ↦ Real.sqrt (empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n)))
      atTop (fun _ ↦ Real.sqrt ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q])) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_S n).aestronglyMeasurable)
      (hae_var2.mono fun _ hω ↦ (Real.continuous_sqrt.tendsto _).comp hω)
  exact tendstoInDistribution_div_of_tendstoInMeasure_pos hvar_pos hm_Z hm_S hZ hS_prob

/-- Standard normal $\beta$-quantile $z_\beta$ (`sinkhornFINAL.tex:481`, `1102`). -/
def normalQuantile (β : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile β

theorem normalQuantile_def (β : ℝ) :
    normalQuantile β = (gaussianReal 0 1).quantile β := by
  rfl

/-- One-sample asymptotic confidence interval `\eqref{ref3.10}` (`sinkhornFINAL.tex:483`):
$[S_\varepsilon(P_n, Q) - \frac{\hat{\sigma}_n}{\sqrt{n+1}} z_{1-\alpha/2},
  S_\varepsilon(P_n, Q) + \frac{\hat{\sigma}_n}{\sqrt{n+1}} z_{1-\alpha/2}]$. -/
def confidenceIntervalOneSample {d : ℕ} (ε : ℝ≥0) (α : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (Q : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Set ℝ :=
  let s_hat := entropicCost ε
    (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) Q
  let half_w := (Real.sqrt (empiricalVarianceOneSample ε x Q n) /
    Real.sqrt ((n + 1 : ℕ) : ℝ)) * normalQuantile (1 - α / 2)
  Icc (s_hat - half_w) (s_hat + half_w)

theorem confidenceIntervalOneSample_def {d : ℕ} (ε : ℝ≥0) (α : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (Q : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    confidenceIntervalOneSample ε α x Q n =
      let s_hat := entropicCost ε
        (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d))) Q
      let half_w := (Real.sqrt (empiricalVarianceOneSample ε x Q n) /
        Real.sqrt ((n + 1 : ℕ) : ℝ)) * normalQuantile (1 - α / 2)
      Icc (s_hat - half_w) (s_hat + half_w) := by
  rfl

/-- Two-sample asymptotic confidence interval $CI^{n,m}_\alpha$ (`sinkhornFINAL.tex:1104`):
$[S_\varepsilon(P_n, Q_m) \pm \hat{\sigma}_{n,m} \sqrt{\frac{n + m + 2}{(n+1)(m+1)}}
  z_{1-\alpha/2}]$. -/
def confidenceIntervalTwoSample {d : ℕ} (ε : ℝ≥0) (α : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) : Set ℝ :=
  let s_hat := entropicCost ε
    (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
    (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d)))
  let half_w := Real.sqrt (empiricalVarianceTwoSample ε x y n m) *
    Real.sqrt ((((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) /
      (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) * normalQuantile (1 - α / 2)
  Icc (s_hat - half_w) (s_hat + half_w)

theorem confidenceIntervalTwoSample_def {d : ℕ} (ε : ℝ≥0) (α : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) (n m : ℕ) :
    confidenceIntervalTwoSample ε α x y n m =
      let s_hat := entropicCost ε
        (TauCeti.Probability.empiricalMeasure x n : Measure (EuclideanSpace ℝ (Fin d)))
        (TauCeti.Probability.empiricalMeasure y m : Measure (EuclideanSpace ℝ (Fin d)))
      let half_w := Real.sqrt (empiricalVarianceTwoSample ε x y n m) *
        Real.sqrt ((((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) * normalQuantile (1 - α / 2)
      Icc (s_hat - half_w) (s_hat + half_w) := by
  rfl

private lemma gaussianReal_std_measureReal_Icc_quantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < normalQuantile (1 - α / 2) ∧
    (gaussianReal 0 1).real (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) =
      1 - α := by
  let ν := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hneg_ν : ν.neg = ν := by
    rw [Measure.neg_def]
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have ht0 : 0 < 1 - α / 2 := by linarith
  have ht1 : 1 - α / 2 < 1 := by linarith
  have hcdf0 : cdf ν 0 = 1 / 2 := by
    have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := ν) (x := 0)
      (by simp [measure_singleton])
    rw [hneg_ν, neg_zero] at h
    linarith
  let z := normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := by
    rw [show z = ν.quantile (1 - α / 2) from normalQuantile_def _,
      Measure.lt_quantile_iff ν ht0 ht1, hcdf0]
    linarith
  refine ⟨hz_pos, ?_⟩
  have hcdf_z : cdf ν z = 1 - α / 2 := by
    rw [show z = ν.quantile (1 - α / 2) from normalQuantile_def _]
    exact Measure.cdf_quantile' ν ht0 ht1 (measure_singleton _)
  have hcdf_nz : cdf ν (-z) = α / 2 := by
    have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := ν) (x := -z)
      (by simp [measure_singleton])
    rw [hneg_ν, neg_neg, hcdf_z] at h
    linarith
  have hIcc_eq : Icc (-z) z = Iic z \ Iio (-z) := by
    ext u
    simp only [mem_Icc, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt]
    tauto
  rw [hIcc_eq, measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 (by linarith)))
    measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, ← cdf_eq_real,
    hcdf_z, hcdf_nz]
  ring

private lemma tendsto_coverage_of_studentized_clt {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {S_hat S_se : ℕ → Ω₀ → ℝ} {r_seq : ℕ → ℝ}
    {θ c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hr : ∀ n, 0 < r_seq n)
    (hm_hat : ∀ n, Measurable (S_hat n)) (hm_se : ∀ n, Measurable (S_se n))
    (hse_nn : ∀ n ω, 0 ≤ S_se n ω)
    (hclt : TendstoInDistribution
      (fun n ω ↦ (r_seq n * (S_hat n ω - θ)) / S_se n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1))
    (hse_prob : TendstoInMeasure μ S_se atTop (fun _ ↦ c)) :
    Tendsto (fun n ↦ μ.real {ω |
      θ ∈ Icc (S_hat n ω - (S_se n ω / r_seq n) * normalQuantile (1 - α / 2))
               (S_hat n ω + (S_se n ω / r_seq n) * normalQuantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  let z := normalQuantile (1 - α / 2)
  obtain ⟨hz_pos, hIcc_prob⟩ := gaussianReal_std_measureReal_Icc_quantile hα0 hα1
  let ν := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  let T : ℕ → Ω₀ → ℝ := fun n ω ↦ (r_seq n * (S_hat n ω - θ)) / S_se n ω
  have hm_T : ∀ n, Measurable (T n) :=
    fun n ↦ (measurable_const.mul ((hm_hat n).sub measurable_const)).div (hm_se n)
  let ν_pm : ProbabilityMeasure ℝ := ⟨ν.map (id : ℝ → ℝ), inferInstance⟩
  have hbdry : (ν_pm : Measure ℝ) (frontier (Icc (-z) z)) = 0 := by
    rw [ProbabilityMeasure.coe_mk, Measure.map_id]
    have hsub : frontier (Icc (-z) z) ⊆ {-z} ∪ {z} := by
      rw [frontier, closure_Icc, interior_Icc]
      intro u ⟨hu1, hu2⟩
      rw [mem_Ioo, not_and_or] at hu2
      rcases hu2 with h | h
      · exact Or.inl (mem_singleton_iff.2 (le_antisymm (not_lt.1 h) hu1.1))
      · exact Or.inr (mem_singleton_iff.2 (le_antisymm hu1.2 (not_lt.1 h)))
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  have hport : Tendsto (fun n ↦
      ((⟨μ.map (T n), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Icc (-z) z))
      atTop (𝓝 ((ν_pm : Measure ℝ) (Icc (-z) z))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto hbdry
  have hfin_lim : (ν_pm : Measure ℝ) (Icc (-z) z) ≠ ⊤ := measure_ne_top (ν_pm : Measure ℝ) _
  have hport_real := (ENNReal.tendsto_toReal hfin_lim).comp hport
  have hT_lim : Tendsto (fun n ↦ μ.real {ω | T n ω ∈ Icc (-z) z}) atTop (𝓝 (1 - α)) := by
    refine hport_real.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
    · dsimp only [Function.comp_apply]
      rw [Measure.map_apply (hm_T n) isClosed_Icc.measurableSet]
      rfl
    · congr 1
      rw [ProbabilityMeasure.coe_mk, Measure.map_id, ← measureReal_def]
      exact hIcc_prob
  -- Compare `CI` coverage event with `{ω | T n ω ∈ Icc (-z) z}` off `{ω | S_se n ω = 0}`
  let E_ci : ℕ → Set Ω₀ := fun n ↦ {ω |
    θ ∈ Icc (S_hat n ω - (S_se n ω / r_seq n) * z) (S_hat n ω + (S_se n ω / r_seq n) * z)}
  let E_T : ℕ → Set Ω₀ := fun n ↦ {ω | T n ω ∈ Icc (-z) z}
  have hm_ci : ∀ n, MeasurableSet (E_ci n) := fun n ↦
    (measurableSet_le ((hm_hat n).sub (((hm_se n).div_const _).mul_const z)) measurable_const).inter
      (measurableSet_le measurable_const ((hm_hat n).add (((hm_se n).div_const _).mul_const z)))
  have hm_ET : ∀ n, MeasurableSet (E_T n) := fun n ↦ isClosed_Icc.measurableSet.preimage (hm_T n)
  have hagree : ∀ (n : ℕ) (ω : Ω₀), 0 < S_se n ω → (ω ∈ E_ci n ↔ ω ∈ E_T n) :=
    fun n ω hse_pos ↦ by
      have hr_n := hr n
      have hq_pos : 0 < S_se n ω / r_seq n := div_pos hse_pos hr_n
      have heq_T : T n ω = (S_hat n ω - θ) / (S_se n ω / r_seq n) := by
        dsimp only [T]
        field_simp [hr_n.ne', hse_pos.ne']
      simp only [E_ci, E_T, Set.mem_ofPred_eq, mem_Icc, heq_T, le_div_iff₀ hq_pos,
        div_le_iff₀ hq_pos]
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
  have hdiff_zero : Tendsto (fun n ↦ μ.real (E_ci n) - μ.real (E_T n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbad := (tendstoInMeasure_iff_measureReal_norm.1 hse_prob) (c / 2) (half_pos hc)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbad
    rw [Real.norm_eq_abs]
    let B_n : Set Ω₀ := {ω | c / 2 ≤ ‖S_se n ω - c‖}
    have hsub1 : E_ci n \ E_T n ⊆ B_n := fun ω ⟨h1, h2⟩ ↦ by
      change c / 2 ≤ ‖S_se n ω - c‖
      rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le (hse_nn n ω) with h0 | hpos
      · rw [← h0, zero_sub, abs_neg, abs_of_pos hc]
        linarith
      · exact False.elim (h2 ((hagree n ω hpos).1 h1))
    have hsub2 : E_T n \ E_ci n ⊆ B_n := fun ω ⟨h1, h2⟩ ↦ by
      change c / 2 ≤ ‖S_se n ω - c‖
      rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le (hse_nn n ω) with h0 | hpos
      · rw [← h0, zero_sub, abs_neg, abs_of_pos hc]
        linarith
      · exact False.elim (h2 ((hagree n ω hpos).2 h1))
    have hle1 : μ.real (E_ci n) - μ.real (E_T n) ≤ μ.real B_n := by
      have hunion : E_ci n ⊆ E_T n ∪ (E_ci n \ E_T n) := fun ω hω ↦
        by_cases Or.inl fun h ↦ Or.inr ⟨hω, h⟩
      have hm := (measureReal_mono (μ := μ) hunion (measure_ne_top μ _)).trans
        (measureReal_union_le _ _)
      linarith [measureReal_mono (μ := μ) hsub1 (measure_ne_top μ _)]
    have hle2 : μ.real (E_T n) - μ.real (E_ci n) ≤ μ.real B_n := by
      have hunion : E_T n ⊆ E_ci n ∪ (E_T n \ E_ci n) := fun ω hω ↦
        by_cases Or.inl fun h ↦ Or.inr ⟨hω, h⟩
      have hm := (measureReal_mono (μ := μ) hunion (measure_ne_top μ _)).trans
        (measureReal_union_le _ _)
      linarith [measureReal_mono (μ := μ) hsub2 (measure_ne_top μ _)]
    exact abs_sub_le_iff.2 ⟨hle1, hle2⟩
  simpa only [zero_add] using (hdiff_zero.add hT_lim).congr (fun _ ↦ sub_add_cancel _ _)

/-- Asymptotic $1 - \alpha$ coverage of the one-sample confidence interval `\eqref{ref3.10}`
(`sinkhornFINAL.tex:483–485`). -/
theorem asymptotic_coverage_confidenceIntervalOneSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    (hvar_pos : 0 < Var[f_star; P]) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ μ.real {ω |
      entropicCost ε P Q ∈ confidenceIntervalOneSample ε α (fun i ↦ X i ω) Q n})
      atTop (𝓝 (1 - α)) := by
  have hclt := studentized_clt_oneSample hε hP hQ hX_m hX_ind hX_law hfg_star hvar_pos
  obtain ⟨hm_var, hae_var, _⟩ := tendsto_empiricalVarianceOneSample hε hP hQ
    hX_m hX_ind hX_law hfg_star
  have hm_hat := measurable_entropicCost_oneSample_seq hε hQ hX_m
  have hm_se : ∀ n, Measurable (fun ω ↦
      Real.sqrt (empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n)) :=
    fun n ↦ Real.continuous_sqrt.measurable.comp (hm_var n)
  have hse_prob : TendstoInMeasure μ
      (fun n ω ↦ Real.sqrt (empiricalVarianceOneSample ε (fun i ↦ X i ω) Q n))
      atTop (fun _ ↦ Real.sqrt (Var[f_star; P])) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_se n).aestronglyMeasurable)
      (hae_var.mono fun _ hω ↦ (Real.continuous_sqrt.tendsto _).comp hω)
  exact tendsto_coverage_of_studentized_clt hα0 hα1 (Real.sqrt_pos.2 hvar_pos)
    (fun n ↦ Real.sqrt_pos.2 (by positivity)) hm_hat hm_se
    (fun _ _ ↦ Real.sqrt_nonneg _) hclt hse_prob

/-- Asymptotic $1 - \alpha$ coverage of the two-sample confidence interval $CI^{n, m_n}_\alpha$
(`sinkhornFINAL.tex:1104–1106`). -/
theorem asymptotic_coverage_confidenceIntervalTwoSample {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    (hXY_ind : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star)
    {m : ℕ → ℕ} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (hlam_lim : Tendsto (fun n ↦
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop (𝓝 lam))
    (hvar_pos : 0 < (1 - lam) * Var[f_star; P] + lam * Var[g_star; Q])
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ μ.real {ω | entropicCost ε P Q ∈
      confidenceIntervalTwoSample ε α (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n)})
      atTop (𝓝 (1 - α)) := by
  have hclt := studentized_clt_twoSample hε hP hQ hX_m hX_ind hX_law hY_m hY_ind hY_law
    hXY_ind hfg_star hlam_pos hlam_lt1 hlam_lim hvar_pos
  obtain ⟨hm_var2, hae_var2, _⟩ := tendsto_empiricalVarianceTwoSample hε hP hQ
    hX_m hX_ind hX_law hY_m hY_ind hY_law hfg_star hlam_pos hlam_lt1 hlam_lim
  have hm_hat : ∀ n, Measurable (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) :
        Measure (EuclideanSpace ℝ (Fin d)))) :=
    fun n ↦ measurable_entropicCost_twoSample_seq hε hX_m hY_m n (m n)
  have hm_se : ∀ n, Measurable (fun ω ↦
      Real.sqrt (empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n))) :=
    fun n ↦ Real.continuous_sqrt.measurable.comp (hm_var2 n)
  have hse_prob : TendstoInMeasure μ
      (fun n ω ↦ Real.sqrt (empiricalVarianceTwoSample ε (fun i ↦ X i ω) (fun j ↦ Y j ω) n (m n)))
      atTop (fun _ ↦ Real.sqrt ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q])) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm_se n).aestronglyMeasurable)
      (hae_var2.mono fun _ hω ↦ (Real.continuous_sqrt.tendsto _).comp hω)
  have hcov := tendsto_coverage_of_studentized_clt hα0 hα1 (Real.sqrt_pos.2 hvar_pos)
    (fun n ↦ Real.sqrt_pos.2 (show 0 < (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ)) /
      (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) by positivity))
    hm_hat hm_se (fun _ _ ↦ Real.sqrt_nonneg _) hclt hse_prob
  refine hcov.congr fun n ↦ ?_
  congr 1
  ext ω
  have hr_eq : ∀ s : ℝ, s / Real.sqrt ((((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ)) /
      (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) =
      s * Real.sqrt ((((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) /
        (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ))) := fun s ↦ by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 : Real.sqrt (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp [h1, h2]
  simp only [confidenceIntervalTwoSample, Set.mem_ofPred_eq, hr_eq]

end Papers.arxiv_2204_09105
