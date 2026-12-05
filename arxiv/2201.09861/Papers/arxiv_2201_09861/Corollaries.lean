module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09861.LocalLimitAsymptotics
public import Papers.arxiv_2201_09861.MainInequality
public import Papers.arxiv_2201_09861.VarianceConjecture
public import TauCeti.Probability.Distributions.Skellam.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Asymptotic, Poisson–Skellam, and Kolmogorov–Rogozin Corollaries

This module derives the corollaries and sharpness results of the sharp Kolmogorov–Rogozin
inequality: the equal-parameter asymptotic Local Limit Theorem upper bound, the `[1 / 2, 1]`
Poisson–Skellam anti-concentration bound, both sharpness limits in the `[1 / 2, 1]` regime
(including the exact asymptotic constant `1 / √(π r)` and a genuine-carrier disproof of asymptotic
unit-ratio sharpness for `√(2 / (π r))`), and the general-scale Kolmogorov–Rogozin inequality with
explicit constant `√(2 / π)`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09861.exists_tendsto_zero_levyConc_sum_le_div_sqrt_variance`,
  `Papers.arxiv_2201_09861.eventually_levyConc_sum_le_div_sqrt_variance`: uniform `o(1)` error
  bound and infinite-sequence eventual form of the equal-parameter Local Limit Theorem bound for
  `Q_{2 ℓ}(X_1 + ⋯ + X_n)`.
* `Papers.arxiv_2201_09861.levyConc_sum_le_skellamMeasure_zero_one`,
  `Papers.arxiv_2201_09861.levyConc_sum_le_skellam_and_sqrt_two_div_pi`,
  `Papers.arxiv_2201_09861.levyConc_sum_le_poisson_sub_zero_one_and_sqrt`: unconditional Skellam
  `{0, 1}` bound, two-step Gaussian upper bounds (`1 / √(π λ)` and `√(2 / (π λ))`), and
  independent-Poisson difference formulation on `[1 / 2, 1]`.
* `Papers.arxiv_2201_09861.tendsto_levyConc_juskeviciusMeasure_one_sub_div_skellam`,
  `Papers.arxiv_2201_09861.tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one`,
  `Papers.arxiv_2201_09861.tendsto_skellamMeasure_div_sqrt_two_div_pi`,
  `Papers.arxiv_2201_09861.not_tendsto_skellamMeasure_div_sqrt_two_div_pi_one`: sharpness of the
  Skellam bound via `T_i(1 - r / n)` as `n → ∞`, exact Skellam asymptotic `√(π r) P(η_1 - η_2 ∈
  {0, 1}) → 1` as `r → ∞`, and disproof of asymptotic sharpness of `√(2 / (π r))`.
* `Papers.arxiv_2201_09861.levyConc_sum_mul_sqrt_sum_one_sub_le`,
  `Papers.arxiv_2201_09861.kolmogorov_rogozin_sqrt_two_div_pi`,
  `Papers.arxiv_2201_09861.exists_pos_kolmogorov_rogozin`: general-scale Kolmogorov–Rogozin
  inequality in cleared-denominator, explicit `√(2 / π)`, and existential constant forms.
* `Papers.arxiv_2201_09861.kolmogorov_rogozin_and_skellam_fin2_witness`: concrete `[Nontrivial]`
  witness on `Fin 2` with `X_i` uniform on `{-2, 2}` at `h = 4` and `h = 2`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 128–131 (Theorem 1.1, ): Kolmogorov–Rogozin inequality at general scale
  `h > 0`.
* Lines 156–162, 321 (Corollary 1.3, ): equal-parameter asymptotic Local Limit
  Theorem bound.
* Lines 166–170, 323–330 (Corollary 1.4, ): `[1 / 2, 1]` Poisson–Skellam
  anti-concentration bound.
* Lines 172–173: sharpness remarks for the `[1 / 2, 1]` Skellam and Gaussian bounds.

## Formalization Notes

* `KolmRogArxiv.tex` (`arXiv:2201.09861v1`), line 172: states that the second inequality
  `P(η_1 - η_2 ∈ {0, 1}) ≤ √(2 / (π λ))` of Corollary 1.4 is sharp as `λ → ∞` by
  the Local Limit Theorem, where `η_1, η_2` are independent `Poisson(λ)` variables. Because
  `Var(η_1 - η_2) = 2 λ`, the Local Limit Theorem gives `√(π λ) P(η_1 - η_2 ∈ {0, 1}) → 1`
  (`tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one`), so the ratio against `√(2 / (π λ))`
  converges to `1 / √2 ≠ 1` (`tendsto_skellamMeasure_div_sqrt_two_div_pi`,
  `not_tendsto_skellamMeasure_div_sqrt_two_div_pi_one`); the sharp asymptotic upper bound is
  `1 / √(π λ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2201_09861

universe u

/-! ### 1. Equal-Parameter Asymptotic Local Limit Bound -/

section EqualParameterAsymptotic

/-- **Uniform equal-parameter asymptotic anti-concentration bound**: for every `α ∈ (0, 1)` and
every integer `1 ≤ ℓ`, there exists an error sequence `err : ℕ → ℝ` converging to `0` as `n → ∞`
such that for every `n ≥ 1`, every probability space `(Ω, P)`, and every family
`X : Fin n → Ω → ℝ` of mutually independent real random variables satisfying
`levyConcHalfOpen (X i) P 2 ≤ α`,
`levyConcHalfOpen (∑ i, X i) P (2 * ℓ) ≤ (2 * ℓ + err n) / √(2 * π * Var(T_1(α) + ⋯ + T_n(α)))`. -/
theorem exists_tendsto_zero_levyConc_sum_le_div_sqrt_variance {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Fin n → Ω → ℝ),
          iIndepFun X P → (∀ i, AEMeasurable (X i) P) → (∀ i, levyConcHalfOpen (X i) P 2 ≤ α) →
          levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P (2 * (ℓ : ℝ)) ≤
            (2 * (ℓ : ℝ) + err n) /
              Real.sqrt (2 * Real.pi *
                variance (fun z : Fin n → ℝ ↦ ∑ i, z i)
                  (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α)) := by
  let denom : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * Real.pi *
      variance (fun z : Fin n → ℝ ↦ ∑ i, z i)
        (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α))
  let probIoc : ℕ → ℝ := fun n ↦
    (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α).real
      {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)}
  let err : ℕ → ℝ := fun n ↦ denom n * probIoc n - 2 * (ℓ : ℝ)
  have hdenom_eq : ∀ n : ℕ,
      denom n = Real.sqrt (2 * Real.pi * (n : ℝ) * variance id (juskeviciusMeasure α)) :=
    fun n ↦ by
      dsimp only [denom]
      rw [variance_sum_pi_const_juskeviciusMeasure n hα.1]
      ring_nf
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hprod_lim : Tendsto (fun n : ℕ ↦ denom n * probIoc n) atTop (𝓝 (2 * (ℓ : ℝ))) := by
      refine (tendsto_sqrt_two_pi_variance_mul_juskeviciusMeasure_pi_sum_Ioc hα hℓ).congr
        fun n ↦ ?_
      rw [hdenom_eq n]
    simpa [err] using hprod_lim.sub (tendsto_const_nhds (x := 2 * (ℓ : ℝ)))
  refine ⟨err, herr_tendsto, ?_⟩
  intro n hn Ω _ P _ X hindep hX hconc
  have hv_pos : 0 < variance id (juskeviciusMeasure α) :=
    (variance_juskeviciusMeasure_pos_iff ⟨hα.1, hα.2.le⟩).mpr hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < denom n := by
    rw [hdenom_eq n]
    exact Real.sqrt_pos.mpr (by positivity)
  have hmain := levyConc_sum_le_juskeviciusMeasure_pi hindep hX
    (fun _ ↦ ⟨hα.1.le, hα.2.le⟩) hconc hℓ
  rw [levyConc_sum_pi_juskeviciusMeasure (fun _ ↦ ⟨hα.1, hα.2.le⟩) hℓ] at hmain
  refine hmain.trans_eq ?_
  change probIoc n = (2 * (ℓ : ℝ) + err n) / denom n
  dsimp only [err]
  field_simp [hdenom_pos.ne']
  ring

/-- **Eventual sequence form of the equal-parameter asymptotic bound**: for an infinite sequence
`X : ℕ → Ω → ℝ` of mutually independent real random variables satisfying
`levyConcHalfOpen (X j) P 2 ≤ α` (`α ∈ (0, 1)`), every integer `1 ≤ ℓ`, and every `ε > 0`,
eventually for all sufficiently large `n`, the concentration of `∑_{j < n} X_j` at scale `2 * ℓ`
is at most `(2 * ℓ + ε) / √(2 * π * Var(T_1(α) + ⋯ + T_n(α)))`. -/
theorem eventually_levyConc_sum_le_div_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hconc : ∀ j, levyConcHalfOpen (X j) P 2 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      levyConcHalfOpen (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) P (2 * (ℓ : ℝ)) ≤
        (2 * (ℓ : ℝ) + ε) /
          Real.sqrt (2 * Real.pi *
            variance (fun z : Fin n → ℝ ↦ ∑ i, z i)
              (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α)) := by
  obtain ⟨err, herr_lim, herr_le⟩ :=
    exists_tendsto_zero_levyConc_sum_le_div_sqrt_variance hα hℓ
  filter_upwards [Filter.eventually_ge_atTop 1, herr_lim.eventually (gt_mem_nhds hε)] with
    n hn herr_n
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω
  have hY_indep : iIndepFun Y P := hindep.precomp Fin.val_injective
  have hY_ae : ∀ i : Fin n, AEMeasurable (Y i) P := fun i ↦ hX i.1
  have hY_conc : ∀ i : Fin n, levyConcHalfOpen (Y i) P 2 ≤ α := fun i ↦ hconc i.1
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range n, X j ω) = fun ω ↦ ∑ i : Fin n, Y i ω := by
    ext ω
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n).symm
  rw [hsum_eq]
  refine (herr_le hn P Y hY_indep hY_ae hY_conc).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end EqualParameterAsymptotic

/-! ### 2. Poisson–Skellam Anti-Concentration Bound on `[1 / 2, 1]` -/

section PoissonSkellamBound

private lemma intCast_mem_Ioc_neg_one_one_iff (w : ℤ) :
    (w : ℝ) ∈ Set.Ioc (-1 : ℝ) 1 ↔ w ∈ ({0, 1} : Set ℤ) := by
  simp only [Set.mem_Ioc, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have h1' : (-1 : ℤ) < w := by exact_mod_cast h1
    have h2' : w ≤ (1 : ℤ) := by exact_mod_cast h2
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- **Unconditional Skellam `{0, 1}` anti-concentration bound**: for mutually independent real
random variables `X i` (`i : ι`) satisfying `levyConcHalfOpen (X i) P 2 ≤ α i` with
`α i ∈ [1 / 2, 1]`, `levyConcHalfOpen (∑ i, X i) P 2` is bounded above by
`(skellamMeasure r r).real {0, 1}` where `r = ∑ i, (1 - α i)`. -/
theorem levyConc_sum_le_skellamMeasure_zero_one {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (1 / 2 : ℝ) 1) (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 ≤
      (TauCeti.Probability.skellamMeasure
        ⟨∑ i, (1 - α i), Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hα i).2⟩
        ⟨∑ i, (1 - α i), Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hα i).2⟩).real
        ({0, 1} : Set ℤ) := by
  have hα_ioc : ∀ i, α i ∈ Set.Ioc 0 1 := fun i ↦ ⟨by linarith [(hα i).1], (hα i).2⟩
  have hα_icc : ∀ i, α i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hα_ioc i).1.le, (hα_ioc i).2⟩
  have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
  have hmain := levyConc_sum_le_juskeviciusMeasure_pi hindep hX hα_icc hconc (ℓ := 1) le_rfl
  rw [levyConc_sum_pi_juskeviciusMeasure hα_ioc le_rfl, ← h2, Nat.cast_one,
    juskeviciusMeasure_pi_sum_mem_eq_intMeasure α measurableSet_Ioc] at hmain
  have hmeas_eq :
      (Measure.pi fun i ↦ juskeviciusIntMeasure (α i)) =
        Measure.pi fun i ↦ symTrinomialMeasure (1 - α i) := by
    congr 1; ext i : 1
    exact juskeviciusIntMeasure_eq_symTrinomialMeasure (hα i)
  have hset_eq :
      {z : ι → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1} =
        {z : ι → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} := by
    ext z
    exact intCast_mem_Ioc_neg_one_one_iff (∑ i, z i)
  have hp : ∀ i, 1 - α i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    fun i ↦ ⟨sub_nonneg.mpr (hα i).2, by linarith [(hα i).1]⟩
  rw [hmeas_eq, hset_eq] at hmain
  exact hmain.trans (symTrinomial_sum_zero_one_le_skellam hp)

/-- **Two-step Skellam and Gaussian anti-concentration bounds on `[1 / 2, 1]`**: when
`0 < ∑ i, (1 - α i)`, `levyConcHalfOpen (∑ i, X i) P 2` is bounded above by
`(skellamMeasure r r).real {0, 1}`, which in turn is bounded above both by the sharp constant
`1 / √(π * ∑ i, (1 - α i))` and by `√(2 / (π * ∑ i, (1 - α i)))`. -/
theorem levyConc_sum_le_skellam_and_sqrt_two_div_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (1 / 2 : ℝ) 1) (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i)
    (hsum : 0 < ∑ i, (1 - α i)) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 ≤
        (TauCeti.Probability.skellamMeasure ⟨∑ i, (1 - α i), hsum.le⟩
          ⟨∑ i, (1 - α i), hsum.le⟩).real ({0, 1} : Set ℤ) ∧
      (TauCeti.Probability.skellamMeasure ⟨∑ i, (1 - α i), hsum.le⟩
        ⟨∑ i, (1 - α i), hsum.le⟩).real ({0, 1} : Set ℤ) ≤
        1 / Real.sqrt (Real.pi * ∑ i, (1 - α i)) ∧
      (TauCeti.Probability.skellamMeasure ⟨∑ i, (1 - α i), hsum.le⟩
        ⟨∑ i, (1 - α i), hsum.le⟩).real ({0, 1} : Set ℤ) ≤
        Real.sqrt (2 / (Real.pi * ∑ i, (1 - α i))) := by
  let r : ℝ≥0 := ⟨∑ i, (1 - α i), hsum.le⟩
  have hr_pos : 0 < r := NNReal.coe_pos.mp hsum
  exact ⟨levyConc_sum_le_skellamMeasure_zero_one hindep hX hα hconc,
    skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul hr_pos,
    skellamMeasure_real_zero_one_le_sqrt_two_div_pi_mul hr_pos⟩

/-- **Independent-Poisson difference formulation of the `[1 / 2, 1]` anti-concentration bound**:
for mutually independent real random variables `X i` (`i : ι`) satisfying
`levyConcHalfOpen (X i) P 2 ≤ α i` with `α i ∈ [1 / 2, 1]` and `0 < ∑ i, (1 - α i)`, and any
independent `Poisson(∑ i, (1 - α i))` random variables `η₁, η₂ : Ω' → ℕ` on `(Ω', P')`,
`levyConcHalfOpen (∑ i, X i) P 2 ≤ P'(η₁ - η₂ ∈ {0, 1}) ≤ √(2 / (π * ∑ i, (1 - α i)))`. -/
theorem levyConc_sum_le_poisson_sub_zero_one_and_sqrt {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {α : ι → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (1 / 2 : ℝ) 1) (hconc : ∀ i, levyConcHalfOpen (X i) P 2 ≤ α i)
    (hsum : 0 < ∑ i, (1 - α i)) {η₁ η₂ : Ω' → ℕ} (hη_indep : IndepFun η₁ η₂ P')
    (hη₁ : HasLaw η₁ (poissonMeasure ⟨∑ i, (1 - α i), hsum.le⟩) P')
    (hη₂ : HasLaw η₂ (poissonMeasure ⟨∑ i, (1 - α i), hsum.le⟩) P') :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 ≤
        P'.real {ω' | (η₁ ω' : ℤ) - (η₂ ω' : ℤ) ∈ ({0, 1} : Set ℤ)} ∧
      P'.real {ω' | (η₁ ω' : ℤ) - (η₂ ω' : ℤ) ∈ ({0, 1} : Set ℤ)} ≤
        Real.sqrt (2 / (Real.pi * ∑ i, (1 - α i))) := by
  have hsub_law := hη_indep.hasLaw_sub_skellamMeasure hη₁ hη₂
  have hprob_eq :
      (TauCeti.Probability.skellamMeasure ⟨∑ i, (1 - α i), hsum.le⟩
          ⟨∑ i, (1 - α i), hsum.le⟩).real ({0, 1} : Set ℤ) =
        P'.real {ω' | (η₁ ω' : ℤ) - (η₂ ω' : ℤ) ∈ ({0, 1} : Set ℤ)} := by
    rw [← hsub_law.map_eq,
      map_measureReal_apply_of_aemeasurable hsub_law.aemeasurable
        (Set.to_countable ({0, 1} : Set ℤ)).measurableSet]
    rfl
  obtain ⟨h1, _, h3⟩ := levyConc_sum_le_skellam_and_sqrt_two_div_pi hindep hX hα hconc hsum
  rw [hprob_eq] at h1 h3
  exact ⟨h1, h3⟩

end PoissonSkellamBound

/-! ### 3. Sharpness Limits and Asymptotic Constant Analysis -/

section SharpnessLimits

private lemma tendsto_one_add_div_pow_exp (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp c)) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hdiv_zero : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnhds_ne : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_zero
        ((Filter.eventually_ge_atTop 1).mono fun n hn ↦
          div_ne_zero hc (Nat.cast_ne_zero.mpr (by omega)))
    have hslope :=
      (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)).comp hnhds_ne
    have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + c / (n : ℝ))) atTop (𝓝 c) := by
      have hm := hslope.const_mul c
      rw [inv_one, mul_one] at hm
      refine hm.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply, smul_eq_mul, Real.log_one, sub_zero]
      field_simp [hc, hn_ne]
    refine ((Real.continuous_exp.tendsto c).comp hprod).congr' ?_
    filter_upwards [hdiv_zero.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
    have hpos : 0 < 1 + c / (n : ℝ) := by linarith
    rw [Function.comp_apply, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- **Sharpness of the Skellam upper bound**: for any fixed total rate `r : ℝ≥0`, as `n → ∞`,
the length-`2` Lévy concentration of `T_1(1 - r / n) + ⋯ + T_n(1 - r / n)` converges to
`(skellamMeasure r r).real {0, 1}`. -/
theorem tendsto_levyConc_juskeviciusMeasure_one_sub_div_skellam (r : ℝ≥0) :
    Tendsto
      (fun n : ℕ ↦
        levyConcHalfOpen (fun z : Fin n → ℝ ↦ ∑ i, z i)
          (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure (1 - (r : ℝ) / (n : ℝ))) 2)
      atTop
      (𝓝 ((TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ))) := by
  let N₀ : ℕ := 4 * ⌈(r : ℝ)⌉₊ + 1
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 + Real.cos t) * (1 - 2 * ((r : ℝ) / (n : ℝ)) * (1 - Real.cos t)) ^ n
  have hint_lim :
      Tendsto (fun n : ℕ ↦ ∫ t in Set.Icc (0 : ℝ) Real.pi, F n t) atTop
        (𝓝 (∫ t in Set.Icc (0 : ℝ) Real.pi,
          (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ))
      (Filter.Eventually.of_forall fun n ↦
        (by fun_prop : Continuous (F n)).aestronglyMeasurable)
      ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ae_of_all _ fun t ↦ ?_)
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      refine ae_of_all _ fun t ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_le : 4 * (r : ℝ) ≤ (n : ℝ) := by
        have hceil : (r : ℝ) ≤ (⌈(r : ℝ)⌉₊ : ℝ) := Nat.le_ceil (r : ℝ)
        have hn' : (4 * ⌈(r : ℝ)⌉₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hdiv_le : (r : ℝ) / (n : ℝ) ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
      have h1cos_nn : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
      have h1cos_le : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
      have hbase_nn : 0 ≤ 1 - 2 * ((r : ℝ) / (n : ℝ)) * (1 - Real.cos t) := by
        nlinarith [r.coe_nonneg]
      have hbase_le : 1 - 2 * ((r : ℝ) / (n : ℝ)) * (1 - Real.cos t) ≤ 1 := by
        have : 0 ≤ 2 * ((r : ℝ) / (n : ℝ)) * (1 - Real.cos t) := by positivity
        linarith
      have hpow_le : (1 - 2 * ((r : ℝ) / (n : ℝ)) * (1 - Real.cos t)) ^ n ≤ 1 :=
        pow_le_one₀ hbase_nn hbase_le
      have hcos_add_nn : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
      have hcos_add_le : 1 + Real.cos t ≤ 2 := by linarith [Real.cos_le_one t]
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcos_add_nn (pow_nonneg hbase_nn n))]
      nlinarith
    · refine ((tendsto_one_add_div_pow_exp (-2 * (r : ℝ) * (1 - Real.cos t))).const_mul
          (1 + Real.cos t)).congr fun n ↦ ?_
      dsimp only [F]
      congr 2
      ring
  rw [skellamMeasure_real_zero_one_eq_setIntegral_Icc r]
  refine (hint_lim.const_mul (1 / Real.pi)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le : 4 * (r : ℝ) ≤ (n : ℝ) := by
    have hceil : (r : ℝ) ≤ (⌈(r : ℝ)⌉₊ : ℝ) := Nat.le_ceil (r : ℝ)
    have hn' : (4 * ⌈(r : ℝ)⌉₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdiv_le : (r : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    (div_le_iff₀ hn_pos).mpr (by linarith [r.coe_nonneg])
  have hdiv_nn : 0 ≤ (r : ℝ) / (n : ℝ) := div_nonneg r.coe_nonneg hn_pos.le
  let α_n : ℝ := 1 - (r : ℝ) / (n : ℝ)
  have hα_icc : α_n ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [α_n]; linarith,
    by dsimp only [α_n]; linarith⟩
  have hα_ioc : α_n ∈ Set.Ioc 0 1 := ⟨by linarith [hα_icc.1], hα_icc.2⟩
  have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
  symm
  conv_lhs => rw [h2]
  rw [levyConc_sum_pi_juskeviciusMeasure (fun _ : Fin n ↦ hα_ioc) le_rfl, Nat.cast_one,
    juskeviciusMeasure_pi_sum_mem_eq_intMeasure (fun _ : Fin n ↦ α_n) measurableSet_Ioc]
  have hmeas_eq :
      (Measure.pi fun _ : Fin n ↦ juskeviciusIntMeasure α_n) =
        Measure.pi fun _ : Fin n ↦ symTrinomialMeasure ((r : ℝ) / (n : ℝ)) := by
    congr 1; ext _ : 1
    rw [juskeviciusIntMeasure_eq_symTrinomialMeasure hα_icc]
    congr 1; dsimp only [α_n]; ring
  have hset_eq :
      {z : Fin n → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-1 : ℝ) 1} =
        {z : Fin n → ℤ | (∑ i, z i) ∈ ({0, 1} : Set ℤ)} := by
    ext z
    exact intCast_mem_Ioc_neg_one_one_iff (∑ i, z i)
  rw [hmeas_eq, hset_eq,
    symTrinomial_sum_zero_one_eq_setIntegral_Icc (fun _ : Fin n ↦ ⟨hdiv_nn, hdiv_le⟩)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  simp [F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma one_div_twelve_mul_sq_le_one_sub_cos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    (1 / 12 : ℝ) * t ^ 2 ≤ 1 - Real.cos t := by
  rcases le_or_gt t 2 with ht2 | ht2
  · have hub := cos_le_one_sub_sq_div_two_add t
    have ht_sq : t ^ 2 ≤ 4 := by nlinarith [ht.1]
    have ht4 : t ^ 4 ≤ 4 * t ^ 2 := by
      calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
        _ ≤ 4 * t ^ 2 := mul_le_mul_of_nonneg_right ht_sq (sq_nonneg t)
    linarith [sq_nonneg t]
  · have hcos2 : Real.cos 2 ≤ -1 / 3 := by
      have hub := cos_le_one_sub_sq_div_two_add 2
      linarith
    have h2_lt_pi : (2 : ℝ) < Real.pi := by
      have h := one_sub_sq_div_two_le_cos (Real.pi / 2)
      rw [Real.cos_pi_div_two] at h
      nlinarith [Real.pi_pos]
    have hpi_lt_4 : Real.pi < 4 := by
      by_contra hge
      have hnn : 0 ≤ Real.cos 2 :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    have h2_mem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by norm_num, h2_lt_pi.le⟩
    have hcos_le : Real.cos t ≤ Real.cos 2 :=
      Real.strictAntiOn_cos.antitoneOn h2_mem ht ht2.le
    have ht_lt4 : t < 4 := ht.2.trans_lt hpi_lt_4
    have ht_sq : t ^ 2 ≤ 16 := by nlinarith [ht.1]
    linarith

/-- **Exact asymptotic constant of the symmetric Skellam `{0, 1}` probability**: as `r → ∞` in
`ℝ≥0`, `√(π * r) * (skellamMeasure r r).real {0, 1} → 1`. -/
theorem tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one :
    Tendsto
      (fun r : ℝ≥0 ↦
        Real.sqrt (Real.pi * (r : ℝ)) *
          (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ))
      atTop (𝓝 1) := by
  let F : ℝ≥0 → ℝ → ℝ := fun r u ↦
    Set.indicator (Set.Ioc (0 : ℝ) (Real.sqrt (r : ℝ) * Real.pi))
      (fun u ↦
        (1 + Real.cos (u / Real.sqrt (r : ℝ))) *
          Real.exp (-2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ))))) u
  have hdom_int : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-(1 / 6 : ℝ) * u ^ 2))
      (Set.Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)).const_mul 2).integrableOn
  have hF_meas : ∀ r : ℝ≥0, AEStronglyMeasurable (F r) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun r ↦ by
      have hcont : Continuous (fun u : ℝ ↦
          (1 + Real.cos (u / Real.sqrt (r : ℝ))) *
            Real.exp (-2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ))))) := by
        fun_prop
      exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ᶠ r : ℝ≥0 in atTop,
      ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ‖F r u‖ ≤ 2 * Real.exp (-(1 / 6 : ℝ) * u ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
    have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    refine ae_of_all _ fun u ↦ ?_
    dsimp only [F]
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) (Real.sqrt (r : ℝ) * Real.pi)
    · rw [Set.indicator_of_mem hu]
      have ht_mem : u / Real.sqrt (r : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨div_nonneg hu.1.le hsr_pos.le, (div_le_iff₀ hsr_pos).mpr (by linarith [hu.2])⟩
      have hcos_lb := one_div_twelve_mul_sq_le_one_sub_cos ht_mem
      have hexp_arg :
          -2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ))) ≤ -(1 / 6 : ℝ) * u ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcos_lb (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
        have hsq : 2 * (r : ℝ) * ((1 / 12 : ℝ) * (u / Real.sqrt (r : ℝ)) ^ 2) =
            (1 / 6 : ℝ) * u ^ 2 := by
          rw [div_pow, Real.sq_sqrt hr_pos.le]
          field_simp [hr_pos.ne']
          ring
        linarith
      have h1cos_nn : 0 ≤ 1 + Real.cos (u / Real.sqrt (r : ℝ)) := by
        linarith [Real.neg_one_le_cos (u / Real.sqrt (r : ℝ))]
      have h1cos_le : 1 + Real.cos (u / Real.sqrt (r : ℝ)) ≤ 2 := by
        linarith [Real.cos_le_one (u / Real.sqrt (r : ℝ))]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1cos_nn (Real.exp_pos _).le)]
      exact mul_le_mul h1cos_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le zero_le_two
    · rw [Set.indicator_of_notMem hu, norm_zero]
      positivity
  have hF_pt : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun r : ℝ≥0 ↦ F r u) atTop (𝓝 (2 * Real.exp (-1 * u ^ 2))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    rw [Set.mem_Ioi] at hu
    have hcoe_top : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hsqrt_top : Tendsto (fun r : ℝ≥0 ↦ Real.sqrt (r : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hcoe_top
    have hprod_top : Tendsto (fun r : ℝ≥0 ↦ Real.sqrt (r : ℝ) * Real.pi) atTop atTop :=
      hsqrt_top.atTop_mul_const Real.pi_pos
    have hquot_zero : Tendsto (fun r : ℝ≥0 ↦ u / Real.sqrt (r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hcos_lim : Tendsto (fun r : ℝ≥0 ↦ 1 + Real.cos (u / Real.sqrt (r : ℝ))) atTop (𝓝 2) := by
      have hc := (Real.continuous_cos.tendsto 0).comp hquot_zero
      rw [Real.cos_zero] at hc
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact (tendsto_const_nhds (x := (1 : ℝ))).add hc
    have hexp_arg_lim :
        Tendsto (fun r : ℝ≥0 ↦ -2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ)))) atTop
          (𝓝 (-1 * u ^ 2)) := by
      have hrem_zero : Tendsto (fun r : ℝ≥0 ↦ (u ^ 4 / 12) / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcoe_top
      have hdiff_zero :
          Tendsto
            (fun r : ℝ≥0 ↦
              2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ))) - u ^ 2)
            atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hrem_zero
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
        have hlb := one_sub_sq_div_two_le_cos (u / Real.sqrt (r : ℝ))
        have hub := cos_le_one_sub_sq_div_two_add (u / Real.sqrt (r : ℝ))
        have h2 : (u / Real.sqrt (r : ℝ)) ^ 2 = u ^ 2 / (r : ℝ) := by
          rw [div_pow, Real.sq_sqrt hr_pos.le]
        have h4 : (u / Real.sqrt (r : ℝ)) ^ 4 = u ^ 4 / (r : ℝ) ^ 2 := by
          calc (u / Real.sqrt (r : ℝ)) ^ 4 = ((u / Real.sqrt (r : ℝ)) ^ 2) ^ 2 := by ring
            _ = (u ^ 2 / (r : ℝ)) ^ 2 := by rw [h2]
            _ = u ^ 4 / (r : ℝ) ^ 2 := by ring
        rw [h2] at hlb
        rw [h2, h4] at hub
        have hm1 := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
        have hm2 := mul_le_mul_of_nonneg_left hub (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
        have hid1 : 2 * (r : ℝ) * (u ^ 2 / (r : ℝ) / 2) = u ^ 2 := by
          field_simp [hr_pos.ne']
        have hid2 : 2 * (r : ℝ) * (u ^ 4 / (r : ℝ) ^ 2 / 24) = (u ^ 4 / 12) / (r : ℝ) := by
          field_simp [hr_pos.ne']; ring
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hpos_lim :
          Tendsto (fun r : ℝ≥0 ↦ 2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ))))
            atTop (𝓝 (u ^ 2)) := by
        have hsum := hdiff_zero.add (tendsto_const_nhds (x := u ^ 2))
        rw [zero_add] at hsum
        exact hsum.congr fun r ↦ by ring
      rw [show -1 * u ^ 2 = -(u ^ 2) by ring]
      exact hpos_lim.neg.congr fun r ↦ by ring
    have hprod_lim :
        Tendsto
          (fun r : ℝ≥0 ↦
            (1 + Real.cos (u / Real.sqrt (r : ℝ))) *
              Real.exp (-2 * (r : ℝ) * (1 - Real.cos (u / Real.sqrt (r : ℝ)))))
          atTop (𝓝 (2 * Real.exp (-1 * u ^ 2))) :=
      hcos_lim.mul ((Real.continuous_exp.tendsto _).comp hexp_arg_lim)
    refine hprod_lim.congr' ?_
    filter_upwards [hprod_top.eventually (Filter.eventually_ge_atTop u)] with r hr
    dsimp only [F]
    rw [Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) (Real.sqrt (r : ℝ) * Real.pi)) ⟨hu, hr⟩]
  have hint_lim :
      Tendsto (fun r : ℝ≥0 ↦ ∫ u in Set.Ioi (0 : ℝ), F r u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-1 * u ^ 2))) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall hF_meas) hF_bound hdom_int hF_pt
  have hgauss_val :
      (∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-1 * u ^ 2)) = Real.sqrt Real.pi := by
    rw [integral_const_mul, integral_gaussian_Ioi 1, div_one]
    ring
  rw [hgauss_val] at hint_lim
  have hmul_lim := hint_lim.const_mul (Real.sqrt Real.pi / Real.pi)
  have hpi_cancel : (Real.sqrt Real.pi / Real.pi) * Real.sqrt Real.pi = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt Real.pi_pos.le, div_self Real.pi_pos.ne']
  rw [hpi_cancel] at hmul_lim
  refine hmul_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  set s : ℝ := Real.sqrt (r : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  let g : ℝ → ℝ :=
    Set.indicator (Set.Ioc (0 : ℝ) Real.pi) fun t ↦
      (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t))
  have hF_eq_g : ∀ u : ℝ, F r u = g (s⁻¹ * u) := fun u ↦ by
    dsimp only [F, g]
    have hmem : u ∈ Set.Ioc (0 : ℝ) (s * Real.pi) ↔ s⁻¹ * u ∈ Set.Ioc (0 : ℝ) Real.pi := by
      simp only [Set.mem_Ioc, inv_mul_eq_div]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨div_pos h1 hs_pos, (div_le_iff₀ hs_pos).mpr (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨?_, by linarith [(div_le_iff₀ hs_pos).mp h2]⟩⟩
      have hm := mul_pos h1 hs_pos
      rwa [div_mul_cancel₀ _ hs_pos.ne'] at hm
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) (s * Real.pi)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mp hu), inv_mul_eq_div]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mpr hu)]
  have hsub_int : ∫ u in Set.Ioi (0 : ℝ), F r u =
      s * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) := by
    simp_rw [hF_eq_g]
    rw [MeasureTheory.integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hs_pos), inv_inv, mul_zero,
      smul_eq_mul]
    congr 1
    dsimp only [g]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hsub_int, skellamMeasure_real_zero_one_eq_setIntegral_Icc r,
    Real.sqrt_mul Real.pi_pos.le (r : ℝ)]
  dsimp only [s]
  ring

/-- **Exact asymptotic ratio against `√(2 / (π * r))`**: as `r → ∞` in `ℝ≥0`,
`(skellamMeasure r r).real {0, 1} / √(2 / (π * r)) → 1 / √2`. -/
theorem tendsto_skellamMeasure_div_sqrt_two_div_pi :
    Tendsto
      (fun r : ℝ≥0 ↦
        (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) /
          Real.sqrt (2 / (Real.pi * (r : ℝ))))
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  have hdiv := tendsto_sqrt_pi_mul_skellamMeasure_real_zero_one.div_const (Real.sqrt 2)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hpir_pos : 0 < Real.pi * (r : ℝ) := mul_pos Real.pi_pos hr_pos
  have hsq_pos : 0 < Real.sqrt (Real.pi * (r : ℝ)) := Real.sqrt_pos.mpr hpir_pos
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [Real.sqrt_div zero_le_two]
  field_simp [hsq_pos.ne', hs2_ne]

/-- **Genuine-carrier disproof of unit-ratio asymptotic sharpness for `√(2 / (π * r))`**: the
ratio `(skellamMeasure r r).real {0, 1} / √(2 / (π * r))` does not converge to `1` as `r → ∞`
(its limit is `1 / √2`). -/
theorem not_tendsto_skellamMeasure_div_sqrt_two_div_pi_one :
    ¬ Tendsto
      (fun r : ℝ≥0 ↦
        (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) /
          Real.sqrt (2 / (Real.pi * (r : ℝ))))
      atTop (𝓝 1) := by
  intro h1
  have heq : (1 / Real.sqrt 2 : ℝ) = 1 :=
    tendsto_nhds_unique tendsto_skellamMeasure_div_sqrt_two_div_pi h1
  have hs2 : Real.sqrt 2 = 1 := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2_ne] at heq
    linarith
  have h2 : (2 : ℝ) = 1 := by
    have hsq := congrArg (· ^ 2) hs2
    rw [Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  norm_num at h2

end SharpnessLimits

/-! ### 4. Kolmogorov–Rogozin Inequality at General Positive Scale -/

section KolmogorovRogozin

/-- **Unconditional cleared-denominator Kolmogorov–Rogozin inequality**: for mutually independent
real random variables `X i` (`i : ι`) and any positive scale `0 < h`,
`levyConcHalfOpen (∑ i, X i) P h * √(∑ i, (1 - levyConcHalfOpen (X i) P h)) ≤ √(2 / π)`. -/
theorem levyConc_sum_mul_sqrt_sum_one_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {h : ℝ} (hh : 0 < h) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h *
        Real.sqrt (∑ i, (1 - levyConcHalfOpen (X i) P h)) ≤
      Real.sqrt (2 / Real.pi) := by
  let a : ℝ := 2 / h
  have ha_pos : 0 < a := div_pos zero_lt_two hh
  let Y : ι → Ω → ℝ := fun i ω ↦ a * X i ω
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ y ↦ a * y) (fun _ ↦ measurable_const_mul a)
  have hY_ae : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX i).const_mul a
  have hdiv_two : 2 / a = h := by
    dsimp only [a]
    field_simp [hh.ne']
  have hY_conc_eq : ∀ i, levyConcHalfOpen (Y i) P 2 = levyConcHalfOpen (X i) P h := fun i ↦ by
    rw [levyConcHalfOpen_const_mul (hX i) ha_pos, hdiv_two]
  have hsum_Y_conc :
      levyConcHalfOpen (fun ω ↦ ∑ i, Y i ω) P 2 = levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h := by
    have hsum_ae : AEMeasurable (fun ω ↦ ∑ i, X i ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
    have hfn : (fun ω ↦ ∑ i, Y i ω) = fun ω ↦ a * ∑ i, X i ω := by
      ext ω
      exact (Finset.mul_sum Finset.univ (fun i ↦ X i ω) a).symm
    rw [hfn, levyConcHalfOpen_const_mul hsum_ae ha_pos, hdiv_two]
  let α : ι → ℝ := fun i ↦ max (levyConcHalfOpen (Y i) P 2) (1 / 2)
  have hα_mem : ∀ i, α i ∈ Set.Icc (1 / 2 : ℝ) 1 := fun i ↦
    ⟨le_max_right _ _, max_le (levyConcHalfOpen_le_one (Y i) P 2) (by norm_num)⟩
  have hY_le_α : ∀ i, levyConcHalfOpen (Y i) P 2 ≤ α i := fun i ↦ le_max_left _ _
  have hhalf_sub : ∀ i, (1 / 2 : ℝ) * (1 - levyConcHalfOpen (X i) P h) ≤ 1 - α i := fun i ↦ by
    dsimp only [α]
    rw [hY_conc_eq i]
    have hnn := levyConcHalfOpen_nonneg (X i) P h
    have hle1 := levyConcHalfOpen_le_one (X i) P h
    rcases le_total (levyConcHalfOpen (X i) P h) (1 / 2) with hlo | hhi
    · rw [max_eq_right hlo]
      linarith
    · rw [max_eq_left hhi]
      linarith
  let r : ℝ≥0 := ⟨∑ i, (1 - α i), Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hα_mem i).2⟩
  have hsk := levyConc_sum_le_skellamMeasure_zero_one hY_indep hY_ae hα_mem hY_le_α
  rw [hsum_Y_conc] at hsk
  have hprod_le :
      Real.sqrt (Real.pi * (r : ℝ)) * levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsk (Real.sqrt_nonneg _)).trans
      (sqrt_pi_mul_skellamMeasure_real_zero_one_le_one r)
  have hS_nn : 0 ≤ ∑ i, (1 - levyConcHalfOpen (X i) P h) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (levyConcHalfOpen_le_one (X i) P h)
  have hsum_le_r : (1 / 2 : ℝ) * ∑ i, (1 - levyConcHalfOpen (X i) P h) ≤ (r : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hhalf_sub i
  have hsqrt_le :
      Real.sqrt (Real.pi / 2) * Real.sqrt (∑ i, (1 - levyConcHalfOpen (X i) P h)) ≤
        Real.sqrt (Real.pi * (r : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    refine Real.sqrt_le_sqrt ?_
    have hm := mul_le_mul_of_nonneg_left hsum_le_r Real.pi_pos.le
    linarith
  have hconc_nn : 0 ≤ levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h := levyConcHalfOpen_nonneg _ P h
  have hlhs_mul :
      Real.sqrt (Real.pi / 2) *
          (levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h *
            Real.sqrt (∑ i, (1 - levyConcHalfOpen (X i) P h))) ≤ 1 := by
    calc Real.sqrt (Real.pi / 2) *
            (levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h *
              Real.sqrt (∑ i, (1 - levyConcHalfOpen (X i) P h)))
        = (Real.sqrt (Real.pi / 2) * Real.sqrt (∑ i, (1 - levyConcHalfOpen (X i) P h))) *
            levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h := by ring
      _ ≤ Real.sqrt (Real.pi * (r : ℝ)) * levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h :=
          mul_le_mul_of_nonneg_right hsqrt_le hconc_nn
      _ ≤ 1 := hprod_le
  have hpi2_pos : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  refine ((le_div_iff₀' hpi2_pos).mpr hlhs_mul).trans_eq ?_
  rw [one_div, ← Real.sqrt_inv, inv_div]

/-- **Kolmogorov–Rogozin inequality with explicit constant `√(2 / π)`**: for mutually independent
real random variables `X i` (`i : ι`), any positive scale `0 < h`, and positive total
anti-concentration `0 < ∑ i, (1 - levyConcHalfOpen (X i) P h)`,
`levyConcHalfOpen (∑ i, X i) P h` is at most
`√(2 / π) * (∑ i, (1 - levyConcHalfOpen (X i) P h)) ^ (-(1 / 2 : ℝ))`. -/
theorem kolmogorov_rogozin_sqrt_two_div_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {h : ℝ} (hh : 0 < h)
    (hsum : 0 < ∑ i, (1 - levyConcHalfOpen (X i) P h)) :
    levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h ≤
      Real.sqrt (2 / Real.pi) * (∑ i, (1 - levyConcHalfOpen (X i) P h)) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hsum.le, ← Real.sqrt_eq_rpow]
  exact (le_mul_inv_iff₀ (Real.sqrt_pos.mpr hsum)).mpr
    (levyConc_sum_mul_sqrt_sum_one_sub_le hindep hX hh)

/-- **Kolmogorov–Rogozin inequality (existential absolute-constant form)**: there exists an
absolute constant `C > 0` such that for every `n : ℕ`, every probability space `(Ω, P)`, every
family `X : Fin n → Ω → ℝ` of mutually independent real random variables, and every `0 < h` with
`0 < ∑ i, (1 - levyConcHalfOpen (X i) P h)`,
`levyConcHalfOpen (∑ i, X i) P h ≤ C * (∑ i, (1 - levyConcHalfOpen (X i) P h)) ^ (-(1 / 2 : ℝ))`. -/
theorem exists_pos_kolmogorov_rogozin :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ),
      iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
      ∀ {h : ℝ}, 0 < h → 0 < ∑ i, (1 - levyConcHalfOpen (X i) P h) →
        levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P h ≤
          C * (∑ i, (1 - levyConcHalfOpen (X i) P h)) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨Real.sqrt (2 / Real.pi), Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos), ?_⟩
  intro _ _ _ P _ X hindep hX _ hh hsum
  exact kolmogorov_rogozin_sqrt_two_div_pi hindep hX hh hsum

end KolmogorovRogozin

/-! ### 5. Concrete `[Nontrivial]` Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on `ι = Fin 2` with independent coordinates `X_0, X_1`
uniformly distributed on `{-2, 2}`: at both `h = 2` and `h = 4`, each coordinate has exact
concentration `1 / 2`, so the hypotheses of both `levyConc_sum_le_skellam_and_sqrt_two_div_pi`
(with `α_i = 1 / 2` and `λ = 1 > 0`) and `kolmogorov_rogozin_sqrt_two_div_pi` (at `h = 4`, where
`∑ i, (1 - levyConcHalfOpen (X i) P 4) = 1 > 0`) are jointly satisfied on a genuine non-degenerate
probability space, yielding `1 / 2 ≤ (skellamMeasure 1 1).real {0, 1} ≤ 1 / √π ≤ √(2 / π)` and
`levyConcHalfOpen (X_0 + X_1) P 4 ≤ √(2 / π)`. -/
theorem kolmogorov_rogozin_and_skellam_fin2_witness :
    let μ : Measure ℝ := Measure.uniformOfFinset ({-2, 2} : Finset ℝ)
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i z ↦ z i
    Nontrivial (Fin 2 → ℝ) ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i : Fin 2, levyConcHalfOpen (X i) P 2 = 1 / 2) ∧
      (∀ i : Fin 2, levyConcHalfOpen (X i) P 4 = 1 / 2) ∧
      0 < ∑ i : Fin 2, (1 - levyConcHalfOpen (X i) P 4) ∧
      levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 2 ≤
        (TauCeti.Probability.skellamMeasure 1 1).real ({0, 1} : Set ℤ) ∧
      (TauCeti.Probability.skellamMeasure 1 1).real ({0, 1} : Set ℤ) ≤
        1 / Real.sqrt Real.pi ∧
      levyConcHalfOpen (fun ω ↦ ∑ i, X i ω) P 4 ≤ Real.sqrt (2 / Real.pi) := by
  classical
  intro μ P X
  let S : Finset ℝ := {-2, 2}
  have hS_card : #S = 2 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact isProbabilityMeasure_uniformOn S.finite_toSet (Finset.coe_nonempty.mpr hS_ne)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
  have hX_ae : ∀ i : Fin 2, AEMeasurable (X i) P :=
    fun i ↦ (measurable_pi_apply i).aemeasurable
  have hμ_neg2 : μ.real ({-2} : Set ℝ) = 1 / 2 := by
    dsimp only [μ]
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (-2 : ℝ) ∈ ({-2, 2} : Finset ℝ)) h),
      hS_card]
    norm_num
  have hμ_pos2 : μ.real ({2} : Set ℝ) = 1 / 2 := by
    dsimp only [μ]
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : (2 : ℝ) ∈ ({-2, 2} : Finset ℝ)) h),
      hS_card]
    norm_num
  have hμ_compl : μ (S : Set ℝ)ᶜ = 0 := by
    refine (prob_compl_eq_zero_iff S.measurableSet).mpr ?_
    have hreal : μ.real (S : Set ℝ) = 1 := by
      dsimp only [S]
      rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton.mpr (by norm_num)) (measurableSet_singleton _),
        hμ_neg2, hμ_pos2]
      norm_num
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (S : Set ℝ)), ← measureReal_def, hreal,
      ENNReal.ofReal_one]
  have hμ_conc2_ge : (1 / 2 : ℝ) ≤ levyConcMeasure μ 2 := by
    have hle := measureReal_Ioc_le_levyConcMeasure μ 2 (-3)
    have hsub : ({-2} : Set ℝ) ⊆ Set.Ioc (-3 : ℝ) (-3 + 2) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      constructor <;> norm_num
    linarith [measureReal_mono (μ := μ) hsub, hμ_neg2]
  have hμ_conc4_le : levyConcMeasure μ 4 ≤ 1 / 2 := by
    rw [levyConcMeasure_le_iff μ]
    intro x
    have hnull_compl : μ (Set.Ioc x (x + 4) \ (S : Set ℝ)) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hμ_compl
    have heq_inter : μ.real (Set.Ioc x (x + 4)) = μ.real (Set.Ioc x (x + 4) ∩ (S : Set ℝ)) := by
      have hunion : Set.Ioc x (x + 4) =
          (Set.Ioc x (x + 4) ∩ (S : Set ℝ)) ∪ (Set.Ioc x (x + 4) \ (S : Set ℝ)) :=
        (Set.inter_union_sdiff _ _).symm
      refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      calc μ (Set.Ioc x (x + 4))
          ≤ μ (Set.Ioc x (x + 4) ∩ (S : Set ℝ)) + μ (Set.Ioc x (x + 4) \ (S : Set ℝ)) := by
            conv_lhs => rw [hunion]
            exact measure_union_le _ _
        _ = μ (Set.Ioc x (x + 4) ∩ (S : Set ℝ)) := by rw [hnull_compl, add_zero]
    rw [heq_inter]
    by_cases hm2 : (-2 : ℝ) ∈ Set.Ioc x (x + 4)
    · have hnot2 : (2 : ℝ) ∉ Set.Ioc x (x + 4) := fun hp2 ↦ by
        linarith [hm2.1, hp2.2]
      have hsub : Set.Ioc x (x + 4) ∩ (S : Set ℝ) ⊆ ({-2} : Set ℝ) := by
        intro y ⟨hy1, hy2⟩
        dsimp only [S] at hy2
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with rfl | rfl
        · exact Set.mem_singleton (-2)
        · exact absurd hy1 hnot2
      exact (measureReal_mono hsub).trans_eq hμ_neg2
    · have hsub : Set.Ioc x (x + 4) ∩ (S : Set ℝ) ⊆ ({2} : Set ℝ) := by
        intro y ⟨hy1, hy2⟩
        dsimp only [S] at hy2
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with rfl | rfl
        · exact absurd hy1 hm2
        · exact Set.mem_singleton 2
      exact (measureReal_mono hsub).trans_eq hμ_pos2
  have hμ_conc2 : levyConcMeasure μ 2 = 1 / 2 :=
    le_antisymm ((levyConcMeasure_mono μ (by norm_num : (2 : ℝ) ≤ 4)).trans hμ_conc4_le)
      hμ_conc2_ge
  have hμ_conc4 : levyConcMeasure μ 4 = 1 / 2 :=
    le_antisymm hμ_conc4_le
      (hμ_conc2_ge.trans (levyConcMeasure_mono μ (by norm_num : (2 : ℝ) ≤ 4)))
  have hX_conc2 : ∀ i : Fin 2, levyConcHalfOpen (X i) P 2 = 1 / 2 := fun i ↦ by
    rw [levyConcHalfOpen_def, (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq, hμ_conc2]
  have hX_conc4 : ∀ i : Fin 2, levyConcHalfOpen (X i) P 4 = 1 / 2 := fun i ↦ by
    rw [levyConcHalfOpen_def, (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq, hμ_conc4]
  have hsum4 : ∑ i : Fin 2, (1 - levyConcHalfOpen (X i) P 4) = 1 := by
    simp [hX_conc4]; norm_num
  have hsum4_pos : 0 < ∑ i : Fin 2, (1 - levyConcHalfOpen (X i) P 4) := by linarith
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα_sum : ∑ i : Fin 2, (1 - α i) = 1 := by
    simp [α]; norm_num
  have hα_pos : 0 < ∑ i : Fin 2, (1 - α i) := by linarith
  obtain ⟨hsk1, hsk2, _⟩ :=
    levyConc_sum_le_skellam_and_sqrt_two_div_pi hindep hX_ae
      (α := α) (fun _ ↦ ⟨le_rfl, by norm_num⟩) (fun i ↦ (hX_conc2 i).le) hα_pos
  have hr_eq : (⟨∑ i : Fin 2, (1 - α i), hα_pos.le⟩ : ℝ≥0) = 1 :=
    Subtype.ext hα_sum
  rw [hr_eq] at hsk1 hsk2
  rw [hα_sum, mul_one] at hsk2
  have hkr :=
    kolmogorov_rogozin_sqrt_two_div_pi hindep hX_ae (by norm_num : (0 : ℝ) < 4) hsum4_pos
  rw [hsum4, Real.one_rpow, mul_one] at hkr
  exact ⟨inferInstance, hP_prob, hindep, hX_conc2, hX_conc4, hsum4_pos, hsk1, hsk2, hkr⟩

end Witness

end Papers.arxiv_2201_09861
