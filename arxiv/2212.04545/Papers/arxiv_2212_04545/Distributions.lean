module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Offspring Distributions, Generalized Pareto Tails, Branching Extinction, and Final Size

Formalizes the offspring distribution families (3-group, continuous and discretised generalized
Pareto, and truncated generalized Pareto), the branching process probability generating function
and minor-outbreak extinction equation, and the deterministic epidemic final-size equation from
F. Rousse, M. Carlsson, M. Ögren, and B. Kalischer Wellander,
*The role of super-spreaders in modeling of SARS-CoV-2* (`arXiv:2212.04545v1`).

## Main declarations

- `Papers.arxiv_2212_04545.offspringMean`, `offspringSecondMoment`, `offspringVariance`,
  `HasFiniteOffspringVariance`: moments and finite-variance condition for offspring `PMF ℕ`.
- `Papers.arxiv_2212_04545.threeGroupPMF`, `threeGroupPMF_mean`,
  `threeGroupPMF_finite_variance`: 3-group offspring distribution (`Section 2 (a)`).
- `Papers.arxiv_2212_04545.genParetoPDF`, `genParetoCDF`, `genPareto_integral_eq_one`,
  `genPareto_mean_eq`, `genPareto_not_integrableOn_sq`: continuous generalized Pareto density,
  CDF, mean `α σ / (α - 1)`, and infinite second moment for `α ≤ 2` (`Appendix A.1`).
- `Papers.arxiv_2212_04545.discGenParetoPMF`, `truncGenParetoPMF`,
  `truncGenParetoPMF_finite_variance`, `truncGenParetoPMF_mean_le`: discretised and truncated
  generalized Pareto distributions (`Appendix A.1`).
- `Papers.arxiv_2212_04545.offspringPGF`, `offspringPGF_convexOn_Icc`,
  `offspringPGF_hasDerivWithinAt_one`, `existsUnique_extinctionProb`: probability generating
  function and unique extinction probability `q̂ ∈ [0, 1)` for `R₀ > 1` (`\eqref{genfunc}`).
- `Papers.arxiv_2212_04545.existsUnique_finalSize`: existence and uniqueness of the final
  epidemic size `r_∞ ∈ (0, 1)` solving `r_∞ = 1 - exp(-R₀ r_∞)` for `R₀ > 1` (`\eqref{finalsize}`).

## Source correspondence

- `Stochastic_SEIR_IDM_final.tex` (`arXiv:2212.04545v1`):
  - Section 2, item (a): `threeGroupPMF`, `threeGroupPMF_mean`,
    `threeGroupPMF_finite_variance`.
  - Section 2.1, `\eqref{genfunc}`: `offspringPGF`,
    `offspringPGF_zero`, `offspringPGF_one`, `offspringPGF_convexOn_Icc`,
    `offspringPGF_hasDerivWithinAt_one`, `existsUnique_extinctionProb`.
  - Section 2.1, `\eqref{finalsize}`: `existsUnique_finalSize`.
  - Appendix A.1, `\eqref{eq:p_alpha}`, `\eqref{eq:hy}`,
    `\eqref{eq:p_alpha_disc}`: `genParetoPDF`, `genParetoCDF`, `genPareto_integral_eq_one`,
    `genPareto_mean_eq`, `genPareto_not_integrableOn_sq`, `discGenParetoPMF`,
    `truncGenParetoPMF`, `truncGenParetoPMF_finite_variance`, `truncGenParetoPMF_mean_le`.

## Formalization Notes

None for the definitions and identities in this module.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_04545

/-! ### Offspring Distribution Moments -/

/-- Basic reproduction number `R₀ = 𝔼[X] = ∑_{n=0}^∞ n P(X = n)` of an offspring `PMF ℕ`. -/
noncomputable def offspringMean (ν : PMF ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (ν n).toReal

lemma offspringMean_def (ν : PMF ℕ) :
    offspringMean ν = ∑' n : ℕ, (n : ℝ) * (ν n).toReal := rfl

/-- Second raw moment `𝔼[X^2] = ∑_{n=0}^∞ n^2 P(X = n)` of an offspring `PMF ℕ`. -/
noncomputable def offspringSecondMoment (ν : PMF ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 2 * (ν n).toReal

lemma offspringSecondMoment_def (ν : PMF ℕ) :
    offspringSecondMoment ν = ∑' n : ℕ, (n : ℝ) ^ 2 * (ν n).toReal := rfl

/-- Variance `Var(X) = 𝔼[X^2] - (𝔼[X])^2` of an offspring `PMF ℕ`. -/
noncomputable def offspringVariance (ν : PMF ℕ) : ℝ :=
  offspringSecondMoment ν - (offspringMean ν) ^ 2

lemma offspringVariance_def (ν : PMF ℕ) :
    offspringVariance ν = offspringSecondMoment ν - (offspringMean ν) ^ 2 := rfl

/-- Finite-variance hypothesis (`𝔼[X^2] < ∞`) required in `Theorem 3.1` / `Theorem A.1`. -/
def HasFiniteOffspringVariance (ν : PMF ℕ) : Prop :=
  Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ν n).toReal)

lemma offspringMean_nonneg (ν : PMF ℕ) : 0 ≤ offspringMean ν :=
  tsum_nonneg fun _ ↦ by positivity

lemma HasFiniteOffspringVariance.summable_mean {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (ν n).toReal) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hν
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases n with _ | n
    · simp
    · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
  exact mul_le_mul_of_nonneg_right hn ENNReal.toReal_nonneg

private lemma pmf_summable_toReal (ν : PMF ℕ) : Summable (fun n : ℕ ↦ (ν n).toReal) :=
  ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)

lemma HasFiniteOffspringVariance.variance_nonneg {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν) :
    0 ≤ offspringVariance ν := by
  have hm := hν.summable_mean
  have h1 : Summable (fun n : ℕ ↦ (ν n).toReal) := pmf_summable_toReal ν
  have hsum1 : ∑' n : ℕ, (ν n).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  set μ := offspringMean ν
  have hsq : Summable (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 2 * (ν n).toReal) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 2 * (ν n).toReal) =
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ν n).toReal - 2 * μ * ((n : ℝ) * (ν n).toReal) +
          μ ^ 2 * (ν n).toReal) := by
      ext n; ring
    rw [heq]
    exact (hν.sub (hm.mul_left (2 * μ))).add (h1.mul_left (μ ^ 2))
  have hnonneg : 0 ≤ ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * (ν n).toReal :=
    tsum_nonneg fun _ ↦ by positivity
  have hexp : ∑' n : ℕ, ((n : ℝ) - μ) ^ 2 * (ν n).toReal = offspringVariance ν := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 2 * (ν n).toReal) =
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ν n).toReal - 2 * μ * ((n : ℝ) * (ν n).toReal) +
          μ ^ 2 * (ν n).toReal) := by
      ext n; ring
    rw [heq, Summable.tsum_add (hν.sub (hm.mul_left (2 * μ))) (h1.mul_left (μ ^ 2)),
      Summable.tsum_sub hν (hm.mul_left (2 * μ)), tsum_mul_left, tsum_mul_left, hsum1]
    unfold offspringVariance offspringSecondMoment
    dsimp only [μ]
    unfold offspringMean
    ring
  linarith

/-! ### 3-Group Offspring Distribution (Section 2, item (a)) -/

/-- Simple 3-group offspring distribution (`Section 2`, item (a)) supported on `{0, 1, n}`
(`n ≥ 2`) with probabilities `p₀, p₁, p_n`. -/
noncomputable def threeGroupPMF (n : ℕ) (hn : 2 ≤ n) (p₀ p₁ pn : ℝ≥0)
    (hsum : p₀ + p₁ + pn = 1) : PMF ℕ :=
  ⟨fun k ↦
      if k = 0 then (p₀ : ℝ≥0∞)
      else if k = 1 then (p₁ : ℝ≥0∞)
      else if k = n then (pn : ℝ≥0∞) else 0,
    by
      have hfin : HasSum (fun k : ℕ ↦
          if k = 0 then (p₀ : ℝ≥0∞)
          else if k = 1 then (p₁ : ℝ≥0∞)
          else if k = n then (pn : ℝ≥0∞) else 0)
          (∑ k ∈ ({0, 1, n} : Finset ℕ),
            if k = 0 then (p₀ : ℝ≥0∞)
            else if k = 1 then (p₁ : ℝ≥0∞)
            else if k = n then (pn : ℝ≥0∞) else 0) := by
        apply hasSum_sum_of_ne_finset_zero
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2]
      have hcard :
          (∑ k ∈ ({0, 1, n} : Finset ℕ),
            if k = 0 then (p₀ : ℝ≥0∞)
            else if k = 1 then (p₁ : ℝ≥0∞)
            else if k = n then (pn : ℝ≥0∞) else 0) =
          (p₀ : ℝ≥0∞) + (p₁ : ℝ≥0∞) + (pn : ℝ≥0∞) := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_singleton]
        rw [ite_eq_left rfl, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
          ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), ite_eq_left rfl,
          add_assoc]
      rw [hcard, ← ENNReal.coe_add, ← ENNReal.coe_add, hsum, ENNReal.coe_one] at hfin
      exact hfin⟩

private lemma threeGroupPMF_apply (n : ℕ) (hn : 2 ≤ n) (p₀ p₁ pn : ℝ≥0)
    (hsum : p₀ + p₁ + pn = 1) (k : ℕ) :
    threeGroupPMF n hn p₀ p₁ pn hsum k =
      if k = 0 then (p₀ : ℝ≥0∞)
      else if k = 1 then (p₁ : ℝ≥0∞)
      else if k = n then (pn : ℝ≥0∞) else 0 := rfl

/-- Mean `R₀ = p₁ + n p_n` of the 3-group distribution. -/
theorem threeGroupPMF_mean (n : ℕ) (hn : 2 ≤ n) (p₀ p₁ pn : ℝ≥0) (hsum : p₀ + p₁ + pn = 1) :
    offspringMean (threeGroupPMF n hn p₀ p₁ pn hsum) = (p₁ : ℝ) + (n : ℝ) * (pn : ℝ) := by
  unfold offspringMean
  rw [tsum_eq_sum (s := {0, 1, n})]
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    have h0 : (threeGroupPMF n hn p₀ p₁ pn hsum 0).toReal = (p₀ : ℝ) := by
      rw [threeGroupPMF_apply, ite_eq_left rfl, ENNReal.coe_toReal]
    have h1 : (threeGroupPMF n hn p₀ p₁ pn hsum 1).toReal = (p₁ : ℝ) := by
      rw [threeGroupPMF_apply, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
        ENNReal.coe_toReal]
    have hnval : (threeGroupPMF n hn p₀ p₁ pn hsum n).toReal = (pn : ℝ) := by
      rw [threeGroupPMF_apply, ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1),
        ite_eq_left rfl, ENNReal.coe_toReal]
    rw [h0, h1, hnval]
    simp
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk0 : (threeGroupPMF n hn p₀ p₁ pn hsum k).toReal = 0 := by
      rw [threeGroupPMF_apply, ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2,
        ENNReal.toReal_zero]
    simp [hk0]

/-- Every 3-group distribution has finite variance. -/
theorem threeGroupPMF_finite_variance (n : ℕ) (hn : 2 ≤ n) (p₀ p₁ pn : ℝ≥0)
    (hsum : p₀ + p₁ + pn = 1) :
    HasFiniteOffspringVariance (threeGroupPMF n hn p₀ p₁ pn hsum) := by
  unfold HasFiniteOffspringVariance
  apply summable_of_ne_finset_zero (s := {0, 1, n})
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hk0 : (threeGroupPMF n hn p₀ p₁ pn hsum k).toReal = 0 := by
    rw [threeGroupPMF_apply, ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2,
      ENNReal.toReal_zero]
  simp [hk0]

/-! ### Continuous, Discretised, and Truncated Generalized Pareto Distributions (Appendix A.1) -/

/-- Continuous generalized Pareto probability density function (`\eqref{eq:p_alpha}`):
`f_{α,σ}(x) = σ⁻¹ (1 + x / (α σ))^{-(α + 1)}` for `x > 0` and `0` otherwise. -/
noncomputable def genParetoPDF (α σ x : ℝ) : ℝ :=
  if 0 < x then (1 / σ) * (1 + x / (α * σ)) ^ (-(α + 1)) else 0

/-- Continuous generalized Pareto cumulative distribution function (`Appendix A.1`, line 684):
`F_{α,cont}(x) = 1 - (1 + x / (α σ))^{-α}` for `x ≥ 0` and `0` otherwise. -/
noncomputable def genParetoCDF (α σ x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - (1 + x / (α * σ)) ^ (-α) else 0

lemma genParetoCDF_zero (α σ : ℝ) : genParetoCDF α σ 0 = 0 := by
  simp [genParetoCDF]

lemma genParetoCDF_nonneg {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 ≤ genParetoCDF α σ x := by
  unfold genParetoCDF
  split_ifs with hx
  · have hbase : 1 ≤ 1 + x / (α * σ) := by
      have : 0 ≤ x / (α * σ) := div_nonneg hx (by positivity)
      linarith
    have hpow : (1 + x / (α * σ)) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    linarith
  · exact le_rfl

lemma genParetoCDF_lt_one {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    genParetoCDF α σ x < 1 := by
  unfold genParetoCDF
  split_ifs with hx
  · have hbase : 0 < 1 + x / (α * σ) := by
      have : 0 ≤ x / (α * σ) := div_nonneg hx (by positivity)
      linarith
    have hpow : 0 < (1 + x / (α * σ)) ^ (-α) := Real.rpow_pos_of_pos hbase _
    linarith
  · exact zero_lt_one

lemma genParetoCDF_mono {α σ x y : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hxy : x ≤ y) :
    genParetoCDF α σ x ≤ genParetoCDF α σ y := by
  unfold genParetoCDF
  split_ifs with hx hy hy
  · have hb1 : 0 < 1 + x / (α * σ) := by
      have : 0 ≤ x / (α * σ) := div_nonneg hx (by positivity)
      linarith
    have hle : 1 + x / (α * σ) ≤ 1 + y / (α * σ) := by gcongr
    have hrpow : (1 + y / (α * σ)) ^ (-α) ≤ (1 + x / (α * σ)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hb1 hle (by linarith)
    linarith
  · exfalso; exact hy (hx.trans hxy)
  · have hbase : 1 ≤ 1 + y / (α * σ) := by
      have : 0 ≤ y / (α * σ) := div_nonneg hy (by positivity)
      linarith
    have hpow : (1 + y / (α * σ)) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    linarith
  · exact le_rfl

/-- Derivative of `genParetoCDF α σ` on `(0, ∞)` equals `genParetoPDF α σ`. -/
theorem hasDerivAt_genParetoCDF {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : 0 < x) :
    HasDerivAt (genParetoCDF α σ) (genParetoPDF α σ x) x := by
  have hb : 0 < 1 + x / (α * σ) := by
    have : 0 < x / (α * σ) := div_pos hx (by positivity)
    linarith
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u / (α * σ)) (1 / (α * σ)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const ((α * σ)⁻¹)).const_add 1
  have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u / (α * σ)) ^ (-α))
      ((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1)) x :=
    hinner.rpow_const (Or.inl hb.ne')
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - (1 + u / (α * σ)) ^ (-α))
      (-((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1))) x :=
    hrpow.const_sub 1
  have hval : -((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1)) = genParetoPDF α σ x := by
    unfold genParetoPDF
    rw [ite_eq_left hx]
    have hexp : -α - 1 = -(α + 1) := by ring
    rw [hexp]
    field_simp [hα.ne', hσ.ne']
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with u hu
  simp [genParetoCDF, hu.le]

/-- Normalization of the continuous generalized Pareto PDF (`\eqref{eq:p_alpha}`):
`∫_0^∞ f_{α,σ}(x) dx = 1` for all `α > 0` and `σ > 0`. -/
theorem genPareto_integral_eq_one {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∫ x in Set.Ioi (0 : ℝ), genParetoPDF α σ x = 1 := by
  have hασ : 0 < α * σ := mul_pos hα hσ
  let F : ℝ → ℝ := fun x ↦ 1 - (1 + x / (α * σ)) ^ (-α)
  let f : ℝ → ℝ := fun x ↦ (1 / σ) * (1 + x / (α * σ)) ^ (-(α + 1))
  have hF0 : F 0 = 0 := by simp [F]
  have hlim : Tendsto F atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ 1 + x / (α * σ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hασ)
    have hrpow : Tendsto (fun x : ℝ ↦ (1 + x / (α * σ)) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp hdiv
    have h1 : Tendsto (fun x : ℝ ↦ 1 - (1 + x / (α * σ)) ^ (-α)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hrpow
    simpa [F] using h1
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hb : 0 < 1 + x / (α * σ) := by
      have : 0 ≤ x / (α * σ) := div_nonneg hx0 hασ.le
      linarith
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u / (α * σ)) (1 / (α * σ)) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const ((α * σ)⁻¹)).const_add 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u / (α * σ)) ^ (-α))
        ((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1)) x :=
      hinner.rpow_const (Or.inl hb.ne')
    have hsub : HasDerivAt F (-((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1))) x :=
      hrpow.const_sub 1
    have hval : -((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1)) = f x := by
      dsimp [f]
      have hexp : -α - 1 = -(α + 1) := by ring
      rw [hexp]
      set B : ℝ := (1 + x / (α * σ)) ^ (-(α + 1))
      have hcoef : -((1 / (α * σ)) * (-α)) = 1 / σ := by
        field_simp [hα.ne', hσ.ne']
      linear_combination B * hcoef
    rwa [hval] at hsub
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hb : 0 ≤ 1 + x / (α * σ) := by positivity
    dsimp [f]; positivity
  have hint_f : ∫ x in Set.Ioi (0 : ℝ), f x = 1 := by
    have hint : IntegrableOn f (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg
        (hderiv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
        (fun x hx ↦ hderiv x (Set.Ioi_subset_Ici_self hx)) hnonneg hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
    simpa [hF0] using h
  have hcongr : Set.EqOn (genParetoPDF α σ) f (Set.Ioi 0) := by
    intro x hx
    unfold genParetoPDF
    rw [ite_eq_left (Set.mem_Ioi.mp hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_f]

/-- Continuous generalized Pareto expectation (`\eqref{eq:hy}`): for `α > 1` and `σ > 0`,
`∫_0^∞ x f_{α,σ}(x) dx = α σ / (α - 1)`. -/
theorem genPareto_mean_eq {α σ : ℝ} (hα : 1 < α) (hσ : 0 < σ) :
    ∫ x in Set.Ioi (0 : ℝ), x * genParetoPDF α σ x = α * σ / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hασ : 0 < α * σ := mul_pos hα0 hσ
  let G : ℝ → ℝ := fun x ↦
    α * σ / (α - 1) - (α * σ / (α - 1) + (α / (α - 1)) * x) * (1 + x / (α * σ)) ^ (-α)
  let g : ℝ → ℝ := fun x ↦ x * ((1 / σ) * (1 + x / (α * σ)) ^ (-(α + 1)))
  have hG0 : G 0 = 0 := by simp [G]
  have hGderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt G (g x) x := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hb : 0 < 1 + x / (α * σ) := by
      have : 0 ≤ x / (α * σ) := div_nonneg hx0 hασ.le
      linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ α * σ / (α - 1) + (α / (α - 1)) * u)
        (α / (α - 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul (α / (α - 1))).const_add (α * σ / (α - 1))
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u / (α * σ)) (1 / (α * σ)) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const ((α * σ)⁻¹)).const_add 1
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u / (α * σ)) ^ (-α))
        ((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1)) x :=
      hinner.rpow_const (Or.inl hb.ne')
    have hprod := hd1.mul hd2
    have hsub := hprod.const_sub (α * σ / (α - 1))
    have hval :
        -((α / (α - 1)) * (1 + x / (α * σ)) ^ (-α) +
          (α * σ / (α - 1) + (α / (α - 1)) * x) *
            ((1 / (α * σ)) * (-α) * (1 + x / (α * σ)) ^ (-α - 1))) = g x := by
      dsimp [g]
      have hsplit : (1 + x / (α * σ)) ^ (-α) =
          (1 + x / (α * σ)) ^ (-α - 1) * (1 + x / (α * σ)) := by
        rw [← Real.rpow_add_one hb.ne']
        congr 1; ring
      have hexp : -α - 1 = -(α + 1) := by ring
      rw [hsplit, hexp]
      set B : ℝ := (1 + x / (α * σ)) ^ (-(α + 1))
      have hcoef :
          -((α / (α - 1)) * (1 + x / (α * σ)) +
            (α * σ / (α - 1) + (α / (α - 1)) * x) * ((1 / (α * σ)) * (-α))) =
            x * (1 / σ) := by
        field_simp [hα0.ne', hαm1.ne', hσ.ne']
        ring
      linear_combination B * hcoef
    rwa [hval] at hsub
  have hGlim : Tendsto G atTop (𝓝 (α * σ / (α - 1))) := by
    have hdiv : Tendsto (fun x : ℝ ↦ 1 + x / (α * σ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hασ)
    have hrpow : Tendsto (fun x : ℝ ↦ (1 + x / (α * σ)) ^ (1 - α)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop hαm1).comp hdiv
      refine h0.congr fun x ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    have hzero :
        Tendsto (fun x : ℝ ↦ (α * σ / (α - 1) + (α / (α - 1)) * x) * (1 + x / (α * σ)) ^ (-α))
          atTop (𝓝 0) := by
      have hrew : ∀ᶠ x : ℝ in atTop,
          (α * σ / (α - 1) + (α / (α - 1)) * x) * (1 + x / (α * σ)) ^ (-α) =
          ((α * σ / (α - 1) + (α / (α - 1)) * x) / (1 + x / (α * σ))) *
            (1 + x / (α * σ)) ^ (1 - α) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hb : 0 < 1 + x / (α * σ) := by
          have : 0 < x / (α * σ) := div_pos hx hασ
          linarith
        have hp : (1 + x / (α * σ)) ^ (-α) =
            (1 + x / (α * σ))⁻¹ * (1 + x / (α * σ)) ^ (1 - α) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hb]
          congr 1; ring
        rw [hp]; ring
      rw [tendsto_congr' hrew]
      have hrat :
          Tendsto (fun x : ℝ ↦ (α * σ / (α - 1) + (α / (α - 1)) * x) / (1 + x / (α * σ)))
            atTop (𝓝 ((α / (α - 1)) * (α * σ))) := by
        have hrew2 : ∀ᶠ x : ℝ in atTop,
            (α * σ / (α - 1) + (α / (α - 1)) * x) / (1 + x / (α * σ)) =
            (α * σ / (α - 1) * x⁻¹ + α / (α - 1)) / (x⁻¹ + (α * σ)⁻¹) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          field_simp [hx.ne', hα0.ne', hαm1.ne', hσ.ne']
        rw [tendsto_congr' hrew2]
        have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hnum : Tendsto (fun x : ℝ ↦ α * σ / (α - 1) * x⁻¹ + α / (α - 1)) atTop
            (𝓝 (α / (α - 1))) := by
          simpa using (hinv.const_mul (α * σ / (α - 1))).add tendsto_const_nhds
        have hden : Tendsto (fun x : ℝ ↦ x⁻¹ + (α * σ)⁻¹) atTop (𝓝 ((α * σ)⁻¹)) := by
          simpa using hinv.add tendsto_const_nhds
        have hdiv2 :
            Tendsto (fun x : ℝ ↦ (α * σ / (α - 1) * x⁻¹ + α / (α - 1)) / (x⁻¹ + (α * σ)⁻¹))
              atTop (𝓝 ((α / (α - 1)) / (α * σ)⁻¹)) :=
          hnum.div hden (inv_ne_zero hασ.ne')
        have hlim_eq : (α / (α - 1)) / (α * σ)⁻¹ = (α / (α - 1)) * (α * σ) :=
          div_inv_eq_mul _ _
        rwa [hlim_eq] at hdiv2
      simpa using hrat.mul hrpow
    have hsub := tendsto_const_nhds (x := α * σ / (α - 1)).sub hzero
    simpa [G] using hsub
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hb : 0 ≤ 1 + x / (α * σ) := by positivity
    dsimp [g]; positivity
  have hint_g : ∫ x in Set.Ioi (0 : ℝ), g x = α * σ / (α - 1) := by
    have hint : IntegrableOn g (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg
        (hGderiv 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
        (fun x hx ↦ hGderiv x (Set.Ioi_subset_Ici_self hx)) hnonneg hGlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hGderiv hint hGlim
    simpa [hG0] using h
  have hcongr : Set.EqOn (fun x ↦ x * genParetoPDF α σ x) g (Set.Ioi 0) := by
    intro x hx
    dsimp [g]
    unfold genParetoPDF
    rw [ite_eq_left (Set.mem_Ioi.mp hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_g]

/-- Fat-tail property of the continuous generalized Pareto distribution (`Appendix A.1`, line 654):
for `0 < α ≤ 2` and `σ > 0`, the second moment `∫_0^∞ x^2 f_{α,σ}(x) dx` diverges. -/
theorem genPareto_not_integrableOn_sq {α σ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 < σ) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ 2 * genParetoPDF α σ x) (Set.Ioi 0) := by
  intro hint
  have hsub : IntegrableOn (fun x : ℝ ↦ x ^ 2 * genParetoPDF α σ x) (Set.Ioi (α * σ)) :=
    hint.mono_set (Set.Ioi_subset_Ioi (by positivity))
  have hdom : IntegrableOn (fun x : ℝ ↦ ((2 / (α * σ)) ^ (-(α + 1)) / σ) * x ^ (-(α - 1)))
      (Set.Ioi (α * σ)) := by
    refine hsub.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    rw [Real.norm_of_nonneg (by positivity)]
    unfold genParetoPDF
    rw [ite_eq_left hx0]
    have hle : 1 + x / (α * σ) ≤ (2 / (α * σ)) * x := by
      have : 1 ≤ x / (α * σ) := (one_le_div (by positivity)).mpr hx.le
      calc
        1 + x / (α * σ) ≤ x / (α * σ) + x / (α * σ) := by linarith
        _ = (2 / (α * σ)) * x := by ring
    have hrpow : ((2 / (α * σ)) * x) ^ (-(α + 1)) ≤ (1 + x / (α * σ)) ^ (-(α + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.mul_rpow (by positivity) hx0.le] at hrpow
    have hpow2 : x ^ 2 * x ^ (-(α + 1)) = x ^ (-(α - 1)) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
      congr 1; push_cast; ring
    calc
      ((2 / (α * σ)) ^ (-(α + 1)) / σ) * x ^ (-(α - 1))
        = (1 / σ) * ((2 / (α * σ)) ^ (-(α + 1)) * x ^ (-(α + 1))) * x ^ 2 := by
            rw [← hpow2]; ring
      _ ≤ (1 / σ) * (1 + x / (α * σ)) ^ (-(α + 1)) * x ^ 2 := by gcongr
      _ = x ^ 2 * ((1 / σ) * (1 + x / (α * σ)) ^ (-(α + 1))) := by ring
  have hconst_ne : ((2 / (α * σ)) ^ (-(α + 1)) / σ) ≠ 0 := by positivity
  have hpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-(α - 1))) (Set.Ioi (α * σ)) := by
    have hm : IntegrableOn (fun x : ℝ ↦ (((2 / (α * σ)) ^ (-(α + 1)) / σ)⁻¹) *
        (((2 / (α * σ)) ^ (-(α + 1)) / σ) * x ^ (-(α - 1)))) (Set.Ioi (α * σ)) :=
      hdom.const_mul (((2 / (α * σ)) ^ (-(α + 1)) / σ)⁻¹)
    refine hm.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    field_simp [hconst_ne]
  rw [integrableOn_Ioi_rpow_iff (by positivity)] at hpow_int
  linarith

/-! ### Discretised and Truncated Generalized Pareto PMFs (Appendix A.1) -/

/-- Discretised generalized Pareto distribution (`\eqref{eq:p_alpha_disc}`):
`p_α(n) = F_α(n + 1) - F_α(n)` for `n ∈ ℕ`. -/
noncomputable def discGenParetoPMF (α σ : ℝ) (hα : 0 < α) (hσ : 0 < σ) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n), by
    have hnonneg : ∀ n : ℕ, 0 ≤ genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n := fun n ↦
      sub_nonneg.mpr (genParetoCDF_mono hα hσ (by exact_mod_cast Nat.le_succ n))
    have hsumR : HasSum (fun n : ℕ ↦ genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
      have htel : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n) =
            genParetoCDF α σ N := by
        intro N
        rw [Finset.sum_range_sub (fun k ↦ genParetoCDF α σ k) N, Nat.cast_zero,
          genParetoCDF_zero, sub_zero]
      simp_rw [htel]
      have hdiv : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ) / (α * σ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
      have hrpow : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ) / (α * σ)) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp hdiv
      have hlim : Tendsto (fun N : ℕ ↦ 1 - (1 + (N : ℝ) / (α * σ)) ^ (-α)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hrpow
      rw [sub_zero] at hlim
      refine hlim.congr fun N ↦ ?_
      simp [genParetoCDF]
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have ht := ENNReal.tendsto_ofReal hsumR.tendsto_sum_nat
    rw [ENNReal.ofReal_one] at ht
    refine ht.congr fun n ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hnonneg _)]⟩

/-- Truncated discretised generalized Pareto distribution (`Appendix A.1`, line 692) capped at
`N₀`: `p_{α,trunc}(n) = p_α(n)` for `n < N₀`, `1 - F_α(N₀)` for `n = N₀`, and `0` for `n > N₀`. -/
noncomputable def truncGenParetoPMF (α σ : ℝ) (hα : 0 < α) (hσ : 0 < σ) (N₀ : ℕ) : PMF ℕ :=
  ⟨fun n ↦
    if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
    else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
    else 0, by
    have hfin : HasSum (fun n : ℕ ↦
        if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
        else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
        else 0)
        (∑ n ∈ Finset.range (N₀ + 1),
          if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
          else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
          else 0) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [ite_eq_right (not_lt.mpr (by omega : N₀ ≤ n)), ite_eq_right (by omega : n ≠ N₀)]
    have hsum :
        (∑ n ∈ Finset.range (N₀ + 1),
          if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
          else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
          else 0) = 1 := by
      rw [Finset.sum_range_succ]
      have hlt :
          (∑ n ∈ Finset.range N₀,
            if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
            else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
            else 0) =
          ENNReal.ofReal (genParetoCDF α σ N₀) := by
        have hcongr :
            (∑ n ∈ Finset.range N₀,
              if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
              else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀)
              else 0) =
            ∑ n ∈ Finset.range N₀,
              ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n) := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mem_range] at hn
          rw [ite_eq_left hn]
        rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg]
        · rw [Finset.sum_range_sub (fun k ↦ genParetoCDF α σ k) N₀, Nat.cast_zero,
            genParetoCDF_zero, sub_zero]
        · intro n _
          exact sub_nonneg.mpr (genParetoCDF_mono hα hσ (by exact_mod_cast Nat.le_succ n))
      rw [hlt]
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [← ENNReal.ofReal_add (genParetoCDF_nonneg hα hσ)
        (sub_nonneg.mpr (genParetoCDF_lt_one hα hσ).le), add_sub_cancel, ENNReal.ofReal_one]
    rwa [hsum] at hfin⟩

/-- Every truncated discretised generalized Pareto distribution has finite variance. -/
theorem truncGenParetoPMF_finite_variance (α σ : ℝ) (hα : 0 < α) (hσ : 0 < σ) (N₀ : ℕ) :
    HasFiniteOffspringVariance (truncGenParetoPMF α σ hα hσ N₀) := by
  unfold HasFiniteOffspringVariance
  apply summable_of_ne_finset_zero (s := Finset.range (N₀ + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have h0 : (truncGenParetoPMF α σ hα hσ N₀ n).toReal = 0 := by
    change (if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
      else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀) else 0).toReal = 0
    rw [ite_eq_right (not_lt.mpr (by omega : N₀ ≤ n)), ite_eq_right (by omega : n ≠ N₀),
      ENNReal.toReal_zero]
  simp [h0]

/-- Truncating the discretised generalized Pareto distribution at `N₀` lowers (or keeps `≤`) the
basic reproduction number `R₀ = 𝔼[X]` (`Appendix A.1`, line 693). -/
theorem truncGenParetoPMF_mean_le {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (N₀ : ℕ)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) * (discGenParetoPMF α σ hα hσ n).toReal)) :
    offspringMean (truncGenParetoPMF α σ hα hσ N₀) ≤
      offspringMean (discGenParetoPMF α σ hα hσ) := by
  unfold offspringMean
  rw [tsum_eq_sum (s := Finset.range (N₀ + 1))]
  · have htail_eq :
        (N₀ : ℝ) * (truncGenParetoPMF α σ hα hσ N₀ N₀).toReal =
          ∑' k : ℕ, (N₀ : ℝ) * (discGenParetoPMF α σ hα hσ (k + N₀)).toReal := by
      have h1 : (truncGenParetoPMF α σ hα hσ N₀ N₀).toReal = 1 - genParetoCDF α σ N₀ := by
        change (if N₀ < N₀ then ENNReal.ofReal (genParetoCDF α σ (N₀ + 1 : ℕ) - genParetoCDF α σ N₀)
          else if N₀ = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀) else 0).toReal = _
        simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (genParetoCDF_lt_one hα hσ).le)]
      have h2 : ∑' k : ℕ, (discGenParetoPMF α σ hα hσ (k + N₀)).toReal =
          1 - genParetoCDF α σ N₀ := by
        have ht := (discGenParetoPMF α σ hα hσ).tsum_coe
        have htot : ∑' n : ℕ, (discGenParetoPMF α σ hα hσ n).toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ht, ENNReal.toReal_one]
        have hsum_real : Summable (fun n : ℕ ↦ (discGenParetoPMF α σ hα hσ n).toReal) :=
          pmf_summable_toReal (discGenParetoPMF α σ hα hσ)
        rw [← hsum_real.sum_add_tsum_nat_add N₀] at htot
        have hpref : ∑ i ∈ Finset.range N₀, (discGenParetoPMF α σ hα hσ i).toReal =
            genParetoCDF α σ N₀ := by
          have hc : ∀ i ∈ Finset.range N₀, (discGenParetoPMF α σ hα hσ i).toReal =
              genParetoCDF α σ (i + 1 : ℕ) - genParetoCDF α σ i := by
            intro i _
            change (ENNReal.ofReal (genParetoCDF α σ (i + 1 : ℕ) - genParetoCDF α σ i)).toReal = _
            exact ENNReal.toReal_ofReal
              (sub_nonneg.mpr (genParetoCDF_mono hα hσ (by exact_mod_cast Nat.le_succ i)))
          rw [Finset.sum_congr rfl hc, Finset.sum_range_sub (fun k ↦ genParetoCDF α σ k) N₀,
            Nat.cast_zero, genParetoCDF_zero, sub_zero]
        linarith
      rw [h1, ← h2, tsum_mul_left]
    rw [Finset.sum_range_succ, htail_eq, ← hsum.sum_add_tsum_nat_add N₀]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_range] at hn
      have heq1 : (truncGenParetoPMF α σ hα hσ N₀ n).toReal =
          (discGenParetoPMF α σ hα hσ n).toReal := by
        change (if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
          else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀) else 0).toReal =
          (ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)).toReal
        rw [ite_eq_left hn]
      rw [heq1]
    · apply Summable.tsum_le_tsum
      · intro k
        have hle : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ k
        exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
      · exact ((pmf_summable_toReal (discGenParetoPMF α σ hα hσ)).comp_injective
          (add_left_injective N₀)).mul_left (N₀ : ℝ)
      · exact hsum.comp_injective (add_left_injective N₀)
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h0 : (truncGenParetoPMF α σ hα hσ N₀ n).toReal = 0 := by
      change (if n < N₀ then ENNReal.ofReal (genParetoCDF α σ (n + 1 : ℕ) - genParetoCDF α σ n)
        else if n = N₀ then ENNReal.ofReal (1 - genParetoCDF α σ N₀) else 0).toReal = 0
      rw [ite_eq_right (not_lt.mpr (by omega : N₀ ≤ n)), ite_eq_right (by omega : n ≠ N₀),
        ENNReal.toReal_zero]
    simp [h0]

/-! ### Branching Process Probability Generating Function and Final Size Equation -/

/-- Probability generating function `G(q) = ∑_{k=0}^∞ P(X = k) q^k` (`\eqref{genfunc}`). -/
noncomputable def offspringPGF (ν : PMF ℕ) (q : ℝ) : ℝ :=
  ∑' k : ℕ, (ν k).toReal * q ^ k

@[simp]
theorem offspringPGF_zero (ν : PMF ℕ) : offspringPGF ν 0 = (ν 0).toReal := by
  unfold offspringPGF
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

@[simp]
theorem offspringPGF_one (ν : PMF ℕ) : offspringPGF ν 1 = 1 := by
  unfold offspringPGF
  simp only [one_pow, mul_one]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]

/-- `G(q)` is convex on `[0, 1]` (`Section 2.1`, line 307). -/
theorem offspringPGF_convexOn_Icc (ν : PMF ℕ) :
    ConvexOn ℝ (Set.Icc 0 1) (offspringPGF ν) := by
  have h1 : Summable (fun k : ℕ ↦ (ν k).toReal) := pmf_summable_toReal ν
  have hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1, Summable (fun k : ℕ ↦ (ν k).toReal * x ^ k) := by
    intro x hx
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 _))
      (fun k ↦ ?_) h1
    have hpow : x ^ k ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact (mul_le_mul_of_nonneg_left (a := (ν k).toReal) hpow ENNReal.toReal_nonneg).trans_eq
      (mul_one _)
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [offspringPGF, smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((hsum x hx).mul_left a) ((hsum y hy).mul_left b)]
  apply Summable.tsum_le_tsum
  · intro k
    have hconv : (a * x + b * y) ^ k ≤ a * x ^ k + b * y ^ k := by
      have hc := (convexOn_pow k).2 hx.1 hy.1 ha hb hab
      simpa [smul_eq_mul] using hc
    calc
      (ν k).toReal * (a * x + b * y) ^ k
        ≤ (ν k).toReal * (a * x ^ k + b * y ^ k) :=
          mul_le_mul_of_nonneg_left (a := (ν k).toReal) hconv ENNReal.toReal_nonneg
      _ = a * ((ν k).toReal * x ^ k) + b * ((ν k).toReal * y ^ k) := by ring
  · exact hsum (a * x + b * y) ((convex_Icc 0 1) hx hy ha hb hab)
  · exact ((hsum x hx).mul_left a).add ((hsum y hy).mul_left b)

/-- Left derivative `G'(1) = 𝔼[X] = R₀` of the probability generating function on `[0, 1]`
(`Section 2.1`, line 307). -/
theorem offspringPGF_hasDerivWithinAt_one {ν : PMF ℕ}
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (ν k).toReal)) :
    HasDerivWithinAt (offspringPGF ν) (offspringMean ν) (Set.Icc 0 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Summable (fun k : ℕ ↦ (ν k).toReal) := pmf_summable_toReal ν
  have hsum_tendsto :
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (k : ℝ) * (ν k).toReal) atTop
        (𝓝 (offspringMean ν)) := hmean.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_tendsto (ε / 2) (half_pos hε))
  specialize hK K le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (by unfold offspringMean; exact hmean.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)))]
    at hK
  let poly : ℝ → ℝ := fun q ↦
    ∑ k ∈ Finset.range K, (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i)
  have hpoly_cont : Continuous poly := by fun_prop
  have hpoly_one : poly 1 = ∑ k ∈ Finset.range K, (k : ℝ) * (ν k).toReal := by
    dsimp [poly]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_comm]
  have hpoly_tendsto :
      Tendsto poly (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 (poly 1)) :=
    hpoly_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_poly :
      ∀ᶠ q : ℝ in 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1, dist (poly q) (poly 1) < ε / 2 :=
    Metric.tendsto_nhds.mp hpoly_tendsto (ε / 2) (half_pos hε)
  have hmem_nhds : Set.Icc (0 : ℝ) 1 \ {1} ∈ 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] (1 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hev_poly, hmem_nhds] with q hq_poly hq_mem
  rcases hq_mem with ⟨⟨hq0, hq1_le⟩, hq_ne⟩
  have hq1 : q < 1 := lt_of_le_of_ne hq1_le hq_ne
  have hsum_q : Summable (fun k : ℕ ↦ (ν k).toReal * q ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hq0 _))
      (fun k ↦ (mul_le_mul_of_nonneg_left (a := (ν k).toReal)
        (pow_le_one₀ hq0 hq1_le) ENNReal.toReal_nonneg).trans_eq (mul_one _)) h1
  have hsum1 : ∑' k : ℕ, (ν k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  have hslope_eq :
      slope (offspringPGF ν) 1 q =
        ∑' k : ℕ, (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i) := by
    rw [slope_def_field, offspringPGF_one]
    have hnum_eq : offspringPGF ν q - 1 = ∑' k : ℕ, ((ν k).toReal * q ^ k - (ν k).toReal) := by
      rw [← hsum1]
      unfold offspringPGF
      exact (hsum_q.tsum_sub h1).symm
    rw [hnum_eq, ← tsum_div_const]
    congr 1; ext k
    have hgeom : (q ^ k - 1) / (q - 1) = ∑ i ∈ Finset.range k, q ^ i :=
      (geom_sum_eq hq_ne k).symm
    calc
      ((ν k).toReal * q ^ k - (ν k).toReal) / (q - 1)
        = (ν k).toReal * ((q ^ k - 1) / (q - 1)) := by ring
      _ = (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i) := by rw [hgeom]
  have hterm_le :
      ∀ k : ℕ, (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i) ≤ (k : ℝ) * (ν k).toReal := by
    intro k
    have hgeom_le : (∑ i ∈ Finset.range k, q ^ i) ≤ (k : ℝ) := by
      calc
        ∑ i ∈ Finset.range k, q ^ i ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hq0 hq1_le
        _ = (k : ℝ) := by simp
    calc
      (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i)
        ≤ (ν k).toReal * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (a := (ν k).toReal) hgeom_le ENNReal.toReal_nonneg
      _ = (k : ℝ) * (ν k).toReal := mul_comm _ _
  have hsum_term :
      Summable (fun k : ℕ ↦ (ν k).toReal * (∑ i ∈ Finset.range k, q ^ i)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _))
      hterm_le hmean
  have hslope_le : slope (offspringPGF ν) 1 q ≤ offspringMean ν := by
    rw [hslope_eq]
    exact Summable.tsum_le_tsum hterm_le hsum_term hmean
  have hpoly_le : poly q ≤ slope (offspringPGF ν) 1 q := by
    rw [hslope_eq]
    exact hsum_term.sum_le_tsum (Finset.range K)
      (fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hslope_le)]
  rw [Real.dist_eq, hpoly_one] at hq_poly
  have hpoly_diff : (∑ k ∈ Finset.range K, (k : ℝ) * (ν k).toReal) - poly q < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [abs_sub_comm] using hq_poly)
  linarith

/-- Existence and uniqueness of the minor-outbreak extinction probability `q̂ ∈ [0, 1)` solving
`q̂ = G(q̂)` for a supercritical offspring distribution `R₀ = 𝔼[X] > 1` (`\eqref{genfunc}`). -/
theorem existsUnique_extinctionProb {ν : PMF ℕ}
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (ν k).toReal))
    (hR : 1 < offspringMean ν) :
    ∃! q : ℝ, q ∈ Set.Ico 0 1 ∧ q = offspringPGF ν q := by
  have h1 : Summable (fun k : ℕ ↦ (ν k).toReal) := pmf_summable_toReal ν
  have hsum1 : ∑' k : ℕ, (ν k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  let ψ : ℝ → ℝ := fun q ↦ offspringPGF ν q - q
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hψ0 : ψ 0 = (ν 0).toReal := by simp [ψ]
  have hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ :=
    (offspringPGF_convexOn_Icc ν).sub (concaveOn_id (convex_Icc 0 1))
  have hψ_deriv1 : HasDerivWithinAt ψ (offspringMean ν - 1) (Set.Icc 0 1) 1 :=
    (offspringPGF_hasDerivWithinAt_one hmean).sub (hasDerivWithinAt_id 1 (Set.Icc 0 1))
  have hneg_near1 : ∀ᶠ q : ℝ in 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1, ψ q < 0 := by
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv1
    have hev := hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hR))
    have hmem : Set.Icc (0 : ℝ) 1 \ {1} ∈ 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] (1 : ℝ) :=
      self_mem_nhdsWithin
    filter_upwards [hev, hmem] with q hq_slope hq_mem
    have hq_lt : q < 1 := lt_of_le_of_ne hq_mem.1.2 hq_mem.2
    rw [slope_def_field, hψ1, sub_zero, div_pos_iff] at hq_slope
    rcases hq_slope with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · exact hnum
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := by
    have hcontG : ContinuousOn (offspringPGF ν) (Set.Icc 0 1) := by
      refine continuousOn_tsum (u := fun k ↦ (ν k).toReal)
        (fun k ↦ by fun_prop) h1 (fun k q hq ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hq.1 _))]
      exact (mul_le_mul_of_nonneg_left (a := (ν k).toReal)
        (pow_le_one₀ hq.1 hq.2) ENNReal.toReal_nonneg).trans_eq (mul_one _)
    exact hcontG.sub continuousOn_id
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ν 0).toReal) with hp0 | hp0
  · refine ⟨0, ⟨⟨le_rfl, zero_lt_one⟩, by rw [offspringPGF_zero, ← hp0]⟩, ?_⟩
    intro q ⟨hq_mem, hq_eq⟩
    by_contra hq_ne0
    have hq_pos : 0 < q := lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne0)
    have hq_lt1 : q < 1 := hq_mem.2
    have hsum_q : Summable (fun k : ℕ ↦ (ν k).toReal * q ^ k) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hq_mem.1 _))
        (fun k ↦ (mul_le_mul_of_nonneg_left (a := (ν k).toReal)
          (pow_le_one₀ hq_mem.1 hq_lt1.le) ENNReal.toReal_nonneg).trans_eq (mul_one _)) h1
    have hex_k : ∃ k : ℕ, 2 ≤ k ∧ 0 < (ν k).toReal := by
      by_contra hall
      push Not at hall
      have hle_mean : offspringMean ν ≤ 1 := by
        unfold offspringMean
        have hle1 : ∀ k : ℕ, (k : ℝ) * (ν k).toReal ≤ (ν k).toReal := by
          intro k
          rcases Nat.lt_or_ge k 2 with hk2 | hk2
          · interval_cases k <;> simp
          · have hk0 : (ν k).toReal = 0 := le_antisymm (hall k hk2) ENNReal.toReal_nonneg
            simp [hk0]
        calc
          ∑' k : ℕ, (k : ℝ) * (ν k).toReal ≤ ∑' k : ℕ, (ν k).toReal :=
            Summable.tsum_le_tsum hle1 hmean h1
          _ = 1 := hsum1
      linarith
    obtain ⟨k₀, hk₀2, hpk₀⟩ := hex_k
    have hstrict : offspringPGF ν q < q := by
      unfold offspringPGF
      have hle_all : ∀ k : ℕ, (ν k).toReal * q ^ k ≤ (ν k).toReal * q := by
        intro k
        rcases k with _ | k
        · simp [← hp0]
        · exact mul_le_mul_of_nonneg_left (a := (ν (k + 1)).toReal)
            (pow_le_of_le_one hq_pos.le hq_lt1.le (Nat.succ_ne_zero k)) ENNReal.toReal_nonneg
      have hlt_k₀ : (ν k₀).toReal * q ^ k₀ < (ν k₀).toReal * q := by
        apply mul_lt_mul_of_pos_left _ hpk₀
        exact (pow_lt_pow_right_of_lt_one₀ hq_pos hq_lt1 (by omega : 1 < k₀)).trans_eq (pow_one q)
      calc
        ∑' k : ℕ, (ν k).toReal * q ^ k < ∑' k : ℕ, (ν k).toReal * q :=
          Summable.tsum_lt_tsum hle_all hlt_k₀ hsum_q (h1.mul_right q)
        _ = (∑' k : ℕ, (ν k).toReal) * q := tsum_mul_right
        _ = q := by rw [hsum1, one_mul]
    linarith
  · have hneg_lt1 : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), ψ q < 0 := by
      rw [eventually_nhdsWithin_iff] at hneg_near1 ⊢
      filter_upwards [hneg_near1, Ioi_mem_nhds zero_lt_one] with q hq hq0 hx1
      have hx1' : q < 1 := Set.mem_Iio.mp hx1
      exact hq ⟨⟨hq0.le, hx1'.le⟩, ne_of_lt hx1'⟩
    have hmeet1 : ((Set.Ioo (0 : ℝ) 1) ∩ {q | ψ q < 0}).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) hneg_lt1)
    obtain ⟨q₁, hq₁_mem, hψq₁⟩ := hmeet1
    dsimp only [Set.mem_ofPred_eq] at hψq₁
    have hivt : ∃ q ∈ Set.Icc 0 q₁, ψ q = 0 :=
      intermediate_value_Icc' hq₁_mem.1.le (hcont.mono (Set.Icc_subset_Icc_right hq₁_mem.2.le))
        ⟨hψq₁.le, by rw [hψ0]; exact hp0.le⟩
    obtain ⟨q, hq_mem, hψq⟩ := hivt
    have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := ⟨hq_mem.1, lt_of_le_of_lt hq_mem.2 hq₁_mem.2⟩
    refine ⟨q, ⟨hq_ico, by dsimp [ψ] at hψq; linarith⟩, ?_⟩
    intro q' ⟨hq'_ico, hq'_eq⟩
    have hψq' : ψ q' = 0 := by dsimp [ψ]; linarith
    by_contra hne
    let a := min q q'
    let b := max q q'
    have hab : a < b := min_lt_max.mpr (Ne.symm hne)
    have ha_nonneg : 0 ≤ a := le_min hq_ico.1 hq'_ico.1
    have hb_lt1 : b < 1 := max_lt hq_ico.2 hq'_ico.2
    have hψa : ψ a = 0 := by
      rcases le_total q q' with hle | hle
      · simp [a, min_eq_left hle, hψq]
      · simp [a, min_eq_right hle, hψq']
    have hψb : ψ b = 0 := by
      rcases le_total q q' with hle | hle
      · simp [b, max_eq_right hle, hψq']
      · simp [b, max_eq_left hle, hψq]
    have hmeet2 : ((Set.Ioo b 1) ∩ {x | ψ x < 0}).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT hb_lt1) hneg_lt1)
    obtain ⟨q₂, hq₂_mem, hψq₂⟩ := hmeet2
    dsimp only [Set.mem_ofPred_eq] at hψq₂
    have haq₂_pos : 0 < q₂ - a := by linarith [hq₂_mem.1]
    let t : ℝ := (q₂ - b) / (q₂ - a)
    let s : ℝ := (b - a) / (q₂ - a)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hq₂_mem.1) haq₂_pos
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hab) haq₂_pos
    have hts : t + s = 1 := by
      dsimp [t, s]; field_simp [haq₂_pos.ne']; ring
    have hcomb : t * a + s * q₂ = b := by
      dsimp [t, s]; field_simp [haq₂_pos.ne']; ring
    have hconv_step := hψ_conv.2 ⟨ha_nonneg, (hab.trans hb_lt1).le⟩
      ⟨ha_nonneg.trans (hab.trans hq₂_mem.1).le, hq₂_mem.2.le⟩ ht_pos.le hs_pos.le hts
    simp only [smul_eq_mul, hcomb, hψa, hψb, mul_zero, zero_add] at hconv_step
    have hneg : s * ψ q₂ < 0 := mul_neg_of_pos_of_neg hs_pos hψq₂
    linarith

/-- Existence and uniqueness of the deterministic final epidemic size `r_∞ ∈ (0, 1)` solving
`r_∞ = 1 - exp(-R₀ r_∞)` whenever `R₀ > 1` (`\eqref{finalsize}`). -/
theorem existsUnique_finalSize {R₀ : ℝ} (hR : 1 < R₀) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ r = 1 - Real.exp (-R₀ * r) := by
  let φ : ℝ → ℝ := fun r ↦ 1 - Real.exp (-R₀ * r) - r
  have hcont : Continuous φ := by fun_prop
  have h0 : φ 0 = 0 := by simp [φ]
  have h1 : φ 1 < 0 := by
    have : 0 < Real.exp (-R₀ * 1) := Real.exp_pos _
    dsimp [φ]; linarith
  have hderiv : ∀ r : ℝ, HasDerivAt φ (R₀ * Real.exp (-R₀ * r) - 1) r := by
    intro r
    have hd1 : HasDerivAt (fun u : ℝ ↦ -R₀ * u) (-R₀) r := by
      simpa using (hasDerivAt_id r).const_mul (-R₀)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-R₀ * u)) (Real.exp (-R₀ * r) * (-R₀)) r :=
      hd1.exp
    have hd3 := (hd2.const_sub 1).sub (hasDerivAt_id r)
    exact hd3.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl) |>.congr_deriv (by ring)
  have hpos_near_zero : ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < φ r₀ := by
    have hd0 : HasDerivAt φ (R₀ - 1) 0 := by simpa using hderiv 0
    have hlim : Tendsto (slope φ 0) (𝓝[≠] 0) (𝓝 (R₀ - 1)) := by
      simpa using hd0.tendsto_slope
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] 0, 0 < slope φ 0 r :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    have hmeet : (Set.Ioo (0 : ℝ) 1 ∩ {r | 0 < slope φ 0 r}).Nonempty := by
      have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      have hev_gt : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < slope φ 0 r :=
        nhdsWithin_mono 0 (fun _ h ↦ ne_of_gt h) hev
      exact Filter.nonempty_of_mem (Filter.inter_mem hnhds hev_gt)
    obtain ⟨r₀, hr₀, hq⟩ := hmeet
    simp only [Set.mem_ofPred_eq, slope_def_field, h0, sub_zero] at hq
    rw [div_pos_iff_of_pos_right hr₀.1] at hq
    exact ⟨r₀, hr₀, hq⟩
  obtain ⟨r₀, hr₀, hφr₀⟩ := hpos_near_zero
  have hivt : ∃ r ∈ Set.Icc r₀ 1, φ r = 0 :=
    intermediate_value_Icc' hr₀.2.le hcont.continuousOn ⟨h1.le, hφr₀.le⟩
  obtain ⟨r, hr_mem, hφr⟩ := hivt
  have hr_ioo : r ∈ Set.Ioo 0 1 := by
    refine ⟨lt_of_lt_of_le hr₀.1 hr_mem.1, lt_of_le_of_ne hr_mem.2 ?_⟩
    rintro rfl; linarith
  refine ⟨r, ⟨hr_ioo, by dsimp [φ] at hφr; linarith⟩, ?_⟩
  intro r' ⟨hr'_ioo, hr'_eq⟩
  have hφr' : φ r' = 0 := by dsimp [φ]; linarith
  by_contra hne
  have hanti : StrictAntiOn (fun u : ℝ ↦ R₀ * Real.exp (-R₀ * u) - 1) Set.univ := by
    intro a _ b _ hab
    have hlt : -R₀ * b < -R₀ * a := by nlinarith
    have hexp : Real.exp (-R₀ * b) < Real.exp (-R₀ * a) := Real.exp_lt_exp.mpr hlt
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c₁, hc₁, hdc₁⟩ :=
      exists_hasDerivAt_eq_slope φ (fun u ↦ R₀ * Real.exp (-R₀ * u) - 1) hr'_ioo.1
        hcont.continuousOn (fun u _ ↦ hderiv u)
    obtain ⟨c₂, hc₂, hdc₂⟩ :=
      exists_hasDerivAt_eq_slope φ (fun u ↦ R₀ * Real.exp (-R₀ * u) - 1) hlt
        hcont.continuousOn (fun u _ ↦ hderiv u)
    rw [h0, hφr', sub_zero, zero_div] at hdc₁
    rw [hφr, hφr', sub_self, zero_div] at hdc₂
    have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hlt_d := hanti (Set.mem_univ c₁) (Set.mem_univ c₂) hc12
    linarith
  · obtain ⟨c₁, hc₁, hdc₁⟩ :=
      exists_hasDerivAt_eq_slope φ (fun u ↦ R₀ * Real.exp (-R₀ * u) - 1) hr_ioo.1
        hcont.continuousOn (fun u _ ↦ hderiv u)
    obtain ⟨c₂, hc₂, hdc₂⟩ :=
      exists_hasDerivAt_eq_slope φ (fun u ↦ R₀ * Real.exp (-R₀ * u) - 1) hgt
        hcont.continuousOn (fun u _ ↦ hderiv u)
    rw [h0, hφr, sub_zero, zero_div] at hdc₁
    rw [hφr', hφr, sub_self, zero_div] at hdc₂
    have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hlt_d := hanti (Set.mem_univ c₁) (Set.mem_univ c₂) hc12
    linarith

end Papers.arxiv_2212_04545
