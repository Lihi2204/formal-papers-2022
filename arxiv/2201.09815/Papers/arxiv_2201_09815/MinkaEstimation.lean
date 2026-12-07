module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Analytic Mutual Information in
   Bayesian Neural Networks", arXiv:2201.09815 (v1), https://arxiv.org/abs/2201.09815. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09815.DirichletMoments

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Minka Maximum-Likelihood Parameter Estimation for Dirichlet Distributions

This module formalizes Section 5 (, "Parameter Estimation in Dirichlet
Distribution") of Jae Oh Woo, *Analytic Mutual Information in Bayesian Neural Networks*
(`arXiv:2201.09815v3`).

Given Monte-Carlo probability vectors `p_1, ..., p_M` on the standard simplex `StdSimplex ℝ≥0 ι`,
Minka's fixed-point algorithm maximizes the Dirichlet log-likelihood by iteratively inverting the
digamma function `Ψ` via an asymptotic piecewise approximation, initialized by matching the first
and second empirical marginal moments.

## Main definitions

* `Papers.arxiv_2201_09815.sampleMean` and `Papers.arxiv_2201_09815.sampleSecondMoment`:
  empirical first and second marginal moments `(1 / M) ∑ m, p_{m,k}` and
  `(1 / M) ∑ m, p_{m,k} ^ 2`.
* `Papers.arxiv_2201_09815.dirichletLogLikelihood`: sample-averaged Dirichlet log-likelihood
  `log Γ(∑ k, α_k) - ∑ k, log Γ(α_k) + ∑ k, (α_k - 1) log m_k`.
* `Papers.arxiv_2201_09815.minkaDigammaInvApprox`: Minka's asymptotic piecewise approximation
  to `Ψ⁻¹(y)` using `exp(y) + 1/2` for `y ≥ -2.22` and `-1 / (y + γ)` for `y < -2.22`.
* `Papers.arxiv_2201_09815.minkaFixedPointStep` and
  `Papers.arxiv_2201_09815.minkaFixedPointIter`: single step and `n`-step iterate of Minka's
  fixed-point update `α_k^{new} = Ψ⁻¹(Ψ(∑ j, α_j^{old}) + log m_k)`.
* `Papers.arxiv_2201_09815.minkaMomentInit` and
  `Papers.arxiv_2201_09815.minkaMomentInitGuarded`: method-of-moments initializer
  `α_k^{initial} = (m_{1,k}^2 - m_{1,k} m_{2,k}) / (m_{2,k} - m_{1,k}^2)` and its zero-guarded
  degenerate variant.

## Main results

* `Papers.arxiv_2201_09815.sampleMean_nonneg`, `Papers.arxiv_2201_09815.sum_sampleMean_eq_one`,
  and `Papers.arxiv_2201_09815.sampleMean_sq_le_sampleSecondMoment`: basic simplex sample-moment
  properties and empirical variance nonnegativity.
* `Papers.arxiv_2201_09815.hasDerivAt_dirichletLogLikelihood_coord` and
  `Papers.arxiv_2201_09815.dirichletLogLikelihood_deriv_eq_zero_iff`: partial derivative of the
  Dirichlet log-likelihood and equivalence of gradient stationarity with Equation (15).
* `Papers.arxiv_2201_09815.minkaDigammaInvApprox_eq_eulerMascheroni` and
  `Papers.arxiv_2201_09815.minkaDigammaInvApprox_pos`: Euler-Mascheroni rewriting and strict
  positivity of Minka's approximate inverse digamma function.
* `Papers.arxiv_2201_09815.minkaFixedPointStep_pos` and
  `Papers.arxiv_2201_09815.minkaFixedPointIter_pos`: positivity of every Minka fixed-point
  iterate.
* `Papers.arxiv_2201_09815.minkaMomentInit_pos`: positivity of the method-of-moments initial
  concentration parameter on non-degenerate simplex moments `0 < m_{1,k}^2 < m_{2,k} < m_{1,k}`.

## Source correspondence

* Section 5, Subsection 5.1 ("Minka's Fixed Point Iteration"), and
  Equation (15) of `main.tex`
  (`arXiv:2201.09815v3`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Real Set
open scoped NNReal

namespace Papers.arxiv_2201_09815

section SampleMoments

variable {ι : Type*} {M : ℕ}

/-- Empirical sample mean `(1 / M) ∑_{m=1}^M p_{m,k}` of the `k`-th class probability across `M`
simplex Monte-Carlo samples `p : Fin M → StdSimplex ℝ≥0 ι` (guarded to `0` at `M = 0`). -/
def sampleMean (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ((p m).weights k : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    sampleMean p k = (1 / (M : ℝ)) * ∑ m : Fin M, ((p m).weights k : ℝ) := by
  unfold sampleMean; rfl

/-- Sample mean of simplex weights is nonnegative. -/
theorem sampleMean_nonneg (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    0 ≤ sampleMean p k := by
  rw [sampleMean_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
  exact NNReal.coe_nonneg _

/-- For `0 < M`, the sample mean vector sums to `1` across all classes `k : ι`. -/
theorem sum_sampleMean_eq_one [Fintype ι] (hM : 0 < M) (p : Fin M → StdSimplex ℝ≥0 ι) :
    ∑ k : ι, sampleMean p k = 1 := by
  simp_rw [sampleMean_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hrow : ∀ m : Fin M, ∑ k : ι, ((p m).weights k : ℝ) = 1 := by
    intro m
    have h1 : ∑ k : ι, (p m).weights k = 1 := by
      have h0 := (p m).total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h0
    exact_mod_cast h1
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  exact one_div_mul_cancel hMne

/-- Empirical second marginal moment `(1 / M) ∑_{m=1}^M p_{m,k}^2` of the `k`-th class
probability across `M` simplex Monte-Carlo samples (guarded to `0` at `M = 0`). -/
def sampleSecondMoment (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ((p m).weights k : ℝ) ^ 2

/-- Definitional unfolding of `sampleSecondMoment`. -/
theorem sampleSecondMoment_def (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    sampleSecondMoment p k = (1 / (M : ℝ)) * ∑ m : Fin M, ((p m).weights k : ℝ) ^ 2 := by
  unfold sampleSecondMoment; rfl

/-- Empirical second marginal moment is nonnegative. -/
theorem sampleSecondMoment_nonneg (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    0 ≤ sampleSecondMoment p k := by
  rw [sampleSecondMoment_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
  positivity

/-- On the standard simplex, the sample second marginal moment is bounded above by the sample
mean (`𝔼[p_k^2] ≤ 𝔼[p_k]`). -/
theorem sampleSecondMoment_le_sampleMean [Finite ι] (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    sampleSecondMoment p k ≤ sampleMean p k := by
  let _ := Fintype.ofFinite ι
  rw [sampleSecondMoment_def, sampleMean_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  have h0 : 0 ≤ ((p m).weights k : ℝ) := NNReal.coe_nonneg _
  have h1 : ((p m).weights k : ℝ) ≤ 1 := by
    have hle : ((p m).weights k : ℝ) ≤ ∑ j : ι, ((p m).weights j : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ k)
    have hsum : ∑ j : ι, ((p m).weights j : ℝ) = 1 := by
      have ht : ∑ j : ι, (p m).weights j = 1 := by
        have h0' := (p m).total
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h0'
      exact_mod_cast ht
    linarith
  nlinarith

/-- Empirical variance nonnegativity (Cauchy–Schwarz inequality): for `0 < M`,
`(sampleMean p k) ^ 2 ≤ sampleSecondMoment p k`. -/
theorem sampleMean_sq_le_sampleSecondMoment (hM : 0 < M) (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    (sampleMean p k) ^ 2 ≤ sampleSecondMoment p k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set μ : ℝ := sampleMean p k
  have hsum_x : ∑ m : Fin M, ((p m).weights k : ℝ) = (M : ℝ) * μ := by
    simp only [μ, sampleMean_def]
    rw [← mul_assoc, mul_one_div_cancel hMne, one_mul]
  have hvar_nonneg : 0 ≤ ∑ m : Fin M, (((p m).weights k : ℝ) - μ) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hexpand :
      (∑ m : Fin M, (((p m).weights k : ℝ) - μ) ^ 2) =
        (∑ m : Fin M, ((p m).weights k : ℝ) ^ 2) - (M : ℝ) * μ ^ 2 := by
    have hterm : ∀ m : Fin M,
        (((p m).weights k : ℝ) - μ) ^ 2 =
          ((p m).weights k : ℝ) ^ 2 - 2 * μ * ((p m).weights k : ℝ) + μ ^ 2 := fun m ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_x]
    ring
  have hle : (M : ℝ) * μ ^ 2 ≤ ∑ m : Fin M, ((p m).weights k : ℝ) ^ 2 := by linarith
  rw [sampleSecondMoment_def]
  calc
    μ ^ 2 = (1 / (M : ℝ)) * ((M : ℝ) * μ ^ 2) := by
      rw [← mul_assoc, one_div_mul_cancel hMne, one_mul]
    _ ≤ (1 / (M : ℝ)) * ∑ m : Fin M, ((p m).weights k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)

end SampleMoments

section LogLikelihoodStationarity

variable {ι : Type*} [Fintype ι]

/-- Sample-averaged Dirichlet log-likelihood function
`ℓ(a; m) = log Γ(∑ k, a k) - ∑ k, log Γ(a k) + ∑ k, (a k - 1) log(m k)`. -/
def dirichletLogLikelihood (m a : ι → ℝ) : ℝ :=
  Real.log (Real.Gamma (∑ k, a k)) - (∑ k, Real.log (Real.Gamma (a k))) +
    ∑ k, (a k - 1) * Real.log (m k)

/-- Definitional unfolding of `dirichletLogLikelihood`. -/
theorem dirichletLogLikelihood_def (m a : ι → ℝ) :
    dirichletLogLikelihood m a =
      Real.log (Real.Gamma (∑ k, a k)) - (∑ k, Real.log (Real.Gamma (a k))) +
        ∑ k, (a k - 1) * Real.log (m k) := by
  unfold dirichletLogLikelihood; rfl

/-- Partial derivative of `t ↦ dirichletLogLikelihood m (Function.update a k t)` with respect to
coordinate `k` at `t = a k` equals `Ψ(∑ j, a j) - Ψ(a k) + log(m k)` whenever `0 < a j` for all
`j`. -/
theorem hasDerivAt_dirichletLogLikelihood_coord [DecidableEq ι]
    (m : ι → ℝ) {a : ι → ℝ} (ha : ∀ j, 0 < a j) (k : ι) :
    HasDerivAt (fun t ↦ dirichletLogLikelihood m (Function.update a k t))
      (Real.digamma (∑ j, a j) - Real.digamma (a k) + Real.log (m k)) (a k) := by
  have hsum_pos : 0 < ∑ j : ι, a j :=
    Finset.sum_pos (fun j _ ↦ ha j) ⟨k, Finset.mem_univ k⟩
  have hsum_ne_neg_nat : ∀ n : ℕ, ∑ j : ι, a j ≠ -(n : ℝ) := by
    intro n heq
    have hnonpos : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    linarith
  have hk_ne_neg_nat : ∀ n : ℕ, a k ≠ -(n : ℝ) := by
    intro n heq
    have hnonpos : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    linarith [ha k]
  have h1 : HasDerivAt (fun t ↦ Real.log (Real.Gamma (∑ j, Function.update a k t j)))
      (Real.digamma (∑ j, a j)) (a k) := by
    have hsum_eq : ∀ t : ℝ, (∑ j : ι, Function.update a k t j) =
        (∑ j ∈ Finset.univ.erase k, a j) + t := by
      intro t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, add_comm]
      refine congrArg (· + t) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hlin : HasDerivAt (fun t ↦ (∑ j ∈ Finset.univ.erase k, a j) + t) 1 (a k) := by
      simpa using (hasDerivAt_id (a k)).const_add (∑ j ∈ Finset.univ.erase k, a j)
    have hbase : (∑ j ∈ Finset.univ.erase k, a j) + a k = ∑ j : ι, a j := by
      rw [add_comm, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hgamma : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (∑ j, a j))
        ((∑ j ∈ Finset.univ.erase k, a j) + a k) := by
      rw [hbase]
      exact Real.hasDerivAt_log_Gamma hsum_ne_neg_nat
    have hcomp := hgamma.comp (a k) hlin
    rw [mul_one] at hcomp
    have hfun : (fun t ↦ Real.log (Real.Gamma (∑ j, Function.update a k t j))) =
        (Real.log ∘ Real.Gamma) ∘ fun t ↦ (∑ j ∈ Finset.univ.erase k, a j) + t := by
      ext t
      simp only [Function.comp_apply, hsum_eq]
    rwa [← hfun] at hcomp
  have h2 : HasDerivAt (fun t ↦ ∑ j : ι, Real.log (Real.Gamma (Function.update a k t j)))
      (Real.digamma (a k)) (a k) := by
    have hsum_eq : (fun t ↦ ∑ j : ι, Real.log (Real.Gamma (Function.update a k t j))) =
        fun t ↦ Real.log (Real.Gamma t) +
          ∑ j ∈ Finset.univ.erase k, Real.log (Real.Gamma (a j)) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      refine congrArg (Real.log (Real.Gamma t) + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum_eq]
    have hg : HasDerivAt (fun t ↦ Real.log (Real.Gamma t)) (Real.digamma (a k)) (a k) :=
      Real.hasDerivAt_log_Gamma hk_ne_neg_nat
    simpa using hg.add_const (∑ j ∈ Finset.univ.erase k, Real.log (Real.Gamma (a j)))
  have h3 : HasDerivAt (fun t ↦ ∑ j : ι, (Function.update a k t j - 1) * Real.log (m j))
      (Real.log (m k)) (a k) := by
    have hsum_eq : (fun t ↦ ∑ j : ι, (Function.update a k t j - 1) * Real.log (m j)) =
        fun t ↦ (t - 1) * Real.log (m k) +
          ∑ j ∈ Finset.univ.erase k, (a j - 1) * Real.log (m j) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      refine congrArg (((t - 1) * Real.log (m k)) + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum_eq]
    have hlin : HasDerivAt (fun t ↦ (t - 1) * Real.log (m k)) (Real.log (m k)) (a k) := by
      simpa using ((hasDerivAt_id (a k)).sub_const 1).mul_const (Real.log (m k))
    simpa using hlin.add_const (∑ j ∈ Finset.univ.erase k, (a j - 1) * Real.log (m j))
  have hcomb := (h1.sub h2).add h3
  have hgoal : (fun t ↦ dirichletLogLikelihood m (Function.update a k t)) =
      (((fun t ↦ Real.log (Real.Gamma (∑ j, Function.update a k t j))) -
        fun t ↦ ∑ j, Real.log (Real.Gamma (Function.update a k t j))) +
        fun t ↦ ∑ j, (Function.update a k t j - 1) * Real.log (m j)) := by
    ext t
    exact dirichletLogLikelihood_def m (Function.update a k t)
  rwa [hgoal]

/-- Gradient stationarity of the Dirichlet log-likelihood holds in coordinate `k` if and only if
Minka's fixed-point relation `Ψ(a k) = Ψ(∑ j, a j) + log(m k)` holds (Equation (15),
). -/
theorem dirichletLogLikelihood_deriv_eq_zero_iff (m a : ι → ℝ) (k : ι) :
    Real.digamma (∑ j, a j) - Real.digamma (a k) + Real.log (m k) = 0 ↔
      Real.digamma (a k) = Real.digamma (∑ j, a j) + Real.log (m k) := by
  constructor <;> intro h <;> linarith

end LogLikelihoodStationarity

section MinkaIteration

/-- Minka's asymptotic piecewise approximation to the inverse digamma function `Ψ⁻¹(y)`:
`exp(y) + 1/2` for `-2.22 ≤ y`, and `-1 / (y + (-Ψ(1)))` for `y < -2.22`. -/
def minkaDigammaInvApprox (y : ℝ) : ℝ :=
  if -2.22 ≤ y then Real.exp y + 1 / 2 else -1 / (y + (-Real.digamma 1))

/-- Definitional unfolding of `minkaDigammaInvApprox`. -/
theorem minkaDigammaInvApprox_def (y : ℝ) :
    minkaDigammaInvApprox y =
      if -2.22 ≤ y then Real.exp y + 1 / 2 else -1 / (y + (-Real.digamma 1)) := by
  unfold minkaDigammaInvApprox; rfl

/-- Since `-Ψ(1) = γ` (`Real.digamma_one`), Minka's approximate inverse digamma function uses
`y + Real.eulerMascheroniConstant` in the denominator of its negative branch. -/
theorem minkaDigammaInvApprox_eq_eulerMascheroni (y : ℝ) :
    minkaDigammaInvApprox y =
      if -2.22 ≤ y then Real.exp y + 1 / 2 else -1 / (y + Real.eulerMascheroniConstant) := by
  rw [minkaDigammaInvApprox_def, Real.digamma_one, neg_neg]

/-- Minka's approximate inverse digamma function is strictly positive for every `y : ℝ`. -/
theorem minkaDigammaInvApprox_pos (y : ℝ) : 0 < minkaDigammaInvApprox y := by
  rw [minkaDigammaInvApprox_eq_eulerMascheroni]
  split_ifs with hy
  · have hexp : 0 < Real.exp y := Real.exp_pos y
    linarith
  · push Not at hy
    have hgamma : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hden : y + Real.eulerMascheroniConstant < 0 := by linarith
    exact div_pos_of_neg_of_neg (by norm_num) hden

variable {ι : Type*} [Fintype ι]

/-- Single coordinate update of Minka's fixed-point iteration:
`α_k^{new} = Ψ⁻¹_approx(Ψ(∑ j, α_j^{old}) + log m_k)`. -/
def minkaFixedPointStep (m a : ι → ℝ) (k : ι) : ℝ :=
  minkaDigammaInvApprox (Real.digamma (∑ j, a j) + Real.log (m k))

/-- Definitional unfolding of `minkaFixedPointStep`. -/
theorem minkaFixedPointStep_def (m a : ι → ℝ) (k : ι) :
    minkaFixedPointStep m a k =
      minkaDigammaInvApprox (Real.digamma (∑ j, a j) + Real.log (m k)) := by
  unfold minkaFixedPointStep; rfl

/-- Every coordinate produced by a Minka fixed-point step is strictly positive. -/
theorem minkaFixedPointStep_pos (m a : ι → ℝ) (k : ι) :
    0 < minkaFixedPointStep m a k :=
  minkaDigammaInvApprox_pos _

/-- `n`-step iterate of Minka's fixed-point iteration starting from `a₀ : ι → ℝ`. -/
def minkaFixedPointIter (m a₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => a₀
  | n + 1 => minkaFixedPointStep m (minkaFixedPointIter m a₀ n)

/-- Zeroth iterate of `minkaFixedPointIter` is the initial vector `a₀`. -/
@[simp]
theorem minkaFixedPointIter_zero (m a₀ : ι → ℝ) :
    minkaFixedPointIter m a₀ 0 = a₀ := by
  unfold minkaFixedPointIter; rfl

/-- Successor step of `minkaFixedPointIter`. -/
@[simp]
theorem minkaFixedPointIter_succ (m a₀ : ι → ℝ) (n : ℕ) :
    minkaFixedPointIter m a₀ (n + 1) = minkaFixedPointStep m (minkaFixedPointIter m a₀ n) := by
  rw [minkaFixedPointIter]

/-- After any positive number of Minka fixed-point iterations, all concentration parameters are
strictly positive. -/
theorem minkaFixedPointIter_pos (m a₀ : ι → ℝ) (n : ℕ) (k : ι) :
    0 < minkaFixedPointIter m a₀ (n + 1) k := by
  rw [minkaFixedPointIter_succ]
  exact minkaFixedPointStep_pos m (minkaFixedPointIter m a₀ n) k

end MinkaIteration

section MomentInitialization

variable {ι : Type*}

/-- Minka's method-of-moments initial concentration parameter
`α_k^{initial} = (m_{1,k}^2 - m_{1,k} m_{2,k}) / (m_{2,k} - m_{1,k}^2)` from the marginal first
and second moments `m₁` and `m₂`. -/
def minkaMomentInit (m₁ m₂ : ι → ℝ) (k : ι) : ℝ :=
  (m₁ k ^ 2 - m₁ k * m₂ k) / (m₂ k - m₁ k ^ 2)

/-- Definitional unfolding of `minkaMomentInit`. -/
theorem minkaMomentInit_def (m₁ m₂ : ι → ℝ) (k : ι) :
    minkaMomentInit m₁ m₂ k = (m₁ k ^ 2 - m₁ k * m₂ k) / (m₂ k - m₁ k ^ 2) := by
  unfold minkaMomentInit; rfl

/-- Degenerate-guarded method-of-moments initialization setting `α_k = 0` when the marginal mean
or empirical variance vanishes (`¬ (0 < m₁ k ∧ m₁ k ^ 2 < m₂ k)`). -/
def minkaMomentInitGuarded (m₁ m₂ : ι → ℝ) (k : ι) : ℝ :=
  if 0 < m₁ k ∧ m₁ k ^ 2 < m₂ k then minkaMomentInit m₁ m₂ k else 0

/-- Definitional unfolding of `minkaMomentInitGuarded`. -/
theorem minkaMomentInitGuarded_def (m₁ m₂ : ι → ℝ) (k : ι) :
    minkaMomentInitGuarded m₁ m₂ k =
      if 0 < m₁ k ∧ m₁ k ^ 2 < m₂ k then minkaMomentInit m₁ m₂ k else 0 := by
  unfold minkaMomentInitGuarded; rfl

/-- On non-degenerate marginal moments satisfying `0 < m₁ k`, `m₁ k ^ 2 < m₂ k` (positive
variance), and `m₂ k < m₁ k` (simplex support), Minka's method-of-moments initial concentration
parameter is strictly positive. -/
theorem minkaMomentInit_pos {m₁ m₂ : ι → ℝ} {k : ι}
    (hm₁ : 0 < m₁ k) (hvar : m₁ k ^ 2 < m₂ k) (hlt : m₂ k < m₁ k) :
    0 < minkaMomentInit m₁ m₂ k := by
  rw [minkaMomentInit_def]
  have hnum : 0 < m₁ k ^ 2 - m₁ k * m₂ k := by
    have hfac : m₁ k ^ 2 - m₁ k * m₂ k = m₁ k * (m₁ k - m₂ k) := by ring
    rw [hfac]
    exact mul_pos hm₁ (sub_pos.mpr hlt)
  have hden : 0 < m₂ k - m₁ k ^ 2 := sub_pos.mpr hvar
  exact div_pos hnum hden

/-- On simplex Monte-Carlo samples `p : Fin M → StdSimplex ℝ≥0 ι`, the degenerate-guarded
method-of-moments initializer is always nonnegative. -/
theorem minkaMomentInitGuarded_sample_nonneg [Finite ι] {M : ℕ}
    (p : Fin M → StdSimplex ℝ≥0 ι) (k : ι) :
    0 ≤ minkaMomentInitGuarded (sampleMean p) (sampleSecondMoment p) k := by
  rw [minkaMomentInitGuarded_def]
  split_ifs with h
  · rcases h with ⟨hm₁, hvar⟩
    have hle : sampleSecondMoment p k ≤ sampleMean p k := sampleSecondMoment_le_sampleMean p k
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (minkaMomentInit_pos hm₁ hvar hlt).le
    · rw [minkaMomentInit_def, heq, sq, sub_self, zero_div]
  · exact le_rfl

end MomentInitialization

end Papers.arxiv_2201_09815
