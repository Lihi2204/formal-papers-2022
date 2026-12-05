module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Demongeot, Quentin Griette, Yvon
   Maday, Pierre Magal, "A Kermack-McKendrick model with age of infection starting from a single
   or multiple cohorts of infected patients", arXiv:2205.15634,
   https://arxiv.org/abs/2205.15634, DOI: https://doi.org/10.1098/rspa.2022.0381. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Day-by-Day Discrete Kermack–McKendrick Model and Daily Reproduction Inversion

This module formalizes the discrete-time day-by-day Kermack–McKendrick epidemic model with age of
infection, its single-cohort specialization, and the discrete Volterra inversion formula for
reconstructing daily basic reproduction numbers $R_0(a)$ from daily new infection counts $N(t)$,
following Section 1 (discrete day-by-day model) and Section 6 of Demongeot, Griette, Maday, and
Magal (`arXiv:2205.15634v2`).

Calendar days are indexed by integers $t, t_0 \in \mathbb{Z}$ ($t \ge t_0$) and discrete infection
ages are indexed by natural numbers $d, a \in \mathbb{N}$. Finite sums over `Finset.Ico t₀ t` and
`Finset.Icc 1 n` realize the source paper's empty-sum convention $\sum_{d = k}^m = 0$ whenever
$m < k$.

## Main declarations

- `discreteSusceptible`: susceptible population
  $S(t) = S_0 - \sum_{d = t_0}^{t - 1} N(d)$ on day $t$, together with initial-day, pre-outbreak,
  and one-day step identities (`discreteSusceptible_self`, `discreteSusceptible_of_le`,
  `discreteSusceptible_add_one`).
- `discreteKernel`: discrete infectivity-survival kernel
  $\Gamma(d) = \beta(d) e^{-\nu d}$, together with nonnegativity and unit-upper-bound lemmas
  (`discreteKernel_nonneg`, `discreteKernel_le_one`).
- `discreteInitialLoad`: initial-cohort force-of-infection series in `(6.2)`,
  together with the unconditional index-shift factorization `discreteInitialLoad_eq_tsum_shift`,
  summability and nonnegativity (`summable_discreteInitialLoad_term`,
  `discreteInitialLoad_nonneg`), and single-cohort collapse (`discreteInitialLoad_singleCohort`).
- `IsDiscreteEpidemicSolution`,
  `IsDiscreteSingleCohortNonlinear`, and
  `isDiscreteEpidemicSolution_iff_singleCohort`: full multi-cohort nonlinear
  day-by-day Volterra equation `(6.2)`, single-cohort nonlinear equation `(6.3)`, and their
  equivalence when $I_0(k) = 0$ for $k \ge 1$.
- `discreteEpidemicFlow`,
  `isDiscreteEpidemicSolution_discreteEpidemicFlow`, and
  `IsDiscreteEpidemicSolution.eqOn_Ici`: explicit recursive forward flow and
  global existence and uniqueness on $\{t \in \mathbb{Z} \mid t \ge t_0\}$.
- `IsDiscreteSingleCohortLinear`,
  `IsDiscreteReproductionSolution`, and
  `isDiscreteSingleCohortLinear_iff_isDiscreteReproductionSolution`: single-cohort
  linear discrete Volterra equation `(1.6)`/`(6.4)`, daily reproduction equation `(1.7)`/`(6.5)`,
  their exact equivalence for $I_0 \ne 0$, and explicit early-day unrolling on days
  $t_0, t_0 + 1, t_0 + 2, t_0 + 3$ both in general and under $R_0(0) = 0$.
- `discreteReconstructedR0` and
  `existsUnique_isDiscreteReproductionSolution`: explicit strong-recursive
  solver for $R_0(a)$ from daily incidence data, unique solvability whenever $I_0 \ne 0$ and
  $I_0 + N(t_0) \ne 0$, the simplified $N(t_0) = 0$ formula
  `discreteReconstructedR0_eq_of_eval_self_eq_zero`, and exact day-2 negativity characterizations
  and witnesses under underestimation of the initial cohort size $I_0$.

## Source correspondence

- Equation `\label{1.6}` and `\label{6.4}` (single-cohort linear discrete Volterra equation):
  `IsDiscreteSingleCohortLinear`,
  `discreteSingleCohortLinearFlow`,
  `isDiscreteSingleCohortLinear_discreteSingleCohortLinearFlow`,
  `IsDiscreteSingleCohortLinear.eqOn_Ici`.
- Early-day unrolling of `\label{1.6}` (general $R_0(0)$ and $R_0(0) = 0$):
  `IsDiscreteSingleCohortLinear.eval_self`,
  `IsDiscreteSingleCohortLinear.eval_add_one`,
  `IsDiscreteSingleCohortLinear.eval_add_two`,
  `IsDiscreteSingleCohortLinear.eval_add_three`,
  `IsDiscreteSingleCohortLinear.eval_self_of_zero`,
  `IsDiscreteSingleCohortLinear.eval_add_one_of_zero`,
  `IsDiscreteSingleCohortLinear.eval_add_two_of_zero`,
  `IsDiscreteSingleCohortLinear.eval_add_three_of_zero`.
- Equation `\label{1.7}` and `\label{6.5}` (daily basic reproduction number inversion):
  `IsDiscreteReproductionSolution`,
  `isDiscreteSingleCohortLinear_iff_isDiscreteReproductionSolution`,
  `discreteReconstructedR0`,
  `existsUnique_isDiscreteReproductionSolution`,
  `discreteReconstructedR0_eq_of_eval_self_eq_zero`.
- Section `\label{Section6}`, Equation `\label{6.1}` (discrete susceptible balance):
  `discreteSusceptible`,
  `discreteSusceptible_self`,
  `discreteSusceptible_of_le`,
  `discreteSusceptible_add_one`.
- Section `\label{Section6}`, Equation `\label{6.2}` (multi-cohort nonlinear discrete Volterra
  model): `discreteKernel`, `discreteInitialLoad`,
  `discreteInitialLoad_eq_tsum_shift`,
  `IsDiscreteEpidemicSolution`,
  `discreteEpidemicFlow`,
  `isDiscreteEpidemicSolution_discreteEpidemicFlow`,
  `IsDiscreteEpidemicSolution.eqOn_Ici`.
- Section `\label{Section6}`, Equation `\label{6.3}` (single-cohort nonlinear discrete Volterra
  model): `IsDiscreteSingleCohortNonlinear`,
  `isDiscreteEpidemicSolution_iff_singleCohort`.
- Section `\label{Section7}` and Section `\label{Section9}` (negativity of
  reconstructed $R_0(a)$ when the assumed initial cohort size underestimates $I_0$):
  `IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_of_zero`,
  `IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg_iff`,
  `IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg`,
  `IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg_one`,
  `IsDiscreteSingleCohortLinear.exists_reconstructedR0_two_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15634

/-! ### 1. Discrete Susceptible Balance, Infectivity Kernel, and Initial Cohort Load -/

section Susceptible

/-- Number of susceptible individuals on discrete calendar day $t \in \mathbb{Z}$, starting from
$S_0$ on day $t_0$ with daily new infections $N$:
$$S(t) = S_0 - \sum_{d = t_0}^{t - 1} N(d),$$
where the sum over `Finset.Ico t₀ t` vanishes whenever $t \le t_0$. -/
def discreteSusceptible (t₀ : ℤ) (S₀ : ℝ) (N : ℤ → ℝ) (t : ℤ) : ℝ :=
  S₀ - ∑ d ∈ Finset.Ico t₀ t, N d

theorem discreteSusceptible_def (t₀ : ℤ) (S₀ : ℝ) (N : ℤ → ℝ) :
    discreteSusceptible t₀ S₀ N = fun t ↦ S₀ - ∑ d ∈ Finset.Ico t₀ t, N d := by rfl

@[simp, grind =]
theorem discreteSusceptible_apply (t₀ : ℤ) (S₀ : ℝ) (N : ℤ → ℝ) (t : ℤ) :
    discreteSusceptible t₀ S₀ N t = S₀ - ∑ d ∈ Finset.Ico t₀ t, N d := by rfl

/-- On the initial day $t_0$, the susceptible population equals $S_0$. -/
theorem discreteSusceptible_self (t₀ : ℤ) (S₀ : ℝ) (N : ℤ → ℝ) :
    discreteSusceptible t₀ S₀ N t₀ = S₀ := by
  simp

/-- For every day $t \le t_0$, the cumulative infection sum over $[t_0, t - 1]$ is empty and
$S(t) = S_0$. -/
theorem discreteSusceptible_of_le {t₀ t : ℤ} (S₀ : ℝ) (N : ℤ → ℝ) (ht : t ≤ t₀) :
    discreteSusceptible t₀ S₀ N t = S₀ := by
  rw [discreteSusceptible_apply, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, sub_zero]

/-- One-day recurrence $S(t + 1) = S(t) - N(t)$ for every day $t \ge t_0$. -/
theorem discreteSusceptible_add_one {t₀ t : ℤ} (S₀ : ℝ) (N : ℤ → ℝ) (ht : t₀ ≤ t) :
    discreteSusceptible t₀ S₀ N (t + 1) = discreteSusceptible t₀ S₀ N t - N t := by
  have hIco : Finset.Ico t₀ (t + 1) = insert t (Finset.Ico t₀ t) := by
    ext d
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hmem : t ∉ Finset.Ico t₀ t := by simp
  rw [discreteSusceptible_apply, discreteSusceptible_apply, hIco, Finset.sum_insert hmem]
  ring

/-- `discreteSusceptible` at day $t$ depends only on the values of $N$ on `Finset.Ico t₀ t`. -/
theorem discreteSusceptible_congr {t₀ t : ℤ} (S₀ : ℝ) {N₁ N₂ : ℤ → ℝ}
    (hN : ∀ d ∈ Finset.Ico t₀ t, N₁ d = N₂ d) :
    discreteSusceptible t₀ S₀ N₁ t = discreteSusceptible t₀ S₀ N₂ t := by
  rw [discreteSusceptible_apply, discreteSusceptible_apply, Finset.sum_congr rfl hN]

end Susceptible

section KernelAndLoad

/-- Discrete day-by-day infectivity-survival kernel $\Gamma(d) = \beta(d) e^{-\nu d}$ for discrete
infection age $d \in \mathbb{N}$. -/
noncomputable def discreteKernel (ν : ℝ) (β : ℕ → ℝ) (d : ℕ) : ℝ :=
  β d * Real.exp (-ν * (d : ℝ))

theorem discreteKernel_def (ν : ℝ) (β : ℕ → ℝ) :
    discreteKernel ν β = fun d ↦ β d * Real.exp (-ν * (d : ℝ)) := by rfl

@[simp, grind =]
theorem discreteKernel_apply (ν : ℝ) (β : ℕ → ℝ) (d : ℕ) :
    discreteKernel ν β d = β d * Real.exp (-ν * (d : ℝ)) := by rfl

/-- Nonnegativity of $\Gamma(d)$ whenever $\beta(d) \ge 0$. -/
theorem discreteKernel_nonneg (ν : ℝ) {β : ℕ → ℝ} {d : ℕ} (hβ : 0 ≤ β d) :
    0 ≤ discreteKernel ν β d :=
  mul_nonneg hβ (Real.exp_nonneg _)

/-- Upper bound $\Gamma(d) \le 1$ when $\nu \ge 0$ and $0 \le \beta(d) \le 1$ for all $d$. -/
theorem discreteKernel_le_one {ν : ℝ} {β : ℕ → ℝ} (hν : 0 ≤ ν) (hβ : ∀ d, 0 ≤ β d ∧ β d ≤ 1)
    (d : ℕ) : discreteKernel ν β d ≤ 1 := by
  rw [discreteKernel_apply]
  have hexp : Real.exp (-ν * (d : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (Nat.cast_nonneg d)
  exact (mul_le_of_le_one_right (hβ d).1 hexp).trans (hβ d).2

/-- Initial-cohort force-of-infection series at elapsed day $a = t - t_0 \in \mathbb{N}$:
$$\sum_{d = a}^{+\infty} \Gamma(d) \frac{I_0(d - a)}{e^{-\nu (d - a)}}.$$ -/
noncomputable def discreteInitialLoad (ν : ℝ) (β I₀ : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' d : ℕ,
    if a ≤ d then
      discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
    else 0

theorem discreteInitialLoad_def (ν : ℝ) (β I₀ : ℕ → ℝ) :
    discreteInitialLoad ν β I₀ = fun a ↦
      ∑' d : ℕ,
        if a ≤ d then
          discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
        else 0 := by rfl

@[simp, grind =]
theorem discreteInitialLoad_apply (ν : ℝ) (β I₀ : ℕ → ℝ) (a : ℕ) :
    discreteInitialLoad ν β I₀ a =
      ∑' d : ℕ,
        if a ≤ d then
          discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
        else 0 := by rfl

private lemma discreteInitialLoad_term_shift (ν : ℝ) (β I₀ : ℕ → ℝ) (a k : ℕ) :
    (if a ≤ k + a then
        discreteKernel ν β (k + a) *
          (I₀ (k + a - a) / Real.exp (-ν * ((k + a - a : ℕ) : ℝ)))
      else 0) =
      Real.exp (-ν * (a : ℝ)) * (β (k + a) * I₀ k) := by
  have hle : a ≤ k + a := Nat.le_add_left a k
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel, discreteKernel_apply, Nat.cast_add, mul_add,
    Real.exp_add]
  have hne : Real.exp (-ν * (k : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne]

/-- Unconditional index-shift identity factoring out the survival decay $e^{-\nu a}$:
$$\sum_{d = a}^{+\infty} \Gamma(d) \frac{I_0(d - a)}{e^{-\nu(d - a)}}
  = e^{-\nu a} \sum_{k = 0}^{+\infty} \beta(k + a) I_0(k).$$ -/
theorem discreteInitialLoad_eq_tsum_shift (ν : ℝ) (β I₀ : ℕ → ℝ) (a : ℕ) :
    discreteInitialLoad ν β I₀ a =
      Real.exp (-ν * (a : ℝ)) * ∑' k : ℕ, β (k + a) * I₀ k := by
  rw [discreteInitialLoad_apply]
  let f : ℕ → ℝ := fun d ↦
    if a ≤ d then
      discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
    else 0
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ ↦ k + a) := by
    intro d hd
    rw [Function.mem_support] at hd
    by_contra hnr
    apply hd
    have hlt : ¬ a ≤ d := fun hle ↦ hnr ⟨d - a, Nat.sub_add_cancel hle⟩
    simp [f, hlt]
  have htsum : (∑' d : ℕ, f d) = ∑' k : ℕ, f (k + a) :=
    ((add_left_injective a).tsum_eq hsupp).symm
  rw [htsum]
  simp_rw [f, discreteInitialLoad_term_shift, tsum_mul_left]

/-- Summability of the defining series of `discreteInitialLoad` whenever
$I_0 \in \ell^1(\mathbb{N})$ is nonnegative and $0 \le \beta(d) \le 1$ for all $d$. -/
theorem summable_discreteInitialLoad_term (ν : ℝ) {β I₀ : ℕ → ℝ} (hI : Summable I₀)
    (hI₀ : ∀ k, 0 ≤ I₀ k) (hβ : ∀ d, 0 ≤ β d ∧ β d ≤ 1) (a : ℕ) :
    Summable fun d : ℕ ↦
      if a ≤ d then
        discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
      else 0 := by
  let f : ℕ → ℝ := fun d ↦
    if a ≤ d then
      discreteKernel ν β d * (I₀ (d - a) / Real.exp (-ν * ((d - a : ℕ) : ℝ)))
    else 0
  have hsupp : ∀ d ∉ Set.range (fun k : ℕ ↦ k + a), f d = 0 := by
    intro d hd
    have hlt : ¬ a ≤ d := fun hle ↦ hd ⟨d - a, Nat.sub_add_cancel hle⟩
    simp [f, hlt]
  rw [← (add_left_injective a).summable_iff hsupp]
  have hsub : Summable fun k : ℕ ↦ β (k + a) * I₀ k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hβ (k + a)).1 (hI₀ k))
      (fun k ↦ mul_le_of_le_one_left (hI₀ k) (hβ (k + a)).2) hI
  have hmul : Summable fun k : ℕ ↦ Real.exp (-ν * (a : ℝ)) * (β (k + a) * I₀ k) :=
    hsub.mul_left _
  exact hmul.congr fun k ↦ (discreteInitialLoad_term_shift ν β I₀ a k).symm

/-- Nonnegativity of `discreteInitialLoad` when $I_0 \in \ell^1(\mathbb{N})$ is nonnegative and
$0 \le \beta(d) \le 1$ for all $d$. -/
theorem discreteInitialLoad_nonneg (ν : ℝ) {β I₀ : ℕ → ℝ} (hI : Summable I₀)
    (hI₀ : ∀ k, 0 ≤ I₀ k) (hβ : ∀ d, 0 ≤ β d ∧ β d ≤ 1) (a : ℕ) :
    0 ≤ discreteInitialLoad ν β I₀ a := by
  have hsum := (summable_discreteInitialLoad_term ν hI hI₀ hβ a).hasSum
  rw [discreteInitialLoad_apply, hsum.tsum_eq]
  exact hsum.nonneg fun d ↦ by
    split_ifs with h
    · exact mul_nonneg (discreteKernel_nonneg ν (hβ d).1)
        (div_nonneg (hI₀ (d - a)) (Real.exp_nonneg _))
    · exact le_rfl

/-- Single-cohort specialization: when $I_0(k) = 0$ for all $k \ge 1$, the initial-cohort load
reduces to $\Gamma(a) I_0(0)$. -/
theorem discreteInitialLoad_singleCohort (ν : ℝ) (β : ℕ → ℝ) {I₀ : ℕ → ℝ}
    (hI : ∀ k ≥ 1, I₀ k = 0) (a : ℕ) :
    discreteInitialLoad ν β I₀ a = discreteKernel ν β a * I₀ 0 := by
  rw [discreteInitialLoad_eq_tsum_shift, tsum_eq_single 0]
  · rw [zero_add, discreteKernel_apply]
    ring
  · intro k hk
    rw [hI k (Nat.one_le_iff_ne_zero.mpr hk), mul_zero]

end KernelAndLoad

/-! ### 2. Nonlinear Day-by-Day Epidemic Model: Existence, Uniqueness, and Single-Cohort -/

section NonlinearEpidemic

/-- Nonlinear multi-cohort day-by-day Kermack–McKendrick discrete Volterra equation: for all
$t \ge t_0$,
$$N(t) = \tau(t) S(t) \sum_{d = t - t_0}^{+\infty} \Gamma(d)
  \frac{I_0(d - (t - t_0))}{e^{-\nu(d - (t - t_0))}}
  + \tau(t) S(t) \sum_{d = 1}^{t - t_0} \Gamma(d) N(t - d).$$ -/
def IsDiscreteEpidemicSolution (t₀ : ℤ) (S₀ ν : ℝ) (τ : ℤ → ℝ) (β I₀ : ℕ → ℝ) (N : ℤ → ℝ) :
    Prop :=
  ∀ t ≥ t₀,
    N t =
      τ t * discreteSusceptible t₀ S₀ N t * discreteInitialLoad ν β I₀ (t - t₀).toNat +
        τ t * discreteSusceptible t₀ S₀ N t *
          ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d)

theorem isDiscreteEpidemicSolution_def (t₀ : ℤ) (S₀ ν : ℝ) (τ : ℤ → ℝ) (β I₀ : ℕ → ℝ)
    (N : ℤ → ℝ) :
    IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N =
      (∀ t ≥ t₀,
        N t =
          τ t * discreteSusceptible t₀ S₀ N t * discreteInitialLoad ν β I₀ (t - t₀).toNat +
            τ t * discreteSusceptible t₀ S₀ N t *
              ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d)) := by rfl

@[simp, grind =]
theorem isDiscreteEpidemicSolution_iff {t₀ : ℤ} {S₀ ν : ℝ} {τ : ℤ → ℝ} {β I₀ : ℕ → ℝ}
    {N : ℤ → ℝ} :
    IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N ↔
      ∀ t ≥ t₀,
        N t =
          τ t * discreteSusceptible t₀ S₀ N t * discreteInitialLoad ν β I₀ (t - t₀).toNat +
            τ t * discreteSusceptible t₀ S₀ N t *
              ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d) := by rfl

/-- Nonlinear single-cohort day-by-day Kermack–McKendrick discrete Volterra equation: for all
$t \ge t_0$,
$$N(t) = \tau(t) S(t) \left[\Gamma(t - t_0) I_0
  + \sum_{d = 1}^{t - t_0} \Gamma(d) N(t - d)\right].$$ -/
def IsDiscreteSingleCohortNonlinear (t₀ : ℤ) (S₀ ν I₀ : ℝ) (τ : ℤ → ℝ) (β : ℕ → ℝ)
    (N : ℤ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    N t =
      τ t * discreteSusceptible t₀ S₀ N t *
        (discreteKernel ν β (t - t₀).toNat * I₀ +
          ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d))

theorem isDiscreteSingleCohortNonlinear_def (t₀ : ℤ) (S₀ ν I₀ : ℝ) (τ : ℤ → ℝ) (β : ℕ → ℝ)
    (N : ℤ → ℝ) :
    IsDiscreteSingleCohortNonlinear t₀ S₀ ν I₀ τ β N =
      (∀ t ≥ t₀,
        N t =
          τ t * discreteSusceptible t₀ S₀ N t *
            (discreteKernel ν β (t - t₀).toNat * I₀ +
              ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d))) := by rfl

@[simp, grind =]
theorem isDiscreteSingleCohortNonlinear_iff {t₀ : ℤ} {S₀ ν I₀ : ℝ} {τ : ℤ → ℝ} {β : ℕ → ℝ}
    {N : ℤ → ℝ} :
    IsDiscreteSingleCohortNonlinear t₀ S₀ ν I₀ τ β N ↔
      ∀ t ≥ t₀,
        N t =
          τ t * discreteSusceptible t₀ S₀ N t *
            (discreteKernel ν β (t - t₀).toNat * I₀ +
              ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, discreteKernel ν β d * N (t - d)) := by rfl

/-- Equivalence between the multi-cohort model and the single-cohort nonlinear model whenever
$I_0(k) = 0$ for all $k \ge 1$. -/
theorem isDiscreteEpidemicSolution_iff_singleCohort {t₀ : ℤ} {S₀ ν : ℝ} {τ : ℤ → ℝ}
    {β I₀ : ℕ → ℝ} {N : ℤ → ℝ} (hI : ∀ k ≥ 1, I₀ k = 0) :
    IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N ↔
      IsDiscreteSingleCohortNonlinear t₀ S₀ ν (I₀ 0) τ β N := by
  simp only [isDiscreteEpidemicSolution_iff, isDiscreteSingleCohortNonlinear_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [discreteInitialLoad_singleCohort ν β hI, mul_add]

/-- Canonical forward recursive incidence sequence solving the nonlinear day-by-day discrete
Volterra epidemic equation for $t \ge t_0$ (and set to $0$ for $t < t_0$). -/
noncomputable def discreteEpidemicFlow (t₀ : ℤ) (S₀ ν : ℝ) (τ : ℤ → ℝ) (β I₀ : ℕ → ℝ)
    (t : ℤ) : ℝ :=
  if t₀ ≤ t then
    let S := S₀ - ∑ d ∈ (Finset.Ico t₀ t).attach,
      discreteEpidemicFlow t₀ S₀ ν τ β I₀ d.1
    let conv := ∑ d ∈ (Finset.Icc 1 (t - t₀).toNat).attach,
      discreteKernel ν β d.1 * discreteEpidemicFlow t₀ S₀ ν τ β I₀ (t - d.1)
    τ t * S * discreteInitialLoad ν β I₀ (t - t₀).toNat + τ t * S * conv
  else 0
termination_by (t - t₀).toNat
decreasing_by
  · have hd := Finset.mem_Ico.mp d.2
    omega
  · have hd := Finset.mem_Icc.mp d.2
    omega

theorem discreteEpidemicFlow_def (t₀ : ℤ) (S₀ ν : ℝ) (τ : ℤ → ℝ) (β I₀ : ℕ → ℝ) (t : ℤ) :
    discreteEpidemicFlow t₀ S₀ ν τ β I₀ t =
      if t₀ ≤ t then
        τ t * discreteSusceptible t₀ S₀ (discreteEpidemicFlow t₀ S₀ ν τ β I₀) t *
          discreteInitialLoad ν β I₀ (t - t₀).toNat +
          τ t * discreteSusceptible t₀ S₀ (discreteEpidemicFlow t₀ S₀ ν τ β I₀) t *
            ∑ d ∈ Finset.Icc 1 (t - t₀).toNat,
              discreteKernel ν β d * discreteEpidemicFlow t₀ S₀ ν τ β I₀ (t - d)
      else 0 := by
  rw [discreteEpidemicFlow]
  split_ifs
  · rw [Finset.sum_attach (Finset.Ico t₀ t) (fun d ↦ discreteEpidemicFlow t₀ S₀ ν τ β I₀ d),
      Finset.sum_attach (Finset.Icc 1 (t - t₀).toNat)
        (fun d ↦ discreteKernel ν β d * discreteEpidemicFlow t₀ S₀ ν τ β I₀ (t - (d : ℤ))),
      discreteSusceptible_apply]
  · rfl

/-- Pre-outbreak vanishing: `discreteEpidemicFlow` equals `0` on every day `t < t₀`. -/
@[simp]
theorem discreteEpidemicFlow_of_lt {t₀ t : ℤ} (S₀ ν : ℝ) (τ : ℤ → ℝ) (β I₀ : ℕ → ℝ)
    (ht : t < t₀) : discreteEpidemicFlow t₀ S₀ ν τ β I₀ t = 0 := by
  rw [discreteEpidemicFlow_def]
  have hle : ¬ t₀ ≤ t := not_le.mpr ht
  simp [hle]

/-- Global existence: `discreteEpidemicFlow` satisfies `IsDiscreteEpidemicSolution` for every
choice of parameters and initial profile. -/
theorem isDiscreteEpidemicSolution_discreteEpidemicFlow (t₀ : ℤ) (S₀ ν : ℝ) (τ : ℤ → ℝ)
    (β I₀ : ℕ → ℝ) :
    IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ (discreteEpidemicFlow t₀ S₀ ν τ β I₀) := by
  intro t ht
  rw [discreteEpidemicFlow_def]
  simp [ht]

/-- Global uniqueness: any two solutions of `IsDiscreteEpidemicSolution` agree on all days
$t \ge t_0$. -/
theorem IsDiscreteEpidemicSolution.eqOn_Ici {t₀ : ℤ} {S₀ ν : ℝ} {τ : ℤ → ℝ} {β I₀ : ℕ → ℝ}
    {N₁ N₂ : ℤ → ℝ} (h₁ : IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N₁)
    (h₂ : IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N₂) :
    Set.EqOn N₁ N₂ (Set.Ici t₀) := by
  have hnat : ∀ a : ℕ, N₁ (t₀ + (a : ℤ)) = N₂ (t₀ + (a : ℤ)) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      have ht : t₀ + (a : ℤ) ≥ t₀ := by omega
      rw [h₁ (t₀ + (a : ℤ)) ht, h₂ (t₀ + (a : ℤ)) ht]
      have ha : (t₀ + (a : ℤ) - t₀).toNat = a := by
        have hsub : t₀ + (a : ℤ) - t₀ = (a : ℤ) := by omega
        rw [hsub, Int.toNat_natCast]
      rw [ha]
      have hS : discreteSusceptible t₀ S₀ N₁ (t₀ + (a : ℤ)) =
          discreteSusceptible t₀ S₀ N₂ (t₀ + (a : ℤ)) := by
        refine discreteSusceptible_congr S₀ fun d hd ↦ ?_
        rw [Finset.mem_Ico] at hd
        set k := (d - t₀).toNat
        have hdk : d = t₀ + (k : ℤ) := by
          have hsub : ((d - t₀).toNat : ℤ) = d - t₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hd.1)
          omega
        have hka : k < a := by omega
        rw [hdk]
        exact ih k hka
      have hconv :
          (∑ d ∈ Finset.Icc 1 a, discreteKernel ν β d * N₁ (t₀ + (a : ℤ) - (d : ℤ))) =
            ∑ d ∈ Finset.Icc 1 a, discreteKernel ν β d * N₂ (t₀ + (a : ℤ) - (d : ℤ)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        have hshift : t₀ + (a : ℤ) - (d : ℤ) = t₀ + ((a - d : ℕ) : ℤ) := by omega
        rw [hshift, ih (a - d) (by omega)]
      rw [hS, hconv]
  intro t ht
  rw [Set.mem_Ici] at ht
  have hta : t = t₀ + ((t - t₀).toNat : ℤ) := by
    have hsub : ((t - t₀).toNat : ℤ) = t - t₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ht)
    omega
  rw [hta]
  exact hnat (t - t₀).toNat

/-- Every solution of `IsDiscreteEpidemicSolution` agrees with `discreteEpidemicFlow` for all
$t \ge t_0$. -/
theorem IsDiscreteEpidemicSolution.eq_discreteEpidemicFlow {t₀ t : ℤ} {S₀ ν : ℝ} {τ : ℤ → ℝ}
    {β I₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteEpidemicSolution t₀ S₀ ν τ β I₀ N)
    (ht : t₀ ≤ t) : N t = discreteEpidemicFlow t₀ S₀ ν τ β I₀ t :=
  hN.eqOn_Ici (isDiscreteEpidemicSolution_discreteEpidemicFlow t₀ S₀ ν τ β I₀) ht

end NonlinearEpidemic

/-! ### 3. Single-Cohort Linear Volterra Equation and Daily Reproduction Inversion -/

section LinearSingleCohort

/-- Single-cohort linear discrete Volterra equation for daily new infections: for all $t \ge t_0$,
$$N(t) = R_0(t - t_0) I_0 + \sum_{d = 1}^{t - t_0} R_0(d) N(t - d).$$ -/
def IsDiscreteSingleCohortLinear (t₀ : ℤ) (I₀ : ℝ) (R₀ : ℕ → ℝ) (N : ℤ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    N t = R₀ (t - t₀).toNat * I₀ + ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, R₀ d * N (t - d)

theorem isDiscreteSingleCohortLinear_def (t₀ : ℤ) (I₀ : ℝ) (R₀ : ℕ → ℝ) (N : ℤ → ℝ) :
    IsDiscreteSingleCohortLinear t₀ I₀ R₀ N =
      (∀ t ≥ t₀,
        N t = R₀ (t - t₀).toNat * I₀ +
          ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, R₀ d * N (t - d)) := by rfl

@[simp, grind =]
theorem isDiscreteSingleCohortLinear_iff {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ} :
    IsDiscreteSingleCohortLinear t₀ I₀ R₀ N ↔
      ∀ t ≥ t₀,
        N t = R₀ (t - t₀).toNat * I₀ +
          ∑ d ∈ Finset.Icc 1 (t - t₀).toNat, R₀ d * N (t - d) := by rfl

/-- Day-by-day Volterra inversion equation for the daily reproduction number $R_0(a)$: for all
$a \in \mathbb{N}$,
$$R_0(a) = \frac{N(t_0 + a)}{I_0} - \frac{1}{I_0} \sum_{d = 1}^a R_0(d) N(t_0 + a - d).$$ -/
def IsDiscreteReproductionSolution (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) (R₀ : ℕ → ℝ) : Prop :=
  ∀ a : ℕ,
    R₀ a = N (t₀ + a) / I₀ - (1 / I₀) * ∑ d ∈ Finset.Icc 1 a, R₀ d * N (t₀ + a - d)

theorem isDiscreteReproductionSolution_def (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) (R₀ : ℕ → ℝ) :
    IsDiscreteReproductionSolution t₀ I₀ N R₀ =
      (∀ a : ℕ,
        R₀ a = N (t₀ + a) / I₀ -
          (1 / I₀) * ∑ d ∈ Finset.Icc 1 a, R₀ d * N (t₀ + a - d)) := by rfl

@[simp, grind =]
theorem isDiscreteReproductionSolution_iff {t₀ : ℤ} {I₀ : ℝ} {N : ℤ → ℝ} {R₀ : ℕ → ℝ} :
    IsDiscreteReproductionSolution t₀ I₀ N R₀ ↔
      ∀ a : ℕ,
        R₀ a = N (t₀ + a) / I₀ -
          (1 / I₀) * ∑ d ∈ Finset.Icc 1 a, R₀ d * N (t₀ + a - d) := by rfl

/-- Exact equivalence between the forward single-cohort linear Volterra equation for $N$ and the
daily reproduction number Volterra equation for $R_0$ whenever $I_0 \ne 0$. -/
theorem isDiscreteSingleCohortLinear_iff_isDiscreteReproductionSolution {t₀ : ℤ} {I₀ : ℝ}
    {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hI : I₀ ≠ 0) :
    IsDiscreteSingleCohortLinear t₀ I₀ R₀ N ↔ IsDiscreteReproductionSolution t₀ I₀ N R₀ := by
  constructor
  · intro hN a
    have hNa := hN (t₀ + (a : ℤ)) (by omega)
    have ha : (t₀ + (a : ℤ) - t₀).toNat = a := by
      have hsub : t₀ + (a : ℤ) - t₀ = (a : ℤ) := by omega
      rw [hsub, Int.toNat_natCast]
    rw [ha] at hNa
    rw [hNa]
    field_simp [hI]
    ring
  · intro hR t ht
    set a := (t - t₀).toNat
    have hta : t = t₀ + (a : ℤ) := by
      have hsub : ((t - t₀).toNat : ℤ) = t - t₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ht)
      omega
    have hRa := hR a
    rw [hta]
    have hmul : R₀ a * I₀ =
        N (t₀ + (a : ℤ)) - ∑ d ∈ Finset.Icc 1 a, R₀ d * N (t₀ + (a : ℤ) - (d : ℤ)) := by
      rw [hRa]
      field_simp [hI]
    linarith

/-- Canonical forward recursive solution of the single-cohort linear discrete Volterra equation
for $t \ge t_0$ (and set to $0$ for $t < t_0$). -/
noncomputable def discreteSingleCohortLinearFlow (t₀ : ℤ) (I₀ : ℝ) (R₀ : ℕ → ℝ)
    (t : ℤ) : ℝ :=
  if t₀ ≤ t then
    R₀ (t - t₀).toNat * I₀ +
      ∑ d ∈ (Finset.Icc 1 (t - t₀).toNat).attach,
        R₀ d.1 * discreteSingleCohortLinearFlow t₀ I₀ R₀ (t - d.1)
  else 0
termination_by (t - t₀).toNat
decreasing_by
  have hd := Finset.mem_Icc.mp d.2
  omega

theorem discreteSingleCohortLinearFlow_def (t₀ : ℤ) (I₀ : ℝ) (R₀ : ℕ → ℝ) (t : ℤ) :
    discreteSingleCohortLinearFlow t₀ I₀ R₀ t =
      if t₀ ≤ t then
        R₀ (t - t₀).toNat * I₀ +
          ∑ d ∈ Finset.Icc 1 (t - t₀).toNat,
            R₀ d * discreteSingleCohortLinearFlow t₀ I₀ R₀ (t - d)
      else 0 := by
  rw [discreteSingleCohortLinearFlow]
  split_ifs
  · rw [Finset.sum_attach (Finset.Icc 1 (t - t₀).toNat)
      (fun d ↦ R₀ d * discreteSingleCohortLinearFlow t₀ I₀ R₀ (t - (d : ℤ)))]
  · rfl

/-- Global existence of the forward incidence flow for any `t₀`, `I₀`, and `R₀`. -/
theorem isDiscreteSingleCohortLinear_discreteSingleCohortLinearFlow (t₀ : ℤ) (I₀ : ℝ)
    (R₀ : ℕ → ℝ) :
    IsDiscreteSingleCohortLinear t₀ I₀ R₀ (discreteSingleCohortLinearFlow t₀ I₀ R₀) := by
  intro t ht
  rw [discreteSingleCohortLinearFlow_def]
  simp [ht]

/-- Uniqueness of solutions to `IsDiscreteSingleCohortLinear` on
$\{t \in \mathbb{Z} \mid t \ge t_0\}$. -/
theorem IsDiscreteSingleCohortLinear.eqOn_Ici {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N₁ N₂ : ℤ → ℝ}
    (h₁ : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N₁)
    (h₂ : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N₂) :
    Set.EqOn N₁ N₂ (Set.Ici t₀) := by
  have hnat : ∀ a : ℕ, N₁ (t₀ + (a : ℤ)) = N₂ (t₀ + (a : ℤ)) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      have ht : t₀ + (a : ℤ) ≥ t₀ := by omega
      rw [h₁ (t₀ + (a : ℤ)) ht, h₂ (t₀ + (a : ℤ)) ht]
      have ha : (t₀ + (a : ℤ) - t₀).toNat = a := by
        have hsub : t₀ + (a : ℤ) - t₀ = (a : ℤ) := by omega
        rw [hsub, Int.toNat_natCast]
      rw [ha]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hshift : t₀ + (a : ℤ) - (d : ℤ) = t₀ + ((a - d : ℕ) : ℤ) := by omega
      rw [hshift, ih (a - d) (by omega)]
  intro t ht
  rw [Set.mem_Ici] at ht
  have hta : t = t₀ + ((t - t₀).toNat : ℤ) := by
    have hsub : ((t - t₀).toNat : ℤ) = t - t₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ht)
    omega
  rw [hta]
  exact hnat (t - t₀).toNat

/-! ### 4. Explicit Early-Day Unrolling of the Single-Cohort Linear Model -/

/-- Day-$t_0$ incidence $N(t_0) = R_0(0) I_0$ for any solution of `IsDiscreteSingleCohortLinear`. -/
theorem IsDiscreteSingleCohortLinear.eval_self {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ}
    (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) :
    N t₀ = R₀ 0 * I₀ := by
  have h := hN t₀ le_rfl
  simpa using h

/-- Day-$(t_0 + 1)$ incidence $N(t_0 + 1) = R_0(1) I_0 + R_0(1) N(t_0)$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_one {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ}
    (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) :
    N (t₀ + 1) = R₀ 1 * I₀ + R₀ 1 * N t₀ := by
  have h := hN (t₀ + 1) (by omega)
  have hsub : t₀ + 1 - t₀ = 1 := by omega
  rw [hsub] at h
  have h1 : (1 : ℤ).toNat = 1 := rfl
  rw [h1, Finset.Icc_self, Finset.sum_singleton] at h
  have ht : t₀ + 1 - (1 : ℕ) = t₀ := by omega
  rw [ht] at h
  exact h

/-- Day-$(t_0 + 2)$ incidence
$N(t_0 + 2) = R_0(2) I_0 + R_0(2) N(t_0) + R_0(1) N(t_0 + 1)$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_two {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ}
    (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) :
    N (t₀ + 2) = R₀ 2 * I₀ + R₀ 2 * N t₀ + R₀ 1 * N (t₀ + 1) := by
  have h := hN (t₀ + 2) (by omega)
  have hsub : t₀ + 2 - t₀ = 2 := by omega
  rw [hsub] at h
  have h2 : (2 : ℤ).toNat = 2 := rfl
  rw [h2, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  have ht1 : t₀ + 2 - (1 : ℕ) = t₀ + 1 := by omega
  have ht2 : t₀ + 2 - (2 : ℕ) = t₀ := by omega
  rw [ht1, ht2] at h
  linarith

/-- Day-$(t_0 + 3)$ incidence
$N(t_0 + 3) = R_0(3) I_0 + R_0(3) N(t_0) + R_0(2) N(t_0 + 1) + R_0(1) N(t_0 + 2)$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_three {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ}
    (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) :
    N (t₀ + 3) = R₀ 3 * I₀ + R₀ 3 * N t₀ + R₀ 2 * N (t₀ + 1) + R₀ 1 * N (t₀ + 2) := by
  have h := hN (t₀ + 3) (by omega)
  have hsub : t₀ + 3 - t₀ = 3 := by omega
  rw [hsub] at h
  have h3 : (3 : ℤ).toNat = 3 := rfl
  rw [h3, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  have ht1 : t₀ + 3 - (1 : ℕ) = t₀ + 2 := by omega
  have ht2 : t₀ + 3 - (2 : ℕ) = t₀ + 1 := by omega
  have ht3 : t₀ + 3 - (3 : ℕ) = t₀ := by omega
  rw [ht1, ht2, ht3] at h
  linarith

/-- Under zero immediate infectiousness $R_0(0) = 0$, day-$t_0$ new incidence vanishes:
$N(t_0) = 0$. -/
theorem IsDiscreteSingleCohortLinear.eval_self_of_zero {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ}
    {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) (hR₀ : R₀ 0 = 0) :
    N t₀ = 0 := by
  rw [hN.eval_self, hR₀, zero_mul]

/-- Under $R_0(0) = 0$, day-$(t_0 + 1)$ incidence reduces to $N(t_0 + 1) = R_0(1) I_0$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_one_of_zero {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ}
    {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) (hR₀ : R₀ 0 = 0) :
    N (t₀ + 1) = R₀ 1 * I₀ := by
  rw [hN.eval_add_one, hN.eval_self_of_zero hR₀, mul_zero, add_zero]

/-- Under $R_0(0) = 0$, day-$(t_0 + 2)$ incidence reduces to
$N(t_0 + 2) = R_0(2) I_0 + R_0(1) N(t_0 + 1)$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_two_of_zero {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ}
    {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) (hR₀ : R₀ 0 = 0) :
    N (t₀ + 2) = R₀ 2 * I₀ + R₀ 1 * N (t₀ + 1) := by
  rw [hN.eval_add_two, hN.eval_self_of_zero hR₀, mul_zero, add_zero]

/-- Under $R_0(0) = 0$, day-$(t_0 + 3)$ incidence reduces to
$N(t_0 + 3) = R_0(3) I_0 + R_0(2) N(t_0 + 1) + R_0(1) N(t_0 + 2)$. -/
theorem IsDiscreteSingleCohortLinear.eval_add_three_of_zero {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ}
    {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) (hR₀ : R₀ 0 = 0) :
    N (t₀ + 3) = R₀ 3 * I₀ + R₀ 2 * N (t₀ + 1) + R₀ 1 * N (t₀ + 2) := by
  rw [hN.eval_add_three, hN.eval_self_of_zero hR₀, mul_zero, add_zero]

end LinearSingleCohort

/-! ### 5. Recursive Reconstruction of $R_0(a)$ and Cohort-Underestimation Negativity -/

section Reconstruction

/-- Explicit strong-recursive reconstruction of the daily reproduction sequence $R_0(a)$ from
daily incidence data $N$ and assumed initial cohort size $I_0$:
- $a = 0 \mapsto N(t_0) / I_0$,
- $a + 1 \mapsto \bigl(N(t_0 + a + 1) - \sum_{d = 1}^a R_0(d) N(t_0 + a + 1 - d)\bigr)
  / (I_0 + N(t_0))$. -/
noncomputable def discreteReconstructedR0 (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) : ℕ → ℝ
  | 0 => N t₀ / I₀
  | a + 1 =>
    (N (t₀ + (a + 1 : ℕ)) -
      ∑ d ∈ (Finset.Icc 1 a).attach,
        discreteReconstructedR0 t₀ I₀ N d.1 * N (t₀ + (a + 1 : ℕ) - d.1)) /
      (I₀ + N t₀)
termination_by n => n
decreasing_by
  have hd := Finset.mem_Icc.mp d.2
  omega

@[simp, grind =]
theorem discreteReconstructedR0_zero (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) :
    discreteReconstructedR0 t₀ I₀ N 0 = N t₀ / I₀ := by
  rw [discreteReconstructedR0]

@[simp, grind =]
theorem discreteReconstructedR0_succ (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) (a : ℕ) :
    discreteReconstructedR0 t₀ I₀ N (a + 1) =
      (N (t₀ + (a + 1 : ℕ)) -
        ∑ d ∈ Finset.Icc 1 a,
          discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - d)) /
        (I₀ + N t₀) := by
  rw [discreteReconstructedR0, Finset.sum_attach (Finset.Icc 1 a)
    (fun d ↦ discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - (d : ℤ)))]

theorem discreteReconstructedR0_def (t₀ : ℤ) (I₀ : ℝ) (N : ℤ → ℝ) (n : ℕ) :
    discreteReconstructedR0 t₀ I₀ N n =
      match n with
      | 0 => N t₀ / I₀
      | a + 1 =>
        (N (t₀ + (a + 1 : ℕ)) -
          ∑ d ∈ Finset.Icc 1 a,
            discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - d)) /
          (I₀ + N t₀) := by
  cases n <;> simp

/-- `discreteReconstructedR0` solves `IsDiscreteReproductionSolution` whenever $I_0 \ne 0$ and
$I_0 + N(t_0) \ne 0$. -/
theorem isDiscreteReproductionSolution_discreteReconstructedR0 (t₀ : ℤ) {I₀ : ℝ} {N : ℤ → ℝ}
    (hI : I₀ ≠ 0) (hIN : I₀ + N t₀ ≠ 0) :
    IsDiscreteReproductionSolution t₀ I₀ N (discreteReconstructedR0 t₀ I₀ N) := by
  intro m
  cases m with
  | zero =>
    simp
  | succ a =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 a)]
    have htop : t₀ + (a + 1 : ℕ) - (a + 1 : ℕ) = t₀ := by omega
    rw [htop]
    set S := ∑ d ∈ Finset.Icc 1 a,
      discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - d)
    have hrec : discreteReconstructedR0 t₀ I₀ N (a + 1) * (I₀ + N t₀) =
        N (t₀ + (a + 1 : ℕ)) - S := by
      rw [discreteReconstructedR0_succ, div_mul_cancel₀ _ hIN]
    field_simp [hI]
    linarith

/-- Any solution of `IsDiscreteReproductionSolution` equals `discreteReconstructedR0` whenever
$I_0 \ne 0$ and $I_0 + N(t_0) \ne 0$. -/
theorem IsDiscreteReproductionSolution.eq_discreteReconstructedR0 {t₀ : ℤ} {I₀ : ℝ}
    {N : ℤ → ℝ} {R₀ : ℕ → ℝ} (hR : IsDiscreteReproductionSolution t₀ I₀ N R₀)
    (hI : I₀ ≠ 0) (hIN : I₀ + N t₀ ≠ 0) :
    R₀ = discreteReconstructedR0 t₀ I₀ N := by
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have h0 := hR 0
      simpa using h0
    | succ a =>
      have ha1 := hR (a + 1)
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 a)] at ha1
      have htop : t₀ + (a + 1 : ℕ) - (a + 1 : ℕ) = t₀ := by omega
      rw [htop] at ha1
      have hsum :
          (∑ d ∈ Finset.Icc 1 a, R₀ d * N (t₀ + (a + 1 : ℕ) - d)) =
            ∑ d ∈ Finset.Icc 1 a,
              discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - d) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        rw [ih d (by omega)]
      rw [hsum] at ha1
      set S := ∑ d ∈ Finset.Icc 1 a,
        discreteReconstructedR0 t₀ I₀ N d * N (t₀ + (a + 1 : ℕ) - d)
      have hlin : R₀ (a + 1) * (I₀ + N t₀) = N (t₀ + (a + 1 : ℕ)) - S := by
        have hmul : R₀ (a + 1) * I₀ = N (t₀ + (a + 1 : ℕ)) - (S + R₀ (a + 1) * N t₀) := by
          calc R₀ (a + 1) * I₀
              = (N (t₀ + (a + 1 : ℕ)) / I₀ - 1 / I₀ * (S + R₀ (a + 1) * N t₀)) * I₀ :=
                congrArg (· * I₀) ha1
            _ = N (t₀ + (a + 1 : ℕ)) - (S + R₀ (a + 1) * N t₀) := by
                field_simp [hI]
        linarith
      rw [discreteReconstructedR0_succ, eq_div_iff hIN]
      exact hlin

/-- Unique solvability of the daily reproduction Volterra equation: whenever $I_0 \ne 0$ and
$I_0 + N(t_0) \ne 0$, `discreteReconstructedR0 t₀ I₀ N` is the unique solution of
`IsDiscreteReproductionSolution t₀ I₀ N`. -/
theorem existsUnique_isDiscreteReproductionSolution (t₀ : ℤ) {I₀ : ℝ} {N : ℤ → ℝ}
    (hI : I₀ ≠ 0) (hIN : I₀ + N t₀ ≠ 0) :
    ∃! R₀ : ℕ → ℝ, IsDiscreteReproductionSolution t₀ I₀ N R₀ :=
  ⟨discreteReconstructedR0 t₀ I₀ N,
    isDiscreteReproductionSolution_discreteReconstructedR0 t₀ hI hIN,
    fun _ hR ↦ hR.eq_discreteReconstructedR0 hI hIN⟩

/-- Unique solvability under physical positivity $I_0 > 0$ and $N(t_0) \ge 0$. -/
theorem existsUnique_isDiscreteReproductionSolution_of_pos (t₀ : ℤ) {I₀ : ℝ} {N : ℤ → ℝ}
    (hI : 0 < I₀) (hN₀ : 0 ≤ N t₀) :
    ∃! R₀ : ℕ → ℝ, IsDiscreteReproductionSolution t₀ I₀ N R₀ :=
  existsUnique_isDiscreteReproductionSolution t₀ (ne_of_gt hI) (by linarith)

/-- Exact parameter recovery: when $N$ satisfies `IsDiscreteSingleCohortLinear t₀ I₀ R₀ N` with
$I_0 \ne 0$ and $I_0 + N(t_0) \ne 0$, `discreteReconstructedR0 t₀ I₀ N` recovers $R_0$
identically. -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_eq {t₀ : ℤ} {I₀ : ℝ} {R₀ : ℕ → ℝ}
    {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N) (hI : I₀ ≠ 0)
    (hIN : I₀ + N t₀ ≠ 0) :
    discreteReconstructedR0 t₀ I₀ N = R₀ := by
  have hR : IsDiscreteReproductionSolution t₀ I₀ N R₀ :=
    (isDiscreteSingleCohortLinear_iff_isDiscreteReproductionSolution hI).mp hN
  exact (hR.eq_discreteReconstructedR0 hI hIN).symm

/-- Simplified reconstruction formula when $N(t_0) = 0$: for every $a \ge 1$,
$$R_0(a) = \frac{N(t_0 + a) - \sum_{d = 1}^{a - 1} R_0(d) N(t_0 + a - d)}{I_0}.$$ -/
theorem discreteReconstructedR0_eq_of_eval_self_eq_zero {t₀ : ℤ} (I₀ : ℝ) {N : ℤ → ℝ}
    (hN₀ : N t₀ = 0) {a : ℕ} (ha : 1 ≤ a) :
    discreteReconstructedR0 t₀ I₀ N a =
      (N (t₀ + a) -
        ∑ d ∈ Finset.Ico 1 a, discreteReconstructedR0 t₀ I₀ N d * N (t₀ + a - d)) / I₀ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [discreteReconstructedR0_succ, hN₀, add_zero]
  have hIcc : Finset.Icc 1 b = Finset.Ico 1 (b + 1) := rfl
  rw [hIcc]

/-- Closed-form day-1 reconstructed reproduction number under $R_0(0) = 0$ when reconstructed
with assumed initial cohort size $I_0'$:
$$\widehat{R}_0(1) = \frac{R_0(1) I_0}{I_0'}.$$ -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_one_of_zero {t₀ : ℤ} {I₀ : ℝ}
    (I₀' : ℝ) {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) :
    discreteReconstructedR0 t₀ I₀' N 1 = R₀ 1 * I₀ / I₀' := by
  have hN₀ : N t₀ = 0 := hN.eval_self_of_zero hR₀
  rw [discreteReconstructedR0_eq_of_eval_self_eq_zero I₀' hN₀ le_rfl]
  simp [hN.eval_add_one_of_zero hR₀]

/-- Closed-form day-2 reconstructed reproduction number under $R_0(0) = 0$ when reconstructed
with assumed initial cohort size $I_0' \ne 0$:
$$\widehat{R}_0(2) = \frac{I_0}{(I_0')^2} \bigl(R_0(2) I_0' - R_0(1)^2 (I_0 - I_0')\bigr).$$ -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_of_zero {t₀ : ℤ} {I₀ I₀' : ℝ}
    {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) (hI' : I₀' ≠ 0) :
    discreteReconstructedR0 t₀ I₀' N 2 =
      I₀ / I₀' ^ 2 * (R₀ 2 * I₀' - R₀ 1 ^ 2 * (I₀ - I₀')) := by
  have hN₀ : N t₀ = 0 := hN.eval_self_of_zero hR₀
  rw [discreteReconstructedR0_eq_of_eval_self_eq_zero I₀' hN₀ (by decide : 1 ≤ 2)]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  rw [hIco, Finset.sum_singleton, hN.discreteReconstructedR0_one_of_zero I₀' hR₀]
  have ht1 : t₀ + (2 : ℕ) - (1 : ℕ) = t₀ + 1 := by omega
  have ht2 : t₀ + (2 : ℕ) = t₀ + 2 := by omega
  rw [ht1, ht2, hN.eval_add_two_of_zero hR₀, hN.eval_add_one_of_zero hR₀]
  field_simp [hI']
  ring

/-- Exact characterization of day-2 negativity of the reconstructed reproduction number when
$I_0 > 0$, $I_0' > 0$, and $R_0(0) = 0$: $\widehat{R}_0(2) < 0$ if and only if
$R_0(2) I_0' < R_0(1)^2 (I_0 - I_0')$. -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg_iff {t₀ : ℤ}
    {I₀ I₀' : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) (hI : 0 < I₀) (hI' : 0 < I₀') :
    discreteReconstructedR0 t₀ I₀' N 2 < 0 ↔ R₀ 2 * I₀' < R₀ 1 ^ 2 * (I₀ - I₀') := by
  rw [hN.discreteReconstructedR0_two_of_zero hR₀ (ne_of_gt hI')]
  have hpos : 0 < I₀ / I₀' ^ 2 := div_pos hI (sq_pos_of_pos hI')
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨hpos, by linarith⟩

/-- Cohort-underestimation negativity witness: when $N$ is generated by a single cohort of size
$I_0 > 0$ with $R_0(0) = 0$ and reconstructed with an underestimated cohort size $I_0' > 0$
satisfying $R_0(2) I_0' < R_0(1)^2 (I_0 - I_0')$, the reconstructed day-2 reproduction number is
strictly negative. -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg {t₀ : ℤ} {I₀ I₀' : ℝ}
    {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) (hI : 0 < I₀) (hI' : 0 < I₀')
    (hR₂ : R₀ 2 * I₀' < R₀ 1 ^ 2 * (I₀ - I₀')) :
    discreteReconstructedR0 t₀ I₀' N 2 < 0 :=
  (hN.discreteReconstructedR0_two_neg_iff hR₀ hI hI').mpr hR₂

/-- Patient-zero ($I_0' = 1$) cohort-underestimation negativity witness: when $N$ is generated by
$I_0 > 0$ with $R_0(0) = 0$ and $R_0(2) < R_0(1)^2 (I_0 - 1)$, reconstructing under the
single-index-case assumption $I_0' = 1$ yields $\widehat{R}_0(2) < 0$. -/
theorem IsDiscreteSingleCohortLinear.discreteReconstructedR0_two_neg_one {t₀ : ℤ} {I₀ : ℝ}
    {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) (hI : 0 < I₀) (hR₂ : R₀ 2 < R₀ 1 ^ 2 * (I₀ - 1)) :
    discreteReconstructedR0 t₀ 1 N 2 < 0 :=
  hN.discreteReconstructedR0_two_neg hR₀ hI zero_lt_one (by linarith)

/-- Universal small-$I_0'$ negativity phenomenon: for any single-cohort trajectory with $I_0 > 0$,
$R_0(0) = 0$, and $R_0(1) > 0$, there exists a threshold $\delta > 0$ such that every
underestimated cohort size $0 < I_0' < \delta$ produces $\widehat{R}_0(2) < 0$. -/
theorem IsDiscreteSingleCohortLinear.exists_reconstructedR0_two_neg {t₀ : ℤ}
    {I₀ : ℝ} {R₀ : ℕ → ℝ} {N : ℤ → ℝ} (hN : IsDiscreteSingleCohortLinear t₀ I₀ R₀ N)
    (hR₀ : R₀ 0 = 0) (hI : 0 < I₀) (hR₁ : 0 < R₀ 1) :
    ∃ δ > 0, ∀ I₀', 0 < I₀' → I₀' < δ → discreteReconstructedR0 t₀ I₀' N 2 < 0 := by
  have hden : 0 < |R₀ 2| + R₀ 1 ^ 2 := by positivity
  refine ⟨R₀ 1 ^ 2 * I₀ / (|R₀ 2| + R₀ 1 ^ 2), by positivity, ?_⟩
  intro I₀' hI' hlt
  refine hN.discreteReconstructedR0_two_neg hR₀ hI hI' ?_
  calc R₀ 2 * I₀'
      ≤ |R₀ 2| * I₀' := mul_le_mul_of_nonneg_right (le_abs_self (R₀ 2)) (le_of_lt hI')
    _ = I₀' * (|R₀ 2| + R₀ 1 ^ 2) - R₀ 1 ^ 2 * I₀' := by ring
    _ < R₀ 1 ^ 2 * I₀ - R₀ 1 ^ 2 * I₀' := sub_lt_sub_right ((lt_div_iff₀ hden).mp hlt) _
    _ = R₀ 1 ^ 2 * (I₀ - I₀') := by ring

end Reconstruction

end Papers.arxiv_2205_15634
