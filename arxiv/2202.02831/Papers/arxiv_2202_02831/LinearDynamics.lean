module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v1), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2202_02831.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Time-Varying Dynamics and Discrete Itô-Like Second-Moment Bounds

This module formalizes Appendix C.1 (`appendix.tex:230-378`) of `arXiv:2202.02831v1`:
the variation-of-constants formula for linear time-varying dynamics (`lemma:variations`), its
anticorrelated specialization (`cor:anti_variations`), the discrete Itô-like second-moment
identities for scalar dynamics (`prop:ito_discrete`), the constant-contraction geometric-series
limits and reversed monotonicity trend (`cor:ito_discrete_const`, `rmk:reversed trend`), and the
uniform `2 d σ^2` upper bound for both deterministic and adapted stochastic contractions in `[0, 1]`
(`prop:ito_discrete_all_rho`). All proofs use standard Lean axioms.

## Main declarations

* `matProd`: decreasing matrix product `A b * A (b - 1) * ... * A a` (with empty product `1`).
* `linearDynIterates`: matrix-valued linear time-varying recurrence `w_{k+1} = A_k w_k + ε_k`.
* `variation_of_constants`: Lemma C.1 (`lemma:variations`).
* `anti_variation_of_constants`, `anti_variation_of_constants_comm`,
  `anti_variation_of_constants_of_eq_one`: Corollary C.2 (`cor:anti_variations`) and its remark.
* `scalarDynIterates`, `scalarDynIterates_eq_linearDynIterates`, `scalar_variation_of_constants`,
  `scalar_anti_variation_of_constants`: scalar contraction dynamics `w_{k+1} = ρ_k w_k + ε_k`.
* `ito_discrete_anti`, `ito_discrete_std`: Proposition C.4 (`prop:ito_discrete`).
* `ito_discrete_const_anti`, `ito_discrete_const_anti_tendsto`, `ito_discrete_const_std`,
  `ito_discrete_const_std_tendsto`, `reversed_trend_anti_strictAntiOn`,
  `reversed_trend_std_strictMonoOn`: Corollary C.5 (`cor:ito_discrete_const`) and its remark.
* `nuSeq`, `nuSeq_zero`, `nuSeq_succ`, `nuSeq_le_one`, `ito_discrete_all_rho_deterministic`,
  `ito_discrete_all_rho_adapted_step`, `ito_discrete_all_rho_adapted`: Proposition C.7
  (`prop:ito_discrete_all_rho`).

## Source correspondence

Corresponds to Appendix C.1 (`appendix.tex:230-378`).

## Formalization Notes

1. In Corollary C.2 (`appendix.tex:260`), the factor `(A_{i+1} - I)` is written on the left of
   `∏_{j=i+2}^k A_j`; for non-commuting matrices the exact identity has `(A_{i+1} - I)` on the
   right (`anti_variation_of_constants`), while the paper's written order holds when the `A_j`
   pairwise commute (`anti_variation_of_constants_comm`), including scalar multiples of the
   identity.
2. In Corollary C.5 (`appendix.tex:306`), the finite-`k` anticorrelated numerator is printed as
   `1 - ρ^{2(k+1)}`; the exact geometric sum over `k` terms is `1 - ρ^{2k}`
   (`ito_discrete_const_anti`), which yields the same `k → ∞` limit `(2 / (1 + ρ)) d σ^2`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2202_02831

public section

/-! ### Ordered Matrix Products and Linear Time-Varying Dynamics -/

/-- Decreasing matrix product `A b * A (b - 1) * ... * A a` for `a ≤ b`, and `1` for `b < a`. -/
@[nolint defsWithUnderscore]
def matProd {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => if a = 0 then A 0 else 1
  | b + 1 => if a ≤ b + 1 then A (b + 1) * matProd A a b else 1

theorem matProd_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    matProd A a 0 = if a = 0 then A 0 else 1 := by rfl

theorem matProd_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) :
    matProd A a (b + 1) = if a ≤ b + 1 then A (b + 1) * matProd A a b else 1 := by rfl

@[simp]
theorem matProd_of_gt {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {a b : ℕ} (h : b < a) :
    matProd A a b = 1 := by
  cases b with
  | zero =>
    rw [matProd_zero]
    have ha : a ≠ 0 := by omega
    simp [ha]
  | succ b =>
    rw [matProd_succ]
    have hle : ¬ a ≤ b + 1 := by omega
    simp [hle]

@[simp]
theorem matProd_self {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    matProd A a a = A a := by
  cases a with
  | zero => simp [matProd_zero]
  | succ a =>
    rw [matProd_succ]
    simp

theorem matProd_succ_of_le {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {a b : ℕ}
    (h : a ≤ b + 1) :
    matProd A a (b + 1) = A (b + 1) * matProd A a b := by
  rw [matProd_succ, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

theorem matProd_succ_left {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) {a k : ℕ} (h : a ≤ k) :
    matProd A a k = matProd A (a + 1) k * A a := by
  induction k with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hak : a ≤ k := Nat.le_of_lt_succ hlt
      have ha1 : a + 1 ≤ k + 1 := Nat.succ_le_succ hak
      rw [matProd_succ_of_le A h, ih hak, matProd_succ_of_le A ha1, Matrix.mul_assoc]

theorem matProd_scalar {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (ρ : ℕ → ℝ)
    (hA : ∀ j, A j = ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) (a k : ℕ) :
    matProd A a k = (∏ j ∈ Finset.Icc a k, ρ j) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  induction k with
  | zero =>
    rw [matProd_zero]
    by_cases ha : a = 0
    · subst ha
      simp [hA 0]
    · have hemp : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [ha, hemp]
  | succ k ih =>
    by_cases hle : a ≤ k + 1
    · rw [matProd_succ_of_le A hle, ih, hA (k + 1), Finset.prod_Icc_succ_top hle]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
    · have hgt : k + 1 < a := Nat.lt_of_not_ge hle
      have hemp : Finset.Icc a (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [matProd_of_gt A hgt, hemp]
      simp

private lemma matProd_comm_left {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ j, B * A j = A j * B) (a k : ℕ) :
    B * matProd A a k = matProd A a k * B := by
  induction k with
  | zero =>
    rw [matProd_zero]
    split_ifs
    · exact hB 0
    · simp
  | succ k ih =>
    rw [matProd_succ]
    split_ifs
    · calc B * (A (k + 1) * matProd A a k)
          = (B * A (k + 1)) * matProd A a k := by rw [Matrix.mul_assoc]
        _ = (A (k + 1) * B) * matProd A a k := by rw [hB (k + 1)]
        _ = A (k + 1) * (B * matProd A a k) := by rw [Matrix.mul_assoc]
        _ = A (k + 1) * (matProd A a k * B) := by rw [ih]
        _ = (A (k + 1) * matProd A a k) * B := by rw [Matrix.mul_assoc]
    · simp

/-- Linear time-varying discrete dynamics `w_{k+1} = A_k w_k + ε_k`. -/
@[nolint defsWithUnderscore]
def linearDynIterates {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (ε : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => w₀
  | k + 1 => (A k).mulVec (linearDynIterates A w₀ ε k) + ε k

@[simp]
theorem linearDynIterates_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (ε : ℕ → Fin d → ℝ) :
    linearDynIterates A w₀ ε 0 = w₀ := by rfl

@[simp]
theorem linearDynIterates_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (ε : ℕ → Fin d → ℝ) (k : ℕ) :
    linearDynIterates A w₀ ε (k + 1) =
      (A k).mulVec (linearDynIterates A w₀ ε k) + ε k := by rfl

/-! ### Variation of Constants (Lemma C.1 and Corollary C.2) -/

private lemma mulVec_finset_sum {d : ℕ} {ι : Type*} (M : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (f : ι → Fin d → ℝ) :
    M.mulVec (∑ i ∈ s, f i) = ∑ i ∈ s, M.mulVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- **Variation of constants formula** (Lemma C.1, `lemma:variations`, `appendix.tex:236-252`):
for `w_{k+1} = A_k w_k + ε_k`,
`w_{k+1} = (∏_{j=0}^k A_j) w_0 + ∑_{i=0}^k (∏_{j=i+1}^k A_j) ε_i`. -/
theorem variation_of_constants {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (ε : ℕ → Fin d → ℝ) (k : ℕ) :
    linearDynIterates A w₀ ε (k + 1) =
      (matProd A 0 k).mulVec w₀ +
        ∑ i ∈ Finset.range (k + 1), (matProd A (i + 1) k).mulVec (ε i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [linearDynIterates_succ, ih, Matrix.mulVec_add, mulVec_finset_sum,
      Matrix.mulVec_mulVec, ← matProd_succ_of_le A (Nat.zero_le (k + 1)), add_assoc]
    congr 1
    symm
    rw [Finset.sum_range_succ, matProd_of_gt A (Nat.lt_succ_self (k + 1)), Matrix.one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [Matrix.mulVec_mulVec, ← matProd_succ_of_le A hi_le]

/-- **Anticorrelated variation of constants formula** (Corollary C.2, `cor:anti_variations`,
`appendix.tex:256-272`): for `ε_0 = ξ_0` and `ε_{k+1} = ξ_{k+1} - ξ_k`,
`w_{k+1} = (∏_{j=0}^k A_j) w_0 + ξ_k + ∑_{i=0}^{k-1} ((∏_{j=i+2}^k A_j) (A_{i+1} - I)) ξ_i`. -/
theorem anti_variation_of_constants {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (ξ : ℕ → Fin d → ℝ) (k : ℕ) :
    linearDynIterates A w₀ (antiNoiseIncrement ξ) (k + 1) =
      (matProd A 0 k).mulVec w₀ + ξ k +
        ∑ i ∈ Finset.range k, (matProd A (i + 2) k * (A (i + 1) - 1)).mulVec (ξ i) := by
  rw [variation_of_constants, add_assoc]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [antiNoiseIncrement_zero, antiNoiseIncrement_succ, Nat.zero_add]
  have hsplit :
      (∑ i ∈ Finset.range k, (matProd A (i + 1 + 1) k).mulVec (ξ (i + 1) - ξ i)) =
        (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) -
          ∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_sub]
  rw [hsplit]
  have hshift :
      (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) +
          (matProd A 1 k).mulVec (ξ 0) =
        (∑ i ∈ Finset.range k, (matProd A (i + 1) k).mulVec (ξ i)) + ξ k := by
    have h1 : ∑ i ∈ Finset.range (k + 1), (matProd A (i + 1) k).mulVec (ξ i) =
        (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) +
          (matProd A 1 k).mulVec (ξ 0) := by
      rw [Finset.sum_range_succ']
    have h2 : ∑ i ∈ Finset.range (k + 1), (matProd A (i + 1) k).mulVec (ξ i) =
        (∑ i ∈ Finset.range k, (matProd A (i + 1) k).mulVec (ξ i)) + ξ k := by
      rw [Finset.sum_range_succ, matProd_of_gt A (Nat.lt_succ_self k), Matrix.one_mulVec]
    rw [← h1, h2]
  have hrearr :
      (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) -
          (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i)) +
          (matProd A 1 k).mulVec (ξ 0) =
        ξ k + ∑ i ∈ Finset.range k,
          ((matProd A (i + 1) k).mulVec (ξ i) - (matProd A (i + 2) k).mulVec (ξ i)) := by
    calc (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) -
            (∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i)) +
            (matProd A 1 k).mulVec (ξ 0)
        = ((∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ (i + 1))) +
            (matProd A 1 k).mulVec (ξ 0)) -
            ∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i) := by abel
      _ = ((∑ i ∈ Finset.range k, (matProd A (i + 1) k).mulVec (ξ i)) + ξ k) -
            ∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i) := by rw [hshift]
      _ = ξ k + ((∑ i ∈ Finset.range k, (matProd A (i + 1) k).mulVec (ξ i)) -
            ∑ i ∈ Finset.range k, (matProd A (i + 2) k).mulVec (ξ i)) := by abel
      _ = ξ k + ∑ i ∈ Finset.range k,
            ((matProd A (i + 1) k).mulVec (ξ i) - (matProd A (i + 2) k).mulVec (ξ i)) := by
          rw [Finset.sum_sub_distrib]
  rw [hrearr]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [← Matrix.sub_mulVec, matProd_succ_left A hik, Matrix.mul_sub, Matrix.mul_one]

/-- Commuting variant of Corollary C.2 matching the left-factored order `(A_{i+1} - I) ∏ A_j`
written in `appendix.tex:260` when the matrices `A_j` pairwise commute. -/
theorem anti_variation_of_constants_comm {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hcomm : ∀ i j, A i * A j = A j * A i) (w₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) (k : ℕ) :
    linearDynIterates A w₀ (antiNoiseIncrement ξ) (k + 1) =
      (matProd A 0 k).mulVec w₀ + ξ k +
        ∑ i ∈ Finset.range k, ((A (i + 1) - 1) * matProd A (i + 2) k).mulVec (ξ i) := by
  rw [anti_variation_of_constants]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB : ∀ j, (A (i + 1) - 1) * A j = A j * (A (i + 1) - 1) := fun j ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm (i + 1) j]
  rw [matProd_comm_left A (A (i + 1) - 1) hB (i + 2) k]

/-- Remark after Corollary C.2 (`appendix.tex:273-275`): when `A_i = I` for all `i`,
anticorrelated noise telescopes completely so `w_{k+1} = w_0 + ξ_k`. -/
theorem anti_variation_of_constants_of_eq_one {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, A i = 1) (w₀ : Fin d → ℝ) (ξ : ℕ → Fin d → ℝ) (k : ℕ) :
    linearDynIterates A w₀ (antiNoiseIncrement ξ) (k + 1) = w₀ + ξ k := by
  rw [anti_variation_of_constants]
  have hprod : matProd A 0 k = 1 := by
    have hsc := matProd_scalar A (fun _ ↦ 1) (fun j ↦ by simp [hA j]) 0 k
    simpa using hsc
  simp [hprod, hA]

/-! ### Scalar Linear Dynamics on `Euc d` -/

/-- Scalar time-varying linear dynamics `w_{k+1} = ρ_k • w_k + ε_k` on `Euc d`. -/
@[nolint defsWithUnderscore]
def scalarDynIterates {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d) (ε : ℕ → Euc d) : ℕ → Euc d
  | 0 => w₀
  | k + 1 => ρ k • scalarDynIterates ρ w₀ ε k + ε k

@[simp]
theorem scalarDynIterates_zero {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d) (ε : ℕ → Euc d) :
    scalarDynIterates ρ w₀ ε 0 = w₀ := by rfl

@[simp]
theorem scalarDynIterates_succ {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d) (ε : ℕ → Euc d) (k : ℕ) :
    scalarDynIterates ρ w₀ ε (k + 1) = ρ k • scalarDynIterates ρ w₀ ε k + ε k := by rfl

/-- Identification of `scalarDynIterates ρ` with `linearDynIterates` for `A_j = ρ_j I`. -/
theorem scalarDynIterates_eq_linearDynIterates {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d)
    (ε : ℕ → Euc d) (k : ℕ) :
    WithLp.ofLp (scalarDynIterates ρ w₀ ε k) =
      linearDynIterates (fun j ↦ ρ j • (1 : Matrix (Fin d) (Fin d) ℝ))
        (WithLp.ofLp w₀) (fun j ↦ WithLp.ofLp (ε j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [scalarDynIterates_succ, linearDynIterates_succ, ih, Matrix.smul_mulVec]

private lemma Icc_zero_eq_range (k : ℕ) : Finset.Icc 0 k = Finset.range (k + 1) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
  omega

/-- Scalar variation-of-constants formula on `Euc d`. -/
theorem scalar_variation_of_constants {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d) (ε : ℕ → Euc d) (k : ℕ) :
    scalarDynIterates ρ w₀ ε (k + 1) =
      (∏ j ∈ Finset.range (k + 1), ρ j) • w₀ +
        ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc (i + 1) k, ρ j) • ε i := by
  apply WithLp.ofLp_injective
  rw [scalarDynIterates_eq_linearDynIterates, variation_of_constants]
  have hsc : ∀ a, matProd (fun j ↦ ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) a k =
      (∏ j ∈ Finset.Icc a k, ρ j) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun a ↦ matProd_scalar _ ρ (fun _ ↦ rfl) a k
  simp only [hsc, Matrix.smul_mulVec, Matrix.one_mulVec, Icc_zero_eq_range]
  ext m
  simp

/-- Scalar anticorrelated variation-of-constants formula on `Euc d`. -/
theorem scalar_anti_variation_of_constants {d : ℕ} (ρ : ℕ → ℝ) (w₀ : Euc d) (ξ : ℕ → Euc d)
    (k : ℕ) :
    scalarDynIterates ρ w₀ (antiNoiseIncrement ξ) (k + 1) =
      (∏ j ∈ Finset.range (k + 1), ρ j) • w₀ + ξ k +
        ∑ i ∈ Finset.range k, ((ρ (i + 1) - 1) * ∏ j ∈ Finset.Icc (i + 2) k, ρ j) • ξ i := by
  apply WithLp.ofLp_injective
  have hanti : (fun j ↦ WithLp.ofLp (antiNoiseIncrement ξ j)) =
      antiNoiseIncrement (fun j ↦ WithLp.ofLp (ξ j)) := by
    funext j
    cases j <;> simp [antiNoiseIncrement_zero, antiNoiseIncrement_succ]
  rw [scalarDynIterates_eq_linearDynIterates, hanti, anti_variation_of_constants]
  have hsc : ∀ a, matProd (fun j ↦ ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) a k =
      (∏ j ∈ Finset.Icc a k, ρ j) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun a ↦ matProd_scalar _ ρ (fun _ ↦ rfl) a k
  simp only [hsc, Icc_zero_eq_range]
  have hterm : ∀ i,
      (((∏ j ∈ Finset.Icc (i + 2) k, ρ j) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (ρ (i + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) - 1)).mulVec (WithLp.ofLp (ξ i)) =
        ((ρ (i + 1) - 1) * ∏ j ∈ Finset.Icc (i + 2) k, ρ j) • WithLp.ofLp (ξ i) := fun i ↦ by
    have hsub : ρ (i + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) - 1 =
        (ρ (i + 1) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [sub_smul, one_smul]
    rw [hsub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_comm]
  simp_rw [hterm, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext m
  simp

/-! ### Discrete Itô-Like Formula (Proposition C.4) -/

private lemma integrable_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Euc d}
    (hX_meas : AEStronglyMeasurable X μ) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable X μ := by
  refine ((integrable_const (1 : ℝ)).add hX_sq).mono' hX_meas ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖X ω‖ - 1)]

private lemma integrable_inner_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {X Y : Ω → Euc d}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := by
  refine (hX_sq.add hY_sq).mono' (hX_meas.inner hY_meas) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫_ℝ| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm (X ω) (Y ω)
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]

private lemma integral_norm_sq_add_sum_smul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    (v : Euc d) (n : ℕ) (c : ℕ → ℝ) :
    ∫ ω, ‖v + ∑ i ∈ Finset.range n, c i • ξ i ω‖ ^ 2 ∂μ =
      ‖v‖ ^ 2 + ∑ i ∈ Finset.range n, (c i) ^ 2 * ((d : ℝ) * σ ^ 2) := by
  have hξ_int : ∀ k, Integrable (ξ k) μ := fun k ↦
    integrable_of_integrable_norm_sq (hξ_meas k) (hξ_sq_int k)
  have hinner_int : ∀ i j, Integrable (fun ω ↦ ⟪ξ i ω, ξ j ω⟫_ℝ) μ := fun i j ↦
    integrable_inner_of_integrable_norm_sq (hξ_meas i) (hξ_meas j) (hξ_sq_int i) (hξ_sq_int j)
  have hv_int : ∀ i, Integrable (fun ω ↦ c i * ⟪v, ξ i ω⟫_ℝ) μ := fun i ↦
    ((innerSL ℝ v).integrable_comp (hξ_int i)).const_mul (c i)
  have hv_zero : ∀ i, ∫ ω, c i * ⟪v, ξ i ω⟫_ℝ ∂μ = 0 := fun i ↦ by
    rw [integral_const_mul]
    have h1 : ∫ ω, ⟪v, ξ i ω⟫_ℝ ∂μ = 0 := by
      change ∫ ω, innerSL ℝ v (ξ i ω) ∂μ = 0
      rw [(innerSL ℝ v).integral_comp_comm (hξ_int i), hξ_mean i, map_zero]
    rw [h1, mul_zero]
  have hexp : ∀ ω, ‖v + ∑ i ∈ Finset.range n, c i • ξ i ω‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (∑ i ∈ Finset.range n, c i * ⟪v, ξ i ω⟫_ℝ) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (c i * c j) * ⟪ξ i ω, ξ j ω⟫_ℝ := fun ω ↦ by
    rw [norm_add_sq_real, inner_sum]
    have h1 : ∑ i ∈ Finset.range n, ⟪v, c i • ξ i ω⟫_ℝ =
        ∑ i ∈ Finset.range n, c i * ⟪v, ξ i ω⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]
    have h2 : ‖∑ i ∈ Finset.range n, c i • ξ i ω‖ ^ 2 =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (c i * c j) * ⟪ξ i ω, ξ j ω⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1, h2]
  simp_rw [hexp]
  have hsum_v_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, c i * ⟪v, ξ i ω⟫_ℝ) μ :=
    integrable_finsetSum (Finset.range n) fun i _ ↦ hv_int i
  have h2_int : Integrable (fun ω ↦ 2 * ∑ i ∈ Finset.range n, c i * ⟪v, ξ i ω⟫_ℝ) μ :=
    hsum_v_int.const_mul 2
  have h12_int : Integrable (fun ω ↦ ‖v‖ ^ 2 + 2 * ∑ i ∈ Finset.range n, c i * ⟪v, ξ i ω⟫_ℝ) μ :=
    (integrable_const _).add h2_int
  have hsum_ij_int : Integrable
      (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (c i * c j) * ⟪ξ i ω, ξ j ω⟫_ℝ) μ :=
    integrable_finsetSum (Finset.range n) fun i _ ↦
      integrable_finsetSum (Finset.range n) fun j _ ↦ (hinner_int i j).const_mul (c i * c j)
  rw [integral_add h12_int hsum_ij_int,
    integral_add (integrable_const _) h2_int, integral_const,
    integral_const_mul, integral_finsetSum (Finset.range n) (fun i _ ↦ hv_int i)]
  simp only [probReal_univ, one_smul, hv_zero, Finset.sum_const_zero, mul_zero, add_zero]
  congr 1
  rw [integral_finsetSum (Finset.range n) fun i _ ↦
    integrable_finsetSum (Finset.range n) fun j _ ↦ (hinner_int i j).const_mul (c i * c j)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum (Finset.range n) fun j _ ↦ (hinner_int i j).const_mul (c i * c j)]
  rw [Finset.sum_eq_single i]
  · rw [integral_const_mul]
    simp_rw [real_inner_self_eq_norm_sq]
    rw [hξ_var i, ← sq]
  · intro j _ hji
    rw [integral_const_mul, hξ_uncorr i j hji.symm, mul_zero]
  · intro hni
    exact (hni hi).elim

/-- **Proposition C.4 — anticorrelated case** (`prop:ito_discrete`, `appendix.tex:280-284`):
for uncorrelated zero-mean noise `ξ` with `𝔼[‖ξ_k‖^2] = d σ^2`, deterministic `ρ : ℕ → ℝ`, and
anticorrelated increments `ε_0 = ξ_0`, `ε_{k+1} = ξ_{k+1} - ξ_k`,
`𝔼[‖w_{k+1}‖^2] = (∏_{j=0}^k ρ_j^2) ‖w_0‖^2 +
  (1 + ∑_{i=0}^{k-1} (1 - ρ_{i+1})^2 ∏_{j=i+2}^k ρ_j^2) d σ^2`. -/
theorem ito_discrete_anti {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    (ρ : ℕ → ℝ) (w₀ : Euc d) (k : ℕ) :
    ∫ ω, ‖scalarDynIterates ρ w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ =
      (∏ j ∈ Finset.range (k + 1), (ρ j) ^ 2) * ‖w₀‖ ^ 2 +
        (1 + ∑ i ∈ Finset.range k,
          (1 - ρ (i + 1)) ^ 2 * ∏ j ∈ Finset.Icc (i + 2) k, (ρ j) ^ 2) * ((d : ℝ) * σ ^ 2) := by
  let c : ℕ → ℝ := fun i ↦
    if i < k then (ρ (i + 1) - 1) * ∏ j ∈ Finset.Icc (i + 2) k, ρ j else 1
  have hform : ∀ ω, scalarDynIterates ρ w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) =
      (∏ j ∈ Finset.range (k + 1), ρ j) • w₀ + ∑ i ∈ Finset.range (k + 1), c i • ξ i ω := by
    intro ω
    rw [scalar_anti_variation_of_constants, Finset.sum_range_succ, add_assoc]
    have hck : c k = 1 := by simp [c]
    rw [hck, one_smul, add_comm (ξ k ω)]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < k := Finset.mem_range.mp hi
    simp [c, hilt]
  simp_rw [hform]
  rw [integral_norm_sq_add_sum_smul hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var]
  congr 1
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.prod_pow]
  · rw [Finset.sum_range_succ, add_comm, add_mul, one_mul, Finset.sum_mul]
    have hck : c k = 1 := by simp [c]
    rw [hck, one_pow, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < k := Finset.mem_range.mp hi
    simp only [c, hilt, ↓reduceIte, mul_pow, Finset.prod_pow]
    have hsq : (ρ (i + 1) - 1) ^ 2 = (1 - ρ (i + 1)) ^ 2 := by ring
    rw [hsq]

/-- **Proposition C.4 — standard uncorrelated case** (`prop:ito_discrete`, `appendix.tex:285-288`):
for uncorrelated zero-mean noise `ξ` with `𝔼[‖ξ_k‖^2] = d σ^2`, deterministic `ρ : ℕ → ℝ`, and
standard increments `ε_k = ξ_k`,
`𝔼[‖w_{k+1}‖^2] = (∏_{j=0}^k ρ_j^2) ‖w_0‖^2 + (∑_{i=0}^k ∏_{j=i+1}^k ρ_j^2) d σ^2`. -/
theorem ito_discrete_std {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    (ρ : ℕ → ℝ) (w₀ : Euc d) (k : ℕ) :
    ∫ ω, ‖scalarDynIterates ρ w₀ (fun j ↦ ξ j ω) (k + 1)‖ ^ 2 ∂μ =
      (∏ j ∈ Finset.range (k + 1), (ρ j) ^ 2) * ‖w₀‖ ^ 2 +
        (∑ i ∈ Finset.range (k + 1), ∏ j ∈ Finset.Icc (i + 1) k, (ρ j) ^ 2) *
          ((d : ℝ) * σ ^ 2) := by
  simp_rw [scalar_variation_of_constants]
  rw [integral_norm_sq_add_sum_smul hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var]
  congr 1
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.prod_pow]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_pow]

/-! ### Constant Contraction and Reversed Trend (Corollary C.5 & Remark) -/

private lemma sum_prod_Icc_sq_anti {ρ : ℝ} (hρ : 1 - ρ ^ 2 ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∏ _j ∈ Finset.Icc (i + 2) k, ρ ^ 2 =
      (1 - ρ ^ (2 * k)) / (1 - ρ ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hemp : Finset.Icc (k + 2) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have hsplit : ∑ i ∈ Finset.range k, ∏ _j ∈ Finset.Icc (i + 2) (k + 1), ρ ^ 2 =
        (∑ i ∈ Finset.range k, ∏ _j ∈ Finset.Icc (i + 2) k, ρ ^ 2) * ρ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i + 2 ≤ k + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [Finset.prod_Icc_succ_top hle]
    rw [hsplit, hemp, Finset.prod_empty, ih]
    field_simp [hρ]
    have hpow : ρ ^ (2 * (k + 1)) = ρ ^ (2 * k) * ρ ^ 2 := by ring
    linarith

private lemma sum_prod_Icc_sq_std {ρ : ℝ} (hρ : 1 - ρ ^ 2 ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ∏ _j ∈ Finset.Icc (i + 1) k, ρ ^ 2 =
      (1 - ρ ^ (2 * (k + 1))) / (1 - ρ ^ 2) := by
  induction k with
  | zero =>
    simp [div_self hρ]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hemp : Finset.Icc (k + 2) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have hsplit : ∑ i ∈ Finset.range (k + 1), ∏ _j ∈ Finset.Icc (i + 1) (k + 1), ρ ^ 2 =
        (∑ i ∈ Finset.range (k + 1), ∏ _j ∈ Finset.Icc (i + 1) k, ρ ^ 2) * ρ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i + 1 ≤ k + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [Finset.prod_Icc_succ_top hle]
    rw [hsplit, hemp, Finset.prod_empty, ih]
    field_simp [hρ]
    have hpow : ρ ^ (2 * (k + 2)) = ρ ^ (2 * (k + 1)) * ρ ^ 2 := by ring
    linarith

/-- **Corollary C.5 — finite-`k` anticorrelated formula** (`cor:ito_discrete_const`,
`appendix.tex:302-308`) with the exact finite-`k` geometric numerator `1 - ρ^(2k)`. -/
theorem ito_discrete_const_anti {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (w₀ : Euc d) (k : ℕ) :
    ∫ ω, ‖scalarDynIterates (fun _ ↦ ρ) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ =
      ρ ^ (2 * (k + 1)) * ‖w₀‖ ^ 2 +
        (1 + (1 - ρ) ^ 2 * (1 - ρ ^ (2 * k)) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2) := by
  have hρ_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  rw [ito_discrete_anti hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var]
  rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← Finset.mul_sum,
    sum_prod_Icc_sq_anti hρ_ne k, mul_div_assoc]

/-- **Corollary C.5 — asymptotic anticorrelated limit** (`cor:ito_discrete_const`,
`appendix.tex:306`): `𝔼[‖w_{k+1}‖^2] → (2 / (1 + ρ)) d σ^2`. -/
theorem ito_discrete_const_anti_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (w₀ : Euc d) :
    Tendsto
      (fun k ↦ ∫ ω,
        ‖scalarDynIterates (fun _ ↦ ρ) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ)
      atTop (𝓝 ((2 / (1 + ρ)) * ((d : ℝ) * σ ^ 2))) := by
  simp_rw [ito_discrete_const_anti hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var hρ w₀]
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ (2 * k)) atTop (𝓝 0) := by
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ2_lt
  have hpow1 : Tendsto (fun k : ℕ ↦ ρ ^ (2 * (k + 1))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ρ ^ (2 * (k + 1))) = fun k ↦ ρ ^ (2 * k) * ρ ^ 2 := by
      ext k; rw [mul_add, mul_one, pow_add]
    rw [heq]
    simpa using hpow.mul_const (ρ ^ 2)
  have hlim : Tendsto
      (fun k : ℕ ↦ ρ ^ (2 * (k + 1)) * ‖w₀‖ ^ 2 +
        (1 + (1 - ρ) ^ 2 * (1 - ρ ^ (2 * k)) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2))
      atTop
      (𝓝 (0 * ‖w₀‖ ^ 2 + (1 + (1 - ρ) ^ 2 * (1 - 0) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2))) :=
    (hpow1.mul_const _).add
      ((((tendsto_const_nhds.sub hpow).const_mul ((1 - ρ) ^ 2)).div_const (1 - ρ ^ 2)).const_add 1
        |>.mul_const _)
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have h2 : 1 + ρ ≠ 0 := by linarith [hρ.1]
  have halg : 0 * ‖w₀‖ ^ 2 + (1 + (1 - ρ) ^ 2 * (1 - 0) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2) =
      (2 / (1 + ρ)) * ((d : ℝ) * σ ^ 2) := by
    have hfrac : 1 + (1 - ρ) ^ 2 * (1 - 0) / (1 - ρ ^ 2) = 2 / (1 + ρ) := by
      field_simp [h1, h2]
      ring
    rw [zero_mul, zero_add, hfrac]
  rwa [halg] at hlim

/-- **Corollary C.5 — finite-`k` standard uncorrelated formula** (`cor:ito_discrete_const`,
`appendix.tex:309-313`). -/
theorem ito_discrete_const_std {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (w₀ : Euc d) (k : ℕ) :
    ∫ ω, ‖scalarDynIterates (fun _ ↦ ρ) w₀ (fun j ↦ ξ j ω) (k + 1)‖ ^ 2 ∂μ =
      ρ ^ (2 * (k + 1)) * ‖w₀‖ ^ 2 +
        ((1 - ρ ^ (2 * (k + 1))) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2) := by
  have hρ_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  rw [ito_discrete_std hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var]
  rw [Finset.prod_const, Finset.card_range, ← pow_mul, sum_prod_Icc_sq_std hρ_ne k]

/-- **Corollary C.5 — asymptotic standard uncorrelated limit** (`cor:ito_discrete_const`,
`appendix.tex:312`): `𝔼[‖w_{k+1}‖^2] → (1 / (1 - ρ^2)) d σ^2`. -/
theorem ito_discrete_const_std_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (w₀ : Euc d) :
    Tendsto
      (fun k ↦ ∫ ω, ‖scalarDynIterates (fun _ ↦ ρ) w₀ (fun j ↦ ξ j ω) (k + 1)‖ ^ 2 ∂μ)
      atTop (𝓝 ((1 / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2))) := by
  simp_rw [ito_discrete_const_std hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var hρ w₀]
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ (2 * k)) atTop (𝓝 0) := by
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ2_lt
  have hpow1 : Tendsto (fun k : ℕ ↦ ρ ^ (2 * (k + 1))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ρ ^ (2 * (k + 1))) = fun k ↦ ρ ^ (2 * k) * ρ ^ 2 := by
      ext k; rw [mul_add, mul_one, pow_add]
    rw [heq]
    simpa using hpow.mul_const (ρ ^ 2)
  have hlim : Tendsto
      (fun k : ℕ ↦ ρ ^ (2 * (k + 1)) * ‖w₀‖ ^ 2 +
        ((1 - ρ ^ (2 * (k + 1))) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2))
      atTop
      (𝓝 (0 * ‖w₀‖ ^ 2 + ((1 - 0) / (1 - ρ ^ 2)) * ((d : ℝ) * σ ^ 2))) :=
    (hpow1.mul_const _).add (((tendsto_const_nhds.sub hpow1).div_const (1 - ρ ^ 2)).mul_const _)
  simpa using hlim

/-- Remark `rmk:reversed trend` (`appendix.tex:320-323`): the asymptotic anticorrelated variance
multiplier `2 / (1 + ρ)` is strictly decreasing on `(0, 1)`. -/
theorem reversed_trend_anti_strictAntiOn :
    StrictAntiOn (fun ρ : ℝ ↦ 2 / (1 + ρ)) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have ha' : 0 < 1 + a := by linarith [ha.1]
  have hb' : 0 < 1 + b := by linarith [hb.1]
  exact div_lt_div_of_pos_left (by norm_num) ha' (by linarith)

/-- Remark `rmk:reversed trend` (`appendix.tex:320-323`): the asymptotic uncorrelated variance
multiplier `1 / (1 - ρ ^ 2)` is strictly increasing on `(0, 1)`. -/
theorem reversed_trend_std_strictMonoOn :
    StrictMonoOn (fun ρ : ℝ ↦ 1 / (1 - ρ ^ 2)) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have ha' : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb' : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hlt : 1 - b ^ 2 < 1 - a ^ 2 := by nlinarith [ha.1, hb.1]
  exact div_lt_div_of_pos_left zero_lt_one hb' hlt

/-! ### Uniform `2 d σ^2` Bound for All Contractions in `[0, 1]` (Proposition C.7) -/

/-- Auxiliary sequence `ν_k = ∑_{i=0}^{k-1} (1 - ρ_{i+1})^2 ∏_{j=i+2}^k ρ_j^2` from the proof
of Proposition C.7 (`appendix.tex:357`). -/
@[nolint defsWithUnderscore]
def nuSeq (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (1 - ρ (i + 1)) ^ 2 * ∏ j ∈ Finset.Icc (i + 2) k, (ρ j) ^ 2

@[simp]
theorem nuSeq_zero (ρ : ℕ → ℝ) : nuSeq ρ 0 = 0 := by
  simp [nuSeq]

theorem nuSeq_succ (ρ : ℕ → ℝ) (k : ℕ) :
    nuSeq ρ (k + 1) = (ρ (k + 1)) ^ 2 * nuSeq ρ k + (1 - ρ (k + 1)) ^ 2 := by
  unfold nuSeq
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hemp : Finset.Icc (k + 2) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.prod_empty, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i + 2 ≤ k + 1 := by
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.prod_Icc_succ_top hle]
  ring

theorem nuSeq_le_one {ρ : ℕ → ℝ} (hρ : ∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    nuSeq ρ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nuSeq_succ]
    have h0 : 0 ≤ ρ (k + 1) := (hρ (k + 1)).1
    have h1 : ρ (k + 1) ≤ 1 := (hρ (k + 1)).2
    nlinarith [sq_nonneg (ρ (k + 1))]

/-- **Proposition C.7 — deterministic contraction case** (`prop:ito_discrete_all_rho`,
`appendix.tex:342-376`): for any deterministic sequence `ρ_j ∈ [0, 1]` whose squared product
vanishes as `k → ∞`, `limsup_{k → ∞} 𝔼[‖w_{k+1}‖^2] ≤ 2 d σ^2`. -/
theorem ito_discrete_all_rho_deterministic {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_uncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂μ = 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2)
    {ρ : ℕ → ℝ} (hρ : ∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1)
    (hprod : Tendsto (fun k ↦ ∏ j ∈ Finset.range (k + 1), (ρ j) ^ 2) atTop (𝓝 0))
    (w₀ : Euc d) :
    Filter.limsup
      (fun k ↦ ∫ ω,
        ‖scalarDynIterates ρ w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ)
      atTop ≤ 2 * (d : ℝ) * σ ^ 2 := by
  let f : ℕ → ℝ := fun k ↦
    ∫ ω, ‖scalarDynIterates ρ w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ
  let g : ℕ → ℝ := fun k ↦ (∏ j ∈ Finset.range (k + 1), (ρ j) ^ 2) * ‖w₀‖ ^ 2 + 2 * (d : ℝ) * σ ^ 2
  have hle : ∀ k, f k ≤ g k := fun k ↦ by
    change ∫ ω, ‖scalarDynIterates ρ w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ ≤ _
    rw [ito_discrete_anti hξ_meas hξ_sq_int hξ_mean hξ_uncorr hξ_var]
    have hnu : nuSeq ρ k ≤ 1 := nuSeq_le_one hρ k
    have hD : 0 ≤ (d : ℝ) * σ ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg σ)
    have h1 : (1 + nuSeq ρ k) * ((d : ℝ) * σ ^ 2) ≤ 2 * (d : ℝ) * σ ^ 2 := by
      have : (1 + nuSeq ρ k) * ((d : ℝ) * σ ^ 2) ≤ 2 * ((d : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hD
      linarith
    have heq : (∑ i ∈ Finset.range k,
        (1 - ρ (i + 1)) ^ 2 * ∏ j ∈ Finset.Icc (i + 2) k, (ρ j) ^ 2) = nuSeq ρ k := rfl
    rw [heq]
    dsimp only [g]
    linarith
  have hnn : ∀ k, 0 ≤ f k := fun k ↦
    integral_nonneg fun ω ↦ sq_nonneg _
  have hg_lim : Tendsto g atTop (𝓝 (2 * (d : ℝ) * σ ^ 2)) := by
    have h := (hprod.mul_const (‖w₀‖ ^ 2)).add_const (2 * (d : ℝ) * σ ^ 2)
    simpa [g] using h
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall hnn)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop g := hg_lim.isBoundedUnder_le
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcob hbdd).trans_eq
    hg_lim.limsup_eq

private lemma norm_sq_convex_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y : E) :
    ‖r • x + (1 - r) • y‖ ^ 2 ≤ r * ‖x‖ ^ 2 + (1 - r) * ‖y‖ ^ 2 := by
  have hid : r * ‖x‖ ^ 2 + (1 - r) * ‖y‖ ^ 2 - ‖r • x + (1 - r) • y‖ ^ 2 =
      r * (1 - r) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr0,
      Real.norm_of_nonneg (sub_nonneg.mpr hr1), real_inner_smul_left, real_inner_smul_right]
    ring
  have hnn : 0 ≤ r * (1 - r) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1)) (sq_nonneg _)
  linarith

private lemma measurable_adapted_anti_iterates {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d} (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    {ρ : ℕ → Ω → ℝ} (hρ_meas : ∀ j, Measurable (ρ j)) (w₀ : Euc d) (k : ℕ) :
    Measurable (fun ω ↦
      scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) k) := by
  induction k with
  | zero =>
    simp only [scalarDynIterates_zero]
    exact measurable_const
  | succ k ih =>
    simp only [scalarDynIterates_succ]
    refine ((hρ_meas k).smul ih).add ?_
    cases k with
    | zero =>
      simp only [antiNoiseIncrement_zero]
      exact hξ.measurable_vec 0
    | succ k =>
      simp only [antiNoiseIncrement_succ]
      exact (hξ.measurable_vec (k + 1)).sub (hξ.measurable_vec k)

private lemma ae_norm_sq_adapted_z_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d} (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    {ρ : ℕ → Ω → ℝ} (hρ_mem : ∀ j, ∀ᵐ ω ∂μ, ρ j ω ∈ Set.Icc (0 : ℝ) 1) (w₀ : Euc d) (k : ℕ) :
    ∀ᵐ ω ∂μ,
      ‖scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) -
          ξ k ω‖ ^ 2 ≤
        (∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2 := by
  induction k with
  | zero =>
    filter_upwards [hρ_mem 0] with ω h0
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [scalarDynIterates_succ, scalarDynIterates_zero, antiNoiseIncrement_zero,
      add_sub_cancel_right, hemp, Finset.prod_empty, one_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hsq : (ρ 0 ω) ^ 2 ≤ 1 := by nlinarith [h0.1, h0.2]
    have hD : 0 ≤ (d : ℝ) * σ ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg σ)
    nlinarith [sq_nonneg ‖w₀‖]
  | succ k ih =>
    filter_upwards [ih, hρ_mem (k + 1), hξ.ae_norm_sq k] with ω hih hρk hξk
    set w := scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω))
    have hconv : w (k + 2) - ξ (k + 1) ω =
        ρ (k + 1) ω • (w (k + 1) - ξ k ω) + (1 - ρ (k + 1) ω) • (-ξ k ω) := by
      simp only [w, scalarDynIterates_succ, antiNoiseIncrement_succ]
      rw [smul_sub, sub_smul, one_smul, smul_neg]
      abel
    rw [hconv]
    have hle1 := norm_sq_convex_le hρk.1 hρk.2 (w (k + 1) - ξ k ω) (-ξ k ω)
    rw [norm_neg, hξk] at hle1
    have hle2 : ρ (k + 1) ω * ‖w (k + 1) - ξ k ω‖ ^ 2 ≤
        ρ (k + 1) ω * ((∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2) :=
      mul_le_mul_of_nonneg_left hih hρk.1
    have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), ρ j ω =
        (∏ j ∈ Finset.Icc 1 k, ρ j ω) * ρ (k + 1) ω :=
      Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)) (fun j ↦ ρ j ω)
    rw [hprod]
    linarith

private lemma prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨mul_nonneg hfa.1 hfs.1, by nlinarith [hfa.1, hfa.2, hfs.1, hfs.2]⟩

/-- **Proposition C.7 — finite-`k` bound for adapted stochastic contractions**
(`prop:ito_discrete_all_rho`, `appendix.tex:342-376`): for symmetric Bernoulli noise `ξ` and any
measurable adapted contraction sequence `ρ_j ∈ [0, 1]` such that `z_{k+1} = w_{k+1} - ξ_k` is
independent of `ξ_k`,
`𝔼[‖w_{k+1}‖^2] ≤ 𝔼[∏_{j=1}^k ρ_j] ‖w_0‖^2 + 2 d σ^2`. -/
theorem ito_discrete_all_rho_adapted_step {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    {ρ : ℕ → Ω → ℝ} (hρ_meas : ∀ j, Measurable (ρ j))
    (hρ_mem : ∀ j, ∀ᵐ ω ∂μ, ρ j ω ∈ Set.Icc (0 : ℝ) 1)
    (w₀ : Euc d) (k : ℕ)
    (hind : IndepFun
      (fun ω ↦ scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) -
        ξ k ω)
      (ξ k) μ) :
    ∫ ω, ‖scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2
        ∂μ ≤
      (∫ ω, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∂μ) * ‖w₀‖ ^ 2 + 2 * (d : ℝ) * σ ^ 2 := by
  let z : Ω → Euc d := fun ω ↦
    scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) - ξ k ω
  have hz_meas : Measurable z :=
    (measurable_adapted_anti_iterates hξ hρ_meas w₀ (k + 1)).sub (hξ.measurable_vec k)
  have hprod_meas : Measurable (fun ω ↦ ∏ j ∈ Finset.Icc 1 k, ρ j ω) :=
    Finset.measurable_prod (Finset.Icc 1 k) fun j _ ↦ hρ_meas j
  have hprod_ae : ∀ᵐ ω ∂μ, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∈ Set.Icc (0 : ℝ) 1 := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 k, ρ j ω ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hρ_mem j
    filter_upwards [hall] with ω hω
    exact prod_mem_Icc_zero_one (Finset.Icc 1 k) (fun j ↦ ρ j ω) hω
  have hprod_int : Integrable (fun ω ↦ ∏ j ∈ Finset.Icc 1 k, ρ j ω) μ := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hprod_ae] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hz_ae : ∀ᵐ ω ∂μ, ‖z ω‖ ^ 2 ≤
      (∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2 :=
    ae_norm_sq_adapted_z_le hξ hρ_mem w₀ k
  have hz_sq_bdd : ∀ᵐ ω ∂μ, ‖‖z ω‖ ^ 2‖ ≤ ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2 := by
    filter_upwards [hz_ae, hprod_ae] with ω h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmul : (∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 ≤ 1 * ‖w₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h2.2 (sq_nonneg _)
    linarith
  have hz_sq_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2) μ :=
    Integrable.of_bound (hz_meas.norm.pow_const 2).aestronglyMeasurable
      (‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2) hz_sq_bdd
  have hz_int : Integrable z μ :=
    integrable_of_integrable_norm_sq hz_meas.aestronglyMeasurable hz_sq_int
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ := by
    refine Integrable.of_bound ((hξ.measurable_vec k).norm.pow_const 2).aestronglyMeasurable
      ((d : ℝ) * σ ^ 2) ?_
    filter_upwards [hξ.ae_norm_sq k] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), hω]
  have hinner_int : Integrable (fun ω ↦ ⟪z ω, ξ k ω⟫_ℝ) μ :=
    integrable_inner_of_integrable_norm_sq hz_meas.aestronglyMeasurable
      (hξ.measurable_vec k).aestronglyMeasurable hz_sq_int hξ_sq_int
  have hsplit : ∀ ω,
      ‖scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 =
        ‖z ω‖ ^ 2 + 2 * ⟪z ω, ξ k ω⟫_ℝ + ‖ξ k ω‖ ^ 2 := fun ω ↦ by
    have hw : scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) =
        z ω + ξ k ω := by simp [z]
    rw [hw, norm_add_sq_real]
  have h2_int : Integrable (fun ω ↦ 2 * ⟪z ω, ξ k ω⟫_ℝ) μ := hinner_int.const_mul 2
  have h12_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2 + 2 * ⟪z ω, ξ k ω⟫_ℝ) μ := hz_sq_int.add h2_int
  simp_rw [hsplit]
  rw [integral_add h12_int hξ_sq_int, integral_add hz_sq_int h2_int, integral_const_mul,
    hξ.integral_inner_eq_zero_of_indepFun hz_meas hz_int hind, mul_zero, add_zero,
    hξ.integral_norm_sq k]
  have hz_int_le : ∫ ω, ‖z ω‖ ^ 2 ∂μ ≤
      (∫ ω, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∂μ) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2 := by
    have hrhs_int : Integrable
        (fun ω ↦ (∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2) μ :=
      (hprod_int.mul_const _).add (integrable_const _)
    calc ∫ ω, ‖z ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((∏ j ∈ Finset.Icc 1 k, ρ j ω) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2) ∂μ :=
          integral_mono_ae hz_sq_int hrhs_int hz_ae
      _ = (∫ ω, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∂μ) * ‖w₀‖ ^ 2 + (d : ℝ) * σ ^ 2 := by
          rw [integral_add (hprod_int.mul_const _) (integrable_const _), integral_mul_const,
            integral_const]
          simp
  linarith

/-- **Proposition C.7 — adapted stochastic contraction limit bound** (`prop:ito_discrete_all_rho`,
`appendix.tex:342-376`): for symmetric Bernoulli noise `ξ` and any measurable adapted contraction
sequence `ρ_j ∈ [0, 1]` with `𝔼[∏_{j=1}^k ρ_j] → 0`,
`limsup_{k → ∞} 𝔼[‖w_{k+1}‖^2] ≤ 2 d σ^2`. -/
theorem ito_discrete_all_rho_adapted {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    {ρ : ℕ → Ω → ℝ} (hρ_meas : ∀ j, Measurable (ρ j))
    (hρ_mem : ∀ j, ∀ᵐ ω ∂μ, ρ j ω ∈ Set.Icc (0 : ℝ) 1)
    (w₀ : Euc d)
    (hind : ∀ k, IndepFun
      (fun ω ↦ scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1) -
        ξ k ω)
      (ξ k) μ)
    (hprod : Tendsto (fun k ↦ ∫ ω, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∂μ) atTop (𝓝 0)) :
    Filter.limsup
      (fun k ↦ ∫ ω,
        ‖scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2
          ∂μ)
      atTop ≤ 2 * (d : ℝ) * σ ^ 2 := by
  let f : ℕ → ℝ := fun k ↦
    ∫ ω, ‖scalarDynIterates (fun j ↦ ρ j ω) w₀ (antiNoiseIncrement (fun j ↦ ξ j ω)) (k + 1)‖ ^ 2 ∂μ
  let g : ℕ → ℝ := fun k ↦
    (∫ ω, ∏ j ∈ Finset.Icc 1 k, ρ j ω ∂μ) * ‖w₀‖ ^ 2 + 2 * (d : ℝ) * σ ^ 2
  have hle : ∀ k, f k ≤ g k := fun k ↦
    ito_discrete_all_rho_adapted_step hξ hρ_meas hρ_mem w₀ k (hind k)
  have hnn : ∀ k, 0 ≤ f k := fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hg_lim : Tendsto g atTop (𝓝 (2 * (d : ℝ) * σ ^ 2)) := by
    have h := (hprod.mul_const (‖w₀‖ ^ 2)).add_const (2 * (d : ℝ) * σ ^ 2)
    simpa [g] using h
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall hnn)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop g := hg_lim.isBoundedUnder_le
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcob hbdd).trans_eq
    hg_lim.limsup_eq

end

end Papers.arxiv_2202_02831
