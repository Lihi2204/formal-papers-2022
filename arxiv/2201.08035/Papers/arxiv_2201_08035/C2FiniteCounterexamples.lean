module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v1),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08035.C2FiniteGenFunc
public import Mathlib.Basic.Complex.BigOperators

import PaperLib.Algebra.LinearRecurrence.Decimation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# Counterexamples for Cauchy Products and $DC$-Finite Generating Series of $C^2$-Finite Sequences

This module formalizes concrete counterexamples over $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$
concerning closure under Cauchy convolution and the generating-function converse for $C^2$-finite
sequences from Tipaluck Krityakierne and Thotsaporn Aek Thanatipanonda, *"Ansatz in a Nutshell:
A comprehensive step-by-step guide to polynomial, $C$-finite, holonomic, and $C^2$-finite
sequences"* (`arXiv:2201.08035v1`), under standard Lean axioms.

Specifically:
1. The Gaussian-type sequences $a_n = 2^{n^2}$ (`twoPowSqSeq`) and $b_n = 3^{n^2}$
   (`threePowSqSeq`) are $C^2$-finite of order $1$ and degree $0$ ($a_{n+1} - 2 \cdot 4^n a_n = 0$
   and $b_{n+1} - 3 \cdot 9^n b_n = 0$), yet their Cauchy product
   $c_n = \sum_{j=0}^n 2^{j^2} 3^{(n-j)^2}$ satisfies no linear recurrence with $C$-finite
   coefficients over $\mathbb{C}$ whose leading coefficient is nonzero infinitely often. In
   particular, $c_n$ is not $C^2$-finite over $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$.
2. Aerating $(c_m)_{m \ge 0}$ at even indices produces $e_{2m} = c_m$, $e_{2m+1} = 0$, whose
   formal power series $f(X) = \sum_{m \ge 0} c_m X^{2m}$ is even and therefore satisfies the
   order-$0$ homogeneous $DC$-finite equation $f(X) - f(-X) = 0$ as well as the order-$r$
   homogeneous $DC$-finite equation $\frac{d^r}{dX^r}(f(X)) - \frac{d^r}{dX^r}(f(-X)) = 0$ for
   every $r \ge 0$, while $(e_n)_{n \ge 0}$ is not $C^2$-finite of any order over $\mathbb{Q}$,
   $\mathbb{R}$, or $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2201_08035.threePowSqSeq`, `Papers.arxiv_2201_08035.cauchyTwoThreePowSq`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrder_one_threePowSqSeq`,
  `Papers.arxiv_2201_08035.isC2FiniteSeq_threePowSqSeq`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_threePowSqSeq`.
* `Papers.arxiv_2201_08035.not_exists_infinite_cFinite_rec_cauchyTwoThreePowSq_complex`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_cauchyTwoThreePowSq_complex`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_cauchyTwoThreePowSq_real`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_cauchyTwoThreePowSq_rat`,
  `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_complex`,
  `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_real`,
  `Papers.arxiv_2201_08035.counterexample_c2close_cauchy_rat`.
* `Papers.arxiv_2201_08035.evenCauchyTwoThreePowSq`,
  `Papers.arxiv_2201_08035.isDCFiniteHomogEq_evenCauchyTwoThreePowSq`,
  `Papers.arxiv_2201_08035.isDCFiniteHomogEq_zero_evenCauchyTwoThreePowSq`,
  `Papers.arxiv_2201_08035.isDCFiniteHomogEq_one_evenCauchyTwoThreePowSq`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_evenCauchyTwoThreePowSq_complex`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_evenCauchyTwoThreePowSq_real`,
  `Papers.arxiv_2201_08035.not_isC2FiniteSeq_evenCauchyTwoThreePowSq_rat`,
  `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_complex`,
  `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_real`,
  `Papers.arxiv_2201_08035.counterexample_conv_c2finite_all_orders_rat`.

## Source correspondence

* Section `\label{sec:C2}`, Item 5, Theorem `\label{c2close}`(iii) (line 1966): Cauchy-product
  counterexample `cauchyTwoThreePowSq` (`counterexample_c2close_cauchy_rat`,
  `counterexample_c2close_cauchy_complex`).
* Section `\label{sec:C2}`, Item 4, Theorem `\label{thm:conv_c2finite}` (lines 1919–1953):
  all-orders generating-function converse counterexample `evenCauchyTwoThreePowSq`
  (`counterexample_conv_c2finite_all_orders_rat`,
  `counterexample_conv_c2finite_all_orders_complex`).
-/

public section

open Filter Polynomial Topology
open scoped BigOperators PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### Part 1: Concrete Gaussian-exponent sequences and their $C^2$-finiteness -/

section ConcreteSequences

/-- The sequence $b_n = 3^{n^2}$ over any semiring `R`. -/
def threePowSqSeq (R : Type*) [Semiring R] (n : ℕ) : R := (3 : R) ^ (n ^ 2)

/-- Definitional unfolding of `threePowSqSeq`. -/
theorem threePowSqSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    threePowSqSeq R n = (3 : R) ^ (n ^ 2) := by rfl

/-- Evaluation of `threePowSqSeq` at index `n`. -/
@[simp, grind =]
theorem threePowSqSeq_apply (R : Type*) [Semiring R] (n : ℕ) :
    threePowSqSeq R n = (3 : R) ^ (n ^ 2) := by rfl

/-- The Cauchy product $c_n = \sum_{j=0}^n 2^{j^2} 3^{(n-j)^2}$ of `twoPowSqSeq R` and
`threePowSqSeq R` over any semiring `R`. -/
def cauchyTwoThreePowSq (R : Type*) [Semiring R] (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), twoPowSqSeq R j * threePowSqSeq R (n - j)

/-- Definitional unfolding of `cauchyTwoThreePowSq`. -/
theorem cauchyTwoThreePowSq_def (R : Type*) [Semiring R] (n : ℕ) :
    cauchyTwoThreePowSq R n =
      ∑ j ∈ Finset.range (n + 1), twoPowSqSeq R j * threePowSqSeq R (n - j) := by rfl

/-- Evaluation of `cauchyTwoThreePowSq` at index `n`. -/
@[simp, grind =]
theorem cauchyTwoThreePowSq_apply (R : Type*) [Semiring R] (n : ℕ) :
    cauchyTwoThreePowSq R n =
      ∑ j ∈ Finset.range (n + 1), (2 : R) ^ (j ^ 2) * (3 : R) ^ ((n - j) ^ 2) := by
  simp [cauchyTwoThreePowSq_def]

private theorem map_cauchyTwoThreePowSq {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (n : ℕ) : φ (cauchyTwoThreePowSq R n) = cauchyTwoThreePowSq S n := by
  simp only [cauchyTwoThreePowSq_apply, map_sum, map_mul, map_pow, map_ofNat]

private theorem isCFinite_const_mul_pow {K : Type*} [CommRing K] (a c : K) :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ a * c ^ n) := by
  have hc : LinearRecurrence.IsCFinite (fun n : ℕ ↦ c ^ n) :=
    LinearRecurrence.IsSolution.isCFinite (E := ⟨1, ![c]⟩) fun _ ↦ by simp [pow_succ, mul_comm]
  simpa only [Pi.smul_def, smul_eq_mul] using hc.smul a

private theorem threePowSqSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    threePowSqSeq R (n + 1) = (3 : R) * (9 : R) ^ n * threePowSqSeq R n := by
  simp only [threePowSqSeq_apply]
  have hexp : (n + 1) ^ 2 = 1 + 2 * n + n ^ 2 := by ring
  have h9 : (9 : R) ^ n = (3 : R) ^ (2 * n) := by
    rw [pow_mul, show (3 : R) ^ 2 = 9 by norm_num]
  rw [hexp, pow_add, pow_add, pow_one, h9]

/-- Over any nontrivial commutative ring `K`, `threePowSqSeq K` is $C^2$-finite of order `1`,
satisfying `-3 * 9^n * b_n + 1 * b_{n+1} = 0`. -/
theorem isC2FiniteOfOrder_one_threePowSqSeq (K : Type*) [CommRing K] [Nontrivial K] :
    IsC2FiniteOfOrder 1 (threePowSqSeq K) := by
  rw [isC2FiniteOfOrder_iff]
  refine ⟨1, le_rfl, ![fun n ↦ -(3 : K) * (9 : K) ^ n, 1], ?_⟩
  rw [isC2FiniteRecurrence_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ one_ne_zero, fun n ↦ ?_⟩
  · fin_cases i
    · exact isCFinite_const_mul_pow (-(3 : K)) (9 : K)
    · exact LinearRecurrence.IsCFinite.one
  · rw [Fin.sum_univ_two]
    change -(3 : K) * (9 : K) ^ n * threePowSqSeq K (n + 0) + 1 * threePowSqSeq K (n + 1) = 0
    rw [add_zero, threePowSqSeq_succ]; ring

/-- Over any nontrivial commutative ring `K`, `threePowSqSeq K` is $C^2$-finite. -/
theorem isC2FiniteSeq_threePowSqSeq (K : Type*) [CommRing K] [Nontrivial K] :
    IsC2FiniteSeq (threePowSqSeq K) :=
  (isC2FiniteOfOrder_one_threePowSqSeq K).isC2FiniteSeq

/-- Over any characteristic-zero field `K`, `threePowSqSeq K` satisfies
`IsC2FiniteOfOrderDeg 1 0 {1, 9}`. -/
theorem isC2FiniteOfOrderDeg_threePowSqSeq (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    IsC2FiniteOfOrderDeg 1 0 ({1, 9} : Finset K) (threePowSqSeq K) := by
  rw [isC2FiniteOfOrderDeg_iff]
  have h19 : (1 : K) ≠ 9 := by norm_num
  have hS0 : ∀ α ∈ ({1, 9} : Finset K), α ≠ 0 := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | h9
    · exact one_ne_zero
    · rw [Finset.mem_singleton.mp h9]; norm_num
  refine ⟨1, le_rfl, ![fun n ↦ -(3 : K) * (9 : K) ^ n, 1], fun i ↦ ?_, fun _ ↦ one_ne_zero,
      fun n ↦ ?_⟩
  · fin_cases i <;> rw [isExpPolyOfDeg_iff]
    · refine ⟨hS0, fun α ↦ if α = 9 then C (-3) else 0, fun α _ ↦ ?_, fun n ↦ ?_⟩
      · dsimp only; split_ifs <;> simp
      · rw [Finset.sum_pair h19]; simp [h19]
    · refine ⟨hS0, fun α ↦ if α = 1 then 1 else 0, fun α _ ↦ ?_, fun n ↦ ?_⟩
      · dsimp only; split_ifs <;> simp
      · rw [Finset.sum_pair h19]; simp [h19.symm]
  · rw [Fin.sum_univ_two]
    change -(3 : K) * (9 : K) ^ n * threePowSqSeq K (n + 0) + 1 * threePowSqSeq K (n + 1) = 0
    rw [add_zero, threePowSqSeq_succ]; ring

end ConcreteSequences

/-! ### Part 2: Shift-annihilator isolation of asymptotic exponential polynomials over `ℂ` -/

section ShiftAnnihilatorIsolation

private abbrev seqShift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

private theorem aeval_X_sub_C_eq (γ : ℂ) :
    aeval seqShift (X - C γ : ℂ[X]) = seqShift - γ • 1 := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

private theorem seqShift_sub_smul_eval_mul_pow (γ γ₀ : ℂ) (P : ℂ[X]) :
    (seqShift - γ • 1) (fun n : ℕ ↦ P.eval (n : ℂ) * γ₀ ^ n) =
      fun n : ℕ ↦ (γ₀ • taylor 1 P - γ • P).eval (n : ℂ) * γ₀ ^ n := by
  ext n
  simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.smul_apply,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ,
    smul_eq_C_mul, eval_mul, eval_sub, eval_C, taylor_eval, pow_succ]
  ring

private theorem taylor_step_ne_zero_of_ne {γ γ₀ : ℂ} (hne : γ ≠ γ₀) {P : ℂ[X]} (hP : P ≠ 0) :
    γ₀ • taylor 1 P - γ • P ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun Q : ℂ[X] ↦ Q.coeff P.natDegree) h0
  simp only [coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_taylor_natDegree, coeff_natDegree,
    coeff_zero] at hcoeff
  have hdiff : (γ₀ - γ) * P.leadingCoeff = 0 := by linear_combination hcoeff
  exact (mul_eq_zero.mp hdiff).elim (fun h ↦ hne (sub_eq_zero.mp h).symm)
    (leadingCoeff_ne_zero.mpr hP)

private theorem seqShift_sub_smul_pow_eval_mul_pow (γ γ₀ : ℂ) (d : ℕ) {P : ℂ[X]}
    (hne : γ ≠ γ₀) (hP : P ≠ 0) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧
      ((seqShift - γ • 1) ^ d) (fun n : ℕ ↦ P.eval (n : ℂ) * γ₀ ^ n) =
        fun n : ℕ ↦ Q.eval (n : ℂ) * γ₀ ^ n := by
  induction d generalizing P with
  | zero => exact ⟨P, hP, rfl⟩
  | succ d ih =>
    obtain ⟨Q, hQ_ne, hQ_eq⟩ := ih (taylor_step_ne_zero_of_ne hne hP)
    refine ⟨Q, hQ_ne, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, seqShift_sub_smul_eval_mul_pow, hQ_eq]

private theorem seqShift_sub_smul_pow_annihilates (γ : ℂ) (P : ℂ[X]) :
    ((seqShift - γ • 1) ^ (P.natDegree + 1)) (fun n : ℕ ↦ P.eval (n : ℂ) * γ ^ n) = 0 := by
  have hdeg : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self P.natDegree))
  exact LinearMap.mem_ker.mp
    (Module.End.mem_genEigenspace_nat.mp (Polynomial.eval_mul_pow_mem_genEigenspace γ hdeg))

private theorem aeval_seqShift_eq_of_ge (A : ℂ[X]) {u v : ℕ → ℂ} {N₀ : ℕ}
    (huv : ∀ n ≥ N₀, u n = v n) :
    ∀ n ≥ N₀, (aeval seqShift A u) n = (aeval seqShift A v) n := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    intro n hn
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp n hn, hq n hn]
  | monomial k c =>
    intro n hn
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
      LinearRecurrence.funLeft_succ_pow_apply, huv (n + k) (Nat.le_add_right_of_le hn)]

private theorem norm_aeval_seqShift_eventually_le (A : ℂ[X]) {E : ℕ → ℂ} {C_E ρ : ℝ}
    (hC : 0 ≤ C_E) (hρ : 0 ≤ ρ) (hE : ∀ᶠ n : ℕ in atTop, ‖E n‖ ≤ C_E * ρ ^ n) :
    ∃ C' ≥ 0, ∀ᶠ n : ℕ in atTop, ‖(aeval seqShift A E) n‖ ≤ C' * ρ ^ n := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Cp, hCp, hpE⟩ := hp
    obtain ⟨Cq, hCq, hqE⟩ := hq
    refine ⟨Cp + Cq, add_nonneg hCp hCq, ?_⟩
    filter_upwards [hpE, hqE] with n hnp hnq
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    calc ‖(aeval seqShift p E) n + (aeval seqShift q E) n‖
        ≤ ‖(aeval seqShift p E) n‖ + ‖(aeval seqShift q E) n‖ := norm_add_le _ _
      _ ≤ Cp * ρ ^ n + Cq * ρ ^ n := add_le_add hnp hnq
      _ = (Cp + Cq) * ρ ^ n := (add_mul _ _ _).symm
  | monomial k c =>
    rw [Filter.eventually_atTop] at hE
    obtain ⟨N₀, hN₀⟩ := hE
    refine ⟨‖c‖ * C_E * ρ ^ k, mul_nonneg (mul_nonneg (norm_nonneg c) hC) (pow_nonneg hρ k), ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
      smul_eq_mul, LinearRecurrence.funLeft_succ_pow_apply, norm_mul]
    calc ‖c‖ * ‖E (n + k)‖
        ≤ ‖c‖ * (C_E * ρ ^ (n + k)) :=
          mul_le_mul_of_nonneg_left (hN₀ (n + k) (Nat.le_add_right_of_le hn)) (norm_nonneg c)
      _ = ‖c‖ * C_E * ρ ^ k * ρ ^ n := by rw [pow_add]; ring

private theorem eventually_pos_norm_eval_complex {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, δ ≤ ‖P.eval (n : ℂ)‖ := by
  obtain hdeg | hdeg := le_or_gt P.degree 0
  · have hpC : P = C (P.coeff 0) := eq_C_of_degree_le_zero hdeg
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP (hpC.trans (by simp [h0]))
    refine ⟨‖P.coeff 0‖, norm_pos_iff.mpr hc0, Eventually.of_forall fun n ↦ ?_⟩
    conv_rhs => rw [hpC, eval_C]
  · have htend : Tendsto (fun n : ℕ ↦ ‖P.eval (n : ℂ)‖) atTop atTop :=
      P.tendsto_norm_atTop hdeg
        ((tendsto_natCast_atTop_atTop (R := ℝ)).congr fun n ↦ (Complex.norm_natCast n).symm)
    exact ⟨1, zero_lt_one, htend.eventually (eventually_ge_atTop 1)⟩

/-- **Asymptotic shift-annihilator isolation lemma.** If an exponential polynomial over a finite set
`Γ ⊂ ℂ` plus an error `E : ℕ → ℂ` vanishes for all `n ≥ N₀`, and
`‖E n‖ ≤ C_E * ((1 / 2) * ‖γ₀‖) ^ n` eventually for some nonzero base `γ₀ ∈ Γ`, then `P γ₀ = 0`. -/
private theorem eq_zero_of_sum_eval_mul_pow_add_error_eq_zero {Γ : Finset ℂ} {P : ℂ → ℂ[X]}
    {E : ℕ → ℂ} {γ₀ : ℂ} (hγ₀_mem : γ₀ ∈ Γ) (hγ₀_ne : γ₀ ≠ 0) {N₀ : ℕ}
    (heq : ∀ n ≥ N₀, ∑ γ ∈ Γ, (P γ).eval (n : ℂ) * γ ^ n + E n = 0)
    {C_E : ℝ} (hCE_nonneg : 0 ≤ C_E)
    (hE : ∀ᶠ n : ℕ in atTop, ‖E n‖ ≤ C_E * ((1 / 2 : ℝ) * ‖γ₀‖) ^ n) :
    P γ₀ = 0 := by
  classical
  by_contra hP₀_ne
  let S : Finset ℂ := Γ.erase γ₀
  let A : ℂ[X] := ∏ γ ∈ S, (X - C γ) ^ ((P γ).natDegree + 1)
  have hA_other : ∀ γ ∈ S,
      aeval seqShift A (fun n : ℕ ↦ (P γ).eval (n : ℂ) * γ ^ n) = 0 := by
    intro γ hγ
    have hfac : A = (∏ β ∈ S.erase γ, (X - C β) ^ ((P β).natDegree + 1)) *
        (X - C γ) ^ ((P γ).natDegree + 1) := by
      rw [mul_comm]; exact (Finset.mul_prod_erase S _ hγ).symm
    rw [hfac, map_mul, mul_apply_eq_comp, map_pow, aeval_X_sub_C_eq,
      seqShift_sub_smul_pow_annihilates, map_zero]
  have hA_γ₀ : ∃ Q₀ : ℂ[X], Q₀ ≠ 0 ∧
      aeval seqShift A (fun n : ℕ ↦ (P γ₀).eval (n : ℂ) * γ₀ ^ n) =
        fun n : ℕ ↦ Q₀.eval (n : ℂ) * γ₀ ^ n := by
    suffices haux : ∀ T : Finset ℂ, γ₀ ∉ T → ∃ Q₀ : ℂ[X], Q₀ ≠ 0 ∧
        aeval seqShift (∏ γ ∈ T, (X - C γ) ^ ((P γ).natDegree + 1))
          (fun n : ℕ ↦ (P γ₀).eval (n : ℂ) * γ₀ ^ n) =
          fun n : ℕ ↦ Q₀.eval (n : ℂ) * γ₀ ^ n from haux S (Finset.notMem_erase γ₀ Γ)
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact ⟨P γ₀, hP₀_ne, by simp⟩
    | insert a T ha ih =>
      have ha_ne : a ≠ γ₀ := fun h ↦ hT (h ▸ Finset.mem_insert_self a T)
      have hγ₀T : γ₀ ∉ T := fun h ↦ hT (Finset.mem_insert_of_mem h)
      obtain ⟨Q₁, hQ₁_ne, hQ₁_eq⟩ := ih hγ₀T
      rw [Finset.prod_insert ha, map_mul, mul_apply_eq_comp, hQ₁_eq, map_pow, aeval_X_sub_C_eq]
      exact seqShift_sub_smul_pow_eval_mul_pow a γ₀ ((P a).natDegree + 1) ha_ne hQ₁_ne
  set ρ : ℝ := (1 / 2 : ℝ) * ‖γ₀‖
  have hρ_nonneg : 0 ≤ ρ := mul_nonneg (by norm_num) (norm_nonneg γ₀)
  obtain ⟨Q₀, hQ₀_ne, hQ₀_eq⟩ := hA_γ₀
  obtain ⟨C', _, hE'_bound⟩ := norm_aeval_seqShift_eventually_le A hCE_nonneg hρ_nonneg hE
  have htot_zero : ∀ n ≥ N₀, Q₀.eval (n : ℂ) * γ₀ ^ n + (aeval seqShift A E) n = 0 := by
    intro n hn
    have h1 := aeval_seqShift_eq_of_ge A (v := 0) (fun m hm ↦ heq m hm) n hn
    rw [map_zero, Pi.zero_apply] at h1
    have hsplit : (fun m : ℕ ↦ ∑ γ ∈ Γ, (P γ).eval (m : ℂ) * γ ^ m + E m) =
        (∑ γ ∈ Γ, fun m : ℕ ↦ (P γ).eval (m : ℂ) * γ ^ m) + E := by
      ext m; simp [Finset.sum_apply]
    rw [hsplit, map_add, map_sum, ← Finset.add_sum_erase Γ _ hγ₀_mem, hQ₀_eq,
      Finset.sum_eq_zero (fun γ hγ ↦ hA_other γ hγ), add_zero] at h1
    exact h1
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := eventually_pos_norm_eval_complex hQ₀_ne
  have htend_half : Tendsto (fun n : ℕ ↦ C' * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C'
  have hev_lt : ∀ᶠ n : ℕ in atTop, C' * (1 / 2 : ℝ) ^ n < δ :=
    htend_half.eventually (gt_mem_nhds hδ_pos)
  have hγ₀_pos : 0 < ‖γ₀‖ := norm_pos_iff.mpr hγ₀_ne
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [eventually_ge_atTop N₀, hE'_bound, hδ_ev, hev_lt] with n hn hEn hQn hlt
    have h1 := eq_neg_of_add_eq_zero_left (htot_zero n hn)
    have hnorm : ‖Q₀.eval (n : ℂ)‖ * ‖γ₀‖ ^ n ≤ C' * (1 / 2 : ℝ) ^ n * ‖γ₀‖ ^ n := by
      calc ‖Q₀.eval (n : ℂ)‖ * ‖γ₀‖ ^ n
          = ‖Q₀.eval (n : ℂ) * γ₀ ^ n‖ := by rw [norm_mul, norm_pow]
        _ = ‖(aeval seqShift A E) n‖ := by rw [h1, norm_neg]
        _ ≤ C' * ρ ^ n := hEn
        _ = C' * (1 / 2 : ℝ) ^ n * ‖γ₀‖ ^ n := by simp only [ρ, mul_pow]; ring
    have hle : ‖Q₀.eval (n : ℂ)‖ ≤ C' * (1 / 2 : ℝ) ^ n :=
      le_of_mul_le_mul_right hnorm (pow_pos hγ₀_pos n)
    linarith
  exact hcontra.exists.choose_spec

end ShiftAnnihilatorIsolation

/-! ### Part 3: Non-$C^2$-finiteness of the Cauchy product $\sum_{j=0}^n 2^{j^2} 3^{(n-j)^2}$ -/

section CauchyCounterexample

private noncomputable def normCauchySeq (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)

private theorem cauchyTwoThreePowSq_eq_three_pow_sq_mul (m : ℕ) :
    cauchyTwoThreePowSq ℂ m = (3 : ℂ) ^ (m ^ 2) * normCauchySeq m := by
  rw [cauchyTwoThreePowSq_apply, normCauchySeq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : m ^ 2 + j ^ 2 = (m - j) ^ 2 + 2 * (j * m) := by zify [hjm]; ring
  have h6 : (6 : ℂ) ^ (j ^ 2) = (2 : ℂ) ^ (j ^ 2) * (3 : ℂ) ^ (j ^ 2) := by
    rw [← mul_pow]; norm_num
  have h9 : (3 : ℂ) ^ (2 * (j * m)) = (9 : ℂ) ^ (j * m) := by
    rw [pow_mul]; norm_num
  have h9_ne : (9 : ℂ) ^ (j * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc (2 : ℂ) ^ (j ^ 2) * (3 : ℂ) ^ ((m - j) ^ 2)
      = (2 : ℂ) ^ (j ^ 2) * ((3 : ℂ) ^ ((m - j) ^ 2) *
          ((9 : ℂ) ^ (j * m) * ((9 : ℂ) ^ (j * m))⁻¹)) := by
        rw [mul_inv_cancel₀ h9_ne, mul_one]
    _ = (2 : ℂ) ^ (j ^ 2) * ((3 : ℂ) ^ ((m - j) ^ 2 + 2 * (j * m)) * ((9 : ℂ)⁻¹) ^ (j * m)) := by
        rw [pow_add, h9, inv_pow, mul_assoc]
    _ = (3 : ℂ) ^ (m ^ 2) * ((6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)) := by
        rw [← hexp, pow_add, h6]; ring

private theorem three_pow_add_sq (n t : ℕ) :
    (3 : ℂ) ^ ((n + t) ^ 2) = (3 : ℂ) ^ (n ^ 2) * ((3 : ℂ) ^ (t ^ 2) * ((9 : ℂ) ^ t) ^ n) := by
  have hexp : (n + t) ^ 2 = n ^ 2 + t ^ 2 + 2 * t * n := by ring
  have h9 : (3 : ℂ) ^ (2 * t * n) = ((9 : ℂ) ^ t) ^ n := by
    rw [← pow_mul, mul_assoc, pow_mul]; norm_num
  rw [hexp, pow_add, pow_add, h9, mul_assoc]

private noncomputable def realKernelTerm (m j : ℕ) : ℝ :=
  (6 : ℝ) ^ (j ^ 2) * ((9 : ℝ)⁻¹) ^ (j * m)

private theorem norm_kernelTerm_eq (m j : ℕ) :
    ‖(6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)‖ = realKernelTerm m j := by
  rw [norm_mul, norm_pow, norm_pow, norm_inv, realKernelTerm]
  norm_num

private theorem realKernelTerm_le_max_endpoints {m a j b : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    realKernelTerm m j ≤ max (realKernelTerm m a) (realKernelTerm m b) := by
  have hexp1 : j ^ 2 = a ^ 2 + (j + a) * (j - a) := by zify [haj]; ring
  have hmul1 : j * m = a * m + m * (j - a) := by zify [haj]; ring
  have hstep1 : realKernelTerm m j =
      realKernelTerm m a * ((6 : ℝ) ^ (j + a) * ((9 : ℝ)⁻¹) ^ m) ^ (j - a) := by
    simp only [realKernelTerm, hexp1, hmul1, pow_add, mul_pow, ← pow_mul]; ring
  have hexp2 : b ^ 2 = j ^ 2 + (b + j) * (b - j) := by zify [hjb]; ring
  have hmul2 : b * m = j * m + m * (b - j) := by zify [hjb]; ring
  have hstep2 : realKernelTerm m b =
      realKernelTerm m j * ((6 : ℝ) ^ (b + j) * ((9 : ℝ)⁻¹) ^ m) ^ (b - j) := by
    simp only [realKernelTerm, hexp2, hmul2, pow_add, mul_pow, ← pow_mul]; ring
  have hua_nonneg : 0 ≤ realKernelTerm m a := by
    simp only [realKernelTerm]; positivity
  have huj_nonneg : 0 ≤ realKernelTerm m j := by
    simp only [realKernelTerm]; positivity
  set R₁ : ℝ := (6 : ℝ) ^ (j + a) * ((9 : ℝ)⁻¹) ^ m
  set R₂ : ℝ := (6 : ℝ) ^ (b + j) * ((9 : ℝ)⁻¹) ^ m
  have hR₁_nonneg : 0 ≤ R₁ := by simp only [R₁]; positivity
  rcases le_or_gt R₁ 1 with hle | hgt
  · have hpow : R₁ ^ (j - a) ≤ 1 := pow_le_one₀ hR₁_nonneg hle
    calc realKernelTerm m j = realKernelTerm m a * R₁ ^ (j - a) := hstep1
      _ ≤ realKernelTerm m a * 1 := mul_le_mul_of_nonneg_left hpow hua_nonneg
      _ = realKernelTerm m a := mul_one _
      _ ≤ max (realKernelTerm m a) (realKernelTerm m b) := le_max_left _ _
  · have hR₁_le_R₂ : R₁ ≤ R₂ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow : 1 ≤ R₂ ^ (b - j) := one_le_pow₀ (hgt.le.trans hR₁_le_R₂)
    calc realKernelTerm m j = realKernelTerm m j * 1 := (mul_one _).symm
      _ ≤ realKernelTerm m j * R₂ ^ (b - j) := mul_le_mul_of_nonneg_left hpow huj_nonneg
      _ = realKernelTerm m b := hstep2.symm
      _ ≤ max (realKernelTerm m a) (realKernelTerm m b) := le_max_right _ _

private theorem nat_add_one_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_pow_self (a := 2) (by omega)

private theorem norm_eval_nat_le_exp (P : ℂ[X]) (n : ℕ) :
    ‖P.eval (n : ℂ)‖ ≤
      (∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖) * ((2 : ℝ) ^ P.natDegree) ^ n := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by linarith [nat_add_one_le_two_pow n]
  calc (n : ℝ) ^ k ≤ ((2 : ℝ) ^ n) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 k
    _ = ((2 : ℝ) ^ k) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ ((2 : ℝ) ^ P.natDegree) ^ n :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk_le) n

private theorem norm_normCauchySeq_tail_eventually_le (J t : ℕ) :
    ∃ C_t ≥ 0, ∀ᶠ n : ℕ in atTop,
      ‖normCauchySeq (n + t) -
          ∑ j ∈ Finset.range (J + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * (n + t))‖ ≤
        C_t * (2 * ((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
  have hpos : 0 < ((9 : ℝ)⁻¹) ^ (J + 1) := by positivity
  have htend : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, (2 / 3 : ℝ) ^ n < ((9 : ℝ)⁻¹) ^ (J + 1) :=
    htend.eventually (gt_mem_nhds hpos)
  refine ⟨((t + 1 : ℕ) : ℝ) * (6 : ℝ) ^ ((J + 1) ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (J + 1), hev] with n hnJ hn23
  set m := n + t
  have hJm : J + 1 ≤ m := by omega
  have hsub : normCauchySeq m -
      ∑ j ∈ Finset.range (J + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m) =
      ∑ j ∈ Finset.Ico (J + 1) (m + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m) := by
    rw [normCauchySeq, ← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ m + 1),
      add_sub_cancel_left]
  rw [hsub]
  have humm : realKernelTerm m m ≤ (6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
    have h1 : realKernelTerm m m = ((2 / 3 : ℝ) ^ m) ^ m := by
      simp only [realKernelTerm, sq, ← pow_mul, ← mul_pow]
      congr 1; norm_num
    have h2 : (2 / 3 : ℝ) ^ m ≤ ((9 : ℝ)⁻¹) ^ (J + 1) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n t)).trans hn23.le
    have h3 : ((2 / 3 : ℝ) ^ m) ^ m ≤ (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n :=
      (pow_le_pow_left₀ (by positivity) h2 m).trans
        (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
          (Nat.le_add_right n t))
    have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ ((J + 1) ^ 2) := one_le_pow₀ (by norm_num)
    calc realKernelTerm m m = 1 * ((2 / 3 : ℝ) ^ m) ^ m := by rw [h1, one_mul]
      _ ≤ (6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n :=
        mul_le_mul h6 h3 (by positivity) (by positivity)
  have humJ : realKernelTerm m (J + 1) ≤
      (6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
    simp only [realKernelTerm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      (Nat.le_add_right n t)
  have hterm : ∀ j ∈ Finset.Ico (J + 1) (m + 1),
      ‖(6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)‖ ≤
        (6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
    intro j hj
    rw [norm_kernelTerm_eq]
    have hj_mem := Finset.mem_Ico.mp hj
    exact (realKernelTerm_le_max_endpoints hj_mem.1 (Nat.lt_succ_iff.mp hj_mem.2)).trans
      (max_le humJ humm)
  have hcard : ((Finset.Ico (J + 1) (m + 1)).card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
    rw [Nat.card_Ico]
    have hle_nat : m - J ≤ n + 1 + t := by omega
    have h1 : ((m - J : ℕ) : ℝ) ≤ ((n + 1 + t : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h3 : (t : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t)
    push_cast at h1 ⊢
    linarith [nat_add_one_le_two_pow n]
  calc ‖∑ j ∈ Finset.Ico (J + 1) (m + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)‖
      ≤ ∑ j ∈ Finset.Ico (J + 1) (m + 1), ‖(6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ico (J + 1) (m + 1),
          (6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := Finset.sum_le_sum hterm
    _ = ((Finset.Ico (J + 1) (m + 1)).card : ℝ) *
          ((6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) *
          ((6 : ℝ) ^ ((J + 1) ^ 2) * (((9 : ℝ)⁻¹) ^ (J + 1)) ^ n) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((t + 1 : ℕ) : ℝ) * (6 : ℝ) ^ ((J + 1) ^ 2) * (2 * ((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
        rw [mul_pow]; ring

private theorem four_pow_mul_nine_pow_inj {u₁ t₁ u₂ t₂ : ℕ}
    (h : 4 ^ u₂ * 9 ^ (u₂ + t₂) = 4 ^ u₁ * 9 ^ (u₁ + t₁)) : u₁ = u₂ ∧ t₁ = t₂ := by
  have hu : u₁ = u₂ := by
    have haux : ∀ {a b x y : ℕ}, a < b → 4 ^ b * 9 ^ x ≠ 4 ^ a * 9 ^ y := by
      intro a b x y hab heq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hmul : 4 ^ a * (4 ^ (d + 1) * 9 ^ x) = 4 ^ a * 9 ^ y := by
        rw [← mul_assoc, ← pow_add]; exact heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hmul
      have hmod := congrArg (· % 2) hcancel
      have hlhs : 4 ^ (d + 1) * 9 ^ x % 2 = 0 := by
        rw [pow_succ', mul_assoc, Nat.mul_mod]; norm_num
      have hrhs : 9 ^ y % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact False.elim (haux hlt h)
    · rfl
    · exact False.elim (haux hgt h.symm)
  subst hu
  have h9 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h
  have hadd := Nat.pow_right_injective (by omega : 2 ≤ 9) h9
  exact ⟨rfl, by omega⟩

private theorem inv36_pow_mul_inv9_pow_inj {r : ℕ} {x y : ℕ × Fin (r + 1)}
    (h : ((36 : ℂ)⁻¹) ^ x.1 * ((9 : ℂ)⁻¹) ^ (x.2 : ℕ) =
      ((36 : ℂ)⁻¹) ^ y.1 * ((9 : ℂ)⁻¹) ^ (y.2 : ℕ)) : x = y := by
  have hrew : ∀ (u t : ℕ),
      ((36 : ℂ)⁻¹) ^ u * ((9 : ℂ)⁻¹) ^ t = ((4 ^ u * 9 ^ (u + t) : ℕ) : ℂ)⁻¹ := by
    intro u t
    have h36 : ((36 : ℂ)⁻¹) ^ u = ((4 : ℂ) ^ u)⁻¹ * ((9 : ℂ) ^ u)⁻¹ := by
      rw [show (36 : ℂ) = 4 * 9 by norm_num, mul_inv, mul_pow, inv_pow, inv_pow]
    rw [h36, inv_pow, mul_assoc, ← mul_inv, ← pow_add, ← mul_inv]
    push_cast; rfl
  rw [hrew x.1 x.2, hrew y.1 y.2, inv_inj] at h
  have hnat : 4 ^ x.1 * 9 ^ (x.1 + (x.2 : ℕ)) = 4 ^ y.1 * 9 ^ (y.1 + (y.2 : ℕ)) :=
    Nat.cast_injective h
  obtain ⟨hu, ht⟩ := four_pow_mul_nine_pow_inj hnat.symm
  exact Prod.ext hu (Fin.ext ht)

private theorem exists_common_expPoly_of_isCFinite {r : ℕ} {B : Fin (r + 1) → ℕ → ℂ}
    (hB : ∀ t, LinearRecurrence.IsCFinite (B t))
    (hinf : {n : ℕ | B (Fin.last r) n ≠ 0}.Infinite) :
    ∃ (N₀ : ℕ) (S_act : Finset ℂ) (Q : Fin (r + 1) → ℂ → ℂ[X]),
      S_act.Nonempty ∧ (∀ β ∈ S_act, β ≠ 0) ∧ (∀ β ∈ S_act, ∃ t, Q t β ≠ 0) ∧
        ∀ t : Fin (r + 1), ∀ n ≥ N₀, B t n = ∑ β ∈ S_act, (Q t β).eval (n : ℂ) * β ^ n := by
  classical
  choose E hE using fun t ↦ (LinearRecurrence.isCFinite_iff (B t)).mp (hB t)
  have hexp : ∀ t : Fin (r + 1), ∃ P : ℂ → ℂ[X],
      ∀ n ≥ (E t).charPoly.rootMultiplicity 0,
        B t n = ∑ θ ∈ (E t).charPoly.roots.toFinset.erase 0, (P θ).eval (n : ℂ) * θ ^ n := by
    intro t
    obtain ⟨P, _, hPeq⟩ :=
      ((E t).isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
        (IsAlgClosed.splits (E t).charPoly)).mp (hE t)
    exact ⟨P, hPeq⟩
  choose P hP using hexp
  let N₀ : ℕ := Finset.univ.sup fun t : Fin (r + 1) ↦ (E t).charPoly.rootMultiplicity 0
  let S_t : Fin (r + 1) → Finset ℂ := fun t ↦ (E t).charPoly.roots.toFinset.erase 0
  let S : Finset ℂ := Finset.univ.biUnion S_t
  let Q : Fin (r + 1) → ℂ → ℂ[X] := fun t β ↦ if β ∈ S_t t then P t β else 0
  have hB_S : ∀ t : Fin (r + 1), ∀ n ≥ N₀, B t n = ∑ β ∈ S, (Q t β).eval (n : ℂ) * β ^ n := by
    intro t n hn
    have hnt : (E t).charPoly.rootMultiplicity 0 ≤ n :=
      (Finset.le_sup (f := fun i : Fin (r + 1) ↦ (E i).charPoly.rootMultiplicity 0)
        (Finset.mem_univ t)).trans hn
    rw [hP t n hnt]
    have hsub : S_t t ⊆ S := Finset.subset_biUnion_of_mem S_t (Finset.mem_univ t)
    rw [← Finset.sum_subset hsub (fun β _ hβ ↦ by simp [Q, hβ])]
    exact Finset.sum_congr rfl fun β hβ ↦ by simp [Q, hβ]
  let S_act : Finset ℂ := S.filter fun β ↦ ∃ t : Fin (r + 1), Q t β ≠ 0
  have hB_act : ∀ t : Fin (r + 1), ∀ n ≥ N₀,
      B t n = ∑ β ∈ S_act, (Q t β).eval (n : ℂ) * β ^ n := by
    intro t n hn
    rw [hB_S t n hn, ← Finset.sum_filter_of_ne (p := fun β ↦ ∃ i : Fin (r + 1), Q i β ≠ 0)]
    intro β _ hne
    exact ⟨t, fun hQt ↦ hne (by simp [hQt])⟩
  have hS_act_ne : S_act.Nonempty := by
    obtain ⟨n₁, hn₁_mem, hn₁_gt⟩ := hinf.exists_gt N₀
    have hn₁_ne : B (Fin.last r) n₁ ≠ 0 := hn₁_mem
    rw [hB_act (Fin.last r) n₁ hn₁_gt.le] at hn₁_ne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hn₁_ne
  refine ⟨N₀, S_act, Q, hS_act_ne, fun β hβ ↦ ?_,
    fun β hβ ↦ (Finset.mem_filter.mp hβ).2, hB_act⟩
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hβ).1
  exact (Finset.mem_erase.mp ht).1

private theorem norm_expPoly_eventually_le {S_act : Finset ℂ} (Q : ℂ → ℂ[X]) (M_B : ℝ)
    (hM_B : ∀ β ∈ S_act, ((2 : ℝ) ^ (Q β).natDegree) * ‖β‖ ≤ M_B) (n : ℕ) :
    ‖∑ β ∈ S_act, (Q β).eval (n : ℂ) * β ^ n‖ ≤
      (∑ β ∈ S_act, ∑ k ∈ Finset.range ((Q β).natDegree + 1), ‖(Q β).coeff k‖) * M_B ^ n := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
  rw [norm_mul, norm_pow]
  calc ‖(Q β).eval (n : ℂ)‖ * ‖β‖ ^ n
      ≤ ((∑ k ∈ Finset.range ((Q β).natDegree + 1), ‖(Q β).coeff k‖) *
          ((2 : ℝ) ^ (Q β).natDegree) ^ n) * ‖β‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_eval_nat_le_exp (Q β) n) (by positivity)
    _ = (∑ k ∈ Finset.range ((Q β).natDegree + 1), ‖(Q β).coeff k‖) *
          (((2 : ℝ) ^ (Q β).natDegree) * ‖β‖) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ (∑ k ∈ Finset.range ((Q β).natDegree + 1), ‖(Q β).coeff k‖) * M_B ^ n := by
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (hM_B β hβ) _

private theorem orbit_poly_eq_zero_of_rec {r N₀ U : ℕ} {B : Fin (r + 1) → ℕ → ℂ}
    {S_act : Finset ℂ} {Q : Fin (r + 1) → ℂ → ℂ[X]} {β₀ : ℂ}
    (hβ₀_mem : β₀ ∈ S_act) (hS0 : ∀ β ∈ S_act, β ≠ 0)
    (hβ₀_max : ∀ β ∈ S_act, ‖β‖ ≤ ‖β₀‖)
    (hU : ∀ u > U, β₀ * ((9 : ℂ)⁻¹) ^ u ∉ S_act)
    (hB_act : ∀ t : Fin (r + 1), ∀ n ≥ N₀, B t n = ∑ β ∈ S_act, (Q t β).eval (n : ℂ) * β ^ n)
    (hrec : ∀ n : ℕ, ∑ t : Fin (r + 1), B t n * normCauchySeq (n + t) = 0)
    (m : ℕ) (hmU : U ≤ m) :
    ∑ u ∈ Finset.range (U + 1), ∑ t : Fin (r + 1),
      (if β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act then Q t (β₀ * ((9 : ℂ)⁻¹) ^ u) else 0) *
        C ((6 : ℂ) ^ ((m - u) ^ 2) * ((9 : ℂ)⁻¹) ^ ((m - u) * (t : ℕ))) = 0 := by
  classical
  have hβ₀_ne : β₀ ≠ 0 := hS0 β₀ hβ₀_mem
  set γ₀ : ℂ := β₀ * ((9 : ℂ)⁻¹) ^ m
  have hγ₀_ne : γ₀ ≠ 0 := mul_ne_zero hβ₀_ne (pow_ne_zero m (by norm_num))
  have hγ₀_pos : 0 < ‖γ₀‖ := norm_pos_iff.mpr hγ₀_ne
  set pairs : Finset (Fin (r + 1) × ℂ) := Finset.univ ×ˢ S_act
  set D : ℕ := pairs.sup fun p ↦ (Q p.1 p.2).natDegree
  set M_B : ℝ := (2 : ℝ) ^ D * ‖β₀‖ + 1
  have hM_B_pos : 0 < M_B := by simp only [M_B]; positivity
  have hM_B_le : ∀ (t : Fin (r + 1)) (β : ℂ), β ∈ S_act →
      ((2 : ℝ) ^ (Q t β).natDegree) * ‖β‖ ≤ M_B := by
    intro t β hβ
    have hmem : (t, β) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_univ t, hβ⟩
    have hdeg_le : (Q t β).natDegree ≤ D :=
      Finset.le_sup (f := fun p : Fin (r + 1) × ℂ ↦ (Q p.1 p.2).natDegree) hmem
    have h1 : ((2 : ℝ) ^ (Q t β).natDegree) * ‖β‖ ≤ (2 : ℝ) ^ D * ‖β₀‖ :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg_le) (hβ₀_max β hβ) (norm_nonneg β)
        (by positivity)
    simp only [M_B]; linarith
  have htend_J : Tendsto (fun J : ℕ ↦ 2 * M_B * ((9 : ℝ)⁻¹) ^ (J + 1)) atTop (𝓝 0) := by
    have hrew : (fun J : ℕ ↦ 2 * M_B * ((9 : ℝ)⁻¹) ^ (J + 1)) =
        fun J : ℕ ↦ (2 * M_B * (9 : ℝ)⁻¹) * ((9 : ℝ)⁻¹) ^ J := by
      ext J; rw [pow_succ]; ring
    rw [hrew]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul
        (2 * M_B * (9 : ℝ)⁻¹)
  have hev_J : ∀ᶠ J : ℕ in atTop, 2 * M_B * ((9 : ℝ)⁻¹) ^ (J + 1) < (1 / 2 : ℝ) * ‖γ₀‖ :=
    htend_J.eventually (gt_mem_nhds (by positivity))
  obtain ⟨J, hmJ, hJ_small⟩ := (eventually_gt_atTop m |>.and hev_J).exists
  let idxSet : Finset (ℂ × ℕ) := S_act ×ˢ Finset.range (J + 1)
  let baseOf : ℂ × ℕ → ℂ := fun p ↦ p.1 * ((9 : ℂ)⁻¹) ^ p.2
  let Γ : Finset ℂ := insert γ₀ (idxSet.image baseOf)
  let polyTerm : ℂ × ℕ → ℂ[X] := fun p ↦
    ∑ t : Fin (r + 1), Q t p.1 * C ((6 : ℂ) ^ (p.2 ^ 2) * ((9 : ℂ)⁻¹) ^ (p.2 * (t : ℕ)))
  let P_γ : ℂ → ℂ[X] := fun γ ↦ ∑ p ∈ idxSet.filter (fun p ↦ baseOf p = γ), polyTerm p
  let tail : Fin (r + 1) → ℕ → ℂ := fun t n ↦
    normCauchySeq (n + t) -
      ∑ j ∈ Finset.range (J + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * (n + t))
  let E : ℕ → ℂ := fun n ↦ ∑ t : Fin (r + 1), B t n * tail t n
  have heq_main : ∀ n ≥ N₀, ∑ γ ∈ Γ, (P_γ γ).eval (n : ℂ) * γ ^ n + E n = 0 := by
    intro n hn
    have hmaps : ∀ p ∈ idxSet, baseOf p ∈ Γ := fun p hp ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem baseOf hp)
    have hfib : ∑ γ ∈ Γ, (P_γ γ).eval (n : ℂ) * γ ^ n =
        ∑ p ∈ idxSet, (polyTerm p).eval (n : ℂ) * (baseOf p) ^ n := by
      simp_rw [P_γ, eval_finsetSum, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun γ _ ↦
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    have htrunc : ∑ p ∈ idxSet, (polyTerm p).eval (n : ℂ) * (baseOf p) ^ n =
        ∑ t : Fin (r + 1), B t n *
          (∑ j ∈ Finset.range (J + 1), (6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * (n + t))) := by
      simp only [idxSet]
      rw [Finset.sum_product]
      simp_rw [polyTerm, eval_finsetSum, Finset.sum_mul]
      conv_lhs =>
        arg 2; ext β; arg 2; ext j
        rw [show ∑ t : Fin (r + 1),
            (Q t β * C ((6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * (t : ℕ)))).eval (n : ℂ) *
              (baseOf (β, j)) ^ n =
            ∑ t : Fin (r + 1), ((Q t β).eval (n : ℂ) * β ^ n) *
              ((6 : ℂ) ^ (j ^ 2) * ((9 : ℂ)⁻¹) ^ (j * (n + t))) by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [baseOf, eval_mul, eval_C, mul_pow, mul_add, pow_add, ← pow_mul]
          ring]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hB_act t n hn, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hfib, htrunc]
    simp only [E, tail, mul_sub, Finset.sum_sub_distrib, add_sub_cancel, hrec n]
  choose C_t hCt_nonneg hCt_ev using fun t : Fin (r + 1) ↦ norm_normCauchySeq_tail_eventually_le J t
  let C_B : Fin (r + 1) → ℝ := fun t ↦
    ∑ β ∈ S_act, ∑ k ∈ Finset.range ((Q t β).natDegree + 1), ‖(Q t β).coeff k‖
  let C_E : ℝ := ∑ t : Fin (r + 1), C_B t * C_t t
  have hCE_nonneg : 0 ≤ C_E := Finset.sum_nonneg fun t _ ↦ mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hCt_nonneg t)
  have hE_bound : ∀ᶠ n : ℕ in atTop, ‖E n‖ ≤ C_E * ((1 / 2 : ℝ) * ‖γ₀‖) ^ n := by
    have hall : ∀ᶠ n : ℕ in atTop, ∀ t : Fin (r + 1),
        ‖tail t n‖ ≤ C_t t * (2 * ((9 : ℝ)⁻¹) ^ (J + 1)) ^ n :=
      eventually_all.mpr hCt_ev
    filter_upwards [eventually_ge_atTop N₀, hall] with n hn htail
    simp only [E, C_E, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul, hB_act t n hn]
    have hBn := norm_expPoly_eventually_le (Q t) M_B (hM_B_le t) n
    calc ‖∑ β ∈ S_act, (Q t β).eval (n : ℂ) * β ^ n‖ * ‖tail t n‖
        ≤ (C_B t * M_B ^ n) * (C_t t * (2 * ((9 : ℝ)⁻¹) ^ (J + 1)) ^ n) :=
          mul_le_mul hBn (htail t) (norm_nonneg _)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (by positivity))
      _ = C_B t * C_t t * (2 * M_B * ((9 : ℝ)⁻¹) ^ (J + 1)) ^ n := by
          rw [mul_pow (2 * M_B), mul_pow 2 M_B, mul_pow 2 (((9 : ℝ)⁻¹) ^ (J + 1))]; ring
      _ ≤ C_B t * C_t t * ((1 / 2 : ℝ) * ‖γ₀‖) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (hCt_nonneg t))
          exact pow_le_pow_left₀ (by positivity) hJ_small.le n
  have hPγ₀_zero : P_γ γ₀ = 0 :=
    eq_zero_of_sum_eval_mul_pow_add_error_eq_zero (Finset.mem_insert_self γ₀ _) hγ₀_ne
      heq_main hCE_nonneg hE_bound
  let orbValid : Finset ℕ :=
    (Finset.range (U + 1)).filter fun u ↦ β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act
  have hlhs : (∑ u ∈ Finset.range (U + 1), ∑ t : Fin (r + 1),
      (if β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act then Q t (β₀ * ((9 : ℂ)⁻¹) ^ u) else 0) *
        C ((6 : ℂ) ^ ((m - u) ^ 2) * ((9 : ℂ)⁻¹) ^ ((m - u) * (t : ℕ)))) =
      ∑ u ∈ orbValid, polyTerm (β₀ * ((9 : ℂ)⁻¹) ^ u, m - u) := by
    have hfilt := Finset.sum_filter_of_ne (s := Finset.range (U + 1))
      (p := fun u ↦ β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act)
      (f := fun u ↦ ∑ t : Fin (r + 1),
        (if β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act then Q t (β₀ * ((9 : ℂ)⁻¹) ^ u) else 0) *
          C ((6 : ℂ) ^ ((m - u) ^ 2) * ((9 : ℂ)⁻¹) ^ ((m - u) * (t : ℕ))))
      (fun u _ hne ↦ by
        by_contra hnot
        refine hne (Finset.sum_eq_zero fun t _ ↦ ?_)
        rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot), zero_mul])
    rw [← hfilt]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hmem : β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act := (Finset.mem_filter.mp hu).2
    simp only [polyTerm, hmem, ↓reduceIte]
  have hbij : ∑ u ∈ orbValid, polyTerm (β₀ * ((9 : ℂ)⁻¹) ^ u, m - u) = P_γ γ₀ := by
    dsimp only [P_γ]
    refine Finset.sum_bij (fun u _ ↦ (β₀ * ((9 : ℂ)⁻¹) ^ u, m - u)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u hu
      obtain ⟨hu_range, hu_mem⟩ := Finset.mem_filter.mp hu
      have huU : u ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_range)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem,
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      simp only [baseOf, γ₀, mul_assoc, ← pow_add, show u + (m - u) = m by omega]
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁U : u₁ ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1)
      have hu₂U : u₂ ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1)
      have hj := congrArg Prod.snd heq
      dsimp only at hj; omega
    · intro p hp
      obtain ⟨hp_prod, hp_eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hβ_mem, _⟩ := Finset.mem_product.mp hp_prod
      dsimp only [baseOf] at hp_eq
      have hjm : p.2 ≤ m := by
        by_contra hgt
        have hlt : m < p.2 := not_le.mp hgt
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        have hd' : p.2 = m + (d + 1) := by omega
        have hmul : p.1 * ((9 : ℂ)⁻¹) ^ p.2 * (9 : ℂ) ^ p.2 = γ₀ * (9 : ℂ) ^ p.2 :=
          congrArg (· * (9 : ℂ) ^ p.2) hp_eq
        have h9_ne : ∀ k : ℕ, (9 : ℂ) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by norm_num)
        rw [inv_pow, mul_assoc, inv_mul_cancel₀ (h9_ne p.2), mul_one] at hmul
        have hrhs : γ₀ * (9 : ℂ) ^ p.2 = β₀ * (9 : ℂ) ^ (d + 1) := by
          simp only [γ₀, inv_pow]
          rw [hd', pow_add (9 : ℂ) m (d + 1), mul_assoc, ← mul_assoc ((9 : ℂ) ^ m)⁻¹,
            inv_mul_cancel₀ (h9_ne m), one_mul]
        rw [hrhs] at hmul
        have hnorm : ‖p.1‖ = ‖β₀‖ * (9 : ℝ) ^ (d + 1) := by
          rw [hmul, norm_mul, norm_pow]; norm_num
        have hpow_gt : (1 : ℝ) < (9 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
        have hβ₀_pos : 0 < ‖β₀‖ := norm_pos_iff.mpr hβ₀_ne
        have hgt_norm : ‖β₀‖ < ‖p.1‖ := by
          calc ‖β₀‖ = ‖β₀‖ * 1 := (mul_one _).symm
            _ < ‖β₀‖ * (9 : ℝ) ^ (d + 1) := mul_lt_mul_of_pos_left hpow_gt hβ₀_pos
            _ = ‖p.1‖ := hnorm.symm
        linarith [hβ₀_max p.1 hβ_mem]
      let u : ℕ := m - p.2
      have hβ_eq : p.1 = β₀ * ((9 : ℂ)⁻¹) ^ u := by
        have h9_ne : ∀ k : ℕ, (9 : ℂ) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by norm_num)
        have hmul := congrArg (· * (9 : ℂ) ^ p.2) hp_eq
        rw [inv_pow, mul_assoc, inv_mul_cancel₀ (h9_ne p.2), mul_one] at hmul
        rw [hmul]
        simp only [γ₀, u, inv_pow]
        have hm_split : m = u + p.2 := by omega
        conv_lhs => rw [hm_split]
        rw [pow_add, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ (h9_ne p.2), mul_one]
      have hu_le : u ≤ U := by
        by_contra hgt
        exact hU u (not_le.mp hgt) (hβ_eq ▸ hβ_mem)
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu_le),
        hβ_eq ▸ hβ_mem⟩, Prod.ext hβ_eq.symm ?_⟩
      dsimp only [u]; omega
  exact (hlhs.trans hbij).trans hPγ₀_zero

/-- **Non-existence of infinitely-supported $C$-finite recurrences for $2^{n^2} \star 3^{n^2}$.**
There exist no order `r` and $C$-finite coefficient sequences `C : Fin (r + 1) → ℕ → ℂ` with
`{n : ℕ | C (Fin.last r) n ≠ 0}.Infinite` annihilating `cauchyTwoThreePowSq ℂ`. -/
theorem not_exists_infinite_cFinite_rec_cauchyTwoThreePowSq_complex :
    ¬ ∃ (r : ℕ) (C : Fin (r + 1) → ℕ → ℂ),
      (∀ i, LinearRecurrence.IsCFinite (C i)) ∧
        {n : ℕ | C (Fin.last r) n ≠ 0}.Infinite ∧
        ∀ n : ℕ, ∑ i : Fin (r + 1), C i n * cauchyTwoThreePowSq ℂ (n + i) = 0 := by
  classical
  rintro ⟨r, Cseq, hC_cf, hC_inf, hC_rec⟩
  let B : Fin (r + 1) → ℕ → ℂ :=
    fun t n ↦ Cseq t n * ((3 : ℂ) ^ ((t : ℕ) ^ 2) * ((9 : ℂ) ^ (t : ℕ)) ^ n)
  have hB_cf : ∀ t, LinearRecurrence.IsCFinite (B t) := fun t ↦
    (hC_cf t).mul (isCFinite_const_mul_pow ((3 : ℂ) ^ ((t : ℕ) ^ 2)) ((9 : ℂ) ^ (t : ℕ)))
  have hB_inf : {n : ℕ | B (Fin.last r) n ≠ 0}.Infinite := by
    refine hC_inf.mono fun n hn ↦ ?_
    change Cseq (Fin.last r) n * ((3 : ℂ) ^ (r ^ 2) * ((9 : ℂ) ^ r) ^ n) ≠ 0
    exact mul_ne_zero hn
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (pow_ne_zero _ (by norm_num))))
  have hB_rec : ∀ n : ℕ, ∑ t : Fin (r + 1), B t n * normCauchySeq (n + t) = 0 := by
    intro n
    have hn := hC_rec n
    have h3_ne : (3 : ℂ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrew : ∑ i : Fin (r + 1), Cseq i n * cauchyTwoThreePowSq ℂ (n + i) =
        (3 : ℂ) ^ (n ^ 2) * ∑ t : Fin (r + 1), B t n * normCauchySeq (n + t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [cauchyTwoThreePowSq_eq_three_pow_sq_mul, three_pow_add_sq]
      simp only [B]; ring
    rw [hrew] at hn
    exact (mul_eq_zero.mp hn).resolve_left h3_ne
  obtain ⟨N₀, S_act, Q, hS_ne, hS0, hQ_ex, hB_act⟩ :=
    exists_common_expPoly_of_isCFinite hB_cf hB_inf
  obtain ⟨β₀, hβ₀_mem, hβ₀_max⟩ := Finset.exists_max_image S_act (fun β ↦ ‖β‖) hS_ne
  obtain ⟨β_min, hβ_min_mem, hβ_min_le⟩ := Finset.exists_min_image S_act (fun β ↦ ‖β‖) hS_ne
  have hβ_min_pos : 0 < ‖β_min‖ := norm_pos_iff.mpr (hS0 β_min hβ_min_mem)
  have htend_u : Tendsto (fun u : ℕ ↦ ‖β₀‖ * ((9 : ℝ)⁻¹) ^ u) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul ‖β₀‖
  obtain ⟨U, hU_bound⟩ :=
    Filter.eventually_atTop.mp (htend_u.eventually (gt_mem_nhds hβ_min_pos))
  have hU_notMem : ∀ u > U, β₀ * ((9 : ℂ)⁻¹) ^ u ∉ S_act := by
    intro u hu hmem
    have h1 := hU_bound u hu.le
    have h2 := hβ_min_le _ hmem
    have hnorm : ‖β₀ * ((9 : ℂ)⁻¹) ^ u‖ = ‖β₀‖ * ((9 : ℝ)⁻¹) ^ u := by
      rw [norm_mul, norm_pow, norm_inv]; norm_num
    linarith
  obtain ⟨t₀, ht₀_ne⟩ := hQ_ex β₀ hβ₀_mem
  have hQt₀_zero : Q t₀ β₀ = 0 := by
    ext deg
    rw [coeff_zero]
    let Q_orb : ℕ → Fin (r + 1) → ℂ[X] :=
      fun u t ↦ if β₀ * ((9 : ℂ)⁻¹) ^ u ∈ S_act then Q t (β₀ * ((9 : ℂ)⁻¹) ^ u) else 0
    let dom : Finset (ℕ × Fin (r + 1)) := Finset.range (U + 1) ×ˢ Finset.univ
    let αMap : ℕ × Fin (r + 1) → ℂ := fun x ↦ ((36 : ℂ)⁻¹) ^ x.1 * ((9 : ℂ)⁻¹) ^ (x.2 : ℕ)
    let cCoeff : ℕ × Fin (r + 1) → ℂ := fun x ↦
      (Q_orb x.1 x.2).coeff deg * (6 : ℂ) ^ (x.1 ^ 2) * ((36 : ℂ)⁻¹) ^ (x.1 * U) *
        ((9 : ℂ)⁻¹) ^ ((U - x.1) * (x.2 : ℕ))
    have hsum_k : ∀ k : ℕ, ∑ x ∈ dom, cCoeff x * (αMap x) ^ k = 0 := by
      intro k
      have horb := orbit_poly_eq_zero_of_rec hβ₀_mem hS0 hβ₀_max hU_notMem hB_act hB_rec
        (U + k) (Nat.le_add_right U k)
      have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff deg * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹) horb
      simp only [coeff_zero, zero_mul, finsetSum_coeff, Finset.sum_mul] at hcoeff
      rw [← hcoeff]
      simp only [dom]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have huU : u ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have huUk : u ≤ U + k := by omega
      have hsq : (U + k - u) ^ 2 + 2 * (u * (U + k)) = (U + k) ^ 2 + u ^ 2 := by
        zify [huUk]; ring
      have h6_ne : (6 : ℂ) ^ ((U + k) ^ 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h36_ne : (36 : ℂ) ^ (u * (U + k)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h6_rel : (6 : ℂ) ^ ((U + k - u) ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹ =
          (6 : ℂ) ^ (u ^ 2) * ((36 : ℂ)⁻¹) ^ (u * U) * (((36 : ℂ)⁻¹) ^ u) ^ k := by
        have h1 : (6 : ℂ) ^ ((U + k - u) ^ 2) * (36 : ℂ) ^ (u * (U + k)) =
            (6 : ℂ) ^ ((U + k) ^ 2) * (6 : ℂ) ^ (u ^ 2) := by
          have h36 : (36 : ℂ) ^ (u * (U + k)) = (6 : ℂ) ^ (2 * (u * (U + k))) := by
            rw [pow_mul (6 : ℂ) 2 (u * (U + k))]; norm_num
          rw [h36, ← pow_add, hsq, pow_add]
        have h2 : (6 : ℂ) ^ ((U + k - u) ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹ =
            (6 : ℂ) ^ (u ^ 2) * ((36 : ℂ) ^ (u * (U + k)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ h36_ne]
          calc (6 : ℂ) ^ ((U + k - u) ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹ *
                (36 : ℂ) ^ (u * (U + k))
              = ((6 : ℂ) ^ ((U + k - u) ^ 2) * (36 : ℂ) ^ (u * (U + k))) *
                  ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹ := by ring
            _ = (6 : ℂ) ^ (u ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹) := by
                rw [h1]; ring
            _ = (6 : ℂ) ^ (u ^ 2) := by rw [mul_inv_cancel₀ h6_ne, mul_one]
        rw [h2, ← inv_pow, mul_add, pow_add, ← pow_mul, mul_assoc]
      have h9_rel : ((9 : ℂ)⁻¹) ^ ((U + k - u) * (t : ℕ)) =
          ((9 : ℂ)⁻¹) ^ ((U - u) * (t : ℕ)) * (((9 : ℂ)⁻¹) ^ (t : ℕ)) ^ k := by
        rw [show U + k - u = (U - u) + k by omega, add_mul, pow_add, mul_comm k (t : ℕ), ← pow_mul]
      rw [coeff_mul_C]
      change cCoeff (u, t) * (αMap (u, t)) ^ k =
        (Q_orb u t).coeff deg *
          ((6 : ℂ) ^ ((U + k - u) ^ 2) * ((9 : ℂ)⁻¹) ^ ((U + k - u) * (t : ℕ))) *
          ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹
      calc cCoeff (u, t) * (αMap (u, t)) ^ k
          = (Q_orb u t).coeff deg *
              (((6 : ℂ) ^ (u ^ 2) * ((36 : ℂ)⁻¹) ^ (u * U) * (((36 : ℂ)⁻¹) ^ u) ^ k) *
                (((9 : ℂ)⁻¹) ^ ((U - u) * (t : ℕ)) * (((9 : ℂ)⁻¹) ^ (t : ℕ)) ^ k)) := by
            simp only [cCoeff, αMap, mul_pow]; ring
        _ = (Q_orb u t).coeff deg *
              (((6 : ℂ) ^ ((U + k - u) ^ 2) * ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹) *
                ((9 : ℂ)⁻¹) ^ ((U + k - u) * (t : ℕ))) := by rw [← h6_rel, ← h9_rel]
        _ = (Q_orb u t).coeff deg *
              ((6 : ℂ) ^ ((U + k - u) ^ 2) * ((9 : ℂ)⁻¹) ^ ((U + k - u) * (t : ℕ))) *
              ((6 : ℂ) ^ ((U + k) ^ 2))⁻¹ := by ring
    let Ω : Finset ℂ := dom.image αMap
    have hΩ0 : ∀ α ∈ Ω, α ≠ 0 := by
      intro α hα
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hα
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    let polyΩ : ℂ → ℂ[X] := fun α ↦
      if h : ∃ x ∈ dom, αMap x = α then C (cCoeff h.choose) else 0
    have hΩ_sum : ∀ k : ℕ, ∑ α ∈ Ω, (polyΩ α).eval (k : ℂ) * α ^ k = 0 := by
      intro k
      rw [Finset.sum_image (fun x _ y _ hxy ↦ inv36_pow_mul_inv9_pow_inj hxy)]
      refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (hsum_k k)
      have hex : ∃ y ∈ dom, αMap y = αMap x := ⟨x, hx, rfl⟩
      have hch : hex.choose = x := inv36_pow_mul_inv9_pow_inj hex.choose_spec.2
      dsimp only [polyΩ]
      rw [dite_eq_left hex, hch, eval_C]
    have hx₀_mem : ((0 : ℕ), t₀) ∈ dom :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ U), Finset.mem_univ t₀⟩
    have hzero_poly := TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hΩ0 hΩ_sum
      (αMap (0, t₀)) (Finset.mem_image_of_mem αMap hx₀_mem)
    have hex₀ : ∃ y ∈ dom, αMap y = αMap (0, t₀) := ⟨(0, t₀), hx₀_mem, rfl⟩
    have hch₀ : hex₀.choose = (0, t₀) := inv36_pow_mul_inv9_pow_inj hex₀.choose_spec.2
    dsimp only [polyΩ] at hzero_poly
    rw [dite_eq_left hex₀, hch₀, C_eq_zero] at hzero_poly
    simp only [cCoeff, Q_orb, pow_zero, mul_one, zero_pow (by omega : 2 ≠ 0), zero_mul,
      Nat.sub_zero, hβ₀_mem, ↓reduceIte] at hzero_poly
    exact (mul_eq_zero.mp hzero_poly).resolve_right (pow_ne_zero _ (by norm_num))
  exact ht₀_ne hQt₀_zero

/-- The Cauchy product `cauchyTwoThreePowSq ℂ` is not $C^2$-finite over `ℂ`. -/
theorem not_isC2FiniteSeq_cauchyTwoThreePowSq_complex :
    ¬ IsC2FiniteSeq (cauchyTwoThreePowSq ℂ) := by
  rw [isC2FiniteSeq_iff]
  rintro ⟨r, hr⟩
  obtain ⟨r', _, Cseq, hC⟩ := (isC2FiniteOfOrder_iff r _).mp hr
  rw [isC2FiniteRecurrence_iff] at hC
  exact not_exists_infinite_cFinite_rec_cauchyTwoThreePowSq_complex
    ⟨r', Cseq, hC.1, Set.infinite_univ.mono (fun n _ ↦ hC.2.1 n), hC.2.2⟩

private theorem isC2FiniteSeq_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) {a : ℕ → R} (ha : IsC2FiniteSeq a) :
    IsC2FiniteSeq (φ ∘ a) := by
  obtain ⟨r, hr⟩ := (isC2FiniteSeq_iff a).mp ha
  obtain ⟨r', _, Cseq, hC⟩ := (isC2FiniteOfOrder_iff r a).mp hr
  rw [isC2FiniteRecurrence_iff] at hC
  rw [isC2FiniteSeq_iff]
  refine ⟨r', ?_⟩
  rw [isC2FiniteOfOrder_iff]
  refine ⟨r', le_rfl, fun i ↦ φ ∘ Cseq i, ?_⟩
  rw [isC2FiniteRecurrence_iff]
  refine ⟨fun i ↦ (hC.1 i).map φ, fun n hz ↦ hC.2.1 n ((map_eq_zero_iff φ hφ).mp hz), fun n ↦ ?_⟩
  change ∑ i : Fin (r' + 1), φ (Cseq i n) * φ (a (n + i)) = 0
  rw [← map_zero φ, ← hC.2.2 n, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ _ _).symm

/-- For any commutative ring `R` admitting an injective ring homomorphism into `ℂ`,
`cauchyTwoThreePowSq R` is not $C^2$-finite. -/
theorem not_isC2FiniteSeq_cauchyTwoThreePowSq_of_injective_hom {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) :
    ¬ IsC2FiniteSeq (cauchyTwoThreePowSq R) := by
  intro ha
  have hcomp : φ ∘ cauchyTwoThreePowSq R = cauchyTwoThreePowSq ℂ :=
    funext (map_cauchyTwoThreePowSq φ)
  exact not_isC2FiniteSeq_cauchyTwoThreePowSq_complex
    (hcomp ▸ isC2FiniteSeq_map_of_injective φ hφ ha)

/-- The Cauchy product `cauchyTwoThreePowSq ℝ` is not $C^2$-finite over `ℝ`. -/
theorem not_isC2FiniteSeq_cauchyTwoThreePowSq_real :
    ¬ IsC2FiniteSeq (cauchyTwoThreePowSq ℝ) :=
  not_isC2FiniteSeq_cauchyTwoThreePowSq_of_injective_hom Complex.ofRealHom Complex.ofReal_injective

/-- The Cauchy product `cauchyTwoThreePowSq ℚ` is not $C^2$-finite over `ℚ`. -/
theorem not_isC2FiniteSeq_cauchyTwoThreePowSq_rat :
    ¬ IsC2FiniteSeq (cauchyTwoThreePowSq ℚ) :=
  not_isC2FiniteSeq_cauchyTwoThreePowSq_of_injective_hom (algebraMap ℚ ℂ)
    (RingHom.injective (algebraMap ℚ ℂ))

/-- **Cauchy-product closure counterexample over `ℂ`.** Both `twoPowSqSeq ℂ` ($2^{n^2}$) and
`threePowSqSeq ℂ` ($3^{n^2}$) are $C^2$-finite, whereas their Cauchy product is not $C^2$-finite. -/
theorem counterexample_c2close_cauchy_complex :
    IsC2FiniteSeq (twoPowSqSeq ℂ) ∧ IsC2FiniteSeq (threePowSqSeq ℂ) ∧
      ¬ IsC2FiniteSeq
        (fun n ↦ ∑ i ∈ Finset.range (n + 1), twoPowSqSeq ℂ i * threePowSqSeq ℂ (n - i)) :=
  ⟨isC2FiniteSeq_twoPowSqSeq ℂ, isC2FiniteSeq_threePowSqSeq ℂ,
    not_isC2FiniteSeq_cauchyTwoThreePowSq_complex⟩

/-- **Cauchy-product closure counterexample over `ℝ`.** Both `twoPowSqSeq ℝ` ($2^{n^2}$) and
`threePowSqSeq ℝ` ($3^{n^2}$) are $C^2$-finite, whereas their Cauchy product is not $C^2$-finite. -/
theorem counterexample_c2close_cauchy_real :
    IsC2FiniteSeq (twoPowSqSeq ℝ) ∧ IsC2FiniteSeq (threePowSqSeq ℝ) ∧
      ¬ IsC2FiniteSeq
        (fun n ↦ ∑ i ∈ Finset.range (n + 1), twoPowSqSeq ℝ i * threePowSqSeq ℝ (n - i)) :=
  ⟨isC2FiniteSeq_twoPowSqSeq ℝ, isC2FiniteSeq_threePowSqSeq ℝ,
    not_isC2FiniteSeq_cauchyTwoThreePowSq_real⟩

/-- **Cauchy-product closure counterexample over `ℚ`.** Both `twoPowSqSeq ℚ` ($2^{n^2}$) and
`threePowSqSeq ℚ` ($3^{n^2}$) are $C^2$-finite, whereas their Cauchy product is not $C^2$-finite. -/
theorem counterexample_c2close_cauchy_rat :
    IsC2FiniteSeq (twoPowSqSeq ℚ) ∧ IsC2FiniteSeq (threePowSqSeq ℚ) ∧
      ¬ IsC2FiniteSeq
        (fun n ↦ ∑ i ∈ Finset.range (n + 1), twoPowSqSeq ℚ i * threePowSqSeq ℚ (n - i)) :=
  ⟨isC2FiniteSeq_twoPowSqSeq ℚ, isC2FiniteSeq_threePowSqSeq ℚ,
    not_isC2FiniteSeq_cauchyTwoThreePowSq_rat⟩

end CauchyCounterexample

/-! ### Part 4: All-orders counterexample to the unamended $DC$-finite converse -/

section EvenSeriesCounterexample

/-- Even-aerated Cauchy sequence $e_n = c_{n/2}$ for even $n$ and $0$ for odd $n$, whose formal
power series $f(X) = \sum_{m \ge 0} c_m X^{2m}$ is even. -/
def evenCauchyTwoThreePowSq (R : Type*) [Semiring R] (n : ℕ) : R :=
  if n % 2 = 0 then cauchyTwoThreePowSq R (n / 2) else 0

theorem evenCauchyTwoThreePowSq_def (R : Type*) [Semiring R] (n : ℕ) :
    evenCauchyTwoThreePowSq R n =
      if n % 2 = 0 then cauchyTwoThreePowSq R (n / 2) else 0 := by rfl

@[simp, grind =]
theorem evenCauchyTwoThreePowSq_apply (R : Type*) [Semiring R] (n : ℕ) :
    evenCauchyTwoThreePowSq R n =
      if n % 2 = 0 then cauchyTwoThreePowSq R (n / 2) else 0 := by rfl

private theorem rescale_neg_one_evenCauchyTwoThreePowSq (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (PowerSeries.mk (evenCauchyTwoThreePowSq R)) =
      PowerSeries.mk (evenCauchyTwoThreePowSq R) := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, evenCauchyTwoThreePowSq_apply]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [mul_zero]

private theorem dilatedDeriv_neg_one_evenCauchyTwoThreePowSq (R : Type*) [CommRing R] (r : ℕ) :
    dilatedDeriv (-1 : R) r (PowerSeries.mk (evenCauchyTwoThreePowSq R)) =
      dilatedDeriv (1 : R) r (PowerSeries.mk (evenCauchyTwoThreePowSq R)) := by
  rw [dilatedDeriv_def, rescale_neg_one_evenCauchyTwoThreePowSq, ← dilatedDeriv_one]

/-- Over any characteristic-zero field `K`, for every differential order `r : ℕ`, the generating
series `f = PowerSeries.mk (evenCauchyTwoThreePowSq K)` satisfies the homogeneous $DC$-finite
equation `(d/dX)^[r] (f(X)) - (d/dX)^[r] (f(-X)) = 0` of order `r` and polynomial degree `0` over
`{1, -1}`. -/
theorem isDCFiniteHomogEq_evenCauchyTwoThreePowSq (K : Type*) [Field K] [CharZero K]
    [DecidableEq K] (r : ℕ) :
    IsDCFiniteHomogEq r 0 ({1, -1} : Finset K)
      (fun α i ↦ if i = Fin.last r then (if α = 1 then 1 else if α = -1 then -1 else 0) else 0)
      (PowerSeries.mk (evenCauchyTwoThreePowSq K)) := by
  rw [isDCFiniteHomogEq_iff]
  have h1_ne : (1 : K) ≠ -1 := fun h ↦ two_ne_zero (by linear_combination h : (2 : K) = 0)
  refine ⟨?_, ⟨1, Finset.mem_insert_self 1 _, by simp⟩, ?_, ?_⟩
  · intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hneg
    · exact one_ne_zero
    · rw [Finset.mem_singleton.mp hneg]; exact neg_ne_zero.mpr one_ne_zero
  · intro α _ t
    split_ifs <;> simp
  · rw [Finset.sum_pair h1_ne]
    let sCoeff : K → K[X] := fun α ↦ if α = 1 then 1 else if α = -1 then -1 else 0
    have hsingle : ∀ α : K,
        (∑ t : Fin (r + 1), (if t = Fin.last r then sCoeff α else 0) •
            dilatedDeriv α t (PowerSeries.mk (evenCauchyTwoThreePowSq K))) =
          sCoeff α • dilatedDeriv α r (PowerSeries.mk (evenCauchyTwoThreePowSq K)) := by
      intro α
      rw [Finset.sum_eq_single (Fin.last r) (fun t _ ht ↦ by simp [ht])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    rw [hsingle 1, hsingle (-1)]
    simp only [sCoeff, ↓reduceIte, h1_ne.symm, one_smul, neg_one_smul,
      dilatedDeriv_neg_one_evenCauchyTwoThreePowSq, add_neg_cancel]

/-- Order-`0`, degree-`0` homogeneous $DC$-finite equation $f(X) - f(-X) = 0$ for
`evenCauchyTwoThreePowSq K`. -/
theorem isDCFiniteHomogEq_zero_evenCauchyTwoThreePowSq (K : Type*) [Field K] [CharZero K]
    [DecidableEq K] :
    IsDCFiniteHomogEq 0 0 ({1, -1} : Finset K)
      (fun α _ ↦ if α = 1 then 1 else if α = -1 then -1 else 0)
      (PowerSeries.mk (evenCauchyTwoThreePowSq K)) := by
  convert isDCFiniteHomogEq_evenCauchyTwoThreePowSq K 0 using 1
  funext α i
  simp [Fin.fin_one_eq_zero i]

/-- Order-`1`, degree-`0` homogeneous $DC$-finite equation
$\frac{d}{dX}(f(X)) - \frac{d}{dX}(f(-X)) = 0$ for `evenCauchyTwoThreePowSq K`. -/
theorem isDCFiniteHomogEq_one_evenCauchyTwoThreePowSq (K : Type*) [Field K] [CharZero K]
    [DecidableEq K] :
    IsDCFiniteHomogEq 1 0 ({1, -1} : Finset K)
      (fun α i ↦ if (i : ℕ) = 1 then (if α = 1 then 1 else if α = -1 then -1 else 0) else 0)
      (PowerSeries.mk (evenCauchyTwoThreePowSq K)) := by
  convert isDCFiniteHomogEq_evenCauchyTwoThreePowSq K 1 using 1
  funext α i
  simp [Fin.ext_iff]

private theorem isC2FiniteSeq_of_even_aerated {K : Type*} [CommRing K] {g : ℕ → K}
    (heven : IsC2FiniteSeq (fun n : ℕ ↦ if n % 2 = 0 then g (n / 2) else 0)) :
    IsC2FiniteSeq g := by
  set evenSeq : ℕ → K := fun n ↦ if n % 2 = 0 then g (n / 2) else 0
  obtain ⟨r₀, hr₀⟩ := (isC2FiniteSeq_iff evenSeq).mp heven
  obtain ⟨R, _, D, hD⟩ := (isC2FiniteOfOrder_iff r₀ evenSeq).mp hr₀
  rw [isC2FiniteRecurrence_iff] at hD
  obtain ⟨hD_cf, hD_ne, hD_rec⟩ := hD
  by_cases hR : R % 2 = 0
  · let S : ℕ := R / 2
    have hRS : R = 2 * S := by omega
    let Cseq : Fin (S + 1) → ℕ → K := fun l m ↦ D ⟨2 * l, by omega⟩ (2 * m)
    rw [isC2FiniteSeq_iff]
    refine ⟨S, ?_⟩
    rw [isC2FiniteOfOrder_iff]
    refine ⟨S, le_rfl, Cseq, ?_⟩
    rw [isC2FiniteRecurrence_iff]
    refine ⟨fun l ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
    · simpa only [Cseq, add_zero] using (hD_cf ⟨2 * l, by omega⟩).decimate 2 0
    · have hlast : (⟨2 * (Fin.last S : ℕ), by omega⟩ : Fin (R + 1)) = Fin.last R := by
        ext; simp [hRS]
      simpa only [Cseq, hlast] using hD_ne (2 * m)
    · have hm := hD_rec (2 * m)
      rw [← hm]
      have hfilt : ∑ i : Fin (R + 1), D i (2 * m) * evenSeq (2 * m + i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (R + 1) ↦ (i : ℕ) % 2 = 0),
            D i (2 * m) * evenSeq (2 * m + i) := by
        rw [Finset.sum_filter_of_ne]
        intro i _ hmul
        by_contra hi_odd
        exact hmul (by simp [evenSeq, hi_odd])
      rw [hfilt]
      refine Finset.sum_bij (fun l _ ↦ (⟨2 * l, by omega⟩ : Fin (R + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro l₁ _ l₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      · intro i hi
        have hi_ev : (i : ℕ) % 2 = 0 := (Finset.mem_filter.mp hi).2
        have hi_lt := i.isLt
        exact ⟨⟨(i : ℕ) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro l _
        have hev : (2 * m + 2 * (l : ℕ)) % 2 = 0 := by omega
        have hdiv : (2 * m + 2 * (l : ℕ)) / 2 = m + l := by omega
        simp only [Cseq, evenSeq, hev, ↓reduceIte, hdiv]
  · let S : ℕ := R / 2
    have hRS : R = 2 * S + 1 := by omega
    let Cseq : Fin (S + 2) → ℕ → K :=
      Fin.cases (fun _ ↦ 0) (fun l m ↦ D ⟨2 * l + 1, by omega⟩ (2 * m + 1))
    rw [isC2FiniteSeq_iff]
    refine ⟨S + 1, ?_⟩
    rw [isC2FiniteOfOrder_iff]
    refine ⟨S + 1, le_rfl, Cseq, ?_⟩
    rw [isC2FiniteRecurrence_iff]
    refine ⟨fun k ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
    · refine Fin.cases ?_ (fun l ↦ ?_) k
      · exact LinearRecurrence.IsCFinite.zero
      · simpa only [Cseq, Fin.cases_succ] using (hD_cf ⟨2 * l + 1, by omega⟩).decimate 2 1
    · have hlast_eq : Fin.last (S + 1) = (Fin.last S).succ := by ext; simp
      have hR_last : (⟨2 * (Fin.last S : ℕ) + 1, by omega⟩ : Fin (R + 1)) = Fin.last R := by
        ext; simp [hRS]
      rw [hlast_eq]
      simpa only [Cseq, Fin.cases_succ, hR_last] using hD_ne (2 * m + 1)
    · rw [Fin.sum_univ_succ]
      simp only [Cseq, Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, Fin.val_succ]
      have hm := hD_rec (2 * m + 1)
      rw [← hm]
      have hfilt : ∑ i : Fin (R + 1), D i (2 * m + 1) * evenSeq (2 * m + 1 + i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (R + 1) ↦ (i : ℕ) % 2 = 1),
            D i (2 * m + 1) * evenSeq (2 * m + 1 + i) := by
        rw [Finset.sum_filter_of_ne]
        intro i _ hmul
        by_contra hi_ev
        have hodd : (2 * m + 1 + (i : ℕ)) % 2 ≠ 0 := by omega
        exact hmul (by simp [evenSeq, hodd])
      rw [hfilt]
      refine Finset.sum_bij (fun l _ ↦ (⟨2 * l + 1, by omega⟩ : Fin (R + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro l₁ _ l₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      · intro i hi
        have hi_odd : (i : ℕ) % 2 = 1 := (Finset.mem_filter.mp hi).2
        have hi_lt := i.isLt
        exact ⟨⟨(i : ℕ) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro l _
        have hev : (2 * m + 1 + (2 * (l : ℕ) + 1)) % 2 = 0 := by omega
        have hdiv : (2 * m + 1 + (2 * (l : ℕ) + 1)) / 2 = m + ((l : ℕ) + 1) := by omega
        simp only [evenSeq, hev, ↓reduceIte, hdiv]

/-- `evenCauchyTwoThreePowSq ℂ` is not $C^2$-finite of any order over `ℂ`. -/
theorem not_isC2FiniteSeq_evenCauchyTwoThreePowSq_complex :
    ¬ IsC2FiniteSeq (evenCauchyTwoThreePowSq ℂ) := fun h ↦
  not_isC2FiniteSeq_cauchyTwoThreePowSq_complex (isC2FiniteSeq_of_even_aerated h)

/-- `evenCauchyTwoThreePowSq ℝ` is not $C^2$-finite of any order over `ℝ`. -/
theorem not_isC2FiniteSeq_evenCauchyTwoThreePowSq_real :
    ¬ IsC2FiniteSeq (evenCauchyTwoThreePowSq ℝ) := fun h ↦
  not_isC2FiniteSeq_cauchyTwoThreePowSq_real (isC2FiniteSeq_of_even_aerated h)

/-- `evenCauchyTwoThreePowSq ℚ` is not $C^2$-finite of any order over `ℚ`. -/
theorem not_isC2FiniteSeq_evenCauchyTwoThreePowSq_rat :
    ¬ IsC2FiniteSeq (evenCauchyTwoThreePowSq ℚ) := fun h ↦
  not_isC2FiniteSeq_cauchyTwoThreePowSq_rat (isC2FiniteSeq_of_even_aerated h)

/-- **All-orders counterexample to the unguarded $DC$-finite converse over `ℂ`.**
The generating series of `evenCauchyTwoThreePowSq ℂ` satisfies homogeneous $DC$-finite equations of
every differential order `r` (in particular orders `0` and `1`) and degree `0`, yet
`evenCauchyTwoThreePowSq ℂ` is not $C^2$-finite of any order. -/
theorem counterexample_conv_c2finite_all_orders_complex :
    let e := evenCauchyTwoThreePowSq ℂ
    (∃ (S : Finset ℂ) (q₀ : ℂ → Fin 1 → ℂ[X]) (q₁ : ℂ → Fin 2 → ℂ[X]),
      (∀ r : ℕ, ∃ q : ℂ → Fin (r + 1) → ℂ[X], IsDCFiniteHomogEq r 0 S q (PowerSeries.mk e)) ∧
        IsDCFiniteHomogEq 0 0 S q₀ (PowerSeries.mk e) ∧
        IsDCFiniteHomogEq 1 0 S q₁ (PowerSeries.mk e)) ∧
      ¬ IsC2FiniteSeq e := by
  classical
  exact ⟨⟨{1, -1}, _, _, fun r ↦ ⟨_, isDCFiniteHomogEq_evenCauchyTwoThreePowSq ℂ r⟩,
    isDCFiniteHomogEq_zero_evenCauchyTwoThreePowSq ℂ,
    isDCFiniteHomogEq_one_evenCauchyTwoThreePowSq ℂ⟩,
    not_isC2FiniteSeq_evenCauchyTwoThreePowSq_complex⟩

/-- **All-orders counterexample to the unguarded $DC$-finite converse over `ℝ`.**
The generating series of `evenCauchyTwoThreePowSq ℝ` satisfies homogeneous $DC$-finite equations of
every differential order `r` (in particular orders `0` and `1`) and degree `0`, yet
`evenCauchyTwoThreePowSq ℝ` is not $C^2$-finite of any order. -/
theorem counterexample_conv_c2finite_all_orders_real :
    let e := evenCauchyTwoThreePowSq ℝ
    (∃ (S : Finset ℝ) (q₀ : ℝ → Fin 1 → ℝ[X]) (q₁ : ℝ → Fin 2 → ℝ[X]),
      (∀ r : ℕ, ∃ q : ℝ → Fin (r + 1) → ℝ[X], IsDCFiniteHomogEq r 0 S q (PowerSeries.mk e)) ∧
        IsDCFiniteHomogEq 0 0 S q₀ (PowerSeries.mk e) ∧
        IsDCFiniteHomogEq 1 0 S q₁ (PowerSeries.mk e)) ∧
      ¬ IsC2FiniteSeq e := by
  classical
  exact ⟨⟨{1, -1}, _, _, fun r ↦ ⟨_, isDCFiniteHomogEq_evenCauchyTwoThreePowSq ℝ r⟩,
    isDCFiniteHomogEq_zero_evenCauchyTwoThreePowSq ℝ,
    isDCFiniteHomogEq_one_evenCauchyTwoThreePowSq ℝ⟩,
    not_isC2FiniteSeq_evenCauchyTwoThreePowSq_real⟩

/-- **All-orders counterexample to the unguarded $DC$-finite converse over `ℚ`.**
The generating series of `evenCauchyTwoThreePowSq ℚ` satisfies homogeneous $DC$-finite equations of
order `0` and of order `1` (and degree `0`) over `{1, -1}`, yet `evenCauchyTwoThreePowSq ℚ` is not
$C^2$-finite of any order. -/
theorem counterexample_conv_c2finite_all_orders_rat :
    let e := evenCauchyTwoThreePowSq ℚ
    IsDCFiniteHomogEq 0 0 ({1, -1} : Finset ℚ)
        (fun α _ ↦ if α = 1 then 1 else if α = -1 then -1 else 0) (PowerSeries.mk e) ∧
      IsDCFiniteHomogEq 1 0 ({1, -1} : Finset ℚ)
        (fun α i ↦ if (i : ℕ) = 1 then (if α = 1 then 1 else if α = -1 then -1 else 0) else 0)
        (PowerSeries.mk e) ∧
      ¬ IsC2FiniteSeq e :=
  ⟨isDCFiniteHomogEq_zero_evenCauchyTwoThreePowSq ℚ,
    isDCFiniteHomogEq_one_evenCauchyTwoThreePowSq ℚ,
    not_isC2FiniteSeq_evenCauchyTwoThreePowSq_rat⟩

end EvenSeriesCounterexample

end Papers.arxiv_2201_08035
