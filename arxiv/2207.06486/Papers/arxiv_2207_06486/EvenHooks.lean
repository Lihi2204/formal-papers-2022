module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_06486.Defs

import PaperLib.Combinatorics.Partition.ColoredAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Even Hook-Length Support, Vanishing Density, and PMF Asymptotics

This module formalizes the Section 1 and Section 2.1 results of Lang–Wan–Xu (`arXiv:2207.06486v2`)
for $t = 2$ (even hook lengths) under standard Lean axioms:

1. **Explicit coefficients and degree of $P_2(n, x)$**:
   `prop_explicit_coefficients_t_2`, `prop_explicit_coefficients_t_2_polygonal`,
   `hookDivPoly_two_ne_zero`, `cor_natDegree_p_2`, and `cor_deg_p_2`.
2. **Sparse support and zero asymptotic density**:
   `cor_vanishing_coefficients_t_2`, `cor_vanishing_coefficients_t_2_zero_density`, and
   `intro_thm_support_t2_a`, `intro_thm_support_t2_a_polygonal`, `intro_thm_support_t2_b`,
   `intro_thm_support_t2_c`.
3. **Meinardus–Hardy–Ramanujan PMF asymptotics and non-convergence**:
   `meinardusT2MainTerm`, `evenHookSupportFilter`, `neBot_evenHookSupportFilter`, `lem_meinardus`,
   `h2Approx`, `intro_thm_pmf_no_converge_a`, `intro_thm_pmf_no_converge_a_bounded`,
   `intro_thm_pmf_no_converge_b`, and `intro_thm_pmf_no_converge_b_not_tendsto`.

## Main declarations

- `prop_explicit_coefficients_t_2`, `prop_explicit_coefficients_t_2_polygonal`,
  `hookDivPoly_two_ne_zero`, `cor_natDegree_p_2`, `cor_deg_p_2`.
- `cor_vanishing_coefficients_t_2`, `cor_vanishing_coefficients_t_2_zero_density`.
- `intro_thm_support_t2_a`, `intro_thm_support_t2_a_polygonal`, `intro_thm_support_t2_b`,
  `intro_thm_support_t2_c`.
- `meinardusT2MainTerm`, `evenHookSupportFilter`, `neBot_evenHookSupportFilter`, `lem_meinardus`.
- `h2Approx`, `intro_thm_pmf_no_converge_a`, `intro_thm_pmf_no_converge_a_bounded`,
  `intro_thm_pmf_no_converge_b`, `intro_thm_pmf_no_converge_b_not_tendsto`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- `\label{intro_thm:support_t2}` (lines 212–219) and Remark (line 232):
  `intro_thm_support_t2_a`, `intro_thm_support_t2_a_polygonal`, `intro_thm_support_t2_b`,
  `intro_thm_support_t2_c`, `cor_vanishing_coefficients_t_2_zero_density`.
- `\label{intro_thm:pmf_no_converge}` (lines 315–324): `h2Approx`, `intro_thm_pmf_no_converge_a`,
  `intro_thm_pmf_no_converge_a_bounded`, `intro_thm_pmf_no_converge_b`,
  `intro_thm_pmf_no_converge_b_not_tendsto`.
- `\label{prop:explicit_coefficients_t_2}` (line 433): `prop_explicit_coefficients_t_2`,
  `prop_explicit_coefficients_t_2_polygonal`.
- `\label{cor:deg_p_2}` (line 441): `hookDivPoly_two_ne_zero`, `cor_natDegree_p_2`, `cor_deg_p_2`.
- `\label{cor:vanishing_coefficients_t_2}` (line 451): `cor_vanishing_coefficients_t_2`,
  `cor_vanishing_coefficients_t_2_zero_density`.
- `\label{lem:meinardus}` (line 475): `meinardusT2MainTerm`, `evenHookSupportFilter`,
  `neBot_evenHookSupportFilter`, `lem_meinardus`.
-/

public section

namespace Papers.arxiv_2207_06486

open Asymptotics Filter
open scoped BigOperators Topology

/-! ### Explicit coefficients, degree, and support density for $t = 2$ -/

/-- The $s$-gonal (polygonal) number $p_s(\ell) = \frac{(s - 2)\ell(\ell - 1)}{2} + \ell$,
equal to the triangular number $\ell(\ell + 1) / 2$ when $s = 3$. -/
def polygonalNumber (s ℓ : ℕ) : ℕ :=
  (s - 2) * ℓ * (ℓ - 1) / 2 + ℓ

theorem polygonalNumber_def :
    polygonalNumber = fun s ℓ : ℕ ↦ (s - 2) * ℓ * (ℓ - 1) / 2 + ℓ := by rfl

@[simp, grind =] theorem polygonalNumber_apply (s ℓ : ℕ) :
    polygonalNumber s ℓ = (s - 2) * ℓ * (ℓ - 1) / 2 + ℓ := by rfl

private lemma polygonalNumber_three_left (ℓ : ℕ) :
    polygonalNumber 3 ℓ = ℓ * (ℓ + 1) / 2 := by
  rw [polygonalNumber_apply]
  rcases ℓ with _ | k
  · rfl
  · have hsub : (3 - 2) * (k + 1) * (k + 1 - 1) = (k + 1) * k := by
      rw [show 3 - 2 = 1 from rfl, one_mul, Nat.add_sub_cancel]
    change (3 - 2) * (k + 1) * (k + 1 - 1) / 2 + (k + 1) = (k + 1) * (k + 1 + 1) / 2
    rw [hsub]
    have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd)
    have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have h3 : 2 * ((k + 1) * k / 2 + (k + 1)) = 2 * ((k + 1) * (k + 1 + 1) / 2) := by
      rw [Nat.mul_add, h1, h2]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h3

private lemma evenHookSupportCond_iff_polygonal (m n : ℕ) :
    (2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m) ↔
      (n : ℤ) - 2 * (m : ℤ) ∈ Set.range (fun ℓ : ℕ ↦ (polygonalNumber 3 ℓ : ℤ)) := by
  constructor
  · rintro ⟨hle, ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    dsimp only
    rw [polygonalNumber_three_left, hℓ, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  · rintro ⟨ℓ, hℓ⟩
    dsimp only at hℓ
    rw [polygonalNumber_three_left] at hℓ
    have hnn : (0 : ℤ) ≤ (n : ℤ) - 2 * (m : ℤ) := by rw [← hℓ]; exact Int.natCast_nonneg _
    have hle : 2 * m ≤ n := by omega
    refine ⟨hle, ℓ, Nat.cast_injective (R := ℤ) ?_⟩
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    exact hℓ

/-- Explicit formula for the $2$-divisible hook-count coefficients: $p_2(m, n) = a(m)$ when
$2m \le n$ and $n - 2m$ is a triangular number $\ell(\ell + 1)/2$, and $0$ otherwise. -/
theorem prop_explicit_coefficients_t_2 (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 2 m n =
      @ite ℕ (2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m)
        (Classical.propDecidable _) (twoColoredCount m) 0 := by
  rw [Nat.Partition.numPartitionsWithHookDivCount_eq (by decide : 1 ≤ 2) m n,
    Nat.Partition.numPCorePartitions_two, twoColoredCount_apply]
  by_cases hle : 2 * m ≤ n
  · rw [ite_eq_left hle]
    by_cases htri : ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m
    · rw [ite_eq_left htri, ite_eq_left ⟨hle, htri⟩, one_mul]
    · rw [ite_eq_right htri, ite_eq_right (fun h ↦ htri h.2), zero_mul]
  · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle h.1)]

/-- Polygonal-number form of `prop_explicit_coefficients_t_2`: $p_2(m, n) = a(m)$ when
$n - 2m \in \{p_3(\ell) \mid \ell \in \mathbb{N}\}$ in $\mathbb{Z}$, and $0$ otherwise. -/
theorem prop_explicit_coefficients_t_2_polygonal (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 2 m n =
      @ite ℕ ((n : ℤ) - 2 * (m : ℤ) ∈ Set.range (fun ℓ : ℕ ↦ (polygonalNumber 3 ℓ : ℤ)))
        (Classical.propDecidable _) (twoColoredCount m) 0 := by
  rw [prop_explicit_coefficients_t_2]
  by_cases h : 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m
  · rw [ite_eq_left h, ite_eq_left ((evenHookSupportCond_iff_polygonal m n).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hp ↦ h ((evenHookSupportCond_iff_polygonal m n).mpr hp))]

private lemma triangular_mod_two (n : ℕ) :
    2 * (n / 2) ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * (n / 2) := by
  refine ⟨by omega, n % 2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- Over any characteristic-zero semiring `R`, the $2$-divisible hook polynomial
`Nat.Partition.hookDivPoly R 2 n` is nonzero for every $n \in \mathbb{N}$. -/
theorem hookDivPoly_two_ne_zero {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    Nat.Partition.hookDivPoly R 2 n ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff (n / 2)) hzero
  rw [Polynomial.coeff_zero, Nat.Partition.coeff_hookDivPoly, prop_explicit_coefficients_t_2,
    ite_eq_left (triangular_mod_two n), Nat.cast_eq_zero] at hcoeff
  exact twoColoredCount_ne_zero (n / 2) hcoeff

/-- Over any characteristic-zero semiring `R`, `(Nat.Partition.hookDivPoly R 2 n).natDegree`
equals $\lfloor n / 2 \rfloor$. -/
theorem cor_natDegree_p_2 {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    (Nat.Partition.hookDivPoly R 2 n).natDegree = n / 2 := by
  refine le_antisymm (Nat.Partition.natDegree_hookDivPoly_le (by decide : 1 ≤ 2) n) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Nat.Partition.coeff_hookDivPoly, prop_explicit_coefficients_t_2,
    ite_eq_left (triangular_mod_two n), Nat.cast_ne_zero]
  exact twoColoredCount_ne_zero (n / 2)

/-- Over any characteristic-zero semiring `R`, `(Nat.Partition.hookDivPoly R 2 n).degree` equals
`((n / 2 : ℕ) : WithBot ℕ)`. -/
theorem cor_deg_p_2 {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    (Nat.Partition.hookDivPoly R 2 n).degree = ((n / 2 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (hookDivPoly_two_ne_zero (R := R) n), cor_natDegree_p_2]

private lemma nat_sqrt_mul_succ (ℓ : ℕ) : Nat.sqrt (ℓ * (ℓ + 1)) = ℓ := by
  refine le_antisymm ?_ (Nat.le_sqrt.mpr (by nlinarith))
  rw [← Nat.lt_succ_iff]
  exact Nat.sqrt_lt'.mpr (by nlinarith)

private lemma card_support_t_2_le (n : ℕ) :
    ((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
      (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card ≤
      Nat.sqrt (2 * n) + 1 := by
  let S := (Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
    (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)
  have hinj : Set.InjOn (fun m ↦ Nat.sqrt (2 * (n - 2 * m))) (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hp₁ : Nat.Partition.numPartitionsWithHookDivCount 2 m₁ n ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
    have hp₂ : Nat.Partition.numPartitionsWithHookDivCount 2 m₂ n ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
    rw [prop_explicit_coefficients_t_2] at hp₁ hp₂
    have h₁ : 2 * m₁ ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m₁ := by
      by_contra hnot; exact hp₁ (ite_eq_right hnot)
    have h₂ : 2 * m₂ ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m₂ := by
      by_contra hnot; exact hp₂ (ite_eq_right hnot)
    obtain ⟨hle₁, ℓ₁, hℓ₁⟩ := h₁
    obtain ⟨hle₂, ℓ₂, hℓ₂⟩ := h₂
    have he₁ : 2 * (n - 2 * m₁) = ℓ₁ * (ℓ₁ + 1) := by
      rw [← hℓ₁]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self ℓ₁).two_dvd
    have he₂ : 2 * (n - 2 * m₂) = ℓ₂ * (ℓ₂ + 1) := by
      rw [← hℓ₂]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self ℓ₂).two_dvd
    have hℓ_eq : ℓ₁ = ℓ₂ := by
      dsimp only at heq
      rwa [he₁, he₂, nat_sqrt_mul_succ, nat_sqrt_mul_succ] at heq
    rw [hℓ_eq] at hℓ₁
    rw [hℓ₁] at hℓ₂
    omega
  have hmaps : Set.MapsTo (fun m ↦ Nat.sqrt (2 * (n - 2 * m)))
      (S : Set ℕ) (Finset.Icc 0 (Nat.sqrt (2 * n)) : Set ℕ) := by
    intro m _
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Nat.sqrt_le_sqrt (by omega)⟩
  calc S.card ≤ (Finset.Icc 0 (Nat.sqrt (2 * n))).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Nat.sqrt (2 * n) + 1 := by simp

/-- The proportion of nonzero coefficients of $P_2(n, x)$ among $0 \le m \le \deg P_2(n, x)$ is
$O(n^{-1/2})$ as $n \to \infty$. -/
theorem cor_vanishing_coefficients_t_2 :
    (fun n : ℕ ↦
        (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
          ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (6 * Real.sqrt 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdeg_eq : (Nat.Partition.hookDivPoly ℝ 2 n).natDegree = n / 2 := cor_natDegree_p_2 n
  have hdeg_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hdeg_ge : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 3 * (n / 2) := by omega
    have hreal : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2 * n)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    refine Real.one_le_sqrt.mpr ?_
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_le :
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) ≤
        2 * Real.sqrt (2 * (n : ℝ)) := by
    have hle : (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) ≤
        (Nat.sqrt (2 * n) : ℝ) + 1 := by
      exact_mod_cast card_support_t_2_le n
    linarith
  rw [hdeg_eq] at hcard_le
  have hratio_le :
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
        ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ) ≤
        6 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hdeg_eq]
    have hmul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (n : ℝ)]
    have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)
          = (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    calc (((Finset.Icc 0 (n / 2)).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
            ((n / 2 : ℕ) : ℝ)
        ≤ (2 * Real.sqrt (2 * (n : ℝ))) / ((n : ℝ) / 3) :=
          div_le_div₀ (by positivity) hcard_le (by positivity) hdeg_ge
      _ = 6 * Real.sqrt 2 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ)) := by rw [hmul]; ring
      _ = 6 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hratio_le

/-- The proportion of vanishing coefficients of $P_2(n, x)$ among $0 \le m \le \deg P_2(n, x)$
converges to $1$ as $n \to \infty$. -/
theorem cor_vanishing_coefficients_t_2_zero_density :
    Filter.Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n = 0)).card : ℝ) /
          ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ))
      Filter.atTop (nhds 1) := by
  have hS_tend : Filter.Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
          ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ))
      Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact cor_vanishing_coefficients_t_2.trans_tendsto hrpow
  have hdeg_atTop : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [cor_natDegree_p_2]
    have hnat : n ≤ 3 * (n / 2) := by omega
    have hreal : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hinv_tend : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hdeg_atTop
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦
        1 + 1 / ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ) -
          (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
            ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ))
      Filter.atTop (nhds (1 + 0 - 0)) :=
    (tendsto_const_nhds.add hinv_tend).sub hS_tend
  rw [add_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  set D := (Nat.Partition.hookDivPoly ℝ 2 n).natDegree
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : D = n / 2 := cor_natDegree_p_2 n
    exact_mod_cast (by omega : 0 < D)
  have hsum :
      ((Finset.Icc 0 D).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n = 0)).card +
        ((Finset.Icc 0 D).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card =
        D + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 0 D) (p := fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n = 0)
    simpa [Nat.card_Icc] using hpart
  have hsumR :
      (((Finset.Icc 0 D).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n = 0)).card : ℝ) =
        (D : ℝ) + 1 -
          (((Finset.Icc 0 D).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) := by
    have hcast :
        (((Finset.Icc 0 D).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n = 0)).card : ℝ) +
          (((Finset.Icc 0 D).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) =
          (D : ℝ) + 1 := by exact_mod_cast hsum
    linarith
  dsimp only [D] at hsumR hD_pos ⊢
  rw [hsumR]
  field_simp [hD_pos.ne']

/-! ### Support characterization and subsequence non-convergence (Theorem 1.1) -/

/-- Equivalence characterizing the support of $p_2(m, n)$: $p_2(m, n) \ne 0$ if and only if
$2m \le n$ and $n - 2m$ is a triangular number. -/
theorem intro_thm_support_t2_a (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0 ↔
      2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m := by
  rw [prop_explicit_coefficients_t_2]
  by_cases h : 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ twoColoredCount_ne_zero m⟩
  · rw [ite_eq_right h]
    simp [h]

/-- Polygonal-number form of `intro_thm_support_t2_a`: $p_2(m, n) \ne 0$ if and only if
$n - 2m \in \{p_3(\ell) \mid \ell \in \mathbb{N}\}$ in $\mathbb{Z}$. -/
theorem intro_thm_support_t2_a_polygonal (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0 ↔
      (n : ℤ) - 2 * (m : ℤ) ∈ Set.range (fun ℓ : ℕ ↦ (polygonalNumber 3 ℓ : ℤ)) :=
  (intro_thm_support_t2_a m n).trans (evenHookSupportCond_iff_polygonal m n)

/-- Asymptotic $O(n^{-1/2})$ decay of the nonzero coefficient density of $P_2(n, x)$. -/
theorem intro_thm_support_t2_b :
    (fun n : ℕ ↦
        (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 2 n).natDegree).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 2 m n ≠ 0)).card : ℝ) /
          ((Nat.Partition.hookDivPoly ℝ 2 n).natDegree : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
  cor_vanishing_coefficients_t_2

private lemma scaledSupportDomain_scale_mul {n₀ m₀ s : ℕ} (hn₀ : 1 ≤ n₀) (hm₀ : 2 * m₀ ≤ n₀)
    (hs : 1 ≤ s) :
    let n' := s ^ 2 * n₀
    let m' := (s * (s - 1) / 2) * n₀ + s * m₀
    1 ≤ n' ∧ m' ≤ n' / 2 ∧ n' - 2 * m' = s * (n₀ - 2 * m₀) ∧
      ((n' : ℝ) - 2 * (m' : ℝ)) * Real.pi / Real.sqrt (3 * ((2 : ℝ) - 1) * (n' : ℝ)) =
        ((n₀ : ℝ) - 2 * (m₀ : ℝ)) * Real.pi / Real.sqrt (3 * ((2 : ℝ) - 1) * (n₀ : ℝ)) := by
  intro n' m'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h2div : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
    Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self r).two_dvd)
  have hn'_pos : 1 ≤ n' := by
    have hs2 : 1 ≤ (r + 1) ^ 2 := by nlinarith
    exact Nat.mul_pos hs2 hn₀
  have hadd : 2 * m' + (r + 1) * (n₀ - 2 * m₀) = n' := by
    dsimp only [n', m']
    have hsub : (r + 1) - 1 = r := Nat.add_sub_cancel r 1
    rw [hsub]
    calc 2 * (((r + 1) * r / 2) * n₀ + (r + 1) * m₀) + (r + 1) * (n₀ - 2 * m₀)
        = (2 * ((r + 1) * r / 2)) * n₀ + (r + 1) * (2 * m₀ + (n₀ - 2 * m₀)) := by ring
      _ = ((r + 1) * r) * n₀ + (r + 1) * n₀ := by rw [h2div, Nat.add_sub_cancel' hm₀]
      _ = (r + 1) ^ 2 * n₀ := by ring
  have hle : 2 * m' ≤ n' := by omega
  have hdiff : n' - 2 * m' = (r + 1) * (n₀ - 2 * m₀) := by omega
  have hm_le : m' ≤ n' / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  refine ⟨hn'_pos, hm_le, hdiff, ?_⟩
  have hs0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnum : (n' : ℝ) - 2 * (m' : ℝ) = ((r + 1 : ℕ) : ℝ) * ((n₀ : ℝ) - 2 * (m₀ : ℝ)) := by
    calc (n' : ℝ) - 2 * (m' : ℝ)
        = (n' : ℝ) - ((2 * m' : ℕ) : ℝ) := by push_cast; rfl
      _ = ((n' - 2 * m' : ℕ) : ℝ) := (Nat.cast_sub hle).symm
      _ = (((r + 1) * (n₀ - 2 * m₀) : ℕ) : ℝ) := by rw [hdiff]
      _ = ((r + 1 : ℕ) : ℝ) * ((n₀ : ℝ) - 2 * (m₀ : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hm₀]; push_cast; rfl
  have hden : Real.sqrt (3 * ((2 : ℝ) - 1) * (n' : ℝ)) =
      ((r + 1 : ℕ) : ℝ) * Real.sqrt (3 * ((2 : ℝ) - 1) * (n₀ : ℝ)) := by
    have hn'R : (n' : ℝ) = ((r + 1 : ℕ) : ℝ) ^ 2 * (n₀ : ℝ) := by
      dsimp only [n']; push_cast; ring
    rw [hn'R, show 3 * ((2 : ℝ) - 1) * (((r + 1 : ℕ) : ℝ) ^ 2 * (n₀ : ℝ)) =
        (((r + 1 : ℕ) : ℝ) ^ 2) * (3 * ((2 : ℝ) - 1) * (n₀ : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hnum, hden]
  have hden0 : Real.sqrt (3 * ((2 : ℝ) - 1) * (n₀ : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs0, hden0]

private lemma not_triangular_eight_mul_sq_add_one (k₀ j : ℕ) (hk₀ : 1 ≤ k₀) :
    ¬ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = 8 * k₀ * (j + 1) ^ 2 * k₀ := by
  rintro ⟨ℓ, hℓ⟩
  have h2 : ℓ * (ℓ + 1) = 2 * (8 * k₀ * (j + 1) ^ 2 * k₀) := by
    rw [← hℓ]; exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self ℓ).two_dvd).symm
  let A : ℕ := 8 * k₀ * (j + 1)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hsq : (2 * ℓ + 1) ^ 2 = A ^ 2 + 1 := by
    dsimp [A]
    linear_combination 4 * h2
  have hgt : A < 2 * ℓ + 1 := by
    by_contra! hle
    have : (2 * ℓ + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hle2 : A + 1 ≤ 2 * ℓ + 1 := hgt
  have hpow : (A + 1) ^ 2 ≤ (2 * ℓ + 1) ^ 2 := Nat.pow_le_pow_left hle2 2
  nlinarith

/-- Failure of pointwise convergence along support-preserving subsequences for $t = 2$: for every
$n_0 \ge 1$ and $x \in \mathcal{S}_{2; n_0}$, there exists a strictly increasing sequence
$\{n_j\}$ such that $x \in \mathcal{S}_{2; n_j}$ for all $j$ and $f_{2; n_j}(x)$ does not
converge to $g_2(x)$. -/
theorem intro_thm_support_t2_c {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {x : ℝ}
    (hx : x ∈ scaledSupportDomain 2 n₀) :
    ∃ nseq : ℕ → ℕ, StrictMono nseq ∧
      (∀ j : ℕ, 1 ≤ nseq j ∧ x ∈ scaledSupportDomain 2 (nseq j)) ∧
      ¬ Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 2 (nseq j) x)
          Filter.atTop (nhds (limitingGammaPDF 2 x)) := by
  let m₀ := scaledSupportIndex 2 n₀ x
  have hm₀_le : m₀ ≤ n₀ / 2 := (scaledSupportIndex_spec hx).1
  have hm₀_mul : 2 * m₀ ≤ n₀ := by omega
  have hx_eq : x = ((n₀ : ℝ) - ((2 : ℕ) : ℝ) * (m₀ : ℝ)) * Real.pi /
      Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (n₀ : ℝ)) :=
    eq_div_scaledSupportIndex_of_mem (by decide : 2 ≤ 2) hn₀ hx
  by_cases hk₀ : n₀ - 2 * m₀ = 0
  · let s : ℕ → ℕ := fun j ↦ j + 2
    let nseq : ℕ → ℕ := fun j ↦ (s j) ^ 2 * n₀
    let mseq : ℕ → ℕ := fun j ↦ (s j * (s j - 1) / 2) * n₀ + s j * m₀
    have hs_mono : StrictMono nseq := fun i j hij ↦ by
      have : s i < s j := by dsimp [s]; omega
      have : (s i) ^ 2 < (s j) ^ 2 := Nat.pow_lt_pow_left this (by decide)
      exact Nat.mul_lt_mul_of_pos_right this hn₀
    have hmem : ∀ j : ℕ, 1 ≤ nseq j ∧ x ∈ scaledSupportDomain 2 (nseq j) := fun j ↦ by
      have hsc := scaledSupportDomain_scale_mul hn₀ hm₀_mul (s := s j) (by dsimp [s]; omega)
      refine ⟨hsc.1, ?_⟩
      have hxj' : x = ((nseq j : ℝ) - ((2 : ℕ) : ℝ) * (mseq j : ℝ)) * Real.pi /
          Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (nseq j : ℝ)) := by
        simpa only [Nat.cast_ofNat] using hx_eq.trans hsc.2.2.2.symm
      rw [hxj']
      exact div_mem_scaledSupportDomain (by decide : 2 ≤ 2) hsc.1 hsc.2.1
    have hx_zero : x = 0 := by
      rw [hx_eq]
      have hn0_eq : n₀ = 2 * m₀ := by omega
      simp [hn0_eq]
    have hpdf_zero : limitingGammaPDF 2 x = 0 := by rw [hx_zero, limitingGammaPDF_two_zero]
    have hM_atTop : Filter.Tendsto mseq Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨B, fun j hj ↦ ?_⟩
      have hn0_eq : n₀ = 2 * m₀ := by omega
      have hm₀_pos : 1 ≤ m₀ := by omega
      have hmul : j + 2 ≤ (j + 2) * m₀ := Nat.le_mul_of_pos_right _ hm₀_pos
      have hle : j + 2 ≤ mseq j := by
        dsimp [mseq, s]
        omega
      omega
    have hN_atTop : Filter.Tendsto nseq Filter.atTop Filter.atTop := hs_mono.tendsto_atTop
    have h_a_ratio : Filter.Tendsto
        (fun j : ℕ ↦ (twoColoredCount (mseq j) : ℝ) /
          Combinatorics.coloredPartitionMainTerm 2 (mseq j))
        Filter.atTop (nhds 1) := by
      have h1 : (fun j : ℕ ↦ (twoColoredCount (mseq j) : ℝ)) ~[Filter.atTop]
          (fun j : ℕ ↦ Combinatorics.coloredPartitionMainTerm 2 (mseq j)) := by
        simp_rw [twoColoredCount_apply]
        exact (Combinatorics.isEquivalent_weightedPartitionCount_const
          (by decide : 1 ≤ 2)).comp_tendsto hM_atTop
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp h1
      filter_upwards [hM_atTop.eventually_ge_atTop 1] with j hj
      exact (Combinatorics.coloredPartitionMainTerm_pos (by decide : 1 ≤ 2) hj).ne'
    have h_p_ratio : Filter.Tendsto
        (fun j : ℕ ↦ (Fintype.card (nseq j).Partition : ℝ) /
          Nat.Partition.hardyRamanujanMainTerm (nseq j))
        Filter.atTop (nhds 1) := by
      have h1 : (fun j : ℕ ↦ (Fintype.card (nseq j).Partition : ℝ)) ~[Filter.atTop]
          (fun j : ℕ ↦ Nat.Partition.hardyRamanujanMainTerm (nseq j)) :=
        Nat.Partition.isEquivalent_card_partition.comp_tendsto hN_atTop
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp h1
      filter_upwards [hN_atTop.eventually_ge_atTop 1] with j hj
      exact (Nat.Partition.hardyRamanujanMainTerm_pos hj).ne'
    have h_err_tend : Filter.Tendsto
        (fun j : ℕ ↦
          ((twoColoredCount (mseq j) : ℝ) /
            Combinatorics.coloredPartitionMainTerm 2 (mseq j)) /
          ((Fintype.card (nseq j).Partition : ℝ) /
            Nat.Partition.hardyRamanujanMainTerm (nseq j)))
        Filter.atTop (nhds 1) := by
      have hdiv := h_a_ratio.div h_p_ratio one_ne_zero
      rwa [div_one] at hdiv
    let c₀ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) / (2 * Real.pi)
    have hc₀_pos : 0 < c₀ := by positivity
    have h_main_atTop : Filter.Tendsto
        (fun j : ℕ ↦ c₀ * (mseq j : ℝ) ^ (1 / 4 : ℝ))
        Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop hc₀_pos ?_
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hM_atTop)
    have h_prod_atTop : Filter.Tendsto
        (fun j : ℕ ↦ (c₀ * (mseq j : ℝ) ^ (1 / 4 : ℝ)) *
          (((twoColoredCount (mseq j) : ℝ) /
            Combinatorics.coloredPartitionMainTerm 2 (mseq j)) /
          ((Fintype.card (nseq j).Partition : ℝ) /
            Nat.Partition.hardyRamanujanMainTerm (nseq j))))
        Filter.atTop Filter.atTop :=
      h_main_atTop.atTop_mul_pos zero_lt_one h_err_tend
    have h_pmf_atTop : Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 2 (nseq j) x)
        Filter.atTop Filter.atTop := by
      refine h_prod_atTop.congr' ?_
      filter_upwards with j
      have hsc := scaledSupportDomain_scale_mul hn₀ hm₀_mul (s := s j) (by dsimp [s]; omega)
      have hnj : 1 ≤ nseq j := hsc.1
      have hmj : mseq j ≤ nseq j / 2 := hsc.2.1
      have hdiff : nseq j - 2 * mseq j = s j * (n₀ - 2 * m₀) := hsc.2.2.1
      have hdiff0 : nseq j - 2 * mseq j = 0 := by rw [hdiff, hk₀, mul_zero]
      have h2m_le : 2 * mseq j ≤ nseq j := by
        have h := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
          (by simpa [mul_comm] using hmj)
        omega
      have hn_eq : nseq j = 2 * mseq j := by omega
      have hm_pos : 1 ≤ mseq j := by
        have hpos : 1 ≤ nseq j := hnj
        omega
      have hm0 : (0 : ℝ) < (mseq j : ℝ) := by exact_mod_cast hm_pos
      have hp_eq : Nat.Partition.numPartitionsWithHookDivCount 2 (mseq j) (nseq j) =
          twoColoredCount (mseq j) := by
        rw [prop_explicit_coefficients_t_2, ite_eq_left]
        exact ⟨by omega, 0, by simp [hdiff0]⟩
      have hidx : scaledSupportIndex 2 (nseq j) x = mseq j := by
        rw [hx_zero]
        have hzero : ((nseq j : ℝ) - ((2 : ℕ) : ℝ) * (mseq j : ℝ)) * Real.pi /
            Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (nseq j : ℝ)) = 0 := by
          have hnR : (nseq j : ℝ) = 2 * (mseq j : ℝ) := by exact_mod_cast hn_eq
          simp [hnR]
        rw [← hzero]
        exact scaledSupportIndex_div (by decide : 2 ≤ 2) hnj (mseq j)
      rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 2) hnj (hmem j).2,
        hidx, hp_eq]
      have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 * (3 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        norm_num
      have hsqrt_n : Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (nseq j : ℝ)) =
          (3 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ) := by
        have hnR : (nseq j : ℝ) = 2 * (mseq j : ℝ) := by exact_mod_cast hn_eq
        rw [hnR, show 3 * (((2 : ℕ) : ℝ) - 1) * (2 * (mseq j : ℝ)) =
          3 * 2 * (mseq j : ℝ) by norm_num; ring]
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hexp_eq : Real.exp (2 * Real.pi * Real.sqrt ((mseq j : ℝ) / 3)) =
          Real.exp (Real.pi * Real.sqrt (2 * (nseq j : ℝ) / 3)) := by
        congr 1
        have hnR : (nseq j : ℝ) = 2 * (mseq j : ℝ) := by exact_mod_cast hn_eq
        rw [hnR, show 2 * (2 * (mseq j : ℝ)) / 3 = (2 : ℝ) ^ 2 * ((mseq j : ℝ) / 3) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        ring
      have hpow_m : (mseq j : ℝ) ^ (1 / 4 : ℝ) * (mseq j : ℝ) ^ (5 / 4 : ℝ) =
          (mseq j : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hm0, show (1 / 4 : ℝ) + 5 / 4 = 1 + 1 / 2 by norm_num,
          Real.rpow_add hm0, Real.rpow_one]
      have hpow_2 : (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_one]
      have hM2_pos : Combinatorics.coloredPartitionMainTerm 2 (mseq j) ≠ 0 :=
        (Combinatorics.coloredPartitionMainTerm_pos (by decide : 1 ≤ 2) hm_pos).ne'
      have hHR_pos : Nat.Partition.hardyRamanujanMainTerm (nseq j) ≠ 0 :=
        (Nat.Partition.hardyRamanujanMainTerm_pos hnj).ne'
      have hcard_pos : (Fintype.card (nseq j).Partition : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Combinatorics.coloredPartitionMainTerm_two] at hM2_pos
      rw [Nat.Partition.hardyRamanujanMainTerm_def] at hHR_pos
      rw [Combinatorics.coloredPartitionMainTerm_two, Nat.Partition.hardyRamanujanMainTerm_def]
      have hnR : (nseq j : ℝ) = 2 * (mseq j : ℝ) := by exact_mod_cast hn_eq
      dsimp only [c₀]
      rw [hsqrt_n, ← hexp_eq]
      field_simp [hM2_pos, hHR_pos, hcard_pos, Real.pi_pos.ne']
      rw [hnR]
      push_cast
      have h3_sq : Real.sqrt 3 * (3 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
      have hlhs : (2 : ℝ) ^ (3 / 2 : ℝ) * (mseq j : ℝ) ^ (1 / 4 : ℝ) *
          (twoColoredCount (mseq j) : ℝ) * 12 * (mseq j : ℝ) ^ (5 / 4 : ℝ) * 2 =
          48 * (twoColoredCount (mseq j) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            (mseq j : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ) := by
        calc _ = 24 * (twoColoredCount (mseq j) : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) *
              ((mseq j : ℝ) ^ (1 / 4 : ℝ) * (mseq j : ℝ) ^ (5 / 4 : ℝ)) := by ring
          _ = 24 * (twoColoredCount (mseq j) : ℝ) * (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
              ((mseq j : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ)) := by rw [hpow_2, hpow_m]
          _ = _ := by ring
      have hrhs : (4 : ℝ) * 2 * (twoColoredCount (mseq j) : ℝ) * Real.sqrt 3 *
          (2 * (mseq j : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          (mseq j : ℝ) ^ (1 / 2 : ℝ) =
          48 * (twoColoredCount (mseq j) : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            (mseq j : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ) := by
        calc _ = 16 * (twoColoredCount (mseq j) : ℝ) * (Real.sqrt 3 * (3 : ℝ) ^ (1 / 2 : ℝ)) *
              (2 : ℝ) ^ (1 / 2 : ℝ) * (mseq j : ℝ) * (mseq j : ℝ) ^ (1 / 2 : ℝ) := by ring
          _ = _ := by rw [h3_sq]; ring
      exact hlhs.trans hrhs.symm
    refine ⟨nseq, hs_mono, hmem, ?_⟩
    rw [hpdf_zero]
    exact not_tendsto_nhds_of_tendsto_atTop h_pmf_atTop 0
  · have hk₀_pos : 1 ≤ n₀ - 2 * m₀ := Nat.pos_of_ne_zero hk₀
    let k₀ := n₀ - 2 * m₀
    let s : ℕ → ℕ := fun j ↦ 8 * k₀ * (j + 1) ^ 2
    let nseq : ℕ → ℕ := fun j ↦ (s j) ^ 2 * n₀
    let mseq : ℕ → ℕ := fun j ↦ (s j * (s j - 1) / 2) * n₀ + s j * m₀
    have hs_mono : StrictMono nseq := fun i j hij ↦ by
      have hj1 : i + 1 < j + 1 := Nat.add_lt_add_right hij 1
      have hsq : (i + 1) ^ 2 < (j + 1) ^ 2 := Nat.pow_lt_pow_left hj1 (by decide)
      have hs_lt : s i < s j := by dsimp [s]; exact Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      have hs_sq : (s i) ^ 2 < (s j) ^ 2 := Nat.pow_lt_pow_left hs_lt (by decide)
      exact Nat.mul_lt_mul_of_pos_right hs_sq hn₀
    have hmem : ∀ j : ℕ, 1 ≤ nseq j ∧ x ∈ scaledSupportDomain 2 (nseq j) := fun j ↦ by
      have hs_pos : 1 ≤ s j := Nat.succ_le_of_lt (by dsimp [s]; positivity)
      obtain ⟨hnj, hmj, _, hxj⟩ := scaledSupportDomain_scale_mul hn₀ hm₀_mul hs_pos
      refine ⟨hnj, ?_⟩
      have hxj' : x = ((nseq j : ℝ) - ((2 : ℕ) : ℝ) * (mseq j : ℝ)) * Real.pi /
          Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (nseq j : ℝ)) := by
        simpa only [Nat.cast_ofNat] using hx_eq.trans hxj.symm
      rw [hxj']
      exact div_mem_scaledSupportDomain (by decide : 2 ≤ 2) hnj hmj
    have h_zero : ∀ j : ℕ, scaledHookDivPMF 2 (nseq j) x = 0 := fun j ↦ by
      have hs_pos : 1 ≤ s j := Nat.succ_le_of_lt (by dsimp [s]; positivity)
      obtain ⟨hnj, _, hdiff, hxj⟩ := scaledSupportDomain_scale_mul hn₀ hm₀_mul hs_pos
      have hxj' : x = ((nseq j : ℝ) - ((2 : ℕ) : ℝ) * (mseq j : ℝ)) * Real.pi /
          Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (nseq j : ℝ)) := by
        simpa only [Nat.cast_ofNat] using hx_eq.trans hxj.symm
      have hidx : scaledSupportIndex 2 (nseq j) x = mseq j := by
        rw [hxj']; exact scaledSupportIndex_div (by decide : 2 ≤ 2) hnj (mseq j)
      have hnot_tri : ¬ (2 * mseq j ≤ nseq j ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = nseq j - 2 * mseq j) := by
        rintro ⟨_, htri⟩
        rw [hdiff] at htri
        exact not_triangular_eight_mul_sq_add_one k₀ j hk₀_pos htri
      have hp_zero : Nat.Partition.numPartitionsWithHookDivCount 2 (mseq j) (nseq j) = 0 := by
        rw [prop_explicit_coefficients_t_2, ite_eq_right hnot_tri]
      rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 2) hnj (hmem j).2,
        hidx, hp_zero]
      simp
    have hx_pos : 0 < x := by
      rw [hx_eq]
      have hkR : (0 : ℝ) < (n₀ : ℝ) - ((2 : ℕ) : ℝ) * (m₀ : ℝ) := by
        have : (n₀ : ℝ) - ((2 : ℕ) : ℝ) * (m₀ : ℝ) = ((n₀ - 2 * m₀ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hm₀_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [this]
        exact_mod_cast hk₀_pos
      have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
      positivity
    have hpdf_pos : 0 < limitingGammaPDF 2 x := limitingGammaPDF_pos (by decide : 2 ≤ 2) hx_pos
    refine ⟨nseq, hs_mono, hmem, fun htend ↦ ?_⟩
    have htend0 : Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 2 (nseq j) x)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr (fun j ↦ (h_zero j).symm)
    exact hpdf_pos.ne (tendsto_nhds_unique htend0 htend)

/-! ### Meinardus–Hardy–Ramanujan PMF asymptotics (Lemma 2.5 and Theorem 1.3) -/

/-- Meinardus–Hardy–Ramanujan main term approximating $p_2(m, n) / p(n)$:
$$\frac{n \exp(\pi \sqrt{2/3}\,(\sqrt{2m} - \sqrt{n}))}{3^{1/4} m^{5/4}}.$$ -/
noncomputable def meinardusT2MainTerm (m n : ℕ) : ℝ :=
  (n : ℝ) *
      Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
    ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ))

theorem meinardusT2MainTerm_def :
    meinardusT2MainTerm = fun m n : ℕ ↦
      (n : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
        ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)) := by rfl

@[simp, grind =] theorem meinardusT2MainTerm_apply (m n : ℕ) :
    meinardusT2MainTerm m n =
      (n : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
        ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)) := by rfl

/-- Filter on $n \in \mathbb{N}$ tending to $+\infty$ along integers satisfying $2m \le n$ and
$n - 2m$ triangular. -/
def evenHookSupportFilter (m : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m}

theorem evenHookSupportFilter_def :
    evenHookSupportFilter = fun m : ℕ ↦
      Filter.atTop ⊓
        Filter.principal {n : ℕ | 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m} := by rfl

@[simp, grind =] theorem evenHookSupportFilter_apply (m : ℕ) :
    evenHookSupportFilter m =
      Filter.atTop ⊓
        Filter.principal {n : ℕ | 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m} := by rfl

/-- For every $m \in \mathbb{N}$, `evenHookSupportFilter m` is nontrivial (`NeBot`). -/
theorem neBot_evenHookSupportFilter (m : ℕ) : Filter.NeBot (evenHookSupportFilter m) := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hemp : ∅ ∈ evenHookSupportFilter m := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
  rw [evenHookSupportFilter_apply, Filter.mem_inf_principal] at hemp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hemp
  let n := 2 * m + N * (N + 1) / 2
  have hN_le : N ≤ n := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · exact Nat.zero_le _
    · have : N ≤ N * (N + 1) / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by nlinarith)
      omega
  have hn_mem : n ∈ {n : ℕ | 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m} :=
    ⟨by omega, N, by omega⟩
  exact hN n hN_le hn_mem

private lemma coloredPartitionMainTerm_two_div_hardyRamanujan {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Combinatorics.coloredPartitionMainTerm 2 m / Nat.Partition.hardyRamanujanMainTerm n =
      meinardusT2MainTerm m n := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Combinatorics.coloredPartitionMainTerm_two, Nat.Partition.hardyRamanujanMainTerm_def,
    meinardusT2MainTerm_apply]
  have hexp :
      Real.exp (2 * Real.pi * Real.sqrt ((m : ℝ) / 3)) /
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) =
        Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
          (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) := by
    rw [← Real.exp_sub]
    congr 1
    have h1 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (2 * (m : ℝ)) = 2 * Real.sqrt ((m : ℝ) / 3) := by
      rw [← Real.sqrt_mul (by norm_num),
        show (2 / 3 : ℝ) * (2 * (m : ℝ)) = (2 : ℝ) ^ 2 * ((m : ℝ) / 3) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (2 * (n : ℝ) / 3) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    rw [mul_sub, mul_assoc Real.pi, mul_assoc Real.pi, h1, h2]
    ring
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 * (3 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have hcoeff :
      ((3 : ℝ) ^ (1 / 4 : ℝ) / (12 * (m : ℝ) ^ (5 / 4 : ℝ))) * (4 * Real.sqrt 3 * (n : ℝ)) =
        (n : ℝ) / ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 4 * (n : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ) * h3
  calc ((3 : ℝ) ^ (1 / 4 : ℝ) / (12 * (m : ℝ) ^ (5 / 4 : ℝ)) *
          Real.exp (2 * Real.pi * Real.sqrt ((m : ℝ) / 3))) /
          (Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)))
      = (((3 : ℝ) ^ (1 / 4 : ℝ) / (12 * (m : ℝ) ^ (5 / 4 : ℝ))) * (4 * Real.sqrt 3 * (n : ℝ))) *
          (Real.exp (2 * Real.pi * Real.sqrt ((m : ℝ) / 3)) /
            Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) := by
        field_simp
    _ = ((n : ℝ) / ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ))) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) := by rw [hcoeff, hexp]
    _ = (n : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
          ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)) := by ring

/-- **Lemma 2.5**: There exists a relative-error sequence $\widetilde{\beta}_2(m) =
O_\varepsilon(m^{-1/4 + \varepsilon})$ such that for every $m \ge 1$, $p_2(m, n) / p(n) \sim
\mathrm{meinardusT2MainTerm}(m, n)(1 + \widetilde{\beta}_2(m))$ along `evenHookSupportFilter m`. -/
theorem lem_meinardus :
    ∃ βTilde₂ : ℕ → ℝ,
      (∀ ε : ℝ, 0 < ε →
        βTilde₂ =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 4 : ℝ) + ε))) ∧
      ∀ m : ℕ, 1 ≤ m →
        (fun n : ℕ ↦
          (Nat.Partition.numPartitionsWithHookDivCount 2 m n : ℝ) /
            (Fintype.card n.Partition : ℝ)) ~[evenHookSupportFilter m]
          (fun n : ℕ ↦ meinardusT2MainTerm m n * (1 + βTilde₂ m)) := by
  obtain ⟨β, hβ_eq, hβ_O⟩ :=
    Combinatorics.exists_relError_weightedPartitionCount_const (by decide : 1 ≤ 2)
  refine ⟨β, fun ε hε ↦ Combinatorics.isBigO_relError_rpow_neg_quarter_add hβ_O hε.le,
    fun m hm ↦ ?_⟩
  let c : ℝ := Combinatorics.coloredPartitionMainTerm 2 m * (1 + β m)
  have hc_eq : (twoColoredCount m : ℝ) = c := by
    rw [twoColoredCount_apply]
    exact hβ_eq m hm
  have hinv : (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ)⁻¹) ~[evenHookSupportFilter m]
      (fun n : ℕ ↦ (Nat.Partition.hardyRamanujanMainTerm n)⁻¹) :=
    (Nat.Partition.isEquivalent_card_partition.mono inf_le_left).inv
  have hmul : (fun n : ℕ ↦ c * (Fintype.card n.Partition : ℝ)⁻¹) ~[evenHookSupportFilter m]
      (fun n : ℕ ↦ c * (Nat.Partition.hardyRamanujanMainTerm n)⁻¹) :=
    (Asymptotics.IsEquivalent.refl (l := evenHookSupportFilter m) (u := fun _ : ℕ ↦ c)).mul hinv
  have hev : ∀ᶠ n in evenHookSupportFilter m,
      1 ≤ n ∧ (2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m) := by
    have h1 : ∀ᶠ n in evenHookSupportFilter m, 1 ≤ n :=
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)
    have h2 : ∀ᶠ n in evenHookSupportFilter m,
        2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m :=
      Filter.Eventually.filter_mono inf_le_right
        (Filter.mem_principal_self
          {n : ℕ | 2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m})
    exact h1.and h2
  refine (hmul.congr_left ?_).congr_right ?_
  · filter_upwards [hev] with n ⟨_, hnS⟩
    rw [prop_explicit_coefficients_t_2, ite_eq_left hnS, hc_eq, div_eq_mul_inv]
  · filter_upwards [hev] with n ⟨hn1, _⟩
    rw [← coloredPartitionMainTerm_two_div_hardyRamanujan hm hn1]
    dsimp only [c]; ring

/-- Continuous approximation $h_{2; n}(x)$ for the nonzero values of `scaledHookDivPMF 2 n x`. -/
noncomputable def h2Approx (n : ℕ) (x : ℝ) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
      Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (Real.sqrt ((n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
    (2 * Real.pi * ((n : ℝ) / 2 - Real.sqrt (3 * (n : ℝ)) / (2 * Real.pi) * x) ^ (5 / 4 : ℝ))

theorem h2Approx_def :
    h2Approx = fun (n : ℕ) (x : ℝ) ↦
      (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt ((n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
        (2 * Real.pi *
          ((n : ℝ) / 2 - Real.sqrt (3 * (n : ℝ)) / (2 * Real.pi) * x) ^ (5 / 4 : ℝ)) := by rfl

@[simp, grind =] theorem h2Approx_apply (n : ℕ) (x : ℝ) :
    h2Approx n x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt ((n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x) - Real.sqrt (n : ℝ))) /
        (2 * Real.pi *
          ((n : ℝ) / 2 - Real.sqrt (3 * (n : ℝ)) / (2 * Real.pi) * x) ^ (5 / 4 : ℝ)) := by rfl

private lemma h2Approx_eq_mul_meinardusT2MainTerm {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ scaledSupportDomain 2 n) (hm : 1 ≤ scaledSupportIndex 2 n x) :
    (Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (n : ℝ)) / (((2 : ℕ) : ℝ) * Real.pi)) *
        meinardusT2MainTerm (scaledSupportIndex 2 n x) n = h2Approx n x := by
  let m := scaledSupportIndex 2 n x
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_eq : (m : ℝ) = (n : ℝ) / 2 - Real.sqrt (3 * (n : ℝ)) / (2 * Real.pi) * x := by
    have hs := (scaledSupportIndex_spec hx).2
    have h32 : (3 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (n : ℝ) = 3 * (n : ℝ) := by norm_num
    rw [h32, Nat.cast_ofNat] at hs
    exact hs
  have h2m_eq : 2 * (m : ℝ) = (n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x := by
    rw [hm_eq]; ring
  rw [meinardusT2MainTerm_apply, h2Approx_apply, ← h2m_eq, ← hm_eq]
  have hsqrt_3n : Real.sqrt (3 * (((2 : ℕ) : ℝ) - 1) * (n : ℝ)) =
      (3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 3 * (((2 : ℕ) : ℝ) - 1) * (n : ℝ) = 3 * (n : ℝ) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h3_pow : (3 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hn_pow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  rw [hsqrt_3n, h3_pow]
  have h34 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
  have hm54 : (m : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
  calc (((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) /
          (((2 : ℕ) : ℝ) * Real.pi)) *
          ((n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
            ((3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (5 / 4 : ℝ)))
      = (3 : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)) *
          Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (Real.sqrt (2 * (m : ℝ)) - Real.sqrt (n : ℝ))) /
          (2 * Real.pi * (m : ℝ) ^ (5 / 4 : ℝ)) := by
        norm_num
        field_simp [h34, hm54, Real.pi_pos.ne']
    _ = _ := by rw [hn_pow]

private lemma exists_bound_forall_ge_one {g f : ℕ → ℝ} (hf_pos : ∀ k : ℕ, 1 ≤ k → 0 < f k)
    (hO : g =O[Filter.atTop] f) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → |g k| ≤ C * f k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC₀.bound
  let C : ℝ := C₀ + ∑ j ∈ Finset.Ico 1 (max N 1), |g j| / f j
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 (max N 1), |g j| / f j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (abs_nonneg _) (hf_pos j (Finset.mem_Ico.mp hj).1).le
  refine ⟨C, by linarith, fun k hk1 ↦ ?_⟩
  by_cases hkN : N ≤ k
  · have hbound := hN k hkN
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hf_pos k hk1).le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn)
      (hf_pos k hk1).le)
  · have hk_mem : k ∈ Finset.Ico 1 (max N 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    have hsingle : |g k| / f k ≤ ∑ j ∈ Finset.Ico 1 (max N 1), |g j| / f j :=
      Finset.single_le_sum (fun j hj ↦ div_nonneg (abs_nonneg _)
        (hf_pos j (Finset.mem_Ico.mp hj).1).le) hk_mem
    have hdiv : |g k| / f k ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (hf_pos k hk1)).mp hdiv

private lemma exists_pos_le_one_add_of_isBigO {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < 1 + β n)
    (hO : β =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c ≤ 1 + β n := by
  have htend : Filter.Tendsto β Filter.atTop (nhds 0) :=
    hO.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num))
  let M := max N 2
  have hne : (Finset.Ico 1 M).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c : ℝ := min (1 / 2) ((Finset.Ico 1 M).inf' hne fun n ↦ 1 + β n)
  have hc_pos : 0 < c := lt_min (by norm_num)
    ((Finset.lt_inf'_iff hne).mpr fun n hn ↦ hpos n (Finset.mem_Ico.mp hn).1)
  refine ⟨c, hc_pos, fun n hn1 ↦ ?_⟩
  by_cases hnM : M ≤ n
  · have hdist := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact (min_le_left _ _).trans (by linarith)
  · have hn_mem : n ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hn1, by omega⟩
    exact (min_le_right _ _).trans (Finset.inf'_le (fun n ↦ 1 + β n) hn_mem)

private lemma exists_relError_h2Approx :
    ∃ β₂ : ℝ → ℕ → ℝ, ∃ C₀ > 0,
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, scaledHookDivPMF 2 n x ≠ 0 →
        1 ≤ scaledSupportIndex 2 n x →
        scaledHookDivPMF 2 n x = h2Approx n x * (1 + β₂ x n) ∧
        |β₂ x n| ≤ C₀ * (2 * (scaledSupportIndex 2 n x : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨β_a, hβa_eq, hβa_O⟩ :=
    Combinatorics.exists_relError_weightedPartitionCount_const (by decide : 1 ≤ 2)
  obtain ⟨β_p, hβp_eq, hβp_O⟩ := Nat.Partition.exists_relError_card_partition
  have hrpow_pos : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < (k : ℝ) ^ (-(1 / 2 : ℝ)) := fun k hk ↦
    Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  obtain ⟨Ca, hCa_pos, hCa⟩ := exists_bound_forall_ge_one hrpow_pos hβa_O
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_bound_forall_ge_one hrpow_pos hβp_O
  have h1p_pos : ∀ n : ℕ, 1 ≤ n → 0 < 1 + β_p n := fun n hn ↦ by
    have hcard_pos : (0 : ℝ) < (Fintype.card n.Partition : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hHR_pos := Nat.Partition.hardyRamanujanMainTerm_pos hn
    rw [hβp_eq n hn] at hcard_pos
    exact pos_of_mul_pos_right hcard_pos hHR_pos.le
  obtain ⟨cp, hcp_pos, hcp⟩ := exists_pos_le_one_add_of_isBigO h1p_pos hβp_O
  let β₂ : ℝ → ℕ → ℝ := fun x n ↦ (1 + β_a (scaledSupportIndex 2 n x)) / (1 + β_p n) - 1
  refine ⟨β₂, (Ca * Real.sqrt 2 + Cp) / cp, by positivity, fun n hn x hx_ne hm ↦ ?_⟩
  obtain ⟨hx_mem, hp_ne⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 2) hn).mp hx_ne
  let m := scaledSupportIndex 2 n x
  have hm_le : m ≤ n / 2 := (scaledSupportIndex_spec hx_mem).1
  have h2m_le : 2 * m ≤ n := by omega
  have h1p_ne : 1 + β_p n ≠ 0 := (h1p_pos n hn).ne'
  have hpmf_eq : scaledHookDivPMF 2 n x = h2Approx n x * (1 + β₂ x n) := by
    have hnot : ¬ ¬ (2 * m ≤ n ∧ ∃ ℓ : ℕ, ℓ * (ℓ + 1) / 2 = n - 2 * m) := by
      rw [prop_explicit_coefficients_t_2] at hp_ne
      intro hnot; exact hp_ne (ite_eq_right hnot)
    have hp_eq : Nat.Partition.numPartitionsWithHookDivCount 2 m n = twoColoredCount m := by
      rw [prop_explicit_coefficients_t_2, ite_eq_left (not_not.mp hnot)]
    rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 2) hn hx_mem,
      hp_eq, twoColoredCount_apply, hβa_eq m hm, hβp_eq n hn,
      ← h2Approx_eq_mul_meinardusT2MainTerm hn hx_mem hm,
      ← coloredPartitionMainTerm_two_div_hardyRamanujan hm hn]
    have hM2_pos := (Combinatorics.coloredPartitionMainTerm_pos (by decide : 1 ≤ 2) hm).ne'
    have hHR_pos := (Nat.Partition.hardyRamanujanMainTerm_pos hn).ne'
    dsimp only [β₂, m]
    field_simp [h1p_ne, hM2_pos, hHR_pos]
    ring
  refine ⟨hpmf_eq, ?_⟩
  have hβ_sub : β₂ x n = (β_a m - β_p n) / (1 + β_p n) := by
    dsimp only [β₂, m]; field_simp [h1p_ne]; ring
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m0 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hn_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h2m0 (by exact_mod_cast h2m_le) (by norm_num)
  have hm_eq : (m : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm0.le, ← mul_assoc,
      show Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num,
      one_mul]
  have hnum_le : |β_a m - β_p n| ≤ (Ca * Real.sqrt 2 + Cp) * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hsum : Ca * (m : ℝ) ^ (-(1 / 2 : ℝ)) + Cp * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (Ca * Real.sqrt 2 + Cp) * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have h1 : Cp * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Cp * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_le hCp_pos.le
      rw [hm_eq]
      linarith
    calc |β_a m - β_p n| ≤ |β_a m| + |β_p n| := abs_sub _ _
      _ ≤ Ca * (m : ℝ) ^ (-(1 / 2 : ℝ)) + Cp * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (hCa m hm) (hCp n hn)
      _ ≤ (Ca * Real.sqrt 2 + Cp) * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := hsum
  rw [hβ_sub, abs_div, abs_of_pos (h1p_pos n hn)]
  exact (div_le_div₀ (by positivity) hnum_le hcp_pos (hcp n hn)).trans_eq (by ring)

/-- **Theorem 1.3(a)** (interior support): for all $n \ge 1$ and $x$ with $f_{2; n}(x) \ne 0$ and
$1 \le \mathrm{scaledSupportIndex}(2, n, x)$, $f_{2; n}(x) = h_{2; n}(x)(1 + \beta_2(x, n))$ with
$|\beta_2(x, n)| \le C (n - \frac{\sqrt{3n}}{\pi} x)^{-1/4 + \varepsilon}$. -/
theorem intro_thm_pmf_no_converge_a :
    ∃ β₂ : ℝ → ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, scaledHookDivPMF 2 n x ≠ 0 →
        1 ≤ scaledSupportIndex 2 n x →
        scaledHookDivPMF 2 n x = h2Approx n x * (1 + β₂ x n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        scaledHookDivPMF 2 n x ≠ 0 → 1 ≤ scaledSupportIndex 2 n x →
        |β₂ x n| ≤ C * ((n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x) ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨β₂, C₀, hC₀_pos, hspec⟩ := exists_relError_h2Approx
  refine ⟨β₂, fun n hn x hx_ne hm ↦ (hspec n hn x hx_ne hm).1, fun ε hε ↦ ⟨C₀, hC₀_pos, ?_⟩⟩
  intro n hn x hx_ne hm
  obtain ⟨hx_mem, _⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 2) hn).mp hx_ne
  have h2m_eq : 2 * (scaledSupportIndex 2 n x : ℝ) =
      (n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x := by
    have hs := (scaledSupportIndex_spec hx_mem).2
    have h32 : (3 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (n : ℝ) = 3 * (n : ℝ) := by norm_num
    rw [h32, Nat.cast_ofNat] at hs
    rw [hs]; ring
  have h1_le_2m : (1 : ℝ) ≤ 2 * (scaledSupportIndex 2 n x : ℝ) := by
    have : (1 : ℝ) ≤ (scaledSupportIndex 2 n x : ℝ) := by exact_mod_cast hm
    linarith
  have hrpow_le : (2 * (scaledSupportIndex 2 n x : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      (2 * (scaledSupportIndex 2 n x : ℝ)) ^ (-(1 / 4 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_2m (by linarith)
  calc |β₂ x n| ≤ C₀ * (2 * (scaledSupportIndex 2 n x : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        (hspec n hn x hx_ne hm).2
    _ ≤ C₀ * (2 * (scaledSupportIndex 2 n x : ℝ)) ^ (-(1 / 4 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le
    _ = C₀ * ((n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x) ^ (-(1 / 4 : ℝ) + ε) := by
        rw [h2m_eq]

/-- **Theorem 1.3(a)** (bounded-$x$ form matching $n - x\sqrt{n}$): for every $B > 0$ and
$\varepsilon > 0$, there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and
$|x| \le B$ with $f_{2; n}(x) \ne 0$, $f_{2; n}(x) = h_{2; n}(x)(1 + \beta_2(x, n))$ and
$|\beta_2(x, n)| \le C (n - x\sqrt{n})^{-1/4 + \varepsilon}$. -/
theorem intro_thm_pmf_no_converge_a_bounded :
    ∃ β₂ : ℝ → ℕ → ℝ,
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∃ N₀ : ℕ,
        ∀ n : ℕ, N₀ ≤ n → ∀ x : ℝ, |x| ≤ B → scaledHookDivPMF 2 n x ≠ 0 →
          scaledHookDivPMF 2 n x = h2Approx n x * (1 + β₂ x n) ∧
          |β₂ x n| ≤ C * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨β₂, C₀, hC₀_pos, hspec⟩ := exists_relError_h2Approx
  refine ⟨β₂, fun B hB ε hε ↦ ?_⟩
  let α : ℝ := -(1 / 4 : ℝ) + ε
  let C : ℝ := C₀ * max ((4 : ℝ) ^ (-α)) 1
  have hC_pos : 0 < C := by positivity
  let K : ℝ := max B (Real.sqrt 3 / Real.pi * B)
  have hK_pos : 0 < K := lt_max_of_lt_left hB
  let N₀ : ℕ := Nat.ceil (4 * K ^ 2) + 4
  refine ⟨C, hC_pos, N₀, fun n hnN x hxB hx_ne ↦ ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hK_sq : 4 * K ^ 2 ≤ (n : ℝ) := by
    have hceil : 4 * K ^ 2 ≤ (Nat.ceil (4 * K ^ 2) : ℝ) := Nat.le_ceil _
    have hn_ge : (Nat.ceil (4 * K ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * K ^ 2) ≤ n)
    linarith
  have hK_sqrt : K * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    have hsq_le : (2 * K) ^ 2 ≤ (n : ℝ) := by linarith
    have h2K_le : 2 * K ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hsq_le
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]
  have hB_sqrt : B * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hK_sqrt
  have h3B_sqrt : Real.sqrt (3 * (n : ℝ)) / Real.pi * B ≤ (n : ℝ) / 2 := by
    have hsqrt_eq : Real.sqrt (3 * (n : ℝ)) / Real.pi * B =
        (Real.sqrt 3 / Real.pi * B) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]; ring
    rw [hsqrt_eq]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hK_sqrt
  obtain ⟨hx_mem, _⟩ := (scaledHookDivPMF_ne_zero_iff (by decide : 2 ≤ 2) hn1).mp hx_ne
  let m := scaledSupportIndex 2 n x
  have h2m_eq : 2 * (m : ℝ) = (n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x := by
    have hs := (scaledSupportIndex_spec hx_mem).2
    have h32 : (3 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (n : ℝ) = 3 * (n : ℝ) := by norm_num
    dsimp only [m]
    rw [h32, Nat.cast_ofNat] at hs
    rw [hs]; ring
  have hx_mul_le : Real.sqrt (3 * (n : ℝ)) / Real.pi * x ≤ Real.sqrt (3 * (n : ℝ)) / Real.pi * B :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self x) hxB) (by positivity)
  have h2m_ge : (n : ℝ) / 2 ≤ 2 * (m : ℝ) := by linarith
  have hn_half_ge : (2 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hpmf_eq, hbeta_le⟩ := hspec n hn1 x hx_ne hm1
  refine ⟨hpmf_eq, ?_⟩
  have hx_sqrt_abs : |x * Real.sqrt (n : ℝ)| ≤ B * Real.sqrt (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hxB (Real.sqrt_nonneg _)
  have hnx_lo : (n : ℝ) / 2 ≤ (n : ℝ) - x * Real.sqrt (n : ℝ) := by
    linarith [(abs_le.mp hx_sqrt_abs).2]
  have hnx_hi : (n : ℝ) - x * Real.sqrt (n : ℝ) ≤ 4 * ((n : ℝ) / 2) := by
    linarith [(abs_le.mp hx_sqrt_abs).1]
  have hnx_pos : 0 < (n : ℝ) - x * Real.sqrt (n : ℝ) := by linarith
  have h2m_rpow : (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) / 2) ^ α := by
    calc (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h2m_ge (by norm_num)
      _ ≤ ((n : ℝ) / 2) ^ α :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [α]; linarith)
  have hhalf_rpow : ((n : ℝ) / 2) ^ α ≤ max ((4 : ℝ) ^ (-α)) 1 *
      ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ α := by
    by_cases hα : α ≤ 0
    · have h4 : (4 * ((n : ℝ) / 2)) ^ α ≤ ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ α :=
        Real.rpow_le_rpow_of_nonpos hnx_pos hnx_hi hα
      have hmul4 : (4 : ℝ) ^ α * ((n : ℝ) / 2) ^ α ≤ ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ α := by
        rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith)] at h4
      have hdiv4 : ((n : ℝ) / 2) ^ α ≤ (4 : ℝ) ^ (-α) * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ α := by
        have h1 := mul_le_mul_of_nonneg_left hmul4
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-α)).le
        rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel,
          Real.rpow_zero, one_mul] at h1
      exact hdiv4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hnx_pos.le _))
    · have hα_pos : 0 ≤ α := le_of_not_ge hα
      have h1 := Real.rpow_le_rpow (by linarith) hnx_lo hα_pos
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hnx_pos.le _) (le_max_right _ _))
  calc |β₂ x n| ≤ C₀ * (2 * (m : ℝ)) ^ (-(1 / 2 : ℝ)) := hbeta_le
    _ ≤ C₀ * ((n : ℝ) / 2) ^ α := mul_le_mul_of_nonneg_left h2m_rpow hC₀_pos.le
    _ ≤ C₀ * (max ((4 : ℝ) ^ (-α)) 1 * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ α) :=
        mul_le_mul_of_nonneg_left hhalf_rpow hC₀_pos.le
    _ = C * ((n : ℝ) - x * Real.sqrt (n : ℝ)) ^ (-(1 / 4 : ℝ) + ε) := by
        dsimp only [C, α]; ring

private lemma tendsto_h2Approx_atTop (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ h2Approx n x) Filter.atTop Filter.atTop := by
  let c : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.sqrt 2 * |x|) / (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend
  let K : ℝ := Real.sqrt 3 / Real.pi * |x|
  let N₀ : ℕ := Nat.ceil (4 * K ^ 2) + 4
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hK_sq : 4 * K ^ 2 ≤ (n : ℝ) := by
    have hceil : 4 * K ^ 2 ≤ (Nat.ceil (4 * K ^ 2) : ℝ) := Nat.le_ceil _
    have hn_ge : (Nat.ceil (4 * K ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * K ^ 2) ≤ n)
    linarith
  have hK_sqrt : K * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    have hsq_le : (2 * K) ^ 2 ≤ (n : ℝ) := by linarith
    have h2K_le : 2 * K ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hsq_le
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]
  have hterm_abs : |Real.sqrt (3 * (n : ℝ)) / Real.pi * x| ≤ (n : ℝ) / 2 := by
    have heq : |Real.sqrt (3 * (n : ℝ)) / Real.pi * x| = K * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), abs_mul, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
        abs_of_pos Real.pi_pos]
      dsimp only [K]; ring
    rw [heq]; exact hK_sqrt
  let A : ℝ := (n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x
  have hA_lo : (n : ℝ) / 2 ≤ A := by dsimp [A]; linarith [(abs_le.mp hterm_abs).2]
  have hA_hi : A ≤ 2 * (n : ℝ) := by dsimp [A]; linarith [(abs_le.mp hterm_abs).1]
  have hA_pos : 0 < A := by linarith
  have hdiff_sqrt : |Real.sqrt A - Real.sqrt (n : ℝ)| ≤ K := by
    have hmul : (Real.sqrt A - Real.sqrt (n : ℝ)) * (Real.sqrt A + Real.sqrt (n : ℝ)) =
        -(Real.sqrt (3 * (n : ℝ)) / Real.pi * x) := by
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
      have hsqN : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp [A] at hsqA
      linarith
    have hsum_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt A + Real.sqrt (n : ℝ) :=
      le_add_of_nonneg_left (Real.sqrt_nonneg A)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hprod_abs : |Real.sqrt A - Real.sqrt (n : ℝ)| * Real.sqrt (n : ℝ) ≤
        K * Real.sqrt (n : ℝ) := by
      calc |Real.sqrt A - Real.sqrt (n : ℝ)| * Real.sqrt (n : ℝ)
          ≤ |Real.sqrt A - Real.sqrt (n : ℝ)| * (Real.sqrt A + Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        _ = |(Real.sqrt A - Real.sqrt (n : ℝ)) * (Real.sqrt A + Real.sqrt (n : ℝ))| := by
            rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        _ = |Real.sqrt (3 * (n : ℝ)) / Real.pi * x| := by rw [hmul, abs_neg]
        _ = K * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), abs_mul, abs_div, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
              abs_of_pos Real.pi_pos]
            dsimp only [K]; ring
    exact le_of_mul_le_mul_right hprod_abs hsqrt_n_pos
  have hexp_ge : Real.exp (-Real.sqrt 2 * |x|) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt A - Real.sqrt (n : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hsqrt_id : Real.pi * Real.sqrt (2 / 3 : ℝ) * K = Real.sqrt 2 * |x| := by
      have h23 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 3 = Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
      dsimp only [K]
      calc Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt 3 / Real.pi * |x|)
          = (Real.sqrt (2 / 3 : ℝ) * Real.sqrt 3) * |x| := by
            field_simp [Real.pi_pos.ne']
        _ = Real.sqrt 2 * |x| := by rw [h23]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hdiff_sqrt).1 (by positivity :
      0 ≤ Real.pi * Real.sqrt (2 / 3 : ℝ))]
  have hden_le : (A / 2) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hpow_div : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hn_pos]; norm_num
  have hnum_ge : (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-Real.sqrt 2 * |x|) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
        Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt A - Real.sqrt (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hdiv_ge : (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-Real.sqrt 2 * |x|) /
        (2 * Real.pi * (n : ℝ) ^ (5 / 4 : ℝ)) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
        Real.exp (Real.pi * Real.sqrt (2 / 3 : ℝ) * (Real.sqrt A - Real.sqrt (n : ℝ))) /
        (2 * Real.pi * (A / 2) ^ (5 / 4 : ℝ)) :=
    div_le_div₀ (by positivity) hnum_ge (by positivity)
      (mul_le_mul_of_nonneg_left hden_le (by positivity))
  have hA2_eq : (n : ℝ) / 2 - Real.sqrt (3 * (n : ℝ)) / (2 * Real.pi) * x = A / 2 := by
    dsimp only [A]; ring
  rw [h2Approx_apply, show (n : ℝ) - Real.sqrt (3 * (n : ℝ)) / Real.pi * x = A from rfl, hA2_eq]
  refine hdiv_ge.trans_eq' ?_
  dsimp only [c]
  rw [← hpow_div]; ring

/-- **Theorem 1.3(b)**: for every $x \in \mathbb{R}$ and every strictly increasing sequence
$\{n_j\}$, $h_{2; n_j}(x) \to +\infty$ as $j \to \infty$. -/
theorem intro_thm_pmf_no_converge_b (x : ℝ) {nseq : ℕ → ℕ} (hnseq : StrictMono nseq) :
    Filter.Tendsto (fun j : ℕ ↦ h2Approx (nseq j) x) Filter.atTop Filter.atTop :=
  (tendsto_h2Approx_atTop x).comp hnseq.tendsto_atTop

/-- **Theorem 1.3(b)** (failure of convergence to $g_2$): for every $x \in \mathbb{R}$ and every
strictly increasing sequence $\{n_j\}$, $h_{2; n_j}(x)$ does not converge to $g_2(x)$. -/
theorem intro_thm_pmf_no_converge_b_not_tendsto (x : ℝ) {nseq : ℕ → ℕ} (hnseq : StrictMono nseq) :
    ¬ Filter.Tendsto (fun j : ℕ ↦ h2Approx (nseq j) x) Filter.atTop
        (nhds (limitingGammaPDF 2 x)) :=
  not_tendsto_nhds_of_tendsto_atTop (intro_thm_pmf_no_converge_b x hnseq) (limitingGammaPDF 2 x)

end Papers.arxiv_2207_06486

end
