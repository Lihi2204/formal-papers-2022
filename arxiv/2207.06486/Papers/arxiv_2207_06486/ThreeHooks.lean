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

public import PaperLib.NumberTheory.Sieve.ModThreeValuation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_06486.Defs

import PaperLib.Combinatorics.Partition.ColoredAsymptotic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Three-Divisible Hook-Length Support, Degree, and Vanishing Density

This module formalizes the $t = 3$ support, polynomial degree, prime-value, and
vanishing-density results of Section 2.2, Remark L232 ($t = 3$), and Theorem 1.2 of Lang–Wan–Xu
(`arXiv:2207.06486v2`, `hooklengthdistributionsv2.tex`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- Explicit coefficients, vanishing criteria, polynomial degree, and prime values:
  `prop_explicit_coefficients_t_3`, `prop_explicit_coefficients_t_3_nat`, `cor_zero_coeffs_t_3`,
  `cor_zero_coeffs_t_3_prime`, `cor_zero_coeffs_t_3_int`, `hookDivPoly_three_ne_zero`,
  `cor_natDegree_P_3`, `cor_deg_P_3`, `cor_prime_three_hooks`.
- Sparse support asymptotics and failure of lattice convergence:
  `cor_vanishing_coefficients_t_3`, `cor_vanishing_coefficients_t_3_zero_density`,
  `intro_thm_support_t3_a`, `intro_thm_support_t3_a_nat`, `intro_thm_support_t3_b`,
  `intro_thm_support_t3_c`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex` (`arXiv:2207.06486v2`):
- `\label{prop:explicit_coefficients_t_3}` (line 503): `prop_explicit_coefficients_t_3`,
  `prop_explicit_coefficients_t_3_nat`.
- `\label{cor:zero_coeffs_t_3}` (line 513): `cor_zero_coeffs_t_3`, `cor_zero_coeffs_t_3_prime`,
  `cor_zero_coeffs_t_3_int`.
- `\label{cor:deg_P_3}` (line 522) and Prime Corollary (line 530): `hookDivPoly_three_ne_zero`,
  `cor_natDegree_P_3`, `cor_deg_P_3`, `cor_prime_three_hooks`.
- `\label{cor:vanishing_coefficients_t_3}` (line 542) and Remark (line 232):
  `cor_vanishing_coefficients_t_3`, `cor_vanishing_coefficients_t_3_zero_density`.
- `\label{intro_thm:support_t3}` (lines 221–228): `intro_thm_support_t3_a`,
  `intro_thm_support_t3_a_nat`, `intro_thm_support_t3_b`, `intro_thm_support_t3_c`.
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2207_06486

/-! ### Explicit coefficients, vanishing criteria, polynomial degree, and prime values -/

/-- For all $m, n \in \mathbb{N}$, $p_3(m, n) = b(m)\, c_3(n - 3m)$ when $3m \le n$, and $0$
otherwise. -/
theorem prop_explicit_coefficients_t_3_nat (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n =
      if 3 * m ≤ n then threeColoredCount m * Nat.Partition.numPCorePartitions 3 (n - 3 * m)
      else 0 := by
  rw [Nat.Partition.numPartitionsWithHookDivCount_eq (by decide : 1 ≤ 3) m n]
  split_ifs with hmn
  · rw [threeColoredCount_apply, mul_comm]
  · rfl

/-- Integer-valued explicit formula $(p_3(m, n) : \mathbb{Z}) = (b(m) : \mathbb{Z})\, c(n - 3m)$
when $3m \le n$, and $0$ otherwise. -/
theorem prop_explicit_coefficients_t_3 (m n : ℕ) :
    (Nat.Partition.numPartitionsWithHookDivCount 3 m n : ℤ) =
      if 3 * m ≤ n then (threeColoredCount m : ℤ) * threeCoreCharSum (n - 3 * m) else 0 := by
  rw [prop_explicit_coefficients_t_3_nat]
  split_ifs with hmn
  · rw [Nat.cast_mul, natCast_numPCorePartitions_three_eq_threeCoreCharSum]
  · rfl

/-- For $3m \le n$, $p_3(m, n) = 0$ if and only if $c(n - 3m) = 0$. -/
theorem cor_zero_coeffs_t_3 {m n : ℕ} (hmn : 3 * m ≤ n) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0 ↔ threeCoreCharSum (n - 3 * m) = 0 := by
  rw [prop_explicit_coefficients_t_3_nat, ite_eq_left hmn, mul_eq_zero,
    or_iff_right (threeColoredCount_ne_zero m), ← threeCoreCharSum_eq_zero_iff]

/-- For $3m \le n$, $p_3(m, n) = 0$ if and only if some prime $r \equiv 2 \pmod{3}$ divides
$3(n - 3m) + 1$ to an odd power. -/
theorem cor_zero_coeffs_t_3_prime {m n : ℕ} (hmn : 3 * m ≤ n) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0 ↔
      ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ Odd ((3 * (n - 3 * m) + 1).factorization r) := by
  rw [cor_zero_coeffs_t_3 hmn, threeCoreCharSum_eq_zero_iff,
    Nat.Partition.numPCorePartitions_three_eq_zero_iff]

private lemma exists_prime_mod_three_two_odd_val_of_mod_two {M : ℕ} (hM : M % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ Odd (M.factorization r) := by
  by_contra hnone
  push Not at hnone
  have hM0 : M ≠ 0 := by omega
  have hnd3 : ¬ 3 ∣ M := by omega
  have hprod : (M : ZMod 3) =
      ∏ r ∈ M.primeFactors, ((r : ZMod 3) ^ (M.factorization r)) := by
    have hfac : M = ∏ r ∈ M.primeFactors, r ^ M.factorization r :=
      Nat.prod_primeFactors_pow_factorization hM0
    conv_lhs => rw [hfac]
    push_cast
    rfl
  have hunit : ∀ r ∈ M.primeFactors, (r : ZMod 3) ^ (M.factorization r) = 1 := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ne3 : r ≠ 3 := fun h ↦ hnd3 (h ▸ Nat.dvd_of_mem_primeFactors hr)
    have hr_mod : r % 3 = 1 ∨ r % 3 = 2 := by
      rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h0 | h1 | h2
      · exfalso
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        exact hr_ne3 (((Nat.dvd_prime hrp).mp h3r).resolve_left (by decide)).symm
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hr_mod with h1 | h2
    · have hz : (r : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod r 3, h1]; rfl
      rw [hz, one_pow]
    · have hev : Even (M.factorization r) := hnone r hrp h2
      obtain ⟨j, hj⟩ := hev
      have hz : (r : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod r 3, h2]; rfl
      rw [hz, hj, ← two_mul, pow_mul]
      have hsq : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [hsq, one_pow]
  have hz1 : (M : ZMod 3) = 1 := by
    rw [hprod, Finset.prod_eq_one hunit]
  have hz2 : (M : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod M 3, hM]; rfl
  rw [hz1] at hz2
  exact absurd hz2 (by decide)

/-- Unconditional vanishing characterization for all $m, n \in \mathbb{N}$: $p_3(m, n) = 0$ if and
only if some prime $r \equiv 2 \pmod{3}$ divides $\lvert 3(n - 3m) + 1 \rvert$ to an odd power. -/
theorem cor_zero_coeffs_t_3_int (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0 ↔
      ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧
        Odd (((3 * ((n : ℤ) - 3 * (m : ℤ)) + 1).natAbs).factorization r) := by
  by_cases hmn : 3 * m ≤ n
  · have hnat : (3 * ((n : ℤ) - 3 * (m : ℤ)) + 1).natAbs = 3 * (n - 3 * m) + 1 := by
      have : (3 * m : ℤ) ≤ n := by exact_mod_cast hmn
      omega
    rw [hnat]
    exact cor_zero_coeffs_t_3_prime hmn
  · have hlt : n < 3 * m := Nat.lt_of_not_ge hmn
    have hz : Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0 :=
      Nat.Partition.numPartitionsWithHookDivCount_eq_zero_of_lt (by decide : 1 ≤ 3) hlt
    have hmod : (3 * ((n : ℤ) - 3 * (m : ℤ)) + 1).natAbs % 3 = 2 := by
      have : (n : ℤ) < 3 * (m : ℤ) := by exact_mod_cast hlt
      omega
    exact ⟨fun _ ↦ exists_prime_mod_three_two_odd_val_of_mod_two hmod, fun _ ↦ hz⟩

private lemma numPartitionsWithHookDivCount_three_div_ne_zero (n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 3 (n / 3) n ≠ 0 := by
  have hle : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  rw [ne_eq, cor_zero_coeffs_t_3 hle]
  have hsub : n - 3 * (n / 3) = n % 3 := by omega
  rw [hsub]
  rcases Nat.mod_lt n (by decide : 0 < 3) with hlt
  rcases threeCoreCharSum_small_values with ⟨h0, h1, h2⟩
  interval_cases (n % 3) <;> omega

/-- Over any characteristic-zero semiring $R$, the hook polynomial $P_3(n, X)$ is nonzero. -/
theorem hookDivPoly_three_ne_zero {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    Nat.Partition.hookDivPoly R 3 n ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff (n / 3)) h0
  rw [Nat.Partition.coeff_hookDivPoly, Polynomial.coeff_zero, Nat.cast_eq_zero] at hcoeff
  exact numPartitionsWithHookDivCount_three_div_ne_zero n hcoeff

/-- Over any characteristic-zero semiring $R$, $\mathrm{natDegree}\, P_3(n, X) = \lfloor n / 3
\rfloor$. -/
theorem cor_natDegree_P_3 {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    (Nat.Partition.hookDivPoly R 3 n).natDegree = n / 3 := by
  refine le_antisymm (Nat.Partition.natDegree_hookDivPoly_le (by decide : 1 ≤ 3) n) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Nat.Partition.coeff_hookDivPoly, Nat.cast_ne_zero]
  exact numPartitionsWithHookDivCount_three_div_ne_zero n

/-- Over any characteristic-zero semiring $R$, $\deg P_3(n, X) = \lfloor n / 3 \rfloor$. -/
theorem cor_deg_P_3 {R : Type*} [Semiring R] [CharZero R] (n : ℕ) :
    (Nat.Partition.hookDivPoly R 3 n).degree = ((n / 3 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (hookDivPoly_three_ne_zero n), cor_natDegree_P_3]

/-- Whenever $3(n - 3m) + 1$ is prime, $p_3(m, n) = 2\, b(m)$. -/
theorem cor_prime_three_hooks (m n : ℕ) (hp : Nat.Prime (3 * (n - 3 * m) + 1)) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n = 2 * threeColoredCount m := by
  have hmn : 3 * m ≤ n := by
    by_contra! hlt
    have hsub : n - 3 * m = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hsub] at hp
    exact hp.ne_one (by decide)
  have hchar : threeCoreCharSum (n - 3 * m) = 2 := by
    rw [threeCoreCharSum_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have h1 : legendreSym 3 (1 : ℤ) = 1 := by decide
    have hp_mod : legendreSym 3 ((3 * (n - 3 * m) + 1 : ℕ) : ℤ) = 1 := by
      rw [legendreSym.mod 3,
        show (((3 * (n - 3 * m) + 1 : ℕ) : ℤ) % ((3 : ℕ) : ℤ)) = (1 : ℤ) by omega]
      exact h1
    rw [Nat.cast_one, h1, hp_mod]
    norm_num
  have hcore : Nat.Partition.numPCorePartitions 3 (n - 3 * m) = 2 := by
    exact_mod_cast (natCast_numPCorePartitions_three_eq_threeCoreCharSum (n - 3 * m)).trans hchar
  rw [prop_explicit_coefficients_t_3_nat, ite_eq_left hmn, hcore, mul_comm]

/-! ### Sparse support asymptotics and failure of lattice convergence -/

/-- The proportion of nonzero coefficients of $P_3(n, X)$ up to its degree is
$O(1 / \sqrt{\log n})$ as $n \to \infty$. -/
theorem cor_vanishing_coefficients_t_3 :
    (fun n : ℕ ↦
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card : ℝ) /
        ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := Nat.exists_card_evenModThreePrimeValSet_le
  refine Asymptotics.IsBigO.of_bound (24 * C) (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩)
  let S := (Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
    (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)
  have hdeg : (Nat.Partition.hookDivPoly ℝ 3 n).natDegree = n / 3 := cor_natDegree_P_3 n
  have hcard_le : S.card ≤ (Nat.evenModThreePrimeValSet (3 * n + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ 3 * (n - 3 * m) + 1) ?_ ?_
    · intro m hm
      dsimp only [S] at hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hdeg] at hm
      have hmn : 3 * m ≤ n := by omega
      have hcore : Nat.Partition.numPCorePartitions 3 (n - 3 * m) ≠ 0 := by
        rw [prop_explicit_coefficients_t_3_nat, ite_eq_left hmn, mul_ne_zero_iff] at hm
        exact hm.2.2
      rw [Finset.mem_coe, Nat.mem_evenModThreePrimeValSet]
      dsimp only
      refine ⟨by omega, by omega, fun r hr hr2 ↦ ?_⟩
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      exact hcore ((Nat.Partition.numPCorePartitions_three_eq_zero_iff (n - 3 * m)).mpr
        ⟨r, hr, hr2, hodd⟩)
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only [S] at hm₁ hm₂
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hdeg] at hm₁ hm₂
      dsimp only at heq
      omega
  have hn6 : (n : ℝ) / 6 ≤ ((n / 3 : ℕ) : ℝ) := by
    have hnat : n ≤ 6 * (n / 3) := by omega
    have hreal : (n : ℝ) ≤ 6 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hNp : 2 ≤ 3 * n + 1 := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((3 * n + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ?_
    exact_mod_cast (by omega : n ≤ 3 * n + 1)
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log ((3 * n + 1 : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdeg_pos : (0 : ℝ) < ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ) := by
    rw [hdeg]; exact_mod_cast (by omega : 0 < n / 3)
  have hbound_N := hC (3 * n + 1) hNp
  have hS_real : (S.card : ℝ) ≤ C * (4 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
    calc (S.card : ℝ) ≤ ((Nat.evenModThreePrimeValSet (3 * n + 1)).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ C * ((3 * n + 1 : ℕ) : ℝ) / Real.sqrt (Real.log ((3 * n + 1 : ℕ) : ℝ)) := hbound_N
      _ ≤ C * (4 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
          refine div_le_div₀ (by positivity) ?_ hsqrt_pos hsqrt_le
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 3 * n + 1 ≤ 4 * n))
            hC_pos.le
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (div_nonneg zero_le_one hsqrt_pos.le)]
  calc (S.card : ℝ) / ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)
      ≤ (C * (4 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))) / ((n : ℝ) / 6) := by
        refine div_le_div₀ (by positivity) hS_real (by positivity) ?_
        rw [hdeg]; exact hn6
    _ = 24 * C * (1 / Real.sqrt (Real.log (n : ℝ))) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']; ring

/-- Almost all coefficients of $P_3(n, X)$ vanish as $n \to \infty$: the zero-coefficient
proportion tends to $1$. -/
theorem cor_vanishing_coefficients_t_3_zero_density :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0)).card : ℝ) /
        ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)) Filter.atTop (nhds 1) := by
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hnz_zero : Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card : ℝ) /
        ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)) Filter.atTop (nhds 0) :=
    cor_vanishing_coefficients_t_3.trans_tendsto hlog_inv
  have hdeg_atTop : Filter.Tendsto
      (fun n : ℕ ↦ ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * (Nat.ceil b + 1), fun n hn ↦ ?_⟩
    rw [cor_natDegree_P_3]
    have hdiv : Nat.ceil b + 1 ≤ n / 3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)
    have hb : b ≤ ((Nat.ceil b + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil b
      push_cast
      linarith
    exact hb.trans (by exact_mod_cast hdiv)
  have hinv_deg : Filter.Tendsto
      (fun n : ℕ ↦ 1 / ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hdeg_atTop
  have hlim : Filter.Tendsto (fun n : ℕ ↦
      1 + 1 / ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ) -
        (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card : ℝ) /
          ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add hinv_deg).sub hnz_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  set d := (Nat.Partition.hookDivPoly ℝ 3 n).natDegree
  have hd_pos : 0 < d := by
    dsimp [d]; rw [cor_natDegree_P_3]; omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_cards :
      ((Finset.Icc 0 d).filter (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0)).card
        + ((Finset.Icc 0 d).filter
            (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card =
        d + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 0 d)
      (p := fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0)
    simpa [Nat.card_Icc] using hpart
  have hsum_real :
      (((Finset.Icc 0 d).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n = 0)).card : ℝ) +
        (((Finset.Icc 0 d).filter
          (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card : ℝ) =
        (d : ℝ) + 1 := by
    exact_mod_cast hsum_cards
  dsimp only [d] at hsum_real hd_ne ⊢
  field_simp [hd_ne]
  linarith

/-- Nonvanishing criterion for $p_3(m, n)$ over all $m, n \in \mathbb{N}$: $p_3(m, n) \neq 0$ if
and only if every prime $r \equiv 2 \pmod{3}$ divides $\lvert 3(n - 3m) + 1 \rvert$ to an even
exponent. -/
theorem intro_thm_support_t3_a (m n : ℕ) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0 ↔
      ∀ r : ℕ, r.Prime → r % 3 = 2 →
        Even (((3 * ((n : ℤ) - 3 * (m : ℤ)) + 1).natAbs).factorization r) := by
  rw [ne_eq, cor_zero_coeffs_t_3_int]
  push Not
  rfl

/-- Nonvanishing criterion for $p_3(m, n)$ when $3m \le n$: $p_3(m, n) \neq 0$ if and only if
every prime $r \equiv 2 \pmod{3}$ divides $3(n - 3m) + 1$ to an even exponent. -/
theorem intro_thm_support_t3_a_nat {m n : ℕ} (hmn : 3 * m ≤ n) :
    Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0 ↔
      ∀ r : ℕ, r.Prime → r % 3 = 2 → Even ((3 * (n - 3 * m) + 1).factorization r) := by
  rw [ne_eq, cor_zero_coeffs_t_3_prime hmn]
  push Not
  rfl

/-- The proportion of nonzero coefficients of $P_3(n, X)$ up to its degree is
$O(1 / \sqrt{\log n})$ as $n \to \infty$. -/
theorem intro_thm_support_t3_b :
    (fun n : ℕ ↦
      (((Finset.Icc 0 (Nat.Partition.hookDivPoly ℝ 3 n).natDegree).filter
        (fun m ↦ Nat.Partition.numPartitionsWithHookDivCount 3 m n ≠ 0)).card : ℝ) /
        ((Nat.Partition.hookDivPoly ℝ 3 n).natDegree : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (n : ℝ))) :=
  cor_vanishing_coefficients_t_3

private lemma scaledSupport_mul_sq_mem {n₀ s : ℕ} (hn₀ : 1 ≤ n₀) (hs : 1 ≤ s)
    (hs3 : 3 ∣ s * (s - 1)) {x : ℝ} (hx : x ∈ scaledSupportDomain 3 n₀) :
    let m₀ := scaledSupportIndex 3 n₀ x
    let n' := s ^ 2 * n₀
    let m' := s * (s - 1) / 3 * n₀ + s * m₀
    1 ≤ n' ∧ m' ≤ n' / 3 ∧ n' - 3 * m' = s * (n₀ - 3 * m₀) ∧
      x ∈ scaledSupportDomain 3 n' ∧ scaledSupportIndex 3 n' x = m' := by
  intro m₀ n' m'
  have hm₀_le : m₀ ≤ n₀ / 3 := (scaledSupportIndex_spec hx).1
  have h3m₀ : 3 * m₀ ≤ n₀ := by omega
  have hdiv_cancel : 3 * (s * (s - 1) / 3) = s * (s - 1) := Nat.mul_div_cancel' hs3
  have hm'_mul : 3 * m' = s * (s - 1) * n₀ + s * (3 * m₀) := by
    dsimp [m']
    calc 3 * (s * (s - 1) / 3 * n₀ + s * m₀)
        = 3 * (s * (s - 1) / 3) * n₀ + s * (3 * m₀) := by ring
      _ = s * (s - 1) * n₀ + s * (3 * m₀) := by rw [hdiv_cancel]
  have hs2 : s ^ 2 * n₀ = s * (s - 1) * n₀ + s * n₀ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    change (k + 1) ^ 2 * n₀ = (k + 1) * (k + 1 - 1) * n₀ + (k + 1) * n₀
    rw [Nat.add_sub_cancel]
    ring
  have h3m'_le : 3 * m' ≤ n' := by
    dsimp only [n']
    rw [hm'_mul, hs2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left s h3m₀) _
  have hsub : n' - 3 * m' = s * (n₀ - 3 * m₀) := by
    dsimp only [n'] at h3m'_le ⊢
    calc s ^ 2 * n₀ - 3 * m'
        = (s * (s - 1) * n₀ + s * n₀) - (s * (s - 1) * n₀ + s * (3 * m₀)) := by rw [hs2, hm'_mul]
      _ = s * n₀ - s * (3 * m₀) := Nat.add_sub_add_left _ _ _
      _ = s * (n₀ - 3 * m₀) := (Nat.mul_sub_left_distrib s n₀ (3 * m₀)).symm
  have hm'_le : m' ≤ n' / 3 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr ?_
    rwa [mul_comm]
  have hn'1 : 1 ≤ n' := Nat.mul_pos (pow_pos hs 2) hn₀
  have hx0 : x = ((n₀ : ℝ) - ((3 : ℕ) : ℝ) * (m₀ : ℝ)) * Real.pi /
      Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n₀ : ℝ)) :=
    eq_div_scaledSupportIndex_of_mem (by decide : 2 ≤ 3) hn₀ hx
  have hx' : x = ((n' : ℝ) - ((3 : ℕ) : ℝ) * (m' : ℝ)) * Real.pi /
      Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n' : ℝ)) := by
    have hnum : (n' : ℝ) - ((3 : ℕ) : ℝ) * (m' : ℝ) =
        (s : ℝ) * ((n₀ : ℝ) - ((3 : ℕ) : ℝ) * (m₀ : ℝ)) := by
      have hcast : ((n' - 3 * m' : ℕ) : ℝ) = ((s * (n₀ - 3 * m₀) : ℕ) : ℝ) := by
        exact_mod_cast hsub
      rw [Nat.cast_sub h3m'_le] at hcast
      conv_rhs at hcast => rw [Nat.cast_mul, Nat.cast_sub h3m₀]
      push_cast at hcast ⊢
      exact hcast
    have hden : Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n' : ℝ)) =
        (s : ℝ) * Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n₀ : ℝ)) := by
      have hmul : 3 * (((3 : ℕ) : ℝ) - 1) * (n' : ℝ) =
          (s : ℝ) ^ 2 * (3 * (((3 : ℕ) : ℝ) - 1) * (n₀ : ℝ)) := by
        dsimp [n']; push_cast; ring
      rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg s)]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hx0, hnum, hden]
    field_simp [hs0]
  refine ⟨hn'1, hm'_le, hsub, ?_, ?_⟩
  · rw [hx']
    exact div_mem_scaledSupportDomain (by decide : 2 ≤ 3) hn'1 hm'_le
  · rw [hx']
    exact scaledSupportIndex_div (by decide : 2 ≤ 3) hn'1 m'

private lemma threeHook_zero_lattice_asymptotic_const (m : ℕ) (hm : 1 ≤ m) :
    (Real.sqrt (6 * ((3 * m : ℕ) : ℝ)) / (3 * Real.pi)) *
        (Combinatorics.coloredPartitionMainTerm 3 m /
          Nat.Partition.hardyRamanujanMainTerm (3 * m)) =
      3 * Real.sqrt 3 / (2 * Real.pi) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hexp_ne : Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  rw [Combinatorics.coloredPartitionMainTerm_three, Nat.Partition.hardyRamanujanMainTerm_def]
  have h63 : Real.sqrt (6 * ((3 * m : ℕ) : ℝ)) = 3 * Real.sqrt 2 * Real.sqrt (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show 6 * (3 * (m : ℝ)) = (3 : ℝ) ^ 2 * (2 * (m : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  have h23 : 2 * ((3 * m : ℕ) : ℝ) / 3 = 2 * (m : ℝ) := by push_cast; ring
  have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h272 : (2 : ℝ) ^ (7 / 2 : ℝ) = 8 * Real.sqrt 2 := by
    rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [h63, h23, hm32, h272]
  push_cast
  field_simp [hpi, hsqrt3.ne', hsqrt2.ne', hsqrtm.ne', hm0.ne', hexp_ne]
  ring

/-- For every point $x \in \mathcal{S}_{3; n_0}$ ($1 \le n_0$), there exists a strictly increasing
sequence $n_j$ with $x \in \mathcal{S}_{3; n_j}$ along which $f_{3; n_j}(x)$ fails to converge to
$g_3(x)$. -/
theorem intro_thm_support_t3_c {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {x : ℝ}
    (hx : x ∈ scaledSupportDomain 3 n₀) :
    ∃ nseq : ℕ → ℕ, StrictMono nseq ∧
      (∀ j : ℕ, 1 ≤ nseq j ∧ x ∈ scaledSupportDomain 3 (nseq j)) ∧
      ¬ Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 3 (nseq j) x) Filter.atTop
          (nhds (limitingGammaPDF 3 x)) := by
  let m₀ := scaledSupportIndex 3 n₀ x
  let k₀ := n₀ - 3 * m₀
  have hm₀_le : m₀ ≤ n₀ / 3 := (scaledSupportIndex_spec hx).1
  have h3m₀ : 3 * m₀ ≤ n₀ := by omega
  have hx_eq : x = ((n₀ : ℝ) - ((3 : ℕ) : ℝ) * (m₀ : ℝ)) * Real.pi /
      Real.sqrt (3 * (((3 : ℕ) : ℝ) - 1) * (n₀ : ℝ)) :=
    eq_div_scaledSupportIndex_of_mem (by decide : 2 ≤ 3) hn₀ hx
  by_cases hk₀ : k₀ = 0
  · have hn₀_eq : n₀ = 3 * m₀ := by omega
    have hx0 : x = 0 := by
      rw [hx_eq, hn₀_eq, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_mul, zero_div]
    subst hx0
    have hm₀_pos : 1 ≤ m₀ := by omega
    let s : ℕ → ℕ := fun j ↦ 3 * (j + 1) + 1
    let nseq : ℕ → ℕ := fun j ↦ (s j) ^ 2 * n₀
    have hs_strict : StrictMono s := fun i j hij ↦ by dsimp [s]; omega
    have hn_strict : StrictMono nseq := fun i j hij ↦ by
      dsimp [nseq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (hs_strict hij) (by decide)) hn₀
    have hmem : ∀ j : ℕ, 1 ≤ nseq j ∧ (0 : ℝ) ∈ scaledSupportDomain 3 (nseq j) := fun j ↦ by
      have hs1 : 1 ≤ s j := by dsimp [s]; omega
      have hs3 : 3 ∣ s j * (s j - 1) := by
        refine ⟨(j + 1) * (3 * (j + 1) + 1), ?_⟩
        dsimp [s]
        ring
      have hsc := scaledSupport_mul_sq_mem hn₀ hs1 hs3 hx
      exact ⟨hsc.1, hsc.2.2.2.1⟩
    let mseq : ℕ → ℕ := fun j ↦ (s j * (s j - 1) / 3) * n₀ + s j * m₀
    have hm_spec : ∀ j : ℕ, nseq j = 3 * mseq j := fun j ↦ by
      have hs1 : 1 ≤ s j := by dsimp [s]; omega
      have hs3 : 3 ∣ s j * (s j - 1) := by
        refine ⟨(j + 1) * (3 * (j + 1) + 1), ?_⟩
        dsimp [s]
        ring
      have hsc := scaledSupport_mul_sq_mem hn₀ hs1 hs3 hx
      have hsub0 : nseq j - 3 * mseq j = 0 := by
        dsimp [nseq, mseq]
        rw [hsc.2.2.1]
        change s j * k₀ = 0
        rw [hk₀, mul_zero]
      have hle : 3 * mseq j ≤ nseq j := by
        have h := hsc.2.1
        change mseq j ≤ nseq j / 3 at h
        omega
      omega
    have hm_idx : ∀ j : ℕ, scaledSupportIndex 3 (nseq j) 0 = mseq j := fun j ↦ by
      have hs1 : 1 ≤ s j := by dsimp [s]; omega
      have hs3 : 3 ∣ s j * (s j - 1) := by
        refine ⟨(j + 1) * (3 * (j + 1) + 1), ?_⟩
        dsimp [s]
        ring
      exact (scaledSupport_mul_sq_mem hn₀ hs1 hs3 hx).2.2.2.2
    have hm_atTop : Filter.Tendsto mseq Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun j hj ↦ ?_⟩
      dsimp [mseq, s]
      calc B ≤ j := hj
        _ ≤ 3 * (j + 1) + 1 := by omega
        _ ≤ (3 * (j + 1) + 1) * m₀ := Nat.le_mul_of_pos_right _ hm₀_pos
        _ ≤ _ := Nat.le_add_left _ _
    have hn_atTop : Filter.Tendsto nseq Filter.atTop Filter.atTop :=
      hn_strict.tendsto_atTop
    have hpmf_eq : ∀ j : ℕ, scaledHookDivPMF 3 (nseq j) 0 =
        (Real.sqrt (6 * ((3 * mseq j : ℕ) : ℝ)) / (3 * Real.pi)) *
          ((threeColoredCount (mseq j) : ℝ) / (Fintype.card (3 * mseq j).Partition : ℝ)) := by
      intro j
      have hn1 : 1 ≤ nseq j := (hmem j).1
      rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 3) hn1 (hmem j).2,
        hm_idx j]
      have hle : 3 * mseq j ≤ nseq j := by rw [hm_spec j]
      have hcore0 : Nat.Partition.numPCorePartitions 3 0 = 1 := by
        exact_mod_cast
          (natCast_numPCorePartitions_three_eq_threeCoreCharSum 0).trans
            threeCoreCharSum_small_values.1
      rw [prop_explicit_coefficients_t_3_nat, ite_eq_left hle, hm_spec j, Nat.sub_self,
        hcore0, mul_one,
        show (3 : ℝ) * (((3 : ℕ) : ℝ) - 1) * ((3 * mseq j : ℕ) : ℝ) =
          6 * ((3 * mseq j : ℕ) : ℝ) by norm_num,
        Nat.cast_ofNat]
    have hcol : (fun j : ℕ ↦ (threeColoredCount (mseq j) : ℝ)) ~[Filter.atTop]
        (fun j : ℕ ↦ Combinatorics.coloredPartitionMainTerm 3 (mseq j)) := by
      have h := (Combinatorics.isEquivalent_weightedPartitionCount_const
        (by decide : 1 ≤ 3)).comp_tendsto hm_atTop
      exact h.congr_left (Filter.Eventually.of_forall fun j ↦ by
        dsimp only [Function.comp_def]; rw [threeColoredCount_apply])
    have hpart : (fun j : ℕ ↦ (Fintype.card (3 * mseq j).Partition : ℝ)) ~[Filter.atTop]
        (fun j : ℕ ↦ Nat.Partition.hardyRamanujanMainTerm (3 * mseq j)) :=
      Nat.Partition.isEquivalent_card_partition.comp_tendsto
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ by
          obtain ⟨J, hJ⟩ := Filter.tendsto_atTop_atTop.mp hm_atTop B
          exact ⟨J, fun j hj ↦ le_trans (hJ j hj) (by omega)⟩)
    have hratio : (fun j : ℕ ↦
        (threeColoredCount (mseq j) : ℝ) / (Fintype.card (3 * mseq j).Partition : ℝ))
        ~[Filter.atTop]
        (fun j : ℕ ↦ Combinatorics.coloredPartitionMainTerm 3 (mseq j) /
          Nat.Partition.hardyRamanujanMainTerm (3 * mseq j)) :=
      hcol.div hpart
    have hscale : (fun j : ℕ ↦ scaledHookDivPMF 3 (nseq j) 0) ~[Filter.atTop]
        (fun _ : ℕ ↦ 3 * Real.sqrt 3 / (2 * Real.pi)) := by
      have hfull := (Asymptotics.IsEquivalent.refl (u := fun j : ℕ ↦
        Real.sqrt (6 * ((3 * mseq j : ℕ) : ℝ)) / (3 * Real.pi))).mul hratio
      refine (hfull.congr_left (Filter.Eventually.of_forall fun j ↦ (hpmf_eq j).symm)).congr_right
        (Filter.Eventually.of_forall fun j ↦ ?_)
      exact threeHook_zero_lattice_asymptotic_const (mseq j)
        (Nat.le_trans (Nat.mul_pos (by dsimp [s]; omega) hm₀_pos) (Nat.le_add_left _ _))
    have hlim_c : Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 3 (nseq j) 0)
        Filter.atTop (nhds (3 * Real.sqrt 3 / (2 * Real.pi))) := by
      have hc0 : 3 * Real.sqrt 3 / (2 * Real.pi) ≠ 0 := by positivity
      have hdiv1 : Filter.Tendsto (fun j : ℕ ↦
          scaledHookDivPMF 3 (nseq j) 0 / (3 * Real.sqrt 3 / (2 * Real.pi)))
          Filter.atTop (nhds 1) := by
        have hlo := hscale.isLittleO
        have h1 := hlo.tendsto_div_nhds_zero
        have heq : (fun j : ℕ ↦
            scaledHookDivPMF 3 (nseq j) 0 / (3 * Real.sqrt 3 / (2 * Real.pi))) =
            fun j : ℕ ↦ (scaledHookDivPMF 3 (nseq j) 0 - 3 * Real.sqrt 3 / (2 * Real.pi)) /
              (3 * Real.sqrt 3 / (2 * Real.pi)) + 1 := by
          ext j; field_simp [hc0]; ring
        rw [heq]
        simpa using h1.add tendsto_const_nhds
      simpa [div_mul_cancel₀ _ hc0] using hdiv1.mul_const (3 * Real.sqrt 3 / (2 * Real.pi))
    have hne : 3 * Real.sqrt 3 / (2 * Real.pi) ≠ limitingGammaPDF 3 0 := by
      rw [limitingGammaPDF_three_zero]
      have hlt : 3 * Real.sqrt 3 < 2 * Real.pi := by
        have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        linarith [Real.pi_gt_three]
      exact (div_lt_one (by positivity)).mpr hlt |>.ne
    refine ⟨nseq, hn_strict, hmem, fun htend ↦ hne (tendsto_nhds_unique hlim_c htend)⟩
  · have hk₀_pos : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀
    have hx_pos : 0 < x := by
      rw [hx_eq]
      have hk_real : (0 : ℝ) < (n₀ : ℝ) - ((3 : ℕ) : ℝ) * (m₀ : ℝ) := by
        have : (3 * m₀ : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 3 * m₀ < n₀)
        norm_num; linarith
      have hn₀_real : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
      have h31 : (0 : ℝ) < (((3 : ℕ) : ℝ) - 1) := by norm_num
      positivity
    have hpdf_pos : 0 < limitingGammaPDF 3 x := limitingGammaPDF_pos (by decide : 2 ≤ 3) hx_pos
    let M : ℕ := 6 * k₀ - 1
    have hM_mod : M % 3 = 2 := by dsimp [M]; omega
    obtain ⟨r, hrp, hr2, hr_odd⟩ := exists_prime_mod_three_two_odd_val_of_mod_two hM_mod
    have hr_dvd_M : r ∣ M := by
      by_contra hnd
      rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hr_odd
      exact Nat.not_odd_zero hr_odd
    have hr_ndvd_6k : ¬ r ∣ 6 * k₀ := by
      intro hd
      have h1 : r ∣ 6 * k₀ - M := Nat.dvd_sub hd hr_dvd_M
      have hsub1 : 6 * k₀ - M = 1 := by dsimp [M]; omega
      rw [hsub1] at h1
      exact hrp.ne_one (Nat.dvd_one.mp h1)
    have hr_ndvd_k : ¬ r ∣ k₀ := fun hd ↦ hr_ndvd_6k (dvd_mul_of_dvd_right hd 6)
    have hr_ne3 : r ≠ 3 := fun h ↦ by subst h; simp at hr2
    have hr_ndvd_9 : ¬ r ∣ 9 := fun hd ↦ by
      have h3 : r ∣ 3 ^ 2 := by simpa using hd
      exact hr_ne3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hrp.dvd_of_dvd_pow h3)).resolve_left hrp.ne_one)
    have hcop_r : Nat.Coprime (9 * k₀) r :=
      (hrp.coprime_iff_not_dvd.mpr (fun hd ↦ by
        rcases hrp.dvd_mul.mp hd with h9 | hk
        · exact hr_ndvd_9 h9
        · exact hr_ndvd_k hk)).symm
    have hcop_sq : Nat.Coprime (9 * k₀) (r ^ 2) := hcop_r.pow_right 2
    have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hrp.ne_zero⟩
    let u_mod : ZMod (r ^ 2) :=
      ((ZMod.unitOfCoprime (9 * k₀) hcop_sq)⁻¹ : (ZMod (r ^ 2))ˣ) * ((r : ZMod (r ^ 2)) - 1)
    let u₀ : ℕ := u_mod.val
    have hr_lt_sq : r < r ^ 2 := by nlinarith [hrp.two_le]
    have hcong : (9 * k₀ * u₀ + 1) % (r ^ 2) = r := by
      have hz : ((9 * k₀ * u₀ + 1 : ℕ) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
        push_cast
        have hu : (u₀ : ZMod (r ^ 2)) = u_mod := ZMod.natCast_zmod_val u_mod
        rw [hu]
        dsimp [u_mod]
        have hinv : ((9 * k₀ : ℕ) : ZMod (r ^ 2)) *
            ((ZMod.unitOfCoprime (9 * k₀) hcop_sq)⁻¹ : (ZMod (r ^ 2))ˣ) = 1 := by
          rw [← ZMod.coe_unitOfCoprime (9 * k₀) hcop_sq, ← Units.val_mul, mul_inv_cancel,
            Units.val_one]
        calc ((9 : ZMod (r ^ 2)) * (k₀ : ZMod (r ^ 2))) *
              (((ZMod.unitOfCoprime (9 * k₀) hcop_sq)⁻¹ : (ZMod (r ^ 2))ˣ) *
                ((r : ZMod (r ^ 2)) - 1)) + 1
            = ((((9 * k₀ : ℕ) : ZMod (r ^ 2)) *
                ((ZMod.unitOfCoprime (9 * k₀) hcop_sq)⁻¹ : (ZMod (r ^ 2))ˣ))) *
                ((r : ZMod (r ^ 2)) - 1) + 1 := by push_cast; ring
          _ = 1 * ((r : ZMod (r ^ 2)) - 1) + 1 := by rw [hinv]
          _ = (r : ZMod (r ^ 2)) := by ring
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt_sq] at hval
      exact hval
    let s : ℕ → ℕ := fun j ↦ 3 * (u₀ + r ^ 2 * (j + 1))
    let nseq : ℕ → ℕ := fun j ↦ (s j) ^ 2 * n₀
    have hs_pos : ∀ j : ℕ, 1 ≤ s j := fun j ↦ by
      have hr4 : 4 ≤ r ^ 2 := by nlinarith [hrp.two_le]
      dsimp [s]; nlinarith
    have hs_strict : StrictMono s := fun i j hij ↦ by
      have hr4 : 0 < r ^ 2 := pow_pos hrp.pos 2
      dsimp [s]; nlinarith
    have hn_strict : StrictMono nseq := fun i j hij ↦ by
      dsimp [nseq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (hs_strict hij) (by decide)) hn₀
    have hs3 : ∀ j : ℕ, 3 ∣ s j * (s j - 1) := fun j ↦ by
      dsimp [s]
      exact dvd_mul_of_dvd_left ⟨u₀ + r ^ 2 * (j + 1), rfl⟩ _
    have hmem : ∀ j : ℕ, 1 ≤ nseq j ∧ x ∈ scaledSupportDomain 3 (nseq j) := fun j ↦ by
      have hsc := scaledSupport_mul_sq_mem hn₀ (hs_pos j) (hs3 j) hx
      exact ⟨hsc.1, hsc.2.2.2.1⟩
    have hzero : ∀ j : ℕ, scaledHookDivPMF 3 (nseq j) x = 0 := fun j ↦ by
      have hsc := scaledSupport_mul_sq_mem hn₀ (hs_pos j) (hs3 j) hx
      let m' := s j * (s j - 1) / 3 * n₀ + s j * m₀
      have h3m' : 3 * m' ≤ nseq j := by
        have := hsc.2.1
        change m' ≤ nseq j / 3 at this
        omega
      have hmod_val : (3 * (nseq j - 3 * m') + 1) % (r ^ 2) = r := by
        rw [hsc.2.2.1]
        change (3 * (s j * k₀) + 1) % (r ^ 2) = r
        have heq_mul : 3 * (s j * k₀) + 1 = (9 * k₀ * u₀ + 1) + r ^ 2 * (9 * k₀ * (j + 1)) := by
          dsimp [s]; ring
        rw [heq_mul, Nat.add_mul_mod_self_left, hcong]
      have hdvd_r : r ∣ 3 * (nseq j - 3 * m') + 1 := by
        have hdiv := Nat.div_add_mod (3 * (nseq j - 3 * m') + 1) (r ^ 2)
        rw [hmod_val] at hdiv
        refine ⟨r * ((3 * (nseq j - 3 * m') + 1) / (r ^ 2)) + 1, ?_⟩
        nlinarith [sq r]
      have hndvd_r2 : ¬ r ^ 2 ∣ 3 * (nseq j - 3 * m') + 1 := by
        intro hd
        have hm0 := Nat.mod_eq_zero_of_dvd hd
        rw [hmod_val] at hm0
        exact hrp.ne_zero hm0
      have hne0 : 3 * (nseq j - 3 * m') + 1 ≠ 0 := by omega
      have hfac_ge : 1 ≤ (3 * (nseq j - 3 * m') + 1).factorization r :=
        (hrp.dvd_iff_one_le_factorization hne0).mp hdvd_r
      have hfac_lt : (3 * (nseq j - 3 * m') + 1).factorization r < 2 := by
        by_contra! hge2
        exact hndvd_r2 ((hrp.pow_dvd_iff_le_factorization hne0).mpr hge2)
      have hfac_one : (3 * (nseq j - 3 * m') + 1).factorization r = 1 := by omega
      have hp0 : Nat.Partition.numPartitionsWithHookDivCount 3 m' (nseq j) = 0 :=
        (cor_zero_coeffs_t_3_prime h3m').mpr ⟨r, hrp, hr2, by rw [hfac_one]; exact odd_one⟩
      rw [scaledHookDivPMF_of_mem_scaledSupportDomain (by decide : 2 ≤ 3) (hmem j).1 (hmem j).2,
        hsc.2.2.2.2, hp0, Nat.cast_zero, zero_div, mul_zero]
    refine ⟨nseq, hn_strict, hmem, fun htend ↦ ?_⟩
    have hconst : Filter.Tendsto (fun j : ℕ ↦ scaledHookDivPMF 3 (nseq j) x)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun j ↦ (hzero j).symm
    have heq0 : 0 = limitingGammaPDF 3 x := tendsto_nhds_unique hconst htend
    linarith

end Papers.arxiv_2207_06486

end
