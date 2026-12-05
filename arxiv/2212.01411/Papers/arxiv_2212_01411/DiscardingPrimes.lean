module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2212_01411.Defs

import PaperLib.NumberTheory.Analytic.DirichletMoment
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SumPrimePow

/-!
# Discarding Higher Prime Powers (Proposition 4)

This module proves Proposition 4 of Asher Roberts
(`arXiv:2212.01411`), bounding the Dudley distance between the normalized prime-power sum vector
`SelbergCLT.vecY` and the normalized prime-sum vector `SelbergCLT.vecP` by
`O(1 / √(log log T))` uniformly in arbitrary shift functions `h, h' : ℝ → ℝ`.

## Main declarations

- `SelbergCLT.dudleyDistRV_vecY_vecP_isBigO`: Proposition 4,
  showing `dudleyDistRV (uniformMeasure T (2 * T)) (vecY ...) (vecP ...) = O(1 / √(log log T))`.

## Source correspondence

- Proposition : `SelbergCLT.dudleyDistRV_vecY_vecP_isBigO`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Splitting `primePowerSum` into Primes, Prime Squares, and Higher Powers -/

private def primeSquareSum (X : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime, ((p : ℂ) ^ (-s)) ^ 2 / 2

private def primeHigherSum (X : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)

private lemma natCast_pow_cpow (p k : ℕ) (z : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, pow_succ, ← ih]
    simpa [Nat.cast_pow] using Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg (α := ℝ) (p ^ k)) (Nat.cast_nonneg (α := ℝ) p) z

private lemma primesLE_eq_filter_Iic (N : ℕ) :
    Nat.primesLE N = (Finset.Iic N).filter Nat.Prime := by
  ext p; simp [Nat.mem_primesLE]

private lemma complexPrimeSum_zero_eq_primesLE (B : ℝ) (s : ℂ) :
    complexPrimeSum 0 B s = ∑ p ∈ Nat.primesLE ⌊B⌋₊, (p : ℂ) ^ (-s) := by
  rw [complexPrimeSum_def, primesLE_eq_filter_Iic]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iic, and_iff_left_iff_imp]
  intro h; exact Nat.cast_pos.2 h.2.pos

private lemma primePowerSum_eq_sum_primesLE (X : ℝ) (s : ℂ) :
    primePowerSum X s =
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊),
        ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) := by
  let g : ℕ → ℂ := fun n ↦
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hg_zero : ∀ n, ¬IsPrimePow n → g n = 0 := fun n hn ↦ by
    simp [g, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn]
  have hIcc : primePowerSum X s = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n := by
    rw [primePowerSum_def]
    by_cases h0 : ⌊X⌋₊ = 0
    · simp [h0]
    · have h1 : Finset.Icc 1 ⌊X⌋₊ = insert 1 (Finset.Icc 2 ⌊X⌋₊) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]; simp [g]
  rw [hIcc, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log hg_zero]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (mod_cast hprime.one_lt)).ne'
  have hcoef : ArithmeticFunction.vonMangoldt (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) =
      (k : ℝ)⁻¹ := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
      ArithmeticFunction.vonMangoldt_apply_prime hprime, Nat.cast_pow, Real.log_pow]
    field_simp [hlogp, Nat.cast_ne_zero.2 hk0]
  dsimp only [g]
  rw [hcoef, natCast_pow_cpow, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

private lemma primePowerSum_sub_complexPrimeSum {X : ℝ} (hX : 0 ≤ X) (s : ℂ) :
    primePowerSum X s - complexPrimeSum 0 X s = primeSquareSum X s + primeHigherSum X s := by
  have hsplit : primePowerSum X s =
      complexPrimeSum 0 X s + primeSquareSum X s + primeHigherSum X s := by
    rw [primePowerSum_eq_sum_primesLE, complexPrimeSum_zero_eq_primesLE,
      primeSquareSum, primeHigherSum]
    have hinner : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
        (∑ k ∈ Finset.Icc 1 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)) =
          (p : ℂ) ^ (-s) +
            (if 2 ≤ Nat.log p ⌊X⌋₊ then ((p : ℂ) ^ (-s)) ^ 2 / 2 else 0) +
            ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ) := by
      intro p hp
      have hlog1 : 1 ≤ Nat.log p ⌊X⌋₊ :=
        Nat.log_pos (Nat.one_lt_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)
      have h1 : Finset.Icc 1 (Nat.log p ⌊X⌋₊) = insert 1 (Finset.Icc 2 (Nat.log p ⌊X⌋₊)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), pow_one, Nat.cast_one, div_one]
      split_ifs with h2
      · have h2' : Finset.Icc 2 (Nat.log p ⌊X⌋₊) = insert 2 (Finset.Icc 3 (Nat.log p ⌊X⌋₊)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h2', Finset.sum_insert (by simp), Nat.cast_ofNat, add_assoc]
      · simp [Finset.Icc_eq_empty (by omega : ¬2 ≤ Nat.log p ⌊X⌋₊),
          Finset.Icc_eq_empty (by omega : ¬3 ≤ Nat.log p ⌊X⌋₊)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter]
    have hfilt : (Nat.primesLE ⌊X⌋₊).filter (fun p ↦ 2 ≤ Nat.log p ⌊X⌋₊) =
        (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Iic]
      constructor
      · rintro ⟨⟨_, hprime⟩, hlog2⟩
        have hsq : p ^ 2 ≤ ⌊X⌋₊ := Nat.pow_le_of_le_log (by have := hprime.pos; omega) hlog2
        have hsqR : (p : ℝ) ^ 2 ≤ X :=
          (by exact_mod_cast hsq : (p : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)
        exact ⟨(Nat.le_floor_iff (Real.sqrt_nonneg X)).2 (Real.le_sqrt_of_sq_le hsqR), hprime⟩
      · rintro ⟨hp_sq, hprime⟩
        have hp_real : (p : ℝ) ≤ Real.sqrt X := (Nat.le_floor_iff (Real.sqrt_nonneg X)).1 hp_sq
        have hsqR : (p : ℝ) ^ 2 ≤ X :=
          (pow_le_pow_left₀ (Nat.cast_nonneg p) hp_real 2).trans_eq (Real.sq_sqrt hX)
        have hsqN : p ^ 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hsqR)
        exact ⟨⟨(Nat.le_self_pow (by norm_num) p).trans hsqN, hprime⟩,
          Nat.le_log_of_pow_le hprime.one_lt hsqN⟩
    rw [hfilt]
  rw [hsplit]; ring

private lemma rpow_neg_half_le_three_fourths {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (p : ℝ) ^ (-s.re) ≤ 3 / 4 := by
  have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) (by linarith)
  have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos two_pos (mod_cast hp.two_le) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [inv_le_comm₀ (Real.sqrt_pos.2 two_pos) (by norm_num)]
    linarith
  exact h1.trans (h2.trans h3)

private lemma norm_primeHigherSum_le (X : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖primeHigherSum X s‖ ≤ (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [primeHigherSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Nat.primesLE ⌊X⌋₊,
        ‖∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖
      ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (4 / 3 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hprime := Nat.prime_of_mem_primesLE hp
        have hp_pos : (0 : ℝ) < p := mod_cast hprime.pos
        set r : ℝ := (p : ℝ) ^ (-s.re)
        have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
        have hr34 : r ≤ 3 / 4 := rpow_neg_half_le_three_fourths hprime hs
        have hnorm : ‖(p : ℂ) ^ (-s)‖ = r := by
          rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
        have h1 : ‖∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖ ≤
            (1 / 3 : ℝ) * ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [norm_div, norm_pow, hnorm, Complex.norm_natCast, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg hr_nn k) (by norm_num)
            (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
        have hgeom : ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k ≤ 4 * r ^ 3 := by
          let Tset := (Finset.Icc 3 (Nat.log p ⌊X⌋₊)).image (· - 3)
          have himg : ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k = r ^ 3 * ∑ j ∈ Tset, r ^ j := by
            rw [Finset.mul_sum, Finset.sum_image]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.1 hk).1]
            · intro a ha b hb hab
              dsimp only at hab
              have := (Finset.mem_Icc.1 ha).1; have := (Finset.mem_Icc.1 hb).1; omega
          have htsum : ∑ j ∈ Tset, r ^ j ≤ (1 - r)⁻¹ := by
            rw [← tsum_geometric_of_lt_one hr_nn (lt_of_le_of_lt hr34 (by norm_num))]
            exact (summable_geometric_of_lt_one hr_nn
              (lt_of_le_of_lt hr34 (by norm_num))).sum_le_tsum Tset fun _ _ ↦ pow_nonneg hr_nn _
          have h4 : (1 - r)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc ∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), r ^ k
              = r ^ 3 * ∑ j ∈ Tset, r ^ j := himg
            _ ≤ r ^ 3 * 4 := mul_le_mul_of_nonneg_left (htsum.trans h4) (pow_nonneg hr_nn 3)
            _ = 4 * r ^ 3 := by ring
        have hr3_le : r ^ 3 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          dsimp only [r]
          rw [← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 3, ← Real.rpow_mul hp_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (mod_cast hprime.one_le) (by push_cast; linarith)
        calc ‖∑ k ∈ Finset.Icc 3 (Nat.log p ⌊X⌋₊), ((p : ℂ) ^ (-s)) ^ k / (k : ℂ)‖
            ≤ (1 / 3 : ℝ) * (4 * r ^ 3) :=
              h1.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num))
          _ = (4 / 3 : ℝ) * r ^ 3 := by ring
          _ ≤ (4 / 3 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hr3_le (by norm_num)
    _ = (4 / 3 : ℝ) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        gcongr
        exact (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum _
          fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma abs_re_primePowerSum_sub_primeSum_le {X : ℝ} (hX : 0 ≤ X) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) :
    |(primePowerSum X s).re - primeSum X s| ≤
      ‖primeSquareSum X s‖ + (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [primeSum_def, ← Complex.sub_re]
  calc |(primePowerSum X s - complexPrimeSum 0 X s).re|
      ≤ ‖primePowerSum X s - complexPrimeSum 0 X s‖ := Complex.abs_re_le_norm _
    _ = ‖primeSquareSum X s + primeHigherSum X s‖ := by rw [primePowerSum_sub_complexPrimeSum hX]
    _ ≤ ‖primeSquareSum X s‖ + ‖primeHigherSum X s‖ := norm_add_le _ _
    _ ≤ ‖primeSquareSum X s‖ + (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        add_le_add le_rfl (norm_primeHigherSum_le X hs)

/-! ### Part 2: Uniform `L²` and `L¹` Mean-Value Bounds for the Prime-Square Sum -/

private lemma continuous_primePowerSum_line (X σ a : ℝ) :
    Continuous fun t : ℝ ↦ primePowerSum X ((σ : ℂ) + Complex.I * (t + a)) := by
  simp_rw [primePowerSum_def]
  refine continuous_finsetSum _ fun n hn ↦ continuous_const.mul <|
    Continuous.const_cpow (by fun_prop) <| Or.inl (Nat.cast_ne_zero.2 (by
      have := (Finset.mem_Icc.1 hn).1; omega))

private lemma continuous_primeSquareSum_line (X σ a : ℝ) :
    Continuous fun t : ℝ ↦ primeSquareSum X ((σ : ℂ) + Complex.I * (t + a)) := by
  simp_rw [primeSquareSum]
  refine continuous_finsetSum _ fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.mem_filter.1 hp).2.ne_zero
  exact ((Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)).pow 2).div_const 2

private lemma primeSquareSum_line_eq (X σ a t : ℝ) :
    primeSquareSum X ((σ : ℂ) + Complex.I * (t + a)) =
      ∑ p ∈ (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime,
        ((1 / 2 : ℂ) * (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (a : ℂ)))) *
          (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) := by
  rw [primeSquareSum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.mem_filter.1 hp).2.ne_zero
  have hexp : -((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))) +
      -((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))) =
      -2 * ((σ : ℂ) + Complex.I * (a : ℂ)) + -(Complex.I * ((2 * t : ℝ) : ℂ)) := by
    push_cast; ring
  rw [sq, ← Complex.cpow_add _ _ hp_ne, hexp, Complex.cpow_add _ _ hp_ne]
  ring

private lemma intervalIntegral_norm_primeSquareSum_sq_le {X T σ : ℝ} (hT : 0 < T) (hT1 : 1 ≤ T)
    (hσ : 1 / 2 ≤ σ) (hX : Real.sqrt X ≤ T) (a : ℝ) :
    (1 / T) * ∫ t in T..(2 * T), ‖primeSquareSum X ((σ : ℂ) + Complex.I * (t + a))‖ ^ 2 ≤
      ((1 + Real.pi) / 4) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
  set S : Finset ℕ := (Finset.Iic ⌊Real.sqrt X⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (1 / 2 : ℂ) * (p : ℂ) ^ (-2 * ((σ : ℂ) + Complex.I * (a : ℂ)))
  set M : ℕ := max 1 ⌊Real.sqrt X⌋₊
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ (Finset.mem_filter.1 hp).2
  have hM : ∀ p ∈ S, p ≤ M := fun p hp ↦
    (Finset.mem_Iic.1 (Finset.mem_filter.1 hp).1).trans (le_max_right _ _)
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM_le_T : (M : ℝ) ≤ T := by
    have hfl : (⌊Real.sqrt X⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.sqrt_nonneg X)).trans hX
    have hle : M = 1 ∨ M = ⌊Real.sqrt X⌋₊ := max_choice 1 ⌊Real.sqrt X⌋₊
    rcases hle with h | h <;> simp [h, hT1, hfl]
  have hcongr : ∫ t in T..(2 * T), ‖primeSquareSum X ((σ : ℂ) + Complex.I * (t + a))‖ ^ 2 =
      (2 : ℝ)⁻¹ * ∫ u in (2 * T)..(4 * T),
        ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2 := by
    have hfun : (fun t : ℝ ↦ ‖primeSquareSum X ((σ : ℂ) + Complex.I * (t + a))‖ ^ 2) =
        fun t : ℝ ↦ ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ)))‖ ^ 2 := by
      funext t; rw [primeSquareSum_line_eq]
    rw [hfun, intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2) two_ne_zero]
    rw [smul_eq_mul, show 2 * (2 * T) = 4 * T by ring]
  have hdm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
    (q := 1) hS hM hM_pos c (by linarith : 2 * T ≤ 4 * T)
  simp only [mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hdm
  have hsum_c : ∑ p ∈ S, ‖c p‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
    have hterm : ∀ p ∈ S, ‖c p‖ ^ 2 ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := fun p hp ↦ by
      have hpr := hS p hp
      have hp_pos : (0 : ℝ) < p := mod_cast hpr.pos
      have hre : (-2 * ((σ : ℂ) + Complex.I * (a : ℂ))).re = -2 * σ := by simp
      have hnorm : ‖c p‖ = (1 / 2 : ℝ) * (p : ℝ) ^ (-2 * σ) := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpr.pos, hre]
        norm_num
      rw [hnorm, mul_pow, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        ← Real.rpow_natCast ((p : ℝ) ^ (-2 * σ)) 2, ← Real.rpow_mul hp_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (mod_cast hpr.one_le) (by push_cast; linarith))
        (by norm_num)
    calc ∑ p ∈ S, ‖c p‖ ^ 2
        ≤ ∑ p ∈ S, (1 / 4 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * ∑ p ∈ S, (p : ℝ) ^ (-(2 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
          gcongr
          exact (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum S
            fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htsum_nn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hlen : (4 * T - 2 * T) + 2 * Real.pi * (M : ℝ) ≤ 2 * (1 + Real.pi) * T := by
    nlinarith [Real.pi_pos]
  rw [hcongr]
  calc (1 / T) * ((2 : ℝ)⁻¹ * ∫ u in (2 * T)..(4 * T),
          ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (u : ℂ)))‖ ^ 2)
      ≤ (1 / T) * ((2 : ℝ)⁻¹ * (((4 * T - 2 * T) + 2 * Real.pi * (M : ℝ)) *
          ∑ p ∈ S, ‖c p‖ ^ 2)) := by
        gcongr
    _ ≤ (1 / T) * ((2 : ℝ)⁻¹ * ((2 * (1 + Real.pi) * T) *
          ((1 / 4 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))))) := by
        gcongr
    _ = ((1 + Real.pi) / 4) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
        field_simp [hT.ne']

private lemma integral_norm_primeSquareSum_le {X T σ : ℝ} (hT : 0 < T) (hT1 : 1 ≤ T)
    (hσ : 1 / 2 ≤ σ) (hX : Real.sqrt X ≤ T) (a : ℝ) :
    ∫ t, ‖primeSquareSum X ((σ : ℂ) + Complex.I * (t + a))‖
        ∂TauCeti.Probability.uniformMeasure T (2 * T) ≤
      Real.sqrt (((1 + Real.pi) / 4) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))) := by
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  set f : ℝ → ℝ := fun t ↦ ‖primeSquareSum X ((σ : ℂ) + Complex.I * (t + a))‖
  have hf_cont : Continuous f := (continuous_primeSquareSum_line X σ a).norm
  have hf_memLp : MemLp f 2 μ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hf_cont.norm).bddAbove
    exact MemLp.of_bound hf_cont.aestronglyMeasurable B
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun t ht ↦
        hB ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)
  have hcs : ∫ t, f t ∂μ ≤ Real.sqrt (∫ t, f t ^ 2 ∂μ) := by
    have hmul := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      (ae_of_all μ fun _ ↦ norm_nonneg _)
      (ae_of_all μ fun _ ↦ zero_le_one)
      (by simpa using hf_memLp) (by simpa using memLp_const (1 : ℝ))
    have h1 : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by simp
    simp only [mul_one, h1] at hmul
    simpa [Real.sqrt_eq_rpow, Real.rpow_two] using hmul
  have hl2 : ∫ t, f t ^ 2 ∂μ ≤ ((1 + Real.pi) / 4) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
    rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul,
      show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
    exact intervalIntegral_norm_primeSquareSum_sq_le hT hT1 hσ hX a
  exact hcs.trans (Real.sqrt_le_sqrt hl2)

/-! ### Part 3: Proposition 4 -/

private lemma eventually_sqrt_paramX_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, Real.sqrt (paramX K' T) ≤ T := by
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlll.eventually_ge_atTop (1 / K')] with T hT1 hbig
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hmul : 1 ≤ K' * Real.log (Real.log (Real.log T)) := by
    have := (div_le_iff₀' hK').1 hbig
    linarith
  have hexp : 1 / (K' * Real.log (Real.log (Real.log T))) ≤ 1 :=
    (div_le_one (by linarith)).2 hmul
  have hXle : paramX K' T ≤ T ^ 2 := by
    calc paramX K' T = T ^ (1 / (K' * Real.log (Real.log (Real.log T)))) := paramX_def K' T
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hexp
      _ = T := Real.rpow_one T
      _ ≤ T ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt hXle).trans_eq (Real.sqrt_sq hTpos.le)

/-- **Proposition 4**: discarding prime powers `p^k` (`k ≥ 2`)
from the truncated prime-power sum `vecY` to obtain the prime sum `vecP` incurs Dudley distance
`O(1 / √(log log T))` uniformly in `h, h' : ℝ → ℝ`. -/
theorem dudleyDistRV_vecY_vecP_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h h' : ℝ → ℝ) :
    (fun T ↦ dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
      (vecY K K' T (h T) (h' T)) (vecP K K' T (h T) (h' T))) =O[atTop]
    (fun T ↦ 1 / Real.sqrt (Real.log (Real.log T))) := by
  set C_sq : ℝ := ((1 + Real.pi) / 4) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))
  set C₃ : ℝ := (4 / 3 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hC_sq_nn : 0 ≤ C_sq := mul_nonneg (by positivity)
    (tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (by norm_num)
    (tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine IsBigO.of_bound (2 * Real.sqrt 2 * (Real.sqrt C_sq + C₃)) ?_
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hll.eventually_gt_atTop 0,
    eventually_sigmaZero_mem hK, eventually_two_le_paramY_le_paramX hK',
    eventually_stdDev_pos, eventually_sqrt_paramX_le hK'] with
    T hT1 hll_pos ⟨hσ_lo, _⟩ ⟨h2Y, hYX⟩ hs_pos hsqrtX
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hX0 : 0 ≤ paramX K' T := by linarith
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Real.norm_of_nonneg (dudleyDistRV_nonneg _ _ _), Real.norm_of_nonneg (by positivity)]
  have hcoord_bound : ∀ a : ℝ,
      Integrable (fun t : ℝ ↦
        |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T -
          primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T|) μ ∧
      ∫ t, |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re /
              stdDev T -
            primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T| ∂μ ≤
        (Real.sqrt C_sq + C₃) / stdDev T := fun a ↦ by
    have hcont_diff : Continuous fun t : ℝ ↦
        |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T -
          primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T| := by
      have h1 : Continuous fun t : ℝ ↦
          (primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T :=
        (Complex.continuous_re.comp (continuous_primePowerSum_line _ _ _)).div_const _
      have h2 : Continuous fun t : ℝ ↦
          primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T := by
        simp_rw [primeSum_def]
        exact (Complex.continuous_re.comp (continuous_complexPrimeSum_line _ _ _ _)).div_const _
      exact (h1.sub h2).abs
    have hint_diff : Integrable (fun t : ℝ ↦
        |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T -
          primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T|) μ :=
      TauCeti.Probability.integrable_uniformMeasure hcont_diff.integrableOn_Ioc
    have hint_sq : Integrable (fun t : ℝ ↦
        ‖primeSquareSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖) μ :=
      TauCeti.Probability.integrable_uniformMeasure
        (continuous_primeSquareSum_line _ _ _).norm.integrableOn_Ioc
    refine ⟨hint_diff, ?_⟩
    have hpt : ∀ t : ℝ,
        |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T -
          primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T| ≤
          (‖primeSquareSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ + C₃) /
            stdDev T := fun t ↦ by
      rw [← sub_div, abs_div, abs_of_pos hs_pos]
      refine div_le_div_of_nonneg_right ?_ hs_pos.le
      have hre : ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))).re = sigmaZero K T := by
        simp
      exact abs_re_primePowerSum_sub_primeSum_le hX0 (by linarith [hre])
    calc ∫ t, |(primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re /
                stdDev T -
              primeSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) / stdDev T| ∂μ
        ≤ ∫ t, (‖primeSquareSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ + C₃) /
            stdDev T ∂μ :=
          integral_mono hint_diff ((hint_sq.add (integrable_const C₃)).div_const _) hpt
      _ = ((∫ t, ‖primeSquareSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ∂μ) +
            C₃) / stdDev T := by
          rw [integral_div, integral_add hint_sq (integrable_const C₃), integral_const]
          simp [Measure.real_def]
      _ ≤ (Real.sqrt C_sq + C₃) / stdDev T := by
          gcongr
          exact integral_norm_primeSquareSum_le hTpos hT1.le hσ_lo.le hsqrtX a
  obtain ⟨hint₀, hbd₀⟩ := hcoord_bound (h T)
  obtain ⟨hint₁, hbd₁⟩ := hcoord_bound (h' T)
  have hl1 : dudleyDistRV μ (vecY K K' T (h T) (h' T)) (vecP K K' T (h T) (h' T)) ≤
      (Real.sqrt C_sq + C₃) / stdDev T + (Real.sqrt C_sq + C₃) / stdDev T := by
    have hd := dudleyDistRV_fin2_le_integral_l1 μ
      (measurable_vecY K K' T (h T) (h' T)).aemeasurable
      (measurable_vecP K K' T (h T) (h' T)).aemeasurable
      (by simpa [vecY_def, vecP_def] using hint₀)
      (by simpa [vecY_def, vecP_def] using hint₁)
    refine hd.trans (add_le_add ?_ ?_)
    · simpa [vecY_def, vecP_def] using hbd₀
    · simpa [vecY_def, vecP_def] using hbd₁
  have hstd : stdDev T = Real.sqrt (Real.log (Real.log T)) / Real.sqrt 2 := by
    rw [stdDev_def, one_div_mul_eq_div, Real.sqrt_div hll_pos.le]
  calc dudleyDistRV μ (vecY K K' T (h T) (h' T)) (vecP K K' T (h T) (h' T))
      ≤ (Real.sqrt C_sq + C₃) / stdDev T + (Real.sqrt C_sq + C₃) / stdDev T := hl1
    _ = 2 * Real.sqrt 2 * (Real.sqrt C_sq + C₃) * (1 / Real.sqrt (Real.log (Real.log T))) := by
        rw [hstd]
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
        have hsqll : Real.sqrt (Real.log (Real.log T)) ≠ 0 := (Real.sqrt_pos.2 hll_pos).ne'
        field_simp [hsq2, hsqll]; ring

end

end SelbergCLT

end Papers.arxiv_2212_01411
