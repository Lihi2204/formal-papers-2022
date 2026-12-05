module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Hassani, Mohammadreza Esfandiari, "On
   the geometric mean of the values of positive multiplicative arithmetical functions",
   arXiv:2210.04605, https://arxiv.org/abs/2210.04605, DOI: https://doi.org/10.46298/cm.10133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.StronglyMultiplicative
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.EulerProduct.MertensFirst
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2210_04605.Defs
public import Papers.arxiv_2210_04605.SumEstimates

import PaperLib.Statistics.Survival.ScaleFisher
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Main Asymptotic Theorems for Geometric Means (`arXiv:2210.04605`)

Asymptotic expansion of $\exp(\sum_{j=1}^r c_j / (\log n)^j + O(1 / (\log n)^{r+1}))$,
Euler-product convergence for $\varrho_f$, the main asymptotic expansion for $G_f(n)$ of a positive
strongly multiplicative function $f$ (Theorem 1.1), the square-free kernel corollary
(Corollary 1.2), and non-vacuity witnesses on non-trivial arithmetical functions.

## Main declarations

* `Papers.arxiv_2210_04605.exp_asymptotic_poly`: exponential Taylor truncation identity
  `\eqref{exp-sum}`.
* `Papers.arxiv_2210_04605.multipliable_rho_factor`,
  `Papers.arxiv_2210_04605.constRho_eq_exp_constCQ`: convergence of the prime product `ϱ_f`
  and identification `ϱ_f = exp(C_Q)`.
* `Papers.arxiv_2210_04605.theorem_strong_mult_geom_mean`,
  `Papers.arxiv_2210_04605.theorem_strong_mult_geom_mean_mul`: Theorem 1.1.
* `Papers.arxiv_2210_04605.corollary_squarefree_kernel_geom_mean`: Corollary 1.2.
* `Papers.arxiv_2210_04605.nonvacuity_strong_mult_geom_mean`,
  `Papers.arxiv_2210_04605.nonvacuity_theorem_sum_Q`: joint satisfaction of all standing and
  local hypotheses of Theorem 1.1 and Theorem 1.3 on non-trivial instances.

## Source correspondence

* `CiM-728-Hassani_Esfandiari.tex`:
  * Section 1 (`strong-mult-gem-mean-thm`, lines 83–99) and Section 2 (lines 342–352):
    `exp_asymptotic_poly`, `multipliable_rho_factor`, `constRho_eq_exp_constCQ`,
    `theorem_strong_mult_geom_mean`, `theorem_strong_mult_geom_mean_mul`.
  * Section 1 (`sq-ker-gem-mean-cor`, lines 101–108) and Section 2 (lines 354–359):
    `corollary_squarefree_kernel_geom_mean`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset PaperLib
open scoped ArithmeticFunction ArithmeticFunction.omega Topology

namespace Papers.arxiv_2210_04605

/-! ### Auxiliary lemmas for exponential polynomial asymptotics and prime extension -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp.trans_le hx)

private lemma inv_log_pow_isBigO_inv_log {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ k) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_pos (div_pos one_pos (pow_pos hlog_pos k)),
    abs_of_pos (div_pos one_pos hlog_pos)]
  have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hlog1.le hk
  exact div_le_div_of_nonneg_left zero_le_one hlog_pos hpow

private noncomputable def primeExtend (f : ArithmeticFunction ℝ) (d α : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if ⌊x⌋₊.Prime ∧ (⌊x⌋₊ : ℝ) = x then f ⌊x⌋₊ else α * x ^ d

private lemma primeExtend_prime (f : ArithmeticFunction ℝ) (d α : ℝ) {p : ℕ} (hp : p.Prime) :
    primeExtend f d α (p : ℝ) = f p := by
  dsimp only [primeExtend]
  split_ifs with h
  · rw [Nat.floor_natCast]
  · exfalso
    exact h ⟨by simpa using hp, by simp⟩

private lemma primeExtend_pos {f : ArithmeticFunction ℝ} (hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k)
    (d : ℝ) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    0 < primeExtend f d α (n : ℝ) := by
  dsimp only [primeExtend]
  split_ifs with h
  · exact hpos _ h.1.ne_zero
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact mul_pos hα (Real.rpow_pos_of_pos hn_pos d)

private lemma primeExtend_isBigO {f : ArithmeticFunction ℝ} (d α δ : ℝ)
    (hE : (fun p : ℕ ↦ f p - α * (p : ℝ) ^ d) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ (d - δ))) :
    (fun x : ℝ ↦ primeExtend f d α x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ)) := by
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp hE
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.mp (eventually_inf_principal.mp hC₀))
  refine IsBigO.of_bound (max C₀ 0) ?_
  filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 1)] with x hx
  have hNx : (N₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
  dsimp only [primeExtend]
  split_ifs with h
  · have hN : N₀ ≤ ⌊x⌋₊ := by
      exact_mod_cast (h.2.symm ▸ hNx)
    have hbound := hN₀ ⌊x⌋₊ hN h.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h.2] at hbound
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · rw [sub_self, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

/-! ### Exponential polynomial asymptotic `\eqref{exp-sum}` -/

/-- Asymptotic expansion `\eqref{exp-sum}`: if
`u(n) = ∑_{j=1}^r cⱼ / (log n)^j + O(1 / (log n)^(r + 1))`, then there exist computable constants
`c'₁, ..., c'ᵣ` such that
`exp(u(n)) = 1 + ∑_{j=1}^r c'ⱼ / (log n)^j + O(1 / (log n)^(r + 1))`. -/
theorem exp_asymptotic_poly (r : ℕ) (c : ℕ → ℝ) (u : ℕ → ℝ)
    (hu : (fun n : ℕ ↦ u n - ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j) =O[atTop]
      (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1))) :
    ∃ c' : ℕ → ℝ,
      (fun n : ℕ ↦
        Real.exp (u n) -
          (1 + ∑ j ∈ Finset.Icc 1 r, c' j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
        (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
  let p : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 r, Polynomial.C (c j) * Polynomial.X ^ j
  let P : Polynomial ℝ :=
    ∑ i ∈ Finset.range (r + 1), Polynomial.C ((i.factorial : ℝ)⁻¹) * p ^ i
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j
  let e : ℕ → ℝ := fun n ↦ u n - S n
  have hp0 : p.eval 0 = 0 := by
    dsimp only [p]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow hj0, mul_zero]
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, hp0]
    have hrest : ∑ i ∈ Finset.Icc 1 r, (i.factorial : ℝ)⁻¹ * (0 : ℝ) ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by
        have := (Finset.mem_Icc.mp hi).1
        omega
      rw [zero_pow hi0, mul_zero]
    rw [hrest, add_zero]
  have hp_eval : ∀ n : ℕ, p.eval (Real.log (n : ℝ))⁻¹ = S n := fun n ↦ by
    dsimp only [p, S]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      inv_pow, div_eq_mul_inv]
  have hP_eval : ∀ n : ℕ, P.eval (Real.log (n : ℝ))⁻¹ =
      ∑ i ∈ Finset.range (r + 1), (S n) ^ i / (i.factorial : ℝ) := fun n ↦ by
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hp_eval n,
      div_eq_inv_mul]
  let N : ℕ := max P.natDegree r
  have hP_decomp : ∀ n : ℕ, P.eval (Real.log (n : ℝ))⁻¹ -
      (1 + ∑ j ∈ Finset.Icc 1 r, P.coeff j / (Real.log (n : ℝ)) ^ j) =
      ∑ k ∈ Finset.Icc (r + 1) N, P.coeff k / (Real.log (n : ℝ)) ^ k := fun n ↦ by
    have hlt : P.natDegree < N + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    rw [Polynomial.eval_eq_sum_range' hlt]
    have hunion : Finset.range (N + 1) = Finset.range (r + 1) ∪ Finset.Icc (r + 1) N := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      have hrN : r ≤ N := le_max_right _ _
      omega
    have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    have hrange : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_union hdisj, hrange, Finset.sum_insert (by simp), hP0, pow_zero,
      mul_one]
    have hcongr1 : (∑ j ∈ Finset.Icc 1 r, P.coeff j * ((Real.log (n : ℝ))⁻¹) ^ j) =
        ∑ j ∈ Finset.Icc 1 r, P.coeff j / (Real.log (n : ℝ)) ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_mul_inv]
    have hcongr2 : (∑ k ∈ Finset.Icc (r + 1) N, P.coeff k * ((Real.log (n : ℝ))⁻¹) ^ k) =
        ∑ k ∈ Finset.Icc (r + 1) N, P.coeff k / (Real.log (n : ℝ)) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [hcongr1, hcongr2]
    ring
  have hS_inv : S =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
    have hsum : (∑ j ∈ Finset.Icc 1 r, fun n : ℕ ↦ c j * (1 / (Real.log (n : ℝ)) ^ j)) =O[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
      IsBigO.sum fun j hj ↦
        (inv_log_pow_isBigO_inv_log (Finset.mem_Icc.mp hj).1).const_mul_left (c j)
    refine hsum.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only [S]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have he_inv : e =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    hu.trans (inv_log_pow_isBigO_inv_log (by omega : 1 ≤ r + 1))
  have hu_inv : u =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
    have hcomb := hS_inv.add he_inv
    exact hcomb.congr' (Eventually.of_forall fun n ↦ by dsimp only [e]; ring) EventuallyEq.rfl
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := hu_inv.trans_tendsto hinv_tendsto
  have hS_tendsto : Tendsto S atTop (𝓝 0) := hS_inv.trans_tendsto hinv_tendsto
  have hu_le_one : ∀ᶠ n : ℕ in atTop, |u n| ≤ 1 := by
    filter_upwards [hu_tendsto.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hS_le_one : ∀ᶠ n : ℕ in atTop, |S n| ≤ 1 := by
    filter_upwards [hS_tendsto.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn.le
  obtain ⟨Cu, hCu_pos, hCu⟩ := isBigO_iff'.mp hu_inv
  have hpart1 : (fun n : ℕ ↦
      Real.exp (u n) - ∑ i ∈ Finset.range (r + 1), (u n) ^ i / (i.factorial : ℝ)) =O[atTop]
      (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
    refine IsBigO.of_bound (Cu ^ (r + 1) * Real.exp 1 / ((r + 1).factorial : ℝ)) ?_
    filter_upwards [hCu, hu_le_one, eventually_ge_atTop 3] with n hnu hu1 hn3
    have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hn3)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (pow_pos hlog_pos (r + 1)))] at ⊢
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hlog_pos)] at hnu
    have hrem := Real.abs_exp_sub_sum_range_le (u n) r
    have hexp_le : Real.exp |u n| ≤ Real.exp 1 := Real.exp_le_exp.mpr hu1
    have hpow_le : |u n| ^ (r + 1) ≤ (Cu * (1 / Real.log (n : ℝ))) ^ (r + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hnu (r + 1)
    have hpow_eq : (Cu * (1 / Real.log (n : ℝ))) ^ (r + 1) =
        Cu ^ (r + 1) * (1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
      rw [mul_pow, one_div, inv_pow, one_div]
    calc |Real.exp (u n) - ∑ i ∈ Finset.range (r + 1), (u n) ^ i / (i.factorial : ℝ)|
        ≤ |u n| ^ (r + 1) * Real.exp |u n| / ((r + 1).factorial : ℝ) := hrem
      _ ≤ (Cu ^ (r + 1) * (1 / (Real.log (n : ℝ)) ^ (r + 1))) * Real.exp 1 /
            ((r + 1).factorial : ℝ) := by
          gcongr
          exact hpow_le.trans_eq hpow_eq
      _ = (Cu ^ (r + 1) * Real.exp 1 / ((r + 1).factorial : ℝ)) *
            (1 / (Real.log (n : ℝ)) ^ (r + 1)) := by ring
  obtain ⟨Ce, hCe_pos, hCe⟩ := isBigO_iff'.mp hu
  have hpart2 : (fun n : ℕ ↦
      (∑ i ∈ Finset.range (r + 1), (u n) ^ i / (i.factorial : ℝ)) -
        (∑ i ∈ Finset.range (r + 1), (S n) ^ i / (i.factorial : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
    let Csum : ℝ := ∑ i ∈ Finset.range (r + 1), (i : ℝ) / (i.factorial : ℝ)
    refine IsBigO.of_bound (Csum * Ce) ?_
    filter_upwards [hu_le_one, hS_le_one, hCe, eventually_ge_atTop 3] with n hu1 hS1 hne hn3
    have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hn3)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (pow_pos hlog_pos (r + 1)))] at hne ⊢
    have hpow_diff : ∀ i : ℕ, |(u n) ^ i - (S n) ^ i| ≤ (i : ℝ) * |e n| := fun i ↦ by
      rw [← geom_sum₂_mul (u n) (S n) i, abs_mul]
      have hgeom : |∑ k ∈ Finset.range i, (u n) ^ k * (S n) ^ (i - 1 - k)| ≤ (i : ℝ) := by
        calc |∑ k ∈ Finset.range i, (u n) ^ k * (S n) ^ (i - 1 - k)|
            ≤ ∑ k ∈ Finset.range i, |(u n) ^ k * (S n) ^ (i - 1 - k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range i, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_pow, abs_pow]
              simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) hu1)
                (pow_le_one₀ (abs_nonneg _) hS1) (by positivity) zero_le_one
          _ = (i : ℝ) := by simp
      exact mul_le_mul_of_nonneg_right hgeom (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range (r + 1),
            ((u n) ^ i / (i.factorial : ℝ) - (S n) ^ i / (i.factorial : ℝ))|
        ≤ ∑ i ∈ Finset.range (r + 1),
            |(u n) ^ i / (i.factorial : ℝ) - (S n) ^ i / (i.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (r + 1), ((i : ℝ) / (i.factorial : ℝ)) * |e n| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sub_div, abs_div, Nat.abs_cast]
          calc |(u n) ^ i - (S n) ^ i| / (i.factorial : ℝ)
              ≤ ((i : ℝ) * |e n|) / (i.factorial : ℝ) :=
                div_le_div_of_nonneg_right (hpow_diff i) (Nat.cast_nonneg _)
            _ = ((i : ℝ) / (i.factorial : ℝ)) * |e n| := by ring
      _ = Csum * |e n| := (Finset.sum_mul _ _ _).symm
      _ ≤ Csum * (Ce * (1 / (Real.log (n : ℝ)) ^ (r + 1))) := by
          refine mul_le_mul_of_nonneg_left hne ?_
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = (Csum * Ce) * (1 / (Real.log (n : ℝ)) ^ (r + 1)) := by ring
  have hpart3 : (fun n : ℕ ↦
      P.eval (Real.log (n : ℝ))⁻¹ -
        (1 + ∑ j ∈ Finset.Icc 1 r, P.coeff j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
      (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
    let Ctail : ℝ := ∑ k ∈ Finset.Icc (r + 1) N, |P.coeff k|
    refine IsBigO.of_bound Ctail ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hn3)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    rw [hP_decomp n, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (pow_pos hlog_pos (r + 1)))]
    calc |∑ k ∈ Finset.Icc (r + 1) N, P.coeff k / (Real.log (n : ℝ)) ^ k|
        ≤ ∑ k ∈ Finset.Icc (r + 1) N, |P.coeff k / (Real.log (n : ℝ)) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc (r + 1) N, |P.coeff k| * (1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkr : r + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [abs_div, abs_of_pos (pow_pos hlog_pos k), div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact div_le_div_of_nonneg_left zero_le_one (pow_pos hlog_pos (r + 1))
            (pow_le_pow_right₀ hlog1.le hkr)
      _ = Ctail * (1 / (Real.log (n : ℝ)) ^ (r + 1)) := (Finset.sum_mul _ _ _).symm
  refine ⟨fun j ↦ P.coeff j, ?_⟩
  have hcomb := (hpart1.add hpart2).add hpart3
  refine hcomb.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hP_eval n]
  ring

/-! ### Euler-product convergence for `ϱ_f` and Main Theorems -/

/-- Absolute/logarithmic convergence of the prime product defining `constRho f d α` under the
hypotheses of Theorem 1.1. -/
theorem multipliable_rho_factor {f : ArithmeticFunction ℝ} (d α δ : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) (hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k)
    (hE : (fun p : ℕ ↦ f p - α * (p : ℝ) ^ d) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ (d - δ))) :
    Multipliable (fun p : Nat.Primes ↦
      (f (p : ℕ) / (α * ((p : ℕ) : ℝ) ^ d)) ^ ((1 : ℝ) / ((p : ℕ) : ℝ))) := by
  let Q := primeExtend f d α
  have hQpos : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ) := fun p hp ↦ by
    dsimp only [Q]
    rw [primeExtend_prime f d α hp]
    exact hpos p hp.ne_zero
  have hQE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ)) :=
    primeExtend_isBigO d α δ hE
  have hs := summable_constCQ Q d α δ hα hδ hQpos hQE
  refine Real.multipliable_of_summable_log (fun p ↦ ?_) ?_
  · have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hfp : 0 < f (p : ℕ) := hpos _ p.prop.ne_zero
    have hden : 0 < α * ((p : ℕ) : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hp_pos d)
    exact Real.rpow_pos_of_pos (div_pos hfp hden) _
  · refine hs.congr fun p ↦ ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hfp : 0 < f (p : ℕ) := hpos _ p.prop.ne_zero
    have hden : 0 < α * ((p : ℕ) : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hp_pos d)
    dsimp only [Q]
    rw [Real.log_rpow (div_pos hfp hden), primeExtend_prime f d α (p := (p : ℕ)) p.prop]

/-- Identification of the Euler-type constant `ϱ_f = exp(C_Q)` connecting Theorem 1.1 and
Theorem 1.3 whenever `Q(p) = f(p)` for all primes `p`. -/
theorem constRho_eq_exp_constCQ {f : ArithmeticFunction ℝ} (Q : ℝ → ℝ) (d α δ : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) (hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k)
    (hQp : ∀ p : ℕ, p.Prime → Q (p : ℝ) = f p)
    (hE : (fun p : ℕ ↦ f p - α * (p : ℝ) ^ d) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ (d - δ))) :
    constRho f d α = Real.exp (constCQ Q d α) := by
  let Q₀ := primeExtend f d α
  have hQ₀pos : ∀ p : ℕ, p.Prime → 0 < Q₀ (p : ℝ) := fun p hp ↦ by
    dsimp only [Q₀]
    rw [primeExtend_prime f d α hp]
    exact hpos p hp.ne_zero
  have hQ₀E : (fun x : ℝ ↦ Q₀ x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ)) :=
    primeExtend_isBigO d α δ hE
  have hs := summable_constCQ Q₀ d α δ hα hδ hQ₀pos hQ₀E
  have hfactor_pos : ∀ p : Nat.Primes,
      0 < (f (p : ℕ) / (α * ((p : ℕ) : ℝ) ^ d)) ^ ((1 : ℝ) / ((p : ℕ) : ℝ)) := fun p ↦ by
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hfp : 0 < f (p : ℕ) := hpos _ p.prop.ne_zero
    have hden : 0 < α * ((p : ℕ) : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hp_pos d)
    exact Real.rpow_pos_of_pos (div_pos hfp hden) _
  have hs_log : Summable (fun p : Nat.Primes ↦
      Real.log ((f (p : ℕ) / (α * ((p : ℕ) : ℝ) ^ d)) ^ ((1 : ℝ) / ((p : ℕ) : ℝ)))) := by
    refine hs.congr fun p ↦ ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hfp : 0 < f (p : ℕ) := hpos _ p.prop.ne_zero
    have hden : 0 < α * ((p : ℕ) : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hp_pos d)
    dsimp only [Q₀]
    rw [Real.log_rpow (div_pos hfp hden), primeExtend_prime f d α (p := (p : ℕ)) p.prop]
  have hrexp := (Real.rexp_tsum_eq_tprod hfactor_pos hs_log).symm
  rw [constRho_def, hrexp, constCQ_def]
  congr 1
  refine tsum_congr fun p ↦ ?_
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hfp : 0 < f (p : ℕ) := hpos _ p.prop.ne_zero
  have hden : 0 < α * ((p : ℕ) : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hp_pos d)
  rw [Real.log_rpow (div_pos hfp hden), hQp (p : ℕ) p.prop]

/-- **Theorem 1.1**: for a positive strongly multiplicative
arithmetic function `f` satisfying `f(p) = α p^d + O(p^(d - δ))` over primes `p` with `d : ℝ` and
`α, δ > 0`, and any `r : ℕ`, there exist computable constants `c₁, ..., cᵣ` such that
`G_f(n) / (α^M exp(d(γ + E - 1)) ϱ_f n^d (log n)^(log α))`
`= 1 + ∑_{j=1}^r cⱼ / (log n)^j + O(1 / (log n)^(r + 1))`. -/
theorem theorem_strong_mult_geom_mean {f : ArithmeticFunction ℝ}
    (hsm : f.IsStronglyMultiplicative) (hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k)
    (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hE : (fun p : ℕ ↦ f p - α * (p : ℝ) ^ d) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ (d - δ))) (r : ℕ) :
    ∃ c : ℕ → ℝ,
      (fun n : ℕ ↦
        ArithmeticFunction.geomMean f n /
          (α ^ EulerProduct.meisselMertensConstant *
            Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
            constRho f d α * (n : ℝ) ^ d * (Real.log (n : ℝ)) ^ (Real.log α)) -
          (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
        (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
  let Q := primeExtend f d α
  have hQpos : ∀ n : ℕ, n ≠ 0 → 0 < Q (n : ℝ) := fun n hn ↦ primeExtend_pos hpos d hα hn
  have hQE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ)) :=
    primeExtend_isBigO d α δ hE
  obtain ⟨η, hη0, hη⟩ := theorem_sum_Q Q d α δ hα hδ hQpos hQE r
  let u : ℕ → ℝ := fun n ↦
    Real.log (ArithmeticFunction.geomMean f n) -
      (d * Real.log (n : ℝ) + Real.log α * Real.log (Real.log (n : ℝ)) + η 0)
  have hu_err :
      (fun n : ℕ ↦ u n - ∑ j ∈ Finset.Icc 1 r, η j / (Real.log (n : ℝ)) ^ j) =O[atTop]
        (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp hη
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop 3] with n hn h3
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast h3)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    have hsum_eq : (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ))) =
        (n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) := by
      rw [mul_log_geomMean_stronglyMultiplicative hsm hpos hn0]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [Q]
      rw [primeExtend_prime f d α (Nat.prime_of_mem_primesLE hp)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hn_pos (pow_pos hlog_pos (r + 1))), hsum_eq] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (pow_pos hlog_pos (r + 1)))]
    have hdiv : u n - ∑ j ∈ Finset.Icc 1 r, η j / (Real.log (n : ℝ)) ^ j =
        ((n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) -
          (d * (n : ℝ) * Real.log (n : ℝ) +
            Real.log α * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
            η 0 * (n : ℝ) + ∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) /
          (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      refine (eq_div_iff hn_ne).mpr ?_
      dsimp only [u]
      have hcongr : (∑ j ∈ Finset.Icc 1 r, η j / (Real.log (n : ℝ)) ^ j) * (n : ℝ) =
          ∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [sub_mul, hcongr]
      ring
    rw [hdiv, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |(n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) -
            (d * (n : ℝ) * Real.log (n : ℝ) +
              Real.log α * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
              η 0 * (n : ℝ) +
              ∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))|
        ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := hn
      _ = C * (1 / (Real.log (n : ℝ)) ^ (r + 1)) * (n : ℝ) := by ring
  obtain ⟨c, hc⟩ := exp_asymptotic_poly r η u hu_err
  refine ⟨c, ?_⟩
  have hconst_exp : Real.exp (η 0) =
      α ^ EulerProduct.meisselMertensConstant *
        Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
        constRho f d α := by
    rw [hη0, constEta0_def, Real.exp_add, Real.exp_add,
      Real.rpow_def_of_pos hα EulerProduct.meisselMertensConstant,
      mul_comm (Real.log α) EulerProduct.meisselMertensConstant,
      constRho_eq_exp_constCQ Q d α δ hα hδ hpos (fun p hp ↦ primeExtend_prime f d α hp) hE]
  refine hc.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 3] with n h3
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast h3)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hG_pos : 0 < ArithmeticFunction.geomMean f n := ArithmeticFunction.geomMean_pos hpos n
  have hexp_u : Real.exp (u n) =
      ArithmeticFunction.geomMean f n /
        (α ^ EulerProduct.meisselMertensConstant *
          Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
          constRho f d α * (n : ℝ) ^ d * (Real.log (n : ℝ)) ^ (Real.log α)) := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log hG_pos, Real.exp_add, Real.exp_add, hconst_exp,
      Real.rpow_def_of_pos hn_pos d, mul_comm (Real.log (n : ℝ)) d,
      Real.rpow_def_of_pos hlog_pos (Real.log α),
      mul_comm (Real.log (Real.log (n : ℝ))) (Real.log α)]
    ring
  rw [hexp_u]

/-- Multiplied-out variant of Theorem 1.1:
`G_f(n) - M(n) (1 + ∑_{j=1}^r cⱼ / (log n)^j) = O(M(n) / (log n)^(r + 1))` where
`M(n) = α^M exp(d(γ + E - 1)) ϱ_f n^d (log n)^(log α)`. -/
theorem theorem_strong_mult_geom_mean_mul {f : ArithmeticFunction ℝ}
    (hsm : f.IsStronglyMultiplicative) (hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k)
    (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hE : (fun p : ℕ ↦ f p - α * (p : ℝ) ^ d) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ (d - δ))) (r : ℕ) :
    ∃ c : ℕ → ℝ,
      (fun n : ℕ ↦
        ArithmeticFunction.geomMean f n -
          (α ^ EulerProduct.meisselMertensConstant *
            Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
            constRho f d α * (n : ℝ) ^ d * (Real.log (n : ℝ)) ^ (Real.log α)) *
            (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
        (fun n : ℕ ↦
          (α ^ EulerProduct.meisselMertensConstant *
            Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
            constRho f d α * (n : ℝ) ^ d * (Real.log (n : ℝ)) ^ (Real.log α)) /
            (Real.log (n : ℝ)) ^ (r + 1)) := by
  obtain ⟨c, hc⟩ := theorem_strong_mult_geom_mean hsm hpos d α δ hα hδ hE r
  obtain ⟨C, hC⟩ := isBigO_iff.mp hc
  have hrho_pos : 0 < constRho f d α := by
    rw [constRho_eq_exp_constCQ (primeExtend f d α) d α δ hα hδ hpos
      (fun p hp ↦ primeExtend_prime f d α hp) hE]
    exact Real.exp_pos _
  refine ⟨c, IsBigO.of_bound C ?_⟩
  filter_upwards [hC, eventually_ge_atTop 3] with n hn h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast h3)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  set A : ℝ := α ^ EulerProduct.meisselMertensConstant *
    Real.exp (d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)) *
    constRho f d α * (n : ℝ) ^ d * (Real.log (n : ℝ)) ^ (Real.log α)
  have hA_pos : 0 < A := by
    dsimp only [A]
    refine mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hα _) (Real.exp_pos _))
      hrho_pos) (Real.rpow_pos_of_pos hn_pos d)) (Real.rpow_pos_of_pos hlog_pos _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (pow_pos hlog_pos (r + 1)))] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hA_pos (pow_pos hlog_pos (r + 1)))]
  have hmul : |ArithmeticFunction.geomMean f n -
      A * (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)| =
      A * |ArithmeticFunction.geomMean f n / A -
        (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)| := by
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hsub : ArithmeticFunction.geomMean f n -
        A * (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j) =
        A * (ArithmeticFunction.geomMean f n / A -
          (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)) := by
      field_simp
    rw [hsub, abs_mul, abs_of_pos hA_pos]
  rw [hmul]
  calc A * |ArithmeticFunction.geomMean f n / A -
          (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)|
      ≤ A * (C * (1 / (Real.log (n : ℝ)) ^ (r + 1))) := mul_le_mul_of_nonneg_left hn hA_pos.le
    _ = C * (A / (Real.log (n : ℝ)) ^ (r + 1)) := by ring

/-- **Corollary 1.2**: for the square-free kernel
`κ(n) = ArithmeticFunction.radical n` and any `r : ℕ`, there exist computable constants
`c₁, ..., cᵣ` such that
`G_κ(n) = exp(γ + E - 1) n + ∑_{j=1}^r cⱼ n / (log n)^j + O(n / (log n)^(r + 1))`. -/
theorem corollary_squarefree_kernel_geom_mean (r : ℕ) :
    ∃ c : ℕ → ℝ,
      (fun n : ℕ ↦
        ArithmeticFunction.geomMean (ArithmeticFunction.radical : ArithmeticFunction ℝ) n -
          (Real.exp (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) *
            (n : ℝ) +
            ∑ j ∈ Finset.Icc 1 r, c j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  have hsm : (ArithmeticFunction.radical : ArithmeticFunction ℝ).IsStronglyMultiplicative :=
    ArithmeticFunction.isStronglyMultiplicative_radical.natCast
  have hpos : ∀ k : ℕ, k ≠ 0 → 0 < (ArithmeticFunction.radical : ArithmeticFunction ℝ) k := by
    intro k hk
    rw [ArithmeticFunction.natCoe_apply, Nat.cast_pos]
    exact ArithmeticFunction.radical_pos hk
  have hE : (fun p : ℕ ↦
      (ArithmeticFunction.radical : ArithmeticFunction ℝ) p - 1 * (p : ℝ) ^ (1 : ℝ)) =O[
        atTop ⊓ 𝓟 {p : ℕ | p.Prime}] (fun p : ℕ ↦ (p : ℝ) ^ ((1 : ℝ) - 1)) := by
    refine IsBigO.of_bound 0 (eventually_inf_principal.mpr (Eventually.of_forall fun p hp ↦ ?_))
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.radical_apply_prime hp, Real.rpow_one,
      one_mul, sub_self, norm_zero, zero_mul]
  have hrho : constRho (ArithmeticFunction.radical : ArithmeticFunction ℝ) 1 1 = 1 := by
    rw [constRho_def]
    have hfun : (fun p : Nat.Primes ↦
        ((ArithmeticFunction.radical : ArithmeticFunction ℝ) (p : ℕ) /
          (1 * ((p : ℕ) : ℝ) ^ (1 : ℝ))) ^ ((1 : ℝ) / ((p : ℕ) : ℝ))) = fun _ ↦ 1 := by
      ext p
      have hp_ne : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.radical_apply_prime p.prop,
        Real.rpow_one, one_mul, div_self hp_ne, Real.one_rpow]
    rw [hfun, tprod_one]
  obtain ⟨c₀, hc₀⟩ := theorem_strong_mult_geom_mean_mul hsm hpos 1 1 1 zero_lt_one zero_lt_one hE r
  let K : ℝ := Real.exp (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1)
  refine ⟨fun j ↦ K * c₀ j, ?_⟩
  have hscaled : (fun n : ℕ ↦
      ArithmeticFunction.geomMean (ArithmeticFunction.radical : ArithmeticFunction ℝ) n -
        (K * (n : ℝ) + ∑ j ∈ Finset.Icc 1 r, K * c₀ j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[
        atTop] (fun n : ℕ ↦ K * (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
    refine hc₀.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · dsimp only
      simp only [hrho, Real.one_rpow, one_mul, mul_one, Real.rpow_one, Real.log_one,
        Real.rpow_zero]
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [K]
      ring
    · dsimp only
      simp only [hrho, Real.one_rpow, one_mul, mul_one, Real.rpow_one, Real.log_one,
        Real.rpow_zero]
      rfl
  have hK_o : (fun n : ℕ ↦ K * (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
    have h :=
      (isBigO_refl (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) atTop).const_mul_left K
    refine h.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    ring
  exact hscaled.trans hK_o

/-- Non-vacuity witness for `theorem_strong_mult_geom_mean` using the positive strongly
multiplicative function `f = prodPrimeFactors (fun p ↦ 2 * p^2 + 1)` with `d = 2, α = 2, δ = 2`. -/
theorem nonvacuity_strong_mult_geom_mean (r : ℕ) :
    let f : ArithmeticFunction ℝ :=
      ArithmeticFunction.prodPrimeFactors (fun p : ℕ ↦ 2 * (p : ℝ) ^ 2 + 1)
    f.IsStronglyMultiplicative ∧ (∀ k : ℕ, k ≠ 0 → 0 < f k) ∧
      ((fun p : ℕ ↦ f p - (2 : ℝ) * (p : ℝ) ^ (2 : ℝ)) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
        (fun p : ℕ ↦ (p : ℝ) ^ ((2 : ℝ) - 2))) ∧
      ∃ c : ℕ → ℝ,
        (fun n : ℕ ↦
          ArithmeticFunction.geomMean f n /
            ((2 : ℝ) ^ EulerProduct.meisselMertensConstant *
              Real.exp (2 * (Real.eulerMascheroniConstant +
                EulerProduct.mertensFirstConstant - 1)) *
              constRho f 2 2 * (n : ℝ) ^ (2 : ℝ) * (Real.log (n : ℝ)) ^ (Real.log 2)) -
            (1 + ∑ j ∈ Finset.Icc 1 r, c j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
          (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) := by
  intro f
  have hsm : f.IsStronglyMultiplicative :=
    ArithmeticFunction.isStronglyMultiplicative_prodPrimeFactors _
  have hpos : ∀ k : ℕ, k ≠ 0 → 0 < f k := fun k hk ↦ by
    dsimp only [f]
    rw [ArithmeticFunction.prodPrimeFactors_apply hk]
    exact Finset.prod_pos fun p _ ↦ by positivity
  have hE : (fun p : ℕ ↦ f p - (2 : ℝ) * (p : ℝ) ^ (2 : ℝ)) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ (p : ℝ) ^ ((2 : ℝ) - 2)) := by
    refine IsBigO.of_bound 1 (eventually_inf_principal.mpr (Eventually.of_forall fun p hp ↦ ?_))
    dsimp only [f]
    have hpow : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton, hpow, sub_self, Real.rpow_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos zero_lt_one, mul_one]
    have hsub : 2 * (p : ℝ) ^ 2 + 1 - 2 * (p : ℝ) ^ 2 = 1 := by ring
    rw [hsub, abs_of_pos zero_lt_one]
  exact ⟨hsm, hpos, hE, theorem_strong_mult_geom_mean hsm hpos 2 2 2 zero_lt_two zero_lt_two hE r⟩

/-- Non-vacuity witness for `theorem_sum_Q` on `Q(x) = 3 * x^2 + 1` with `d = 2, α = 3, δ = 2`. -/
theorem nonvacuity_theorem_sum_Q (r : ℕ) :
    let Q : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 1
    (∀ n : ℕ, n ≠ 0 → 0 < Q (n : ℝ)) ∧
      ((fun x : ℝ ↦ Q x - 3 * x ^ (2 : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ ((2 : ℝ) - 2))) ∧
      ∃ η : ℕ → ℝ, η 0 = constEta0 Q 2 3 ∧
        (fun n : ℕ ↦
          (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ))) -
            ((2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
              Real.log 3 * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
              η 0 * (n : ℝ) +
              ∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  intro Q
  have hQpos : ∀ n : ℕ, n ≠ 0 → 0 < Q (n : ℝ) := fun n _ ↦ by dsimp only [Q]; positivity
  have hE : (fun x : ℝ ↦ Q x - 3 * x ^ (2 : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ ((2 : ℝ) - 2)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Q]
    have hpow : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow, sub_self, Real.rpow_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos zero_lt_one, mul_one]
    have hsub : 3 * x ^ 2 + 1 - 3 * x ^ 2 = 1 := by ring
    rw [hsub, abs_of_pos zero_lt_one]
  exact ⟨hQpos, hE, theorem_sum_Q Q 2 3 2 (by norm_num) (by norm_num) hQpos hE r⟩

end Papers.arxiv_2210_04605
