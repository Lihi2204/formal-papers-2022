module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2210_07964.DefiniteIntegrals
public import Papers.arxiv_2210_07964.FrustumSrivastava
public import Papers.arxiv_2210_07964.PoleShift4F3

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Frustum Appell–Srivastava Series Splitting

This module establishes the `p = 0` term-level bridge from the ${}_4F_3$ pole shift to the
Srivastava $F^{(3)}$ summand (`pole_shift_p_zero_srivastava_summand`), extends Newton's half-power
binomial series to the closed interval `|r| ≤ 1`, and proves the termwise and infinite-sum
decomposition of the frustum expansion into Appell's $F_2$ and Srivastava's $F^{(3)}$ on the
closed frustum `c^2 r^2 ≤ b^2 (1 - r^2)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.pole_shift_p_zero_srivastava_summand`: exact identification of the
  `p = 0` regularized ${}_4\tilde{F}_3$ pole shift with the inner `p`-series of the frustum
  Srivastava $F^{(3)}$ triple series.
* `Papers.arxiv_2210_07964.hasSum_ringChoose_one_half_mul_pow_of_abs_le_one` and
  `ringChoose_one_half_eq_ascPochhammer`.
* `Papers.arxiv_2210_07964.frustum_binom_term_split`, `summable_frustum_binom_term`, and
  `appell_add_srivastava_frustum_eval`.

## Source correspondence

* Section `\label{T20.3}`, Eqs. (`13B.120`–`A13.51`, `Frustum.tex:443–520`):
  `hasSum_ringChoose_one_half_mul_pow_of_abs_le_one`, `ringChoose_one_half_eq_ascPochhammer`,
  `pole_shift_p_zero_srivastava_summand`, `frustum_binom_term_split`,
  `summable_frustum_binom_term`, `appell_add_srivastava_frustum_eval`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07964

open Filter Finset Polynomial
open scoped Nat Real Topology

private lemma ascPochhammer_eval_add_nat {K : Type*} [CommSemiring K] (m n : ℕ) (a : K) :
    (ascPochhammer K (m + n)).eval a =
      (ascPochhammer K m).eval a * (ascPochhammer K n).eval (a + m) := by
  have h1 : (X + (m : K[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ K) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

/-! ### 1. Connection Between the `p = 0` Pole Shift and the Frustum `F^{(3)}` Summand -/

private lemma ascPochhammer_nat_add_ne_zero {K : Type*} [Field K] [CharZero K]
    (a n : ℕ) (ha : 0 < a) : (ascPochhammer K n).eval (a : K) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have h0 : ((a + k : ℕ) : K) = 0 := by push_cast; linear_combination hk
  exact Nat.cast_ne_zero.mpr (by omega) h0

private lemma ascPochhammer_eval_three_div_four {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (ascPochhammer K n).eval (3 : K) / (ascPochhammer K n).eval (4 : K) = 3 / (3 + (n : K)) := by
  have h := ascPochhammer_eval_succ (S := K) n (3 : K)
  norm_num at h
  have h4 : (ascPochhammer K n).eval (4 : K) ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := K) 4 n (by omega)
  have hn : (3 + (n : K)) ≠ 0 := by
    have h0 : ((3 + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add] using h0
  rw [div_eq_div_iff h4 hn]
  linear_combination -h

private lemma ascPochhammer_eval_three_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (ascPochhammer K n).eval (3 : K) =
      3 / (3 + (n : K)) * (ascPochhammer K n).eval (4 : K) := by
  have h := ascPochhammer_eval_three_div_four (K := K) n
  have h4 : (ascPochhammer K n).eval (4 : K) ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := K) 4 n (by omega)
  rw [← h, div_mul_cancel₀ _ h4]

private lemma ascPochhammer_eval_two_eq {K : Type*} [CommSemiring K] (m : ℕ) :
    (ascPochhammer K m).eval (2 : K) = (1 + (m : K)) * (m ! : K) := by
  have h := ascPochhammer_eval_succ (S := K) m (1 : K)
  norm_num at h
  rw [h, mul_comm]

private lemma srivastavaF3Term_frustum_p_factor {K : Type*} [Field K] [CharZero K]
    (x y z : K) (m n p : ℕ) :
    Hypergeometric.srivastavaF3Term (![] : Fin 0 → K) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (m, n, p) =
      ((1 + (m : K)) * (ascPochhammer K m).eval (1 / 2) / (ascPochhammer K m).eval 1 * x ^ m) *
        (3 / (3 + (n : K)) * y ^ n) *
        Hypergeometric.generalizedCoeff ![1 / 2, 2 + (m : K), 2 + (n : K), 3 + (n : K)]
          ![2, 4 + (n : K), 2] z p := by
  have hprod4 (f0 f1 f2 f3 : K) :
      (∏ j : Fin 4, (ascPochhammer K p).eval (![f0, f1, f2, f3] j)) =
        (ascPochhammer K p).eval f0 * (ascPochhammer K p).eval f1 *
          (ascPochhammer K p).eval f2 * (ascPochhammer K p).eval f3 := by
    rw [Fin.prod_univ_four]; rfl
  have hprod3 (f0 f1 f2 : K) :
      (∏ j : Fin 3, (ascPochhammer K p).eval (![f0, f1, f2] j)) =
        (ascPochhammer K p).eval f0 * (ascPochhammer K p).eval f1 *
          (ascPochhammer K p).eval f2 := by
    rw [Fin.prod_univ_three]; rfl
  rw [Hypergeometric.srivastavaF3Term_def, Hypergeometric.srivastavaLambda_def,
    Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  rw [hprod4, hprod3, ascPochhammer_eval_add_nat n p 2, ascPochhammer_eval_add_nat n p 3,
    ascPochhammer_eval_add_nat m p 2, ascPochhammer_eval_add_nat n p 4,
    ascPochhammer_eval_three_eq (K := K) n, ascPochhammer_eval_two_eq (K := K) m,
    ascPochhammer_eval_one K n]
  have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp_ne : (p ! : K) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have h1m_ne : (ascPochhammer K m).eval 1 ≠ 0 := by
    rw [ascPochhammer_eval_one]; exact hm_ne
  have h2n_ne : (ascPochhammer K n).eval 2 ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := K) 2 n (by omega)
  have h4n_ne : (ascPochhammer K n).eval 4 ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := K) 4 n (by omega)
  have h3n_ne : (3 + (n : K)) ≠ 0 := by
    have h0 : ((3 + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add] using h0
  have h2p_ne : (ascPochhammer K p).eval 2 ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := K) 2 p (by omega)
  have h4np_ne : (ascPochhammer K p).eval (4 + (n : K)) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_nat_add_ne_zero (K := K) (4 + n) p (by omega)
  have halg : ∀ (P2n P4n P1m P12m P12p P2p P2np P3np P2mp P4np : K),
      P1m ≠ 0 → P2n ≠ 0 → P4n ≠ 0 → P2p ≠ 0 → P4np ≠ 0 →
      (P2n * P2np * (3 / (3 + (n : K)) * P4n * P3np) * ((1 + (m : K)) * (m ! : K) * P2mp) *
          P12m * (n ! : K) * P12p /
        (P4n * P4np * P1m * P2n * (P2p * P2p))) *
        (x ^ m / (m ! : K)) * (y ^ n / (n ! : K)) * (z ^ p / (p ! : K)) =
      ((1 + (m : K)) * P12m / P1m * x ^ m) * (3 / (3 + (n : K)) * y ^ n) *
        ((P12p * P2mp * P2np * P3np * z ^ p) / ((p ! : K) * (P2p * P4np * P2p))) := by
    intro P2n P4n P1m P12m P12p P2p P2np P3np P2mp P4np hP1m hP2n hP4n hP2p hP4np
    field_simp [hm_ne, hn_ne, hp_ne, h3n_ne, hP1m, hP2n, hP4n, hP2p, hP4np]
  exact halg _ _ _ _ _ _ _ _ _ _ h1m_ne h2n_ne h4n_ne h2p_ne h4np_ne

/-- Exact term-level connection between the `p = 0` pole-shifted inner ${}_4F_3$ expression
`poleRegularized4F3 (-1 / 2) (1 + m) (1 + n) (2 + n) 1 (3 + n) 0 z` of Eq. (`A13.51`) and the
`p`-slice sum of the frustum Srivastava $F^{(3)}$ series at `(x, y, z)` (`Frustum.tex:510–520`). -/
theorem pole_shift_p_zero_srivastava_summand (m n : ℕ) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((ascPochhammer ℂ m).eval (1 / 2 : ℂ) / (ascPochhammer ℂ m).eval 1 * x ^ m * y ^ n) *
        (Complex.Gamma (1 + (n : ℂ)) / Complex.Gamma (3 + (n : ℂ))) *
        poleRegularized4F3 (-1 / 2) (1 + (m : ℂ)) (1 + (n : ℂ)) (2 + (n : ℂ))
          1 (3 + (n : ℂ)) 0 z =
      (-z / 6) * ∑' p : ℕ, Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℂ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (m, n, p) := by
  have hps := theorem_1_1 (-1 / 2 : ℂ) (1 + (m : ℂ)) (1 + (n : ℂ)) (2 + (n : ℂ))
    1 (3 + (n : ℂ)) 0 hz
  simp only [Nat.cast_zero, zero_add, add_zero, ascPochhammer_one, eval_X, pow_one,
    Nat.factorial_one, Nat.cast_one, mul_one, one_mul] at hps
  have hshift : Hypergeometric.generalized
      ![(-1 / 2 : ℂ) + 1, 1 + (m : ℂ) + 1, 1 + (n : ℂ) + 1, 2 + (n : ℂ) + 1]
      ![(1 : ℂ) + 1, 3 + (n : ℂ) + 1, 2] z =
      Hypergeometric.generalized ![1 / 2, 2 + (m : ℂ), 2 + (n : ℂ), 3 + (n : ℂ)]
        ![2, 4 + (n : ℂ), 2] z := by
    congr 1
    · funext i; fin_cases i <;> simp <;> ring
    · funext j; fin_cases j <;> simp <;> ring
  rw [hshift] at hps
  have hG1 : Complex.Gamma (1 + (n : ℂ)) = (n ! : ℂ) := by
    rw [add_comm, Complex.Gamma_nat_eq_factorial]
  have hG3 : Complex.Gamma (3 + (n : ℂ)) = ((n + 2)! : ℂ) := by
    rw [show (3 : ℂ) + (n : ℂ) = ((n + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hfac2 : ((n + 2)! : ℂ) = (1 + (n : ℂ)) * (2 + (n : ℂ)) * (n ! : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hG_ratio : Complex.Gamma (1 + (n : ℂ)) / Complex.Gamma (3 + (n : ℂ)) =
      1 / ((1 + (n : ℂ)) * (2 + (n : ℂ))) := by
    rw [hG1, hG3, hfac2]
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h1n_ne : (1 + (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 1 + n ≠ 0)
    have h2n_ne : (2 + (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 2 + n ≠ 0)
    field_simp [hn_ne, h1n_ne, h2n_ne]
  have hsriv : ∑' p : ℕ, Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℂ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (m, n, p) =
      ((1 + (m : ℂ)) * (ascPochhammer ℂ m).eval (1 / 2) / (ascPochhammer ℂ m).eval 1 * x ^ m) *
        (3 / (3 + (n : ℂ)) * y ^ n) *
        Hypergeometric.generalized ![1 / 2, 2 + (m : ℂ), 2 + (n : ℂ), 3 + (n : ℂ)]
          ![2, 4 + (n : ℂ), 2] z := by
    simp_rw [srivastavaF3Term_frustum_p_factor]
    rw [Hypergeometric.generalized_def, tsum_mul_left]
  rw [hps, hG_ratio, hsriv]
  have h1n_ne : (1 + (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 1 + n ≠ 0)
  have h2n_ne : (2 + (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 2 + n ≠ 0)
  have h3n_ne : (3 + (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 3 + n ≠ 0)
  have h1m_ne : (ascPochhammer ℂ m).eval 1 ≠ 0 := by
    rw [ascPochhammer_eval_one]
    exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [h1n_ne, h2n_ne, h3n_ne, h1m_ne]
  ring

/-! ### 3. Half-Power Binomial Series on `|r| ≤ 1` and Pochhammer Identity -/

/-- Newton's half-power binomial series extends by uniform majorization to the closed interval
`|r| ≤ 1`. -/
theorem hasSum_ringChoose_one_half_mul_pow_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) :
    HasSum (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) m * r ^ m) (Real.sqrt (1 + r)) := by
  let g : ℝ → ℝ := fun x ↦ ∑' m : ℕ, Ring.choose (1 / 2 : ℝ) m * x ^ m
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun m ↦ by fun_prop) Real.summable_abs_ringChoose_one_half ?_
    intro m x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hax : |x| ≤ 1 := abs_le.mpr hx
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hax)
  have hsqrt_cont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (1 + x)) (Set.Icc (-1 : ℝ) 1) := by
    fun_prop
  have heq_open : Set.EqOn g (fun x : ℝ ↦ Real.sqrt (1 + x)) (Set.Ioo (-1 : ℝ) 1) := by
    intro x hx
    exact (Real.hasSum_ringChoose_one_half_mul_pow (abs_lt.mpr hx)).tsum_eq
  have heq_closed : Set.EqOn g (fun x : ℝ ↦ Real.sqrt (1 + x)) (Set.Icc (-1 : ℝ) 1) :=
    heq_open.of_subset_closure hg_cont hsqrt_cont Set.Ioo_subset_Icc_self
      (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset
  have hsum : Summable (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) m * r ^ m) := by
    refine Summable.of_norm_bounded Real.summable_abs_ringChoose_one_half fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg r) hr)
  have hval : g r = Real.sqrt (1 + r) := heq_closed (abs_le.mp hr)
  rw [← hval]
  exact hsum.hasSum

private lemma choose_real_succ (a : ℝ) (k : ℕ) :
    Ring.choose a (k + 1) = (a - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose a k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul, smeval_sub,
    smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast
  simp only [smul_eq_mul]
  field_simp

/-- Rising-Pochhammer expression for the half-integer binomial coefficient
`Ring.choose (1 / 2 : ℝ) k`. -/
theorem ringChoose_one_half_eq_ascPochhammer (k : ℕ) :
    Ring.choose (1 / 2 : ℝ) k =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-1 / 2 : ℝ) / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_real_succ, ih, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    push_cast
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne]
    ring

/-! ### 4. Frustum Appell `F₂` and Srivastava `F^{(3)}` Reduction -/

private lemma summable_norm_ordinaryHypergeometric_term {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂)
    {z : 𝕂} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * z ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c
  have hmem : z ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries 𝕂 a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma hasSum_ordinaryHypergeometric_real (a b c : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  have hz' : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz')
  simpa only [ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq', smul_eq_mul] using
    (ordinaryHypergeometricSeries ℝ a b c).hasSum hmem

private lemma ordinaryHypergeometric_symm_real (a b c x : ℝ) :
    ordinaryHypergeometric a b c x = ordinaryHypergeometric b a c x := by
  simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

private lemma ordinaryHypergeometric_zero_first_real (b c x : ℝ) :
    ordinaryHypergeometric (0 : ℝ) b c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

private lemma ascPochhammer_one_half_succ (p : ℕ) :
    (ascPochhammer ℝ (p + 1)).eval (-1 / 2 : ℝ) =
      (-1 / 2 : ℝ) * (ascPochhammer ℝ p).eval (1 / 2 : ℝ) := by
  have h := ascPochhammer_eval_succ (S := ℝ) p (-1 / 2 : ℝ)
  rw [ascPochhammer_succ_eval]
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hhalf] at h
  linarith

private lemma ascPochhammer_succ_shift (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  rw [show n + 1 = 1 + n by omega, ascPochhammer_eval_add_nat]
  simp

private lemma srivastavaF3Term_frustum_mn_factor (x y z : ℝ) (m n p : ℕ) :
    Hypergeometric.srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (m, n, p) =
      (3 / (3 + (p : ℝ)) * ((ascPochhammer ℝ p).eval (1 / 2) / (p ! : ℝ)) * z ^ p) *
        (ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2) 1 m * x ^ m) *
        ((ascPochhammer ℝ n).eval (2 + (p : ℝ)) * (ascPochhammer ℝ n).eval (3 + (p : ℝ)) /
          ((ascPochhammer ℝ n).eval (4 + (p : ℝ)) * ((n + 1)! : ℝ)) * y ^ n) := by
  rw [Hypergeometric.srivastavaF3Term_def, Hypergeometric.srivastavaLambda_def,
    ordinaryHypergeometricCoefficient]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
  have hfac_n1 : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2p_eq : (2 : ℝ) + (p : ℝ) = ((1 : ℝ) + (p + 1 : ℕ)) := by push_cast; ring
  rw [add_comm n p, ascPochhammer_eval_add_nat p n 2, ascPochhammer_eval_add_nat p n 3,
    ascPochhammer_eval_add_nat p n 4, add_comm m p, ascPochhammer_eval_add_nat p m 2,
    ascPochhammer_eval_three_eq (K := ℝ) p, ascPochhammer_eval_two_eq (K := ℝ) n,
    ascPochhammer_eval_one ℝ n, ascPochhammer_eval_one ℝ m, hfac_n1, h2p_eq]
  have h4p_ne : (ascPochhammer ℝ p).eval 4 ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := ℝ) 4 p (by omega)
  have h3p_ne : (3 + (p : ℝ)) ≠ 0 := by positivity
  have h2p_ne : (ascPochhammer ℝ p).eval 2 ≠ 0 := by
    simpa using ascPochhammer_nat_add_ne_zero (K := ℝ) 2 p (by omega)
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have h1n_ne : (1 + (n : ℝ)) ≠ 0 := by positivity
  have h4pn_ne : (ascPochhammer ℝ n).eval (4 + (p : ℝ)) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_nat_add_ne_zero (K := ℝ) (4 + p) n (by omega)
  have halg : ∀ (P2p P4p P12m P12p P2pn P3pn P4pn P2pm : ℝ),
      P2p ≠ 0 → P4p ≠ 0 → P4pn ≠ 0 →
      (P2p * P2pn * (3 / (3 + (p : ℝ)) * P4p * P3pn) * (P2p * P2pm) * P12m * (n ! : ℝ) * P12p /
        (P4p * P4pn * (m ! : ℝ) * ((1 + (n : ℝ)) * (n ! : ℝ)) * (P2p * P2p))) *
        (x ^ m / (m ! : ℝ)) * (y ^ n / (n ! : ℝ)) * (z ^ p / (p ! : ℝ)) =
      (3 / (3 + (p : ℝ)) * (P12p / (p ! : ℝ)) * z ^ p) *
        (((m ! : ℝ))⁻¹ * P2pm * P12m * ((m ! : ℝ))⁻¹ * x ^ m) *
        (P2pn * P3pn / (P4pn * (((n : ℝ) + 1) * (n ! : ℝ))) * y ^ n) := by
    intro P2p P4p P12m P12p P2pn P3pn P4pn P2pm hP2p hP4p hP4pn
    field_simp [h3p_ne, hm_ne, hn_ne, hp_ne, h1n_ne, hP2p, hP4p, hP4pn]
    ring
  exact halg _ _ _ _ _ _ _ _ h2p_ne h4p_ne h4pn_ne

private lemma frustum_y_tail_term_eq (p n : ℕ) (y : ℝ) :
    ordinaryHypergeometricCoefficient ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
        (2 + ((p + 1 : ℕ) : ℝ)) (n + 1) * y ^ (n + 1) =
      (((p : ℝ) + 1) * ((p : ℝ) + 2) / ((p : ℝ) + 3) * y) *
        ((ascPochhammer ℝ n).eval (2 + (p : ℝ)) * (ascPochhammer ℝ n).eval (3 + (p : ℝ)) /
          ((ascPochhammer ℝ n).eval (4 + (p : ℝ)) * ((n + 1)! : ℝ)) * y ^ n) := by
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_succ_shift, ascPochhammer_succ_shift,
    ascPochhammer_succ_shift, pow_succ']
  have h1 : (((p + 1 : ℕ) : ℝ) + 1) = 2 + (p : ℝ) := by push_cast; ring
  have h2 : (1 + ((p + 1 : ℕ) : ℝ) + 1) = 3 + (p : ℝ) := by push_cast; ring
  have h3 : (2 + ((p + 1 : ℕ) : ℝ) + 1) = 4 + (p : ℝ) := by push_cast; ring
  have h4 : (1 + ((p + 1 : ℕ) : ℝ)) = (p : ℝ) + 2 := by push_cast; ring
  have h5 : (2 + ((p + 1 : ℕ) : ℝ)) = (p : ℝ) + 3 := by push_cast; ring
  have h6 : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6]
  have hn1_ne : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp3_ne : (p : ℝ) + 3 ≠ 0 := by positivity
  have h4pn_ne : (ascPochhammer ℝ n).eval (4 + (p : ℝ)) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_nat_add_ne_zero (K := ℝ) (4 + p) n (by omega)
  field_simp [hn1_ne, hp3_ne, h4pn_ne]

private lemma frustum_p_prefactor_eq (a b c r : ℝ) (ha : 0 < a) (p : ℕ) :
    (b ^ 2 * r ^ 2 * Real.pi *
        ((ascPochhammer ℝ (p + 1)).eval 1 * (ascPochhammer ℝ (p + 1)).eval (-1 / 2) /
          ((ascPochhammer ℝ (p + 1)).eval 2 * ((p + 1)! : ℝ)) *
          (-c ^ 2 * r ^ 2 / a ^ 2) ^ (p + 1))) *
        (((p : ℝ) + 1) * ((p : ℝ) + 2) / ((p : ℝ) + 3) * r ^ 2) =
      (b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2)) *
        (3 / (3 + (p : ℝ)) * ((ascPochhammer ℝ p).eval (1 / 2) / (p ! : ℝ)) *
          (-c ^ 2 * r ^ 2 / a ^ 2) ^ p) := by
  have hpow : (-c ^ 2 * r ^ 2 / a ^ 2) ^ (p + 1) =
      (-c ^ 2 * r ^ 2 / a ^ 2) ^ p * (-c ^ 2 * r ^ 2 / a ^ 2) := pow_succ _ _
  have hfac_p1 : ((p + 1)! : ℝ) = ((p : ℝ) + 1) * (p ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1p2 : (1 + ((p + 1 : ℕ) : ℝ)) = (p : ℝ) + 2 := by push_cast; ring
  have h3p : (3 + (p : ℝ)) = (p : ℝ) + 3 := by ring
  rw [ascPochhammer_one_half_succ p, ascPochhammer_eval_one ℝ (p + 1),
    ascPochhammer_eval_two_eq (p + 1), hpow, hfac_p1, h1p2, h3p]
  have ha_ne : a ≠ 0 := ha.ne'
  have hp_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hp1_ne : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hp2_ne : ((p : ℝ) + 2) ≠ 0 := by positivity
  have hp3_ne : ((p : ℝ) + 3) ≠ 0 := by positivity
  have halg : ∀ (P12 zp : ℝ),
      (b ^ 2 * r ^ 2 * Real.pi *
          (((p : ℝ) + 1) * (p ! : ℝ) * (-1 / 2 * P12) /
            (((p : ℝ) + 2) * (((p : ℝ) + 1) * (p ! : ℝ)) * (((p : ℝ) + 1) * (p ! : ℝ))) *
            (zp * (-c ^ 2 * r ^ 2 / a ^ 2)))) *
          (((p : ℝ) + 1) * ((p : ℝ) + 2) / ((p : ℝ) + 3) * r ^ 2) =
        (b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2)) *
          (3 / ((p : ℝ) + 3) * (P12 / (p ! : ℝ)) * zp) := by
    intro P12 zp
    field_simp [ha_ne, hp_ne, hp1_ne, hp2_ne, hp3_ne]
    ring
  exact halg _ _

private lemma frustum_srivastavaF3Term_slice_eq (a b c r : ℝ) (ha : 0 < a) (m n p : ℕ) :
    b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
        Hypergeometric.srivastavaF3Term (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
          ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
          (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) (m, n, p) =
      (b ^ 2 * r ^ 2 * Real.pi *
        ((ascPochhammer ℝ (p + 1)).eval 1 * (ascPochhammer ℝ (p + 1)).eval (-1 / 2) /
          ((ascPochhammer ℝ (p + 1)).eval 2 * ((p + 1)! : ℝ)) *
          (-c ^ 2 * r ^ 2 / a ^ 2) ^ (p + 1))) *
      (ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2) 1 m *
        (1 - b ^ 2 / a ^ 2) ^ m) *
      (ordinaryHypergeometricCoefficient ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
        (2 + ((p + 1 : ℕ) : ℝ)) (n + 1) * (r ^ 2) ^ (n + 1)) := by
  rw [srivastavaF3Term_frustum_mn_factor, frustum_y_tail_term_eq]
  have hp := frustum_p_prefactor_eq a b c r ha p
  calc
    (b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2)) *
        (3 / (3 + (p : ℝ)) * ((ascPochhammer ℝ p).eval (1 / 2) / (p ! : ℝ)) *
          (-c ^ 2 * r ^ 2 / a ^ 2) ^ p *
          (ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2) 1 m *
            (1 - b ^ 2 / a ^ 2) ^ m) *
          ((ascPochhammer ℝ n).eval (2 + (p : ℝ)) * (ascPochhammer ℝ n).eval (3 + (p : ℝ)) /
            ((ascPochhammer ℝ n).eval (4 + (p : ℝ)) * ((n + 1)! : ℝ)) * (r ^ 2) ^ n)) =
        ((b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2)) *
          (3 / (3 + (p : ℝ)) * ((ascPochhammer ℝ p).eval (1 / 2) / (p ! : ℝ)) *
            (-c ^ 2 * r ^ 2 / a ^ 2) ^ p)) *
          (ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2) 1 m *
            (1 - b ^ 2 / a ^ 2) ^ m) *
          ((ascPochhammer ℝ n).eval (2 + (p : ℝ)) * (ascPochhammer ℝ n).eval (3 + (p : ℝ)) /
            ((ascPochhammer ℝ n).eval (4 + (p : ℝ)) * ((n + 1)! : ℝ)) * (r ^ 2) ^ n) := by ring
    _ = ((b ^ 2 * r ^ 2 * Real.pi *
          ((ascPochhammer ℝ (p + 1)).eval 1 * (ascPochhammer ℝ (p + 1)).eval (-1 / 2) /
            ((ascPochhammer ℝ (p + 1)).eval 2 * ((p + 1)! : ℝ)) *
            (-c ^ 2 * r ^ 2 / a ^ 2) ^ (p + 1))) *
          (((p : ℝ) + 1) * ((p : ℝ) + 2) / ((p : ℝ) + 3) * r ^ 2)) *
          (ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2) 1 m *
            (1 - b ^ 2 / a ^ 2) ^ m) *
          ((ascPochhammer ℝ n).eval (2 + (p : ℝ)) * (ascPochhammer ℝ n).eval (3 + (p : ℝ)) /
            ((ascPochhammer ℝ n).eval (4 + (p : ℝ)) * ((n + 1)! : ℝ)) * (r ^ 2) ^ n) := by
          rw [← hp]
    _ = _ := by ring

/-- Exact term-level splitting of the $k$-th binomial contribution to the frustum surface area
integral into the $k$-th outer Appell $F_2$ term plus the $(k - 1)$-th $p$-slice of the
Srivastava $F^{(3)}$ triple series (with zero Srivastava contribution at $k = 0$,
`Frustum.tex:475–520`). -/
theorem frustum_binom_term_split (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (a * b) * Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
          ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) (r ^ 2))) =
      b ^ 2 * r ^ 2 * Real.pi *
          (((ascPochhammer ℝ k).eval (1 : ℝ) * (ascPochhammer ℝ k).eval (-1 / 2 : ℝ) /
            ((ascPochhammer ℝ k).eval (2 : ℝ) * (k ! : ℝ)) * (-c ^ 2 * r ^ 2 / a ^ 2) ^ k) *
            ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 (1 - b ^ 2 / a ^ 2)) +
        match k with
        | 0 => 0
        | p + 1 =>
          b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
            ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
              (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
              ![] ![] ![4] ![] ![1] ![2] ![2, 2]
              (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) (mn.1, mn.2, p) := by
  let x : ℝ := 1 - b ^ 2 / a ^ 2
  let y : ℝ := r ^ 2
  let z : ℝ := -c ^ 2 * r ^ 2 / a ^ 2
  have hx_bounds := theorem_2_1_arg_bounds hb hba
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx_bounds.1], hx_bounds.2⟩
  have hy_pos : 0 < y := sq_pos_of_pos hr0
  have hy_lt : y < 1 := sq_lt_one_iff₀ hr0.le |>.mpr hr1
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy_lt⟩
  have hpre : (a * b) * Ring.choose (1 / 2 : ℝ) k * (2 * Real.pi * b / a ^ (1 + 2 * k)) *
      (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))))) =
      b ^ 2 * r ^ 2 * Real.pi *
        ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
          ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) := by
    rw [ringChoose_one_half_eq_ascPochhammer, ascPochhammer_eval_one, ascPochhammer_eval_two_eq]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : (1 + (k : ℝ)) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ha.ne'
    have hpow_a : a ^ (1 + 2 * k) = a * (a ^ 2) ^ k := by rw [pow_add, pow_one, pow_mul]
    have hpow_r : r ^ (2 + 2 * k) = r ^ 2 * (r ^ 2) ^ k := by rw [pow_add, pow_mul]
    have hpow_c : c ^ (2 * k) = (c ^ 2) ^ k := by rw [pow_mul]
    have hpow_z : z ^ k = (-1 : ℝ) ^ k * (c ^ 2) ^ k * (r ^ 2) ^ k / (a ^ 2) ^ k := by
      dsimp only [z]
      rw [show (-c ^ 2 * r ^ 2 / a ^ 2 : ℝ) = ((-1 : ℝ) * c ^ 2 * r ^ 2) / a ^ 2 by ring,
        div_pow, mul_pow, mul_pow]
    rw [hpow_a, hpow_r, hpow_c, hpow_z]
    field_simp [ha_ne, hk_ne, hk1_ne]
  have hsymm : ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 x =
      ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x :=
    ordinaryHypergeometric_symm_real (1 / 2) (1 + (k : ℝ)) 1 x
  have hgroup : (a * b) * Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 x) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
          ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) y)) =
      (b ^ 2 * r ^ 2 * Real.pi *
        ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
          ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k)) *
        ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x *
        ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) y := by
    rw [← hpre, ← hsymm]
    ring
  rw [hgroup]
  cases k with
  | zero =>
    dsimp only
    rw [Nat.cast_zero, ordinaryHypergeometric_zero_first_real, mul_one]
    dsimp only [x, z]
    ring
  | succ p =>
    let P : ℝ := b ^ 2 * r ^ 2 * Real.pi *
      ((ascPochhammer ℝ (p + 1)).eval 1 * (ascPochhammer ℝ (p + 1)).eval (-1 / 2) /
        ((ascPochhammer ℝ (p + 1)).eval 2 * ((p + 1)! : ℝ)) * z ^ (p + 1))
    let F₁ : ℝ := ordinaryHypergeometric ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2 : ℝ) 1 x
    let u : ℕ → ℝ := fun m ↦
      ordinaryHypergeometricCoefficient ((1 : ℝ) + (p + 1 : ℕ)) (1 / 2 : ℝ) 1 m * x ^ m
    let v_full : ℕ → ℝ := fun n ↦
      ordinaryHypergeometricCoefficient ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
        (2 + ((p + 1 : ℕ) : ℝ)) n * y ^ n
    have hu_sum : HasSum u F₁ := hasSum_ordinaryHypergeometric_real _ _ _ hx_abs
    have hv_sum : HasSum v_full
        (ordinaryHypergeometric ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
          (2 + ((p + 1 : ℕ) : ℝ)) y) :=
      hasSum_ordinaryHypergeometric_real _ _ _ hy_abs
    have hv0 : v_full 0 = 1 := by simp [v_full, ordinaryHypergeometricCoefficient]
    have hv_split : ordinaryHypergeometric ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
        (2 + ((p + 1 : ℕ) : ℝ)) y = 1 + ∑' n : ℕ, v_full (n + 1) := by
      rw [← hv_sum.tsum_eq, hv_sum.summable.tsum_eq_zero_add, hv0]
    have hu_norm : Summable (fun m ↦ ‖u m‖) :=
      summable_norm_ordinaryHypergeometric_term _ _ _ (by simpa [Real.norm_eq_abs] using hx_abs)
    have hv_full_norm : Summable (fun n ↦ ‖v_full n‖) :=
      summable_norm_ordinaryHypergeometric_term _ _ _ (by simpa [Real.norm_eq_abs] using hy_abs)
    have hv_tail_norm : Summable (fun n ↦ ‖v_full (n + 1)‖) :=
      (summable_nat_add_iff (f := fun n ↦ ‖v_full n‖) 1).mpr hv_full_norm
    have hprod_sum : F₁ * (∑' n : ℕ, v_full (n + 1)) =
        ∑' mn : ℕ × ℕ, u mn.1 * v_full (mn.2 + 1) := by
      rw [← hu_sum.tsum_eq, tsum_mul_tsum_of_summable_norm hu_norm hv_tail_norm]
    have hslice : P * (F₁ * (∑' n : ℕ, v_full (n + 1))) =
        b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
          ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
            (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
            ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (mn.1, mn.2, p) := by
      rw [hprod_sum, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun mn ↦ ?_
      rw [← mul_assoc]
      exact (frustum_srivastavaF3Term_slice_eq a b c r ha mn.1 mn.2 p).symm
    change P * F₁ * ordinaryHypergeometric ((p + 1 : ℕ) : ℝ) (1 + ((p + 1 : ℕ) : ℝ))
      (2 + ((p + 1 : ℕ) : ℝ)) y = _
    dsimp only [x, y, z] at hslice
    dsimp only
    rw [hv_split, mul_assoc, mul_add, mul_one, ← hslice]
    dsimp only [P, F₁, x, z]
    ring

private lemma frustum_summables (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (hfrust : c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2)) :
    let x : ℝ := 1 - b ^ 2 / a ^ 2
    let y : ℝ := r ^ 2
    let z : ℝ := -c ^ 2 * r ^ 2 / a ^ 2
    (‖x‖ + ‖z‖ < 1) ∧
    Summable (fun k : ℕ ↦ b ^ 2 * r ^ 2 * Real.pi *
      (((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
        ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) *
      ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x)) ∧
    Summable (fun q : ℕ × (ℕ × ℕ) ↦ Hypergeometric.srivastavaF3Term
      (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
      ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (q.2.1, q.2.2, q.1)) := by
  intro x y z
  have hx_bounds := theorem_2_1_arg_bounds hb hba.le
  have hy_nn : 0 ≤ y := sq_nonneg r
  have hy_lt : y < 1 := sq_lt_one_iff₀ hr0.le |>.mpr hr1
  have hz_abs : |z| = c ^ 2 * r ^ 2 / a ^ 2 := by
    dsimp only [z]
    rw [abs_div, abs_of_pos (sq_pos_of_pos ha),
      show -c ^ 2 * r ^ 2 = -(c ^ 2 * r ^ 2) by ring, abs_neg,
      abs_of_pos (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hr0))]
  have hz_bound : |z| ≤ (1 - x) * (1 - y) := by
    have h1x : 1 - x = b ^ 2 / a ^ 2 := by dsimp only [x]; ring
    rw [hz_abs, h1x, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hfrust (sq_pos_of_pos ha).le
  have hxz_norm : ‖x‖ + ‖z‖ < 1 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx_bounds.1]
    have hcr : c ^ 2 * r ^ 2 < b ^ 2 := by
      have h1r2 : 1 - r ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos hr0)
      calc
        c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2) := hfrust
        _ < b ^ 2 * 1 := mul_lt_mul_of_pos_left h1r2 (sq_pos_of_pos hb)
        _ = b ^ 2 := mul_one _
    have hz_lt : |z| < b ^ 2 / a ^ 2 := by
      rw [hz_abs]
      exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos ha)).mpr hcr
    linarith
  have happell_prod : Summable (fun q : ℕ × ℕ ↦
      Hypergeometric.appellF2Term (1 : ℝ) (1 / 2) (-1 / 2) 1 2 x z (q.2, q.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr
      (Hypergeometric.summable_appellF2Term (1 : ℝ) (1 / 2) (-1 / 2) 1 2 hxz_norm)
  have happell_outer : Summable (fun k : ℕ ↦
      ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
        ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) *
      ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x) := by
    refine happell_prod.prod.congr fun k ↦ ?_
    have h2f1 := hasSum_ordinaryHypergeometric_real ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1
      (abs_lt.mpr ⟨by linarith [hx_bounds.1], hx_bounds.2⟩)
    rw [← (h2f1.mul_left ((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
      ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Hypergeometric.appellF2Term_def]
    dsimp only
    rw [add_comm m k, ascPochhammer_eval_add_nat k m 1]
    simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, mul_inv]
    ring
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun q ↦ (q.2.1, q.2.2, q.1)
      invFun := fun q ↦ (q.2.2, (q.1, q.2.1))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsriv_triple : Summable (fun q : ℕ × (ℕ × ℕ) ↦ Hypergeometric.srivastavaF3Term
      (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
      ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (e q)) :=
    e.summable_iff.mpr
      (summable_srivastavaF3Term_frustum hx_bounds.1 hx_bounds.2 hy_nn hy_lt hz_bound)
  exact ⟨hxz_norm, happell_outer.mul_left _, hsriv_triple⟩

/-- Summability of the $k$-indexed binomial series for the frustum integral on the closed
frustum `c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2)` (`0 < b < a`, `0 < c`, `0 < r < 1`). -/
theorem summable_frustum_binom_term (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (hfrust : c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2)) :
    Summable (fun k : ℕ ↦ (a * b) * Ring.choose (1 / 2 : ℝ) k *
      ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
      (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
        ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) (r ^ 2)))) := by
  obtain ⟨_, happell_sum, hsriv_triple⟩ :=
    frustum_summables a b c r ha hb hba hc hr0 hr1 hfrust
  have hsriv_slice : Summable (fun p : ℕ ↦ b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2]
        (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) (mn.1, mn.2, p)) :=
    hsriv_triple.prod.mul_left _
  let s : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | p + 1 => b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2]
        (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) (mn.1, mn.2, p)
  have hs_sum : Summable s := (summable_nat_add_iff (f := s) 1).mp hsriv_slice
  refine (happell_sum.add hs_sum).congr fun k ↦ ?_
  exact (frustum_binom_term_split a b c r ha hb hba.le hr0 hr1 k).symm

/-- Exact evaluation of the infinite frustum binomial sum as a linear combination of Appell's
$F_2$ and Srivastava's $F^{(3)}$ on the closed frustum `c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2)`. -/
theorem appell_add_srivastava_frustum_eval (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) (hfrust : c ^ 2 * r ^ 2 ≤ b ^ 2 * (1 - r ^ 2)) :
    ∑' k : ℕ, (a * b) * Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
          ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) (r ^ 2))) =
      b ^ 2 * r ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
          frustumSrivastavaF3 (1 - b ^ 2 / a ^ 2) (r ^ 2) (-c ^ 2 * r ^ 2 / a ^ 2) := by
  let x : ℝ := 1 - b ^ 2 / a ^ 2
  let y : ℝ := r ^ 2
  let z : ℝ := -c ^ 2 * r ^ 2 / a ^ 2
  obtain ⟨hxz_norm, happell_sum, hsriv_triple⟩ :=
    frustum_summables a b c r ha hb hba hc hr0 hr1 hfrust
  have hsriv_slice : Summable (fun p : ℕ ↦ b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (mn.1, mn.2, p)) :=
    hsriv_triple.prod.mul_left _
  let s : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | p + 1 => b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (mn.1, mn.2, p)
  have hs_sum : Summable s := (summable_nat_add_iff (f := s) 1).mp hsriv_slice
  have hsplit_sum : ∑' k : ℕ, (a * b) * Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 x) *
        (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
          ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) y)) =
      (∑' k : ℕ, b ^ 2 * r ^ 2 * Real.pi *
        (((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
          ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) *
        ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x)) +
      ∑' k : ℕ, s k := by
    rw [← happell_sum.tsum_add hs_sum]
    refine tsum_congr fun k ↦ ?_
    exact frustum_binom_term_split a b c r ha hb hba.le hr0 hr1 k
  have happell_eq : ∑' k : ℕ, b ^ 2 * r ^ 2 * Real.pi *
        (((ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval (-1 / 2) /
          ((ascPochhammer ℝ k).eval 2 * (k ! : ℝ)) * z ^ k) *
        ordinaryHypergeometric ((1 : ℝ) + (k : ℝ)) (1 / 2 : ℝ) 1 x) =
      b ^ 2 * r ^ 2 * Real.pi * Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2 x z := by
    rw [tsum_mul_left, Hypergeometric.appellF2_eq_tsum_ordinaryHypergeometric 1 (1 / 2) (-1 / 2)
      1 2 hxz_norm]
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × ℕ × ℕ :=
    { toFun := fun q ↦ (q.2.1, q.2.2, q.1)
      invFun := fun q ↦ (q.2.2, (q.1, q.2.1))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsriv_e : Summable (fun q : ℕ × (ℕ × ℕ) ↦ Hypergeometric.srivastavaF3Term
      (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
      ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (e q)) := hsriv_triple
  have hsriv_eq : ∑' k : ℕ, s k =
      b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) * frustumSrivastavaF3 x y z := by
    rw [hs_sum.tsum_eq_zero_add]
    change 0 + ∑' p : ℕ, b ^ 2 * c ^ 2 * r ^ 6 * Real.pi / (6 * a ^ 2) *
      ∑' (mn : ℕ × ℕ), Hypergeometric.srivastavaF3Term
        (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1] ![1 / 2]
        ![] ![] ![4] ![] ![1] ![2] ![2, 2] x y z (mn.1, mn.2, p) = _
    rw [zero_add, tsum_mul_left, frustumSrivastavaF3_apply, Hypergeometric.srivastavaF3_def,
      ← e.tsum_eq, hsriv_e.tsum_prod]
    rfl
  rw [hsplit_sum, happell_eq, hsriv_eq]

end Papers.arxiv_2210_07964

end
