module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09371.ChebyshevBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov-Style Univariate Approximator (Theorem )

This module constructs the univariate polynomial approximator with degree, $\ell_1$-weight, and
denominator-clearing bounds (Theorem , Section 3, lines 150–173) of Podolskii
and Proskurin, *Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`),
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2207_09371.exists_univariate_approximator`: Theorem
  (lines 150–156).
-/

public section

namespace Papers.arxiv_2207_09371

open Polynomial Polynomial.Chebyshev Finset

/-! ### Piece 1: The $O(1/t)$-Decaying Chebyshev Ratio $q_1(t)$ -/

/-- The affine argument $u_n(t) = 1 - 2t/n$. -/
private noncomputable def uPoly (n : ℕ) : Polynomial ℝ :=
  1 - Polynomial.C (2 / (n : ℝ)) * Polynomial.X

/-- The polynomial $q_1(t) = \frac{n}{2 m^2} \cdot \frac{1 - T_m(1 - 2t/n)}{t}$ for
$m = \lfloor \sqrt{n} \rfloor$. -/
private noncomputable def q1Poly (n : ℕ) : Polynomial ℝ :=
  let m := Nat.sqrt n
  Polynomial.C ((n : ℝ) / (2 * (m : ℝ) ^ 2)) * (1 - (T ℝ m).comp (uPoly n)).divX

private theorem q1Poly_eval_pos {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 < t) (htn : t ≤ n) :
    let m := Nat.sqrt n
    let α := Real.arcsin (Real.sqrt (t / n))
    (q1Poly n).eval t = (Real.sin (m * α) / (m * Real.sin α)) ^ 2 := by
  intro m α
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hm_r : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have htn0 : 0 ≤ t / n := by positivity
  have htn1 : t / n ≤ 1 := (div_le_one hn_pos).mpr htn
  have hsq_le : Real.sqrt (t / n) ≤ 1 := by
    calc Real.sqrt (t / n) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt htn1
      _ = 1 := Real.sqrt_one
  have hsinα : Real.sin α = Real.sqrt (t / n) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t / n)]) hsq_le
  have hsin2 : Real.sin α ^ 2 = t / n := by
    rw [hsinα, Real.sq_sqrt htn0]
  have hu : (uPoly n).eval t = Real.cos (2 * α) := by
    rw [Real.cos_two_mul', Real.cos_sq']
    simp only [uPoly, eval_sub, eval_one, eval_mul, eval_C, eval_X, hsin2]
    ring
  have hT : (T ℝ m).eval ((uPoly n).eval t) = 1 - 2 * Real.sin (m * α) ^ 2 := by
    rw [hu, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast,
      show (m : ℝ) * (2 * α) = 2 * (m * α) by ring, Real.cos_two_mul', Real.cos_sq']
    ring
  have hcoeff0 : (1 - (T ℝ m).comp (uPoly n)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_sub, eval_one, eval_comp]
    simp [uPoly]
  have hdivX : (1 - (T ℝ m).comp (uPoly n)).divX.eval t * t =
      2 * Real.sin (m * α) ^ 2 := by
    have hmul := congrArg (fun p => p.eval t)
      (Polynomial.divX_mul_X_add (1 - (T ℝ m).comp (uPoly n)))
    rw [hcoeff0, map_zero, add_zero, eval_mul, eval_X, eval_sub, eval_one, eval_comp, hT] at hmul
    linarith
  have hsin_pos : 0 < Real.sin α := by
    rw [hsinα]
    exact Real.sqrt_pos.mpr (div_pos ht0 hn_pos)
  have ht_eq : t = n * Real.sin α ^ 2 := by
    rw [hsin2, mul_div_cancel₀ _ hn_pos.ne']
  dsimp only [q1Poly]
  simp only [eval_mul, eval_C]
  have hdivX' : (1 - (T ℝ m).comp (uPoly n)).divX.eval t =
      2 * Real.sin (m * α) ^ 2 / t := by
    rw [eq_div_iff ht0.ne']
    exact hdivX
  change (n : ℝ) / (2 * (m : ℝ) ^ 2) * (1 - (T ℝ m).comp (uPoly n)).divX.eval t =
    (Real.sin (m * α) / (m * Real.sin α)) ^ 2
  rw [hdivX', ht_eq]
  field_simp [hn_pos.ne', hm_r.ne', hsin_pos.ne']

private theorem q1Poly_bounds_Ioc {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 < t) (htn : t ≤ n) :
    0 ≤ (q1Poly n).eval t ∧ (q1Poly n).eval t ≤ 1 ∧ (q1Poly n).eval t ≤ 4 / t := by
  set m := Nat.sqrt n
  set α := Real.arcsin (Real.sqrt (t / n))
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hm_r : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have htn0 : 0 ≤ t / n := by positivity
  have htn1 : t / n ≤ 1 := (div_le_one hn_pos).mpr htn
  have hsq_le : Real.sqrt (t / n) ≤ 1 :=
    (Real.sqrt_le_sqrt htn1).trans_eq Real.sqrt_one
  have hsinα : Real.sin α = Real.sqrt (t / n) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t / n)]) hsq_le
  have hsin_pos : 0 < Real.sin α := by
    rw [hsinα]
    exact Real.sqrt_pos.mpr (div_pos ht0 hn_pos)
  have heq : (q1Poly n).eval t = (Real.sin (m * α) / (m * Real.sin α)) ^ 2 :=
    q1Poly_eval_pos hn ht0 htn
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]; positivity
  · rw [heq, sq_le_one_iff_abs_le_one, abs_div, abs_mul, abs_of_pos hm_r]
    rw [div_le_one (by positivity)]
    exact abs_sin_nat_mul_le m α
  · rw [heq, div_pow, mul_pow, hsinα, Real.sq_sqrt htn0]
    have hsin_sq : Real.sin (m * α) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
    have hn_le_4m2 : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
      have hlt : n < (m + 1) ^ 2 := by simpa [sq, m] using Nat.lt_succ_sqrt n
      have h1 : m + 1 ≤ 2 * m := by omega
      have h2 : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : n ≤ 4 * m ^ 2 := by nlinarith
      exact_mod_cast h3
    calc Real.sin (m * α) ^ 2 / ((m : ℝ) ^ 2 * (t / n))
        ≤ 1 / ((m : ℝ) ^ 2 * (t / n)) := by gcongr
      _ = (n : ℝ) / ((m : ℝ) ^ 2 * t) := by field_simp [hn_pos.ne']
      _ ≤ (4 * (m : ℝ) ^ 2) / ((m : ℝ) ^ 2 * t) := by gcongr
      _ = 4 / t := by field_simp [hm_r.ne']

private theorem q1Poly_lower_Ioc_one {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (2 / 5 : ℝ) ≤ (q1Poly n).eval t := by
  set m := Nat.sqrt n
  set α := Real.arcsin (Real.sqrt (t / n))
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hm_r : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have htn : t ≤ n := ht1.trans (by exact_mod_cast (by omega : 1 ≤ n))
  have htn0 : 0 ≤ t / n := by positivity
  have htn1 : t / n ≤ 1 := (div_le_one hn_pos).mpr htn
  have hsq_le : Real.sqrt (t / n) ≤ 1 :=
    (Real.sqrt_le_sqrt htn1).trans_eq Real.sqrt_one
  have hsinα : Real.sin α = Real.sqrt (t / n) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t / n)]) hsq_le
  have hα_pos : 0 < α := by
    rw [Real.arcsin_pos]
    exact Real.sqrt_pos.mpr (div_pos ht0 hn_pos)
  have hα_le : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hj1 : 2 / Real.pi * α ≤ Real.sin α := Real.mul_le_sin hα_pos.le hα_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hα_ub : α ≤ Real.pi / 2 * Real.sqrt (t / n) := by
    rw [hsinα] at hj1
    have hmul := mul_le_mul_of_nonneg_left hj1 (by positivity : 0 ≤ Real.pi / 2)
    have hcancel : Real.pi / 2 * (2 / Real.pi * α) = α := by field_simp [hpi_pos.ne']
    linarith
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hnat : m ^ 2 ≤ n := by simpa [sq, m] using Nat.sqrt_le n
    exact_mod_cast hnat
  have hmα_le : (m : ℝ) * α ≤ Real.pi / 2 := by
    have hsqrt_le : Real.sqrt (t / n) ≤ 1 / Real.sqrt n := by
      rw [Real.sqrt_div ht0.le]
      have : Real.sqrt t ≤ 1 := (Real.sqrt_le_sqrt ht1).trans_eq Real.sqrt_one
      gcongr
    calc (m : ℝ) * α
        ≤ (m : ℝ) * (Real.pi / 2 * Real.sqrt (t / n)) :=
          mul_le_mul_of_nonneg_left hα_ub hm_r.le
      _ ≤ Real.sqrt n * (Real.pi / 2 * (1 / Real.sqrt n)) := by
          gcongr
      _ = Real.pi / 2 := by
          have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hsn]
  have hj2 : 2 / Real.pi * (m * α) ≤ Real.sin (m * α) :=
    Real.mul_le_sin (by positivity) hmα_le
  have hsin_lt : Real.sin α ≤ α := (Real.sin_lt hα_pos).le
  have hsin_pos : 0 < Real.sin α := by
    rw [hsinα]
    exact Real.sqrt_pos.mpr (div_pos ht0 hn_pos)
  have hratio : 2 / Real.pi ≤ Real.sin (m * α) / (m * Real.sin α) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 / Real.pi * (m * Real.sin α)
        ≤ 2 / Real.pi * (m * α) := by gcongr
      _ ≤ Real.sin (m * α) := hj2
  have heq : (q1Poly n).eval t = (Real.sin (m * α) / (m * Real.sin α)) ^ 2 :=
    q1Poly_eval_pos hn ht0 htn
  rw [heq]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith
  have h25 : (2 / 5 : ℝ) ≤ (2 / Real.pi) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact h25.trans (pow_le_pow_left₀ (by positivity) hratio 2)

private theorem q1Poly_bounds_Icc_one {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / 5 : ℝ) ≤ (q1Poly n).eval t ∧ (q1Poly n).eval t ≤ 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hcont : Continuous (fun x : ℝ => (q1Poly n).eval x) := (q1Poly n).continuous
    have htend : Filter.Tendsto (fun k : ℕ => (q1Poly n).eval (1 / ((k : ℝ) + 1)))
        Filter.atTop (nhds ((q1Poly n).eval 0)) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hcont.tendsto 0).comp h0
    have hmem : ∀ k : ℕ, (q1Poly n).eval (1 / ((k : ℝ) + 1)) ∈ Set.Icc (2 / 5 : ℝ) 1 := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hk_le1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hk_len : (1 : ℝ) / ((k : ℝ) + 1) ≤ n :=
        hk_le1.trans (by exact_mod_cast (by omega : 1 ≤ n))
      exact ⟨q1Poly_lower_Ioc_one hn hk_pos hk_le1, (q1Poly_bounds_Ioc hn hk_pos hk_len).2.1⟩
    exact isClosed_Icc.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  · have htn : t ≤ n := ht1.trans (by exact_mod_cast (by omega : 1 ≤ n))
    exact ⟨q1Poly_lower_Ioc_one hn ht_pos ht1, (q1Poly_bounds_Ioc hn ht_pos htn).2.1⟩

private theorem q1Poly_deg_weight_clear {n : ℕ} (hn : 3 ≤ n) :
    (q1Poly n).natDegree ≤ Nat.sqrt n ∧
      polyWeight (q1Poly n) ≤ (2 : ℝ) ^ (5 * Nat.sqrt n) ∧
      ClearedBy (2 * Nat.sqrt n ^ 2 * n ^ Nat.sqrt n) (q1Poly n) := by
  set m := Nat.sqrt n
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hn_pos : 0 < n := by omega
  have hu_deg : (uPoly n).natDegree ≤ 1 := by
    unfold uPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hT_deg : ((T ℝ m).comp (uPoly n)).natDegree ≤ m := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left m hu_deg
  have hdeg : (q1Poly n).natDegree ≤ m := by
    dsimp only [q1Poly]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_divX_le.trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hT_deg)
  have hu_wt : polyWeight (uPoly n) ≤ 2 := by
    unfold uPoly
    refine (polyWeight_sub_le _ _).trans ?_
    rw [polyWeight_one, polyWeight_C_mul, polyWeight_X, mul_one,
      abs_of_pos (by positivity : 0 < (2 : ℝ) / n)]
    have : (2 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hT_wt : polyWeight ((T ℝ m).comp (uPoly n)) ≤ (2 : ℝ) ^ (3 * m) := by
    refine (polyWeight_comp_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hmax : max (1 : ℝ) (polyWeight (uPoly n)) ≤ 2 := max_le one_le_two hu_wt
    have hpow : max (1 : ℝ) (polyWeight (uPoly n)) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hmax m
    calc polyWeight (T ℝ m) * max 1 (polyWeight (uPoly n)) ^ m
        ≤ (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m :=
          mul_le_mul (chebyshev_weight_real_le m) hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 * m) := by rw [← pow_add, show 2 * m + m = 3 * m by omega]
  have hcoeff_le : (n : ℝ) / (2 * (m : ℝ) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hlt : n < (m + 1) ^ 2 := by simpa [sq, m] using Nat.lt_succ_sqrt n
    have h1 : m + 1 ≤ 2 * m := by omega
    have h2 : n ≤ 4 * m ^ 2 := by nlinarith
    have h3 : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast h2
    linarith
  have hwt : polyWeight (q1Poly n) ≤ (2 : ℝ) ^ (5 * m) := by
    dsimp only [q1Poly]
    change polyWeight (Polynomial.C ((n : ℝ) / (2 * (m : ℝ) ^ 2)) *
        (1 - (T ℝ m).comp (uPoly n)).divX) ≤ (2 : ℝ) ^ (5 * m)
    rw [polyWeight_C_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / (2 * (m : ℝ) ^ 2))]
    refine (mul_le_mul_of_nonneg_left (polyWeight_divX_le _) (by positivity)).trans ?_
    have hsub : polyWeight (1 - (T ℝ m).comp (uPoly n)) ≤ 1 + (2 : ℝ) ^ (3 * m) := by
      refine (polyWeight_sub_le _ _).trans ?_
      rw [polyWeight_one]; linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * m) := one_le_pow₀ one_le_two
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
      norm_num at this ⊢; exact this
    calc (n : ℝ) / (2 * (m : ℝ) ^ 2) * polyWeight (1 - (T ℝ m).comp (uPoly n))
        ≤ 2 * (1 + (2 : ℝ) ^ (3 * m)) :=
          mul_le_mul hcoeff_le hsub (polyWeight_nonneg _) (by norm_num)
      _ ≤ 4 * (2 : ℝ) ^ (3 * m) := by linarith
      _ ≤ (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (3 * m) := by gcongr
      _ = (2 : ℝ) ^ (5 * m) := by rw [← pow_add, show 2 * m + 3 * m = 5 * m by omega]
  have hu_clear : ClearedBy n (uPoly n) := by
    refine ClearedBy.mk hn_pos (Polynomial.C (n : ℤ) - Polynomial.C 2 * Polynomial.X) ?_
    unfold uPoly
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul,
      mul_div_cancel₀ _ (by positivity)]
    simp
  have hT_clear : ClearedBy (n ^ m) ((T ℝ m).comp (uPoly n)) := by
    have hmap : (T ℤ m).map (Int.castRingHom ℝ) = T ℝ m := map_T (Int.castRingHom ℝ) (m : ℤ)
    have hdegT : (T ℤ m).natDegree = m := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hc := clearedBy_comp_int (T ℤ m) hu_clear
    rwa [hmap, hdegT] at hc
  have h1sub_clear : ClearedBy (n ^ m) (1 - (T ℝ m).comp (uPoly n)) := by
    simpa [one_mul] using clearedBy_sub clearedBy_one hT_clear
  have hdiv_clear : ClearedBy (n ^ m) (1 - (T ℝ m).comp (uPoly n)).divX :=
    clearedBy_divX h1sub_clear
  have hq1_clear : ClearedBy (2 * m ^ 2 * n ^ m) (q1Poly n) := by
    have hsc : (n : ℝ) / (2 * (m : ℝ) ^ 2) = (n : ℝ) / ((2 * m ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    change ClearedBy (2 * m ^ 2 * n ^ m)
      (Polynomial.C ((n : ℝ) / (2 * (m : ℝ) ^ 2)) * (1 - (T ℝ m).comp (uPoly n)).divX)
    rw [hsc]
    exact clearedBy_scale_div (by positivity : 0 < 2 * m ^ 2) hdiv_clear
  exact ⟨hdeg, hwt, hq1_clear⟩

/-! ### Piece 2: Negative-Binomial Inversion Polynomial $p_2(s)$ -/

private noncomputable def p2Int (d' D : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (D + 1),
    Polynomial.C (Nat.choose (i + d') i : ℤ) * (1 - Polynomial.X) ^ i

private noncomputable def p2Real (d' D : ℕ) : Polynomial ℝ :=
  (p2Int d' D).map (Int.castRingHom ℝ)

private theorem p2Real_eval (d' D : ℕ) (s : ℝ) :
    (p2Real d' D).eval s =
      ∑ i ∈ Finset.range (D + 1), (Nat.choose (i + d') i : ℝ) * (1 - s) ^ i := by
  unfold p2Real p2Int
  rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private theorem p2Real_natDegree_le (d' D : ℕ) :
    (p2Real d' D).natDegree ≤ D := by
  unfold p2Real p2Int
  rw [Polynomial.map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1X : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  exact (Nat.mul_le_mul_left i h1X).trans (by omega)

private theorem p2Real_approx_one (d' D : ℕ) {s : ℝ} (hs0 : 2 / 5 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 - s ^ (d' + 1) * (p2Real d' D).eval s ∧
      1 - s ^ (d' + 1) * (p2Real d' D).eval s ≤
        ((D + d' + 2 : ℕ) : ℝ) ^ (d' + 1) * (3 / 5 : ℝ) ^ (D + 1) := by
  have hid := negBinom_sum_eq_binom_tail d' D s
  have hmul : s ^ (d' + 1) * (p2Real d' D).eval s =
      ∑ i ∈ Finset.range (D + 1),
        (Nat.choose (i + d') i : ℝ) * s ^ (d' + 1) * (1 - s) ^ i := by
    rw [p2Real_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul, hid]
  set N := D + d' + 1
  have hbinom : ∑ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j) = 1 := by
    have h := add_pow s (1 - s) N
    rw [add_sub_cancel, one_pow] at h
    conv_rhs => rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsplit : ∑ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j) =
    (∑ j ∈ Finset.range (d' + 1),
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j)) +
    (∑ j ∈ Finset.Icc (d' + 1) N,
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j)) := by
    have hdisj : Disjoint (Finset.range (d' + 1)) (Finset.Icc (d' + 1) N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
      omega
    have hunion : Finset.range (d' + 1) ∪ Finset.Icc (d' + 1) N = Finset.range (N + 1) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hdiff : 1 - ∑ j ∈ Finset.Icc (d' + 1) N,
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j) =
    ∑ j ∈ Finset.range (d' + 1),
      (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j) := by
    linarith
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ 1 - s := by linarith
    positivity
  · have hterm : ∀ j ∈ Finset.range (d' + 1),
        (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j) ≤
          ((D + d' + 2 : ℕ) : ℝ) ^ d' * (3 / 5 : ℝ) ^ (D + 1) := by
      intro j hj
      have hjd : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : (Nat.choose N j : ℝ) ≤ (N : ℝ) ^ j := by
        have hnat : Nat.choose N j ≤ N ^ j := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow N j)
        exact_mod_cast hnat
      have hNj : (N : ℝ) ^ j ≤ ((D + d' + 2 : ℕ) : ℝ) ^ d' := by
        calc (N : ℝ) ^ j ≤ ((D + d' + 2 : ℕ) : ℝ) ^ j :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N ≤ D + d' + 2)) j
          _ ≤ ((D + d' + 2 : ℕ) : ℝ) ^ d' :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ D + d' + 2)) hjd
      have hsj : s ^ j ≤ 1 := pow_le_one₀ (by linarith) hs1
      have h1s : (1 - s) ^ (N - j) ≤ (3 / 5 : ℝ) ^ (D + 1) := by
        have h1s_le : 1 - s ≤ 3 / 5 := by linarith
        calc (1 - s) ^ (N - j) ≤ (3 / 5 : ℝ) ^ (N - j) :=
              pow_le_pow_left₀ (by linarith) h1s_le (N - j)
          _ ≤ (3 / 5 : ℝ) ^ (D + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j)
          ≤ ((D + d' + 2 : ℕ) : ℝ) ^ d' * 1 * (3 / 5 : ℝ) ^ (D + 1) := by
            have h1 : (Nat.choose N j : ℝ) * s ^ j ≤ ((D + d' + 2 : ℕ) : ℝ) ^ d' * 1 :=
              mul_le_mul (hch.trans hNj) hsj (by positivity) (by positivity)
            exact mul_le_mul h1 h1s (by positivity) (by positivity)
        _ = ((D + d' + 2 : ℕ) : ℝ) ^ d' * (3 / 5 : ℝ) ^ (D + 1) := by ring
    calc ∑ j ∈ Finset.range (d' + 1), (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N - j)
        ≤ ∑ _j ∈ Finset.range (d' + 1),
            ((D + d' + 2 : ℕ) : ℝ) ^ d' * (3 / 5 : ℝ) ^ (D + 1) :=
          Finset.sum_le_sum hterm
      _ = ((d' + 1 : ℕ) : ℝ) * (((D + d' + 2 : ℕ) : ℝ) ^ d' * (3 / 5 : ℝ) ^ (D + 1)) := by
          simp
      _ ≤ ((D + d' + 2 : ℕ) : ℝ) * (((D + d' + 2 : ℕ) : ℝ) ^ d' * (3 / 5 : ℝ) ^ (D + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d' + 1 ≤ D + d' + 2))
            (by positivity)
      _ = ((D + d' + 2 : ℕ) : ℝ) ^ (d' + 1) * (3 / 5 : ℝ) ^ (D + 1) := by
          rw [pow_succ]; ring

private theorem p2Real_nonneg_le {d' D : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ (p2Real d' D).eval s ∧
      (p2Real d' D).eval s ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + d') := by
  rw [p2Real_eval]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    have : 0 ≤ 1 - s := by linarith
    positivity
  · calc ∑ i ∈ Finset.range (D + 1), (Nat.choose (i + d') i : ℝ) * (1 - s) ^ i
        ≤ ∑ _i ∈ Finset.range (D + 1), (2 : ℝ) ^ (D + d') := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hch : (Nat.choose (i + d') i : ℝ) ≤ (2 : ℝ) ^ (i + d') := by
            have hnat : Nat.choose (i + d') i ≤ 2 ^ (i + d') := by
              calc Nat.choose (i + d') i
                  ≤ ∑ k ∈ Finset.range (i + d' + 1), Nat.choose (i + d') k :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                      (Finset.mem_range.mpr (by omega))
                _ = 2 ^ (i + d') := Nat.sum_range_choose (i + d')
            exact_mod_cast hnat
          have h1s : (1 - s) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          calc (Nat.choose (i + d') i : ℝ) * (1 - s) ^ i
              ≤ (2 : ℝ) ^ (i + d') * 1 :=
                mul_le_mul hch h1s (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (i + d') := mul_one _
            _ ≤ (2 : ℝ) ^ (D + d') := pow_le_pow_right₀ one_le_two (by omega)
      _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + d') := by simp

/-! ### Piece 3: Constant-Factor Cutoff Polynomial $p_3(t)$ -/

private noncomputable def vPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 + 2 / (n : ℝ)) - Polynomial.C (1 / (n : ℝ)) * Polynomial.X

private noncomputable def hPoly (n : ℕ) : Polynomial ℝ :=
  let k := Nat.sqrt n + 1
  Polynomial.C ((1 : ℝ) / 512 ^ 2) * ((T ℝ k).comp (vPoly n)) ^ 2

private def cutoffExpA : ℕ := 512 ^ 2 / 2

private noncomputable def uPoly3 (n : ℕ) : Polynomial ℝ :=
  1 - (1 - hPoly n) ^ cutoffExpA

private noncomputable def p3Poly (n r s : ℕ) : Polynomial ℝ :=
  1 - (1 - (uPoly3 n) ^ r) ^ s

private theorem hPoly_bounds {n : ℕ} (hn : 3 ≤ n) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 4 / (512 : ℝ) ^ 2 ≤ (hPoly n).eval t ∧ (hPoly n).eval t ≤ 1) ∧
      (∀ t ∈ Set.Icc (2 : ℝ) n, 0 ≤ (hPoly n).eval t ∧ (hPoly n).eval t ≤ 1 / (512 : ℝ) ^ 2) := by
  set k := Nat.sqrt n + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hv_eval (t : ℝ) : (vPoly n).eval t = 1 + (2 - t) / n := by
    simp only [vPoly, eval_sub, eval_C, eval_mul, eval_X]
    ring
  constructor
  · intro t ht
    have hδ0 : 0 < (2 - t) / n := by
      have : 0 < 2 - t := by linarith [ht.2]
      positivity
    have hδ1 : 1 / (n : ℝ) ≤ (2 - t) / n := by
      have : 1 ≤ 2 - t := by linarith [ht.2]
      gcongr
    have hδ2 : (2 - t) / n ≤ 2 / (n : ℝ) := by
      have : 2 - t ≤ 2 := by linarith [ht.1]
      gcongr
    have hδ_le2 : (2 - t) / n ≤ 2 := by
      calc (2 - t) / n ≤ 2 / (n : ℝ) := hδ2
        _ ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hT_lo : 2 ≤ (T ℝ k).eval ((vPoly n).eval t) := by
      rw [hv_eval]
      have hk2_nat : n < k ^ 2 := by simpa [sq, k] using Nat.lt_succ_sqrt n
      have hk2 : (n : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hk2_nat
      have h1 := chebyshev_lower_bound k hδ0
      have h2 : 1 ≤ (k : ℝ) ^ 2 * ((2 - t) / n) := by
        calc (1 : ℝ) = (n : ℝ) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
          _ ≤ (k : ℝ) ^ 2 * ((2 - t) / n) := by gcongr
      linarith
    have hT_hi : (T ℝ k).eval ((vPoly n).eval t) ≤ 512 := by
      rw [hv_eval]
      have h1 := chebyshev_upper_bound k hδ0.le hδ_le2
      have h2 : Real.sqrt ((2 - t) / n) ≤ Real.sqrt (2 / (n : ℝ)) := Real.sqrt_le_sqrt hδ2
      have h3 : (1 + Real.sqrt ((2 - t) / n)) ^ (2 * k) ≤
          Real.exp (2 * k * Real.sqrt (2 / (n : ℝ))) := by
        have hstep : 1 + Real.sqrt ((2 - t) / n) ≤ Real.exp (Real.sqrt (2 / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (Real.sqrt (2 / (n : ℝ)))]
        calc (1 + Real.sqrt ((2 - t) / n)) ^ (2 * k)
            ≤ (Real.exp (Real.sqrt (2 / (n : ℝ)))) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) hstep (2 * k)
          _ = Real.exp ((2 * k : ℕ) * Real.sqrt (2 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (2 * k * Real.sqrt (2 / (n : ℝ))) := by push_cast; ring_nf
      have hk_le : (k : ℝ) ≤ 2 * Real.sqrt n := by
        have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have hnat : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
          exact_mod_cast hnat
        have h1_le : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (by omega : 1 ≤ n)
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith
      have hexp_arg : 2 * (k : ℝ) * Real.sqrt (2 / (n : ℝ)) ≤ 6 := by
        have hmul : 2 * (k : ℝ) * Real.sqrt (2 / (n : ℝ)) ≤
            4 * Real.sqrt n * Real.sqrt (2 / (n : ℝ)) := by
          have : 0 ≤ Real.sqrt (2 / (n : ℝ)) := Real.sqrt_nonneg _
          nlinarith
        have hsimp : Real.sqrt n * Real.sqrt (2 / (n : ℝ)) = Real.sqrt 2 := by
          rw [← Real.sqrt_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
        have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
          have : (4 * Real.sqrt 2) ^ 2 ≤ 6 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        linarith
      have hexp6 : Real.exp 6 ≤ 512 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        calc Real.exp 6 = Real.exp ((6 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 6 := Real.exp_nat_mul 1 6
          _ ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 6
          _ ≤ 512 := by norm_num
      exact h1.trans (h3.trans ((Real.exp_le_exp.mpr hexp_arg).trans hexp6))
    dsimp only [hPoly]
    simp only [eval_mul, eval_C, eval_pow, eval_comp]
    constructor
    · have : (4 : ℝ) ≤ ((T ℝ k).eval ((vPoly n).eval t)) ^ 2 := by nlinarith
      nlinarith
    · have : ((T ℝ k).eval ((vPoly n).eval t)) ^ 2 ≤ 512 ^ 2 := by nlinarith
      nlinarith
  · intro t ht
    have hv_abs : |(vPoly n).eval t| ≤ 1 := by
      rw [hv_eval, abs_le]
      have h1 : (2 - t) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hn_pos.le
      have h2 : -1 ≤ (2 - t) / n := by
        rw [le_div_iff₀ hn_pos]; linarith [ht.2]
      constructor <;> linarith
    have hT_le : |(T ℝ k).eval ((vPoly n).eval t)| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one (k : ℤ) hv_abs
    dsimp only [hPoly]
    simp only [eval_mul, eval_C, eval_pow, eval_comp]
    constructor
    · positivity
    · have : ((T ℝ k).eval ((vPoly n).eval t)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]; exact hT_le
      nlinarith

private theorem uPoly3_bounds {n : ℕ} (hn : 3 ≤ n) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) ≤ (uPoly3 n).eval t ∧ (uPoly3 n).eval t ≤ 1) ∧
      (∀ t ∈ Set.Icc (2 : ℝ) n, 0 ≤ (uPoly3 n).eval t ∧ (uPoly3 n).eval t ≤ 1 / 2) := by
  obtain ⟨h01, h2n⟩ := hPoly_bounds hn
  have ha_eq : (cutoffExpA : ℝ) * (1 / (512 : ℝ) ^ 2) = 1 / 2 := by
    norm_num [cutoffExpA]
  constructor
  · intro t ht
    obtain ⟨hlo, hhi⟩ := h01 t ht
    unfold uPoly3
    simp only [eval_sub, eval_one, eval_pow]
    have h1h0 : 0 ≤ 1 - (hPoly n).eval t := by linarith
    have h1h_le : 1 - (hPoly n).eval t ≤ Real.exp (-(hPoly n).eval t) := by
      linarith [Real.add_one_le_exp (-(hPoly n).eval t)]
    have hpow : (1 - (hPoly n).eval t) ^ cutoffExpA ≤ Real.exp (-2) := by
      calc (1 - (hPoly n).eval t) ^ cutoffExpA
          ≤ (Real.exp (-(hPoly n).eval t)) ^ cutoffExpA :=
            pow_le_pow_left₀ h1h0 h1h_le cutoffExpA
        _ = Real.exp ((cutoffExpA : ℝ) * (-(hPoly n).eval t)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-2) := by
            apply Real.exp_le_exp.mpr
            have : (2 : ℝ) ≤ (cutoffExpA : ℝ) * (hPoly n).eval t := by
              calc (2 : ℝ) = 4 * ((cutoffExpA : ℝ) * (1 / (512 : ℝ) ^ 2)) := by linarith
                _ = (cutoffExpA : ℝ) * (4 / (512 : ℝ) ^ 2) := by ring
                _ ≤ (cutoffExpA : ℝ) * (hPoly n).eval t := by gcongr
            linarith
    have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      linarith
    exact ⟨by linarith, by linarith [pow_nonneg h1h0 cutoffExpA]⟩
  · intro t ht
    obtain ⟨hlo, hhi⟩ := h2n t ht
    unfold uPoly3
    simp only [eval_sub, eval_one, eval_pow]
    have hhi1 : (hPoly n).eval t ≤ 1 := hhi.trans (by norm_num)
    have hbern := one_sub_mul_le_one_sub_pow hhi1 cutoffExpA
    have hpow1 : (1 - (hPoly n).eval t) ^ cutoffExpA ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hamul : (cutoffExpA : ℝ) * (hPoly n).eval t ≤ 1 / 2 := by
      calc (cutoffExpA : ℝ) * (hPoly n).eval t
          ≤ (cutoffExpA : ℝ) * (1 / (512 : ℝ) ^ 2) := by gcongr
        _ = 1 / 2 := ha_eq
    exact ⟨by linarith, by linarith⟩

private theorem p3Poly_deg_weight_clear {n : ℕ} (hn : 3 ≤ n) (r s : ℕ) :
    (p3Poly n r s).natDegree ≤ (2 * cutoffExpA * r * s) * (Nat.sqrt n + 1) ∧
      polyWeight (p3Poly n r s) ≤
        (2 : ℝ) ^ ((((7 * cutoffExpA + 1) * r + 1) * s + 1) * (Nat.sqrt n + 1)) ∧
      ∃ C : ℕ, ClearedBy C (p3Poly n r s) ∧
        (C : ℝ) ≤ (n : ℝ) ^ ((14 * cutoffExpA * r * s) * (Nat.sqrt n + 1)) := by
  set k := Nat.sqrt n + 1
  have hn_pos : 0 < n := by omega
  have hv_deg : (vPoly n).natDegree ≤ 1 := by
    unfold vPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hT_deg : ((T ℝ k).comp (vPoly n)).natDegree ≤ k := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left k hv_deg
  have hh_deg : (hPoly n).natDegree ≤ 2 * k := by
    dsimp only [hPoly]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_pow_le.trans ?_
    exact Nat.mul_le_mul_left 2 hT_deg
  have hu3_deg : (uPoly3 n).natDegree ≤ 2 * cutoffExpA * k := by
    unfold uPoly3
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1h : (1 - hPoly n).natDegree ≤ 2 * k :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hh_deg)
    exact (Nat.mul_le_mul_left cutoffExpA h1h).trans (by
      have : cutoffExpA * (2 * k) = 2 * cutoffExpA * k := by ring
      exact this.le)
  have hp3_deg : (p3Poly n r s).natDegree ≤ (2 * cutoffExpA * r * s) * k := by
    unfold p3Poly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1u : (1 - (uPoly3 n) ^ r).natDegree ≤ r * (2 * cutoffExpA * k) :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r hu3_deg)))
    calc s * (1 - uPoly3 n ^ r).natDegree
        ≤ s * (r * (2 * cutoffExpA * k)) := Nat.mul_le_mul_left s h1u
      _ = 2 * cutoffExpA * r * s * k := by ring
  -- Weight estimates
  have hv_wt : polyWeight (vPoly n) ≤ 2 := by
    unfold vPoly
    refine (polyWeight_sub_le _ _).trans ?_
    rw [polyWeight_C, polyWeight_C_mul, polyWeight_X, mul_one,
      abs_of_pos (by positivity : 0 < 1 + 2 / (n : ℝ)),
      abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    have h3n : (3 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hn
    have hsum : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith
  have hT_wt : polyWeight ((T ℝ k).comp (vPoly n)) ≤ (2 : ℝ) ^ (3 * k) := by
    refine (polyWeight_comp_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hmax : max (1 : ℝ) (polyWeight (vPoly n)) ≤ 2 := max_le one_le_two hv_wt
    have hpow : max (1 : ℝ) (polyWeight (vPoly n)) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hmax k
    calc polyWeight (T ℝ k) * max 1 (polyWeight (vPoly n)) ^ k
        ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k :=
          mul_le_mul (chebyshev_weight_real_le k) hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 * k) := by rw [← pow_add, show 2 * k + k = 3 * k by omega]
  have hh_wt : polyWeight (hPoly n) ≤ (2 : ℝ) ^ (6 * k) := by
    dsimp only [hPoly]
    change polyWeight (Polynomial.C ((1 : ℝ) / 512 ^ 2) *
        ((T ℝ k).comp (vPoly n)) ^ 2) ≤ (2 : ℝ) ^ (6 * k)
    rw [polyWeight_C_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / 512 ^ 2)]
    have h1 : polyWeight (((T ℝ k).comp (vPoly n)) ^ 2) ≤ (2 : ℝ) ^ (6 * k) := by
      calc polyWeight (((T ℝ k).comp (vPoly n)) ^ 2)
          ≤ polyWeight ((T ℝ k).comp (vPoly n)) ^ 2 := polyWeight_pow_le _ 2
        _ ≤ ((2 : ℝ) ^ (3 * k)) ^ 2 := pow_le_pow_left₀ (polyWeight_nonneg _) hT_wt 2
        _ = (2 : ℝ) ^ (6 * k) := by rw [← pow_mul, show 3 * k * 2 = 6 * k by omega]
    have hinv : (1 : ℝ) / 512 ^ 2 ≤ 1 := by norm_num
    nlinarith [polyWeight_nonneg (((T ℝ k).comp (vPoly n)) ^ 2)]
  have hu3_wt : polyWeight (uPoly3 n) ≤ (2 : ℝ) ^ ((7 * cutoffExpA + 1) * k) := by
    unfold uPoly3
    refine (polyWeight_sub_le _ _).trans ?_
    rw [polyWeight_one]
    have h1h : polyWeight (1 - hPoly n) ≤ (2 : ℝ) ^ (7 * k) := by
      refine (polyWeight_sub_le _ _).trans ?_
      rw [polyWeight_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := one_le_pow₀ one_le_two
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
        (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ one_le_two (by omega))
      calc 1 + polyWeight (hPoly n) ≤ 2 * (2 : ℝ) ^ (6 * k) := by linarith
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * k) := by gcongr
        _ = (2 : ℝ) ^ (7 * k) := by rw [← pow_add, show k + 6 * k = 7 * k by omega]
    have hpow : polyWeight ((1 - hPoly n) ^ cutoffExpA) ≤ (2 : ℝ) ^ (7 * cutoffExpA * k) := by
      calc polyWeight ((1 - hPoly n) ^ cutoffExpA)
          ≤ polyWeight (1 - hPoly n) ^ cutoffExpA := polyWeight_pow_le _ _
        _ ≤ ((2 : ℝ) ^ (7 * k)) ^ cutoffExpA :=
            pow_le_pow_left₀ (polyWeight_nonneg _) h1h _
        _ = (2 : ℝ) ^ (7 * cutoffExpA * k) := by
            rw [← pow_mul]
            exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * cutoffExpA * k) := one_le_pow₀ one_le_two
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    calc 1 + polyWeight ((1 - hPoly n) ^ cutoffExpA)
        ≤ 2 * (2 : ℝ) ^ (7 * cutoffExpA * k) := by linarith
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (7 * cutoffExpA * k) := by gcongr
      _ = (2 : ℝ) ^ ((7 * cutoffExpA + 1) * k) := by
          rw [← pow_add]
          exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
  set wA := 7 * cutoffExpA + 1
  have hp3_wt : polyWeight (p3Poly n r s) ≤ (2 : ℝ) ^ (((wA * r + 1) * s + 1) * k) := by
    unfold p3Poly
    refine (polyWeight_sub_le _ _).trans ?_
    rw [polyWeight_one]
    have hur : polyWeight ((uPoly3 n) ^ r) ≤ (2 : ℝ) ^ (wA * r * k) := by
      calc polyWeight ((uPoly3 n) ^ r)
          ≤ polyWeight (uPoly3 n) ^ r := polyWeight_pow_le _ _
        _ ≤ ((2 : ℝ) ^ (wA * k)) ^ r := pow_le_pow_left₀ (polyWeight_nonneg _) hu3_wt _
        _ = (2 : ℝ) ^ (wA * r * k) := by
            rw [← pow_mul]
            exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
    have h1u : polyWeight (1 - (uPoly3 n) ^ r) ≤ (2 : ℝ) ^ ((wA * r + 1) * k) := by
      refine (polyWeight_sub_le _ _).trans ?_
      rw [polyWeight_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (wA * r * k) := one_le_pow₀ one_le_two
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
        (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ one_le_two (by omega))
      calc 1 + polyWeight (uPoly3 n ^ r) ≤ 2 * (2 : ℝ) ^ (wA * r * k) := by linarith
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (wA * r * k) := by gcongr
        _ = (2 : ℝ) ^ ((wA * r + 1) * k) := by
            rw [← pow_add]
            exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
    have hpow : polyWeight ((1 - (uPoly3 n) ^ r) ^ s) ≤ (2 : ℝ) ^ ((wA * r + 1) * s * k) := by
      calc polyWeight ((1 - (uPoly3 n) ^ r) ^ s)
          ≤ polyWeight (1 - (uPoly3 n) ^ r) ^ s := polyWeight_pow_le _ _
        _ ≤ ((2 : ℝ) ^ ((wA * r + 1) * k)) ^ s := pow_le_pow_left₀ (polyWeight_nonneg _) h1u _
        _ = (2 : ℝ) ^ ((wA * r + 1) * s * k) := by
            rw [← pow_mul]
            exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((wA * r + 1) * s * k) := one_le_pow₀ one_le_two
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    calc 1 + polyWeight ((1 - uPoly3 n ^ r) ^ s)
        ≤ 2 * (2 : ℝ) ^ ((wA * r + 1) * s * k) := by linarith
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ ((wA * r + 1) * s * k) := by gcongr
      _ = (2 : ℝ) ^ (((wA * r + 1) * s + 1) * k) := by
          rw [← pow_add]
          exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
  -- Denominator clearing for `p3Poly`
  have hv_clear : ClearedBy n (vPoly n) := by
    refine ClearedBy.mk hn_pos (Polynomial.C ((n : ℤ) + 2) - Polynomial.X) ?_
    unfold vPoly
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, mul_sub, ← Polynomial.C_mul,
      ← mul_assoc, ← Polynomial.C_mul, mul_add, mul_one, mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (by positivity)]
    simp
  have hT_clear : ClearedBy (n ^ k) ((T ℝ k).comp (vPoly n)) := by
    have hmap : (T ℤ k).map (Int.castRingHom ℝ) = T ℝ k := map_T (Int.castRingHom ℝ) (k : ℤ)
    have hdegT : (T ℤ k).natDegree = k := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hc := clearedBy_comp_int (T ℤ k) hv_clear
    rwa [hmap, hdegT] at hc
  have hh_clear : ClearedBy (512 ^ 2 * (n ^ k) ^ 2) (hPoly n) := by
    have h1 : (1 : ℝ) / 512 ^ 2 = ((1 : ℕ) : ℝ) / ((512 ^ 2 : ℕ) : ℝ) := by norm_num
    change ClearedBy (512 ^ 2 * (n ^ k) ^ 2)
      (Polynomial.C ((1 : ℝ) / 512 ^ 2) * ((T ℝ k).comp (vPoly n)) ^ 2)
    rw [h1]
    exact clearedBy_scale_div (by positivity) (clearedBy_pow hT_clear 2)
  have hu3_clear : ClearedBy ((512 ^ 2 * (n ^ k) ^ 2) ^ cutoffExpA) (uPoly3 n) := by
    have h1 := clearedBy_sub clearedBy_one hh_clear
    rw [one_mul] at h1
    have h2 := clearedBy_sub clearedBy_one (clearedBy_pow h1 cutoffExpA)
    rwa [one_mul] at h2
  set Cu := (512 ^ 2 * (n ^ k) ^ 2) ^ cutoffExpA
  have hp3_clear : ClearedBy ((Cu ^ r) ^ s) (p3Poly n r s) := by
    have h1 := clearedBy_sub clearedBy_one (clearedBy_pow hu3_clear r)
    rw [one_mul] at h1
    have h2 := clearedBy_sub clearedBy_one (clearedBy_pow h1 s)
    rwa [one_mul] at h2
  have h512_le : (512 ^ 2 : ℕ) ≤ n ^ 12 := by
    have h3 : 3 ^ 12 ≤ n ^ 12 := Nat.pow_le_pow_left hn 12
    have hnum : 512 ^ 2 ≤ 3 ^ 12 := by norm_num
    exact hnum.trans h3
  have hCu_le : Cu ≤ n ^ ((14 * cutoffExpA) * k) := by
    have hbase : 512 ^ 2 * (n ^ k) ^ 2 ≤ n ^ (14 * k) := by
      calc 512 ^ 2 * (n ^ k) ^ 2
          ≤ n ^ 12 * n ^ (2 * k) := by
            rw [← pow_mul, mul_comm k 2]
            exact Nat.mul_le_mul_right _ h512_le
        _ = n ^ (12 + 2 * k) := (pow_add n 12 (2 * k)).symm
        _ ≤ n ^ (14 * k) := Nat.pow_le_pow_right hn_pos (by omega)
    calc Cu = (512 ^ 2 * (n ^ k) ^ 2) ^ cutoffExpA := rfl
      _ ≤ (n ^ (14 * k)) ^ cutoffExpA := Nat.pow_le_pow_left hbase cutoffExpA
      _ = n ^ (14 * cutoffExpA * k) := by
          rw [← pow_mul]
          exact congrArg (fun e => n ^ e) (by ring)
  have hC_le : (((Cu ^ r) ^ s : ℕ) : ℝ) ≤ (n : ℝ) ^ ((14 * cutoffExpA * r * s) * k) := by
    have hnat : (Cu ^ r) ^ s ≤ n ^ ((14 * cutoffExpA * r * s) * k) := by
      calc (Cu ^ r) ^ s ≤ ((n ^ (14 * cutoffExpA * k)) ^ r) ^ s :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hCu_le r) s
        _ = n ^ (14 * cutoffExpA * r * s * k) := by
            rw [← pow_mul, ← pow_mul]
            exact congrArg (fun e => n ^ e) (by ring)
    exact_mod_cast hnat
  exact ⟨hp3_deg, hp3_wt, (Cu ^ r) ^ s, hp3_clear, hC_le⟩

/-! ### Theorem  (Section 3, lines 150–156) -/

/-- **Theorem  (Section 3, lines 150–156)**:
For every degree exponent `d : ℕ` and precision `ε > 0`, there exist constants
`c_deg, c_wt, c_den > 0` (depending only on `d` and `ε`) such that for every `n : ℕ`, there exists
a univariate polynomial `P : Polynomial ℝ` and a positive integer `C : ℕ` satisfying:
1. $\deg(P) \le c_{\mathrm{deg}} \sqrt{n}$,
2. $|||P||| \le 2^{c_{\mathrm{wt}} \sqrt{n}}$,
3. $|P(t) - 1| \le \varepsilon$ for all $t \in [0, 1]$,
4. $|P(t)| \le \varepsilon / t^d$ for all $t \in (2, n]$,
5. $C \cdot P$ has integer coefficients, and $C \le (\max(n, 2))^{c_{\mathrm{den}} \sqrt{n}}$. -/
theorem exists_univariate_approximator (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_deg c_wt c_den : ℝ, 0 < c_deg ∧ 0 < c_wt ∧ 0 < c_den ∧
      ∀ n : ℕ, ∃ (P : Polynomial ℝ) (C : ℕ),
        0 < C ∧
        (P.natDegree : ℝ) ≤ c_deg * Real.sqrt n ∧
        polyWeight P ≤ (2 : ℝ) ^ (c_wt * Real.sqrt n) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t - 1| ≤ ε) ∧
        (∀ t ∈ Set.Ioc (2 : ℝ) n, |P.eval t| ≤ ε / t ^ d) ∧
        (∃ Q : Polynomial ℤ, Polynomial.C (C : ℝ) * P = Q.map (Int.castRingHom ℝ)) ∧
        (C : ℝ) ≤ (max (n : ℝ) 2) ^ (c_den * Real.sqrt n) := by
  set ε' := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  -- Step 1: Choose `D : ℕ` so `((D + d + 2) : ℝ)^(d+1) * (3/5)^(D+1) ≤ ε'/2`.
  have h53 : (1 : ℝ) < 5 / 3 := by norm_num
  have hB1 : 0 < (ε' / 2) / ((d + 2 : ℕ) : ℝ) ^ (d + 1) := by positivity
  obtain ⟨D, hD⟩ := exists_pow_div_exp_le h53 hB1 (d + 1)
  have hD_bound : ((D + d + 2 : ℕ) : ℝ) ^ (d + 1) * (3 / 5 : ℝ) ^ (D + 1) ≤ ε' / 2 := by
    have hlin : ((D + d + 2 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) := by
      have hnat : D + d + 2 ≤ (d + 2) * (D + 1) := by
        have : (d + 2) * (D + 1) = d * D + 2 * D + d + 2 := by ring
        omega
      exact_mod_cast hnat
    have hpow_le : ((D + d + 2 : ℕ) : ℝ) ^ (d + 1) ≤
        ((d + 2 : ℕ) : ℝ) ^ (d + 1) * ((D + 1 : ℕ) : ℝ) ^ (d + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin (d + 1)
    have h35 : (3 / 5 : ℝ) ^ (D + 1) ≤ 1 / (5 / 3 : ℝ) ^ D := by
      have hinv : (3 / 5 : ℝ) ^ D = 1 / (5 / 3 : ℝ) ^ D := by
        rw [one_div, ← inv_pow]; norm_num
      rw [pow_succ, hinv]
      have : 0 ≤ 1 / (5 / 3 : ℝ) ^ D := by positivity
      nlinarith
    have hD' : ((d + 2 : ℕ) : ℝ) ^ (d + 1) * (((D + 1 : ℕ) : ℝ) ^ (d + 1) / (5 / 3 : ℝ) ^ D) ≤
        ε' / 2 := by
      have hpos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) ^ (d + 1) := by positivity
      calc ((d + 2 : ℕ) : ℝ) ^ (d + 1) * (((D + 1 : ℕ) : ℝ) ^ (d + 1) / (5 / 3 : ℝ) ^ D)
          ≤ ((d + 2 : ℕ) : ℝ) ^ (d + 1) * ((ε' / 2) / ((d + 2 : ℕ) : ℝ) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left hD hpos.le
        _ = ε' / 2 := mul_div_cancel₀ _ hpos.ne'
    calc ((D + d + 2 : ℕ) : ℝ) ^ (d + 1) * (3 / 5 : ℝ) ^ (D + 1)
        ≤ (((d + 2 : ℕ) : ℝ) ^ (d + 1) * ((D + 1 : ℕ) : ℝ) ^ (d + 1)) * (1 / (5 / 3 : ℝ) ^ D) :=
          mul_le_mul hpow_le h35 (by positivity) (by positivity)
      _ = ((d + 2 : ℕ) : ℝ) ^ (d + 1) * (((D + 1 : ℕ) : ℝ) ^ (d + 1) / (5 / 3 : ℝ) ^ D) := by
          ring
      _ ≤ ε' / 2 := hD'
  -- Step 2: Amplification factor from `q1^(d+1) * p2(q1)` on `(2, n]`.
  set M_amp : ℝ := (4 : ℝ) ^ (d + 1) * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + d)
  have hM_pos : 0 < M_amp := by positivity
  -- Step 3: Choose `r, s : ℕ` (independent of `n`) for the cutoff polynomial `p3Poly n r s`.
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨r₁, hr₁⟩ := exists_pow_div_exp_le h32 (show 0 < ε' / M_amp by positivity) 1
  set r₂ := Nat.ceil (2 / ε')
  set r := max r₁ r₂
  set s := Nat.ceil ((r : ℝ) * (4 / 3 : ℝ) ^ r)
  have hr_exp : Real.exp (-(r : ℝ)) ≤ ε' / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have h1 : 2 / ε' ≤ (r : ℝ) :=
      (Nat.le_ceil (2 / ε')).trans (by exact_mod_cast le_max_right r₁ r₂)
    have h2 : (r : ℝ) + 1 ≤ Real.exp (r : ℝ) := Real.add_one_le_exp (r : ℝ)
    have h3 : (ε' / 2)⁻¹ = 2 / ε' := by field_simp [hε'_pos.ne']
    linarith
  have hrs_small : (s : ℝ) * (1 / 2 : ℝ) ^ r ≤ ε' / M_amp := by
    have hs_ub : (s : ℝ) ≤ (r : ℝ) * (4 / 3 : ℝ) ^ r + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (r : ℝ) * (4 / 3 : ℝ) ^ r by positivity)
      exact this.le
    have hmul : (s : ℝ) * (1 / 2 : ℝ) ^ r ≤ ((r + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ r := by
      have h1 : ((r : ℝ) * (4 / 3 : ℝ) ^ r + 1) * (1 / 2 : ℝ) ^ r =
          (r : ℝ) * (2 / 3 : ℝ) ^ r + (1 / 2 : ℝ) ^ r := by
        rw [add_mul, mul_assoc, ← mul_pow]; norm_num
      have h2 : (1 / 2 : ℝ) ^ r ≤ (2 / 3 : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) r
      have h3 : (2 / 3 : ℝ) ^ r = 1 / (3 / 2 : ℝ) ^ r := by
        rw [one_div, ← inv_pow]; norm_num
      calc (s : ℝ) * (1 / 2 : ℝ) ^ r
          ≤ ((r : ℝ) * (4 / 3 : ℝ) ^ r + 1) * (1 / 2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hs_ub (by positivity)
        _ = (r : ℝ) * (2 / 3 : ℝ) ^ r + (1 / 2 : ℝ) ^ r := h1
        _ ≤ (r : ℝ) * (2 / 3 : ℝ) ^ r + (2 / 3 : ℝ) ^ r := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * (1 / (3 / 2 : ℝ) ^ r) := by rw [h3]; push_cast; ring
        _ = ((r + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ r := by ring
    have hr1_pos : 1 ≤ r₁ := by
      by_contra h0
      have hr10 : r₁ = 0 := by omega
      rw [hr10] at hr₁
      have hM4 : 4 ≤ M_amp := by
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (d + 1) :=
          (pow_one (4 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos d))
        have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (D + d) := one_le_pow₀ one_le_two
        have h1 : (4 : ℝ) ≤ (4 : ℝ) ^ (d + 1) * ((D + 1 : ℕ) : ℝ) := by nlinarith
        nlinarith
      have : ε' / M_amp ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
      norm_num at hr₁
      linarith
    have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
        ((b + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ b ≤ ((a + 1 : ℕ) : ℝ) / (3 / 2 : ℝ) ^ a := by
      intro a b ha hab
      induction hab with
      | refl => exact le_rfl
      | @step k hak ih =>
        refine le_trans ?_ ih
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ k := by positivity
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (ha.trans hak)
        have hlin : ((k + 1 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        nlinarith
    exact hmul.trans ((hmono r₁ r hr1_pos (le_max_left r₁ r₂)).trans (by simpa using hr₁))
  -- Step 4: Set explicit universal constants `c_deg`, `c_wt`, `c_den` (independent of `n`).
  set wA := 7 * cutoffExpA + 1
  set c3_d : ℕ := 2 * cutoffExpA * r * s
  set c3_w : ℕ := (wA * r + 1) * s + 1
  set c3_c : ℕ := 14 * cutoffExpA * r * s
  set kp2 : ℕ := Nat.ceil (polyWeight (p2Real d D))
  have hkp2 : polyWeight (p2Real d D) ≤ (2 : ℝ) ^ kp2 := by
    have h1 : polyWeight (p2Real d D) ≤ (kp2 : ℝ) := Nat.le_ceil _
    have h2 : (kp2 : ℝ) ≤ (2 : ℝ) ^ kp2 := by
      have hnat : kp2 ≤ 2 ^ kp2 := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    exact h1.trans h2
  set c_deg : ℝ := ((d + 1 + D + 2 * c3_d + 1 : ℕ) : ℝ)
  set c_wt : ℝ := ((5 * (d + 1 + D) + kp2 + 2 * c3_w + 1 : ℕ) : ℝ)
  set c_den : ℝ := ((3 * (d + 1 + D) + 2 * c3_c + 1 : ℕ) : ℝ)
  refine ⟨c_deg, c_wt, c_den, by positivity, by positivity, by positivity, fun n => ?_⟩
  by_cases hn3 : n < 3
  · -- Small `n ≤ 2`: the interval `(2, n]` is empty, so `P = 1`, `C = 1` works trivially.
    refine ⟨1, 1, one_pos, ?_, ?_, ?_, ?_, ⟨1, by simp⟩, ?_⟩
    · simp only [Polynomial.natDegree_one, Nat.cast_zero]
      positivity
    · rw [polyWeight_one]
      exact Real.one_le_rpow one_le_two (by positivity)
    · intro t _
      simp [hε.le]
    · intro t ht
      have htn : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      linarith [ht.1, ht.2]
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow (one_le_two.trans (le_max_right _ _)) (by positivity)
  · push Not at hn3
    -- Main case `n ≥ 3`: `P = q1^(d+1) * p2(q1) * p3`.
    set m := Nat.sqrt n
    set k := Nat.sqrt n + 1
    have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      exact_mod_cast (by omega : 1 ≤ n)
    have hm_le_sq : (m : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) hn_pos.le]
      have hnat : m ^ 2 ≤ n := by simpa [sq, m] using Nat.sqrt_le n
      exact_mod_cast hnat
    have hk_le_2sq : (k : ℝ) ≤ 2 * Real.sqrt n := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    set P : Polynomial ℝ := (q1Poly n) ^ (d + 1) * (p2Real d D).comp (q1Poly n) * p3Poly n r s
    obtain ⟨hq1_deg, hq1_wt, hq1_clr⟩ := q1Poly_deg_weight_clear hn3
    obtain ⟨hp3_deg, hp3_wt, Cp3, hp3_clr, hCp3_le⟩ := p3Poly_deg_weight_clear hn3 r s
    set C1 : ℕ := 2 * m ^ 2 * n ^ m
    have hq1_pow_clr : ClearedBy (C1 ^ (d + 1)) ((q1Poly n) ^ (d + 1)) :=
      clearedBy_pow hq1_clr (d + 1)
    have hp2_comp_clr : ClearedBy (C1 ^ (p2Int d D).natDegree) ((p2Real d D).comp (q1Poly n)) :=
      clearedBy_comp_int (p2Int d D) hq1_clr
    have hP_clr : ClearedBy (C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree * Cp3) P :=
      clearedBy_mul (clearedBy_mul hq1_pow_clr hp2_comp_clr) hp3_clr
    set C : ℕ := C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree * Cp3
    refine ⟨P, C, hP_clr.pos, ?_, ?_, ?_, ?_, hP_clr.exists_int, ?_⟩
    · -- Degree bound
      have hdeg1 : ((q1Poly n) ^ (d + 1)).natDegree ≤ (d + 1) * m :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d + 1) hq1_deg)
      have hdeg2 : ((p2Real d D).comp (q1Poly n)).natDegree ≤ D * m :=
        Polynomial.natDegree_comp_le.trans
          (Nat.mul_le_mul (p2Real_natDegree_le d D) hq1_deg)
      have hp3_deg' : (p3Poly n r s).natDegree ≤ c3_d * k := hp3_deg
      have hdegP : P.natDegree ≤ (d + 1 + D) * m + c3_d * k := by
        calc P.natDegree
            ≤ ((q1Poly n) ^ (d + 1) * (p2Real d D).comp (q1Poly n)).natDegree +
                (p3Poly n r s).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((q1Poly n) ^ (d + 1)).natDegree + ((p2Real d D).comp (q1Poly n)).natDegree +
                (p3Poly n r s).natDegree := by
              have := Polynomial.natDegree_mul_le (p := (q1Poly n) ^ (d + 1))
                (q := (p2Real d D).comp (q1Poly n))
              omega
          _ ≤ (d + 1) * m + D * m + c3_d * k := by omega
          _ = (d + 1 + D) * m + c3_d * k := by ring
      have hdeg_r : (P.natDegree : ℝ) ≤ (d + 1 + D : ℕ) * (m : ℝ) + (c3_d : ℝ) * (k : ℝ) := by
        exact_mod_cast hdegP
      have hstep : (d + 1 + D : ℕ) * (m : ℝ) + (c3_d : ℝ) * (k : ℝ) ≤
          (d + 1 + D : ℕ) * Real.sqrt n + (c3_d : ℝ) * (2 * Real.sqrt n) :=
        add_le_add (mul_le_mul_of_nonneg_left hm_le_sq (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hk_le_2sq (Nat.cast_nonneg _))
      have hcdeg : (d + 1 + D : ℕ) * Real.sqrt n + (c3_d : ℝ) * (2 * Real.sqrt n) ≤
          c_deg * Real.sqrt n := by
        have hcoef : ((d + 1 + D : ℕ) : ℝ) + (c3_d : ℝ) * 2 ≤ c_deg := by
          simp only [c_deg]; push_cast; linarith only []
        have hmul := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg n)
        linarith only [hmul]
      exact hdeg_r.trans (hstep.trans hcdeg)
    · -- Weight bound
      have hwt1 : polyWeight ((q1Poly n) ^ (d + 1)) ≤ (2 : ℝ) ^ (5 * (d + 1) * m) := by
        calc polyWeight ((q1Poly n) ^ (d + 1))
            ≤ polyWeight (q1Poly n) ^ (d + 1) := polyWeight_pow_le _ _
          _ ≤ ((2 : ℝ) ^ (5 * m)) ^ (d + 1) := pow_le_pow_left₀ (polyWeight_nonneg _) hq1_wt _
          _ = (2 : ℝ) ^ (5 * (d + 1) * m) := by
              rw [← pow_mul]
              exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
      have hwt2 : polyWeight ((p2Real d D).comp (q1Poly n)) ≤ (2 : ℝ) ^ (kp2 + 5 * D * m) := by
        refine (polyWeight_comp_le _ _).trans ?_
        have hmax : max (1 : ℝ) (polyWeight (q1Poly n)) ≤ (2 : ℝ) ^ (5 * m) :=
          max_le (one_le_pow₀ one_le_two) hq1_wt
        have hpow_m : max (1 : ℝ) (polyWeight (q1Poly n)) ^ (p2Real d D).natDegree ≤
            (2 : ℝ) ^ (5 * D * m) := by
          calc max (1 : ℝ) (polyWeight (q1Poly n)) ^ (p2Real d D).natDegree
              ≤ max (1 : ℝ) (polyWeight (q1Poly n)) ^ D :=
                pow_le_pow_right₀ (le_max_left 1 _) (p2Real_natDegree_le d D)
            _ ≤ ((2 : ℝ) ^ (5 * m)) ^ D := pow_le_pow_left₀ (by positivity) hmax D
            _ = (2 : ℝ) ^ (5 * D * m) := by
                rw [← pow_mul]
                exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
        calc polyWeight (p2Real d D) *
              max 1 (polyWeight (q1Poly n)) ^ (p2Real d D).natDegree
            ≤ (2 : ℝ) ^ kp2 * (2 : ℝ) ^ (5 * D * m) :=
              mul_le_mul hkp2 hpow_m (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (kp2 + 5 * D * m) := (pow_add (2 : ℝ) _ _).symm
      have hwtP : polyWeight P ≤ (2 : ℝ) ^ (5 * (d + 1 + D) * m + kp2 + c3_w * k) := by
        calc polyWeight P
            ≤ polyWeight ((q1Poly n) ^ (d + 1) * (p2Real d D).comp (q1Poly n)) *
                polyWeight (p3Poly n r s) := polyWeight_mul_le _ _
          _ ≤ (polyWeight ((q1Poly n) ^ (d + 1)) *
                polyWeight ((p2Real d D).comp (q1Poly n))) *
                polyWeight (p3Poly n r s) :=
              mul_le_mul_of_nonneg_right (polyWeight_mul_le _ _) (polyWeight_nonneg _)
          _ ≤ ((2 : ℝ) ^ (5 * (d + 1) * m) * (2 : ℝ) ^ (kp2 + 5 * D * m)) *
                (2 : ℝ) ^ (c3_w * k) := by
              refine mul_le_mul ?_ hp3_wt (polyWeight_nonneg _) (by positivity)
              exact mul_le_mul hwt1 hwt2 (polyWeight_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (5 * (d + 1 + D) * m + kp2 + c3_w * k) := by
              rw [← pow_add, ← pow_add]
              exact congrArg (fun e => (2 : ℝ) ^ e) (by ring)
      have hexp : ((5 * (d + 1 + D) * m + kp2 + c3_w * k : ℕ) : ℝ) ≤ c_wt * Real.sqrt n := by
        have h1 : (5 * (d + 1 + D) : ℝ) * (m : ℝ) ≤ (5 * (d + 1 + D) : ℝ) * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hm_le_sq (by positivity)
        have h2 : (kp2 : ℝ) ≤ (kp2 : ℝ) * Real.sqrt n :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hsqrt_ge1
        have h3 : (c3_w : ℝ) * (k : ℝ) ≤ (c3_w : ℝ) * (2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hk_le_2sq (Nat.cast_nonneg _)
        have h4 : (5 * (d + 1 + D) : ℝ) + (kp2 : ℝ) + (c3_w : ℝ) * 2 ≤ c_wt := by
          simp only [c_wt]; push_cast; linarith only []
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg n)
        push_cast
        linarith only [h1, h2, h3, h5]
      calc polyWeight P
          ≤ (2 : ℝ) ^ (5 * (d + 1 + D) * m + kp2 + c3_w * k) := hwtP
        _ = (2 : ℝ) ^ ((5 * (d + 1 + D) * m + kp2 + c3_w * k : ℕ) : ℝ) :=
            (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (c_wt * Real.sqrt n) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    · -- Approximation on `[0, 1]`
      intro t ht
      have hq1_b := q1Poly_bounds_Icc_one hn3 ht.1 ht.2
      have hp2_b := p2Real_approx_one d D hq1_b.1 hq1_b.2
      have hA_lo : 1 - ε' / 2 ≤ (q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t) := by linarith only [hp2_b.2, hD_bound]
      have hA_hi : (q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t) ≤ 1 := by linarith only [hp2_b.1]
      have hu3_b := (uPoly3_bounds hn3).1 t ht
      have hB_lo : 1 - ε' / 2 ≤ (p3Poly n r s).eval t := by
        unfold p3Poly
        simp only [eval_sub, eval_one, eval_pow]
        have hur_ge : (3 / 4 : ℝ) ^ r ≤ (uPoly3 n).eval t ^ r :=
          pow_le_pow_left₀ (by norm_num) hu3_b.1 r
        have hur_le : (uPoly3 n).eval t ^ r ≤ 1 := pow_le_one₀ (by linarith only [hu3_b.1]) hu3_b.2
        have h1u_nonneg : 0 ≤ 1 - (uPoly3 n).eval t ^ r := by linarith only [hur_le]
        have h1u_exp : 1 - (uPoly3 n).eval t ^ r ≤ Real.exp (-((3 / 4 : ℝ) ^ r)) := by
          have := Real.add_one_le_exp (-((3 / 4 : ℝ) ^ r))
          linarith only [this, hur_ge]
        have hs_ge : (r : ℝ) * (4 / 3 : ℝ) ^ r ≤ s := Nat.le_ceil _
        have hs_mul : (r : ℝ) ≤ (s : ℝ) * (3 / 4 : ℝ) ^ r := by
          have hcancel : (4 / 3 : ℝ) ^ r * (3 / 4 : ℝ) ^ r = 1 := by
            rw [← mul_pow]; norm_num
          calc (r : ℝ) = (r : ℝ) * ((4 / 3 : ℝ) ^ r * (3 / 4 : ℝ) ^ r) := by rw [hcancel, mul_one]
            _ = ((r : ℝ) * (4 / 3 : ℝ) ^ r) * (3 / 4 : ℝ) ^ r := by ring
            _ ≤ (s : ℝ) * (3 / 4 : ℝ) ^ r := by gcongr
        have hpow_le : (1 - (uPoly3 n).eval t ^ r) ^ s ≤ Real.exp (-(r : ℝ)) := by
          calc (1 - (uPoly3 n).eval t ^ r) ^ s
              ≤ (Real.exp (-((3 / 4 : ℝ) ^ r))) ^ s :=
                pow_le_pow_left₀ h1u_nonneg h1u_exp s
            _ = Real.exp ((s : ℝ) * (-((3 / 4 : ℝ) ^ r))) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (-(r : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hs_mul])
        linarith only [hpow_le, hr_exp]
      have hB_hi : (p3Poly n r s).eval t ≤ 1 := by
        unfold p3Poly
        simp only [eval_sub, eval_one, eval_pow]
        have hur_le : (uPoly3 n).eval t ^ r ≤ 1 := pow_le_one₀ (by linarith only [hu3_b.1]) hu3_b.2
        have hnn := pow_nonneg (by linarith only [hur_le] : 0 ≤ 1 - (uPoly3 n).eval t ^ r) s
        linarith only [hnn]
      have hPeval : P.eval t = ((q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t)) * (p3Poly n r s).eval t := by
        simp only [P, eval_mul, eval_pow, eval_comp]
      rw [hPeval, abs_le]
      have hprod_lo : 1 - ε' ≤ ((q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t)) * (p3Poly n r s).eval t := by
        have h1 : (1 - ε' / 2) * (1 - ε' / 2) ≤ ((q1Poly n).eval t ^ (d + 1) *
            (p2Real d D).eval ((q1Poly n).eval t)) * (p3Poly n r s).eval t :=
          mul_le_mul hA_lo hB_lo (by linarith only [hε'_le1]) (by linarith only [hA_lo, hε'_le1])
        have hsq : 0 ≤ (ε' / 2) ^ 2 := sq_nonneg _
        linarith only [h1, hsq, show (1 - ε' / 2) * (1 - ε' / 2) = 1 - ε' + (ε' / 2) ^ 2 by ring]
      have hprod_hi : ((q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t)) * (p3Poly n r s).eval t ≤ 1 :=
        (mul_le_mul hA_hi hB_hi (by linarith only [hB_lo, hε'_le1]) zero_le_one).trans
          (by norm_num)
      exact ⟨by linarith only [hprod_lo, hε'_le], by linarith only [hprod_hi, hε]⟩
    · -- Decay on `(2, n]`
      intro t ht
      have ht0 : 0 < t := by linarith only [ht.1]
      have ht1 : 1 ≤ t := by linarith only [ht.1]
      have hq1_b := q1Poly_bounds_Ioc hn3 ht0 ht.2
      have hp2_b := p2Real_nonneg_le (d' := d) (D := D) hq1_b.1 hq1_b.2.1
      have hA_nonneg : 0 ≤ (q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t) := mul_nonneg (pow_nonneg hq1_b.1 _) hp2_b.1
      have hA_le : (q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t) ≤ M_amp / t ^ d := by
        have hqpow : (q1Poly n).eval t ^ (d + 1) ≤ (4 / t) ^ (d + 1) :=
          pow_le_pow_left₀ hq1_b.1 hq1_b.2.2 (d + 1)
        have htd : t ^ d ≤ t ^ (d + 1) :=
          pow_le_pow_right₀ ht1 (Nat.le_succ d)
        calc (q1Poly n).eval t ^ (d + 1) * (p2Real d D).eval ((q1Poly n).eval t)
            ≤ (4 / t) ^ (d + 1) * (((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + d)) :=
              mul_le_mul hqpow hp2_b.2 hp2_b.1 (by positivity)
          _ = M_amp / t ^ (d + 1) := by rw [div_pow]; ring
          _ ≤ M_amp / t ^ d := by gcongr
      have hu3_b := (uPoly3_bounds hn3).2 t ⟨ht.1.le, ht.2⟩
      have hB_nonneg : 0 ≤ (p3Poly n r s).eval t := by
        unfold p3Poly
        simp only [eval_sub, eval_one, eval_pow]
        have hur_le : (uPoly3 n).eval t ^ r ≤ 1 :=
          pow_le_one₀ hu3_b.1 (hu3_b.2.trans (by norm_num))
        have hle1 := pow_le_one₀ (n := s)
          (by linarith only [hur_le] : 0 ≤ 1 - (uPoly3 n).eval t ^ r)
          (by linarith only [pow_nonneg hu3_b.1 r])
        linarith only [hle1]
      have hB_le : (p3Poly n r s).eval t ≤ ε' / M_amp := by
        unfold p3Poly
        simp only [eval_sub, eval_one, eval_pow]
        have hur_le : (uPoly3 n).eval t ^ r ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_left₀ hu3_b.1 hu3_b.2 r
        have hur_le1 : (uPoly3 n).eval t ^ r ≤ 1 :=
          hur_le.trans (pow_le_one₀ (by norm_num) (by norm_num))
        have hbern := one_sub_mul_le_one_sub_pow hur_le1 s
        have h1 : 1 - (1 - (uPoly3 n).eval t ^ r) ^ s ≤ (s : ℝ) * (uPoly3 n).eval t ^ r := by
          linarith only [hbern]
        have h2 : (s : ℝ) * (uPoly3 n).eval t ^ r ≤ (s : ℝ) * (1 / 2 : ℝ) ^ r := by gcongr
        exact h1.trans (h2.trans hrs_small)
      have hPeval : P.eval t = ((q1Poly n).eval t ^ (d + 1) *
          (p2Real d D).eval ((q1Poly n).eval t)) * (p3Poly n r s).eval t := by
        simp only [P, eval_mul, eval_pow, eval_comp]
      rw [hPeval, abs_of_nonneg (mul_nonneg hA_nonneg hB_nonneg)]
      calc ((q1Poly n).eval t ^ (d + 1) * (p2Real d D).eval ((q1Poly n).eval t)) *
            (p3Poly n r s).eval t
          ≤ (M_amp / t ^ d) * (ε' / M_amp) :=
            mul_le_mul hA_le hB_le hB_nonneg (by positivity)
        _ = ε' / t ^ d := by field_simp [hM_pos.ne']
        _ ≤ ε / t ^ d := by gcongr
    · -- Denominator constant bound `C ≤ (max n 2)^(c_den * √n)`
      have hC1_le : C1 ≤ n ^ (3 * m) := by
        have hm2_le : m ^ 2 ≤ n := by simpa [sq, m] using Nat.sqrt_le n
        have h2_le : 2 ≤ n := by omega
        calc C1 = 2 * m ^ 2 * n ^ m := rfl
          _ ≤ n * n * n ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h2_le hm2_le)
          _ = n ^ (m + 2) := by rw [pow_add, pow_two]; ring
          _ ≤ n ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2_deg_int : (p2Int d D).natDegree ≤ D := by
        have hmap : (p2Real d D).natDegree = (p2Int d D).natDegree := by
          unfold p2Real
          exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
        rw [← hmap]
        exact p2Real_natDegree_le d D
      have hC_r : (C : ℝ) ≤ (n : ℝ) ^ (3 * (d + 1 + D) * m + c3_c * k) := by
        have h1 : (C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree : ℕ) ≤ n ^ (3 * (d + 1 + D) * m) := by
          calc C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree
              = C1 ^ (d + 1 + (p2Int d D).natDegree) := (pow_add C1 _ _).symm
            _ ≤ C1 ^ (d + 1 + D) := Nat.pow_le_pow_right hq1_clr.pos (by omega)
            _ ≤ (n ^ (3 * m)) ^ (d + 1 + D) := Nat.pow_le_pow_left hC1_le _
            _ = n ^ (3 * (d + 1 + D) * m) := by
                rw [← pow_mul]
                exact congrArg (fun e => n ^ e) (by ring)
        have h1r : ((C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree : ℕ) : ℝ) ≤
            (n : ℝ) ^ (3 * (d + 1 + D) * m) := by exact_mod_cast h1
        calc (C : ℝ)
            = ((C1 ^ (d + 1) * C1 ^ (p2Int d D).natDegree : ℕ) : ℝ) * (Cp3 : ℝ) := by
              simp only [C]; push_cast; ring
          _ ≤ (n : ℝ) ^ (3 * (d + 1 + D) * m) * (n : ℝ) ^ (c3_c * k) :=
              mul_le_mul h1r hCp3_le (by positivity) (by positivity)
          _ = (n : ℝ) ^ (3 * (d + 1 + D) * m + c3_c * k) := (pow_add (n : ℝ) _ _).symm
      have hmax_eq : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast (by omega : 2 ≤ n))
      have hexp : ((3 * (d + 1 + D) * m + c3_c * k : ℕ) : ℝ) ≤ c_den * Real.sqrt n := by
        have h1 : (3 * (d + 1 + D) : ℝ) * (m : ℝ) ≤ (3 * (d + 1 + D) : ℝ) * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hm_le_sq (by positivity)
        have h2 : (c3_c : ℝ) * (k : ℝ) ≤ (c3_c : ℝ) * (2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hk_le_2sq (Nat.cast_nonneg _)
        have h3 : (3 * (d + 1 + D) : ℝ) + (c3_c : ℝ) * 2 ≤ c_den := by
          simp only [c_den]; push_cast; linarith only []
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg n)
        push_cast
        linarith only [h1, h2, h4]
      rw [hmax_eq]
      calc (C : ℝ) ≤ (n : ℝ) ^ (3 * (d + 1 + D) * m + c3_c * k) := hC_r
        _ = (n : ℝ) ^ ((3 * (d + 1 + D) * m + c3_c * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (n : ℝ) ^ (c_den * Real.sqrt n) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp

end Papers.arxiv_2207_09371
