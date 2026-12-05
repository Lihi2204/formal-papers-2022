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

public import Papers.arxiv_2207_09371.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Estimates and Denominator-Clearing Lemmas

This module proves the Chebyshev polynomial estimates from Section 2 (`\eqref{chebyshev}`, Claims
, , and ) of Podolskii
and Proskurin, *Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`), together
with elementary binomial and integer denominator-clearing lemmas used to construct the univariate
approximator in `Papers.arxiv_2207_09371.ChebyshevApprox`.

## Main results

* `Papers.arxiv_2207_09371.eval_chebyshevT_closed_form`: Equation `\eqref{chebyshev}` (line 116).
* `Papers.arxiv_2207_09371.chebyshev_lower_bound`: Claim  (lines
  120–122, directly recalling `Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`).
* `Papers.arxiv_2207_09371.chebyshev_upper_bound`: Claim
  (lines 123–125).
* `Papers.arxiv_2207_09371.chebyshev_weight_int_le`,
  `Papers.arxiv_2207_09371.chebyshev_weight_real_le`: Claim
  (lines 131–133).
-/

public section

namespace Papers.arxiv_2207_09371

open Polynomial Polynomial.Chebyshev Finset

/-! ### Chebyshev Polynomial Estimates (Section 2, Eq. (1) and Claims 1–3) -/

/-- Closed-form expression for Chebyshev polynomials of the first kind on `[1, ∞)`
(Equation `\eqref{chebyshev}`, line 116):
$T_d(x) = \frac{1}{2}((x - \sqrt{x^2 - 1})^d + (x + \sqrt{x^2 - 1})^d)$. -/
theorem eval_chebyshevT_closed_form (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ d).eval x =
      ((x - Real.sqrt (x ^ 2 - 1)) ^ d + (x + Real.sqrt (x ^ 2 - 1)) ^ d) / 2 := by
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set r₁ := x - Real.sqrt (x ^ 2 - 1)
  set r₂ := x + Real.sqrt (x ^ 2 - 1)
  have hsum : r₁ + r₂ = 2 * x := by ring
  have hprod : r₁ * r₂ = 1 := by
    have : r₁ * r₂ = x ^ 2 - Real.sqrt (x ^ 2 - 1) ^ 2 := by ring
    linarith
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, T_one, eval_X, pow_one]
    ring
  | more k ih0 ih1 =>
    have hrec : (T ℝ ((k + 2 : ℕ) : ℤ)).eval x =
        2 * x * (T ℝ ((k + 1 : ℕ) : ℤ)).eval x - (T ℝ (k : ℤ)).eval x := by
      have hT := T_add_two ℝ (k : ℤ)
      have hc1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hc2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc1, hc2, hT]
      simp
    rw [hrec, ih0, ih1]
    have h1 : (r₁ ^ (k + 2) + r₂ ^ (k + 2)) / 2 =
        (r₁ + r₂) * ((r₁ ^ (k + 1) + r₂ ^ (k + 1)) / 2) -
          (r₁ * r₂) * ((r₁ ^ k + r₂ ^ k) / 2) := by
      ring
    rw [hsum, hprod, one_mul] at h1
    exact h1.symm

/-- Claim  (lines 120–122): for every $\delta > 0$,
$T_d(1 + \delta) \ge 1 + d^2 \delta$. Directly recalls
`Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`. -/
theorem chebyshev_lower_bound (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1 + (d : ℝ) ^ 2 * δ ≤ (T ℝ d).eval (1 + δ) :=
  Polynomial.Chebyshev.one_add_sq_mul_le_eval_T d hδ.le

/-- Claim  (lines 123–125): for every $\delta \in [0, 2]$,
$T_d(1 + \delta) \le (1 + \sqrt{\delta})^{2d}$. -/
theorem chebyshev_upper_bound (d : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    (T ℝ d).eval (1 + δ) ≤ (1 + Real.sqrt δ) ^ (2 * d) := by
  rw [eval_chebyshevT_closed_form d (by linarith)]
  set s := Real.sqrt ((1 + δ) ^ 2 - 1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hprod : (1 + δ - s) * (1 + δ + s) = 1 := by
    have hsq : s ^ 2 = (1 + δ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hr2_pos : 0 < 1 + δ + s := by linarith
  have hr1_nonneg : 0 ≤ 1 + δ - s := by nlinarith
  have hr1_le_r2 : 1 + δ - s ≤ 1 + δ + s := by linarith
  have hpow_le : (1 + δ - s) ^ d ≤ (1 + δ + s) ^ d :=
    pow_le_pow_left₀ hr1_nonneg hr1_le_r2 d
  have hhalf : ((1 + δ - s) ^ d + (1 + δ + s) ^ d) / 2 ≤ (1 + δ + s) ^ d := by linarith
  have hs_le : s ≤ 2 * Real.sqrt δ := by
    have h1 : (1 + δ) ^ 2 - 1 ≤ 4 * δ := by nlinarith
    calc s ≤ Real.sqrt (4 * δ) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt δ := Real.sqrt_mul (by norm_num) δ
      _ = 2 * Real.sqrt δ := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase : 1 + δ + s ≤ (1 + Real.sqrt δ) ^ 2 := by
    have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0
    nlinarith
  calc ((1 + δ - s) ^ d + (1 + δ + s) ^ d) / 2
      ≤ (1 + δ + s) ^ d := hhalf
    _ ≤ ((1 + Real.sqrt δ) ^ 2) ^ d := pow_le_pow_left₀ hr2_pos.le hbase d
    _ = (1 + Real.sqrt δ) ^ (2 * d) := by rw [← pow_mul]

/-- Claim  (lines 131–133) over $\mathbb{Z}$:
$|||T_d||| \le 2^{2d}$. -/
theorem chebyshev_weight_int_le (d : ℕ) :
    polyWeight (T ℤ d) ≤ 2 ^ (2 * d) := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, T_one, polyWeight_X, mul_one]
    norm_num
  | more k ih0 ih1 =>
    have hrec : T ℤ ((k + 2 : ℕ) : ℤ) =
        Polynomial.C (2 : ℤ) * (Polynomial.X * T ℤ ((k + 1 : ℕ) : ℤ)) - T ℤ (k : ℤ) := by
      have hT := T_add_two ℤ (k : ℤ)
      have hc1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hc2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc1, hc2, hT, mul_assoc]
      simp
    rw [hrec]
    refine (polyWeight_sub_le _ _).trans ?_
    rw [polyWeight_C_mul, polyWeight_X_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    have hpow1 : (2 : ℤ) ^ (2 * (k + 1)) = 4 * (2 : ℤ) ^ (2 * k) := by ring
    have hpow2 : (2 : ℤ) ^ (2 * (k + 2)) = 16 * (2 : ℤ) ^ (2 * k) := by ring
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * k) := by positivity
    linarith

/-- Claim  (lines 131–133) over $\mathbb{R}$:
$|||T_d||| \le 2^{2d}$. -/
theorem chebyshev_weight_real_le (d : ℕ) :
    polyWeight (T ℝ d) ≤ (2 : ℝ) ^ (2 * d) := by
  have hmap : (T ℤ d).map (Int.castRingHom ℝ) = T ℝ d := map_T (Int.castRingHom ℝ) (d : ℤ)
  rw [← hmap, polyWeight_map_intCast]
  exact_mod_cast chebyshev_weight_int_le d

/-! ### Elementary Trigonometric, Binomial, and Denominator-Clearing Lemmas -/

/-- Subadditivity of `|sin (m * α)|` for natural multiples. -/
theorem abs_sin_nat_mul_le (m : ℕ) (α : ℝ) :
    |Real.sin (m * α)| ≤ m * |Real.sin α| := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin (m * α) * Real.cos α + Real.cos (m * α) * Real.sin α|
        ≤ |Real.sin (m * α) * Real.cos α| + |Real.cos (m * α) * Real.sin α| := abs_add_le _ _
      _ = |Real.sin (m * α)| * |Real.cos α| + |Real.cos (m * α)| * |Real.sin α| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (m * α)| * 1 + 1 * |Real.sin α| := by
          gcongr
          · exact Real.abs_cos_le_one α
          · exact Real.abs_cos_le_one (m * α)
      _ ≤ (m : ℝ) * |Real.sin α| + |Real.sin α| := by linarith
      _ = ((m : ℝ) + 1) * |Real.sin α| := by ring

/-- Bernoulli inequality `1 - n * x ≤ (1 - x)^n` for `x ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - n * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Elementary decay lemma: for any `a > 1`, `m : ℕ`, and `B > 0`, there exists `R : ℕ` with
`(R + 1)^m / a^R ≤ B`. -/
theorem exists_pow_div_exp_le {a B : ℝ} (ha : 1 < a) (hB : 0 < B) (m : ℕ) :
    ∃ R : ℕ, ((R + 1 : ℕ) : ℝ) ^ m / a ^ R ≤ B := by
  set δ := a - 1
  have hδ : 0 < δ := by linarith
  have hbern (K : ℕ) : 1 + (K : ℝ) * δ ≤ a ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      push_cast
      rw [pow_succ]
      have hmul : (1 + (K : ℝ) * δ) * a ≤ a ^ K * a :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hexp : (1 + (K : ℝ) * δ) * a = 1 + ((K : ℝ) + 1) * δ + (K : ℝ) * δ ^ 2 := by
        simp only [δ]; ring
      have hnn : 0 ≤ (K : ℝ) * δ ^ 2 := by positivity
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (((m + 2 : ℕ) : ℝ) ^ m / (δ ^ (m + 1) * B))
  have hK1 : 1 ≤ max K 1 := le_max_right K 1
  set K' := max K 1
  have hK'_pos : (0 : ℝ) < K' := by positivity
  have hK'_gt : ((m + 2 : ℕ) : ℝ) ^ m / (δ ^ (m + 1) * B) < K' :=
    lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
  refine ⟨(m + 1) * K', ?_⟩
  have ha_pow : ((K' : ℝ) * δ) ^ (m + 1) ≤ a ^ ((m + 1) * K') := by
    rw [mul_comm (m + 1) K', pow_mul]
    have hbase : (K' : ℝ) * δ ≤ a ^ K' := by linarith [hbern K']
    exact pow_le_pow_left₀ (by positivity) hbase (m + 1)
  have hnum : (((m + 1) * K' + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) * (K' : ℝ) := by
    have hK'1 : (1 : ℝ) ≤ K' := by exact_mod_cast hK1
    push_cast
    nlinarith
  have hnum_pow : (((m + 1) * K' + 1 : ℕ) : ℝ) ^ m ≤ ((m + 2 : ℕ) : ℝ) ^ m * (K' : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hnum m
  have ha_pos : 0 < a ^ ((m + 1) * K') := by positivity
  rw [div_le_iff₀ ha_pos]
  have h1 : ((m + 2 : ℕ) : ℝ) ^ m < (K' : ℝ) * (δ ^ (m + 1) * B) :=
    (div_lt_iff₀ (by positivity)).mp hK'_gt
  have h2 : ((m + 2 : ℕ) : ℝ) ^ m * (K' : ℝ) ^ m ≤ B * ((K' : ℝ) * δ) ^ (m + 1) := by
    have hmul := mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ (K' : ℝ) ^ m)
    have hrhs : (K' : ℝ) * (δ ^ (m + 1) * B) * (K' : ℝ) ^ m = B * ((K' : ℝ) * δ) ^ (m + 1) := by
      rw [mul_pow, pow_succ]
      ring
    linarith
  calc (((m + 1) * K' + 1 : ℕ) : ℝ) ^ m
      ≤ ((m + 2 : ℕ) : ℝ) ^ m * (K' : ℝ) ^ m := hnum_pow
    _ ≤ B * ((K' : ℝ) * δ) ^ (m + 1) := h2
    _ ≤ B * a ^ ((m + 1) * K') := mul_le_mul_of_nonneg_left ha_pow hB.le

/-- Negative-binomial / binomial tail polynomial identity:
$\sum_{i=0}^D \binom{i+d}{i} s^{d+1}(1-s)^i =
\sum_{j=d+1}^{D+d+1} \binom{D+d+1}{j} s^j(1-s)^{D+d+1-j}$. -/
theorem negBinom_sum_eq_binom_tail (d D : ℕ) (s : ℝ) :
    ∑ i ∈ Finset.range (D + 1), (Nat.choose (i + d) i : ℝ) * s ^ (d + 1) * (1 - s) ^ i =
      ∑ j ∈ Finset.Icc (d + 1) (D + d + 1),
        (Nat.choose (D + d + 1) j : ℝ) * s ^ j * (1 - s) ^ (D + d + 1 - j) := by
  induction D with
  | zero =>
    simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    set N := D + d + 1
    have hsplit : ∑ j ∈ Finset.Icc (d + 1) (N + 1),
        (Nat.choose (N + 1) j : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j) =
      (∑ j ∈ Finset.Icc (d + 1) (N + 1),
        (Nat.choose N (j - 1) : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j)) +
      (∑ j ∈ Finset.Icc (d + 1) (N + 1),
        (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      cases j with
      | zero => omega
      | succ j =>
        simp only [Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.cast_add]
        ring
    have hsum1 : ∑ j ∈ Finset.Icc (d + 1) (N + 1),
        (Nat.choose N (j - 1) : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j) =
      (Nat.choose N d : ℝ) * s ^ (d + 1) * (1 - s) ^ (D + 1) +
      s * ∑ k ∈ Finset.Icc (d + 1) N,
        (Nat.choose N k : ℝ) * s ^ k * (1 - s) ^ (N - k) := by
      have hshift : ∑ j ∈ Finset.Icc (d + 1) (N + 1),
          (Nat.choose N (j - 1) : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j) =
        ∑ k ∈ Finset.Icc d N,
          (Nat.choose N k : ℝ) * s ^ (k + 1) * (1 - s) ^ (N - k) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have h1 : j - 1 + 1 = j := by omega
          have h2 : N + 1 - j = N - (j - 1) := by omega
          rw [h1, h2]
      rw [hshift]
      have hdN : d ≤ N := by omega
      have hcons : Finset.Icc d N = insert d (Finset.Icc (d + 1) N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hcons, Finset.sum_insert (by simp), Finset.mul_sum]
      congr 1
      · have hNd : N - d = D + 1 := by omega
        rw [hNd]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
    have hsum2 : ∑ j ∈ Finset.Icc (d + 1) (N + 1),
        (Nat.choose N j : ℝ) * s ^ j * (1 - s) ^ (N + 1 - j) =
      (1 - s) * ∑ k ∈ Finset.Icc (d + 1) N,
        (Nat.choose N k : ℝ) * s ^ k * (1 - s) ^ (N - k) := by
      have hlast : Finset.Icc (d + 1) (N + 1) = insert (N + 1) (Finset.Icc (d + 1) N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hlast, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N),
        Nat.cast_zero, zero_mul, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hsub : N + 1 - k = (N - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hch : Nat.choose (D + 1 + d) (D + 1) = Nat.choose N d := by
      have h1 : D + 1 + d = N := by omega
      rw [h1, ← Nat.choose_symm (by omega : d ≤ N)]
      congr 1
      omega
    have hN1 : D + 1 + d + 1 = N + 1 := by omega
    rw [hN1, hsplit, hsum1, hsum2, hch]
    ring

/-- Integer denominator-clearing predicate for a real univariate polynomial `P` with positive
integer multiplier `C`. -/
def ClearedBy (C : ℕ) (P : Polynomial ℝ) : Prop :=
  0 < C ∧ ∃ Q : Polynomial ℤ, Polynomial.C (C : ℝ) * P = Q.map (Int.castRingHom ℝ)

theorem ClearedBy.mk {C : ℕ} {P : Polynomial ℝ} (hC : 0 < C) (Q : Polynomial ℤ)
    (hQ : Polynomial.C (C : ℝ) * P = Q.map (Int.castRingHom ℝ)) : ClearedBy C P :=
  ⟨hC, Q, hQ⟩

theorem ClearedBy.pos {C : ℕ} {P : Polynomial ℝ} (h : ClearedBy C P) : 0 < C :=
  h.1

theorem ClearedBy.exists_int {C : ℕ} {P : Polynomial ℝ} (h : ClearedBy C P) :
    ∃ Q : Polynomial ℤ, Polynomial.C (C : ℝ) * P = Q.map (Int.castRingHom ℝ) :=
  h.2

theorem clearedBy_one : ClearedBy 1 (1 : Polynomial ℝ) :=
  ⟨one_pos, 1, by simp⟩

theorem clearedBy_intMap (Q : Polynomial ℤ) :
    ClearedBy 1 (Q.map (Int.castRingHom ℝ)) :=
  ⟨one_pos, Q, by simp⟩

theorem clearedBy_add {C₁ C₂ : ℕ} {P₁ P₂ : Polynomial ℝ}
    (h₁ : ClearedBy C₁ P₁) (h₂ : ClearedBy C₂ P₂) :
    ClearedBy (C₁ * C₂) (P₁ + P₂) := by
  obtain ⟨hC₁, Q₁, hQ₁⟩ := h₁
  obtain ⟨hC₂, Q₂, hQ₂⟩ := h₂
  refine ⟨Nat.mul_pos hC₁ hC₂, Polynomial.C (C₂ : ℤ) * Q₁ + Polynomial.C (C₁ : ℤ) * Q₂, ?_⟩
  push_cast
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.C_mul, mul_add]
  have e1 : Polynomial.C (C₁ : ℝ) * Polynomial.C (C₂ : ℝ) * P₁ =
      Polynomial.C (C₂ : ℝ) * (Polynomial.C (C₁ : ℝ) * P₁) := by ring
  have e2 : Polynomial.C (C₁ : ℝ) * Polynomial.C (C₂ : ℝ) * P₂ =
      Polynomial.C (C₁ : ℝ) * (Polynomial.C (C₂ : ℝ) * P₂) := by ring
  rw [e1, e2, hQ₁, hQ₂]
  simp

theorem clearedBy_sub {C₁ C₂ : ℕ} {P₁ P₂ : Polynomial ℝ}
    (h₁ : ClearedBy C₁ P₁) (h₂ : ClearedBy C₂ P₂) :
    ClearedBy (C₁ * C₂) (P₁ - P₂) := by
  obtain ⟨hC₁, Q₁, hQ₁⟩ := h₁
  obtain ⟨hC₂, Q₂, hQ₂⟩ := h₂
  refine ⟨Nat.mul_pos hC₁ hC₂, Polynomial.C (C₂ : ℤ) * Q₁ - Polynomial.C (C₁ : ℤ) * Q₂, ?_⟩
  push_cast
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.C_mul, mul_sub]
  have e1 : Polynomial.C (C₁ : ℝ) * Polynomial.C (C₂ : ℝ) * P₁ =
      Polynomial.C (C₂ : ℝ) * (Polynomial.C (C₁ : ℝ) * P₁) := by ring
  have e2 : Polynomial.C (C₁ : ℝ) * Polynomial.C (C₂ : ℝ) * P₂ =
      Polynomial.C (C₁ : ℝ) * (Polynomial.C (C₂ : ℝ) * P₂) := by ring
  rw [e1, e2, hQ₁, hQ₂]
  simp

theorem clearedBy_mul {C₁ C₂ : ℕ} {P₁ P₂ : Polynomial ℝ}
    (h₁ : ClearedBy C₁ P₁) (h₂ : ClearedBy C₂ P₂) :
    ClearedBy (C₁ * C₂) (P₁ * P₂) := by
  obtain ⟨hC₁, Q₁, hQ₁⟩ := h₁
  obtain ⟨hC₂, Q₂, hQ₂⟩ := h₂
  refine ⟨Nat.mul_pos hC₁ hC₂, Q₁ * Q₂, ?_⟩
  push_cast
  rw [Polynomial.map_mul, ← hQ₁, ← hQ₂, Polynomial.C_mul]
  ring

theorem clearedBy_pow {C : ℕ} {P : Polynomial ℝ}
    (h : ClearedBy C P) (k : ℕ) :
    ClearedBy (C ^ k) (P ^ k) := by
  obtain ⟨hC, Q, hQ⟩ := h
  refine ⟨pow_pos hC k, Q ^ k, ?_⟩
  rw [Polynomial.map_pow, ← hQ, mul_pow, ← Polynomial.C_pow]
  push_cast
  rfl

theorem clearedBy_divX {C : ℕ} {P : Polynomial ℝ} (h : ClearedBy C P) :
    ClearedBy C P.divX := by
  obtain ⟨hC, Q, hQ⟩ := h
  refine ⟨hC, Q.divX, ?_⟩
  ext k
  have hk := congrArg (fun f => f.coeff (k + 1)) hQ
  simpa [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_divX] using hk

theorem clearedBy_comp_int {C : ℕ} {P : Polynomial ℝ} (Q : Polynomial ℤ)
    (h : ClearedBy C P) :
    ClearedBy (C ^ Q.natDegree) ((Q.map (Int.castRingHom ℝ)).comp P) := by
  obtain ⟨hC, R, hR⟩ := h
  refine ⟨pow_pos hC Q.natDegree, ?_⟩
  refine ⟨∑ k ∈ Q.support,
      Polynomial.C (Q.coeff k * (C : ℤ) ^ (Q.natDegree - k)) * R ^ k, ?_⟩
  conv_lhs =>
    arg 2
    rw [Q.as_sum_support, Polynomial.map_sum, Polynomial.sum_comp]
  rw [Finset.mul_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, ← hR, mul_pow, ← Polynomial.C_pow]
  have hCsplit : ((C : ℝ) ^ Q.natDegree) = ((C : ℝ) ^ (Q.natDegree - k)) * ((C : ℝ) ^ k) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  simp only [Int.coe_castRingHom]
  push_cast
  rw [hCsplit, Polynomial.C_mul, Polynomial.C_mul]
  ring

theorem clearedBy_div_nat {a b : ℕ} (hb : 0 < b) :
    ClearedBy b (Polynomial.C ((a : ℝ) / b)) := by
  refine ⟨hb, Polynomial.C (a : ℤ), ?_⟩
  rw [Polynomial.map_C, ← Polynomial.C_mul, mul_div_cancel₀ _ (by positivity)]
  simp

theorem clearedBy_scale_div {C a b : ℕ} {P : Polynomial ℝ} (hb : 0 < b)
    (h : ClearedBy C P) :
    ClearedBy (b * C) (Polynomial.C ((a : ℝ) / b) * P) :=
  clearedBy_mul (clearedBy_div_nat hb) h

end Papers.arxiv_2207_09371
