module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "The number of
   nonunimodular roots of a reciprocal polynomial", arXiv:2203.07710,
   https://arxiv.org/abs/2203.07710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07710.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Erdős--Turán Discrepancy, Limit Ratio Existence, and Integral Formulas

This module formalizes:
- Theorem 1.1 (`thm_erdos_turan`, `LimitRatio.tex:221-225`): the Erdős--Turán angular discrepancy
  bound on `Polynomial.rootCountInInterval`.
- Theorem 2.1 (`thm_limit_tendsto`, `limitRatio_eq_limitRatioIntegral`, `thm_limit`,
  `LimitRatio.tex:232-345`): existence of the limit ratio $LC(P_{2n+2l}) = \lim_{n \to \infty}
  C(P_{2n+2l})$ and its exact integral value, covering both the non-degenerate case
  $|f_2| \not\equiv |E|$ and the degenerate case $|f_2| \equiv |E|$.
- Section 3 integral formulas (`limitRatio_eq_integral_nondegenerate`,
  `limitRatio_eq_unit_integral`, `limitRatio_eq_unit_integral_nondegenerate`), the Riemann-sum
  approximation (`tendsto_riemannSum_limitIndicator`), and a counterexample showing that the
  non-strict indicator integral fails in the degenerate case (`counterexample_eq_Cint_degenerate`).
-/

public section

namespace Papers.arxiv_2203_07710

open Polynomial Complex Real Finset Filter MeasureTheory
open scoped Topology BigOperators

/-! ### Theorem 1.1: Erdős--Turán Inequality -/

/-- Theorem 1.1 (`thmErdTur`, `LimitRatio.tex:221-225`, Erdős--Turán): for any complex polynomial
$F$ of degree $d \ge 1$ with $F(0) \ne 0$ and any $0 \le \alpha < \beta \le 2\pi$,
$$\left|\frac{N(F; \alpha, \beta)}{d} - \frac{\beta - \alpha}{2\pi}\right| \le
  \frac{16}{\sqrt{d}} \sqrt{\log L(F)}.$$ -/
theorem thm_erdos_turan {F : ℂ[X]} (h0 : F.coeff 0 ≠ 0) (hdeg : 1 ≤ F.natDegree)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 2 * Real.pi) :
    |(F.rootCountInInterval α β : ℝ) / (F.natDegree : ℝ) - (β - α) / (2 * Real.pi)| ≤
      (16 / Real.sqrt (F.natDegree : ℝ)) * Real.sqrt (Real.log F.erdosTuranRatio) := by
  have hd_pos : (0 : ℝ) < (F.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (F.natDegree : ℝ) := Real.sqrt_pos.mpr hd_pos
  have h1 := Polynomial.abs_rootCountInInterval_sub_le_erdosTuran h0 hα hαβ.le hβ
  have hlog_le : Real.log F.erdosTuranHeight ≤ Real.log F.erdosTuranRatio :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (Polynomial.one_le_erdosTuranHeight h0))
      F.erdosTuranHeight_le_erdosTuranRatio
  have hdiv : (F.rootCountInInterval α β : ℝ) / (F.natDegree : ℝ) - (β - α) / (2 * Real.pi) =
      ((F.rootCountInInterval α β : ℝ) - (F.natDegree : ℝ) * (β - α) / (2 * Real.pi)) /
        (F.natDegree : ℝ) := by field_simp
  have hratio : Real.sqrt (F.natDegree : ℝ) / (F.natDegree : ℝ) =
      1 / Real.sqrt (F.natDegree : ℝ) := by
    rw [div_eq_div_iff hd_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hd_pos.le]
  rw [hdiv, abs_div, abs_of_pos hd_pos]
  calc |(F.rootCountInInterval α β : ℝ) - (F.natDegree : ℝ) * (β - α) / (2 * Real.pi)| /
          (F.natDegree : ℝ)
      ≤ (16 * Real.sqrt ((F.natDegree : ℝ) * Real.log F.erdosTuranHeight)) /
          (F.natDegree : ℝ) := div_le_div_of_nonneg_right h1 hd_pos.le
    _ = (16 / Real.sqrt (F.natDegree : ℝ)) * Real.sqrt (Real.log F.erdosTuranHeight) := by
        rw [Real.sqrt_mul hd_pos.le]
        calc 16 * (Real.sqrt (F.natDegree : ℝ) * Real.sqrt (Real.log F.erdosTuranHeight)) /
                (F.natDegree : ℝ)
            = 16 * (Real.sqrt (F.natDegree : ℝ) / (F.natDegree : ℝ)) *
                Real.sqrt (Real.log F.erdosTuranHeight) := by ring
          _ = (16 / Real.sqrt (F.natDegree : ℝ)) * Real.sqrt (Real.log F.erdosTuranHeight) := by
                rw [hratio]; ring
    _ ≤ (16 / Real.sqrt (F.natDegree : ℝ)) * Real.sqrt (Real.log F.erdosTuranRatio) := by gcongr

/-! ### Auxiliary Algebraic Polynomial for Crossing Points $|E(t)| = |f_2(t)|$ -/

private noncomputable def centralPolyC (k : ℕ) (a : ℕ → ℤ) : ℂ[X] :=
  C (a 0 : ℂ) * X ^ k +
    ∑ j ∈ Finset.Icc 1 k, C (a j : ℂ) * (X ^ (k + j) + X ^ (k - j))

private noncomputable def crossingPoly (k l : ℕ) (a b : ℕ → ℤ) : ℂ[X] :=
  C 4 * X ^ (2 * max l k - l) * ((peripheralPoly l b).map (Int.castRingHom ℂ)) ^ 2 -
    X ^ (2 * max l k - 2 * k) * (centralPolyC k a) ^ 2

private lemma eval_exp_centralPolyC (k : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    (centralPolyC k a).eval (Complex.exp (t * Complex.I)) =
      -2 * Complex.exp ((k : ℝ) * t * Complex.I) * (centralCos k a t : ℂ) := by
  unfold centralPolyC
  rw [centralCos_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    ← Polynomial.coe_evalRingHom, map_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 k,
        (Polynomial.evalRingHom (Complex.exp (t * Complex.I)))
          (C (a j : ℂ) * (X ^ (k + j) + X ^ (k - j))) =
      2 * Complex.exp ((k : ℝ) * t * Complex.I) *
        ∑ j ∈ Finset.Icc 1 k, (a j : ℂ) * (Real.cos ((j : ℝ) * t) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_add, eval_pow, eval_X]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (↑(k + j) * (↑t * I)) =
        Complex.exp ((k : ℝ) * t * I) * Complex.exp (((j : ℝ) * t : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (↑(k - j) * (↑t * I)) =
        Complex.exp ((k : ℝ) * t * I) * Complex.exp (-(((j : ℝ) * t : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, Nat.cast_sub hjk]; congr 1; push_cast; ring
    rw [h1, h2]; ring
  rw [hsum, ← Complex.exp_nat_mul,
    show Complex.exp (↑k * (↑t * I)) = Complex.exp ((k : ℝ) * t * I) by congr 1; push_cast; ring]
  push_cast; ring

private lemma eval_exp_crossingPoly {k l : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (t : ℝ) :
    (crossingPoly k l a b).eval (Complex.exp (t * Complex.I)) =
      4 * Complex.exp (((2 * max l k : ℕ) : ℝ) * t * Complex.I) *
        ((envelope l b t ^ 2 - centralCos k a t ^ 2 : ℝ) : ℂ) := by
  unfold crossingPoly
  set M : ℕ := max l k
  have hlM : l ≤ 2 * M := by omega
  have hkM : 2 * k ≤ 2 * M := by omega
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [eval_exp_peripheralPoly hb t, eval_exp_centralPolyC k a t]
  have h1 : Complex.exp (t * I) ^ (2 * M - l) *
        (Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) * (envelope l b t : ℂ)) ^ 2 =
      Complex.exp (((2 * M : ℕ) : ℝ) * t * I) * ((envelope l b t : ℂ) ^ 2) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [Nat.cast_sub hlM]; push_cast; ring
  have h2 : Complex.exp (t * I) ^ (2 * M - 2 * k) *
        (-2 * Complex.exp ((k : ℝ) * t * I) * (centralCos k a t : ℂ)) ^ 2 =
      4 * Complex.exp (((2 * M : ℕ) : ℝ) * t * I) * ((centralCos k a t : ℂ) ^ 2) := by
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hmul : Complex.exp (↑(2 * M - 2 * k) * (↑t * I)) *
          ((-2 : ℂ) ^ 2 * Complex.exp (((2 : ℕ) : ℂ) * ((k : ℝ) * t * I)) *
            (centralCos k a t : ℂ) ^ 2) =
        4 * (Complex.exp (↑(2 * M - 2 * k) * (↑t * I)) *
          Complex.exp (((2 : ℕ) : ℂ) * ((k : ℝ) * t * I))) * (centralCos k a t : ℂ) ^ 2 := by ring
    rw [hmul, ← Complex.exp_add]
    congr 3; rw [Nat.cast_sub hkM]; push_cast; ring
  have h1' : (4 : ℂ) * Complex.exp (t * I) ^ (2 * M - l) *
        (Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) * (envelope l b t : ℂ)) ^ 2 =
      4 * (Complex.exp (t * I) ^ (2 * M - l) *
        (Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) * (envelope l b t : ℂ)) ^ 2) := by ring
  rw [h1', h1, h2]; push_cast; ring

private lemma eval_exp_crossingPoly_eq_zero_iff {k l : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (t : ℝ) :
    (crossingPoly k l a b).eval (Complex.exp (t * Complex.I)) = 0 ↔
      |envelope l b t| = |centralCos k a t| := by
  rw [eval_exp_crossingPoly hb t]
  have hne : (4 : ℂ) * Complex.exp (((2 * max l k : ℕ) : ℝ) * t * Complex.I) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [mul_eq_zero, or_iff_right hne, Complex.ofReal_eq_zero, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

private lemma exp_mul_I_injOn_Ico :
    Set.InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) (Set.Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  have h1 := Polynomial.angleTwoPi_eq_of_eq_mul_exp (z := Complex.exp ((t₁ : ℂ) * Complex.I))
    (r := 1) one_pos ht₁.1 ht₁.2 (by simp)
  have h2 := Polynomial.angleTwoPi_eq_of_eq_mul_exp (z := Complex.exp ((t₂ : ℂ) * Complex.I))
    (r := 1) one_pos ht₂.1 ht₂.2 (by simp)
  rw [← h1, ← h2, heq]

/-! ### Degenerate Case: $|E(t)| \equiv |f_2(t)|$ -/

private lemma peripheralPoly_map_coeff_zero {l : ℕ} {b : ℕ → ℤ} :
    ((peripheralPoly l b).map (Int.castRingHom ℂ)).coeff 0 = (b 0 : ℂ) := by
  rw [Polynomial.coeff_map, peripheralPoly_eq, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hne; rw [coeff_C_mul_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd h.symm hne
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos l)) h0

private lemma neg_seqPolyRight_map_eq_X_pow_mul_centralPolyC {k l n : ℕ} {a : ℕ → ℤ}
    (hkn : k ≤ n + l) :
    -((seqPolyRight k l a n).map (Int.castRingHom ℂ)) = X ^ (n + l - k) * centralPolyC k a := by
  rw [seqPolyRight_eq, Polynomial.map_neg, neg_neg]
  unfold centralPolyC
  rw [mul_add, Polynomial.map_add, Polynomial.map_sum, Finset.mul_sum]
  congr 1
  · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom]
    rw [← mul_assoc, mul_comm (X ^ (n + l - k)), mul_assoc, ← pow_add,
      show n + l - k + k = n + l by omega]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Int.coe_castRingHom]
    calc C (a j : ℂ) * (X ^ (n + l + j) + X ^ (n + l - j))
        = C (a j : ℂ) * (X ^ (n + l - k) * X ^ (k + j) + X ^ (n + l - k) * X ^ (k - j)) := by
          rw [← pow_add, ← pow_add, show n + l - k + (k + j) = n + l + j by omega,
            show n + l - k + (k - j) = n + l - j by omega]
      _ = X ^ (n + l - k) * (C (a j : ℂ) * (X ^ (k + j) + X ^ (k - j))) := by ring

private lemma unimodularRootCount_X_pow_add_unit {m : ℕ} (hm : 1 ≤ m) {ε : ℂ} (hε : ‖ε‖ = 1) :
    @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _)
      ((X ^ m + C ε : ℂ[X]).roots) = m := by
  have hdeg_lt : (C ε : ℂ[X]).degree < (X ^ m : ℂ[X]).degree :=
    Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast hm)
  have hmon : (X ^ m + C ε : ℂ[X]).Monic := (Polynomial.monic_X_pow m).add_of_left hdeg_lt
  have hdeg : (X ^ m + C ε : ℂ[X]).natDegree = m := by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt),
      Polynomial.natDegree_X_pow]
  have hcard : (X ^ m + C ε : ℂ[X]).roots.card = m :=
    (IsAlgClosed.splits (X ^ m + C ε : ℂ[X])).natDegree_eq_card_roots.symm.trans hdeg
  have hall : ∀ z ∈ (X ^ m + C ε : ℂ[X]).roots, ‖z‖ = 1 := by
    intro z hz
    have hrt : (X ^ m + C ε : ℂ[X]).eval z = 0 := (Polynomial.mem_roots hmon.ne_zero).mp hz
    simp only [eval_add, eval_pow, eval_X, eval_C] at hrt
    have hnorm : ‖z‖ ^ m = 1 := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_left hrt, norm_neg, hε]
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact absurd hnorm (ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt (by omega)))
    · exact heq
    · exact absurd hnorm (ne_of_gt (one_lt_pow₀ hgt (by omega)))
  have hcount : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ = 1) →
      @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _) s = s.card := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.countP_cons, Multiset.card_cons, hs a (Multiset.mem_cons_self _ _),
        ↓reduceIte, ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)]
  rw [hcount _ hall, hcard]

private lemma degenerate_tendsto_zero {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) (hH : crossingPoly k l a b = 0) :
    Filter.Tendsto
      (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)))
      Filter.atTop (𝓝 (limitRatioIntegral k l a b)) := by
  have hall_eq : ∀ t : ℝ, |envelope l b t| = |centralCos k a t| := fun t ↦
    (eval_exp_crossingPoly_eq_zero_iff hb t).mp (by rw [hH, eval_zero])
  have hint0 : limitRatioIntegral k l a b = 0 := by
    rw [limitRatioIntegral_eq]
    have hfun : limitIndicatorStrict k l a b = fun _ ↦ (0 : ℝ) := by
      ext t; rw [limitIndicatorStrict_eq, hall_eq t]; simp
    rw [hfun, intervalIntegral.integral_zero, mul_zero]
  rw [hint0]
  set Q : ℂ[X] := (peripheralPoly l b).map (Int.castRingHom ℂ)
  set R0 : ℂ[X] := centralPolyC k a
  set M : ℕ := max l k
  have hpoly_eq : C 4 * X ^ (2 * M - l) * Q ^ 2 = X ^ (2 * M - 2 * k) * R0 ^ 2 :=
    sub_eq_zero.mp hH
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [peripheralPoly_map_coeff_zero, hb 0 (Nat.zero_le l), Nat.sub_zero]
    exact Int.cast_ne_zero.mpr hbl
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  have hQ2_c0 : (Q ^ 2).coeff 0 ≠ 0 := by
    rw [sq, Polynomial.mul_coeff_zero]; exact mul_ne_zero hQ0 hQ0
  have hQ2_ne : Q ^ 2 ≠ 0 := fun h ↦ hQ2_c0 (by simp [h])
  have hC4X_ne : C (4 : ℂ) * X ^ (2 * M - l) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ X_ne_zero)
  have hR0_ne : R0 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega), mul_zero] at hpoly_eq
    exact mul_ne_zero hC4X_ne hQ2_ne hpoly_eq
  have hLHS_td : (C 4 * X ^ (2 * M - l) * Q ^ 2).natTrailingDegree = 2 * M - l := by
    rw [Polynomial.natTrailingDegree_mul hC4X_ne hQ2_ne,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hQ2_c0), add_zero,
      Polynomial.natTrailingDegree_mul (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ X_ne_zero),
      Polynomial.natTrailingDegree_C, zero_add, Polynomial.natTrailingDegree_X_pow]
  have hRHS_td : (X ^ (2 * M - 2 * k) * R0 ^ 2).natTrailingDegree =
      (2 * M - 2 * k) + 2 * R0.natTrailingDegree := by
    rw [Polynomial.natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero 2 hR0_ne),
      Polynomial.natTrailingDegree_X_pow, sq, Polynomial.natTrailingDegree_mul hR0_ne hR0_ne]
    ring
  have htd_eq : 2 * M - l = (2 * M - 2 * k) + 2 * R0.natTrailingDegree := by
    rw [← hLHS_td, ← hRHS_td, hpoly_eq]
  have hl_M : l ≤ M := le_max_left l k
  have hk_M : k ≤ M := le_max_right l k
  set m0 : ℕ := k - R0.natTrailingDegree
  have hl_eq : l = 2 * m0 := by dsimp only [m0]; omega
  have hsq : (C 2 * X ^ (M - m0) * Q) ^ 2 = (X ^ (M - k) * R0) ^ 2 := by
    have h4 : (C (2 : ℂ)) ^ 2 = C 4 := by rw [← map_pow]; norm_num
    have h1 : (C 2 * X ^ (M - m0) * Q) ^ 2 = C 4 * X ^ (2 * M - l) * Q ^ 2 := by
      calc (C 2 * X ^ (M - m0) * Q) ^ 2 = (C 2) ^ 2 * (X ^ (M - m0)) ^ 2 * Q ^ 2 := by ring
        _ = C 4 * X ^ (2 * M - l) * Q ^ 2 := by
            rw [h4, ← pow_mul, mul_comm (M - m0), show 2 * (M - m0) = 2 * M - l by omega]
    have h2 : (X ^ (M - k) * R0) ^ 2 = X ^ (2 * M - 2 * k) * R0 ^ 2 := by
      calc (X ^ (M - k) * R0) ^ 2 = (X ^ (M - k)) ^ 2 * R0 ^ 2 := by ring
        _ = X ^ (2 * M - 2 * k) * R0 ^ 2 := by
            rw [← pow_mul, mul_comm (M - k), show 2 * (M - k) = 2 * M - 2 * k by omega]
    rw [h1, h2, hpoly_eq]
  have hsign : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      X ^ (M - k) * R0 = C ε * (C 2 * X ^ (M - m0) * Q) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨1, Or.inl rfl, by simp [hpos]⟩
    · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, neg_one_mul, hneg, neg_neg]⟩
  rcases hsign with ⟨ε, hε, hrel⟩
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_norm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hbound : ∀ n : ℕ, M < n →
      0 ≤ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)) ∧
      nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)) ≤
        (l : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ) := by
    intro n hn
    set P : ℂ[X] := (seqPoly k l a b n).map (Int.castRingHom ℂ)
    have hkn : k < n := lt_of_le_of_lt hk_M hn
    have hdeg : P.natDegree = 2 * n + 2 * l := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, seqPoly_natDegree hkn hbl]
    have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
    have hfac : P = Q * (X ^ (n + m0) + C ε) ^ 2 := by
      have hleft : (seqPolyLeft l b n).map (Int.castRingHom ℂ) =
          (X ^ (2 * n + 2 * m0) + 1) * Q := by
        rw [seqPolyLeft_eq_mul_peripheralPoly hb n, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          show 2 * n + l = 2 * n + 2 * m0 by omega]
      have hright : -((seqPolyRight k l a n).map (Int.castRingHom ℂ)) =
          C ε * C 2 * X ^ (n + m0) * Q := by
        rw [neg_seqPolyRight_map_eq_X_pow_mul_centralPolyC (by omega)]
        calc X ^ (n + l - k) * R0
            = X ^ (n + 2 * m0 - M) * (X ^ (M - k) * R0) := by
              rw [show n + l - k = (n + 2 * m0 - M) + (M - k) by omega, pow_add, mul_assoc]
          _ = C ε * C 2 * (X ^ (n + 2 * m0 - M) * X ^ (M - m0)) * Q := by rw [hrel]; ring
          _ = C ε * C 2 * X ^ (n + m0) * Q := by
              rw [← pow_add, show (n + 2 * m0 - M) + (M - m0) = n + m0 by omega]
      have hsub : P = (seqPolyLeft l b n).map (Int.castRingHom ℂ) +
          -((seqPolyRight k l a n).map (Int.castRingHom ℂ)) := by
        dsimp only [P]; rw [seqPoly_eq, Polynomial.map_sub, sub_eq_add_neg]
      rw [hsub, hleft, hright]
      have hsqX : (X ^ (n + m0) : ℂ[X]) ^ 2 = X ^ (2 * n + 2 * m0) := by
        rw [← pow_mul]; congr 1; omega
      have hCe2 : (C ε : ℂ[X]) ^ 2 = 1 := by rw [← map_pow, hε_sq, map_one]
      calc (X ^ (2 * n + 2 * m0) + 1) * Q + C ε * C 2 * X ^ (n + m0) * Q
          = Q * ((X ^ (n + m0)) ^ 2 + 2 * X ^ (n + m0) * C ε + (C ε) ^ 2) := by
            rw [hsqX, hCe2, map_ofNat C 2]; ring
        _ = Q * (X ^ (n + m0) + C ε) ^ 2 := by ring
    have hfac_ne : X ^ (n + m0) + C ε ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega), mul_zero] at hfac; exact hP_ne hfac
    have hU_ge : 2 * n + l ≤ unimodularRootCount P := by
      have hroots : P.roots =
          Q.roots + (X ^ (n + m0) + C ε).roots + (X ^ (n + m0) + C ε).roots := by
        rw [hfac, Polynomial.roots_mul (mul_ne_zero hQ_ne (pow_ne_zero 2 hfac_ne)),
          sq, Polynomial.roots_mul (mul_ne_zero hfac_ne hfac_ne), add_assoc]
      rw [unimodularRootCount_eq, hroots, Multiset.countP_add, Multiset.countP_add,
        unimodularRootCount_X_pow_add_unit (by omega : 1 ≤ n + m0) hε_norm]
      omega
    refine ⟨by rw [nonunimodularRatio_eq]; positivity, ?_⟩
    rw [nonunimodularRatio_eq_one_sub_unimodular (by omega), hdeg]
    have hden_pos : (0 : ℝ) < ((2 * n + 2 * l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hU_cast : ((2 * n + l : ℕ) : ℝ) ≤ (unimodularRootCount P : ℝ) := by exact_mod_cast hU_ge
    rw [le_div_iff₀ hden_pos, sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']
    push_cast at hU_cast ⊢; linarith
  have hden : Filter.Tendsto (fun n : ℕ ↦ ((2 * n + 2 * l : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by exact_mod_cast (by omega : n ≤ 2 * n + 2 * l))
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    ((tendsto_const_nhds (x := (l : ℝ))).div_atTop hden) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop M] with n hn using (hbound n hn).1
  · filter_upwards [Filter.eventually_gt_atTop M] with n hn using (hbound n hn).2

/-! ### Finite Crossing Partition in the Non-Degenerate Case -/

private structure CrossingPartition (k l : ℕ) (a b : ℕ → ℤ) where
  p : ℕ
  hp : 1 ≤ p
  pts : ℕ → ℝ
  pts_zero : pts 0 = 0
  pts_last : pts p = 2 * Real.pi
  strictMono : ∀ {i j}, i < j → j ≤ p → pts i < pts j
  J_uni : Finset ℕ
  J_uni_sub : J_uni ⊆ Finset.range p
  on_J_uni : ∀ i ∈ J_uni, ∀ t ∈ Set.Ioo (pts i) (pts (i + 1)),
    |centralCos k a t| < |envelope l b t|
  on_not_J_uni : ∀ i ∈ Finset.range p, i ∉ J_uni → ∀ t ∈ Set.Ioo (pts i) (pts (i + 1)),
    |envelope l b t| < |centralCos k a t|

private lemma CrossingPartition.pts_mono {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.p) :
    P.pts i ≤ P.pts j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (P.strictMono h hj).le)

private lemma CrossingPartition.pts_nonneg {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) {i : ℕ} (hi : i ≤ P.p) : 0 ≤ P.pts i := by
  rw [← P.pts_zero]; exact P.pts_mono (Nat.zero_le i) hi

private lemma CrossingPartition.pts_le_two_pi {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) {i : ℕ} (hi : i ≤ P.p) : P.pts i ≤ 2 * Real.pi := by
  rw [← P.pts_last]; exact P.pts_mono hi le_rfl

private lemma CrossingPartition.mem_Icc_cases {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2 * Real.pi) :
    (∃ j ∈ Finset.range (P.p + 1), θ = P.pts j) ∨
      (∃ i ∈ Finset.range P.p, θ ∈ Set.Ioo (P.pts i) (P.pts (i + 1))) := by
  by_cases hpt : ∃ j ∈ Finset.range (P.p + 1), θ = P.pts j
  · exact Or.inl hpt
  · right
    have haux : ∀ m : ℕ, m ≤ P.p → θ ≤ P.pts m →
        ∃ i < m, θ ∈ Set.Ioo (P.pts i) (P.pts (i + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _ hle; rw [P.pts_zero] at hle
        exact absurd ⟨0, Finset.mem_range.mpr (by omega), by rw [P.pts_zero]; linarith⟩ hpt
      | succ m ih =>
        intro hm hle
        by_cases hprev : θ ≤ P.pts m
        · rcases ih (by omega) hprev with ⟨i, hi, hio⟩; exact ⟨i, by omega, hio⟩
        · exact ⟨m, Nat.lt_succ_self m, not_le.mp hprev,
            lt_of_le_of_ne hle fun heq ↦ hpt ⟨m + 1, Finset.mem_range.mpr (by omega), heq⟩⟩
    rcases haux P.p le_rfl (by rw [P.pts_last]; exact h2) with ⟨i, hi, hio⟩
    exact ⟨i, Finset.mem_range.mpr hi, hio⟩

private lemma exists_crossingPartition {k l : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (hH : crossingPoly k l a b ≠ 0) :
    Nonempty (CrossingPartition k l a b) := by
  classical
  let Z : Set ℝ := {t ∈ Set.Icc 0 (2 * Real.pi) | |envelope l b t| = |centralCos k a t|}
  have hZ0_fin : (Z ∩ Set.Ico 0 (2 * Real.pi)).Finite := by
    refine Set.Finite.of_finite_image ?_ (exp_mul_I_injOn_Ico.mono Set.inter_subset_right)
    refine ((crossingPoly k l a b).roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨t, ⟨⟨_, hteq⟩, _⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hH, Polynomial.IsRoot]
    exact (eval_exp_crossingPoly_eq_zero_iff hb t).mpr hteq
  have hZ_fin : Z.Finite :=
    (hZ0_fin.union (Set.finite_singleton (2 * Real.pi))).subset fun t ht ↦
      (eq_or_lt_of_le ht.1.2).elim (fun h2 ↦ Or.inr (Set.mem_singleton_iff.mpr h2))
        (fun hlt ↦ Or.inl ⟨ht, ht.1.1, hlt⟩)
  have hS_fin : (Z ∪ {0, 2 * Real.pi}).Finite :=
    hZ_fin.union ((Set.finite_singleton 0).union (Set.finite_singleton (2 * Real.pi)))
  let S : Finset ℝ := hS_fin.toFinset
  have h0S : (0 : ℝ) ∈ S := hS_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have h2S : 2 * Real.pi ∈ S := hS_fin.mem_toFinset.mpr (Or.inr (Or.inr rfl))
  have hS_sub : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun x hx ↦ by
    rcases hS_fin.mem_toFinset.mp hx with hxZ | rfl | rfl
    · exact hxZ.1
    · exact ⟨le_rfl, Real.two_pi_pos.le⟩
    · exact ⟨Real.two_pi_pos.le, le_rfl⟩
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun _ ↦ Finset.mem_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij)
        (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hL_nodup).mp heq) (Nat.ne_of_lt hij))
  have hlen : 2 ≤ L.length := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h0S
      · rw [Finset.mem_singleton.mp hx2]; exact h2S
    have hcard : 2 ≤ S.card := by
      rw [← Finset.card_pair Real.two_pi_pos.ne]; exact Finset.card_le_card hsub
    simpa [L] using hcard
  let p : ℕ := L.length - 1
  have hp : 1 ≤ p := by omega
  let pts : ℕ → ℝ := fun i ↦ if h : i < L.length then L[i] else 2 * Real.pi
  have hstrict : ∀ {i j}, i < j → j ≤ p → pts i < pts j := by
    intro i j hij hj
    have hiL : i < L.length := by omega
    have hjL : j < L.length := by omega
    simp only [pts, hiL, hjL, ↓reduceDIte]
    exact List.pairwise_iff_getElem.mp hL_lt i j hiL hjL hij
  have hpts0 : pts 0 = 0 := by
    rcases List.mem_iff_getElem.mp ((hL_mem 0).mpr h0S) with ⟨idx, hidx, hval⟩
    have h0len : 0 < L.length := by omega
    have hge : (0 : ℝ) ≤ L[0] := (hS_sub L[0] ((hL_mem _).mp (List.getElem_mem h0len))).1
    have hle : L[0] ≤ (0 : ℝ) := (Nat.eq_zero_or_pos idx).elim (fun h ↦ h ▸ hval.le) fun hpos ↦ by
      rw [← hval]; exact (List.pairwise_iff_getElem.mp hL_lt 0 idx h0len hidx hpos).le
    simp only [pts, h0len, ↓reduceDIte]; linarith
  have hptsp : pts p = 2 * Real.pi := by
    rcases List.mem_iff_getElem.mp ((hL_mem _).mpr h2S) with ⟨idx, hidx, hval⟩
    have hplen : p < L.length := by omega
    have hle : L[p] ≤ 2 * Real.pi := (hS_sub L[p] ((hL_mem _).mp (List.getElem_mem hplen))).2
    have hge : 2 * Real.pi ≤ L[p] :=
      (eq_or_lt_of_le (show idx ≤ p by omega)).elim (fun h ↦ h ▸ hval.ge) fun hlt ↦ by
        rw [← hval]; exact (List.pairwise_iff_getElem.mp hL_lt idx p hidx hplen hlt).le
    simp only [pts, hplen, ↓reduceDIte]; linarith
  have hmono : ∀ {i j}, i ≤ j → j ≤ p → pts i ≤ pts j := fun hij hj ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict h hj).le)
  have hno_cross : ∀ i < p, ∀ t ∈ Set.Ioo (pts i) (pts (i + 1)),
      |envelope l b t| ≠ |centralCos k a t| := by
    intro i hi t ht heq
    have ht0 : 0 ≤ t := by linarith [hpts0, hmono (Nat.zero_le i) (by omega), ht.1]
    have ht2 : t ≤ 2 * Real.pi := by linarith [hptsp, hmono (show i + 1 ≤ p by omega) le_rfl, ht.2]
    have htS : t ∈ S := hS_fin.mem_toFinset.mpr (Or.inl ⟨⟨ht0, ht2⟩, heq⟩)
    rcases List.mem_iff_getElem.mp ((hL_mem t).mpr htS) with ⟨idx, hidx, hval⟩
    have hpts_idx : pts idx = t := by simp only [pts, hidx, ↓reduceDIte]; exact hval
    rcases le_or_gt idx i with hle | hgt
    · linarith [hmono hle (by omega), ht.1]
    · linarith [hmono (show i + 1 ≤ idx by omega) (by omega), ht.2]
  let g : ℝ → ℝ := fun t ↦ |centralCos k a t| - |envelope l b t|
  have hg_cont : Continuous g :=
    (continuous_centralCos k a).abs.sub (continuous_envelope l b).abs
  have hsame : ∀ i < p, ∀ u ∈ Set.Ioo (pts i) (pts (i + 1)),
      ∀ v ∈ Set.Ioo (pts i) (pts (i + 1)), g u < 0 → g v < 0 := by
    intro i hi u hu v hv hgu
    have hno0 : ∀ s ∈ Set.Ioo (pts i) (pts (i + 1)), g s ≠ 0 := fun s hs h0 ↦
      hno_cross i hi s hs (sub_eq_zero.mp h0).symm
    by_contra hgv
    have hgv_pos : 0 < g v := lt_of_le_of_ne (not_lt.mp hgv) (Ne.symm (hno0 v hv))
    rcases le_total u v with huv | hvu
    · rcases intermediate_value_Icc huv hg_cont.continuousOn ⟨hgu.le, hgv_pos.le⟩ with ⟨c, hc, hgc⟩
      exact hno0 c ⟨lt_of_lt_of_le hu.1 hc.1, lt_of_le_of_lt hc.2 hv.2⟩ hgc
    · rcases intermediate_value_Icc' hvu hg_cont.continuousOn ⟨hgu.le, hgv_pos.le⟩ with ⟨c, hc, hgc⟩
      exact hno0 c ⟨lt_of_lt_of_le hv.1 hc.1, lt_of_le_of_lt hc.2 hu.2⟩ hgc
  let J_uni : Finset ℕ := (Finset.range p).filter fun i ↦ g ((pts i + pts (i + 1)) / 2) < 0
  refine ⟨⟨p, hp, pts, hpts0, hptsp, hstrict, J_uni, Finset.filter_subset _ _, ?_, ?_⟩⟩
  · intro i hi t ht
    have hi' := Finset.mem_filter.mp hi
    have hip : i < p := Finset.mem_range.mp hi'.1
    have hlt := hstrict (Nat.lt_succ_self i) (by omega)
    exact sub_neg.mp (hsame i hip _ ⟨by linarith, by linarith⟩ t ht hi'.2)
  · intro i hi hni t ht
    have hip : i < p := Finset.mem_range.mp hi
    have hlt := hstrict (Nat.lt_succ_self i) (by omega)
    have hmid : (pts i + pts (i + 1)) / 2 ∈ Set.Ioo (pts i) (pts (i + 1)) :=
      ⟨by linarith, by linarith⟩
    have hmid_ge : 0 ≤ g ((pts i + pts (i + 1)) / 2) :=
      not_lt.mp fun hlt' ↦ hni (Finset.mem_filter.mpr ⟨hi, hlt'⟩)
    by_contra hnot
    have hgt_neg : g t < 0 := lt_of_le_of_ne (sub_nonpos.mpr (not_lt.mp hnot))
      (fun h0 ↦ hno_cross i hip t ht (sub_eq_zero.mp h0).symm)
    exact absurd (hsame i hip t ht _ hmid hgt_neg) (not_lt_of_ge hmid_ge)

/-! ### Partition Integral Identities -/

private lemma integral_const_of_Ioo {α β c : ℝ} (hab : α ≤ β) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioo α β, f t = c) :
    IntervalIntegrable f volume α β ∧ ∫ t in α..β, f t = c * (β - α) := by
  have hdiff : (Set.Ioc α β \ Set.Ioo α β) ⊆ {β} := by
    rintro t ⟨⟨h1, h2⟩, hno⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm h2 (not_lt.mp fun hlt ↦ hno ⟨h1, hlt⟩))
  have hae_vol : ∀ᵐ t ∂volume, t ∈ Set.Ioc α β → f t = c := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff volume_singleton)] with t hnot ht
    exact hf t (by by_contra hno; exact hnot ⟨ht, hno⟩)
  have hae_rest : ∀ᵐ t ∂volume.restrict (Set.Ioc α β), f t = c :=
    (ae_restrict_iff' measurableSet_Ioc).mpr hae_vol
  have hint_c : Integrable (fun _ : ℝ ↦ c) (volume.restrict (Set.Ioc α β)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hint_c.congr (hae_rest.mono fun _ h ↦ h.symm)), ?_⟩
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hae_vol,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma CrossingPartition.integral_indicator {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) {f : ℝ → ℝ}
    (hf_uni : ∀ i ∈ P.J_uni, ∀ t ∈ Set.Ioo (P.pts i) (P.pts (i + 1)), f t = 0)
    (hf_non : ∀ i ∈ Finset.range P.p, i ∉ P.J_uni →
      ∀ t ∈ Set.Ioo (P.pts i) (P.pts (i + 1)), f t = 1) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t =
      1 - (2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i) := by
  have hsub : ∀ i ∈ Finset.range P.p,
      IntervalIntegrable f volume (P.pts i) (P.pts (i + 1)) ∧
      ∫ t in (P.pts i)..(P.pts (i + 1)), f t =
        if i ∈ P.J_uni then 0 else P.pts (i + 1) - P.pts i := by
    intro i hi
    have hip : i < P.p := Finset.mem_range.mp hi
    have hle : P.pts i ≤ P.pts (i + 1) := (P.strictMono (Nat.lt_succ_self i) (by omega)).le
    by_cases hmem : i ∈ P.J_uni
    · simpa [hmem] using integral_const_of_Ioo hle (hf_uni i hmem)
    · simpa [hmem] using integral_const_of_Ioo hle (hf_non i hi hmem)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (fun i hi ↦ (hsub i (Finset.mem_range.mpr hi)).1)
  rw [P.pts_zero, P.pts_last] at hsum
  rw [← hsum]
  have hsum_val : ∑ i ∈ Finset.range P.p, ∫ t in (P.pts i)..(P.pts (i + 1)), f t =
      2 * Real.pi - ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i) := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range P.p)
      (· ∈ P.J_uni) (fun i ↦ P.pts (i + 1) - P.pts i)
    rw [Finset.sum_range_sub P.pts P.p, P.pts_zero, P.pts_last, sub_zero,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr P.J_uni_sub] at hadd
    calc ∑ i ∈ Finset.range P.p, ∫ t in (P.pts i)..(P.pts (i + 1)), f t
        = ∑ i ∈ Finset.range P.p, (if i ∈ P.J_uni then (0 : ℝ) else P.pts (i + 1) - P.pts i) :=
          Finset.sum_congr rfl fun i hi ↦ (hsub i hi).2
      _ = ∑ i ∈ (Finset.range P.p).filter (· ∉ P.J_uni), (P.pts (i + 1) - P.pts i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∈ P.J_uni <;> simp [h]
      _ = 2 * Real.pi - ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i) := by linarith
  rw [hsum_val, mul_sub, inv_mul_cancel₀ Real.two_pi_pos.ne']

private lemma CrossingPartition.limitRatioIntegral_formula {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) :
    limitRatioIntegral k l a b =
      1 - (2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i) := by
  rw [limitRatioIntegral_eq]
  refine P.integral_indicator (fun i hi t ht ↦ ?_) (fun i hi hni t ht ↦ ?_)
  · rw [limitIndicatorStrict_eq, ite_eq_right_iff]; intro hlt; linarith [P.on_J_uni i hi t ht]
  · rw [limitIndicatorStrict_eq, ite_eq_left_iff]
    exact fun hle ↦ absurd (P.on_not_J_uni i hi hni t ht) hle

private lemma CrossingPartition.integral_limitIndicator_formula {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicator k l a b t =
      limitRatioIntegral k l a b := by
  rw [P.limitRatioIntegral_formula]
  refine P.integral_indicator (fun i hi t ht ↦ ?_) (fun i hi hni t ht ↦ ?_)
  · rw [limitIndicator_eq, ite_eq_right_iff]; intro hle; linarith [P.on_J_uni i hi t ht]
  · rw [limitIndicator_eq, ite_eq_left_iff]
    exact fun h ↦ absurd (P.on_not_J_uni i hi hni t ht).le h

/-! ### Upper and Lower Bounds on Unimodular Root Counts -/

private lemma multiset_countP_le_sum_or {α ι₁ ι₂ : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p]
    (A : Finset ι₁) (q : ι₁ → α → Prop) [∀ i, DecidablePred (q i)]
    (B : Finset ι₂) (r : ι₂ → α → Prop) [∀ j, DecidablePred (r j)]
    (hcov : ∀ x ∈ s, p x → (∃ i ∈ A, q i x) ∨ (∃ j ∈ B, r j x)) :
    s.countP p ≤ (∑ i ∈ A, s.countP (q i)) + ∑ j ∈ B, s.countP (r j) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hih := ih fun x hx hpx ↦ hcov x (Multiset.mem_cons_of_mem hx) hpx
    simp only [Multiset.countP_cons, Finset.sum_add_distrib]
    by_cases hpa : p a
    · simp only [hpa, ↓reduceIte]
      rcases hcov a (Multiset.mem_cons_self _ _) hpa with ⟨i0, hi0, hqi0⟩ | ⟨j0, hj0, hrj0⟩
      · have h1 : 1 ≤ ∑ i ∈ A, (if q i a then 1 else 0) :=
          calc 1 = (if q i0 a then 1 else 0) := by simp [hqi0]
            _ ≤ ∑ i ∈ A, (if q i a then 1 else 0) :=
              Finset.single_le_sum (f := fun i ↦ if q i a then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hi0
        omega
      · have h2 : 1 ≤ ∑ j ∈ B, (if r j a then 1 else 0) :=
          calc 1 = (if r j0 a then 1 else 0) := by simp [hrj0]
            _ ≤ ∑ j ∈ B, (if r j a then 1 else 0) :=
              Finset.single_le_sum (f := fun j ↦ if r j a then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hj0
        omega
    · simp only [hpa, ↓reduceIte]; omega

private lemma CrossingPartition.unimodular_upper_bound {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, k < n →
      (unimodularRootCount ((seqPoly k l a b n).map (Int.castRingHom ℂ)) : ℝ) /
          ((2 * n + 2 * l : ℕ) : ℝ) ≤
        (2 * Real.pi)⁻¹ * (∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
          C / Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := by
  classical
  set B_et : ℝ :=
    (2 * (∑ j ∈ Finset.range (l + 1), |(b j : ℝ)|) + |(a 0 : ℝ)| +
      2 * (∑ j ∈ Finset.Icc 1 k, |(a j : ℝ)|)) / |(b l : ℝ)|
  set C_et : ℝ := 16 * Real.sqrt (Real.log B_et)
  refine ⟨((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) * C_et, by positivity, fun n hn ↦ ?_⟩
  set Pn : ℂ[X] := (seqPoly k l a b n).map (Int.castRingHom ℂ)
  have hdeg : Pn.natDegree = 2 * n + 2 * l := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, seqPoly_natDegree hn hbl]
  have hc0 : Pn.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, seqPoly_coeff_zero hn]; exact Int.cast_ne_zero.mpr hbl
  have hPn_ne : Pn ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hcov : unimodularRootCount Pn ≤
      (∑ i ∈ P.J_uni, Pn.rootCountInInterval (P.pts i) (P.pts (i + 1))) +
        ∑ j ∈ Finset.range (P.p + 1), Pn.rootCountInInterval (P.pts j) (P.pts j) := by
    rw [unimodularRootCount_eq]; simp_rw [Polynomial.rootCountInInterval_def]
    refine @multiset_countP_le_sum_or ℂ ℕ ℕ Pn.roots (fun z ↦ ‖z‖ = 1) (Classical.decPred _)
      P.J_uni (fun i z ↦ Polynomial.angleTwoPi z ∈ Set.Icc (P.pts i) (P.pts (i + 1)))
      (fun _ ↦ Classical.decPred _)
      (Finset.range (P.p + 1)) (fun j z ↦ Polynomial.angleTwoPi z ∈ Set.Icc (P.pts j) (P.pts j))
      (fun _ ↦ Classical.decPred _) ?_
    intro z hz hnorm
    set θ : ℝ := Polynomial.angleTwoPi z
    have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
      have := Polynomial.norm_mul_exp_angleTwoPi_mul_I z
      rw [hnorm, Complex.ofReal_one, one_mul] at this; exact this.symm
    have hcos_eq := (eval_exp_seqPoly_eq_zero_iff (k := k) (n := n) hb (by omega) θ).mp
      (by rw [← hz_eq]; exact (Polynomial.mem_roots hPn_ne).mp hz)
    have hle_env : |centralCos k a θ| ≤ |envelope l b θ| := by
      rw [← hcos_eq, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    rcases P.mem_Icc_cases (θ := θ) (Polynomial.angleTwoPi_nonneg z)
        (Polynomial.angleTwoPi_lt_two_pi z).le with ⟨j, hj, hθj⟩ | ⟨i, hi, hθi⟩
    · exact Or.inr ⟨j, hj, by rw [hθj]; exact ⟨le_rfl, le_rfl⟩⟩
    · left
      by_cases hiJ : i ∈ P.J_uni
      · exact ⟨i, hiJ, hθi.1.le, hθi.2.le⟩
      · exact absurd (P.on_not_J_uni i hi hiJ θ hθi) (not_lt_of_ge hle_env)
  have hlog_le : Real.log Pn.erdosTuranHeight ≤ Real.log B_et :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (Polynomial.one_le_erdosTuranHeight hc0))
      (Pn.erdosTuranHeight_le_erdosTuranRatio.trans (seqPoly_erdosTuranRatio_le hn hbl))
  have het_bound : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → β ≤ 2 * Real.pi →
      (Pn.rootCountInInterval α β : ℝ) ≤
        ((2 * n + 2 * l : ℕ) : ℝ) * (β - α) / (2 * Real.pi) +
          C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := by
    intro α β hα hαβ hβ
    have h1 :=
      (le_abs_self _).trans (Polynomial.abs_rootCountInInterval_sub_le_erdosTuran hc0 hα hαβ hβ)
    rw [hdeg, Real.sqrt_mul (Nat.cast_nonneg _)] at h1
    have hsq_le := Real.sqrt_le_sqrt hlog_le
    dsimp only [C_et]
    nlinarith [Real.sqrt_nonneg ((2 * n + 2 * l : ℕ) : ℝ)]
  have hsum1 : (∑ i ∈ P.J_uni, (Pn.rootCountInInterval (P.pts i) (P.pts (i + 1)) : ℝ)) ≤
      ((2 * n + 2 * l : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
        (P.J_uni.card : ℝ) * (C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
    calc ∑ i ∈ P.J_uni, (Pn.rootCountInInterval (P.pts i) (P.pts (i + 1)) : ℝ)
        ≤ ∑ i ∈ P.J_uni, (((2 * n + 2 * l : ℕ) : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) +
            C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hip : i < P.p := Finset.mem_range.mp (P.J_uni_sub hi)
          exact het_bound (P.pts_nonneg (i := i) (by omega))
            (P.strictMono (Nat.lt_succ_self i) (by omega)).le (P.pts_le_two_pi (by omega))
      _ = ((2 * n + 2 * l : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
            (P.J_uni.card : ℝ) * (C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 : (∑ j ∈ Finset.range (P.p + 1), (Pn.rootCountInInterval (P.pts j) (P.pts j) : ℝ)) ≤
      ((P.p + 1 : ℕ) : ℝ) * (C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
    calc ∑ j ∈ Finset.range (P.p + 1), (Pn.rootCountInInterval (P.pts j) (P.pts j) : ℝ)
        ≤ ∑ _j ∈ Finset.range (P.p + 1), (C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjp : j ≤ P.p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simpa using het_bound (P.pts_nonneg hjp) le_rfl (P.pts_le_two_pi hjp)
      _ = ((P.p + 1 : ℕ) : ℝ) * (C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcov_r : (unimodularRootCount Pn : ℝ) ≤
      (∑ i ∈ P.J_uni, (Pn.rootCountInInterval (P.pts i) (P.pts (i + 1)) : ℝ)) +
        ∑ j ∈ Finset.range (P.p + 1), (Pn.rootCountInInterval (P.pts j) (P.pts j) : ℝ) := by
    exact_mod_cast hcov
  have hden_pos : (0 : ℝ) < ((2 * n + 2 * l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := Real.sqrt_pos.mpr hden_pos
  have hcomb : (unimodularRootCount Pn : ℝ) ≤
      ((2 * n + 2 * l : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
        ((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) * C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := by
    have hc : ((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) = (P.J_uni.card : ℝ) + ((P.p + 1 : ℕ) : ℝ) :=
      Nat.cast_add _ _
    rw [hc]; linarith [hcov_r, hsum1, hsum2]
  have hratio : Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ) =
      1 / Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := by
    rw [div_eq_div_iff hden_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hden_pos.le]
  calc (unimodularRootCount Pn : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)
      ≤ (((2 * n + 2 * l : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
          ((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) * C_et * Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) /
          ((2 * n + 2 * l : ℕ) : ℝ) := div_le_div_of_nonneg_right hcomb hden_pos.le
    _ = (2 * Real.pi)⁻¹ * (∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
          ((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) * C_et *
            (Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) := by
          field_simp [hden_pos.ne']
    _ = (2 * Real.pi)⁻¹ * (∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) +
          ((P.J_uni.card + (P.p + 1) : ℕ) : ℝ) * C_et / Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ) := by
          rw [hratio]; ring

private lemma exists_root_in_branch {k l n q : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (hkn : k ≤ n + l) (hω : 0 < (n : ℝ) + (l : ℝ) / 2)
    (hstrict : ∀ t ∈ Set.Icc ((q : ℝ) * Real.pi / ((n : ℝ) + (l : ℝ) / 2))
        (((q + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + (l : ℝ) / 2)),
      |centralCos k a t| < |envelope l b t|) :
    ∃ t ∈ Set.Ioo ((q : ℝ) * Real.pi / ((n : ℝ) + (l : ℝ) / 2))
        (((q + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + (l : ℝ) / 2)),
      ((seqPoly k l a b n).map (Int.castRingHom ℂ)).eval
        (Complex.exp ((t : ℂ) * Complex.I)) = 0 := by
  set ω : ℝ := (n : ℝ) + (l : ℝ) / 2
  set u : ℝ := (q : ℝ) * Real.pi / ω
  set v : ℝ := ((q + 1 : ℕ) : ℝ) * Real.pi / ω
  have huv : u < v := div_lt_div_of_pos_right (by push_cast; linarith [Real.pi_pos]) hω
  have hE_ne : ∀ t ∈ Set.Icc u v, envelope l b t ≠ 0 := fun t ht h0 ↦ by
    have := hstrict t ht; rw [h0, abs_zero] at this; linarith [abs_nonneg (centralCos k a t)]
  have hE_same : (0 < envelope l b u ∧ 0 < envelope l b v) ∨
      (envelope l b u < 0 ∧ envelope l b v < 0) := by
    rcases lt_or_gt_of_ne (hE_ne u ⟨le_rfl, huv.le⟩) with hu_neg | hu_pos
    · right; refine ⟨hu_neg, ?_⟩
      by_contra hv_ge
      have hv_pos := lt_of_le_of_ne (not_lt.mp hv_ge) (Ne.symm (hE_ne v ⟨huv.le, le_rfl⟩))
      rcases intermediate_value_Icc huv.le (continuous_envelope l b).continuousOn
        ⟨hu_neg.le, hv_pos.le⟩ with ⟨c, hc, hEc⟩
      exact hE_ne c hc hEc
    · left; refine ⟨hu_pos, ?_⟩
      by_contra hv_le
      have hv_neg := lt_of_le_of_ne (not_lt.mp hv_le) (hE_ne v ⟨huv.le, le_rfl⟩)
      rcases intermediate_value_Icc' huv.le (continuous_envelope l b).continuousOn
        ⟨hv_neg.le, hu_pos.le⟩ with ⟨c, hc, hEc⟩
      exact hE_ne c hc hEc
  let h : ℝ → ℝ := fun t ↦ Real.cos (ω * t) * envelope l b t - centralCos k a t
  have hh_cont : Continuous h :=
    ((by fun_prop : Continuous fun t ↦ Real.cos (ω * t)).mul (continuous_envelope l b)).sub
      (continuous_centralCos k a)
  have hcos_u : Real.cos (ω * u) = (-1 : ℝ) ^ q := by
    rw [show ω * u = (q : ℝ) * Real.pi by dsimp only [u]; field_simp [hω.ne'], Real.cos_nat_mul_pi]
  have hcos_v : Real.cos (ω * v) = -((-1 : ℝ) ^ q) := by
    rw [show ω * v = ((q + 1 : ℕ) : ℝ) * Real.pi by dsimp only [v]; field_simp [hω.ne'],
      Real.cos_nat_mul_pi, pow_succ]; ring
  have hsu := hstrict u ⟨le_rfl, huv.le⟩
  have hsv := hstrict v ⟨huv.le, le_rfl⟩
  have hopp : (h u < 0 ∧ 0 < h v) ∨ (0 < h u ∧ h v < 0) := by
    dsimp only [h]; rw [hcos_u, hcos_v]
    rcases neg_one_pow_eq_or ℝ q with hq1 | hq1 <;> rw [hq1]
    · rcases hE_same with ⟨hu_pos, hv_pos⟩ | ⟨hu_neg, hv_neg⟩
      · rw [abs_of_pos hu_pos] at hsu; rw [abs_of_pos hv_pos] at hsv
        exact Or.inr ⟨by linarith [(abs_lt.mp hsu).2], by linarith [(abs_lt.mp hsv).1]⟩
      · rw [abs_of_neg hu_neg] at hsu; rw [abs_of_neg hv_neg] at hsv
        exact Or.inl ⟨by linarith [(abs_lt.mp hsu).1], by linarith [(abs_lt.mp hsv).2]⟩
    · rcases hE_same with ⟨hu_pos, hv_pos⟩ | ⟨hu_neg, hv_neg⟩
      · rw [abs_of_pos hu_pos] at hsu; rw [abs_of_pos hv_pos] at hsv
        exact Or.inl ⟨by linarith [(abs_lt.mp hsu).1], by linarith [(abs_lt.mp hsv).2]⟩
      · rw [abs_of_neg hu_neg] at hsu; rw [abs_of_neg hv_neg] at hsv
        exact Or.inr ⟨by linarith [(abs_lt.mp hsu).2], by linarith [(abs_lt.mp hsv).1]⟩
  have hzero : ∃ t ∈ Set.Ioo u v, h t = 0 := by
    rcases hopp with ⟨hu_lt, hv_gt⟩ | ⟨hu_gt, hv_lt⟩
    · rcases intermediate_value_Icc huv.le hh_cont.continuousOn
        ⟨hu_lt.le, hv_gt.le⟩ with ⟨t, ht, hht⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun he ↦ by subst he; linarith,
        lt_of_le_of_ne ht.2 fun he ↦ by subst he; linarith⟩, hht⟩
    · rcases intermediate_value_Icc' huv.le hh_cont.continuousOn
        ⟨hv_lt.le, hu_gt.le⟩ with ⟨t, ht, hht⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun he ↦ by subst he; linarith,
        lt_of_le_of_ne ht.2 fun he ↦ by subst he; linarith⟩, hht⟩
  rcases hzero with ⟨t, ht, hht⟩
  exact ⟨t, ht, (eval_exp_seqPoly_eq_zero_iff hb hkn t).mpr (sub_eq_zero.mp hht)⟩

private lemma nat_sub_cast_ge (a b : ℕ) : (b : ℝ) - (a : ℝ) ≤ ((b - a : ℕ) : ℝ) := by
  by_cases hle : a ≤ b
  · rw [Nat.cast_sub hle]
  · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]
    have : (b : ℝ) < (a : ℝ) := by exact_mod_cast (not_le.mp hle)
    linarith

private lemma CrossingPartition.unimodular_lower_bound {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    ∀ n : ℕ, k < n →
      (((2 * n + l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) *
          ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) -
        2 * (P.J_uni.card : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ) ≤
      (unimodularRootCount ((seqPoly k l a b n).map (Int.castRingHom ℂ)) : ℝ) /
        ((2 * n + 2 * l : ℕ) : ℝ) := by
  classical
  intro n hn
  set Pn : ℂ[X] := (seqPoly k l a b n).map (Int.castRingHom ℂ)
  set ω : ℝ := (n : ℝ) + (l : ℝ) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hPn_ne : Pn ≠ 0 := by
    have hdeg : Pn.natDegree = 2 * n + 2 * l := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, seqPoly_natDegree hn hbl]
    intro h0; simp [h0] at hdeg; omega
  let Qset : ℕ → Finset ℕ := fun i ↦
    (Finset.range (2 * n + l)).filter fun q ↦
      P.pts i < (q : ℝ) * Real.pi / ω ∧ ((q + 1 : ℕ) : ℝ) * Real.pi / ω < P.pts (i + 1)
  let Spairs : Finset (Σ _i : ℕ, ℕ) := P.J_uni.sigma Qset
  have hchoose : ∀ x ∈ Spairs,
      ∃ t ∈ Set.Ioo ((x.2 : ℝ) * Real.pi / ω) (((x.2 + 1 : ℕ) : ℝ) * Real.pi / ω),
        Pn.eval (Complex.exp ((t : ℂ) * Complex.I)) = 0 := by
    intro x hx
    have hx' := Finset.mem_sigma.mp hx
    have hq := (Finset.mem_filter.mp hx'.2).2
    refine exists_root_in_branch hb (by omega) hω fun t ht ↦
      P.on_J_uni x.1 hx'.1 t ⟨lt_of_lt_of_le hq.1 ht.1, lt_of_le_of_lt ht.2 hq.2⟩
  let troot : (Σ _i : ℕ, ℕ) → ℝ := fun x ↦
    if hx : x ∈ Spairs then Classical.choose (hchoose x hx) else 0
  let zroot : (Σ _i : ℕ, ℕ) → ℂ := fun x ↦ Complex.exp ((troot x : ℂ) * Complex.I)
  have htroot_spec : ∀ x ∈ Spairs,
      troot x ∈ Set.Ioo ((x.2 : ℝ) * Real.pi / ω) (((x.2 + 1 : ℕ) : ℝ) * Real.pi / ω) ∧
      Pn.eval (zroot x) = 0 := fun x hx ↦ by
    simpa only [troot, zroot, hx, ↓reduceDIte] using Classical.choose_spec (hchoose x hx)
  have htroot_Ioo : ∀ x ∈ Spairs, troot x ∈ Set.Ioo (P.pts x.1) (P.pts (x.1 + 1)) := fun x hx ↦
    let hq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
    ⟨hq.1.trans (htroot_spec x hx).1.1, (htroot_spec x hx).1.2.trans hq.2⟩
  have hinj : Set.InjOn zroot (Spairs : Set (Σ _i : ℕ, ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hi₁ : x₁.1 < P.p := Finset.mem_range.mp (P.J_uni_sub (Finset.mem_sigma.mp hx₁).1)
    have hi₂ : x₂.1 < P.p := Finset.mem_range.mp (P.J_uni_sub (Finset.mem_sigma.mp hx₂).1)
    have hio₁ := htroot_Ioo x₁ hx₁
    have hio₂ := htroot_Ioo x₂ hx₂
    have ht_eq : troot x₁ = troot x₂ := exp_mul_I_injOn_Ico
      ⟨(P.pts_nonneg (i := x₁.1) (by omega)).trans hio₁.1.le,
        lt_of_lt_of_le hio₁.2 (P.pts_le_two_pi (by omega))⟩
      ⟨(P.pts_nonneg (i := x₂.1) (by omega)).trans hio₂.1.le,
        lt_of_lt_of_le hio₂.2 (P.pts_le_two_pi (by omega))⟩ heq
    have h1_eq : x₁.1 = x₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [P.pts_mono (by omega : x₁.1 + 1 ≤ x₂.1) (by omega), hio₁.2, hio₂.1]
      · linarith [P.pts_mono (by omega : x₂.1 + 1 ≤ x₁.1) (by omega), hio₂.2, hio₁.1]
    have h2_eq : x₁.2 = x₂.2 := by
      have hc : 0 < Real.pi / ω := div_pos Real.pi_pos hω
      have h1' : (x₁.2 : ℝ) * (Real.pi / ω) < ((x₂.2 + 1 : ℕ) : ℝ) * (Real.pi / ω) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        linarith [(htroot_spec x₁ hx₁).1.1, (htroot_spec x₂ hx₂).1.2, ht_eq]
      have h2' : (x₂.2 : ℝ) * (Real.pi / ω) < ((x₁.2 + 1 : ℕ) : ℝ) * (Real.pi / ω) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        linarith [(htroot_spec x₂ hx₂).1.1, (htroot_spec x₁ hx₁).1.2, ht_eq]
      have h1n : x₁.2 < x₂.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1' hc.le
      have h2n : x₂.2 < x₁.2 + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2' hc.le
      omega
    cases x₁; cases x₂; dsimp only at h1_eq h2_eq; subst h1_eq; subst h2_eq; rfl
  let Rset : Finset ℂ := Spairs.image zroot
  have hR_le : ∑ i ∈ P.J_uni, (Qset i).card ≤ unimodularRootCount Pn := by
    rw [← Finset.card_sigma, ← Finset.card_image_of_injOn hinj, unimodularRootCount_eq,
      Multiset.countP_eq_card_filter]
    refine Multiset.card_le_card ((Multiset.le_iff_subset Rset.nodup).mpr fun z hz ↦ ?_)
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [Multiset.mem_filter, Polynomial.mem_roots hPn_ne, Polynomial.IsRoot]
    exact ⟨(htroot_spec x hx).2, Complex.norm_exp_ofReal_mul_I _⟩
  have hQ_card : ∀ i ∈ P.J_uni,
      ω * (P.pts (i + 1) - P.pts i) / Real.pi - 2 ≤ ((Qset i).card : ℝ) := by
    intro i hi
    have hip : i < P.p := Finset.mem_range.mp (P.J_uni_sub hi)
    let q_lo : ℕ := Nat.floor (ω * P.pts i / Real.pi) + 1
    let q_hi : ℕ := Nat.ceil (ω * P.pts (i + 1) / Real.pi) - 1
    have hIco_sub : Finset.Ico q_lo q_hi ⊆ Qset i := by
      intro q hq
      rcases Finset.mem_Ico.mp hq with ⟨hlo, hhi⟩
      have hq1_lt : ((q + 1 : ℕ) : ℝ) < ω * P.pts (i + 1) / Real.pi :=
        Nat.lt_ceil.mp (by omega)
      have hq_gt : ω * P.pts i / Real.pi < (q : ℝ) := by
        have hlo_r : (q_lo : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo
        dsimp only [q_lo] at hlo_r; push_cast at hlo_r
        linarith [Nat.lt_floor_add_one (ω * P.pts i / Real.pi)]
      have hq_ran : q < 2 * n + l := by
        have hle2 := P.pts_le_two_pi (by omega : i + 1 ≤ P.p)
        have h2ω : ω * P.pts (i + 1) / Real.pi ≤ ((2 * n + l : ℕ) : ℝ) := by
          calc ω * P.pts (i + 1) / Real.pi
              ≤ ω * (2 * Real.pi) / Real.pi :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hω.le) Real.pi_pos.le
            _ = ((2 * n + l : ℕ) : ℝ) := by
                dsimp only [ω]; field_simp [Real.pi_pos.ne']; push_cast; ring
        have : (q : ℝ) < ((2 * n + l : ℕ) : ℝ) := by push_cast at hq1_lt; linarith
        exact_mod_cast this
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_ran, ?_, ?_⟩
      · rw [lt_div_iff₀ hω]; linarith [(div_lt_iff₀ Real.pi_pos).mp hq_gt]
      · rw [div_lt_iff₀ hω]; linarith [(lt_div_iff₀ Real.pi_pos).mp hq1_lt]
    have hcard_ge : (q_hi : ℝ) - (q_lo : ℝ) ≤ ((Qset i).card : ℝ) :=
      (nat_sub_cast_ge q_lo q_hi).trans
        (by rw [← Nat.card_Ico]; exact_mod_cast Finset.card_le_card hIco_sub)
    have hlo_le : (q_lo : ℝ) ≤ ω * P.pts i / Real.pi + 1 := by
      dsimp only [q_lo]; push_cast
      linarith [Nat.floor_le (div_nonneg (mul_nonneg hω.le (P.pts_nonneg (i := i) (by omega)))
        Real.pi_pos.le)]
    have hhi_ge : ω * P.pts (i + 1) / Real.pi - 1 ≤ (q_hi : ℝ) := by
      have h1 := nat_sub_cast_ge 1 (Nat.ceil (ω * P.pts (i + 1) / Real.pi))
      push_cast at h1; linarith [Nat.le_ceil (ω * P.pts (i + 1) / Real.pi)]
    have hdiff : ω * (P.pts (i + 1) - P.pts i) / Real.pi - 2 =
        (ω * P.pts (i + 1) / Real.pi - 1) - (ω * P.pts i / Real.pi + 1) := by ring
    linarith
  have hsum_le : ((2 * n + l : ℕ) : ℝ) *
        ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) -
      2 * (P.J_uni.card : ℝ) ≤ (unimodularRootCount Pn : ℝ) := by
    have hR_le_r : (∑ i ∈ P.J_uni, ((Qset i).card : ℝ)) ≤ (unimodularRootCount Pn : ℝ) := by
      exact_mod_cast hR_le
    have hsum_q := Finset.sum_le_sum hQ_card
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_q
    have hω_sum : ∑ i ∈ P.J_uni, ω * (P.pts (i + 1) - P.pts i) / Real.pi =
        ((2 * n + l : ℕ) : ℝ) *
          ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ω]; push_cast; field_simp [Real.pi_pos.ne']
    linarith
  have hden_pos : (0 : ℝ) < ((2 * n + 2 * l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hden_pos]
  calc ((((2 * n + l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) *
          ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) -
        2 * (P.J_uni.card : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) * ((2 * n + 2 * l : ℕ) : ℝ)
      = ((2 * n + l : ℕ) : ℝ) *
          ((2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)) -
        2 * (P.J_uni.card : ℝ) := by field_simp [hden_pos.ne']
    _ ≤ (unimodularRootCount Pn : ℝ) := hsum_le

private lemma CrossingPartition.tendsto_nonunimodularRatio {k l : ℕ} {a b : ℕ → ℤ}
    (P : CrossingPartition k l a b) (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    Filter.Tendsto
      (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)))
      Filter.atTop (𝓝 (limitRatioIntegral k l a b)) := by
  set α : ℝ := (2 * Real.pi)⁻¹ * ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i)
  have hden : Filter.Tendsto (fun n : ℕ ↦ ((2 * n + 2 * l : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by exact_mod_cast (by omega : n ≤ 2 * n + 2 * l))
      tendsto_natCast_atTop_atTop
  rcases P.unimodular_upper_bound hbl hb with ⟨C, _, hC⟩
  have hhi_tend : Filter.Tendsto
      (fun n : ℕ ↦ α + C / Real.sqrt ((2 * n + 2 * l : ℕ) : ℝ)) Filter.atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add
      ((tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_sqrt_atTop.comp hden))
  have hlo_tend : Filter.Tendsto
      (fun n : ℕ ↦ (((2 * n + l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) * α -
        2 * (P.J_uni.card : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ))
      Filter.atTop (𝓝 α) := by
    have hrat : Filter.Tendsto
        (fun n : ℕ ↦ ((2 * n + l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ))
        Filter.atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((2 * n + l : ℕ) : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ 1 - (l : ℝ) / ((2 * n + 2 * l : ℕ) : ℝ)) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        have hpos : ((2 * n + 2 * l : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]; push_cast; ring
      refine Filter.Tendsto.congr' heq.symm ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (l : ℝ))).div_atTop hden)
    simpa using (hrat.mul (tendsto_const_nhds (x := α))).sub
      ((tendsto_const_nhds (x := 2 * (P.J_uni.card : ℝ))).div_atTop hden)
  have hU_tend : Filter.Tendsto
      (fun n : ℕ ↦ (unimodularRootCount ((seqPoly k l a b n).map (Int.castRingHom ℂ)) : ℝ) /
        ((2 * n + 2 * l : ℕ) : ℝ))
      Filter.atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop k] with n hn using
        P.unimodular_lower_bound hbl hb n hn
    · filter_upwards [Filter.eventually_gt_atTop k] with n hn using hC n hn
  rw [P.limitRatioIntegral_formula]
  have hcongr : (fun n : ℕ ↦ 1 -
        (unimodularRootCount ((seqPoly k l a b n).map (Int.castRingHom ℂ)) : ℝ) /
          ((2 * n + 2 * l : ℕ) : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ))) := by
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    have hdeg : ((seqPoly k l a b n).map (Int.castRingHom ℂ)).natDegree = 2 * n + 2 * l := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, seqPoly_natDegree hn hbl]
    rw [nonunimodularRatio_eq_one_sub_unimodular (by omega), hdeg]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hU_tend).congr' hcongr

/-! ### Theorem 2.1: Existence and Integral Formula for the Limit Ratio -/

/-- Theorem 2.1 (quantitative form, `ThmLimit`, `LimitRatio.tex:232-345`): whenever $b_l \ne 0$
and $b_j = b_{l-j}$ for all $j \le l$, the nonunimodular root ratio $C(P_{2n+2l})$ converges as
$n \to \infty$ to `limitRatioIntegral k l a b`. -/
theorem thm_limit_tendsto {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    Filter.Tendsto
      (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)))
      Filter.atTop (𝓝 (limitRatioIntegral k l a b)) := by
  by_cases hH : crossingPoly k l a b = 0
  · exact degenerate_tendsto_zero hbl hb hH
  · rcases exists_crossingPartition hb hH with ⟨P⟩
    exact P.tendsto_nonunimodularRatio hbl hb

/-- Exact integral formula for `limitRatio`: $LC(P_{2n+2l}) = \frac{1}{2\pi} \int_0^{2\pi}
\mathbf{1}_{\{|f_2(t)| > |E(t)|\}} \, dt$. -/
theorem limitRatio_eq_limitRatioIntegral {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    limitRatio k l a b = limitRatioIntegral k l a b := by
  rw [limitRatio_eq]; exact (thm_limit_tendsto hbl hb).limUnder_eq

/-- Theorem 2.1 (`ThmLimit`, `LimitRatio.tex:232-234`): if $b_l \ne 0$ and $b_j = b_{l-j}$ for
all $j \le l$, then $\lim_{n \to \infty} C(P_{2n+2l})$ exists. -/
theorem thm_limit {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    ∃ L : ℝ, Filter.Tendsto
      (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)))
      Filter.atTop (𝓝 L) :=
  ⟨limitRatioIntegral k l a b, thm_limit_tendsto hbl hb⟩

/-! ### Section 3: Integral Formulas, Degenerate Counterexample, and Riemann Sum -/

/-- Repaired eq. (15) (`eq:Cint`, `LimitRatio.tex:546-556`): in the non-degenerate case where
$|E(t)| \ne |f_2(t)|$ for some $t \in \mathbb{R}$,
$$LC(P_{2n+2l}) = \frac{1}{2\pi} \int_0^{2\pi} f_0(t)\,dt.$$ -/
theorem limitRatio_eq_integral_nondegenerate {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j))
    (hnd : ∃ t, |envelope l b t| ≠ |centralCos k a t|) :
    limitRatio k l a b =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicator k l a b t := by
  have hH : crossingPoly k l a b ≠ 0 := fun h0 ↦
    let ⟨t, ht⟩ := hnd
    ht ((eval_exp_crossingPoly_eq_zero_iff hb t).mp (by rw [h0, eval_zero]))
  rcases exists_crossingPartition hb hH with ⟨P⟩
  rw [limitRatio_eq_limitRatioIntegral hbl hb, P.integral_limitIndicator_formula]

/-- Eq. (16) (`eq:Cint1`, `LimitRatio.tex:565-570`) in the strict-indicator form valid for all
symmetric sequences (including the degenerate case):
$$LC(P_{2n+2l}) = \int_0^1 \mathbf{1}_{\{|f_2(2\pi u)| > |E(2\pi u)|\}}\,du.$$ -/
theorem limitRatio_eq_unit_integral {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j)) :
    limitRatio k l a b =
      ∫ u in (0 : ℝ)..1, limitIndicatorStrict k l a b (2 * Real.pi * u) := by
  rw [limitRatio_eq_limitRatioIntegral hbl hb, limitRatioIntegral_eq]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := limitIndicatorStrict k l a b) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi)
    Real.two_pi_pos.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub; exact hsub.symm

/-- Eq. (16) (`eq:Cint1`, `LimitRatio.tex:565-570`) with the paper's non-strict indicator $f_0$,
under the non-degeneracy hypothesis $|E| \not\equiv |f_2|$. -/
theorem limitRatio_eq_unit_integral_nondegenerate {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j))
    (hnd : ∃ t, |envelope l b t| ≠ |centralCos k a t|) :
    limitRatio k l a b =
      ∫ u in (0 : ℝ)..1, limitIndicator k l a b (2 * Real.pi * u) := by
  rw [limitRatio_eq_integral_nondegenerate hbl hb hnd]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := limitIndicator k l a b) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi)
    Real.two_pi_pos.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub; exact hsub.symm

/-- Counterexample to eq. (15) (`eq:Cint`, `LimitRatio.tex:546-556`) in the degenerate case
$|E(t)| \equiv |f_2(t)|$: for $k = 1$, $l = 2$, $a = (0, 2)$, $b = (1, 0, 1)$, we have
$E(t) = 2\cos t = -f_2(t)$, so $LC(P_{2n+4}) = 0$ while
$\frac{1}{2\pi} \int_0^{2\pi} f_0(t)\,dt = 1$. -/
theorem counterexample_eq_Cint_degenerate :
    let a : ℕ → ℤ := fun j ↦ if j = 1 then 2 else 0
    let b : ℕ → ℤ := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0
    b 2 = 1 ∧ (∀ j ≤ 2, b j = b (2 - j)) ∧
      limitRatio 1 2 a b = 0 ∧
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicator 1 2 a b t = 1 := by
  intro a b
  have hb2 : b 2 = 1 := rfl
  have hb_sym : ∀ j ≤ 2, b j = b (2 - j) := by intro j hj; interval_cases j <;> rfl
  have hEf : ∀ t : ℝ, |envelope 2 b t| = |centralCos 1 a t| := fun t ↦ by
    have hE : envelope 2 b t = 2 * Real.cos t := by
      simp only [envelope_eq, show Even 2 from ⟨1, rfl⟩, ↓reduceIte, b]; norm_num
    have hf : centralCos 1 a t = -(2 * Real.cos t) := by rw [centralCos_eq]; simp [a]
    rw [hE, hf, abs_neg]
  refine ⟨hb2, hb_sym, ?_, ?_⟩
  · rw [limitRatio_eq_limitRatioIntegral (by omega : b 2 ≠ 0) hb_sym, limitRatioIntegral_eq]
    have hfun : limitIndicatorStrict 1 2 a b = fun _ ↦ (0 : ℝ) := by
      ext t; rw [limitIndicatorStrict_eq, hEf t]; simp
    rw [hfun, intervalIntegral.integral_zero, mul_zero]
  · have hfun : limitIndicator 1 2 a b = fun _ ↦ (1 : ℝ) := by
      ext t; rw [limitIndicator_eq, hEf t]; simp
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      inv_mul_cancel₀ Real.two_pi_pos.ne']

/-- Section 3 Riemann-sum approximation (`LimitRatio.tex:560-563`): in the non-degenerate case
$|E| \not\equiv |f_2|$, the uniform right-endpoint Riemann sums of $f_0$ converge to
$LC(P_{2n+2l})$. -/
theorem tendsto_riemannSum_limitIndicator {k l : ℕ} {a b : ℕ → ℤ}
    (hbl : b l ≠ 0) (hb : ∀ j ≤ l, b j = b (l - j))
    (hnd : ∃ t, |envelope l b t| ≠ |centralCos k a t|) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        limitIndicator k l a b ((j : ℝ) * (2 * Real.pi / (m : ℝ))))
      Filter.atTop (𝓝 (limitRatio k l a b)) := by
  classical
  have hH : crossingPoly k l a b ≠ 0 := fun h0 ↦
    let ⟨t, ht⟩ := hnd
    ht ((eval_exp_crossingPoly_eq_zero_iff hb t).mp (by rw [h0, eval_zero]))
  rcases exists_crossingPartition hb hH with ⟨P⟩
  let J_non : Finset ℕ := (Finset.range P.p).filter (· ∉ P.J_uni)
  set L : ℝ := limitRatio k l a b
  have hL_eq : L = (2 * Real.pi)⁻¹ * ∑ i ∈ J_non, (P.pts (i + 1) - P.pts i) := by
    dsimp only [L]
    rw [limitRatio_eq_limitRatioIntegral hbl hb, P.limitRatioIntegral_formula]
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range P.p)
      (· ∈ P.J_uni) (fun i ↦ P.pts (i + 1) - P.pts i)
    rw [Finset.sum_range_sub P.pts P.p, P.pts_zero, P.pts_last, sub_zero,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr P.J_uni_sub] at hadd
    have hJ : ∑ i ∈ J_non, (P.pts (i + 1) - P.pts i) =
        2 * Real.pi - ∑ i ∈ P.J_uni, (P.pts (i + 1) - P.pts i) := by dsimp only [J_non]; linarith
    rw [hJ, mul_sub, inv_mul_cancel₀ Real.two_pi_pos.ne']
  have hbounds : ∀ m : ℕ, 1 ≤ m →
      L - (J_non.card : ℝ) / (m : ℝ) ≤
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          limitIndicator k l a b ((j : ℝ) * (2 * Real.pi / (m : ℝ))) ∧
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          limitIndicator k l a b ((j : ℝ) * (2 * Real.pi / (m : ℝ))) ≤
        L + ((J_non.card + (P.p + 1) : ℕ) : ℝ) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let x : ℕ → ℝ := fun j ↦ (j : ℝ) * (2 * Real.pi / (m : ℝ))
    have hx_eq : ∀ j, x j = (j : ℝ) * (2 * Real.pi) / (m : ℝ) := fun j ↦ by dsimp only [x]; ring
    let G : ℕ → Finset ℕ := fun i ↦
      (Finset.Icc 1 m).filter fun j ↦ x j ∈ Set.Ioo (P.pts i) (P.pts (i + 1))
    have hdisj : Set.PairwiseDisjoint (J_non : Set ℕ) G := by
      intro i₁ hi₁ i₂ hi₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      have hp₁ : i₁ < P.p := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have hp₂ : i₂ < P.p := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [P.pts_mono (by omega : i₁ + 1 ≤ i₂) (by omega), h1.2, h2.1]
      · linarith [P.pts_mono (by omega : i₂ + 1 ≤ i₁) (by omega), h2.2, h1.1]
    have hmL : ∑ i ∈ J_non, (m : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) = (m : ℝ) * L := by
      rw [hL_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hG_lo : ∀ i ∈ J_non,
        (m : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) - 1 ≤ ((G i).card : ℝ) := by
      intro i hi
      have hip : i < P.p := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      let a_n : ℕ := Nat.floor ((m : ℝ) * P.pts i / (2 * Real.pi)) + 1
      let b_n : ℕ := Nat.ceil ((m : ℝ) * P.pts (i + 1) / (2 * Real.pi))
      have hsub : Finset.Ico a_n b_n ⊆ G i := by
        intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
        have hj_gt : (m : ℝ) * P.pts i / (2 * Real.pi) < (j : ℝ) := by
          have hlo_r : (a_n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
          dsimp only [a_n] at hlo_r; push_cast at hlo_r
          linarith [Nat.lt_floor_add_one ((m : ℝ) * P.pts i / (2 * Real.pi))]
        have hj_lt : (j : ℝ) < (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) := Nat.lt_ceil.mp hhi
        have hj_le_m : j ≤ m := by
          have hle : (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) ≤ (m : ℝ) := by
            calc (m : ℝ) * P.pts (i + 1) / (2 * Real.pi)
                ≤ (m : ℝ) * (2 * Real.pi) / (2 * Real.pi) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (P.pts_le_two_pi (by omega)) hm_pos.le)
                    Real.two_pi_pos.le
              _ = (m : ℝ) := by field_simp [Real.two_pi_pos.ne']
          exact le_of_lt (by exact_mod_cast lt_of_lt_of_le hj_lt hle)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_le_m⟩, ?_, ?_⟩
        · rw [hx_eq, lt_div_iff₀ hm_pos]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp hj_gt]
        · rw [hx_eq, div_lt_iff₀ hm_pos]; linarith [(lt_div_iff₀ Real.two_pi_pos).mp hj_lt]
      have hcard_ge : (b_n : ℝ) - (a_n : ℝ) ≤ ((G i).card : ℝ) :=
        (nat_sub_cast_ge a_n b_n).trans
          (by rw [← Nat.card_Ico]; exact_mod_cast Finset.card_le_card hsub)
      have ha_le : (a_n : ℝ) ≤ (m : ℝ) * P.pts i / (2 * Real.pi) + 1 := by
        dsimp only [a_n]; push_cast
        linarith [Nat.floor_le (div_nonneg (mul_nonneg hm_pos.le (P.pts_nonneg (i := i) (by omega)))
          Real.two_pi_pos.le)]
      have hb_ge : (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) ≤ (b_n : ℝ) := Nat.le_ceil _
      have hdiff : (m : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) - 1 =
          (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) -
            ((m : ℝ) * P.pts i / (2 * Real.pi) + 1) := by ring
      linarith
    have hG_hi : ∀ i ∈ J_non,
        ((G i).card : ℝ) ≤ (m : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) + 1 := by
      intro i hi
      have hip : i < P.p := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      let a_n : ℕ := Nat.floor ((m : ℝ) * P.pts i / (2 * Real.pi)) + 1
      let b_n : ℕ := Nat.floor ((m : ℝ) * P.pts (i + 1) / (2 * Real.pi)) + 1
      have hsub : G i ⊆ Finset.Ico a_n b_n := by
        intro j hj
        have hio := (Finset.mem_filter.mp hj).2
        have hgt : (m : ℝ) * P.pts i / (2 * Real.pi) < (j : ℝ) := by
          rw [div_lt_iff₀ Real.two_pi_pos]
          have h1 := hio.1; rw [hx_eq, lt_div_iff₀ hm_pos] at h1; linarith
        have hlt : (j : ℝ) < (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) := by
          rw [lt_div_iff₀ Real.two_pi_pos]
          have h2 := hio.2; rw [hx_eq, div_lt_iff₀ hm_pos] at h2; linarith
        have hnn1 : 0 ≤ (m : ℝ) * P.pts i / (2 * Real.pi) :=
          div_nonneg (mul_nonneg hm_pos.le (P.pts_nonneg (i := i) (by omega))) Real.two_pi_pos.le
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · have := (Nat.floor_lt hnn1).mpr hgt; dsimp only [a_n]; omega
        · have := Nat.le_floor hlt.le; dsimp only [b_n]; omega
      have hab : a_n ≤ b_n := Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (P.strictMono (Nat.lt_succ_self i) (by omega)).le hm_pos.le)
        Real.two_pi_pos.le)) 1
      have hcard_le : ((G i).card : ℝ) ≤ (b_n : ℝ) - (a_n : ℝ) := by
        rw [← Nat.cast_sub hab, ← Nat.card_Ico]; exact_mod_cast Finset.card_le_card hsub
      dsimp only [a_n, b_n] at hcard_le; push_cast at hcard_le
      have hfl_hi := Nat.floor_le
        (div_nonneg (mul_nonneg hm_pos.le (P.pts_nonneg (i := i + 1) (by omega)))
          Real.two_pi_pos.le)
      have hfl_lo := Nat.lt_floor_add_one ((m : ℝ) * P.pts i / (2 * Real.pi))
      have hdiff : (m : ℝ) * (P.pts (i + 1) - P.pts i) / (2 * Real.pi) + 1 =
          (m : ℝ) * P.pts (i + 1) / (2 * Real.pi) -
            ((m : ℝ) * P.pts i / (2 * Real.pi) - 1) := by ring
      linarith
    have hsum_lo : (m : ℝ) * L - (J_non.card : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) := by
      have hge1 : ((J_non.biUnion G).card : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) := by
        calc ((J_non.biUnion G).card : ℝ)
            = ∑ _j ∈ J_non.biUnion G, (1 : ℝ) := by simp
          _ = ∑ j ∈ J_non.biUnion G, limitIndicator k l a b (x j) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_biUnion.mp hj with ⟨i, hi, hji⟩
              have hi' := Finset.mem_filter.mp hi
              rw [limitIndicator_eq, eq_comm, ite_eq_left_iff]
              exact fun h ↦ absurd (P.on_not_J_uni i hi'.1 hi'.2 (x j)
                (Finset.mem_filter.mp hji).2).le h
          _ ≤ ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ ?_
              · rcases Finset.mem_biUnion.mp hj with ⟨_, _, hji⟩; exact (Finset.mem_filter.mp hji).1
              · rw [limitIndicator_eq]; split_ifs <;> norm_num
      rw [Finset.card_biUnion hdisj, Nat.cast_sum] at hge1
      have hsum_g := Finset.sum_le_sum hG_lo
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_g
      linarith
    have hsum_hi : ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) ≤
        (m : ℝ) * L + ((J_non.card + (P.p + 1) : ℕ) : ℝ) := by
      let Bset : Finset ℕ := (Finset.Icc 1 m).filter fun j ↦
        x j ∈ (Finset.range (P.p + 1)).image P.pts
      have hB_card : Bset.card ≤ P.p + 1 := by
        have hx_inj : Function.Injective x := fun j₁ j₂ heq ↦ by
          dsimp only [x] at heq
          exact_mod_cast mul_right_cancel₀ (div_pos Real.two_pi_pos hm_pos).ne' heq
        have hsub : Bset.image x ⊆ (Finset.range (P.p + 1)).image P.pts := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        calc Bset.card = (Bset.image x).card := (Finset.card_image_of_injective _ hx_inj).symm
          _ ≤ ((Finset.range (P.p + 1)).image P.pts).card := Finset.card_le_card hsub
          _ ≤ (Finset.range (P.p + 1)).card := Finset.card_image_le
          _ = P.p + 1 := Finset.card_range _
      have hle_cov : ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) ≤
          ((J_non.biUnion G ∪ Bset).card : ℝ) := by
        calc ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j)
            = (((Finset.Icc 1 m).filter (fun j ↦
                |envelope l b (x j)| ≤ |centralCos k a (x j)|)).card : ℝ) := by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [limitIndicator_eq]
          _ ≤ ((J_non.biUnion G ∪ Bset).card : ℝ) := by
              refine Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_)
              rcases Finset.mem_filter.mp hj with ⟨hjI, hle⟩
              have hx0 : 0 ≤ x j := by dsimp only [x]; positivity
              have hx2 : x j ≤ 2 * Real.pi := by
                have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hjI).2
                rw [hx_eq, div_le_iff₀ hm_pos]; nlinarith [Real.two_pi_pos]
              rcases P.mem_Icc_cases hx0 hx2 with ⟨r, hr, hxr⟩ | ⟨i, hi, hxi⟩
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hjI, Finset.mem_image.mpr ⟨r, hr, hxr.symm⟩⟩)
              · by_cases hiJ : i ∈ P.J_uni
                · exact absurd (P.on_J_uni i hiJ (x j) hxi) (not_lt_of_ge hle)
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                    ⟨i, Finset.mem_filter.mpr ⟨hi, hiJ⟩, Finset.mem_filter.mpr ⟨hjI, hxi⟩⟩)
      have hunion : ((J_non.biUnion G ∪ Bset).card : ℝ) ≤
          (∑ i ∈ J_non, ((G i).card : ℝ)) + ((P.p + 1 : ℕ) : ℝ) := by
        have h1 := (Finset.card_union_le (J_non.biUnion G) Bset).trans
          (Nat.add_le_add_left hB_card _)
        rw [Finset.card_biUnion hdisj] at h1; exact_mod_cast h1
      have hsum_g := Finset.sum_le_sum hG_hi
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_g
      rw [Nat.cast_add]; linarith
    refine ⟨?_, ?_⟩
    · rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
      calc (L - (J_non.card : ℝ) / (m : ℝ)) * (m : ℝ)
          = (m : ℝ) * L - (J_non.card : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j) := hsum_lo
    · rw [inv_mul_eq_div, div_le_iff₀ hm_pos]
      calc ∑ j ∈ Finset.Icc 1 m, limitIndicator k l a b (x j)
          ≤ (m : ℝ) * L + ((J_non.card + (P.p + 1) : ℕ) : ℝ) := hsum_hi
        _ = (L + ((J_non.card + (P.p + 1) : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) := by
            field_simp [hm_pos.ne']
  have hlo_t : Filter.Tendsto (fun m : ℕ ↦ L - (J_non.card : ℝ) / (m : ℝ)) Filter.atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).sub
      ((tendsto_const_nhds (x := (J_non.card : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hhi_t : Filter.Tendsto
      (fun m : ℕ ↦ L + ((J_non.card + (P.p + 1) : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      ((tendsto_const_nhds (x := ((J_non.card + (P.p + 1) : ℕ) : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm using (hbounds m hm).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm using (hbounds m hm).2

end Papers.arxiv_2203_07710

end
