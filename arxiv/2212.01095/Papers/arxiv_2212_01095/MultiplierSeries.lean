module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.PolynomialMultipliers

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp

/-!
# Positive and Alternating Polynomial-Multiplier Continued Fractions (Section 2)

Convergence, bidegree, and rational-period theorems for positive-sign ($\varepsilon = 1$,
Proposition 2.1) and alternating-sign ($\varepsilon = -1$, Proposition 2.2) polynomial multipliers
in Henri Cohen, *Elementary Continued Fractions for Linear Combinations of Zeta and $L$ Values*
(`arXiv:2212.01095v1`), Section 2, formalized under standard Lean axioms.

## Main declarations

- `multiplierSeriesPos`, `multiplierCFPos`, `multiplierCFPosLiteral`,
  `multiplierCFPosLiteral_eq_multiplierCFPos`: the positive series
  $\sum_{n \ge 1} \frac{1}{n^k P(n) P(n + 1)}$ and its continued fractions with $1 / P(1)^2$ and
  $1 / P(0)^2$ (equal by Bogdanov's identity $P(0)^2 = P(1)^2$).
- `convergesTo_multiplierCF_pos`, `convergesTo_multiplierCFPosLiteral`,
  `hasBidegreeAtMost_multiplierCF_pos`, `hasBidegreeAtMost_multiplierCF_pos_le`,
  `multiplierSeriesPos_eq_rat_add_sum_zeta`, `isRationalPeriodLe_multiplierSeries_pos`,
  `mem_rationalPeriodSpan_multiplierSeries_pos`: Proposition 2.1 (1) & (2).
- `multiplierSeriesAlt`, `multiplierCFAlt`, `multiplierCFAltLiteral`,
  `multiplierCFAltLiteral_eq_multiplierCFAlt`: the alternating series
  $\sum_{n \ge 1} \frac{(-1)^{n - 1}}{n^k P(n) P(n + 1)}$ and its continued fractions with
  $1 / P(1)^2$ and $1 / P(0)^2$.
- `convergesTo_multiplierCF_alt`, `convergesTo_multiplierCFAltLiteral`,
  `convergesTo_multiplierCF_alt_tsum`, `hasBidegreeAtMost_multiplierCF_alt`,
  `hasBidegreeAtMost_multiplierCF_alt_sub_one`, `hasBidegreeAtMost_multiplierCF_alt_le`:
  Proposition 2.2 (1) & (2), including the sharp bidegree $(k - 1, 2k)$ bound and
  `IsRationalPeriodLe k`.

## Source correspondence

- `main.tex` lines 216–248 (Section 2, Proposition 2.1): `multiplierSeriesPos`, `multiplierCFPos`,
  `multiplierCFPosLiteral`, `multiplierCFPosLiteral_eq_multiplierCFPos`,
  `summable_multiplierSeries_pos`, `convergesTo_multiplierCF_pos`,
  `convergesTo_multiplierCFPosLiteral`, `hasBidegreeAtMost_multiplierCF_pos_le`,
  `multiplierSeriesPos_eq_rat_add_sum_zeta`, `isRationalPeriodLe_multiplierSeries_pos`,
  `mem_rationalPeriodSpan_multiplierSeries_pos`.
- `main.tex` lines 267–277 (Section 2, Proposition 2.2): `multiplierSeriesAlt`, `multiplierCFAlt`,
  `multiplierCFAltLiteral`, `multiplierCFAltLiteral_eq_multiplierCFAlt`,
  `tendsto_multiplierSeries_alt`, `convergesTo_multiplierCF_alt`,
  `convergesTo_multiplierCFAltLiteral`, `convergesTo_multiplierCF_alt_tsum`,
  `hasBidegreeAtMost_multiplierCF_alt_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01095

open Polynomial Finset Filter
open scoped Topology

/-! ### 1. Proposition 2.1: Positive-Sign Polynomial Multipliers (`ε = 1`) -/

/-- The series $\sum_{n \ge 1} \frac{1}{n^k P(n) P(n + 1)}$ associated to `P` and `k`. -/
noncomputable def multiplierSeriesPos (k : ℕ) (P : Polynomial ℚ) : ℝ :=
  ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ k *
    (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
    (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ))

/-- Definitional unfolding of `multiplierSeriesPos`. -/
theorem multiplierSeriesPos_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierSeriesPos k P = ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ k *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ)) := by rfl

/-- Polynomial continued fraction `[[0, R(n)], [1 / P(1)^2, -n^{2k}]]` for Proposition 2.1. -/
noncomputable def multiplierCFPos (k : ℕ) (P : Polynomial ℚ) : GenContFract ℝ :=
  polyCF 0 ((multiplierQuot k 1 P).map (algebraMap ℚ ℝ))
    (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))

/-- Definitional unfolding of `multiplierCFPos`. -/
theorem multiplierCFPos_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierCFPos k P =
      polyCF 0 ((multiplierQuot k 1 P).map (algebraMap ℚ ℝ))
        (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k)) := by rfl

/-- Statement continued fraction `[[0, R(n)], [1 / P(0)^2, -n^{2k}]]` from `main.tex` line 221,
which equals `multiplierCFPos k P` via Bogdanov's identity $P(0)^2 = P(1)^2$. -/
noncomputable def multiplierCFPosLiteral (k : ℕ) (P : Polynomial ℚ) : GenContFract ℝ :=
  polyCF 0 ((multiplierQuot k 1 P).map (algebraMap ℚ ℝ))
    (1 / ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))

/-- Definitional unfolding of `multiplierCFPosLiteral`. -/
theorem multiplierCFPosLiteral_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierCFPosLiteral k P =
      polyCF 0 ((multiplierQuot k 1 P).map (algebraMap ℚ ℝ))
        (1 / ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k)) := by rfl

/-- For $k + 2 \deg P \ge 2$ and $P \neq 0$, the series terms of `multiplierSeriesPos k P` are
summable. -/
theorem summable_multiplierSeries_pos {k : ℕ} {P : Polynomial ℚ}
    (hk2 : 2 ≤ k + 2 * P.natDegree) (hP : P ≠ 0) :
    Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ k *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ))) := by
  let Q : Polynomial ℝ := X ^ k * (P.map (algebraMap ℚ ℝ)) *
    ((P.map (algebraMap ℚ ℝ)).comp (X + 1))
  have hP_R0 : P.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero hP
  have hP1_R0 : (P.map (algebraMap ℚ ℝ)).comp (X + 1) ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun f : Polynomial ℝ ↦ f.comp (X - 1)) h0
    rw [Polynomial.comp_assoc] at hcomp
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel,
      Polynomial.comp_X, Polynomial.zero_comp] at hcomp
    exact hP_R0 hcomp
  have hQ_deg : 2 ≤ Q.natDegree := by
    dsimp [Q]
    have hdeg_comp : ((P.map (algebraMap ℚ ℝ)).comp (X + 1)).natDegree = P.natDegree := by
      have hc := Polynomial.natDegree_comp (p := P.map (algebraMap ℚ ℝ)) (q := X + 1)
      rw [show (X + 1 : Polynomial ℝ).natDegree = 1 by compute_degree!, mul_one,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at hc
      exact hc
    rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero k X_ne_zero) hP_R0) hP1_R0,
      Polynomial.natDegree_mul (pow_ne_zero k X_ne_zero) hP_R0,
      Polynomial.natDegree_X_pow,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      hdeg_comp]
    omega
  have hsum := (summable_nat_add_iff 1).mpr (summable_one_div_poly_eval hQ_deg)
  refine hsum.congr fun n ↦ ?_
  dsimp [Q]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {L : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eval_rat_cast_real (F : Polynomial ℚ) (q : ℚ) :
    ((F.eval q : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (q : ℝ) := by
  have he := Polynomial.eval_map_apply (algebraMap ℚ ℝ) q (p := F)
  simpa using he.symm

private lemma eval_alg_nat (F : Polynomial ℚ) (n : ℕ) :
    algebraMap ℚ ℝ (F.eval (n : ℚ)) = (F.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  have he := Polynomial.eval_map_apply (algebraMap ℚ ℝ) (n : ℚ) (p := F)
  simpa using he.symm

private lemma eval_rat_cast_nat (F : Polynomial ℚ) (n : ℕ) :
    ((F.eval (n : ℚ) : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (n : ℝ) :=
  eval_alg_nat F n

private lemma eval_rat_cast_one (F : Polynomial ℚ) :
    ((F.eval 1 : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval 1 := by
  have he := Polynomial.eval_map_apply (algebraMap ℚ ℝ) (1 : ℚ) (p := F)
  simpa using he.symm

private lemma eval_rat_cast_zero (F : Polynomial ℚ) :
    ((F.eval 0 : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval 0 := by
  have he := Polynomial.eval_map_apply (algebraMap ℚ ℝ) (0 : ℚ) (p := F)
  simpa using he.symm

private lemma multiplier_continuants_pos {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) (hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0) (N : ℕ) :
    (multiplierCFPos k P).nums N =
      ((∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ k) *
        ((P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval 1)) *
      (∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) ∧
    (multiplierCFPos k P).dens N =
      (∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ k) *
        ((P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval 1) := by
  let PR := P.map (algebraMap ℚ ℝ)
  let RR := (multiplierQuot k 1 P).map (algebraMap ℚ ℝ)
  have hR_eval : ∀ n : ℕ, 1 ≤ n →
      PR.eval (n : ℝ) * RR.eval (n : ℝ) =
        (n : ℝ) ^ k * PR.eval ((n + 1 : ℕ) : ℝ) +
          ((n - 1 : ℕ) : ℝ) ^ k * PR.eval ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hq := h.eval_mul_multiplierQuot (n : ℚ)
    have hqR := congrArg (algebraMap ℚ ℝ) hq
    have hn_sub : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hn_add : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hn_sub, hn_add] at hqR
    simp only [map_mul, map_add, map_pow, map_one, map_natCast] at hqR
    rw [eval_alg_nat P n, eval_alg_nat (multiplierQuot k 1 P) n,
      eval_alg_nat P (n + 1), eval_alg_nat P (n - 1)] at hqR
    simpa only [one_mul] using hqR
  have hP_neR : ∀ n : ℕ, 1 ≤ n → PR.eval (n : ℝ) ≠ 0 := by
    intro n hn
    rw [← eval_rat_cast_nat P n]
    exact_mod_cast hP_int n hn
  have hP1 : PR.eval 1 ≠ 0 := by simpa using hP_neR 1 le_rfl
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | m
    · refine ⟨?_, ?_⟩
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))).nums 0 = _
        rw [polyCF_def, seqCF_def, cohenCF_nums_zero]
        simp
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))).dens 0 = _
        rw [polyCF_def, seqCF_def, cohenCF_dens_zero]
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, one_mul,
          zero_add, Nat.cast_one]
        exact (div_self hP1).symm
    · have h1 : Finset.Icc 1 1 = {1} := rfl
      have hP2 : PR.eval ((2 : ℕ) : ℝ) ≠ 0 := hP_neR 2 (by omega)
      have hR1 : RR.eval 1 = PR.eval ((2 : ℕ) : ℝ) / PR.eval 1 := by
        have h1' := hR_eval 1 le_rfl
        simp only [Nat.cast_one, one_pow, Nat.sub_self, Nat.cast_zero] at h1'
        rw [zero_pow (Nat.ne_of_gt hk), zero_mul, add_zero] at h1'
        rw [show ((1 + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h1'
        rw [eq_div_iff hP1, mul_comm]
        simpa using h1'
      refine ⟨?_, ?_⟩
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))).nums 1 = _
        rw [polyCF_nums_one, h1]
        simp only [mul_zero, zero_add, Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one,
          one_pow, one_mul]
        rw [show (1 + 1 : ℕ) = 2 by omega]
        change 1 / (PR.eval 1) ^ 2 =
          (PR.eval ((2 : ℕ) : ℝ) / PR.eval 1) * (1 / (PR.eval 1 * PR.eval ((2 : ℕ) : ℝ)))
        field_simp [hP1, hP2]
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) (-(X : Polynomial ℝ) ^ (2 * k))).dens 1 = _
        rw [polyCF_dens_one, h1]
        simp only [Finset.prod_singleton, Nat.cast_one, one_pow, one_mul]
        rw [show (1 + 1 : ℕ) = 2 by omega]
        exact hR1
    · obtain ⟨hn1, hd1⟩ := ih (m + 1) (by omega)
      obtain ⟨hn0, hd0⟩ := ih m (by omega)
      have hPm1 := hP_neR (m + 1) (by omega)
      have hPm2 := hP_neR (m + 2) (by omega)
      have hPm3 := hP_neR (m + 3) (by omega)
      have hR_m2 := hR_eval (m + 2) (by omega)
      have hR_m2' : RR.eval ((m + 2 : ℕ) : ℝ) =
          (((m + 2 : ℕ) : ℝ) ^ k * PR.eval ((m + 3 : ℕ) : ℝ) +
            ((m + 1 : ℕ) : ℝ) ^ k * PR.eval ((m + 1 : ℕ) : ℝ)) /
            PR.eval ((m + 2 : ℕ) : ℝ) := by
        rw [eq_div_iff hPm2, mul_comm]
        have hm_sub : ((m + 2 : ℕ) - 1 : ℕ) = m + 1 := by omega
        have hm_add : ((m + 2 : ℕ) + 1 : ℕ) = m + 3 := by omega
        rw [hm_sub, hm_add] at hR_m2
        exact hR_m2
      have hprod_m1 : ∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k =
          ((m + 1 : ℕ) : ℝ) ^ k * ∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_comm]
      have hprod_m2 : ∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k =
          ((m + 2 : ℕ) : ℝ) ^ k * ∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 2), mul_comm]
      have hpow2k : -((m + 1 : ℕ) : ℝ) ^ (2 * k) =
          -(((m + 1 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k) := by
        rw [two_mul, pow_add]
      have hS_split : ∑ n ∈ Finset.Icc 1 (m + 2),
            1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)) =
          (∑ n ∈ Finset.Icc 1 (m + 1),
            1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            1 / (((m + 2 : ℕ) : ℝ) ^ k * PR.eval ((m + 2 : ℕ) : ℝ) *
              PR.eval ((m + 3 : ℕ) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
      have hS_step : ∑ n ∈ Finset.Icc 1 (m + 1),
            1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)) =
          (∑ n ∈ Finset.Icc 1 m,
            1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            1 / (((m + 1 : ℕ) : ℝ) ^ k * PR.eval ((m + 1 : ℕ) : ℝ) *
              PR.eval ((m + 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      constructor
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2)
            (-(X : Polynomial ℝ) ^ (2 * k))).nums (m + 2) = _
        rw [polyCF_nums_add_two]
        change RR.eval ((m + 2 : ℕ) : ℝ) * (multiplierCFPos k P).nums (m + 1) +
          (-(X : Polynomial ℝ) ^ (2 * k)).eval ((m + 1 : ℕ) : ℝ) *
            (multiplierCFPos k P).nums m = _
        rw [hn1, hn0]
        simp only [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X]
        change RR.eval ((m + 2 : ℕ) : ℝ) *
            ((∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k) *
              (PR.eval ((m + 2 : ℕ) : ℝ) / PR.eval 1) *
              ∑ n ∈ Finset.Icc 1 (m + 1),
                1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            (-((m + 1 : ℕ) : ℝ) ^ (2 * k)) *
              ((∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k) *
                (PR.eval ((m + 1 : ℕ) : ℝ) / PR.eval 1) *
                ∑ n ∈ Finset.Icc 1 m,
                  1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) =
          (∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k) *
            (PR.eval ((m + 3 : ℕ) : ℝ) / PR.eval 1) *
            ∑ n ∈ Finset.Icc 1 (m + 2),
              1 / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))
        rw [hR_m2', hpow2k, hS_split, hS_step, hprod_m2, hprod_m1]
        have hm1_0 : ((m + 1 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
        have hm2_0 : ((m + 2 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hP1, hPm1, hPm2, hPm3, hm1_0, hm2_0]
        ring
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2)
            (-(X : Polynomial ℝ) ^ (2 * k))).dens (m + 2) = _
        rw [polyCF_dens_add_two]
        change RR.eval ((m + 2 : ℕ) : ℝ) * (multiplierCFPos k P).dens (m + 1) +
          (-(X : Polynomial ℝ) ^ (2 * k)).eval ((m + 1 : ℕ) : ℝ) *
            (multiplierCFPos k P).dens m = _
        rw [hd1, hd0]
        simp only [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X]
        change RR.eval ((m + 2 : ℕ) : ℝ) *
            ((∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k) *
              (PR.eval ((m + 2 : ℕ) : ℝ) / PR.eval 1)) +
            (-((m + 1 : ℕ) : ℝ) ^ (2 * k)) *
              ((∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k) *
                (PR.eval ((m + 1 : ℕ) : ℝ) / PR.eval 1)) =
          (∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k) *
            (PR.eval ((m + 3 : ℕ) : ℝ) / PR.eval 1)
        rw [hR_m2', hpow2k, hprod_m2, hprod_m1]
        field_simp [hP1, hPm2]
        ring

/-- **Proposition 2.1 (1)**: For $k \ge 1$, `IsPolyMultiplier k 1 P` with $k + 2 \deg P \ge 2$,
`multiplierCFPos k P` converges to `multiplierSeriesPos k P`. -/
theorem convergesTo_multiplierCF_pos {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (hk2 : 2 ≤ k + 2 * P.natDegree) (h : IsPolyMultiplier k 1 P) :
    ConvergesTo (multiplierCFPos k P) (multiplierSeriesPos k P) := by
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hk (Or.inl rfl) (n : ℤ)
  have hsum := summable_multiplierSeries_pos hk2 h.ne_zero
  have hhas : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (multiplierSeriesPos k P)) := by
    have hcongr : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) =
        ∑ m ∈ Finset.range N, 1 / (((m + 1 : ℕ) : ℝ) ^ k *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]
    simp_rw [hcongr]
    exact hsum.hasSum.tendsto_sum_nat
  rw [convergesTo_iff]
  refine hhas.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  obtain ⟨hnN, hdN⟩ := multiplier_continuants_pos hk h hP_int N
  have hden0 : (multiplierCFPos k P).dens N ≠ 0 := by
    rw [hdN]
    refine mul_ne_zero ?_ (div_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero k (by
        have := (Finset.mem_Icc.mp hi).1; positivity)
    · rw [← eval_rat_cast_nat P (N + 1)]
      exact_mod_cast hP_int (N + 1) (by omega)
    · rw [← eval_rat_cast_one P]
      exact_mod_cast hP_int 1 le_rfl
  change _ = (multiplierCFPos k P).nums N / (multiplierCFPos k P).dens N
  rw [hnN, hdN, mul_div_cancel_left₀]
  exact hdN ▸ hden0

/-- **Bidegree bound for Proposition 2.1**: Let $d_R = \deg R$ where
$R = \mathrm{multiplierQuot}\,k\,1\,P$. Then `multiplierCFPos k P` has bidegree at most
`(d_R, 2k)`. -/
theorem hasBidegreeAtMost_multiplierCF_pos (k : ℕ) (P : Polynomial ℚ) :
    HasBidegreeAtMost (multiplierCFPos k P) ((multiplierQuot k 1 P).natDegree) (2 * k) :=
  hasBidegreeAtMost_polyCF 0 (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2)
    Polynomial.natDegree_map_le (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow])

/-- Bidegree $(k, 2k)$ for `multiplierCFPos k P` whenever `IsPolyMultiplier k 1 P`. -/
theorem hasBidegreeAtMost_multiplierCF_pos_le {k : ℕ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) : HasBidegreeAtMost (multiplierCFPos k P) k (2 * k) :=
  (hasBidegreeAtMost_multiplierCF_pos k P).mono (natDegree_multiplierQuot_le h) le_rfl

/-- Exact $\mathbb{Q}$-linear-combination expansion of `multiplierSeriesPos k P` into
$\mathbb{Q} + \sum_{j = 2}^k \mathbb{Q} \zeta(j)$ (Proposition 2.1 (2)). -/
theorem multiplierSeriesPos_eq_rat_add_sum_zeta {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) :
    ∃ (r : ℚ) (c : ℕ → ℚ),
      multiplierSeriesPos k P = (r : ℝ) + ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZeta j := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, U, hU_deg, hpf⟩ := h.partialFraction_decomp hk1 (Or.inl rfl)
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hk1 (Or.inl rfl) (n : ℤ)
  have hU_lim : Filter.Tendsto
      (fun N : ℕ ↦ (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
        (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_poly_div_poly_zero (Polynomial.map_ne_zero h.ne_zero) ?_
    rcases hU_deg with hU0 | hlt
    · exact Or.inl (by rw [hU0, Polynomial.map_zero])
    · refine Or.inr ?_
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
      exact hlt
  have htele : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N,
        ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) =
      (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) -
        (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · have hN0 : N = 0 := by omega
        subst hN0
        simp [Finset.Icc_self]
        norm_num
      · rw [Finset.sum_Icc_succ_top hN, ih (by omega)]
        have hsub : ((N + 1 : ℕ) - 1 : ℕ) = N := by omega
        rw [hsub]
        ring
  have hS_decomp : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
      (c 1 : ℝ) * (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) +
        ((∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ j) +
          ((U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) -
            (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1)) := by
    intro N hN
    have hcongr : ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, ((∑ j ∈ Finset.Icc 1 k, (c j : ℝ) / (n : ℝ) ^ j) +
          ((U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
            (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
              (P.map (algebraMap ℚ ℝ)).eval (n : ℝ))) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      exact IsPolyMultiplier.partialFraction_eval_pos hpf hn1 (hP_int n hn1)
        (hP_int (n + 1) (by omega))
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm, htele N hN]
    have hIcc_split : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have h1_sum : (∑ x ∈ Finset.Icc 1 N, (c 1 : ℝ) / (x : ℝ) ^ 1) =
        (c 1 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [pow_one, mul_one_div]
    have hj_sum : (∑ x ∈ Finset.Icc 2 k, ∑ n ∈ Finset.Icc 1 N, (c x : ℝ) / (n : ℝ) ^ x) =
        ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1_sum, hj_sum]
    ring
  have hsum_tail : Filter.Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ j) +
        ((U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) -
          (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1))
      Filter.atTop
      (nhds ((∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZeta j) +
        (0 - (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1))) := by
    refine Filter.Tendsto.add ?_ (hU_lim.sub tendsto_const_nhds)
    refine tendsto_finset_sum_real (Finset.Icc 2 k) fun j hj ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta (Finset.mem_Icc.mp hj).1)
  have hsum_LHS : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (multiplierSeriesPos k P)) := by
    have hcongr : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) =
        ∑ m ∈ Finset.range N, 1 / (((m + 1 : ℕ) : ℝ) ^ k *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]
    simp_rw [hcongr]
    exact (summable_multiplierSeries_pos (by omega : 2 ≤ k + 2 * P.natDegree)
      h.ne_zero).hasSum.tendsto_sum_nat
  have hc1_zero : c 1 = 0 := by
    by_contra hc1
    have hc1R : (c 1 : ℝ) ≠ 0 := by exact_mod_cast hc1
    have hharm_conv : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((multiplierSeriesPos k P -
          ((∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZeta j) +
            (0 - (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1))) /
            (c 1 : ℝ))) := by
      have hsub_tend := (hsum_LHS.sub hsum_tail).div_const (c 1 : ℝ)
      refine hsub_tend.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      rw [hS_decomp N hN]
      field_simp [hc1R]; ring
    exact not_tendsto_atTop_of_tendsto_nhds hharm_conv (by
      have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
      refine ht.congr fun N ↦ ?_
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
        push_cast; ring)
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop
      (nhds ((∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZeta j) +
        (0 - (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1))) := by
    refine hsum_tail.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [hS_decomp N hN, hc1_zero, Rat.cast_zero, zero_mul, zero_add]
  have hlim := tendsto_nhds_unique hsum_LHS h1
  have hU0 : (U.map (algebraMap ℚ ℝ)).eval 0 = ((U.eval (0 : ℚ) : ℚ) : ℝ) :=
    (eval_rat_cast_zero U).symm
  have hP1R : (P.map (algebraMap ℚ ℝ)).eval 1 = ((P.eval (1 : ℚ) : ℚ) : ℝ) :=
    (eval_rat_cast_one P).symm
  refine ⟨-(U.eval 0 / P.eval 1), c, ?_⟩
  rw [hlim, hU0, hP1R, Rat.cast_neg, Rat.cast_div]
  ring

private lemma isRationalPeriodLe_rat_add_log_two_add_sum_zetaStar {k : ℕ} (hk : 1 ≤ k)
    (r : ℚ) (c : ℕ → ℚ) :
    IsRationalPeriodLe k ((r : ℝ) + (c 1 : ℝ) * Real.log 2 +
      ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j) := by
  classical
  let Q₀ : Polynomial ℚ := (X + 1) ^ k
  let P₀ : Polynomial ℚ := ∑ j ∈ Finset.Icc 1 k, (X + 1) ^ (k - j)
  let ψ : ℕ → ℕ → ℚ := fun s m ↦
    if 2 ^ s ∣ m then (if (m / 2 ^ s) % 2 = 1 then 1 else -1) else 0
  let u₀ : ℚ := -r / (k : ℚ)
  let b : ℕ → ℚ := fun j ↦ (if j = 1 then c 1 else (2 : ℚ) ^ (j - 1) * c j) - u₀
  let F : Polynomial ℚ :=
    X * Lagrange.interpolate (Finset.Icc 1 k) (fun j ↦ (2⁻¹ : ℚ) ^ j) (fun j ↦ (2 : ℚ) ^ j * b j)
  let u : ℕ → ℚ := fun s ↦ if s = 0 then u₀ else F.coeff s
  let χ : ℕ → ℚ := fun n ↦ ∑ s ∈ Finset.range (k + 1), u s * ψ s (n + 1)
  have hQ₀0 : Q₀ ≠ 0 := pow_ne_zero k (by
    intro h0
    have h00 := congrArg (Polynomial.eval 0) h0
    simp at h00)
  have hQ₀_deg : Q₀.natDegree ≤ k := by
    dsimp [Q₀]
    refine natDegree_pow_le.trans ?_
    rw [show (X + 1 : Polynomial ℚ).natDegree = 1 by compute_degree!, mul_one]
  have hQ₀_eval : ∀ n : ℕ, 1 ≤ n → Q₀.eval (n : ℚ) ≠ 0 := fun n hn ↦ by
    dsimp [Q₀]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    positivity
  have hper : Function.Periodic χ (2 ^ (k + 1)) := by
    intro n
    dsimp [χ]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow_dvd : 2 ^ s ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hpow2_dvd : 2 ^ (s + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hpow2_dvd
    have hmod_dvd : 2 ^ s ∣ (n + 2 ^ (k + 1) + 1) ↔ 2 ^ s ∣ (n + 1) := by
      have hadd : n + 2 ^ (k + 1) + 1 = 2 ^ (k + 1) + (n + 1) := by omega
      rw [hadd]
      exact Nat.dvd_add_right hpow_dvd
    have hdiv_mod : ((n + 2 ^ (k + 1) + 1) / 2 ^ s) % 2 = ((n + 1) / 2 ^ s) % 2 := by
      have hadd : n + 2 ^ (k + 1) + 1 = (n + 1) + (2 * q) * 2 ^ s := by
        have hpow' : 2 ^ (k + 1) = (2 * q) * 2 ^ s := by
          calc 2 ^ (k + 1) = 2 ^ (s + 1) * q := hq
            _ = (2 ^ s * 2) * q := by rw [pow_succ]
            _ = (2 * q) * 2 ^ s := by ring
        omega
      rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos two_pos), Nat.add_mul_mod_self_left]
    dsimp [ψ]
    by_cases hdv : 2 ^ s ∣ n + 1
    · have hdv2 : 2 ^ s ∣ n + 2 ^ (k + 1) + 1 := hmod_dvd.mpr hdv
      simp [hdv, hdv2, hdiv_mod]
    · have hdv2 : ¬ 2 ^ s ∣ n + 2 ^ (k + 1) + 1 := fun h ↦ hdv (hmod_dvd.mp h)
      simp [hdv, hdv2]
  have hfrac : ∀ n : ℕ, P₀.eval (n : ℚ) / Q₀.eval (n : ℚ) =
      ∑ j ∈ Finset.Icc 1 k, 1 / ((n : ℚ) + 1) ^ j := by
    intro n
    dsimp [P₀, Q₀]
    rw [Polynomial.eval_finsetSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [div_eq_div_iff (pow_ne_zero k hn1) (pow_ne_zero j hn1), one_mul, ← pow_add,
      Nat.sub_add_cancel hjk]
  have hψ_one : ∀ s : ℕ, ψ s 1 = if s = 0 then 1 else 0 := by
    intro s
    rcases s with _ | s
    · simp [ψ]
    · have hndvd : ¬ 2 ^ (s + 1) ∣ 1 := by
        intro hd
        have := Nat.le_of_dvd one_pos hd
        have h2 : 2 ≤ 2 ^ (s + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [ψ, hndvd]
  have hψ_lim : ∀ s ∈ Finset.range (k + 1), ∀ j ∈ Finset.Icc 1 k,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j)
        Filter.atTop
        (nhds (((2⁻¹ : ℝ) ^ j) ^ s *
          (if j = 1 then Real.log 2 else cohenZetaStar j / (2 : ℝ) ^ (j - 1)) -
            if s = 0 then 1 else 0)) := by
    intro s _ j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hshift : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, (ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j) =
        (∑ m ∈ Finset.Icc 1 (N + 1), (ψ s m : ℝ) / (m : ℝ) ^ j) - (ψ s 1 : ℝ) := by
      intro N
      have hsucc : ∑ m ∈ Finset.Icc 1 (N + 1), (ψ s m : ℝ) / (m : ℝ) ^ j =
          (ψ s 1 : ℝ) / (1 : ℝ) ^ j +
            ∑ n ∈ Finset.Icc 1 N, (ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2), ih,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
          push_cast; ring
      rw [hsucc, one_pow, div_one]
      ring
    have hdyadic : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (ψ s m : ℝ) / (m : ℝ) ^ j =
        ((2⁻¹ : ℝ) ^ j) ^ s *
          ∑ t ∈ Finset.Icc 1 (M / 2 ^ s), (-1 : ℝ) ^ (t - 1) / (t : ℝ) ^ j := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
        by_cases hd : 2 ^ s ∣ M + 1
        · obtain ⟨t, ht⟩ := hd
          have ht_pos : 1 ≤ t := by
            by_contra ht0
            have : t = 0 := by omega
            subst this; simp at ht
          have hpow_pos : 0 < 2 ^ s := Nat.pow_pos two_pos
          have hM_div : M / 2 ^ s = t - 1 := by
            have hM1 : M + 1 = (t - 1) * 2 ^ s + 2 ^ s := by
              calc M + 1 = 2 ^ s * t := ht
                _ = 2 ^ s * (t - 1 + 1) := by congr 1; omega
                _ = (t - 1) * 2 ^ s + 2 ^ s := by ring
            have hM : M = (2 ^ s - 1) + (t - 1) * 2 ^ s := by omega
            rw [hM, Nat.add_mul_div_right _ _ hpow_pos,
              Nat.div_eq_of_lt (by omega : 2 ^ s - 1 < 2 ^ s), zero_add]
          have hM1_div : (M + 1) / 2 ^ s = t := by
            rw [ht, Nat.mul_div_right _ hpow_pos]
          rw [hM_div, hM1_div, show t = (t - 1) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ (t - 1) + 1), mul_add]
          congr 1
          have hsign : (ψ s (M + 1) : ℝ) = (-1 : ℝ) ^ ((t - 1 + 1) - 1) := by
            have hd' : 2 ^ s ∣ M + 1 := ⟨t, ht⟩
            dsimp [ψ]
            simp only [hd', ↓reduceIte, hM1_div]
            rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
            · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
              have hodd : Odd (t - 1) := ⟨q - 1, by omega⟩
              simp [hmod, hodd.neg_one_pow]
            · obtain ⟨q, hq⟩ := Nat.odd_iff.mpr hmod
              have heven : Even (t - 1) := ⟨q, by omega⟩
              simp [hmod, heven.neg_one_pow]
          have hcast : ((M + 1 : ℕ) : ℝ) = (2 : ℝ) ^ s * (((t - 1 + 1 : ℕ) : ℝ)) := by
            have : M + 1 = 2 ^ s * (t - 1 + 1) := by
              calc M + 1 = 2 ^ s * t := ht
                _ = 2 ^ s * (t - 1 + 1) := by congr 1; omega
            exact_mod_cast this
          rw [hsign, hcast, mul_pow, inv_pow, ← pow_mul, mul_comm s j, pow_mul, inv_pow]
          ring
        · have hdiv_eq : (M + 1) / 2 ^ s = M / 2 ^ s := by
            have hpow_pos : 0 < 2 ^ s := Nat.pow_pos two_pos
            have hrem_pos : 0 < (M + 1) % 2 ^ s :=
              Nat.pos_of_ne_zero fun h0 ↦ hd (Nat.dvd_of_mod_eq_zero h0)
            have hM1_eq : M + 1 = (M + 1) % 2 ^ s + ((M + 1) / 2 ^ s) * 2 ^ s := by
              have := Nat.div_add_mod (M + 1) (2 ^ s)
              have hcomm : 2 ^ s * ((M + 1) / 2 ^ s) = ((M + 1) / 2 ^ s) * 2 ^ s := mul_comm _ _
              omega
            have hM_eq : M = ((M + 1) % 2 ^ s - 1) + ((M + 1) / 2 ^ s) * 2 ^ s := by omega
            have hlt : (M + 1) % 2 ^ s - 1 < 2 ^ s := by
              have := Nat.mod_lt (M + 1) hpow_pos
              omega
            conv_rhs => rw [hM_eq]
            rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt, zero_add]
          have hψ0 : ψ s (M + 1) = 0 := by dsimp [ψ]; simp [hd]
          rw [hdiv_eq, hψ0, Rat.cast_zero, zero_div, add_zero]
    have hdiv_tend : Filter.Tendsto (fun N : ℕ ↦ (N + 1) / 2 ^ s) Filter.atTop Filter.atTop :=
      (Nat.tendsto_div_const_atTop (Nat.pow_pos two_pos).ne').comp (tendsto_add_atTop_nat 1)
    have halt := ((tendsto_alternating_sum_cohenZetaStar hj1).comp hdiv_tend).const_mul
      (((2⁻¹ : ℝ) ^ j) ^ s)
    have halt_lim : (((2⁻¹ : ℝ) ^ j) ^ s) * (cohenZetaStar j / (2 : ℝ) ^ (j - 1)) =
        ((2⁻¹ : ℝ) ^ j) ^ s *
          (if j = 1 then Real.log 2 else cohenZetaStar j / (2 : ℝ) ^ (j - 1)) := by
      split_ifs with hj_eq
      · subst hj_eq; simp [cohenZetaStar_one]
      · rfl
    have hψ1R : (if s = 0 then (1 : ℝ) else 0) = (ψ s 1 : ℝ) := by
      rw [hψ_one s]; split_ifs <;> simp
    have hmain := (halt.sub (tendsto_const_nhds (x := (if s = 0 then (1 : ℝ) else 0)))).congr
      fun N ↦ by
        simp only [Function.comp_apply]
        rw [← hdyadic (N + 1), hψ1R, ← hshift N]
    rw [halt_lim] at hmain
    exact hmain
  have hF_prop : ∀ j ∈ Finset.Icc 1 k,
      ∑ s ∈ Finset.Icc 1 k, u s * ((2⁻¹ : ℚ) ^ j) ^ s = b j := by
    intro j hj
    have hinj : Set.InjOn (fun i : ℕ ↦ (2⁻¹ : ℚ) ^ i) (Finset.Icc 1 k) := by
      intro x _ y _ hxy
      have hpow : (2 : ℚ) ^ x = (2 : ℚ) ^ y := by
        have hxy' : ((2 : ℚ) ^ x)⁻¹ = ((2 : ℚ) ^ y)⁻¹ := by simpa [inv_pow] using hxy
        exact inv_inj.mp hxy'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd hpow (ne_of_lt (pow_lt_pow_right₀ one_lt_two hlt))
      · exact absurd hpow.symm (ne_of_lt (pow_lt_pow_right₀ one_lt_two hlt))
    let G : Polynomial ℚ :=
      Lagrange.interpolate (Finset.Icc 1 k) (fun i ↦ (2⁻¹ : ℚ) ^ i) (fun i ↦ (2 : ℚ) ^ i * b i)
    have hG_deg_lt : G.degree < ((Finset.Icc 1 k).card : ℕ) :=
      Lagrange.degree_interpolate_lt _ hinj
    have hcard : (Finset.Icc 1 k).card = k := by simp
    rw [hcard] at hG_deg_lt
    have hF_eq : F = X * G := rfl
    have hF_deg_lt : F.natDegree < k + 1 := by
      rw [hF_eq]
      rcases eq_or_ne G 0 with hG0 | hG0
      · rw [hG0, mul_zero, Polynomial.natDegree_zero]; omega
      · have hG_nat : G.natDegree < k := by
          rw [Polynomial.degree_eq_natDegree hG0, Nat.cast_lt] at hG_deg_lt
          exact hG_deg_lt
        rw [Polynomial.natDegree_X_mul hG0]
        omega
    have hF_eval : F.eval ((2⁻¹ : ℚ) ^ j) = b j := by
      rw [hF_eq, Polynomial.eval_mul, Polynomial.eval_X,
        Lagrange.eval_interpolate_at_node _ hinj hj, inv_pow]
      have h2j0 : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
      field_simp [h2j0]
    have hF_0 : F.coeff 0 = 0 := by rw [hF_eq]; exact Polynomial.coeff_X_mul_zero G
    rw [Polynomial.eval_eq_sum_range' hF_deg_lt,
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1),
      hF_0, zero_mul, zero_add] at hF_eval
    have hIco_eq : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := rfl
    rw [hIco_eq] at hF_eval
    rw [← hF_eval]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
    dsimp [u]
    simp [hs0]
  refine isRationalPeriodLe_of_series (k := k) (M := 2 ^ (k + 1)) (Nat.pow_pos two_pos)
    (P := P₀) (Q := Q₀) hper hQ₀0 hQ₀_deg hQ₀_eval ?_
  have hsum_split : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, ((χ n * (P₀.eval (n : ℚ) / Q₀.eval (n : ℚ)) : ℚ) : ℝ)) =
        ∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k, (u s : ℝ) *
          ∑ n ∈ Finset.Icc 1 N, (ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j := by
    intro N
    have hterm : ∀ n : ℕ, ((χ n * (P₀.eval (n : ℚ) / Q₀.eval (n : ℚ)) : ℚ) : ℝ) =
        ∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          (u s : ℝ) * ((ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j) := by
      intro n
      dsimp [χ]
      rw [hfrac n, Finset.sum_mul, Rat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hlim_sum : Filter.Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.Icc 1 k, (u s : ℝ) *
          ∑ n ∈ Finset.Icc 1 N, (ψ s (n + 1) : ℝ) / ((n : ℝ) + 1) ^ j)
      Filter.atTop
      (nhds (∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k, (u s : ℝ) *
        (((2⁻¹ : ℝ) ^ j) ^ s *
          (if j = 1 then Real.log 2 else cohenZetaStar j / (2 : ℝ) ^ (j - 1)) -
            if s = 0 then 1 else 0))) := by
    refine tendsto_finset_sum_real (Finset.range (k + 1)) fun s hs ↦ ?_
    refine tendsto_finset_sum_real (Finset.Icc 1 k) fun j hj ↦ ?_
    exact tendsto_const_nhds.mul (hψ_lim s hs j hj)
  have hlim_eq : (∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k, (u s : ℝ) *
        (((2⁻¹ : ℝ) ^ j) ^ s *
          (if j = 1 then Real.log 2 else cohenZetaStar j / (2 : ℝ) ^ (j - 1)) -
            if s = 0 then 1 else 0)) =
      (r : ℝ) + (c 1 : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j := by
    let g : ℕ → ℝ := fun j ↦ if j = 1 then Real.log 2 else cohenZetaStar j / (2 : ℝ) ^ (j - 1)
    have hsplit1 : (∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          (u s : ℝ) * (((2⁻¹ : ℝ) ^ j) ^ s * g j - if s = 0 then 1 else 0)) =
        (∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          ((u s : ℝ) * ((2⁻¹ : ℝ) ^ j) ^ s) * g j) -
        ∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          (u s : ℝ) * (if s = 0 then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm2 : ∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          (u s : ℝ) * (if s = 0 then 1 else 0) = -(r : ℝ) := by
      rw [Finset.sum_eq_single 0 (fun s _ hs0 ↦ by simp [hs0]) (fun h0 ↦ by simp at h0)]
      simp only [↓reduceIte, mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, u, u₀]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hk0]
    have hterm1 : (∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
          ((u s : ℝ) * ((2⁻¹ : ℝ) ^ j) ^ s) * g j) =
        ∑ j ∈ Finset.Icc 1 k,
          ((u₀ + b j : ℚ) : ℝ) * g j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1)]
      have hIco_eq : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := rfl
      rw [hIco_eq]
      congr 1
      have hFu := hF_prop j hj
      rw [Rat.cast_add, ← hFu]
      push_cast
      simp [u]
    have hterm1' : (∑ j ∈ Finset.Icc 1 k, ((u₀ + b j : ℚ) : ℝ) * g j) =
        (c 1 : ℝ) * Real.log 2 + ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j := by
      have hIcc_split : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_split, Finset.sum_insert (by simp)]
      have hj1 : ((u₀ + b 1 : ℚ) : ℝ) * g 1 = (c 1 : ℝ) * Real.log 2 := by
        dsimp [b, g]
        simp
      have hj2 : ∑ j ∈ Finset.Icc 2 k, ((u₀ + b j : ℚ) : ℝ) * g j =
          ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj2' : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_ne1 : j ≠ 1 := by omega
        dsimp [b, g]
        simp only [hj_ne1, ↓reduceIte, add_sub_cancel]
        rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
        have h2p : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
        field_simp [h2p]
      rw [hj1, hj2]
    rw [hsplit1, hterm2, hterm1, hterm1']
    ring
  rw [hlim_eq] at hlim_sum
  exact hlim_sum.congr fun N ↦ (hsum_split N).symm

/-- **Proposition 2.1 (2)**: If $k \ge 2$ and `IsPolyMultiplier k 1 P`, then
`multiplierSeriesPos k P` is a rational period of degree at most $k$. -/
theorem isRationalPeriodLe_multiplierSeries_pos {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) :
    IsRationalPeriodLe k (multiplierSeriesPos k P) := by
  obtain ⟨r, c, hS⟩ := multiplierSeriesPos_eq_rat_add_sum_zeta hk h
  let c' : ℕ → ℚ := fun j ↦ if j = 1 then 0 else c j / ((2 : ℚ) ^ (j - 1) - 1)
  have hS' : multiplierSeriesPos k P = (r : ℝ) + (c' 1 : ℝ) * Real.log 2 +
      ∑ j ∈ Finset.Icc 2 k, (c' j : ℝ) * cohenZetaStar j := by
    rw [hS, show c' 1 = 0 by simp [c'], Rat.cast_zero, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_ne1 : j ≠ 1 := by omega
    have hpow_ne0 : ((2 : ℝ) ^ (j - 1) - 1) ≠ 0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    dsimp [c']
    simp only [hj_ne1, ↓reduceIte]
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one,
      cohenZetaStar_of_two_le hj2]
    field_simp [hpow_ne0]
  rw [hS']
  exact isRationalPeriodLe_rat_add_log_two_add_sum_zetaStar (by omega : 1 ≤ k) r c'

/-- Corollary of Proposition 2.1 (2): if $k \ge 2$ and `IsPolyMultiplier k 1 P`, then
`multiplierSeriesPos k P` lies in `rationalPeriodSpan k`. -/
theorem mem_rationalPeriodSpan_multiplierSeries_pos {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) :
    multiplierSeriesPos k P ∈ rationalPeriodSpan k :=
  mem_rationalPeriodSpan_of_isRationalPeriodLe (isRationalPeriodLe_multiplierSeries_pos hk h)

/-! ### 2. Proposition 2.2: Alternating Polynomial Multipliers (`ε = -1`) -/

/-- The alternating series $\sum_{n \ge 1} \frac{(-1)^{n - 1}}{n^k P(n) P(n + 1)}$ associated to
`P` and `k`. -/
noncomputable def multiplierSeriesAlt (k : ℕ) (P : Polynomial ℚ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ k *
    (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
    (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ))

/-- Definitional unfolding of `multiplierSeriesAlt`. -/
theorem multiplierSeriesAlt_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierSeriesAlt k P = ∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ k *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ)) := by rfl

/-- Polynomial continued fraction `[[0, R(n)], [1 / P(1)^2, n^{2k}]]` for Proposition 2.2. -/
noncomputable def multiplierCFAlt (k : ℕ) (P : Polynomial ℚ) : GenContFract ℝ :=
  polyCF 0 ((multiplierQuot k (-1) P).map (algebraMap ℚ ℝ))
    (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))

/-- Definitional unfolding of `multiplierCFAlt`. -/
theorem multiplierCFAlt_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierCFAlt k P =
      polyCF 0 ((multiplierQuot k (-1) P).map (algebraMap ℚ ℝ))
        (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k)) := by rfl

/-- Statement continued fraction `[[0, R(n)], [1 / P(0)^2, n^{2k}]]` from `main.tex` line 272,
which equals `multiplierCFAlt k P` via Bogdanov's identity $P(0)^2 = P(1)^2$. -/
noncomputable def multiplierCFAltLiteral (k : ℕ) (P : Polynomial ℚ) : GenContFract ℝ :=
  polyCF 0 ((multiplierQuot k (-1) P).map (algebraMap ℚ ℝ))
    (1 / ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))

/-- Definitional unfolding of `multiplierCFAltLiteral`. -/
theorem multiplierCFAltLiteral_def (k : ℕ) (P : Polynomial ℚ) :
    multiplierCFAltLiteral k P =
      polyCF 0 ((multiplierQuot k (-1) P).map (algebraMap ℚ ℝ))
        (1 / ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2) ((X : Polynomial ℝ) ^ (2 * k)) := by rfl

/-- Partial-sum convergence of $\sum_{n = 1}^N (-1)^{n - 1}/(n^k P(n) P(n+1))$
for any $k \ge 1$ and $P \neq 0$ satisfying `IsPolyMultiplier k (-1) P`. -/
theorem tendsto_multiplierSeries_alt {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) :
    ∃ S : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds S) ∧
      (∃ (r : ℚ) (c : ℕ → ℚ),
        S = (r : ℝ) + (c 1 : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j) := by
  have hε : (-1 : ℚ) = 1 ∨ (-1 : ℚ) = -1 := Or.inr rfl
  obtain ⟨c, U, hU_deg, hpf⟩ := h.partialFraction_decomp hk hε
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hk hε (n : ℤ)
  have hU_lim : Filter.Tendsto
      (fun N : ℕ ↦ (-1 : ℝ) ^ (N - 1) * (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
        (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun N : ℕ ↦ (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      refine tendsto_poly_div_poly_zero (Polynomial.map_ne_zero h.ne_zero) ?_
      rcases hU_deg with hU0 | hlt
      · exact Or.inl (by rw [hU0, Polynomial.map_zero])
      · refine Or.inr ?_
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
        exact hlt
    have hbd : ∀ N : ℕ, ‖(-1 : ℝ) ^ (N - 1) * (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
        (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ)‖ ≤
        ‖(U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ)‖ := by
      intro N
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
    have h0n : Filter.Tendsto
        (fun N : ℕ ↦ ‖(U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ)‖)
        Filter.atTop (nhds 0) := by
      simpa using h0.norm
    exact squeeze_zero_norm hbd h0n
  have htele : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) * (U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          (-1 : ℝ) ^ n * (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)) =
      (-1 : ℝ) ^ (N - 1) * (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) +
        (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · have hN0 : N = 0 := by omega
        subst hN0
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
          pow_one, Nat.cast_one, Nat.cast_zero, neg_mul]
        norm_num
        ring
      · rw [Finset.sum_Icc_succ_top hN, ih (by omega)]
        have hsub : ((N + 1 : ℕ) - 1 : ℕ) = N := by omega
        have hpow1 : (-1 : ℝ) ^ (N + 1) = -((-1 : ℝ) ^ N) := by
          rw [pow_succ]; ring
        have hpow : (-1 : ℝ) ^ N = -((-1 : ℝ) ^ (N - 1)) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
          simp [pow_succ]
        rw [hsub, hpow1, hpow]
        ring
  have hU0 : (U.map (algebraMap ℚ ℝ)).eval 0 = ((U.eval (0 : ℚ) : ℚ) : ℝ) :=
    (eval_rat_cast_zero U).symm
  have hP1R : (P.map (algebraMap ℚ ℝ)).eval 1 = ((P.eval (1 : ℚ) : ℚ) : ℝ) :=
    (eval_rat_cast_one P).symm
  let c' : ℕ → ℚ := fun j ↦ if j = 1 then c 1 else c j / (2 : ℚ) ^ (j - 1)
  let S : ℝ := (U.eval 0 / P.eval 1 : ℚ) + (c' 1 : ℝ) * Real.log 2 +
    ∑ j ∈ Finset.Icc 2 k, (c' j : ℝ) * cohenZetaStar j
  refine ⟨S, ?_, ⟨U.eval 0 / P.eval 1, c', rfl⟩⟩
  have hS_decomp : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
      (c 1 : ℝ) * (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ)) +
        (∑ j ∈ Finset.Icc 2 k, (c j : ℝ) *
          ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j) +
        ((-1 : ℝ) ^ (N - 1) * (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) +
          (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1) := by
    intro N hN
    have hcongr : ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N,
          ((∑ j ∈ Finset.Icc 1 k, (c j : ℝ) * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j)) +
            ((-1 : ℝ) ^ (n - 1) * (U.map (algebraMap ℚ ℝ)).eval (n : ℝ) /
                (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
              (-1 : ℝ) ^ n * (U.map (algebraMap ℚ ℝ)).eval ((n - 1 : ℕ) : ℝ) /
                (P.map (algebraMap ℚ ℝ)).eval (n : ℝ))) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      exact IsPolyMultiplier.partialFraction_eval_alt hpf hn1 (hP_int n hn1)
        (hP_int (n + 1) (by omega))
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm, htele N hN]
    have hIcc_split : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have h1_sum : (∑ x ∈ Finset.Icc 1 N, (c 1 : ℝ) * ((-1 : ℝ) ^ (x - 1) / (x : ℝ) ^ 1)) =
        (c 1 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by rw [pow_one]
    have hj_sum : (∑ x ∈ Finset.Icc 2 k,
          ∑ n ∈ Finset.Icc 1 N, (c x : ℝ) * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ x)) =
        ∑ j ∈ Finset.Icc 2 k,
          (c j : ℝ) * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h1_sum, hj_sum]
  have h1_tend : Filter.Tendsto
      (fun N : ℕ ↦ (c 1 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ))
      Filter.atTop (nhds ((c 1 : ℝ) * Real.log 2)) := by
    refine tendsto_const_nhds.mul ?_
    have ht := tendsto_alternating_sum_cohenZetaStar (le_rfl : 1 ≤ 1)
    rw [cohenZetaStar_one] at ht
    simpa using ht
  have hj_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) *
        ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ j)
      Filter.atTop (nhds (∑ j ∈ Finset.Icc 2 k, (c j : ℝ) *
        (cohenZetaStar j / (2 : ℝ) ^ (j - 1)))) := by
    refine tendsto_finset_sum_real (Finset.Icc 2 k) fun j hj ↦ ?_
    exact tendsto_const_nhds.mul
      (tendsto_alternating_sum_cohenZetaStar (by have := (Finset.mem_Icc.mp hj).1; omega))
  have htail_tend : Filter.Tendsto
      (fun N : ℕ ↦ (-1 : ℝ) ^ (N - 1) * (U.map (algebraMap ℚ ℝ)).eval (N : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) +
        (U.map (algebraMap ℚ ℝ)).eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1)
      Filter.atTop (nhds (0 + ((U.eval 0 / P.eval 1 : ℚ) : ℝ))) := by
    refine hU_lim.add ?_
    rw [hU0, hP1R, Rat.cast_div]
    exact tendsto_const_nhds
  have htot := ((h1_tend.add hj_tend).add htail_tend).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hS_decomp N hN).symm)
  have hsum_c' : ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * (cohenZetaStar j / (2 : ℝ) ^ (j - 1)) =
      ∑ j ∈ Finset.Icc 2 k, (c' j : ℝ) * cohenZetaStar j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_ne1 : j ≠ 1 := by omega
    dsimp [c']
    rw [ite_eq_right hj_ne1, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    ring
  have hc'1 : c' 1 = c 1 := rfl
  have hlim_eq : (c 1 : ℝ) * Real.log 2 +
      (∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * (cohenZetaStar j / (2 : ℝ) ^ (j - 1))) +
      (0 + ((U.eval 0 / P.eval 1 : ℚ) : ℝ)) = S := by
    dsimp [S]
    rw [hsum_c', hc'1]
    ring
  rwa [hlim_eq] at htot

private lemma multiplier_continuants_alt {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) (hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0) (N : ℕ) :
    (multiplierCFAlt k P).nums N =
      ((∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ k) *
        ((P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval 1)) *
      (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) ∧
    (multiplierCFAlt k P).dens N =
      (∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ k) *
        ((P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval 1) := by
  let PR := P.map (algebraMap ℚ ℝ)
  let RR := (multiplierQuot k (-1) P).map (algebraMap ℚ ℝ)
  have hR_eval : ∀ n : ℕ, 1 ≤ n →
      PR.eval (n : ℝ) * RR.eval (n : ℝ) =
        (n : ℝ) ^ k * PR.eval ((n + 1 : ℕ) : ℝ) -
          ((n - 1 : ℕ) : ℝ) ^ k * PR.eval ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hq := h.eval_mul_multiplierQuot (n : ℚ)
    have hqR := congrArg (algebraMap ℚ ℝ) hq
    have hn_sub : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hn_add : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hn_sub, hn_add] at hqR
    simp only [map_mul, map_add, map_neg, map_pow, map_natCast, neg_mul, one_mul] at hqR
    rw [eval_alg_nat P n, eval_alg_nat (multiplierQuot k (-1) P) n,
      eval_alg_nat P (n + 1), eval_alg_nat P (n - 1)] at hqR
    rw [sub_eq_add_neg]
    exact hqR
  have hP_neR : ∀ n : ℕ, 1 ≤ n → PR.eval (n : ℝ) ≠ 0 := by
    intro n hn
    rw [← eval_rat_cast_nat P n]
    exact_mod_cast hP_int n hn
  have hP1 : PR.eval 1 ≠ 0 := by simpa using hP_neR 1 le_rfl
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | m
    · refine ⟨?_, ?_⟩
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))).nums 0 = _
        rw [polyCF_def, seqCF_def, cohenCF_nums_zero]
        simp
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))).dens 0 = _
        rw [polyCF_def, seqCF_def, cohenCF_dens_zero]
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, one_mul,
          zero_add, Nat.cast_one]
        exact (div_self hP1).symm
    · have h1 : Finset.Icc 1 1 = {1} := rfl
      have hP2 : PR.eval ((2 : ℕ) : ℝ) ≠ 0 := hP_neR 2 (by omega)
      have hR1 : RR.eval 1 = PR.eval ((2 : ℕ) : ℝ) / PR.eval 1 := by
        have h1' := hR_eval 1 le_rfl
        simp only [Nat.cast_one, one_pow, Nat.sub_self, Nat.cast_zero] at h1'
        rw [zero_pow (Nat.ne_of_gt hk), zero_mul, sub_zero] at h1'
        rw [show ((1 + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h1'
        rw [eq_div_iff hP1, mul_comm]
        simpa using h1'
      refine ⟨?_, ?_⟩
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))).nums 1 = _
        rw [polyCF_nums_one, h1]
        simp only [mul_zero, zero_add, Finset.prod_singleton, Finset.sum_singleton, Nat.cast_one,
          one_pow, one_mul, Nat.sub_self, pow_zero]
        rw [show (1 + 1 : ℕ) = 2 by omega]
        change 1 / (PR.eval 1) ^ 2 =
          (PR.eval ((2 : ℕ) : ℝ) / PR.eval 1) * (1 / (PR.eval 1 * PR.eval ((2 : ℕ) : ℝ)))
        field_simp [hP1, hP2]
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2) ((X : Polynomial ℝ) ^ (2 * k))).dens 1 = _
        rw [polyCF_dens_one, h1]
        simp only [Finset.prod_singleton, Nat.cast_one, one_pow, one_mul]
        rw [show (1 + 1 : ℕ) = 2 by omega]
        exact hR1
    · obtain ⟨hn1, hd1⟩ := ih (m + 1) (by omega)
      obtain ⟨hn0, hd0⟩ := ih m (by omega)
      have hPm1 := hP_neR (m + 1) (by omega)
      have hPm2 := hP_neR (m + 2) (by omega)
      have hPm3 := hP_neR (m + 3) (by omega)
      have hR_m2 := hR_eval (m + 2) (by omega)
      have hR_m2' : RR.eval ((m + 2 : ℕ) : ℝ) =
          (((m + 2 : ℕ) : ℝ) ^ k * PR.eval ((m + 3 : ℕ) : ℝ) -
            ((m + 1 : ℕ) : ℝ) ^ k * PR.eval ((m + 1 : ℕ) : ℝ)) /
            PR.eval ((m + 2 : ℕ) : ℝ) := by
        rw [eq_div_iff hPm2, mul_comm]
        have hm_sub : ((m + 2 : ℕ) - 1 : ℕ) = m + 1 := by omega
        have hm_add : ((m + 2 : ℕ) + 1 : ℕ) = m + 3 := by omega
        rw [hm_sub, hm_add] at hR_m2
        exact hR_m2
      have hprod_m1 : ∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k =
          ((m + 1 : ℕ) : ℝ) ^ k * ∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_comm]
      have hprod_m2 : ∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k =
          ((m + 2 : ℕ) : ℝ) ^ k * ∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 2), mul_comm]
      have hpow2k : ((m + 1 : ℕ) : ℝ) ^ (2 * k) =
          ((m + 1 : ℕ) : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k := by
        rw [two_mul, pow_add]
      have hS_split : ∑ n ∈ Finset.Icc 1 (m + 2),
            (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)) =
          (∑ n ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            (-1 : ℝ) ^ (m + 1) / (((m + 2 : ℕ) : ℝ) ^ k * PR.eval ((m + 2 : ℕ) : ℝ) *
              PR.eval ((m + 3 : ℕ) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
        rfl
      have hS_step : ∑ n ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)) =
          (∑ n ∈ Finset.Icc 1 m,
            (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            (-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) ^ k * PR.eval ((m + 1 : ℕ) : ℝ) *
              PR.eval ((m + 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        rfl
      constructor
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2)
            ((X : Polynomial ℝ) ^ (2 * k))).nums (m + 2) = _
        rw [polyCF_nums_add_two]
        change RR.eval ((m + 2 : ℕ) : ℝ) * (multiplierCFAlt k P).nums (m + 1) +
          ((X : Polynomial ℝ) ^ (2 * k)).eval ((m + 1 : ℕ) : ℝ) *
            (multiplierCFAlt k P).nums m = _
        rw [hn1, hn0]
        simp only [Polynomial.eval_pow, Polynomial.eval_X]
        change RR.eval ((m + 2 : ℕ) : ℝ) *
            ((∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k) *
              (PR.eval ((m + 2 : ℕ) : ℝ) / PR.eval 1) *
              ∑ n ∈ Finset.Icc 1 (m + 1),
                (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) +
            ((m + 1 : ℕ) : ℝ) ^ (2 * k) *
              ((∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k) *
                (PR.eval ((m + 1 : ℕ) : ℝ) / PR.eval 1) *
                ∑ n ∈ Finset.Icc 1 m,
                  (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) *
                    PR.eval ((n + 1 : ℕ) : ℝ))) =
          (∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k) *
            (PR.eval ((m + 3 : ℕ) : ℝ) / PR.eval 1) *
            ∑ n ∈ Finset.Icc 1 (m + 2),
              (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))
        rw [hR_m2', hpow2k, hS_split, hS_step, hprod_m2, hprod_m1, pow_succ (-1 : ℝ) m]
        have hm1_0 : ((m + 1 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
        have hm2_0 : ((m + 2 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hP1, hPm1, hPm2, hPm3, hm1_0, hm2_0]
        ring
      · change (polyCF 0 RR (1 / (PR.eval 1) ^ 2)
            ((X : Polynomial ℝ) ^ (2 * k))).dens (m + 2) = _
        rw [polyCF_dens_add_two]
        change RR.eval ((m + 2 : ℕ) : ℝ) * (multiplierCFAlt k P).dens (m + 1) +
          ((X : Polynomial ℝ) ^ (2 * k)).eval ((m + 1 : ℕ) : ℝ) *
            (multiplierCFAlt k P).dens m = _
        rw [hd1, hd0]
        simp only [Polynomial.eval_pow, Polynomial.eval_X]
        change RR.eval ((m + 2 : ℕ) : ℝ) *
            ((∏ i ∈ Finset.Icc 1 (m + 1), (i : ℝ) ^ k) *
              (PR.eval ((m + 2 : ℕ) : ℝ) / PR.eval 1)) +
            ((m + 1 : ℕ) : ℝ) ^ (2 * k) *
              ((∏ i ∈ Finset.Icc 1 m, (i : ℝ) ^ k) *
                (PR.eval ((m + 1 : ℕ) : ℝ) / PR.eval 1)) =
          (∏ i ∈ Finset.Icc 1 (m + 2), (i : ℝ) ^ k) *
            (PR.eval ((m + 3 : ℕ) : ℝ) / PR.eval 1)
        rw [hR_m2', hpow2k, hprod_m2, hprod_m1]
        field_simp [hP1, hPm2]
        ring

/-- **Proposition 2.2 (1) and (2)**: For $k \ge 1$ and `IsPolyMultiplier k (-1) P`,
`multiplierCFAlt k P` converges to the alternating series limit $S$, which expands as
$r + c_1 \log 2 + \sum_{j = 2}^k c_j \zeta^*(j)$ and is a rational period of degree at most $k$
(`IsRationalPeriodLe k S`) when $k \ge 2$. -/
theorem convergesTo_multiplierCF_alt {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) :
    ∃ S : ℝ, ConvergesTo (multiplierCFAlt k P) S ∧
      (∃ (r : ℚ) (c : ℕ → ℚ),
        S = (r : ℝ) + (c 1 : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j) ∧
      (2 ≤ k → IsRationalPeriodLe k S) := by
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hk (Or.inr rfl) (n : ℤ)
  obtain ⟨S, hhas, hform⟩ := tendsto_multiplierSeries_alt hk h
  refine ⟨S, ?_, hform, ?_⟩
  · rw [convergesTo_iff]
    refine hhas.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨hnN, hdN⟩ := multiplier_continuants_alt hk h hP_int N
    have hden0 : (multiplierCFAlt k P).dens N ≠ 0 := by
      rw [hdN]
      refine mul_ne_zero ?_ (div_ne_zero ?_ ?_)
      · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero k (by
          have := (Finset.mem_Icc.mp hi).1; positivity)
      · rw [← eval_rat_cast_nat P (N + 1)]
        exact_mod_cast hP_int (N + 1) (by omega)
      · rw [← eval_rat_cast_one P]
        exact_mod_cast hP_int 1 le_rfl
    change _ = (multiplierCFAlt k P).nums N / (multiplierCFAlt k P).dens N
    rw [hnN, hdN, mul_div_cancel_left₀]
    exact hdN ▸ hden0
  · intro hk2
    obtain ⟨r, c, hS⟩ := hform
    rw [hS]
    exact isRationalPeriodLe_rat_add_log_two_add_sum_zetaStar hk r c

/-- When $k + 2 \deg P \ge 2$ and $P \neq 0$, `multiplierSeriesAlt k P` is absolutely summable,
so the `tsum` `multiplierSeriesAlt k P` equals the convergent limit `S` of `multiplierCFAlt k P`. -/
theorem convergesTo_multiplierCF_alt_tsum {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (hk2 : 2 ≤ k + 2 * P.natDegree) (h : IsPolyMultiplier k (-1) P) :
    ConvergesTo (multiplierCFAlt k P) (multiplierSeriesAlt k P) := by
  obtain ⟨S, hCF, _, _⟩ := convergesTo_multiplierCF_alt hk h
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ k *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((n + 2 : ℕ) : ℝ))) := by
    refine Summable.of_norm ?_
    have hpos := summable_multiplierSeries_pos hk2 h.ne_zero
    refine hpos.abs.congr fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hhas : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (multiplierSeriesAlt k P)) := by
    have hcongr : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ))) =
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) ^ k *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ,
          Nat.add_sub_cancel]
    simp_rw [hcongr]
    exact hsum.hasSum.tendsto_sum_nat
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hk (Or.inr rfl) (n : ℤ)
  have hCF_eq : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ k *
        (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
        (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds S) := by
    rw [convergesTo_iff] at hCF
    refine hCF.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨hnN, hdN⟩ := multiplier_continuants_alt hk h hP_int N
    have hden0 : (multiplierCFAlt k P).dens N ≠ 0 := by
      rw [hdN]
      refine mul_ne_zero ?_ (div_ne_zero ?_ ?_)
      · exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero k (by
          have := (Finset.mem_Icc.mp hi).1; positivity)
      · rw [← eval_rat_cast_nat P (N + 1)]
        exact_mod_cast hP_int (N + 1) (by omega)
      · rw [← eval_rat_cast_one P]
        exact_mod_cast hP_int 1 le_rfl
    change (multiplierCFAlt k P).nums N / (multiplierCFAlt k P).dens N = _
    rw [hnN, hdN, mul_div_cancel_left₀]
    exact hdN ▸ hden0
  rwa [tendsto_nhds_unique hCF_eq hhas] at hCF

/-- **Bidegree bound for Proposition 2.2**: `multiplierCFAlt k P` has bidegree at most
`((multiplierQuot k (-1) P).natDegree, 2k)`. -/
theorem hasBidegreeAtMost_multiplierCF_alt (k : ℕ) (P : Polynomial ℚ) :
    HasBidegreeAtMost (multiplierCFAlt k P) ((multiplierQuot k (-1) P).natDegree) (2 * k) :=
  hasBidegreeAtMost_polyCF 0 (1 / ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2)
    Polynomial.natDegree_map_le (Polynomial.natDegree_X_pow (2 * k)).le

/-- Bidegree $(k, 2k)$ for `multiplierCFAlt k P` whenever `IsPolyMultiplier k (-1) P`. -/
theorem hasBidegreeAtMost_multiplierCF_alt_le {k : ℕ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) : HasBidegreeAtMost (multiplierCFAlt k P) k (2 * k) :=
  (hasBidegreeAtMost_multiplierCF_alt k P).mono (natDegree_multiplierQuot_le h) le_rfl

/-- **Sharp bidegree $(k - 1, 2k)$ bound for Proposition 2.2 (1)** (`main.tex` line 273):
whenever `IsPolyMultiplier k (-1) P`, `multiplierCFAlt k P` has bidegree at most $(k - 1, 2k)$. -/
theorem hasBidegreeAtMost_multiplierCF_alt_sub_one {k : ℕ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) : HasBidegreeAtMost (multiplierCFAlt k P) (k - 1) (2 * k) :=
  (hasBidegreeAtMost_multiplierCF_alt k P).mono (natDegree_multiplierQuot_neg_one_le h) le_rfl

/-- By Bogdanov symmetry ($P(0)^2 = P(1)^2$), the statement continued fraction
`multiplierCFPosLiteral k P` (`b₀ = 1 / P(0)^2`, `main.tex` line 221) coincides with
`multiplierCFPos k P` (`b₀ = 1 / P(1)^2`, `main.tex` line 235). -/
theorem multiplierCFPosLiteral_eq_multiplierCFPos {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k 1 P) : multiplierCFPosLiteral k P = multiplierCFPos k P := by
  have hsq : ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2 = ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2 := by
    rw [← eval_rat_cast_zero P, ← eval_rat_cast_one P, ← Rat.cast_pow, ← Rat.cast_pow,
      h.eval_zero_sq_eq_eval_one_sq hk (Or.inl rfl)]
  rw [multiplierCFPosLiteral_def, multiplierCFPos_def, hsq]

/-- **Proposition 2.1 (1)** for the statement continued fraction `[[0, R(n)], [1/P(0)^2, -n^{2k}]]`
(`main.tex` lines 221–222): convergence to `multiplierSeriesPos k P` and bidegree $(k, 2k)$. -/
theorem convergesTo_multiplierCFPosLiteral {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (hk2 : 2 ≤ k + 2 * P.natDegree) (h : IsPolyMultiplier k 1 P) :
    ConvergesTo (multiplierCFPosLiteral k P) (multiplierSeriesPos k P) ∧
      HasBidegreeAtMost (multiplierCFPosLiteral k P) k (2 * k) := by
  rw [multiplierCFPosLiteral_eq_multiplierCFPos hk h]
  exact ⟨convergesTo_multiplierCF_pos hk hk2 h, hasBidegreeAtMost_multiplierCF_pos_le h⟩

/-- By Bogdanov symmetry ($P(0)^2 = P(1)^2$), the statement continued fraction
`multiplierCFAltLiteral k P` (`b₀ = 1 / P(0)^2`, `main.tex` line 272) coincides with
`multiplierCFAlt k P` (`b₀ = 1 / P(1)^2`). -/
theorem multiplierCFAltLiteral_eq_multiplierCFAlt {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) : multiplierCFAltLiteral k P = multiplierCFAlt k P := by
  have hsq : ((P.map (algebraMap ℚ ℝ)).eval 0) ^ 2 = ((P.map (algebraMap ℚ ℝ)).eval 1) ^ 2 := by
    rw [← eval_rat_cast_zero P, ← eval_rat_cast_one P, ← Rat.cast_pow, ← Rat.cast_pow,
      h.eval_zero_sq_eq_eval_one_sq hk (Or.inr rfl)]
  rw [multiplierCFAltLiteral_def, multiplierCFAlt_def, hsq]

/-- **Proposition 2.2 (1) and (2)** for the statement continued fraction
`[[0, R(n)], [1/P(0)^2, n^{2k}]]` (`main.tex` lines 272–275): convergence, bidegree $(k - 1, 2k)$,
and `IsRationalPeriodLe k S`. -/
theorem convergesTo_multiplierCFAltLiteral {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℚ}
    (h : IsPolyMultiplier k (-1) P) :
    HasBidegreeAtMost (multiplierCFAltLiteral k P) (k - 1) (2 * k) ∧
      ∃ S : ℝ, ConvergesTo (multiplierCFAltLiteral k P) S ∧
        (∃ (r : ℚ) (c : ℕ → ℚ),
          S = (r : ℝ) + (c 1 : ℝ) * Real.log 2 +
            ∑ j ∈ Finset.Icc 2 k, (c j : ℝ) * cohenZetaStar j) ∧
        (2 ≤ k → IsRationalPeriodLe k S) := by
  rw [multiplierCFAltLiteral_eq_multiplierCFAlt hk h]
  exact ⟨hasBidegreeAtMost_multiplierCF_alt_sub_one h, convergesTo_multiplierCF_alt hk h⟩

end Papers.arxiv_2212_01095
