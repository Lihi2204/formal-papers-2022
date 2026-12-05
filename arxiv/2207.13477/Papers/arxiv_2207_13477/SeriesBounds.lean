module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hamzehnejad, M. M. Hosseini, A. Salemi,
   "An improved bound on Legendre approximation", arXiv:2207.13477,
   https://arxiv.org/abs/2207.13477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13477.CoefficientBounds

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Truncated Legendre Series Error Bounds (Theorem 2)

Formalizes Theorem 2 of Hamzehnejad, Hosseini, and Salemi
(`arXiv:2207.13477`): for $r \ge 1$ and $N \ge r + 1$, if $f, f', \dots, f^{(r - 1)}$ are
absolutely continuous on $[-1, 1]$ and $f^{(r)}$ has bounded variation on $[-1, 1]$, then the
Legendre series $f(x) = \sum_{n=0}^\infty a_n L_n(x)$ converges uniformly on $[-1, 1]$ and
$$\|f - f_N\|_{L^\infty([-1, 1])} \le \beta_{N, r}\, V_{[-1, 1]}(f^{(r)}),$$
proved via the telescoping inequality $\gamma_{n, r} \le \beta_{n - 1, r} - \beta_{n, r}$ for
$n \ge r + 2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2207_13477

private lemma antonovConst_pos_sb : 0 < Polynomial.antonovConst := by
  rw [Polynomial.antonovConst_def]
  norm_num

private lemma antonovConst_nonneg_sb : 0 ≤ Polynomial.antonovConst :=
  antonovConst_pos_sb.le

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hprod_nn
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma single_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hrest : 1 ≤ ∏ i ∈ s, f i :=
      one_le_prod_of_one_le s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases Finset.mem_insert.mp ha with rfl | ha_s
    · nlinarith [hf a (Finset.mem_insert_self a s)]
    · have hfa := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ha_s
      have hfb := hf b (Finset.mem_insert_self b s)
      nlinarith

/-- The truncated Legendre series error factor $\beta_{N, r}$ in Theorem 2:
- for $r = 1$: $\frac{2\mathbf{A}}{\sqrt{N - 2/3}}$;
- for odd $r \ge 3$:
  $\frac{\mathbf{A}(N + 3/2)}
    {\prod_{j=1}^r (N - r + 2j - 3/2) \cdot (r - 1/2)\sqrt{N - r + 1/3}}$;
- for even $r \ge 2$:
  $\frac{\mathbf{A}(N + 1/2)}
    {\prod_{j=1}^r (N - r + 2j - 3/2) \cdot (r - 1/2)\sqrt{N - r + 1/3}}$. -/
def legendreSeriesAntonovFactor (N r : ℕ) : ℝ :=
  if r = 1 then
    2 * Polynomial.antonovConst / Real.sqrt ((N : ℝ) - 2 / 3)
  else if Odd r then
    Polynomial.antonovConst * ((N : ℝ) + 3 / 2) /
      ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
        ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3))
  else
    Polynomial.antonovConst * ((N : ℝ) + 1 / 2) /
      ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
        ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3))

/-- Definitional unfolding of `legendreSeriesAntonovFactor`. -/
theorem legendreSeriesAntonovFactor_def (N r : ℕ) :
    legendreSeriesAntonovFactor N r =
      if r = 1 then
        2 * Polynomial.antonovConst / Real.sqrt ((N : ℝ) - 2 / 3)
      else if Odd r then
        Polynomial.antonovConst * ((N : ℝ) + 3 / 2) /
          ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
            ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3))
      else
        Polynomial.antonovConst * ((N : ℝ) + 1 / 2) /
          ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
            ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)) :=
  rfl

/-- Positivity of $\beta_{N, r}$ for $1 \le r$ and $r + 1 \le N$. -/
theorem legendreSeriesAntonovFactor_pos {N r : ℕ} (hr : 1 ≤ r) (hrN : r + 1 ≤ N) :
    0 < legendreSeriesAntonovFactor N r := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrN_r : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hrN
  dsimp only [legendreSeriesAntonovFactor]
  split_ifs with hr1 hodd
  · exact div_pos (mul_pos (by norm_num) antonovConst_pos_sb) (Real.sqrt_pos.mpr (by linarith))
  · refine div_pos (mul_pos antonovConst_pos_sb (by linarith)) ?_
    refine mul_pos (mul_pos (Finset.prod_pos fun j _ ↦ ?_) (by linarith))
      (Real.sqrt_pos.mpr (by linarith))
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith
  · refine div_pos (mul_pos antonovConst_pos_sb (by linarith)) ?_
    refine mul_pos (mul_pos (Finset.prod_pos fun j _ ↦ ?_) (by linarith))
      (Real.sqrt_pos.mpr (by linarith))
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith

private lemma legendreCoeffAntonovFactor_le_sub_one {n : ℕ} (hn : 3 ≤ n) :
    legendreCoeffAntonovFactor n 1 ≤
      legendreSeriesAntonovFactor (n - 1) 1 - legendreSeriesAntonovFactor n 1 := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hA := antonovConst_nonneg_sb
  rw [legendreCoeffAntonovFactor_def]
  simp only [legendreSeriesAntonovFactor, ↓reduceIte, hn_sub, Nat.cast_one, Finset.prod_range_succ,
    Finset.range_zero, Finset.prod_empty, one_mul, zero_add]
  set s1 : ℝ := Real.sqrt ((n : ℝ) - 5 / 3)
  set s2 : ℝ := Real.sqrt ((n : ℝ) - 2 / 3)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by linarith)
  have hs1_sq : s1 ^ 2 = (n : ℝ) - 5 / 3 := Real.sq_sqrt (by linarith)
  have hs2_sq : s2 ^ 2 = (n : ℝ) - 2 / 3 := Real.sq_sqrt (by linarith)
  have hs1_lt_s2 : s1 < s2 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1 : (n : ℝ) - 1 + 2 * (1 : ℝ) - 3 / 2 = (n : ℝ) - 1 / 2 := by ring
  have h2 : (n : ℝ) - 1 + 2 * ((1 + 1 : ℕ) : ℝ) - 3 / 2 = (n : ℝ) + 3 / 2 := by push_cast; ring
  have h3 : (n : ℝ) - 1 + 1 / 3 = (n : ℝ) - 2 / 3 := by ring
  have h4 : (n : ℝ) - 1 - 2 / 3 = (n : ℝ) - 5 / 3 := by ring
  rw [h1, h2, h3, h4]
  change Polynomial.antonovConst * ((n : ℝ) + 1 / 2) /
      (((n : ℝ) - 1 / 2) * ((n : ℝ) + 3 / 2) * s2) ≤
    2 * Polynomial.antonovConst / s1 - 2 * Polynomial.antonovConst / s2
  have hstep1 :
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) /
          (((n : ℝ) - 1 / 2) * ((n : ℝ) + 3 / 2) * s2) ≤
        Polynomial.antonovConst / (((n : ℝ) - 1 / 2) * s2) := by
    have hd1 : 0 < ((n : ℝ) - 1 / 2) * ((n : ℝ) + 3 / 2) * s2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) hs2_pos
    have hd2 : 0 < ((n : ℝ) - 1 / 2) * s2 := mul_pos (by linarith) hs2_pos
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [mul_pos (show 0 < (n : ℝ) - 1 / 2 by linarith) hs2_pos]
  have hstep2 :
      Polynomial.antonovConst / (((n : ℝ) - 1 / 2) * s2) ≤
        2 * Polynomial.antonovConst / s1 - 2 * Polynomial.antonovConst / s2 := by
    have hd1 : 0 < ((n : ℝ) - 1 / 2) * s2 := mul_pos (by linarith) hs2_pos
    have hd2 : 0 < s1 * s2 := mul_pos hs1_pos hs2_pos
    rw [div_sub_div _ _ hs1_pos.ne' hs2_pos.ne', div_le_div_iff₀ hd1 hd2]
    have hprod_lt : s1 * s2 < ((n : ℝ) - 1 / 2) ^ 2 := by
      have hsq_lt : (s1 * s2) ^ 2 < (((n : ℝ) - 1 / 2) ^ 2) ^ 2 := by
        have h1' : (s1 * s2) ^ 2 = ((n : ℝ) - 5 / 3) * ((n : ℝ) - 2 / 3) := by
          calc
            (s1 * s2) ^ 2 = s1 ^ 2 * s2 ^ 2 := by ring
            _ = ((n : ℝ) - 5 / 3) * ((n : ℝ) - 2 / 3) := by rw [hs1_sq, hs2_sq]
        rw [h1']
        nlinarith
      nlinarith [mul_pos hs1_pos hs2_pos]
    have hdiff_id : 2 * (s2 - s1) * (s1 + s2) = 2 := by nlinarith [hs1_sq, hs2_sq]
    have hsum_lt : s1 + s2 < 2 * s2 := by linarith
    have hsub_gt : 1 < (s2 - s1) * (2 * s2) := by nlinarith [sub_pos.mpr hs1_lt_s2]
    have hcore : s1 * s2 ≤ 2 * (s2 - s1) * ((n : ℝ) - 1 / 2) * s2 := by
      nlinarith [mul_pos hs1_pos hs2_pos, sub_pos.mpr hs1_lt_s2]
    calc
      Polynomial.antonovConst * (s1 * s2)
          ≤ Polynomial.antonovConst * (2 * (s2 - s1) * ((n : ℝ) - 1 / 2) * s2) :=
            mul_le_mul_of_nonneg_left hcore hA
      _ = (2 * Polynomial.antonovConst * s2 - s1 * (2 * Polynomial.antonovConst)) *
            (((n : ℝ) - 1 / 2) * s2) := by ring
  exact hstep1.trans hstep2

private lemma prod_shift_step_ge {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.range r) (hS_card : S.card = r - 1) :
    (1 + ((r : ℝ) - 1) / ((n : ℝ) + (r : ℝ) + 1 / 2)) ≤
      (∏ j ∈ S, ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) /
        (∏ j ∈ S, (((n - 1 : ℕ) : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) := by
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrn_r : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hrn
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  set x : ℝ := 1 / ((n : ℝ) + (r : ℝ) + 1 / 2)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  rw [← Finset.prod_div_distrib]
  have hterm_ge : ∀ j ∈ S,
      1 + x ≤ ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) /
        (((n - 1 : ℕ) : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) := by
    intro j hj
    have hj_lt : j < r := Finset.mem_range.mp (hS_sub hj)
    have hj_le : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj_lt
    rw [hn_sub]
    set d : ℝ := (n : ℝ) - 1 - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2
    have hd_pos : 0 < d := by dsimp only [d]; push_cast; linarith
    have hd_lt : d < (n : ℝ) + (r : ℝ) + 1 / 2 := by dsimp only [d]; push_cast; linarith
    have hnum_eq : (n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2 = d + 1 := by
      dsimp only [d]; ring
    rw [hnum_eq, add_div, div_self hd_pos.ne', add_le_add_iff_left]
    dsimp only [x]
    exact div_le_div_of_nonneg_left zero_le_one hd_pos hd_lt.le
  calc
    1 + ((r : ℝ) - 1) / ((n : ℝ) + (r : ℝ) + 1 / 2)
        = 1 + ((r - 1 : ℕ) : ℝ) * x := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          dsimp only [x]; ring
    _ ≤ (1 + x) ^ (r - 1) := one_add_mul_le_pow (by linarith) (r - 1)
    _ = ∏ _j ∈ S, (1 + x) := by rw [Finset.prod_const, hS_card]
    _ ≤ ∏ j ∈ S, ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) /
          (((n - 1 : ℕ) : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) :=
          prod_le_prod_of_nonneg S _ _ (fun _ _ ↦ by linarith) hterm_ge

private lemma sqrt_shift_step_ge {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) :
    1 + (1 / 2) / ((n : ℝ) + (r : ℝ) + 1 / 2) ≤
      Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3) /
        Real.sqrt (((n - 1 : ℕ) : ℝ) - (r : ℝ) + 1 / 3) := by
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrn_r : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hrn
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  rw [hn_sub]
  set s1 : ℝ := Real.sqrt ((n : ℝ) - 1 - (r : ℝ) + 1 / 3)
  set s2 : ℝ := Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hs1_pos]
  have hsq :
      ((1 + (1 / 2) / ((n : ℝ) + (r : ℝ) + 1 / 2)) * s1) ^ 2 ≤ s2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    set B : ℝ := (n : ℝ) + (r : ℝ) + 1 / 2
    set D : ℝ := (n : ℝ) - 1 - (r : ℝ) + 1 / 3
    have hB : 13 / 2 ≤ B := by dsimp only [B]; linarith
    have hD : 4 / 3 ≤ D := by dsimp only [D]; linarith
    have hDB_gap : D + 5 ≤ B := by dsimp only [B, D]; linarith
    have hB_ne : B ≠ 0 := by linarith
    have hB2_pos : 0 < 4 * B ^ 2 := by positivity
    have h1 : (1 + (1 / 2) / B) ^ 2 * D = D + (4 * B * D + D) / (4 * B ^ 2) := by
      field_simp [hB_ne]; ring
    have h2 : (n : ℝ) - (r : ℝ) + 1 / 3 = D + 1 := by dsimp only [D]; ring
    rw [h1, h2, add_le_add_iff_left, div_le_one hB2_pos]
    nlinarith
  nlinarith [mul_pos (by positivity : 0 < 1 + (1 / 2) / ((n : ℝ) + (r : ℝ) + 1 / 2)) hs1_pos]

private lemma combined_shift_step_ge {P0 P1 sq0 sq1 R0 B : ℝ}
    (hP0_pos : 0 < P0) (hP1_pos : 0 < P1) (hsq0_pos : 0 < sq0) (hsq1_pos : 0 < sq1)
    (hR0_pos : 0 < R0) (hB_pos : 0 < B)
    (hcomb : 1 + R0 / B ≤ (P1 / P0) * (sq1 / sq0)) :
    Polynomial.antonovConst / (P1 * B * sq1) ≤
      Polynomial.antonovConst / (P0 * R0 * sq0) - Polynomial.antonovConst / (P1 * R0 * sq1) := by
  have hA := antonovConst_nonneg_sb
  have hd1 : 0 < P0 * R0 * sq0 := mul_pos (mul_pos hP0_pos hR0_pos) hsq0_pos
  have hd2 : 0 < P1 * R0 * sq1 := mul_pos (mul_pos hP1_pos hR0_pos) hsq1_pos
  have hd3 : 0 < P1 * B * sq1 := mul_pos (mul_pos hP1_pos hB_pos) hsq1_pos
  rw [div_sub_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ hd3 (mul_pos hd1 hd2)]
  have h1 : P0 * sq0 + R0 * (P0 * sq0) / B ≤ P1 * sq1 := by
    have := mul_le_mul_of_nonneg_right hcomb (mul_pos hP0_pos hsq0_pos).le
    have hrw1 : (1 + R0 / B) * (P0 * sq0) = P0 * sq0 + R0 * (P0 * sq0) / B := by ring
    have hrw2 : (P1 / P0) * (sq1 / sq0) * (P0 * sq0) = P1 * sq1 := by
      field_simp [hP0_pos.ne', hsq0_pos.ne']
    rwa [hrw1, hrw2] at this
  have h2 : R0 * (P0 * sq0) ≤ (P1 * sq1 - P0 * sq0) * B := by
    have := mul_le_mul_of_nonneg_right h1 hB_pos.le
    have hrw : (P0 * sq0 + R0 * (P0 * sq0) / B) * B = P0 * sq0 * B + R0 * (P0 * sq0) := by
      field_simp [hB_pos.ne']
    rw [hrw] at this
    linarith
  have h3 :
      P0 * R0 * sq0 * (P1 * R0 * sq1) ≤
        (P1 * R0 * sq1 - P0 * R0 * sq0) * (P1 * B * sq1) := by
    have hmul := mul_le_mul_of_nonneg_right h2 (mul_pos hP1_pos (mul_pos hR0_pos hsq1_pos)).le
    linarith
  calc
    Polynomial.antonovConst * (P0 * R0 * sq0 * (P1 * R0 * sq1))
        ≤ Polynomial.antonovConst * ((P1 * R0 * sq1 - P0 * R0 * sq0) * (P1 * B * sq1)) :=
          mul_le_mul_of_nonneg_left h3 hA
    _ = (Polynomial.antonovConst * (P1 * R0 * sq1) -
          P0 * R0 * sq0 * Polynomial.antonovConst) * (P1 * B * sq1) := by ring

private lemma legendreCoeffAntonovFactor_le_sub_odd {n m : ℕ} (hm : 1 ≤ m) (hrn : 2 * m + 3 ≤ n) :
    legendreCoeffAntonovFactor n (2 * m + 1) ≤
      legendreSeriesAntonovFactor (n - 1) (2 * m + 1) -
        legendreSeriesAntonovFactor n (2 * m + 1) := by
  have hr : 2 ≤ 2 * m + 1 := by omega
  have hrn' : (2 * m + 1) + 2 ≤ n := by omega
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hr_ne1 : 2 * m + 1 ≠ 1 := by omega
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA := antonovConst_nonneg_sb
  let f : ℕ → ℕ → ℝ := fun k j ↦ (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2
  have hf_pos : ∀ k j, 2 * m + 2 ≤ k → 0 < f k j := by
    intro k j hk
    have hk_r : (2 * m + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp only [f]; push_cast; linarith
  have hidx_mem : m + 1 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  let S : Finset ℕ := (Finset.range (2 * m + 1)).erase (m + 1)
  have hS_sub : S ⊆ Finset.range (2 * m + 1) := Finset.erase_subset _ _
  have hS_card : S.card = (2 * m + 1) - 1 := by
    rw [Finset.card_erase_of_mem hidx_mem, Finset.card_range]
  have hsplit_prod : ∀ k,
      (∏ j ∈ Finset.range (2 * m + 1), f k j) =
        ((k : ℝ) + 3 / 2) * (∏ j ∈ S, f k j) := by
    intro k
    rw [← Finset.mul_prod_erase (Finset.range (2 * m + 1)) (f k) hidx_mem]
    congr 1; dsimp only [f]; push_cast; ring
  have hsplit_prod_r2 : ∀ k,
      (∏ j ∈ Finset.range (2 * m + 2), f k j) =
        ((k : ℝ) + 3 / 2) * (∏ j ∈ S, f k j) * ((k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) + 1 / 2) := by
    intro k
    rw [Finset.prod_range_succ, hsplit_prod]
    congr 1; dsimp only [f]; push_cast; ring
  have h_beta : ∀ k, 2 * m + 2 ≤ k →
      legendreSeriesAntonovFactor k (2 * m + 1) =
        Polynomial.antonovConst /
          ((∏ j ∈ S, f k j) * (((2 * m + 1 : ℕ) : ℝ) - 1 / 2) *
            Real.sqrt ((k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1 / 3)) := by
    intro k hk
    dsimp only [legendreSeriesAntonovFactor]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne1),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h), hsplit_prod]
    have hk_r : (2 * m + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk3 : (k : ℝ) + 3 / 2 ≠ 0 := by linarith
    have hPS_ne : (∏ j ∈ S, f k j) ≠ 0 := (Finset.prod_pos fun j _ ↦ hf_pos k j hk).ne'
    have hr_ne : (((2 * m + 1 : ℕ) : ℝ) - 1 / 2) ≠ 0 := by push_cast; linarith
    have hsq_ne : Real.sqrt ((k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1 / 3) ≠ 0 :=
      (Real.sqrt_pos.mpr (by push_cast; linarith)).ne'
    field_simp [hk3, hPS_ne, hr_ne, hsq_ne]
  rw [legendreCoeffAntonovFactor_def, hsplit_prod_r2 n,
    h_beta (n - 1) (by omega), h_beta n (by omega)]
  set P0 : ℝ := ∏ j ∈ S, f (n - 1) j
  set P1 : ℝ := ∏ j ∈ S, f n j
  set sq0 : ℝ := Real.sqrt (((n - 1 : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1 / 3)
  set sq1 : ℝ := Real.sqrt ((n : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1 / 3)
  set R0 : ℝ := ((2 * m + 1 : ℕ) : ℝ) - 1 / 2
  set B : ℝ := (n : ℝ) + ((2 * m + 1 : ℕ) : ℝ) + 1 / 2
  have hn_r : (2 * m + 3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hP0_pos : 0 < P0 := Finset.prod_pos fun j _ ↦ hf_pos (n - 1) j (by omega)
  have hP1_pos : 0 < P1 := Finset.prod_pos fun j _ ↦ hf_pos n j (by omega)
  have hsq0_pos : 0 < sq0 := Real.sqrt_pos.mpr (by rw [hn_sub]; push_cast; linarith)
  have hsq1_pos : 0 < sq1 := Real.sqrt_pos.mpr (by push_cast; linarith)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; push_cast; linarith
  have hB_pos : 0 < B := by dsimp only [B]; push_cast; linarith
  have hprod_ratio := prod_shift_step_ge hr hrn' S hS_sub hS_card
  have hsqrt_ratio := sqrt_shift_step_ge hr hrn'
  have hcomb : 1 + R0 / B ≤ (P1 / P0) * (sq1 / sq0) := by
    have h1 : 1 + (((2 * m + 1 : ℕ) : ℝ) - 1) / B ≤ P1 / P0 := hprod_ratio
    have h2 : 1 + (1 / 2) / B ≤ sq1 / sq0 := hsqrt_ratio
    have hR0_eq : R0 = (((2 * m + 1 : ℕ) : ℝ) - 1) + 1 / 2 := by dsimp only [R0]; ring
    have hprod_expand :
        1 + R0 / B ≤ (1 + (((2 * m + 1 : ℕ) : ℝ) - 1) / B) * (1 + (1 / 2) / B) := by
      rw [hR0_eq]
      have hrem : 0 ≤ ((((2 * m + 1 : ℕ) : ℝ) - 1) / B) * ((1 / 2) / B) :=
        mul_nonneg (div_nonneg (by push_cast; linarith) hB_pos.le)
          (div_nonneg (by norm_num) hB_pos.le)
      linarith [show (1 + (((2 * m + 1 : ℕ) : ℝ) - 1) / B) * (1 + (1 / 2) / B) =
        1 + ((((2 * m + 1 : ℕ) : ℝ) - 1) + 1 / 2) / B +
          ((((2 * m + 1 : ℕ) : ℝ) - 1) / B) * ((1 / 2) / B) by ring]
    exact hprod_expand.trans
      (mul_le_mul h1 h2 (by positivity) (div_nonneg hP1_pos.le hP0_pos.le))
  have hdiff_ge := combined_shift_step_ge hP0_pos hP1_pos hsq0_pos hsq1_pos hR0_pos hB_pos hcomb
  have hnum_le :
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 3 / 2) * P1 * B * sq1) ≤
        Polynomial.antonovConst / (P1 * B * sq1) := by
    have hd_lhs : 0 < ((n : ℝ) + 3 / 2) * P1 * B * sq1 :=
      mul_pos (mul_pos (mul_pos (by linarith) hP1_pos) hB_pos) hsq1_pos
    have hd_rhs : 0 < P1 * B * sq1 := mul_pos (mul_pos hP1_pos hB_pos) hsq1_pos
    rw [div_le_div_iff₀ hd_lhs hd_rhs]
    have hcore : ((n : ℝ) + 1 / 2) * (P1 * B * sq1) ≤ ((n : ℝ) + 3 / 2) * P1 * B * sq1 := by
      nlinarith [mul_pos hP1_pos (mul_pos hB_pos hsq1_pos)]
    calc
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * (P1 * B * sq1)
          = Polynomial.antonovConst * (((n : ℝ) + 1 / 2) * (P1 * B * sq1)) := by ring
      _ ≤ Polynomial.antonovConst * (((n : ℝ) + 3 / 2) * P1 * B * sq1) :=
            mul_le_mul_of_nonneg_left hcore hA
  exact hnum_le.trans hdiff_ge

private lemma legendreCoeffAntonovFactor_le_sub_even {n m : ℕ} (hm : 1 ≤ m) (hrn : 2 * m + 2 ≤ n) :
    legendreCoeffAntonovFactor n (2 * m) ≤
      legendreSeriesAntonovFactor (n - 1) (2 * m) -
        legendreSeriesAntonovFactor n (2 * m) := by
  have hr : 2 ≤ 2 * m := by omega
  have hrn' : (2 * m) + 2 ≤ n := by omega
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hr_ne1 : 2 * m ≠ 1 := by omega
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA := antonovConst_nonneg_sb
  let f : ℕ → ℕ → ℝ := fun k j ↦ (k : ℝ) - ((2 * m : ℕ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2
  have hf_pos : ∀ k j, 2 * m + 1 ≤ k → 0 < f k j := by
    intro k j hk
    have hk_r : (2 * m + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp only [f]; push_cast; linarith
  have hidx_mem : m ∈ Finset.range (2 * m) := Finset.mem_range.mpr (by omega)
  let S : Finset ℕ := (Finset.range (2 * m)).erase m
  have hS_sub : S ⊆ Finset.range (2 * m) := Finset.erase_subset _ _
  have hS_card : S.card = 2 * m - 1 := by
    rw [Finset.card_erase_of_mem hidx_mem, Finset.card_range]
  have hsplit_prod : ∀ k,
      (∏ j ∈ Finset.range (2 * m), f k j) =
        ((k : ℝ) + 1 / 2) * (∏ j ∈ S, f k j) := by
    intro k
    rw [← Finset.mul_prod_erase (Finset.range (2 * m)) (f k) hidx_mem]
    congr 1; dsimp only [f]; push_cast; ring
  have hsplit_prod_r2 : ∀ k,
      (∏ j ∈ Finset.range (2 * m + 1), f k j) =
        ((k : ℝ) + 1 / 2) * (∏ j ∈ S, f k j) * ((k : ℝ) + ((2 * m : ℕ) : ℝ) + 1 / 2) := by
    intro k
    rw [Finset.prod_range_succ, hsplit_prod]
    congr 1; dsimp only [f]; push_cast; ring
  have h_beta : ∀ k, 2 * m + 1 ≤ k →
      legendreSeriesAntonovFactor k (2 * m) =
        Polynomial.antonovConst /
          ((∏ j ∈ S, f k j) * (((2 * m : ℕ) : ℝ) - 1 / 2) *
            Real.sqrt ((k : ℝ) - ((2 * m : ℕ) : ℝ) + 1 / 3)) := by
    intro k hk
    dsimp only [legendreSeriesAntonovFactor]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩)), hsplit_prod]
    have hk_r : (2 * m + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
    have hPS_ne : (∏ j ∈ S, f k j) ≠ 0 := (Finset.prod_pos fun j _ ↦ hf_pos k j hk).ne'
    have hr_ne : (((2 * m : ℕ) : ℝ) - 1 / 2) ≠ 0 := by push_cast; linarith
    have hsq_ne : Real.sqrt ((k : ℝ) - ((2 * m : ℕ) : ℝ) + 1 / 3) ≠ 0 :=
      (Real.sqrt_pos.mpr (by push_cast; linarith)).ne'
    field_simp [hk1, hPS_ne, hr_ne, hsq_ne]
  rw [legendreCoeffAntonovFactor_def, hsplit_prod_r2 n,
    h_beta (n - 1) (by omega), h_beta n (by omega)]
  set P0 : ℝ := ∏ j ∈ S, f (n - 1) j
  set P1 : ℝ := ∏ j ∈ S, f n j
  set sq0 : ℝ := Real.sqrt (((n - 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) + 1 / 3)
  set sq1 : ℝ := Real.sqrt ((n : ℝ) - ((2 * m : ℕ) : ℝ) + 1 / 3)
  set R0 : ℝ := ((2 * m : ℕ) : ℝ) - 1 / 2
  set B : ℝ := (n : ℝ) + ((2 * m : ℕ) : ℝ) + 1 / 2
  have hn_r : (2 * m + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hP0_pos : 0 < P0 := Finset.prod_pos fun j _ ↦ hf_pos (n - 1) j (by omega)
  have hP1_pos : 0 < P1 := Finset.prod_pos fun j _ ↦ hf_pos n j (by omega)
  have hsq0_pos : 0 < sq0 := Real.sqrt_pos.mpr (by rw [hn_sub]; push_cast; linarith)
  have hsq1_pos : 0 < sq1 := Real.sqrt_pos.mpr (by push_cast; linarith)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; push_cast; linarith
  have hB_pos : 0 < B := by dsimp only [B]; push_cast; linarith
  have hprod_ratio := prod_shift_step_ge hr hrn' S hS_sub hS_card
  have hsqrt_ratio := sqrt_shift_step_ge hr hrn'
  have hcomb : 1 + R0 / B ≤ (P1 / P0) * (sq1 / sq0) := by
    have h1 : 1 + (((2 * m : ℕ) : ℝ) - 1) / B ≤ P1 / P0 := hprod_ratio
    have h2 : 1 + (1 / 2) / B ≤ sq1 / sq0 := hsqrt_ratio
    have hR0_eq : R0 = (((2 * m : ℕ) : ℝ) - 1) + 1 / 2 := by dsimp only [R0]; ring
    have hprod_expand :
        1 + R0 / B ≤ (1 + (((2 * m : ℕ) : ℝ) - 1) / B) * (1 + (1 / 2) / B) := by
      rw [hR0_eq]
      have hrem : 0 ≤ ((((2 * m : ℕ) : ℝ) - 1) / B) * ((1 / 2) / B) :=
        mul_nonneg (div_nonneg (by push_cast; linarith) hB_pos.le)
          (div_nonneg (by norm_num) hB_pos.le)
      linarith [show (1 + (((2 * m : ℕ) : ℝ) - 1) / B) * (1 + (1 / 2) / B) =
        1 + ((((2 * m : ℕ) : ℝ) - 1) + 1 / 2) / B +
          ((((2 * m : ℕ) : ℝ) - 1) / B) * ((1 / 2) / B) by ring]
    exact hprod_expand.trans
      (mul_le_mul h1 h2 (by positivity) (div_nonneg hP1_pos.le hP0_pos.le))
  have hcancel :
      Polynomial.antonovConst * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) * P1 * B * sq1) =
        Polynomial.antonovConst / (P1 * B * sq1) := by
    have hn_ne : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp [hn_ne, hP1_pos.ne', hB_pos.ne', hsq1_pos.ne']
  rw [hcancel]
  exact combined_shift_step_ge hP0_pos hP1_pos hsq0_pos hsq1_pos hR0_pos hB_pos hcomb

/-- Telescoping step for Theorem 2: $\gamma_{n, r} \le \beta_{n - 1, r} - \beta_{n, r}$ for all
$r \ge 1$ and $n \ge r + 2$. -/
theorem legendreCoeffAntonovFactor_le_sub {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 2 ≤ n) :
    legendreCoeffAntonovFactor n r ≤
      legendreSeriesAntonovFactor (n - 1) r - legendreSeriesAntonovFactor n r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact legendreCoeffAntonovFactor_le_sub_one (by omega)
  · rcases Nat.even_or_odd r with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
    · have hr_eq : r = 2 * m := by omega
      subst hr_eq
      exact legendreCoeffAntonovFactor_le_sub_even (by omega) hrn
    · subst hm_eq
      exact legendreCoeffAntonovFactor_le_sub_odd (by omega) hrn

/-- Asymptotic decay $\beta_{N, r} \to 0$ as $N \to \infty$ for $r \ge 1$. -/
theorem tendsto_legendreSeriesAntonovFactor_atTop {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ ↦ legendreSeriesAntonovFactor N r) atTop (nhds 0) := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hA := antonovConst_nonneg_sb
  have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) + (-(r : ℝ) + 1 / 3)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (hlin.congr fun N ↦ ?_)
    ring
  have hbound : ∀ᶠ N : ℕ in atTop,
      0 ≤ legendreSeriesAntonovFactor N r ∧
        legendreSeriesAntonovFactor N r ≤
          (2 * Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
            Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := by
    filter_upwards [eventually_ge_atTop (r + 2)] with N hN
    have hN_r : (r : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    refine ⟨(legendreSeriesAntonovFactor_pos hr (by omega)).le, ?_⟩
    dsimp only [legendreSeriesAntonovFactor]
    split_ifs with hr1 hodd
    · subst hr1
      have hsq_pos : 0 < Real.sqrt ((N : ℝ) - 2 / 3) := Real.sqrt_pos.mpr (by linarith)
      have hsq_eq : Real.sqrt ((N : ℝ) - (1 : ℕ) + 1 / 3) = Real.sqrt ((N : ℝ) - 2 / 3) := by
        congr 1; push_cast; ring
      rw [hsq_eq]
      refine div_le_div_of_nonneg_right ?_ hsq_pos.le
      norm_num; linarith
    · have hprod_ge :
          (N : ℝ) + 3 / 2 ≤
            ∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) := by
        have hr_ge3 : 3 ≤ r := by
          rcases hodd with ⟨m, rfl⟩; omega
        have hr3_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge3
        have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hsingle := single_le_prod_of_one_le (Finset.range r)
          (fun j ↦ (N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)
          (fun j _ ↦ by
            have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            push_cast; linarith) hmem
        have hr1_eq : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        rw [hr1_eq] at hsingle
        linarith
      have hsq_pos : 0 < Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := Real.sqrt_pos.mpr (by linarith)
      have hR_pos : 0 < (r : ℝ) - 1 / 2 := by linarith
      have hN3_pos : 0 < (N : ℝ) + 3 / 2 := by linarith
      calc
        Polynomial.antonovConst * ((N : ℝ) + 3 / 2) /
            ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
              ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3))
            ≤ Polynomial.antonovConst * ((N : ℝ) + 3 / 2) /
                (((N : ℝ) + 3 / 2) * ((r : ℝ) - 1 / 2) *
                  Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)) := by
              refine div_le_div_of_nonneg_left
                (mul_nonneg hA hN3_pos.le) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod_ge hR_pos.le) hsq_pos.le
        _ = (Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
              Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := by
              field_simp [hN3_pos.ne', hR_pos.ne', hsq_pos.ne']
        _ ≤ (2 * Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
              Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := by
              refine div_le_div_of_nonneg_right ?_ hsq_pos.le
              rw [div_le_div_iff₀ hR_pos hR_pos]
              exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
    · have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      have hprod_ge :
          (N : ℝ) + 1 / 2 ≤
            ∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2) := by
        have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hsingle := single_le_prod_of_one_le (Finset.range r)
          (fun j ↦ (N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)
          (fun j _ ↦ by
            have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            push_cast; linarith) hmem
        have hr1_eq : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
        rw [hr1_eq] at hsingle
        linarith
      have hsq_pos : 0 < Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := Real.sqrt_pos.mpr (by linarith)
      have hR_pos : 0 < (r : ℝ) - 1 / 2 := by linarith
      have hN1_pos : 0 < (N : ℝ) + 1 / 2 := by linarith
      calc
        Polynomial.antonovConst * ((N : ℝ) + 1 / 2) /
            ((∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
              ((r : ℝ) - 1 / 2) * Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3))
            ≤ Polynomial.antonovConst * ((N : ℝ) + 1 / 2) /
                (((N : ℝ) + 1 / 2) * ((r : ℝ) - 1 / 2) *
                  Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)) := by
              refine div_le_div_of_nonneg_left
                (mul_nonneg hA hN1_pos.le) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod_ge hR_pos.le) hsq_pos.le
        _ = (Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
              Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := by
              field_simp [hN1_pos.ne', hR_pos.ne', hsq_pos.ne']
        _ ≤ (2 * Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
              Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3) := by
              refine div_le_div_of_nonneg_right ?_ hsq_pos.le
              rw [div_le_div_iff₀ hR_pos hR_pos]
              exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
  have h_upper :
      Tendsto (fun N : ℕ ↦
        (2 * Polynomial.antonovConst / ((r : ℝ) - 1 / 2)) /
          Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Summability and tail bound for $\gamma_{N + 1 + k, r}$ when $r \ge 1$ and $N \ge r + 1$. -/
theorem summable_and_tsum_legendreCoeffAntonovFactor {N r : ℕ} (hr : 1 ≤ r) (hrN : r + 1 ≤ N) :
    Summable (fun k : ℕ ↦ legendreCoeffAntonovFactor (N + 1 + k) r) ∧
      (∑' k : ℕ, legendreCoeffAntonovFactor (N + 1 + k) r) ≤ legendreSeriesAntonovFactor N r := by
  have hpartial : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, legendreCoeffAntonovFactor (N + 1 + k) r) ≤
        legendreSeriesAntonovFactor N r - legendreSeriesAntonovFactor (N + K) r := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep := legendreCoeffAntonovFactor_le_sub (n := N + 1 + K) hr (by omega)
      have hidx : N + 1 + K - 1 = N + K := by omega
      rw [hidx] at hstep
      have hidx2 : N + (K + 1) = N + 1 + K := by omega
      rw [hidx2]
      linarith
  have hpartial_le : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, legendreCoeffAntonovFactor (N + 1 + k) r) ≤
        legendreSeriesAntonovFactor N r := fun K ↦ by
    have hpos := legendreSeriesAntonovFactor_pos hr (by omega : r + 1 ≤ N + K)
    linarith [hpartial K]
  have hsum : Summable (fun k : ℕ ↦ legendreCoeffAntonovFactor (N + 1 + k) r) :=
    summable_of_sum_range_le
      (fun k ↦ (legendreCoeffAntonovFactor_pos (by omega : r + 1 ≤ N + 1 + k)).le) hpartial_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial_le⟩

private lemma eval_legendreProjIcc_eq_sum (p : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    (Approximation.legendreProjIcc p f).eval y =
      ∑ n ∈ Finset.range (p + 1),
        Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y := by
  rw [Approximation.legendreProjIcc_def]
  change (Polynomial.evalRingHom y)
      (∑ m ∈ Finset.range (p + 1),
        Polynomial.C (Approximation.legendreCoeffIcc f m) * Polynomial.legendre m) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

private lemma abs_tsum_le_tsum_abs {a : ℕ → ℝ} (ha : Summable a) :
    |∑' k : ℕ, a k| ≤ ∑' k : ℕ, |a k| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ha.norm

private lemma tendsto_tsum_tail_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hsum : Summable a) :
    Tendsto (fun p : ℕ ↦ ∑' k : ℕ, a (p + 1 + k)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat ε hε
  refine ⟨s, fun p hp ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ ha _)]
  have hsplit := hsum.sum_add_tsum_nat_add (p + 1)
  have htail_eq :
      (∑' k : ℕ, a (p + 1 + k)) = (∑' n : ℕ, a n) - ∑ n ∈ Finset.range (p + 1), a n := by
    have hcomm : (fun k : ℕ ↦ a (p + 1 + k)) = (fun k : ℕ ↦ a (k + (p + 1))) := by
      ext k; congr 1; omega
    rw [hcomm]
    linarith
  have hmono : ∑ n ∈ Finset.range s, a n ≤ ∑ n ∈ Finset.range (p + 1), a n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ_of_le hp)) (fun _ _ _ ↦ ha _)
  have hs' := hs s le_rfl
  rw [Real.dist_eq, abs_lt] at hs'
  linarith

private lemma tsum_legendre_sub_proj_le {f : ℝ → ℝ}
    (hsum_abs : Summable (fun n : ℕ ↦ |Approximation.legendreCoeffIcc f n|))
    (p : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(∑' n : ℕ, Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y) -
        (Approximation.legendreProjIcc p f).eval y| ≤
      ∑' k : ℕ, |Approximation.legendreCoeffIcc f (p + 1 + k)| := by
  have hsum_y : Summable (fun n : ℕ ↦
      Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y) := by
    refine Summable.of_norm_bounded hsum_abs fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (Polynomial.abs_legendre_eval_le_one n hy) (abs_nonneg _)).trans_eq (mul_one _)
  have hsplit := (hsum_y.sum_add_tsum_nat_add (p + 1)).symm
  have hdiff :
      (∑' n : ℕ, Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y) -
        (Approximation.legendreProjIcc p f).eval y =
      ∑' k : ℕ, Approximation.legendreCoeffIcc f (k + (p + 1)) *
        (Polynomial.legendre (k + (p + 1))).eval y := by
    rw [hsplit, eval_legendreProjIcc_eq_sum]
    ring
  rw [hdiff]
  have hsum_k :
      Summable (fun k : ℕ ↦
        Approximation.legendreCoeffIcc f (k + (p + 1)) *
          (Polynomial.legendre (k + (p + 1))).eval y) :=
    (summable_nat_add_iff (p + 1)).mpr hsum_y
  have hsum_abs_k : Summable (fun k : ℕ ↦ |Approximation.legendreCoeffIcc f (p + 1 + k)|) := by
    have hshift := (summable_nat_add_iff (p + 1)).mpr hsum_abs
    exact hshift.congr fun k ↦ by simp only [Nat.add_comm (p + 1) k]
  refine (abs_tsum_le_tsum_abs hsum_k).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_k.norm hsum_abs_k
  have hcomm : k + (p + 1) = p + 1 + k := Nat.add_comm k (p + 1)
  rw [hcomm, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (Polynomial.abs_legendre_eval_le_one _ hy) (abs_nonneg _)).trans_eq (mul_one _)

private lemma tsum_legendre_continuousOn {f : ℝ → ℝ}
    (hsum_abs : Summable (fun n : ℕ ↦ |Approximation.legendreCoeffIcc f n|)) :
    ContinuousOn
      (fun y ↦ ∑' n : ℕ, Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y)
      (Set.Icc (-1 : ℝ) 1) := by
  set g : ℝ → ℝ := fun y ↦
    ∑' n : ℕ, Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y
  set tail : ℕ → ℝ := fun p ↦ ∑' k : ℕ, |Approximation.legendreCoeffIcc f (p + 1 + k)|
  have htail_nn : ∀ p, 0 ≤ tail p := fun p ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have htail_tendsto : Tendsto tail atTop (nhds 0) :=
    tendsto_tsum_tail_nonneg (fun _ ↦ abs_nonneg _) hsum_abs
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨p, hp⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / 3) (by linarith)
  have hp0 := hp p le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn p)] at hp0
  have hp_cont : ContinuousOn (fun x : ℝ ↦ (Approximation.legendreProjIcc p f).eval x)
      (Set.Icc (-1 : ℝ) 1) :=
    (Approximation.legendreProjIcc p f).continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hp_cont y hy (ε / 3) (by linarith)
  refine ⟨δ, hδ_pos, fun z hz hzy ↦ ?_⟩
  rw [Real.dist_eq] at hzy ⊢
  have h1 := tsum_legendre_sub_proj_le hsum_abs p hz
  have h2 := hδ z hz hzy
  rw [Real.dist_eq] at h2
  have h3 := tsum_legendre_sub_proj_le hsum_abs p hy
  have htri : |g z - g y| ≤
      |g z - (Approximation.legendreProjIcc p f).eval z| +
        |(Approximation.legendreProjIcc p f).eval z - (Approximation.legendreProjIcc p f).eval y| +
        |g y - (Approximation.legendreProjIcc p f).eval y| := by
    set pz := (Approximation.legendreProjIcc p f).eval z
    set py := (Approximation.legendreProjIcc p f).eval y
    have hdecomp : g z - g y = (g z - pz) + (pz - py) - (g y - py) := by ring
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith

private lemma integral_sub_tsum_legendre_sq_eq_zero {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hL2_f : Tendsto (fun p ↦ ∫ t in (-1 : ℝ)..1,
      (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2) atTop (nhds 0))
    (hL2_g : Tendsto (fun p ↦ ∫ t in (-1 : ℝ)..1,
      (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2) atTop (nhds 0)) :
    (∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2) = 0 := by
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  let rhs : ℕ → ℝ := fun p ↦
    2 * (∫ t in (-1 : ℝ)..1, (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2) +
      2 * (∫ t in (-1 : ℝ)..1, (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2)
  have hle_tendsto : Tendsto rhs atTop (nhds 0) := by
    have h := (hL2_f.const_mul 2).add (hL2_g.const_mul 2)
    rw [mul_zero, add_zero] at h
    exact h
  have hle_p : ∀ p : ℕ, (∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2) ≤ rhs p := by
    intro p
    dsimp only [rhs]
    have hfp : IntervalIntegrable
        (fun t ↦ (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2) volume (-1) 1 :=
      ((hf_cont.sub (Approximation.legendreProjIcc p f).continuous.continuousOn).pow
        2).intervalIntegrable_of_Icc (by norm_num)
    have hgp : IntervalIntegrable
        (fun t ↦ (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2) volume (-1) 1 :=
      ((hg_cont.sub (Approximation.legendreProjIcc p f).continuous.continuousOn).pow
        2).intervalIntegrable_of_Icc (by norm_num)
    calc
      (∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2)
          ≤ ∫ t in (-1 : ℝ)..1,
              (2 * (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2 +
                2 * (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (((hf_cont.sub hg_cont).pow 2).intervalIntegrable_of_Icc (by norm_num))
              ((hfp.const_mul 2).add (hgp.const_mul 2)) fun t _ ↦ ?_
            have hdiff : f t - g t =
                (f t - (Approximation.legendreProjIcc p f).eval t) -
                  (g t - (Approximation.legendreProjIcc p f).eval t) := by ring
            have hsq := sq_nonneg ((f t - (Approximation.legendreProjIcc p f).eval t) +
              (g t - (Approximation.legendreProjIcc p f).eval t))
            rw [hdiff]
            nlinarith
      _ = 2 * (∫ t in (-1 : ℝ)..1, (f t - (Approximation.legendreProjIcc p f).eval t) ^ 2) +
            2 * (∫ t in (-1 : ℝ)..1, (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2) := by
            rw [intervalIntegral.integral_add (hfp.const_mul 2) (hgp.const_mul 2),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact le_antisymm (ge_of_tendsto' hle_tendsto hle_p) hnn

private lemma eq_of_continuousOn_integral_sq_eq_zero {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hint : (∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : f x = g x := by
  by_contra hne
  have hsub_ne : f x - g x ≠ 0 := sub_ne_zero.mpr hne
  have hsq_pos : 0 < (f x - g x) ^ 2 := sq_pos_of_ne_zero hsub_ne
  set h : ℝ → ℝ := fun t ↦ (f t - g t) ^ 2
  have hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) := (hf_cont.sub hg_cont).pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hh_cont x hx (h x / 2) (half_pos hsq_pos)
  set a : ℝ := max (-1 : ℝ) (x - δ / 2)
  set b : ℝ := min (1 : ℝ) (x + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
  have ha_ge : -1 ≤ a := le_max_left _ _
  have hb_le : b ≤ 1 := min_le_left _ _
  have hsub_Icc : ∀ t ∈ Set.Icc a b, t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht ↦
    ⟨ha_ge.trans ht.1, ht.2.trans hb_le⟩
  have hh_on_ab : ∀ t ∈ Set.Icc a b, h x / 2 ≤ h t := by
    intro t ht
    have htx_lo : -(δ / 2) ≤ t - x := by
      have := (le_max_right (-1 : ℝ) (x - δ / 2)).trans ht.1
      linarith
    have htx_hi : t - x ≤ δ / 2 := by
      have := ht.2.trans (min_le_right (1 : ℝ) (x + δ / 2))
      linarith
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hball := hδ t (hsub_Icc t ht) hdist
    rw [Real.dist_eq, abs_lt] at hball
    linarith
  have hh_int : IntervalIntegrable h volume (-1) 1 :=
    hh_cont.intervalIntegrable_of_Icc (by norm_num)
  have hu_base : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have h_ab_le : (b - a) * (h x / 2) ≤ ∫ t in a..b, h t := by
    have hconst : (∫ _t in a..b, h x / 2) = (b - a) * (h x / 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hh_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [hu_base]; exact ⟨ha_ge, hab.le.trans hb_le⟩)
        (by rw [hu_base]; exact ⟨ha_ge.trans hab.le, hb_le⟩))) hh_on_ab
  have h_split1 := intervalIntegral.integral_add_adjacent_intervals
    (hh_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [hu_base]; exact ⟨le_rfl, by norm_num⟩)
      (by rw [hu_base]; exact ⟨ha_ge, hab.le.trans hb_le⟩)))
    (hh_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [hu_base]; exact ⟨ha_ge, hab.le.trans hb_le⟩)
      (by rw [hu_base]; exact ⟨ha_ge.trans hab.le, hb_le⟩)))
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals
    (hh_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [hu_base]; exact ⟨le_rfl, by norm_num⟩)
      (by rw [hu_base]; exact ⟨ha_ge.trans hab.le, hb_le⟩)))
    (hh_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [hu_base]; exact ⟨ha_ge.trans hab.le, hb_le⟩)
      (by rw [hu_base]; exact ⟨by norm_num, le_rfl⟩)))
  have h_left_nn : 0 ≤ ∫ t in (-1 : ℝ)..a, h t :=
    intervalIntegral.integral_nonneg ha_ge fun _ _ ↦ sq_nonneg _
  have h_right_nn : 0 ≤ ∫ t in b..1, h t :=
    intervalIntegral.integral_nonneg hb_le fun _ _ ↦ sq_nonneg _
  have hpos_int : 0 < (b - a) * (h x / 2) := mul_pos (sub_pos.mpr hab) (half_pos hsq_pos)
  linarith

/-- Uniform convergence of the Legendre series $f(x) = \sum_{n=0}^\infty a_n L_n(x)$ on $[-1, 1]$
under the hypotheses of Theorem 2 ($r \ge 1$, $f, \dots, f^{(r - 1)}$ absolutely continuous on
$[-1, 1]$, and $f^{(r)}$ of bounded variation on $[-1, 1]$). -/
theorem hasSum_legendreCoeffIcc_mul_legendre {f : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval x)
      (f x) := by
  set U : ℝ := variationBound (iteratedDeriv r f)
  obtain ⟨hsum_fac, _⟩ := summable_and_tsum_legendreCoeffAntonovFactor (N := r + 1) hr le_rfl
  have hsum_abs_shift :
      Summable (fun k : ℕ ↦ |Approximation.legendreCoeffIcc f (k + (r + 2))|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hsum_fac.mul_right U)
    have hidx : r + 1 + 1 + k = k + (r + 2) := by omega
    rw [hidx]
    exact abs_legendreCoeffIcc_le_antonov_variationBound (by omega) hac hbv
  have hsum_abs : Summable (fun n : ℕ ↦ |Approximation.legendreCoeffIcc f n|) :=
    (summable_nat_add_iff (r + 2)).mp hsum_abs_shift
  set g : ℝ → ℝ := fun y ↦
    ∑' n : ℕ, Approximation.legendreCoeffIcc f n * (Polynomial.legendre n).eval y
  set tail : ℕ → ℝ := fun p ↦ ∑' k : ℕ, |Approximation.legendreCoeffIcc f (p + 1 + k)|
  have htail_tendsto : Tendsto tail atTop (nhds 0) :=
    tendsto_tsum_tail_nonneg (fun _ ↦ abs_nonneg _) hsum_abs
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := tsum_legendre_continuousOn hsum_abs
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
    have h0 : ContinuousOn (iteratedDeriv 0 f) (Set.uIcc (-1 : ℝ) 1) :=
      (hac 0 (by omega)).continuousOn
    rw [iteratedDeriv_zero, Set.uIcc_of_le (by norm_num)] at h0
    exact h0
  have hL2_g :
      Tendsto (fun p ↦ ∫ t in (-1 : ℝ)..1, (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2)
        atTop (nhds 0) := by
    have h_upper : Tendsto (fun p : ℕ ↦ 2 * (tail p) ^ 2) atTop (nhds 0) := by
      have h := (htail_tendsto.pow 2).const_mul 2
      rw [zero_pow (by norm_num), mul_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun p ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
      (fun p ↦ ?_)
    have hint_diff :
        IntervalIntegrable (fun t ↦ (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2)
          volume (-1) 1 :=
      ((hg_cont.sub (Approximation.legendreProjIcc p f).continuous.continuousOn).pow
        2).intervalIntegrable_of_Icc (by norm_num)
    calc
      (∫ t in (-1 : ℝ)..1, (g t - (Approximation.legendreProjIcc p f).eval t) ^ 2)
          ≤ ∫ _t in (-1 : ℝ)..1, (tail p) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_diff
              intervalIntegrable_const fun t ht ↦ ?_
            have hle : |g t - (Approximation.legendreProjIcc p f).eval t| ≤ |tail p| :=
              (tsum_legendre_sub_proj_le hsum_abs p ht).trans (le_abs_self _)
            exact sq_le_sq.mpr hle
      _ = 2 * (tail p) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
  have h_fg_int_zero : (∫ t in (-1 : ℝ)..1, (f t - g t) ^ 2) = 0 :=
    integral_sub_tsum_legendre_sq_eq_zero hf_cont hg_cont
      (Approximation.tendsto_integral_sub_legendreProjIcc_sq hf_cont) hL2_g
  have hfg_eq : f x = g x :=
    eq_of_continuousOn_integral_sq_eq_zero hf_cont hg_cont h_fg_int_zero hx
  rw [hfg_eq]
  refine (Summable.of_norm_bounded hsum_abs fun n ↦ ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (Polynomial.abs_legendre_eval_le_one n hx) (abs_nonneg _)).trans_eq (mul_one _)

/-- **Theorem 2 on BV functions**:
for $r \ge 1$ and $N \ge r + 1$, if $f, f', \dots, f^{(r - 1)}$ are absolutely continuous on
$[-1, 1]$ and $f^{(r)}$ has bounded variation on $[-1, 1]$, then for every $x \in [-1, 1]$,
$$|f(x) - f_N(x)| \le \beta_{N, r}\, V_{[-1, 1]}(f^{(r)}).$$ -/
theorem abs_sub_legendreProjIcc_le_antonov_variationBound {f : ℝ → ℝ} {r N : ℕ}
    (hr : 1 ≤ r) (hrN : r + 1 ≤ N)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    (hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f x - (Approximation.legendreProjIcc N f).eval x| ≤
      legendreSeriesAntonovFactor N r * variationBound (iteratedDeriv r f) := by
  have hhasSum := hasSum_legendreCoeffIcc_mul_legendre hr hac hbv hx
  have hsplit := (hhasSum.summable.sum_add_tsum_nat_add (N + 1)).symm
  rw [hhasSum.tsum_eq] at hsplit
  have hdiff :
      f x - (Approximation.legendreProjIcc N f).eval x =
        ∑' k : ℕ, Approximation.legendreCoeffIcc f (k + (N + 1)) *
          (Polynomial.legendre (k + (N + 1))).eval x := by
    rw [hsplit, eval_legendreProjIcc_eq_sum]
    ring
  rw [hdiff]
  obtain ⟨hsum_fac, htsum_fac⟩ := summable_and_tsum_legendreCoeffAntonovFactor hr hrN
  set U : ℝ := variationBound (iteratedDeriv r f)
  have hU_nn : 0 ≤ U := variationBound_nonneg _
  have hsum_tail :
      Summable (fun k : ℕ ↦
        Approximation.legendreCoeffIcc f (k + (N + 1)) *
          (Polynomial.legendre (k + (N + 1))).eval x) :=
    (summable_nat_add_iff (N + 1)).mpr hhasSum.summable
  have hterm_le : ∀ k : ℕ,
      |Approximation.legendreCoeffIcc f (k + (N + 1)) *
        (Polynomial.legendre (k + (N + 1))).eval x| ≤
        legendreCoeffAntonovFactor (N + 1 + k) r * U := by
    intro k
    have hcomm : k + (N + 1) = N + 1 + k := by omega
    rw [hcomm, abs_mul]
    calc
      |Approximation.legendreCoeffIcc f (N + 1 + k)| *
          |(Polynomial.legendre (N + 1 + k)).eval x|
          ≤ |Approximation.legendreCoeffIcc f (N + 1 + k)| * 1 :=
            mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one _ hx) (abs_nonneg _)
      _ = |Approximation.legendreCoeffIcc f (N + 1 + k)| := mul_one _
      _ ≤ legendreCoeffAntonovFactor (N + 1 + k) r * U :=
            abs_legendreCoeffIcc_le_antonov_variationBound (by omega) hac hbv
  calc
    |∑' k : ℕ, Approximation.legendreCoeffIcc f (k + (N + 1)) *
        (Polynomial.legendre (k + (N + 1))).eval x|
        ≤ ∑' k : ℕ, |Approximation.legendreCoeffIcc f (k + (N + 1)) *
            (Polynomial.legendre (k + (N + 1))).eval x| :=
          abs_tsum_le_tsum_abs hsum_tail
    _ ≤ ∑' k : ℕ, legendreCoeffAntonovFactor (N + 1 + k) r * U :=
          Summable.tsum_le_tsum hterm_le hsum_tail.norm (hsum_fac.mul_right U)
    _ = (∑' k : ℕ, legendreCoeffAntonovFactor (N + 1 + k) r) * U := tsum_mul_right
    _ ≤ legendreSeriesAntonovFactor N r * U := mul_le_mul_of_nonneg_right htsum_fac hU_nn

/-- **Theorem 2 for $f^{(r)}$ absolutely continuous**:
for $r \ge 1$ and $N \ge r + 1$, if $f, f', \dots, f^{(r)}$ are absolutely continuous on
$[-1, 1]$, then for every $x \in [-1, 1]$,
$$|f(x) - f_N(x)| \le \beta_{N, r} \int_{-1}^{1} |f^{(r + 1)}(t)|\,dt.$$ -/
theorem abs_sub_legendreProjIcc_le_antonov_integral_deriv {f : ℝ → ℝ} {r N : ℕ}
    (hr : 1 ≤ r) (hrN : r + 1 ≤ N)
    (hac : ∀ k ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f x - (Approximation.legendreProjIcc N f).eval x| ≤
      legendreSeriesAntonovFactor N r * ∫ t in (-1 : ℝ)..1, |iteratedDeriv (r + 1) f t| := by
  have hbv : BoundedVariationOn (iteratedDeriv r f) (Set.Icc (-1 : ℝ) 1) :=
    (hac r le_rfl).boundedVariationOn.mono (by rw [Set.uIcc_of_le (by norm_num)])
  refine (abs_sub_legendreProjIcc_le_antonov_variationBound hr hrN
    (fun k hk ↦ hac k hk.le) hbv hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (legendreSeriesAntonovFactor_pos hr hrN).le
  simpa only [iteratedDeriv_succ] using variationBound_le_integral_abs_deriv (hac r le_rfl)

end Papers.arxiv_2207_13477

end
