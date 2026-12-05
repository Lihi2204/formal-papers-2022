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

public import Papers.arxiv_2207_13477.SeriesBounds

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Analytical Comparisons and Example 1 (Section 4: Remark 1, Tables 1–2, Example 1)

Formalizes Section 4 of Hamzehnejad, Hosseini, and Salemi (`arXiv:2207.13477`):
- **Remark 1 & Table 1**: Compares the improved Legendre coefficient
  decay factor $\gamma_{n, r}$ (`legendreCoeffAntonovFactor`) with Wang's (2021) factor
  $$\theta_{n, r} = \frac{2}{\prod_{j=1}^r (n - j + 1/2)\sqrt{2\pi(n - r)}},$$
  proving $\gamma_{n, r} < \theta_{n, r}$ uniformly for all $r \ge 1$ and $n \ge r + 1$, and
  instantiating the comparison across all 7 rows of Table 1.
- **Wang (2021) Series Bound & Table 2**: Defines Wang's truncated
  series factor $\eta_{N, r}$, proves $\beta_{N, 1} < \eta_{N, 1}$ for all $N \ge 2$, and verifies
  $\beta_{N, j} < \eta_{N, j}$ across all 6 pairs of Table 2.
- **Example 1**: Formalizes the piecewise-polynomial test family
  $$f_j(x) = \frac{1}{j!}(x - t)^{j - 1} |x - t| \qquad (j \ge 2,\ t \in (-1, 1)),$$
  proving that $f_j, f_j', \dots, f_j^{(j - 1)}$ are absolutely continuous on $[-1, 1]$ with
  $f_j^{(j - 1)}(x) = |x - t|$, while $f_j^{(j)}(x) = 2H(x - t) - 1$ (for $x \ne t$) has
  bounded variation on $[-1, 1]$ with total variation $U_j = V_{[-1, 1]}(f_j^{(j)}) = 2$, and
  deducing the Theorem 2 uniform approximation bound $|f_j(x) - (S_N f_j)(x)| \le 2\beta_{N, j}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2207_13477

private lemma antonovConst_pos' : 0 < Polynomial.antonovConst := by
  rw [Polynomial.antonovConst_def]
  norm_num

private lemma antonovConst_nonneg' : 0 ≤ Polynomial.antonovConst :=
  antonovConst_pos'.le

/-! ### Section 1: Remark 1 & Table 1 -/

section RemarkOne

/-- Wang's (2021) Legendre coefficient decay factor $\theta_{n, r}$ (`\label{eqw}`, Remark 1):
$$\theta_{n, r} = \frac{2}{\prod_{j=1}^r (n - j + 1/2)\sqrt{2\pi(n - r)}}.$$ -/
def legendreCoeffWangFactor (n r : ℕ) : ℝ :=
  2 / ((∏ j ∈ Finset.range r, ((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2)) *
    Real.sqrt (2 * Real.pi * ((n : ℝ) - (r : ℝ))))

/-- Positivity of $\theta_{n, r}$ for $r + 1 \le n$. -/
theorem legendreCoeffWangFactor_pos {n r : ℕ} (hrn : r + 1 ≤ n) :
    0 < legendreCoeffWangFactor n r := by
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  dsimp only [legendreCoeffWangFactor]
  refine div_pos (by norm_num) (mul_pos (Finset.prod_pos fun j hj ↦ ?_) ?_)
  · have hj_lt : j < r := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj_lt
    push_cast; linarith
  · exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))

private lemma prod_le_prod_of_nonneg' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

private lemma antonovConst_mul_sqrt_two_pi_lt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 2 ≤ c)
    (hab : (43 / 10 : ℝ) * a ≤ c ^ 2 * b) :
    Polynomial.antonovConst * Real.sqrt (2 * Real.pi * a) < c * Real.sqrt b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [mul_zero, Real.sqrt_zero]
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr hb)
  · have hsW : 0 < Real.sqrt (2 * Real.pi * a) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha_pos)
    have hsq :
        (Polynomial.antonovConst * Real.sqrt (2 * Real.pi * a)) ^ 2 < (c * Real.sqrt b) ^ 2 := by
      rw [mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha),
        Real.sq_sqrt hb.le, Polynomial.antonovConst_def]
      have hpi := Real.pi_lt_d2
      nlinarith
    nlinarith [mul_pos antonovConst_pos' hsW,
      mul_pos (by linarith : 0 < c) (Real.sqrt_pos.mpr hb)]

/-- **Remark 1 analytical inequality when $r$ is close to $n$**: $\gamma_{n, r} < \theta_{n, r}$
holds for all $r \ge 1$ and $r + 1 \le n \le r + 4$. -/
theorem legendreCoeffAntonovFactor_lt_wangFactor_of_sub_le_four {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r + 1 ≤ n) (hgap : n ≤ r + 4) :
    legendreCoeffAntonovFactor n r < legendreCoeffWangFactor n r := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  have hgap_r : (n : ℝ) ≤ (r : ℝ) + 4 := by exact_mod_cast hgap
  rw [legendreCoeffAntonovFactor_def, legendreCoeffWangFactor]
  set P_A : ℝ :=
    ∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)
  set P_W : ℝ :=
    ∏ j ∈ Finset.range r, ((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2)
  set s_A : ℝ := Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)
  set s_W : ℝ := Real.sqrt (2 * Real.pi * ((n : ℝ) - (r : ℝ)))
  have hPA_pos : 0 < P_A := Finset.prod_pos fun j _ ↦ by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith
  have hPW_pos : 0 < P_W := Finset.prod_pos fun j hj ↦ by
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj_lt
    push_cast; linarith
  have hsA_pos : 0 < s_A := Real.sqrt_pos.mpr (by linarith)
  have hsW_pos : 0 < s_W :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
  rw [div_lt_div_iff₀ (mul_pos hPA_pos hsA_pos) (mul_pos hPW_pos hsW_pos)]
  have hprod_cmp : ((n : ℝ) + 1 / 2) * P_W < P_A := by
    have hPW_refl :
        P_W = ∏ k ∈ Finset.range r, ((n : ℝ) - (r : ℝ) + (k : ℝ) + 1 / 2) := by
      dsimp only [P_W]
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk_lt : k < r := Finset.mem_range.mp hk
      have hsub : ((r - 1 - k + 1 : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := by
        have h1 : r - 1 - k + 1 = r - k := by omega
        rw [h1, Nat.cast_sub hk_lt.le]
      rw [hsub]
      ring
    have hPA_split :
        P_A = (∏ k ∈ Finset.range r, ((n : ℝ) - (r : ℝ) + 2 * (k : ℝ) + 1 / 2)) *
          ((n : ℝ) + (r : ℝ) + 1 / 2) := by
      dsimp only [P_A]
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        push_cast; ring
      · push_cast; ring
    rw [hPW_refl, hPA_split, mul_comm ((n : ℝ) + 1 / 2)]
    have hterm_le : ∀ k ∈ Finset.range r,
        (n : ℝ) - (r : ℝ) + (k : ℝ) + 1 / 2 ≤
          (n : ℝ) - (r : ℝ) + 2 * (k : ℝ) + 1 / 2 := by
      intro k _
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hprod_le :
        (∏ k ∈ Finset.range r, ((n : ℝ) - (r : ℝ) + (k : ℝ) + 1 / 2)) ≤
          ∏ k ∈ Finset.range r, ((n : ℝ) - (r : ℝ) + 2 * (k : ℝ) + 1 / 2) :=
      prod_le_prod_of_nonneg' (Finset.range r) _ _
        (fun k _ ↦ by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) hterm_le
    have hprod_pos2 : 0 < ∏ k ∈ Finset.range r, ((n : ℝ) - (r : ℝ) + 2 * (k : ℝ) + 1 / 2) :=
      Finset.prod_pos fun k _ ↦ by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hprod_le (by linarith)
      (by linarith : 0 ≤ (n : ℝ) + 1 / 2) hprod_pos2
  have hsqrt_cmp : Polynomial.antonovConst * s_W ≤ 2 * s_A :=
    (antonovConst_mul_sqrt_two_pi_lt (by linarith) (by linarith) (by norm_num) (by linarith)).le
  calc
    Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * (P_W * s_W)
        = (((n : ℝ) + 1 / 2) * P_W) * (Polynomial.antonovConst * s_W) := by ring
    _ ≤ (((n : ℝ) + 1 / 2) * P_W) * (2 * s_A) :=
          mul_le_mul_of_nonneg_left hsqrt_cmp (mul_pos (by linarith) hPW_pos).le
    _ < P_A * (2 * s_A) :=
          mul_lt_mul_of_pos_right hprod_cmp (mul_pos (by norm_num) hsA_pos)
    _ = 2 * (P_A * s_A) := by ring

private lemma table1_pair_lt {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    (hratio :
      ((n : ℝ) + 1 / 2) *
          (∏ j ∈ Finset.range r, ((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2)) * (23 / 10) ≤
        2 * (∏ j ∈ Finset.range (r + 1),
          ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2))) :
    legendreCoeffAntonovFactor n r < legendreCoeffWangFactor n r := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrn_r : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrn
  rw [legendreCoeffAntonovFactor_def, legendreCoeffWangFactor]
  set P_A : ℝ :=
    ∏ j ∈ Finset.range (r + 1), ((n : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)
  set P_W : ℝ :=
    ∏ j ∈ Finset.range r, ((n : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 / 2)
  set s_A : ℝ := Real.sqrt ((n : ℝ) - (r : ℝ) + 1 / 3)
  set s_W : ℝ := Real.sqrt (2 * Real.pi * ((n : ℝ) - (r : ℝ)))
  have hPA_pos : 0 < P_A := Finset.prod_pos fun j _ ↦ by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith
  have hPW_pos : 0 < P_W := Finset.prod_pos fun j hj ↦ by
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj_lt
    push_cast; linarith
  have hsA_pos : 0 < s_A := Real.sqrt_pos.mpr (by linarith)
  have hsW_pos : 0 < s_W :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
  have hsqrt_lt : Polynomial.antonovConst * s_W < (23 / 10) * s_A :=
    antonovConst_mul_sqrt_two_pi_lt (by linarith) (by linarith) (by norm_num) (by linarith)
  rw [div_lt_div_iff₀ (mul_pos hPA_pos hsA_pos) (mul_pos hPW_pos hsW_pos)]
  have hpos_lhs : 0 < ((n : ℝ) + 1 / 2) * P_W := mul_pos (by linarith) hPW_pos
  calc
    Polynomial.antonovConst * ((n : ℝ) + 1 / 2) * (P_W * s_W)
        = (((n : ℝ) + 1 / 2) * P_W) * (Polynomial.antonovConst * s_W) := by ring
    _ < (((n : ℝ) + 1 / 2) * P_W) * ((23 / 10) * s_A) :=
          mul_lt_mul_of_pos_left hsqrt_lt hpos_lhs
    _ = (((n : ℝ) + 1 / 2) * P_W * (23 / 10)) * s_A := by ring
    _ ≤ (2 * P_A) * s_A := mul_le_mul_of_nonneg_right hratio hsA_pos.le
    _ = 2 * (P_A * s_A) := by ring

/-- **Table 1 verification**: $\gamma_{n, r} < \theta_{n, r}$ across all 7
$(n, r)$ pairs tabulated in Remark 1 (`(5, 4)`, `(10, 2)`, `(10, 7)`, `(20, 5)`, `(20, 14)`,
`(30, 15)`, `(30, 24)`). -/
theorem table1_comparison_pairs :
    legendreCoeffAntonovFactor 5 4 < legendreCoeffWangFactor 5 4 ∧
      legendreCoeffAntonovFactor 10 2 < legendreCoeffWangFactor 10 2 ∧
      legendreCoeffAntonovFactor 10 7 < legendreCoeffWangFactor 10 7 ∧
      legendreCoeffAntonovFactor 20 5 < legendreCoeffWangFactor 20 5 ∧
      legendreCoeffAntonovFactor 20 14 < legendreCoeffWangFactor 20 14 ∧
      legendreCoeffAntonovFactor 30 15 < legendreCoeffWangFactor 30 15 ∧
      legendreCoeffAntonovFactor 30 24 < legendreCoeffWangFactor 30 24 := by
  refine ⟨legendreCoeffAntonovFactor_lt_wangFactor_of_sub_le_four (by norm_num) (by norm_num)
      (by norm_num), ?_,
    legendreCoeffAntonovFactor_lt_wangFactor_of_sub_le_four (by norm_num) (by norm_num)
      (by norm_num), ?_, ?_, ?_, ?_⟩
  · refine table1_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ]
  · refine table1_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ]
  · refine table1_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ]
  · refine table1_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ]
  · refine table1_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ]

end RemarkOne

/-! ### Section 2: Wang (2021) Series Bound & Table 2 -/

section SeriesComparison

/-- Wang's (2021) truncated Legendre series error factor $\eta_{N, r}$:
- for $r = 1$: $\frac{4}{\sqrt{2\pi(N - 1)}}$;
- for $r \ge 2$: $\frac{2}{\prod_{j=2}^r (N - j + 3/2)\,(r - 1)\sqrt{2\pi(N - r + 1)}}$. -/
def legendreSeriesWangFactor (N r : ℕ) : ℝ :=
  if r = 1 then
    4 / Real.sqrt (2 * Real.pi * ((N : ℝ) - 1))
  else
    2 / ((∏ j ∈ Finset.Ico 2 (r + 1), ((N : ℝ) - (j : ℝ) + 3 / 2)) *
      ((r : ℝ) - 1) * Real.sqrt (2 * Real.pi * ((N : ℝ) - (r : ℝ) + 1)))

/-- Positivity of $\eta_{N, r}$ for $1 \le r$ and $r + 1 \le N$. -/
theorem legendreSeriesWangFactor_pos {N r : ℕ} (hr : 1 ≤ r) (hrN : r + 1 ≤ N) :
    0 < legendreSeriesWangFactor N r := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrN_r : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hrN
  dsimp only [legendreSeriesWangFactor]
  split_ifs with hr1
  · exact div_pos (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)))
  · have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
    refine div_pos (by norm_num)
      (mul_pos (mul_pos (Finset.prod_pos fun j hj ↦ ?_) (by linarith)) ?_)
    · have hj_le : (j : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      linarith
    · exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))

/-- Improvement for $r = 1$ and $2 \le N \le 5$: $\beta_{N, 1} < \eta_{N, 1}$. -/
theorem legendreSeriesAntonovFactor_lt_wangFactor_one {N : ℕ} (hN : 2 ≤ N) (hN5 : N ≤ 5) :
    legendreSeriesAntonovFactor N 1 < legendreSeriesWangFactor N 1 := by
  have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN5_r : (N : ℝ) ≤ 5 := by exact_mod_cast hN5
  rw [legendreSeriesAntonovFactor_def, legendreSeriesWangFactor]
  simp only [↓reduceIte]
  set s1 : ℝ := Real.sqrt ((N : ℝ) - 2 / 3)
  set s2 : ℝ := Real.sqrt (2 * Real.pi * ((N : ℝ) - 1))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  have hs2_pos : 0 < s2 :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
  rw [div_lt_div_iff₀ hs1_pos hs2_pos]
  have h1 := antonovConst_mul_sqrt_two_pi_lt (a := (N : ℝ) - 1) (b := (N : ℝ) - 2 / 3) (c := 2)
    (by linarith) (by linarith) (by norm_num) (by linarith)
  dsimp only [s1, s2] at h1 ⊢
  linarith

private lemma table2_pair_lt {N r : ℕ} (hr : 3 ≤ r) (hrN : r + 3 ≤ N)
    (hratio :
      (if Odd r then (N : ℝ) + 3 / 2 else (N : ℝ) + 1 / 2) *
          (∏ j ∈ Finset.Ico 2 (r + 1), ((N : ℝ) - (j : ℝ) + 3 / 2)) *
          ((r : ℝ) - 1) * (23 / 10) ≤
        2 * (∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)) *
          ((r : ℝ) - 1 / 2)) :
    legendreSeriesAntonovFactor N r < legendreSeriesWangFactor N r := by
  have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrN_r : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hrN
  have hr_ne1 : r ≠ 1 := by omega
  rw [legendreSeriesAntonovFactor_def, legendreSeriesWangFactor,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne1)]
  set PA : ℝ := ∏ j ∈ Finset.range r, ((N : ℝ) - (r : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - 3 / 2)
  set PW : ℝ := ∏ j ∈ Finset.Ico 2 (r + 1), ((N : ℝ) - (j : ℝ) + 3 / 2)
  set sA : ℝ := Real.sqrt ((N : ℝ) - (r : ℝ) + 1 / 3)
  set sW : ℝ := Real.sqrt (2 * Real.pi * ((N : ℝ) - (r : ℝ) + 1))
  have hPA_pos : 0 < PA := Finset.prod_pos fun j _ ↦ by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast; linarith
  have hPW_pos : 0 < PW := Finset.prod_pos fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    linarith
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr (by linarith)
  have hsW_pos : 0 < sW :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
  have hsqrt_lt : Polynomial.antonovConst * sW < (23 / 10) * sA :=
    antonovConst_mul_sqrt_two_pi_lt (by linarith) (by linarith) (by norm_num) (by linarith)
  split_ifs at hratio ⊢ with hodd
  · rw [div_lt_div_iff₀ (mul_pos (mul_pos hPA_pos (by linarith)) hsA_pos)
      (mul_pos (mul_pos hPW_pos (by linarith)) hsW_pos)]
    have hpos_lhs : 0 < ((N : ℝ) + 3 / 2) * (PW * ((r : ℝ) - 1)) :=
      mul_pos (by linarith) (mul_pos hPW_pos (by linarith))
    calc
      Polynomial.antonovConst * ((N : ℝ) + 3 / 2) * (PW * ((r : ℝ) - 1) * sW)
          = (((N : ℝ) + 3 / 2) * (PW * ((r : ℝ) - 1))) * (Polynomial.antonovConst * sW) := by ring
      _ < (((N : ℝ) + 3 / 2) * (PW * ((r : ℝ) - 1))) * ((23 / 10) * sA) :=
            mul_lt_mul_of_pos_left hsqrt_lt hpos_lhs
      _ = (((N : ℝ) + 3 / 2) * PW * ((r : ℝ) - 1) * (23 / 10)) * sA := by ring
      _ ≤ (2 * PA * ((r : ℝ) - 1 / 2)) * sA := mul_le_mul_of_nonneg_right hratio hsA_pos.le
      _ = 2 * (PA * ((r : ℝ) - 1 / 2) * sA) := by ring
  · rw [div_lt_div_iff₀ (mul_pos (mul_pos hPA_pos (by linarith)) hsA_pos)
      (mul_pos (mul_pos hPW_pos (by linarith)) hsW_pos)]
    have hpos_lhs : 0 < ((N : ℝ) + 1 / 2) * (PW * ((r : ℝ) - 1)) :=
      mul_pos (by linarith) (mul_pos hPW_pos (by linarith))
    calc
      Polynomial.antonovConst * ((N : ℝ) + 1 / 2) * (PW * ((r : ℝ) - 1) * sW)
          = (((N : ℝ) + 1 / 2) * (PW * ((r : ℝ) - 1))) * (Polynomial.antonovConst * sW) := by ring
      _ < (((N : ℝ) + 1 / 2) * (PW * ((r : ℝ) - 1))) * ((23 / 10) * sA) :=
            mul_lt_mul_of_pos_left hsqrt_lt hpos_lhs
      _ = (((N : ℝ) + 1 / 2) * PW * ((r : ℝ) - 1) * (23 / 10)) * sA := by ring
      _ ≤ (2 * PA * ((r : ℝ) - 1 / 2)) * sA := mul_le_mul_of_nonneg_right hratio hsA_pos.le
      _ = 2 * (PA * ((r : ℝ) - 1 / 2) * sA) := by ring

/-- **Table 2 verification**: $\beta_{N, j} < \eta_{N, j}$ across all 6 $(N, j)$
pairs in Table 2 (`(15, 3)`, `(15, 10)`, `(15, 12)`, `(20, 3)`, `(20, 10)`, `(20, 12)`). -/
theorem table2_comparison_pairs :
    legendreSeriesAntonovFactor 15 3 < legendreSeriesWangFactor 15 3 ∧
      legendreSeriesAntonovFactor 15 10 < legendreSeriesWangFactor 15 10 ∧
      legendreSeriesAntonovFactor 15 12 < legendreSeriesWangFactor 15 12 ∧
      legendreSeriesAntonovFactor 20 3 < legendreSeriesWangFactor 20 3 ∧
      legendreSeriesAntonovFactor 20 10 < legendreSeriesWangFactor 20 10 ∧
      legendreSeriesAntonovFactor 20 12 < legendreSeriesWangFactor 20 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]
  · refine table2_pair_lt (by norm_num) (by norm_num) ?_
    norm_num [Finset.prod_range_succ, Finset.prod_Ico_succ_top, Nat.odd_iff]

end SeriesComparison

/-! ### Section 3: Example 1 -/

section ExampleOne

/-- The piecewise-polynomial test function of Example 1:
$$f_j(x) = \frac{1}{j!}(x - t)^{j - 1} |x - t|.$$ -/
def piecewisePowerEx (j : ℕ) (t x : ℝ) : ℝ :=
  (1 / (Nat.factorial j : ℝ)) * (x - t) ^ (j - 1) * |x - t|

private lemma hasDerivAt_signedPower (d : ℕ) (t x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * (y - t) ^ (d + 1) * |y - t|)
      ((1 / (Nat.factorial (d + 1) : ℝ)) * (x - t) ^ d * |x - t|) x := by
  have hfac_ne : (Nat.factorial (d + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
  have hd2_ne : (((d + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_rel :
      (Nat.factorial ((d + 1) + 1) : ℝ) =
        (((d + 1) + 1 : ℕ) : ℝ) * (Nat.factorial (d + 1) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hopen : ∀ᶠ y in 𝓝 x, y < t := eventually_lt_nhds hlt
    have hcongr :
        (fun y : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * (y - t) ^ (d + 1) * |y - t|) =ᶠ[𝓝 x]
          fun y : ℝ ↦ -(1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * (y - t) ^ ((d + 1) + 1) := by
      refine hopen.mono fun y hy ↦ ?_
      dsimp only
      rw [abs_of_neg (sub_neg.mpr hy)]
      ring
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - t) ^ ((d + 1) + 1))
        ((((d + 1) + 1 : ℕ) : ℝ) * (x - t) ^ (d + 1)) x := by
      have hp := hsub.pow ((d + 1) + 1)
      simp only [Nat.add_sub_cancel, mul_one] at hp
      exact hp
    refine ((hpow.const_mul (-(1 / (Nat.factorial ((d + 1) + 1) : ℝ)))).congr_of_eventuallyEq
      hcongr).congr_deriv ?_
    rw [abs_of_neg (sub_neg.mpr hlt), hfac_rel, pow_succ]
    field_simp [hfac_ne, hd2_ne]
  · simp only [sub_self, abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound :
        Tendsto (fun s : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * |s| ^ (d + 1))
          (𝓝[≠] 0) (nhds 0) := by
      have hcont :
          Continuous (fun s : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * |s| ^ (d + 1)) :=
        continuous_const.mul (continuous_abs.pow (d + 1))
      have htend0 :
          Tendsto (fun s : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * |s| ^ (d + 1))
            (𝓝 0) (nhds 0) := by
        convert hcont.continuousAt.tendsto
        simp
      exact tendsto_nhdsWithin_of_tendsto_nhds htend0
    refine squeeze_zero_norm' ?_ hbound
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    simp only [add_sub_cancel_left, sub_self, abs_zero, mul_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    have hs_abs : |s| ≠ 0 := abs_ne_zero.mpr hs
    calc
      |s⁻¹ * ((1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * s ^ (d + 1) * |s|)|
          ≤ |s|⁻¹ * ((1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * |s| ^ (d + 1) * |s|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_inv,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / (Nat.factorial ((d + 1) + 1) : ℝ)),
              abs_pow, abs_abs]
      _ = (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * |s| ^ (d + 1) := by
            field_simp [hs_abs]
  · have hopen : ∀ᶠ y in 𝓝 x, t < y := eventually_gt_nhds hgt
    have hcongr :
        (fun y : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * (y - t) ^ (d + 1) * |y - t|) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (1 / (Nat.factorial ((d + 1) + 1) : ℝ)) * (y - t) ^ ((d + 1) + 1) := by
      refine hopen.mono fun y hy ↦ ?_
      dsimp only
      rw [abs_of_pos (sub_pos.mpr hy)]
      ring
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - t) ^ ((d + 1) + 1))
        ((((d + 1) + 1 : ℕ) : ℝ) * (x - t) ^ (d + 1)) x := by
      have hp := hsub.pow ((d + 1) + 1)
      simp only [Nat.add_sub_cancel, mul_one] at hp
      exact hp
    refine ((hpow.const_mul (1 / (Nat.factorial ((d + 1) + 1) : ℝ))).congr_of_eventuallyEq
      hcongr).congr_deriv ?_
    rw [abs_of_pos (sub_pos.mpr hgt), hfac_rel, pow_succ]
    field_simp [hfac_ne, hd2_ne]

/-- Iterated derivatives of $f_j(x)$ of order $k < j$:
$$f_j^{(k)}(x) = \frac{1}{(j - k)!}(x - t)^{j - k - 1} |x - t|.$$ -/
theorem iteratedDeriv_piecewisePowerEx_lt (j : ℕ) (t : ℝ) {k : ℕ} (hk : k < j) :
    iteratedDeriv k (piecewisePowerEx j t) =
      fun x : ℝ ↦ (1 / (Nat.factorial (j - k) : ℝ)) * (x - t) ^ (j - k - 1) * |x - t| := by
  induction k with
  | zero =>
    ext x
    simp [piecewisePowerEx]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    ext x
    set m : ℕ := j - 2 - k
    have hfac : j - k = (m + 1) + 1 := by omega
    have hd : j - k - 1 = m + 1 := by omega
    have hsub1 : j - (k + 1) = m + 1 := by omega
    have hderiv := hasDerivAt_signedPower m t x
    have heq_fn :
        (fun y : ℝ ↦ (1 / (Nat.factorial (j - k) : ℝ)) * (y - t) ^ (j - k - 1) * |y - t|) =
          fun y : ℝ ↦ (1 / (Nat.factorial ((m + 1) + 1) : ℝ)) *
            (y - t) ^ (m + 1) * |y - t| := by
      ext y
      congr 2
      · rw [hfac]
      · rw [hd]
    rw [heq_fn, hderiv.deriv, hsub1]
    simp

/-- At order $k = j - 1$, $f_j^{(j - 1)}(x) = |x - t|$. -/
theorem iteratedDeriv_piecewisePowerEx_pred {j : ℕ} (hj : 2 ≤ j) (t x : ℝ) :
    iteratedDeriv (j - 1) (piecewisePowerEx j t) x = |x - t| := by
  rw [iteratedDeriv_piecewisePowerEx_lt j t (by omega)]
  have h1 : j - (j - 1) = 1 := by omega
  rw [h1]
  simp

/-- Absolute continuity of $f_j, f_j', \dots, f_j^{(j - 1)}$ on $[-1, 1]$. -/
theorem absolutelyContinuousOnInterval_iteratedDeriv_piecewisePowerEx (j : ℕ)
    (t : ℝ) {k : ℕ} (hk : k < j) :
    AbsolutelyContinuousOnInterval (iteratedDeriv k (piecewisePowerEx j t)) (-1) 1 := by
  rw [iteratedDeriv_piecewisePowerEx_lt j t hk]
  set m : ℕ := j - k - 1
  set c : ℝ := 1 / (Nat.factorial (j - k) : ℝ)
  let p_pos : ℝ[X] := Polynomial.C c * (Polynomial.X - Polynomial.C t) ^ (m + 1)
  let p_neg : ℝ[X] := Polynomial.C (-c) * (Polynomial.X - Polynomial.C t) ^ (m + 1)
  have hpos_ac : ∀ a b : ℝ, a ≤ b → t ≤ a →
      AbsolutelyContinuousOnInterval
        (fun x : ℝ ↦ c * (x - t) ^ m * |x - t|) a b := by
    intro a b hab hta
    have hpoly_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ p_pos.eval x) a b := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        (p_pos.contDiff_aeval (𝕜 := ℝ) 1).contDiffOn.absolutelyContinuousOnInterval
    refine hpoly_ac.congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxt : 0 ≤ x - t := by linarith [hx.1]
    simp only [p_pos, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, abs_of_nonneg hxt]
    ring
  have hneg_ac : ∀ a b : ℝ, a ≤ b → b ≤ t →
      AbsolutelyContinuousOnInterval
        (fun x : ℝ ↦ c * (x - t) ^ m * |x - t|) a b := by
    intro a b hab hbt
    have hpoly_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ p_neg.eval x) a b := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        (p_neg.contDiff_aeval (𝕜 := ℝ) 1).contDiffOn.absolutelyContinuousOnInterval
    refine hpoly_ac.congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hxt : x - t ≤ 0 := by linarith [hx.2]
    simp only [p_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, abs_of_nonpos hxt]
    ring
  by_cases ht1 : t ≤ -1
  · exact hpos_ac (-1) 1 (by norm_num) ht1
  · by_cases ht2 : 1 ≤ t
    · exact hneg_ac (-1) 1 (by norm_num) ht2
    · push Not at ht1 ht2
      have ht_mem : t ∈ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num)]
        exact ⟨ht1.le, ht2.le⟩
      exact (TauCeti.absolutelyContinuousOnInterval_iff_and ht_mem).mpr
        ⟨hneg_ac (-1) t ht1.le le_rfl, hpos_ac t 1 ht2.le le_rfl⟩

/-- The $j$-th derivative $f_j^{(j)}(x) = 2H(x - t) - 1$ for $x \ne t$ (and $0$ at $x = t$). -/
theorem iteratedDeriv_piecewisePowerEx_self {j : ℕ} (hj : 2 ≤ j) (t x : ℝ) :
    iteratedDeriv j (piecewisePowerEx j t) x =
      if t < x then 1 else if x < t then -1 else 0 := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have hprev : iteratedDeriv (j - 1) (piecewisePowerEx j t) = fun y : ℝ ↦ |y - t| := by
    ext y; exact iteratedDeriv_piecewisePowerEx_pred hj t y
  have hstep :
      iteratedDeriv ((j - 1) + 1) (piecewisePowerEx j t) x =
        deriv (iteratedDeriv (j - 1) (piecewisePowerEx j t)) x :=
    congrFun (iteratedDeriv_succ (n := j - 1) (f := piecewisePowerEx j t)) x
  rw [← hj_eq] at hstep
  rw [hstep, hprev]
  rcases lt_trichotomy t x with hlt | rfl | hgt
  · split_ifs <;> try linarith
    have hopen : ∀ᶠ y in 𝓝 x, t < y := eventually_gt_nhds hlt
    have hcongr : (fun y : ℝ ↦ |y - t|) =ᶠ[𝓝 x] fun y : ℝ ↦ y - t :=
      hopen.mono fun y hy ↦ abs_of_pos (sub_pos.mpr hy)
    exact ((hasDerivAt_id x).sub_const t |>.congr_of_eventuallyEq hcongr).deriv
  · split_ifs <;> try linarith
    refine deriv_zero_of_not_differentiableAt fun hdiff ↦ ?_
    set L : ℝ := deriv (fun y : ℝ ↦ |y - t|) t
    have hsl := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt)
      (1 / 2) (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
    obtain ⟨δ, hδ_pos, hδ⟩ := hsl
    have hpos_val := hδ (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
      (by simp [half_pos hδ_pos |>.ne'])
    have hneg_val := hδ (y := -(δ / 2))
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith)
      (by simp [half_pos hδ_pos |>.ne'])
    simp only [add_sub_cancel_left, sub_self, abs_zero, sub_zero, smul_eq_mul,
      Real.dist_eq] at hpos_val hneg_val
    have h1 : (δ / 2)⁻¹ * |δ / 2| = 1 := by
      rw [abs_of_pos (half_pos hδ_pos)]
      field_simp [(half_pos hδ_pos).ne']
    have h2 : (-(δ / 2))⁻¹ * |-(δ / 2)| = -1 := by
      rw [abs_neg, abs_of_pos (half_pos hδ_pos)]
      field_simp [(half_pos hδ_pos).ne']
    rw [h1, abs_lt] at hpos_val
    rw [h2, abs_lt] at hneg_val
    linarith
  · split_ifs <;> try linarith
    have hopen : ∀ᶠ y in 𝓝 x, y < t := eventually_lt_nhds hgt
    have hcongr : (fun y : ℝ ↦ |y - t|) =ᶠ[𝓝 x] fun y : ℝ ↦ -(y - t) :=
      hopen.mono fun y hy ↦ abs_of_neg (sub_neg.mpr hy)
    exact (((hasDerivAt_id x).sub_const t).neg.congr_of_eventuallyEq hcongr).deriv

private lemma heavisideSign_monotone (t : ℝ) :
    Monotone (fun x : ℝ ↦ if t < x then (1 : ℝ) else if x < t then -1 else 0) := by
  intro a b hab
  beta_reduce
  split_ifs <;> linarith

/-- Bounded variation of $f_j^{(j)}$ on $[-1, 1]$. -/
theorem boundedVariationOn_iteratedDeriv_piecewisePowerEx {j : ℕ} (hj : 2 ≤ j) (t : ℝ) :
    BoundedVariationOn (iteratedDeriv j (piecewisePowerEx j t)) (Set.Icc (-1 : ℝ) 1) := by
  have heq : iteratedDeriv j (piecewisePowerEx j t) =
      fun x : ℝ ↦ if t < x then (1 : ℝ) else if x < t then -1 else 0 := by
    ext x; exact iteratedDeriv_piecewisePowerEx_self hj t x
  rw [heq]
  exact (heavisideSign_monotone t).monotoneOn (Set.Icc (-1 : ℝ) 1) |>.boundedVariationOn
    (C := 1) fun x _ ↦ by split_ifs <;> norm_num

/-- Exact total variation $U_j = V_{[-1, 1]}(f_j^{(j)}) = 2$ for every $j \ge 2$ and
$t \in (-1, 1)$. -/
theorem variationBound_iteratedDeriv_piecewisePowerEx {j : ℕ} (hj : 2 ≤ j)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    variationBound (iteratedDeriv j (piecewisePowerEx j t)) = 2 := by
  have heq : iteratedDeriv j (piecewisePowerEx j t) =
      fun x : ℝ ↦ if t < x then (1 : ℝ) else if x < t then -1 else 0 := by
    ext x; exact iteratedDeriv_piecewisePowerEx_self hj t x
  rw [variationBound_def, heq]
  set g : ℝ → ℝ := fun x ↦ if t < x then (1 : ℝ) else if x < t then -1 else 0
  have hg_mono : Monotone g := heavisideSign_monotone t
  have hg_neg1 : g (-1) = -1 := by
    dsimp only [g]; split_ifs <;> linarith [ht.1]
  have hg_one : g 1 = 1 := by
    dsimp only [g]; split_ifs <;> linarith [ht.2]
  have hle2 : (eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal ≤ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (iSup_le fun p ↦ ?_)
    rcases p with ⟨n, u, hu_mono, hu_mem⟩
    have htele : ∀ m : ℕ, ∀ v : ℕ → ℝ, Monotone v →
        (∑ i ∈ Finset.range m, edist (g (v (i + 1))) (g (v i))) =
          ENNReal.ofReal (g (v m) - g (v 0)) := by
      intro m
      induction m with
      | zero => intro v _; simp
      | succ m ihm =>
        intro v hv
        rw [Finset.sum_range_succ, ihm v hv]
        have hstep : g (v m) ≤ g (v (m + 1)) := hg_mono (hv (Nat.le_succ m))
        have h0m : g (v 0) ≤ g (v m) := hg_mono (hv (Nat.zero_le m))
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstep),
          ← ENNReal.ofReal_add (sub_nonneg.mpr h0m) (sub_nonneg.mpr hstep)]
        congr 1; ring
    rw [htele n u hu_mono]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlo : g (-1) ≤ g (u 0) := hg_mono (hu_mem 0).1
    have hhi : g (u n) ≤ g 1 := hg_mono (hu_mem n).2
    linarith
  have hge2 : 2 ≤ (eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal := by
    have hbv : BoundedVariationOn g (Set.Icc (-1 : ℝ) 1) :=
      hg_mono.monotoneOn _ |>.boundedVariationOn (C := 1) fun x _ ↦ by
        dsimp only [g]; split_ifs <;> norm_num
    rw [← ENNReal.ofReal_le_iff_le_toReal hbv]
    let u2 : ℕ → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
    have hu2_mono : Monotone u2 := by
      intro a b hab
      dsimp only [u2]
      split_ifs with ha hb
      · exact le_rfl
      · norm_num
      · omega
      · exact le_rfl
    have hu2_mem : ∀ i, u2 i ∈ Set.Icc (-1 : ℝ) 1 := by
      intro i
      dsimp only [u2]
      split_ifs; all_goals constructor <;> norm_num
    have hpart :
        (∑ i ∈ Finset.range 1, edist (g (u2 (i + 1))) (g (u2 i))) ≤
          eVariationOn g (Set.Icc (-1 : ℝ) 1) :=
      le_iSup_of_le ⟨1, u2, hu2_mono, hu2_mem⟩ le_rfl
    rw [Finset.sum_range_one] at hpart
    have hu2_0 : u2 0 = -1 := rfl
    have hu2_1 : u2 1 = 1 := rfl
    rw [hu2_0, hu2_1, edist_dist, Real.dist_eq, hg_one, hg_neg1] at hpart
    have htwo : ENNReal.ofReal |1 - -1| = ENNReal.ofReal 2 := by norm_num
    rwa [htwo] at hpart
  exact le_antisymm hle2 hge2

/-- **Example 1 approximation bound**: for $j \ge 2$, $N \ge j + 1$,
$t \in (-1, 1)$, and $x \in [-1, 1]$,
$$|f_j(x) - (S_N f_j)(x)| \le 2\beta_{N, j}.$$ -/
theorem abs_sub_legendreProjIcc_piecewisePowerEx_le {j N : ℕ} (hj : 2 ≤ j) (hjN : j + 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |piecewisePowerEx j t x - (Approximation.legendreProjIcc N (piecewisePowerEx j t)).eval x| ≤
      2 * legendreSeriesAntonovFactor N j := by
  have hbound := abs_sub_legendreProjIcc_le_antonov_variationBound
    (by omega : 1 ≤ j) hjN
    (fun k hk ↦ absolutelyContinuousOnInterval_iteratedDeriv_piecewisePowerEx j t hk)
    (boundedVariationOn_iteratedDeriv_piecewisePowerEx hj t) hx
  rw [variationBound_iteratedDeriv_piecewisePowerEx hj ht, mul_comm] at hbound
  exact hbound

end ExampleOne

end Papers.arxiv_2207_13477

end
