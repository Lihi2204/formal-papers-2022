module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Coefficient Matrices, Bivariate Generating Functions, and $5$-Adic Orders

Recurrence coefficients, infinite integer transition matrices $A = (\alpha_{i,j})_{i,j \ge 1}$ and
$B = (\beta_{i,j})_{i,j \ge 1}$, rational bivariate formal power series $N_\alpha / D$ and
$N_\beta / D$, recursive dissection vectors $\mathbf{x}_m = (x_{m,1}, x_{m,2}, \dots)$, and $5$-adic
valuation bounds for restricted overpartition smallest-parts congruences modulo powers of $5$.

## Main declarations

- **Matrices**: `chernHirschhornRecCoeff`, `tangAlpha`, `tangBeta`, `tangAlpha_of_six_le`,
  `tangBeta_of_six_le`, `tangAlpha_eq_zero_of_gt`, `tangBeta_eq_zero_of_gt`,
  `tangAlpha_one_of_two_le`, `tangBeta_one_of_two_le`, `tangAlpha_eq_zero_of_row_gt`,
  `tangBeta_eq_zero_of_row_gt`.
- **Generating functions**: `tangAlphaGenFun`, `tangBetaGenFun`, `tangNumAlpha`, `tangNumBeta`,
  `tangDenom`, `isUnit_tangDenom`, `tangAlphaGenFun_mul_tangDenom`,
  `tangAlphaGenFun_eq_tangNumAlpha_mul_inverse`, `tangBetaGenFun_mul_tangDenom`,
  `tangBetaGenFun_eq_tangNumBeta_mul_inverse`,
  `tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha`.
- **Dissection vectors & $5$-adic orders**: `tangCoeffVec`, `tangCoeffVec_eq_zero_of_gt`,
  `tangCoeffVec_two_mul`, `tangCoeffVec_two_mul_eq_finsum`, `tangCoeffVec_two_mul_add_one`,
  `tangCoeffVec_two_mul_add_one_eq_finsum`, `tangCoeffVec_two_values`,
  `tangCoeffVec_two_of_eighteen_le`, `padicValFive`, `ediv_eq_floor_rat`,
  `padicValFive_tangAlpha_row_one`–`padicValFive_tangAlpha_row_five`, `le_padicValFive_tangAlpha`,
  `le_padicValFive_tangBeta`, `le_padicValFive_tangCoeffVec_odd`,
  `le_padicValFive_tangCoeffVec_even`, `padicValFive_tangCoeffVec_odd_one`,
  `padicValFive_tangCoeffVec_even_one`, `five_pow_dvd_tangCoeffVec_odd`,
  `five_pow_dvd_tangCoeffVec_even`.

## Source correspondence

- `main.tex`, Sections 1–3 (, , ,
  , , , –
  , , –
  , , ):
  `chernHirschhornRecCoeff`, `tangAlpha`, `tangBeta`, `tangCoeffVec`, `tangCoeffVec_two_values`,
  `tangAlphaGenFun_eq_tangNumAlpha_mul_inverse`, `tangBetaGenFun_eq_tangNumBeta_mul_inverse`.
- `main.tex`, Section 4:
  `le_padicValFive_tangAlpha`, `le_padicValFive_tangBeta`,
  `padicValFive_tangAlpha_row_one`–`padicValFive_tangAlpha_row_five`,
  `le_padicValFive_tangCoeffVec_odd`, `le_padicValFive_tangCoeffVec_even`,
  `padicValFive_tangCoeffVec_odd_one`, `padicValFive_tangCoeffVec_even_one`.

## Formalization Notes

- `main.tex` (`arXiv:2201.01642v1`), line 390 writes $-C x^5$ in place of $-E x^5$ in
  $(1 - A x - B x^2 - C x^3 - D x^4 - C x^5) G$ (expanded with $-E$ on line 393); $-C x^5$ yields
  $x^6 y^2$-coefficient $84 \ne 0$ (`tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha`).
- `main.tex` (`arXiv:2201.01642v1`), line 432 writes $+ 3$ in place of $+ 4$ in
  $\lfloor (5(j-5)-(i-2)-1)/6 \rfloor + 3$; at $(i, j) = (6, 7)$ this gives $3 < 4$
  (`exists_ediv_six_gt_sub_five_sub_two_add_three`), while $+ 4 = \nu(160000)$ holds for all $i, j$
  (`padicValFive_chernHirschhornRecCoeff_two_five`, `ediv_six_le_sub_five_sub_two_add_four`).
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

/-! ### Chern–Hirschhorn recurrence coefficients and transition matrices -/

/-- The $5 \times 5$ integer recurrence coefficients $c_{r, k}$ ($1 \le r, k \le 5$, and $0$
outside $\{1, \dots, 5\}^2$) for the fifth-order modular recurrence under the $U$-operator. -/
def chernHirschhornRecCoeff : ℕ → ℕ → ℤ
  | 1, 1 => 205 | 1, 2 => 4300 | 1, 3 => 34000 | 1, 4 => 120000 | 1, 5 => 160000
  | 2, 1 => 215 | 2, 2 => 4475 | 2, 3 => 35000 | 2, 4 => 122000 | 2, 5 => 160000
  | 3, 1 => 85  | 3, 2 => 1750 | 3, 3 => 13525 | 3, 4 => 46500  | 3, 5 => 60000
  | 4, 1 => 15  | 4, 2 => 305  | 4, 3 => 2325  | 4, 4 => 7875   | 4, 5 => 10000
  | 5, 1 => 1   | 5, 2 => 20   | 5, 3 => 150   | 5, 4 => 500    | 5, 5 => 625
  | _, _ => 0

@[simp, grind =] theorem chernHirschhornRecCoeff_zero_left (k : ℕ) :
    chernHirschhornRecCoeff 0 k = 0 := rfl
@[simp, grind =] theorem chernHirschhornRecCoeff_zero_right (r : ℕ) :
    chernHirschhornRecCoeff r 0 = 0 := by rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl
theorem chernHirschhornRecCoeff_eq_zero_of_five_lt_left {r : ℕ} (hr : 5 < r) (k : ℕ) :
    chernHirschhornRecCoeff r k = 0 := by
  rcases r with _ | _ | _ | _ | _ | _ | r <;> first | omega | rfl
theorem chernHirschhornRecCoeff_eq_zero_of_five_lt_right (r : ℕ) {k : ℕ} (hk : 5 < k) :
    chernHirschhornRecCoeff r k = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> try omega
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

/-- The odd-to-even transition matrix $A = (\alpha_{i, j})_{i, j \ge 1}$ ($0$ when $i = 0$ or
$j = 0$), given by its five initial rows and the fifth-order Chern–Hirschhorn recurrence. -/
def tangAlpha : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, j => [0, -1].getD j 0
  | 2, j => [0, 1, 5].getD j 0
  | 3, j => [0, 1, 170, 4425, 48000, 262000, 720000, 800000].getD j 0
  | 4, j => [0, 0, 385, 43950, 1723425, 35042500, 431860000, 3465200000, 18636000000,
      67040000000, 155520000000, 211200000000, 128000000000].getD j 0
  | 5, j => [0, 0, 290, 121915, 12433000, 591679375, 16582130000, 306720700000, 3991780000000,
      37953252000000, 269282560000000, 1438912000000000, 5782272000000000, 17248640000000000,
      37120000000000000, 54579200000000000, 49152000000000000, 20480000000000000].getD j 0
  | i + 6, j => ∑ k ∈ Finset.Icc 1 5, if k < j then
      chernHirschhornRecCoeff 1 k * tangAlpha (i + 5) (j - k) +
        chernHirschhornRecCoeff 2 k * tangAlpha (i + 4) (j - k) +
        chernHirschhornRecCoeff 3 k * tangAlpha (i + 3) (j - k) +
        chernHirschhornRecCoeff 4 k * tangAlpha (i + 2) (j - k) +
        chernHirschhornRecCoeff 5 k * tangAlpha (i + 1) (j - k) else 0

/-- The even-to-odd transition matrix $B = (\beta_{i, j})_{i, j \ge 1}$ ($0$ when $i = 0$ or
$j = 0$), given by its five initial rows and the fifth-order Chern–Hirschhorn recurrence. -/
def tangBeta : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, j => [0, -1].getD j 0
  | 2, j => [0, 3, 115, 1220, 5200, 8000].getD j 0
  | 3, j => [0, 1, 626, 36185, 841800, 10558000, 79720000, 376000000, 1091200000,
      1792000000, 1280000000].getD j 0
  | 4, j => [0, 0, 821, 170110, 11019925, 360515500, 7171870000, 95190600000, 886763200000,
      5954432000000, 29100480000000, 102944000000000, 257536000000000, 433152000000000,
      440320000000000, 204800000000000].getD j 0
  | 5, j => [0, 0, 460, 322185, 49362850, 3387684625, 134585447500, 3514184550000,
      64876279000000, 886105520000000, 9218371600000000, 74395089600000000,
      470590086400000000, 2341722368000000000, 9141506560000000000, 27718604800000000000,
      64037888000000000000, 109035520000000000000, 129105920000000000000,
      95027200000000000000, 32768000000000000000].getD j 0
  | i + 6, j => ∑ k ∈ Finset.Icc 1 5, if k < j then
      chernHirschhornRecCoeff 1 k * tangBeta (i + 5) (j - k) +
        chernHirschhornRecCoeff 2 k * tangBeta (i + 4) (j - k) +
        chernHirschhornRecCoeff 3 k * tangBeta (i + 3) (j - k) +
        chernHirschhornRecCoeff 4 k * tangBeta (i + 2) (j - k) +
        chernHirschhornRecCoeff 5 k * tangBeta (i + 1) (j - k) else 0

private lemma list_getD_zero_of_le {l : List ℤ} {j : ℕ} (hj : l.length ≤ j) :
    l.getD j 0 = 0 := by simp [List.getD, hj]

@[simp, grind =] theorem tangAlpha_zero_left (j : ℕ) : tangAlpha 0 j = 0 := rfl
@[simp, grind =] theorem tangBeta_zero_left (j : ℕ) : tangBeta 0 j = 0 := rfl
@[simp, grind =] theorem tangAlpha_one_one : tangAlpha 1 1 = -1 := rfl
@[simp, grind =] theorem tangBeta_one_one : tangBeta 1 1 = -1 := rfl
@[simp, grind =] theorem tangAlpha_zero_right (i : ℕ) : tangAlpha i 0 = 0 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> rfl
@[simp, grind =] theorem tangBeta_zero_right (i : ℕ) : tangBeta i 0 = 0 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> rfl
theorem tangAlpha_one_apply (j : ℕ) : tangAlpha 1 j = [0, -1].getD j 0 := rfl
theorem tangAlpha_two_apply (j : ℕ) : tangAlpha 2 j = [0, 1, 5].getD j 0 := rfl
theorem tangAlpha_three_apply (j : ℕ) :
    tangAlpha 3 j = [0, 1, 170, 4425, 48000, 262000, 720000, 800000].getD j 0 := rfl
theorem tangAlpha_four_apply (j : ℕ) :
    tangAlpha 4 j = [0, 0, 385, 43950, 1723425, 35042500, 431860000, 3465200000,
      18636000000, 67040000000, 155520000000, 211200000000, 128000000000].getD j 0 := rfl
theorem tangAlpha_five_apply (j : ℕ) :
    tangAlpha 5 j = [0, 0, 290, 121915, 12433000, 591679375, 16582130000, 306720700000,
      3991780000000, 37953252000000, 269282560000000, 1438912000000000, 5782272000000000,
      17248640000000000, 37120000000000000, 54579200000000000, 49152000000000000,
      20480000000000000].getD j 0 := rfl
theorem tangBeta_one_apply (j : ℕ) : tangBeta 1 j = [0, -1].getD j 0 := rfl
theorem tangBeta_two_apply (j : ℕ) :
    tangBeta 2 j = [0, 3, 115, 1220, 5200, 8000].getD j 0 := rfl
theorem tangBeta_three_apply (j : ℕ) :
    tangBeta 3 j = [0, 1, 626, 36185, 841800, 10558000, 79720000, 376000000,
      1091200000, 1792000000, 1280000000].getD j 0 := rfl
theorem tangBeta_four_apply (j : ℕ) :
    tangBeta 4 j = [0, 0, 821, 170110, 11019925, 360515500, 7171870000, 95190600000,
      886763200000, 5954432000000, 29100480000000, 102944000000000, 257536000000000,
      433152000000000, 440320000000000, 204800000000000].getD j 0 := rfl
theorem tangBeta_five_apply (j : ℕ) :
    tangBeta 5 j = [0, 0, 460, 322185, 49362850, 3387684625, 134585447500,
      3514184550000, 64876279000000, 886105520000000, 9218371600000000, 74395089600000000,
      470590086400000000, 2341722368000000000, 9141506560000000000, 27718604800000000000,
      64037888000000000000, 109035520000000000000, 129105920000000000000,
      95027200000000000000, 32768000000000000000].getD j 0 := rfl

private lemma sum_Icc_one_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 5, f r = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]; simp [add_assoc]

/-- For $i \ge 6$, $\alpha_{i, j}$ satisfies the double-sum Chern–Hirschhorn recurrence. -/
theorem tangAlpha_of_six_le {i : ℕ} (hi : 6 ≤ i) (j : ℕ) :
    tangAlpha i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * tangAlpha (i - r) (j - k) else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 6 d, tangAlpha, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_Icc_one_five]; split_ifs <;> simp [Nat.add_sub_assoc]
/-- For $i \ge 6$, $\beta_{i, j}$ satisfies the double-sum Chern–Hirschhorn recurrence. -/
theorem tangBeta_of_six_le {i : ℕ} (hi : 6 ≤ i) (j : ℕ) :
    tangBeta i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * tangBeta (i - r) (j - k) else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 6 d, tangBeta, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_Icc_one_five]; split_ifs <;> simp [Nat.add_sub_assoc]
/-- In the first row of $A$, $\alpha_{1, j} = 0$ for all $j \ge 2$. -/
theorem tangAlpha_one_of_two_le {j : ℕ} (hj : 2 ≤ j) : tangAlpha 1 j = 0 :=
  list_getD_zero_of_le (by simp; omega)
/-- In the first row of $B$, $\beta_{1, j} = 0$ for all $j \ge 2$. -/
theorem tangBeta_one_of_two_le {j : ℕ} (hj : 2 ≤ j) : tangBeta 1 j = 0 :=
  list_getD_zero_of_le (by simp; omega)

private lemma eq_zero_of_gt_rec (M : ℕ → ℕ → ℤ) (hbase : ∀ i ≤ 5, ∀ j, 5 * i < j → M i j = 0)
    (hrec : ∀ {i : ℕ}, 6 ≤ i → ∀ j, M i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * M (i - r) (j - k) else 0)
    (i j : ℕ) (h : 5 * i < j) : M i j = 0 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    by_cases hi5 : i ≤ 5
    · exact hbase i hi5 j h
    · rw [hrec (by omega) j]; refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hr hk; split_ifs with hkj
      · rw [ih (i - r) (by omega) (j - k) (by omega), mul_zero]
      · rfl
/-- Every row $i$ of $A = (\alpha_{i, j})$ vanishes strictly beyond column $5 i$. -/
theorem tangAlpha_eq_zero_of_gt {i j : ℕ} (h : 5 * i < j) : tangAlpha i j = 0 := by
  refine eq_zero_of_gt_rec tangAlpha (fun r _ _ _ ↦ ?_) tangAlpha_of_six_le i j h
  rcases r with _ | _ | _ | _ | _ | _ | r <;>
    first | rfl | omega | exact list_getD_zero_of_le (by simp; omega)
/-- Every row $i$ of $B = (\beta_{i, j})$ vanishes strictly beyond column $5 i$. -/
theorem tangBeta_eq_zero_of_gt {i j : ℕ} (h : 5 * i < j) : tangBeta i j = 0 := by
  refine eq_zero_of_gt_rec tangBeta (fun r _ _ _ ↦ ?_) tangBeta_of_six_le i j h
  rcases r with _ | _ | _ | _ | _ | _ | r <;>
    first | rfl | omega | exact list_getD_zero_of_le (by simp; omega)

private lemma eq_zero_of_row_gt_rec (M : ℕ → ℕ → ℤ) (h0r : ∀ i, M i 0 = 0)
    (h41 : M 4 1 = 0) (h51 : M 5 1 = 0)
    (hrec : ∀ {i : ℕ}, 6 ≤ i → ∀ j, M i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * M (i - r) (j - k) else 0)
    (i j : ℕ) (h : 5 * j < i + 2) : M i j = 0 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases j with _ | j
    · exact h0r i
    · by_cases hi5 : i ≤ 5
      · obtain rfl : j = 0 := by omega
        rcases (by omega : i = 4 ∨ i = 5) with rfl | rfl <;> assumption
      · rw [hrec (by omega) (j + 1)]
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hr hk; split_ifs with hkj
        · rw [ih (i - r) (by omega) (j + 1 - k) (by omega), mul_zero]
        · rfl
/-- Every column $j$ of $A = (\alpha_{i, j})$ vanishes whenever $5 j < i + 2$. -/
theorem tangAlpha_eq_zero_of_row_gt {i j : ℕ} (h : 5 * j < i + 2) : tangAlpha i j = 0 :=
  eq_zero_of_row_gt_rec tangAlpha tangAlpha_zero_right rfl rfl tangAlpha_of_six_le i j h
/-- Every column $j$ of $B = (\beta_{i, j})$ vanishes whenever $5 j < i + 2$. -/
theorem tangBeta_eq_zero_of_row_gt {i j : ℕ} (h : 5 * j < i + 2) : tangBeta i j = 0 :=
  eq_zero_of_row_gt_rec tangBeta tangBeta_zero_right rfl rfl tangBeta_of_six_le i j h

open MvPowerSeries

/-! ### Bivariate generating functions $N_\alpha / D$ and $N_\beta / D$ -/

/-- The bivariate formal power series $\sum_{i, j \ge 1} \alpha_{i, j} x^i y^j$. -/
def tangAlphaGenFun : MvPowerSeries (Fin 2) ℤ := fun d ↦ tangAlpha (d 0) (d 1)
theorem tangAlphaGenFun_def :
    tangAlphaGenFun = fun d : Fin 2 →₀ ℕ ↦ tangAlpha (d 0) (d 1) := rfl
@[simp, grind =] theorem coeff_tangAlphaGenFun (d : Fin 2 →₀ ℕ) :
    coeff d tangAlphaGenFun = tangAlpha (d 0) (d 1) := rfl
@[grind =] theorem coeff_tangAlphaGenFun_single (i j : ℕ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j) tangAlphaGenFun = tangAlpha i j := by simp

/-- The bivariate formal power series $\sum_{i, j \ge 1} \beta_{i, j} x^i y^j$. -/
def tangBetaGenFun : MvPowerSeries (Fin 2) ℤ := fun d ↦ tangBeta (d 0) (d 1)
theorem tangBetaGenFun_def : tangBetaGenFun = fun d : Fin 2 →₀ ℕ ↦ tangBeta (d 0) (d 1) := rfl
@[simp, grind =] theorem coeff_tangBetaGenFun (d : Fin 2 →₀ ℕ) :
    coeff d tangBetaGenFun = tangBeta (d 0) (d 1) := rfl
@[grind =] theorem coeff_tangBetaGenFun_single (i j : ℕ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j) tangBetaGenFun = tangBeta i j := by simp

/-- Numerator $N_\alpha(x, y) \in \mathbb{Z}[[x, y]]$ of $\sum \alpha_{i, j} x^i y^j$. -/
noncomputable def tangNumAlpha : MvPowerSeries (Fin 2) ℤ :=
  let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
  -y * x + (y + 210 * y ^ 2 + 4300 * y ^ 3 + 34000 * y ^ 4 + 120000 * y ^ 5 + 160000 * y ^ 6) *
      x ^ 2 + (y + 180 * y ^ 2 + 3575 * y ^ 3 + 27500 * y ^ 4 + 94000 * y ^ 5 + 120000 * y ^ 6) *
      x ^ 3 + (50 * y ^ 2 + 1000 * y ^ 3 + 7450 * y ^ 4 + 24500 * y ^ 5 + 30000 * y ^ 6) * x ^ 4 +
    (5 * y ^ 2 + 95 * y ^ 3 + 675 * y ^ 4 + 2125 * y ^ 5 + 2500 * y ^ 6) * x ^ 5
theorem tangNumAlpha_def : tangNumAlpha =
    (let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
    -y * x + (y + 210 * y ^ 2 + 4300 * y ^ 3 + 34000 * y ^ 4 + 120000 * y ^ 5 + 160000 * y ^ 6) *
      x ^ 2 + (y + 180 * y ^ 2 + 3575 * y ^ 3 + 27500 * y ^ 4 + 94000 * y ^ 5 + 120000 * y ^ 6) *
      x ^ 3 + (50 * y ^ 2 + 1000 * y ^ 3 + 7450 * y ^ 4 + 24500 * y ^ 5 + 30000 * y ^ 6) * x ^ 4 +
      (5 * y ^ 2 + 95 * y ^ 3 + 675 * y ^ 4 + 2125 * y ^ 5 + 2500 * y ^ 6) * x ^ 5) := rfl

/-- Numerator $N_\beta(x, y) \in \mathbb{Z}[[x, y]]$ of $\sum \beta_{i, j} x^i y^j$. -/
noncomputable def tangNumBeta : MvPowerSeries (Fin 2) ℤ :=
  let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
  -y * x + (3 * y + 320 * y ^ 2 + 5520 * y ^ 3 + 39200 * y ^ 4 + 128000 * y ^ 5 +
      160000 * y ^ 6) * x ^ 2 + (y + 226 * y ^ 2 + 4185 * y ^ 3 + 30200 * y ^ 4 + 98000 * y ^ 5 +
      120000 * y ^ 6) * x ^ 3 + (56 * y ^ 2 + 1080 * y ^ 3 + 7800 * y ^ 4 + 25000 * y ^ 5 +
      30000 * y ^ 6) * x ^ 4 + (5 * y ^ 2 + 95 * y ^ 3 + 675 * y ^ 4 + 2125 * y ^ 5 +
      2500 * y ^ 6) * x ^ 5
theorem tangNumBeta_def : tangNumBeta =
    (let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
    -y * x + (3 * y + 320 * y ^ 2 + 5520 * y ^ 3 + 39200 * y ^ 4 + 128000 * y ^ 5 +
      160000 * y ^ 6) * x ^ 2 + (y + 226 * y ^ 2 + 4185 * y ^ 3 + 30200 * y ^ 4 + 98000 * y ^ 5 +
      120000 * y ^ 6) * x ^ 3 + (56 * y ^ 2 + 1080 * y ^ 3 + 7800 * y ^ 4 + 25000 * y ^ 5 +
      30000 * y ^ 6) * x ^ 4 + (5 * y ^ 2 + 95 * y ^ 3 + 675 * y ^ 4 + 2125 * y ^ 5 +
      2500 * y ^ 6) * x ^ 5) := rfl

/-- Common denominator $D(x, y) \in \mathbb{Z}[[x, y]]$ of $N_\alpha / D$ and $N_\beta / D$. -/
noncomputable def tangDenom : MvPowerSeries (Fin 2) ℤ :=
  let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
  1 - (205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5) * x -
    (215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5) * x ^ 2 -
    (85 * y + 1750 * y ^ 2 + 13525 * y ^ 3 + 46500 * y ^ 4 + 60000 * y ^ 5) * x ^ 3 -
    (15 * y + 305 * y ^ 2 + 2325 * y ^ 3 + 7875 * y ^ 4 + 10000 * y ^ 5) * x ^ 4 -
    (y + 20 * y ^ 2 + 150 * y ^ 3 + 500 * y ^ 4 + 625 * y ^ 5) * x ^ 5
theorem tangDenom_def : tangDenom =
    (let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1;
    1 - (205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5) * x -
      (215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5) * x ^ 2 -
      (85 * y + 1750 * y ^ 2 + 13525 * y ^ 3 + 46500 * y ^ 4 + 60000 * y ^ 5) * x ^ 3 -
      (15 * y + 305 * y ^ 2 + 2325 * y ^ 3 + 7875 * y ^ 4 + 10000 * y ^ 5) * x ^ 4 -
      (y + 20 * y ^ 2 + 150 * y ^ 3 + 500 * y ^ 4 + 625 * y ^ 5) * x ^ 5) := rfl
@[simp, grind =] theorem constantCoeff_tangDenom : constantCoeff tangDenom = 1 := by
  simp [tangDenom]

/-- The denominator series $D(x, y)$ has constant term $1$ and is a unit in $\mathbb{Z}[[x, y]]$. -/
theorem isUnit_tangDenom : IsUnit tangDenom := by
  rw [isUnit_iff_constantCoeff, constantCoeff_tangDenom]; exact isUnit_one

private lemma monomial_single_add_single (r k : ℕ) (c : ℤ) :
    monomial (Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) k) c =
      (c : MvPowerSeries (Fin 2) ℤ) * X 1 ^ k * X 0 ^ r := by
  have hc : (c : MvPowerSeries (Fin 2) ℤ) = monomial 0 c := by
    rw [← map_intCast (C (σ := Fin 2) (R := ℤ)), ← monomial_zero_eq_C_apply]; simp
  rw [hc, X_pow_eq, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial]; simp [add_comm]
private lemma sum_Icc_one_six_ps (f : ℕ → MvPowerSeries (Fin 2) ℤ) :
    ∑ k ∈ Finset.Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]; simp [add_assoc]

private lemma tangDenom_eq_one_sub_sum :
    tangDenom = 1 - ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      monomial (Finsupp.single 0 r + Finsupp.single 1 k) (chernHirschhornRecCoeff r k) := by
  simp_rw [monomial_single_add_single, sum_Icc_one_five]
  simp only [chernHirschhornRecCoeff, Int.cast_ofNat, Int.cast_one, pow_one, tangDenom]; ring

private lemma finTwo_le_iff (r k : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) k ≤ d ↔ r ≤ d 0 ∧ k ≤ d 1 := by
  rw [Finsupp.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ s ↦ by fin_cases s <;> simpa⟩

private lemma finTwo_eq_single_add_single (d : Fin 2 →₀ ℕ) (r k : ℕ) :
    d = Finsupp.single 0 r + Finsupp.single 1 k ↔ d 0 = r ∧ d 1 = k :=
  ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ by ext s; fin_cases s <;> simp [h0, h1]⟩

private lemma coeff_genFun_mul_tangDenom (G : MvPowerSeries (Fin 2) ℤ) (M : ℕ → ℕ → ℤ)
    (hG : ∀ m, coeff m G = M (m 0) (m 1)) (h0l : ∀ j, M 0 j = 0) (h0r : ∀ i, M i 0 = 0)
    (d : Fin 2 →₀ ℕ) :
    coeff d (G * tangDenom) = M (d 0) (d 1) - ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if r < d 0 ∧ k < d 1 then chernHirschhornRecCoeff r k * M (d 0 - r) (d 1 - k) else 0 := by
  rw [tangDenom_eq_one_sub_sum, mul_sub, mul_one, map_sub, hG d, Finset.mul_sum, map_sum]
  simp_rw [Finset.mul_sum, map_sum, coeff_mul_monomial, finTwo_le_iff]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hle : r ≤ d 0 ∧ k ≤ d 1
  · rw [ite_eq_left hle, hG]
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, Fin.isValue,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    by_cases hlt : r < d 0 ∧ k < d 1
    · rw [ite_eq_left hlt, mul_comm]
    · rw [ite_eq_right hlt]; rcases eq_or_lt_of_le hle.1 with rfl | _
      · simp [h0l]
      · obtain rfl : k = d 1 := by omega
        simp [h0r]
  · rw [ite_eq_right hle, ite_eq_right (by omega)]

private def tangNumAlphaCoeff : ℕ → ℕ → ℤ
  | 1, 1 => -1
  | 2, 1 => 1 | 2, 2 => 210 | 2, 3 => 4300 | 2, 4 => 34000 | 2, 5 => 120000 | 2, 6 => 160000
  | 3, 1 => 1 | 3, 2 => 180 | 3, 3 => 3575 | 3, 4 => 27500 | 3, 5 => 94000  | 3, 6 => 120000
  | 4, 2 => 50 | 4, 3 => 1000 | 4, 4 => 7450 | 4, 5 => 24500 | 4, 6 => 30000
  | 5, 2 => 5  | 5, 3 => 95   | 5, 4 => 675  | 5, 5 => 2125  | 5, 6 => 2500
  | _, _ => 0

private def tangNumBetaCoeff : ℕ → ℕ → ℤ
  | 1, 1 => -1
  | 2, 1 => 3 | 2, 2 => 320 | 2, 3 => 5520 | 2, 4 => 39200 | 2, 5 => 128000 | 2, 6 => 160000
  | 3, 1 => 1 | 3, 2 => 226 | 3, 3 => 4185 | 3, 4 => 30200 | 3, 5 => 98000  | 3, 6 => 120000
  | 4, 2 => 56 | 4, 3 => 1080 | 4, 4 => 7800 | 4, 5 => 25000 | 4, 6 => 30000
  | 5, 2 => 5  | 5, 3 => 95   | 5, 4 => 675  | 5, 5 => 2125  | 5, 6 => 2500
  | _, _ => 0

private lemma coeff_num_of_eq_sum (P : MvPowerSeries (Fin 2) ℤ) (N : ℕ → ℕ → ℤ)
    (hP : P = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 6,
      monomial (Finsupp.single 0 r + Finsupp.single 1 k) (N r k))
    (d : Fin 2 →₀ ℕ) :
    coeff d P = if d 0 ∈ Finset.Icc 1 5 ∧ d 1 ∈ Finset.Icc 1 6 then N (d 0) (d 1) else 0 := by
  classical
  rw [hP, map_sum]; simp_rw [map_sum, coeff_monomial, finTwo_eq_single_add_single]
  by_cases hmem : d 0 ∈ Finset.Icc 1 5 ∧ d 1 ∈ Finset.Icc 1 6
  · rw [ite_eq_left hmem, Finset.sum_eq_single (d 0), Finset.sum_eq_single (d 1)]
    · simp
    · exact fun k _ hne ↦ ite_eq_right fun h : d 0 = d 0 ∧ d 1 = k ↦ hne h.2.symm
    · exact fun hk ↦ absurd hmem.2 hk
    · exact fun r _ hne ↦
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : d 0 = r ∧ d 1 = k ↦ hne h.1.symm
    · exact fun hr ↦ absurd hmem.1 hr
  · rw [ite_eq_right hmem]
    exact Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun k hk ↦
      ite_eq_right fun h : d 0 = r ∧ d 1 = k ↦ hmem ⟨h.1 ▸ hr, h.2 ▸ hk⟩

private lemma genFun_mul_tangDenom_eq (G P : MvPowerSeries (Fin 2) ℤ) (M N : ℕ → ℕ → ℤ)
    (hG : ∀ m, coeff m G = M (m 0) (m 1)) (h0l : ∀ j, M 0 j = 0) (h0r : ∀ i, M i 0 = 0)
    (hgt : ∀ {i j}, 5 * i < j → M i j = 0)
    (hrec : ∀ {i}, 6 ≤ i → ∀ j, M i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * M (i - r) (j - k) else 0)
    (hP : P = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 6,
      monomial (Finsupp.single 0 r + Finsupp.single 1 k) (N r k))
    (hgrid : ∀ i ∈ Finset.Icc (1 : ℕ) 5, ∀ j ∈ Finset.Icc (1 : ℕ) 25,
      M i j - ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
        (if r < i ∧ k < j then chernHirschhornRecCoeff r k * M (i - r) (j - k) else 0) =
          if i ∈ Finset.Icc 1 5 ∧ j ∈ Finset.Icc 1 6 then N i j else 0) :
    G * tangDenom = P := by
  ext d; rw [coeff_genFun_mul_tangDenom G M hG h0l h0r, coeff_num_of_eq_sum P N hP]
  set i := d 0; set j := d 1
  by_cases hi0 : i = 0
  · simp [hi0, h0l]
  · by_cases hj0 : j = 0
    · simp [hj0, h0r]
    · by_cases hi6 : 6 ≤ i
      · rw [ite_eq_right (by simp; omega), hrec hi6 j, sub_eq_zero]
        refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hrlt : r < i := by rw [Finset.mem_Icc] at hr; omega
        simp [hrlt]
      · by_cases hj26 : 26 ≤ j
        · rw [hgt (by omega), ite_eq_right (by simp; omega), zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hr hk; split_ifs with hlt
          · rw [hgt (by omega), mul_zero]
          · rfl
        · exact hgrid i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma tangNumAlpha_eq_sum :
    tangNumAlpha = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 6,
      monomial (Finsupp.single 0 r + Finsupp.single 1 k) (tangNumAlphaCoeff r k) := by
  simp_rw [monomial_single_add_single, sum_Icc_one_five, sum_Icc_one_six_ps]
  simp only [tangNumAlphaCoeff, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
    pow_one, tangNumAlpha]; ring

/-- Polynomial identity $\bigl(\sum_{i, j \ge 1} \alpha_{i, j} x^i y^j\bigr) D = N_\alpha$. -/
theorem tangAlphaGenFun_mul_tangDenom : tangAlphaGenFun * tangDenom = tangNumAlpha :=
  genFun_mul_tangDenom_eq tangAlphaGenFun tangNumAlpha tangAlpha tangNumAlphaCoeff
    coeff_tangAlphaGenFun tangAlpha_zero_left tangAlpha_zero_right
    tangAlpha_eq_zero_of_gt tangAlpha_of_six_le tangNumAlpha_eq_sum (by decide)
/-- Rational generating function $\sum_{i, j \ge 1} \alpha_{i, j} x^i y^j = N_\alpha D^{-1}$. -/
theorem tangAlphaGenFun_eq_tangNumAlpha_mul_inverse :
    tangAlphaGenFun = tangNumAlpha * Ring.inverse tangDenom :=
  (Ring.eq_mul_inverse_iff_mul_eq _ _ _ isUnit_tangDenom).mpr tangAlphaGenFun_mul_tangDenom
/-- Polynomial identity $\bigl(\sum_{i, j \ge 1} \beta_{i, j} x^i y^j\bigr) D = N_\beta$. -/
theorem tangBetaGenFun_mul_tangDenom : tangBetaGenFun * tangDenom = tangNumBeta := by
  refine genFun_mul_tangDenom_eq tangBetaGenFun tangNumBeta tangBeta tangNumBetaCoeff
    coeff_tangBetaGenFun tangBeta_zero_left tangBeta_zero_right
    tangBeta_eq_zero_of_gt tangBeta_of_six_le ?_ (by decide)
  simp_rw [monomial_single_add_single, sum_Icc_one_five, sum_Icc_one_six_ps]
  simp only [tangNumBetaCoeff, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat,
    pow_one, tangNumBeta]; ring
/-- Rational generating function $\sum_{i, j \ge 1} \beta_{i, j} x^i y^j = N_\beta D^{-1}$. -/
theorem tangBetaGenFun_eq_tangNumBeta_mul_inverse :
    tangBetaGenFun = tangNumBeta * Ring.inverse tangDenom :=
  (Ring.eq_mul_inverse_iff_mul_eq _ _ _ isUnit_tangDenom).mpr tangBetaGenFun_mul_tangDenom

/-- Replacing $-E(y) x^5$ by $-C(y) x^5$ in $D(x, y)$ yields $x^6 y^2$-coefficient $84 \ne 0$ and
therefore fails the numerator identity against $\sum_{i, j \ge 1} \alpha_{i, j} x^i y^j$. -/
theorem tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha :
    let x : MvPowerSeries (Fin 2) ℤ := X 0; let y : MvPowerSeries (Fin 2) ℤ := X 1
    let A := 205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5
    let B := 215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5
    let C := 85 * y + 1750 * y ^ 2 + 13525 * y ^ 3 + 46500 * y ^ 4 + 60000 * y ^ 5
    let D := 15 * y + 305 * y ^ 2 + 2325 * y ^ 3 + 7875 * y ^ 4 + 10000 * y ^ 5
    coeff (Finsupp.single 0 6 + Finsupp.single 1 2)
        ((1 - A * x - B * x ^ 2 - C * x ^ 3 - D * x ^ 4 - C * x ^ 5) * tangAlphaGenFun) = 84 ∧
      (1 - A * x - B * x ^ 2 - C * x ^ 3 - D * x ^ 4 - C * x ^ 5) * tangAlphaGenFun ≠
        tangNumAlpha := by
  intro x y A B C D
  set E : MvPowerSeries (Fin 2) ℤ := y + 20 * y ^ 2 + 150 * y ^ 3 + 500 * y ^ 4 + 625 * y ^ 5
  have hdiff : 1 - A * x - B * x ^ 2 - C * x ^ 3 - D * x ^ 4 - C * x ^ 5 =
      tangDenom + (E - C) * x ^ 5 := by simp only [tangDenom, x, y, A, B, C, D, E]; ring
  have hEC : (E - C) * x ^ 5 = monomial (Finsupp.single 0 5 + Finsupp.single 1 1) (-84) +
      monomial (Finsupp.single 0 5 + Finsupp.single 1 2) (-1730) +
      monomial (Finsupp.single 0 5 + Finsupp.single 1 3) (-13375) +
      monomial (Finsupp.single 0 5 + Finsupp.single 1 4) (-46000) +
      monomial (Finsupp.single 0 5 + Finsupp.single 1 5) (-59375) := by
    simp_rw [monomial_single_add_single]
    simp only [x, y, C, E, Int.cast_neg, Int.cast_ofNat, pow_one]; ring
  have hnum0 : coeff (Finsupp.single 0 6 + Finsupp.single 1 2) tangNumAlpha = 0 := by
    rw [coeff_num_of_eq_sum tangNumAlpha tangNumAlphaCoeff tangNumAlpha_eq_sum]; simp
  have h84 : coeff (Finsupp.single 0 6 + Finsupp.single 1 2)
      ((1 - A * x - B * x ^ 2 - C * x ^ 3 - D * x ^ 4 - C * x ^ 5) * tangAlphaGenFun) = 84 := by
    rw [hdiff, add_mul, mul_comm tangDenom, tangAlphaGenFun_mul_tangDenom, hEC, map_add, hnum0,
      zero_add]
    simp only [add_mul, map_add, coeff_monomial_mul, finTwo_le_iff, Finsupp.add_apply,
      Finsupp.single_eq_same, Fin.isValue, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    have h1 : Finsupp.single (0 : Fin 2) 6 + Finsupp.single 1 2 -
        (Finsupp.single 0 5 + Finsupp.single 1 1) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext s; fin_cases s <;> simp
    have h2 : Finsupp.single (0 : Fin 2) 6 + Finsupp.single 1 2 -
        (Finsupp.single 0 5 + Finsupp.single 1 2) = Finsupp.single 0 1 + Finsupp.single 1 0 := by
      ext s; fin_cases s <;> simp
    simp [h1, h2]
  refine ⟨h84, fun h ↦ ?_⟩
  have hc := congrArg (coeff (Finsupp.single 0 6 + Finsupp.single 1 2)) h; omega

/-! ### Dissection coefficient vectors $\mathbf{x}_m = (x_{m, 1}, x_{m, 2}, \dots)$ -/

/-- The recursive coefficient vectors $\mathbf{x}_m = (x_{m, 1}, x_{m, 2}, \dots)$ ($0$ when
$m = 0$ or $i = 0$), initialized by $\mathbf{x}_1 = (18, 720, 7625, 32500, 50000, 0, \dots)$ and
updated via $\mathbf{x}_{2m} = \mathbf{x}_{2m-1} A$ and $\mathbf{x}_{2m+1} = \mathbf{x}_{2m} B$. -/
def tangCoeffVec : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, j => [0, 18, 720, 7625, 32500, 50000].getD j 0
  | m + 2, j => ∑ i ∈ Finset.Icc 1 (5 ^ (m + 1)),
      tangCoeffVec (m + 1) i * if (m + 2) % 2 = 0 then tangAlpha i j else tangBeta i j

@[simp, grind =] theorem tangCoeffVec_zero_left (i : ℕ) : tangCoeffVec 0 i = 0 := rfl
@[simp, grind =] theorem tangCoeffVec_one_one : tangCoeffVec 1 1 = 18 := rfl
@[simp, grind =] theorem tangCoeffVec_zero_right (m : ℕ) : tangCoeffVec m 0 = 0 := by
  rcases m with _ | _ | m <;> simp [tangCoeffVec]
/-- Explicit values of $\mathbf{x}_1$ on indices $1, \dots, 5$. -/
theorem tangCoeffVec_one_values :
    (List.range' 1 5).map (tangCoeffVec 1) = [18, 720, 7625, 32500, 50000] := rfl
/-- The initial dissection vector $\mathbf{x}_1$ vanishes for all indices $i \ge 6$. -/
theorem tangCoeffVec_one_of_six_le {i : ℕ} (hi : 6 ≤ i) : tangCoeffVec 1 i = 0 :=
  list_getD_zero_of_le (by simp; omega)
/-- For every $m \ge 0$, $\mathbf{x}_m$ vanishes strictly beyond index $5^m$. -/
theorem tangCoeffVec_eq_zero_of_gt {m i : ℕ} (h : 5 ^ m < i) : tangCoeffVec m i = 0 := by
  rcases m with _ | _ | m
  · rfl
  · exact tangCoeffVec_one_of_six_le (by omega)
  · simp only [tangCoeffVec]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : 5 * 5 ^ (m + 1) = 5 ^ (m + 2) := by ring
    have hklt : 5 * k < i := by omega
    split_ifs <;> [rw [tangAlpha_eq_zero_of_gt hklt, mul_zero];
      rw [tangBeta_eq_zero_of_gt hklt, mul_zero]]

private lemma sum_tangCoeffVec_eq_finsum (m : ℕ) (M : ℕ → ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 (5 ^ m), tangCoeffVec m i * M i j =
      ∑ᶠ i : ℕ, tangCoeffVec m i * M i j := by
  symm; refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Function.mem_support] at hi; rw [Finset.mem_coe, Finset.mem_Icc]; refine ⟨?_, ?_⟩
  · by_contra h0; obtain rfl : i = 0 := by omega
    exact hi (by simp)
  · by_contra hgt; exact hi (by rw [tangCoeffVec_eq_zero_of_gt (by omega), zero_mul])
/-- Even-index recurrence $\mathbf{x}_{2m} = \mathbf{x}_{2m-1} A$ over $\{1, \dots, 5^{2m-1}\}$. -/
theorem tangCoeffVec_two_mul {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    tangCoeffVec (2 * m) j =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m - 1)), tangCoeffVec (2 * m - 1) i * tangAlpha i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 * (1 + d) - 1 = 2 * d + 1 by omega, show 2 * (1 + d) = 2 * d + 2 by omega,
    tangCoeffVec]; simp [show (2 * d + 2) % 2 = 0 by omega]
/-- Even-index recurrence $x_{2m, j} = \sum_{i \ge 0} x_{2m-1, i} \alpha_{i, j}$ via `finsum`. -/
theorem tangCoeffVec_two_mul_eq_finsum {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    tangCoeffVec (2 * m) j = ∑ᶠ i : ℕ, tangCoeffVec (2 * m - 1) i * tangAlpha i j :=
  (tangCoeffVec_two_mul hm j).trans (sum_tangCoeffVec_eq_finsum (2 * m - 1) tangAlpha j)
/-- Odd-index recurrence $\mathbf{x}_{2m+1} = \mathbf{x}_{2m} B$ over $\{1, \dots, 5^{2m}\}$. -/
theorem tangCoeffVec_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    tangCoeffVec (2 * m + 1) j =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m)), tangCoeffVec (2 * m) i * tangBeta i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 * (1 + d) + 1 = (2 * d + 1) + 2 by omega, tangCoeffVec,
    ← show 2 * (1 + d) = (2 * d + 1) + 1 by omega]; simp
/-- Odd-index recurrence $x_{2m+1, j} = \sum_{i \ge 0} x_{2m, i} \beta_{i, j}$ via `finsum`. -/
theorem tangCoeffVec_two_mul_add_one_eq_finsum {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    tangCoeffVec (2 * m + 1) j = ∑ᶠ i : ℕ, tangCoeffVec (2 * m) i * tangBeta i j :=
  (tangCoeffVec_two_mul_add_one hm j).trans (sum_tangCoeffVec_eq_finsum (2 * m) tangBeta j)
@[simp, grind =] theorem tangCoeffVec_two_one : tangCoeffVec 2 1 = 8327 := by decide
/-- Exact evaluation of all $17$ nonzero entries of $\mathbf{x}_2 = \mathbf{x}_1 A$. -/
theorem tangCoeffVec_two_values :
    (List.range' 1 17).map (tangCoeffVec 2) =
      [8327, 28312350, 7557865625, 6780273125 * 10 ^ 2, 3072484775 * 10 ^ 4,
        84314744 * 10 ^ 7, 154486601 * 10 ^ 8, 20019467 * 10 ^ 10, 18998414 * 10 ^ 11,
        134691824 * 10 ^ 11, 71952464 * 10 ^ 12, 28911776 * 10 ^ 13, 862432 * 10 ^ 15,
        1856 * 10 ^ 18, 272896 * 10 ^ 16, 24576 * 10 ^ 17, 1024 * 10 ^ 18] := by decide
/-- All entries of $\mathbf{x}_2$ vanish from index $j = 18$ onward. -/
theorem tangCoeffVec_two_of_eighteen_le {j : ℕ} (hj : 18 ≤ j) : tangCoeffVec 2 j = 0 := by
  change tangCoeffVec (2 * 1) j = 0; rw [tangCoeffVec_two_mul le_rfl, pow_one]
  refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  have ha : tangAlpha i j = 0 := by
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      first | omega | exact list_getD_zero_of_le (by simp; omega)
  rw [ha, mul_zero]

/-! ### The $5$-adic order $\nu(n)$ and arithmetic properties -/

/-- The $5$-adic valuation $\nu(n) \in \mathbb{Z} \cup \{\infty\}$ with $\nu(0) = \infty$. -/
noncomputable def padicValFive (n : ℤ) : WithTop ℤ := if n = 0 then ⊤ else (padicValInt 5 n : ℤ)

theorem padicValFive_def (n : ℤ) :
    padicValFive n = if n = 0 then (⊤ : WithTop ℤ) else (padicValInt 5 n : ℤ) := rfl
@[simp, grind =] theorem padicValFive_zero : padicValFive 0 = ⊤ := rfl
@[simp, grind =] theorem padicValFive_one : padicValFive 1 = 0 := by simp [padicValFive]
theorem padicValFive_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    padicValFive n = (padicValInt 5 n : ℤ) := ite_eq_right hn
@[simp, grind =] theorem padicValFive_eq_top_iff {n : ℤ} : padicValFive n = ⊤ ↔ n = 0 := by
  by_cases hn : n = 0 <;> simp [padicValFive, hn]
@[simp, grind =] theorem padicValFive_neg (n : ℤ) : padicValFive (-n) = padicValFive n := by
  rcases eq_or_ne n 0 with rfl | hn; · rfl
  simp [padicValFive, hn, padicValInt]
private lemma fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
@[simp, grind =] theorem padicValFive_five : padicValFive 5 = 1 := by
  rw [padicValFive_of_ne_zero (by decide)]; exact_mod_cast padicValInt.self (by decide : 1 < 5)
/-- Every integer has nonnegative $5$-adic order in $\mathbb{Z} \cup \{\infty\}$. -/
theorem zero_le_padicValFive (n : ℤ) : (0 : WithTop ℤ) ≤ padicValFive n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [padicValFive_of_ne_zero hn]; exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)
/-- Multiplicativity $\nu(a b) = \nu(a) + \nu(b)$ on all integers. -/
theorem padicValFive_mul (a b : ℤ) : padicValFive (a * b) = padicValFive a + padicValFive b := by
  have := fact_prime_five
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [padicValFive_of_ne_zero (mul_ne_zero ha hb), padicValFive_of_ne_zero ha,
    padicValFive_of_ne_zero hb, padicValInt.mul (p := 5) ha hb, Nat.cast_add, WithTop.coe_add]
/-- Ultrametric inequality $\min(\nu(a), \nu(b)) \le \nu(a + b)$ for all integers $a, b$. -/
theorem min_le_padicValFive_add (a b : ℤ) :
    min (padicValFive a) (padicValFive b) ≤ padicValFive (a + b) := by
  have := fact_prime_five
  by_cases hab : a + b = 0; · simp [hab]
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [padicValFive_of_ne_zero ha, padicValFive_of_ne_zero hb, padicValFive_of_ne_zero hab,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  have hmin := padicValRat.min_le_padicValRat_add (p := 5) (q := a) (r := b) (by exact_mod_cast hab)
  rwa [← Rat.intCast_add, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int] at hmin
/-- Strict ultrametric equality: if $\nu(a) < \nu(b)$, then $\nu(a + b) = \nu(a)$. -/
theorem padicValFive_add_eq_left_of_lt {a b : ℤ} (h : padicValFive a < padicValFive b) :
    padicValFive (a + b) = padicValFive a := by
  apply le_antisymm
  · have h1 := min_le_padicValFive_add (a + b) (-b)
    rw [padicValFive_neg, add_neg_cancel_right] at h1
    rcases le_total (padicValFive (a + b)) (padicValFive b) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1; exact absurd (lt_of_lt_of_le h h1) (lt_irrefl _)
  · have h2 := min_le_padicValFive_add a b; rwa [min_eq_left h.le] at h2
/-- Ultrametric lower bound for finite sums. -/
theorem le_padicValFive_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (c : WithTop ℤ)
    (hf : ∀ i ∈ s, c ≤ padicValFive (f i)) : c ≤ padicValFive (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons]; exact le_trans (le_min (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))) (min_le_padicValFive_add _ _)
/-- Divisibility characterization of $5$-adic valuation lower bounds for $k \ge 0$. -/
theorem coe_le_padicValFive_iff {k n : ℤ} (hk : 0 ≤ k) :
    (k : WithTop ℤ) ≤ padicValFive n ↔ (5 : ℤ) ^ k.toNat ∣ n := by
  have := fact_prime_five
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hdvd : (5 : ℤ) ^ k.toNat ∣ n ↔ k.toNat ≤ padicValInt 5 n := by
    simpa [hn] using padicValInt_dvd_iff (p := 5) k.toNat n
  rw [padicValFive_of_ne_zero hn, WithTop.coe_le_coe, hdvd]; omega
/-- Divisibility characterization $(k : \mathbb{Z} \cup \{\infty\}) \le \nu(n) \iff 5^k \mid n$. -/
theorem natCast_le_padicValFive_iff {k : ℕ} {n : ℤ} :
    (k : WithTop ℤ) ≤ padicValFive n ↔ (5 : ℤ) ^ k ∣ n := by
  simpa using coe_le_padicValFive_iff (n := n) (Nat.cast_nonneg k)
/-- An integer has $5$-adic valuation $0$ if and only if it is not divisible by $5$. -/
@[simp, grind =] theorem padicValFive_eq_zero_iff {n : ℤ} : padicValFive n = 0 ↔ ¬ (5 : ℤ) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [padicValFive_of_ne_zero hn]
  change ((padicValInt 5 n : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) ↔ ¬ (5 : ℤ) ∣ n
  rw [WithTop.coe_inj, Nat.cast_eq_zero, padicValInt.eq_zero_iff]; simp [hn]
private lemma padicValFive_eq_natCast_iff {n : ℤ} {k : ℕ} :
    padicValFive n = (k : WithTop ℤ) ↔ (5 : ℤ) ^ k ∣ n ∧ ¬ (5 : ℤ) ^ (k + 1) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [← natCast_le_padicValFive_iff, ← natCast_le_padicValFive_iff, padicValFive_of_ne_zero hn]
  change ((padicValInt 5 n : ℤ) : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) ↔
    ((k : ℤ) : WithTop ℤ) ≤ ((padicValInt 5 n : ℤ) : WithTop ℤ) ∧
      ¬ (((k + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ ((padicValInt 5 n : ℤ) : WithTop ℤ)
  rw [WithTop.coe_inj, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
/-- If $m \not\equiv 0 \pmod{5}$, then $\nu(5^k m) = k$. -/
theorem padicValFive_five_pow_mul_of_not_dvd {k : ℕ} {m : ℤ} (hm : m % 5 ≠ 0) :
    padicValFive ((5 : ℤ) ^ k * m) = k := by
  rw [padicValFive_eq_natCast_iff]; refine ⟨⟨m, rfl⟩, ?_⟩
  rwa [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k (by decide)), Int.dvd_iff_emod_eq_zero]
/-- Euclidean integer division by $6$ agrees with $\lfloor (a : \mathbb{Q}) / 6 \rfloor$. -/
theorem ediv_eq_floor_rat (a : ℤ) : a / 6 = ⌊(a : ℚ) / 6⌋ := by
  symm; rw [Int.floor_eq_iff]
  have hq : (6 : ℚ) * ((a / 6 : ℤ) : ℚ) + ((a % 6 : ℤ) : ℚ) = (a : ℚ) := by
    exact_mod_cast (by omega : 6 * (a / 6) + a % 6 = a)
  have h0q : (0 : ℚ) ≤ ((a % 6 : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 ≤ a % 6)
  have h6q : ((a % 6 : ℤ) : ℚ) < 6 := by exact_mod_cast (by omega : a % 6 < 6)
  constructor <;> linarith

/-! ### Exact $5$-adic orders of the first five rows of $A$ -/

private def padicValFiveSpec (n : ℤ) : Option ℕ → Prop
  | none => n = 0
  | some k => (5 : ℤ) ^ k ∣ n ∧ ¬ (5 : ℤ) ^ (k + 1) ∣ n
private instance (n : ℤ) (o : Option ℕ) : Decidable (padicValFiveSpec n o) := by
  cases o <;> dsimp [padicValFiveSpec] <;> infer_instance
private lemma padicValFive_eq_of_spec {n : ℤ} {o : Option ℕ} (h : padicValFiveSpec n o) :
    padicValFive n = o.elim ⊤ fun k : ℕ ↦ (k : WithTop ℤ) := by
  cases o with
  | none => dsimp [padicValFiveSpec] at h; simp [h]
  | some k => exact padicValFive_eq_natCast_iff.mpr h
private lemma map_padicValFive_eq {l : List ℕ} {f : ℕ → ℤ} {os : List (Option ℕ)}
    (hlen : l.length = os.length)
    (h : ∀ idx : Fin l.length, padicValFiveSpec (f (l.get idx)) (os.get (idx.cast hlen))) :
    l.map (fun j ↦ padicValFive (f j)) =
      os.map (fun o ↦ o.elim (⊤ : WithTop ℤ) fun k : ℕ ↦ (k : WithTop ℤ)) := by
  refine List.ext_get (by simp [hlen]) fun idx h1 _ ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_map]
  exact padicValFive_eq_of_spec (h ⟨idx, by simpa using h1⟩)

/-- Exact $5$-adic orders $\nu(\alpha_{1, j})$ for $1 \le j \le 18$. -/
theorem padicValFive_tangAlpha_row_one :
    (List.range' 1 18).map (fun j ↦ padicValFive (tangAlpha 1 j)) =
      [0, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] :=
  map_padicValFive_eq (os := some 0 :: List.replicate 17 none) rfl (by decide)
/-- Exact $5$-adic orders $\nu(\alpha_{2, j})$ for $1 \le j \le 18$. -/
theorem padicValFive_tangAlpha_row_two :
    (List.range' 1 18).map (fun j ↦ padicValFive (tangAlpha 2 j)) =
      [0, 1, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] :=
  map_padicValFive_eq (os := [some 0, some 1] ++ List.replicate 16 none) rfl (by decide)
/-- Exact $5$-adic orders $\nu(\alpha_{3, j})$ for $1 \le j \le 18$. -/
theorem padicValFive_tangAlpha_row_three :
    (List.range' 1 18).map (fun j ↦ padicValFive (tangAlpha 3 j)) =
      [0, 1, 2, 3, 3, 4, 5, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] :=
  map_padicValFive_eq (os := [some 0, some 1, some 2, some 3, some 3, some 4, some 5] ++
    List.replicate 11 none) rfl (by decide)
/-- Exact $5$-adic orders $\nu(\alpha_{4, j})$ for $1 \le j \le 18$. -/
theorem padicValFive_tangAlpha_row_four :
    (List.range' 1 18).map (fun j ↦ padicValFive (tangAlpha 4 j)) =
      [⊤, 1, 2, 2, 4, 4, 5, 6, 7, 7, 8, 9, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] :=
  map_padicValFive_eq (os := [none, some 1, some 2, some 2, some 4, some 4, some 5, some 6,
    some 7, some 7, some 8, some 9] ++ List.replicate 6 none) rfl (by decide)
/-- Exact $5$-adic orders $\nu(\alpha_{5, j})$ for $1 \le j \le 18$. -/
theorem padicValFive_tangAlpha_row_five :
    (List.range' 1 18).map (fun j ↦ padicValFive (tangAlpha 5 j)) =
      [⊤, 1, 1, 3, 4, 4, 5, 7, 6, 7, 9, 9, 10, 13, 11, 12, 13, ⊤] :=
  map_padicValFive_eq (os := [none, some 1, some 1, some 3, some 4, some 4, some 5, some 7,
    some 6, some 7, some 9, some 9, some 10, some 13, some 11, some 12, some 13, none])
    rfl (by decide)
@[simp, grind =] theorem padicValFive_tangAlpha_three_three : padicValFive (tangAlpha 3 3) = 2 :=
  padicValFive_eq_of_spec (o := some 2) (by decide)

/-! ### Lower bounds on $\nu(\alpha_{i, j})$ and $\nu(\beta_{i, j})$ -/

private lemma coe_le_padicValFive_of_dvd_or_nonpos {b n : ℤ}
    (h : b ≤ 0 ∨ (5 : ℤ) ^ b.toNat ∣ n) : (b : WithTop ℤ) ≤ padicValFive n := by
  rcases le_or_gt b 0 with hb | hb
  · exact le_trans (WithTop.coe_le_coe.mpr hb) (zero_le_padicValFive n)
  · exact (coe_le_padicValFive_iff hb.le).mpr (h.resolve_left (not_le.mpr hb))
private def recValLower (r k : ℕ) : ℕ := ((5 * (k : ℤ) - (r : ℤ) + 5) / 6).toNat
private lemma recValLower_dvd_chernHirschhornRecCoeff :
    ∀ r ∈ Finset.Icc (1 : ℕ) 5, ∀ k ∈ Finset.Icc (1 : ℕ) 5,
      (5 : ℤ) ^ recValLower r k ∣ chernHirschhornRecCoeff r k := by decide

/-- The recurrence coefficient $c_{2, 5} = 160000 = 5^4 \cdot 256$ has $5$-adic valuation $4$. -/
theorem padicValFive_chernHirschhornRecCoeff_two_five :
    padicValFive (chernHirschhornRecCoeff 2 5) = 4 :=
  padicValFive_eq_of_spec (o := some 4) (by decide)
/-- Adding $4 = \nu(c_{2, 5})$ to $\lfloor (5(j-5)-(i-2)-1)/6 \rfloor$ bounds
$\lfloor (5j-i-1)/6 \rfloor$ from above for all $i, j \in \mathbb{Z}$. -/
theorem ediv_six_le_sub_five_sub_two_add_four (i j : ℤ) :
    (5 * j - i - 1) / 6 ≤ (5 * (j - 5) - (i - 2) - 1) / 6 + 4 := by omega
/-- Replacing $+ 4$ by $+ 3$ in $\lfloor (5(j-5)-(i-2)-1)/6 \rfloor + 4$ fails to bound
$\lfloor (5j-i-1)/6 \rfloor$ at $(i, j) = (6, 7)$. -/
theorem exists_ediv_six_gt_sub_five_sub_two_add_three :
    ∃ i j : ℕ, 6 ≤ i ∧ 6 ≤ j ∧
      (5 * ((j : ℤ) - 5) - ((i : ℤ) - 2) - 1) / 6 + 3 < (5 * (j : ℤ) - (i : ℤ) - 1) / 6 :=
  ⟨6, 7, by decide, by decide, by decide⟩

private lemma le_padicValFive_of_rec (M : ℕ → ℕ → ℤ) (c : ℤ)
    (hgt : ∀ {i j : ℕ}, 5 * i < j → M i j = 0)
    (hrec : ∀ {i : ℕ}, 6 ≤ i → ∀ j : ℕ, M i j = ∑ r ∈ Finset.Icc 1 5, ∑ k ∈ Finset.Icc 1 5,
      if k < j then chernHirschhornRecCoeff r k * M (i - r) (j - k) else 0)
    (hbase : ∀ i ∈ Finset.Icc (1 : ℕ) 5, ∀ j ∈ Finset.Icc (1 : ℕ) 25,
      (5 * (j : ℤ) - (i : ℤ) - c) / 6 ≤ 0 ∨
        (5 : ℤ) ^ ((5 * (j : ℤ) - (i : ℤ) - c) / 6).toNat ∣ M i j)
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((5 * (j : ℤ) - (i : ℤ) - c) / 6 : ℤ) : WithTop ℤ) ≤ padicValFive (M i j) := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    by_cases hi5 : i ≤ 5
    · by_cases hj25 : j ≤ 25
      · exact coe_le_padicValFive_of_dvd_or_nonpos
          (hbase i (Finset.mem_Icc.mpr ⟨hi, hi5⟩) j (Finset.mem_Icc.mpr ⟨hj, hj25⟩))
      · rw [hgt (by omega), padicValFive_zero]; exact le_top
    · rw [hrec (by omega) j]
      refine le_padicValFive_sum _ _ _ fun r hr ↦ le_padicValFive_sum _ _ _ fun k hk ↦ ?_
      split_ifs with hkj
      · rw [padicValFive_mul]
        have hr' := Finset.mem_Icc.mp hr; have hk' := Finset.mem_Icc.mp hk
        have hc_val : ((recValLower r k : ℤ) : WithTop ℤ) ≤
            padicValFive (chernHirschhornRecCoeff r k) :=
          natCast_le_padicValFive_iff.mpr (recValLower_dvd_chernHirschhornRecCoeff r hr k hk)
        refine le_trans ?_ (add_le_add hc_val (ih (i - r) (by omega) (j - k) (by omega) (by omega)))
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        have : 5 * (k : ℤ) - (r : ℤ) ≤ 6 * (recValLower r k : ℤ) := by dsimp [recValLower]; omega
        rw [show ((i - r : ℕ) : ℤ) = (i : ℤ) - (r : ℤ) by omega,
          show ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) by omega]; omega
      · simp

/-- For all $i \ge 1$ and $j \ge 1$, $\nu(\alpha_{i, j}) \ge \lfloor (5 j - i - 1) / 6 \rfloor$. -/
theorem le_padicValFive_tangAlpha {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((5 * (j : ℤ) - (i : ℤ) - 1) / 6 : ℤ) : WithTop ℤ) ≤ padicValFive (tangAlpha i j) :=
  le_padicValFive_of_rec tangAlpha 1 tangAlpha_eq_zero_of_gt tangAlpha_of_six_le (by decide)
    i j hi hj

/-- For all $i \ge 1$ and $j \ge 1$, $\nu(\beta_{i, j}) \ge \lfloor (5 j - i - 2) / 6 \rfloor$. -/
theorem le_padicValFive_tangBeta {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((5 * (j : ℤ) - (i : ℤ) - 2) / 6 : ℤ) : WithTop ℤ) ≤ padicValFive (tangBeta i j) :=
  le_padicValFive_of_rec tangBeta 2 tangBeta_eq_zero_of_gt tangBeta_of_six_le (by decide)
    i j hi hj

/-! ### $5$-adic orders of the dissection vectors $\mathbf{x}_{2m-1}$ and $\mathbf{x}_{2m}$ -/

private lemma ediv_sum_ge_four (c : ℤ) (i k : ℕ) (hk : 4 ≤ k) :
    1 + (5 * (i : ℤ) - 4 - c) / 6 ≤
      (5 * (k : ℤ) - 10) / 6 + (5 * (i : ℤ) - (k : ℤ) - c) / 6 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases (by omega : k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | hk6
    · simp
    · set t : ℤ := 5 * (i : ℤ) - 4 - c
      have : t / 6 - 1 ≤ (t - 1) / 6 := by omega
      rw [show 5 * (i : ℤ) - (5 : ℕ) - c = t - 1 by omega]; omega
    · refine le_trans (ih (k - 2) (by omega) (by omega)) ?_
      set k' : ℤ := ((k - 2 : ℕ) : ℤ); set t : ℤ := 5 * (i : ℤ) - k' - c
      have : (5 * k' - 10) / 6 + 1 ≤ (5 * (k' + 2) - 10) / 6 := by omega
      have : t / 6 - 1 ≤ (t - 2) / 6 := by omega
      rw [show (k : ℤ) = k' + 2 by omega, show 5 * (i : ℤ) - (k' + 2) - c = t - 2 by omega]; omega

private lemma alpha_index_bound {i k : ℕ} (hk : 2 ≤ k) (h33 : ¬ (k = 3 ∧ i = 3)) :
    (5 * (i : ℤ) - 10) / 6 + (if i = 3 then 1 else 0) ≤
      -1 + (5 * (k : ℤ) - 10) / 6 + (5 * (i : ℤ) - (k : ℤ) - 1) / 6 := by
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
  · by_cases hi3 : i = 3 <;> simp only [hi3, ↓reduceIte] <;> omega
  · simp only [show i ≠ 3 from fun h ↦ h33 ⟨rfl, h⟩, ↓reduceIte]; omega
  · have h4 := ediv_sum_ge_four 1 i k hk4
    have : (5 * (i : ℤ) - 10) / 6 + (if i = 3 then 1 else 0) ≤ (5 * (i : ℤ) - 4 - 1) / 6 := by
      by_cases hi3 : i = 3 <;> simp only [hi3, ↓reduceIte] <;> omega
    linarith

private lemma beta_index_bound {i k : ℕ} (hk : 2 ≤ k) :
    1 + (5 * (i : ℤ) - 10) / 6 ≤
      (5 * (k : ℤ) - 10) / 6 + (if k = 3 then 1 else 0) + (5 * (i : ℤ) - (k : ℤ) - 2) / 6 := by
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
  · simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega
  · simp only [show k ≠ 3 by omega, ↓reduceIte, add_zero]
    have h4 := ediv_sum_ge_four 2 i k hk4
    have : (5 * (i : ℤ) - 10) / 6 ≤ (5 * (i : ℤ) - 4 - 2) / 6 := by omega
    linarith

private lemma odd_to_even_step {m : ℕ} (hm : 1 ≤ m)
    (hodd : ∀ k : ℕ, 2 ≤ k → ((2 * (m : ℤ) - 1 + (5 * (k : ℤ) - 10) / 6 : ℤ) : WithTop ℤ) ≤
      padicValFive (tangCoeffVec (2 * m - 1) k)) :
    ∀ i : ℕ, 2 ≤ i →
      ((2 * (m : ℤ) + (5 * (i : ℤ) - 10) / 6 + (if i = 3 then 1 else 0) : ℤ) : WithTop ℤ) ≤
        padicValFive (tangCoeffVec (2 * m) i) := by
  intro i hi; rw [tangCoeffVec_two_mul hm i]; refine le_padicValFive_sum _ _ _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rcases eq_or_lt_of_le hk.1 with rfl | hk2
  · rw [tangAlpha_one_of_two_le hi, mul_zero, padicValFive_zero]; exact le_top
  · rw [padicValFive_mul]
    by_cases h33 : k = 3 ∧ i = 3
    · rcases h33 with ⟨rfl, rfl⟩
      refine le_trans ?_ (add_le_add (hodd 3 (by decide)) padicValFive_tangAlpha_three_three.ge)
      change ((2 * (m : ℤ) + (5 * 3 - 10) / 6 + 1 : ℤ) : WithTop ℤ) ≤
        ((2 * (m : ℤ) - 1 + (5 * 3 - 10) / 6 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · refine le_trans ?_ (add_le_add (hodd k hk2) (le_padicValFive_tangAlpha hk.1 (by omega)))
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith [alpha_index_bound hk2 h33]

private lemma even_to_odd_step {m : ℕ} (hm : 1 ≤ m)
    (heven : ∀ k : ℕ, 2 ≤ k →
      ((2 * (m : ℤ) + (5 * (k : ℤ) - 10) / 6 + (if k = 3 then 1 else 0) : ℤ) : WithTop ℤ) ≤
        padicValFive (tangCoeffVec (2 * m) k)) :
    ∀ i : ℕ, 2 ≤ i → ((2 * ((m + 1 : ℕ) : ℤ) - 1 + (5 * (i : ℤ) - 10) / 6 : ℤ) : WithTop ℤ) ≤
      padicValFive (tangCoeffVec (2 * (m + 1) - 1) i) := by
  intro i hi; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, tangCoeffVec_two_mul_add_one hm i]
  refine le_padicValFive_sum _ _ _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rcases eq_or_lt_of_le hk.1 with rfl | hk2
  · rw [tangBeta_one_of_two_le hi, mul_zero, padicValFive_zero]; exact le_top
  · rw [padicValFive_mul]
    refine le_trans ?_ (add_le_add (heven k hk2) (le_padicValFive_tangBeta hk.1 (by omega)))
    rw [← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; linarith [beta_index_bound (i := i) hk2]

/-- For all $m \ge 1$ and $i \ge 2$,
$\nu(x_{2m-1, i}) \ge 2 m - 1 + \lfloor (5 i - 10) / 6 \rfloor$. -/
theorem le_padicValFive_tangCoeffVec_odd {m i : ℕ} (hm : 1 ≤ m) (hi : 2 ≤ i) :
    ((2 * (m : ℤ) - 1 + (5 * (i : ℤ) - 10) / 6 : ℤ) : WithTop ℤ) ≤
      padicValFive (tangCoeffVec (2 * m - 1) i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d generalizing i with
  | zero =>
    by_cases hi5 : i ≤ 5
    · refine coe_le_padicValFive_of_dvd_or_nonpos ?_
      have hmem : i ∈ Finset.Icc (2 : ℕ) 5 := Finset.mem_Icc.mpr ⟨hi, hi5⟩
      revert hmem i; decide
    · rw [tangCoeffVec_one_of_six_le (by omega), padicValFive_zero]; exact le_top
  | succ d ih =>
    have hd1 : 1 ≤ 1 + d := by omega
    simpa [Nat.add_assoc] using even_to_odd_step hd1 (odd_to_even_step hd1 fun _ hk ↦ ih hk) i hi
/-- For all $m \ge 1$ and $i \ge 2$,
$\nu(x_{2m, i}) \ge 2 m + \lfloor (5 i - 10) / 6 \rfloor + \delta_{i, 3}$. -/
theorem le_padicValFive_tangCoeffVec_even {m i : ℕ} (hm : 1 ≤ m) (hi : 2 ≤ i) :
    ((2 * (m : ℤ) + (5 * (i : ℤ) - 10) / 6 + (if i = 3 then 1 else 0) : ℤ) : WithTop ℤ) ≤
      padicValFive (tangCoeffVec (2 * m) i) :=
  odd_to_even_step hm (fun _ hk ↦ le_padicValFive_tangCoeffVec_odd hm hk) i hi

private lemma padicValFive_lead_step (N : ℕ) (x : ℕ → ℤ) (M : ℕ → ℕ → ℤ)
    (h1 : padicValFive (x 1) = 0) (hM1 : M 1 1 = -1)
    (hge2 : ∀ k : ℕ, 2 ≤ k → ((1 : ℤ) : WithTop ℤ) ≤ padicValFive (x k)) :
    padicValFive (∑ k ∈ Finset.Icc 1 (5 ^ N), x k * M k 1) = 0 := by
  have hsplit : Finset.Icc 1 (5 ^ N) = insert 1 (Finset.Icc 2 (5 ^ N)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]
    have : 1 ≤ 5 ^ N := Nat.one_le_pow N 5 (by decide)
    omega
  rw [hsplit, Finset.sum_insert (by simp), padicValFive_add_eq_left_of_lt]
  · rw [padicValFive_mul, h1, hM1, padicValFive_neg, padicValFive_one, add_zero]
  · rw [padicValFive_mul, h1, hM1, padicValFive_neg, padicValFive_one, add_zero]
    refine lt_of_lt_of_le (b := ((1 : ℤ) : WithTop ℤ)) (by decide)
      (le_padicValFive_sum _ _ _ fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; rw [padicValFive_mul]
    simpa using add_le_add (hge2 k hk.1) (zero_le_padicValFive (M k 1))
private lemma odd_one_to_even_one {m : ℕ} (hm : 1 ≤ m)
    (hodd1 : padicValFive (tangCoeffVec (2 * m - 1) 1) = 0) :
    padicValFive (tangCoeffVec (2 * m) 1) = 0 := by
  rw [tangCoeffVec_two_mul hm 1]
  refine padicValFive_lead_step (2 * m - 1) (tangCoeffVec (2 * m - 1)) tangAlpha hodd1
    tangAlpha_one_one fun k hk ↦ le_trans ?_ (le_padicValFive_tangCoeffVec_odd hm hk)
  rw [WithTop.coe_le_coe]; omega
/-- For every $m \ge 1$, the leading entry $x_{2m-1, 1}$ has $5$-adic valuation $0$. -/
theorem padicValFive_tangCoeffVec_odd_one {m : ℕ} (hm : 1 ≤ m) :
    padicValFive (tangCoeffVec (2 * m - 1) 1) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => exact padicValFive_eq_of_spec (o := some 0) (by decide)
  | succ d ih =>
    have hd1 : 1 ≤ 1 + d := by omega
    have hev := odd_one_to_even_one hd1 ih
    rw [show 2 * (1 + (d + 1)) - 1 = 2 * (1 + d) + 1 by omega, tangCoeffVec_two_mul_add_one hd1 1]
    refine padicValFive_lead_step (2 * (1 + d)) (tangCoeffVec (2 * (1 + d))) tangBeta hev
      tangBeta_one_one fun k hk ↦ le_trans ?_ (le_padicValFive_tangCoeffVec_even hd1 hk)
    rw [WithTop.coe_le_coe]; by_cases hk3 : k = 3 <;> simp only [hk3, ↓reduceIte] <;> omega
/-- For every $m \ge 1$, the leading entry $x_{2m, 1}$ has $5$-adic valuation $0$. -/
theorem padicValFive_tangCoeffVec_even_one {m : ℕ} (hm : 1 ≤ m) :
    padicValFive (tangCoeffVec (2 * m) 1) = 0 :=
  odd_one_to_even_one hm (padicValFive_tangCoeffVec_odd_one hm)
/-- For all $m \ge 1$ and $i \ge 2$, $5^{2m-1}$ divides $x_{2m-1, i}$. -/
theorem five_pow_dvd_tangCoeffVec_odd {m i : ℕ} (hm : 1 ≤ m) (hi : 2 ≤ i) :
    (5 : ℤ) ^ (2 * m - 1) ∣ tangCoeffVec (2 * m - 1) i := by
  rw [← natCast_le_padicValFive_iff]; refine le_trans ?_ (le_padicValFive_tangCoeffVec_odd hm hi)
  change (((2 * m - 1 : ℕ) : ℤ) : WithTop ℤ) ≤ _; rw [WithTop.coe_le_coe]; omega
/-- For all $m \ge 1$ and $i \ge 2$, $5^{2m}$ divides $x_{2m, i}$. -/
theorem five_pow_dvd_tangCoeffVec_even {m i : ℕ} (hm : 1 ≤ m) (hi : 2 ≤ i) :
    (5 : ℤ) ^ (2 * m) ∣ tangCoeffVec (2 * m) i := by
  rw [← natCast_le_padicValFive_iff]; refine le_trans ?_ (le_padicValFive_tangCoeffVec_even hm hi)
  change (((2 * m : ℕ) : ℤ) : WithTop ℤ) ≤ _; rw [WithTop.coe_le_coe]
  by_cases hi3 : i = 3 <;> simp only [hi3, ↓reduceIte] <;> omega

end Papers.arxiv_2201_01642
