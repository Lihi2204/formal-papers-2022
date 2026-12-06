module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2211_12682.DirichletFactorization

import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.HyperbolaBounds
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Mean-Value Asymptotics of $\sum_{n \le x} r(n)^k$

This module proves Proposition 3.1 of Zhipeng Lu and Xianchang Meng,
*Asymptotic estimate on the distance energy of lattices* (`arXiv:2211.12682v1`), under standard
Lean axioms: for every integer $k \ge 1$, there exists a real polynomial $P$ of exact degree
$2^{k-1} - 1$ with positive leading coefficient such that $\sum_{n \le x} r(n)^k \sim x P(\log x)$.

## Main declarations

* `Papers.arxiv_2211_12682.sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow`: explicit
  leading-term asymptotic
  $\sum_{1 \le n \le \lfloor x \rfloor} r(n)^k \sim c_k x (\log x)^{2^{k-1}-1}$ with $c_k > 0$.
* `Papers.arxiv_2211_12682.exists_poly_sum_twoSqReprCount_pow_isEquivalent`,
  `Papers.arxiv_2211_12682.exists_poly_sum_Icc_zero_twoSqReprCount_pow_isEquivalent`: polynomial
  form $\sum_{n \le x} r(n)^k \sim x P(\log x)$ with $\deg P = 2^{k-1} - 1$.

## Source correspondence

* Section 3, Proposition 3.1 (`\label{prop-sq sum est.}`, `main.tex:153-157`, proof `185-188`):
  `sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow`,
  `exists_poly_sum_twoSqReprCount_pow_isEquivalent`,
  `exists_poly_sum_Icc_zero_twoSqReprCount_pow_isEquivalent`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta Topology Real

namespace Papers.arxiv_2211_12682

private noncomputable def deltaR : ArithmeticFunction ℝ :=
  (twoSqDivisorDiff : ArithmeticFunction ℝ)

private theorem deltaR_eq_zeta_mul_quadChar :
    deltaR = (ζ : ArithmeticFunction ℝ) * ModularForm.quadCharArith (-4) :=
  twoSqDivisorDiff_coe_real

private theorem sum_Icc_by_parts (f g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ a ∈ Finset.Icc 1 N, f a * g a) =
      (∑ a ∈ Finset.Icc 1 N, f a) * g N +
        ∑ a ∈ Finset.Ico 1 N, (∑ j ∈ Finset.Icc 1 a, f j) * (g a - g (a + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_Ico_succ_top hN, ih]
    ring

private theorem abs_summatory_deltaR_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |PaperLib.ArithmeticFunction.summatory deltaR x - (Real.pi / 4) * x| ≤ 8 * Real.sqrt x := by
  by_cases hx1 : x < 1
  · have h0 : PaperLib.ArithmeticFunction.summatory deltaR x = 0 := by
      rw [PaperLib.ArithmeticFunction.summatory_apply, Nat.floor_eq_zero.mpr hx1]; simp
    have hsq : x ≤ Real.sqrt x := by
      rcases eq_or_lt_of_le hx with rfl | hpos; · simp
      rw [le_iff_lt_or_eq]; left; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_lt_d2]
  push Not at hx1
  set M := ⌊Real.sqrt x⌋₊
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hsq_ge1)
  have hM_le : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsq_lt : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [deltaR_eq_zeta_mul_quadChar,
    PaperLib.ArithmeticFunction.summatory_mul_eq_sqrt_hyperbola _ _ hx]
  let χ := ModularForm.quadCharArith (-4)
  have hS1 : |∑ a ∈ Finset.Icc 1 M, (ζ : ArithmeticFunction ℝ) a *
      PaperLib.ArithmeticFunction.summatory χ (x / a)| ≤ Real.sqrt x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a ha ↦ ?_).trans (by simpa using hM_le))
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne ha0, Nat.cast_one,
      one_mul]
    exact ModularForm.abs_summatory_quadChar_neg_four_le _
  have hS3 : |PaperLib.ArithmeticFunction.summatory (ζ : ArithmeticFunction ℝ) (Real.sqrt x) *
      PaperLib.ArithmeticFunction.summatory χ (Real.sqrt x)| ≤ Real.sqrt x := by
    rw [abs_mul, PaperLib.ArithmeticFunction.summatory_coe_zeta, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (ModularForm.abs_summatory_quadChar_neg_four_le _)
      (Nat.cast_nonneg _)).trans (by linarith)
  have hS2_fl : |(∑ b ∈ Finset.Icc 1 M, χ b *
      PaperLib.ArithmeticFunction.summatory (ζ : ArithmeticFunction ℝ) (x / b)) -
      x * ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)| ≤ Real.sqrt x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun b hb ↦ ?_).trans (by simpa using hM_le))
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
    rw [PaperLib.ArithmeticFunction.summatory_coe_zeta, show χ b * (⌊x / (b : ℝ)⌋₊ : ℝ) -
      x * (χ b / (b : ℝ)) = χ b * ((⌊x / (b : ℝ)⌋₊ : ℝ) - x / (b : ℝ)) by ring, abs_mul]
    have hχ_le : |χ b| ≤ 1 := abs_quadCharArith_neg_four_le_one b
    have hfl_le : |(⌊x / (b : ℝ)⌋₊ : ℝ) - x / (b : ℝ)| ≤ 1 := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith [Nat.floor_le (div_nonneg hx hb_pos.le)],
        by linarith [Nat.lt_floor_add_one (x / (b : ℝ))]⟩
    nlinarith [abs_nonneg (χ b), abs_nonneg ((⌊x / (b : ℝ)⌋₊ : ℝ) - x / (b : ℝ))]
  have htail : |Real.pi / 4 - ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)| ≤ 2 / Real.sqrt x := by
    have hK_bd : ∀ K : ℕ, M ≤ K →
        |(∑ b ∈ Finset.Icc 1 K, χ b / (b : ℝ)) - ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)| ≤
          2 / ((M : ℝ) + 1) := by
      intro K hMK
      rcases eq_or_lt_of_le hMK with rfl | hlt; · simp only [sub_self, abs_zero]; positivity
      have hsplit : (∑ b ∈ Finset.Icc 1 K, χ b / (b : ℝ)) -
          ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ) =
          (∑ b ∈ Finset.Icc 1 K, χ b * (1 / (b : ℝ))) -
            ∑ b ∈ Finset.Icc 1 M, χ b * (1 / (b : ℝ)) := by simp [div_eq_mul_inv]
      rw [hsplit, sum_Icc_by_parts χ _ (by omega : 1 ≤ K), sum_Icc_by_parts χ _ hM1]
      have hIco : Finset.Ico 1 K = Finset.Ico 1 M ∪ Finset.Ico M K :=
        (Finset.Ico_union_Ico_eq_Ico hM1 hMK).symm
      rw [hIco, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 M K)]
      have hM_lt_K : M ∈ Finset.Ico M K := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
      rw [← Finset.insert_erase hM_lt_K, Finset.sum_insert (Finset.notMem_erase _ _)]
      have herase : (Finset.Ico M K).erase M = Finset.Ico (M + 1) K := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [herase]
      let Sχ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc 1 n, χ j
      have hSχ_le : ∀ n : ℕ, |Sχ n| ≤ 1 := fun n ↦ by
        simpa [Sχ] using ModularForm.abs_summatory_quadChar_neg_four_le (n : ℝ)
      have halg : Sχ K * (1 / (K : ℝ)) + ((∑ a ∈ Finset.Ico 1 M, Sχ a * (1 / (a : ℝ) -
          1 / ((a + 1 : ℕ) : ℝ))) + (Sχ M * (1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) +
          ∑ a ∈ Finset.Ico (M + 1) K, Sχ a * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ)))) -
          (Sχ M * (1 / (M : ℝ)) + ∑ a ∈ Finset.Ico 1 M, Sχ a * (1 / (a : ℝ) -
            1 / ((a + 1 : ℕ) : ℝ))) =
          Sχ K * (1 / (K : ℝ)) - Sχ M * (1 / ((M + 1 : ℕ) : ℝ)) +
            ∑ a ∈ Finset.Ico (M + 1) K, Sχ a * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ)) := by ring
      change |Sχ K * (1 / (K : ℝ)) + _ - _| ≤ _
      rw [halg]
      have htel : (∑ a ∈ Finset.Ico (M + 1) K, |Sχ a * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ))|) ≤
          1 / ((M : ℝ) + 1) - 1 / (K : ℝ) := by
        have hle_diff : ∀ a ∈ Finset.Ico (M + 1) K,
            |Sχ a * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ))| ≤
              1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) := fun a ha ↦ by
          have ha_pos : (0 : ℝ) < a := by
            have := (Finset.mem_Ico.mp ha).1; exact_mod_cast (by omega : 0 < a)
          have hdiff_nn : 0 ≤ 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos (by push_cast; linarith))
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_of_le_one_left hdiff_nn (hSχ_le a)
        refine (Finset.sum_le_sum hle_diff).trans_eq ?_
        have hsub_tel : ∀ n : ℕ, M + 1 ≤ n →
            (∑ a ∈ Finset.Ico (M + 1) n, (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ))) =
              1 / ((M : ℝ) + 1) - 1 / (n : ℝ) := fun n hn ↦ by
          induction n, hn using Nat.le_induction with
          | base => simp [Nat.cast_add, Nat.cast_one]
          | succ n hn ihn => rw [Finset.sum_Ico_succ_top hn, ihn]; ring
        exact hsub_tel K hlt
      have hSK : |Sχ K * (1 / (K : ℝ))| ≤ 1 / (K : ℝ) := by
        have hK_nn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        rw [abs_mul, abs_of_nonneg hK_nn]
        exact mul_le_of_le_one_left hK_nn (hSχ_le K)
      have hSM : |Sχ M * (1 / ((M + 1 : ℕ) : ℝ))| ≤ 1 / ((M : ℝ) + 1) := by
        have hM1_nn : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        rw [abs_mul, abs_of_nonneg hM1_nn]
        have h1 := mul_le_of_le_one_left hM1_nn (hSχ_le M)
        push_cast at h1 ⊢; exact h1
      calc |Sχ K * (1 / (K : ℝ)) - Sχ M * (1 / ((M + 1 : ℕ) : ℝ)) + _|
          ≤ |Sχ K * (1 / (K : ℝ))| + |Sχ M * (1 / ((M + 1 : ℕ) : ℝ))| +
              ∑ a ∈ Finset.Ico (M + 1) K, |Sχ a * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ))| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ 2 / ((M : ℝ) + 1) := by
            have h1 := add_le_add (add_le_add hSK hSM) htel
            have h2 : 1 / (K : ℝ) + 1 / ((M : ℝ) + 1) + (1 / ((M : ℝ) + 1) - 1 / (K : ℝ)) =
                2 / ((M : ℝ) + 1) := by ring
            linarith
    have hlim := ((ModularForm.lval_neg_four.sub_const (∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ))).abs)
    exact (le_of_tendsto hlim (eventually_ge_atTop M |>.mono hK_bd)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_lt.le)
  have hx_tail : |x * (∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)) - (Real.pi / 4) * x| ≤
      2 * Real.sqrt x := by
    rw [show x * (∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)) - (Real.pi / 4) * x =
      -x * (Real.pi / 4 - ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)) by ring,
      abs_mul, abs_neg, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left htail hx).trans_eq (by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      field_simp [hsq_pos.ne']
      exact (Real.sq_sqrt hx).symm)
  set A1 := ∑ a ∈ Finset.Icc 1 M, (ζ : ArithmeticFunction ℝ) a *
    PaperLib.ArithmeticFunction.summatory χ (x / a)
  set A2 := ∑ b ∈ Finset.Icc 1 M, χ b *
    PaperLib.ArithmeticFunction.summatory (ζ : ArithmeticFunction ℝ) (x / b)
  set A3 := PaperLib.ArithmeticFunction.summatory (ζ : ArithmeticFunction ℝ) (Real.sqrt x) *
    PaperLib.ArithmeticFunction.summatory χ (Real.sqrt x)
  set B2 := x * ∑ b ∈ Finset.Icc 1 M, χ b / (b : ℝ)
  have htri : |A1 + A2 - A3 - (Real.pi / 4) * x| ≤
      |A1| + |A2 - B2| + |B2 - (Real.pi / 4) * x| + |A3| := by
    rw [show A1 + A2 - A3 - (Real.pi / 4) * x =
      A1 + (A2 - B2) + (B2 - (Real.pi / 4) * x) - A3 by ring]
    have h1 := abs_sub (A1 + (A2 - B2) + (B2 - (Real.pi / 4) * x)) A3
    have h2 := abs_add_le (A1 + (A2 - B2)) (B2 - (Real.pi / 4) * x)
    have h3 := abs_add_le A1 (A2 - B2)
    linarith
  linarith [Real.sqrt_nonneg x]

private theorem deltaR_pow_nonneg (m n : ℕ) : 0 ≤ (deltaR ^ m) n := by
  have hcast : ∀ r : ℕ,
      (deltaR ^ r) = ((twoSqDivisorDiff ^ r : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
    intro r; induction r with
    | zero => simp
    | succ r ihr => rw [pow_succ, pow_succ, ArithmeticFunction.intCoe_mul, ← ihr, deltaR]
  rw [hcast, ArithmeticFunction.intCoe_apply]
  exact Int.cast_nonneg (twoSqDivisorDiff_pow_nonneg m n)

private theorem sum_inv_sqrt_le_two_sqrt (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (a : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hpos]
      have hmul : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
        push_cast; ring
      have hle : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have := Real.sqrt_le_sqrt (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        linarith
      nlinarith [Real.sqrt_le_sqrt (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    linarith

private theorem log_sum_Ico_approx (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 3 ≤ x) :
    let N := ⌊x⌋₊
    |(m : ℝ) * (∑ a ∈ Finset.Ico 3 N, (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) -
      (Real.log x) ^ m| ≤ 4 * (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) := by
  intro N
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hexp_lt3).le
  have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx)
  have hN3 : 3 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hstep_log : ∀ a ∈ Finset.Ico 3 N,
      |((Real.log ((a + 1 : ℕ) : ℝ)) ^ m - (Real.log (a : ℝ)) ^ m) -
        (m : ℝ) * (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)| ≤
        (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) *
          (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by
    intro a ha
    obtain ⟨ha3, haN⟩ := Finset.mem_Ico.mp ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    set u := Real.log ((a + 1 : ℕ) : ℝ)
    set v := Real.log (a : ℝ)
    have hv1 : 1 ≤ v := hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha3))
    have hvu : v ≤ u := Real.log_le_log ha_pos (by push_cast; linarith)
    have hu_lex : u ≤ Real.log x :=
      Real.log_le_log ha1_pos (by exact_mod_cast haN) |>.trans
        (Real.log_le_log (by positivity) hN_le)
    have hd_eq : u - v = Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) :=
      (Real.log_div ha1_pos.ne' ha_pos.ne').symm
    have hd_lb : 1 / ((a + 1 : ℕ) : ℝ) ≤ u - v := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha_pos ha1_pos)
      rw [Real.log_div ha_pos.ne' ha1_pos.ne'] at h
      have h1 : 1 - (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 / ((a + 1 : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      linarith
    have hd_ub : u - v ≤ 1 / (a : ℝ) := by
      rw [hd_eq]
      refine (Real.log_le_sub_one_of_pos (div_pos ha1_pos ha_pos)).trans_eq ?_
      field_simp; push_cast; ring
    have hgeom := geom_sum₂_mul u v m
    have hlb_diff : 0 ≤ (u ^ m - v ^ m) - (m : ℝ) * v ^ (m - 1) / ((a + 1 : ℕ) : ℝ) := by
      rw [← hgeom]
      have hsum_lb : (m : ℝ) * v ^ (m - 1) ≤
          ∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i) := by
        calc (m : ℝ) * v ^ (m - 1)
            = ∑ _i ∈ Finset.range m, v ^ (m - 1) := by simp
          _ ≤ ∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i) :=
              Finset.sum_le_sum fun i hi ↦ by
                have hi_le : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
                calc v ^ (m - 1) = v ^ i * v ^ (m - 1 - i) := by
                      rw [← pow_add, Nat.add_sub_of_le hi_le]
                  _ ≤ u ^ i * v ^ (m - 1 - i) :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hvu i)
                        (by positivity)
      have hmul_lb := mul_le_mul hsum_lb hd_lb (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [mul_one_div] at hmul_lb; linarith
    have hub_diff : (u ^ m - v ^ m) - (m : ℝ) * v ^ (m - 1) / ((a + 1 : ℕ) : ℝ) ≤
        (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by
      rw [← hgeom]
      have huv_pow : u ^ (m - 1) - v ^ (m - 1) ≤
          ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) / (a : ℝ) := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · rw [← geom_sum₂_mul u v (m - 1)]
          have hs : (∑ i ∈ Finset.range (m - 1), u ^ i * v ^ (m - 1 - 1 - i)) ≤
              ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) := by
            calc ∑ i ∈ Finset.range (m - 1), u ^ i * v ^ (m - 1 - 1 - i)
                ≤ ∑ _i ∈ Finset.range (m - 1), (Real.log x) ^ (m - 2) :=
                  Finset.sum_le_sum fun i hi ↦ by
                    have hi_le : i ≤ m - 2 := by have := Finset.mem_range.mp hi; omega
                    calc u ^ i * v ^ (m - 1 - 1 - i)
                        ≤ (Real.log x) ^ i * (Real.log x) ^ (m - 2 - i) :=
                          mul_le_mul (pow_le_pow_left₀ (by linarith) hu_lex _)
                            (pow_le_pow_left₀ (by linarith) (hvu.trans hu_lex) _)
                            (by positivity) (by positivity)
                      _ = (Real.log x) ^ (m - 2) := by
                          rw [← pow_add, Nat.add_sub_of_le hi_le]
              _ = ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 2) := by simp
              _ ≤ ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx1 (by omega))
                    (by positivity)
          exact (mul_le_mul hs hd_ub (by linarith [hd_lb]) (by positivity)).trans_eq
            (mul_one_div _ _)
      have hsum_ub : (∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)) ≤
          (m : ℝ) * v ^ (m - 1) +
            (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) / (a : ℝ) := by
        have hterm_u : ∀ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i) ≤ u ^ (m - 1) :=
          fun i hi ↦ by
            have hi_le : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
            calc u ^ i * v ^ (m - 1 - i) ≤ u ^ i * u ^ (m - 1 - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hvu _) (by positivity)
              _ = u ^ (m - 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
        calc ∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)
            ≤ ∑ _i ∈ Finset.range m, u ^ (m - 1) := Finset.sum_le_sum hterm_u
          _ = (m : ℝ) * (v ^ (m - 1) + (u ^ (m - 1) - v ^ (m - 1))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (m : ℝ) * (v ^ (m - 1) +
                ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) / (a : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      have ha_m1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have h1_tel : 1 / ((a : ℝ) ^ 2) ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
        rw [show 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) =
          1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ)) by
          field_simp; rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (by rw [Nat.cast_sub (by omega : 1 ≤ a)]; linarith) ha_pos.le
      have h2_tel : 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) ≤
          1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
        rw [show 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) =
            1 / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) by field_simp; push_cast; ring,
          show 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) =
            1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ)) by
            field_simp; rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring]
        exact one_div_le_one_div_of_le (by positivity)
          (by rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast; nlinarith)
      have hprod_le := mul_le_mul hsum_ub hd_ub (by linarith [hd_lb])
        (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦
          show 0 ≤ u ^ i * v ^ (m - 1 - i) by positivity])
      have hv_le : v ^ (m - 1) ≤ (Real.log x) ^ (m - 1) :=
        pow_le_pow_left₀ (by linarith) (hvu.trans hu_lex) _
      have hsub_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      have hdiff_nn : 0 ≤ 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos (by push_cast; linarith))
      have htel_nn : 0 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := hdiff_nn.trans h2_tel
      calc (∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)) * (u - v) -
            (m : ℝ) * v ^ (m - 1) / ((a + 1 : ℕ) : ℝ)
          ≤ ((m : ℝ) * v ^ (m - 1) +
              (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) / (a : ℝ)) *
              (1 / (a : ℝ)) - (m : ℝ) * v ^ (m - 1) * (1 / ((a + 1 : ℕ) : ℝ)) := by
            rw [div_eq_mul_one_div ((m : ℝ) * v ^ (m - 1))]; linarith
        _ = (m : ℝ) * v ^ (m - 1) * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ)) +
              (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) * (1 / ((a : ℝ) ^ 2)) := by
            ring
        _ ≤ (m : ℝ) * (Real.log x) ^ (m - 1) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) +
              (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 1) *
                (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) :=
            add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hv_le (by positivity))
              h2_tel hdiff_nn (by positivity))
              (mul_le_mul_of_nonneg_left h1_tel (by positivity))
        _ = (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by
            rw [sq, ← hsub_cast]; ring
    rw [abs_of_nonneg hlb_diff]; exact hub_diff
  have htel_inv : ∀ n : ℕ, 3 ≤ n →
      (∑ a ∈ Finset.Ico 3 n, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ))) =
        1 / 2 - 1 / ((n - 1 : ℕ) : ℝ) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ihn =>
      rw [Finset.sum_Ico_succ_top hn, ihn, show n + 1 - 1 = n by omega]; ring
  have htel_log : ∀ n : ℕ, 3 ≤ n →
      (∑ a ∈ Finset.Ico 3 n,
        ((Real.log ((a + 1 : ℕ) : ℝ)) ^ m - (Real.log (a : ℝ)) ^ m)) =
        (Real.log (n : ℝ)) ^ m - (Real.log 3) ^ m := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ihn => rw [Finset.sum_Ico_succ_top hn, ihn]; ring
  have hsum_diff : |((Real.log (N : ℝ)) ^ m - (Real.log 3) ^ m) -
      (m : ℝ) * ∑ a ∈ Finset.Ico 3 N,
        (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)| ≤
      (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) := by
    rw [← htel_log N hN3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun a ↦
      (m : ℝ) ^ 2 * (Real.log x) ^ (m - 1) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)))
      fun a ha ↦ ?_).trans ?_
    · simpa only [mul_div_assoc] using hstep_log a ha
    · rw [← Finset.mul_sum, htel_inv N hN3]
      refine mul_le_of_le_one_right (by positivity) ?_
      have : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
      linarith
  have hlog3_le : (Real.log 3) ^ m ≤ 2 * (m : ℝ) * (Real.log x) ^ (m - 1) := by
    have hl3_lt2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    calc (Real.log 3) ^ m = (Real.log 3) ^ (m - 1) * Real.log 3 := by
          conv_lhs => rw [← Nat.sub_add_cancel hm]; rw [pow_succ]
      _ ≤ (Real.log x) ^ (m - 1) * 2 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith)
            (Real.log_le_log (by norm_num) hx) _) hl3_lt2 (by linarith) (by positivity)
      _ ≤ 2 * (m : ℝ) * (Real.log x) ^ (m - 1) := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) (m - 1)]
  have hlogx_sub_N : (Real.log x) ^ m - (Real.log (N : ℝ)) ^ m ≤
      (m : ℝ) * (Real.log x) ^ (m - 1) := by
    rw [← geom_sum₂_mul (Real.log x) (Real.log (N : ℝ)) m]
    have hlogN_pos : 1 ≤ Real.log (N : ℝ) :=
      hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hN_le
    have hdiff_le1 : Real.log x - Real.log (N : ℝ) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by positivity)]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans
        (by rw [sub_le_iff_le_add]; exact (div_le_iff₀ (by positivity)).mpr (by linarith))
    have hs_le : (∑ i ∈ Finset.range m,
        (Real.log x) ^ i * (Real.log (N : ℝ)) ^ (m - 1 - i)) ≤
        (m : ℝ) * (Real.log x) ^ (m - 1) := by
      calc ∑ i ∈ Finset.range m, (Real.log x) ^ i * (Real.log (N : ℝ)) ^ (m - 1 - i)
          ≤ ∑ _i ∈ Finset.range m, (Real.log x) ^ (m - 1) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hi_le : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
              calc (Real.log x) ^ i * (Real.log (N : ℝ)) ^ (m - 1 - i)
                  ≤ (Real.log x) ^ i * (Real.log x) ^ (m - 1 - i) :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by linarith) hlogN_le _) (by positivity)
                _ = (Real.log x) ^ (m - 1) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
        _ = (m : ℝ) * (Real.log x) ^ (m - 1) := by simp
    exact (mul_le_mul hs_le hdiff_le1 (by linarith) (by positivity)).trans_eq (mul_one _)
  have hlogN_nn : 0 ≤ (Real.log x) ^ m - (Real.log (N : ℝ)) ^ m :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN1))
      (Real.log_le_log (by positivity) hN_le) m)
  have htri : |(m : ℝ) * (∑ a ∈ Finset.Ico 3 N,
      (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) - (Real.log x) ^ m| ≤
      |((Real.log (N : ℝ)) ^ m - (Real.log 3) ^ m) -
        (m : ℝ) * ∑ a ∈ Finset.Ico 3 N,
          (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)| +
        (Real.log 3) ^ m + ((Real.log x) ^ m - (Real.log (N : ℝ)) ^ m) := by
    rw [abs_sub_comm _ ((Real.log x) ^ m)]
    have h1 := abs_add_le (((Real.log x) ^ m - (Real.log (N : ℝ)) ^ m) + (Real.log 3) ^ m)
      (((Real.log (N : ℝ)) ^ m - (Real.log 3) ^ m) -
        (m : ℝ) * ∑ a ∈ Finset.Ico 3 N, (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ))
    have h2 : |((Real.log x) ^ m - (Real.log (N : ℝ)) ^ m) + (Real.log 3) ^ m| =
        ((Real.log x) ^ m - (Real.log (N : ℝ)) ^ m) + (Real.log 3) ^ m :=
      abs_of_nonneg (add_nonneg hlogN_nn (by positivity))
    rw [show ((Real.log x) ^ m - (Real.log (N : ℝ)) ^ m + (Real.log 3) ^ m) +
      ((Real.log (N : ℝ)) ^ m - (Real.log 3) ^ m -
        (m : ℝ) * ∑ a ∈ Finset.Ico 3 N, (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) =
      (Real.log x) ^ m - (m : ℝ) * ∑ a ∈ Finset.Ico 3 N,
        (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ) by ring, h2] at h1
    linarith
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) (m - 1)]

private theorem exists_summatory_deltaR_pow_approx (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      |PaperLib.ArithmeticFunction.summatory (deltaR ^ m) x -
          ((Real.pi / 4) ^ m / ((m - 1).factorial : ℝ)) * x * (Real.log x) ^ (m - 1)| ≤
        C * (if m = 1 then Real.sqrt x else x * (Real.log x) ^ (m - 2)) := by
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hexp_lt3).le
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨8, by norm_num, fun x hx ↦ ?_⟩
    simpa using abs_summatory_deltaR_sub_le (by linarith : 0 ≤ x)
  | succ m hm ih =>
    obtain ⟨Cm, hCm_pos, hCm⟩ := ih
    simp_rw [ite_eq_right (by omega : m + 1 ≠ 1), show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 1 = m by omega]
    set Lm : ℝ := (Real.pi / 4) ^ m / ((m - 1).factorial : ℝ)
    have hLm_nn : 0 ≤ Lm := by positivity
    let Fm : ℝ → ℝ := PaperLib.ArithmeticFunction.summatory (deltaR ^ m)
    have hFm_nn : ∀ u : ℝ, 0 ≤ Fm u := fun _ ↦
      Finset.sum_nonneg fun n _ ↦ deltaR_pow_nonneg m n
    let M₀ : ℝ := Fm 3 + Lm + Cm + 1
    have hM₀_pos : 0 < M₀ := by dsimp [M₀]; have := hFm_nn 3; positivity
    have hFm_ub : ∀ {x : ℝ}, 3 ≤ x → ∀ {a : ℕ}, 1 ≤ a → (a : ℝ) ≤ x →
        Fm a ≤ M₀ * (a : ℝ) * (Real.log x) ^ (m - 1) := by
      intro x hx a ha1 hax
      have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx)
      have ha_pos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      by_cases ha3 : a < 3
      · have hle3 : Fm a ≤ Fm 3 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono (by exact_mod_cast ha3.le : (a : ℝ) ≤ 3)))
          fun _ _ _ ↦ deltaR_pow_nonneg m _
        have h1pow : (1 : ℝ) ≤ (Real.log x) ^ (m - 1) := one_le_pow₀ hlogx1
        calc Fm a ≤ Fm 3 * 1 * 1 := by linarith
          _ ≤ M₀ * (a : ℝ) * (Real.log x) ^ (m - 1) := by
              refine mul_le_mul (mul_le_mul (by dsimp [M₀]; linarith) ha_pos zero_le_one
                hM₀_pos.le) h1pow zero_le_one (mul_nonneg hM₀_pos.le (by positivity))
      · have ha3R : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 3 ≤ a)
        have hloga1 : 1 ≤ Real.log (a : ℝ) := hlog3.trans (Real.log_le_log (by norm_num) ha3R)
        have hloga_le : Real.log (a : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hax
        have hbd := (le_abs_self _).trans (hCm (a : ℝ) ha3R)
        have herr_le :
            (if m = 1 then Real.sqrt (a : ℝ) else (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 2)) ≤
              (a : ℝ) * (Real.log x) ^ (m - 1) := by
          split_ifs with hm1_eq
          · subst hm1_eq; simp only [Nat.sub_self, pow_zero, mul_one]
            exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
          · exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (by linarith) hloga_le (m - 2)).trans
                (pow_le_pow_right₀ hlogx1 (by omega))) (by positivity)
        have hmain_le : Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1) ≤
            Lm * (a : ℝ) * (Real.log x) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hloga_le _) (by positivity)
        calc Fm a ≤ Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1) +
              Cm * (if m = 1 then Real.sqrt (a : ℝ)
                else (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 2)) := by linarith
          _ ≤ (Lm + Cm) * (a : ℝ) * (Real.log x) ^ (m - 1) := by
              have := mul_le_mul_of_nonneg_left herr_le hCm_pos.le
              nlinarith
          _ ≤ M₀ * (a : ℝ) * (Real.log x) ^ (m - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by dsimp [M₀]; linarith [hFm_nn 3]) (by positivity)) (by positivity)
    let Cnext : ℝ := 24 * M₀ + (Real.pi / 4) * (3 * M₀ + 4 * Cm + 4 * Lm * (m : ℝ)) + 1
    refine ⟨Cnext, by dsimp [Cnext]; positivity, fun x hx ↦ ?_⟩
    have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx)
    set N := ⌊x⌋₊
    have hN3 : 3 ≤ N := Nat.le_floor hx
    have hN1 : 1 ≤ N := by omega
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hFm_nat : ∀ k : ℕ, Fm (k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (deltaR ^ m) j := fun k ↦ by
      simp [Fm]
    have hconv_eq : PaperLib.ArithmeticFunction.summatory (deltaR ^ (m + 1)) x =
        ∑ a ∈ Finset.Icc 1 N,
          (deltaR ^ m) a * PaperLib.ArithmeticFunction.summatory deltaR (x / a) := by
      rw [pow_succ, PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory]
    have hstepA : |PaperLib.ArithmeticFunction.summatory (deltaR ^ (m + 1)) x -
        (Real.pi / 4) * x * ∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)| ≤
        8 * Real.sqrt x * ∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / Real.sqrt (a : ℝ) := by
      rw [hconv_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      have hd_nn := deltaR_pow_nonneg m a
      rw [show (deltaR ^ m) a * PaperLib.ArithmeticFunction.summatory deltaR (x / (a : ℝ)) -
          (Real.pi / 4) * x * ((deltaR ^ m) a / (a : ℝ)) =
          (deltaR ^ m) a * (PaperLib.ArithmeticFunction.summatory deltaR (x / (a : ℝ)) -
            (Real.pi / 4) * (x / (a : ℝ))) by ring, abs_mul, abs_of_nonneg hd_nn]
      exact (mul_le_mul_of_nonneg_left (abs_summatory_deltaR_sub_le (by positivity)) hd_nn).trans_eq
        (by rw [Real.sqrt_div (by linarith : 0 ≤ x)]; ring)
    have hstepB : 8 * Real.sqrt x * (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / Real.sqrt (a : ℝ)) ≤
        24 * M₀ * (x * (Real.log x) ^ (m - 1)) := by
      have hbyparts : (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / Real.sqrt (a : ℝ)) =
          Fm N * (1 / Real.sqrt (N : ℝ)) +
            ∑ a ∈ Finset.Ico 1 N, Fm a * (1 / Real.sqrt (a : ℝ) -
              1 / Real.sqrt ((a + 1 : ℕ) : ℝ)) := by
        simpa only [div_eq_mul_inv, one_div, one_mul, hFm_nat] using
          sum_Icc_by_parts (fun a ↦ (deltaR ^ m) a) (fun a ↦ 1 / Real.sqrt (a : ℝ)) hN1
      have hN_term : Fm N * (1 / Real.sqrt (N : ℝ)) ≤
          M₀ * Real.sqrt x * (Real.log x) ^ (m - 1) := by
        have h1 := mul_le_mul_of_nonneg_right (hFm_ub hx hN1 hN_le)
          (by positivity : 0 ≤ 1 / Real.sqrt (N : ℝ))
        refine h1.trans ?_
        have hsqN : (N : ℝ) * (1 / Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) := by
          have hp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hp.ne']; exact (Real.sq_sqrt (Nat.cast_nonneg N)).symm
        rw [show M₀ * (N : ℝ) * (Real.log x) ^ (m - 1) * (1 / Real.sqrt (N : ℝ)) =
          M₀ * ((N : ℝ) * (1 / Real.sqrt (N : ℝ))) * (Real.log x) ^ (m - 1) by ring, hsqN]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hN_le) hM₀_pos.le) (by positivity)
      have hsum_term : (∑ a ∈ Finset.Ico 1 N, Fm a * (1 / Real.sqrt (a : ℝ) -
          1 / Real.sqrt ((a + 1 : ℕ) : ℝ))) ≤
          2 * M₀ * Real.sqrt x * (Real.log x) ^ (m - 1) := by
        have hterm_le : ∀ a ∈ Finset.Ico 1 N,
            Fm a * (1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt ((a + 1 : ℕ) : ℝ)) ≤
              M₀ * (Real.log x) ^ (m - 1) * ((1 : ℝ) / Real.sqrt (a : ℝ)) := fun a ha ↦ by
          obtain ⟨ha1, haN⟩ := Finset.mem_Ico.mp ha
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
          have hsqa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
          have hsqa1 : 0 < Real.sqrt ((a + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hdiff_nn : 0 ≤ 1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt ((a + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hsqa
              (Real.sqrt_le_sqrt (by push_cast; linarith)))
          have hdiff_le : 1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt ((a + 1 : ℕ) : ℝ) ≤
              1 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
            have hid : 1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt ((a + 1 : ℕ) : ℝ) =
                1 / (Real.sqrt (a : ℝ) * Real.sqrt ((a + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((a + 1 : ℕ) : ℝ) + Real.sqrt (a : ℝ))) := by
              have hmul : (Real.sqrt ((a + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) *
                  (Real.sqrt ((a + 1 : ℕ) : ℝ) + Real.sqrt (a : ℝ)) = 1 := by
                rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt ha_pos.le]
                push_cast; ring
              field_simp [hsqa.ne', hsqa1.ne', (by positivity : 0 < √↑(a + 1) + √↑a).ne']
              linarith
            rw [hid]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have hge1 : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a + 1 : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by push_cast; linarith)
            calc (a : ℝ) * Real.sqrt (a : ℝ)
                = Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) := by
                  rw [Real.mul_self_sqrt ha_pos.le]
              _ ≤ Real.sqrt (a : ℝ) * Real.sqrt ((a + 1 : ℕ) : ℝ) *
                    (Real.sqrt ((a + 1 : ℕ) : ℝ) + Real.sqrt (a : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hge1 hsqa.le)
                    (by linarith [hsqa1]) hsqa.le (by positivity)
          have ha_le_x : (a : ℝ) ≤ x := (by exact_mod_cast haN.le : (a : ℝ) ≤ N).trans hN_le
          calc Fm a * (1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt ((a + 1 : ℕ) : ℝ))
              ≤ (M₀ * (a : ℝ) * (Real.log x) ^ (m - 1)) * (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) :=
                mul_le_mul (hFm_ub hx ha1 ha_le_x) hdiff_le hdiff_nn (by positivity)
            _ = M₀ * (Real.log x) ^ (m - 1) * ((1 : ℝ) / Real.sqrt (a : ℝ)) := by
                field_simp [ha_pos.ne', hsqa.ne']
        have hsub_Icc : Finset.Ico 1 N ⊆ Finset.Icc 1 N := fun z hz ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hz).1, (Finset.mem_Ico.mp hz).2.le⟩
        calc (∑ a ∈ Finset.Ico 1 N, Fm a * (1 / Real.sqrt (a : ℝ) -
                1 / Real.sqrt ((a + 1 : ℕ) : ℝ)))
            ≤ M₀ * (Real.log x) ^ (m - 1) * ∑ a ∈ Finset.Ico 1 N, (1 : ℝ) / Real.sqrt (a : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
          _ ≤ M₀ * (Real.log x) ^ (m - 1) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (a : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc
                fun _ _ _ ↦ by positivity) (by positivity)
          _ ≤ M₀ * (Real.log x) ^ (m - 1) * (2 * Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt N) (by positivity)
          _ ≤ 2 * M₀ * Real.sqrt x * (Real.log x) ^ (m - 1) := by
              have := Real.sqrt_le_sqrt hN_le
              have : 0 ≤ M₀ * (Real.log x) ^ (m - 1) := by positivity
              nlinarith
      have htot : (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / Real.sqrt (a : ℝ)) ≤
          3 * M₀ * Real.sqrt x * (Real.log x) ^ (m - 1) := by linarith
      calc 8 * Real.sqrt x * ∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / Real.sqrt (a : ℝ)
          ≤ 8 * Real.sqrt x * (3 * M₀ * Real.sqrt x * (Real.log x) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = 24 * M₀ * ((Real.sqrt x * Real.sqrt x) * (Real.log x) ^ (m - 1)) := by ring
        _ = 24 * M₀ * (x * (Real.log x) ^ (m - 1)) := by rw [Real.mul_self_sqrt (by linarith)]
    have hstepC : |(∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) -
        (Lm / (m : ℝ)) * (Real.log x) ^ m| ≤
        (3 * M₀ + 4 * Cm + 4 * Lm * (m : ℝ)) * (Real.log x) ^ (m - 1) := by
      have hbyparts : (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) =
          Fm N / (N : ℝ) + ∑ a ∈ Finset.Ico 1 N, Fm a / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) := by
        rw [show (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) =
            ∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a * (1 / (a : ℝ)) by simp [div_eq_mul_inv],
          sum_Icc_by_parts _ _ hN1]
        congr 1; · rw [hFm_nat]; ring
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ico.mp ha).1
        have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
        rw [hFm_nat, show (1 : ℝ) / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) =
          1 / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) by field_simp; push_cast; ring]
        ring
      have hsplit13 : Finset.Ico 1 N = Finset.Ico 1 3 ∪ Finset.Ico 3 N :=
        (Finset.Ico_union_Ico_eq_Ico (by decide) hN3).symm
      rw [hbyparts, hsplit13, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 3 N)]
      have hFN : |Fm N / (N : ℝ)| ≤ M₀ * (Real.log x) ^ (m - 1) := by
        rw [abs_of_nonneg (div_nonneg (hFm_nn N) (Nat.cast_nonneg N)),
          div_le_iff₀ (by exact_mod_cast (by omega : 0 < N))]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hFm_ub hx hN1 hN_le
      have hIco13 : |∑ a ∈ Finset.Ico (1 : ℕ) 3, Fm (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))| ≤
          2 * M₀ * (Real.log x) ^ (m - 1) := by
        have hsum_nn : 0 ≤ ∑ a ∈ Finset.Ico (1 : ℕ) 3,
            Fm (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) :=
          Finset.sum_nonneg fun a _ ↦ div_nonneg (hFm_nn (a : ℝ)) (by positivity)
        rw [abs_of_nonneg hsum_nn]
        have h13 : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
        rw [h13, Finset.sum_pair (by decide)]
        have h1 := hFm_ub hx (a := 1) le_rfl (by norm_num; linarith)
        have h2 := hFm_ub hx (a := 2) (by decide) (by norm_num; linarith)
        have hlog_nn : 0 ≤ M₀ * (Real.log x) ^ (m - 1) := by positivity
        norm_num at h1 h2 ⊢
        have h2' : Fm 2 ≤ 2 * (M₀ * (Real.log x) ^ (m - 1)) := by linarith [h2]
        linarith
      have hrem3 : |∑ a ∈ Finset.Ico 3 N,
          (Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)) /
            ((a : ℝ) * ((a + 1 : ℕ) : ℝ))| ≤ 4 * Cm * (Real.log x) ^ (m - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          simp only [Nat.sub_self, pow_zero, mul_one]
          have hterm1 : ∀ a ∈ Finset.Ico 3 N,
              |(Fm a - Lm * (a : ℝ)) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))| ≤
                2 * Cm * (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ)) := by
            intro a ha
            obtain ⟨ha3, _⟩ := Finset.mem_Ico.mp ha
            have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
            have ha_m1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < a - 1)
            have hsq1 : 0 < Real.sqrt ((a - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ha_m1_pos
            have hsq2 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
            have hb := hCm (a : ℝ) (by exact_mod_cast ha3)
            simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hb
            have hden_pos : (0 : ℝ) < (a : ℝ) * ((a + 1 : ℕ) : ℝ) := by positivity
            rw [abs_div, abs_of_pos hden_pos]
            refine (div_le_div_of_nonneg_right hb hden_pos.le).trans ?_
            have htel_step : Real.sqrt (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) ≤
                2 * (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ)) := by
              have hid : 1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ) =
                  1 / (Real.sqrt ((a - 1 : ℕ) : ℝ) * Real.sqrt (a : ℝ) *
                    (Real.sqrt (a : ℝ) + Real.sqrt ((a - 1 : ℕ) : ℝ))) := by
                have hmul : (Real.sqrt (a : ℝ) - Real.sqrt ((a - 1 : ℕ) : ℝ)) *
                    (Real.sqrt (a : ℝ) + Real.sqrt ((a - 1 : ℕ) : ℝ)) = 1 := by
                  rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt ha_pos.le, Real.sq_sqrt ha_m1_pos.le,
                    Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring
                field_simp [hsq1.ne', hsq2.ne', (by positivity : 0 < √↑a + √↑(a - 1)).ne']
                linarith
              rw [hid, mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]
              have hle_sq : Real.sqrt ((a - 1 : ℕ) : ℝ) ≤ Real.sqrt (a : ℝ) :=
                Real.sqrt_le_sqrt (by rw [Nat.cast_sub (by omega : 1 ≤ a)]; linarith)
              have hprod_le : Real.sqrt ((a - 1 : ℕ) : ℝ) * Real.sqrt (a : ℝ) *
                  (Real.sqrt (a : ℝ) + Real.sqrt ((a - 1 : ℕ) : ℝ)) ≤
                  2 * (a : ℝ) * Real.sqrt (a : ℝ) := by
                calc Real.sqrt ((a - 1 : ℕ) : ℝ) * Real.sqrt (a : ℝ) *
                      (Real.sqrt (a : ℝ) + Real.sqrt ((a - 1 : ℕ) : ℝ))
                    ≤ Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) * (2 * Real.sqrt (a : ℝ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_right hle_sq hsq2.le) (by linarith)
                        (by positivity) (by positivity)
                  _ = 2 * (a : ℝ) * Real.sqrt (a : ℝ) := by
                      rw [Real.mul_self_sqrt ha_pos.le]; ring
              calc Real.sqrt (a : ℝ) * (Real.sqrt ((a - 1 : ℕ) : ℝ) * Real.sqrt (a : ℝ) *
                    (Real.sqrt (a : ℝ) + Real.sqrt ((a - 1 : ℕ) : ℝ)))
                  ≤ Real.sqrt (a : ℝ) * (2 * (a : ℝ) * Real.sqrt (a : ℝ)) :=
                    mul_le_mul_of_nonneg_left hprod_le hsq2.le
                _ = 2 * (a : ℝ) * (a : ℝ) := by
                    rw [show √↑a * (2 * ↑a * √↑a) = 2 * ↑a * (√↑a * √↑a) by ring,
                      Real.mul_self_sqrt ha_pos.le]
                _ ≤ 2 * ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) := by push_cast; nlinarith
            calc Cm * Real.sqrt (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))
                = Cm * (Real.sqrt (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))) := by ring
              _ ≤ Cm * (2 * (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ))) :=
                  mul_le_mul_of_nonneg_left htel_step hCm_pos.le
              _ = 2 * Cm * (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ)) := by ring
          have htel_sum : ∀ n : ℕ, 3 ≤ n →
              (∑ a ∈ Finset.Ico 3 n,
                (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ))) =
                1 / Real.sqrt 2 - 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ n hn ihn =>
              rw [Finset.sum_Ico_succ_top hn, ihn, show n + 1 - 1 = n by omega]; ring
          calc ∑ a ∈ Finset.Ico 3 N,
                |(Fm a - Lm * (a : ℝ)) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))|
              ≤ 2 * Cm * ∑ a ∈ Finset.Ico 3 N,
                  (1 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 1 / Real.sqrt (a : ℝ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm1
            _ = 2 * Cm * (1 / Real.sqrt 2 - 1 / Real.sqrt ((N - 1 : ℕ) : ℝ)) := by
                rw [htel_sum N hN3]
            _ ≤ 4 * Cm := by
                have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
                have : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsq2_ge1 (by positivity)
                have : 0 ≤ 1 / Real.sqrt ((N - 1 : ℕ) : ℝ) := by positivity
                nlinarith
        · have hterm_m : ∀ a ∈ Finset.Ico 3 N,
              |(Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)) /
                ((a : ℝ) * ((a + 1 : ℕ) : ℝ))| ≤
                Cm * (Real.log x) ^ (m - 2) * ((1 : ℝ) / (a : ℝ)) := by
            intro a ha
            obtain ⟨ha3, haN⟩ := Finset.mem_Ico.mp ha
            have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
            have hden_pos : (0 : ℝ) < (a : ℝ) * ((a + 1 : ℕ) : ℝ) := by positivity
            have hb := hCm (a : ℝ) (by exact_mod_cast ha3)
            rw [ite_eq_right hm_eq1] at hb
            have hloga_le : Real.log (a : ℝ) ≤ Real.log x :=
              Real.log_le_log ha_pos ((by exact_mod_cast haN.le : (a : ℝ) ≤ N).trans hN_le)
            have hloga_nn : 0 ≤ Real.log (a : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
            rw [abs_div, abs_of_pos hden_pos]
            calc |Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)| /
                  ((a : ℝ) * ((a + 1 : ℕ) : ℝ))
                ≤ Cm * ((a : ℝ) * (Real.log (a : ℝ)) ^ (m - 2)) /
                    ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) :=
                  div_le_div_of_nonneg_right hb hden_pos.le
              _ = Cm * (Real.log (a : ℝ)) ^ (m - 2) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
                  field_simp [ha_pos.ne']
              _ ≤ Cm * (Real.log x) ^ (m - 2) * ((1 : ℝ) / (a : ℝ)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hloga_nn hloga_le _) hCm_pos.le)
                    (one_div_le_one_div_of_le ha_pos (by push_cast; linarith))
                    (by positivity) (by positivity)
          have hharm : (∑ a ∈ Finset.Ico 3 N, (1 : ℝ) / (a : ℝ)) ≤ 3 * Real.log x := by
            have hsub : Finset.Ico 3 N ⊆ Finset.Icc 1 N := fun z hz ↦
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hz).1; omega,
                (Finset.mem_Ico.mp hz).2.le⟩
            have h1 :=
              PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le hN1
            have hγ : Real.eulerMascheroniConstant < 1 :=
              Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
            have hN_inv : (1 : ℝ) / (N : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast hN1) (by positivity)
            have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
              Real.log_le_log (by positivity) hN_le
            have hsum_le : (∑ a ∈ Finset.Ico 3 N, (1 : ℝ) / (a : ℝ)) ≤
                ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            linarith
          calc ∑ a ∈ Finset.Ico 3 N,
                |(Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)) /
                  ((a : ℝ) * ((a + 1 : ℕ) : ℝ))|
              ≤ Cm * (Real.log x) ^ (m - 2) * ∑ a ∈ Finset.Ico 3 N, (1 : ℝ) / (a : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_m
            _ ≤ Cm * (Real.log x) ^ (m - 2) * (3 * Real.log x) :=
                mul_le_mul_of_nonneg_left hharm (by positivity)
            _ = 3 * Cm * ((Real.log x) ^ (m - 2) * Real.log x) := by ring
            _ = 3 * Cm * (Real.log x) ^ (m - 1) := by
                rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
            _ ≤ 4 * Cm * (Real.log x) ^ (m - 1) := by
                nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) (m - 1)]
      have hmain3 : |Lm * (∑ a ∈ Finset.Ico 3 N,
          (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) -
          (Lm / (m : ℝ)) * (Real.log x) ^ m| ≤
          4 * Lm * (m : ℝ) * (Real.log x) ^ (m - 1) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have htot_m := log_sum_Ico_approx m hm hx
        have hdiv_m := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left htot_m hLm_nn) hm_pos.le
        have hlhs_eq : Lm * |(m : ℝ) * (∑ a ∈ Finset.Ico 3 N,
            (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) - (Real.log x) ^ m| / (m : ℝ) =
            |Lm * (∑ a ∈ Finset.Ico 3 N,
              (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)) -
              (Lm / (m : ℝ)) * (Real.log x) ^ m| := by
          conv_lhs =>
            rw [mul_div_right_comm, ← abs_of_nonneg (div_nonneg hLm_nn hm_pos.le), ← abs_mul]
          congr 1; field_simp [hm_pos.ne']
        rw [hlhs_eq] at hdiv_m
        refine hdiv_m.trans_eq ?_; field_simp [hm_pos.ne']
      have hsplit_main : (∑ a ∈ Finset.Ico 3 N, Fm a / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))) =
          (∑ a ∈ Finset.Ico 3 N,
            (Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)) /
              ((a : ℝ) * ((a + 1 : ℕ) : ℝ))) +
            Lm * ∑ a ∈ Finset.Ico 3 N,
              (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := by
          exact_mod_cast (by have := (Finset.mem_Ico.mp ha).1; omega : 0 < a)
        field_simp [ha_pos.ne']; ring
      rw [hsplit_main]
      set T1 := Fm N / (N : ℝ)
      set T2 := ∑ a ∈ Finset.Ico (1 : ℕ) 3, Fm (a : ℝ) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))
      set T3 := ∑ a ∈ Finset.Ico 3 N,
        (Fm a - Lm * (a : ℝ) * (Real.log (a : ℝ)) ^ (m - 1)) / ((a : ℝ) * ((a + 1 : ℕ) : ℝ))
      set T4 := Lm * ∑ a ∈ Finset.Ico 3 N,
        (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ) - (Lm / (m : ℝ)) * (Real.log x) ^ m
      have htri4 : |T1 + (T2 + (T3 + (Lm * ∑ a ∈ Finset.Ico 3 N,
          (Real.log (a : ℝ)) ^ (m - 1) / ((a + 1 : ℕ) : ℝ)))) -
          (Lm / (m : ℝ)) * (Real.log x) ^ m| ≤ |T1| + |T2| + |T3| + |T4| := by
        rw [show T1 + (T2 + (T3 + _)) - (Lm / (m : ℝ)) * (Real.log x) ^ m =
          T1 + T2 + T3 + T4 by dsimp [T4]; ring]
        have h1 := abs_add_le (T1 + T2 + T3) T4
        have h2 := abs_add_le (T1 + T2) T3
        have h3 := abs_add_le T1 T2
        linarith
      refine htri4.trans ?_
      calc |T1| + |T2| + |T3| + |T4|
          ≤ M₀ * (Real.log x) ^ (m - 1) + 2 * M₀ * (Real.log x) ^ (m - 1) +
              4 * Cm * (Real.log x) ^ (m - 1) +
              4 * Lm * (m : ℝ) * (Real.log x) ^ (m - 1) :=
            add_le_add (add_le_add (add_le_add hFN hIco13) hrem3) hmain3
        _ = (3 * M₀ + 4 * Cm + 4 * Lm * (m : ℝ)) * (Real.log x) ^ (m - 1) := by ring
    have hcoeff_next : (Real.pi / 4) * (Lm / (m : ℝ)) =
        (Real.pi / 4) ^ (m + 1) / ((m).factorial : ℝ) := by
      dsimp [Lm]
      have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
      rw [hfac, pow_succ]; ring
    have hstepC_x := mul_le_mul_of_nonneg_left hstepC
      (by positivity : 0 ≤ (Real.pi / 4) * x)
    have hstepC_x' : |(Real.pi / 4) * x * (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) -
        ((Real.pi / 4) ^ (m + 1) / (m.factorial : ℝ)) * x * (Real.log x) ^ m| ≤
        (Real.pi / 4) * x * ((3 * M₀ + 4 * Cm + 4 * Lm * (m : ℝ)) * (Real.log x) ^ (m - 1)) := by
      refine (le_of_eq ?_).trans hstepC_x
      rw [show (Real.pi / 4) * x * (∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) -
          ((Real.pi / 4) ^ (m + 1) / (m.factorial : ℝ)) * x * (Real.log x) ^ m =
          ((Real.pi / 4) * x) * ((∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ)) -
            (Lm / (m : ℝ)) * (Real.log x) ^ m) by rw [← hcoeff_next]; ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.pi / 4) * x)]
    have hfinal := (abs_sub_le
      (PaperLib.ArithmeticFunction.summatory (deltaR ^ (m + 1)) x)
      ((Real.pi / 4) * x * ∑ a ∈ Finset.Icc 1 N, (deltaR ^ m) a / (a : ℝ))
      (((Real.pi / 4) ^ (m + 1) / (m.factorial : ℝ)) * x * (Real.log x) ^ m)).trans
      (add_le_add (hstepA.trans hstepB) hstepC_x')
    refine hfinal.trans ?_
    dsimp [Cnext]
    nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) (m - 1)]

private theorem abs_log_pow_sub_le {m : ℕ} (hm : 2 ≤ m) {x d : ℝ}
    (hx : 1 ≤ x) (hd1 : 1 ≤ d) (hdx : d ≤ x) :
    |(Real.log (x / d)) ^ (m - 1) - (Real.log x) ^ (m - 1)| ≤
      4 * (m : ℝ) * (Real.log x) ^ (m - 2) * d ^ (1 / 4 : ℝ) := by
  have hd_pos : 0 < d := by linarith
  have hxd_pos : 0 < x / d := div_pos (by linarith) hd_pos
  have hxd_ge1 : 1 ≤ x / d := (one_le_div hd_pos).mpr hdx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log (x / d) ≤ Real.log x :=
    Real.log_le_log hxd_pos (div_le_self (by linarith) hd1)
  have hlogd : Real.log d ≤ 4 * d ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < d ^ (1 / 4 : ℝ))
    rw [Real.log_rpow hd_pos] at h; linarith
  have hnn_diff : 0 ≤ (Real.log x) ^ (m - 1) - (Real.log (x / d)) ^ (m - 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Real.log_nonneg hxd_ge1) hlog_le _)
  have hsub_log : Real.log x - Real.log (x / d) = Real.log d := by
    rw [Real.log_div (by linarith) hd_pos.ne', sub_sub_cancel]
  rw [abs_sub_comm, abs_of_nonneg hnn_diff,
    ← geom_sum₂_mul (Real.log x) (Real.log (x / d)) (m - 1), hsub_log]
  have hs : (∑ i ∈ Finset.range (m - 1),
      (Real.log x) ^ i * (Real.log (x / d)) ^ (m - 1 - 1 - i)) ≤
      (m : ℝ) * (Real.log x) ^ (m - 2) := by
    calc ∑ i ∈ Finset.range (m - 1), (Real.log x) ^ i * (Real.log (x / d)) ^ (m - 1 - 1 - i)
        ≤ ∑ _i ∈ Finset.range (m - 1), (Real.log x) ^ (m - 2) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi_le : i ≤ m - 2 := by have := Finset.mem_range.mp hi; omega
            calc (Real.log x) ^ i * (Real.log (x / d)) ^ (m - 1 - 1 - i)
                ≤ (Real.log x) ^ i * (Real.log x) ^ (m - 2 - i) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Real.log_nonneg hxd_ge1) hlog_le _) (pow_nonneg hlogx_nn i)
              _ = (Real.log x) ^ (m - 2) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
      _ = ((m - 1 : ℕ) : ℝ) * (Real.log x) ^ (m - 2) := by simp
      _ ≤ (m : ℝ) * (Real.log x) ^ (m - 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (pow_nonneg hlogx_nn _)
  calc (∑ i ∈ Finset.range (m - 1), (Real.log x) ^ i * (Real.log (x / d)) ^ (m - 1 - 1 - i)) *
        Real.log d
      ≤ ((m : ℝ) * (Real.log x) ^ (m - 2)) * (4 * d ^ (1 / 4 : ℝ)) :=
        mul_le_mul hs hlogd (Real.log_nonneg hd1) (mul_nonneg (Nat.cast_nonneg m)
          (pow_nonneg hlogx_nn _))
    _ = 4 * (m : ℝ) * (Real.log x) ^ (m - 2) * d ^ (1 / 4 : ℝ) := by ring

private theorem dirichlet_hyperbola_asymptotic
    (hR : ArithmeticFunction ℝ) (Fm : ℝ → ℝ) {m : ℕ} (hm1 : 1 ≤ m)
    {Lm Cm Lh : ℝ} (hLm_pos : 0 < Lm) (hCm_pos : 0 < Cm) (hLh_pos : 0 < Lh)
    (hFm_nn : ∀ u : ℝ, 0 ≤ Fm u)
    (hFm_mono3 : ∀ u : ℝ, u < 3 → Fm u ≤ Fm 3)
    (hCm : ∀ u : ℝ, 3 ≤ u →
      |Fm u - Lm * u * (Real.log u) ^ (m - 1)| ≤
        Cm * (if m = 1 then Real.sqrt u else u * (Real.log u) ^ (m - 2)))
    (hsum_34 : Summable (fun d : ℕ ↦ |hR d| / (d : ℝ) ^ (3 / 4 : ℝ)))
    (hsum_1 : Summable (fun d : ℕ ↦ |hR d| / (d : ℝ)))
    (hLh_eq : ∑' d : ℕ, hR d / (d : ℝ) = Lh) :
    (fun x : ℝ ↦ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, hR d * Fm (x / (d : ℝ)))
      ~[Filter.atTop] (fun x : ℝ ↦ x * ((Lm * Lh) * (Real.log x) ^ (m - 1))) := by
  have hnorm_div_nat : ∀ d : ℕ, ‖hR d / (d : ℝ)‖ = |hR d| / (d : ℝ) := fun d ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
  have hsum_1_signed : Summable (fun d : ℕ ↦ hR d / (d : ℝ)) :=
    Summable.of_norm (hsum_1.congr fun d ↦ (hnorm_div_nat d).symm)
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hexp_lt3).le
  let M₁ : ℝ := Fm 3 + Lm + Cm + 1
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; have := hFm_nn 3; positivity
  have hFm_global : ∀ {x u : ℝ}, 9 ≤ x → 1 ≤ u → u ≤ x →
      Fm u ≤ M₁ * u * (Real.log x) ^ (m - 1) := by
    intro x u hx hu1 hux
    have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
    by_cases hu3 : u < 3
    · have hle : Fm u ≤ Fm 3 := hFm_mono3 u hu3
      calc Fm u ≤ Fm 3 * 1 * 1 := by linarith
        _ ≤ M₁ * u * (Real.log x) ^ (m - 1) :=
            mul_le_mul (mul_le_mul (by dsimp [M₁]; linarith) hu1 zero_le_one hM₁_pos.le)
              (one_le_pow₀ hlogx1) zero_le_one (by positivity)
    · push Not at hu3
      have hbd := (le_abs_self _).trans (hCm u hu3)
      have hlogu_le : Real.log u ≤ Real.log x := Real.log_le_log (by linarith) hux
      have herr_le : (if m = 1 then Real.sqrt u else u * (Real.log u) ^ (m - 2)) ≤
          u * (Real.log x) ^ (m - 1) := by
        split_ifs with hm_eq1
        · rw [hm_eq1, Nat.sub_self, pow_zero, mul_one]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        · exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (Real.log_nonneg hu1) hlogu_le _).trans
              (pow_le_pow_right₀ hlogx1 (by omega))) (by linarith)
      have := mul_le_mul_of_nonneg_left herr_le hCm_pos.le
      have := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hu1) hlogu_le (m - 1)) (by positivity : 0 ≤ Lm * u)
      calc Fm u ≤ (Lm + Cm) * u * (Real.log x) ^ (m - 1) := by nlinarith
        _ ≤ M₁ * u * (Real.log x) ^ (m - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by dsimp [M₁]; linarith [hFm_nn 3]) (by linarith)) (by positivity)
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  have htail_tendsto : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, |hR (j + K)| / ((j + K : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun d : ℕ ↦ |hR d| / (d : ℝ))
  let S34 : ℝ := ∑' d : ℕ, |hR d| / (d : ℝ) ^ (3 / 4 : ℝ)
  have hS34_nn : 0 ≤ S34 := tsum_nonneg fun _ ↦ by positivity
  let ε₁ : ℝ := ε * (Lm * Lh) / (4 * (M₁ + Lm + 1))
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_tendsto ε₁ hε₁_pos
  have h_little_pow : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h_little_log : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  let C_mid : ℝ := Cm * S34 + 4 * Lm * (m : ℝ) * S34 + 1
  have hC_mid_pos : 0 < C_mid := by dsimp [C_mid]; positivity
  let ε₂ : ℝ := ε * (Lm * Lh) / (2 * C_mid)
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp h_little_pow ε₂ hε₂_pos
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp h_little_log ε₂ hε₂_pos
  filter_upwards [eventually_ge_atTop (max 9 (max (((K₀ + 1 : ℕ) : ℝ) ^ 2) (max X₁ X₂)))] with x hx
  have hx9 : 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx_K₀ : (((K₀ + 1 : ℕ) : ℝ) ^ 2) ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx_X₁ : X₁ ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hx_X₂ : X₂ ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx))
  have hlogx1 : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  set D := ⌊Real.sqrt x⌋₊
  have hsq_ge3 : 3 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD_ge_K₀ : K₀ ≤ D :=
    le_trans (Nat.le_succ K₀) (Nat.le_floor (Real.le_sqrt_of_sq_le hx_K₀))
  have hD_le_sq : (D : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hD_le_N : D ≤ ⌊x⌋₊ := Nat.floor_mono (by
    calc Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
          le_mul_of_one_le_right (Real.sqrt_nonneg x) (by linarith)
      _ = x := Real.mul_self_sqrt (by linarith))
  have hsplit_D : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 D ∪ Finset.Ioc D ⌊x⌋₊ := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_D : Disjoint (Finset.Icc 1 D) (Finset.Ioc D ⌊x⌋₊) := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    have := (Finset.mem_Icc.mp hd1).2; have := (Finset.mem_Ioc.mp hd2).1; omega
  have htail_sum_lt : (∑' j : ℕ, |hR (j + (D + 1))| / ((j + (D + 1) : ℕ) : ℝ)) < ε₁ := by
    have h := hK₀ (D + 1) (by omega)
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h
  have htail_Ioc : (∑ d ∈ Finset.Ioc D ⌊x⌋₊, |hR d| / (d : ℝ)) ≤ ε₁ := by
    let emb : ℕ ↪ ℕ := ⟨fun j ↦ j + (D + 1), fun a b hab ↦ by dsimp at hab; omega⟩
    have hsub : Finset.Ioc D ⌊x⌋₊ ⊆ (Finset.range (⌊x⌋₊ - D)).map emb := fun d hd ↦ by
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
      refine Finset.mem_map.mpr ⟨d - (D + 1), Finset.mem_range.mpr (by omega), ?_⟩
      change d - (D + 1) + (D + 1) = d; omega
    have hsum_shift : Summable (fun j : ℕ ↦ |hR (j + (D + 1))| / ((j + (D + 1) : ℕ) : ℝ)) :=
      (summable_nat_add_iff (D + 1)).mpr hsum_1
    calc (∑ d ∈ Finset.Ioc D ⌊x⌋₊, |hR d| / (d : ℝ))
        ≤ ∑ d ∈ (Finset.range (⌊x⌋₊ - D)).map emb, |hR d| / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ j ∈ Finset.range (⌊x⌋₊ - D),
            |hR (j + (D + 1))| / ((j + (D + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑' j : ℕ, |hR (j + (D + 1))| / ((j + (D + 1) : ℕ) : ℝ) :=
          hsum_shift.sum_le_tsum _ fun _ _ ↦ by positivity
      _ ≤ ε₁ := htail_sum_lt.le
  have hLh_diff : |Lh - ∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)| ≤ ε₁ := by
    have hrange : (∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) =
        ∑ d ∈ Finset.range (D + 1), hR d / (d : ℝ) := by
      have hr : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]; simp
    have hsplit_Lh : Lh = (∑ i ∈ Finset.range (D + 1), hR i / (i : ℝ)) +
        ∑' i : ℕ, hR (i + (D + 1)) / ((i + (D + 1) : ℕ) : ℝ) := by
      rw [← hLh_eq]; exact (hsum_1_signed.sum_add_tsum_nat_add (D + 1)).symm
    rw [hrange, hsplit_Lh, add_sub_cancel_left, ← Real.norm_eq_abs]
    have hn_sum : Summable (fun i : ℕ ↦ ‖hR (i + (D + 1)) / ((i + (D + 1) : ℕ) : ℝ)‖) :=
      ((summable_nat_add_iff (D + 1)).mpr hsum_1).congr fun i ↦ (hnorm_div_nat (i + (D + 1))).symm
    refine (norm_tsum_le_tsum_norm hn_sum).trans ?_
    exact (tsum_congr fun i ↦ hnorm_div_nat (i + (D + 1))).le.trans htail_sum_lt.le
  have hlarge_d : |∑ d ∈ Finset.Ioc D ⌊x⌋₊, hR d * Fm (x / (d : ℝ))| ≤
      M₁ * ε₁ * x * (Real.log x) ^ (m - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ Finset.Ioc D ⌊x⌋₊, |hR d * Fm (x / (d : ℝ))| ≤
        M₁ * x * (Real.log x) ^ (m - 1) * (|hR d| / (d : ℝ)) := fun d hd ↦ by
      obtain ⟨hdD, hdN⟩ := Finset.mem_Ioc.mp hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hxd1 : 1 ≤ x / (d : ℝ) :=
        (one_le_div hd_pos).mpr ((by exact_mod_cast hdN : (d : ℝ) ≤ ⌊x⌋₊).trans
          (Nat.floor_le (by linarith)))
      have hxd_le : x / (d : ℝ) ≤ x :=
        div_le_self (by linarith) (by exact_mod_cast (by omega : 1 ≤ d))
      rw [abs_mul, abs_of_nonneg (hFm_nn _)]
      exact (mul_le_mul_of_nonneg_left (hFm_global hx9 hxd1 hxd_le) (abs_nonneg _)).trans_eq
        (by ring)
    calc ∑ d ∈ Finset.Ioc D ⌊x⌋₊, |hR d * Fm (x / (d : ℝ))|
        ≤ M₁ * x * (Real.log x) ^ (m - 1) * ∑ d ∈ Finset.Ioc D ⌊x⌋₊, |hR d| / (d : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ M₁ * x * (Real.log x) ^ (m - 1) * ε₁ :=
          mul_le_mul_of_nonneg_left htail_Ioc (by positivity)
      _ = M₁ * ε₁ * x * (Real.log x) ^ (m - 1) := by ring
  have hsmall_d : |(∑ d ∈ Finset.Icc 1 D, hR d * Fm (x / (d : ℝ))) -
      Lm * Lh * x * (Real.log x) ^ (m - 1)| ≤
      (Lm * ε₁ + C_mid * ε₂) * x * (Real.log x) ^ (m - 1) := by
    have hpow_lt : x ^ (-(1 / 4 : ℝ)) < ε₂ := by
      have h := hX₁ x hx_X₁
      rwa [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at h
    have hlog_inv_lt : (Real.log x)⁻¹ < ε₂ := by
      have h := hX₂ x hx_X₂
      rwa [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at h
    have herr_sum : |∑ d ∈ Finset.Icc 1 D, hR d *
        (Fm (x / (d : ℝ)) - Lm * (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 1))| ≤
        Cm * S34 * ε₂ * x * (Real.log x) ^ (m - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hxd_ge3 : ∀ d ∈ Finset.Icc 1 D, 3 ≤ x / (d : ℝ) := fun d hd ↦ by
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
        rw [le_div_iff₀ hd_pos]
        have hd_le_sq : (d : ℝ) ≤ Real.sqrt x :=
          (by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD_le_sq
        calc 3 * (d : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul hsq_ge3 hd_le_sq hd_pos.le (Real.sqrt_nonneg x)
          _ = x := Real.mul_self_sqrt (by linarith)
      by_cases hm_eq1 : m = 1
      · simp only [hm_eq1, Nat.sub_self, pow_zero, mul_one]
        have hterm1 : ∀ d ∈ Finset.Icc 1 D,
            |hR d * (Fm (x / (d : ℝ)) - Lm * (x / (d : ℝ)))| ≤
              Cm * x ^ (3 / 4 : ℝ) * (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := fun d hd ↦ by
          obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
          have hb := hCm (x / (d : ℝ)) (hxd_ge3 d hd)
          simp only [hm_eq1, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hb
          have hd_le_sq : (d : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            exact (by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD_le_sq
          have hd_quarter : (d : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
            refine (Real.rpow_le_rpow hd_pos.le hd_le_sq (by norm_num)).trans_eq ?_
            rw [← Real.rpow_mul (by linarith)]; norm_num
          have hsq_div : Real.sqrt (x / (d : ℝ)) ≤ x ^ (3 / 4 : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.div_rpow (by linarith) hd_pos.le,
              le_div_iff₀ (by positivity)]
            calc x ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ)
                = x ^ (1 / 2 : ℝ) * ((d : ℝ) ^ (3 / 4 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ)) := by ring
              _ = x ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_sub hd_pos]; norm_num
              _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) :=
                  mul_le_mul_of_nonneg_left hd_quarter (by positivity)
              _ = x ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
              _ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [abs_mul]
          calc |hR d| * |Fm (x / (d : ℝ)) - Lm * (x / (d : ℝ))|
              ≤ |hR d| * (Cm * Real.sqrt (x / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ ≤ |hR d| * (Cm * (x ^ (3 / 4 : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_div hCm_pos.le)
                  (abs_nonneg _)
            _ = Cm * x ^ (3 / 4 : ℝ) * (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by ring
        have hx34 : x ^ (3 / 4 : ℝ) ≤ ε₂ * x := by
          have : x ^ (3 / 4 : ℝ) = x ^ (-(1 / 4 : ℝ)) * x := by
            conv_rhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_add (by linarith)]; norm_num
          rw [this]; exact mul_le_mul_of_nonneg_right hpow_lt.le (by linarith)
        calc ∑ d ∈ Finset.Icc 1 D, |hR d * (Fm (x / (d : ℝ)) - Lm * (x / (d : ℝ)))|
            ≤ Cm * x ^ (3 / 4 : ℝ) * ∑ d ∈ Finset.Icc 1 D,
                |hR d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm1
          _ ≤ Cm * (ε₂ * x) * S34 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx34 hCm_pos.le)
                (hsum_34.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity) (by positivity)
          _ = Cm * S34 * ε₂ * x := by ring
      · have hterm_m : ∀ d ∈ Finset.Icc 1 D,
            |hR d * (Fm (x / (d : ℝ)) -
              Lm * (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 1))| ≤
              Cm * x * (Real.log x) ^ (m - 2) * (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := fun d hd ↦ by
          obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
          have hb := hCm (x / (d : ℝ)) (hxd_ge3 d hd)
          rw [ite_eq_right hm_eq1] at hb
          have hlog_le : Real.log (x / (d : ℝ)) ≤ Real.log x :=
            Real.log_le_log (by positivity) (div_le_self (by linarith) (by exact_mod_cast hd1))
          have hlog_xd_nn : 0 ≤ Real.log (x / (d : ℝ)) :=
            Real.log_nonneg (by linarith [hxd_ge3 d hd])
          have hd_pow : (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (d : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by norm_num)
          rw [abs_mul]
          calc |hR d| * |Fm (x / (d : ℝ)) -
                Lm * (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 1)|
              ≤ |hR d| * (Cm * ((x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 2))) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ ≤ |hR d| * (Cm * ((x / (d : ℝ) ^ (3 / 4 : ℝ)) * (Real.log x) ^ (m - 2))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul (div_le_div_of_nonneg_left (by linarith) (by positivity) hd_pow)
                    (pow_le_pow_left₀ hlog_xd_nn hlog_le _)
                    (pow_nonneg hlog_xd_nn _) (by positivity)) hCm_pos.le) (abs_nonneg _)
            _ = Cm * x * (Real.log x) ^ (m - 2) * (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by ring
        have hlog_m2 : (Real.log x) ^ (m - 2) ≤ ε₂ * (Real.log x) ^ (m - 1) := by
          have : (Real.log x) ^ (m - 2) = (Real.log x)⁻¹ * (Real.log x) ^ (m - 1) := by
            have h1 : m - 1 = (m - 2) + 1 := by omega
            rw [h1, pow_succ]; field_simp [(by linarith : Real.log x ≠ 0)]
          rw [this]; exact mul_le_mul_of_nonneg_right hlog_inv_lt.le (by positivity)
        calc ∑ d ∈ Finset.Icc 1 D, |hR d * (Fm (x / (d : ℝ)) -
              Lm * (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 1))|
            ≤ Cm * x * (Real.log x) ^ (m - 2) * ∑ d ∈ Finset.Icc 1 D,
                |hR d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_m
          _ ≤ Cm * x * (ε₂ * (Real.log x) ^ (m - 1)) * S34 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_m2 (by positivity))
                (hsum_34.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity) (by positivity)
          _ = Cm * S34 * ε₂ * x * (Real.log x) ^ (m - 1) := by ring
    have hlog_shift : |∑ d ∈ Finset.Icc 1 D, hR d * Lm * (x / (d : ℝ)) *
        ((Real.log (x / (d : ℝ))) ^ (m - 1) - (Real.log x) ^ (m - 1))| ≤
        4 * Lm * (m : ℝ) * S34 * ε₂ * x * (Real.log x) ^ (m - 1) := by
      rcases eq_or_lt_of_le hm1 with hm_eq1 | hm_gt1
      · rw [← hm_eq1]
        simp only [tsub_self, pow_zero, sub_self, mul_zero, Finset.sum_const_zero, abs_zero,
          Nat.cast_one, mul_one]
        positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_sh : ∀ d ∈ Finset.Icc 1 D,
          |hR d * Lm * (x / (d : ℝ)) *
            ((Real.log (x / (d : ℝ))) ^ (m - 1) - (Real.log x) ^ (m - 1))| ≤
            4 * Lm * (m : ℝ) * x * (Real.log x) ^ (m - 2) *
              (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := fun d hd ↦ by
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hd_le_x : (d : ℝ) ≤ x :=
          ((by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD_le_sq).trans
            (by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ x)])
        have hxd_pos : 0 < x / (d : ℝ) := div_pos (by linarith) hd_pos
        have hd_exp : (d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) = ((d : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
          conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_sub hd_pos, ← Real.rpow_neg hd_pos.le]; norm_num
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hLm_pos, abs_of_pos hxd_pos]
        calc |hR d| * Lm * (x / (d : ℝ)) *
              |(Real.log (x / (d : ℝ))) ^ (m - 1) - (Real.log x) ^ (m - 1)|
            ≤ |hR d| * Lm * (x / (d : ℝ)) *
                (4 * (m : ℝ) * (Real.log x) ^ (m - 2) * (d : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (abs_log_pow_sub_le (by omega) (by linarith) (by exact_mod_cast hd1) hd_le_x)
                (by positivity)
          _ = 4 * Lm * (m : ℝ) * x * (Real.log x) ^ (m - 2) *
                (|hR d| * ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ))) := by ring
          _ = 4 * Lm * (m : ℝ) * x * (Real.log x) ^ (m - 2) *
                (|hR d| / (d : ℝ) ^ (3 / 4 : ℝ)) := by rw [hd_exp, ← div_eq_mul_inv]
      have hlog_m2 : (Real.log x) ^ (m - 2) ≤ ε₂ * (Real.log x) ^ (m - 1) := by
        have h1 : m - 1 = (m - 2) + 1 := by omega
        have : (Real.log x) ^ (m - 2) = (Real.log x)⁻¹ * (Real.log x) ^ (m - 1) := by
          rw [h1, pow_succ]; field_simp [(by linarith : Real.log x ≠ 0)]
        rw [this]; exact mul_le_mul_of_nonneg_right hlog_inv_lt.le (by positivity)
      calc ∑ d ∈ Finset.Icc 1 D, |hR d * Lm * (x / (d : ℝ)) *
            ((Real.log (x / (d : ℝ))) ^ (m - 1) - (Real.log x) ^ (m - 1))|
          ≤ 4 * Lm * (m : ℝ) * x * (Real.log x) ^ (m - 2) *
              ∑ d ∈ Finset.Icc 1 D, |hR d| / (d : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_sh
          _ ≤ 4 * Lm * (m : ℝ) * x * (ε₂ * (Real.log x) ^ (m - 1)) * S34 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_m2 (by positivity))
                (hsum_34.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity) (by positivity)
          _ = 4 * Lm * (m : ℝ) * S34 * ε₂ * x * (Real.log x) ^ (m - 1) := by ring
    have hmain_tail : |Lm * (∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) * x * (Real.log x) ^ (m - 1) -
        Lm * Lh * x * (Real.log x) ^ (m - 1)| ≤ Lm * ε₁ * x * (Real.log x) ^ (m - 1) := by
      rw [show Lm * (∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) * x * (Real.log x) ^ (m - 1) -
          Lm * Lh * x * (Real.log x) ^ (m - 1) =
          -(Lm * x * (Real.log x) ^ (m - 1)) * (Lh - ∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) by ring,
        abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hLh_diff (by positivity)).trans_eq (by ring)
    set E1 := ∑ d ∈ Finset.Icc 1 D, hR d *
      (Fm (x / (d : ℝ)) - Lm * (x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ (m - 1))
    set E2 := ∑ d ∈ Finset.Icc 1 D, hR d * Lm * (x / (d : ℝ)) *
      ((Real.log (x / (d : ℝ))) ^ (m - 1) - (Real.log x) ^ (m - 1))
    set E3 := Lm * (∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) * x * (Real.log x) ^ (m - 1) -
      Lm * Lh * x * (Real.log x) ^ (m - 1)
    have hdecomp_small : (∑ d ∈ Finset.Icc 1 D, hR d * Fm (x / (d : ℝ))) -
        Lm * Lh * x * (Real.log x) ^ (m - 1) = E1 + E2 + E3 := by
      have h3_eq : Lm * (∑ d ∈ Finset.Icc 1 D, hR d / (d : ℝ)) * x * (Real.log x) ^ (m - 1) =
          ∑ d ∈ Finset.Icc 1 D, hR d * Lm * (x / (d : ℝ)) * (Real.log x) ^ (m - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
      dsimp only [E1, E2, E3]
      rw [h3_eq, ← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hdecomp_small]
    have h1 := abs_add_le (E1 + E2) E3
    have h2 := abs_add_le E1 E2
    have hlog_nn : 0 ≤ (Real.log x) ^ (m - 1) := pow_nonneg (by linarith) (m - 1)
    have hC_mid_ge : Cm * S34 + 4 * Lm * (m : ℝ) * S34 ≤ C_mid := by dsimp [C_mid]; linarith
    have hcoeff : (Cm * S34 + 4 * Lm * (m : ℝ) * S34) * ε₂ ≤ C_mid * ε₂ :=
      mul_le_mul_of_nonneg_right hC_mid_ge hε₂_pos.le
    have hcoeff_x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (by linarith : 0 ≤ x)) hlog_nn
    linarith
  dsimp only [Pi.sub_apply]
  rw [hsplit_D, Finset.sum_union hdisj_D, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < x * ((Lm * Lh) * (Real.log x) ^ (m - 1)))]
  have htot_diff : ((∑ d ∈ Finset.Icc 1 D, hR d * Fm (x / (d : ℝ))) +
      ∑ d ∈ Finset.Ioc D ⌊x⌋₊, hR d * Fm (x / (d : ℝ))) -
      x * ((Lm * Lh) * (Real.log x) ^ (m - 1)) =
      ((∑ d ∈ Finset.Icc 1 D, hR d * Fm (x / (d : ℝ))) -
        Lm * Lh * x * (Real.log x) ^ (m - 1)) +
        ∑ d ∈ Finset.Ioc D ⌊x⌋₊, hR d * Fm (x / (d : ℝ)) := by ring
  rw [htot_diff]
  refine ((abs_add_le _ _).trans (add_le_add hsmall_d hlarge_d)).trans ?_
  have heps_sum : M₁ * ε₁ + Lm * ε₁ + C_mid * ε₂ ≤ ε * (Lm * Lh) := by
    have h1 : (M₁ + Lm) * ε₁ ≤ (ε / 4) * (Lm * Lh) := by
      have hden_pos : 0 < M₁ + Lm + 1 := by positivity
      have hrew : (M₁ + Lm) * ε₁ = (ε / 4) * (Lm * Lh) * ((M₁ + Lm) / (M₁ + Lm + 1)) := by
        dsimp [ε₁]; field_simp [hden_pos.ne']
      rw [hrew]
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) hden_pos.le)
    have h2 : C_mid * ε₂ = (ε / 2) * (Lm * Lh) := by
      dsimp [ε₂]; field_simp [hC_mid_pos.ne']
    have hpos : 0 < ε * (Lm * Lh) := mul_pos hε (mul_pos hLm_pos hLh_pos)
    linarith
  have hlog_nn : 0 ≤ (Real.log x) ^ (m - 1) := pow_nonneg (by linarith) (m - 1)
  calc (Lm * ε₁ + C_mid * ε₂) * x * (Real.log x) ^ (m - 1) +
        M₁ * ε₁ * x * (Real.log x) ^ (m - 1)
      = (M₁ * ε₁ + Lm * ε₁ + C_mid * ε₂) * x * (Real.log x) ^ (m - 1) := by ring
    _ ≤ (ε * (Lm * Lh)) * x * (Real.log x) ^ (m - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right heps_sum (by linarith)) hlog_nn
    _ = ε * (x * ((Lm * Lh) * (Real.log x) ^ (m - 1))) := by ring


/-- Leading-term mean-value asymptotic of $r(n)^k$ ($k \ge 1$): there exists $c_k > 0$ such that
$\sum_{1 \le n \le \lfloor x \rfloor} r(n)^k \sim x \cdot c_k (\log x)^{2^{k-1} - 1}$ as
$x \to +\infty$. -/
theorem sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ ck > 0, (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k)
      ~[Filter.atTop] (fun x : ℝ ↦ x * (ck * (Real.log x) ^ (2 ^ (k - 1) - 1))) := by
  set m := 2 ^ (k - 1)
  have hm1 : 1 ≤ m := Nat.one_le_pow (k - 1) 2 (by decide)
  obtain ⟨hZ, hZ_id, hsum_34, hsum_1, hLh_pos⟩ := exists_cofactor_conv_twoSqDivisorDiff_pow hk
  let hR : ArithmeticFunction ℝ := (hZ : ArithmeticFunction ℝ)
  have hconv_id : hR * deltaR ^ m = ((twoSqDivisorDiff.ppow k : ArithmeticFunction ℤ) :
      ArithmeticFunction ℝ) := by
    have hpow_cast : (deltaR ^ m) = ((twoSqDivisorDiff ^ m : ArithmeticFunction ℤ) :
        ArithmeticFunction ℝ) := by
      induction m with
      | zero => simp
      | succ r ihr => rw [pow_succ, pow_succ, ArithmeticFunction.intCoe_mul, ← ihr, deltaR]
    rw [hpow_cast, ← ArithmeticFunction.intCoe_mul, hZ_id]
  set Lh : ℝ := ∑' d : ℕ, hR d / (d : ℝ)
  set Lm : ℝ := (Real.pi / 4) ^ m / ((m - 1).factorial : ℝ)
  have hLm_pos : 0 < Lm := by positivity
  obtain ⟨Cm, hCm_pos, hCm⟩ := exists_summatory_deltaR_pow_approx m hm1
  have hhyp := dirichlet_hyperbola_asymptotic hR
    (PaperLib.ArithmeticFunction.summatory (deltaR ^ m)) hm1
    hLm_pos hCm_pos hLh_pos
    (fun _ ↦ Finset.sum_nonneg fun n _ ↦ deltaR_pow_nonneg m n)
    (fun u hu ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hu.le)) fun _ _ _ ↦ deltaR_pow_nonneg m _)
    hCm hsum_34 hsum_1 rfl
  refine ⟨(4 : ℝ) ^ k * (Lm * Lh), mul_pos (by positivity) (mul_pos hLm_pos hLh_pos), ?_⟩
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (4 : ℝ) ^ k)).mul hhyp
  refine (hmul.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun x ↦ ?_
    have hlhs : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k) =
        (4 : ℝ) ^ k * PaperLib.ArithmeticFunction.summatory
          ((twoSqDivisorDiff.ppow k : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x := by
      rw [PaperLib.ArithmeticFunction.summatory_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hr : (twoSqReprCount n : ℝ) = 4 * (twoSqDivisorDiff n : ℝ) := by
        exact_mod_cast twoSqDivisorDiff_eq_twoSqReprCount hn1
      rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.ppow_apply hk, hr, mul_pow,
        Int.cast_pow]
    change (4 : ℝ) ^ k * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        hR d * PaperLib.ArithmeticFunction.summatory (deltaR ^ m) (x / (d : ℝ)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k
    rw [hlhs, ← hconv_id, PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory]
  · exact Eventually.of_forall fun x ↦ by
      change (4 : ℝ) ^ k * (x * (Lm * Lh * Real.log x ^ (m - 1))) =
        x * ((4 : ℝ) ^ k * (Lm * Lh) * Real.log x ^ (m - 1))
      ring

/-- Mean-value asymptotic of the $k$-th power of $r(n)$ ($k \ge 1$): there exists a real polynomial
$P$ of exact degree $2^{k-1} - 1$ with positive leading coefficient such that
$\sum_{1 \le n \le \lfloor x \rfloor} r(n)^k \sim x P(\log x)$ as $x \to +\infty$. -/
theorem exists_poly_sum_twoSqReprCount_pow_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = 2 ^ (k - 1) - 1 ∧ 0 < P.leadingCoeff ∧
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k)
        ~[Filter.atTop] (fun x : ℝ ↦ x * P.eval (Real.log x)) := by
  obtain ⟨ck, hck, heq⟩ := sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow hk
  refine ⟨Polynomial.monomial (2 ^ (k - 1) - 1) ck,
    Polynomial.natDegree_monomial_eq _ hck.ne',
    by rw [Polynomial.leadingCoeff_monomial]; exact hck, ?_⟩
  simpa only [Polynomial.eval_monomial] using heq

/-- Variant of `exists_poly_sum_twoSqReprCount_pow_isEquivalent` summing from $n = 0$
(`Icc 0 ⌊x⌋₊`). -/
theorem exists_poly_sum_Icc_zero_twoSqReprCount_pow_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℝ, P.natDegree = 2 ^ (k - 1) - 1 ∧ 0 < P.leadingCoeff ∧
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k)
        ~[Filter.atTop] (fun x : ℝ ↦ x * P.eval (Real.log x)) := by
  obtain ⟨ck, hck, heq⟩ := sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow hk
  refine ⟨Polynomial.monomial (2 ^ (k - 1) - 1) ck,
    Polynomial.natDegree_monomial_eq _ hck.ne',
    by rw [Polynomial.leadingCoeff_monomial]; exact hck, ?_⟩
  simp_rw [Polynomial.eval_monomial]
  have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ x * (ck * (Real.log x) ^ (2 ^ (k - 1) - 1))) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hexp_lt3).le
    filter_upwards [eventually_ge_atTop (max 3 (1 / (ε * ck)))] with x hx
    have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
    have hx_inv : 1 / (ε * ck) ≤ x := le_trans (le_max_right _ _) hx
    have hlog1 : 1 ≤ (Real.log x) ^ (2 ^ (k - 1) - 1) :=
      one_le_pow₀ (hlog3.trans (Real.log_le_log (by norm_num) hx3))
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    have h1 : 1 ≤ x * (ε * ck) := (div_le_iff₀ (mul_pos hε hck)).mp hx_inv
    calc (1 : ℝ) ≤ (ε * ck * x) * 1 := by linarith
      _ ≤ (ε * ck * x) * (Real.log x) ^ (2 ^ (k - 1) - 1) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = ε * (x * (ck * (Real.log x) ^ (2 ^ (k - 1) - 1))) := by ring
  have hdiff : (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k) -
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ k) =o[Filter.atTop]
      (fun x : ℝ ↦ x * (ck * (Real.log x) ^ (2 ^ (k - 1) - 1))) := by
    refine hconst.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), twoSqReprCount_zero, Nat.cast_one, one_pow]; ring
  exact (Asymptotics.IsEquivalent.add_isLittleO heq hdiff).congr_left
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)


end Papers.arxiv_2211_12682
