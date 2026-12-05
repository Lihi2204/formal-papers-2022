module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2205_08793.RiffleMatrix
public import Papers.arxiv_2205_08793.StrategyBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2205_08793.ComponentPeaks
import Papers.arxiv_2205_08793.LyapunovBinomial

/-!
# Eventual Optimality of $\mathcal{G}^*$, Main Asymptotic Theorem, and Ciucu's $k = 1$ Result

Formalizes the main theorems of Tipaluck Krityakierne and Thotsaporn Aek Thanatipanonda,
*"No Feedback? No Worries! The art of guessing the right card"* (`arXiv:2205.08793v1`, Sections 1
and 6):

1. **Eventual optimality of $\mathcal{G}^*$**: for every fixed $k \ge 1$ and sufficiently large
   deck size $n \ge N(k)$, `optimalRiffleStrategy k n` is row-wise maximal in $(P^{(1)})^k$ and
   hence maximizes the expected number of correct no-feedback guesses across all strategies.
2. **Main theorem**: for every fixed $k \ge 1$, the expected number of
   correct guesses satisfies
   $E[X^{\mathcal{G}^*}] = \frac{2\sqrt{n}}{\sqrt{(2^k - 1)\pi}} + \mathcal{O}(1)$ as
   $n \to \infty$, both for `optimalRiffleStrategy k n` and for `optimalNoFeedbackExpected k n`.
3. **Ciucu's 1998 theorem**: specialization $k = 1$ giving
   $E[X^{\mathcal{G}^*}] = \frac{2\sqrt{n}}{\sqrt{\pi}} + \mathcal{O}(1)$ under
   `isRowMaxStrategy_one_optimalRiffleStrategy`.

## Main declarations

* `Papers.arxiv_2205_08793.eventually_isRowMaxStrategy_optimalRiffleStrategy`,
  `Papers.arxiv_2205_08793.eventually_isOptimalNoFeedbackStrategy_optimalRiffleStrategy`:
  eventual row-maximality and expected-score optimality of `optimalRiffleStrategy k n`.
* `Papers.arxiv_2205_08793.main_asymptotic_expectedCorrect_optimalRiffleStrategy`,
  `Papers.arxiv_2205_08793.main_asymptotic_optimalNoFeedbackExpected`,
  `Papers.arxiv_2205_08793.main_isBigO_optimalNoFeedbackExpected`:
  Section 6 asymptotic expansion `\label{thm:main}` for all $k \ge 1$.
* `Papers.arxiv_2205_08793.ciucu_1998_expectedCorrect_optimalRiffleStrategy`,
  `Papers.arxiv_2205_08793.ciucu_1998_optimalNoFeedbackExpected`,
  `Papers.arxiv_2205_08793.ciucu_1998_isBigO`:
  Ciucu's 1998 theorem `\label{thm:Ciucu}` for $k = 1$.

## Source correspondence

* Section 6 strategy optimality (`card2.tex`, lines 951–980):
  `eventually_isRowMaxStrategy_optimalRiffleStrategy`,
  `eventually_isOptimalNoFeedbackStrategy_optimalRiffleStrategy`.
* Main Theorem 9 (`\label{thm:main}`, `card2.tex`, lines 989–1011):
  `main_asymptotic_expectedCorrect_optimalRiffleStrategy`,
  `main_asymptotic_optimalNoFeedbackExpected`, `main_isBigO_optimalNoFeedbackExpected`.
* Theorem 1 (`\label{thm:Ciucu}`, `card2.tex`, lines 360–366, 1015):
  `ciucu_1998_expectedCorrect_optimalRiffleStrategy`, `ciucu_1998_optimalNoFeedbackExpected`,
  `ciucu_1998_isBigO`.

## Formalization Notes

* For large $n \ge N(k)$, row-maximality holds for the centrosymmetric strategy
  `optimalRiffleStrategy k n` (`card2.tex`, lines 974–980), whereas the literal floor formula on
  line 967 fails at bottom-half dyadic tie positions (`boxed_bottom_formula_not_rowMax`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology unitInterval

namespace Papers.arxiv_2205_08793

/-! ### 1. Eventual row-maximality and optimality of `optimalRiffleStrategy` -/

private lemma eventually_two_pow_mul_exp_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) ≤
        min (1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2)) (c / Real.sqrt (n : ℝ)) := by
  let A : ℝ := 4 * (4 : ℝ) ^ k
  have hA_pos : 0 < A := by positivity
  let ε : ℝ := min (1 / ((2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k)) (c / (2 : ℝ) ^ (k + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have htend_scaled : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / A) atTop atTop := by
    have hn1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + 1, fun n hn ↦ Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hn)⟩)
    exact hn1.atTop_div_const hA_pos
  have htend_exp :
      Tendsto (fun n : ℕ ↦ ((((n - 1 : ℕ) : ℝ) / A) ^ 2) *
        Real.exp (-(((n - 1 : ℕ) : ℝ) / A))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp htend_scaled
  have htend_sq : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(((n - 1 : ℕ) : ℝ) / A))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ A ^ 2 * (((((n - 1 : ℕ) : ℝ) / A) ^ 2) *
        Real.exp (-(((n - 1 : ℕ) : ℝ) / A)))) atTop (𝓝 (A ^ 2 * 0)) :=
      htend_exp.const_mul (A ^ 2)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    field_simp [hA_pos.ne']
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ((n - 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤ ε / 4 :=
    htend_sq.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 2, hev_le] with n hn2 hn_exp
  refine ⟨hn2, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_le_sub : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast hnat
  have hn_sq : (n : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤ ε := by
    have h1 : (n : ℝ) ^ 2 ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(((n - 1 : ℕ) : ℝ) / A)))
    linarith
  have hle1 : (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤
      1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hε1 : (n : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤
        1 / ((2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k) := hn_sq.trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hε1
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k)
    have hprod : (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k *
        ((n : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A))) =
        (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) * ((4 : ℝ) ^ k * (n : ℝ) ^ 2) := by
      ring
    rw [hprod, mul_one_div_cancel (by positivity)] at hmul
    exact hmul
  have hle2 : (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤ c / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos]
    have hε2 : (n : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) ≤ c / (2 : ℝ) ^ (k + 1) :=
      hn_sq.trans (min_le_right _ _)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hsq : Real.sqrt (n : ℝ) ≤ n := by
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = n := Real.sqrt_sq hn_pos.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hε2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    calc (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) * Real.sqrt (n : ℝ)
        ≤ (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / A)) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / A))) := by ring
      _ ≤ c := hmul
  exact le_min hle1 hle2

private lemma isRowMax_top_half_pred_tie {k n : ℕ} (hk : 1 ≤ k) (i j : Fin n)
    (hi : 2 * i.val + 1 ≤ n) (hdvd : 2 ^ k ∣ (i.val + 1))
    (hj : j.val + 1 = (i.val + 1) / 2 ^ k) :
    (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) := by
  have hr_pos : 1 ≤ (i.val + 1) / 2 ^ k := by omega
  have hj_eq : j = ⟨(i.val + 1) / 2 ^ k - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (add_one_div_two_pow_lt hk i)⟩ :=
    Fin.ext (by dsimp only; omega)
  have hg_eq : optimalRiffleStrategy k n i =
      ⟨(i.val + 1) / 2 ^ k, add_one_div_two_pow_lt hk i⟩ :=
    optimalRiffleStrategy_apply_of_le hk hi
  rw [hj_eq, hg_eq]
  exact riffleProbMatrix_pow_pred_mode_le_mode hk i hi hr_pos hdvd

private lemma riffleProbMatrix_pow_even_mid_rev_le_of_eq {k n m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hdvd : 2 ^ k ∣ m) (hn : n = 2 * m) (i j g : Fin n) (hi : i.val = m - 1)
    (hg : g.val = m / 2 ^ k) (hj : (Fin.rev j).val = m / 2 ^ k) :
    (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i g := by
  subst hn
  have hmid := riffleProbMatrix_pow_even_mid_rev_le hk hm hdvd
  have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hi
  have hg_eq : g = ⟨m / 2 ^ k, lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) (by omega)⟩ :=
    Fin.ext hg
  have hj_eq : j = Fin.rev ⟨m / 2 ^ k, lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) (by omega)⟩ := by
    rw [← Fin.rev_rev j]; exact congrArg Fin.rev (Fin.ext hj)
  rwa [hi_eq, hg_eq, hj_eq]

private lemma isRowMax_top_half_at_pos {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn2 : 2 ≤ n) {c : ℝ}
    (htail : (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) ≤
      min (1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2)) (c / Real.sqrt (n : ℝ)))
    (hgap_int : ∀ (i : Fin n), 2 * i.val + 1 ≤ n → ∀ (t : Fin (2 ^ k)), 0 < t.val →
      t.val + 1 < 2 ^ k → componentPeak n i (bisectionWord k t) + c / Real.sqrt (n : ℝ) ≤
        componentPeak n i (List.replicate k false))
    {i j : Fin n} (hi : 2 * i.val + 1 ≤ n) :
    (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) := by
  let g := optimalRiffleStrategy k n i
  have hg_val : g.val = (i.val + 1) / 2 ^ k := by
    dsimp only [g]; rw [optimalRiffleStrategy_apply_of_le hk hi]
  by_cases hjg : j = g
  · rw [hjg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2k_ge2 : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hq1 : (dyadicProb k : ℝ) < 1 := by
    rw [coe_dyadicProb]; exact (div_lt_one (by positivity)).mpr (by exact_mod_cast h2k_ge2)
  have h2k_le_4k : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h1_le_4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hi1_le_n : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have htail_sq : (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) ≤
      1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) := htail.trans (min_le_left _ _)
  have htail_c : (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) ≤
      c / Real.sqrt (n : ℝ) := htail.trans (min_le_right _ _)
  have hg_mode_eq : branchComponentProb n i (bisectionWord k 0) g =
      (binomial i.val (dyadicProb k)).real {(i.val + 1) / 2 ^ k} := by
    rw [bisectionWord_zero, branchComponentProb_replicate_false_eq_binomial, hg_val]; rfl
  have hexp_sum : ∀ (s : Finset (Fin (2 ^ k))),
      (∀ t ∈ s, ((n - 1 : ℕ) : ℝ) / 2 ^ (k + 1) ≤
        |(j.val + 1 : ℝ) - bisectionComponentMean k n i t|) →
      (∑ t ∈ s, branchComponentProb n i (bisectionWord k t) j) ≤
        (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := fun s hs ↦ by
    have hcard : (s.card : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin (2 ^ k)))
    calc ∑ t ∈ s, branchComponentProb n i (bisectionWord k t) j
        ≤ ∑ _t ∈ s, 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) :=
          Finset.sum_le_sum fun t ht ↦
            branchComponentProb_bisectionWord_le_exp_of_half_gap i j t (hs t ht)
      _ = (s.card : ℝ) * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := by
          rw [pow_succ]; ring
  have hsum_reduce : ∀ t₀ : Fin (2 ^ k),
      (∑ t ∈ Finset.univ.erase t₀, branchComponentProb n i (bisectionWord k t) j) +
        branchComponentProb n i (bisectionWord k t₀) j ≤
      branchComponentProb n i (bisectionWord k 0) g →
      (riffleProbMatrix n ^ k) i j ≤ (riffleProbMatrix n ^ k) i g := fun t₀ hle ↦ by
    rw [riffleProbMatrix_pow_apply_eq_avg_bisection, riffleProbMatrix_pow_apply_eq_avg_bisection]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ branchComponentProb n i (bisectionWord k t) j)
      (Finset.mem_univ t₀)]
    have hg_sum : branchComponentProb n i (bisectionWord k 0) g ≤
        ∑ t : Fin (2 ^ k), branchComponentProb n i (bisectionWord k t) g :=
      Finset.single_le_sum (fun t _ ↦ branchComponentProb_nonneg n i (bisectionWord k t) g)
        (Finset.mem_univ 0)
    linarith
  set δ : ℝ := ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
  by_cases hnear : ∃ t₀ : Fin (2 ^ k), |(j.val + 1 : ℝ) - bisectionComponentMean k n i t₀| < δ
  · obtain ⟨t₀, ht₀⟩ := hnear
    have hout : ∀ t ∈ Finset.univ.erase t₀,
        δ ≤ |(j.val + 1 : ℝ) - bisectionComponentMean k n i t| := fun t ht ↦ by
      by_contra! hlt
      have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
      have h1 : (1 : ℝ) ≤ |(t.val : ℝ) - (t₀.val : ℝ)| := by
        have hnat : t.val + 1 ≤ t₀.val ∨ t₀.val + 1 ≤ t.val := by
          rcases lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq)) with h | h <;> omega
        rcases hnat with h | h
        · have h' : (t.val : ℝ) + 1 ≤ t₀.val := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
        · have h' : (t₀.val : ℝ) + 1 ≤ t.val := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
      have hm_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 ^ k := by positivity
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hmu_ge : ((n - 1 : ℕ) : ℝ) / 2 ^ k ≤
          |bisectionComponentMean k n i t - bisectionComponentMean k n i t₀| := by
        rw [bisectionComponentMean_sub, ← hn1_cast, abs_mul, abs_of_nonneg hm_nn]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hm_nn
      have htri : |bisectionComponentMean k n i t - bisectionComponentMean k n i t₀| ≤
          |(j.val + 1 : ℝ) - bisectionComponentMean k n i t| +
            |(j.val + 1 : ℝ) - bisectionComponentMean k n i t₀| := by
        have hid : bisectionComponentMean k n i t - bisectionComponentMean k n i t₀ =
            ((j.val + 1 : ℝ) - bisectionComponentMean k n i t₀) -
              ((j.val + 1 : ℝ) - bisectionComponentMean k n i t) := by ring
        rw [hid]; linarith [abs_sub ((j.val + 1 : ℝ) - bisectionComponentMean k n i t₀)
          ((j.val + 1 : ℝ) - bisectionComponentMean k n i t)]
      have h2δ : 2 * δ = ((n - 1 : ℕ) : ℝ) / 2 ^ k := by
        dsimp only [δ]; rw [pow_succ']; ring
      linarith
    have hrem_le : (∑ t ∈ Finset.univ.erase t₀,
        branchComponentProb n i (bisectionWord k t) j) ≤
        (2 : ℝ) ^ (k + 1) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) :=
      hexp_sum (Finset.univ.erase t₀) hout
    rcases eq_or_lt_of_le (Nat.zero_le t₀.val) with ht₀_0 | ht₀_pos
    · have ht₀_eq : t₀ = 0 := Fin.ext (by rw [← ht₀_0]; exact (Nat.zero_mod _).symm)
      subst ht₀_eq
      by_cases htie_case : 2 ^ k ∣ (i.val + 1) ∧ j.val + 1 = g.val
      · exact isRowMax_top_half_pred_tie hk i j hi htie_case.1 (htie_case.2.trans hg_val)
      · have hnot_tie : (j.val + 1) * 2 ^ k ≠ i.val + 1 := fun hmul ↦ htie_case
          ⟨⟨j.val + 1, by rw [← hmul, mul_comm]⟩, by
            rw [hg_val, ← hmul, Nat.mul_div_cancel _ (by positivity)]⟩
        have hgap_bin := binomial_dyadicProb_nonmode_gap hk i.val j.val
          (fun h ↦ hjg (Fin.ext (h.trans hg_val.symm))) hnot_tie
        have hj_prob : branchComponentProb n i (bisectionWord k 0) j =
            (binomial i.val (dyadicProb k)).real {j.val} := by
          rw [bisectionWord_zero, branchComponentProb_replicate_false_eq_binomial]; rfl
        rw [← hg_mode_eq, ← hj_prob] at hgap_bin
        have hden : (2 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
          gcongr
        have hgap_inv : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤
            1 / ((2 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hden
        refine hsum_reduce 0 (by linarith)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt t₀.isLt) with ht₀_last | ht₀_int
      · have ht₀_eq : t₀ = ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩ :=
          Fin.ext (by dsimp only; omega)
        subst ht₀_eq
        have hj_rev_prob : branchComponentProb n i
            (bisectionWord k ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) j =
            (binomial (n - 1 - i.val) (dyadicProb k)).real {(Fin.rev j).val} := by
          rw [bisectionWord_last, branchComponentProb_replicate_true_eq_binomial_rev]
          have hj_lt : j.val < n := j.isLt
          rw [show (Fin.rev j).val = n - 1 - j.val by rw [Fin.val_rev]; omega]; rfl
        have hsub_ge : i.val ≤ n - 1 - i.val := by omega
        rcases lt_trichotomy (n - 1 - i.val) (i.val + 1) with heq_mid | heq_even | hge_two
        · have hmid : 2 * i.val + 1 = n := by omega
          have hrev_i : Fin.rev i = i := Fin.ext (by rw [Fin.val_rev]; omega)
          by_cases hrev_jg : Fin.rev j = g
          · have hij := riffleProbMatrix_pow_rev k n i j
            rw [hrev_i, hrev_jg] at hij; exact hij.symm.le
          · by_cases htie_rev : 2 ^ k ∣ (i.val + 1) ∧ (Fin.rev j).val + 1 = g.val
            · rw [← riffleProbMatrix_pow_rev k n i j, hrev_i]
              exact isRowMax_top_half_pred_tie hk i (Fin.rev j) hi htie_rev.1
                (htie_rev.2.trans hg_val)
            · have hnot_tie : ((Fin.rev j).val + 1) * 2 ^ k ≠ i.val + 1 := fun hmul ↦ htie_rev
                ⟨⟨(Fin.rev j).val + 1, by rw [← hmul, mul_comm]⟩, by
                  rw [hg_val, ← hmul, Nat.mul_div_cancel _ (by positivity)]⟩
              have hgap_bin := binomial_dyadicProb_nonmode_gap hk i.val (Fin.rev j).val
                (fun h ↦ hrev_jg (Fin.ext (h.trans hg_val.symm))) hnot_tie
              rw [show n - 1 - i.val = i.val by omega] at hj_rev_prob
              rw [← hj_rev_prob, ← hg_mode_eq] at hgap_bin
              have hden : (2 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
                gcongr
              have hgap_inv : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤
                  1 / ((2 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2) :=
                one_div_le_one_div_of_le (by positivity) hden
              exact hsum_reduce ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
                (by linarith)
        · let M : ℕ := i.val + 1
          have hM_pos : 1 ≤ M := Nat.succ_pos i.val
          have hn_eq : n = 2 * M := by dsimp [M]; omega
          have hsub_M : n - 1 - i.val = M := by dsimp [M]; omega
          rw [hsub_M] at hj_rev_prob
          by_cases hdvd : 2 ^ k ∣ M
          · have hmode_M : (M + 1) / 2 ^ k = M / 2 ^ k := by
              rcases hdvd with ⟨q, hq⟩
              rw [hq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2k_ge2, add_zero,
                Nat.mul_div_cancel_left _ (by positivity)]
            by_cases hj_mode : (Fin.rev j).val = M / 2 ^ k
            · exact riffleProbMatrix_pow_even_mid_rev_le_of_eq hk hM_pos hdvd hn_eq i j g
                rfl hg_val hj_mode
            · have hnot_tie_M : ∀ s, (s + 1) * 2 ^ k ≠ M + 1 := fun s hmul ↦ by
                have hdvd1 : 2 ^ k ∣ M + 1 := ⟨s + 1, by rw [← hmul, mul_comm]⟩
                have h2d : 2 ^ k ∣ (M + 1) - M := Nat.dvd_sub hdvd1 hdvd
                rw [Nat.add_sub_cancel_left] at h2d
                have := Nat.le_of_dvd Nat.one_pos h2d; omega
              have hgap_M := binomial_dyadicProb_nonmode_gap hk M (Fin.rev j).val
                (by rwa [hmode_M]) (hnot_tie_M (Fin.rev j).val)
              rw [hmode_M] at hgap_M
              have hdrop : (binomial M (dyadicProb k)).real {M / 2 ^ k} ≤
                  (binomial i.val (dyadicProb k)).real {M / 2 ^ k} := by
                have hmax := binomial_max_le_of_le (Nat.le_succ i.val) hq1 (M / 2 ^ k)
                have hfl : ⌊((i.val : ℝ) + 1) * (dyadicProb k : ℝ)⌋₊ = M / 2 ^ k := by
                  rw [coe_dyadicProb, mul_one_div, show (i.val : ℝ) + 1 = ((M : ℕ) : ℝ) by
                    dsimp [M]; push_cast; rfl]
                  exact (Nat.floor_eq_iff (by positivity)).mpr
                    ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self M _),
                     (div_lt_iff₀ (by positivity)).mpr (by
                      exact_mod_cast (mul_comm (2 ^ k) (M / 2 ^ k + 1) ▸
                        Nat.lt_mul_div_succ M (by positivity)))⟩
                rwa [hfl, Nat.succ_eq_add_one] at hmax
              have hM_ge2 : 2 ≤ M := le_trans h2k_ge2 (Nat.le_of_dvd hM_pos hdvd)
              have hM1_le_n : (M : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : M + 1 ≤ n)
              have hden : (2 : ℝ) ^ k * ((M : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
                gcongr
              have hgap_inv : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤
                  1 / ((2 : ℝ) ^ k * ((M : ℝ) + 1) ^ 2) :=
                one_div_le_one_div_of_le (by positivity) hden
              rw [← hj_rev_prob] at hgap_M
              rw [← show i.val + 1 = M from rfl, ← hg_mode_eq] at hdrop
              exact hsum_reduce ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
                (by linarith)
          · have hgap_succ := binomial_dyadicProb_succ_gap_of_not_dvd hk hdvd (Fin.rev j).val
            rw [show i.val + 1 = M from rfl, ← hj_rev_prob, ← hg_mode_eq] at hgap_succ
            have hM_le_n : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
            have hden : (4 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
              gcongr
            have hgap_inv : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤
                1 / ((4 : ℝ) ^ k * ((i.val : ℝ) + 1) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) hden
            exact hsum_reduce ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
              (by linarith)
        · have hgap_two := binomial_dyadicProb_le_sub_gap_of_add_two_le hk i.val
            (by omega : i.val + 2 ≤ n - 1 - i.val) (Fin.rev j).val
          rw [← hj_rev_prob, ← hg_mode_eq] at hgap_two
          have hi2_le_n : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.val + 2 ≤ n)
          have hden : (4 : ℝ) ^ k * ((i.val : ℝ) + 2) ^ 2 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
            gcongr
          have hgap_inv : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤
              1 / ((4 : ℝ) ^ k * ((i.val : ℝ) + 2) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hden
          exact hsum_reduce ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
            (by linarith)
      · have hpeak_le : branchComponentProb n i (bisectionWord k t₀) j ≤
            componentPeak n i (bisectionWord k t₀) :=
          branchComponentProb_le_componentPeak n i (bisectionWord k t₀) j
        have hgap_c := hgap_int i hi t₀ ht₀_pos ht₀_int
        rw [componentPeak_replicate_false hk i, branchComponentProb_replicate_false_eq_binomial]
          at hgap_c
        change _ + c / Real.sqrt (n : ℝ) ≤
          (binomial i.val (dyadicProb k)).real {(i.val + 1) / 2 ^ k} at hgap_c
        rw [← hg_mode_eq] at hgap_c
        exact hsum_reduce t₀ (by linarith)
  · push Not at hnear
    have hsum_all := hexp_sum Finset.univ (fun t _ ↦ hnear t)
    have hlb := inv_add_one_le_binomial_mode i.val hq1
    have hfl : ⌊((i.val : ℝ) + 1) * (dyadicProb k : ℝ)⌋₊ = (i.val + 1) / 2 ^ k := by
      rw [coe_dyadicProb, mul_one_div, ← Nat.cast_add_one]
      exact (Nat.floor_eq_iff (by positivity)).mpr
        ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (i.val + 1) _),
         (div_lt_iff₀ (by positivity)).mpr (by
          exact_mod_cast (mul_comm (2 ^ k) ((i.val + 1) / 2 ^ k + 1) ▸
            Nat.lt_mul_div_succ (i.val + 1) (by positivity)))⟩
    rw [hfl, ← hg_mode_eq] at hlb
    have hn_le_den : (i.val : ℝ) + 1 ≤ (4 : ℝ) ^ k * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1_le_4k hn_sq hn_pos.le (by positivity)]
    have hinv_le : 1 / ((4 : ℝ) ^ k * (n : ℝ) ^ 2) ≤ 1 / ((i.val : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hn_le_den
    rw [riffleProbMatrix_pow_apply_eq_avg_bisection, riffleProbMatrix_pow_apply_eq_avg_bisection]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hg_sum : branchComponentProb n i (bisectionWord k 0) g ≤
        ∑ t : Fin (2 ^ k), branchComponentProb n i (bisectionWord k t) g :=
      Finset.single_le_sum (fun t _ ↦ branchComponentProb_nonneg n i (bisectionWord k t) g)
        (Finset.mem_univ 0)
    linarith

/-- Eventual row-maximality of `optimalRiffleStrategy k n` for every fixed $k \ge 1$ (`card2.tex`,
Section 6): for all sufficiently large deck sizes $n$, every entry of $(P^{(1)})^k$ in row $i$ is
at most the entry at `optimalRiffleStrategy k n i`. -/
theorem eventually_isRowMaxStrategy_optimalRiffleStrategy {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, IsRowMaxStrategy k n (optimalRiffleStrategy k n) := by
  obtain ⟨N₀, c, hc_pos, hgap_int⟩ := exists_interior_componentPeak_gap hk
  filter_upwards [eventually_ge_atTop N₀, eventually_two_pow_mul_exp_le k hc_pos] with
    n hn0 ⟨hn2, htail⟩
  rw [isRowMaxStrategy_iff]; intro i j
  by_cases hi : 2 * i.val + 1 ≤ n
  · exact isRowMax_top_half_at_pos hk hn2 htail (fun i' hi' ↦ hgap_int hn0 i' hi') hi
  · have hi_lt : i.val < n := i.isLt
    have hrev_val : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
    have hi_rev : 2 * (Fin.rev i).val + 1 ≤ n := by omega
    have hne : 2 * i.val + 1 ≠ n := by omega
    rw [← riffleProbMatrix_pow_rev k n i j, ← riffleProbMatrix_pow_rev k n i _,
      ← optimalRiffleStrategy_rev_of_ne hk hne]
    exact isRowMax_top_half_at_pos hk hn2 htail
      (fun i' hi' ↦ hgap_int hn0 i' hi') hi_rev

/-- Eventual optimality of `optimalRiffleStrategy k n` among all no-feedback guessing strategies
for every fixed $k \ge 1$ (`card2.tex`, Section 6). -/
theorem eventually_isOptimalNoFeedbackStrategy_optimalRiffleStrategy {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, IsOptimalNoFeedbackStrategy k n (optimalRiffleStrategy k n) := by
  filter_upwards [eventually_isRowMaxStrategy_optimalRiffleStrategy hk] with n hn
  exact (isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy k n _).mpr hn

/-! ### 2. Main Theorem and Ciucu's $k = 1$ Theorem -/

private lemma abs_sum_optimalRiffleStrategy_sub_two_mul_half {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    |(∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2),
        (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)| ≤ 1 := by
  let f : Fin n → ℝ := fun i ↦ (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - n / 2 ≤ i.val)
  let C : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val ∧ i.val < n - n / 2)
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_iff_ne.mpr fun i hi j hj hij ↦ by
    subst hij
    rcases Finset.mem_union.mp hi with hA | hB
    · have h1 := (Finset.mem_filter.mp hA).2; have h2 := (Finset.mem_filter.mp hj).2; omega
    · have h1 := (Finset.mem_filter.mp hB).2; have h2 := (Finset.mem_filter.mp hj).2; omega
  have huniv : (Finset.univ : Finset (Fin n)) = A ∪ B ∪ C := by
    ext i
    have hi_lt := i.isLt
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    omega
  have hB_eq : (∑ i ∈ B, f i) = ∑ i ∈ A, f i := by
    refine Finset.sum_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
      (fun i _ ↦ (riffleProbMatrix_pow_optimalRiffleStrategy_rev hk i).symm)
    · have h1 := (Finset.mem_filter.mp hi).2; have hlt := i.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_rev]; omega⟩
    · have h1 := (Finset.mem_filter.mp hj).2; have hlt := j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_rev]; omega⟩
  have hf_bounds : ∀ i : Fin n, 0 ≤ f i ∧ f i ≤ 1 := fun i ↦ by
    refine ⟨riffleProbMatrix_pow_nonneg k n i _, ?_⟩
    exact (Finset.single_le_sum (fun j _ ↦ riffleProbMatrix_pow_nonneg k n i j)
      (Finset.mem_univ (optimalRiffleStrategy k n i))).trans_eq
      (sum_riffleProbMatrix_pow_right k n i)
  have hC_card : C.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <| by
    have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega
  have hC_nn : 0 ≤ ∑ i ∈ C, f i := Finset.sum_nonneg fun i _ ↦ (hf_bounds i).1
  have hC_le : ∑ i ∈ C, f i ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ (hf_bounds i).2).trans
      (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        (by exact_mod_cast hC_card : (C.card : ℝ) ≤ 1))
  have hsplit : ∑ i : Fin n, f i = 2 * (∑ i ∈ A, f i) + ∑ i ∈ C, f i := by
    rw [huniv, Finset.sum_union hABC, Finset.sum_union hAB, hB_eq]; ring
  rw [show (∑ i : Fin n, f i) - 2 * ∑ i ∈ A, f i = ∑ i ∈ C, f i by linarith,
    abs_of_nonneg hC_nn]
  exact hC_le

private lemma x_mul_exp_neg_div_le {x A : ℝ} (hA : 0 < A) :
    x * Real.exp (-(x / A)) ≤ A := by
  have hexp : x / A ≤ Real.exp (x / A) := by linarith [Real.add_one_le_exp (x / A)]
  have hneg : 0 < Real.exp (-(x / A)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hexp hneg.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  calc x * Real.exp (-(x / A)) = A * ((x / A) * Real.exp (-(x / A))) := by
        field_simp [hA.ne']
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hmul hA.le
    _ = A := mul_one A

private lemma abs_sqrt_sub_sqrt_two_mul_half_le (n : ℕ) :
    |Real.sqrt (n : ℝ) - Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))| ≤ 1 := by
  set M : ℕ := n / 2
  have h2M_le : 2 * ((M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * M ≤ n)
  have hn_le : (n : ℝ) ≤ 2 * ((M : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * M + 1)
  have hlo : Real.sqrt (2 * ((M : ℕ) : ℝ)) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h2M_le
  have hhi : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * ((M : ℕ) : ℝ)) + 1 := by
    refine (Real.sqrt_le_sqrt hn_le).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ((M : ℕ) : ℝ)),
      Real.sqrt_nonneg (2 * ((M : ℕ) : ℝ))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Main Theorem (`\label{thm:main}`, `card2.tex`, lines 989–1011): for every fixed $k \ge 1$, the
expected number of correct guesses under `optimalRiffleStrategy k n` equals
$\frac{2\sqrt{n}}{\sqrt{(2^k - 1)\pi}} + \mathcal{O}(1)$ uniformly in $n \in \mathbb{N}$. -/
theorem main_asymptotic_expectedCorrect_optimalRiffleStrategy {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |noFeedbackExpectedCorrect k n (optimalRiffleStrategy k n) -
        (2 * Real.sqrt (n : ℝ)) / Real.sqrt (((2 : ℝ) ^ k - 1) * Real.pi)| ≤ C := by
  obtain ⟨C₀, hC₀_nn, hbin_sum⟩ := exists_bound_sum_binomial_dyadicProb_mode hk
  let den : ℝ := Real.sqrt (((2 : ℝ) ^ k - 1) * Real.pi)
  have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
      by exact_mod_cast (Nat.one_lt_two_pow (n := k) (by omega) : 2 ≤ 2 ^ k)
    linarith
  have hden_pos : 0 < den := Real.sqrt_pos.mpr (mul_pos (by linarith) Real.pi_pos)
  let C : ℝ := max (2 + 2 * Real.sqrt 2 / den) (1 + 16 * (4 : ℝ) ^ k + C₀ + 2 / den)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  rw [noFeedbackExpectedCorrect_eq_sum]
  rcases lt_or_ge n 3 with hn3 | hn3
  · have hsum_nn : 0 ≤ ∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) :=
      Finset.sum_nonneg fun i _ ↦ riffleProbMatrix_pow_nonneg k n i _
    have hsum_le : (∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) ≤ 2 := by
      have hcard : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      calc ∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            (Finset.single_le_sum (fun j _ ↦ riffleProbMatrix_pow_nonneg k n i j)
              (Finset.mem_univ _)).trans_eq (sum_riffleProbMatrix_pow_right k n i)
        _ = (n : ℝ) := by simp
        _ ≤ 2 := hcard
    have hlead_nn : 0 ≤ (2 * Real.sqrt (n : ℝ)) / den := by positivity
    have hlead_le : (2 * Real.sqrt (n : ℝ)) / den ≤ 2 * Real.sqrt 2 / den := by
      gcongr; exact_mod_cast (by omega : n ≤ 2)
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  · let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
    have hsplit := abs_sum_optimalRiffleStrategy_sub_two_mul_half hk n
    have hhalf_eq :
        (∑ i ∈ A, branchComponentProb n i (bisectionWord k 0) (optimalRiffleStrategy k n i)) =
          ∑ m ∈ Finset.range (n / 2),
            (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} := by
      refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.div_le_self n 2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        fun i hi ↦ ?_
      have hi_top : 2 * i.val + 1 ≤ n := by have := (Finset.mem_filter.mp hi).2; omega
      rw [optimalRiffleStrategy_apply_of_le hk hi_top, bisectionWord_zero,
        branchComponentProb_replicate_false_eq_binomial]; rfl
    have hA_card : A.card ≤ n - 1 := by
      have hsub : A.card ≤ (Finset.range (n / 2)).card := by
        refine Finset.card_le_card_of_injOn Fin.val
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      rw [Finset.card_range] at hsub; omega
    have hoff_pt : ∀ i ∈ A,
        |(riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) -
            (1 / (2 : ℝ) ^ k) * branchComponentProb n i (bisectionWord k 0)
              (optimalRiffleStrategy k n i)| ≤
          2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := fun i hi ↦ by
      have hi_lt : i.val < n / 2 := (Finset.mem_filter.mp hi).2
      have hi_top : 2 * i.val + 1 ≤ n := by omega
      let g := optimalRiffleStrategy k n i
      have hg_val : g.val = (i.val + 1) / 2 ^ k := by
        dsimp only [g]; rw [optimalRiffleStrategy_apply_of_le hk hi_top]
      rw [riffleProbMatrix_pow_apply_eq_avg_bisection,
        ← Finset.add_sum_erase Finset.univ
          (fun t ↦ branchComponentProb n i (bisectionWord k t) g) (Finset.mem_univ 0),
        mul_add, add_sub_cancel_left]
      have hterm_nn : 0 ≤ (1 / (2 : ℝ) ^ k) * ∑ t ∈ Finset.univ.erase 0,
          branchComponentProb n i (bisectionWord k t) g :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun t _ ↦ branchComponentProb_nonneg n i _ g)
      rw [abs_of_nonneg hterm_nn]
      have hpt_le : ∀ t ∈ Finset.univ.erase (0 : Fin (2 ^ k)),
          branchComponentProb n i (bisectionWord k t) g ≤
            2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := fun t ht ↦ by
        have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have ht1 : (1 : ℝ) ≤ (t.val : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hv ↦ ht_ne (Fin.ext hv))
        have hg_le : (g.val : ℝ) + 1 ≤ ((i.val : ℝ) + 1) / (2 : ℝ) ^ k + 1 := by
          rw [hg_val, add_le_add_iff_right, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (i.val + 1) (2 ^ k)
        have hmu_ge : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k + (i.val : ℝ) / (2 : ℝ) ^ k + 1 ≤
            bisectionComponentMean k n i t := by
          rw [bisectionComponentMean_def]
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hsub_nn : 0 ≤ (n : ℝ) - 1 - (i.val : ℝ) := by
            have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
            linarith
          have h1 : (n - 1 - (i.val : ℝ)) * (1 / (2 : ℝ) ^ k) ≤
              (n - 1 - (i.val : ℝ)) * ((t.val : ℝ) / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht1 (by positivity)) hsub_nn
          have h2 : (i.val : ℝ) * ((1 + 1 : ℝ) / (2 : ℝ) ^ k) ≤
              (i.val : ℝ) * (((t.val : ℝ) + 1) / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
          rw [hn1]; linarith [show ((n : ℝ) - 1 - (i.val : ℝ)) * (1 / (2 : ℝ) ^ k) +
            (i.val : ℝ) * ((1 + 1 : ℝ) / (2 : ℝ) ^ k) + 1 =
              ((n : ℝ) - 1) / (2 : ℝ) ^ k + (i.val : ℝ) / (2 : ℝ) ^ k + 1 by ring]
        have hgap_half : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤
            |(g.val + 1 : ℝ) - bisectionComponentMean k n i t| := by
          have hn2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
          have h1 : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤
              (((n - 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ k := by
            rw [pow_succ', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
          have h2 : (((n - 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ k ≤
              bisectionComponentMean k n i t - (g.val + 1 : ℝ) := by
            linarith [show (((n - 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ k =
              ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k + (i.val : ℝ) / (2 : ℝ) ^ k + 1 -
                (((i.val : ℝ) + 1) / (2 : ℝ) ^ k + 1) by ring]
          calc ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
              ≤ bisectionComponentMean k n i t - (g.val + 1 : ℝ) := h1.trans h2
            _ ≤ |bisectionComponentMean k n i t - (g.val + 1 : ℝ)| := le_abs_self _
            _ = |(g.val + 1 : ℝ) - bisectionComponentMean k n i t| := abs_sub_comm _ _
        exact branchComponentProb_bisectionWord_le_exp_of_half_gap i g t hgap_half
      have hcard_erase : ((Finset.univ.erase (0 : Fin (2 ^ k))).card : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 ^ k)))
      calc (1 / (2 : ℝ) ^ k) * ∑ t ∈ Finset.univ.erase 0,
              branchComponentProb n i (bisectionWord k t) g
          ≤ (1 / (2 : ℝ) ^ k) * ∑ _t ∈ Finset.univ.erase (0 : Fin (2 ^ k)),
              (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_le) (by positivity)
        _ = (1 / (2 : ℝ) ^ k) * ((Finset.univ.erase (0 : Fin (2 ^ k))).card : ℝ) *
              (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k *
              (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) := by
            gcongr
        _ = 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) := by
            rw [one_div_mul_cancel (by positivity), one_mul]
    have hoff_sum :
        |(2 * ∑ i ∈ A, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}| ≤
          16 * (4 : ℝ) ^ k := by
      have hid : (2 * ∑ i ∈ A, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} =
          2 * ∑ i ∈ A, ((riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) -
            (1 / (2 : ℝ) ^ k) *
              branchComponentProb n i (bisectionWord k 0) (optimalRiffleStrategy k n i)) := by
        rw [← hhalf_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hid, abs_mul, abs_of_pos zero_lt_two]
      have hsum_abs : |∑ i ∈ A, ((riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) -
            (1 / (2 : ℝ) ^ k) *
              branchComponentProb n i (bisectionWord k 0) (optimalRiffleStrategy k n i))| ≤
          (A.card : ℝ) * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum hoff_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_real : (A.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hA_card
      have hxm : ((n - 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k))) ≤
          4 * (4 : ℝ) ^ k := x_mul_exp_neg_div_le (by positivity)
      have hstep_a :
          2 * (A.card : ℝ) * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) ≤
            2 * ((n - 1 : ℕ) : ℝ) * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) := by
        gcongr
      have hstep_b :
          2 * ((n - 1 : ℕ) : ℝ) * (2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) =
            4 * (((n - 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (4 * (4 : ℝ) ^ k)))) := by
        ring
      linarith
    have hbin_err := hbin_sum (n / 2)
    have hlead_eq : (2 / (2 : ℝ) ^ k) *
        (((2 : ℝ) ^ k * 2 / Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1))) *
          Real.sqrt ((n / 2 : ℕ) : ℝ)) =
        (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den := by
      have hsqrt_split : Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1)) = Real.sqrt 2 * den := by
        dsimp only [den]
        rw [← Real.sqrt_mul zero_le_two, show 2 * (((2 : ℝ) ^ k - 1) * Real.pi) =
          2 * Real.pi * ((2 : ℝ) ^ k - 1) by ring]
      rw [hsqrt_split, Real.sqrt_mul zero_le_two]
      field_simp [hden_pos.ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
      rw [Real.sq_sqrt zero_le_two]
    have hbin_scaled :
        |(2 / (2 : ℝ) ^ k) * (∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}) -
            (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den| ≤ C₀ := by
      rw [← hlead_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (2 : ℝ) ^ k)]
      have hscale : 2 / (2 : ℝ) ^ k ≤ 1 := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_lt_two_pow (n := k) (by omega)
        exact div_le_one_of_le₀ h2 (by positivity)
      exact (mul_le_mul hscale hbin_err (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
    have hsqrt_err :
        |(2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den -
            (2 * Real.sqrt (n : ℝ)) / den| ≤ 2 / den := by
      rw [show (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den - (2 * Real.sqrt (n : ℝ)) / den =
          (2 / den) * (Real.sqrt (2 * ((n / 2 : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / den), abs_sub_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (abs_sqrt_sub_sqrt_two_mul_half_le n) (by positivity)
    have hstep1 :
        |(∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}| ≤
          1 + 16 * (4 : ℝ) ^ k := by
      have hid1 :
          (∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} =
            ((∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
              2 * ∑ i ∈ A, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) +
            (2 * ∑ i ∈ A, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) -
              (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
                (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}) := by
        ring
      rw [hid1]
      exact (abs_add_le _ _).trans (add_le_add hsplit hoff_sum)
    have hstep2 :
        |(∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den| ≤
          1 + 16 * (4 : ℝ) ^ k + C₀ := by
      have hid2 :
          (∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den =
            ((∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
              (2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
                (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}) +
            ((2 / (2 : ℝ) ^ k) * ∑ m ∈ Finset.range (n / 2),
              (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} -
              (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den) := by
        ring
      rw [hid2]
      exact (abs_add_le _ _).trans (add_le_add hstep1 hbin_scaled)
    have hstep3 :
        |(∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 * Real.sqrt (n : ℝ)) / den| ≤
          1 + 16 * (4 : ℝ) ^ k + C₀ + 2 / den := by
      have hid3 :
          (∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
            (2 * Real.sqrt (n : ℝ)) / den =
            ((∑ i : Fin n, (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i)) -
              (2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den) +
            ((2 * Real.sqrt (2 * ((n / 2 : ℕ) : ℝ))) / den -
              (2 * Real.sqrt (n : ℝ)) / den) := by
        ring
      rw [hid3]
      exact (abs_add_le _ _).trans (add_le_add hstep2 hsqrt_err)
    exact hstep3.trans (le_max_right _ _)

/-- Main Theorem (`\label{thm:main}`, `card2.tex`, lines 989–1011): for every fixed $k \ge 1$, the
optimal no-feedback expected number of correct guesses satisfies
$|E[X^{\mathcal{G}^*}] - 2\sqrt{n} / \sqrt{(2^k - 1)\pi}| \le C$ uniformly in $n \in \mathbb{N}$. -/
theorem main_asymptotic_optimalNoFeedbackExpected {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |optimalNoFeedbackExpected k n -
        (2 * Real.sqrt (n : ℝ)) / Real.sqrt (((2 : ℝ) ^ k - 1) * Real.pi)| ≤ C := by
  obtain ⟨C₀, hC₀_nn, hopt⟩ := main_asymptotic_expectedCorrect_optimalRiffleStrategy hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_isRowMaxStrategy_optimalRiffleStrategy hk)
  let den : ℝ := Real.sqrt (((2 : ℝ) ^ k - 1) * Real.pi)
  let C : ℝ := max C₀ ((N : ℝ) + (2 * Real.sqrt (N : ℝ)) / den)
  refine ⟨C, le_trans hC₀_nn (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · rw [← (hN n hn).noFeedbackExpectedCorrect_eq]
    exact (hopt n).trans (le_max_left _ _)
  · have hn_lt : n < N := not_le.mp hn
    have hopt_nn : 0 ≤ optimalNoFeedbackExpected k n := by
      rw [optimalNoFeedbackExpected_def]
      exact Finset.sum_nonneg fun i _ ↦ le_trans (riffleProbMatrix_pow_nonneg k n i i)
        (Finset.le_sup' (fun j ↦ (riffleProbMatrix n ^ k) i j) (Finset.mem_univ i))
    have hopt_le_n : optimalNoFeedbackExpected k n ≤ (n : ℝ) := by
      rw [optimalNoFeedbackExpected_def]
      calc ∑ i : Fin n, (Finset.univ : Finset (Fin n)).sup' ⟨i, Finset.mem_univ i⟩
              (fun j ↦ (riffleProbMatrix n ^ k) i j)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            Finset.sup'_le _ _ fun j _ ↦
              (Finset.single_le_sum (fun j' _ ↦ riffleProbMatrix_pow_nonneg k n i j')
                (Finset.mem_univ j)).trans_eq (sum_riffleProbMatrix_pow_right k n i)
        _ = (n : ℝ) := by simp
    have hle_N : (n : ℝ) ≤ N := by exact_mod_cast hn_lt.le
    have hlead_nn : 0 ≤ (2 * Real.sqrt (n : ℝ)) / den := by positivity
    have hlead_le : (2 * Real.sqrt (n : ℝ)) / den ≤ (2 * Real.sqrt (N : ℝ)) / den := by
      gcongr
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)

/-- Asymptotic $\mathcal{O}(1)$ error form of Main Theorem (`\label{thm:main}`, `card2.tex`,
lines 989–994) for every fixed $k \ge 1$. -/
theorem main_isBigO_optimalNoFeedbackExpected {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ optimalNoFeedbackExpected k n -
      (2 * Real.sqrt (n : ℝ)) / Real.sqrt (((2 : ℝ) ^ k - 1) * Real.pi)) =O[atTop]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := main_asymptotic_optimalNoFeedbackExpected hk
  exact Asymptotics.IsBigO.of_bound C <| Eventually.of_forall fun n ↦ by
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hC n

/-- Ciucu's 1998 theorem (`\label{thm:Ciucu}`, `card2.tex`, lines 360–366, 1015): after a single
GSR riffle shuffle ($k = 1$), `optimalRiffleStrategy 1 n` achieves expected score
$\frac{2\sqrt{n}}{\sqrt{\pi}} + \mathcal{O}(1)$ with uniform constant error bound. -/
theorem ciucu_1998_expectedCorrect_optimalRiffleStrategy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |noFeedbackExpectedCorrect 1 n (optimalRiffleStrategy 1 n) -
        (2 * Real.sqrt (n : ℝ)) / Real.sqrt Real.pi| ≤ C := by
  simpa only [pow_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    main_asymptotic_expectedCorrect_optimalRiffleStrategy le_rfl

/-- Ciucu's 1998 theorem (`\label{thm:Ciucu}`, `card2.tex`, lines 360–366) stated directly for the
optimal no-feedback expected score `optimalNoFeedbackExpected 1 n`. -/
theorem ciucu_1998_optimalNoFeedbackExpected :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |optimalNoFeedbackExpected 1 n - (2 * Real.sqrt (n : ℝ)) / Real.sqrt Real.pi| ≤ C := by
  simpa only [pow_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    main_asymptotic_optimalNoFeedbackExpected le_rfl

/-- Asymptotic $\mathcal{O}(1)$ form of Ciucu's 1998 theorem (`\label{thm:Ciucu}`, `card2.tex`,
lines 360–366). -/
theorem ciucu_1998_isBigO :
    (fun n : ℕ ↦ optimalNoFeedbackExpected 1 n - (2 * Real.sqrt (n : ℝ)) / Real.sqrt Real.pi)
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  simpa only [pow_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    main_isBigO_optimalNoFeedbackExpected le_rfl

end Papers.arxiv_2205_08793

