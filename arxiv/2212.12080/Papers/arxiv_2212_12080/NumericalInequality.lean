module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Numerical Inequality for the Limit Case Martingale Hardy-Littlewood-Sobolev Inequality

Formalization of Section 7 and
Theorem 2.3 (`\label{numerical}`, `\label{cond1}`-`\label{cond4}`) of
Dmitry Yarcev, *Limit case of Hardy--Littlewood--Sobolev inequality for martingales*
(`arXiv:2212.12080`).

## Main declarations

* `Papers.arxiv_2212_12080.non_singular_rpow_gap`:
  the non-singularity lemma.
* `Papers.arxiv_2212_12080.non_singular_rpow_gap_exists_max`:
  convenience wrapper obtaining a maximizing index `j₁` from `[Nonempty ι]`.
* `Papers.arxiv_2212_12080.sum_rpow_le_gap`:
  first reduced numerical inequality.
* `Papers.arxiv_2212_12080.sum_mul_rpow_le_gap`:
  second reduced numerical inequality.
* `Papers.arxiv_2212_12080.numerical_inequality`:
  Theorem 2.3.

## Source correspondence

In `main.tex` (`arXiv:2212.12080`):
* Lines 88-97 (`\label{numerical}`, `\label{cond1}`-`\label{cond4}`):
  `numerical_inequality`.
* Lines 197-200: `non_singular_rpow_gap`,
  `non_singular_rpow_gap_exists_max`.
* Lines 221-225: `sum_rpow_le_gap`, `sum_mul_rpow_le_gap`.

## Formalization Notes

In `main.tex:216`, the source writes `(p - 1) * max 1 (3 ^ (p - 2))` as a lower bound for the
derivative integrand `(p - 1) * (1 + t) ^ (p - 2)` on `t ∈ [0, 2]`. When `1 < p < 2`, `p - 2 < 0`,
so the sharp lower bound is `(p - 1) * min 1 (3 ^ (p - 2))`, which holds for all `p > 1`.
-/

public section

namespace Papers.arxiv_2212_12080

attribute [local instance] Classical.propDecidable

open Real

section Auxiliary

private lemma summable_rpow_of_summable {ι : Type*} {x_seq : ι → ℝ} (hx : ∀ j, 0 ≤ x_seq j)
    (hxs : Summable x_seq) {p : ℝ} (hp : 1 ≤ p) :
    Summable fun j ↦ x_seq j ^ p := by
  by_cases hsum : ∑' j, x_seq j = 0
  · have hzero : ∀ j, x_seq j = 0 := fun j ↦ by
      have hle := hxs.le_tsum j (fun k _ ↦ hx k)
      linarith [hx j]
    refine (summable_zero (α := ℝ) (β := ι)).congr fun j ↦ ?_
    simp [hzero j, show p ≠ 0 by linarith]
  · have hpos : 0 < ∑' j, x_seq j := lt_of_le_of_ne (tsum_nonneg hx) (Ne.symm hsum)
    let S := ∑' j, x_seq j
    have hle : ∀ j, x_seq j ^ p ≤ S ^ (p - 1) * x_seq j := fun j ↦ by
      have hpow : (x_seq j / S) ^ p ≤ x_seq j / S :=
        Real.rpow_le_self_of_le_one (div_nonneg (hx j) hpos.le)
          ((div_le_one hpos).mpr (hxs.le_tsum j (fun k _ ↦ hx k))) hp
      rw [Real.div_rpow (hx j) hpos.le] at hpow
      have hSp : 0 < S ^ p := Real.rpow_pos_of_pos hpos p
      have hmul : x_seq j ^ p ≤ S ^ p * (x_seq j / S) := by
        calc x_seq j ^ p = S ^ p * (x_seq j ^ p / S ^ p) := by field_simp [hSp.ne']
          _ ≤ S ^ p * (x_seq j / S) := by gcongr
      have hS1 : S ^ p = S ^ (p - 1) * S := by
        rw [← Real.rpow_add_one hpos.ne' (p - 1), sub_add_cancel]
      exact hmul.trans_eq (by rw [hS1, mul_assoc, mul_div_cancel₀ _ hpos.ne'])
    exact Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hx j) p) hle (hxs.mul_left _)

private lemma summable_single_eq {ι : Type*} (j : ι) (f : ι → ℝ) :
    Summable fun k ↦ if k = j then f k else 0 := by
  refine summable_of_ne_finset_zero (s := {j}) fun k hk ↦ ?_
  have hkj : k ≠ j := by simpa using hk
  simp [hkj]

private lemma summable_ite_ne {ι : Type*} {f : ι → ℝ} (hf : Summable f) (j : ι) :
    Summable fun k ↦ if k ≠ j then f k else 0 := by
  have hsub : (fun k ↦ if k ≠ j then f k else 0) =
      fun k ↦ f k - (if k = j then f k else 0) := by
    ext k; by_cases hkj : k = j <;> simp [hkj]
  rw [hsub]; exact hf.sub (summable_single_eq j f)

private lemma tsum_eq_add_tsum_ne {ι : Type*} {f : ι → ℝ} (hf : Summable f) (j : ι) :
    ∑' k, f k = f j + ∑' k, if k ≠ j then f k else 0 := by
  have h1 := summable_single_eq j f
  have h2 := summable_ite_ne hf j
  have hsum : (fun k ↦ (if k = j then f k else 0) + (if k ≠ j then f k else 0)) = f := by
    ext k; by_cases hkj : k = j <;> simp [hkj]
  calc ∑' k, f k
      = ∑' k, ((if k = j then f k else 0) + (if k ≠ j then f k else 0)) := by rw [hsum]
    _ = (∑' k, if k = j then f k else 0) + ∑' k, if k ≠ j then f k else 0 := h1.tsum_add h2
    _ = f j + ∑' k, if k ≠ j then f k else 0 := by simp

private lemma ite_ne_nonneg {ι : Type*} {f : ι → ℝ} (hf0 : ∀ k, 0 ≤ f k) (j k : ι) :
    0 ≤ if k ≠ j then f k else 0 := by
  by_cases hkj : k = j <;> simp [hkj, hf0 k]

private lemma le_tsum_ne_of_ne {ι : Type*} {f : ι → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hfs : Summable f) {j k : ι} (hkj : k ≠ j) :
    f k ≤ ∑' m, if m ≠ j then f m else 0 := by
  have hle := (summable_ite_ne hfs j).le_tsum k fun m _ ↦ ite_ne_nonneg hf0 j m
  simpa [hkj] using hle

private lemma tsum_p_seq_summable {ι : Type*} {p_seq : ι → ℝ}
    (hp1 : ∑' j, p_seq j = 1) : Summable p_seq := by
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at hp1
  norm_num at hp1

private lemma p_seq_le_one {ι : Type*} {p_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j)
    (hps : Summable p_seq) (hp1 : ∑' j, p_seq j = 1) (j : ι) :
    p_seq j ≤ 1 := by
  simpa [hp1] using hps.le_tsum j (fun k _ ↦ hp0 k)

private lemma exists_max_of_summable_nonneg {ι : Type*} {p_seq : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p_seq j) (hps : Summable p_seq) (hpos : 0 < ∑' j, p_seq j) :
    ∃ j₁ : ι, ∀ j : ι, p_seq j ≤ p_seq j₁ := by
  classical
  by_cases hj₀ : ∃ j, p_seq j > 0
  · obtain ⟨j₀, hj₀_pos⟩ := hj₀
    have hfin : {j : ι | ¬ p_seq j < p_seq j₀}.Finite :=
      hps.tendsto_cofinite_zero (Iio_mem_nhds hj₀_pos)
    let S : Finset ι := insert j₀ hfin.toFinset
    obtain ⟨j₁, _, hj₁_max⟩ := Finset.exists_max_image S p_seq ⟨j₀, Finset.mem_insert_self j₀ _⟩
    refine ⟨j₁, fun j ↦ ?_⟩
    by_cases hjS : j ∈ S
    · exact hj₁_max j hjS
    · have hj_lt : p_seq j < p_seq j₀ := by
        by_contra hnot
        exact hjS (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hnot))
      exact hj_lt.le.trans (hj₁_max j₀ (Finset.mem_insert_self j₀ _))
  · push Not at hj₀
    exfalso
    have hzero : ∀ j, p_seq j = 0 := fun j ↦ le_antisymm (hj₀ j) (hp0 j)
    have hsum0 : ∑' j, p_seq j = 0 := by simp [hzero]
    linarith

private lemma other_p_seq_le_half {ι : Type*} {p_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j)
    (hps : Summable p_seq) (hp1 : ∑' j, p_seq j = 1) {j₁ j : ι}
    (hmax : ∀ k, p_seq k ≤ p_seq j₁) (hj : j ≠ j₁) :
    p_seq j ≤ 1 / 2 := by
  classical
  have hfin : ∑ k ∈ ({j, j₁} : Finset ι), p_seq k ≤ ∑' k, p_seq k :=
    hps.sum_le_tsum {j, j₁} (fun k _ ↦ hp0 k)
  rw [Finset.sum_pair hj] at hfin
  linarith [hmax j]

private lemma rpow_conj_inv_le_one {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp : 1 < p) :
    a ^ (1 / (p / (p - 1))) ≤ 1 := by
  have hp1 : 0 < p - 1 := by linarith
  exact Real.rpow_le_one ha0 ha1 (by positivity)

private lemma rpow_split_one {C p : ℝ} (hC : 0 < C) (hp : p ≠ 0) :
    C = C ^ (1 / p) * C ^ ((p - 1) / p) := by
  rw [← Real.rpow_add hC]
  have hexp : 1 / p + (p - 1) / p = 1 := by field_simp [hp]; ring
  rw [hexp, Real.rpow_one]

private lemma tsum_rpow_le_sum_mul_max {ι : Type*} {x_seq : ι → ℝ} (hx0 : ∀ j, 0 ≤ x_seq j)
    (hxs : Summable x_seq) {p : ℝ} (hp : 1 < p) {M : ℝ} (hM : ∀ j, x_seq j ≤ M) :
    ∑' j, x_seq j ^ p ≤ M ^ (p - 1) * ∑' j, x_seq j := by
  have hxp : Summable fun j ↦ x_seq j ^ p := summable_rpow_of_summable hx0 hxs hp.le
  have hle : ∀ j, x_seq j ^ p ≤ M ^ (p - 1) * x_seq j := fun j ↦ by
    rcases eq_or_lt_of_le (hx0 j) with hj0 | hjpos
    · rw [← hj0, Real.zero_rpow (by linarith), mul_zero]
    · have hr : x_seq j ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow (hx0 j) (hM j) (by linarith)
      calc x_seq j ^ p = x_seq j ^ (p - 1) * x_seq j := by
            rw [← Real.rpow_add_one hjpos.ne' (p - 1), sub_add_cancel]
        _ ≤ M ^ (p - 1) * x_seq j := by gcongr
  calc ∑' j, x_seq j ^ p
      ≤ ∑' j, M ^ (p - 1) * x_seq j := hxp.tsum_le_tsum hle (hxs.mul_left _)
    _ = M ^ (p - 1) * ∑' j, x_seq j := tsum_mul_left

private lemma one_sub_add_rpow_ge_linear {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    (a + b) ^ p - a ^ p - b ^ p ≥ p * b * a ^ (p - 1) - b ^ p := by
  let g : ℝ → ℝ := fun t ↦ (a + t) ^ p - a ^ p - p * a ^ (p - 1) * t
  have hgderiv : ∀ t ∈ Set.Icc 0 b, HasDerivAt g (p * (a + t) ^ (p - 1) - p * a ^ (p - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (a + s) ^ p) (p * (a + t) ^ (p - 1)) t := by
      have hd := (Real.hasDerivAt_rpow_const (Or.inr hp.le)).comp t ((hasDerivAt_id t).const_add a)
      have hfun : ((fun x : ℝ ↦ x ^ p) ∘ fun x ↦ a + id x) = fun s ↦ (a + s) ^ p := rfl
      rw [hfun] at hd; simpa using hd
    have h3 : HasDerivAt (fun s : ℝ ↦ p * a ^ (p - 1) * s) (p * a ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (p * a ^ (p - 1))
    convert (h1.sub (hasDerivAt_const t (a ^ p))).sub h3 using 1; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun t ht ↦ (hgderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hgderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hle : a ^ (p - 1) ≤ (a + t) ^ (p - 1) :=
        Real.rpow_le_rpow ha (by linarith) (by linarith)
      nlinarith [show 0 < p by linarith])
  have hgb : g 0 ≤ g b := hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgb; dsimp only [g] at hgb; linarith

private lemma tsum_ite_ne_rpow_le {ι : Type*} {x_seq : ι → ℝ}
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq) {p : ℝ} (hp : 1 < p) (j : ι) :
    ∑' k, (if k ≠ j then x_seq k ^ p else 0) ≤ (∑' k, if k ≠ j then x_seq k else 0) ^ p := by
  have hxp : Summable fun k ↦ x_seq k ^ p := summable_rpow_of_summable hx0 hxs hp.le
  let x : ℝ := ∑' k, if k ≠ j then x_seq k else 0
  have hx_nonneg : 0 ≤ x := tsum_nonneg (ite_ne_nonneg hx0 j)
  have hp0 : p ≠ 0 := by linarith
  rcases eq_or_lt_of_le hx_nonneg with hx0' | hxpos
  · have hxzero : ∀ k, k ≠ j → x_seq k = 0 := fun k hkj ↦ by
      have hk_le := le_tsum_ne_of_ne hx0 hxs hkj
      linarith [hx0 k]
    have hz_sum : ∑' k, (if k ≠ j then x_seq k ^ p else 0) = 0 := by
      have hz_pt : ∀ k, (if k ≠ j then x_seq k ^ p else 0) = 0 := fun k ↦ by
        split_ifs with hkj
        · simp [hxzero k hkj, hp0]
        · rfl
      simp [hz_pt]
    change ∑' k, (if k ≠ j then x_seq k ^ p else 0) ≤ x ^ p
    rw [hz_sum, ← hx0', Real.zero_rpow hp0]
  · have hle_term : ∀ k, (if k ≠ j then x_seq k ^ p else 0) ≤
        x ^ (p - 1) * (if k ≠ j then x_seq k else 0) := fun k ↦ by
      split_ifs with hkj
      · rcases eq_or_lt_of_le (hx0 k) with hk0 | hkpos
        · rw [← hk0, Real.zero_rpow hp0, mul_zero]
        · have hpow : x_seq k ^ (p - 1) ≤ x ^ (p - 1) :=
            Real.rpow_le_rpow (hx0 k) (le_tsum_ne_of_ne hx0 hxs hkj) (by linarith)
          calc x_seq k ^ p = x_seq k ^ (p - 1) * x_seq k := by
                rw [← Real.rpow_add_one hkpos.ne' (p - 1), sub_add_cancel]
            _ ≤ x ^ (p - 1) * x_seq k := by gcongr
      · simp
    have htsum_le :=
      (summable_ite_ne hxp j).tsum_le_tsum hle_term ((summable_ite_ne hxs j).mul_left _)
    rw [tsum_mul_left] at htsum_le
    exact htsum_le.trans_eq (by rw [← Real.rpow_add_one hxpos.ne' (p - 1), sub_add_cancel])

private lemma non_singular_rpow_gap_norm_one {ι : Type*}
    {p : ℝ} (hp : 1 < p) {p_seq x_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j)
    (hps : Summable p_seq) (hp1 : ∑' j, p_seq j = 1)
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq) (hxsum : ∑' j, x_seq j = 1)
    (hns : ∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0)
    {j₁ : ι} (hmax : ∀ j, p_seq j ≤ p_seq j₁) :
    min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
        ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p) ≤
      (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
  have hxp : Summable fun j ↦ x_seq j ^ p := summable_rpow_of_summable hx0 hxs hp.le
  have hc_pos : 0 < min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) := by
    have h1 : (4 / 5 : ℝ) ^ (p - 1) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    exact lt_min (by linarith) (by linarith)
  by_cases hbig : ∃ j, (4 / 5 : ℝ) < x_seq j
  · obtain ⟨j, hj⟩ := hbig
    have hj_eq : j = j₁ := by
      by_contra hne
      have hpj : p_seq j ≤ 1 / 2 := other_p_seq_le_half hp0 hps hp1 hmax hne
      have hx_rem : ∑' k, (if k ≠ j then x_seq k else 0) = 1 - x_seq j := by
        linarith [tsum_eq_add_tsum_ne hxs j, hxsum]
      have hnsj := hns j; rw [hx_rem] at hnsj
      have h2 : (5 / 2 : ℝ) * x_seq j ≤ (3 - p_seq j) * x_seq j :=
        mul_le_mul_of_nonneg_right (by linarith) (hx0 j)
      linarith
    subst hj_eq
    let x : ℝ := ∑' k, if k ≠ j then x_seq k else 0
    have hsplit_x : x_seq j + x = 1 := by linarith [tsum_eq_add_tsum_ne hxs j, hxsum]
    have hx_nonneg : 0 ≤ x := tsum_nonneg (ite_ne_nonneg hx0 j)
    have hxp_split : ∑' k, x_seq k ^ p = x_seq j ^ p + ∑' k, if k ≠ j then x_seq k ^ p else 0 :=
      tsum_eq_add_tsum_ne hxp j
    have hrem_le := tsum_ite_ne_rpow_le hx0 hxs hp j
    have hgap_1 := one_sub_add_rpow_ge_linear (hx0 j) hx_nonneg hp
    rw [hsplit_x] at hgap_1
    have hx_lt_xj : x < x_seq j := by linarith
    have hx_pow_le : x ^ p ≤ x * x_seq j ^ (p - 1) := by
      rcases eq_or_lt_of_le hx_nonneg with hx0' | hxpos
      · rw [← hx0', Real.zero_rpow (by linarith), zero_mul]
      · have hxp1 : x ^ (p - 1) ≤ x_seq j ^ (p - 1) :=
          Real.rpow_le_rpow hx_nonneg hx_lt_xj.le (by linarith)
        calc x ^ p = x * x ^ (p - 1) := by
              rw [← Real.rpow_one_add' hx_nonneg (y := p - 1) (by linarith), add_sub_cancel]
          _ ≤ x * x_seq j ^ (p - 1) := by gcongr
    have hgap_2 : (p - 1) * x * x_seq j ^ (p - 1) ≤ (∑' k, x_seq k) ^ p - ∑' k, x_seq k ^ p := by
      rw [hxsum, hxp_split]; linarith
    have hxj_pow_le : (1 - p_seq j) * x_seq j ^ p ≤ 2 * x * x_seq j ^ (p - 1) := by
      have hnsj : (1 - p_seq j) * x_seq j ≤ 2 * x := hns j
      have hxj_eq : x_seq j ^ p = x_seq j * x_seq j ^ (p - 1) := by
        rw [← Real.rpow_one_add' (hx0 j) (y := p - 1) (by linarith), add_sub_cancel]
      calc (1 - p_seq j) * x_seq j ^ p
          = (1 - p_seq j) * x_seq j * x_seq j ^ (p - 1) := by rw [hxj_eq]; ring
        _ ≤ 2 * x * x_seq j ^ (p - 1) := by gcongr
    have hnonneg_rhs : 0 ≤ (1 - p_seq j) * x_seq j ^ p + x ^ p :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j))
        (Real.rpow_nonneg (hx0 j) p)) (Real.rpow_nonneg hx_nonneg p)
    have hstep1 := mul_le_mul (min_le_right (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3))
      (show (1 - p_seq j) * x_seq j ^ p + x ^ p ≤ 3 * x * x_seq j ^ (p - 1) by linarith)
      hnonneg_rhs (by linarith)
    exact hstep1.trans ((show ((p - 1) / 3) * (3 * x * x_seq j ^ (p - 1)) =
      (p - 1) * x * x_seq j ^ (p - 1) by ring).le.trans hgap_2)
  · push Not at hbig
    have hsum_rpow : ∑' j, x_seq j ^ p ≤ (4 / 5 : ℝ) ^ (p - 1) := by
      simpa [hxsum] using tsum_rpow_le_sum_mul_max hx0 hxs hp hbig
    have hgap : 1 - (4 / 5 : ℝ) ^ (p - 1) ≤ (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
      rw [hxsum, Real.one_rpow]; linarith
    have hx_j₁_le : x_seq j₁ ≤ 1 := by
      simpa [hxsum] using hxs.le_tsum j₁ (fun k _ ↦ hx0 k)
    have hx_rem : ∑' k, (if k ≠ j₁ then x_seq k else 0) = 1 - x_seq j₁ := by
      linarith [tsum_eq_add_tsum_ne hxs j₁, hxsum]
    have hx_j₁_pow : x_seq j₁ ^ p ≤ x_seq j₁ :=
      Real.rpow_le_self_of_le_one (hx0 j₁) hx_j₁_le hp.le
    have hx_rem_pow : (1 - x_seq j₁) ^ p ≤ 1 - x_seq j₁ :=
      Real.rpow_le_self_of_le_one (by linarith) (by linarith [hx0 j₁]) hp.le
    have hterm1 : (1 - p_seq j₁) * x_seq j₁ ^ p ≤ x_seq j₁ :=
      (mul_le_of_le_one_left (Real.rpow_nonneg (hx0 j₁) p) (by linarith [hp0 j₁])).trans hx_j₁_pow
    have hrhs_le_one : (1 - p_seq j₁) * x_seq j₁ ^ p +
        (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p ≤ 1 := by rw [hx_rem]; linarith
    have hrhs_nonneg : 0 ≤ (1 - p_seq j₁) * x_seq j₁ ^ p +
        (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j₁))
        (Real.rpow_nonneg (hx0 j₁) p)) (Real.rpow_nonneg (tsum_nonneg (ite_ne_nonneg hx0 j₁)) p)
    calc min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
          ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p)
        ≤ (1 - (4 / 5 : ℝ) ^ (p - 1)) * 1 :=
          mul_le_mul (min_le_left (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3))
            hrhs_le_one hrhs_nonneg
            ((min_le_left (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3)).trans' hc_pos.le)
      _ ≤ (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by linarith

private lemma tsum_A_bound_helper {ι : Type*} {p : ℝ} (hp : 1 < p)
    {p_seq x_seq A_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j) (hp1 : ∑' j, p_seq j = 1)
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq)
    (hns : ∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0)
    (hcond4 : ∀ j, A_seq j ≤ x_seq j * (1 - p_seq j) +
      p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1)))) :
    ∀ k : ι, A_seq k ≤ 3 * ∑' j, if j ≠ k then x_seq j else 0 := by
  intro k
  have hps := tsum_p_seq_summable hp1
  let S : ℝ := ∑' j, if j ≠ k then x_seq j else 0
  have hS0 : 0 ≤ S := tsum_nonneg (ite_ne_nonneg hx0 k)
  have hrem0 : 0 ≤ ∑' j, if j ≠ k then x_seq j ^ p else 0 :=
    tsum_nonneg (ite_ne_nonneg (fun j ↦ Real.rpow_nonneg (hx0 j) p) k)
  have hrpow_le : (∑' j, if j ≠ k then x_seq j ^ p else 0) ^ (1 / p) ≤ S := by
    calc (∑' j, if j ≠ k then x_seq j ^ p else 0) ^ (1 / p)
        ≤ (S ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hrem0 (tsum_ite_ne_rpow_le hx0 hxs hp k) (by positivity)
      _ = S := by rw [← Real.rpow_mul hS0, mul_one_div_cancel (by linarith), Real.rpow_one]
  have hpk1 := p_seq_le_one hp0 hps hp1 k
  have hp_rpow1 : p_seq k ^ (1 / p) ≤ 1 := Real.rpow_le_one (hp0 k) hpk1 (by positivity)
  have h1p_rpow1 := rpow_conj_inv_le_one (sub_nonneg.mpr hpk1) (by linarith [hp0 k]) hp
  have hsecond : p_seq k ^ (1 / p) * (∑' j, if j ≠ k then x_seq j ^ p else 0) ^ (1 / p) *
      (1 - p_seq k) ^ (1 / (p / (p - 1))) ≤ S := by
    calc p_seq k ^ (1 / p) * (∑' j, if j ≠ k then x_seq j ^ p else 0) ^ (1 / p) *
          (1 - p_seq k) ^ (1 / (p / (p - 1)))
        ≤ (1 * S) * 1 := by
          refine mul_le_mul (mul_le_mul hp_rpow1 hrpow_le
            (Real.rpow_nonneg hrem0 (1 / p)) zero_le_one) h1p_rpow1
            (Real.rpow_nonneg (sub_nonneg.mpr hpk1) _) (by positivity)
      _ = S := by ring
  have hfirst : x_seq k * (1 - p_seq k) ≤ 2 * S := by
    have hk' := hns k; rw [mul_comm] at hk'; exact hk'
  linarith [hcond4 k]

private lemma deriv_lower_bound_on_theta {p μ C : ℝ} (hp : 1 < p)
    (hC_large : 3 * μ / (p * C ^ (1 / p)) ≤ min 1 ((3 : ℝ) ^ (p - 2)))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    0 ≤ (1 + θ) ^ (p - 1) - 1 - 3 * μ * (p - 1) / (p * C ^ (1 / p)) * θ := by
  let a : ℝ := 3 * μ * (p - 1) / (p * C ^ (1 / p))
  let h : ℝ → ℝ := fun t ↦ (1 + t) ^ (p - 1) - 1 - a * t
  have hhderiv : ∀ t ∈ Set.Icc 0 θ, HasDerivAt h ((p - 1) * (1 + t) ^ (p - 2) - a) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (p - 1)) ((p - 1) * (1 + t) ^ (p - 2)) t := by
      have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht1)).comp t
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
      have hfun : ((fun x : ℝ ↦ x ^ (p - 1)) ∘ HAdd.hAdd 1) = fun s ↦ (1 + s) ^ (p - 1) := rfl
      rw [hfun] at hd; convert hd using 1; ring_nf
    have h3 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    convert (h1.sub (hasDerivAt_const t (1 : ℝ))).sub h3 using 1; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 θ)
    (fun t ht ↦ (hhderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hhderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have ht2 : t ≤ 2 := (interior_subset ht).2.trans hθ2
      have hpow_ge : min 1 ((3 : ℝ) ^ (p - 2)) ≤ (1 + t) ^ (p - 2) := by
        rcases le_total (p - 2) 0 with hp2 | hp2
        · exact (min_le_right 1 _).trans
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hp2)
        · exact (min_le_left 1 _).trans (Real.one_le_rpow (by linarith) hp2)
      have ha_le : a ≤ (p - 1) * min 1 ((3 : ℝ) ^ (p - 2)) := by
        have hp1 : 0 < p - 1 := by linarith
        calc a = (p - 1) * (3 * μ / (p * C ^ (1 / p))) := by dsimp [a]; ring
          _ ≤ (p - 1) * min 1 ((3 : ℝ) ^ (p - 2)) := by gcongr
      have ha_le2 : (p - 1) * min 1 ((3 : ℝ) ^ (p - 2)) ≤ (p - 1) * (1 + t) ^ (p - 2) := by
        have hp1 : 0 < p - 1 := by linarith
        gcongr
      linarith)
  have hhθ := hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hhθ; exact hhθ

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

private lemma summable_A_rpow_and_mul {ι : Type*} {p : ℝ} (hp : 1 < p)
    {p_seq x_seq y_seq A_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j) (hp1 : ∑' j, p_seq j = 1)
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq) (hy0 : ∀ j, 0 ≤ y_seq j) (hys : Summable y_seq)
    (hA0 : ∀ j, 0 ≤ A_seq j)
    (hcond4 : ∀ j, A_seq j ≤ x_seq j * (1 - p_seq j) +
      p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1)))) :
    Summable (fun j ↦ A_seq j ^ p) ∧ Summable (fun j ↦ A_seq j * y_seq j ^ (p - 1)) := by
  have hps := tsum_p_seq_summable hp1
  have hxp := summable_rpow_of_summable hx0 hxs hp.le
  have hyp := summable_rpow_of_summable hy0 hys hp.le
  let Sx : ℝ := ∑' k, x_seq k ^ p
  have hSx0 : 0 ≤ Sx := tsum_nonneg fun k ↦ Real.rpow_nonneg (hx0 k) p
  have hAp_le : ∀ j, A_seq j ^ p ≤ 2 ^ (p - 1) * (x_seq j ^ p + p_seq j * Sx) := fun j ↦ by
    have hpj1 := p_seq_le_one hp0 hps hp1 j
    have h1pj0 := sub_nonneg.mpr hpj1
    have hrem_le : ∑' k, (if k ≠ j then x_seq k ^ p else 0) ≤ Sx := by
      refine (summable_ite_ne hxp j).tsum_le_tsum (fun k ↦ ?_) hxp
      by_cases hk : k = j <;> simp [hk, Real.rpow_nonneg (hx0 j) p]
    have hrem0 : 0 ≤ ∑' k, (if k ≠ j then x_seq k ^ p else 0) :=
      tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hx0 k) p) j)
    have ht1 : x_seq j * (1 - p_seq j) ≤ x_seq j :=
      mul_le_of_le_one_right (hx0 j) (by linarith [hp0 j])
    have ht2 : p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1))) ≤ p_seq j ^ (1 / p) * Sx ^ (1 / p) := by
      have h1p_rpow := rpow_conj_inv_le_one h1pj0 (by linarith [hp0 j]) hp
      have hsr : (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) ≤ Sx ^ (1 / p) :=
        Real.rpow_le_rpow hrem0 hrem_le (by positivity)
      calc p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
            (1 - p_seq j) ^ (1 / (p / (p - 1)))
          ≤ (p_seq j ^ (1 / p) * Sx ^ (1 / p)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsr (Real.rpow_nonneg (hp0 j) (1 / p)))
              h1p_rpow (Real.rpow_nonneg h1pj0 _)
              (mul_nonneg (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hSx0 (1 / p)))
        _ = p_seq j ^ (1 / p) * Sx ^ (1 / p) := mul_one _
    have hrpow_A : A_seq j ^ p ≤ (x_seq j + p_seq j ^ (1 / p) * Sx ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (hA0 j) (show A_seq j ≤ x_seq j +
        p_seq j ^ (1 / p) * Sx ^ (1 / p) by linarith [hcond4 j]) (by linarith)
    have hrpow_split := rpow_add_le_two_rpow_mul (hx0 j)
      (mul_nonneg (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hSx0 (1 / p))) hp.le
    rw [Real.mul_rpow (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hSx0 (1 / p)),
      ← Real.rpow_mul (hp0 j), ← Real.rpow_mul hSx0,
      one_div_mul_cancel (by linarith), Real.rpow_one, Real.rpow_one] at hrpow_split
    exact hrpow_A.trans hrpow_split
  have hAp_sum := Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hA0 j) p) hAp_le
    ((hxp.add (hps.mul_right Sx)).mul_left _)
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq_sum : Summable fun j ↦ (y_seq j ^ (p - 1)) ^ (p.conjExponent) :=
    hyp.congr fun j ↦ by rw [← Real.rpow_mul (hy0 j), hpq.sub_one_mul_conj]
  exact ⟨hAp_sum, Real.summable_mul_of_Lp_Lq_of_nonneg
    hpq hA0 (fun j ↦ Real.rpow_nonneg (hy0 j) _) hAp_sum hq_sum⟩

private lemma single_coord_reduction_step {ι : Type*}
    {p μ C : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hC : 0 < C)
    (hC_large : 3 * μ / (p * C ^ (1 / p)) ≤ min 1 ((3 : ℝ) ^ (p - 2)))
    {p_seq x_seq y_seq A_seq : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p_seq j) (hp1 : ∑' j, p_seq j = 1)
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq)
    (hns_x : ∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0)
    (hy0 : ∀ j, 0 ≤ y_seq j) (hys : Summable y_seq) (hxy : ∀ j, x_seq j ≤ y_seq j)
    (hcond4 : ∀ j, A_seq j ≤ x_seq j * (1 - p_seq j) +
      p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1))))
    (k : ι) (hk_ns : 2 * ∑' j, (if j ≠ k then y_seq j else 0) < (1 - p_seq k) * y_seq k) :
    let y'_seq : ι → ℝ := fun j ↦
      if j = k then max (x_seq k) (2 * ∑' m, if m ≠ k then y_seq m else 0) else y_seq j
    (∀ j, 0 ≤ y'_seq j) ∧ Summable y'_seq ∧ (∀ j, x_seq j ≤ y'_seq j) ∧
      (∀ j, y'_seq j ≤ y_seq j) ∧
      (∀ j, (1 - p_seq j) * y'_seq j ≤ 2 * ∑' m, if m ≠ j then y'_seq m else 0) ∧
      (C * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) -
          μ * C ^ ((p - 1) / p) * (A_seq k * y'_seq k ^ (p - 1)) ≤
        C * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) -
          μ * C ^ ((p - 1) / p) * (A_seq k * y_seq k ^ (p - 1))) := by
  have hyp := summable_rpow_of_summable hy0 hys hp.le
  let Y_rem : ℝ := ∑' j, if j ≠ k then y_seq j else 0
  have hY_rem0 : 0 ≤ Y_rem := tsum_nonneg (ite_ne_nonneg hy0 k)
  let y'_k : ℝ := max (x_seq k) (2 * Y_rem)
  let y'_seq : ι → ℝ := fun j ↦ if j = k then y'_k else y_seq j
  have hy'_k_ge_x : x_seq k ≤ y'_k := le_max_left _ _
  have hy'_k0 : 0 ≤ y'_k := (hx0 k).trans hy'_k_ge_x
  have h2rem_lt_yk : 2 * Y_rem < y_seq k := by
    have hk_ns' : 2 * Y_rem < (1 - p_seq k) * y_seq k := hk_ns
    nlinarith [hp0 k, hy0 k]
  have hy'_k_le : y'_k ≤ y_seq k := max_le (hxy k) h2rem_lt_yk.le
  have hy'_0 : ∀ j, 0 ≤ y'_seq j := fun j ↦ by
    by_cases hjk : j = k <;> simp [y'_seq, hjk, hy'_k0, hy0 j]
  have hy'_summ : Summable y'_seq := by
    have hupd : y'_seq = Function.update y_seq k y'_k := by
      ext j; by_cases hjk : j = k <;> simp [y'_seq, Function.update, hjk]
    rw [hupd]; exact hys.update k y'_k
  have hy'_ge_x : ∀ j, x_seq j ≤ y'_seq j := fun j ↦ by
    by_cases hjk : j = k <;> simp [y'_seq, hjk, hy'_k_ge_x, hxy j]
  have hy'_le_y : ∀ j, y'_seq j ≤ y_seq j := fun j ↦ by
    by_cases hjk : j = k <;> simp [y'_seq, hjk, hy'_k_le]
  have hrem_eq : (∑' j, if j ≠ k then y'_seq j else 0) = Y_rem :=
    tsum_congr fun j ↦ by by_cases hjk : j = k <;> simp [y'_seq, hjk]
  have hns_all : ∀ j, (1 - p_seq j) * y'_seq j ≤ 2 * ∑' m, if m ≠ j then y'_seq m else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      rw [hrem_eq]
      dsimp only [y'_seq]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rcases le_total (x_seq j) (2 * Y_rem) with hle | hle
      · have hmax_eq : y'_k = 2 * Y_rem := max_eq_right hle
        rw [hmax_eq]; nlinarith [hp0 j, hY_rem0]
      · have hmax_eq : y'_k = x_seq j := max_eq_left hle
        rw [hmax_eq]
        have hx_le_y_rem : ∑' m, (if m ≠ j then x_seq m else 0) ≤ Y_rem :=
          (summable_ite_ne hxs j).tsum_le_tsum
            (fun m ↦ by by_cases hm : m = j <;> simp [hm, hxy m]) (summable_ite_ne hys j)
        linarith [hns_x j]
    · have hy'j_eq : y'_seq j = y_seq j := by simp [y'_seq, hjk]
      have hrem_j_ge : y'_k ≤ ∑' m, if m ≠ j then y'_seq m else 0 := by
        simpa [y'_seq] using le_tsum_ne_of_ne hy'_0 hy'_summ (Ne.symm hjk)
      have hj_le_rem : y_seq j ≤ Y_rem := le_tsum_ne_of_ne hy0 hys hjk
      have hy'j_le_2yk : y'_seq j ≤ 2 * y'_k := by
        rw [hy'j_eq]; linarith [le_max_right (x_seq k) (2 * Y_rem)]
      nlinarith [hp0 j, hy'_0 j]
  have hA_bound : A_seq k ≤ 3 * Y_rem := by
    have h1 := tsum_A_bound_helper hp hp0 hp1 hx0 hxs hns_x hcond4 k
    have hx_le_y_rem : ∑' j, (if j ≠ k then x_seq j else 0) ≤ Y_rem :=
      (summable_ite_ne hxs k).tsum_le_tsum
        (fun j ↦ by by_cases hj : j = k <;> simp [hj, hxy j]) (summable_ite_ne hys k)
    change A_seq k ≤ 3 * ∑' j, (if j ≠ k then x_seq j else 0) at h1
    linarith
  let φ : ℝ → ℝ := fun t ↦
    C * ((t + Y_rem) ^ p - t ^ p) - μ * C ^ ((p - 1) / p) * (A_seq k * t ^ (p - 1))
  have hφ_mono : φ y'_k ≤ φ (y_seq k) := by
    rcases eq_or_lt_of_le hy'_k_le with hy'_eq | hy'_lt
    · rw [hy'_eq]
    · have hφ_deriv : ∀ t ∈ Set.Icc y'_k (y_seq k), 0 < t →
          HasDerivAt φ (C * p * ((t + Y_rem) ^ (p - 1) - t ^ (p - 1)) -
            μ * C ^ ((p - 1) / p) * A_seq k * (p - 1) * t ^ (p - 2)) t := by
        intro t _ htpos
        have h1 : HasDerivAt (fun s : ℝ ↦ (s + Y_rem) ^ p) (p * (t + Y_rem) ^ (p - 1)) t := by
          have hd := (Real.hasDerivAt_rpow_const (Or.inr hp.le)).comp t
            ((hasDerivAt_id t).add_const Y_rem)
          have hfun : ((fun x : ℝ ↦ x ^ p) ∘ fun x ↦ id x + Y_rem) = fun s ↦ (s + Y_rem) ^ p := rfl
          rw [hfun] at hd; simpa using hd
        have h3 : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
          convert Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl htpos.ne') using 1
          ring_nf
        have h4 := ((h1.sub (Real.hasDerivAt_rpow_const (Or.inr hp.le))).const_mul C).sub
          ((h3.const_mul (A_seq k)).const_mul (μ * C ^ ((p - 1) / p)))
        convert h4 using 1; ring
      have hcont : ContinuousOn φ (Set.Icc y'_k (y_seq k)) := fun t ht ↦ by
        have h1 : ContinuousAt (fun s : ℝ ↦ (s + Y_rem) ^ p) t :=
          ((continuous_id.add continuous_const).rpow_const
            (fun _ ↦ Or.inr (by linarith))).continuousAt
        have h2 : ContinuousAt (fun s : ℝ ↦ s ^ p) t :=
          (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
        have h3 : ContinuousAt (fun s : ℝ ↦ s ^ (p - 1)) t :=
          (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
        exact (((h1.sub h2).const_mul C).sub
          ((h3.const_mul (A_seq k)).const_mul (μ * C ^ ((p - 1) / p)))).continuousWithinAt
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y'_k (y_seq k)) hcont
        (fun t ht ↦ by
          have ht_in := interior_subset ht
          rw [interior_Icc] at ht
          exact (hφ_deriv t ht_in (hy'_k0.trans_lt ht.1)).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htpos : 0 < t := hy'_k0.trans_lt ht.1
          have h2Y_lt_t : 2 * Y_rem < t := (le_max_right (x_seq k) (2 * Y_rem)).trans_lt ht.1
          let θ : ℝ := Y_rem / t
          have hθ0 : 0 ≤ θ := div_nonneg hY_rem0 htpos.le
          have hθ2 : θ ≤ 2 := by rw [div_le_iff₀ htpos]; linarith [hY_rem0]
          have hbase := deriv_lower_bound_on_theta hp hC_large hθ0 hθ2
          have ht_p1 : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos htpos _
          have ht_add_eq : (t + Y_rem) ^ (p - 1) = t ^ (p - 1) * (1 + θ) ^ (p - 1) := by
            have hfac : t + Y_rem = t * (1 + θ) := by dsimp [θ]; field_simp [htpos.ne']
            rw [hfac, Real.mul_rpow htpos.le (by linarith)]
          have hC_eq := rpow_split_one hC (show p ≠ 0 by linarith)
          have hC1p : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hC _
          have hCp1p : 0 < C ^ ((p - 1) / p) := Real.rpow_pos_of_pos hC _
          have hA_le_3θ : A_seq k / t ≤ 3 * θ :=
            (div_le_div_of_nonneg_right hA_bound htpos.le).trans_eq (by dsimp [θ]; ring)
          have hterm_eq : t ^ (p - 2) = t ^ (p - 1) / t := by
            rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one htpos.ne']
          have hterm2_eq : μ * C ^ ((p - 1) / p) * A_seq k * (p - 1) * t ^ (p - 2) =
              C * p * t ^ (p - 1) * (μ * (p - 1) / (p * C ^ (1 / p)) * (A_seq k / t)) := by
            rw [hterm_eq]
            calc μ * C ^ ((p - 1) / p) * A_seq k * (p - 1) * (t ^ (p - 1) / t)
                = (C ^ (1 / p) * C ^ ((p - 1) / p)) * p * t ^ (p - 1) *
                    (μ * (p - 1) / (p * C ^ (1 / p)) * (A_seq k / t)) := by
                  field_simp [hC1p.ne', hCp1p.ne', htpos.ne', show p ≠ 0 by linarith]
              _ = _ := by rw [← hC_eq]
          have hcalc : C * p * ((t + Y_rem) ^ (p - 1) - t ^ (p - 1)) -
              μ * C ^ ((p - 1) / p) * A_seq k * (p - 1) * t ^ (p - 2) =
              C * p * t ^ (p - 1) * ((1 + θ) ^ (p - 1) - 1 -
                μ * (p - 1) / (p * C ^ (1 / p)) * (A_seq k / t)) := by
            rw [ht_add_eq, hterm2_eq]; ring
          have hinner : 0 ≤ (1 + θ) ^ (p - 1) - 1 -
              μ * (p - 1) / (p * C ^ (1 / p)) * (A_seq k / t) := by
            have hcoef : 0 ≤ μ * (p - 1) / (p * C ^ (1 / p)) :=
              div_nonneg (mul_nonneg hμ.le (by linarith))
                (mul_nonneg (by linarith) (Real.rpow_nonneg hC.le _))
            have hmul : μ * (p - 1) / (p * C ^ (1 / p)) * (A_seq k / t) ≤
                3 * μ * (p - 1) / (p * C ^ (1 / p)) * θ :=
              (mul_le_mul_of_nonneg_left hA_le_3θ hcoef).trans_eq (by ring)
            linarith
          rw [hcalc]
          exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith)) ht_p1.le) hinner)
      exact hmono ⟨le_rfl, hy'_k_le⟩ ⟨hy'_k_le, le_rfl⟩ hy'_k_le
  refine ⟨hy'_0, hy'_summ, hy'_ge_x, hy'_le_y, hns_all, ?_⟩
  have hy'_rpow_summ := summable_rpow_of_summable hy'_0 hy'_summ hp.le
  have hsplit_y' : ∑' j, y'_seq j = y'_k + Y_rem := by
    have hs := tsum_eq_add_tsum_ne hy'_summ k
    have hy'k_eq : y'_seq k = y'_k := by simp [y'_seq]
    rw [hy'k_eq, hrem_eq] at hs; exact hs
  have hsplit_y'p : ∑' j, y'_seq j ^ p = y'_k ^ p + ∑' j, if j ≠ k then y'_seq j ^ p else 0 := by
    simpa [y'_seq] using tsum_eq_add_tsum_ne hy'_rpow_summ k
  have hrem_p_eq : (∑' j, if j ≠ k then y'_seq j ^ p else 0) =
      ∑' j, if j ≠ k then y_seq j ^ p else 0 :=
    tsum_congr fun j ↦ by by_cases hjk : j = k <;> simp [y'_seq, hjk]
  have hy'k_fun : (fun j ↦ if j = k then
      max (x_seq k) (2 * ∑' m, if m ≠ k then y_seq m else 0) else y_seq j) k = y'_k := by
    dsimp only [y'_k, Y_rem]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rw [hsplit_y', hsplit_y'p, hrem_p_eq, hy'k_fun, tsum_eq_add_tsum_ne hys k,
    tsum_eq_add_tsum_ne hyp k]
  dsimp [φ] at hφ_mono
  linarith

private lemma exists_non_singular_reduction {ι : Type*}
    {p μ C : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hC : 0 < C)
    (hC_large : 3 * μ / (p * C ^ (1 / p)) ≤ min 1 ((3 : ℝ) ^ (p - 2)))
    {p_seq x_seq y_seq A_seq : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p_seq j) (hp1 : ∑' j, p_seq j = 1)
    (hx0 : ∀ j, 0 ≤ x_seq j) (hxs : Summable x_seq)
    (hns_x : ∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0)
    (hy0 : ∀ j, 0 ≤ y_seq j) (hys : Summable y_seq) (hxy : ∀ j, x_seq j ≤ y_seq j)
    (hA0 : ∀ j, 0 ≤ A_seq j)
    (hcond4 : ∀ j, A_seq j ≤ x_seq j * (1 - p_seq j) +
      p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1)))) :
    ∃ y'_seq : ι → ℝ,
      (∀ j, 0 ≤ y'_seq j) ∧ Summable y'_seq ∧ (∀ j, x_seq j ≤ y'_seq j) ∧
        (∀ j, y'_seq j ≤ y_seq j) ∧
        (∀ j, (1 - p_seq j) * y'_seq j ≤ 2 * ∑' k, if k ≠ j then y'_seq k else 0) ∧
        (C * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) -
            (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1)) ≤
          C * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) -
            (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y_seq j ^ (p - 1))) := by
  by_cases hall : ∀ j, (1 - p_seq j) * y_seq j ≤ 2 * ∑' k, if k ≠ j then y_seq k else 0
  · exact ⟨y_seq, hy0, hys, hxy, fun _ ↦ le_rfl, hall, le_rfl⟩
  · push Not at hall
    obtain ⟨k, hk_ns⟩ := hall
    obtain ⟨hy'0, hy's, hxy', hy'y, hns_y', hineq_k⟩ :=
      single_coord_reduction_step hp hμ hC hC_large hp0 hp1 hx0 hxs hns_x hy0 hys hxy hcond4 k hk_ns
    let y'_seq : ι → ℝ := fun j ↦
      if j = k then max (x_seq k) (2 * ∑' m, if m ≠ k then y_seq m else 0) else y_seq j
    have hy_mul_summ : Summable fun j ↦ μ * C ^ ((p - 1) / p) * A_seq j * y_seq j ^ (p - 1) :=
      ((summable_A_rpow_and_mul hp hp0 hp1 hx0 hxs hy0 hys hA0 hcond4).2.mul_left
        (μ * C ^ ((p - 1) / p))).congr fun j ↦ by ring
    have hy'_mul_summ : Summable fun j ↦ μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1) :=
      ((summable_A_rpow_and_mul hp hp0 hp1 hx0 hxs hy'0 hy's hA0 hcond4).2.mul_left
        (μ * C ^ ((p - 1) / p))).congr fun j ↦ by ring
    have hrem_mul_eq : (∑' j, if j ≠ k then
        μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1) else 0) =
        ∑' j, if j ≠ k then
          μ * C ^ ((p - 1) / p) * A_seq j * y_seq j ^ (p - 1) else 0 :=
      tsum_congr fun j ↦ by by_cases hjk : j = k <;> simp [y'_seq, hjk]
    refine ⟨y'_seq, hy'0, hy's, hxy', hy'y, hns_y', ?_⟩
    rw [tsum_eq_add_tsum_ne hy'_mul_summ k, tsum_eq_add_tsum_ne hy_mul_summ k, hrem_mul_eq]
    linarith

private lemma tsum_p_mul_ite_ne_comm {ι : Type*} (p_seq u_seq : ι → ℝ)
    (hp0 : ∀ j, 0 ≤ p_seq j) (hps : Summable p_seq)
    (hu0 : ∀ k, 0 ≤ u_seq k) (hus : Summable u_seq) :
    (∑' j, p_seq j * ∑' k, if k ≠ j then u_seq k else 0) =
      ∑' k, u_seq k * ∑' j, if j ≠ k then p_seq j else 0 := by
  let f : ι × ι → ℝ := fun z ↦ if z.2 ≠ z.1 then p_seq z.1 * u_seq z.2 else 0
  have hf0 : 0 ≤ f := fun z ↦ by
    dsimp [f]
    by_cases h : z.2 = z.1
    · simp [h]
    · simp [h, mul_nonneg (hp0 z.1) (hu0 z.2)]
  have hrow : ∀ j, Summable fun k ↦ f (j, k) := fun j ↦ by
    have hsub : (fun k ↦ f (j, k)) = fun k ↦ p_seq j * (if k ≠ j then u_seq k else 0) := by
      ext k; dsimp [f]; split_ifs <;> ring
    rw [hsub]; exact (summable_ite_ne hus j).mul_left _
  have hrow_tsum : ∀ j, (∑' k, f (j, k)) = p_seq j * ∑' k, if k ≠ j then u_seq k else 0 :=
    fun j ↦ by
      have hsub : (fun k ↦ f (j, k)) = fun k ↦ p_seq j * (if k ≠ j then u_seq k else 0) := by
        ext k; dsimp [f]; split_ifs <;> ring
      rw [hsub, tsum_mul_left]
  have houter_le : ∀ j, (∑' k, f (j, k)) ≤ p_seq j * ∑' k, u_seq k := fun j ↦ by
    rw [hrow_tsum]
    refine mul_le_mul_of_nonneg_left ?_ (hp0 j)
    refine (summable_ite_ne hus j).tsum_le_tsum (fun k ↦ ?_) hus
    by_cases hk : k = j <;> simp [hk, hu0 j]
  have hf_prod : Summable f := (summable_prod_of_nonneg hf0).2
    ⟨hrow, Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ hf0 (j, k)) houter_le
      (hps.mul_right _)⟩
  let swap : ι × ι ≃ ι × ι := ⟨fun z ↦ (z.2, z.1), fun z ↦ (z.2, z.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : ι × ι → ℝ := fun z ↦ f (swap z)
  have hg0 : 0 ≤ g := fun z ↦ hf0 (swap z)
  have hg_prod : Summable g := swap.summable_iff.mpr hf_prod
  have hg_col : ∀ k, Summable fun j ↦ g (k, j) := ((summable_prod_of_nonneg hg0).1 hg_prod).1
  have hcol_tsum : ∀ k, (∑' j, g (k, j)) = u_seq k * ∑' j, if j ≠ k then p_seq j else 0 :=
    fun k ↦ by
      have hsub : (fun j ↦ g (k, j)) = fun j ↦ u_seq k * (if j ≠ k then p_seq j else 0) := by
        ext j; dsimp [g, f, swap]
        by_cases hjk : j = k
        · simp [hjk]
        · simp [hjk, Ne.symm hjk, mul_comm]
      rw [hsub, tsum_mul_left]
  calc (∑' j, p_seq j * ∑' k, if k ≠ j then u_seq k else 0)
      = ∑' j, ∑' k, f (j, k) := tsum_congr fun j ↦ (hrow_tsum j).symm
    _ = ∑' k, ∑' j, g (k, j) := by
          rw [← hf_prod.tsum_prod' hrow, ← hg_prod.tsum_prod' hg_col, ← swap.tsum_eq]
    _ = ∑' k, u_seq k * ∑' j, if j ≠ k then p_seq j else 0 := tsum_congr hcol_tsum

private lemma tsum_p_mul_ite_ne_rpow {ι : Type*} {p_seq y_seq : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p_seq j) (hps : Summable p_seq) (hp1 : ∑' j, p_seq j = 1)
    (hy0 : ∀ j, 0 ≤ y_seq j) {p : ℝ} (hyp : Summable fun j ↦ y_seq j ^ p) :
    (∑' j, p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) =
      ∑' k, (1 - p_seq k) * y_seq k ^ p := by
  rw [tsum_p_mul_ite_ne_comm p_seq (fun k ↦ y_seq k ^ p) hp0 hps
    (fun k ↦ Real.rpow_nonneg (hy0 k) p) hyp]
  refine tsum_congr fun k ↦ ?_
  have hrem : (∑' j, if j ≠ k then p_seq j else 0) = 1 - p_seq k := by
    linarith [tsum_eq_add_tsum_ne hps k, hp1]
  rw [hrem, mul_comm]

private lemma summable_one_sub_mul_rpow {ι : Type*} {p_seq y_seq : ι → ℝ}
    (hp0 : ∀ j, 0 ≤ p_seq j) (hps : Summable p_seq) (hp1 : ∑' j, p_seq j = 1)
    (hy0 : ∀ j, 0 ≤ y_seq j) {p : ℝ} (hyp : Summable fun j ↦ y_seq j ^ p) :
    Summable fun j ↦ (1 - p_seq j) * y_seq j ^ p :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)) (Real.rpow_nonneg (hy0 j) p))
    (fun j ↦ mul_le_of_le_one_left (Real.rpow_nonneg (hy0 j) p) (by linarith [hp0 j])) hyp

private lemma tsum_one_sub_mul_rpow_le_gap {ι : Type*}
    {p c : ℝ} (hp : 1 < p) (hc0 : 0 ≤ c)
    (hgap : ∀ (p_seq x_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ x_seq j) → Summable x_seq →
      (∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0) →
      ∀ j₁ : ι, (∀ j, p_seq j ≤ p_seq j₁) →
      c * ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p) ≤
        (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p)
    {p_seq y_seq : ι → ℝ} (hp0 : ∀ j, 0 ≤ p_seq j) (hp1 : ∑' j, p_seq j = 1)
    (hy0 : ∀ j, 0 ≤ y_seq j) (hys : Summable y_seq)
    (hns : ∀ j, (1 - p_seq j) * y_seq j ≤ 2 * ∑' k, if k ≠ j then y_seq k else 0) :
    c * ∑' j, (1 - p_seq j) * y_seq j ^ p ≤ (∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p := by
  classical
  have hps := tsum_p_seq_summable hp1
  have hyp := summable_rpow_of_summable hy0 hys hp.le
  obtain ⟨j₁, hj₁⟩ := exists_max_of_summable_nonneg hp0 hps (by linarith)
  have h_ns_gap := hgap p_seq y_seq hp0 hp1 hy0 hys hns j₁ hj₁
  have hprod_sum := summable_one_sub_mul_rpow hp0 hps hp1 hy0 hyp
  have hsplit := tsum_eq_add_tsum_ne hprod_sum j₁
  have hrem_le : (∑' j, if j ≠ j₁ then (1 - p_seq j) * y_seq j ^ p else 0) ≤
      (∑' k, if k ≠ j₁ then y_seq k else 0) ^ p := by
    have h1 : (∑' j, if j ≠ j₁ then (1 - p_seq j) * y_seq j ^ p else 0) ≤
        ∑' j, if j ≠ j₁ then y_seq j ^ p else 0 := by
      refine (summable_ite_ne hprod_sum j₁).tsum_le_tsum (fun j ↦ ?_) (summable_ite_ne hyp j₁)
      by_cases hj : j = j₁
      · simp [hj]
      · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (hy0 j) p) (by linarith [hp0 j])
    exact h1.trans (tsum_ite_ne_rpow_le hy0 hys hp j₁)
  exact (mul_le_mul_of_nonneg_left (by linarith) hc0).trans h_ns_gap

end Auxiliary

/-- Non-singularity lemma: for any `p > 1`, there exists `c > 0`
(depending only on `p`) such that whenever probability weights `p_seq` and non-negative summable
numbers `x_seq` satisfy the non-singularity condition
`(1 - p_seq j) * x_seq j ≤ 2 * ∑' k ≠ j, x_seq k` and `j₁` maximizes `p_seq`, we have
`c * ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k ≠ j₁, x_seq k) ^ p) ≤`
`(∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p`. -/
theorem non_singular_rpow_gap {p : ℝ} (hp : 1 < p) :
    ∃ c > 0, ∀ {ι : Type*} [Countable ι] (p_seq x_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ x_seq j) → Summable x_seq →
      (∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0) →
      ∀ j₁ : ι, (∀ j, p_seq j ≤ p_seq j₁) →
      c * ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p) ≤
        (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
  classical
  refine ⟨min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3), ?_, ?_⟩
  · have h1 : (4 / 5 : ℝ) ^ (p - 1) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    exact lt_min (by linarith) (by linarith)
  · intro ι _ p_seq x_seq hp0 hp1 hx0 hxs hns j₁ hmax
    have hps := tsum_p_seq_summable hp1
    by_cases hsum0 : ∑' j, x_seq j = 0
    · have hzero : ∀ j, x_seq j = 0 := fun j ↦ by
        have hle := hxs.le_tsum j (fun k _ ↦ hx0 k); linarith [hx0 j]
      have hp0' : p ≠ 0 := by linarith
      simp [hzero, hp0']
    · have hS_pos : 0 < ∑' j, x_seq j := lt_of_le_of_ne (tsum_nonneg hx0) (Ne.symm hsum0)
      let S : ℝ := ∑' j, x_seq j
      let u_seq : ι → ℝ := fun j ↦ x_seq j / S
      have husum : ∑' j, u_seq j = 1 := by dsimp [u_seq]; rw [tsum_div_const, div_self hS_pos.ne']
      have huns : ∀ j, (1 - p_seq j) * u_seq j ≤ 2 * ∑' k, if k ≠ j then u_seq k else 0 := by
        intro j
        have h2 : (∑' k, if k ≠ j then u_seq k else 0) =
            (∑' k, if k ≠ j then x_seq k else 0) / S := by
          have hfun : (fun k ↦ if k ≠ j then u_seq k else 0) =
              fun k ↦ (if k ≠ j then x_seq k else 0) / S := by
            ext k; by_cases hk : k = j <;> simp [hk, u_seq]
          rw [hfun, tsum_div_const]
        rw [show (1 - p_seq j) * u_seq j = ((1 - p_seq j) * x_seq j) / S by dsimp [u_seq]; ring, h2]
        have hdiv : ((1 - p_seq j) * x_seq j) / S ≤
            2 * ((∑' k, if k ≠ j then x_seq k else 0) / S) :=
          (div_le_div_of_nonneg_right (hns j) hS_pos.le).trans_eq (mul_div_assoc _ _ _)
        linarith
      have hnorm := non_singular_rpow_gap_norm_one hp hp0 hps hp1
        (fun j ↦ div_nonneg (hx0 j) hS_pos.le) (hxs.div_const S) husum huns hmax
      have hSp_pos : 0 < S ^ p := Real.rpow_pos_of_pos hS_pos p
      have hmul := mul_le_mul_of_nonneg_left hnorm hSp_pos.le
      have hu_j1 : S ^ p * ((1 - p_seq j₁) * u_seq j₁ ^ p) = (1 - p_seq j₁) * x_seq j₁ ^ p := by
        dsimp [u_seq, S]; rw [Real.div_rpow (hx0 j₁) hS_pos.le]; field_simp [hSp_pos.ne']
      have hu_rem : S ^ p * (∑' k, if k ≠ j₁ then u_seq k else 0) ^ p =
          (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p := by
        have h2 : (∑' k, if k ≠ j₁ then u_seq k else 0) =
            (∑' k, if k ≠ j₁ then x_seq k else 0) / S := by
          have hfun : (fun k ↦ if k ≠ j₁ then u_seq k else 0) =
              fun k ↦ (if k ≠ j₁ then x_seq k else 0) / S := by
            ext k; by_cases hk : k = j₁ <;> simp [hk, u_seq]
          rw [hfun, tsum_div_const]
        rw [h2, Real.div_rpow (tsum_nonneg (ite_ne_nonneg hx0 j₁)) hS_pos.le]
        dsimp [S]; field_simp [hSp_pos.ne']
      have hu_rpow_sum : S ^ p * ∑' j, u_seq j ^ p = ∑' j, x_seq j ^ p := by
        have hfun : (fun j ↦ S ^ p * u_seq j ^ p) = fun j ↦ x_seq j ^ p := by
          ext j; dsimp [u_seq, S]; rw [Real.div_rpow (hx0 j) hS_pos.le]; field_simp [hSp_pos.ne']
        rw [← tsum_mul_left, hfun]
      have hlhs_scale : S ^ p * (min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
          ((1 - p_seq j₁) * u_seq j₁ ^ p + (∑' k, if k ≠ j₁ then u_seq k else 0) ^ p)) =
          min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
            ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p) := by
        calc S ^ p * (min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
              ((1 - p_seq j₁) * u_seq j₁ ^ p + (∑' k, if k ≠ j₁ then u_seq k else 0) ^ p))
            = min (1 - (4 / 5 : ℝ) ^ (p - 1)) ((p - 1) / 3) *
                (S ^ p * ((1 - p_seq j₁) * u_seq j₁ ^ p) +
                  S ^ p * (∑' k, if k ≠ j₁ then u_seq k else 0) ^ p) := by ring
          _ = _ := by rw [hu_j1, hu_rem]
      have hrhs_scale : S ^ p * ((∑' j, u_seq j) ^ p - ∑' j, u_seq j ^ p) =
          (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
        calc S ^ p * ((∑' j, u_seq j) ^ p - ∑' j, u_seq j ^ p)
            = S ^ p * (∑' j, u_seq j) ^ p - S ^ p * ∑' j, u_seq j ^ p := by ring
          _ = (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
                rw [husum, Real.one_rpow, mul_one, hu_rpow_sum]
      linarith

/-- Convenience wrapper for `non_singular_rpow_gap` finding a maximizing index `j₁` from
`[Nonempty ι]`. -/
theorem non_singular_rpow_gap_exists_max {p : ℝ} (hp : 1 < p) :
    ∃ c > 0, ∀ {ι : Type*} [Countable ι] [Nonempty ι] (p_seq x_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ x_seq j) → Summable x_seq →
      (∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0) →
      ∃ j₁ : ι, (∀ j, p_seq j ≤ p_seq j₁) ∧
        c * ((1 - p_seq j₁) * x_seq j₁ ^ p + (∑' k, if k ≠ j₁ then x_seq k else 0) ^ p) ≤
          (∑' j, x_seq j) ^ p - ∑' j, x_seq j ^ p := by
  obtain ⟨c, hc0, hmain⟩ := non_singular_rpow_gap hp
  refine ⟨c, hc0, fun {ι} _ _ p_seq x_seq hp0 hp1 hx0 hxs hns ↦ ?_⟩
  obtain ⟨j₁, hj₁⟩ := exists_max_of_summable_nonneg hp0 (tsum_p_seq_summable hp1) (by linarith)
  exact ⟨j₁, hj₁, hmain p_seq x_seq hp0 hp1 hx0 hxs hns j₁ hj₁⟩

/-- First reduced numerical inequality: under `(cond1)`, `(cond3)` for `y_seq`,
and `(cond4)` with `x_seq = y_seq`, `A_seq ^ p` is summable and bounded by a constant `C₁ > 0`
depending only on `p > 1` times `(∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p`. -/
theorem sum_rpow_le_gap {p : ℝ} (hp : 1 < p) :
    ∃ C₁ > 0, ∀ {ι : Type*} [Countable ι] (p_seq y_seq A_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ y_seq j) → Summable y_seq →
      (∀ j, (1 - p_seq j) * y_seq j ≤ 2 * ∑' k, if k ≠ j then y_seq k else 0) →
      (∀ j, 0 ≤ A_seq j) →
      (∀ j, A_seq j ≤ y_seq j * (1 - p_seq j) +
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
          (1 - p_seq j) ^ (1 / (p / (p - 1)))) →
      Summable (fun j ↦ A_seq j ^ p) ∧
        ∑' j, A_seq j ^ p ≤ C₁ * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by
  classical
  obtain ⟨c, hc0, hgap⟩ := non_singular_rpow_gap hp
  refine ⟨2 ^ p / c, by positivity, fun {ι} _ p_seq y_seq A_seq hp0 hp1 hy0 hys hns hA0 hcond4 ↦ ?_⟩
  have hps := tsum_p_seq_summable hp1
  have hyp := summable_rpow_of_summable hy0 hys hp.le
  have hAp_sum := (summable_A_rpow_and_mul hp hp0 hp1 hy0 hys hy0 hys hA0 hcond4).1
  refine ⟨hAp_sum, ?_⟩
  have hterm_le : ∀ j, A_seq j ^ p ≤
      2 ^ (p - 1) * (y_seq j ^ p * (1 - p_seq j) ^ p +
        p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) := fun j ↦ by
    have h1pj0 := sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)
    have hrem0 : 0 ≤ ∑' k, if k ≠ j then y_seq k ^ p else 0 :=
      tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j)
    have h1p_rpow := rpow_conj_inv_le_one h1pj0 (by linarith [hp0 j]) hp
    have hsec : p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1))) ≤
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) := by
      calc _ ≤ p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) * 1 := by
            gcongr
            exact mul_nonneg (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hrem0 (1 / p))
        _ = _ := mul_one _
    have hpow : A_seq j ^ p ≤ (y_seq j * (1 - p_seq j) +
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (hA0 j) (show A_seq j ≤ y_seq j * (1 - p_seq j) +
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) by
        linarith [hcond4 j]) (by linarith)
    have hsplit := rpow_add_le_two_rpow_mul (mul_nonneg (hy0 j) h1pj0)
      (mul_nonneg (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hrem0 (1 / p))) hp.le
    rw [Real.mul_rpow (hy0 j) h1pj0,
      Real.mul_rpow (Real.rpow_nonneg (hp0 j) (1 / p)) (Real.rpow_nonneg hrem0 (1 / p)),
      ← Real.rpow_mul (hp0 j), ← Real.rpow_mul hrem0,
      one_div_mul_cancel (by linarith), Real.rpow_one, Real.rpow_one] at hsplit
    exact hpow.trans hsplit
  have hsum1 : Summable fun j ↦ y_seq j ^ p * (1 - p_seq j) ^ p :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.rpow_nonneg (hy0 j) p)
      (Real.rpow_nonneg (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)) p))
      (fun j ↦ mul_le_of_le_one_right (Real.rpow_nonneg (hy0 j) p)
        (Real.rpow_le_one (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j))
          (by linarith [hp0 j]) (by linarith))) hyp
  have hsum2 : Summable fun j ↦ p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0 :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp0 j)
      (tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j)))
      (fun j ↦ mul_le_mul_of_nonneg_left
        ((summable_ite_ne hyp j).tsum_le_tsum
          (fun k ↦ by by_cases hk : k = j <;> simp [hk, Real.rpow_nonneg (hy0 j) p]) hyp)
        (hp0 j)) (hps.mul_right (∑' k, y_seq k ^ p))
  have hle1 : ∑' j, A_seq j ^ p ≤ 2 ^ (p - 1) *
      ((∑' j, y_seq j ^ p * (1 - p_seq j) ^ p) +
        ∑' j, p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) := by
    calc ∑' j, A_seq j ^ p
        ≤ ∑' j, 2 ^ (p - 1) * (y_seq j ^ p * (1 - p_seq j) ^ p +
            p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) :=
          hAp_sum.tsum_le_tsum hterm_le ((hsum1.add hsum2).mul_left _)
      _ = 2 ^ (p - 1) * ∑' j, (y_seq j ^ p * (1 - p_seq j) ^ p +
            p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) := tsum_mul_left
      _ = _ := by rw [hsum1.tsum_add hsum2]
  have h1_le : (∑' j, y_seq j ^ p * (1 - p_seq j) ^ p) ≤ ∑' j, (1 - p_seq j) * y_seq j ^ p := by
    refine hsum1.tsum_le_tsum (fun j ↦ ?_) (summable_one_sub_mul_rpow hp0 hps hp1 hy0 hyp)
    have hpow_le := Real.rpow_le_self_of_le_one
      (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)) (by linarith [hp0 j]) hp.le
    calc y_seq j ^ p * (1 - p_seq j) ^ p ≤ y_seq j ^ p * (1 - p_seq j) := by
          gcongr; exact Real.rpow_nonneg (hy0 j) p
      _ = (1 - p_seq j) * y_seq j ^ p := mul_comm _ _
  have h2_le : ∑' j, (1 - p_seq j) * y_seq j ^ p ≤
      (1 / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by
    have hgap_y := tsum_one_sub_mul_rpow_le_gap hp hc0.le
      (fun p_s x_s ↦ hgap p_s x_s) hp0 hp1 hy0 hys hns
    rw [one_div_mul_eq_div, le_div_iff₀ hc0]; linarith
  have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    rw [← Real.rpow_add_one (by norm_num) (p - 1), sub_add_cancel]
  calc ∑' j, A_seq j ^ p
      ≤ 2 ^ (p - 1) * (2 * ∑' j, (1 - p_seq j) * y_seq j ^ p) := by
        rw [tsum_p_mul_ite_ne_rpow hp0 hps hp1 hy0 hyp] at hle1
        have h2pow : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
        nlinarith [h1_le]
    _ = 2 ^ p * ∑' j, (1 - p_seq j) * y_seq j ^ p := by rw [← mul_assoc, h2p]
    _ ≤ 2 ^ p * ((1 / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p)) := by gcongr
    _ = (2 ^ p / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by ring

/-- Second reduced numerical inequality: under `(cond1)`, `(cond3)` for `y_seq`,
and `(cond4)` with `x_seq = y_seq`, `A_seq * y_seq ^ (p - 1)` is summable and bounded by a
constant `C₂ > 0` depending only on `p > 1` times `(∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p`. -/
theorem sum_mul_rpow_le_gap {p : ℝ} (hp : 1 < p) :
    ∃ C₂ > 0, ∀ {ι : Type*} [Countable ι] (p_seq y_seq A_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ y_seq j) → Summable y_seq →
      (∀ j, (1 - p_seq j) * y_seq j ≤ 2 * ∑' k, if k ≠ j then y_seq k else 0) →
      (∀ j, 0 ≤ A_seq j) →
      (∀ j, A_seq j ≤ y_seq j * (1 - p_seq j) +
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
          (1 - p_seq j) ^ (1 / (p / (p - 1)))) →
      Summable (fun j ↦ A_seq j * y_seq j ^ (p - 1)) ∧
        ∑' j, A_seq j * y_seq j ^ (p - 1) ≤ C₂ * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by
  classical
  obtain ⟨c, hc0, hgap⟩ := non_singular_rpow_gap hp
  refine ⟨2 / c, by positivity, fun {ι} _ p_seq y_seq A_seq hp0 hp1 hy0 hys hns hA0 hcond4 ↦ ?_⟩
  have hps := tsum_p_seq_summable hp1
  have hyp := summable_rpow_of_summable hy0 hys hp.le
  have hmul_sum := (summable_A_rpow_and_mul hp hp0 hp1 hy0 hys hy0 hys hA0 hcond4).2
  refine ⟨hmul_sum, ?_⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  let q : ℝ := p.conjExponent
  have hq_eq : q = p / (p - 1) := hpq.conjugate_eq
  have hinv_add : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  let u : ι → ℝ := fun j ↦ (y_seq j ^ p * (1 - p_seq j)) ^ (1 / q)
  let v : ι → ℝ := fun j ↦ (p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p)
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (hy0 j) p) (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j))) _
  have hv0 : ∀ j, 0 ≤ v j := fun j ↦ Real.rpow_nonneg (mul_nonneg (hp0 j)
    (tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j))) _
  have hterm_le : ∀ j, A_seq j * y_seq j ^ (p - 1) ≤ (1 - p_seq j) * y_seq j ^ p + u j * v j := by
    intro j
    have hyj1p : y_seq j * y_seq j ^ (p - 1) = y_seq j ^ p := by
      rcases eq_or_lt_of_le (hy0 j) with hyj0 | hyjpos
      · rw [← hyj0, zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_one_add' (hy0 j) (y := p - 1) (by linarith), add_sub_cancel]
    have hpow_y : y_seq j ^ (p - 1) = (y_seq j ^ p) ^ (1 / q) := by
      rw [← Real.rpow_mul (hy0 j)]; congr 1
      have h1 : p * (1 / q) = p - 1 := by rw [mul_one_div]; exact hpq.div_conj_eq_sub_one
      exact h1.symm
    have hsecond_eq : p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1))) * y_seq j ^ (p - 1) = u j * v j := by
      have h1pj0 := sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)
      have hrem0 : 0 ≤ ∑' k, if k ≠ j then y_seq k ^ p else 0 :=
        tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j)
      have hu_eq : u j = (1 - p_seq j) ^ (1 / q) * (y_seq j ^ p) ^ (1 / q) := by
        dsimp [u]; rw [mul_comm, Real.mul_rpow h1pj0 (Real.rpow_nonneg (hy0 j) p)]
      have hv_eq : v j = p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) :=
        by dsimp [v]; exact Real.mul_rpow (hp0 j) hrem0
      rw [hu_eq, hv_eq, hpow_y, ← hq_eq]; ring
    calc A_seq j * y_seq j ^ (p - 1)
        ≤ (y_seq j * (1 - p_seq j) + p_seq j ^ (1 / p) *
            (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
            (1 - p_seq j) ^ (1 / (p / (p - 1)))) * y_seq j ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (hcond4 j) (Real.rpow_nonneg (hy0 j) _)
      _ = (1 - p_seq j) * (y_seq j * y_seq j ^ (p - 1)) +
            p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y_seq k ^ p else 0) ^ (1 / p) *
            (1 - p_seq j) ^ (1 / (p / (p - 1))) * y_seq j ^ (p - 1) := by ring
      _ = (1 - p_seq j) * y_seq j ^ p + u j * v j := by rw [hyj1p, hsecond_eq]
  have huq_fn : (fun j ↦ u j ^ q) = fun j ↦ (1 - p_seq j) * y_seq j ^ p := by
    ext j; dsimp [u]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (hy0 j) p)
      (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j))),
      one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one, mul_comm]
  have hvp_fn : (fun j ↦ v j ^ p) = fun j ↦ p_seq j * ∑' k, if k ≠ j then y_seq k ^ p else 0 := by
    ext j; dsimp [v]
    rw [← Real.rpow_mul (mul_nonneg (hp0 j)
      (tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j))),
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have h1p_sum := summable_one_sub_mul_rpow hp0 hps hp1 hy0 hyp
  have hvp_sum : Summable fun j ↦ v j ^ p := by
    rw [hvp_fn]
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp0 j)
      (tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hy0 k) p) j))) (fun j ↦ ?_)
      (hps.mul_right (∑' k, y_seq k ^ p))
    exact mul_le_mul_of_nonneg_left ((summable_ite_ne hyp j).tsum_le_tsum
      (fun k ↦ by by_cases hk : k = j <;> simp [hk, Real.rpow_nonneg (hy0 j) p]) hyp) (hp0 j)
  have huv_holder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    hpq.symm hu0 hv0 (huq_fn ▸ h1p_sum) hvp_sum
  have huv_le : ∑' j, u j * v j ≤ ∑' j, (1 - p_seq j) * y_seq j ^ p := by
    have hinner := huv_holder.2
    rw [huq_fn, hvp_fn, tsum_p_mul_ite_ne_rpow hp0 hps hp1 hy0 hyp] at hinner
    have hS0 : 0 ≤ ∑' j, (1 - p_seq j) * y_seq j ^ p := tsum_nonneg fun j ↦
      mul_nonneg (sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)) (Real.rpow_nonneg (hy0 j) p)
    have hpow_prod : (∑' j, (1 - p_seq j) * y_seq j ^ p) ^ (1 / q) *
        (∑' j, (1 - p_seq j) * y_seq j ^ p) ^ (1 / p) = ∑' j, (1 - p_seq j) * y_seq j ^ p := by
      rw [← Real.rpow_add' hS0 (by linarith), add_comm, hinv_add, Real.rpow_one]
    exact hinner.trans_eq hpow_prod
  have hgap_y := tsum_one_sub_mul_rpow_le_gap hp hc0.le
    (fun p_s x_s ↦ hgap p_s x_s) hp0 hp1 hy0 hys hns
  have hle_sum : ∑' j, A_seq j * y_seq j ^ (p - 1) ≤ 2 * ∑' j, (1 - p_seq j) * y_seq j ^ p := by
    calc ∑' j, A_seq j * y_seq j ^ (p - 1)
        ≤ ∑' j, ((1 - p_seq j) * y_seq j ^ p + u j * v j) :=
          hmul_sum.tsum_le_tsum hterm_le (h1p_sum.add huv_holder.1)
      _ = (∑' j, (1 - p_seq j) * y_seq j ^ p) + ∑' j, u j * v j := h1p_sum.tsum_add huv_holder.1
      _ ≤ 2 * ∑' j, (1 - p_seq j) * y_seq j ^ p := by linarith
  calc ∑' j, A_seq j * y_seq j ^ (p - 1)
      ≤ 2 * ((1 / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p)) := by
        have hdiv : ∑' j, (1 - p_seq j) * y_seq j ^ p ≤
            (1 / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hc0]; linarith
        linarith
    _ = (2 / c) * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by ring

/-- Numerical inequality (`\label{numerical}`, `\label{cond1}`-`\label{cond4}`): for any `p > 1`
and `μ > 0`, there exists `C₀ > 0` depending only on `p` and
`μ` such that for any countable index type `ι`, non-negative sequences `p_seq`, `x_seq`, `y_seq`,
`A_seq` with `Summable x_seq`, `Summable y_seq`, `∑' j, p_seq j = 1`, `x_seq ≤ y_seq`,
non-singularity for `x_seq`, and the `A_seq` bound `(cond4)`, and for every `C ≥ C₀`, the series
`A_seq ^ p` and `A_seq * y_seq ^ (p - 1)` are summable and satisfy
`(∑' j, μ * A_seq j ^ p) + (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y_seq j ^ (p - 1)) ≤`
`C * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p)`. -/
theorem numerical_inequality {p μ : ℝ} (hp : 1 < p) (hμ : 0 < μ) :
    ∃ C₀ > 0, ∀ {ι : Type*} [Countable ι] (p_seq x_seq y_seq A_seq : ι → ℝ),
      (∀ j, 0 ≤ p_seq j) → ∑' j, p_seq j = 1 →
      (∀ j, 0 ≤ x_seq j) → Summable x_seq →
      (∀ j, 0 ≤ y_seq j) → Summable y_seq →
      (∀ j, x_seq j ≤ y_seq j) →
      (∀ j, (1 - p_seq j) * x_seq j ≤ 2 * ∑' k, if k ≠ j then x_seq k else 0) →
      (∀ j, 0 ≤ A_seq j) →
      (∀ j, A_seq j ≤ x_seq j * (1 - p_seq j) +
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
          (1 - p_seq j) ^ (1 / (p / (p - 1)))) →
      ∀ C ≥ C₀,
        Summable (fun j ↦ A_seq j ^ p) ∧
          Summable (fun j ↦ A_seq j * y_seq j ^ (p - 1)) ∧
          (∑' j, μ * A_seq j ^ p) +
              (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y_seq j ^ (p - 1)) ≤
            C * ((∑' j, y_seq j) ^ p - ∑' j, y_seq j ^ p) := by
  classical
  obtain ⟨C₁, hC₁_pos, hineq1⟩ := sum_rpow_le_gap hp
  obtain ⟨C₂, hC₂_pos, hineq2⟩ := sum_mul_rpow_le_gap hp
  let d : ℝ := min 1 ((3 : ℝ) ^ (p - 2))
  have hd_pos : 0 < d := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  let B₁ : ℝ := 2 * μ * C₁
  let B₂ : ℝ := (2 * μ * C₂) ^ p
  let B₃ : ℝ := (3 * μ / (p * d)) ^ p
  let C₀ : ℝ := max (max B₁ B₂) B₃
  have hC₀_pos : 0 < C₀ :=
    (show 0 < B₁ by positivity).trans_le ((le_max_left B₁ B₂).trans (le_max_left _ B₃))
  refine ⟨C₀, hC₀_pos, fun {ι} _ p_seq x_seq y_seq A_seq hp0 hp1 hx0 hxs hy0 hys hxy
      hns_x hA0 hcond4 C hC_ge ↦ ?_⟩
  have hC_pos : 0 < C := hC₀_pos.trans_le hC_ge
  obtain ⟨hAp_sum, hmul_sum⟩ := summable_A_rpow_and_mul hp hp0 hp1 hx0 hxs hy0 hys hA0 hcond4
  refine ⟨hAp_sum, hmul_sum, ?_⟩
  have hC_B₁ : B₁ ≤ C := ((le_max_left B₁ B₂).trans (le_max_left _ B₃)).trans hC_ge
  have hC_B₂ : B₂ ≤ C := ((le_max_right B₁ B₂).trans (le_max_left _ B₃)).trans hC_ge
  have hC_B₃ : B₃ ≤ C := (le_max_right _ B₃).trans hC_ge
  have hC_large : 3 * μ / (p * C ^ (1 / p)) ≤ d := by
    have h1 : (3 * μ / (p * d)) ≤ C ^ (1 / p) := by
      have hpow := Real.rpow_le_rpow (by positivity) hC_B₃ (show 0 ≤ 1 / p by positivity)
      have hB3p : B₃ ^ (1 / p) = 3 * μ / (p * d) := by
        dsimp [B₃]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
      exact hB3p ▸ hpow
    rw [div_le_iff₀ (by positivity)]
    have h2 : 3 * μ / (p * d) * (p * d) ≤ C ^ (1 / p) * (p * d) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 3 * μ / (p * d) * (p * d) = 3 * μ := by
      field_simp [show p ≠ 0 by linarith, hd_pos.ne']
    nlinarith
  obtain ⟨y'_seq, hy'0, hy's, hxy', _, hns_y', hred⟩ :=
    exists_non_singular_reduction hp hμ hC_pos hC_large hp0 hp1 hx0 hxs hns_x hy0 hys hxy
      hA0 hcond4
  have hps := tsum_p_seq_summable hp1
  have hxp := summable_rpow_of_summable hx0 hxs hp.le
  have hy'p := summable_rpow_of_summable hy'0 hy's hp.le
  have hcond4_y' : ∀ j, A_seq j ≤ y'_seq j * (1 - p_seq j) +
      p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y'_seq k ^ p else 0) ^ (1 / p) *
        (1 - p_seq j) ^ (1 / (p / (p - 1))) := by
    intro j
    have h1pj0 := sub_nonneg.mpr (p_seq_le_one hp0 hps hp1 j)
    have ht1 := mul_le_mul_of_nonneg_right (hxy' j) h1pj0
    have hrem_le : (∑' k, if k ≠ j then x_seq k ^ p else 0) ≤
        ∑' k, if k ≠ j then y'_seq k ^ p else 0 := by
      refine (summable_ite_ne hxp j).tsum_le_tsum (fun k ↦ ?_) (summable_ite_ne hy'p j)
      by_cases hk : k = j
      · simp [hk]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact Real.rpow_le_rpow (hx0 k) (hxy' k) (by linarith)
    have hrem0 : 0 ≤ ∑' k, if k ≠ j then x_seq k ^ p else 0 :=
      tsum_nonneg (ite_ne_nonneg (fun k ↦ Real.rpow_nonneg (hx0 k) p) j)
    have hrem_rpow : (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) ≤
        (∑' k, if k ≠ j then y'_seq k ^ p else 0) ^ (1 / p) :=
      Real.rpow_le_rpow hrem0 hrem_le (by positivity)
    have ht2 : p_seq j ^ (1 / p) * (∑' k, if k ≠ j then x_seq k ^ p else 0) ^ (1 / p) *
          (1 - p_seq j) ^ (1 / (p / (p - 1))) ≤
        p_seq j ^ (1 / p) * (∑' k, if k ≠ j then y'_seq k ^ p else 0) ^ (1 / p) *
          (1 - p_seq j) ^ (1 / (p / (p - 1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrem_rpow (Real.rpow_nonneg (hp0 j) (1 / p)))
        (Real.rpow_nonneg h1pj0 _)
    linarith [hcond4 j]
  have hy'1 := (hineq1 p_seq y'_seq A_seq hp0 hp1 hy'0 hy's hns_y' hA0 hcond4_y').2
  have hy'2 := (hineq2 p_seq y'_seq A_seq hp0 hp1 hy'0 hy's hns_y' hA0 hcond4_y').2
  have hC1_half : μ * C₁ ≤ C / 2 := by dsimp [B₁] at hC_B₁; linarith
  have hC2_half : μ * C ^ ((p - 1) / p) * C₂ ≤ C / 2 := by
    have hpow : 2 * μ * C₂ ≤ C ^ (1 / p) := by
      have hr := Real.rpow_le_rpow (by positivity) hC_B₂ (show 0 ≤ 1 / p by positivity)
      have hB2p : B₂ ^ (1 / p) = 2 * μ * C₂ := by
        dsimp [B₂]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
      exact hB2p ▸ hr
    have hmul' := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hC_pos.le ((p - 1) / p))
    rw [← rpow_split_one hC_pos (show p ≠ 0 by linarith)] at hmul'
    linarith
  have hsum_y'_le : (∑' j, μ * A_seq j ^ p) +
      (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1)) ≤
      C * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) := by
    have h2 : (∑' j, μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1)) =
        μ * C ^ ((p - 1) / p) * ∑' j, A_seq j * y'_seq j ^ (p - 1) := by
      rw [show (fun j ↦ μ * C ^ ((p - 1) / p) * A_seq j * y'_seq j ^ (p - 1)) =
        fun j ↦ μ * C ^ ((p - 1) / p) * (A_seq j * y'_seq j ^ (p - 1)) by ext j; ring,
        tsum_mul_left]
    rw [tsum_mul_left, h2]
    have hgap_nonneg : 0 ≤ (∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p :=
      nonneg_of_mul_nonneg_right ((tsum_nonneg fun j ↦ Real.rpow_nonneg (hA0 j) p).trans hy'1)
        hC₁_pos
    have hm1 : μ * ∑' j, A_seq j ^ p ≤ (μ * C₁) * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) :=
      (mul_le_mul_of_nonneg_left hy'1 hμ.le).trans_eq (by ring)
    have hm2 : μ * C ^ ((p - 1) / p) * ∑' j, A_seq j * y'_seq j ^ (p - 1) ≤
        (μ * C ^ ((p - 1) / p) * C₂) * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) :=
      (mul_le_mul_of_nonneg_left hy'2 (by positivity)).trans_eq (by ring)
    calc μ * (∑' j, A_seq j ^ p) + μ * C ^ ((p - 1) / p) * ∑' j, A_seq j * y'_seq j ^ (p - 1)
        ≤ (μ * C₁ + μ * C ^ ((p - 1) / p) * C₂) *
            ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) := by linarith
      _ ≤ C * ((∑' j, y'_seq j) ^ p - ∑' j, y'_seq j ^ p) := by gcongr; linarith
  linarith [hred]

end Papers.arxiv_2212_12080
