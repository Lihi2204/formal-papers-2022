module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.UpperHalf

/-!
# Non-Uniqueness of Dual Optima and Low-Distance (`d = 1, 2`) Classifications

This module formalizes Sections 3.2–3.4 of Rupert Li, *Unique Optima of the Delsarte Linear
Program*, providing exact characterizations of dual uniqueness at `d = n`, `d = n - 1`, and
`d = 2`, together with complete primal and dual classifications at `d = 1` and `d = 2`.

## Main declarations

- `Papers.«arxiv-2204.06090».optimalValue_self`,
  `Papers.«arxiv-2204.06090».isDualOptimal_self_iff`,
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_self_iff`:
  characterization of dual optima when `d = n` and proof that dual uniqueness holds iff `n ≤ 2`.
- `Papers.«arxiv-2204.06090».dualOptPred`,
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_pred_iff`,
  `Papers.«arxiv-2204.06090».dualOptPred_isDualOptimal_unique`,
  `Papers.«arxiv-2204.06090».unique_dual_optimum_pred`:
  proof that for `d = n - 1` (`2 ≤ n`), dual uniqueness holds iff `Even n`, with unique dual
  optimum `(1, 1 / (n - 1), 0, ..., 0, 1 / (n - 1))`.
- `Papers.«arxiv-2204.06090».primalOptDistOne`, `Papers.«arxiv-2204.06090».dualOptDistOne`,
  `Papers.«arxiv-2204.06090».unique_optimum_dist_one`,
  `Papers.«arxiv-2204.06090».optimalValue_dist_one`:
  unique primal optimum `A_i = \binom{n}{i}`, unique dual optimum `c_j = 1`, and optimal value
  `2 ^ n` for `d = 1` (`1 ≤ n`).
- `Papers.«arxiv-2204.06090».primalOptDistTwo`, `Papers.«arxiv-2204.06090».dualOptDistTwo`,
  `Papers.«arxiv-2204.06090».unique_optimum_dist_two`,
  `Papers.«arxiv-2204.06090».optimalValue_dist_two`,
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_dist_two_iff`:
  unique even-binomial primal optimum, optimal value `2 ^ (n - 1)`, and dual uniqueness
  iff `n = 2` for `d = 2` (`2 ≤ n`).

## Source correspondence

Formalizes Sections 3.2–3.4 of Rupert Li, *Unique Optima of the Delsarte Linear Program*,
`arXiv:2204.06090` (`unique_optimum_LP.tex`, lines 377–580):

- `\label{proposition: non-unique optimal dual d=n}`:
  `Papers.«arxiv-2204.06090».optimalValue_self`,
  `Papers.«arxiv-2204.06090».isDualOptimal_self_iff`,
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_self_iff`.
- `\label{theorem: non-unique odd optimal dual d=n-1}`:
  `Papers.«arxiv-2204.06090».dualOptPred`,
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_pred_iff`,
  `Papers.«arxiv-2204.06090».dualOptPred_isDualOptimal_unique`,
  `Papers.«arxiv-2204.06090».unique_dual_optimum_pred`.
- `\label{theorem: unique optimal quasicode and dual d=1}`:
  `Papers.«arxiv-2204.06090».primalOptDistOne`, `Papers.«arxiv-2204.06090».dualOptDistOne`,
  `Papers.«arxiv-2204.06090».unique_optimum_dist_one`,
  `Papers.«arxiv-2204.06090».optimalValue_dist_one`.
- `\label{theorem: unique optimal quasicode d=2}`:
  `Papers.«arxiv-2204.06090».primalOptDistTwo`, `Papers.«arxiv-2204.06090».dualOptDistTwo`,
  `Papers.«arxiv-2204.06090».unique_optimum_dist_two`,
  `Papers.«arxiv-2204.06090».optimalValue_dist_two`.
- `\label{theorem: non-unique optimal dual d=2}`:
  `Papers.«arxiv-2204.06090».hasUniqueDualOptimum_dist_two_iff`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Non-Uniqueness of Dual Optima at `d = n` and `d = n - 1` -/

section DualBoundary

private lemma upperHalfPrimalOpt_self {n : ℕ} (hn : 1 ≤ n) :
    upperHalfPrimalOpt n n = fun i : Fin (n + 1) ↦
      if (i : ℕ) = 0 ∨ (i : ℕ) = n then (1 : ℝ) else 0 := by
  ext i
  rw [upperHalfPrimalOpt_apply]
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  by_cases hi0 : (i : ℕ) = 0
  · simp [hi0]
  · by_cases hin : (i : ℕ) = n
    · by_cases hev : Even n
      · simp only [hin, hn0, or_true, ↓reduceIte, hev]
        have hden : 2 * (n : ℝ) - (n : ℝ) = (n : ℝ) := by ring
        rw [hden, div_self hnR]
      · simp only [hin, hn0, or_true, ↓reduceIte, hev]
        have hden : 2 * (n : ℝ) - (n : ℝ) + 1 = (n : ℝ) + 1 := by ring
        rw [hden, div_self (by positivity)]
    · by_cases hev : Even n
      · simp [hi0, hin, hev]
      · have hne1 : (i : ℕ) ≠ n + 1 := by have := i.isLt; omega
        simp [hi0, hin, hev, hne1]

private lemma upperHalf_self_cond {n : ℕ} (hn : 1 ≤ n) : n - n < 2 * ((n + 1) / 2) := by
  rw [Nat.sub_self]
  omega

/-- Optimal objective value when `d = n` (`1 ≤ n`): `optimalValue n n = 2`. -/
theorem optimalValue_self {n : ℕ} (hn : 1 ≤ n) : optimalValue n n = 2 := by
  rw [optimalValue_upper_half hn le_rfl (upperHalf_self_cond hn)]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnz]
    ring
  · simp only [hev, ↓reduceIte]
    have hnz : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnz]
    ring

/-- Complete characterization of dual optima for `d = n` (`1 ≤ n`): `c 0 = 1`, `c ≥ 0`,
`c_j = 0` for positive even `j`, and `∑_{j odd} c_j \binom{n}{j} = 1`. -/
theorem isDualOptimal_self_iff {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ) :
    IsDualOptimal n n c ↔
      c 0 = 1 ∧ (∀ j : Fin (n + 1), 0 ≤ c j) ∧
        (∀ j : Fin (n + 1), 1 ≤ (j : ℕ) → Even (j : ℕ) → c j = 0) ∧
        ∑ j : Fin (n + 1),
          (if Odd (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) = 1 := by
  have hval : optimalValue n n = 2 := optimalValue_self hn
  have hP := (unique_optimum_upper_half hn le_rfl (upperHalf_self_cond hn)).1
  have hPs : IsQuasicode n n
      (fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = n then (1 : ℝ) else 0) := by
    rw [← upperHalfPrimalOpt_self hn]
    exact hP.isQuasicode
  have hAobj : primalObj
      (fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = n then (1 : ℝ) else 0) = 2 := by
    rw [← upperHalfPrimalOpt_self hn, hP.primalObj_eq_optimalValue, hval]
  let nFin : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hsplit (f : Fin (n + 1) → ℝ) :
      (∑ j : Fin (n + 1), f j) =
        f 0 + (∑ j : Fin (n + 1), if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then f j else 0) +
          ∑ j : Fin (n + 1), if Odd (j : ℕ) then f j else 0 := by
    have hsplit_eo :
        (∑ j : Fin (n + 1), f j) =
          (∑ j : Fin (n + 1), if Even (j : ℕ) then f j else 0) +
            ∑ j : Fin (n + 1), if Odd (j : ℕ) then f j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.even_or_odd (j : ℕ) with hev | hodd
      · simp [hev, Nat.not_odd_iff_even.mpr hev]
      · simp [hodd, Nat.not_even_iff_odd.mpr hodd]
    have hev0 :
        (∑ j : Fin (n + 1), if Even (j : ℕ) then f j else 0) =
          f 0 + ∑ j : Fin (n + 1), if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then f j else 0 := by
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      have h0_pos :
          (if Even ((0 : Fin (n + 1)) : ℕ) then f 0 else 0) = f 0 :=
        ite_eq_left (by simp)
      have h0_neg :
          (if 1 ≤ ((0 : Fin (n + 1)) : ℕ) ∧ Even ((0 : Fin (n + 1)) : ℕ) then f 0 else 0) = 0 :=
        ite_eq_right (by simp)
      rw [h0_pos, h0_neg, zero_add, add_left_cancel_iff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_succ]
    linarith [hsplit_eo, hev0]
  have hk_sum (f : Fin (n + 1) → ℝ) :
      (∑ j : Fin (n + 1), f j * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ)) =
        f 0 +
          (∑ j : Fin (n + 1),
            if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then f j * (n.choose (j : ℕ) : ℝ) else 0) -
          ∑ j : Fin (n + 1), if Odd (j : ℕ) then f j * (n.choose (j : ℕ) : ℝ) else 0 := by
    rw [hsplit (fun j ↦ f j * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ))]
    have h0 : f 0 * (TauCeti.krawtchouk 2 n ((0 : Fin (n + 1)) : ℕ) n : ℝ) = f 0 := by
      simp
    have he :
        (∑ j : Fin (n + 1),
          if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then
            f j * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ)
          else 0) =
          ∑ j : Fin (n + 1),
            if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then f j * (n.choose (j : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [Krawtchouk.tauCeti_two_eval_self, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast, h.2.neg_one_pow, one_mul]
      · rfl
    have ho :
        (∑ j : Fin (n + 1),
          if Odd (j : ℕ) then f j * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ) else 0) =
          -∑ j : Fin (n + 1), if Odd (j : ℕ) then f j * (n.choose (j : ℕ) : ℝ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [Krawtchouk.tauCeti_two_eval_self, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast, h.neg_one_pow]
        ring
      · ring
    rw [h0, he, ho]
    ring
  constructor
  · intro hc
    have hcfeas := hc.isDelsarteDualFeasible
    have hcobj : dualObj n c = 2 := (hc.dualObj_eq_optimalValue hn le_rfl).trans hval
    have hcs := ((complementary_slackness_iff hPs hcfeas).mp (hAobj.trans hcobj.symm)).1
      nFin (le_refl n) (by simp [nFin])
    change ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ) = 0 at hcs
    rw [hk_sum, hcfeas.zero_eq] at hcs
    have hobj_split := hsplit (fun j ↦ c j * (n.choose (j : ℕ) : ℝ))
    rw [← dualObj_def, hcobj, hcfeas.zero_eq, Fin.val_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hobj_split
    have hE0 :
        (∑ j : Fin (n + 1),
          if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) = 0 := by
      linarith
    have hO1 :
        (∑ j : Fin (n + 1), if Odd (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) = 1 := by
      linarith
    have hEnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) :=
      fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (hcfeas.nonneg j) (Nat.cast_nonneg _)
        · exact le_rfl
    have hEzero := (Finset.sum_eq_zero_iff_of_nonneg hEnn).mp hE0
    refine ⟨hcfeas.zero_eq, hcfeas.nonneg, fun j hj1 hje ↦ ?_, hO1⟩
    have hterm := hEzero j (Finset.mem_univ j)
    simp only [hj1, hje, and_self, ↓reduceIte, mul_eq_zero] at hterm
    have hch : (n.choose (j : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'
    exact hterm.resolve_right hch
  · rintro ⟨hc0, hcnn, hceven, hO1⟩
    have hcfeas : IsDelsarteDualFeasible n n c := by
      refine isDelsarteDualFeasible_iff.mpr ⟨hc0, hcnn, fun i hi ↦ ?_⟩
      have hin : (i : ℕ) = n := by have := i.isLt; omega
      rw [hin, hk_sum, hc0]
      have hE0 :
          (∑ j : Fin (n + 1),
            if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · rw [hceven j h.1 h.2, zero_mul]
          · rfl
      linarith
    have hcobj : dualObj n c = 2 := by
      rw [dualObj_def, hsplit (fun j ↦ c j * (n.choose (j : ℕ) : ℝ)), hc0, Fin.val_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, hO1]
      have hE0 :
          (∑ j : Fin (n + 1),
            if 1 ≤ (j : ℕ) ∧ Even (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h
          · rw [hceven j h.1 h.2, zero_mul]
          · rfl
      linarith
    exact isDualOptimal_of_primal hPs hcfeas (hAobj.trans hcobj.symm)

private lemma isDualOptimal_self_singleton {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hodd : Odd k) :
    IsDualOptimal n n (fun j : Fin (n + 1) ↦
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = k then 1 / (n.choose k : ℝ) else 0) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hodd
  have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  refine (isDualOptimal_self_iff hn _).mpr ⟨by simp, fun j ↦ ?_, fun j hj1 hje ↦ ?_, ?_⟩
  · split_ifs <;> positivity
  · have hj0 : (j : ℕ) ≠ 0 := by omega
    have hjk : (j : ℕ) ≠ k := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (h ▸ hje)
    simp only [hj0, hjk, ↓reduceIte]
  · let jk : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [Finset.sum_eq_single jk]
    · simp only [jk, hodd, hk0, ↓reduceIte, one_div]
      exact inv_mul_cancel₀ hch
    · intro j _ hne
      by_cases hj0 : (j : ℕ) = 0
      · have hno : ¬ Odd (j : ℕ) := by rw [hj0]; simp
        rw [ite_eq_right hno]
      · have hjk : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
        simp only [hj0, hjk, ↓reduceIte, zero_mul, ite_self]
    · intro hm
      exact absurd (Finset.mem_univ jk) hm

/-- For `d = n` (`1 ≤ n`), the dual of the Delsarte linear program has a unique optimum if and
only if `n ≤ 2`. -/
theorem hasUniqueDualOptimum_self_iff {n : ℕ} (hn : 1 ≤ n) :
    HasUniqueDualOptimum n n ↔ n ≤ 2 := by
  constructor
  · intro huniq
    by_contra hgt
    have hn3 : 3 ≤ n := Nat.lt_of_not_ge hgt
    let c1 : Fin (n + 1) → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 1 / (n : ℝ) else 0
    let c3 : Fin (n + 1) → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = 3 then 1 / (n.choose 3 : ℝ) else 0
    have hc1_opt : IsDualOptimal n n c1 := by
      simpa only [c1, Nat.choose_one_right] using isDualOptimal_self_singleton hn hn (by decide)
    have hc3_opt : IsDualOptimal n n c3 :=
      isDualOptimal_self_singleton hn hn3 (by decide)
    rw [hasUniqueDualOptimum_def] at huniq
    rcases huniq with ⟨c, -, hu⟩
    have heq := (hu c1 hc1_opt).trans (hu c3 hc3_opt).symm
    have h1 := congrFun heq ⟨1, Nat.lt_succ_of_le hn⟩
    have h13 : (1 : ℕ) ≠ 3 := by decide
    simp only [c1, c3, Nat.one_ne_zero, ↓reduceIte, h13] at h1
    norm_num [one_div] at h1
    exact absurd h1 (by omega)
  · intro hn2
    let cStar : Fin (n + 1) → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 1 / (n : ℝ) else 0
    have hStar : IsDualOptimal n n cStar := by
      simpa only [cStar, Nat.choose_one_right] using isDualOptimal_self_singleton hn hn (by decide)
    rw [hasUniqueDualOptimum_def]
    refine ⟨cStar, hStar, fun c hc ↦ ?_⟩
    obtain ⟨hc0, -, hceven, hO1⟩ := (isDualOptimal_self_iff hn c).mp hc
    let j1 : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn⟩
    have hc1 : c j1 = 1 / (n : ℝ) := by
      have hsum :
          ∑ j : Fin (n + 1), (if Odd (j : ℕ) then c j * (n.choose (j : ℕ) : ℝ) else 0) =
            c j1 * (n : ℝ) := by
        rw [Finset.sum_eq_single j1]
        · have hj1_odd : Odd (j1 : ℕ) := by dsimp [j1]; decide
          simp only [hj1_odd, ↓reduceIte, j1, Nat.choose_one_right]
        · intro j _ hne
          have hj_le : (j : ℕ) ≤ 2 := by have := j.isLt; omega
          dsimp [j1] at hne
          have hj_ne1 : (j : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext h)
          have hnot_odd : ¬ Odd (j : ℕ) := by
            rintro ⟨k, hk⟩
            omega
          rw [ite_eq_right hnot_odd]
        · intro hm
          exact absurd (Finset.mem_univ j1) hm
      rw [hsum] at hO1
      exact eq_one_div_of_mul_eq_one_left hO1
    ext j
    have hj_le : (j : ℕ) ≤ 2 := by have := j.isLt; omega
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = 0 from Fin.ext hj0, hc0]
      simp only [cStar, Fin.val_zero, ↓reduceIte]
    · by_cases hj1 : (j : ℕ) = 1
      · rw [show j = j1 from Fin.ext hj1, hc1]
        simp only [cStar, j1, Nat.one_ne_zero, ↓reduceIte]
      · have hj2 : (j : ℕ) = 2 := by omega
        have hevj : Even (j : ℕ) := by rw [hj2]; decide
        rw [hceven j (by omega) hevj]
        simp only [cStar, hj0, hj1, ↓reduceIte]

/-- Candidate unique dual optimum `(1, 1 / (n - 1), 0, ..., 0, 1 / (n - 1))` for `d = n - 1` when
`n` is even and `2 ≤ n`. -/
noncomputable def dualOptPred (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  if (j : ℕ) = 0 then 1
  else if (j : ℕ) = 1 ∨ (j : ℕ) = n then 1 / ((n : ℝ) - 1)
  else 0

lemma dualOptPred_def (n : ℕ) :
    dualOptPred n = fun j : Fin (n + 1) ↦
      if (j : ℕ) = 0 then 1
      else if (j : ℕ) = 1 ∨ (j : ℕ) = n then 1 / ((n : ℝ) - 1)
      else 0 := by rfl

@[grind =]
lemma dualOptPred_apply (n : ℕ) (j : Fin (n + 1)) :
    dualOptPred n j =
      if (j : ℕ) = 0 then 1
      else if (j : ℕ) = 1 ∨ (j : ℕ) = n then 1 / ((n : ℝ) - 1)
      else 0 := by rfl

private lemma dualOptPred_eq_upperHalfDualOpt {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    dualOptPred n = upperHalfDualOpt n (n - 1) := by
  have hodd : ¬ Even (n - 1) := by
    rcases hev with ⟨m, rfl⟩
    rw [Nat.not_even_iff_odd]
    exact ⟨m - 1, by omega⟩
  have hden : 2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  ext j
  rw [dualOptPred_apply, upperHalfDualOpt_apply, ite_eq_right hodd, hden]
  by_cases hj0 : (j : ℕ) = 0
  · have hj1 : (j : ℕ) ≠ 1 := by omega
    have hjn : (j : ℕ) ≠ n := by omega
    simp only [ite_eq_left hj0, ite_eq_right hj1, ite_eq_right hjn, add_zero]
  · by_cases hj1 : (j : ℕ) = 1
    · have hjn : (j : ℕ) ≠ n := by omega
      simp only [ite_eq_right hj0, ite_eq_left (Or.inl hj1), ite_eq_left hj1, ite_eq_right hjn,
        zero_add, add_zero]
    · by_cases hjn : (j : ℕ) = n
      · simp only [ite_eq_right hj0, ite_eq_left (Or.inr hjn), ite_eq_right hj1, ite_eq_left hjn,
          zero_add]
      · simp only [ite_eq_right hj0, ite_eq_right (by tauto : ¬ ((j : ℕ) = 1 ∨ (j : ℕ) = n)),
          ite_eq_right hj1, ite_eq_right hjn, add_zero]

private lemma upperHalf_pred_cond {n : ℕ} (hn : 2 ≤ n) :
    n - (n - 1) < 2 * (((n - 1) + 1) / 2) := by
  omega

/-- For `d = n - 1` (`2 ≤ n`), the dual of the Delsarte linear program has a unique optimum if and
only if `Even n`, in which case `dualOptPred n` (`(1, 1 / (n - 1), 0, ..., 0, 1 / (n - 1))`) is
the unique dual optimum. -/
theorem hasUniqueDualOptimum_pred_iff {n : ℕ} (hn : 2 ≤ n) :
    HasUniqueDualOptimum n (n - 1) ↔ Even n := by
  have hd1 : 1 ≤ n - 1 := by omega
  have hdn : n - 1 ≤ n := Nat.sub_le n 1
  have hup := upperHalf_pred_cond hn
  constructor
  · intro huniq
    by_contra hnot_ev
    have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_ev
    have hn3 : 3 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
    have hev_d : Even (n - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    have hval : optimalValue n (n - 1) = (2 * ((n - 1 : ℕ) : ℝ)) / ((n : ℝ) - 2) := by
      rw [optimalValue_upper_half hd1 hdn hup]
      simp only [hev_d, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1
      ring
    let cA : Fin (n + 1) → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 1 / ((n : ℝ) - 2) else 0
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hcA_feas : IsDelsarteDualFeasible n (n - 1) cA := by
      refine isDelsarteDualFeasible_iff.mpr ⟨by simp [cA], fun j ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [cA]
        split_ifs <;> positivity
      · have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
        have hsum :
            ∑ j : Fin (n + 1),
              cA j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
              1 + (1 / ((n : ℝ) - 2)) * ((n : ℝ) - 2 * (i : ℝ)) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, cA, ↓reduceIte, Krawtchouk.tauCeti_two_zero, Int.cast_one,
            mul_one]
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
          · simp only [Fin.val_succ, zero_add, Nat.one_ne_zero, ↓reduceIte,
              Krawtchouk.tauCeti_two_one hin, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
              Int.cast_ofNat]
          · intro j _ hjne
            have hjv : ((j.succ : Fin (n + 1)) : ℕ) ≠ 0 := by simp
            have hj1 : ((j.succ : Fin (n + 1)) : ℕ) ≠ 1 :=
              fun h ↦ hjne (Fin.ext (by simp at h; omega))
            rw [ite_eq_right hjv, ite_eq_right hj1, zero_mul]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        rw [hsum]
        have hiR : (n : ℝ) - 1 ≤ (i : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
        have hneg : ((n : ℝ) - 2) + ((n : ℝ) - 2 * (i : ℝ)) ≤ 0 := by linarith
        have hrew : 1 + (1 / ((n : ℝ) - 2)) * ((n : ℝ) - 2 * (i : ℝ)) =
            (((n : ℝ) - 2) + ((n : ℝ) - 2 * (i : ℝ))) / ((n : ℝ) - 2) := by
          field_simp [hn2_pos.ne']
        rw [hrew]
        exact div_nonpos_of_nonpos_of_nonneg hneg hn2_pos.le
    have hcA_obj : dualObj n cA = optimalValue n (n - 1) := by
      rw [hval, dualObj_def, Fin.sum_univ_succ]
      simp only [Fin.val_zero, cA, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp only [Fin.val_succ, zero_add, Nat.one_ne_zero, ↓reduceIte,
          Nat.choose_one_right]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        field_simp [hn2_pos.ne']
        ring
      · intro j _ hjne
        have hjv : ((j.succ : Fin (n + 1)) : ℕ) ≠ 0 := by simp
        have hj1 : ((j.succ : Fin (n + 1)) : ℕ) ≠ 1 :=
          fun h ↦ hjne (Fin.ext (by simp at h; omega))
        rw [ite_eq_right hjv, ite_eq_right hj1, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hcA_opt : IsDualOptimal n (n - 1) cA := by
      obtain ⟨A, _, hA, -, -⟩ := exists_primalOptimal_and_dualOptimal hd1 hdn
      exact isDualOptimal_of_primal hA.isQuasicode hcA_feas
        (hA.primalObj_eq_optimalValue.trans hcA_obj.symm)
    have hcB_opt := (unique_optimum_upper_half hd1 hdn hup).2.1
    rw [hasUniqueDualOptimum_def] at huniq
    rcases huniq with ⟨c, -, hu⟩
    have heq := (hu cA hcA_opt).trans (hu (upperHalfDualOpt n (n - 1)) hcB_opt).symm
    let jn1 : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩
    have hj := congrFun heq jn1
    have h0 : (jn1 : ℕ) ≠ 0 := by simp [jn1]; omega
    have h1 : (jn1 : ℕ) ≠ 1 := by simp [jn1]; omega
    rw [upperHalfDualOpt_apply] at hj
    simp only [cA, h0, h1, ↓reduceIte, hev_d, jn1] at hj
    rw [zero_add, zero_add] at hj
    have hden2 : (2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ)) *
        (2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ) + 2) ≠ 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h1' : (0 : ℝ) < (n : ℝ) - 2 := hn2_pos
      have h2' : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    exact (one_div_ne_zero hden2) hj.symm
  · intro hev
    have huniq := unique_optimum_upper_half hd1 hdn hup
    have hPopt := huniq.1
    have hDopt := huniq.2.1
    rw [← dualOptPred_eq_upperHalfDualOpt hn hev] at hDopt
    rw [hasUniqueDualOptimum_def]
    refine ⟨dualOptPred n, hDopt, fun c hc ↦ ?_⟩
    have hobj_eq : primalObj (upperHalfPrimalOpt n (n - 1)) = dualObj n c := by
      rw [hPopt.primalObj_eq_optimalValue, hc.dualObj_eq_optimalValue hd1 hdn]
    have hcs := (complementary_slackness_iff hPopt.isQuasicode hc.isDelsarteDualFeasible).mp
      hobj_eq
    have hodd_d : ¬ Even (n - 1) := by
      rcases hev with ⟨m, rfl⟩
      rw [Nat.not_even_iff_odd]
      exact ⟨m - 1, by omega⟩
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmid_zero : ∀ j : Fin (n + 1), 2 ≤ (j : ℕ) → (j : ℕ) ≤ n - 1 → c j = 0 := by
      intro j hj2 hjn1
      by_contra hne
      have hcj : 0 < c j := lt_of_le_of_ne (hc.isDelsarteDualFeasible.nonneg j) (Ne.symm hne)
      have hsum0 := hcs.2 j (by omega) hcj
      have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hev1 := congrArg (Int.cast (R := ℝ))
        (Krawtchouk.tauCeti_two_eval_one (n := n) hjn)
      push_cast at hev1
      have hA_mul :
          ((n : ℝ) - 1) * ∑ i : Fin (n + 1),
              upperHalfPrimalOpt n (n - 1) i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
            (n.choose (j : ℕ) : ℝ) *
              (((n : ℝ) - 1) + (-1 : ℝ) ^ (j : ℕ) * ((n : ℝ) - 2 * (j : ℝ) + 1)) := by
        have hA_form :
            ∀ i : Fin (n + 1), upperHalfPrimalOpt n (n - 1) i =
              (if (i : ℕ) = 0 then (1 : ℝ) else 0) +
                (if (i : ℕ) = n - 1 then (n : ℝ) / ((n : ℝ) - 1) else 0) +
                (if (i : ℕ) = n then 1 / ((n : ℝ) - 1) else 0) := by
          intro i
          rw [upperHalfPrimalOpt_apply, ite_eq_right hodd_d]
          have hden : 2 * ((n - 1 : ℕ) : ℝ) - (n : ℝ) + 1 = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
          have hnum1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
          have hnum2 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
          rw [hden, hnum1, hnum2, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          by_cases hi0 : (i : ℕ) = 0
          · have hin1 : (i : ℕ) ≠ n - 1 := by omega
            have hin : (i : ℕ) ≠ n := by omega
            simp only [ite_eq_left hi0, ite_eq_right hin1, ite_eq_right hin]; ring
          · by_cases hin1 : (i : ℕ) = n - 1
            · have hin : (i : ℕ) ≠ n := by omega
              simp only [ite_eq_right hi0, ite_eq_left hin1, ite_eq_right hin]; ring
            · by_cases hin : (i : ℕ) = n
              · simp only [ite_eq_right hi0, ite_eq_right hin1, ite_eq_left hin]; ring
              · simp only [ite_eq_right hi0, ite_eq_right hin1, ite_eq_right hin]; ring
        have h0_eq : (∑ i : Fin (n + 1),
            (if (i : ℕ) = 0 then (1 : ℝ) else 0) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) = (n.choose (j : ℕ) : ℝ) := by
          rw [Finset.sum_eq_single 0]
          · simp [Krawtchouk.tauCeti_two_eval_zero]
          · intro i _ hi0; simp [show (i : ℕ) ≠ 0 from fun h ↦ hi0 (Fin.ext h)]
          · intro hm; exact absurd (Finset.mem_univ 0) hm
        have hn1_eq : (∑ i : Fin (n + 1),
            (if (i : ℕ) = n - 1 then (n : ℝ) / ((n : ℝ) - 1) else 0) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
            ((n : ℝ) / ((n : ℝ) - 1)) * (TauCeti.krawtchouk 2 n (j : ℕ) (n - 1) : ℝ) := by
          let in1 : Fin (n + 1) := ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩
          rw [Finset.sum_eq_single in1]
          · simp [in1]
          · intro i _ hine; simp [show (i : ℕ) ≠ n - 1 from fun h ↦ hine (Fin.ext h)]
          · intro hm; exact absurd (Finset.mem_univ in1) hm
        have hn_eq : (∑ i : Fin (n + 1),
            (if (i : ℕ) = n then 1 / ((n : ℝ) - 1) else 0) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
            (1 / ((n : ℝ) - 1)) * (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ) := by
          let inn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          rw [Finset.sum_eq_single inn]
          · simp [inn]
          · intro i _ hine; simp [show (i : ℕ) ≠ n from fun h ↦ hine (Fin.ext h)]
          · intro hm; exact absurd (Finset.mem_univ inn) hm
        simp_rw [hA_form, add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0_eq, hn1_eq, hn_eq]
        have hsr := congrArg (Int.cast (R := ℝ))
          (Krawtchouk.tauCeti_two_sub_right (n := n) (j := (j : ℕ)) (i := 1) (by omega))
        push_cast at hsr
        have hkself : (TauCeti.krawtchouk 2 n (j : ℕ) n : ℝ) =
            (-1 : ℝ) ^ (j : ℕ) * (n.choose (j : ℕ) : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_self n (j : ℕ))
          simpa using this
        have hev1' : (n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (n - 1) : ℝ) =
            (-1 : ℝ) ^ (j : ℕ) * ((n.choose (j : ℕ) : ℝ) * ((n : ℝ) - 2 * (j : ℝ))) := by
          calc
            (n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (n - 1) : ℝ)
              = (-1 : ℝ) ^ (j : ℕ) * ((n : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) 1 : ℝ)) := by
                  rw [hsr]; ring
            _ = (-1 : ℝ) ^ (j : ℕ) * ((n.choose (j : ℕ) : ℝ) * ((n : ℝ) - 2 * (j : ℝ))) := by
                  rw [hev1]
        have hnm : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
        field_simp [hnm]
        linear_combination hev1' + hkself
      rw [hsum0, mul_zero] at hA_mul
      have hch_ne : (n.choose (j : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
      have hfac0 := (mul_eq_zero.mp hA_mul.symm).resolve_left hch_ne
      rcases Nat.even_or_odd (j : ℕ) with hjev | hjod
      · rw [hjev.neg_one_pow, one_mul] at hfac0
        have hjR : (j : ℝ) ≤ (n : ℝ) - 1 := by
          have : ((j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hjn1
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
        linarith
      · rw [hjod.neg_one_pow] at hfac0
        have hjR : 2 ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith
    let j1 : Fin (n + 1) := ⟨1, by omega⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hc_sum (i : Fin (n + 1)) :
        ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          1 + c j1 * (TauCeti.krawtchouk 2 n 1 (i : ℕ) : ℝ) +
            c jn * (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ) := by
      have hsub : ({0, j1, jn} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have h01 : (0 : Fin (n + 1)) ≠ j1 := fun h ↦ by simp [j1, Fin.ext_iff] at h
        have h0n : (0 : Fin (n + 1)) ≠ jn := fun h ↦ by simp [jn, Fin.ext_iff] at h; omega
        have h1n : j1 ≠ jn := fun h ↦ by simp [j1, jn, Fin.ext_iff] at h; omega
        rw [Finset.sum_insert (by simp [h01, h0n]), Finset.sum_insert (by simp [h1n]),
          Finset.sum_singleton]
        simp only [Fin.val_zero, hc.isDelsarteDualFeasible.zero_eq, Krawtchouk.tauCeti_two_zero,
          Int.cast_one, mul_one, j1, jn]
        ring
      · intro j _ hjmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjmem
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hjmem.1 (Fin.ext h)
        have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hjmem.2.1 (Fin.ext h)
        have hjn' : (j : ℕ) ≠ n := fun h ↦ hjmem.2.2 (Fin.ext h)
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        rw [hmid_zero j (by omega) (by omega), zero_mul]
    have hAn1_pos : 0 < upperHalfPrimalOpt n (n - 1) ⟨n - 1, by omega⟩ := by
      rw [upperHalfPrimalOpt_apply, ite_eq_right (by omega : n - 1 ≠ 0), ite_eq_right hodd_d,
        ite_eq_left rfl, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) - (n : ℝ) + 1 := by linarith
      exact div_pos (by positivity) hden
    have hAn_pos : 0 < upperHalfPrimalOpt n (n - 1) jn := by
      rw [upperHalfPrimalOpt_apply, ite_eq_right (by omega : n ≠ 0), ite_eq_right hodd_d,
        ite_eq_right (by omega : n ≠ n - 1), ite_eq_left (by simp [jn]; omega),
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) - (n : ℝ) + 1 := by linarith
      exact div_pos (by linarith) hden
    have hcs_n1 := hcs.1 ⟨n - 1, by omega⟩ (le_refl _) hAn1_pos
    have hcs_n := hcs.1 jn (by simp [jn]) hAn_pos
    rw [hc_sum, Krawtchouk.tauCeti_two_one (by omega : n - 1 ≤ n),
      Krawtchouk.tauCeti_two_self_top (by omega : n - 1 ≤ n)] at hcs_n1
    rw [hc_sum, Krawtchouk.tauCeti_two_one le_rfl,
      Krawtchouk.tauCeti_two_self_top le_rfl] at hcs_n
    push_cast at hcs_n1 hcs_n
    have hodd_n1 : Odd (n - 1) := by
      rcases hev with ⟨m, rfl⟩
      exact ⟨m - 1, by omega⟩
    rw [hodd_n1.neg_one_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcs_n1
    rw [hev.neg_one_pow] at hcs_n
    have hc1_eq : c j1 = 1 / ((n : ℝ) - 1) := by
      have hmul : ((n : ℝ) - 1) * c j1 = 1 := by linarith
      exact eq_one_div_of_mul_eq_one_right hmul
    have hcn_eq : c jn = 1 / ((n : ℝ) - 1) := by
      have hceq : c jn = c j1 := by linarith
      exact hceq.trans hc1_eq
    ext j
    rw [dualOptPred_apply]
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = 0 from Fin.ext hj0, hc.isDelsarteDualFeasible.zero_eq]
      simp
    · by_cases hj1 : (j : ℕ) = 1
      · have hcj : c j = 1 / ((n : ℝ) - 1) := by rw [show j = j1 from Fin.ext hj1, hc1_eq]
        rw [hcj]
        simp [hj1]
      · by_cases hjn' : (j : ℕ) = n
        · have hcj : c j = 1 / ((n : ℝ) - 1) := by rw [show j = jn from Fin.ext hjn', hcn_eq]
          rw [hcj]
          simp [hjn', show n ≠ 0 by omega]
        · have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
          rw [hmid_zero j (by omega) (by omega)]
          simp [hj0, hj1, hjn']

/-- Unique dual optimum statement when `d = n - 1` (`2 ≤ n`) and `n` is even. -/
theorem dualOptPred_isDualOptimal_unique {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    IsDualOptimal n (n - 1) (dualOptPred n) ∧
      ∀ c : Fin (n + 1) → ℝ, IsDualOptimal n (n - 1) c → c = dualOptPred n := by
  have hd1 : 1 ≤ n - 1 := by omega
  have hdn : n - 1 ≤ n := Nat.sub_le n 1
  have hD := (unique_optimum_upper_half hd1 hdn (upperHalf_pred_cond hn)).2.1
  rw [← dualOptPred_eq_upperHalfDualOpt hn hev] at hD
  refine ⟨hD, fun c hc ↦ ?_⟩
  have huniq := (hasUniqueDualOptimum_pred_iff hn).mpr hev
  rw [hasUniqueDualOptimum_def] at huniq
  obtain ⟨c0, -, hc0u⟩ := huniq
  exact (hc0u c hc).trans (hc0u (dualOptPred n) hD).symm

/-- Combined Theorem 3.5 (`d = n - 1`, `2 ≤ n`): the dual Delsarte linear program has a unique
optimum iff `Even n`, in which case `dualOptPred n` is the unique dual optimum. -/
theorem unique_dual_optimum_pred {n : ℕ} (hn : 2 ≤ n) :
    (HasUniqueDualOptimum n (n - 1) ↔ Even n) ∧
      (Even n → IsDualOptimal n (n - 1) (dualOptPred n) ∧
        ∀ c : Fin (n + 1) → ℝ, IsDualOptimal n (n - 1) c → c = dualOptPred n) :=
  ⟨hasUniqueDualOptimum_pred_iff hn, dualOptPred_isDualOptimal_unique hn⟩

end DualBoundary

/-! ### The Case `d = 1` -/

section DistOne

/-- Unique primal optimum `A_i^* = \binom{n}{i}` for `d = 1`. -/
noncomputable def primalOptDistOne (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (n.choose (i : ℕ) : ℝ)

lemma primalOptDistOne_def (n : ℕ) :
    primalOptDistOne n = fun i : Fin (n + 1) ↦ (n.choose (i : ℕ) : ℝ) := by rfl

@[simp, grind =]
lemma primalOptDistOne_apply (n : ℕ) (i : Fin (n + 1)) :
    primalOptDistOne n i = (n.choose (i : ℕ) : ℝ) := by rfl

/-- Unique dual optimum `c^* = (1, ..., 1)` for `d = 1`. -/
noncomputable def dualOptDistOne (n : ℕ) (_ : Fin (n + 1)) : ℝ := 1

lemma dualOptDistOne_def (n : ℕ) :
    dualOptDistOne n = fun _ : Fin (n + 1) ↦ (1 : ℝ) := by rfl

@[simp, grind =]
lemma dualOptDistOne_apply (n : ℕ) (j : Fin (n + 1)) :
    dualOptDistOne n j = 1 := by rfl

@[simp]
theorem primalObj_primalOptDistOne (n : ℕ) : primalObj (primalOptDistOne n) = (2 : ℝ) ^ n := by
  rw [primalObj_def]
  simp_rw [primalOptDistOne_apply]
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose n)
  push_cast at h
  rwa [← Fin.sum_univ_eq_sum_range] at h

@[simp]
theorem dualObj_dualOptDistOne (n : ℕ) : dualObj n (dualOptDistOne n) = (2 : ℝ) ^ n := by
  rw [dualObj_def]
  simp_rw [dualOptDistOne_apply, one_mul]
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose n)
  push_cast at h
  rwa [← Fin.sum_univ_eq_sum_range] at h

private lemma primalOptDistOne_isQuasicode (n : ℕ) :
    IsQuasicode n 1 (primalOptDistOne n) := by
  refine isQuasicode_iff.mpr ⟨by simp, fun i ↦ Nat.cast_nonneg _,
    fun _ hi1 hid ↦ by omega, fun j hj1 ↦ ?_⟩
  have hsum :
      ∑ i : Fin (n + 1), primalOptDistOne n i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        0 := by
    have ho := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n 0 j
    have h0j : (0 : Fin (n + 1)) ≠ j := fun h ↦ by simp [Fin.ext_iff] at h; omega
    simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, mul_one, h0j,
      ↓reduceIte] at ho
    exact ho
  rw [hsum]

/-- For `d = 1` (`1 ≤ n`), both the primal and dual Delsarte linear programs have unique optima,
namely `primalOptDistOne n` (`\binom{n}{i}`) and `dualOptDistOne n` (`1`), with optimal objective
value `2 ^ n`. -/
theorem unique_optimum_dist_one {n : ℕ} (hn : 1 ≤ n) :
    IsPrimalOptimal n 1 (primalOptDistOne n) ∧
      IsDualOptimal n 1 (dualOptDistOne n) ∧
      (∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n 1 A → A = primalOptDistOne n) ∧
      (∀ c : Fin (n + 1) → ℝ, IsDualOptimal n 1 c → c = dualOptDistOne n) ∧
      HasUniquePrimalOptimum n 1 ∧
      HasUniqueDualOptimum n 1 := by
  have hP := primalOptDistOne_isQuasicode n
  have hD : IsDelsarteDualFeasible n 1 (dualOptDistOne n) := by
    simpa [dualOptDistOne_def] using dual_feasible_ones (n := n) (le_refl 1)
  have heq : primalObj (primalOptDistOne n) = dualObj n (dualOptDistOne n) := by
    rw [primalObj_primalOptDistOne, dualObj_dualOptDistOne]
  have hPopt := isPrimalOptimal_of_dual hP hD heq
  have hDopt := isDualOptimal_of_primal hP hD heq
  have hPuniq : ∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n 1 A → A = primalOptDistOne n := by
    intro A hA
    have hobj : primalObj A = dualObj n (dualOptDistOne n) := by
      rw [hA.primalObj_eq_optimalValue, ← hPopt.primalObj_eq_optimalValue, heq]
    have hcs := ((complementary_slackness_iff hA.isQuasicode hD).mp hobj).2
    let δ : Fin n → ℝ := fun i ↦ A i.succ - primalOptDistOne n i.succ
    have hδ0 : δ = 0 := by
      refine Krawtchouk.eq_zero_of_sum_tauCeti_two_arg_dropZero_eq_zero fun j ↦ ?_
      have hjA := hcs j.succ (by simp) (by simp)
      have ho := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n 0 j.succ
      have h0j : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, mul_one, h0j,
        ↓reduceIte] at ho
      rw [Fin.sum_univ_succ] at hjA ho
      simp only [Fin.val_zero, hA.isQuasicode.zero_eq, Nat.choose_zero_right, Nat.cast_one,
        Fin.val_succ] at hjA ho
      have hcongr :
          ∑ i : Fin n, δ i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ) =
            (∑ i : Fin n, A i.succ * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ)) -
              ∑ i : Fin n, (n.choose ((i : ℕ) + 1) : ℝ) *
                (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [δ]
        rw [primalOptDistOne_apply, Fin.val_succ]
        ring
      rw [hcongr]
      linarith
    ext i
    refine Fin.cases (by rw [hA.isQuasicode.zero_eq, hP.zero_eq]) (fun k ↦ ?_) i
    exact sub_eq_zero.mp (congrFun hδ0 k)
  have hDuniq : ∀ c : Fin (n + 1) → ℝ, IsDualOptimal n 1 c → c = dualOptDistOne n := by
    intro c hc
    have hobj : primalObj (primalOptDistOne n) = dualObj n c := by
      rw [heq, hDopt.dualObj_eq_optimalValue (le_refl 1) hn,
        ← hc.dualObj_eq_optimalValue (le_refl 1) hn]
    have hcs := ((complementary_slackness_iff hP hc.isDelsarteDualFeasible).mp hobj).1
    let δ : Fin n → ℝ := fun j ↦ c j.succ - 1
    have hδ0 : δ = 0 := by
      refine Krawtchouk.eq_zero_of_sum_tauCeti_two_dropZero_eq_zero fun i ↦ ?_
      have hpos : 0 < primalOptDistOne n i.succ := by
        rw [primalOptDistOne_apply]
        exact Nat.cast_pos.mpr (Nat.choose_pos (by have := i.isLt; omega))
      have hi_c := hcs i.succ (by simp) hpos
      have hcol := congrArg (Int.cast (R := ℝ))
        (Krawtchouk.sum_tauCeti_two_col (n := n) (i := (i : ℕ) + 1) (by have := i.isLt; omega))
      push_cast at hcol
      rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hcol
      simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, Fin.val_succ] at hcol
      rw [Fin.sum_univ_succ] at hi_c
      simp only [Fin.val_zero, hc.isDelsarteDualFeasible.zero_eq, Krawtchouk.tauCeti_two_zero,
        Int.cast_one, mul_one, Fin.val_succ] at hi_c
      have hcongr :
          ∑ j : Fin n, δ j * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ) =
            (∑ j : Fin n, c j.succ * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ)) -
              ∑ j : Fin n, (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 1) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [δ]
        ring
      rw [hcongr]
      linarith
    ext j
    refine Fin.cases (by rw [hc.isDelsarteDualFeasible.zero_eq, dualOptDistOne_apply])
      (fun k ↦ ?_) j
    have hk := sub_eq_zero.mp (congrFun hδ0 k)
    simpa [dualOptDistOne_apply] using hk
  rw [hasUniquePrimalOptimum_def, hasUniqueDualOptimum_def]
  refine ⟨hPopt, hDopt, hPuniq, hDuniq,
    ⟨primalOptDistOne n, hPopt, hPuniq⟩, ⟨dualOptDistOne n, hDopt, hDuniq⟩⟩

/-- Exact optimal value when `d = 1` (`1 ≤ n`): `optimalValue n 1 = 2 ^ n`. -/
theorem optimalValue_dist_one {n : ℕ} (hn : 1 ≤ n) : optimalValue n 1 = (2 : ℝ) ^ n := by
  have hP := (unique_optimum_dist_one hn).1
  rw [← hP.primalObj_eq_optimalValue, primalObj_primalOptDistOne]

end DistOne

/-! ### The Case `d = 2` -/

section DistTwo

/-- Unique even-weight primal optimum `A^*_i = \binom{n}{i}` (even `i`), `0` (odd `i`) for
`d = 2`. -/
noncomputable def primalOptDistTwo (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0

lemma primalOptDistTwo_def (n : ℕ) :
    primalOptDistTwo n = fun i : Fin (n + 1) ↦
      if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0 := by rfl

@[simp, grind =]
lemma primalOptDistTwo_apply (n : ℕ) (i : Fin (n + 1)) :
    primalOptDistTwo n i = if Even (i : ℕ) then (n.choose (i : ℕ) : ℝ) else 0 := by rfl

/-- Optimal dual solution `c^*_j = (n - j) / n` for `d = 2`. -/
noncomputable def dualOptDistTwo (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ((n : ℝ) - (j : ℝ)) / (n : ℝ)

lemma dualOptDistTwo_def (n : ℕ) :
    dualOptDistTwo n = fun j : Fin (n + 1) ↦ ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by rfl

@[simp, grind =]
lemma dualOptDistTwo_apply (n : ℕ) (j : Fin (n + 1)) :
    dualOptDistTwo n j = ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by rfl

private lemma primalOptDistTwo_eq_kraw_avg {n : ℕ} (i : Fin (n + 1)) :
    primalOptDistTwo n i =
      (n.choose (i : ℕ) : ℝ) * ((TauCeti.krawtchouk 2 n 0 (i : ℕ) : ℝ) +
        (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ)) / 2 := by
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  rw [primalOptDistTwo_apply, Krawtchouk.tauCeti_two_zero, Krawtchouk.tauCeti_two_self_top hin]
  push_cast
  rcases Nat.even_or_odd (i : ℕ) with hev | hodd
  · rw [hev.neg_one_pow]
    simp only [hev, ↓reduceIte]
    ring
  · have hne : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hodd
    rw [hodd.neg_one_pow]
    simp only [hne, ↓reduceIte]
    ring

private lemma primalOptDistTwo_krawtchouk_sum {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), primalOptDistTwo n i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
      if (j : ℕ) = 0 ∨ (j : ℕ) = n then (2 : ℝ) ^ (n - 1) else 0 := by
  have hcongr :
      ∑ i : Fin (n + 1), primalOptDistTwo n i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        ((∑ i : Fin (n + 1),
            (n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n 0 (i : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) +
          ∑ i : Fin (n + 1),
            (n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [primalOptDistTwo_eq_kraw_avg]
    ring
  let j0 : Fin (n + 1) := 0
  let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have h0_eq := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n j0 j
  have hn_eq := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n jn j
  have hch0 : (n.choose (j0 : ℕ) : ℝ) = 1 := by simp [j0]
  have hchn : (n.choose (jn : ℕ) : ℝ) = 1 := by simp [jn]
  rw [hch0, mul_one] at h0_eq
  rw [hchn, mul_one] at hn_eq
  change (∑ i : Fin (n + 1),
      (n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n 0 (i : ℕ) : ℝ) *
        (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
    if j0 = j then (2 : ℝ) ^ n else 0 at h0_eq
  change (∑ i : Fin (n + 1),
      (n.choose (i : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n n (i : ℕ) : ℝ) *
        (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) =
    if jn = j then (2 : ℝ) ^ n else 0 at hn_eq
  rw [hcongr, h0_eq, hn_eq]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  by_cases hj0 : (j : ℕ) = 0
  · have hj0' : j0 = j := Fin.ext hj0.symm
    have hjn' : jn ≠ j := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [jn] at this
      omega
    rw [ite_eq_left hj0', ite_eq_right hjn', add_zero, ite_eq_left (Or.inl hj0), h2pow]
    ring
  · by_cases hjn : (j : ℕ) = n
    · have hj0' : j0 ≠ j := fun h ↦ hj0 (by
        have := congrArg Fin.val h
        dsimp [j0] at this
        exact this.symm)
      have hjn' : jn = j := Fin.ext hjn.symm
      rw [ite_eq_right hj0', ite_eq_left hjn', zero_add, ite_eq_left (Or.inr hjn), h2pow]
      ring
    · have hj0' : j0 ≠ j := fun h ↦ hj0 (by
        have := congrArg Fin.val h
        dsimp [j0] at this
        exact this.symm)
      have hjn' : jn ≠ j := fun h ↦ hjn (by
        have := congrArg Fin.val h
        dsimp [jn] at this
        exact this.symm)
      rw [ite_eq_right hj0', ite_eq_right hjn', ite_eq_right (by tauto)]
      norm_num

@[simp]
theorem primalObj_primalOptDistTwo {n : ℕ} (hn : 1 ≤ n) :
    primalObj (primalOptDistTwo n) = (2 : ℝ) ^ (n - 1) := by
  have h := primalOptDistTwo_krawtchouk_sum hn 0
  simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, mul_one, true_or,
    ↓reduceIte] at h
  rwa [primalObj_def]

@[simp]
theorem dualObj_dualOptDistTwo {n : ℕ} (hn : 1 ≤ n) :
    dualObj n (dualOptDistTwo n) = (2 : ℝ) ^ (n - 1) := by
  have hnj : ∑ j : Fin (n + 1), (j : ℝ) * (n.choose (j : ℕ) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    have hbin : ∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) = (2 : ℝ) ^ n := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose n)
      push_cast at h
      rwa [← Fin.sum_univ_eq_sum_range] at h
    have ho := Krawtchouk.tauCeti_two_orthogonality_fin (R := ℝ) n 0 ⟨1, Nat.lt_succ_of_le hn⟩
    have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.lt_succ_of_le hn⟩ := fun h ↦ by simp [Fin.ext_iff] at h
    rw [ite_eq_right h01] at ho
    simp only [Fin.val_zero, Krawtchouk.tauCeti_two_zero, Int.cast_one, mul_one] at ho
    have h1 :
        ∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) =
          (n : ℝ) * (2 : ℝ) ^ n - 2 * ∑ j : Fin (n + 1), (j : ℝ) * (n.choose (j : ℕ) : ℝ) := by
      have hterm (j : Fin (n + 1)) :
          (n.choose (j : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) =
            (n : ℝ) * (n.choose (j : ℕ) : ℝ) - 2 * ((j : ℝ) * (n.choose (j : ℕ) : ℝ)) := by
        rw [Krawtchouk.tauCeti_two_one (Nat.lt_succ_iff.mp j.isLt)]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hbin]
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [h2pow,
      show (n : ℝ) * (2 * (2 : ℝ) ^ (n - 1)) = 2 * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) by ring] at h1
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hsum_ch : ∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose n)
    push_cast at h
    rwa [← Fin.sum_univ_eq_sum_range] at h
  rw [dualObj_def]
  have hrew :
      ∑ j : Fin (n + 1), dualOptDistTwo n j * (n.choose (j : ℕ) : ℝ) =
        (∑ j : Fin (n + 1), (n.choose (j : ℕ) : ℝ)) -
          (1 / (n : ℝ)) * ∑ j : Fin (n + 1), (j : ℝ) * (n.choose (j : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dualOptDistTwo_apply]
    field_simp [hn_ne]
  rw [hrew, hsum_ch, hnj, h2pow]
  field_simp [hn_ne]
  ring

private lemma primalOptDistTwo_isQuasicode {n : ℕ} (hn : 2 ≤ n) :
    IsQuasicode n 2 (primalOptDistTwo n) := by
  refine isQuasicode_iff.mpr ⟨by simp,
    fun i ↦ by rw [primalOptDistTwo_apply]; split_ifs <;> positivity,
    fun i hi1 hid ↦ ?_, fun j _ ↦ ?_⟩
  · have hi_eq : (i : ℕ) = 1 := by omega
    simp [hi_eq]
  · rw [primalOptDistTwo_krawtchouk_sum (by omega : 1 ≤ n) j]
    split_ifs <;> positivity

private lemma dualOptDistTwo_isDelsarteDualFeasible {n : ℕ} (hn : 2 ≤ n) :
    IsDelsarteDualFeasible n 2 (dualOptDistTwo n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine isDelsarteDualFeasible_iff.mpr ⟨?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
  · simp [hn_pos.ne']
  · rw [dualOptDistTwo_apply]
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    exact div_nonneg (by linarith) hn_pos.le
  · have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hcol0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_col hin)
    have hcol1 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_mul_tauCeti_two_col hi hin)
    push_cast at hcol0 hcol1
    rw [← Fin.sum_univ_eq_sum_range] at hcol0 hcol1
    have hi0 : (i : ℕ) ≠ 0 := by omega
    simp only [hi0, ↓reduceIte] at hcol0
    have hrew :
        ∑ j : Fin (n + 1), dualOptDistTwo n j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          (∑ j : Fin (n + 1), (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) -
            (1 / (n : ℝ)) *
              ∑ j : Fin (n + 1), (j : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dualOptDistTwo_apply]
      field_simp [hn_pos.ne']
    rw [hrew, hcol0, hcol1]
    norm_num

/-- For `d = 2` (`2 ≤ n`), `primalOptDistTwo n` is the unique primal optimum and
`dualOptDistTwo n` is a dual optimum. -/
theorem unique_optimum_dist_two {n : ℕ} (hn : 2 ≤ n) :
    IsPrimalOptimal n 2 (primalOptDistTwo n) ∧
      IsDualOptimal n 2 (dualOptDistTwo n) ∧
      (∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n 2 A → A = primalOptDistTwo n) ∧
      HasUniquePrimalOptimum n 2 := by
  have hn1 : 1 ≤ n := by omega
  have hP := primalOptDistTwo_isQuasicode hn
  have hD := dualOptDistTwo_isDelsarteDualFeasible hn
  have heq : primalObj (primalOptDistTwo n) = dualObj n (dualOptDistTwo n) := by
    rw [primalObj_primalOptDistTwo hn1, dualObj_dualOptDistTwo hn1]
  have hPopt := isPrimalOptimal_of_dual hP hD heq
  have hDopt := isDualOptimal_of_primal hP hD heq
  have hPuniq : ∀ A : Fin (n + 1) → ℝ, IsPrimalOptimal n 2 A → A = primalOptDistTwo n := by
    intro A hA
    have hobj : primalObj A = dualObj n (dualOptDistTwo n) := by
      rw [hA.primalObj_eq_optimalValue, ← hPopt.primalObj_eq_optimalValue, heq]
    have hcs := ((complementary_slackness_iff hA.isQuasicode hD).mp hobj).2
    let δ : Fin (n - 1) → ℝ := fun k ↦
      A ⟨(k : ℕ) + 2, by omega⟩ - primalOptDistTwo n ⟨(k : ℕ) + 2, by omega⟩
    have hδ0 : δ = 0 := by
      refine Krawtchouk.eq_zero_of_sum_tauCeti_two_arg_dropZeroOne_eq_zero hn fun j ↦ ?_
      let jf : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hpos : 0 < dualOptDistTwo n jf := by
        rw [dualOptDistTwo_apply]
        have hjlt : (jf : ℝ) < (n : ℝ) := by
          have : (jf : ℕ) < n := by dsimp [jf]; omega
          exact_mod_cast this
        exact div_pos (by linarith) (by exact_mod_cast hn1)
      have hjA := hcs jf (by simp [jf]) hpos
      have hjP := primalOptDistTwo_krawtchouk_sum hn1 jf
      have hjne0 : (jf : ℕ) ≠ 0 := by dsimp [jf]; omega
      have hjnen : (jf : ℕ) ≠ n := by dsimp [jf]; have := j.isLt; omega
      simp only [hjne0, hjnen, or_self, ↓reduceIte] at hjP
      have hsum_drop (X : Fin (n + 1) → ℝ) (hX0 : X 0 = 1) (hX1 : X ⟨1, by omega⟩ = 0) :
          (∑ i : Fin (n + 1), X i * (TauCeti.krawtchouk 2 n (jf : ℕ) (i : ℕ) : ℝ)) =
            (TauCeti.krawtchouk 2 n (jf : ℕ) 0 : ℝ) +
              ∑ i : Fin (n - 1),
                X ⟨(i : ℕ) + 2, by omega⟩ *
                  (TauCeti.krawtchouk 2 n (jf : ℕ) ((i : ℕ) + 2) : ℝ) := by
        let g : ℕ → ℝ := fun i ↦ if hi : i ≤ n then
          X ⟨i, Nat.lt_succ_of_le hi⟩ * (TauCeti.krawtchouk 2 n (jf : ℕ) i : ℝ) else 0
        calc
          (∑ i : Fin (n + 1), X i * (TauCeti.krawtchouk 2 n (jf : ℕ) (i : ℕ) : ℝ))
            = ∑ i : Fin (n + 1), g (i : ℕ) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hile : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
                simp [g, hile]
          _ = ∑ i ∈ Finset.range (n + 1), g i := Fin.sum_univ_eq_sum_range g (n + 1)
          _ = g 0 + g 1 + ∑ i ∈ Finset.range (n - 1), g (i + 2) := by
                rw [show n + 1 = 2 + (n - 1) by omega, Finset.sum_range_add,
                  Finset.sum_range_succ, Finset.sum_range_one]
                exact congrArg (g 0 + g 1 + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm])
          _ = (TauCeti.krawtchouk 2 n (jf : ℕ) 0 : ℝ) +
                ∑ i : Fin (n - 1),
                  X ⟨(i : ℕ) + 2, by omega⟩ *
                    (TauCeti.krawtchouk 2 n (jf : ℕ) ((i : ℕ) + 2) : ℝ) := by
                have hg0 : g 0 = (TauCeti.krawtchouk 2 n (jf : ℕ) 0 : ℝ) := by
                  dsimp only [g]
                  rw [dite_eq_left (Nat.zero_le n)]
                  change X 0 * (TauCeti.krawtchouk 2 n (jf : ℕ) 0 : ℝ) = _
                  rw [hX0, one_mul]
                have hg1 : g 1 = 0 := by
                  dsimp only [g]
                  rw [dite_eq_left hn1]
                  change X ⟨1, by omega⟩ * (TauCeti.krawtchouk 2 n (jf : ℕ) 1 : ℝ) = 0
                  rw [hX1, zero_mul]
                rw [hg0, hg1, add_zero, ← Fin.sum_univ_eq_sum_range]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi2 : (i : ℕ) + 2 ≤ n := by have := i.isLt; omega
                dsimp only [g]
                rw [dite_eq_left hi2]
      have hA1 : A ⟨1, by omega⟩ = 0 := hA.isQuasicode.eq_zero_of_lt (by simp) (by simp)
      have hP1 : primalOptDistTwo n ⟨1, by omega⟩ = 0 := by simp
      rw [hsum_drop A hA.isQuasicode.zero_eq hA1] at hjA
      rw [hsum_drop (primalOptDistTwo n) hP.zero_eq hP1] at hjP
      have hcongr :
          ∑ i : Fin (n - 1),
              δ i * (TauCeti.krawtchouk 2 n ((j : ℕ) + 1) ((i : ℕ) + 2) : ℝ) =
            (∑ i : Fin (n - 1), A ⟨(i : ℕ) + 2, by omega⟩ *
                (TauCeti.krawtchouk 2 n (jf : ℕ) ((i : ℕ) + 2) : ℝ)) -
              ∑ i : Fin (n - 1), primalOptDistTwo n ⟨(i : ℕ) + 2, by omega⟩ *
                (TauCeti.krawtchouk 2 n (jf : ℕ) ((i : ℕ) + 2) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [δ, jf]
        ring
      rw [hcongr]
      linarith
    ext i
    by_cases hi0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext hi0, hA.isQuasicode.zero_eq, hP.zero_eq]
    · by_cases hi1 : (i : ℕ) = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1,
          hA.isQuasicode.eq_zero_of_lt (by simp) (by simp)]
        simp
      · have hi2 : 2 ≤ (i : ℕ) := by omega
        have hi_lt : (i : ℕ) - 2 < n - 1 := by have := i.isLt; omega
        have hidx : i = ⟨((⟨(i : ℕ) - 2, hi_lt⟩ : Fin (n - 1)) : ℕ) + 2, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx]
        exact sub_eq_zero.mp (congrFun hδ0 ⟨(i : ℕ) - 2, hi_lt⟩)
  rw [hasUniquePrimalOptimum_def]
  refine ⟨hPopt, hDopt, hPuniq, ⟨primalOptDistTwo n, hPopt, hPuniq⟩⟩

/-- Exact optimal value when `d = 2` (`2 ≤ n`): `optimalValue n 2 = 2 ^ (n - 1)`. -/
theorem optimalValue_dist_two {n : ℕ} (hn : 2 ≤ n) : optimalValue n 2 = (2 : ℝ) ^ (n - 1) := by
  have hP := (unique_optimum_dist_two hn).1
  rw [← hP.primalObj_eq_optimalValue, primalObj_primalOptDistTwo (by omega)]

private lemma kraw_expansion_eval {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (b0 b1 bk : ℝ) :
    let c : Fin (n + 1) → ℝ := fun j ↦
      b0 * (TauCeti.krawtchouk 2 n 0 (j : ℕ) : ℝ) +
        b1 * (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) +
        bk * (TauCeti.krawtchouk 2 n k (j : ℕ) : ℝ)
    dualObj n c = (2 : ℝ) ^ n * b0 ∧
      ∀ i : Fin (n + 1), 2 ≤ (i : ℕ) →
        ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          if (i : ℕ) = k then (2 : ℝ) ^ n * bk else 0 := by
  intro c
  have eval_at : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        b0 * (if 0 = (i : ℕ) then (2 : ℝ) ^ n else 0) +
          b1 * (if 1 = (i : ℕ) then (2 : ℝ) ^ n else 0) +
          bk * (if k = (i : ℕ) then (2 : ℝ) ^ n else 0) := by
    intro i
    have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hsum_k (m : ℕ) (hm : m ≤ n) :
        ∑ j : Fin (n + 1),
          (TauCeti.krawtchouk 2 n m (j : ℕ) : ℝ) * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          if m = (i : ℕ) then (2 : ℝ) ^ n else 0 := by
      have hid := congrArg (Int.cast (R := ℝ)) (Krawtchouk.sum_tauCeti_two_mul_tauCeti_two hm hin)
      push_cast at hid
      rw [← Fin.sum_univ_eq_sum_range] at hid
      exact hid
    have h0 := hsum_k 0 (Nat.zero_le n)
    have h1 := hsum_k 1 (by omega)
    have hk := hsum_k k hkn
    have hlin :
        ∑ j : Fin (n + 1), c j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
          b0 * ∑ j : Fin (n + 1),
            (TauCeti.krawtchouk 2 n 0 (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) +
          b1 * ∑ j : Fin (n + 1),
            (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) +
          bk * ∑ j : Fin (n + 1),
            (TauCeti.krawtchouk 2 n k (j : ℕ) : ℝ) *
              (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      ring
    rw [hlin, h0, h1, hk]
  constructor
  · have he := eval_at 0
    simp only [Fin.val_zero, Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast,
      ← dualObj_def] at he
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
    simpa [hk0, mul_comm] using he
  · intro i hi2
    have he := eval_at i
    have h0i : (0 : ℕ) ≠ (i : ℕ) := by omega
    have h1i : (1 : ℕ) ≠ (i : ℕ) := by omega
    rw [he]
    simp only [h0i, h1i, ↓reduceIte, mul_zero, add_zero, zero_add]
    by_cases hki : k = (i : ℕ)
    · rw [ite_eq_left hki, ite_eq_left hki.symm]
      ring
    · rw [ite_eq_right hki, ite_eq_right (Ne.symm hki), mul_zero]

/-- For `d = 2` (`2 ≤ n`), the dual of the Delsarte linear program has a unique optimum if and
only if `n = 2`. -/
theorem hasUniqueDualOptimum_dist_two_iff {n : ℕ} (hn : 2 ≤ n) :
    HasUniqueDualOptimum n 2 ↔ n = 2 := by
  constructor
  · intro huniq
    by_contra hne2
    have hn3 : 3 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hPopt := (unique_optimum_dist_two hn).1
    have hDopt := (unique_optimum_dist_two hn).2.1
    have h2pow : (2 : ℝ) ^ n * (1 / 2 : ℝ) = (2 : ℝ) ^ (n - 1) := by
      have h : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      rw [h]
      ring
    rcases Nat.even_or_odd n with hev | hodd
    · have hn4 : 4 ≤ n := by rcases hev with ⟨m, rfl⟩; omega
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      let ε : ℝ := 1 / ((n : ℝ) - 2)
      let c2 : Fin (n + 1) → ℝ := fun j ↦
        (1 / 2 : ℝ) * (TauCeti.krawtchouk 2 n 0 (j : ℕ) : ℝ) +
          ((1 + ε) / (2 * (n : ℝ))) * (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) +
          (-ε / (2 * (n : ℝ))) * (TauCeti.krawtchouk 2 n (n - 1) (j : ℕ) : ℝ)
      obtain ⟨hc2_obj, hc2_kraw⟩ := kraw_expansion_eval (n := n) (k := n - 1)
        (by omega) (Nat.sub_le n 1) (1 / 2) ((1 + ε) / (2 * (n : ℝ))) (-ε / (2 * (n : ℝ)))
      have hc2_pw (j : Fin (n + 1)) :
          c2 j = if Even (j : ℕ) then ((n : ℝ) - (j : ℝ)) / (n : ℝ)
            else 1 + ε - ((1 + 2 * ε) / (n : ℝ)) * (j : ℝ) := by
        have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        dsimp only [c2]
        rw [Krawtchouk.tauCeti_two_zero, Krawtchouk.tauCeti_two_one hjn,
          Krawtchouk.tauCeti_two_pred_left (by omega : 1 ≤ n) hjn]
        push_cast
        rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
        · rw [hj_ev.neg_one_pow]
          simp only [hj_ev, ↓reduceIte]
          field_simp [hn_pos.ne']
          ring
        · have hj_nev : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr hj_od
          rw [hj_od.neg_one_pow]
          simp only [hj_nev, ↓reduceIte]
          field_simp [hn_pos.ne']
          ring
      have hc2_feas : IsDelsarteDualFeasible n 2 c2 := by
        refine isDelsarteDualFeasible_iff.mpr ⟨?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
        · rw [hc2_pw 0]
          simp [hn_pos.ne']
        · rw [hc2_pw j]
          split_ifs with hj_ev
          · have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
            exact div_nonneg (by linarith) hn_pos.le
          · have hj_od : Odd (j : ℕ) := Nat.not_even_iff_odd.mp hj_ev
            have hjn1 : (j : ℕ) ≤ n - 1 := by
              rcases hev with ⟨m, rfl⟩
              rcases hj_od with ⟨k, hk⟩
              omega
            have hjR : (j : ℝ) ≤ (n : ℝ) - 1 := by
              have : ((j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hjn1
              rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
            have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; positivity
            have hlin1 : 0 ≤ (1 + 2 * ε) / (n : ℝ) := by positivity
            have hmul : ((1 + 2 * ε) / (n : ℝ)) * (j : ℝ) ≤
                ((1 + 2 * ε) / (n : ℝ)) * ((n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hjR hlin1
            have hbound : ((1 + 2 * ε) / (n : ℝ)) * ((n : ℝ) - 1) = 1 + ε := by
              dsimp [ε]
              field_simp [hn_pos.ne', hn2_pos.ne']
              ring
            linarith
        · rw [hc2_kraw i hi]
          split_ifs
          · have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; positivity
            have hneg : -ε / (2 * (n : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
              (by positivity)
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
          · exact le_rfl
      have hc2_opt : IsDualOptimal n 2 c2 := by
        refine isDualOptimal_of_primal hPopt.isQuasicode hc2_feas ?_
        rw [primalObj_primalOptDistTwo (by omega : 1 ≤ n), hc2_obj, h2pow]
      rw [hasUniqueDualOptimum_def] at huniq
      rcases huniq with ⟨c, -, hu⟩
      have heq := (hu (dualOptDistTwo n) hDopt).trans (hu c2 hc2_opt).symm
      have h1 := congrFun heq ⟨1, by omega⟩
      rw [dualOptDistTwo_apply, hc2_pw ⟨1, by omega⟩] at h1
      have hnot_ev : ¬ Even (1 : ℕ) := by decide
      simp only [hnot_ev, ↓reduceIte, Nat.cast_one, mul_one] at h1
      have hval1 : 1 + ε - (1 + 2 * ε) / (n : ℝ) = 1 := by
        dsimp [ε]
        field_simp [hn_pos.ne', hn2_pos.ne']
        ring
      rw [hval1] at h1
      have : ((n : ℝ) - 1) / (n : ℝ) = 1 ↔ (n : ℝ) - 1 = (n : ℝ) := by
        rw [div_eq_one_iff_eq hn_pos.ne']
      linarith [this.mp h1]
    · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      let ε : ℝ := 1 / ((n : ℝ) - 1)
      let c2 : Fin (n + 1) → ℝ := fun j ↦
        (1 / 2 : ℝ) * (TauCeti.krawtchouk 2 n 0 (j : ℕ) : ℝ) +
          ((1 + ε) / (2 * (n : ℝ))) * (TauCeti.krawtchouk 2 n 1 (j : ℕ) : ℝ) +
          (-ε / 2) * (TauCeti.krawtchouk 2 n n (j : ℕ) : ℝ)
      obtain ⟨hc2_obj, hc2_kraw⟩ := kraw_expansion_eval (n := n) (k := n)
        (by omega) le_rfl (1 / 2) ((1 + ε) / (2 * (n : ℝ))) (-ε / 2)
      have hc2_pw (j : Fin (n + 1)) :
          c2 j = if Even (j : ℕ) then 1 - ((1 + ε) / (n : ℝ)) * (j : ℝ)
            else (1 + ε) * (((n : ℝ) - (j : ℝ)) / (n : ℝ)) := by
        have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        dsimp only [c2]
        rw [Krawtchouk.tauCeti_two_zero, Krawtchouk.tauCeti_two_one hjn,
          Krawtchouk.tauCeti_two_self_top hjn]
        push_cast
        rcases Nat.even_or_odd (j : ℕ) with hj_ev | hj_od
        · rw [hj_ev.neg_one_pow]
          simp only [hj_ev, ↓reduceIte]
          field_simp [hn_pos.ne']
          ring
        · have hj_nev : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr hj_od
          rw [hj_od.neg_one_pow]
          simp only [hj_nev, ↓reduceIte]
          field_simp [hn_pos.ne']
          ring
      have hc2_feas : IsDelsarteDualFeasible n 2 c2 := by
        refine isDelsarteDualFeasible_iff.mpr ⟨?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
        · rw [hc2_pw 0]
          simp
        · rw [hc2_pw j]
          split_ifs with hj_ev
          · have hjn1 : (j : ℕ) ≤ n - 1 := by
              rcases hodd with ⟨m, rfl⟩
              rcases hj_ev with ⟨k, hk⟩
              omega
            have hjR : (j : ℝ) ≤ (n : ℝ) - 1 := by
              have : ((j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hjn1
              rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
            have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; positivity
            have hlin1 : 0 ≤ (1 + ε) / (n : ℝ) := by positivity
            have hmul : ((1 + ε) / (n : ℝ)) * (j : ℝ) ≤
                ((1 + ε) / (n : ℝ)) * ((n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hjR hlin1
            have hbound : ((1 + ε) / (n : ℝ)) * ((n : ℝ) - 1) = 1 := by
              dsimp [ε]
              field_simp [hn_pos.ne', hn1_pos.ne']
              ring
            linarith
          · have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
            have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; positivity
            exact mul_nonneg (by linarith) (div_nonneg (by linarith) hn_pos.le)
        · rw [hc2_kraw i hi]
          split_ifs
          · have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; positivity
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          · exact le_rfl
      have hc2_opt : IsDualOptimal n 2 c2 := by
        refine isDualOptimal_of_primal hPopt.isQuasicode hc2_feas ?_
        rw [primalObj_primalOptDistTwo (by omega : 1 ≤ n), hc2_obj, h2pow]
      rw [hasUniqueDualOptimum_def] at huniq
      rcases huniq with ⟨c, -, hu⟩
      have heq := (hu (dualOptDistTwo n) hDopt).trans (hu c2 hc2_opt).symm
      have h1 := congrFun heq ⟨1, by omega⟩
      rw [dualOptDistTwo_apply, hc2_pw ⟨1, by omega⟩] at h1
      have hnot_ev : ¬ Even (1 : ℕ) := by decide
      simp only [hnot_ev, ↓reduceIte, Nat.cast_one] at h1
      have hval1 : (1 + ε) * (((n : ℝ) - 1) / (n : ℝ)) = 1 := by
        dsimp [ε]
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      rw [hval1] at h1
      have : ((n : ℝ) - 1) / (n : ℝ) = 1 ↔ (n : ℝ) - 1 = (n : ℝ) := by
        rw [div_eq_one_iff_eq hn_pos.ne']
      linarith [this.mp h1]
  · rintro rfl
    exact (hasUniqueDualOptimum_self_iff (n := 2) (by decide)).mpr (le_refl 2)

end DistTwo

end Papers.arxiv_2204_06090
