module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2209_07713.AndrewsKimYee
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.GeneralLambdaMultisum
public import Papers.arxiv_2209_07713.MultisumTransformations
public import Papers.arxiv_2209_07713.StrictPartitionGenFun

/-!
# General Ariki--Mathas Theorem and Literal-Subscript Counterexample

This module formalizes the remaining Section 5 multisum evaluations (Theorems 5.2 and 5.3), the
literal-subscript counterexample to `\eqref{gen1}` in Theorem 5.1, headline Theorem 1.1
(Ariki--Mathas), and concrete non-vacuity witnesses for Chern--Li--Stanton--Xue--Yee,
*The Ariki--Koike algebras and Rogers--Ramanujan type partitions* (`arXiv:2209.07713`), over any
complete nontrivially normed field `𝕜` under standard Lean axioms.

See `Papers.arxiv_2209_07713.StrictPartitionGenFun` and
`Papers.arxiv_2209_07713.GeneralLambdaMultisum` for the generating function definition, strict
partition counting, absolute convergence, and Theorem 5.1 multisum derivations.

## Main declarations

- `gen1_literal_subscript_false`: real counterexample at $m = 3$, $a = 1$, $q = 1 / 10$ showing
  that reading the printed subscript $(-q; q)_{N_{2+\delta_{a+1,2}}}$ literally as
  $(-q; q)_{N_3}$ gives a strictly smaller value than `univariateGenFun 1 3 (1 / 10)`.
- `ariki_gordon_multisum_orig`: Theorem 5.3 (`\eqref{eq:gAG-m>=2a}`) evaluation of the
  $m$-fold $q$-binomial multisum with a single $+1$ shift at $a$.
- `ariki_gordon_multisum`: Theorem 5.2 (`\eqref{eq:gen4}`) evaluation of the index-reversed
  $m$-fold $q$-binomial multisum with shift at $m - a$.
- `ariki_mathas_qPochhammerInf`, `ariki_mathas_etLambdaSet_qPochhammerInf`: Theorem 1.1
  (Ariki--Mathas) in `TauCeti.qPochhammerInf` form for `lambdaSet` and `etLambdaSet`.
- `ariki_mathas_tprod`, `ariki_mathas_etLambdaSet_tprod`: Theorem 1.1 (Ariki--Mathas) in
  infinite-product form for `lambdaSet` and `etLambdaSet`.
- `ariki_mathas_witness_one_two`, `ariki_mathas_witness_one_three`: non-vacuity witnesses on
  genuine $(2, \mathbf{t})$-restricted multipartitions at $x = 1 / 2$.

## Source correspondence

- `main.tex` Section 1 (`lines 180–196`): Theorem 1.1.
- `main.tex` Section 5 (`lines 1164–1294`): `\eqref{gen1}`
  (`line 1183`), Theorem 5.2 (`\label{thm2.1}`, `\eqref{eq:gen4}`), and Theorem 5.3
  (`\label{th:gAG-original}`, `\eqref{eq:gAG-m>=2a}`).

## Formalization Notes

- In `main.tex` (`arXiv:2209.07713`, `line 1183`, `\eqref{gen1}`),
  the numerator factor is printed as $(-q; q)_{N_{2 + \delta_{a+1, 2}}}$ rather than
  $(-q; q)_{N_2 + \delta_{a+1, 2}}$ (which matches the derivation at `line 1204`). See
  `gen1_literal_subscript_false` and `univariateGenFun_eq_gen1_pochhammer`.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Counterexample to the Literal Subscript in `\eqref{gen1}` -/

section Theorem51Counterexample

private lemma qPochhammer_real_ge_one_sub_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - ∑ j ∈ Finset.range n, q ^ (j + 1) ≤ TauCeti.qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_succ', Finset.sum_range_succ]
    have hq_pow_le : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0 hq1
    have hq_pow_nn : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, q ^ (j + 1) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - q ^ (n + 1))
    nlinarith

private lemma qPochhammer_neg_mul_self_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    have h1 : (1 - -q * q ^ n) * (1 - q * q ^ n) = 1 - (q * q ^ n) ^ 2 := by ring
    have hfac : 0 ≤ (1 - -q * q ^ n) * (1 - q * q ^ n) ∧
        (1 - -q * q ^ n) * (1 - q * q ^ n) ≤ 1 := by
      rw [h1]
      have hsq : (q * q ^ n) ^ 2 ≤ 1 := by rw [← pow_succ', ← pow_mul]; exact pow_le_one₀ hq0 hq1
      exact ⟨by linarith, by nlinarith⟩
    calc (TauCeti.qPochhammer (-q) q n * (1 - -q * q ^ n)) *
          (TauCeti.qPochhammer q q n * (1 - q * q ^ n))
        = (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer q q n) *
          ((1 - -q * q ^ n) * (1 - q * q ^ n)) := by ring
      _ ≤ 1 * 1 := mul_le_mul ih hfac.2 hfac.1 zero_le_one
      _ = 1 := one_mul 1

private lemma qPochhammer_neg_mono {q : ℝ} (hq0 : 0 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    TauCeti.qPochhammer (-q) q a ≤ TauCeti.qPochhammer (-q) q b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, TauCeti.qPochhammer_succ]
    have hge : 1 ≤ 1 - -q * q ^ (a + d) := by
      have : 0 ≤ q * q ^ (a + d) := by positivity
      linarith
    have hnn : 0 ≤ TauCeti.qPochhammer (-q) q (a + d) := by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_nonneg fun k _ ↦ by simp only [neg_mul, sub_neg_eq_add]; positivity
    exact ih.trans (le_mul_of_one_le_right hnn hge)

/-- Concrete real counterexample at $m = 3$, $a = 1$, $q = 1 / 10 \in \mathbb{R}$ showing that
reading $(-q; q)_{N_{2 + \delta_{a+1, 2}}}$ literally as $(-q; q)_{N_3}$ instead of
$(-q; q)_{N_2 + 1}$ yields a convergent series strictly smaller than
`univariateGenFun 1 3 (1 / 10)`. -/
theorem gen1_literal_subscript_false :
    Summable (fun N : {N : Fin 2 → ℕ // N 0 ≤ N 1} ↦
      (1 / 10 : ℝ) ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) *
        TauCeti.qPochhammer (-(1 / 10 : ℝ)) (1 / 10) (N.1 1) /
        (TauCeti.qPochhammer (1 / 10) (1 / 10) (N.1 0) *
          TauCeti.qPochhammer (1 / 10) (1 / 10) (N.1 1 - N.1 0))) ∧
    (∑' N : {N : Fin 2 → ℕ // N 0 ≤ N 1},
      (1 / 10 : ℝ) ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) *
        TauCeti.qPochhammer (-(1 / 10 : ℝ)) (1 / 10) (N.1 1) /
        (TauCeti.qPochhammer (1 / 10) (1 / 10) (N.1 0) *
          TauCeti.qPochhammer (1 / 10) (1 / 10) (N.1 1 - N.1 0))) <
      univariateGenFun 1 3 (1 / 10 : ℝ) := by
  set q : ℝ := 1 / 10
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hqPoch_lb : ∀ n : ℕ, (8 / 9 : ℝ) ≤ TauCeti.qPochhammer q q n := fun n ↦ by
    have h1 := qPochhammer_real_ge_one_sub_sum hq0 hq1 n
    have hsum : (∑ j ∈ Finset.range n, q ^ (j + 1)) ≤ 1 / 9 := by
      have hgeom : (∑ j ∈ Finset.range n, q ^ j) ≤ (1 - q)⁻¹ := by
        simpa [tsum_geometric_of_lt_one hq0 (by norm_num [q] : q < 1)] using
          (summable_geometric_of_lt_one hq0 (by norm_num [q] : q < 1)).sum_le_tsum
            (Finset.range n) (fun _ _ ↦ pow_nonneg hq0 _)
      have hshift : (∑ j ∈ Finset.range n, q ^ (j + 1)) = q * ∑ j ∈ Finset.range n, q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' q j
      rw [hshift]
      calc q * ∑ j ∈ Finset.range n, q ^ j ≤ q * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom hq0
        _ = 1 / 9 := by norm_num [q]
    linarith
  have hqPoch_neg_ub : ∀ n : ℕ, TauCeti.qPochhammer (-q) q n ≤ 9 / 8 := fun n ↦ by
    have h1 := qPochhammer_neg_mul_self_le_one hq0 hq1 n
    have h2 := hqPoch_lb n
    nlinarith
  have hqPoch_neg_nn : ∀ n : ℕ, 0 ≤ TauCeti.qPochhammer (-q) q n := fun n ↦ by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_nonneg fun k _ ↦ by simp only [neg_mul, sub_neg_eq_add]; positivity
  let L : {N : Fin 2 → ℕ // N 0 ≤ N 1} → ℝ := fun N ↦
    q ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) * TauCeti.qPochhammer (-q) q (N.1 1) /
      (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0))
  let R : {N : Fin 2 → ℕ // N 0 ≤ N 1} → ℝ := fun N ↦
    q ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) * TauCeti.qPochhammer (-q) q (N.1 0 + 1) /
      (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0))
  have hgen1 : univariateGenFun 1 3 q = ∑' N : {N : Fin 2 → ℕ // N 0 ≤ N 1}, R N := by
    rw [univariateGenFun_eq_gen1_pochhammer (a := 1) (m := 3) (by decide) (by decide) hq]
    let e : {N : Fin 2 → ℕ // ∀ j : Fin 1,
          N ⟨j.1, by omega⟩ ≤ N ⟨j.1 + 1, by omega⟩ + if j.1 + 2 = 1 then 1 else 0} ≃
        {N : Fin 2 → ℕ // N 0 ≤ N 1} :=
      { toFun := fun x ↦ ⟨x.1, by simpa using x.2 0⟩
        invFun := fun y ↦ ⟨y.1, fun j ↦ by rw [Fin.eq_zero j]; simpa using y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    have hm : ¬ (2 ≤ 1 ∧ 1 ≤ 3 - 1) := by decide
    rw [dite_eq_right hm, mul_one]
    change q ^ (∑ i : Fin 2, (x.1 i + 1).choose 2) *
        TauCeti.qPochhammer (-q) q (x.1 ⟨0, by omega⟩ + if 1 = 1 then 1 else 0) /
        (TauCeti.qPochhammer q q (x.1 ⟨0, by omega⟩) *
          ∏ j : Fin 1,
            TauCeti.qPochhammer q q
              (x.1 ⟨j.1 + 1, by omega⟩ + (if j.1 + 2 = 1 then 1 else 0) -
                x.1 ⟨j.1, by omega⟩)) =
      q ^ (∑ i : Fin 2, ((e x).1 i + 1).choose 2) *
        TauCeti.qPochhammer (-q) q ((e x).1 0 + 1) /
        (TauCeti.qPochhammer q q ((e x).1 0) *
          TauCeti.qPochhammer q q ((e x).1 1 - (e x).1 0))
    rw [Fin.prod_univ_one]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    have h0' : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    have he0 : (e x).1 0 = x.1 0 := rfl
    have he1 : (e x).1 1 = x.1 1 := rfl
    have hefun : (e x).1 = x.1 := rfl
    rw [h0, h1, h0', he0, he1, hefun]
    simp only [Fin.val_zero, zero_add, OfNat.ofNat_ne_one, ↓reduceIte, add_zero]
  have hnn_term : ∀ (N : {N : Fin 2 → ℕ // N 0 ≤ N 1}) (k : ℕ),
      0 ≤ q ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) * TauCeti.qPochhammer (-q) q k /
        (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0)) := by
    intro N k
    have hp1 : 0 < TauCeti.qPochhammer q q (N.1 0) := by linarith [hqPoch_lb (N.1 0)]
    have hp2 : 0 < TauCeti.qPochhammer q q (N.1 1 - N.1 0) := by
      linarith [hqPoch_lb (N.1 1 - N.1 0)]
    exact div_nonneg (mul_nonneg (pow_nonneg hq0 _) (hqPoch_neg_nn _)) (mul_pos hp1 hp2).le
  have hle_term : ∀ (N : {N : Fin 2 → ℕ // N 0 ≤ N 1}) (k : ℕ),
      q ^ (∑ i : Fin 2, (N.1 i + 1).choose 2) * TauCeti.qPochhammer (-q) q k /
          (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0)) ≤
        (9 / 8 : ℝ) ^ 3 * (q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2) := by
    intro N k
    rw [Fin.sum_univ_two, pow_add, div_eq_mul_inv]
    have hden : (8 / 9 : ℝ) ^ 2 ≤
        TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0) := by
      rw [sq]; exact mul_le_mul (hqPoch_lb _) (hqPoch_lb _) (by norm_num)
        (by linarith [hqPoch_lb (N.1 0)])
    have hinv : (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0))⁻¹ ≤
        (9 / 8 : ℝ) ^ 2 :=
      (inv_anti₀ (by norm_num) hden).trans_eq (by norm_num)
    calc q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2 *
            TauCeti.qPochhammer (-q) q k *
            (TauCeti.qPochhammer q q (N.1 0) * TauCeti.qPochhammer q q (N.1 1 - N.1 0))⁻¹
        ≤ q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2 *
            (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ 2 := by gcongr; exact hqPoch_neg_ub k
      _ = _ := by ring
  have hgeom_tri : Summable fun n : ℕ ↦ q ^ (n + 1).choose 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hq0 (by norm_num [q] : q < 1))
    have hle : n ≤ (n + 1).choose 2 := by
      have h2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      nlinarith
    exact pow_le_pow_of_le_one hq0 hq1 hle
  have hdom : Summable fun N : {N : Fin 2 → ℕ // N 0 ≤ N 1} ↦
      (9 / 8 : ℝ) ^ 3 * (q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2) := by
    have hpair : Summable fun p : ℕ × ℕ ↦ q ^ (p.1 + 1).choose 2 * q ^ (p.2 + 1).choose 2 :=
      hgeom_tri.mul_of_nonneg hgeom_tri (fun _ ↦ pow_nonneg hq0 _) (fun _ ↦ pow_nonneg hq0 _)
    have hinj : Function.Injective (fun N : {N : Fin 2 → ℕ // N 0 ≤ N 1} ↦ (N.1 0, N.1 1)) := by
      intro x y h; rw [Prod.mk.injEq] at h
      exact Subtype.ext (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    exact (hpair.comp_injective hinj).mul_left ((9 / 8 : ℝ) ^ 3)
  have hsum_L : Summable L :=
    Summable.of_nonneg_of_le (fun N ↦ hnn_term N (N.1 1)) (fun N ↦ hle_term N (N.1 1)) hdom
  have hsum_R : Summable R :=
    Summable.of_nonneg_of_le
      (fun N ↦ hnn_term N (N.1 0 + 1)) (fun N ↦ hle_term N (N.1 0 + 1)) hdom
  refine ⟨hsum_L, ?_⟩
  rw [hgen1]
  let N0 : {N : Fin 2 → ℕ // N 0 ≤ N 1} := ⟨fun _ ↦ 0, le_rfl⟩
  let g : {N : Fin 2 → ℕ // N 0 ≤ N 1} → ℝ := fun N ↦
    if N = N0 then -(1 / 10 : ℝ)
    else if 2 ≤ N.1 1 then
      (9 / 8 : ℝ) ^ 3 * (q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2)
    else 0
  have hle_g : ∀ N, L N - R N ≤ g N := fun N ↦ by
    by_cases h0 : N = N0
    · subst h0
      simp only [g, ↓reduceIte, L, R, N0, Fin.sum_univ_two]
      norm_num [q, TauCeti.qPochhammer_succ]
    · by_cases h2 : 2 ≤ N.1 1
      · simp only [g, h0, h2, ↓reduceIte]
        linarith [hle_term N (N.1 1), hnn_term N (N.1 0 + 1)]
      · simp only [g, h0, h2, ↓reduceIte, sub_nonpos]
        dsimp only [L, R]
        have hp1 : 0 < TauCeti.qPochhammer q q (N.1 0) := by linarith [hqPoch_lb (N.1 0)]
        have hp2 : 0 < TauCeti.qPochhammer q q (N.1 1 - N.1 0) := by
          linarith [hqPoch_lb (N.1 1 - N.1 0)]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (qPochhammer_neg_mono hq0 (by omega)) (pow_nonneg hq0 _)) (mul_pos hp1 hp2).le
  let gTail : {N : Fin 2 → ℕ // N 0 ≤ N 1} → ℝ := fun N ↦
    if 2 ≤ N.1 1 then
      (9 / 8 : ℝ) ^ 3 * (q ^ (N.1 0 + 1).choose 2 * q ^ (N.1 1 + 1).choose 2)
    else 0
  have hsum_tail : Summable gTail := by
    refine Summable.of_nonneg_of_le (fun N ↦ by dsimp [gTail]; split_ifs <;> positivity)
      (fun N ↦ by dsimp [gTail]; split_ifs; exacts [le_rfl, by positivity]) hdom
  have htail_le : (∑' N, gTail N) ≤ (9 / 8 : ℝ) ^ 3 * ((10 / 9 : ℝ) * (1 / 900 : ℝ)) := by
    let fPair : ℕ × ℕ → ℝ := fun p ↦
      if 2 ≤ p.2 then (9 / 8 : ℝ) ^ 3 * (q ^ (p.1 + 1).choose 2 * q ^ (p.2 + 1).choose 2) else 0
    let fSub : ℕ × ℕ → ℝ := fun p ↦ if p.1 ≤ p.2 then fPair p else 0
    let emb : {N : Fin 2 → ℕ // N 0 ≤ N 1} → ℕ × ℕ := fun N ↦ (N.1 0, N.1 1)
    have hinj : Function.Injective emb := by
      intro x y h
      apply Subtype.ext; funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hsum_fPair : Summable fPair := by
      have hpair : Summable fun p : ℕ × ℕ ↦
          (9 / 8 : ℝ) ^ 3 * (q ^ (p.1 + 1).choose 2 * q ^ (p.2 + 1).choose 2) :=
        (hgeom_tri.mul_of_nonneg hgeom_tri (fun _ ↦ pow_nonneg hq0 _)
          (fun _ ↦ pow_nonneg hq0 _)).mul_left _
      exact Summable.of_nonneg_of_le (fun p ↦ by dsimp [fPair]; split_ifs <;> positivity)
        (fun p ↦ by dsimp [fPair]; split_ifs; exacts [le_rfl, by positivity]) hpair
    have hsum_fSub : Summable fSub :=
      Summable.of_nonneg_of_le (fun p ↦ by dsimp [fSub, fPair]; split_ifs <;> positivity)
        (fun p ↦ by
          dsimp only [fSub]
          split_ifs
          · exact le_rfl
          · dsimp only [fPair]; split_ifs <;> positivity)
        hsum_fPair
    have hsub_eq : (∑' N, gTail N) = ∑' p : ℕ × ℕ, fSub p := by
      have hsupp : Function.support fSub ⊆ Set.range emb := by
        intro p hp
        simp only [Function.mem_support, fSub, ne_eq, ite_eq_right_iff, not_forall] at hp
        obtain ⟨hle, _⟩ := hp
        exact ⟨⟨fun i : Fin 2 ↦ if i = 0 then p.1 else p.2, by simpa using hle⟩, rfl⟩
      exact (tsum_congr fun N ↦ by simp [gTail, fSub, fPair, emb, N.2]).trans
        (hinj.tsum_eq hsupp)
    have h1 : (∑' N, gTail N) ≤ ∑' p : ℕ × ℕ, fPair p :=
      hsub_eq.symm ▸ hsum_fSub.tsum_le_tsum
        (fun p ↦ by
          dsimp only [fSub]
          split_ifs
          · exact le_rfl
          · dsimp only [fPair]; split_ifs <;> positivity)
        hsum_fPair
    have h2 : (∑' p : ℕ × ℕ, fPair p) =
        (9 / 8 : ℝ) ^ 3 * ((∑' a : ℕ, q ^ (a + 1).choose 2) *
          ∑' b : ℕ, if 2 ≤ b then q ^ (b + 1).choose 2 else 0) := by
      have hfac : ∀ p : ℕ × ℕ, fPair p =
          (9 / 8 : ℝ) ^ 3 * (q ^ (p.1 + 1).choose 2 *
            (if 2 ≤ p.2 then q ^ (p.2 + 1).choose 2 else 0)) := fun p ↦ by
        dsimp only [fPair]; split_ifs <;> ring
      have hsum_b : Summable fun b : ℕ ↦ if 2 ≤ b then q ^ (b + 1).choose 2 else 0 :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exacts [le_rfl, pow_nonneg hq0 _]) hgeom_tri
      simp_rw [hfac, tsum_mul_left]
      rw [← tsum_mul_tsum_of_summable_norm hgeom_tri.norm hsum_b.norm]
    have ha_le : (∑' a : ℕ, q ^ (a + 1).choose 2) ≤ 10 / 9 := by
      calc (∑' a : ℕ, q ^ (a + 1).choose 2) ≤ ∑' a : ℕ, q ^ a :=
            hgeom_tri.tsum_le_tsum (fun n ↦ pow_le_pow_of_le_one hq0 hq1 (by
              have h2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
                rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
                exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
              nlinarith)) (summable_geometric_of_lt_one hq0 (by norm_num [q] : q < 1))
        _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 (by norm_num [q] : q < 1)
        _ = 10 / 9 := by norm_num [q]
    have hb_le : (∑' b : ℕ, if 2 ≤ b then q ^ (b + 1).choose 2 else 0) ≤ 1 / 900 := by
      have hshift_b : (∑' b : ℕ, if 2 ≤ b then q ^ (b + 1).choose 2 else 0) =
          ∑' k : ℕ, q ^ (k + 3).choose 2 := by
        have hsum : (∑' k : ℕ, if 2 ≤ k + 2 then q ^ (k + 2 + 1).choose 2 else 0) =
            ∑' b : ℕ, if 2 ≤ b then q ^ (b + 1).choose 2 else 0 :=
          Function.Injective.tsum_eq
            (f := fun b : ℕ ↦ if 2 ≤ b then q ^ (b + 1).choose 2 else 0)
            (g := fun k : ℕ ↦ k + 2) (fun _ _ h ↦ Nat.add_right_cancel h) fun b hb ↦ by
              rw [Function.mem_support] at hb
              have h2 : 2 ≤ b := by by_contra hlt; simp [hlt] at hb
              exact ⟨b - 2, by dsimp; omega⟩
        rw [← hsum]
        exact tsum_congr fun k ↦ by simp
      rw [hshift_b]
      have hsum_k : Summable fun k : ℕ ↦ q ^ (k + 3).choose 2 :=
        hgeom_tri.comp_injective fun _ _ h ↦ by omega
      have hsum_g3 : Summable fun k : ℕ ↦ q ^ 3 * q ^ k :=
        (summable_geometric_of_lt_one hq0 (by norm_num [q] : q < 1)).mul_left _
      calc (∑' k : ℕ, q ^ (k + 3).choose 2) ≤ ∑' k : ℕ, q ^ 3 * q ^ k :=
            hsum_k.tsum_le_tsum (fun k ↦ by
              rw [← pow_add]
              refine pow_le_pow_of_le_one hq0 hq1 ?_
              have h2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
                calc 2 * (k + 3).choose 2
                    = 2 * ((k + 2) * (k + 3) / 2) := by
                        rw [Nat.choose_two_right, show k + 3 - 1 = k + 2 by omega,
                          mul_comm (k + 3) (k + 2)]
                  _ = (k + 2) * (k + 3) :=
                        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 2)))
                  _ = (k + 3) * (k + 2) := mul_comm (k + 2) (k + 3)
              nlinarith) hsum_g3
        _ = q ^ 3 * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by norm_num [q] : q < 1)]
        _ = 1 / 900 := by norm_num [q]
    calc (∑' N, gTail N) ≤ (9 / 8 : ℝ) ^ 3 * ((∑' a : ℕ, q ^ (a + 1).choose 2) *
            ∑' b : ℕ, if 2 ≤ b then q ^ (b + 1).choose 2 else 0) := h1.trans_eq h2
      _ ≤ (9 / 8 : ℝ) ^ 3 * ((10 / 9 : ℝ) * (1 / 900 : ℝ)) := by gcongr
  have hg_eq : g = fun N ↦ gTail N + if N = N0 then -(1 / 10 : ℝ) else 0 := by
    funext N
    by_cases h0 : N = N0
    · subst h0; simp [g, gTail, N0]
    · simp [g, gTail, h0]
  have hsum_g : Summable g := by
    rw [hg_eq]
    exact hsum_tail.add (summable_of_ne_finset_zero (s := {N0}) fun N hN ↦ by
      simp [Finset.mem_singleton.not.mp hN])
  have htsum_g : (∑' N, g N) = (∑' N, gTail N) - 1 / 10 := by
    rw [hg_eq, hsum_tail.tsum_add (summable_of_ne_finset_zero (s := {N0}) fun N hN ↦ by
      simp [Finset.mem_singleton.not.mp hN]), tsum_ite_eq]
    ring
  have hdiff : (∑' N, L N) - ∑' N, R N < 0 := by
    rw [← hsum_L.tsum_sub hsum_R]
    calc (∑' N, (L N - R N)) ≤ ∑' N, g N := (hsum_L.sub hsum_R).tsum_le_tsum hle_g hsum_g
      _ = (∑' N, gTail N) - 1 / 10 := htsum_g
      _ ≤ (9 / 8 : ℝ) ^ 3 * ((10 / 9 : ℝ) * (1 / 900 : ℝ)) - 1 / 10 := by linarith
      _ < 0 := by norm_num
  linarith

end Theorem51Counterexample

/-! ### 2. General Ariki--Gordon Multisum Evaluations and Headline Theorem -/

section ArikiMathasMain

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ n 1
  rw [h, Nat.choose_one_right, add_comm]

private def splitFinVec {a b : ℕ} (hab : a ≤ b) :
    (Fin a → ℕ) × (Fin (b - a) → ℕ) ≃ (Fin b → ℕ) where
  toFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  invFun N := (fun i ↦ N ⟨i.1, by omega⟩, fun j ↦ N ⟨a + j.1, by omega⟩)
  left_inv p := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp [show ¬ (a + j.1 < a) by omega])
  right_inv N := funext fun i ↦ by
    by_cases h : i.1 < a
    · simp [h]
    · simp [h, show (⟨a + (i.1 - a), by omega⟩ : Fin b) = i from Fin.ext (by dsimp; omega)]

private lemma splitFinVec_lt {a b : ℕ} (hab : a ≤ b) (N₁ : Fin a → ℕ)
    (N₂ : Fin (b - a) → ℕ) {i : Fin b} (hi : i.1 < a) :
    splitFinVec hab (N₁, N₂) i = N₁ ⟨i.1, hi⟩ := by simp [splitFinVec, hi]

private lemma splitFinVec_ge {a b : ℕ} (hab : a ≤ b) (N₁ : Fin a → ℕ) (N₂ : Fin (b - a) → ℕ)
    {i : Fin b} (hi : a ≤ i.1) : splitFinVec hab (N₁, N₂) i = N₂ ⟨i.1 - a, by omega⟩ := by
  simp [splitFinVec, show ¬ (i.1 < a) by omega]

private def finSplitSumEquiv {a b : ℕ} (hab : a ≤ b) : Fin a ⊕ Fin (b - a) ≃ Fin b where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨a + j.1, by omega⟩)
  invFun i := if h : i.1 < a then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - a, by omega⟩
  left_inv
    | .inl i => by simp [i.2]
    | .inr j => by simp [show ¬ (a + j.1 < a) by omega]
  right_inv i := by
    by_cases h : i.1 < a
    · simp [h]
    · simp [h, show a + (i.1 - a) = i.1 by omega]

private lemma sum_fin_split_nat {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℕ) :
    (∑ i : Fin b, f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + ∑ j : Fin (b - a), f ⟨a + j.1, by omega⟩ := by
  rw [← (finSplitSumEquiv hab).sum_comp, Fintype.sum_sum_type]; simp [finSplitSumEquiv]

private lemma prod_fin_split_comm {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : Fin b → M) :
    (∏ i : Fin b, f i) =
      (∏ i : Fin a, f ⟨i.1, by omega⟩) * ∏ j : Fin (b - a), f ⟨a + j.1, by omega⟩ := by
  rw [← (finSplitSumEquiv hab).prod_comp, Fintype.prod_sum_type]; simp [finSplitSumEquiv]

private lemma sum_choose_two_even_odd {M a : ℕ} (ha : 2 * a ≤ M) (N : Fin M → ℕ) :
    (∑ i : Fin M, (N i + if i.1 < 2 * a ∧ i.1 % 2 = 1 then 0 else 1).choose 2) =
      (∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩ := by
  have hsplit : (∑ i : Fin M, (N i + if i.1 < 2 * a ∧ i.1 % 2 = 1 then 0 else 1).choose 2) +
        (∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) = ∑ i : Fin M, (N i + 1).choose 2 := by
    let emb : Fin a ↪ Fin M :=
      { toFun := fun r ↦ ⟨2 * r.1 + 1, by omega⟩
        inj' := fun x y h ↦ Fin.ext (by
          have hv : (⟨2 * x.1 + 1, by omega⟩ : Fin M).1 = (⟨2 * y.1 + 1, by omega⟩ : Fin M).1 :=
            congrArg Fin.val h
          change 2 * x.1 + 1 = 2 * y.1 + 1 at hv
          omega) }
    have hmap : Finset.univ.map emb =
        Finset.univ.filter (fun i : Fin M ↦ i.1 < 2 * a ∧ i.1 % 2 = 1) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by
        change 2 * (i.1 / 2) + 1 = i.1; omega)⟩⟩
      have hv : (emb r).1 = i.1 := congrArg Fin.val hr
      change 2 * r.1 + 1 = i.1 at hv
      omega
    have hrsum : (∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) =
        ∑ i : Fin M, if i.1 < 2 * a ∧ i.1 % 2 = 1 then N i else 0 := by
      rw [← Finset.sum_filter, ← hmap, Finset.sum_map]
      rfl
    rw [hrsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [add_zero, choose_two_succ]
    · simp
  omega

private lemma ariki_gordon_multisum_orig_le_half {m a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 1 - a)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ (m + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  let F1 : ℕ → 𝕜 := fun _ ↦ 1
  have hF1 : ∃ C R : ℝ, ∀ n : ℕ, ‖F1 n‖ ≤ C * R ^ n := ⟨1, 1, fun _ ↦ by simp [F1]⟩
  let d : ℕ := m - 2 * a
  let kTail : Fin d → ℕ := fun _ ↦ 1
  let Ftail : ℕ → 𝕜 := multisumTail d q F1 kTail
  have hFtail := exists_norm_multisumTail_le d hq hF1 kTail
  have hstep1 : (∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      ∑' N₁ : Fin (2 * a) → ℕ,
        q ^ (∑ i : Fin (2 * a), (N₁ i + 1).choose 2) * Ftail (N₁ ⟨2 * a - 1, by omega⟩) /
          TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
          ∏ j : Fin (2 * a - 1),
            QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N₁ ⟨j.1 + 1, by omega⟩) := by
    by_cases hd : d = 0
    · obtain rfl : m = 2 * a := by omega
      refine tsum_congr fun N ↦ ?_
      simp [Ftail, multisumTail_def, hd, F1]
    · rw [← (splitFinVec ha2).tsum_eq]
      have hnorm := (splitFinVec ha2).summable_iff.mpr
        (summable_norm_rev_shifted_multisum (by omega : 1 ≤ m) a hq)
      rw [Summable.tsum_prod' hnorm.of_norm (fun N₁ ↦ (hnorm.prod_factor N₁).of_norm)]
      refine tsum_congr fun N₁ ↦ ?_
      dsimp only [Ftail]
      rw [multisumTail_def]
      simp only [hd, ↓reduceDIte]
      rw [show ∀ T : 𝕜, q ^ (∑ i : Fin (2 * a), (N₁ i + 1).choose 2) * T /
            TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
            (∏ j : Fin (2 * a - 1),
              QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
                (N₁ ⟨j.1 + 1, by omega⟩)) =
          (q ^ (∑ i : Fin (2 * a), (N₁ i + 1).choose 2) /
            TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
            ∏ j : Fin (2 * a - 1),
              QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
                (N₁ ⟨j.1 + 1, by omega⟩)) * T from fun _ ↦ by ring, ← tsum_mul_left]
      refine tsum_congr fun N₂ ↦ ?_
      have hexp : (∑ i : Fin m, (splitFinVec ha2 (N₁, N₂) i + 1).choose 2) =
          (∑ i : Fin (2 * a), (N₁ i + 1).choose 2) +
            ∑ j : Fin d, (N₂ j + kTail j).choose 2 := by
        rw [sum_fin_split_nat ha2]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ ↦ by simp [splitFinVec, i.2])
          (Finset.sum_congr rfl fun j _ ↦ by
            simp [splitFinVec, kTail, show ¬ (2 * a + j.1 < 2 * a) by omega])
      have h0 : splitFinVec ha2 (N₁, N₂) ⟨0, by omega⟩ = N₁ ⟨0, by omega⟩ := by
        simp [splitFinVec, show 0 < 2 * a by omega]
      have hprod : (∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (splitFinVec ha2 (N₁, N₂) ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (splitFinVec ha2 (N₁, N₂) ⟨j.1 + 1, by omega⟩)) =
          (∏ j : Fin (2 * a - 1),
            QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N₁ ⟨j.1 + 1, by omega⟩)) *
          QAnalogue.qBinom q (N₁ ⟨2 * a - 1, by omega⟩) (N₂ ⟨0, by omega⟩) *
          ∏ r : Fin (d - 1),
            QAnalogue.qBinom q (N₂ ⟨r.1, by omega⟩) (N₂ ⟨r.1 + 1, by omega⟩) := by
        rw [prod_fin_split_comm (show 2 * a ≤ m - 1 by omega),
          prod_fin_split_comm (show 2 * a - 1 ≤ 2 * a by omega)]
        congr 1
        · congr 1
          · exact Finset.prod_congr rfl fun j _ ↦ by
              rw [splitFinVec_lt ha2 N₁ N₂ (by dsimp; omega),
                splitFinVec_lt ha2 N₁ N₂ (by dsimp; omega)]
          · rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin (2 * a - (2 * a - 1)))]
            · rw [splitFinVec_lt ha2 N₁ N₂ (by dsimp; omega),
                splitFinVec_ge ha2 N₁ N₂ (by dsimp; omega)]
              simp only [show 2 * a - 1 + 0 + 1 ≠ a by omega, ↓reduceIte, add_zero]
              congr 1
              exact congrArg N₂ (Fin.ext (by dsimp; omega))
            · intro j _ hj; exact False.elim (hj (Fin.ext (by dsimp; omega)))
            · simp
        · rw [← (finCongr (by omega : m - 1 - 2 * a = d - 1)).prod_comp]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [finCongr_apply, Fin.val_cast]
          rw [splitFinVec_ge ha2 N₁ N₂ (by dsimp; omega),
            splitFinVec_ge ha2 N₁ N₂ (by dsimp; omega)]
          simp only [show 2 * a + j.1 + 1 ≠ a by omega, ↓reduceIte, add_zero]
          congr 1 <;> exact congrArg N₂ (Fin.ext (by dsimp; omega))
      rw [hexp, pow_add, h0, hprod]; simp only [F1, mul_one]; ring
  have hstep2 := multisum_two_mul_transform ha1 hq hFtail
  let kEven : Fin m → ℕ := fun i ↦ if i.1 < 2 * a ∧ i.1 % 2 = 1 then 0 else 1
  have hstep3 : (∑' N₁ : Fin (2 * a) → ℕ,
        q ^ ((∑ i : Fin (2 * a), (N₁ i + 1).choose 2) -
            ∑ r : Fin a, N₁ ⟨2 * r.1 + 1, by omega⟩) *
          Ftail (N₁ ⟨2 * a - 1, by omega⟩) / TauCeti.qPochhammer q q (N₁ ⟨0, by omega⟩) *
          ∏ j : Fin (2 * a - 1),
            QAnalogue.qBinom q (N₁ ⟨j.1, by omega⟩) (N₁ ⟨j.1 + 1, by omega⟩)) =
      multisumS (by omega : 1 ≤ m) q F1 kEven := by
    rw [multisumS_tail_split (show 1 ≤ 2 * a by omega) ha2 hq hF1 kEven, multisumS_def]
    have htail_eq : (fun j : Fin (m - 2 * a) ↦ kEven ⟨2 * a + j.1, by omega⟩) = kTail :=
      funext fun j ↦ by simp [kEven, kTail, show ¬ (2 * a + j.1 < 2 * a) by omega]
    rw [htail_eq]
    refine tsum_congr fun N₁ ↦ ?_
    have hexp : (∑ i : Fin (2 * a), (N₁ i + kEven ⟨i.1, by omega⟩).choose 2) =
        (∑ i : Fin (2 * a), (N₁ i + 1).choose 2) - ∑ r : Fin a, N₁ ⟨2 * r.1 + 1, by omega⟩ := by
      have h := sum_choose_two_even_odd (M := 2 * a) le_rfl N₁
      exact (Finset.sum_congr rfl fun i _ ↦ by simp [kEven, i.2]).trans h
    rw [hexp]
  have hstep4 : multisumS (by omega : 1 ≤ m) q F1 kEven =
      ∑' N : Fin m → ℕ,
        q ^ ((∑ i : Fin m, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
    rw [multisumS_def]
    refine tsum_congr fun N ↦ ?_
    rw [sum_choose_two_even_odd ha2 N]; simp [F1]
  rw [hstep1, hstep2, hstep3, hstep4, multisum_no_shift_eval (by omega) ha2 hq]

/-- Evaluation of the $m$-fold $q$-binomial multisum with a single $+1$ shift at position $a$ for
$1 \le m$, $a \le m$, and $\lVert q \rVert < 1$. -/
theorem ariki_gordon_multisum_orig {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨j.1, by omega⟩ + if j.1 + 1 = a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 1 - a)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ (m + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 := multisum_no_shift_eval (M := m) (a := 0) hm (Nat.zero_le m) hq
    simpa using h0
  · by_cases ham : a = m
    · rw [ham]
      have h0 := multisum_no_shift_eval (M := m) (a := 0) hm (Nat.zero_le m) hq
      have hlhs : (∑' N : Fin m → ℕ,
            q ^ (∑ i : Fin m, (N i + 1).choose 2) /
              TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
              ∏ j : Fin (m - 1),
                QAnalogue.qBinom q
                  (N ⟨j.1, by omega⟩ + if j.1 + 1 = m then 1 else 0)
                  (N ⟨j.1 + 1, by omega⟩)) =
          ∑' N : Fin m → ℕ,
            q ^ ((∑ i : Fin m, (N i + 1).choose 2) - ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) /
              TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
              ∏ j : Fin (m - 1),
                QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) :=
        tsum_congr fun N ↦ by
          have h0_sum : ((∑ i : Fin m, (N i + 1).choose 2) -
              ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) = ∑ i : Fin m, (N i + 1).choose 2 := by
            simp
          have hprod : (∏ j : Fin (m - 1),
                QAnalogue.qBinom q (N ⟨j.1, by omega⟩ + if j.1 + 1 = m then 1 else 0)
                  (N ⟨j.1 + 1, by omega⟩)) =
              ∏ j : Fin (m - 1),
                QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) :=
            Finset.prod_congr rfl fun j _ ↦ by simp [show j.1 + 1 ≠ m by omega]
          rw [h0_sum, hprod]
      rw [hlhs, h0]
      simp only [zero_add, Nat.sub_zero, show m + 1 - m = 1 by omega]
      rw [mul_comm (TauCeti.qPochhammerInf (q ^ 1) (q ^ (m + 2)))]
    · by_cases hhalf : 2 * a ≤ m
      · exact ariki_gordon_multisum_orig_le_half (by omega) hhalf hq
      · rw [multisum_plus_one_symm hm (by omega) (by omega) hq,
          ariki_gordon_multisum_orig_le_half (a := m - a) (by omega) (by omega) hq]
        rw [show m - a + 1 = m + 1 - a by omega, show m + 1 - (m - a) = a + 1 by omega,
          mul_comm (TauCeti.qPochhammerInf (q ^ (m + 1 - a)) (q ^ (m + 2)))]

/-- Evaluation of the index-reversed $m$-fold $q$-binomial multisum with shift at $m - a$ for
$1 \le m$, $a \le m$, and $\lVert q \rVert < 1$. -/
theorem ariki_gordon_multisum {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' N : Fin m → ℕ,
        q ^ (∑ i : Fin m, (N i + 1).choose 2) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (m - 1),
            QAnalogue.qBinom q
              (N ⟨j.1, by omega⟩ + if j.1 + 1 = m - a then 1 else 0)
              (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 1 - a)) (q ^ (m + 2)) *
        TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ (m + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  rw [ariki_gordon_multisum_orig hm (Nat.sub_le m a) hq,
    show m - a + 1 = m + 1 - a by omega, show m + 1 - (m - a) = a + 1 by omega,
    mul_comm (TauCeti.qPochhammerInf (q ^ (m + 1 - a)) (q ^ (m + 2)))]

/-- Ariki--Mathas generating function identity for $\Lambda^{a,m}(n)$ expressed in terms of
`TauCeti.qPochhammerInf` for $1 \le m$, $a \le m$, and $\lVert x \rVert < 1$. -/
theorem ariki_mathas_qPochhammerInf {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {x : 𝕜}
    (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((lambdaSet a m n).card : 𝕜) * x ^ n) =
      TauCeti.qPochhammerInf (x ^ (a + 1)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 1 - a)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 2)) (x ^ (m + 2)) /
        (TauCeti.qPochhammerInf x x * TauCeti.qPochhammerInf x (x ^ 2)) := by
  rw [← univariateGenFun_def, univariateGenFun_eq_rev_multisum hm ha hx,
    ariki_gordon_multisum hm ha hx]

/-- Ariki--Mathas generating function identity for $(2, \mathbf{t})$-restricted multipartitions
`etLambdaSet a m n` expressed in terms of `TauCeti.qPochhammerInf`. -/
theorem ariki_mathas_etLambdaSet_qPochhammerInf {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {x : 𝕜}
    (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((etLambdaSet a m n).card : 𝕜) * x ^ n) =
      TauCeti.qPochhammerInf (x ^ (a + 1)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 1 - a)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 2)) (x ^ (m + 2)) /
        (TauCeti.qPochhammerInf x x * TauCeti.qPochhammerInf x (x ^ 2)) := by
  simp_rw [card_etLambdaSet_eq]
  exact ariki_mathas_qPochhammerInf hm ha hx

private lemma hasProd_qPochhammerInf_base (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ ↦ 1 - a * q ^ n) (TauCeti.qPochhammerInf a q) := by
  have hsum : Summable fun n : ℕ ↦ ‖a * q ^ n‖ := by
    simpa only [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  rw [QSeries.qPochhammerInf_eq_tprod a hq]
  exact (multipliable_one_sub_of_summable hsum).hasProd

omit [CompleteSpace 𝕜] in
private lemma hasProd_div_field {f g : ℕ → 𝕜} {a b : 𝕜} (hf : HasProd f a) (hg : HasProd g b)
    (hb : b ≠ 0) : HasProd (fun n ↦ f n / g n) (a / b) := by
  rw [HasProd] at hf hg ⊢
  exact (hf.div hg hb).congr fun _ ↦ by simp only [Pi.div_apply, Finset.prod_div_distrib]

/-- Infinite-product form of the Ariki--Mathas generating function identity for
$\sum_{n \ge 0} |\Lambda^{a,m}(n)| x^n$ when $1 \le m$, $a \le m$, and $\lVert x \rVert < 1$. -/
theorem ariki_mathas_tprod {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {x : 𝕜} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((lambdaSet a m n).card : 𝕜) * x ^ n) =
      ∏' n : ℕ,
        ((1 - x ^ ((m + 2) * (n + 1))) *
          (1 - x ^ ((m + 2) * n + (a + 1))) *
          (1 - x ^ ((m + 2) * (n + 1) - (a + 1))) /
          ((1 - x ^ (n + 1)) * (1 - x ^ (2 * n + 1)))) := by
  rw [ariki_mathas_qPochhammerInf hm ha hx]
  have hxm2 : ‖x ^ (m + 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have hp1 : HasProd (fun n : ℕ ↦ 1 - x ^ ((m + 2) * (n + 1)))
      (TauCeti.qPochhammerInf (x ^ (m + 2)) (x ^ (m + 2))) :=
    (hasProd_qPochhammerInf_base (x ^ (m + 2)) hxm2).congr_fun fun n ↦ by
      rw [← pow_mul, ← pow_add, show m + 2 + (m + 2) * n = (m + 2) * (n + 1) by ring]
  have hp2 : HasProd (fun n : ℕ ↦ 1 - x ^ ((m + 2) * n + (a + 1)))
      (TauCeti.qPochhammerInf (x ^ (a + 1)) (x ^ (m + 2))) :=
    (hasProd_qPochhammerInf_base (x ^ (a + 1)) hxm2).congr_fun fun n ↦ by
      rw [← pow_mul, ← pow_add, add_comm (a + 1)]
  have hp3 : HasProd (fun n : ℕ ↦ 1 - x ^ ((m + 2) * (n + 1) - (a + 1)))
      (TauCeti.qPochhammerInf (x ^ (m + 1 - a)) (x ^ (m + 2))) :=
    (hasProd_qPochhammerInf_base (x ^ (m + 1 - a)) hxm2).congr_fun fun n ↦ by
      have hmul : (m + 2) * (n + 1) = (m + 2) * n + (m + 2) := by ring
      have hsub : m + 1 - a + (m + 2) * n = (m + 2) * (n + 1) - (a + 1) := by omega
      rw [← pow_mul, ← pow_add, hsub]
  have hp4 : HasProd (fun n : ℕ ↦ 1 - x ^ (n + 1)) (TauCeti.qPochhammerInf x x) :=
    (hasProd_qPochhammerInf_base x hx).congr_fun fun n ↦ by rw [← pow_succ']
  have hp5 : HasProd (fun n : ℕ ↦ 1 - x ^ (2 * n + 1)) (TauCeti.qPochhammerInf x (x ^ 2)) :=
    (hasProd_qPochhammerInf_base x hx2).congr_fun fun n ↦ by
      rw [← pow_mul, ← pow_succ']
  have hden_ne : TauCeti.qPochhammerInf x x * TauCeti.qPochhammerInf x (x ^ 2) ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hx hx)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hx2 hx)
  have htot := hasProd_div_field ((hp1.mul hp2).mul hp3) (hp4.mul hp5) hden_ne
  rw [show TauCeti.qPochhammerInf (x ^ (a + 1)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 1 - a)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 2)) (x ^ (m + 2)) /
        (TauCeti.qPochhammerInf x x * TauCeti.qPochhammerInf x (x ^ 2)) =
      TauCeti.qPochhammerInf (x ^ (m + 2)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (a + 1)) (x ^ (m + 2)) *
        TauCeti.qPochhammerInf (x ^ (m + 1 - a)) (x ^ (m + 2)) /
        (TauCeti.qPochhammerInf x x * TauCeti.qPochhammerInf x (x ^ 2)) by ring]
  exact htot.tprod_eq.symm

/-- Infinite-product form of the Ariki--Mathas generating function identity for
$(2, \mathbf{t})$-restricted multipartitions `etLambdaSet a m n`. -/
theorem ariki_mathas_etLambdaSet_tprod {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {x : 𝕜}
    (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((etLambdaSet a m n).card : 𝕜) * x ^ n) =
      ∏' n : ℕ,
        ((1 - x ^ ((m + 2) * (n + 1))) *
          (1 - x ^ ((m + 2) * n + (a + 1))) *
          (1 - x ^ ((m + 2) * (n + 1) - (a + 1))) /
          ((1 - x ^ (n + 1)) * (1 - x ^ (2 * n + 1)))) := by
  simp_rw [card_etLambdaSet_eq]
  exact ariki_mathas_tprod hm ha hx

end ArikiMathasMain

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma etLambdaSet_empty_mem (a m : ℕ) : MultiPartition.empty m ∈ etLambdaSet a m 0 := by
  rw [mem_etLambdaSet, isETRestricted_iff]
  refine ⟨by simp [MultiPartition.size_def], fun _ ↦ by simp, fun i hi ↦ ?_⟩
  simp only [MultiPartition.empty_apply, diagLength_bot, YoungDiagram.rowLen_bot,
    Nat.cast_zero, zero_add, arikiShift_apply]
  split_ifs <;> omega

private lemma tsum_etLambdaSet_half_pos {a m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    0 < ∑' n : ℕ, ((etLambdaSet a m n).card : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hsum : Summable fun n : ℕ ↦ ((etLambdaSet a m n).card : ℝ) * (1 / 2 : ℝ) ^ n := by
    have h := (summable_univariateGenFun (𝕜 := ℝ) hm ha (q := (1 / 2 : ℝ)) (by norm_num)).of_norm
    exact h.congr fun n ↦ by rw [card_etLambdaSet_eq]
  have hpos0 : (0 : ℝ) < ((etLambdaSet a m 0).card : ℝ) * (1 / 2 : ℝ) ^ 0 := by
    have hcard : 0 < (etLambdaSet a m 0).card :=
      Finset.card_pos.mpr ⟨_, etLambdaSet_empty_mem a m⟩
    positivity
  exact hpos0.trans_le (hsum.le_tsum 0 fun _ _ ↦ by positivity)

private def witnessDiagram : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

private lemma witnessDiagram_props :
    witnessDiagram.card = 2 ∧ witnessDiagram.rowLen 0 = 1 ∧ IsERestricted 2 witnessDiagram := by
  have hlen : diagLength witnessDiagram = 2 :=
    diagLength_ofRowLensFin_of_pos ![1, 1] _ (by decide)
  have h0 : witnessDiagram.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2)
  have h1 : witnessDiagram.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ (1 : Fin 2)
  have h2 : witnessDiagram.rowLen 2 = 0 :=
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl
  refine ⟨?_, h0, ?_⟩
  · rw [card_eq_sum_rowLen, hlen, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [h0, h1]
  · rw [isERestricted_iff_lt_diagLength, hlen]
    refine ⟨by decide, fun i hi ↦ ?_⟩
    interval_cases i <;> omega

/-- Non-vacuity witness at `a = 1, m = 2, x = 1 / 2 : ℝ` on genuine $(2, \mathbf{t})$-restricted
bipartitions: `etLambdaSet 1 2 2` is nonempty, the series converges to a strictly positive real
number, and it equals the Ariki--Mathas product. -/
theorem ariki_mathas_witness_one_two :
    (etLambdaSet 1 2 2).Nonempty ∧
    0 < (∑' n : ℕ, ((etLambdaSet 1 2 n).card : ℝ) * (1 / 2 : ℝ) ^ n) ∧
    (∑' n : ℕ, ((etLambdaSet 1 2 n).card : ℝ) * (1 / 2 : ℝ) ^ n) =
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2) ^ 4) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 2) ((1 / 2) ^ 4) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 4) ((1 / 2) ^ 4) /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2) ((1 / 2) ^ 2)) := by
  obtain ⟨hd1_card, h0, hd1_erest⟩ := witnessDiagram_props
  let lam : MultiPartition 2 := fun i ↦ if i = 0 then ⊥ else witnessDiagram
  have hmem : lam ∈ etLambdaSet 1 2 2 := by
    rw [mem_etLambdaSet, isETRestricted_iff]
    refine ⟨by simp [MultiPartition.size_def, Fin.sum_univ_two, lam, hd1_card],
      fun s ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases s
      · change IsERestricted 2 (if (0 : Fin 2) = 0 then ⊥ else witnessDiagram)
        simp only [↓reduceIte]
        exact isERestricted_bot.mpr (by decide)
      · change IsERestricted 2 (if (1 : Fin 2) = 0 then ⊥ else witnessDiagram)
        simp only [one_ne_zero, ↓reduceIte]
        exact hd1_erest
    · have hi0 : i = 0 := Fin.ext (by dsimp; have := i.2; omega)
      subst hi0
      simp [lam, h0]
  refine ⟨⟨lam, hmem⟩, tsum_etLambdaSet_half_pos (by decide) (by decide), ?_⟩
  simpa using ariki_mathas_etLambdaSet_qPochhammerInf (𝕜 := ℝ) (a := 1) (m := 2)
    (by decide) (by decide) (x := (1 / 2 : ℝ)) (by norm_num)

/-- Non-vacuity witness at `a = 1, m = 3, x = 1 / 2 : ℝ` on genuine $(2, \mathbf{t})$-restricted
$3$-multipartitions: `etLambdaSet 1 3 2` is nonempty, the series converges to a strictly positive
real number, and it equals the Ariki--Mathas product. -/
theorem ariki_mathas_witness_one_three :
    (etLambdaSet 1 3 2).Nonempty ∧
    0 < (∑' n : ℕ, ((etLambdaSet 1 3 n).card : ℝ) * (1 / 2 : ℝ) ^ n) ∧
    (∑' n : ℕ, ((etLambdaSet 1 3 n).card : ℝ) * (1 / 2 : ℝ) ^ n) =
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 3) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 5) ((1 / 2) ^ 5) /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2) ((1 / 2) ^ 2)) := by
  obtain ⟨hd1_card, h0, hd1_erest⟩ := witnessDiagram_props
  let lam : MultiPartition 3 := fun i ↦ if i.1 = 2 then witnessDiagram else ⊥
  have hmem : lam ∈ etLambdaSet 1 3 2 := by
    rw [mem_etLambdaSet, isETRestricted_iff]
    refine ⟨by simp [MultiPartition.size_def, Fin.sum_univ_three, lam, hd1_card],
      fun s ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases s
      · change IsERestricted 2 (if (0 : Fin 3).1 = 2 then witnessDiagram else ⊥)
        simp only [Fin.val_zero, OfNat.zero_ne_ofNat, ↓reduceIte]
        exact isERestricted_bot.mpr (by decide)
      · change IsERestricted 2 (if (1 : Fin 3).1 = 2 then witnessDiagram else ⊥)
        simp only [Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte]
        exact isERestricted_bot.mpr (by decide)
      · change IsERestricted 2 (if (2 : Fin 3).1 = 2 then witnessDiagram else ⊥)
        simp only [show (2 : Fin 3).1 = 2 from rfl, ↓reduceIte]
        exact hd1_erest
    · fin_cases i
      · simp [lam]
      · simp [lam, h0]
      · dsimp at hi; omega
  refine ⟨⟨lam, hmem⟩, tsum_etLambdaSet_half_pos (by decide) (by decide), ?_⟩
  simpa using ariki_mathas_etLambdaSet_qPochhammerInf (𝕜 := ℝ) (a := 1) (m := 3)
    (by decide) (by decide) (x := (1 / 2 : ℝ)) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2209_07713
