module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang,
   Yutong Xia, "A note on additive complements of the squares", arXiv:2211.16810 (v1),
   https://arxiv.org/abs/2211.16810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16810.RepresentationLowerBound

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2211_16810.QuarterCircleSum

/-!
# Ben Green's Problem on Additive Complements of Squares

This module formalizes Section 3 and the main `limsup` bounds on Ben Green's problem from
Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang, and Yutong Xia, *A note on additive complements of
squares* (`arXiv:2211.16810v1`), quantifying how far any additive complement `W = {w_n}_{n=1}^∞` of
`Set.positiveSquares` must deviate from the ideal quadratic growth `(π ^ 2 / 16) * n ^ 2`:

1. **Parametric reduction from representation excess to `limsup` deviation
   (`Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_of_eventually_sum_sub_ge`)**: for any
   infinite subset `W ⊆ ℕ` whose cumulative representation excess
   `(∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N` is eventually bounded below by
   `c * √N - C₀`, completing the square on `w_n`, inverting via `Set.realCount`, and summing over
   square integers `N = M ^ 2` against the quarter-circle Euler–Maclaurin upper bound yields
   `((π / 4 + c * π ^ 2 / 8 : ℝ) : EReal) ≤ limsup_{n → ∞} (((π ^ 2 / 16) * n ^ 2 - w_n) / n)`.
2. **Main `π / 4 + 0.193 * π ^ 2 / 8` lower bound in canonical enumerations
   (`Papers.arxiv_2211_16810.le_limsup_green_ratio_nth`,
   `Papers.arxiv_2211_16810.limsup_green_ratio_nth_succ_eq`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_succ`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_seq`,
   `Papers.arxiv_2211_16810.le_limsup_green_ratio_pnat`)**: combines the `0.193 * √N`
   representation-excess theorem with the parametric reduction in `1`-indexed
   `Nat.nth (· ∈ W) (n - 1)` form, shifted `(n + 1)` division-by-zero-free `Nat.nth (· ∈ W) n`
   form, strictly monotone sequence `w : ℕ → ℕ` form on `Set.Ici 1`, and `ℕ+`-indexed strictly
   monotone sequence `w : ℕ+ → ℕ` form.
3. **Ding's `π / 4` bound, numerical separation, and Chen–Fang's divergence conjecture
   (`Papers.arxiv_2211_16810.pi_div_four_le_limsup_green_ratio_nth`,
   `Papers.arxiv_2211_16810.pi_div_four_lt_and_lt_green_const`,
   `Papers.arxiv_2211_16810.lt_limsup_green_ratio_nth`,
   `Papers.arxiv_2211_16810.limsup_chen_fang_ratio_eq_top`)**: recovers Ding's `π / 4` lower
   bound, proves the strict numerical separation
   `0.7853 < π / 4 < 0.7854 < 1.0235 < π / 4 + 0.193 * π ^ 2 / 8`, deduces strict inequality
   `1.0235 < limsup`, and establishes
   `limsup (((π ^ 2 / 16) * n ^ 2 - w_n) / (n ^ (1 / 2) * log n)) = ⊤`.
4. **Joint intended-domain non-vacuity on `Set.dyadicSquareComplement`
   (`Papers.arxiv_2211_16810.sq_div_le_nth_dyadicSquareComplement`,
   `Papers.arxiv_2211_16810.dyadicSquareComplement_joint_main_theorems`)**: verifies quadratic
   element growth `n ^ 2 / 625 ≤ w_n` (`n ≥ 2`) together with the additive-complement property,
   strict monotonicity of `n ↦ Nat.nth (· ∈ dyadicSquareComplement) (n - 1)` on `Set.Ici 1`,
   `25 * √N` counting sparsity, `0.193 * √N` representation excess, and the
   `π / 4 + 0.193 * π ^ 2 / 8` `limsup` lower bound on `Set.dyadicSquareComplement`.

## Main declarations

- `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_of_eventually_sum_sub_ge`: parametric `EReal`
  `limsup` lower bound `π / 4 + c * π ^ 2 / 8` from eventual `c * √N - C₀` representation excess.
- `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth`: `π / 4 + 0.193 * π ^ 2 / 8` `limsup` lower
  bound in `1`-indexed `Nat.nth (· ∈ W) (n - 1)` form.
- `Papers.arxiv_2211_16810.limsup_green_ratio_nth_succ_eq`: shift invariance equating the
  `(n + 1)`-indexed and `n`-indexed `EReal` `limsup` ratios.
- `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_succ`: `π / 4 + 0.193 * π ^ 2 / 8` `limsup`
  lower bound in division-by-zero-free `Nat.nth (· ∈ W) n` form.
- `Papers.arxiv_2211_16810.le_limsup_green_ratio_seq`: `π / 4 + 0.193 * π ^ 2 / 8` `limsup` lower
  bound for any strictly monotone sequence `w` on `Set.Ici 1` whose image complements
  `Set.positiveSquares`.
- `Papers.arxiv_2211_16810.le_limsup_green_ratio_pnat`: `π / 4 + 0.193 * π ^ 2 / 8` `limsup`
  lower bound for any strictly monotone sequence `w : ℕ+ → ℕ` whose range complements
  `Set.positiveSquares`.
- `Papers.arxiv_2211_16810.pi_div_four_le_limsup_green_ratio_nth`: Ding's `π / 4` `limsup` lower
  bound.
- `Papers.arxiv_2211_16810.pi_div_four_lt_and_lt_green_const`: strict numerical bounds comparing
  `π / 4` and `π / 4 + 0.193 * π ^ 2 / 8` across `0.7853`, `0.7854`, and `1.0235`.
- `Papers.arxiv_2211_16810.lt_limsup_green_ratio_nth`: strict `1.0235` `limsup` lower bound for
  additive complements of `Set.positiveSquares`.
- `Papers.arxiv_2211_16810.limsup_chen_fang_ratio_eq_top`: divergence to `⊤` of the Chen–Fang
  normalized ratio `((π ^ 2 / 16) * n ^ 2 - w_n) / (n ^ (1 / 2) * log n)`.
- `Papers.arxiv_2211_16810.sq_div_le_nth_dyadicSquareComplement`: quadratic lower bound
  `n ^ 2 / 625 ≤ w_n` on `Set.dyadicSquareComplement` for `2 ≤ n`.
- `Papers.arxiv_2211_16810.dyadicSquareComplement_joint_main_theorems`: joint intended-domain
  non-vacuity package on `Set.dyadicSquareComplement`.

## Source correspondence

Corresponds to Section 1 (line 184, , , ,
and Remark 1.2) and Section 3
of `main.tex`:

- Section 1, line 184 (Chen–Fang `∞` conjecture):
  `Papers.arxiv_2211_16810.limsup_chen_fang_ratio_eq_top`
- : `Papers.arxiv_2211_16810.pi_div_four_le_limsup_green_ratio_nth`
- Section 1, lines 189–191 & Section 3: `le_limsup_green_ratio_nth_of_eventually_sum_sub_ge`
- , : `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth`,
  `Papers.arxiv_2211_16810.limsup_green_ratio_nth_succ_eq`,
  `Papers.arxiv_2211_16810.le_limsup_green_ratio_nth_succ`,
  `Papers.arxiv_2211_16810.le_limsup_green_ratio_seq`,
  `Papers.arxiv_2211_16810.le_limsup_green_ratio_pnat`
- Remark 1.2 (lines 209–211): `Papers.arxiv_2211_16810.pi_div_four_lt_and_lt_green_const`,
  `Papers.arxiv_2211_16810.lt_limsup_green_ratio_nth`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16810

open Set

/-! ### 1. Parametric reduction from square-root excess to Green's `limsup` bound -/

section ParametricGreenBound

private lemma exists_pos_eventually_le_of_limsup_lt {u : ℕ → ℝ} {γ : ℝ}
    (hlt : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop < (γ : EReal)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in Filter.atTop, u n ≤ γ - σ := by
  cases hlim : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop using EReal.rec with
  | bot =>
    refine ⟨1, zero_lt_one, ?_⟩
    have hlt' : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop < ((γ - 1 : ℝ) : EReal) := by
      rw [hlim]
      exact EReal.bot_lt_coe (γ - 1)
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt'] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le
  | top =>
    rw [hlim] at hlt
    exact (not_top_lt hlt).elim
  | coe β =>
    have hβ : β < γ := EReal.coe_lt_coe_iff.mp (hlim ▸ hlt)
    refine ⟨(γ - β) / 2, by linarith, ?_⟩
    have hlt' : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop <
        ((γ - (γ - β) / 2 : ℝ) : EReal) := by
      rw [hlim, EReal.coe_lt_coe_iff]
      linarith
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt'] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le

private lemma exists_nth_ge_sq_of_eventually_ratio_le {W : Set ℕ} {γ σ : ℝ} (hσ : 0 < σ)
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) / (n : ℝ) ≤ γ - σ) :
    ∃ n₂ : ℕ, 1 ≤ n₂ ∧ ∀ {n : ℕ}, n₂ < n →
      0 ≤ (n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2 ∧
      (Real.pi ^ 2 / 16) * ((n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2) ^ 2 ≤
        (Nat.nth (· ∈ W) (n - 1) : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  set B := max (8 * |γ| / Real.pi ^ 2) (2 * ((2 * γ - σ) ^ 2 / Real.pi ^ 2) / σ)
  let n₂ : ℕ := max (max n₁ 1) (⌈B⌉₊ + 1)
  refine ⟨n₂, (le_max_right n₁ 1).trans (le_max_left _ _), fun {n} hn ↦ ?_⟩
  have hn_n₁ : n₁ ≤ n := (((le_max_left n₁ 1).trans (le_max_left _ _)).trans hn.le)
  have hn_pos_nat : 1 ≤ n := (((le_max_right n₁ 1).trans (le_max_left _ _)).trans hn.le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hB_le : B ≤ (n : ℝ) := by
    have hceil : ⌈B⌉₊ + 1 ≤ n := ((le_max_right _ _).trans hn.le)
    exact (Nat.le_ceil B).trans (by exact_mod_cast (Nat.le_succ ⌈B⌉₊).trans hceil)
  have hγ_le : 8 * γ / Real.pi ^ 2 ≤ (n : ℝ) := by
    have habs : 8 * γ / Real.pi ^ 2 ≤ 8 * |γ| / Real.pi ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self γ]) hpi2_pos.le
    exact habs.trans ((le_max_left _ _).trans hB_le)
  have hnonneg : 0 ≤ (n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2 := by
    have hσ_term : 0 < 4 * σ / Real.pi ^ 2 := by positivity
    linarith
  have hquad_ge : (2 * γ - σ) ^ 2 / Real.pi ^ 2 ≤ (σ / 2) * (n : ℝ) := by
    have hdiv : 2 * ((2 * γ - σ) ^ 2 / Real.pi ^ 2) / σ ≤ (n : ℝ) :=
      (le_max_right _ _).trans hB_le
    rw [div_le_iff₀ hσ] at hdiv
    linarith
  have hrat := hn₁ n hn_n₁
  rw [div_le_iff₀ hn_pos] at hrat
  have hnth_ge : (Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (γ - σ) * (n : ℝ) ≤
      (Nat.nth (· ∈ W) (n - 1) : ℝ) := by linarith
  have hdiff : ((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (γ - σ) * (n : ℝ)) -
      (Real.pi ^ 2 / 16) * ((n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2) ^ 2 =
      (σ / 2) * (n : ℝ) - (2 * γ - σ) ^ 2 / Real.pi ^ 2 := by
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
    ring
  exact ⟨hnonneg, by linarith⟩

private lemma realCount_le_of_nth_ge_sq {W : Set ℕ} (hW_inf : W.Infinite) {γ σ : ℝ} {n₂ : ℕ}
    (hsq : ∀ {n : ℕ}, n₂ < n →
      0 ≤ (n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2 ∧
      (Real.pi ^ 2 / 16) * ((n : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2) ^ 2 ≤
        (Nat.nth (· ∈ W) (n - 1) : ℝ))
    {x : ℝ} (hx : (Nat.nth (· ∈ W) n₂ : ℝ) ≤ x) :
    (W.realCount x : ℝ) ≤
      (4 / Real.pi) * Real.sqrt x + 8 * γ / Real.pi ^ 2 - 4 * σ / Real.pi ^ 2 := by
  set ℓ := W.realCount x
  have hℓ_gt : n₂ < ℓ := by
    have hcnt : W.realCount (Nat.nth (· ∈ W) n₂ : ℝ) = n₂ + 1 := by
      rw [W.realCount_natCast, natCount_nth_of_infinite hW_inf n₂]
    have hmono : W.realCount (Nat.nth (· ∈ W) n₂ : ℝ) ≤ ℓ := W.realCount_mono hx
    omega
  have hℓ_one : 1 ≤ ℓ := by omega
  have hnth_le_x : (Nat.nth (· ∈ W) (ℓ - 1) : ℝ) ≤ x :=
    nth_sub_one_le_of_realCount_eq hW_inf hℓ_one rfl
  obtain ⟨hnonneg, hsq_le⟩ := hsq hℓ_gt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set A := (Real.pi / 4) * ((ℓ : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2)
  have hA_nonneg : 0 ≤ A := mul_nonneg (by positivity) hnonneg
  have hA_sq : A ^ 2 ≤ x := by
    have heq : A ^ 2 =
        (Real.pi ^ 2 / 16) * ((ℓ : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2) ^ 2 := by
      dsimp only [A]
      ring
    exact (heq ▸ hsq_le).trans hnth_le_x
  have hA_le_sqrt : A ≤ Real.sqrt x := by
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nonneg).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hA_sq
  have hmul : (4 / Real.pi) * A ≤ (4 / Real.pi) * Real.sqrt x :=
    mul_le_mul_of_nonneg_left hA_le_sqrt (by positivity)
  have hcancel : (4 / Real.pi) * A = (ℓ : ℝ) - 8 * γ / Real.pi ^ 2 + 4 * σ / Real.pi ^ 2 := by
    dsimp only [A]
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
  linarith

private lemma sum_sumRepCount_sq_sub_le_of_realCount_le {W : Set ℕ} {c σ x₀ : ℝ}
    (hrc : ∀ {x : ℝ}, x₀ ≤ x →
      (W.realCount x : ℝ) ≤
        (4 / Real.pi) * Real.sqrt x + (2 / Real.pi + c) - 4 * σ / Real.pi ^ 2)
    {M : ℕ} (hM1 : 1 ≤ M) (hx₀ : x₀ ≤ 2 * (M : ℝ) - 1) :
    (∑ n ∈ Finset.Icc 1 (M ^ 2), (sumRepCount positiveSquares W n : ℝ)) - ((M ^ 2 : ℕ) : ℝ) ≤
      c * (M : ℝ) - (4 * σ / Real.pi ^ 2) * (M : ℝ) +
        (1 - (2 / Real.pi + c - 4 * σ / Real.pi ^ 2)) := by
  have hsqrt_M2 : Nat.sqrt (M ^ 2) = M := by
    simpa only [sq] using Nat.sqrt_eq M
  have hsum_eq : ∑ n ∈ Finset.Icc 1 (M ^ 2), (sumRepCount positiveSquares W n : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, (W.natCount (M ^ 2 - m ^ 2) : ℝ) := by
    rw [← Nat.cast_sum, sum_Icc_sumRepCount_positiveSquares_eq_sum_natCount, hsqrt_M2,
      Nat.cast_sum]
  have hsplit : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot_mem : M ∉ Finset.Ico 1 M := by simp
  rw [hsum_eq, hsplit, Finset.sum_insert hnot_mem, Nat.sub_self]
  have h0_le : (W.natCount 0 : ℝ) ≤ 1 := by
    exact_mod_cast W.natCount_le_add_one 0
  have hterm_le : ∀ m ∈ Finset.Ico 1 M,
      (W.natCount (M ^ 2 - m ^ 2) : ℝ) ≤
        (4 / Real.pi) * Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2) +
          ((2 / Real.pi + c) - 4 * σ / Real.pi ^ 2) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_le : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm.2.le 2
    have hcast_diff : ((M ^ 2 - m ^ 2 : ℕ) : ℝ) = (M : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      rw [Nat.cast_sub hm_le, Nat.cast_pow, Nat.cast_pow]
    have hm_succ : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm.2
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hge_x₀ : x₀ ≤ ((M ^ 2 - m ^ 2 : ℕ) : ℝ) := by
      rw [hcast_diff]
      nlinarith
    have hbound := hrc hge_x₀
    rw [W.realCount_natCast] at hbound
    have hsqrt_cast : Real.sqrt ((M ^ 2 - m ^ 2 : ℕ) : ℝ) =
        Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      rw [hcast_diff]
    rw [hsqrt_cast] at hbound
    linarith
  have hIco_sum : ∑ m ∈ Finset.Ico 1 M, (W.natCount (M ^ 2 - m ^ 2) : ℝ) ≤
      (4 / Real.pi) * (∑ m ∈ Finset.Ico 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) +
        ((M : ℝ) - 1) * ((2 / Real.pi + c) - 4 * σ / Real.pi ^ 2) := by
    calc ∑ m ∈ Finset.Ico 1 M, (W.natCount (M ^ 2 - m ^ 2) : ℝ)
        ≤ ∑ m ∈ Finset.Ico 1 M, ((4 / Real.pi) * Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2) +
            ((2 / Real.pi + c) - 4 * σ / Real.pi ^ 2)) := Finset.sum_le_sum hterm_le
      _ = (4 / Real.pi) * (∑ m ∈ Finset.Ico 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) +
            ((Finset.Ico 1 M).card : ℝ) * ((2 / Real.pi + c) - 4 * σ / Real.pi ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = (4 / Real.pi) * (∑ m ∈ Finset.Ico 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) +
            ((M : ℝ) - 1) * ((2 / Real.pi + c) - 4 * σ / Real.pi ^ 2) := by
          rw [Nat.card_Ico, Nat.cast_sub hM1, Nat.cast_one]
  have hsqrt_Ico_eq : ∑ m ∈ Finset.Ico 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2) =
      ∑ m ∈ Finset.Icc 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    rw [hsplit, Finset.sum_insert hnot_mem, sub_self, Real.sqrt_zero, zero_add]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hqc_mul : (4 / Real.pi) * (∑ m ∈ Finset.Icc 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) ≤
      (M : ℝ) ^ 2 - (2 / Real.pi) * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (sum_Icc_sqrt_sq_sub_sq_le M)
      (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
    have hrhs : (4 / Real.pi) * (Real.pi / 4 * (M : ℝ) ^ 2 - (M : ℝ) / 2) =
        (M : ℝ) ^ 2 - (2 / Real.pi) * (M : ℝ) := by
      have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
      field_simp
      ring
    exact hmul.trans_eq hrhs
  have hM2_cast : ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) ^ 2 := Nat.cast_pow M 2
  rw [hsqrt_Ico_eq] at hIco_sum
  rw [hM2_cast]
  linarith

/-- For any infinite subset `W ⊆ ℕ` whose cumulative sum-representation count with
`Set.positiveSquares` satisfies
`c * √N - C₀ ≤ (∑ n ∈ Finset.Icc 1 N, sumRepCount positiveSquares W n) - N`
for all sufficiently large `N : ℕ`, the `EReal` limit superior of
`((π ^ 2 / 16) * n ^ 2 - Nat.nth (· ∈ W) (n - 1)) / n` as `n → ∞` is at least
`π / 4 + c * π ^ 2 / 8`. -/
theorem le_limsup_green_ratio_nth_of_eventually_sum_sub_ge {W : Set ℕ} (hW_inf : W.Infinite)
    {c C₀ : ℝ}
    (hexcess : ∀ᶠ N : ℕ in Filter.atTop,
      c * Real.sqrt (N : ℝ) - C₀ ≤
        (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares W n : ℝ)) - (N : ℝ)) :
    ((Real.pi / 4 + c * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
            (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  set γ := Real.pi / 4 + c * Real.pi ^ 2 / 8
  by_contra hnot
  push Not at hnot
  obtain ⟨σ, hσ_pos, hev_ratio⟩ := exists_pos_eventually_le_of_limsup_lt hnot
  obtain ⟨n₂, _, hnth_sq⟩ := exists_nth_ge_sq_of_eventually_ratio_le hσ_pos hev_ratio
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hγ_coeff : 8 * γ / Real.pi ^ 2 = 2 / Real.pi + c := by
    dsimp only [γ]
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
    ring
  set x₀ := (Nat.nth (· ∈ W) n₂ : ℝ)
  have hrc : ∀ {x : ℝ}, x₀ ≤ x →
      (W.realCount x : ℝ) ≤
        (4 / Real.pi) * Real.sqrt x + (2 / Real.pi + c) - 4 * σ / Real.pi ^ 2 := by
    intro x hx
    have hb := realCount_le_of_nth_ge_sq hW_inf hnth_sq hx
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hexcess
  set K_const := 1 - (2 / Real.pi + c - 4 * σ / Real.pi ^ 2)
  set α := 4 * σ / Real.pi ^ 2
  have hα_pos : 0 < α := by positivity
  set M_real := max 0 ((K_const + C₀) / α)
  let M : ℕ := max (max (Nat.nth (· ∈ W) n₂ + 1) (max N₀ 1)) (⌈M_real⌉₊ + 1)
  have hM1 : 1 ≤ M :=
    ((le_max_right N₀ 1).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_N₀ : N₀ ≤ M :=
    ((le_max_left N₀ 1).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_nth : Nat.nth (· ∈ W) n₂ + 1 ≤ M :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hx₀_le : x₀ ≤ 2 * (M : ℝ) - 1 := by
    have hcast : (Nat.nth (· ∈ W) n₂ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM_nth
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    dsimp only [x₀]
    linarith
  have hM2_ge_N₀ : N₀ ≤ M ^ 2 := by
    have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
    exact hM_N₀.trans hM_le_M2
  have hlow := hN₀ (M ^ 2) hM2_ge_N₀
  have hsqrt_M2 : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)]
  rw [hsqrt_M2] at hlow
  have hhigh := sum_sumRepCount_sq_sub_le_of_realCount_le hrc hM1 hx₀_le
  have hαM_le : α * (M : ℝ) ≤ K_const + C₀ := by
    dsimp only [α, K_const]
    linarith
  have hM_gt_bound : (K_const + C₀) / α < (M : ℝ) := by
    have hceil : ⌈M_real⌉₊ + 1 ≤ M := le_max_right _ _
    have hlt_real : M_real < (M : ℝ) :=
      (Nat.le_ceil M_real).trans_lt (by exact_mod_cast (Nat.lt_succ_self ⌈M_real⌉₊).trans_le hceil)
    exact (le_max_right 0 _).trans_lt hlt_real
  rw [div_lt_iff₀ hα_pos, mul_comm] at hM_gt_bound
  linarith

end ParametricGreenBound

/-! ### 2. Main `π / 4 + 0.193 * π ^ 2 / 8` lower bound in canonical enumerations -/

section GreenProblemMain

/-- For any additive complement `W ⊆ ℕ` of `Set.positiveSquares`, the `EReal` limit superior of
`((π ^ 2 / 16) * n ^ 2 - Nat.nth (· ∈ W) (n - 1)) / n` as `n → ∞` is at least
`π / 4 + 0.193 * π ^ 2 / 8`. -/
theorem le_limsup_green_ratio_nth {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
            (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  refine le_limsup_green_ratio_nth_of_eventually_sum_sub_ge
    hW.infinite_of_positiveSquares_left (C₀ := 0) ?_
  filter_upwards [eventually_sum_sumRepCount_sub_ge hW] with N hN
  linarith

/-- Shift invariance identifying the `(n + 1)`-indexed `Nat.nth (· ∈ W) n` `EReal` limit superior
with the `1`-indexed `Nat.nth (· ∈ W) (n - 1)` `EReal` limit superior for any subset `W ⊆ ℕ`. -/
theorem limsup_green_ratio_nth_succ_eq (W : Set ℕ) :
    Filter.limsup
      (fun n : ℕ ↦
        ((((Real.pi ^ 2 / 16) * ((n + 1 : ℕ) : ℝ) ^ 2 - (Nat.nth (· ∈ W) n : ℝ)) /
          ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
      Filter.atTop =
    Filter.limsup
      (fun n : ℕ ↦
        ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
          (n : ℝ) : ℝ) : EReal))
      Filter.atTop := by
  let f : ℕ → EReal := fun n ↦
    ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
      (n : ℝ) : ℝ) : EReal)
  exact Filter.limsup_nat_add f 1

/-- Division-by-zero-free `(n + 1)`-shifted form of the `π / 4 + 0.193 * π ^ 2 / 8` `EReal` limit
superior lower bound for any additive complement `W ⊆ ℕ` of `Set.positiveSquares`. -/
theorem le_limsup_green_ratio_nth_succ {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * ((n + 1 : ℕ) : ℝ) ^ 2 - (Nat.nth (· ∈ W) n : ℝ)) /
            ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  rw [limsup_green_ratio_nth_succ_eq]
  exact le_limsup_green_ratio_nth hW

private lemma nth_image_Ici_one_eq {w : ℕ → ℕ} (hw_mono : StrictMonoOn w (Set.Ici 1)) (k : ℕ) :
    Nat.nth (· ∈ w '' Set.Ici 1) k = w (k + 1) := by
  let g : ℕ → ℕ := fun m ↦ w (m + 1)
  have hg_mono : StrictMono g := fun a b hab ↦
    hw_mono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (Nat.add_lt_add_right hab 1)
  have hrange : Set.range g = w '' Set.Ici 1 := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici, g]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega, hm⟩,
      fun ⟨m, hm1, hm⟩ ↦ ⟨m - 1, by rwa [Nat.sub_add_cancel hm1]⟩⟩
  have hinf : (Set.ofPred (· ∈ w '' Set.Ici 1)).Infinite := by
    change (w '' Set.Ici 1).Infinite
    rw [← hrange]
    exact Set.infinite_range_of_injective hg_mono.injective
  have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ w '' Set.Ici 1)) (n := k) hg_mono
    (fun m hm ↦ hrange.symm ▸ hm) (fun hfi ↦ (hinf hfi).elim)
  have hpred_true : (fun i : ℕ ↦ g i ∈ w '' Set.Ici 1) = fun _ ↦ True := by
    ext i
    simp only [iff_true]
    rw [← hrange]
    exact Set.mem_range_self i
  rw [hpred_true, Nat.nth_true] at hcomp
  exact hcomp.symm

/-- Sequence-enumeration form of Green's lower bound: for any sequence `w : ℕ → ℕ` strictly
increasing on `Set.Ici 1` whose positive-index image `w '' Set.Ici 1` is an additive complement of
`Set.positiveSquares`, the `EReal` limit superior of `((π ^ 2 / 16) * n ^ 2 - w n) / n` as
`n → ∞` is at least `π / 4 + 0.193 * π ^ 2 / 8`. -/
theorem le_limsup_green_ratio_seq {w : ℕ → ℕ}
    (hw_mono : StrictMonoOn w (Set.Ici 1))
    (hW : (w '' Set.Ici 1).IsAdditiveComplement positiveSquares) :
    ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (w n : ℝ)) / (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  have hcongr : Filter.limsup
      (fun n : ℕ ↦
        ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ w '' Set.Ici 1) (n - 1) : ℝ)) /
          (n : ℝ) : ℝ) : EReal))
      Filter.atTop =
    Filter.limsup
      (fun n : ℕ ↦
        ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (w n : ℝ)) / (n : ℝ) : ℝ) : EReal))
      Filter.atTop := by
    refine Filter.limsup_congr ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hnth : Nat.nth (· ∈ w '' Set.Ici 1) (n - 1) = w n := by
      rw [nth_image_Ici_one_eq hw_mono (n - 1), Nat.sub_add_cancel hn]
    rw [hnth]
  rw [← hcongr]
  exact le_limsup_green_ratio_nth hW

/-- Positive-integer sequence form of Green's lower bound: for any strictly increasing sequence
`w : ℕ+ → ℕ` whose range `Set.range w` is an additive complement of `Set.positiveSquares`, the
`EReal` limit superior of `((π ^ 2 / 16) * n ^ 2 - w n) / n` as `n → ∞` is at least
`π / 4 + 0.193 * π ^ 2 / 8`. -/
theorem le_limsup_green_ratio_pnat {w : ℕ+ → ℕ} (hw_mono : StrictMono w)
    (hW : (Set.range w).IsAdditiveComplement positiveSquares) :
    ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ+ ↦
          ((((Real.pi ^ 2 / 16) * ((n : ℕ) : ℝ) ^ 2 - (w n : ℝ)) /
            ((n : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  let w' : ℕ → ℕ := fun n ↦ if hn : 0 < n then w ⟨n, hn⟩ else 0
  have hw'_eq : ∀ m : ℕ+, w' (m : ℕ) = w m := by
    intro m
    dsimp only [w']
    split_ifs with hm
    · rfl
    · exact (hm m.pos).elim
  have hw'_mono : StrictMonoOn w' (Set.Ici 1) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (Set.mem_Ici.mp ha)
    have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (Set.mem_Ici.mp hb)
    have hwa : w' a = w ⟨a, ha_pos⟩ := hw'_eq ⟨a, ha_pos⟩
    have hwb : w' b = w ⟨b, hb_pos⟩ := hw'_eq ⟨b, hb_pos⟩
    rw [hwa, hwb]
    exact hw_mono hab
  have himg : w' '' Set.Ici 1 = Set.range w := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
      exact ⟨⟨n, hn_pos⟩, (hw'_eq ⟨n, hn_pos⟩).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(m : ℕ), m.pos, hw'_eq m⟩
  have hW' : (w' '' Set.Ici 1).IsAdditiveComplement positiveSquares := by
    rw [himg]
    exact hW
  have hmap : Filter.map (fun n : ℕ+ ↦ (n : ℕ)) Filter.atTop = Filter.atTop := by
    refine le_antisymm (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_) fun s hs ↦ ?_
    · exact ⟨⟨max b 1, by omega⟩, fun a ha ↦ (le_max_left b 1).trans ha⟩
    · rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
      obtain ⟨a, ha⟩ := hs
      rw [Filter.mem_atTop_sets]
      refine ⟨(a : ℕ), fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le a.pos hn
      exact ha ⟨n, hn_pos⟩ hn
  let g : ℕ → EReal := fun n ↦
    ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (w' n : ℝ)) / (n : ℝ) : ℝ) : EReal)
  have hcongr :
      Filter.limsup
        (fun n : ℕ+ ↦
          ((((Real.pi ^ 2 / 16) * ((n : ℕ) : ℝ) ^ 2 - (w n : ℝ)) /
            ((n : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop =
      Filter.limsup g Filter.atTop := by
    rw [← hmap, ← Filter.limsup_comp]
    refine Filter.limsup_congr (Filter.Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_apply, g, hw'_eq n]
  rw [hcongr]
  exact le_limsup_green_ratio_seq hw'_mono hW'

end GreenProblemMain

/-! ### 3. Ding's `π / 4` bound, numerical comparison, and Chen–Fang divergence -/

section Corollaries

/-- Ding's `π / 4` lower bound: for any additive complement `W ⊆ ℕ` of `Set.positiveSquares`, the
`EReal` limit superior of `((π ^ 2 / 16) * n ^ 2 - Nat.nth (· ∈ W) (n - 1)) / n` is at least
`π / 4`. -/
theorem pi_div_four_le_limsup_green_ratio_nth {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ((Real.pi / 4 : ℝ) : EReal) ≤
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
            (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  have hle : ((Real.pi / 4 : ℝ) : EReal) ≤
      ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hnonneg : 0 ≤ 0.193 * Real.pi ^ 2 / 8 := by positivity
    linarith
  exact hle.trans (le_limsup_green_ratio_nth hW)

/-- Numerical bounds comparing Ding's constant `π / 4 = 0.7853...` against the improved constant
`π / 4 + 0.193 * π ^ 2 / 8 = 1.0235...`. -/
theorem pi_div_four_lt_and_lt_green_const :
    (0.7853 : ℝ) < Real.pi / 4 ∧
      Real.pi / 4 < 0.7854 ∧
      ((Real.pi / 4 : ℝ) : EReal) < ((1.0235 : ℝ) : EReal) ∧
      (1.0235 : ℝ) < Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 := by
  have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [EReal.coe_lt_coe_iff]
    linarith
  · nlinarith

/-- Strict numerical lower bound `1.0235 < limsup_{n → ∞} (((π ^ 2 / 16) * n ^ 2 - w_n) / n)` in
`EReal` for any additive complement `W ⊆ ℕ` of `Set.positiveSquares`. -/
theorem lt_limsup_green_ratio_nth {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    ((1.0235 : ℝ) : EReal) <
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
            (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  have hlt : ((1.0235 : ℝ) : EReal) <
      ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr pi_div_four_lt_and_lt_green_const.2.2.2
  exact hlt.trans_le (le_limsup_green_ratio_nth hW)

/-- Resolution of Chen and Fang's divergence conjecture: for any additive complement `W ⊆ ℕ` of
`Set.positiveSquares`, the normalized `EReal` limit superior of
`((π ^ 2 / 16) * n ^ 2 - Nat.nth (· ∈ W) (n - 1)) / (n ^ (1 / 2) * log n)` as `n → ∞` equals
`⊤`. -/
theorem limsup_chen_fang_ratio_eq_top {W : Set ℕ}
    (hW : W.IsAdditiveComplement positiveSquares) :
    Filter.limsup
      (fun n : ℕ ↦
        ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
          ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
  set v : ℕ → EReal := fun n ↦
    ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
      ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) : ℝ) : EReal)
  have hhalf_lt : ((1 / 2 : ℝ) : EReal) <
      Filter.limsup
        (fun n : ℕ ↦
          ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
            (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
    have hlt_pi : ((1 / 2 : ℝ) : EReal) < ((Real.pi / 4 : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]
      linarith [Real.pi_gt_three]
    exact hlt_pi.trans_le (pi_div_four_le_limsup_green_ratio_nth hW)
  have hfreq_half : ∃ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < ((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
        (n : ℝ) := by
    refine (Filter.frequently_lt_of_lt_limsup (u := fun n : ℕ ↦
      ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
        (n : ℝ) : ℝ) : EReal)) (h := hhalf_lt)).mono fun n hn ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hn
  have hge_all : ∀ B : ℝ, (B : EReal) ≤ Filter.limsup v Filter.atTop := by
    intro B
    set M := max (8 * B) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℝ) < ((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)) /
          (n : ℝ) →
        (B : EReal) ≤ v n := by
      filter_upwards [Filter.Ici_mem_atTop (max 3 (⌈M ^ 4⌉₊ + 1))] with n hn hgt
      have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
      have hnM : ⌈M ^ 4⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
      set x := (n : ℝ)
      have hx3 : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn3
      have hx_pos : 0 < x := by linarith
      have hx_gt1 : 1 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      set t := x ^ (1 / 4 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
      have ht2 : t ^ 2 = x ^ (1 / 2 : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have ht4 : t ^ 4 = x := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hM_le_t : M ≤ t := by
        have hM4_le : M ^ 4 ≤ t ^ 4 := by
          rw [ht4]
          dsimp only [x]
          exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hnM)
        by_contra hlt
        push Not at hlt
        have hpow_lt : t ^ 4 < M ^ 4 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
        linarith
      have hB_le_t8 : B ≤ t / 8 := by
        have h8B : 8 * B ≤ t := (le_max_left _ _).trans hM_le_t
        linarith
      have hlog_le : Real.log x ≤ 4 * t := by
        have hlog_t : Real.log t = (1 / 4 : ℝ) * Real.log x := Real.log_rpow hx_pos (1 / 4 : ℝ)
        have ht_sub : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
        linarith
      set Δ := (Real.pi ^ 2 / 16) * x ^ 2 - (Nat.nth (· ∈ W) (n - 1) : ℝ)
      have hΔ_gt : (1 / 2 : ℝ) * x < Δ := by
        have hgt' : (1 / 2 : ℝ) < Δ / x := hgt
        rwa [lt_div_iff₀ hx_pos] at hgt'
      have hdenom_pos : 0 < t ^ 2 * Real.log x := mul_pos (sq_pos_of_pos ht_pos) hlog_pos
      have hdenom_le : t ^ 2 * Real.log x ≤ t ^ 2 * (4 * t) :=
        mul_le_mul_of_nonneg_left hlog_le (sq_nonneg t)
      have hfrac_ge : t / 8 ≤ Δ / (x ^ (1 / 2 : ℝ) * Real.log x) := by
        rw [← ht2]
        calc t / 8
            = ((1 / 2 : ℝ) * t ^ 4) / (t ^ 2 * (4 * t)) := by
              have ht_ne : t ≠ 0 := ht_pos.ne'
              field_simp
              ring
          _ ≤ ((1 / 2 : ℝ) * t ^ 4) / (t ^ 2 * Real.log x) :=
              div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
          _ ≤ Δ / (t ^ 2 * Real.log x) := by
              rw [ht4]
              exact div_le_div_of_nonneg_right hΔ_gt.le hdenom_pos.le
      dsimp only [v]
      rw [EReal.coe_le_coe_iff]
      exact hB_le_t8.trans hfrac_ge
    exact Filter.le_limsup_of_frequently_le ((hfreq_half.and_eventually hev).mono fun _ h ↦ h.2 h.1)
  cases hlim : Filter.limsup v Filter.atTop using EReal.rec with
  | bot =>
    have h0 := hge_all 0
    rw [hlim] at h0
    exact (EReal.coe_ne_bot 0 (le_bot_iff.mp h0)).elim
  | coe y =>
    have hy := hge_all (y + 1)
    rw [hlim, EReal.coe_le_coe_iff] at hy
    linarith
  | top => rfl

end Corollaries

/-! ### 4. Joint intended-domain non-vacuity on `Set.dyadicSquareComplement` -/

section DyadicNonVacuity

/-- Quadratic growth of the `1`-indexed enumeration of `Set.dyadicSquareComplement`: for every
`2 ≤ n`, `(n : ℝ) ^ 2 / 625 ≤ Nat.nth (· ∈ dyadicSquareComplement) (n - 1)`. -/
theorem sq_div_le_nth_dyadicSquareComplement {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 625 ≤ (Nat.nth (· ∈ dyadicSquareComplement) (n - 1) : ℝ) := by
  set w := Nat.nth (· ∈ dyadicSquareComplement) (n - 1)
  have hw_ge : n - 1 ≤ w := (Nat.nth_strictMono infinite_dyadicSquareComplement).id_le (n - 1)
  have hw1 : 1 ≤ w := by omega
  have hcnt : dyadicSquareComplement.natCount w = n := by
    have h := natCount_nth_of_infinite infinite_dyadicSquareComplement (n - 1)
    have hsub : n - 1 + 1 = n := by omega
    exact h.trans hsub
  have hub : (n : ℝ) ≤ 25 * Real.sqrt (w : ℝ) := by
    rw [← hcnt]
    exact natCount_dyadicSquareComplement_le hw1
  have hsq : (n : ℝ) ^ 2 ≤ (25 * Real.sqrt (w : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) hub 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg w)] at hsq
  linarith

/-- Joint intended-domain non-vacuity witness on the explicit sparse complement
`Set.dyadicSquareComplement`, simultaneously packaging its additive-complement property for
`Set.positiveSquares`, strict monotonicity of its `1`-indexed `Nat.nth` enumeration on `Set.Ici 1`,
its `25 * √N` counting sparsity bound, its eventual `0.193 * √N` representation-excess lower
bound, and its `π / 4 + 0.193 * π ^ 2 / 8` Green `limsup` lower bound. -/
theorem dyadicSquareComplement_joint_main_theorems :
    dyadicSquareComplement.IsAdditiveComplement positiveSquares ∧
      StrictMonoOn (fun n : ℕ ↦ Nat.nth (· ∈ dyadicSquareComplement) (n - 1)) (Set.Ici 1) ∧
      (∀ {N : ℕ}, 1 ≤ N → (dyadicSquareComplement.natCount N : ℝ) ≤ 25 * Real.sqrt (N : ℝ)) ∧
      (∀ᶠ N : ℕ in Filter.atTop,
        0.193 * Real.sqrt (N : ℝ) ≤
          (∑ n ∈ Finset.Icc 1 N, (sumRepCount positiveSquares dyadicSquareComplement n : ℝ)) -
            (N : ℝ)) ∧
      ((Real.pi / 4 + 0.193 * Real.pi ^ 2 / 8 : ℝ) : EReal) ≤
        Filter.limsup
          (fun n : ℕ ↦
            ((((Real.pi ^ 2 / 16) * (n : ℝ) ^ 2 -
                (Nat.nth (· ∈ dyadicSquareComplement) (n - 1) : ℝ)) /
              (n : ℝ) : ℝ) : EReal))
          Filter.atTop := by
  refine ⟨isAdditiveComplement_dyadicSquareComplement, ?_,
    fun hN ↦ natCount_dyadicSquareComplement_le hN,
    eventually_sum_sumRepCount_sub_ge isAdditiveComplement_dyadicSquareComplement,
    le_limsup_green_ratio_nth isAdditiveComplement_dyadicSquareComplement⟩
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  exact Nat.nth_strictMono infinite_dyadicSquareComplement (by omega)

end DyadicNonVacuity

end Papers.arxiv_2211_16810
