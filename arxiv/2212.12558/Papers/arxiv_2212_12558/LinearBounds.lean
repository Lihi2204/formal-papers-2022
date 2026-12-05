module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Bancal, Pavel Sekatski, "Simple
   Buehler-optimal confidence intervals on the average success probability of independent
   Bernoulli trials", arXiv:2212.12558v1, https://arxiv.org/abs/2212.12558v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12558.InverseCdf

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Linear Upper Bounds and Explicit Confidence Estimators

This module formalizes Section 5 (excluding the universal boundary `\alpha^\dagger \ge 1/4`, which
is established in `Papers.«arxiv-2212.12558».AlphaDagQuarter`) of Bancal and Sekatski (2022,
`arXiv:2212.12558`):

- Lemma 5 (`\label{maxbinomial}`): the binomial-weight bound
  `\binom{N}{y} (y/N)^y ((N-y)/N)^{N-y} \le 1/2` for integers `0 < y < N`.
- Lemma 4 (`\label{linearBounds}`): the linear upper bounds `\label{eq:Qupper}` on `Q_n(c, p)`
  and `\label{eq:Tupper}` on `S_n(c, \alpha)`, together with exact equality at `c = n - 1`.
- Comparison of `f_{\bar q}` and `g_{\bar q}`, comparison `\hat q^g_\alpha \le \hat q^f_\alpha`,
  and exact equality `\hat q^g_\alpha(k, n) = \hat q^f_\alpha(k, n)` whenever `k \le 1` or
  `\alpha \le \alpha^*(k, n)`.

## Main declarations

- `Papers.«arxiv-2212.12558».choose_mul_pow_le_one_half`: Lemma 5 (`\label{maxbinomial}`).
- `Papers.«arxiv-2212.12558».qElem_le_linear`, `qMax_le_linear`, `qMax_top_eq_linear`,
  `sMax_le_linear`, and `sMax_top_eq_linear`: Lemma 4 (`\label{linearBounds}`,
  `\label{eq:Qupper}`, `\label{eq:Tupper}`).
- `Papers.«arxiv-2212.12558».fBound_le_gBound`, `gInv_le_fTilde`, `gTildeInv_le_fTilde`,
  `qHatG_le_qHatF`, `qHatG_eq_qHatF_of_le_one`, and `qHatG_eq_qHatF_of_le_alphaStar`: ordering
  and agreement between `\hat q^g` and `\hat q^f`.

## Source correspondence

From `main.tex` (`arXiv:2212.12558`, Section 5):
- `\label{maxbinomial}`: `choose_mul_pow_le_one_half`.
- `\label{linearBounds}`, `\label{eq:Qupper}`, `\label{eq:Tupper}`: `qMax_le_linear`,
  `sMax_le_linear`, `qMax_top_eq_linear`, `sMax_top_eq_linear`.
- Section 5 comparison (`\label{eq:defgg}`, `\label{eq:defgtilde}`, `\label{eq:qhatg}`):
  `fBound_le_gBound`, `gInv_le_fTilde`, `gTildeInv_le_fTilde`, `qHatG_le_qHatF`,
  `qHatG_eq_qHatF_of_le_one`, `qHatG_eq_qHatF_of_le_alphaStar`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ProbabilityTheory unitInterval

namespace Papers.arxiv_2212_12558

/-! ### Elementary proof of Lemma 5 (`\label{maxbinomial}`) -/

section MaxBinomial

private def hSeq (m : ℕ) : ℝ := (1 + 1 / (m : ℝ)) ^ m

private lemma hSeq_pos (m : ℕ) : 0 < hSeq m := by
  dsimp [hSeq]
  positivity

private lemma hSeq_step {m : ℕ} (hm : 1 ≤ m) : hSeq m ≤ hSeq (m + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hu_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hdiv_eq :
      (1 + 1 / ((m : ℝ) + 1)) / (1 + 1 / (m : ℝ)) = 1 - 1 / ((m : ℝ) + 1) ^ 2 := by
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  have hratio : hSeq (m + 1) / hSeq m =
      (1 + 1 / ((m : ℝ) + 1)) * (1 - 1 / ((m : ℝ) + 1) ^ 2) ^ m := by
    rw [hSeq, hSeq, Nat.cast_add, Nat.cast_one, pow_succ', mul_div_assoc, ← div_pow, hdiv_eq]
  have ha_ge : (-2 : ℝ) ≤ -1 / ((m : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      nlinarith
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith
  have hbern := one_add_mul_le_pow ha_ge m
  have hadd_eq : (1 : ℝ) + (-1 / ((m : ℝ) + 1) ^ 2) = 1 - 1 / ((m : ℝ) + 1) ^ 2 := by ring
  rw [hadd_eq] at hbern
  have hprod_ge :
      1 ≤ (1 + 1 / ((m : ℝ) + 1)) * (1 + (m : ℝ) * (-1 / ((m : ℝ) + 1) ^ 2)) := by
    have hdiff : (1 + 1 / ((m : ℝ) + 1)) * (1 + (m : ℝ) * (-1 / ((m : ℝ) + 1) ^ 2)) - 1 =
        1 / ((m : ℝ) + 1) ^ 3 := by
      field_simp [hm1_pos.ne']
      ring
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ 3 by positivity]
  have hv_pos : (0 : ℝ) ≤ 1 + 1 / ((m : ℝ) + 1) := by positivity
  have h1 : 1 ≤ hSeq (m + 1) / hSeq m := by
    rw [hratio]
    exact hprod_ge.trans (mul_le_mul_of_nonneg_left hbern hv_pos)
  exact (one_le_div (hSeq_pos m)).mp h1

private lemma hSeq_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : hSeq a ≤ hSeq b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih => exact ih.trans (hSeq_step (ha.trans hak))

private def binMaxTerm (N y : ℕ) : ℝ :=
  (N.choose y : ℝ) * ((y : ℝ) / N) ^ y * (((N - y : ℕ) : ℝ) / N) ^ (N - y)

private lemma binMaxTerm_symm {N y : ℕ} (hy : y ≤ N) :
    binMaxTerm N (N - y) = binMaxTerm N y := by
  dsimp [binMaxTerm]
  rw [Nat.choose_symm hy, Nat.sub_sub_self hy]
  ring

private lemma binMaxTerm_step_le {N y : ℕ} (hy : 1 ≤ y) (hymid : 2 * y + 1 ≤ N) :
    binMaxTerm N (y + 1) ≤ binMaxTerm N y := by
  have hyN : y < N := by omega
  have hny_pos : 0 < N - y - 1 := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hny1_pos : (0 : ℝ) < ((N - y - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hny_pos
  have hny_eq : N - y = (N - y - 1) + 1 := by omega
  have hny1_eq : N - (y + 1) = N - y - 1 := by omega
  have hcast_ny : ((N - y : ℕ) : ℝ) = ((N - y - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hny_eq
  have hchoose : (N.choose (y + 1) : ℝ) * ((y : ℝ) + 1) =
      (N.choose y : ℝ) * ((N - y : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N y
  have hh_y : hSeq y = ((y : ℝ) + 1) ^ y / (y : ℝ) ^ y := by
    rw [hSeq, show 1 + 1 / (y : ℝ) = ((y : ℝ) + 1) / (y : ℝ) by field_simp [hy_pos.ne'], div_pow]
  have hh_ny : hSeq (N - y - 1) =
      ((N - y : ℕ) : ℝ) ^ (N - y - 1) / ((N - y - 1 : ℕ) : ℝ) ^ (N - y - 1) := by
    rw [hSeq,
      show 1 + 1 / ((N - y - 1 : ℕ) : ℝ) = ((N - y : ℕ) : ℝ) / ((N - y - 1 : ℕ) : ℝ) by
        rw [hcast_ny]; field_simp [hny1_pos.ne'],
      div_pow]
  have hid : binMaxTerm N (y + 1) * hSeq (N - y - 1) = binMaxTerm N y * hSeq y := by
    rw [binMaxTerm, binMaxTerm, hny1_eq, hh_y, hh_ny, div_pow, div_pow, div_pow, div_pow,
      Nat.cast_add, Nat.cast_one]
    have hpow1 : (N : ℝ) ^ (y + 1) * (N : ℝ) ^ (N - y - 1) = (N : ℝ) ^ N := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (N : ℝ) ^ y * (N : ℝ) ^ (N - y) = (N : ℝ) ^ N := by
      rw [← pow_add]; congr 1; omega
    have hNy : ((N - y : ℕ) : ℝ) ^ (N - y) =
        ((N - y : ℕ) : ℝ) ^ (N - y - 1) * ((N - y : ℕ) : ℝ) := by
      rw [← pow_succ, ← hny_eq]
    have hy1 : ((y : ℝ) + 1) ^ (y + 1) = ((y : ℝ) + 1) ^ y * ((y : ℝ) + 1) := by
      rw [pow_succ]
    have h1 : (N.choose (y + 1) : ℝ) * (((y : ℝ) + 1) ^ (y + 1) / (N : ℝ) ^ (y + 1)) *
        (((N - y - 1 : ℕ) : ℝ) ^ (N - y - 1) / (N : ℝ) ^ (N - y - 1)) *
        (((N - y : ℕ) : ℝ) ^ (N - y - 1) / ((N - y - 1 : ℕ) : ℝ) ^ (N - y - 1)) =
        ((N.choose (y + 1) : ℝ) * ((y : ℝ) + 1)) * ((y : ℝ) + 1) ^ y *
          ((N - y : ℕ) : ℝ) ^ (N - y - 1) / ((N : ℝ) ^ (y + 1) * (N : ℝ) ^ (N - y - 1)) := by
      rw [hy1]
      field_simp [hN_pos.ne', hny1_pos.ne']
    have h2 : (N.choose y : ℝ) * ((y : ℝ) ^ y / (N : ℝ) ^ y) *
        (((N - y : ℕ) : ℝ) ^ (N - y) / (N : ℝ) ^ (N - y)) *
        (((y : ℝ) + 1) ^ y / (y : ℝ) ^ y) =
        ((N.choose y : ℝ) * ((N - y : ℕ) : ℝ)) * ((y : ℝ) + 1) ^ y *
          ((N - y : ℕ) : ℝ) ^ (N - y - 1) / ((N : ℝ) ^ y * (N : ℝ) ^ (N - y)) := by
      rw [hNy]
      field_simp [hN_pos.ne', hy_pos.ne']
    rw [h1, h2, hchoose, hpow1, hpow2]
  have hmono : hSeq y ≤ hSeq (N - y - 1) := hSeq_mono hy (by omega)
  have hnonneg : 0 ≤ binMaxTerm N y := by
    dsimp [binMaxTerm]
    positivity
  have hmul : binMaxTerm N (y + 1) * hSeq (N - y - 1) ≤ binMaxTerm N y * hSeq (N - y - 1) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left hmono hnonneg
  exact le_of_mul_le_mul_right hmul (hSeq_pos (N - y - 1))

private lemma binMaxTerm_one_le {N : ℕ} (hN : 2 ≤ N) : binMaxTerm N 1 ≤ 1 / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : (N - 1) + 1 = N)
  have hterm : binMaxTerm N 1 = 1 / hSeq (N - 1) := by
    rw [binMaxTerm, hSeq, Nat.choose_one_right, Nat.cast_one, pow_one,
      show 1 + 1 / ((N - 1 : ℕ) : ℝ) = (N : ℝ) / ((N - 1 : ℕ) : ℝ) by
        rw [← hcast]; field_simp [hNm1_pos.ne'],
      div_pow, div_pow]
    field_simp [hN_pos.ne', hNm1_pos.ne']
  have hmono : (2 : ℝ) ≤ hSeq (N - 1) := by
    have h2 : hSeq 1 = 2 := by norm_num [hSeq]
    rw [← h2]
    exact hSeq_mono le_rfl (by omega)
  rw [hterm]
  exact one_div_le_one_div_of_le (by norm_num) hmono

private lemma binMaxTerm_le_of_le_half {N y : ℕ} (hy : 1 ≤ y) (hyh : 2 * y ≤ N) :
    binMaxTerm N y ≤ 1 / 2 := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases eq_or_lt_of_le hy with h1 | hgt
    · have : y = 0 := by omega
      subst this
      exact binMaxTerm_one_le (by omega)
    · have hy1 : 1 ≤ y := by omega
      exact (binMaxTerm_step_le hy1 (by omega)).trans (ih hy1 (by omega))

end MaxBinomial

/-- Lemma 5 (`\label{maxbinomial}`): for all integers `0 < y < N`,
`\binom{N}{y} (y/N)^y ((N - y)/N)^{N - y} \le 1/2`. -/
theorem choose_mul_pow_le_one_half {N y : ℕ} (hy0 : 0 < y) (hyN : y < N) :
    (N.choose y : ℝ) * ((y : ℝ) / N) ^ y * (((N - y : ℕ) : ℝ) / N) ^ (N - y) ≤ 1 / 2 := by
  change binMaxTerm N y ≤ 1 / 2
  by_cases h : 2 * y ≤ N
  · exact binMaxTerm_le_of_le_half hy0 h
  · rw [← binMaxTerm_symm hyN.le]
    exact binMaxTerm_le_of_le_half (by omega) (by omega)

/-! ### Linear upper bounds on `Q_n` and `S_n` (Lemma 4, `\label{linearBounds}`) -/

section LinearBoundHelpers

private lemma one_sub_alphaDag_gt_one_half {n : ℕ} (hn : 1 ≤ n) {c : ℤ}
    (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 2) :
    1 / 2 < 1 - alphaDag ((n : ℤ) - c - 1) n := by
  let m : ℕ := (c + 1).toNat
  have hm_cast : (m : ℤ) = c + 1 := Int.toNat_of_nonneg (by omega)
  have hm_ge : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_mem : (m : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg m) hn_pos.le, (div_le_one hn_pos).mpr (by exact_mod_cast hmn.le)⟩
  let r : unitInterval := ⟨(m : ℝ) / n, hr_mem⟩
  have hbin := ProbabilityTheory.one_half_lt_binomial_real_Ici_of_eq_div hm_ge hmn (p := r) rfl
  have hcompl : (Ici m : Set ℕ) = (Iic (m - 1))ᶜ := by
    ext j
    simp only [mem_Ici, mem_compl_iff, mem_Iic]
    omega
  have hmeas : (binomial n r).real (Ici m) = 1 - (binomial n r).real (Iic (m - 1)) := by
    rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  have hcdf : (binomial n r).real (Iic (m - 1)) = alphaDag ((n : ℤ) - c - 1) n := by
    rw [binomial_real_Iic, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), alphaDag_def]
    have ha_eq : (n : ℝ) - ((m - 1 : ℕ) : ℝ) = (((n : ℤ) - c - 1 : ℤ) : ℝ) + 1 := by
      have hsub : ((m - 1 : ℕ) : ℝ) = (c : ℝ) := by
        have : (m - 1 : ℤ) = c := by omega
        exact_mod_cast this
      push_cast; rw [hsub]; ring
    have hb_eq : ((m - 1 : ℕ) : ℝ) + 1 = (n : ℝ) - (((n : ℤ) - c - 1 : ℤ) : ℝ) := by
      have hsub : ((m - 1 : ℕ) : ℝ) = (c : ℝ) := by
        have : (m - 1 : ℤ) = c := by omega
        exact_mod_cast this
      push_cast; rw [hsub]; ring
    have hx_eq : 1 - (r : ℝ) = (((n : ℤ) - c - 1 : ℤ) : ℝ) / (n : ℝ) := by
      have hmc : (m : ℝ) = (c : ℝ) + 1 := by exact_mod_cast hm_cast
      change 1 - (m : ℝ) / n = _
      rw [hmc]
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [ha_eq, hb_eq, hx_eq]
  linarith [hbin, hmeas, hcdf]

private lemma antitone_deriv_nonneg_of_endpoints {u v : ℝ} (huv : u < v) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc u v)) (hderiv : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hanti : AntitoneOn f' (Ioo u v)) (hu : 0 ≤ f u) (hv : 0 ≤ f v)
    {x : ℝ} (hx : x ∈ Icc u v) : 0 ≤ f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hux
  · exact hu
  · rcases eq_or_lt_of_le hx.2 with rfl | hxv
    · exact hv
    · by_contra hneg
      have hfx : f x < 0 := lt_of_not_ge hneg
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hux
        (hcont.mono (Icc_subset_Icc le_rfl hx.2))
        fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hxv⟩
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hxv
        (hcont.mono (Icc_subset_Icc hx.1 le_rfl))
        fun t ht ↦ hderiv t ⟨hux.trans ht.1, ht.2⟩
      have hc₁_lt : f' c₁ < 0 := by
        rw [hslope₁]
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hux)
      have hc₂_gt : 0 < f' c₂ := by
        rw [hslope₂]
        exact div_pos (by linarith) (sub_pos.mpr hxv)
      have hle := hanti ⟨hc₁.1, hc₁.2.trans hxv⟩ ⟨hux.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1).le
      linarith

private lemma rpow_mul_one_sub_le_choose_bound {N y : ℕ} (hy0 : 0 < y) (hyN : y < N)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (N.choose y : ℝ) * x ^ y * (1 - x) ^ (N - y) ≤ 1 / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy0
  have hny_pos : (0 : ℝ) < ((N - y : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let w₁ : ℝ := (y : ℝ) / N
  let w₂ : ℝ := ((N - y : ℕ) : ℝ) / N
  have hw₁_pos : 0 < w₁ := div_pos hy_pos hN_pos
  have hw₂_pos : 0 < w₂ := div_pos hny_pos hN_pos
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [Nat.cast_sub hyN.le]
    field_simp [hN_pos.ne']
    ring
  let p₁ : ℝ := x / w₁
  let p₂ : ℝ := (1 - x) / w₂
  have hp₁_nonneg : 0 ≤ p₁ := div_nonneg hx0 hw₁_pos.le
  have hp₂_nonneg : 0 ≤ p₂ := div_nonneg (sub_nonneg.mpr hx1) hw₂_pos.le
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ w₁ * p₁ + w₂ * p₂ :=
    Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le hp₁_nonneg hp₂_nonneg hw_sum
  have hrhs : w₁ * p₁ + w₂ * p₂ = 1 := by
    dsimp [p₁, p₂]
    rw [mul_div_cancel₀ _ hw₁_pos.ne', mul_div_cancel₀ _ hw₂_pos.ne']
    ring
  rw [hrhs] at hamgm
  have hlhs_nonneg : 0 ≤ p₁ ^ w₁ * p₂ ^ w₂ :=
    mul_nonneg (Real.rpow_nonneg hp₁_nonneg _) (Real.rpow_nonneg hp₂_nonneg _)
  have hpowN : (p₁ ^ w₁ * p₂ ^ w₂) ^ (N : ℝ) ≤ 1 := by
    calc (p₁ ^ w₁ * p₂ ^ w₂) ^ (N : ℝ) ≤ (1 : ℝ) ^ (N : ℝ) :=
          Real.rpow_le_rpow hlhs_nonneg hamgm hN_pos.le
      _ = 1 := Real.one_rpow _
  have hsimp : (p₁ ^ w₁ * p₂ ^ w₂) ^ (N : ℝ) = p₁ ^ y * p₂ ^ (N - y) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp₁_nonneg _) (Real.rpow_nonneg hp₂_nonneg _),
      ← Real.rpow_mul hp₁_nonneg, ← Real.rpow_mul hp₂_nonneg]
    have hw1N : w₁ * N = y := div_mul_cancel₀ _ hN_pos.ne'
    have hw2N : w₂ * N = ((N - y : ℕ) : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
    rw [hw1N, hw2N, Real.rpow_natCast, Real.rpow_natCast]
  rw [hsimp] at hpowN
  have hw_prod_pos : 0 ≤ w₁ ^ y * w₂ ^ (N - y) := by positivity
  have hbound : x ^ y * (1 - x) ^ (N - y) ≤ w₁ ^ y * w₂ ^ (N - y) := by
    have hmul := mul_le_mul_of_nonneg_right hpowN hw_prod_pos
    rw [one_mul] at hmul
    have hid : p₁ ^ y * p₂ ^ (N - y) * (w₁ ^ y * w₂ ^ (N - y)) =
        x ^ y * (1 - x) ^ (N - y) := by
      dsimp [p₁, p₂]
      calc (x / w₁) ^ y * ((1 - x) / w₂) ^ (N - y) * (w₁ ^ y * w₂ ^ (N - y))
          = (x / w₁ * w₁) ^ y * ((1 - x) / w₂ * w₂) ^ (N - y) := by
            rw [mul_pow, mul_pow]; ring
        _ = x ^ y * (1 - x) ^ (N - y) := by
            rw [div_mul_cancel₀ _ hw₁_pos.ne', div_mul_cancel₀ _ hw₂_pos.ne']
    rwa [hid] at hmul
  calc (N.choose y : ℝ) * x ^ y * (1 - x) ^ (N - y)
      = (N.choose y : ℝ) * (x ^ y * (1 - x) ^ (N - y)) := by ring
    _ ≤ (N.choose y : ℝ) * (w₁ ^ y * w₂ ^ (N - y)) :=
        mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = (N.choose y : ℝ) * ((y : ℝ) / N) ^ y * (((N - y : ℕ) : ℝ) / N) ^ (N - y) := by
        dsimp [w₁, w₂]; ring
    _ ≤ 1 / 2 := choose_mul_pow_le_one_half hy0 hyN

private lemma beta_nat_succ_eq {y N : ℕ} (hyN : y ≤ N) :
    (N.choose y : ℝ) * ((N : ℝ) + 1) *
      ProbabilityTheory.beta ((y : ℝ) + 1) (((N - y : ℕ) : ℝ) + 1) = 1 := by
  rw [ProbabilityTheory.beta]
  have hsum : ((y : ℝ) + 1) + (((N - y : ℕ) : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hyN]
    push_cast
    ring
  rw [hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hfac : ((N.choose y * Nat.factorial y * Nat.factorial (N - y) : ℕ) : ℝ) =
      ((Nat.factorial N : ℕ) : ℝ) :=
    congrArg Nat.cast (Nat.choose_mul_factorial_mul_factorial hyN)
  have hN1 : ((Nat.factorial (N + 1) : ℕ) : ℝ) = ((N : ℝ) + 1) * ((Nat.factorial N : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hN1]
  have hfac_ne : ((Nat.factorial N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hfac
  field_simp [hfac_ne, hN1_ne]
  linear_combination hfac

end LinearBoundHelpers

/-- Single-term linear bound for Lemma 4 (`\label{eq: 69}`): for `1 ≤ n`, `0 ≤ s ≤ c ≤ n - 1`,
and `p ∈ [c/n, (c + 1)/n]`, `Q_n(c, s, p) ≤ 1 - (1 - \alpha^\dagger(n - c - 1, n)) (np - c)`. -/
theorem qElem_le_linear {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hs0 : 0 ≤ s) (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) {p : ℝ} (hp0 : (c : ℝ) / n ≤ p) (hp1 : p ≤ ((c : ℝ) + 1) / n) :
    qElem n c s p ≤ 1 - (1 - alphaDag ((n : ℤ) - c - 1) n) * ((n : ℝ) * p - c) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have ha : (0 : ℝ) < (c : ℝ) - s + 1 := by
    have : (s : ℝ) ≤ c := by exact_mod_cast hsc
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  let x : ℝ → ℝ := fun t ↦ ((n : ℝ) * t - s) / ((n : ℝ) - s)
  let ell : ℝ → ℝ := fun t ↦ (1 - alphaDag ((n : ℤ) - c - 1) n) * ((n : ℝ) * t - c)
  rw [qElem_def]
  suffices hgoal : ell p ≤ regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (x p) by
    dsimp [x, ell] at hgoal
    linarith
  have hx_mem : ∀ {t : ℝ}, (c : ℝ) / n ≤ t → t ≤ ((c : ℝ) + 1) / n → x t ∈ Icc (0 : ℝ) 1 := by
    intro t ht0 ht1
    have hnt0 : (c : ℝ) ≤ (n : ℝ) * t := (div_le_iff₀' hn_pos).mp ht0
    have hnt1 : (n : ℝ) * t ≤ (c : ℝ) + 1 := (le_div_iff₀' hn_pos).mp ht1
    have hsc' : (s : ℝ) ≤ c := by exact_mod_cast hsc
    have hcn' : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    exact ⟨div_nonneg (by linarith) hns_pos.le, (div_le_one hns_pos).mpr (by linarith)⟩
  have hx_p := hx_mem hp0 hp1
  rcases eq_or_lt_of_le hcn with htop | hcn2
  · have hd0 : (n : ℤ) - c - 1 = 0 := by omega
    rw [show ell p = (n : ℝ) * p - c by dsimp [ell]; rw [hd0, alphaDag_zero, sub_zero, one_mul]]
    have hnc1 : (n : ℝ) - c = 1 := by exact_mod_cast (by omega : (n : ℤ) - c = 1)
    rw [hnc1, regularizedIncompleteBeta_one_right ha hx_p.1 hx_p.2]
    let v : ℕ := (n - s).toNat
    have hv_pos : 1 ≤ v := by omega
    have hv_cast : (v : ℝ) = (n : ℝ) - s := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdelta0 : 0 ≤ (n : ℝ) * p - c := by
      have := (div_le_iff₀' hn_pos).mp hp0; linarith
    have hdelta1 : (n : ℝ) * p - c ≤ 1 := by
      have := (le_div_iff₀' hn_pos).mp hp1; linarith
    have hstep_exp : (c : ℝ) - s + 1 = (v : ℝ) := by
      rw [hv_cast]; have : (c : ℝ) = (n : ℝ) - 1 := by exact_mod_cast htop
      linarith
    rw [hstep_exp, Real.rpow_natCast]
    have hx_eq : x p = 1 + (-(1 - ((n : ℝ) * p - c)) / (v : ℝ)) := by
      dsimp [x]
      rw [hv_cast]
      have : (c : ℝ) = (n : ℝ) - 1 := by exact_mod_cast htop
      field_simp [hns_pos.ne']
      linarith
    rw [hx_eq]
    have ha_ge : (-2 : ℝ) ≤ -(1 - ((n : ℝ) * p - c)) / (v : ℝ) := by
      have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
      have hdiv_le : (1 - ((n : ℝ) * p - c)) / (v : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      rw [neg_div]
      linarith
    have hbern := one_add_mul_le_pow ha_ge v
    have hv_ne : (v : ℝ) ≠ 0 := by positivity
    have hid : 1 + (v : ℝ) * (-(1 - ((n : ℝ) * p - c)) / (v : ℝ)) = (n : ℝ) * p - c := by
      field_simp [hv_ne]
      ring
    linarith
  · have hc_le2 : c ≤ (n : ℤ) - 2 := by omega
    have hend_q : qElem n c s (((c : ℝ) + 1) / n) ≤ alphaDag ((n : ℤ) - c - 1) n := by
      have hle := qElem_le_qMax n hs0 hsc (((c : ℝ) + 1) / n)
      rwa [qMax_succ_div hn (by omega : 0 ≤ c) hcn] at hle
    have hend_ge : ell (((c : ℝ) + 1) / n) ≤
        regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (x (((c : ℝ) + 1) / n)) := by
      have hle : 1 - alphaDag ((n : ℤ) - c - 1) n ≤
          regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (x (((c : ℝ) + 1) / n)) := by
        dsimp [x]; rw [qElem_def] at hend_q; linarith
      have hell : ell (((c : ℝ) + 1) / n) = 1 - alphaDag ((n : ℤ) - c - 1) n := by
        dsimp [ell]; field_simp [hn_pos.ne']; ring
      linarith
    rcases eq_or_lt_of_le hsc with rfl | hsc_lt
    · have ha1 : (s : ℝ) - s + 1 = 1 := by ring
      rw [ha1] at hend_ge ⊢
      let bNat : ℕ := (n - s).toNat
      have hb_pos : 1 ≤ bNat := by omega
      have hb_cast : (bNat : ℝ) = (n : ℝ) - s := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hx_eq_Icc : ∀ {t : ℝ}, (s : ℝ) / n ≤ t → t ≤ ((s : ℝ) + 1) / n →
          regularizedIncompleteBeta 1 ((n : ℝ) - s) (x t) = 1 - (1 - x t) ^ bNat := by
        intro t ht0 ht1
        have hxt := hx_mem ht0 ht1
        rw [regularizedIncompleteBeta_one_left hb hxt.1 hxt.2, ← hb_cast, Real.rpow_natCast]
      rw [hx_eq_Icc hp0 hp1]
      let f : ℝ → ℝ := fun t ↦ 1 - (1 - x t) ^ bNat - ell t
      let f' : ℝ → ℝ := fun t ↦
        (bNat : ℝ) * ((n : ℝ) / ((n : ℝ) - s)) * (1 - x t) ^ (bNat - 1) -
          (n : ℝ) * (1 - alphaDag ((n : ℤ) - s - 1) n)
      suffices hf_nonneg : 0 ≤ f p by dsimp [f] at hf_nonneg; linarith
      have hu_lt_v : (s : ℝ) / n < ((s : ℝ) + 1) / n :=
        div_lt_div_of_pos_right (by linarith) hn_pos
      refine antitone_deriv_nonneg_of_endpoints hu_lt_v (f' := f') ?_ ?_ ?_ ?_ ?_ ⟨hp0, hp1⟩
      · dsimp [f, x, ell]; fun_prop
      · intro t _
        have hx_d : HasDerivAt x ((n : ℝ) / ((n : ℝ) - s)) t := by
          dsimp [x]
          have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t - s) (n : ℝ) t :=
            (((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (s : ℝ)).congr_deriv (mul_one _)
          simpa [div_eq_mul_inv] using h1.div_const ((n : ℝ) - s)
        have hpow_d : HasDerivAt (fun t ↦ (1 - x t) ^ bNat)
            ((bNat : ℝ) * (1 - x t) ^ (bNat - 1) * (-((n : ℝ) / ((n : ℝ) - s)))) t :=
          (hasDerivAt_pow bNat (1 - x t)).comp t (hx_d.const_sub 1)
        have h1_d : HasDerivAt (fun t ↦ 1 - (1 - x t) ^ bNat)
            ((bNat : ℝ) * ((n : ℝ) / ((n : ℝ) - s)) * (1 - x t) ^ (bNat - 1)) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub hpow_d).congr_deriv (by ring)
        have hell_d : HasDerivAt ell ((n : ℝ) * (1 - alphaDag ((n : ℤ) - s - 1) n)) t := by
          have hell_eq : ell = fun t ↦ (1 - alphaDag ((n : ℤ) - s - 1) n) * ((n : ℝ) * t - s) :=
            rfl
          rw [hell_eq]
          exact ((((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (s : ℝ)).const_mul
            (1 - alphaDag ((n : ℤ) - s - 1) n)).congr_deriv (by ring)
        exact h1_d.sub hell_d
      · intro t₁ ht₁ t₂ ht₂ hle
        dsimp [f']
        have hx₁ := hx_mem ht₁.1.le ht₁.2.le
        have hx₂ := hx_mem ht₂.1.le ht₂.2.le
        have hxt_le : x t₁ ≤ x t₂ := by
          dsimp [x]
          exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hle hn_pos.le])
            hns_pos.le
        have h1m_le : 1 - x t₂ ≤ 1 - x t₁ := by linarith
        have hpow_le : (1 - x t₂) ^ (bNat - 1) ≤ (1 - x t₁) ^ (bNat - 1) :=
          pow_le_pow_left₀ (by linarith [hx₂.2]) h1m_le (bNat - 1)
        have hcoeff : 0 ≤ (bNat : ℝ) * ((n : ℝ) / ((n : ℝ) - s)) := by positivity
        linarith [mul_le_mul_of_nonneg_left hpow_le hcoeff]
      · dsimp [f, x, ell]
        have hx0 : ((n : ℝ) * ((s : ℝ) / n) - s) / ((n : ℝ) - s) = 0 := by
          field_simp [hn_pos.ne', hns_pos.ne']; ring
        have hel0 : ((n : ℝ) * ((s : ℝ) / n) - s) = 0 := by
          field_simp [hn_pos.ne']; ring
        rw [hx0, hel0, mul_zero, sub_zero, sub_zero, one_pow (bNat), sub_self]
      · dsimp [f]
        have hx1 := hx_eq_Icc (div_le_div_of_nonneg_right (by linarith) hn_pos.le) le_rfl
        rw [← hx1]
        linarith
    · let g : ℝ → ℝ := fun t ↦
        regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (x t) - ell t
      suffices hg_nonneg : 0 ≤ g p by dsimp [g] at hg_nonneg; linarith
      rcases eq_or_lt_of_le hp1 with rfl | hp_lt
      · dsimp [g]; linarith
      · have hg_cont : ContinuousOn g (Icc p (((c : ℝ) + 1) / n)) := by
          refine ((continuous_regularizedIncompleteBeta ha.ne' ((n : ℝ) - c)).comp ?_).sub
            ?_ |>.continuousOn
          · dsimp [x]; fun_prop
          · dsimp [ell]; fun_prop
        have hg_deriv : ∀ t ∈ Ioo p (((c : ℝ) + 1) / n), HasDerivAt g (
            (x t ^ ((c : ℝ) - s) * (1 - x t) ^ ((n : ℝ) - c - 1) /
              ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) *
              ((n : ℝ) / ((n : ℝ) - s)) -
            (n : ℝ) * (1 - alphaDag ((n : ℤ) - c - 1) n)) t := by
          intro t ht
          have ht_mem : t ∈ Ioo ((c : ℝ) / n) (((c : ℝ) + 1) / n) := ⟨hp0.trans_lt ht.1, ht.2⟩
          have hnt_gt : (c : ℝ) < (n : ℝ) * t := (div_lt_iff₀' hn_pos).mp ht_mem.1
          have hnt_lt : (n : ℝ) * t < (c : ℝ) + 1 := (lt_div_iff₀' hn_pos).mp ht_mem.2
          have hsc_lt' : (s : ℝ) < c := by exact_mod_cast hsc_lt
          have hcn' : (c : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast hc_le2
          have hx0_pos : 0 < x t := div_pos (by linarith) hns_pos
          have hx1_lt : x t < 1 := (div_lt_one hns_pos).mpr (by linarith)
          have hb_d : HasDerivAt (regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c))
              (x t ^ (((c : ℝ) - s + 1) - 1) * (1 - x t) ^ (((n : ℝ) - c) - 1) /
                ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) (x t) :=
            hasDerivAt_regularizedIncompleteBeta ha hb hx0_pos hx1_lt
          have hx_d : HasDerivAt x ((n : ℝ) / ((n : ℝ) - s)) t := by
            dsimp [x]
            simpa [div_eq_mul_inv] using
              (((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (s : ℝ)).div_const ((n : ℝ) - s)
          have hcomp : HasDerivAt
              (fun t ↦ regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (x t))
              ((x t ^ ((c : ℝ) - s) * (1 - x t) ^ ((n : ℝ) - c - 1) /
                ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) *
                ((n : ℝ) / ((n : ℝ) - s))) t := by
            refine (hb_d.comp t hx_d).congr_deriv ?_
            have hexp : (c : ℝ) - s + 1 - 1 = (c : ℝ) - s := by ring
            rw [hexp]
          have hell_d : HasDerivAt ell ((n : ℝ) * (1 - alphaDag ((n : ℤ) - c - 1) n)) t := by
            have hell_eq : ell = fun t ↦ (1 - alphaDag ((n : ℤ) - c - 1) n) * ((n : ℝ) * t - c) :=
              rfl
            rw [hell_eq]
            exact ((((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (c : ℝ)).const_mul
              (1 - alphaDag ((n : ℤ) - c - 1) n)).congr_deriv (by ring)
          exact hcomp.sub hell_d
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hp_lt hg_cont hg_deriv
        have hξ_mem : ξ ∈ Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n) :=
          ⟨hp0.trans hξ.1.le, hξ.2.le⟩
        have hxξ := hx_mem hξ_mem.1 hξ_mem.2
        let yNat : ℕ := (c - s).toNat
        let NNat : ℕ := (n - s - 1).toNat
        have hy0 : 0 < yNat := by omega
        have hyN : yNat < NNat := by omega
        have hN_cast : (NNat : ℝ) = (n : ℝ) - s - 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hy_cast : (yNat : ℝ) = (c : ℝ) - s := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hny_cast : ((NNat - yNat : ℕ) : ℝ) = (n : ℝ) - c - 1 := by
          have : ((NNat - yNat : ℕ) : ℤ) = (n : ℤ) - c - 1 := by omega
          exact_mod_cast this
        have hbeta_eq : (NNat.choose yNat : ℝ) * ((n : ℝ) - s) *
            ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c) = 1 := by
          have h := beta_nat_succ_eq hyN.le
          have hN1 : (NNat : ℝ) + 1 = (n : ℝ) - s := by rw [hN_cast]; ring
          have hny1 : ((NNat - yNat : ℕ) : ℝ) + 1 = (n : ℝ) - c := by rw [hny_cast]; ring
          rwa [hN1, hy_cast, hny1] at h
        have hbeta_pos : 0 < ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c) :=
          beta_pos ha hb
        have hderiv_val : (x ξ ^ ((c : ℝ) - s) * (1 - x ξ) ^ ((n : ℝ) - c - 1) /
              ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) *
              ((n : ℝ) / ((n : ℝ) - s)) =
            (n : ℝ) * ((NNat.choose yNat : ℝ) * (x ξ) ^ yNat * (1 - x ξ) ^ (NNat - yNat)) := by
          have hpow1 : x ξ ^ ((c : ℝ) - s) = (x ξ) ^ yNat := by
            rw [← hy_cast, Real.rpow_natCast]
          have hpow2 : (1 - x ξ) ^ ((n : ℝ) - c - 1) = (1 - x ξ) ^ (NNat - yNat) := by
            rw [← hny_cast, Real.rpow_natCast]
          have hinv :
              (((n : ℝ) - s) * ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c))⁻¹ =
              (NNat.choose yNat : ℝ) := by
            rw [inv_eq_one_div, div_eq_iff (mul_ne_zero hns_pos.ne' hbeta_pos.ne')]
            calc (1 : ℝ) = (NNat.choose yNat : ℝ) * ((n : ℝ) - s) *
                  ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c) := hbeta_eq.symm
              _ = (NNat.choose yNat : ℝ) *
                  (((n : ℝ) - s) * ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) := by
                ring
          rw [hpow1, hpow2, ← hinv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
        have hleft_le : (x ξ ^ ((c : ℝ) - s) * (1 - x ξ) ^ ((n : ℝ) - c - 1) /
              ProbabilityTheory.beta ((c : ℝ) - s + 1) ((n : ℝ) - c)) *
              ((n : ℝ) / ((n : ℝ) - s)) ≤ (n : ℝ) / 2 := by
          rw [hderiv_val]
          have hbin := rpow_mul_one_sub_le_choose_bound hy0 hyN hxξ.1 hxξ.2
          linarith [mul_le_mul_of_nonneg_left hbin hn_pos.le]
        have hright_gt : (n : ℝ) / 2 < (n : ℝ) * (1 - alphaDag ((n : ℤ) - c - 1) n) := by
          have h12 := one_sub_alphaDag_gt_one_half hn (by omega) hc_le2
          nlinarith
        have hslope_le : (g (((c : ℝ) + 1) / n) - g p) / (((c : ℝ) + 1) / n - p) ≤ 0 := by
          rw [← hslope]
          linarith
        have hg_sub_le : g (((c : ℝ) + 1) / n) - g p ≤ 0 :=
          (div_nonpos_iff.mp hslope_le).elim
            (fun h ↦ absurd (sub_pos.mpr hp_lt) (not_lt_of_ge h.2))
            (fun h ↦ h.1)
        have hg_end : 0 ≤ g (((c : ℝ) + 1) / n) := by dsimp [g]; linarith
        linarith

/-- Linear upper bound on `Q_n(c, p)` (Lemma 4, `\label{eq:Qupper}`): for `1 ≤ n`,
`0 ≤ c ≤ n - 1`, and `p ∈ [c/n, (c + 1)/n]`,
`Q_n(c, p) ≤ 1 - (1 - \alpha^\dagger(n - c - 1, n)) (np - c)`. -/
theorem qMax_le_linear {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1)
    {p : ℝ} (hp0 : (c : ℝ) / n ≤ p) (hp1 : p ≤ ((c : ℝ) + 1) / n) :
    qMax n c p ≤ 1 - (1 - alphaDag ((n : ℤ) - c - 1) n) * ((n : ℝ) * p - c) := by
  rw [qMax_le_iff n hc0]
  intro s hs0 hsc
  exact qElem_le_linear hn hs0 hsc hcn hp0 hp1

/-- Tightness of `\label{eq:Qupper}` at `c = n - 1` (Lemma 4, `main.tex:517, 543`). -/
theorem qMax_top_eq_linear {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : (((n : ℤ) - 1 : ℤ) : ℝ) / n ≤ p) (hp1 : p ≤ 1) :
    qMax n ((n : ℤ) - 1) p =
      1 - (1 - alphaDag 0 n) * ((n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcn : (n : ℤ) - 1 ≤ (n : ℤ) - 1 := le_rfl
  have hc0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hp1' : p ≤ ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) / n := by
    push_cast
    simpa [div_self hn_pos.ne'] using hp1
  have hup := qMax_le_linear hn hc0 hcn hp0 hp1'
  have h0 : (n : ℤ) - ((n : ℤ) - 1) - 1 = 0 := by omega
  rw [h0] at hup
  apply le_antisymm hup
  have hlow := qElem_le_qMax n hc0 le_rfl p
  have htop : qElem n ((n : ℤ) - 1) ((n : ℤ) - 1) p =
      1 - (1 - alphaDag 0 n) * ((n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ)) := by
    have hns_pos : (0 : ℝ) < (n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
    have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = 1 := by ring
    have h2 : (n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have harg : (((n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ)) /
        ((n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ))) = (n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ) := by
      rw [h2, div_one]
    have harg0 : 0 ≤ (n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ) := by
      have := (div_le_iff₀' hn_pos).mp hp0; linarith
    have harg1 : (n : ℝ) * p - (((n : ℤ) - 1 : ℤ) : ℝ) ≤ 1 := by
      have := mul_le_of_le_one_right hn_pos.le hp1
      push_cast; linarith
    rw [qElem_def, h1, harg, h2, regularizedIncompleteBeta_one_right one_pos harg0 harg1,
      Real.rpow_one, alphaDag_zero, sub_zero, one_mul]
  linarith [hlow, htop]

/-- Linear upper bound on `S_n(c, \alpha)` (Lemma 4, `\label{eq:Tupper}`): for `1 ≤ n`,
`0 ≤ c ≤ n - 1`, and `\alpha^\dagger(n - c - 1, n) ≤ \alpha ≤ 1`,
`S_n(c, \alpha) ≤ (c + (1 - \alpha) / (1 - \alpha^\dagger(n - c - 1, n))) / n`. -/
theorem sMax_le_linear {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1)
    {α : ℝ} (hα_low : alphaDag ((n : ℤ) - c - 1) n ≤ α) (hα_high : α ≤ 1) :
    sMax n c α ≤ ((c : ℝ) + (1 - α) / (1 - alphaDag ((n : ℤ) - c - 1) n)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let d : ℤ := (n : ℤ) - c - 1
  have hd0 : 0 ≤ d := by omega
  have hdn : d ≤ (n : ℤ) - 1 := by omega
  have hdag_lt : alphaDag d n < 1 := alphaDag_lt_one hn hd0 hdn
  have h1m_pos : 0 < 1 - alphaDag d n := sub_pos.mpr hdag_lt
  obtain ⟨hp_mem, hp_eq⟩ := qMax_sMax_eq hn hc0 hcn hα_low hα_high
  let p' : ℝ := ((c : ℝ) + (1 - α) / (1 - alphaDag d n)) / n
  have hquot0 : 0 ≤ (1 - α) / (1 - alphaDag d n) :=
    div_nonneg (sub_nonneg.mpr hα_high) h1m_pos.le
  have hquot1 : (1 - α) / (1 - alphaDag d n) ≤ 1 :=
    (div_le_one h1m_pos).mpr (by linarith)
  have hp'_mem : p' ∈ Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n) := by
    refine ⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le,
      div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩
  have hlin_val : 1 - (1 - alphaDag d n) * ((n : ℝ) * p' - c) = α := by
    dsimp [p']
    field_simp [hn_pos.ne', h1m_pos.ne']
    ring
  have hq_le : qMax n c p' ≤ qMax n c (sMax n c α) := by
    rw [hp_eq, ← hlin_val]
    exact qMax_le_linear hn hc0 hcn hp'_mem.1 hp'_mem.2
  by_contra hnot
  have hlt : p' < sMax n c α := lt_of_not_ge hnot
  have hstrict := strictAntiOn_qMax hn hc0 hcn hp'_mem hp_mem hlt
  linarith

/-- Tightness of `\label{eq:Tupper}` at `c = n - 1` (Lemma 4, `main.tex:517`). -/
theorem sMax_top_eq_linear {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    sMax n ((n : ℤ) - 1) α =
      ((((n : ℤ) - 1 : ℤ) : ℝ) + (1 - α) / (1 - alphaDag 0 n)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have h0 : (n : ℤ) - ((n : ℤ) - 1) - 1 = 0 := by omega
  have hup := sMax_le_linear hn hc0 le_rfl (α := α) (by rw [h0, alphaDag_zero]; exact hα0) hα1
  rw [h0] at hup
  apply le_antisymm hup
  have hlow := sElem_le_sMax n hc0 le_rfl α
  have htop : sElem n ((n : ℤ) - 1) ((n : ℤ) - 1) α =
      ((((n : ℤ) - 1 : ℤ) : ℝ) + (1 - α) / (1 - alphaDag 0 n)) / n := by
    rw [alphaDag_zero, sub_zero, div_one]
    have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = 1 := by ring
    have h2 : (n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
    · rw [sElem_of_nonpos hn _ _ le_rfl]
      push_cast; field_simp [hn_pos.ne']; ring
    · rw [sElem_of_pos n _ _ hα0_pos, h1, h2, one_mul]
      rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
      · rw [sub_self, inverseRegularizedIncompleteBeta_eq_zero (by simp), add_zero]
      · have hinv : inverseRegularizedIncompleteBeta 1 1 (1 - α) = 1 - α := by
          have := inverseRegularizedIncompleteBeta_regularizedIncompleteBeta one_pos one_pos
            (sub_pos.mpr hα1_lt) (by linarith : 1 - α < 1)
          rw [regularizedIncompleteBeta_one_right one_pos (sub_nonneg.mpr hα1) (by linarith),
            Real.rpow_one] at this
          exact this
        rw [hinv]
  linarith [hlow, htop]

/-! ### Comparison of `fBound`/`gBound`, `fTilde`/`gTildeInv`, and `\hat q^f`/`\hat q^g` -/

/-- Pointwise comparison `f_{\bar q}(d, n) ≤ g_{\bar q}(d, n)` for `1 ≤ n` and `0 ≤ d ≤ n - 1`. -/
theorem fBound_le_gBound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {q : ℝ} :
    fBound q d n ≤ gBound q d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [fBound_def, gBound_def]
  split_ifs with h1 h2
  · exact le_rfl
  · let c : ℤ := (n : ℤ) - d - 1
    have hc0 : 0 ≤ c := by omega
    have hcn : c ≤ (n : ℤ) - 1 := by omega
    have hp0 : (c : ℝ) / n ≤ 1 - q := by
      rw [div_le_iff₀ hn_pos]; dsimp [c]; push_cast; linarith
    have hp1 : 1 - q ≤ ((c : ℝ) + 1) / n := by
      rw [le_div_iff₀ hn_pos]; dsimp [c]; push_cast; linarith
    have hq := qMax_le_linear hn hc0 hcn hp0 hp1
    have hcd : (n : ℤ) - c - 1 = d := by omega
    have hlin : 1 - (1 - alphaDag d n) * ((n : ℝ) * (1 - q) - c) =
        1 + (1 - alphaDag d n) * ((n : ℝ) * q - d - 1) := by
      dsimp [c]; push_cast; ring
    rwa [hcd, hlin] at hq
  · exact le_rfl

/-- Inverse comparison `g^{-1}_\alpha(d, n) ≤ \tilde f_\alpha(d, n)` for `1 ≤ n`,
`0 ≤ d ≤ n - 1`, and `0 ≤ \alpha ≤ 1`. -/
theorem gInv_le_fTilde {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {α : ℝ} (hα1 : α ≤ 1) :
    gInv α d n ≤ fTilde α d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hlt : alphaDag d n < α
  · rw [gInv_of_alphaDag_lt hlt, fTilde_of_alphaDag_lt hd0 hlt]
    let c : ℤ := (n : ℤ) - d - 1
    have hc0 : 0 ≤ c := by omega
    have hcn : c ≤ (n : ℤ) - 1 := by omega
    have hcd : (n : ℤ) - c - 1 = d := by omega
    have hs := sMax_le_linear hn hc0 hcn (hcd.symm ▸ hlt.le) hα1
    rw [hcd] at hs
    have hid : ((d : ℝ) + 1 - (1 - α) / (1 - alphaDag d n)) / n =
        1 - ((c : ℝ) + (1 - α) / (1 - alphaDag d n)) / n := by
      dsimp [c]; push_cast; field_simp [hn_pos.ne']; ring
    rw [hid]
    linarith
  · rw [gInv_of_le_alphaDag (not_lt.mp hlt), fTilde_of_le_alphaDag hd0 (not_lt.mp hlt)]

/-- Extended inverse comparison `\tilde g^{-1}_\alpha(d, n) ≤ \tilde f_\alpha(d, n)` for `1 ≤ n`,
`-1 ≤ d ≤ n - 1`, and `α ≤ 1`. -/
theorem gTildeInv_le_fTilde {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd1 : -1 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {α : ℝ} (hα1 : α ≤ 1) :
    gTildeInv α d n ≤ fTilde α d n := by
  rcases eq_or_lt_of_le hd1 with rfl | hd0_lt
  · rw [gTildeInv_neg_one, fTilde_neg_one]
  · have hd0 : 0 ≤ d := by omega
    rw [gTildeInv_of_nonneg α hd0 n]
    exact gInv_le_fTilde hn hd0 hdn hα1

/-- Comparison of the simple and Buehler-optimal confidence bounds:
`\hat q^g_\alpha(k, n) ≤ \hat q^f_\alpha(k, n)` for `1 ≤ n`, `k ≤ n`, and `α ≤ 1`. -/
theorem qHatG_le_qHatF {α : ℝ} (hα1 : α ≤ 1) {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    qHatG α k n ≤ qHatF α k n := by
  rw [qHatG_eq_gTildeInv hn hkn, qHatF_def]
  exact gTildeInv_le_fTilde hn (by omega) (by omega) hα1

/-- Exact agreement `\hat q^g_\alpha(k, n) = \hat q^f_\alpha(k, n)` when `k ≤ 1` (`1 ≤ n`,
`0 ≤ α ≤ 1`). -/
theorem qHatG_eq_qHatF_of_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k n : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ 1) :
    qHatG α k n = qHatF α k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [qHatG_zero, qHatF_zero]
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [qHatG_one_eq hn hα0, qHatF_def, show ((1 : ℕ) : ℤ) - 1 = 0 by rfl]
    rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
    · rw [fTilde_zero, zero_div]
    · have hdag0 : alphaDag 0 n < α := by simpa [alphaDag_zero] using hα0_pos
      rw [fTilde_of_alphaDag_lt le_rfl hdag0, show (n : ℤ) - 0 - 1 = (n : ℤ) - 1 by ring,
        sMax_top_eq_linear hn hα0 hα1, alphaDag_zero, sub_zero, div_one]
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      push_cast; field_simp [hn0]; ring

/-- Exact agreement `\hat q^g_\alpha(k, n) = \hat q^f_\alpha(k, n)` when
`\alpha ≤ \alpha^*(k, n)` (`1 ≤ n`, `k ≤ n`). -/
theorem qHatG_eq_qHatF_of_le_alphaStar {α : ℝ} {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (hα : α ≤ alphaStar k n) :
    qHatG α k n = qHatF α k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [qHatG_zero, qHatF_zero]
  · rw [qHatG_eq_gTildeInv hn hkn, qHatF_def, gTildeInv_of_nonneg α (by omega) n]
    have hdag : α ≤ alphaDag ((k : ℤ) - 1) n := by rwa [← alphaStar_eq_alphaDag]
    rw [gInv_of_le_alphaDag hdag, fTilde_of_le_alphaDag (by omega) hdag]

end Papers.arxiv_2212_12558
