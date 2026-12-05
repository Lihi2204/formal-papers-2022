module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.ThresholdDefs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Optimal Threshold-Based Update Policies and Linear Staleness Cost

This module formalizes Section VI-B (Corollary 1 / `lemma:opt_threshold`, Eq. (14), and
Example 1 / `example:linear`, Eq. (15)) of `arXiv:2204.14123v1`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.thresholdCostDiffNum`,
  `Papers.arxiv_2204_14123.exists_min_thresholdAvgCostFormula`,
  `Papers.arxiv_2204_14123.exists_capped_opt_threshold`,
  `Papers.arxiv_2204_14123.opt_threshold_of_unimodal_ext`,
  `Papers.arxiv_2204_14123.opt_threshold_of_unimodal_ext_of_one_le`,
  `Papers.arxiv_2204_14123.thresholdAvgCostRealExt`, and
  `Papers.arxiv_2204_14123.thresholdAvgCostRealExt_unimodal`: discrete unimodality of
  `thresholdAvgCostFormula`, canonical piecewise-linear real extension, and Corollary 1
  (`lemma:opt_threshold`, Eq. (14)) with clamped floor/ceiling bounds `max 1 ⌊τ'⌋₊` and `⌈τ'⌉₊`.
* `Papers.arxiv_2204_14123.linearStalenessCost`,
  `Papers.arxiv_2204_14123.linearRealCost`,
  `Papers.arxiv_2204_14123.thresholdAvgCostFormula_linear`,
  `Papers.arxiv_2204_14123.linearOptRealThreshold`,
  `Papers.arxiv_2204_14123.hasDerivAt_linearRealCost`,
  `Papers.arxiv_2204_14123.linear_opt_threshold_floor_ceil`,
  `Papers.arxiv_2204_14123.linear_opt_threshold_floor_ceil_of_half_le`, and
  `Papers.arxiv_2204_14123.counterexample_small_p_floor_zero`: Example 1 (`example:linear`,
  Eq. (15)) and the small-update-cost (`0 ≤ p < f 1`) counterexample to unclamped `⌊τ'⌋`.

## Source correspondence

* Section VI-B, Corollary 1 (`lemma:opt_threshold`), Eq. (14): `thresholdCostDiffNum`,
  `exists_min_thresholdAvgCostFormula`, `exists_capped_opt_threshold`,
  `opt_threshold_of_unimodal_ext`, `opt_threshold_of_unimodal_ext_of_one_le`,
  `thresholdAvgCostRealExt`, `thresholdAvgCostRealExt_unimodal`.
* Section VI-B, Example 1 (`example:linear`), Eq. (15): `linearStalenessCost`, `linearRealCost`,
  `thresholdAvgCostFormula_linear`, `linearOptRealThreshold`, `linearOptRealThreshold_pos`,
  `one_le_linearOptRealThreshold_iff`, `hasDerivAt_linearRealCost`, `linearRealCost_antitoneOn`,
  `linearRealCost_monotoneOn`, `linear_opt_threshold_floor_ceil`,
  `linear_opt_threshold_floor_ceil_of_half_le`, `counterexample_small_p_floor_zero`.

## Formalization notes

* **Boundary clamping in Corollary 1 (`lemma:opt_threshold`, Eq. (14)) and Example 1
  (`example:linear`, Eq. (15))**: The source states $\tau^* \in \{\lfloor \tau' \rfloor, \lceil
  \tau' \rceil\}$ for the unconstrained continuous minimizer $\tau' = \arg\min_{\tau > 0}
  \bar{C}^{\pi(\tau)}$. For small update costs ($0 \le p < f(1)$, e.g. $f(\Delta) = \Delta$,
  $p = 1/4$, $\lambda = 1/2$, giving $\tau' = \sqrt{3} - 1 \in (0, 1)$), $\lfloor \tau' \rfloor
  = 0$ lies outside the positive integer threshold domain $\mathbb{N}_{\ge 1}$
  (`counterexample_small_p_floor_zero`). Clamping the candidate set to
  $\{\max(1, \lfloor \tau' \rfloor), \lceil \tau' \rceil\}$ gives the sharp formulation covering all
  $p \ge 0$, while the unclamped formula holds verbatim whenever $\tau' \ge 1$ (equivalently
  $p \ge \frac{\lambda}{2}$ in Example 1).
-/

public section

namespace Papers.arxiv_2204_14123

open Filter Topology
open scoped BigOperators

/-! ### Section VI-B: Discrete Unimodality and Corollary 1 (`lemma:opt_threshold`) -/

/-- Numerator of the discrete forward difference
`thresholdAvgCostFormula f p lam (k + 1) - thresholdAvgCostFormula f p lam k` for `k ≥ 1`. -/
noncomputable def thresholdCostDiffNum (f : ℕ → ℝ) (p lam : ℝ) (k : ℕ) : ℝ :=
  (lam * ((k : ℝ) - 1) + 1) * f k - (lam * (∑ t ∈ Finset.Icc 1 (k - 1), f t) + p)

theorem thresholdCostDiffNum_def (f : ℕ → ℝ) (p lam : ℝ) (k : ℕ) :
    thresholdCostDiffNum f p lam k =
      (lam * ((k : ℝ) - 1) + 1) * f k - (lam * (∑ t ∈ Finset.Icc 1 (k - 1), f t) + p) := by
  rfl

private theorem denom_pos_of_one_le {lam : ℝ} (h0 : 0 ≤ lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < lam * ((k : ℝ) - 1) + 1 := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  nlinarith

theorem thresholdAvgCostFormula_succ_sub (f : ℕ → ℝ) (p : ℝ) {lam : ℝ} (h0 : 0 ≤ lam)
    {k : ℕ} (hk : 1 ≤ k) :
    thresholdAvgCostFormula f p lam (k + 1) - thresholdAvgCostFormula f p lam k =
      lam * thresholdCostDiffNum f p lam k /
        ((lam * ((k : ℝ) - 1) + 1) * (lam * (k : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [thresholdAvgCostFormula_def, thresholdAvgCostFormula_def, thresholdCostDiffNum_def]
  have hsum :
      ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), f t =
        (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t) + f (m + 1) := by
    simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) f
  have hd1 : lam * (((m + 1 : ℕ) : ℝ) - 1) + 1 ≠ 0 := (denom_pos_of_one_le h0 hk).ne'
  have hd2 : lam * (((m + 1 + 1 : ℕ) : ℝ) - 1) + 1 ≠ 0 :=
    (denom_pos_of_one_le h0 (by omega)).ne'
  rw [hsum]
  push_cast at hd1 hd2 ⊢
  field_simp
  ring

theorem thresholdCostDiffNum_succ_sub (f : ℕ → ℝ) (p lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    thresholdCostDiffNum f p lam (k + 1) - thresholdCostDiffNum f p lam k =
      (lam * (k : ℝ) + 1) * (f (k + 1) - f k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [thresholdCostDiffNum_def, thresholdCostDiffNum_def]
  have hsum :
      ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), f t =
        (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t) + f (m + 1) := by
    simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) f
  rw [hsum]
  push_cast
  ring

theorem thresholdCostDiffNum_monotoneOn (f : ℕ → ℝ) (p : ℝ) {lam : ℝ} (h0 : 0 ≤ lam)
    (hf : Monotone f) :
    MonotoneOn (thresholdCostDiffNum f p lam) (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab hb
  induction d with
  | zero => simp
  | succ d ih =>
    have had : 1 ≤ a + d := le_trans ha (Nat.le_add_right a d)
    have hstep : thresholdCostDiffNum f p lam (a + d) ≤
        thresholdCostDiffNum f p lam (a + d + 1) := by
      have hsub := thresholdCostDiffNum_succ_sub f p lam had
      have hpos : 0 ≤ lam * ((a + d : ℕ) : ℝ) + 1 := by positivity
      have hf' : 0 ≤ f (a + d + 1) - f (a + d) := sub_nonneg.mpr (hf (Nat.le_succ _))
      linarith [mul_nonneg hpos hf']
    exact ih.trans hstep

theorem thresholdCostDiffNum_nonneg_of_p_le_f {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 ≤ lam)
    (hf : Monotone f) {d : ℕ} (hd1 : 1 ≤ d) (hpd : p ≤ f d) :
    0 ≤ thresholdCostDiffNum f p lam d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  rw [thresholdCostDiffNum_def]
  have hsum : ∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t ≤ (m : ℝ) * f (m + 1) := by
    have hle : ∀ t ∈ Finset.Icc 1 ((m + 1) - 1), f t ≤ f (m + 1) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact hf (by omega)
    calc
      ∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t
          ≤ ∑ _t ∈ Finset.Icc 1 ((m + 1) - 1), f (m + 1) := Finset.sum_le_sum hle
      _ = (m : ℝ) * f (m + 1) := by
          rw [Finset.sum_const, Nat.card_Icc]
          simp
  have hm : 0 ≤ lam * (m : ℝ) := mul_nonneg h0 (Nat.cast_nonneg m)
  have hmul : lam * (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t) ≤ lam * (m : ℝ) * f (m + 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum h0
  simp only [Nat.add_sub_cancel] at hmul
  push_cast
  linarith

theorem thresholdAvgCostFormula_antitoneOn_of_diff_nonpos {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 ≤ lam) (hf : Monotone f) {k : ℕ} (hk : 1 ≤ k)
    (hdiff : thresholdCostDiffNum f p lam k ≤ 0) :
    ∀ a b, 1 ≤ a → a ≤ b → b ≤ k + 1 →
      thresholdAvgCostFormula f p lam b ≤ thresholdAvgCostFormula f p lam a := by
  have hmono := thresholdCostDiffNum_monotoneOn f p h0 hf
  have hstep : ∀ j, 1 ≤ j → j ≤ k →
      thresholdAvgCostFormula f p lam (j + 1) ≤ thresholdAvgCostFormula f p lam j := by
    intro j hj1 hjk
    rw [← sub_nonpos, thresholdAvgCostFormula_succ_sub f p h0 hj1]
    have hjdiff : thresholdCostDiffNum f p lam j ≤ 0 := (hmono hj1 hk hjk).trans hdiff
    have hnum : lam * thresholdCostDiffNum f p lam j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h0 hjdiff
    have hden : 0 < (lam * ((j : ℝ) - 1) + 1) * (lam * (j : ℝ) + 1) :=
      mul_pos (denom_pos_of_one_le h0 hj1) (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  intro a b ha hab hbk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + d ≤ k := by omega
    have h2 : a + d ≤ k + 1 := by omega
    exact (hstep (a + d) (by omega) h1).trans (ih h2)

theorem thresholdAvgCostFormula_strictAntiOn_of_diff_neg {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 < lam) (hf : Monotone f) {k : ℕ} (hk : 1 ≤ k)
    (hdiff : thresholdCostDiffNum f p lam k < 0) :
    ∀ a b, 1 ≤ a → a < b → b ≤ k + 1 →
      thresholdAvgCostFormula f p lam b < thresholdAvgCostFormula f p lam a := by
  have hmono := thresholdCostDiffNum_monotoneOn f p h0.le hf
  have hstep : ∀ j, 1 ≤ j → j ≤ k →
      thresholdAvgCostFormula f p lam (j + 1) < thresholdAvgCostFormula f p lam j := by
    intro j hj1 hjk
    rw [← sub_neg, thresholdAvgCostFormula_succ_sub f p h0.le hj1]
    have hjdiff : thresholdCostDiffNum f p lam j < 0 := (hmono hj1 hk hjk).trans_lt hdiff
    have hnum : lam * thresholdCostDiffNum f p lam j < 0 := mul_neg_of_pos_of_neg h0 hjdiff
    have hden : 0 < (lam * ((j : ℝ) - 1) + 1) * (lam * (j : ℝ) + 1) :=
      mul_pos (denom_pos_of_one_le h0.le hj1) (by positivity)
    exact div_neg_of_neg_of_pos hnum hden
  intro a b ha hab hbk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear hab
  induction d with
  | zero => exact hstep a ha (by omega)
  | succ d ih =>
    have h1 : a + d + 1 ≤ k := by omega
    have h2 : a + d + 1 ≤ k + 1 := by omega
    rw [Nat.succ_add] at ih ⊢
    exact (hstep (a + d + 1) (by omega) h1).trans (ih h2)

theorem thresholdAvgCostFormula_monotoneOn_of_diff_nonneg {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 ≤ lam) (hf : Monotone f) {k : ℕ} (hk : 1 ≤ k)
    (hdiff : 0 ≤ thresholdCostDiffNum f p lam k) :
    ∀ a b, k ≤ a → a ≤ b →
      thresholdAvgCostFormula f p lam a ≤ thresholdAvgCostFormula f p lam b := by
  have hmono := thresholdCostDiffNum_monotoneOn f p h0 hf
  have hstep : ∀ j, k ≤ j →
      thresholdAvgCostFormula f p lam j ≤ thresholdAvgCostFormula f p lam (j + 1) := by
    intro j hkj
    have hj1 : 1 ≤ j := hk.trans hkj
    rw [← sub_nonneg, thresholdAvgCostFormula_succ_sub f p h0 hj1]
    have hjdiff : 0 ≤ thresholdCostDiffNum f p lam j := hdiff.trans (hmono hk hj1 hkj)
    have hnum : 0 ≤ lam * thresholdCostDiffNum f p lam j := mul_nonneg h0 hjdiff
    have hden : 0 < (lam * ((j : ℝ) - 1) + 1) * (lam * (j : ℝ) + 1) :=
      mul_pos (denom_pos_of_one_le h0 hj1) (by positivity)
    exact div_nonneg hnum hden.le
  intro a b ha hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (hstep (a + d) (by omega))

theorem thresholdAvgCostFormula_strictMonoOn_of_diff_pos {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 < lam) (hf : Monotone f) {k : ℕ} (hk : 1 ≤ k)
    (hdiff : 0 < thresholdCostDiffNum f p lam k) :
    ∀ a b, k ≤ a → a < b →
      thresholdAvgCostFormula f p lam a < thresholdAvgCostFormula f p lam b := by
  have hmono := thresholdCostDiffNum_monotoneOn f p h0.le hf
  have hstep : ∀ j, k ≤ j →
      thresholdAvgCostFormula f p lam j < thresholdAvgCostFormula f p lam (j + 1) := by
    intro j hkj
    have hj1 : 1 ≤ j := hk.trans hkj
    rw [← sub_pos, thresholdAvgCostFormula_succ_sub f p h0.le hj1]
    have hjdiff : 0 < thresholdCostDiffNum f p lam j := hdiff.trans_le (hmono hk hj1 hkj)
    have hnum : 0 < lam * thresholdCostDiffNum f p lam j := mul_pos h0 hjdiff
    have hden : 0 < (lam * ((j : ℝ) - 1) + 1) * (lam * (j : ℝ) + 1) :=
      mul_pos (denom_pos_of_one_le h0.le hj1) (by positivity)
    exact div_pos hnum hden
  intro a b ha hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear hab
  induction d with
  | zero => exact hstep a ha
  | succ d ih =>
    rw [Nat.succ_add] at ih ⊢
    exact ih.trans (hstep (a + d + 1) (by omega))

/-- Discrete optimality of `thresholdAvgCostFormula`: under `0 ≤ lam`, `Monotone f`, and
`h_reach : ∃ d, p ≤ f d`, there exists an optimal threshold `tauStar` with
`1 ≤ tauStar ≤ max 1 (deltaStar f p h_reach)` minimizing `thresholdAvgCostFormula f p lam` over all
positive integer thresholds `tau ≥ 1`. -/
theorem exists_min_thresholdAvgCostFormula {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 ≤ lam) (hf : Monotone f) (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ tauStar : ℕ, 1 ≤ tauStar ∧ tauStar ≤ max 1 (deltaStar f p h_reach) ∧
      (∀ tau ≥ 1, thresholdAvgCostFormula f p lam tauStar ≤ thresholdAvgCostFormula f p lam tau) ∧
      (0 < lam → ∀ tau, 1 ≤ tau → tau < tauStar →
        thresholdAvgCostFormula f p lam tauStar < thresholdAvgCostFormula f p lam tau) := by
  classical
  let d₀ := max 1 (deltaStar f p h_reach)
  have hd₀_ge : 1 ≤ d₀ := le_max_left 1 _
  have hd₀_reach : p ≤ f d₀ := (p_le_f_deltaStar f p h_reach).trans (hf (le_max_right 1 _))
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 0 ≤ thresholdCostDiffNum f p lam k :=
    ⟨d₀, hd₀_ge, thresholdCostDiffNum_nonneg_of_p_le_f h0 hf hd₀_ge hd₀_reach⟩
  let tauStar := Nat.find hex
  have hspec := Nat.find_spec hex
  have hle_d₀ : tauStar ≤ d₀ :=
    Nat.find_le ⟨hd₀_ge, thresholdCostDiffNum_nonneg_of_p_le_f h0 hf hd₀_ge hd₀_reach⟩
  refine ⟨tauStar, hspec.1, hle_d₀, ?_, ?_⟩
  · intro tau htau
    rcases le_total tau tauStar with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hm1 : 1 ≤ tauStar - 1 := by omega
        have hm_neg : thresholdCostDiffNum f p lam (tauStar - 1) < 0 := by
          by_contra hge
          push Not at hge
          have : tauStar ≤ tauStar - 1 := Nat.find_le ⟨hm1, hge⟩
          omega
        exact thresholdAvgCostFormula_antitoneOn_of_diff_nonpos h0 hf hm1 hm_neg.le
          tau tauStar htau hle (by omega)
    · exact thresholdAvgCostFormula_monotoneOn_of_diff_nonneg h0 hf hspec.1 hspec.2
        tauStar tau le_rfl hle
  · intro hlam tau htau hlt
    have hm1 : 1 ≤ tauStar - 1 := by omega
    have hm_neg : thresholdCostDiffNum f p lam (tauStar - 1) < 0 := by
      by_contra hge
      push Not at hge
      have : tauStar ≤ tauStar - 1 := Nat.find_le ⟨hm1, hge⟩
      omega
    exact thresholdAvgCostFormula_strictAntiOn_of_diff_neg hlam hf hm1 hm_neg
      tau tauStar htau hlt (by omega)

/-- Under `0 < p` and `f 0 = 0`, the optimal integer threshold `tauStar` satisfies
`1 ≤ tauStar ≤ deltaStar f p h_reach`, so `thresholdPolicy tauStar` belongs to
`Π^T ∩ Π^{R+} ⊆ Π`. -/
theorem exists_capped_opt_threshold {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 ≤ lam) (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 < p)
    (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ tauStar : ℕ, 1 ≤ tauStar ∧ tauStar ≤ deltaStar f p h_reach ∧
      IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsReactivePolicy (thresholdPolicy tauStar) ∧
      IsCappedReactivePolicy f p (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      (∀ tau ≥ 1, thresholdAvgCostFormula f p lam tauStar ≤
        thresholdAvgCostFormula f p lam tau) := by
  obtain ⟨tauStar, h1, hle, hmin, _⟩ := exists_min_thresholdAvgCostFormula h0 hf h_reach
  have hds : 1 ≤ deltaStar f p h_reach := deltaStar_pos h_reach hf0 hp
  have hle' : tauStar ≤ deltaStar f p h_reach := hle.trans (max_le hds le_rfl)
  exact ⟨tauStar, h1, hle', isOnlinePolicy_thresholdPolicy tauStar,
    isReactivePolicy_thresholdPolicy tauStar,
    isCappedReactivePolicy_thresholdPolicy_of_le_deltaStar h_reach hle',
    isThresholdPolicy_thresholdPolicy tauStar, hmin⟩

/-- Corollary 1 (`lemma:opt_threshold`, Eq. (14)) via any unimodal real extension `g` agreeing
with `thresholdAvgCostFormula f p lam` on positive integers: the global minimum over `tau ≥ 1` is
attained at `max 1 ⌊τ'⌋₊` or `⌈τ'⌉₊` (and at `⌊τ'⌋₊` or `⌈τ'⌉₊` whenever `1 ≤ τ'`). -/
theorem opt_threshold_of_unimodal_ext {f : ℕ → ℝ} {p lam : ℝ} {g : ℝ → ℝ}
    (heq : ∀ tau : ℕ, 1 ≤ tau → g tau = thresholdAvgCostFormula f p lam tau)
    {tau' : ℝ} (htau'_pos : 0 < tau')
    (hanti : AntitoneOn g (Set.Ioc 0 tau'))
    (hmono : MonotoneOn g (Set.Ici tau')) :
    ∃ tauStar ∈ ({max 1 ⌊tau'⌋₊, ⌈tau'⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1, thresholdAvgCostFormula f p lam tauStar ≤ thresholdAvgCostFormula f p lam tau := by
  let a := max 1 ⌊tau'⌋₊
  let b := ⌈tau'⌉₊
  have ha1 : 1 ≤ a := le_max_left 1 _
  have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.ceil_pos.mpr htau'_pos)
  have hle_b : tau' ≤ (b : ℝ) := Nat.le_ceil tau'
  have hmin : ∀ tau ≥ 1,
      min (thresholdAvgCostFormula f p lam a) (thresholdAvgCostFormula f p lam b) ≤
        thresholdAvgCostFormula f p lam tau := by
    intro tau htau
    rw [← heq a ha1, ← heq b hb1, ← heq tau htau]
    rcases le_or_gt tau a with hta | hat
    · rcases eq_or_lt_of_le hta with rfl | hlt_a
      · exact min_le_left _ _
      · have h2a : 2 ≤ a := by omega
        have hfl_ge : 1 ≤ ⌊tau'⌋₊ := by
          by_contra hlt1
          have hfl0 : ⌊tau'⌋₊ = 0 := by omega
          have ha_eq : a = 1 := by simp [a, hfl0]
          omega
        have ha_eq : a = ⌊tau'⌋₊ := max_eq_right hfl_ge
        have ha_le : (a : ℝ) ≤ tau' := by
          rw [ha_eq]
          exact Nat.floor_le htau'_pos.le
        have htau_pos : (0 : ℝ) < (tau : ℝ) := Nat.cast_pos.mpr htau
        have hle_real : (tau : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hta
        exact min_le_of_left_le (hanti ⟨htau_pos, hle_real.trans ha_le⟩ ⟨Nat.cast_pos.mpr ha1,
          ha_le⟩ hle_real)
    · have hfl_lt : ⌊tau'⌋₊ < tau := (le_max_right 1 ⌊tau'⌋₊).trans_lt hat
      have htau'_lt : tau' < (tau : ℝ) := Nat.lt_of_floor_lt hfl_lt
      have hb_le : b ≤ tau := Nat.ceil_le.mpr htau'_lt.le
      exact min_le_of_right_le
        (hmono hle_b (hle_b.trans (Nat.cast_le.mpr hb_le)) (Nat.cast_le.mpr hb_le))
  rcases le_total (thresholdAvgCostFormula f p lam a)
    (thresholdAvgCostFormula f p lam b) with hab | hba
  · refine ⟨a, Set.mem_insert _ _, ha1, fun tau htau ↦ ?_⟩
    simpa [min_eq_left hab] using hmin tau htau
  · refine ⟨b, Set.mem_insert_of_mem _ (Set.mem_singleton _), hb1, fun tau htau ↦ ?_⟩
    simpa [min_eq_right hba] using hmin tau htau

/-- Variant of `opt_threshold_of_unimodal_ext` when `1 ≤ tau'`: `tauStar ∈ {⌊tau'⌋₊, ⌈tau'⌉₊}`. -/
theorem opt_threshold_of_unimodal_ext_of_one_le {f : ℕ → ℝ} {p lam : ℝ} {g : ℝ → ℝ}
    (heq : ∀ tau : ℕ, 1 ≤ tau → g tau = thresholdAvgCostFormula f p lam tau)
    {tau' : ℝ} (htau'_ge : 1 ≤ tau')
    (hanti : AntitoneOn g (Set.Ioc 0 tau'))
    (hmono : MonotoneOn g (Set.Ici tau')) :
    ∃ tauStar ∈ ({⌊tau'⌋₊, ⌈tau'⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1, thresholdAvgCostFormula f p lam tauStar ≤ thresholdAvgCostFormula f p lam tau := by
  have hmax : max 1 ⌊tau'⌋₊ = ⌊tau'⌋₊ := max_eq_right (Nat.floor_pos.mpr htau'_ge)
  simpa [hmax] using opt_threshold_of_unimodal_ext heq (by linarith) hanti hmono

/-- Canonical piecewise-linear-numerator real extension of `thresholdAvgCostFormula` on `[1, ∞)`. -/
noncomputable def thresholdAvgCostRealExt (f : ℕ → ℝ) (p lam : ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  (lam * ((∑ t ∈ Finset.Icc 1 (n - 1), f t) + (x - (n : ℝ)) * f n) + p) /
    (lam * (x - 1) + 1)

theorem thresholdAvgCostRealExt_def (f : ℕ → ℝ) (p lam : ℝ) (x : ℝ) :
    thresholdAvgCostRealExt f p lam x =
      (lam * ((∑ t ∈ Finset.Icc 1 (⌊x⌋₊ - 1), f t) + (x - (⌊x⌋₊ : ℝ)) * f ⌊x⌋₊) + p) /
        (lam * (x - 1) + 1) := by
  rfl

@[simp]
theorem thresholdAvgCostRealExt_nat (f : ℕ → ℝ) (p lam : ℝ) (tau : ℕ) :
    thresholdAvgCostRealExt f p lam tau = thresholdAvgCostFormula f p lam tau := by
  rw [thresholdAvgCostRealExt_def, thresholdAvgCostFormula_def, Nat.floor_natCast]
  simp

private theorem thresholdAvgCostRealExt_eq_on_unit {f : ℕ → ℝ} (p lam : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : (n : ℝ) ≤ x) (hx2 : x ≤ (n : ℝ) + 1) :
    thresholdAvgCostRealExt f p lam x =
      (lam * ((∑ t ∈ Finset.Icc 1 (n - 1), f t) + (x - (n : ℝ)) * f n) + p) /
        (lam * (x - 1) + 1) := by
  rw [thresholdAvgCostRealExt_def]
  rcases eq_or_lt_of_le hx2 with rfl | hlt
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsum :
        ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), f t =
          (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t) + f (m + 1) := by
      simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) f
    rw [hsum]
    push_cast
    ring
  · have hfl : ⌊x⌋₊ = n :=
      (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) n])).mpr ⟨hx1, hlt⟩
    rw [hfl]

private theorem thresholdAvgCostRealExt_unit_sub {f : ℕ → ℝ} (p : ℝ) {lam : ℝ} (h0 : 0 ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx1 : (n : ℝ) ≤ x) (hxy : x ≤ y) (hy2 : y ≤ (n : ℝ) + 1) :
    thresholdAvgCostRealExt f p lam y - thresholdAvgCostRealExt f p lam x =
      lam * (y - x) * thresholdCostDiffNum f p lam n /
        ((lam * (x - 1) + 1) * (lam * (y - 1) + 1)) := by
  rw [thresholdAvgCostRealExt_eq_on_unit p lam hn hx1 (hxy.trans hy2),
    thresholdAvgCostRealExt_eq_on_unit p lam hn (hx1.trans hxy) hy2, thresholdCostDiffNum_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hdx : lam * (x - 1) + 1 ≠ 0 := by nlinarith
  have hdy : lam * (y - 1) + 1 ≠ 0 := by nlinarith
  field_simp
  ring

theorem thresholdAvgCostRealExt_unimodal {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 ≤ lam) (hf : Monotone f) (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ tauStar : ℕ, 1 ≤ tauStar ∧
      AntitoneOn (thresholdAvgCostRealExt f p lam) (Set.Icc 1 (tauStar : ℝ)) ∧
      MonotoneOn (thresholdAvgCostRealExt f p lam) (Set.Ici (tauStar : ℝ)) := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · intro x _ y _ _
      simp [thresholdAvgCostRealExt_def]
    · intro x _ y _ _
      simp [thresholdAvgCostRealExt_def]
  obtain ⟨tauStar, h1, _, hmin_nat, _⟩ := exists_min_thresholdAvgCostFormula h0 hf h_reach
  have hmono_diff := thresholdCostDiffNum_monotoneOn f p h0 hf
  have hdiff_star : 0 ≤ thresholdCostDiffNum f p lam tauStar := by
    by_contra hlt
    push Not at hlt
    have hlt' : thresholdAvgCostFormula f p lam (tauStar + 1) <
        thresholdAvgCostFormula f p lam tauStar :=
      thresholdAvgCostFormula_strictAntiOn_of_diff_neg hpos hf h1 hlt
        tauStar (tauStar + 1) h1 (Nat.lt_succ_self _) le_rfl
    linarith [hmin_nat (tauStar + 1) (by omega)]
  have hunit_anti : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ tauStar →
      AntitoneOn (thresholdAvgCostRealExt f p lam) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k hk1 hktau x hx y hy hxy
    have hkdiff : thresholdCostDiffNum f p lam k ≤ 0 := by
      by_contra hpos_diff
      push Not at hpos_diff
      have hlt_nat : thresholdAvgCostFormula f p lam k <
          thresholdAvgCostFormula f p lam tauStar :=
        thresholdAvgCostFormula_strictMonoOn_of_diff_pos hpos hf hk1 hpos_diff
          k tauStar le_rfl (by omega)
      linarith [hmin_nat k hk1]
    rw [← sub_nonpos, thresholdAvgCostRealExt_unit_sub p h0 hk1 hx.1 hxy hy.2]
    have hnum : lam * (y - x) * thresholdCostDiffNum f p lam k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 (sub_nonneg.mpr hxy)) hkdiff
    have hkreal : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hden : 0 < (lam * (x - 1) + 1) * (lam * (y - 1) + 1) := by
      have hx1 : 0 < lam * (x - 1) + 1 := by nlinarith [hx.1]
      have hy1 : 0 < lam * (y - 1) + 1 := by nlinarith [hy.1]
      exact mul_pos hx1 hy1
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  have hunit_mono : ∀ k : ℕ, tauStar ≤ k →
      MonotoneOn (thresholdAvgCostRealExt f p lam) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k htauk x hx y hy hxy
    have hk1 : 1 ≤ k := h1.trans htauk
    have hkdiff : 0 ≤ thresholdCostDiffNum f p lam k := hdiff_star.trans (hmono_diff h1 hk1 htauk)
    rw [← sub_nonneg, thresholdAvgCostRealExt_unit_sub p h0 hk1 hx.1 hxy hy.2]
    have hnum : 0 ≤ lam * (y - x) * thresholdCostDiffNum f p lam k :=
      mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hxy)) hkdiff
    have hkreal : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hden : 0 < (lam * (x - 1) + 1) * (lam * (y - 1) + 1) := by
      have hx1 : 0 < lam * (x - 1) + 1 := by nlinarith [hx.1]
      have hy1 : 0 < lam * (y - 1) + 1 := by nlinarith [hy.1]
      exact mul_pos hx1 hy1
    exact div_nonneg hnum hden.le
  refine ⟨tauStar, h1, ?_, ?_⟩
  · have hprefix : ∀ m : ℕ, 1 ≤ m → m ≤ tauStar →
        AntitoneOn (thresholdAvgCostRealExt f p lam) (Set.Icc 1 (m : ℝ)) := by
      intro m hm1 hmtau
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      clear hm1
      induction d with
      | zero =>
        intro x hx y hy hxy
        have hx1 : (1 : ℝ) ≤ x := hx.1
        have hy1 : y ≤ (1 : ℝ) := by simpa using hy.2
        have : x = y := le_antisymm hxy (hy1.trans hx1)
        subst this
        exact le_rfl
      | succ d ih =>
        have ih' := ih (by omega)
        have hstep := hunit_anti (d + 1) (by omega) (by omega)
        intro x hx y hy hxy
        have hxmax : x ≤ ((d + 1 : ℕ) : ℝ) + 1 := by push_cast at hx ⊢; linarith [hx.2]
        have hymax : y ≤ ((d + 1 : ℕ) : ℝ) + 1 := by push_cast at hy ⊢; linarith [hy.2]
        rcases le_total x ((d + 1 : ℕ) : ℝ) with hx1 | hx1
        · rcases le_total y ((d + 1 : ℕ) : ℝ) with hy1 | hy1
          · exact ih' ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
          · have h1' := ih' ⟨hx.1, hx1⟩ ⟨by norm_cast; omega, le_rfl⟩ hx1
            have h2' := hstep ⟨le_rfl, by linarith⟩ ⟨hy1, hymax⟩ hy1
            exact h2'.trans h1'
        · exact hstep ⟨hx1, hxmax⟩ ⟨hx1.trans hxy, hymax⟩ hxy
    exact hprefix tauStar h1 le_rfl
  · have hsuffix : ∀ d : ℕ,
        MonotoneOn (thresholdAvgCostRealExt f p lam)
          (Set.Icc (tauStar : ℝ) ((tauStar + d : ℕ) : ℝ)) := by
      intro d
      induction d with
      | zero =>
        intro x hx y hy hxy
        have hx1 : (tauStar : ℝ) ≤ x := hx.1
        have hy1 : y ≤ (tauStar : ℝ) := by simpa using hy.2
        have : x = y := le_antisymm hxy (hy1.trans hx1)
        subst this
        exact le_rfl
      | succ d ih =>
        have hstep := hunit_mono (tauStar + d) (Nat.le_add_right tauStar d)
        intro x hx y hy hxy
        have hxmax : x ≤ ((tauStar + d : ℕ) : ℝ) + 1 := by push_cast at hx ⊢; linarith [hx.2]
        have hymax : y ≤ ((tauStar + d : ℕ) : ℝ) + 1 := by push_cast at hy ⊢; linarith [hy.2]
        rcases le_total y ((tauStar + d : ℕ) : ℝ) with hy1 | hy1
        · exact ih ⟨hx.1, hxy.trans hy1⟩ ⟨hy.1, hy1⟩ hxy
        · rcases le_total x ((tauStar + d : ℕ) : ℝ) with hx1 | hx1
          · have h1' := ih ⟨hx.1, hx1⟩ ⟨by norm_cast; omega, le_rfl⟩ hx1
            have h2' := hstep ⟨le_rfl, by linarith⟩ ⟨hy1, hymax⟩ hy1
            exact h1'.trans h2'
          · exact hstep ⟨hx1, hxmax⟩ ⟨hy1, hymax⟩ hxy
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_ge y
    have hle_n : y ≤ ((tauStar + n : ℕ) : ℝ) := by
      have : y ≤ (n : ℝ) := hn
      have : (n : ℝ) ≤ ((tauStar + n : ℕ) : ℝ) := by norm_cast; omega
      linarith
    exact hsuffix n ⟨hx, hxy.trans hle_n⟩ ⟨hy, hle_n⟩ hxy

/-! ### Section VI-B, Example 1: Linear Staleness Cost (`example:linear`, Eq. (15)) -/

/-- Linear staleness cost function $f(\Delta) = \Delta$ (Example 1). -/
def linearStalenessCost (d : ℕ) : ℝ := (d : ℝ)

@[simp]
theorem linearStalenessCost_apply (d : ℕ) : linearStalenessCost d = (d : ℝ) := by rfl

theorem linearStalenessCost_zero : linearStalenessCost 0 = 0 := by simp

theorem linearStalenessCost_mono : Monotone linearStalenessCost := by
  intro a b hab
  exact Nat.cast_le.mpr hab

/-- Continuous average cost function
$\bar{C}^{\pi(x)} = \frac{\lambda x(x - 1) + 2p}{2(\lambda(x - 1) + 1)}$
for linear staleness cost $f(\Delta) = \Delta$ (Eq. (15)). -/
noncomputable def linearRealCost (p lam x : ℝ) : ℝ :=
  (lam * x * (x - 1) + 2 * p) / (2 * (lam * (x - 1) + 1))

theorem linearRealCost_def (p lam x : ℝ) :
    linearRealCost p lam x = (lam * x * (x - 1) + 2 * p) / (2 * (lam * (x - 1) + 1)) := by rfl

private theorem two_mul_sum_Icc_nat (tau : ℕ) :
    2 * ∑ t ∈ Finset.Icc 1 (tau - 1), t = tau * (tau - 1) := by
  induction tau with
  | zero => simp
  | succ tau ih =>
    cases tau with
    | zero => simp
    | succ m =>
      have hsum :
          ∑ t ∈ Finset.Icc 1 ((m + 1 + 1) - 1), t =
            (∑ t ∈ Finset.Icc 1 ((m + 1) - 1), t) + (m + 1) := by
        simpa [Nat.add_sub_cancel] using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) id
      rw [hsum, mul_add, ih]
      simp
      ring

theorem thresholdAvgCostFormula_linear (p lam : ℝ) (tau : ℕ) :
    thresholdAvgCostFormula linearStalenessCost p lam tau = linearRealCost p lam tau := by
  rw [thresholdAvgCostFormula_def, linearRealCost_def]
  have hsum : 2 * ∑ t ∈ Finset.Icc 1 (tau - 1), linearStalenessCost t =
      (tau : ℝ) * ((tau : ℝ) - 1) := by
    have hnat : ((2 * ∑ t ∈ Finset.Icc 1 (tau - 1), t : ℕ) : ℝ) =
        ((tau * (tau - 1) : ℕ) : ℝ) := congrArg Nat.cast (two_mul_sum_Icc_nat tau)
    cases tau with
    | zero => simp
    | succ m =>
      push_cast at hnat ⊢
      simpa [Nat.add_sub_cancel] using hnat
  have hsum' : ∑ t ∈ Finset.Icc 1 (tau - 1), linearStalenessCost t =
      (tau : ℝ) * ((tau : ℝ) - 1) / 2 := by linarith
  rw [hsum']
  field_simp

/-- Continuous optimal threshold
$\tau' = \frac{\sqrt{2p\lambda - \lambda + 1} + \lambda - 1}{\lambda}$
for linear staleness cost (Example 1). -/
noncomputable def linearOptRealThreshold (p lam : ℝ) : ℝ :=
  (Real.sqrt (2 * p * lam - lam + 1) + lam - 1) / lam

theorem linearOptRealThreshold_def (p lam : ℝ) :
    linearOptRealThreshold p lam = (Real.sqrt (2 * p * lam - lam + 1) + lam - 1) / lam := by rfl

theorem linearOptRealThreshold_pos {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p)
    (hstrict : 0 < p ∨ lam < 1) :
    0 < linearOptRealThreshold p lam := by
  rw [linearOptRealThreshold_def]
  apply div_pos _ h0
  have hsq : (1 - lam) ^ 2 < 2 * p * lam - lam + 1 := by
    have hrem : 0 < lam * (2 * p + (1 - lam)) := by
      rcases hstrict with hp' | h1'
      · exact mul_pos h0 (by linarith)
      · exact mul_pos h0 (by linarith)
    nlinarith
  have hlt : 1 - lam < Real.sqrt (2 * p * lam - lam + 1) := by
    calc
      1 - lam = Real.sqrt ((1 - lam) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr h1)).symm
      _ < Real.sqrt (2 * p * lam - lam + 1) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

theorem one_le_linearOptRealThreshold_iff {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 0 ≤ p) :
    1 ≤ linearOptRealThreshold p lam ↔ 1 / 2 ≤ p := by
  rw [linearOptRealThreshold_def, le_div_iff₀ h0, one_mul]
  have hrad : 0 ≤ 2 * p * lam - lam + 1 := by nlinarith
  constructor
  · intro h
    have hsq : 1 ≤ Real.sqrt (2 * p * lam - lam + 1) := by linarith
    have : 1 ≤ 2 * p * lam - lam + 1 := by
      calc
        (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (Real.sqrt (2 * p * lam - lam + 1)) ^ 2 := pow_le_pow_left₀ zero_le_one hsq 2
        _ = 2 * p * lam - lam + 1 := Real.sq_sqrt hrad
    nlinarith
  · intro hp2
    have : 1 ≤ 2 * p * lam - lam + 1 := by nlinarith
    have hsq : 1 ≤ Real.sqrt (2 * p * lam - lam + 1) := by
      simpa using Real.sqrt_le_sqrt this
    linarith

theorem hasDerivAt_linearRealCost (p lam x : ℝ) (hd : lam * (x - 1) + 1 ≠ 0) :
    HasDerivAt (linearRealCost p lam)
      (((lam * (x - 1) + 1) ^ 2 - (2 * p * lam - lam + 1)) / (2 * (lam * (x - 1) + 1) ^ 2)) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ lam * y * (y - 1) + 2 * p) (lam * (2 * x - 1)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ lam * y * (y - 1)) (lam * (2 * x - 1)) x := by
      have hpoly :
          (fun y : ℝ ↦ lam * y * (y - 1)) = ((fun y : ℝ ↦ lam * y ^ 2) - fun y : ℝ ↦ lam * y) := by
        ext y; dsimp only [Pi.sub_apply]; ring
      rw [hpoly]
      simpa [show lam * (2 * x) - lam = lam * (2 * x - 1) by ring] using
        ((hasDerivAt_pow 2 x).const_mul lam).sub ((hasDerivAt_id x).const_mul lam)
    simpa using h1.add_const (2 * p)
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * (lam * (y - 1) + 1)) (2 * lam) x := by
    have hpoly : (fun y : ℝ ↦ 2 * (lam * (y - 1) + 1)) =
        (fun y : ℝ ↦ (2 * lam) * y + (2 - 2 * lam)) := by
      ext y; ring
    rw [hpoly]
    simpa using ((hasDerivAt_id x).const_mul (2 * lam)).add_const (2 - 2 * lam)
  have hdiv := hnum.div hden (mul_ne_zero two_ne_zero hd)
  have heq :
      ((fun y : ℝ ↦ lam * y * (y - 1) + 2 * p) / fun y : ℝ ↦ 2 * (lam * (y - 1) + 1)) =
        linearRealCost p lam := by
    ext y; rfl
  rw [heq] at hdiv
  convert hdiv using 1
  field_simp
  ring

private theorem linearRealCost_sub_eq {p lam x y : ℝ}
    (hx : lam * (x - 1) + 1 ≠ 0) (hy : lam * (y - 1) + 1 ≠ 0) :
    linearRealCost p lam y - linearRealCost p lam x =
      (y - x) * ((lam * (x - 1) + 1) * (lam * (y - 1) + 1) - (2 * p * lam - lam + 1)) /
        (2 * (lam * (x - 1) + 1) * (lam * (y - 1) + 1)) := by
  rw [linearRealCost_def, linearRealCost_def]
  field_simp
  ring

theorem linearRealCost_antitoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) :
    AntitoneOn (linearRealCost p lam) (Set.Ioc 0 (linearOptRealThreshold p lam)) := by
  intro x hx y hy hxy
  have hux : 0 < lam * (x - 1) + 1 := by nlinarith [hx.1]
  have huy : 0 < lam * (y - 1) + 1 := by nlinarith [hy.1]
  have hrad : 0 ≤ 2 * p * lam - lam + 1 := by nlinarith
  have hsqrt_x : lam * (x - 1) + 1 ≤ Real.sqrt (2 * p * lam - lam + 1) := by
    have := (le_div_iff₀ h0).mp (hxy.trans hy.2)
    linarith
  have hsqrt_y : lam * (y - 1) + 1 ≤ Real.sqrt (2 * p * lam - lam + 1) := by
    have := (le_div_iff₀ h0).mp hy.2
    linarith
  have hprod : (lam * (x - 1) + 1) * (lam * (y - 1) + 1) ≤ 2 * p * lam - lam + 1 := by
    calc
      (lam * (x - 1) + 1) * (lam * (y - 1) + 1)
          ≤ Real.sqrt (2 * p * lam - lam + 1) * Real.sqrt (2 * p * lam - lam + 1) :=
        mul_le_mul hsqrt_x hsqrt_y huy.le (Real.sqrt_nonneg _)
      _ = 2 * p * lam - lam + 1 := Real.mul_self_sqrt hrad
  rw [← sub_nonpos, linearRealCost_sub_eq hux.ne' huy.ne']
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hprod))
    (by positivity)

theorem linearRealCost_monotoneOn {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p)
    (hstrict : 0 < p ∨ lam < 1) :
    MonotoneOn (linearRealCost p lam) (Set.Ici (linearOptRealThreshold p lam)) := by
  intro x hx y hy hxy
  have hrad_pos : 0 < 2 * p * lam - lam + 1 := by
    rcases hstrict with hp' | h1'
    · nlinarith
    · nlinarith
  have hsqrt_x : Real.sqrt (2 * p * lam - lam + 1) ≤ lam * (x - 1) + 1 := by
    have := (div_le_iff₀ h0).mp hx
    linarith
  have hsqrt_y : Real.sqrt (2 * p * lam - lam + 1) ≤ lam * (y - 1) + 1 := by
    have := (div_le_iff₀ h0).mp (hx.trans hxy)
    linarith
  have hux : 0 < lam * (x - 1) + 1 := (Real.sqrt_pos.mpr hrad_pos).trans_le hsqrt_x
  have huy : 0 < lam * (y - 1) + 1 := (Real.sqrt_pos.mpr hrad_pos).trans_le hsqrt_y
  have hprod : 2 * p * lam - lam + 1 ≤ (lam * (x - 1) + 1) * (lam * (y - 1) + 1) := by
    calc
      2 * p * lam - lam + 1
          = Real.sqrt (2 * p * lam - lam + 1) * Real.sqrt (2 * p * lam - lam + 1) :=
        (Real.mul_self_sqrt hrad_pos.le).symm
      _ ≤ (lam * (x - 1) + 1) * (lam * (y - 1) + 1) :=
        mul_le_mul hsqrt_x hsqrt_y (Real.sqrt_nonneg _) hux.le
  rw [← sub_nonneg, linearRealCost_sub_eq hux.ne' huy.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)) (by positivity)

theorem linear_opt_threshold_floor_ceil {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p)
    (hstrict : 0 < p ∨ lam < 1) :
    ∃ tauStar ∈ ({max 1 ⌊linearOptRealThreshold p lam⌋₊,
        ⌈linearOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1,
        thresholdAvgCostFormula linearStalenessCost p lam tauStar ≤
          thresholdAvgCostFormula linearStalenessCost p lam tau :=
  opt_threshold_of_unimodal_ext (fun tau _ ↦ (thresholdAvgCostFormula_linear p lam tau).symm)
    (linearOptRealThreshold_pos h0 h1 hp hstrict)
    (linearRealCost_antitoneOn h0 h1 hp)
    (linearRealCost_monotoneOn h0 h1 hp hstrict)

theorem linear_opt_threshold_floor_ceil_of_half_le {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hp : 1 / 2 ≤ p) :
    ∃ tauStar ∈ ({⌊linearOptRealThreshold p lam⌋₊,
        ⌈linearOptRealThreshold p lam⌉₊} : Set ℕ), 1 ≤ tauStar ∧
      ∀ tau ≥ 1,
        thresholdAvgCostFormula linearStalenessCost p lam tauStar ≤
          thresholdAvgCostFormula linearStalenessCost p lam tau :=
  opt_threshold_of_unimodal_ext_of_one_le
    (fun tau _ ↦ (thresholdAvgCostFormula_linear p lam tau).symm)
    ((one_le_linearOptRealThreshold_iff h0 h1 (by linarith)).mpr hp)
    (linearRealCost_antitoneOn h0 h1 (by linarith))
    (linearRealCost_monotoneOn h0 h1 (by linarith) (Or.inl (by linarith)))

/-- Small-update-cost counterexample (`0 ≤ p < f 1`) showing boundary clamping is needed: for
`f = linearStalenessCost`, `p = 1/4`, and `lam = 1/2`, the continuous minimizer
`τ' = Real.sqrt 3 - 1 ∈ (0, 1)` has `⌊τ'⌋₊ = 0`, whereas `max 1 ⌊τ'⌋₊ = 1` and `⌈τ'⌉₊ = 1`
give the unique optimal threshold `τ* = 1`. -/
theorem counterexample_small_p_floor_zero :
    linearOptRealThreshold (1 / 4) (1 / 2) = Real.sqrt 3 - 1 ∧
      0 < linearOptRealThreshold (1 / 4) (1 / 2) ∧
      linearOptRealThreshold (1 / 4) (1 / 2) < 1 ∧
      ⌊linearOptRealThreshold (1 / 4) (1 / 2)⌋₊ = 0 ∧
      max 1 ⌊linearOptRealThreshold (1 / 4) (1 / 2)⌋₊ = 1 ∧
      ⌈linearOptRealThreshold (1 / 4) (1 / 2)⌉₊ = 1 ∧
      ∀ tau ≥ 2,
        thresholdAvgCostFormula linearStalenessCost (1 / 4) (1 / 2) 1 <
          thresholdAvgCostFormula linearStalenessCost (1 / 4) (1 / 2) tau := by
  have heq : linearOptRealThreshold (1 / 4) (1 / 2) = Real.sqrt 3 - 1 := by
    rw [linearOptRealThreshold_def]
    have hnum : (2 : ℝ) * (1 / 4) * (1 / 2) - 1 / 2 + 1 = 3 / 4 := by norm_num
    rw [hnum, show (3 : ℝ) / 4 = 3 * (1 / 2) ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hpos : 0 < linearOptRealThreshold (1 / 4) (1 / 2) := by
    rw [heq]
    have : 1 < Real.sqrt 3 := by
      simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 3)
    linarith
  have hlt1 : linearOptRealThreshold (1 / 4) (1 / 2) < 1 := by
    rw [heq]
    have : Real.sqrt 3 < 2 := by
      calc
        Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hfl : ⌊linearOptRealThreshold (1 / 4) (1 / 2)⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt1
  have hce : ⌈linearOptRealThreshold (1 / 4) (1 / 2)⌉₊ = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using hpos, by simpa using hlt1.le⟩
  refine ⟨heq, hpos, hlt1, hfl, by rw [hfl]; simp, hce, ?_⟩
  intro tau htau
  have hdiff : 0 < thresholdCostDiffNum linearStalenessCost (1 / 4) (1 / 2) 1 := by
    rw [thresholdCostDiffNum_def]
    norm_num
  exact thresholdAvgCostFormula_strictMonoOn_of_diff_pos (by norm_num) linearStalenessCost_mono
    le_rfl hdiff 1 tau le_rfl htau

end Papers.arxiv_2204_14123
