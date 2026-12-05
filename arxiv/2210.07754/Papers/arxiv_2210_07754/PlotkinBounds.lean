module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07754.PlotkinCore

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Blocklength Plotkin Bounds for $q$-ary List-Decoding and List-Recovery

Formalizes the Plotkin upper bounds for $q$-ary list-decoding and list-recovery
(`arXiv:2210.07754`, under standard Lean axioms):

1. Approximately constant-weight, exact constant-weight, weight-unconstrained, and asymptotic
   zero-rate threshold Plotkin bounds for $q$-ary list-decoding (`plotkin_list_dec_qary`,
   `plotkin_list_dec_qary_const_wt`, `plotkin_list_dec_qary_unconstr`,
   `plotkin_qary_list_dec_card_le`, `listDecZeroRateThreshold_le_thresholdVal`,
   `plotkin_qary_list_dec_main`).
2. List-recovery Plotkin bounds via the unconditional concave threshold envelope
   (`plotkin_list_rec_upper`), conditionally under convexity of `gPoly`
   (`plotkin_list_rec_of_convexOn`), and an explicit probabilistic counterexample for `(3, 2, 3)`
   at $w = 5/6$ refuting the unmodified statement (`plotkin_list_rec_counterexample`).
3. Weight-unconstrained and asymptotic zero-rate threshold Plotkin bounds for list-recovery
   (`plotkin_list_rec_unconstr`, `plotkin_list_rec_card_le`,
   `listRecZeroRateThreshold_le_thresholdVal`, `plotkin_list_rec_main`).

## Source correspondence

* `sec-list-dec-qary-ub.tex`:
  * `\label{thm:plotkin-list-dec-qary}` (lines 19–43): `plotkin_list_dec_qary`.
  * `\label{cor:plotkin-list-dec-qary-const-wt}` (lines 294–311):
    `plotkin_list_dec_qary_const_wt`.
  * `\label{cor:plotkin-list-dec-qary-unconstr}` (lines 319–403):
    `plotkin_list_dec_qary_unconstr`.
* `list-dec-qary-and-list-rec.tex`:
  * `\label{thm:plotkin-qary-list-dec-main}` (lines 601–615):
    `plotkin_qary_list_dec_card_le`, `listDecZeroRateThreshold_le_thresholdVal`,
    `plotkin_qary_list_dec_main`.
  * `\label{thm:plotkin-list-rec-main}` (lines 717–730):
    `plotkin_list_rec_card_le`, `listRecZeroRateThreshold_le_thresholdVal`,
    `plotkin_list_rec_main`.
* `sec-list-rec-ub.tex`:
  * `\label{thm:plotkin-list-rec}` (lines 3–29): `plotkin_list_rec_upper`,
    `plotkin_list_rec_of_convexOn`, `plotkin_list_rec_counterexample`,
    `plotkin_list_rec_counterexample_witness`.
  * `\label{cor:plotkin-list-rec-unconstr}` (lines 132–172): `plotkin_list_rec_unconstr`.

## Formalization Notes

* `\label{thm:plotkin-list-rec}` (`sec-list-rec-ub.tex:3–29`) relies on global convexity of
  $g_{q,L,\ell}$ on $[0, 1]$, which fails for
  $(q, L, \ell) = (3, 3, 2)$.
  `plotkin_list_rec_counterexample` and `plotkin_list_rec_counterexample_witness` prove that
  for every $0 < \tau < 1/144$ and $0 < \varepsilon_1$ (inhabited inside
  $0 < \varepsilon_1 < 3\tau / (8 \mathrm{lip}(g_{3,3,2}))$), there exists a
  $(p_*(3,2,3,5/6) + \tau, 2, 3)_3$-list-recoverable code with list-recovery weights in
  $[n(5/6 - \varepsilon_1), n(5/6 + \varepsilon_1)]$ of cardinality at least
  $N(c, 3, M_0)$, refuting the unmodified bound. `plotkin_list_rec_upper` provides the
  unconditional concave-envelope repair (`thresholdUpperFun`, `plotkinApproxUpperM0`), and
  `plotkin_list_rec_of_convexOn` provides the conditional exact bound under convexity of
  `gPoly`.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set

private lemma threshold_mem_Icc_unit {q ℓ : ℕ} (hℓq : ℓ < q) :
    ((q - ℓ : ℕ) : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq0.le,
    (div_le_one hq0).mpr (by exact_mod_cast Nat.sub_le q ℓ)⟩

/-! ### 1. List-Decoding Plotkin Bounds -/

section ListDecodingPlotkin

/-- **Plotkin bound for $q$-ary list-decoding, approximately constant weight**. -/
theorem plotkin_list_dec_qary {n q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {w τ ε₁ : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) (hτ : 0 < τ) (hε₁ : 0 < ε₁)
    (hε₁_ub : ε₁ ≤ (L : ℝ) * τ / (8 * lipConstG q L 1))
    (C : Finset (Fin n → Fin q)) (hdec : IsListDecodable (thresholdFun q 1 L w + τ) L C)
    (hwt : ∀ x ∈ C,
      max 0 ((n : ℝ) * (w - ε₁)) ≤ (hammingWtDistinguished x : ℝ) ∧
      (hammingWtDistinguished x : ℝ) ≤
        min ((n : ℝ) * (w + ε₁)) ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / q))) :
    C.card < hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinApproxM0 q 1 L w τ ε₁) := by
  have hlip : 0 < lipConstG q L 1 := lipConstG_pos le_rfl (by omega) hL
  have hL0 : (0 : ℝ) < L := by positivity
  let a : ℝ := (1 / (L : ℝ)) * lipConstG q L 1 * ε₁
  let ε₄ : ℝ := (2 / (L : ℝ)) * lipConstG q L 1 * ε₁
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hε₄_pos : 0 < ε₄ := by dsimp only [ε₄]; positivity
  have hε_gap : a < ε₄ := by
    have h_eq : ε₄ = 2 * a := by dsimp only [a, ε₄]; ring
    linarith
  have hε₄_tau : ε₄ ≤ τ / 4 := by
    have h1 : (2 / (L : ℝ)) * lipConstG q L 1 * ε₁ ≤
        (2 / (L : ℝ)) * lipConstG q L 1 * ((L : ℝ) * τ / (8 * lipConstG q L 1)) :=
      mul_le_mul_of_nonneg_left hε₁_ub (by positivity)
    have h_eq : (2 / (L : ℝ)) * lipConstG q L 1 * ((L : ℝ) * τ / (8 * lipConstG q L 1)) =
        τ / 4 := by
      field_simp [hL0.ne', hlip.ne']; ring
    exact h1.trans_eq h_eq
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hw.1, hw.2.trans (threshold_mem_Icc_unit (by omega : 1 < q)).2⟩
  have hrec : IsListRecoverable (thresholdUpperFun q 1 L w + τ) 1 L C := by
    rw [thresholdUpperFun_one_eq_thresholdFun hq hw, isListRecoverable_one_iff_isListDecodable]
    exact hdec
  have hwt' : ∀ x ∈ C,
      (n : ℝ) * (w - ε₁) ≤ (listRecWt 1 x : ℝ) ∧ (listRecWt 1 x : ℝ) ≤ n * (w + ε₁) := by
    intro x hx
    rw [listRecWt_one_eq_hammingWtDistinguished (by omega : 1 ≤ q) x]
    exact ⟨(le_max_right 0 _).trans (hwt x hx).1, (hwt x hx).2.trans (min_le_left _ _)⟩
  have hfrac_eq : (thresholdUpperFun q 1 L w + ε₄) / (ε₄ - a) =
      thresholdUpperFun q 1 L w / a + 2 := by
    have hdiff : ε₄ - a = a := by dsimp only [a, ε₄]; ring
    have hdiv : ε₄ / a = 2 := by dsimp only [a, ε₄]; field_simp [hL0.ne', hlip.ne', hε₁.ne']
    rw [hdiff, add_div, hdiv]
  rw [← plotkinApproxUpperM0_one_eq_plotkinApproxM0 hq hw τ ε₁]
  refine plotkin_kernel_of_thresholdUpperFun hq le_rfl (by omega) hL hw_Icc hτ hε₁.le hε₄_pos
    hε_gap hε₄_tau C hrec hwt' (le_plotkinApproxUpperM0_left q 1 L w τ ε₁) ?_
  rw [hfrac_eq]
  exact le_plotkinApproxUpperM0_right q 1 L w τ ε₁

/-- **Plotkin bound for $q$-ary list-decoding, exact constant weight**. -/
theorem plotkin_list_dec_qary_const_wt {n q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {w τ : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) (hτ : 0 < τ)
    (C : Finset (Fin n → Fin q)) (hdec : IsListDecodable (thresholdFun q 1 L w + τ) L C)
    (hwt : ∀ x ∈ C, (hammingWtDistinguished x : ℝ) = (n : ℝ) * w) :
    C.card < hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinConstWtM0 q L w τ) := by
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hw.1, hw.2.trans (threshold_mem_Icc_unit (by omega : 1 < q)).2⟩
  have hrec : IsListRecoverable (thresholdUpperFun q 1 L w + τ) 1 L C := by
    rw [thresholdUpperFun_one_eq_thresholdFun hq hw, isListRecoverable_one_iff_isListDecodable]
    exact hdec
  have hwt' : ∀ x ∈ C,
      (n : ℝ) * (w - 0) ≤ (listRecWt 1 x : ℝ) ∧ (listRecWt 1 x : ℝ) ≤ n * (w + 0) := by
    intro x hx
    rw [listRecWt_one_eq_hammingWtDistinguished (by omega : 1 ≤ q) x, hwt x hx]
    simp
  have hε₄ : 0 < τ / 4 := by linarith
  have hε_gap : (1 / (L : ℝ)) * lipConstG q L 1 * 0 < τ / 4 := by simpa using hε₄
  refine plotkin_kernel_of_thresholdUpperFun hq le_rfl (by omega) hL hw_Icc hτ le_rfl hε₄
    hε_gap le_rfl C hrec hwt' (le_plotkinConstWtM0_left q L w τ) ?_
  have hfrac_eq : (thresholdUpperFun q 1 L w + τ / 4) /
      (τ / 4 - (1 / (L : ℝ)) * lipConstG q L 1 * 0) = 4 * thresholdFun q 1 L w / τ + 1 := by
    rw [thresholdUpperFun_one_eq_thresholdFun hq hw, mul_zero, sub_zero]
    field_simp [hτ.ne']
  rw [hfrac_eq]
  exact le_plotkinConstWtM0_right q L w τ

private lemma exists_hammingDist_const_le {n q : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) :
    ∃ u : Fin q, (hammingDist x (fun _ ↦ u) : ℝ) ≤ (n : ℝ) * (((q - 1 : ℕ) : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hsum : (∑ u : Fin q, (hammingDist x (fun _ ↦ u) : ℝ)) =
      (n : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    have hnat : ∑ u : Fin q, hammingDist x (fun _ ↦ u) = n * (q - 1) := by
      simp_rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ u : Fin q, (if x i ≠ u then 1 else 0)
        _ = ∑ i : Fin n, (Finset.univ.filter fun u : Fin q ↦ x i ≠ u).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ _i : Fin n, (q - 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin q))) (p := fun u : Fin q ↦ x i = u)
            have h1 : (Finset.univ.filter fun u : Fin q ↦ x i = u).card = 1 := by
              rw [Finset.card_eq_one]
              exact ⟨x i, by ext u; simp [eq_comm]⟩
            have hnot : (Finset.univ.filter fun u : Fin q ↦ x i ≠ u) =
                Finset.univ.filter (fun u : Fin q ↦ ¬ x i = u) := by rfl
            rw [hnot]
            rw [Finset.card_univ, Fintype.card_fin] at hpart
            omega
        _ = n * (q - 1) := by simp
    exact_mod_cast hnat
  by_contra! hgt
  have hlt : ∑ _u : Fin q, (n : ℝ) * (((q - 1 : ℕ) : ℝ) / q) <
      ∑ u : Fin q, (hammingDist x (fun _ ↦ u) : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hq⟩, Finset.mem_univ _⟩ fun u _ ↦ hgt u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hlhs : (q : ℝ) * ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / q)) = (n : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    field_simp [hq0.ne']
  linarith

private lemma one_le_plotkinUnconstrM0 {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 1 ≤ L)
    {τ : ℝ} (hτ : 0 < τ) : 1 ≤ plotkinUnconstrM0 q ℓ L τ := by
  have hthr_nn : 0 ≤ thresholdVal q ℓ L := by
    rw [thresholdVal_def]
    exact thresholdFun_nonneg hℓ1 hℓq hL (threshold_mem_Icc_unit hℓq)
  have hrhs : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q ℓ L / τ + 2) + 1 := by
    have hterm : 0 ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q ℓ L / τ + 2) :=
      by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (plotkinUnconstrM0 q ℓ L τ : ℝ) := by
    rw [plotkinUnconstrM0_def]
    exact hrhs.trans ((le_max_right _ _).trans (Nat.le_ceil _))
  exact_mod_cast hceil

/-- **Plotkin bound for $q$-ary list-decoding, weight unconstrained**. -/
theorem plotkin_list_dec_qary_unconstr {n q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {τ : ℝ} (hτ : 0 < τ)
    (C : Finset (Fin n → Fin q)) (hdec : IsListDecodable (thresholdVal q 1 L + τ) L C) :
    (C.card : ℝ) <
      (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ) := by
  have hlip : 0 < lipConstG q L 1 := lipConstG_pos le_rfl (by omega) hL
  have hM0_pos : 1 ≤ plotkinUnconstrM0 q 1 L τ :=
    one_le_plotkinUnconstrM0 le_rfl (by omega) (by omega) hτ
  let M : ℕ := hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ)
  have hM_pos : 1 ≤ M := hypergraphRamseyNum_pos (one_le_plotkinColorNum q L τ) hM0_pos
  have hL0 : (0 : ℝ) < L := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC_le : C.card ≤ 1 := by simpa [Fintype.card_pi] using C.card_le_univ
    have hq_ge : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hK_ge : (1 : ℝ) ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1 := by
      have hnn : 0 ≤ 4 * lipConstG q L 1 / ((L : ℝ) * τ) := by positivity
      linarith
    have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have h1 : (2 : ℝ) ≤ (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) := by nlinarith
    have hprod : (2 : ℝ) ≤ (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) * (M : ℝ) := by
      nlinarith
    have hC_real : (C.card : ℝ) ≤ 1 := by exact_mod_cast hC_le
    linarith
  have hn0 : (0 : ℝ) < n := by positivity
  let ε₁ : ℝ := (L : ℝ) * τ / (8 * lipConstG q L 1)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  let q_bound : ℝ := ((q - 1 : ℕ) : ℝ) / q
  have hq_bound_lt : q_bound < 1 := by
    have hq0 : (0 : ℝ) < q := by positivity
    dsimp only [q_bound]
    rw [div_lt_one hq0]
    exact_mod_cast (by omega : q - 1 < q)
  have hq_bound_nn : 0 ≤ q_bound := (threshold_mem_Icc_unit (by omega : 1 < q)).1
  let K₁ : ℕ := ⌊q_bound / (2 * ε₁)⌋₊ + 1
  have hK₁_lt : (K₁ : ℝ) < 4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1 := by
    have hfloor_le : (⌊q_bound / (2 * ε₁)⌋₊ : ℝ) ≤ q_bound / (2 * ε₁) :=
      Nat.floor_le (div_nonneg hq_bound_nn (by positivity))
    have hdiv_lt : q_bound / (2 * ε₁) < 1 / (2 * ε₁) :=
      div_lt_div_of_pos_right hq_bound_lt (by positivity)
    have hinv_eq : 1 / (2 * ε₁) = 4 * lipConstG q L 1 / ((L : ℝ) * τ) := by
      dsimp only [ε₁]; field_simp [hL0.ne', hτ.ne', hlip.ne']; ring
    push_cast [K₁]
    linarith
  let w_k : ℕ → ℝ := fun k ↦ min ((2 * (k : ℝ) + 1) * ε₁) q_bound
  have hw_k_mem : ∀ k : ℕ, w_k k ∈ Set.Icc (0 : ℝ) q_bound := fun k ↦
    ⟨le_min (by positivity) hq_bound_nn, min_le_right _ _⟩
  let Cku : Fin K₁ → Fin q → Finset (Fin n → Fin q) := fun k u ↦
    C.filter fun x ↦
      max 0 ((n : ℝ) * (w_k k.1 - ε₁)) ≤ (hammingDist x (fun _ ↦ u) : ℝ) ∧
      (hammingDist x (fun _ ↦ u) : ℝ) ≤ min ((n : ℝ) * (w_k k.1 + ε₁)) ((n : ℝ) * q_bound)
  have hC_cov : C ⊆ (Finset.univ : Finset (Fin K₁ × Fin q)).biUnion fun p ↦ Cku p.1 p.2 := by
    intro x hxC
    obtain ⟨u, hu_le⟩ := exists_hammingDist_const_le (by omega : 1 ≤ q) x
    let d : ℝ := (hammingDist x (fun _ ↦ u) : ℝ) / n
    have hd_nn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hd_le : d ≤ q_bound := (div_le_iff₀ hn0).mpr (by simpa [mul_comm] using hu_le)
    let k : ℕ := ⌊d / (2 * ε₁)⌋₊
    have hk_lt : k < K₁ := by
      have h1 : d / (2 * ε₁) ≤ q_bound / (2 * ε₁) :=
        div_le_div_of_nonneg_right hd_le (by positivity)
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)
    have hfloor_le : (k : ℝ) ≤ d / (2 * ε₁) := Nat.floor_le (div_nonneg hd_nn (by positivity))
    have hlt_floor : d / (2 * ε₁) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo_d : w_k k - ε₁ ≤ d := by
      have h1 : 2 * (k : ℝ) * ε₁ ≤ d := by
        have := mul_le_mul_of_nonneg_right hfloor_le (by positivity : 0 ≤ 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : w_k k ≤ (2 * (k : ℝ) + 1) * ε₁ := min_le_left _ _
      linarith
    have hhi_d : d ≤ w_k k + ε₁ := by
      have h1 : d < (2 * (k : ℝ) + 2) * ε₁ := by
        have := mul_lt_mul_of_pos_right hlt_floor (by positivity : 0 < 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : d ≤ q_bound + ε₁ := by linarith
      dsimp only [w_k]
      rw [min_add]
      exact le_min (by linarith) (by linarith)
    have hlo_n : max 0 ((n : ℝ) * (w_k k - ε₁)) ≤ (hammingDist x (fun _ ↦ u) : ℝ) := by
      refine max_le (Nat.cast_nonneg _) ?_
      have := mul_le_mul_of_nonneg_left hlo_d hn0.le
      rwa [show (n : ℝ) * d = (hammingDist x (fun _ ↦ u) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    have hhi_n : (hammingDist x (fun _ ↦ u) : ℝ) ≤
        min ((n : ℝ) * (w_k k + ε₁)) ((n : ℝ) * q_bound) := by
      refine le_min ?_ hu_le
      have := mul_le_mul_of_nonneg_left hhi_d hn0.le
      rwa [show (n : ℝ) * d = (hammingDist x (fun _ ↦ u) : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    refine Finset.mem_biUnion.mpr ⟨(⟨k, hk_lt⟩, u), Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hxC, hlo_n, hhi_n⟩
  have hslice_lt : ∀ (k : Fin K₁) (u : Fin q), (Cku k u).card < M := by
    intro k u
    let qSym : Fin q := ⟨q - 1, by omega⟩
    let perm : Fin n → Equiv.Perm (Fin q) := fun _ ↦ Equiv.swap u qSym
    let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight perm
    let C' : Finset (Fin n → Fin q) := (Cku k u).image fun x i ↦ perm i (x i)
    have hcard_eq : C'.card = (Cku k u).card :=
      Finset.card_image_of_injective _
        (show Function.Injective (fun (x : Fin n → Fin q) i ↦ perm i (x i)) from e.injective)
    have hw_Icc : w_k k.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hw_k_mem k.1).1, (hw_k_mem k.1).2.trans (threshold_mem_Icc_unit (by omega : 1 < q)).2⟩
    have hdec' : IsListDecodable (thresholdFun q 1 L (w_k k.1) + τ) L C' := by
      have hsub_C : Cku k u ⊆ C := Finset.filter_subset _ C
      have h1 := (hdec.subset hsub_C).image_coordPerm perm
      exact h1.anti (add_le_add (thresholdFun_le_thresholdVal le_rfl (by omega) hw_Icc) le_rfl)
    have hwt' : ∀ y ∈ C',
        max 0 ((n : ℝ) * (w_k k.1 - ε₁)) ≤ (hammingWtDistinguished y : ℝ) ∧
        (hammingWtDistinguished y : ℝ) ≤
          min ((n : ℝ) * (w_k k.1 + ε₁)) ((n : ℝ) * (((q - 1 : ℕ) : ℝ) / q)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hd_eq :
          hammingWtDistinguished (fun i ↦ perm i (x i)) = hammingDist x (fun _ ↦ u) := by
        rw [hammingWtDistinguished_eq_hammingDist (by omega : 1 ≤ q)]
        simp only [hammingDist, ne_eq, perm, qSym]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine not_congr ?_
        rw [← (Equiv.swap u ⟨q - 1, by omega⟩).eq_symm_apply]
        simp
      rw [hd_eq]
      exact (Finset.mem_filter.mp hx).2
    have hlt := plotkin_list_dec_qary hq hL (hw_k_mem k.1) hτ hε₁_pos le_rfl C' hdec' hwt'
    have hmono : hypergraphRamseyNum (plotkinColorNum q L τ) L
        (plotkinApproxM0 q 1 L (w_k k.1) τ ε₁) ≤ M :=
      hypergraphRamseyNum_mono (plotkinApproxM0_le_plotkinUnconstrM0 le_rfl (by omega)
        (by omega) hlip hw_Icc hτ)
    rw [← hcard_eq]
    exact hlt.trans_le hmono
  have hsum_le : (C.card : ℝ) ≤ ∑ p : Fin K₁ × Fin q, ((Cku p.1 p.2).card : ℝ) := by
    have hnat : C.card ≤ ∑ p : Fin K₁ × Fin q, (Cku p.1 p.2).card :=
      (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hne : (Finset.univ : Finset (Fin K₁ × Fin q)).Nonempty :=
    ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hsum_lt : ∑ p : Fin K₁ × Fin q, ((Cku p.1 p.2).card : ℝ) <
      ∑ _p : Fin K₁ × Fin q, (M : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ by exact_mod_cast hslice_lt p.1 p.2
  have hsum_rhs : ∑ _p : Fin K₁ × Fin q, (M : ℝ) = (q : ℝ) * (K₁ : ℝ) * (M : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hbound_lt : (q : ℝ) * (K₁ : ℝ) * (M : ℝ) <
      (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) * (M : ℝ) := by
    have hqM : 0 < (q : ℝ) * (M : ℝ) := by positivity
    calc (q : ℝ) * (K₁ : ℝ) * (M : ℝ)
      _ = ((q : ℝ) * (M : ℝ)) * (K₁ : ℝ) := by ring
      _ < ((q : ℝ) * (M : ℝ)) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) :=
          mul_lt_mul_of_pos_left hK₁_lt hqM
      _ = (q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) * (M : ℝ) := by ring
  linarith [hsum_le, hsum_lt, hsum_rhs, hbound_lt]

/-- Blocklength-independent cardinality bound for `(thresholdVal q 1 L + τ, L)_q`-list-decodable
codes. -/
theorem plotkin_qary_list_dec_card_le {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ M_star : ℕ, ∀ n : ℕ, ∀ C : Finset (Fin n → Fin q),
      IsListDecodable (thresholdVal q 1 L + τ) L C → C.card ≤ M_star := by
  refine ⟨⌊(q : ℝ) * (4 * lipConstG q L 1 / ((L : ℝ) * τ) + 1) *
    (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q 1 L τ) : ℝ)⌋₊, ?_⟩
  intro n C hdec
  exact Nat.le_floor (plotkin_list_dec_qary_unconstr hq hL hτ C hdec).le

end ListDecodingPlotkin

/-! ### 2. List-Recovery Plotkin Bounds (Envelope & Conditional) -/

section ListRecoveryPlotkin

/-- **Unconditional concave-envelope Plotkin bound for list-recovery**
(`\label{thm:plotkin-list-rec}` envelope repair): holds for all `2 ≤ q`, `1 ≤ ℓ < q`, `2 ≤ L`,
and `w ∈ [0, 1]` using `thresholdUpperFun` and `plotkinApproxUpperM0`. -/
theorem plotkin_list_rec_upper {n q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) {w τ ε₁ : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ) (hε₁ : 0 < ε₁)
    (hε₁_ub : ε₁ ≤ (L : ℝ) * τ / (8 * lipConstG q L ℓ)) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable (thresholdUpperFun q ℓ L w + τ) ℓ L C)
    (hwt : ∀ x ∈ C,
      (n : ℝ) * (w - ε₁) ≤ (listRecWt ℓ x : ℝ) ∧ (listRecWt ℓ x : ℝ) ≤ n * (w + ε₁)) :
    C.card <
      hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinApproxUpperM0 q ℓ L w τ ε₁) := by
  have hlip_nn : 0 ≤ lipConstG q L ℓ := lipConstG_nonneg q L ℓ
  have hlip : 0 < lipConstG q L ℓ := by
    rcases eq_or_lt_of_le hlip_nn with h0 | hpos
    · rw [← h0, mul_zero, div_zero] at hε₁_ub
      linarith
    · exact hpos
  have hL0 : (0 : ℝ) < L := by positivity
  let a : ℝ := (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁
  let ε₄ : ℝ := (2 / (L : ℝ)) * lipConstG q L ℓ * ε₁
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hε₄_pos : 0 < ε₄ := by dsimp only [ε₄]; positivity
  have hε_gap : a < ε₄ := by
    have h_eq : ε₄ = 2 * a := by dsimp only [a, ε₄]; ring
    linarith
  have hε₄_tau : ε₄ ≤ τ / 4 := by
    have h1 : (2 / (L : ℝ)) * lipConstG q L ℓ * ε₁ ≤
        (2 / (L : ℝ)) * lipConstG q L ℓ * ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) :=
      mul_le_mul_of_nonneg_left hε₁_ub (by positivity)
    have h_eq : (2 / (L : ℝ)) * lipConstG q L ℓ * ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) =
        τ / 4 := by
      field_simp [hL0.ne', hlip.ne']; ring
    exact h1.trans_eq h_eq
  have hfrac_eq : (thresholdUpperFun q ℓ L w + ε₄) / (ε₄ - a) =
      thresholdUpperFun q ℓ L w / a + 2 := by
    have hdiff : ε₄ - a = a := by dsimp only [a, ε₄]; ring
    have hdiv : ε₄ / a = 2 := by dsimp only [a, ε₄]; field_simp [hL0.ne', hlip.ne', hε₁.ne']
    rw [hdiff, add_div, hdiv]
  refine plotkin_kernel_of_thresholdUpperFun hq hℓ1 hℓq hL hw hτ hε₁.le hε₄_pos hε_gap
    hε₄_tau C hrec hwt (le_plotkinApproxUpperM0_left q ℓ L w τ ε₁) ?_
  rw [hfrac_eq]
  exact le_plotkinApproxUpperM0_right q ℓ L w τ ε₁

/-- **Conditional exact Plotkin bound for list-recovery**:
under the convexity hypothesis `ConvexOn ℝ (Set.Icc 0 1) (gPoly q L ℓ)`, `thresholdUpperFun`
and `plotkinApproxUpperM0` coincide with `thresholdFun` and `plotkinApproxM0`. -/
theorem plotkin_list_rec_of_convexOn {n q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ2 : 2 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ)) {w τ ε₁ : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ) (hε₁ : 0 < ε₁)
    (hε₁_ub : ε₁ ≤ (L : ℝ) * τ / (8 * lipConstG q L ℓ)) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable (thresholdFun q ℓ L w + τ) ℓ L C)
    (hwt : ∀ x ∈ C,
      (n : ℝ) * (w - ε₁) ≤ (listRecWt ℓ x : ℝ) ∧ (listRecWt ℓ x : ℝ) ≤ n * (w + ε₁)) :
    C.card < hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinApproxM0 q ℓ L w τ ε₁) := by
  have hminor : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) (gPoly q L ℓ) :=
    (Convex.isConvexMinorantOf_of_convex (convex_Icc (0 : ℝ) 1)).mpr
      ((Convex.isConvexMinorantOn_def (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) (gPoly q L ℓ)).mpr
        ⟨hconv, fun _ _ ↦ le_rfl⟩)
  have hle_env : gPoly q L ℓ w ≤ gPolyLowerEnv q L ℓ w := by
    rw [gPolyLowerEnv_apply]
    exact Convex.le_convexEnvelopeOf_of_mem hminor
      ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ hw)
  have henv_eq : gPolyLowerEnv q L ℓ w = gPoly q L ℓ w :=
    le_antisymm (gPolyLowerEnv_le_gPoly q L ℓ hw) hle_env
  have hthr_eq : thresholdUpperFun q ℓ L w = thresholdFun q ℓ L w := by
    rw [thresholdUpperFun_def, thresholdFun_def, henv_eq]
  have hm0_eq : plotkinApproxUpperM0 q ℓ L w τ ε₁ = plotkinApproxM0 q ℓ L w τ ε₁ := by
    rw [plotkinApproxUpperM0_def, plotkinApproxM0_def, hthr_eq]
  rw [← hm0_eq]
  refine plotkin_list_rec_upper hq (by omega) hℓq hL hw hτ hε₁ hε₁_ub C ?_ hwt
  rwa [hthr_eq]

end ListRecoveryPlotkin

/-! ### 3. Counterexample to Unmodified `thm:plotkin-list-rec` -/

section ListRecCounterexample

private lemma card_filter_comp_embedding_div {M k : ℕ} {α : Type*} [Fintype α]
    (hα : 0 < Fintype.card α) (f : Fin k ↪ Fin M) (P : (Fin k → α) → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f)).card : ℝ) /
        (Fintype.card (Fin M → α) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) ^ k := by
  classical
  let R := {r : Fin M // r ∉ Set.range f}
  let e : (Fin M → α) ≃ (Fin k → α) × (R → α) :=
    { toFun := fun u ↦ (u ∘ f, fun r ↦ u r.1)
      invFun := fun p r ↦
        if hr : ∃ i : Fin k, f i = r then p.1 hr.choose else p.2 ⟨r, hr⟩
      left_inv := fun u ↦ by
        ext r
        by_cases hr : ∃ i : Fin k, f i = r
        · simp only [hr, ↓reduceDIte, Function.comp_apply]
          exact congrArg u hr.choose_spec
        · simp only [hr, ↓reduceDIte]
      right_inv := fun ⟨g, h⟩ ↦ by
        ext i
        · have hr : ∃ j : Fin k, f j = f i := ⟨i, rfl⟩
          simp only [Function.comp_apply, hr, ↓reduceDIte]
          exact congrArg g (f.injective hr.choose_spec)
        · have hr : ¬ ∃ j : Fin k, f j = i.1 := fun ⟨j, hj⟩ ↦ i.2 ⟨j, hj⟩
          simp only [hr, ↓reduceDIte]
          rfl }
  have hfilter : (Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f)).card =
      (Finset.univ.filter P).card * (Fintype.card α) ^ Fintype.card R := by
    have hbij : (Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f)).card =
        (Finset.univ.filter fun p : (Fin k → α) × (R → α) ↦ P p.1).card :=
      Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu) (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ⟨e.symm p, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have he : e.symm p ∘ f = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
        rw [he]
        exact hp, e.apply_symm_apply p⟩)
    rw [hbij]
    have hprod : (Finset.univ.filter fun p : (Fin k → α) × (R → α) ↦ P p.1) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (R → α)) := by
      ext ⟨g, h⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun]
  have hcard_tot : Fintype.card (Fin M → α) =
      (Fintype.card α) ^ k * (Fintype.card α) ^ Fintype.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin]
  have hden1 : (Fintype.card α : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hα.ne')
  have hden2 : (Fintype.card α : ℝ) ^ Fintype.card R ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hα.ne')
  rw [hfilter, hcard_tot]
  push_cast
  field_simp [hden1, hden2]

private lemma sum_sq_sub_mean_le {β : Type*} [Fintype β] (hβ : 0 < Fintype.card β)
    (I : β → ℝ) (hI : ∀ b, 0 ≤ I b ∧ I b ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    let μ : ℝ := (∑ b : β, I b) / (Fintype.card β : ℝ)
    ∑ v : Fin m → β, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 ≤
      (m : ℝ) * (Fintype.card β : ℝ) ^ m / 4 := by
  classical
  intro μ
  let N : ℝ := (Fintype.card β : ℝ)
  have hN0 : 0 < N := by dsimp only [N]; positivity
  let g : β → ℝ := fun b ↦ I b - μ
  have hg_sum : ∑ b : β, g b = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : N * μ = ∑ b : β, I b := by
      dsimp only [μ, N]; exact mul_div_cancel₀ _ hN0.ne'
    linarith
  let hsplit : ∀ j : Fin m, (Fin m → β) ≃ β × ({i : Fin m // i ≠ j} → β) := fun j ↦
    { toFun := fun v ↦ (v j, fun i ↦ v i.1)
      invFun := fun p i ↦ if hi : i = j then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun v ↦ by
        ext i; by_cases hi : i = j <;> simp [hi]
      right_inv := fun ⟨b, w⟩ ↦ by
        ext i
        · simp
        · simp [i.2] }
  have hcross : ∀ j l : Fin m, j ≠ l →
      ∑ v : Fin m → β, g (v j) * g (v l) = 0 := fun j l hjl ↦ by
    rw [Fintype.sum_equiv (hsplit j) (fun v ↦ g (v j) * g (v l))
      (fun p ↦ g p.1 * g (p.2 ⟨l, hjl.symm⟩)) fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hg_sum, zero_mul]
  have hdiag : ∀ j : Fin m,
      ∑ v : Fin m → β, (g (v j)) ^ 2 = (∑ b : β, (g b) ^ 2) * N ^ (m - 1) := fun j ↦ by
    rw [Fintype.sum_equiv (hsplit j) (fun v ↦ (g (v j)) ^ 2)
      (fun p ↦ (g p.1) ^ 2) fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    have hcard_rest : Fintype.card ({i : Fin m // i ≠ j} → β) = (Fintype.card β) ^ (m - 1) := by
      rw [Fintype.card_fun, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ i ≠ j) = Finset.univ.erase j := by
        ext i; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow]
    rw [← Finset.mul_sum, mul_comm ((Fintype.card β : ℝ) ^ (m - 1)) _]
  have hexpand : ∑ v : Fin m → β, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 =
      ∑ j : Fin m, ∑ l : Fin m, ∑ v : Fin m → β, g (v j) * g (v l) := by
    have hsub : ∀ v : Fin m → β,
        (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 =
          ∑ j : Fin m, ∑ l : Fin m, g (v j) * g (v l) := fun v ↦ by
      have h1 : ∑ j : Fin m, I (v j) - (m : ℝ) * μ = ∑ j : Fin m, g (v j) := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [h1, sq, Finset.sum_mul_sum]
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  have hsum_eq : ∑ v : Fin m → β, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 =
      (m : ℝ) * (∑ b : β, (g b) ^ 2) * N ^ (m - 1) := by
    rw [hexpand]
    have hinner : ∀ j : Fin m,
        ∑ l : Fin m, ∑ v : Fin m → β, g (v j) * g (v l) =
          (∑ b : β, (g b) ^ 2) * N ^ (m - 1) := fun j ↦ by
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ hcross j l hlj.symm)
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      simpa [sq] using hdiag j
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar_le : ∑ b : β, (g b) ^ 2 ≤ N / 4 := by
    have hsq_le : ∀ b : β, (I b) ^ 2 ≤ I b := fun b ↦ by
      rw [sq]; exact mul_le_of_le_one_right (hI b).1 (hI b).2
    have hexp_g : ∑ b : β, (g b) ^ 2 = (∑ b : β, (I b) ^ 2) - N * μ ^ 2 := by
      have hterm : ∀ b : β, (g b) ^ 2 = (I b) ^ 2 - 2 * μ * I b + μ ^ 2 := fun b ↦ by
        dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmul : ∑ b : β, I b = N * μ := by
        dsimp only [μ, N]; exact (mul_div_cancel₀ _ hN0.ne').symm
      rw [hmul]; ring
    have h1 : (∑ b : β, (I b) ^ 2) - N * μ ^ 2 ≤ N * (μ * (1 - μ)) := by
      have hmul : ∑ b : β, I b = N * μ := by
        dsimp only [μ, N]; exact (mul_div_cancel₀ _ hN0.ne').symm
      have hsum_le : ∑ b : β, (I b) ^ 2 ≤ N * μ :=
        (Finset.sum_le_sum fun b _ ↦ hsq_le b).trans_eq hmul
      linarith
    have h2 : μ * (1 - μ) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
    have h3 : N * (μ * (1 - μ)) ≤ N / 4 := by nlinarith
    linarith [hexp_g, h1, h3]
  rw [hsum_eq]
  have hpow : N * N ^ (m - 1) = N ^ m := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_rhs => rw [hm1, pow_succ']
  calc (m : ℝ) * (∑ b : β, (g b) ^ 2) * N ^ (m - 1)
    _ ≤ (m : ℝ) * (N / 4) * N ^ (m - 1) := by gcongr
    _ = (m : ℝ) * (N * N ^ (m - 1)) / 4 := by ring
    _ = (m : ℝ) * N ^ m / 4 := by rw [hpow]

private lemma chebyshev_fin_pi_le {β : Type*} [Fintype β] (hβ : 0 < Fintype.card β)
    (I : β → ℝ) (hI : ∀ b, 0 ≤ I b ∧ I b ≤ 1) {m : ℕ} (hm : 1 ≤ m) {δ μ : ℝ} (hδ : 0 < δ)
    (hμ : μ = (∑ b : β, I b) / (Fintype.card β : ℝ)) :
    ((Finset.univ.filter fun v : Fin m → β ↦
        (m : ℝ) * δ ≤ |∑ j : Fin m, I (v j) - (m : ℝ) * μ|).card : ℝ) /
        (Fintype.card β : ℝ) ^ m ≤
      1 / (4 * δ ^ 2 * m) := by
  classical
  let bad := Finset.univ.filter fun v : Fin m → β ↦
    (m : ℝ) * δ ≤ |∑ j : Fin m, I (v j) - (m : ℝ) * μ|
  have hm_pos : (0 : ℝ) < m := by positivity
  have hN_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ m := by positivity
  have hsum_bad : (bad.card : ℝ) * ((m : ℝ) * δ) ^ 2 ≤
      ∑ v : Fin m → β, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 := by
    calc (bad.card : ℝ) * ((m : ℝ) * δ) ^ 2
      _ = ∑ _v ∈ bad, ((m : ℝ) * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hle : (m : ℝ) * δ ≤ |∑ j : Fin m, I (v j) - (m : ℝ) * μ| :=
            (Finset.mem_filter.mp hv).2
          have hsq := pow_le_pow_left₀ (by positivity) hle 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ v : Fin m → β, (∑ j : Fin m, I (v j) - (m : ℝ) * μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ sq_nonneg _
  have hvar := sum_sq_sub_mean_le hβ I hI m hm
  dsimp only at hvar
  rw [← hμ] at hvar
  have hmul : (bad.card : ℝ) * ((m : ℝ) * δ) ^ 2 ≤ (m : ℝ) * (Fintype.card β : ℝ) ^ m / 4 :=
    hsum_bad.trans hvar
  rw [div_le_div_iff₀ hN_pos (by positivity)]
  have h_eq : ((bad.card : ℝ) * (4 * δ ^ 2 * (m : ℝ))) * (m : ℝ) =
      4 * ((bad.card : ℝ) * ((m : ℝ) * δ) ^ 2) := by ring
  have h4 : (bad.card : ℝ) * (4 * δ ^ 2 * (m : ℝ)) ≤ (Fintype.card β : ℝ) ^ m := by
    have hmul4 :
        4 * ((bad.card : ℝ) * ((m : ℝ) * δ) ^ 2) ≤ (m : ℝ) * (Fintype.card β : ℝ) ^ m := by
      linarith
    rw [← h_eq] at hmul4
    exact le_of_mul_le_mul_right (hmul4.trans_eq (mul_comm _ _)) hm_pos
  linarith

private lemma ellPlur_two_fin3 (a b c : Fin 3) :
    ellPlur 2 ![a, b, c] = if a ≠ b ∧ a ≠ c ∧ b ≠ c then 2 else 3 := by
  split_ifs with h
  · have hinj : Function.Injective ![a, b, c] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hsurj : Function.Surjective ![a, b, c] :=
      Finite.injective_iff_surjective.mp hinj
    have hsc : ∀ d : Fin 3, symbolCount ![a, b, c] d = 1 := fun d ↦ by
      obtain ⟨i₀, hi₀⟩ := hsurj d
      rw [symbolCount_apply, Finset.card_eq_one]
      refine ⟨i₀, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi ↦ hinj (hi.trans hi₀.symm), fun hi ↦ hi ▸ hi₀⟩
    rw [ellPlur_def]
    apply le_antisymm
    · rw [topSum_def]
      refine Finset.sup_le fun S hS ↦ ?_
      rw [Finset.mem_powersetCard] at hS
      simp_rw [hsc]
      simp [hS.2]
    · have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have hle := sum_le_topSum h01 (symbolCount ![a, b, c])
      have hsum2 : ∑ d ∈ ({0, 1} : Finset (Fin 3)), symbolCount ![a, b, c] d = 2 := by
        rw [Finset.sum_pair (by decide), hsc 0, hsc 1]
      exact hsum2.symm.trans_le hle
  · have hsupp : (Finset.univ.filter fun d : Fin 3 ↦ symbolCount ![a, b, c] d ≠ 0).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun d : Fin 3 ↦ symbolCount ![a, b, c] d ≠ 0) ⊆
          {a, b, c} := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
          Finset.card_ne_zero] at hd
        obtain ⟨i, hi⟩ := hd
        rw [Finset.mem_filter] at hi
        fin_cases i <;> simp_all
      have hcard3 : ({a, b, c} : Finset (Fin 3)).card ≤ 2 := by
        by_cases hab : a = b
        · subst hab
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})]
          exact (Finset.card_insert_le a {c}).trans (by simp)
        · by_cases hac : a = c
          · subst hac
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
            exact (Finset.card_insert_le b {a}).trans (by simp)
          · have hbc : b = c := by tauto
            subst hbc
            rw [Finset.pair_eq_singleton]
            exact (Finset.card_insert_le a {b}).trans (by simp)
      exact (Finset.card_le_card hsub).trans hcard3
    rw [ellPlur_def, topSum_eq_sum_of_card_le (by omega) _ hsupp, sum_symbolCount]

private lemma thresholdFun_3_2_3_five_sixths :
    thresholdFun 3 2 3 (5 / 6) = 5 / 432 := by
  rw [thresholdFun_def, gPoly_def, fPoly_def]
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    ⟨fun x ↦ (x 0, x 1, x 2), fun p ↦ ![p.1, p.2.1, p.2.2],
      fun x ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hsum : ∑ x : Fin 3 → Fin 3,
      (ellPlur 2 x : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 (5 / 6) (x i) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (ellPlur 2 ![a, b, c] : ℝ) *
          (twoBlockDist 3 2 (5 / 6) a * twoBlockDist 3 2 (5 / 6) b *
            twoBlockDist 3 2 (5 / 6) c) := by
    rw [← Fintype.sum_equiv e.symm
      (fun p ↦ (ellPlur 2 ![p.1, p.2.1, p.2.2] : ℝ) *
        (twoBlockDist 3 2 (5 / 6) p.1 * twoBlockDist 3 2 (5 / 6) p.2.1 *
          twoBlockDist 3 2 (5 / 6) p.2.2))
      (fun x ↦ (ellPlur 2 x : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 (5 / 6) (x i))
      fun p ↦ by
        have he : e.symm p = ![p.1, p.2.1, p.2.2] := rfl
        have h0 : ![p.1, p.2.1, p.2.2] 0 = p.1 := rfl
        have h1 : ![p.1, p.2.1, p.2.2] 1 = p.2.1 := rfl
        have h2 : ![p.1, p.2.1, p.2.2] 2 = p.2.2 := rfl
        rw [he, Fin.prod_univ_three, h0, h1, h2]]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  simp_rw [ellPlur_two_fin3, Fin.sum_univ_three, twoBlockDist_apply]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ne_eq, Fin.ext_iff]
  norm_num

private def map4 : Fin 4 → Fin 3 := ![0, 0, 1, 2]

private lemma map4_lt_one_iff (a : Fin 4) : (map4 a : ℕ) < 1 ↔ (a : ℕ) < 2 := by
  fin_cases a <;> decide

private def codeword4 {M : ℕ} (m : ℕ) (u : Fin M → Fin m → Fin 4) (r : Fin M) :
    Fin (3 * m) → Fin 3 :=
  fun k ↦ if hk : k.1 < m then map4 (u r ⟨k.1, hk⟩) else 0

private lemma listRecWt_codeword4 {M m : ℕ} (u : Fin M → Fin m → Fin 4) (r : Fin M) :
    listRecWt 2 (codeword4 m u r) =
      2 * m + (Finset.univ.filter fun j : Fin m ↦ (u r j : ℕ) < 2).card := by
  rw [listRecWt_def]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin (3 * m) ↦ (codeword4 m u r k : ℕ) < 3 - 2)
    (p := fun k : Fin (3 * m) ↦ k.1 < m)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hpart1 : (Finset.univ.filter fun k : Fin (3 * m) ↦
      (codeword4 m u r k : ℕ) < 3 - 2 ∧ k.1 < m).card =
      (Finset.univ.filter fun j : Fin m ↦ (u r j : ℕ) < 2).card := by
    refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2.2⟩)
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j hj ↦ ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩)
    · have hk' := (Finset.mem_filter.mp hk).2
      have hk1 : (codeword4 m u r k : ℕ) < 1 := hk'.1
      have hkm : k.1 < m := hk'.2
      have hc : codeword4 m u r k = map4 (u r ⟨k.1, hkm⟩) := by
        dsimp only [codeword4]; simp [hkm]
      rw [hc, map4_lt_one_iff] at hk1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hc : codeword4 m u r ⟨j.1, by omega⟩ = map4 (u r j) := by
        dsimp only [codeword4]; simp [j.isLt]
      refine ⟨?_, j.isLt⟩
      rw [hc, show 3 - 2 = 1 by rfl, map4_lt_one_iff]
      exact hj
  have hpart2 : (Finset.univ.filter fun k : Fin (3 * m) ↦
      (codeword4 m u r k : ℕ) < 3 - 2 ∧ ¬ k.1 < m).card = 2 * m := by
    have heq : (Finset.univ.filter fun k : Fin (3 * m) ↦
        (codeword4 m u r k : ℕ) < 3 - 2 ∧ ¬ k.1 < m) =
        Finset.univ.filter fun k : Fin (3 * m) ↦ m ≤ k.1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; omega
      · intro hkm
        have hnot : ¬ k.1 < m := not_lt.mpr hkm
        have hc : codeword4 m u r k = 0 := by dsimp only [codeword4]; simp [hnot]
        exact ⟨by simp [hc], hnot⟩
    rw [heq]
    have hcard_fin : (Finset.univ.filter fun k : Fin (3 * m) ↦ m ≤ k.1).card =
        (Finset.univ : Finset (Fin (2 * m))).card :=
      Finset.card_bij (fun k _ ↦ ⟨k.1 - m, by have := k.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have hk₁' : m ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2
          have hk₂' : m ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2
          have hv : k₁.1 - m = k₂.1 - m := congrArg Fin.val h
          ext; omega)
        (fun j _ ↦ ⟨⟨m + j.1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by ext; dsimp only; omega⟩)
    exact hcard_fin.trans (by simp)
  omega

private lemma avgListRecRad_codeword4 {M m : ℕ} (u : Fin M → Fin m → Fin 4) (r₀ r₁ r₂ : Fin M) :
    avgListRecRad 2 ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] =
      ((Finset.univ.filter fun j : Fin m ↦
        map4 (u r₀ j) ≠ map4 (u r₁ j) ∧
        map4 (u r₀ j) ≠ map4 (u r₂ j) ∧
        map4 (u r₁ j) ≠ map4 (u r₂ j)).card : ℝ) / 3 := by
  rw [avgListRecRad_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (3 * m))))
    (p := fun k : Fin (3 * m) ↦ k.1 < m)
    (f := fun k : Fin (3 * m) ↦ 1 - (ellPlur 2 (fun s ↦
      ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k) : ℝ) / 3)
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (3 * m) ↦ ¬ k.1 < m),
      (1 - (ellPlur 2 (fun s ↦
        ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k) : ℝ) / 3) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
    have hconst : (fun s : Fin 3 ↦
        ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k) = ![0, 0, 0] := by
      ext s; fin_cases s <;> simp [codeword4, hnot]
    rw [hconst, ellPlur_two_fin3]
    norm_num
  have hpos : ∑ k ∈ Finset.univ.filter (fun k : Fin (3 * m) ↦ k.1 < m),
      (1 - (ellPlur 2 (fun s ↦
        ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k) : ℝ) / 3) =
      ((Finset.univ.filter fun j : Fin m ↦
        map4 (u r₀ j) ≠ map4 (u r₁ j) ∧
        map4 (u r₀ j) ≠ map4 (u r₂ j) ∧
        map4 (u r₁ j) ≠ map4 (u r₂ j)).card : ℝ) / 3 := by
    let e : ↥(Finset.univ.filter fun k : Fin (3 * m) ↦ k.1 < m) ≃ Fin m :=
      ⟨fun k ↦ ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩,
       fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Finset.sum_coe_sort]
    have hcon := Fintype.sum_equiv e
      (fun k : ↥(Finset.univ.filter fun k : Fin (3 * m) ↦ k.1 < m) ↦
        1 - (ellPlur 2 (fun s : Fin 3 ↦
          ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k.1) : ℝ) / 3)
      (fun j : Fin m ↦
        if map4 (u r₀ j) ≠ map4 (u r₁ j) ∧ map4 (u r₀ j) ≠ map4 (u r₂ j) ∧
            map4 (u r₁ j) ≠ map4 (u r₂ j)
        then (1 / 3 : ℝ) else 0)
      fun ⟨k, hk⟩ ↦ by
        have hkm : k.1 < m := (Finset.mem_filter.mp hk).2
        have hvec : (fun s : Fin 3 ↦
            ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] s k) =
            ![map4 (u r₀ ⟨k.1, hkm⟩), map4 (u r₁ ⟨k.1, hkm⟩), map4 (u r₂ ⟨k.1, hkm⟩)] := by
          ext s; fin_cases s <;> simp [codeword4, hkm]
        dsimp only
        have hek : e ⟨k, hk⟩ = ⟨k.1, hkm⟩ := rfl
        rw [hvec, ellPlur_two_fin3, hek]
        split_ifs <;> norm_num
    rw [hcon, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Probabilistic counterexample to the unmodified `thm:plotkin-list-rec`**
(`sec-list-rec-ub.tex:3–29`) at `(q, ℓ, L, w) = (3, 2, 3, 5/6)`: for every `0 < τ < 1/144` and
`0 < ε₁` (in particular for `0 < ε₁ < 3τ / (8 * lipConstG 3 3 2)`), there exists a
`(p_*(3,2,3,5/6) + τ, 2, 3)_3`-list-recoverable code with all list-recovery weights in
`[n(5/6 - ε₁), n(5/6 + ε₁)]` whose cardinality is at least
`hypergraphRamseyNum (plotkinColorNum 3 3 τ) 3 (plotkinApproxM0 3 2 3 (5/6) τ ε₁)`. -/
theorem plotkin_list_rec_counterexample {τ ε₁ : ℝ} (hτ : 0 < τ) (hτ_ub : τ < 1 / 144)
    (hε₁ : 0 < ε₁) :
    ∃ (n : ℕ) (C : Finset (Fin n → Fin 3)),
      1 ≤ n ∧
      IsListRecoverable (thresholdFun 3 2 3 (5 / 6) + τ) 2 3 C ∧
      (∀ x ∈ C, (n : ℝ) * (5 / 6 - ε₁) ≤ (listRecWt 2 x : ℝ) ∧
        (listRecWt 2 x : ℝ) ≤ (n : ℝ) * (5 / 6 + ε₁)) ∧
      hypergraphRamseyNum (plotkinColorNum 3 3 τ) 3 (plotkinApproxM0 3 2 3 (5 / 6) τ ε₁) ≤
        C.card := by
  classical
  let M₀ : ℕ := plotkinApproxM0 3 2 3 (5 / 6) τ ε₁
  let M : ℕ := hypergraphRamseyNum (plotkinColorNum 3 3 τ) 3 M₀
  have hthr_val : thresholdFun 3 2 3 (5 / 6) = 5 / 432 := thresholdFun_3_2_3_five_sixths
  have hM₀_pos : 1 ≤ M₀ := by
    have hthr_nn : 0 ≤ thresholdFun 3 2 3 (5 / 6) := by rw [hthr_val]; norm_num
    have hlip_nn : 0 ≤ lipConstG 3 3 2 := lipConstG_nonneg 3 3 2
    have hden_nn : 0 ≤ (1 / (3 : ℝ)) * lipConstG 3 3 2 * ε₁ := by positivity
    have hrhs : (1 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ) * (3 : ℝ) *
        (thresholdFun 3 2 3 (5 / 6) / ((1 / (3 : ℝ)) * lipConstG 3 3 2 * ε₁) + 2) + 1 := by
      have hdiv : 0 ≤ thresholdFun 3 2 3 (5 / 6) / ((1 / (3 : ℝ)) * lipConstG 3 3 2 * ε₁) :=
        div_nonneg hthr_nn hden_nn
      nlinarith
    exact_mod_cast hrhs.trans (le_plotkinApproxM0_right 3 2 3 (5 / 6) τ ε₁)
  have hM_pos : 1 ≤ M := hypergraphRamseyNum_pos (one_le_plotkinColorNum 3 3 τ) hM₀_pos
  let δ₃ : ℝ := 1 / 12 - 9 * τ
  have hδ₃_pos : 0 < δ₃ := by dsimp only [δ₃]; linarith
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (3 * ((M : ℝ) ^ 2 + 1)) by positivity)
    (show (3 / 8 : ℝ) < 1 by norm_num)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((M : ℝ) / (12 * ε₁ ^ 2))
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt (3 * (M : ℝ) ^ 3 / (4 * δ₃ ^ 2))
  let m : ℕ := max (max m₁ m₂) (max m₃ 1)
  have hm_pos : 1 ≤ m := le_trans (le_max_right m₃ 1) (le_max_right _ _)
  have hm_real : (0 : ℝ) < m := by positivity
  let α := Fin m → Fin 4
  have hα_pos : 0 < Fintype.card α := Fintype.card_pos
  let tot : ℝ := (Fintype.card (Fin M → α) : ℝ)
  have htot_pos : 0 < tot := by dsimp only [tot]; positivity
  let Bad₁ : Finset (Fin M → α) :=
    Finset.univ.filter fun u ↦ ∃ r₁ r₂ : Fin M, r₁ ≠ r₂ ∧ codeword4 m u r₁ = codeword4 m u r₂
  let Bad₂ : Finset (Fin M → α) :=
    Finset.univ.filter fun u ↦ ∃ r : Fin M,
      ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
        (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁))
  let Bad₃ : Finset (Fin M → α) :=
    Finset.univ.filter fun u ↦ ∃ r₀ r₁ r₂ : Fin M,
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      avgListRecRad 2 ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] ≤
        (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)
  have hBad₁_le : (Bad₁.card : ℝ) / tot < 1 / 3 := by
    let pairs : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hcov : Bad₁ ⊆ pairs.biUnion fun p ↦
        Finset.univ.filter fun u : Fin M → α ↦ codeword4 m u p.1 = codeword4 m u p.2 := by
      intro u hu
      obtain ⟨r₁, r₂, hne, heq⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hpair_bd : ∀ p ∈ pairs,
        ((Finset.univ.filter fun u : Fin M → α ↦
          codeword4 m u p.1 = codeword4 m u p.2).card : ℝ) / tot ≤ (3 / 8 : ℝ) ^ m := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      let f : Fin 2 ↪ Fin M :=
        ⟨![p.1, p.2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      let P : (Fin 2 → α) → Prop := fun g ↦ ∀ j : Fin m, map4 (g 0 j) = map4 (g 1 j)
      have hfilt_eq :
          (Finset.univ.filter fun u : Fin M → α ↦ codeword4 m u p.1 = codeword4 m u p.2) =
          Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change codeword4 m u p.1 = codeword4 m u p.2 ↔
          ∀ j : Fin m, map4 (u p.1 j) = map4 (u p.2 j)
        constructor
        · intro heq j
          have hk := congrFun heq ⟨j.1, by omega⟩
          simpa [codeword4, j.isLt] using hk
        · intro hall
          ext k
          dsimp only [codeword4]
          split_ifs with hk
          · exact congrArg Fin.val (hall ⟨k.1, hk⟩)
          · rfl
      rw [hfilt_eq, card_filter_comp_embedding_div hα_pos f P]
      let e2 : (Fin 2 → Fin m → Fin 4) ≃ (Fin m → Fin 4 × Fin 4) :=
        ⟨fun g j ↦ (g 0 j, g 1 j), fun w i j ↦ if i = 0 then (w j).1 else (w j).2,
          fun g ↦ by ext i j; fin_cases i <;> rfl, fun w ↦ by ext j <;> rfl⟩
      let S2 : Finset (Fin 4 × Fin 4) :=
        Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ map4 q.1 = map4 q.2
      have hS2_card : S2.card = 6 := by decide
      have hcard_P : (Finset.univ.filter P).card = 6 ^ m := by
        have hbij : (Finset.univ.filter P).card =
            (Fintype.piFinset fun _ : Fin m ↦ S2).card :=
          Finset.card_bij (fun g _ ↦ e2 g)
            (fun g hg ↦ Fintype.mem_piFinset.mpr fun j ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2 j⟩)
            (fun _ _ _ _ h ↦ e2.injective h)
            (fun w hw ↦ ⟨e2.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
              (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw j)).2⟩, e2.apply_symm_apply w⟩)
        rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hS2_card]
      have hcard_α : Fintype.card α = 4 ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hcard_P, hcard_α]
      push_cast
      rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow]
      norm_num
    have hsum_le : (Bad₁.card : ℝ) / tot ≤
        ∑ p ∈ pairs, ((Finset.univ.filter fun u : Fin M → α ↦
          codeword4 m u p.1 = codeword4 m u p.2).card : ℝ) / tot := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)) htot_pos.le
    have hpairs_le : (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hnat : pairs.card ≤ M * M :=
        (Finset.card_le_univ pairs).trans (by simp [Fintype.card_prod, Fintype.card_fin])
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hpow_le : (3 / 8 : ℝ) ^ m ≤ (3 / 8 : ℝ) ^ m₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    calc (Bad₁.card : ℝ) / tot
      _ ≤ ∑ _p ∈ pairs, (3 / 8 : ℝ) ^ m :=
          hsum_le.trans (Finset.sum_le_sum fun p hp ↦ hpair_bd p hp)
      _ = (pairs.card : ℝ) * (3 / 8 : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ 2 * (3 / 8 : ℝ) ^ m := mul_le_mul_of_nonneg_right hpairs_le (by positivity)
      _ ≤ (M : ℝ) ^ 2 * (3 / 8 : ℝ) ^ m₁ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ < ((M : ℝ) ^ 2 + 1) * (1 / (3 * ((M : ℝ) ^ 2 + 1))) := by
          have hpos1 : 0 < (3 / 8 : ℝ) ^ m₁ := by positivity
          nlinarith
      _ = 1 / 3 := by
          have hne : (M : ℝ) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hBad₂_le : (Bad₂.card : ℝ) / tot < 1 / 3 := by
    let I₀ : Fin 4 → ℝ := fun a ↦ if (a : ℕ) < 2 then 1 else 0
    have hI₀ : ∀ a, 0 ≤ I₀ a ∧ I₀ a ≤ 1 := fun a ↦ by
      dsimp only [I₀]; split_ifs <;> norm_num
    have hμ₀ : (1 / 2 : ℝ) = (∑ a : Fin 4, I₀ a) / (Fintype.card (Fin 4) : ℝ) := by
      rw [Fintype.card_fin, Fin.sum_univ_four]
      norm_num [I₀]
    have hcov : Bad₂ ⊆ (Finset.univ : Finset (Fin M)).biUnion fun r ↦
        Finset.univ.filter fun u : Fin M → α ↦
          ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
            (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁)) := by
      intro u hu
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩⟩
    have hr_bd : ∀ r : Fin M,
        ((Finset.univ.filter fun u : Fin M → α ↦
          ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
            (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁))).card : ℝ) /
          tot ≤ 1 / (36 * ε₁ ^ 2 * m) := by
      intro r
      let f : Fin 1 ↪ Fin M := ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      let P : (Fin 1 → α) → Prop := fun g ↦
        (m : ℝ) * (3 * ε₁) ≤ |∑ j : Fin m, I₀ (g 0 j) - (m : ℝ) * (1 / 2)|
      have hsub : (Finset.univ.filter fun u : Fin M → α ↦
          ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
            (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁))) ⊆
          Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f) := by
        intro u hu
        have hnot := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        change (m : ℝ) * (3 * ε₁) ≤ |∑ j : Fin m, I₀ (u r j) - (m : ℝ) * (1 / 2)|
        have hwt_eq : (listRecWt 2 (codeword4 m u r) : ℝ) =
            2 * (m : ℝ) + ∑ j : Fin m, I₀ (u r j) := by
          rw [listRecWt_codeword4, Nat.cast_add, Nat.cast_mul]
          have hsum_I₀ : ∑ j : Fin m, I₀ (u r j) =
              ((Finset.univ.filter fun j : Fin m ↦ (u r j : ℕ) < 2).card : ℝ) := by
            simp_rw [I₀, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_I₀]; norm_num
        rw [hwt_eq] at hnot
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        exact hnot ⟨by linarith, by linarith⟩
      have hcard_le : ((Finset.univ.filter fun u : Fin M → α ↦
          ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
            (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁))).card : ℝ) /
          tot ≤ ((Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f)).card : ℝ) / tot :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) htot_pos.le
      rw [card_filter_comp_embedding_div hα_pos f P] at hcard_le
      let e1 : (Fin 1 → Fin m → Fin 4) ≃ (Fin m → Fin 4) :=
        ⟨fun g ↦ g 0, fun v _ ↦ v, fun g ↦ by ext i j; fin_cases i; rfl, fun _ ↦ rfl⟩
      have hP_card : (Finset.univ.filter P).card =
          (Finset.univ.filter fun v : Fin m → Fin 4 ↦
            (m : ℝ) * (3 * ε₁) ≤ |∑ j : Fin m, I₀ (v j) - (m : ℝ) * (1 / 2)|).card :=
        Finset.card_bij (fun g _ ↦ e1 g)
          (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ _ _ h ↦ e1.injective h)
          (fun v hv ↦ ⟨e1.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hv).2⟩, e1.apply_symm_apply v⟩)
      have hcard_α : Fintype.card α = 4 ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hP_card, hcard_α, pow_one] at hcard_le
      have hcheb := chebyshev_fin_pi_le (Fintype.card_pos (α := Fin 4)) I₀ hI₀ hm_pos
        (show 0 < 3 * ε₁ by positivity) hμ₀
      push_cast at hcard_le
      have heq_rhs : (1 : ℝ) / (4 * (3 * ε₁) ^ 2 * (m : ℝ)) = 1 / (36 * ε₁ ^ 2 * (m : ℝ)) := by
        ring
      rw [Fintype.card_fin] at hcheb
      exact hcard_le.trans (hcheb.trans_eq heq_rhs)
    have hsum_le : (Bad₂.card : ℝ) / tot ≤
        ∑ r : Fin M, ((Finset.univ.filter fun u : Fin M → α ↦
          ¬ ((3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
            (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁))).card : ℝ) /
          tot := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)) htot_pos.le
    have hm_gt : (M : ℝ) / (12 * ε₁ ^ 2) < (m : ℝ) :=
      hm₂.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
    calc (Bad₂.card : ℝ) / tot
      _ ≤ ∑ _r : Fin M, (1 / (36 * ε₁ ^ 2 * m)) :=
          hsum_le.trans (Finset.sum_le_sum fun r _ ↦ hr_bd r)
      _ = (M : ℝ) / (36 * ε₁ ^ 2 * m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 / 3 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have h1 : (M : ℝ) < 12 * ε₁ ^ 2 * (m : ℝ) := by
            rw [div_lt_iff₀ (by positivity)] at hm_gt; linarith
          linarith
  have hBad₃_le : (Bad₃.card : ℝ) / tot < 1 / 3 := by
    let I₃ : Fin 4 × Fin 4 × Fin 4 → ℝ := fun t ↦
      if map4 t.1 ≠ map4 t.2.1 ∧ map4 t.1 ≠ map4 t.2.2 ∧ map4 t.2.1 ≠ map4 t.2.2 then 1 else 0
    have hI₃ : ∀ t, 0 ≤ I₃ t ∧ I₃ t ≤ 1 := fun t ↦ by
      dsimp only [I₃]; split_ifs <;> norm_num
    have hμ₃ : (3 / 16 : ℝ) = (∑ t : Fin 4 × Fin 4 × Fin 4, I₃ t) /
        (Fintype.card (Fin 4 × Fin 4 × Fin 4) : ℝ) := by
      have hcard64 : Fintype.card (Fin 4 × Fin 4 × Fin 4) = 64 := by decide
      have hsum12 : (∑ t : Fin 4 × Fin 4 × Fin 4, if
          map4 t.1 ≠ map4 t.2.1 ∧ map4 t.1 ≠ map4 t.2.2 ∧ map4 t.2.1 ≠ map4 t.2.2
          then (1 : ℕ) else 0) = 12 := by
        decide
      have hsum_r : ∑ t : Fin 4 × Fin 4 × Fin 4, I₃ t = 12 := by
        have hcast := congrArg (Nat.cast (R := ℝ)) hsum12
        push_cast at hcast
        simpa only [I₃, apply_ite (Nat.cast (R := ℝ)), Nat.cast_one, Nat.cast_zero] using hcast
      rw [hsum_r, hcard64]
      norm_num
    let triples : Finset (Fin M × Fin M × Fin M) :=
      Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    have hcov : Bad₃ ⊆ triples.biUnion fun t ↦
        Finset.univ.filter fun u : Fin M → α ↦
          avgListRecRad 2 ![codeword4 m u t.1, codeword4 m u t.2.1, codeword4 m u t.2.2] ≤
            (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ) := by
      intro u hu
      obtain ⟨r₀, r₁, r₂, h01, h02, h12, hrad⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨(r₀, r₁, r₂),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h02, h12⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrad⟩⟩
    have ht_bd : ∀ t ∈ triples,
        ((Finset.univ.filter fun u : Fin M → α ↦
          avgListRecRad 2 ![codeword4 m u t.1, codeword4 m u t.2.1, codeword4 m u t.2.2] ≤
            (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)).card : ℝ) / tot ≤
          1 / (4 * δ₃ ^ 2 * m) := by
      intro t ht
      obtain ⟨h01, h02, h12⟩ := (Finset.mem_filter.mp ht).2
      let f : Fin 3 ↪ Fin M :=
        ⟨![t.1, t.2.1, t.2.2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      let P : (Fin 3 → α) → Prop := fun g ↦
        (m : ℝ) * δ₃ ≤ |∑ j : Fin m, I₃ (g 0 j, g 1 j, g 2 j) - (m : ℝ) * (3 / 16)|
      have hsub : (Finset.univ.filter fun u : Fin M → α ↦
          avgListRecRad 2 ![codeword4 m u t.1, codeword4 m u t.2.1, codeword4 m u t.2.2] ≤
            (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)) ⊆
          Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f) := by
        intro u hu
        have hrad := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rw [avgListRecRad_codeword4, hthr_val] at hrad
        have hsum_I₃ : ∑ j : Fin m, I₃ (u t.1 j, u t.2.1 j, u t.2.2 j) =
            ((Finset.univ.filter fun j : Fin m ↦
              map4 (u t.1 j) ≠ map4 (u t.2.1 j) ∧
              map4 (u t.1 j) ≠ map4 (u t.2.2 j) ∧
              map4 (u t.2.1 j) ≠ map4 (u t.2.2 j)).card : ℝ) := by
          simp_rw [I₃, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        change (m : ℝ) * δ₃ ≤
          |∑ j : Fin m, I₃ (u t.1 j, u t.2.1 j, u t.2.2 j) - (m : ℝ) * (3 / 16)|
        rw [hsum_I₃]
        have hle_sum : ((Finset.univ.filter fun j : Fin m ↦
            map4 (u t.1 j) ≠ map4 (u t.2.1 j) ∧
            map4 (u t.1 j) ≠ map4 (u t.2.2 j) ∧
            map4 (u t.2.1 j) ≠ map4 (u t.2.2 j)).card : ℝ) ≤
            (m : ℝ) * (5 / 48 + 9 * τ) := by
          linarith
        have h_diff : (m : ℝ) * δ₃ = (m : ℝ) * (3 / 16) - (m : ℝ) * (5 / 48 + 9 * τ) := by
          dsimp only [δ₃]; ring
        have hneg : (m : ℝ) * δ₃ ≤
            -(((Finset.univ.filter fun j : Fin m ↦
              map4 (u t.1 j) ≠ map4 (u t.2.1 j) ∧
              map4 (u t.1 j) ≠ map4 (u t.2.2 j) ∧
              map4 (u t.2.1 j) ≠ map4 (u t.2.2 j)).card : ℝ) - (m : ℝ) * (3 / 16)) := by linarith
        exact hneg.trans (neg_le_abs _)
      have hcard_le : ((Finset.univ.filter fun u : Fin M → α ↦
          avgListRecRad 2 ![codeword4 m u t.1, codeword4 m u t.2.1, codeword4 m u t.2.2] ≤
            (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)).card : ℝ) / tot ≤
          ((Finset.univ.filter fun u : Fin M → α ↦ P (u ∘ f)).card : ℝ) / tot :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) htot_pos.le
      rw [card_filter_comp_embedding_div hα_pos f P] at hcard_le
      let e3 : (Fin 3 → Fin m → Fin 4) ≃ (Fin m → Fin 4 × Fin 4 × Fin 4) :=
        ⟨fun g j ↦ (g 0 j, g 1 j, g 2 j),
         fun w i j ↦ if i = 0 then (w j).1 else if i = 1 then (w j).2.1 else (w j).2.2,
         fun g ↦ by ext i j; fin_cases i <;> rfl, fun w ↦ by ext j <;> rfl⟩
      have hP_card : (Finset.univ.filter P).card =
          (Finset.univ.filter fun v : Fin m → Fin 4 × Fin 4 × Fin 4 ↦
            (m : ℝ) * δ₃ ≤ |∑ j : Fin m, I₃ (v j) - (m : ℝ) * (3 / 16)|).card :=
        Finset.card_bij (fun g _ ↦ e3 g)
          (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
          (fun _ _ _ _ h ↦ e3.injective h)
          (fun v hv ↦ ⟨e3.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hv).2⟩, e3.apply_symm_apply v⟩)
      have hcard_α : Fintype.card α = 4 ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hcard_prod : Fintype.card (Fin 4 × Fin 4 × Fin 4) = 64 := by decide
      rw [hP_card, hcard_α] at hcard_le
      have hcheb := chebyshev_fin_pi_le (Fintype.card_pos (α := Fin 4 × Fin 4 × Fin 4))
        I₃ hI₃ hm_pos hδ₃_pos hμ₃
      rw [hcard_prod] at hcheb
      have hpow64 : ((4 ^ m : ℕ) : ℝ) ^ 3 = (64 : ℝ) ^ m := by
        push_cast; rw [← pow_mul, mul_comm m 3, pow_mul]; norm_num
      rw [hpow64] at hcard_le
      exact hcard_le.trans (by simpa using hcheb)
    have hsum_le : (Bad₃.card : ℝ) / tot ≤
        ∑ t ∈ triples, ((Finset.univ.filter fun u : Fin M → α ↦
          avgListRecRad 2 ![codeword4 m u t.1, codeword4 m u t.2.1, codeword4 m u t.2.2] ≤
            (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)).card : ℝ) / tot := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)) htot_pos.le
    have htriples_le : (triples.card : ℝ) ≤ (M : ℝ) ^ 3 := by
      have hnat : triples.card ≤ M * (M * M) :=
        (Finset.card_le_univ triples).trans (by simp [Fintype.card_prod, Fintype.card_fin])
      simpa [pow_succ, mul_assoc] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hm_gt : 3 * (M : ℝ) ^ 3 / (4 * δ₃ ^ 2) < (m : ℝ) :=
      hm₃.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    calc (Bad₃.card : ℝ) / tot
      _ ≤ ∑ _t ∈ triples, (1 / (4 * δ₃ ^ 2 * m)) :=
          hsum_le.trans (Finset.sum_le_sum fun t ht ↦ ht_bd t ht)
      _ = (triples.card : ℝ) * (1 / (4 * δ₃ ^ 2 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ 3 * (1 / (4 * δ₃ ^ 2 * m)) :=
          mul_le_mul_of_nonneg_right htriples_le (by positivity)
      _ < 1 / 3 := by
          rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
          rw [div_lt_iff₀ (by positivity)] at hm_gt
          linarith
  have hunion_lt : ((Bad₁ ∪ Bad₂ ∪ Bad₃).card : ℝ) < tot := by
    have h1 : ((Bad₁ ∪ Bad₂ ∪ Bad₃).card : ℝ) ≤
        (Bad₁.card : ℝ) + (Bad₂.card : ℝ) + (Bad₃.card : ℝ) := by
      have hnat : (Bad₁ ∪ Bad₂ ∪ Bad₃).card ≤ Bad₁.card + Bad₂.card + Bad₃.card :=
        Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast hnat
    have hdiv_lt : ((Bad₁ ∪ Bad₂ ∪ Bad₃).card : ℝ) / tot < 1 := by
      calc ((Bad₁ ∪ Bad₂ ∪ Bad₃).card : ℝ) / tot
        _ ≤ (Bad₁.card : ℝ) / tot + (Bad₂.card : ℝ) / tot + (Bad₃.card : ℝ) / tot := by
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right h1 htot_pos.le
        _ < 1 / 3 + 1 / 3 + 1 / 3 := by linarith
        _ = 1 := by norm_num
    exact (div_lt_one htot_pos).mp hdiv_lt
  have hex_good : ∃ u : Fin M → α, u ∉ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    by_contra! hall
    have huniv : Finset.univ ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := fun u _ ↦ hall u
    have hle : tot ≤ ((Bad₁ ∪ Bad₂ ∪ Bad₃).card : ℝ) := by
      dsimp only [tot]; rw [← Finset.card_univ]; exact_mod_cast Finset.card_le_card huniv
    linarith
  obtain ⟨u, hu_good⟩ := hex_good
  have hu1 : u ∉ Bad₁ := fun h ↦ hu_good (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hu2 : u ∉ Bad₂ := fun h ↦ hu_good (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hu3 : u ∉ Bad₃ := fun h ↦ hu_good (Finset.mem_union_right _ h)
  have hinj : Function.Injective (codeword4 m u) := by
    intro r₁ r₂ heq
    by_contra hne
    exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, r₁, r₂, hne, heq⟩)
  have hwt : ∀ r : Fin M,
      (3 * (m : ℝ)) * (5 / 6 - ε₁) ≤ (listRecWt 2 (codeword4 m u r) : ℝ) ∧
        (listRecWt 2 (codeword4 m u r) : ℝ) ≤ (3 * (m : ℝ)) * (5 / 6 + ε₁) := by
    intro r
    by_contra hbad
    exact hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, r, hbad⟩)
  have hrad_gt : ∀ r₀ r₁ r₂ : Fin M, r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ →
      (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ) <
        avgListRecRad 2 ![codeword4 m u r₀, codeword4 m u r₁, codeword4 m u r₂] := by
    intro r₀ r₁ r₂ h01 h02 h12
    by_contra! hbad
    exact hu3 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, r₀, r₁, r₂, h01, h02, h12, hbad⟩)
  let C : Finset (Fin (3 * m) → Fin 3) := Finset.univ.image (codeword4 m u)
  refine ⟨3 * m, C, by omega, ?_, ?_, ?_⟩
  · rw [isListRecoverable_iff]
    intro Y
    by_contra! hge
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    let eS : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard] : Fintype.card S = 3)).symm
    have hmemS : ∀ i : Fin 3, (eS i).1 ∈ C ∩ listRecBallReal Y (((3 * m : ℕ) : ℝ) *
        (thresholdFun 3 2 3 (5 / 6) + τ)) := fun i ↦ hSsub (eS i).2
    have hex_r : ∀ i : Fin 3, ∃ r : Fin M, codeword4 m u r = (eS i).1 := fun i ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_of_mem_inter_left (hmemS i))
      exact ⟨r, hr⟩
    choose r hr using hex_r
    have hr_inj : Function.Injective r := fun i j hij ↦ by
      have h1 : (eS i).1 = (eS j).1 := by rw [← hr i, ← hr j, hij]
      exact eS.injective (Subtype.ext h1)
    have hrad := hrad_gt (r 0) (r 1) (r 2) (hr_inj.ne (by decide)) (hr_inj.ne (by decide))
      (hr_inj.ne (by decide))
    let xs : Fin 3 → Fin (3 * m) → Fin 3 := fun i ↦ (eS i).1
    have hxs_eq : ![codeword4 m u (r 0), codeword4 m u (r 1), codeword4 m u (r 2)] = xs := by
      ext i k; fin_cases i <;> simp [xs, hr]
    rw [hxs_eq] at hrad
    have hle := avgListRecRad_le_avg_listRecDist (by omega : 0 < 3) xs Y
    have hdist_le : ∀ i : Fin 3, (listRecDist (xs i) Y : ℝ) ≤
        ((3 * m : ℕ) : ℝ) * (thresholdFun 3 2 3 (5 / 6) + τ) := fun i ↦
      mem_listRecBallReal.mp (Finset.mem_of_mem_inter_right (hmemS i))
    have hsum_le : (∑ i : Fin 3, (listRecDist (xs i) Y : ℝ)) / 3 ≤
        (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ) := by
      calc (∑ i : Fin 3, (listRecDist (xs i) Y : ℝ)) / 3
        _ ≤ (∑ _i : Fin 3, (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ)) / 3 :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ by
              simpa [Nat.cast_mul] using hdist_le i) (by norm_num)
        _ = (3 * (m : ℝ)) * (thresholdFun 3 2 3 (5 / 6) + τ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    linarith [hrad, hle, hsum_le]
  · intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    simpa [Nat.cast_mul] using hwt r
  · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

/-- Unconditional joint-hypothesis witness showing non-vacuity of `plotkin_list_rec_counterexample`
inside the paper's `0 < ε₁ < L * τ / (8 * lipConstG q L ℓ)` regime. -/
theorem plotkin_list_rec_counterexample_witness :
    ∃ (τ ε₁ : ℝ) (n : ℕ) (C : Finset (Fin n → Fin 3)),
      0 < τ ∧ τ < 1 / 144 ∧ 0 < ε₁ ∧ ε₁ < (3 : ℝ) * τ / (8 * lipConstG 3 3 2) ∧
      1 ≤ n ∧ IsListRecoverable (thresholdFun 3 2 3 (5 / 6) + τ) 2 3 C ∧
      (∀ x ∈ C, (n : ℝ) * (5 / 6 - ε₁) ≤ (listRecWt 2 x : ℝ) ∧
        (listRecWt 2 x : ℝ) ≤ (n : ℝ) * (5 / 6 + ε₁)) ∧
      hypergraphRamseyNum (plotkinColorNum 3 3 τ) 3 (plotkinApproxM0 3 2 3 (5 / 6) τ ε₁) ≤
        C.card := by
  obtain ⟨n, C, hn, hrec, hwt, hcard⟩ :=
    plotkin_list_rec_counterexample (τ := 1 / 288) (ε₁ := 1 / 2000)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1 / 288, 1 / 2000, n, C, by norm_num, by norm_num, by norm_num, ?_, hn, hrec, hwt, hcard⟩
  rw [lipConstG_ternary_counterexample.2.1]; norm_num

end ListRecCounterexample

/-! ### 4. Weight-Unconstrained and Zero-Rate List-Recovery Plotkin Bounds -/

section ListRecoveryMain

/-- **Plotkin bound for list-recovery, weight unconstrained**. -/
theorem plotkin_list_rec_unconstr {n q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ + 1 ≤ L) {τ : ℝ} (hτ : 0 < τ) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable (thresholdVal q ℓ L + τ) ℓ L C) :
    (C.card : ℝ) <
      (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) *
        (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ) := by
  have hlip : 0 < lipConstG q L ℓ := lipConstG_pos hℓ1 hℓq hL
  have hL2 : 2 ≤ L := by omega
  have hM0_pos : 1 ≤ plotkinUnconstrM0 q ℓ L τ :=
    one_le_plotkinUnconstrM0 hℓ1 hℓq (by omega) hτ
  let M : ℕ := hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ)
  have hM_pos : 1 ≤ M := hypergraphRamseyNum_pos (one_le_plotkinColorNum q L τ) hM0_pos
  have hL0 : (0 : ℝ) < L := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC_le : C.card ≤ 1 := by simpa [Fintype.card_pi] using C.card_le_univ
    have hK_gt : (1 : ℝ) < 4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1 := by
      have hpos : 0 < 4 * lipConstG q L ℓ / ((L : ℝ) * τ) := by positivity
      linarith
    have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have hprod : (1 : ℝ) < (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) * (M : ℝ) := by nlinarith
    exact lt_of_le_of_lt (by exact_mod_cast hC_le) hprod
  have hn0 : (0 : ℝ) < n := by positivity
  let ε₁ : ℝ := (L : ℝ) * τ / (8 * lipConstG q L ℓ)
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  let K₁ : ℕ := ⌊(1 : ℝ) / (2 * ε₁)⌋₊ + 1
  have hK₁_le : (K₁ : ℝ) ≤ 4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1 := by
    have hfloor_le : (⌊(1 : ℝ) / (2 * ε₁)⌋₊ : ℝ) ≤ 1 / (2 * ε₁) := Nat.floor_le (by positivity)
    have hinv_eq : 1 / (2 * ε₁) = 4 * lipConstG q L ℓ / ((L : ℝ) * τ) := by
      dsimp only [ε₁]; field_simp [hL0.ne', hτ.ne', hlip.ne']; ring
    push_cast [K₁]
    linarith
  let w_k : ℕ → ℝ := fun k ↦ min ((2 * (k : ℝ) + 1) * ε₁) 1
  have hw_k_mem : ∀ k : ℕ, w_k k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  let Ck : Fin K₁ → Finset (Fin n → Fin q) := fun k ↦
    C.filter fun x ↦
      (n : ℝ) * (w_k k.1 - ε₁) ≤ (listRecWt ℓ x : ℝ) ∧
      (listRecWt ℓ x : ℝ) ≤ (n : ℝ) * (w_k k.1 + ε₁)
  have hC_cov : C ⊆ (Finset.univ : Finset (Fin K₁)).biUnion Ck := by
    intro x hxC
    let d : ℝ := (listRecWt ℓ x : ℝ) / n
    have hd_nn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn0.le
    have hd_le : d ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast listRecWt_le ℓ x)
    let k : ℕ := ⌊d / (2 * ε₁)⌋₊
    have hk_lt : k < K₁ := by
      have h1 : d / (2 * ε₁) ≤ 1 / (2 * ε₁) := div_le_div_of_nonneg_right hd_le (by positivity)
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)
    have hfloor_le : (k : ℝ) ≤ d / (2 * ε₁) := Nat.floor_le (div_nonneg hd_nn (by positivity))
    have hlt_floor : d / (2 * ε₁) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo_d : w_k k - ε₁ ≤ d := by
      have h1 : 2 * (k : ℝ) * ε₁ ≤ d := by
        have := mul_le_mul_of_nonneg_right hfloor_le (by positivity : 0 ≤ 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : w_k k ≤ (2 * (k : ℝ) + 1) * ε₁ := min_le_left _ _
      linarith
    have hhi_d : d ≤ w_k k + ε₁ := by
      have h1 : d < (2 * (k : ℝ) + 2) * ε₁ := by
        have := mul_lt_mul_of_pos_right hlt_floor (by positivity : 0 < 2 * ε₁)
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2 : d ≤ 1 + ε₁ := by linarith
      dsimp only [w_k]
      rw [min_add]
      exact le_min (by linarith) (by linarith)
    have hlo_n : (n : ℝ) * (w_k k - ε₁) ≤ (listRecWt ℓ x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlo_d hn0.le
      rwa [show (n : ℝ) * d = (listRecWt ℓ x : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    have hhi_n : (listRecWt ℓ x : ℝ) ≤ (n : ℝ) * (w_k k + ε₁) := by
      have := mul_le_mul_of_nonneg_left hhi_d hn0.le
      rwa [show (n : ℝ) * d = (listRecWt ℓ x : ℝ) by
        dsimp only [d]; exact mul_div_cancel₀ _ hn0.ne'] at this
    refine Finset.mem_biUnion.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hxC, hlo_n, hhi_n⟩
  have hslice_lt : ∀ k : Fin K₁, (Ck k).card < M := by
    intro k
    have hrec_k : IsListRecoverable (thresholdUpperFun q ℓ L (w_k k.1) + τ) ℓ L (Ck k) :=
      (hrec.subset (Finset.filter_subset _ _)).anti
        (add_le_add (thresholdUpperFun_le_thresholdVal (L := L) hℓ1 hℓq (hw_k_mem k.1)) le_rfl)
    have hlt := plotkin_list_rec_upper hq hℓ1 hℓq hL2 (hw_k_mem k.1) hτ hε₁_pos le_rfl (Ck k)
      hrec_k fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have hmono : hypergraphRamseyNum (plotkinColorNum q L τ) L
        (plotkinApproxUpperM0 q ℓ L (w_k k.1) τ ε₁) ≤ M :=
      hypergraphRamseyNum_mono (plotkinApproxUpperM0_le_plotkinUnconstrM0 hℓ1 hℓq
        (by omega) hlip (hw_k_mem k.1) hτ)
    exact hlt.trans_le hmono
  have hsum_le : (C.card : ℝ) ≤ ∑ k : Fin K₁, ((Ck k).card : ℝ) := by
    have hnat : C.card ≤ ∑ k : Fin K₁, (Ck k).card :=
      (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hne : (Finset.univ : Finset (Fin K₁)).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ k : Fin K₁, ((Ck k).card : ℝ) < ∑ _k : Fin K₁, (M : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ by exact_mod_cast hslice_lt k
  have hsum_rhs : ∑ _k : Fin K₁, (M : ℝ) = (K₁ : ℝ) * (M : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbound_le : (K₁ : ℝ) * (M : ℝ) ≤ (4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right hK₁_le (Nat.cast_nonneg _)
  linarith [hsum_le, hsum_lt, hsum_rhs, hbound_le]

/-- Blocklength-independent cardinality bound for `(thresholdVal q ℓ L + τ, ℓ, L)_q`-list-
recoverable codes. -/
theorem plotkin_list_rec_card_le {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ M_star : ℕ, ∀ n : ℕ, ∀ C : Finset (Fin n → Fin q),
      IsListRecoverable (thresholdVal q ℓ L + τ) ℓ L C → C.card ≤ M_star := by
  by_cases hLℓ : L ≤ ℓ
  · refine ⟨L, fun _ _ hrec ↦ ?_⟩
    have hp0 : 0 ≤ thresholdVal q ℓ L + τ := by
      have hthr_nn : 0 ≤ thresholdVal q ℓ L := by
        rw [thresholdVal_def]
        exact thresholdFun_nonneg hℓ1 hℓq (by omega) (threshold_mem_Icc_unit hℓq)
      linarith
    exact (hrec.card_lt_of_le_ell hp0 hLℓ hℓq.le).le
  · push Not at hLℓ
    refine ⟨⌊(4 * lipConstG q L ℓ / ((L : ℝ) * τ) + 1) *
      (hypergraphRamseyNum (plotkinColorNum q L τ) L (plotkinUnconstrM0 q ℓ L τ) : ℝ)⌋₊, ?_⟩
    intro n C hrec
    exact Nat.le_floor (plotkin_list_rec_unconstr hq hℓ1 hℓq hLℓ hτ C hrec).le

/-- **List-recovery zero-rate threshold upper bound**:
`listRecZeroRateThreshold q ℓ L ≤ thresholdVal q ℓ L`. -/
theorem listRecZeroRateThreshold_le_thresholdVal {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : 2 ≤ L) :
    listRecZeroRateThreshold q ℓ L ≤ thresholdVal q ℓ L := by
  rw [listRecZeroRateThreshold_def]
  have hthr_nn : 0 ≤ thresholdVal q ℓ L := by
    rw [thresholdVal_def]
    exact thresholdFun_nonneg hℓ1 hℓq (by omega) (threshold_mem_Icc_unit hℓq)
  refine Real.sSup_le (fun p hp ↦ ?_) hthr_nn
  by_contra! hlt
  have hτ : 0 < p - thresholdVal q ℓ L := sub_pos.mpr hlt
  obtain ⟨M_star, hM⟩ := plotkin_list_rec_card_le hq hℓ1 hℓq hL hτ
  have hp_eq : thresholdVal q ℓ L + (p - thresholdVal q ℓ L) = p := by ring
  rw [hp_eq] at hM
  have hcap0 := listRecCapacity_eq_zero_of_card_le hq hL hM
  exact hp.2.ne' hcap0

/-- **Plotkin bound for list-recovery**: combines the
blocklength-independent cardinality bound and the zero-rate threshold upper bound. -/
theorem plotkin_list_rec_main {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) :
    (∀ {τ : ℝ}, 0 < τ → ∃ M_star : ℕ, ∀ n : ℕ, ∀ C : Finset (Fin n → Fin q),
      IsListRecoverable (thresholdVal q ℓ L + τ) ℓ L C → C.card ≤ M_star) ∧
      listRecZeroRateThreshold q ℓ L ≤ thresholdVal q ℓ L :=
  ⟨fun hτ ↦ plotkin_list_rec_card_le hq hℓ1 hℓq hL hτ,
    listRecZeroRateThreshold_le_thresholdVal hq hℓ1 hℓq hL⟩

/-- **List-decoding zero-rate threshold upper bound**:
`listDecZeroRateThreshold q L ≤ thresholdVal q 1 L`. -/
theorem listDecZeroRateThreshold_le_thresholdVal {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    listDecZeroRateThreshold q L ≤ thresholdVal q 1 L := by
  rw [← listRecZeroRateThreshold_one_eq_listDecZeroRateThreshold]
  exact listRecZeroRateThreshold_le_thresholdVal hq le_rfl (by omega) hL

/-- **Plotkin bound for $q$-ary list-decoding**:
combines the blocklength-independent cardinality bound and the zero-rate threshold upper bound. -/
theorem plotkin_qary_list_dec_main {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    (∀ {τ : ℝ}, 0 < τ → ∃ M_star : ℕ, ∀ n : ℕ, ∀ C : Finset (Fin n → Fin q),
      IsListDecodable (thresholdVal q 1 L + τ) L C → C.card ≤ M_star) ∧
      listDecZeroRateThreshold q L ≤ thresholdVal q 1 L :=
  ⟨fun hτ ↦ plotkin_qary_list_dec_card_le hq hL hτ,
    listDecZeroRateThreshold_le_thresholdVal hq hL⟩

end ListRecoveryMain

end Papers.arxiv_2210_07754
