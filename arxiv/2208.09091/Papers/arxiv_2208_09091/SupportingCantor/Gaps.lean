module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.SupportingCantor.CantorSet

/-!
# Length Estimation, Gap Estimation, Ball Counting, and Counterexamples (`arXiv:2208.09091v1`)

Length bounds (`\eqref{ff8}`–`\eqref{ff13}`), margin and sibling gap lower bounds (`\label{l3}`),
dyadic burst ball-intersection counting, and compiling statement-discrepancy counterexamples for the
supporting Cantor sets $E$ (Section 3.2) and $\widetilde{E}$ (Section 5) of `arXiv:2208.09091v1`:

1. **Length estimation (`\eqref{ff8}`–`\eqref{ff13}`)**: two-sided diameter bounds for
   `sparseBasicCylinder` at pre-burst (`nSeq k - 1`), mid-burst (`nSeq k`, both unexpanded and
   expanded in `q_{nSeq k - 1}`), post-burst (`nSeq k + 1`), inter-burst/padding non-burst slots,
   and arbitrary levels `n`.
2. **Margin and sibling gap estimation (`\label{l3}`)**: `rangeLeftMargin` ($t = 1$ vs $1 / v$) and
   `rangeRightMargin` ($t = 1 / (V + 1)$ vs $0$), exact endpoint-margin identities, pointwise
   sibling separation `le_abs_sub_of_mem_sibling_sparseBasicCylinder` and
   `min_margin_le_abs_sub_of_mem_sibling_sparseBasicCylinder`, comparisons to
   `Metric.diam (cylinder)` (`\label{l3}`), and child-diameter-to-margin upper bounds for
   ball-covering arguments.
3. **Dyadic burst child ball-counting**: `mem_Icc_of_mem_closedCylinder_of_mem_ball` and
   `card_sparseBurstRange_children_inter_ball_le` bounding the number of burst child cylinders
   meeting `Metric.ball x r` simultaneously by `(sparseBurstRange c A (n + 1)).card` and by
   `90 * (V + 2) * r * (c * A ^ (n + 1)) ^ 2 * q_n ^ 2`.
4. **Statement-discrepancy witnesses**: `sibling_sparseBasicCylinder_gap_pos`,
   `erratum_gap_left_margin_zero_witness` (zero left margin at `v = 1` vs strictly positive sibling
   right margin at `V`), and `erratum_gap_linear_factor_counterexample` (cubic `(M + 1) ^ 3` vs
   linear `16 * M` sibling child-to-margin ratio).

## Main declarations

- Length estimation: `diam_sparseBasicCylinder_pred_nSeq_bounds`,
  `diam_sparseBasicCylinder_nSeq_bounds`,
  `diam_sparseBasicCylinder_nSeq_expanded_bounds`,
  `diam_sparseBasicCylinder_nSeq_add_one_bounds`,
  `diam_sparseBasicCylinder_nonburst_bounds`,
  `diam_sparseBasicCylinder_uniform_bounds`.
- Gap estimation (`\label{l3}`): `rangeLeftMargin`, `rangeRightMargin`,
  `rangeMargins_eq_endpoint_sub`, `rangeRightMargin_pos`,
  `rangeLeftMargin_nonneg`, `rangeLeftMargin_pos`,
  `sibling_digitCylinderRange_gap`,
  `le_abs_sub_of_mem_sibling_sparseBasicCylinder`,
  `min_margin_le_abs_sub_of_mem_sibling_sparseBasicCylinder`,
  `one_div_two_mul_add_one_le_rangeRightMargin`,
  `one_div_six_mul_le_rangeLeftMargin`,
  `diam_child_le_mul_rangeRightMargin_update`,
  `mul_diam_digitCylinderRange_le_margins_of_two_le`,
  `sibling_sparseBasicCylinder_gap_pos`.
- Burst child ball counting: `mem_Icc_of_mem_closedCylinder_of_mem_ball`,
  `card_sparseBurstRange_children_inter_ball_le`.
- Counterexamples & witnesses: `erratum_gap_left_margin_zero_witness`,
  `erratum_gap_bound_literal_counterexample`,
  `erratum_gap_linear_factor_counterexample`,
  `sparseCantorSet_nonempty`.

## Source correspondence

- `arXiv:2208.09091v1`, Section 3.2 (Lemma 3.1, Length estimation `\eqref{ff8}`–`\eqref{ff13}`,
  lines 1185–1228), Section 3.5 (Lemma 3.2, Gap estimation `\label{l3}`, lines 1376–1420), and
  Section 5 (lines 1612–1635).

## Formalization Notes

1. **Gap lower bound (`\label{l3}`, lines 1376–1379)**: Lemma 3.2 states
   $G_n(a_1, \dots, a_n) \ge \frac{1}{M} |J_n(a_1, \dots, a_n)|$. At level $n = 1$ with
   $a_1 = 1$ and $a_2 \in \{1, \dots, M\}$ ($M \ge 2$), the left endpoint of $J_1(1)$ reaches
   $1 / 2$ (`erratum_gap_left_margin_zero_witness`) and the exact gap to the adjacent cylinder
   $J_1(2)$ is $1 / (2 (2 M + 3)) < 1 / (2 (M + 2)) = |J_1(1)| / M$
   (`erratum_gap_bound_literal_counterexample`), while comparing arbitrary non-burst sibling
   cylinders across $[1, M]$ incurs a cubic $(M + 1)^3$ factor
   (`diam_child_le_mul_rangeRightMargin_update`, `erratum_gap_linear_factor_counterexample`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Length Estimation of Basic Cylinders (`\eqref{ff8}`–`\eqref{ff13}`) -/

section LengthEstimation

private lemma burst_lower_upper_bounds {X : ℝ} (hX : 1 ≤ X) :
    X ≤ (⌈X⌉₊ : ℝ) ∧ (⌈X⌉₊ : ℝ) < 2 * X ∧
      X ≤ ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) ∧ ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) < 2 * X ∧
      X - 1 < ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) + 1 - (⌈X⌉₊ : ℝ) ∧
      ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) + 1 - (⌈X⌉₊ : ℝ) < X + 1 ∧
      X / 2 ≤ ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) + 1 - (⌈X⌉₊ : ℝ) := by
  have h0 : 0 ≤ X := by linarith
  have h20 : 0 ≤ 2 * X := by linarith
  have hpos2 : 1 ≤ ⌈2 * X⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hcast_sub : ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) = (⌈2 * X⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hpos2, Nat.cast_one]
  have hc1_lo := Nat.le_ceil X
  have hc1_hi := Nat.ceil_lt_add_one h0
  have hc2_lo := Nat.le_ceil (2 * X)
  have hc2_hi := Nat.ceil_lt_add_one h20
  have hge1 : 1 ≤ ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) + 1 - (⌈X⌉₊ : ℝ) := by
    have hle : ⌈X⌉₊ < ⌈2 * X⌉₊ := Nat.lt_ceil.mpr (by linarith)
    have h1r : (⌈X⌉₊ : ℝ) ≤ ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  refine ⟨hc1_lo, by linarith, by rw [hcast_sub]; linarith, by rw [hcast_sub]; linarith,
    by rw [hcast_sub]; linarith, by rw [hcast_sub]; linarith, ?_⟩
  rcases le_or_gt X 2 with hX2 | hX2
  · linarith
  · rw [hcast_sub]; linarith

private lemma sparseDigitLower_upper_nSeq {nSeq : ℕ → ℕ} (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (nSeq k) = ⌈c₁ * A₁ ^ nSeq k⌉₊ ∧
      sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (nSeq k) = ⌈2 * c₁ * A₁ ^ nSeq k⌉₊ - 1 := by
  have hx : ∃ j, nSeq k = nSeq j := ⟨k, rfl⟩
  simp [sparseDigitLower_def, sparseDigitUpper_def, hx]

private lemma sparseDigitLower_upper_nSeq_add_one {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) (k : ℕ) :
    sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (nSeq k + 1) = ⌈c₂ * A₂ ^ nSeq k⌉₊ ∧
      sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (nSeq k + 1) = ⌈2 * c₂ * A₂ ^ nSeq k⌉₊ - 1 := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hnot1 : ¬ ∃ j, nSeq k + 1 = nSeq j := fun ⟨j, hj⟩ ↦ by
    have hk_idx := (sparseBlockIdx_eq_iff hn (by omega) k).mpr
      ⟨(sparseBlockStart_lt_nSeq h0 hstep k).trans (Nat.lt_succ_self _), le_rfl⟩
    have hj_idx := (sparseBlockIdx_eq_iff hn (by omega) j).mpr
      ⟨hj ▸ sparseBlockStart_lt_nSeq h0 hstep j, by omega⟩
    have hkj : k = j := hk_idx.symm.trans hj_idx
    subst hkj; omega
  simp [sparseDigitLower_def, sparseDigitUpper_def, hnot1]

private lemma sparseDigitLower_upper_of_word {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) {k m : ℕ}
    (hlo : sparseBlockStart nSeq k < m) (hhi : m ≤ sparsePadStart nSeq N k) :
    sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m = 1 ∧
      sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ m = M := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hpad := sparsePadStart_lt_nSeq h0 hstep N k
  have hk_idx := (sparseBlockIdx_eq_iff hn (by omega) k).mpr ⟨hlo, by omega⟩
  have hn1 : ¬ ∃ j, m = nSeq j := fun ⟨j, hj⟩ ↦ by
    have hj_idx := (sparseBlockIdx_eq_iff hn (by omega) j).mpr
      ⟨hj ▸ sparseBlockStart_lt_nSeq h0 hstep j, by omega⟩
    have := hk_idx.symm.trans hj_idx; subst this; omega
  have hn2 : ¬ ∃ j, m = nSeq j + 1 := fun ⟨j, hj⟩ ↦ by
    have hj_lt : sparseBlockStart nSeq j < m :=
      (sparseBlockStart_lt_nSeq h0 hstep j).trans (by omega)
    have hj_idx := (sparseBlockIdx_eq_iff hn (m := m) (by omega) j).mpr ⟨hj_lt, by omega⟩
    have := hk_idx.symm.trans hj_idx; subst this; omega
  have hn3 : ¬ ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j := fun ⟨j, h1, h2⟩ ↦ by
    have hj_idx := (sparseBlockIdx_eq_iff hn (by omega) j).mpr
      ⟨(sparseBlockStart_le_sparsePadStart nSeq N j).trans_lt h1, by omega⟩
    have := hk_idx.symm.trans hj_idx; subst this; omega
  simp [sparseDigitLower_def, sparseDigitUpper_def, hn1, hn2, hn3]

private lemma sparseDigitLower_upper_of_pad {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ) {k m : ℕ}
    (hlo : sparsePadStart nSeq N k < m) (hhi : m < nSeq k) :
    sparseDigitLower nSeq N c₁ c₂ A₁ A₂ m = 2 ∧
      sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ m = 2 := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hk_idx := (sparseBlockIdx_eq_iff hn (by omega) k).mpr
    ⟨(sparseBlockStart_le_sparsePadStart nSeq N k).trans_lt hlo, by omega⟩
  have hn1 : ¬ ∃ j, m = nSeq j := fun ⟨j, hj⟩ ↦ by
    have hj_idx := (sparseBlockIdx_eq_iff hn (by omega) j).mpr
      ⟨hj ▸ sparseBlockStart_lt_nSeq h0 hstep j, by omega⟩
    have := hk_idx.symm.trans hj_idx; subst this; omega
  have hn2 : ¬ ∃ j, m = nSeq j + 1 := fun ⟨j, hj⟩ ↦ by
    have hj_lt : sparseBlockStart nSeq j < m :=
      (sparseBlockStart_lt_nSeq h0 hstep j).trans (by omega)
    have hj_idx := (sparseBlockIdx_eq_iff hn (m := m) (by omega) j).mpr ⟨hj_lt, by omega⟩
    have := hk_idx.symm.trans hj_idx; subst this; omega
  have hx3 : ∃ j, sparsePadStart nSeq N j < m ∧ m < nSeq j := ⟨k, hlo, hhi⟩
  simp [sparseDigitLower_def, sparseDigitUpper_def, hn1, hn2, hx3]

/-- Pre-burst basic-cylinder diameter bounds at level `nSeq k - 1`:
`1 / (64 * c₁ * A₁ ^ nSeq k * q_{nSeq k - 1} ^ 2) ≤ Metric.diam (J_{nSeq k - 1}) ≤
  1 / (c₁ * A₁ ^ nSeq k * q_{nSeq k - 1} ^ 2)`. -/
theorem diam_sparseBasicCylinder_pred_nSeq_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ nSeq k - 1 → 1 ≤ a j) :
    1 / (64 * (c₁ * A₁ ^ nSeq k) * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k - 1)) ≤
        1 / ((c₁ * A₁ ^ nSeq k) * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hnk_pos : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have hsucc : nSeq k - 1 + 1 = nSeq k := Nat.sub_add_cancel hnk_pos
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := nSeq k) hnk_pos
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂, hsucc]
  obtain ⟨hv_eq, hV_eq⟩ := sparseDigitLower_upper_nSeq (nSeq := nSeq) N M c₁ c₂ A₁ A₂ k
  rw [hv_eq] at hv hvV ⊢; rw [hV_eq] at hvV ⊢
  set X : ℝ := c₁ * A₁ ^ nSeq k
  set q : ℝ := (cfDenSeq a (nSeq k - 1) : ℝ)
  have hX : 1 ≤ X := hc₁ k
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hm2 : 2 * c₁ * A₁ ^ nSeq k = 2 * X := by dsimp [X]; ring
  rw [hm2] at hvV ⊢
  have hv_pos : (0 : ℝ) < ⌈X⌉₊ := Nat.cast_pos.mpr hv
  have hV_pos : (0 : ℝ) < (⌈2 * X⌉₊ - 1 : ℕ) := Nat.cast_pos.mpr (hv.trans hvV)
  obtain ⟨hlo_v, hhi_v, _, hhi_V, _, _, hlen_lo⟩ := burst_lower_upper_bounds hX
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (one_div_eight_mul_le_diam_digitCylinderRange ha hv hvV)
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (⌈X⌉₊ : ℝ) * ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) ≤ 4 * X ^ 2 :=
      (mul_le_mul hhi_v.le hhi_V.le (by positivity) (by positivity)).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg q),
      mul_le_mul_of_nonneg_right hlen_lo (by positivity : 0 ≤ 64 * X * q ^ 2)]
  · exact (diam_digitCylinderRange_le ha hv hvV).2.le.trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hlo_v (sq_nonneg q)))

/-- Mid-burst basic-cylinder diameter bounds at level `nSeq k`:
`1 / (64 * c₂ * A₂ ^ nSeq k * q_{nSeq k} ^ 2) ≤ Metric.diam (J_{nSeq k}) ≤
  1 / (c₂ * A₂ ^ nSeq k * q_{nSeq k} ^ 2)`. -/
theorem diam_sparseBasicCylinder_nSeq_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ nSeq k → 1 ≤ a j) :
    1 / (64 * (c₂ * A₂ ^ nSeq k) * (cfDenSeq a (nSeq k) : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
        1 / ((c₂ * A₂ ^ nSeq k) * (cfDenSeq a (nSeq k) : ℝ) ^ 2) := by
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂
    (m := nSeq k + 1) (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂]
  obtain ⟨hv_eq, hV_eq⟩ := sparseDigitLower_upper_nSeq_add_one h0 hstep N M c₁ c₂ A₁ A₂ k
  rw [hv_eq] at hv hvV ⊢; rw [hV_eq] at hvV ⊢
  set X : ℝ := c₂ * A₂ ^ nSeq k
  set q : ℝ := (cfDenSeq a (nSeq k) : ℝ)
  have hX : 1 ≤ X := hc₂ k
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hm2 : 2 * c₂ * A₂ ^ nSeq k = 2 * X := by dsimp [X]; ring
  rw [hm2] at hvV ⊢
  have hv_pos : (0 : ℝ) < ⌈X⌉₊ := Nat.cast_pos.mpr hv
  have hV_pos : (0 : ℝ) < (⌈2 * X⌉₊ - 1 : ℕ) := Nat.cast_pos.mpr (hv.trans hvV)
  obtain ⟨hlo_v, hhi_v, _, hhi_V, _, _, hlen_lo⟩ := burst_lower_upper_bounds hX
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (one_div_eight_mul_le_diam_digitCylinderRange ha hv hvV)
    rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (⌈X⌉₊ : ℝ) * ((⌈2 * X⌉₊ - 1 : ℕ) : ℝ) ≤ 4 * X ^ 2 :=
      (mul_le_mul hhi_v.le hhi_V.le (by positivity) (by positivity)).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg q),
      mul_le_mul_of_nonneg_right hlen_lo (by positivity : 0 ≤ 64 * X * q ^ 2)]
  · exact (diam_digitCylinderRange_le ha hv hvV).2.le.trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hlo_v (sq_nonneg q)))

/-- Expanded mid-burst basic-cylinder diameter bounds in terms of `q_{nSeq k - 1}`:
`1 / (576 * c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * q_{nSeq k - 1} ^ 2) ≤ Metric.diam (J_{nSeq k}) ≤
  1 / (c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * q_{nSeq k - 1} ^ 2)`. -/
theorem diam_sparseBasicCylinder_nSeq_expanded_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {k : ℕ}
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k)) :
    1 / (576 * c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k)) ≤
        1 / (c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hnk1 : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have ha_pos := one_le_of_mem_sparsePrefixSet ha
  have ha_pred : ∀ j, 1 ≤ j → j ≤ nSeq k - 1 → 1 ≤ a j := fun j h1 h2 ↦ ha_pos j h1 (by omega)
  obtain ⟨hlo_base, hhi_base⟩ :=
    diam_sparseBasicCylinder_nSeq_bounds h0 hstep N hM hc₁ hc₂ ha_pos
  have ha_burst : c₁ * A₁ ^ nSeq k ≤ (a (nSeq k) : ℝ) ∧
      (a (nSeq k) : ℝ) < 2 * (c₁ * A₁ ^ nSeq k) := by
    have hm := ha (nSeq k) hnk1 le_rfl
    rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, mul_assoc] at hm; exact hm
  set X₁ : ℝ := c₁ * A₁ ^ nSeq k
  set X₂ : ℝ := c₂ * A₂ ^ nSeq k
  set qprev : ℝ := (cfDenSeq a (nSeq k - 1) : ℝ)
  have hX₁ : 1 ≤ X₁ := hc₁ k
  have hX₂ : 1 ≤ X₂ := hc₂ k
  have hqprev : 0 < qprev := Nat.cast_pos.mpr (cfDenSeq_pos ha_pred)
  have hq_rec : (cfDenSeq a (nSeq k) : ℝ) =
      (a (nSeq k) : ℝ) * qprev + (cfDenPrev a (nSeq k - 1) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_succ_eq_mul_add_prev a (nSeq k - 1))
    rw [Nat.sub_add_cancel hnk1] at h; push_cast at h; exact h
  have hq_lo : X₁ * qprev ≤ (cfDenSeq a (nSeq k) : ℝ) := by
    rw [hq_rec]
    nlinarith [mul_le_mul_of_nonneg_right ha_burst.1 hqprev.le,
      Nat.cast_nonneg (α := ℝ) (cfDenPrev a (nSeq k - 1))]
  have hq_hi : (cfDenSeq a (nSeq k) : ℝ) ≤ 3 * X₁ * qprev := by
    rw [hq_rec]
    have hp_le := Nat.cast_le (α := ℝ).mpr (cfDenPrev_le_cfDenSeq ha_pred)
    nlinarith [mul_le_mul_of_nonneg_right ha_burst.2.le hqprev.le]
  have hid1 : 576 * c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * qprev ^ 2 =
      64 * X₂ * (3 * X₁ * qprev) ^ 2 := by
    dsimp [X₁, X₂]; rw [mul_pow, ← pow_mul, mul_comm 2]; ring
  have hid2 : c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂) ^ nSeq k * qprev ^ 2 = X₂ * (X₁ * qprev) ^ 2 := by
    dsimp [X₁, X₂]; rw [mul_pow, ← pow_mul, mul_comm 2]; ring
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hlo_base; rw [hid1]
    exact one_div_le_one_div_of_le
      (mul_pos (by positivity) (sq_pos_of_pos (Nat.cast_pos.mpr (cfDenSeq_pos ha_pos))))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_hi 2) (by positivity))
  · refine hhi_base.trans ?_; rw [hid2]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_lo 2) (by positivity))

/-- Post-burst basic-cylinder diameter bounds at level `nSeq k + 1` when `nSeq k + 1` is followed
by a word index (`1 ≤ sparseWordCount nSeq N (k + 1)`):
`1 / (6 * q_{nSeq k + 1} ^ 2) ≤ Metric.diam (J_{nSeq k + 1}) ≤ 1 / q_{nSeq k + 1} ^ 2`, and in
expanded form with `(c₁ * c₂ * (A₁ * A₂) ^ nSeq k) ^ 2 * q_{nSeq k - 1} ^ 2`. -/
theorem diam_sparseBasicCylinder_nSeq_add_one_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {k : ℕ}
    (hwc : 1 ≤ sparseWordCount nSeq N (k + 1))
    (ha : a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ (nSeq k + 1)) :
    1 / (6 * (cfDenSeq a (nSeq k + 1) : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1)) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1)) ≤
        1 / (cfDenSeq a (nSeq k + 1) : ℝ) ^ 2 ∧
      1 / (486 * (c₁ * c₂ * (A₁ * A₂) ^ nSeq k) ^ 2 * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1)) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (nSeq k + 1)) ≤
        1 / ((c₁ * c₂ * (A₁ * A₂) ^ nSeq k) ^ 2 * (cfDenSeq a (nSeq k - 1) : ℝ) ^ 2) := by
  have hn : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦ by have := hstep j; omega
  have hnk1 : 1 ≤ nSeq k := h0.trans (hn.monotone (Nat.zero_le k))
  have ha_pos := one_le_of_mem_sparsePrefixSet ha
  have hword_hi : nSeq k + 2 ≤ sparsePadStart nSeq N (k + 1) := by
    have hN1 : 1 ≤ N := by
      by_contra hN0; have : N = 0 := by omega
      subst this; simp [sparseWordCount_def] at hwc
    rw [sparsePadStart_def, sparseBlockStart_succ]
    have : 1 * N ≤ sparseWordCount nSeq N (k + 1) * N := Nat.mul_le_mul_right N hwc
    omega
  obtain ⟨hv_eq, hV_eq⟩ := sparseDigitLower_upper_of_word h0 hstep N M c₁ c₂ A₁ A₂
    (k := k + 1) (m := nSeq k + 2) (by simp) hword_hi
  have hdiam := diam_sparseBasicCylinder h0 hstep N hM hc₁ hc₂ ha_pos
  dsimp only at hdiam
  rw [show nSeq k + 1 + 1 = nSeq k + 2 by omega, hv_eq, hV_eq] at hdiam; rw [hdiam]
  set q1 : ℝ := (cfDenSeq a (nSeq k + 1) : ℝ)
  set q0 : ℝ := (cfDenPrev a (nSeq k + 1) : ℝ)
  have hq1 : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos ha_pos)
  have hq0 : 0 ≤ q0 := Nat.cast_nonneg _
  have hq_le : q0 ≤ q1 := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha_pos)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_r : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hlo1 : 1 / (6 * q1 ^ 2) ≤
      ((M : ℝ) + 1 - (1 : ℕ)) / (((1 : ℕ) * q1 + q0) * (((M : ℝ) + 1) * q1 + q0)) := by
    push_cast
    rw [add_sub_cancel_right, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (q1 + q0) * (((M : ℝ) + 1) * q1 + q0) ≤ 6 * (M : ℝ) * q1 ^ 2 :=
      (mul_le_mul (show q1 + q0 ≤ 2 * q1 by linarith)
        (show ((M : ℝ) + 1) * q1 + q0 ≤ 3 * (M : ℝ) * q1 by nlinarith)
        (by positivity) (by positivity)).trans_eq (by ring)
    nlinarith
  have hhi1 : ((M : ℝ) + 1 - (1 : ℕ)) / (((1 : ℕ) * q1 + q0) * (((M : ℝ) + 1) * q1 + q0)) ≤
      1 / q1 ^ 2 := by
    push_cast
    rw [add_sub_cancel_right, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hq1.le hq0, sq_nonneg q0]
  have ha_pred : ∀ j, 1 ≤ j → j ≤ nSeq k - 1 → 1 ≤ a j := fun j h1 h2 ↦ ha_pos j h1 (by omega)
  have hb1 : c₁ * A₁ ^ nSeq k ≤ (a (nSeq k) : ℝ) ∧ (a (nSeq k) : ℝ) < 2 * (c₁ * A₁ ^ nSeq k) := by
    have hm := ha (nSeq k) hnk1 (by omega)
    rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, mul_assoc] at hm; exact hm
  have hb2 : c₂ * A₂ ^ nSeq k ≤ (a (nSeq k + 1) : ℝ) ∧
      (a (nSeq k + 1) : ℝ) < 2 * (c₂ * A₂ ^ nSeq k) := by
    have hm := ha (nSeq k + 1) (by omega) le_rfl
    rw [sparseDigitFinset_nSeq_add_one h0 hstep, mem_sparseBurstRange_iff, mul_assoc] at hm
    exact hm
  set X₁ : ℝ := c₁ * A₁ ^ nSeq k
  set X₂ : ℝ := c₂ * A₂ ^ nSeq k
  set qp : ℝ := (cfDenSeq a (nSeq k - 1) : ℝ)
  have hX₁ : 1 ≤ X₁ := hc₁ k
  have hX₂ : 1 ≤ X₂ := hc₂ k
  have hqp : 0 < qp := Nat.cast_pos.mpr (cfDenSeq_pos ha_pred)
  have hq0_rec : (cfDenSeq a (nSeq k) : ℝ) =
      (a (nSeq k) : ℝ) * qp + (cfDenPrev a (nSeq k - 1) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_succ_eq_mul_add_prev a (nSeq k - 1))
    rw [Nat.sub_add_cancel hnk1] at h; push_cast at h; exact h
  have hq1_rec : q1 = (a (nSeq k + 1) : ℝ) * (cfDenSeq a (nSeq k) : ℝ) + qp := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_succ_eq_mul_add_prev a (nSeq k))
    rw [cfDenPrev_eq_sub_one a hnk1] at h; push_cast at h; exact h
  have hqnk_lo : X₁ * qp ≤ (cfDenSeq a (nSeq k) : ℝ) := by
    rw [hq0_rec]
    nlinarith [mul_le_mul_of_nonneg_right hb1.1 hqp.le,
      Nat.cast_nonneg (α := ℝ) (cfDenPrev a (nSeq k - 1))]
  have hqnk_hi : (cfDenSeq a (nSeq k) : ℝ) ≤ 3 * X₁ * qp := by
    rw [hq0_rec]
    have hp := Nat.cast_le (α := ℝ).mpr (cfDenPrev_le_cfDenSeq ha_pred)
    nlinarith [mul_le_mul_of_nonneg_right hb1.2.le hqp.le]
  have hq1_lo : X₁ * X₂ * qp ≤ q1 := by
    rw [hq1_rec]
    have hmul := mul_le_mul hb2.1 hqnk_lo (by positivity) (by positivity)
    nlinarith
  have hq1_hi : q1 ≤ 9 * X₁ * X₂ * qp := by
    rw [hq1_rec]
    have hmul := mul_le_mul hb2.2.le hqnk_hi (by positivity) (by positivity)
    have : 1 ≤ X₁ * X₂ := one_le_mul_of_one_le_of_one_le hX₁ hX₂
    nlinarith
  have hid1 : 486 * (c₁ * c₂ * (A₁ * A₂) ^ nSeq k) ^ 2 * qp ^ 2 = 6 * (9 * X₁ * X₂ * qp) ^ 2 := by
    dsimp [X₁, X₂]; rw [mul_pow A₁ A₂]; ring
  have hid2 : (c₁ * c₂ * (A₁ * A₂) ^ nSeq k) ^ 2 * qp ^ 2 = (X₁ * X₂ * qp) ^ 2 := by
    dsimp [X₁, X₂]; rw [mul_pow A₁ A₂]; ring
  refine ⟨hlo1, hhi1, ?_, ?_⟩
  · refine le_trans ?_ hlo1; rw [hid1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq1.le hq1_hi 2) (by positivity))
  · refine hhi1.trans ?_; rw [hid2]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hq1_lo 2)

/-- Uniform inter-burst diameter bounds: for every level `n` whose next digit `n + 1` is neither
`nSeq j` nor `nSeq j + 1` (covering both `[1, M]` word slots and `{2}` padding slots),
`1 / (12 * q_n ^ 2) ≤ Metric.diam (J_n) ≤ 1 / q_n ^ 2`. -/
theorem diam_sparseBasicCylinder_nonburst_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ} {n : ℕ}
    (hnot1 : ∀ k, n + 1 ≠ nSeq k) (hnot2 : ∀ k, n + 1 ≠ nSeq k + 1)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    1 / (12 * (cfDenSeq a n : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
        1 / (cfDenSeq a n : ℝ) ^ 2 := by
  have hdiam := diam_sparseBasicCylinder h0 hstep N hM hc₁ hc₂ ha
  dsimp only at hdiam; rw [hdiam]
  set q1 : ℝ := (cfDenSeq a n : ℝ)
  set q0 : ℝ := (cfDenPrev a n : ℝ)
  have hq1 : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq0 : 0 ≤ q0 := Nat.cast_nonneg _
  have hq_le : q0 ≤ q1 := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hcases := sparseIndex_four_cases h0 hstep N (m := n + 1) (by omega)
  generalize sparseBlockIdx nSeq (n + 1) = k at hcases
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
  · obtain ⟨hv_eq, hV_eq⟩ := sparseDigitLower_upper_of_word h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi
    rw [hv_eq, hV_eq]; push_cast
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hM_r : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_right, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : (q1 + q0) * (((M : ℝ) + 1) * q1 + q0) ≤ 6 * (M : ℝ) * q1 ^ 2 :=
        (mul_le_mul (show q1 + q0 ≤ 2 * q1 by linarith)
          (show ((M : ℝ) + 1) * q1 + q0 ≤ 3 * (M : ℝ) * q1 by nlinarith)
          (by positivity) (by positivity)).trans_eq (by ring)
      nlinarith [mul_pos hM_pos (sq_pos_of_pos hq1)]
    · rw [add_sub_cancel_right, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hq1.le hq0, sq_nonneg q0]
  · obtain ⟨hv_eq, hV_eq⟩ := sparseDigitLower_upper_of_pad h0 hstep N M c₁ c₂ A₁ A₂ hlo hhi
    rw [hv_eq, hV_eq]; push_cast
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : (2 * q1 + q0) * ((2 + 1) * q1 + q0) ≤ 12 * q1 ^ 2 :=
        (mul_le_mul (show 2 * q1 + q0 ≤ 3 * q1 by linarith)
          (show (2 + 1) * q1 + q0 ≤ 4 * q1 by linarith)
          (by positivity) (by positivity)).trans_eq (by ring)
      nlinarith [sq_pos_of_pos hq1]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hq1]
  · exact absurd hm1 (hnot1 k)
  · exact absurd hm2 (hnot2 k)

/-- Uniform global basic-cylinder diameter bounds: for every `n : ℕ` and positive prefix `a`,
`1 / ((9 * M + 6 * c₁ * A₁ ^ (n + 1) + 6 * c₂ * A₂ ^ n) ^ 2 * q_n ^ 2) ≤ Metric.diam (J_n) ≤
  1 / q_n ^ 2`. -/
theorem diam_sparseBasicCylinder_uniform_bounds {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    (hA₁ : 0 ≤ c₁ ∧ 0 ≤ A₁) (hA₂ : 0 ≤ c₂ ∧ 0 ≤ A₂) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    1 / ((9 * (M : ℝ) + 6 * c₁ * A₁ ^ (n + 1) + 6 * c₂ * A₂ ^ n) ^ 2 * (cfDenSeq a n : ℝ) ^ 2) ≤
        Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ∧
      Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
        1 / (cfDenSeq a n : ℝ) ^ 2 := by
  obtain ⟨hv, hvV, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 1) (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂]
  set v := sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 1)
  set V := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 1)
  set q : ℝ := (cfDenSeq a n : ℝ)
  set B : ℝ := 9 * (M : ℝ) + 6 * c₁ * A₁ ^ (n + 1) + 6 * c₂ * A₂ ^ n
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr (hv.trans hvV)
  have hnn1 : 0 ≤ c₁ * A₁ ^ (n + 1) := mul_nonneg hA₁.1 (pow_nonneg hA₁.2 _)
  have hnn2 : 0 ≤ c₂ * A₂ ^ n := mul_nonneg hA₂.1 (pow_nonneg hA₂.2 _)
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hhi : Metric.diam (digitCylinderRange a n v V) ≤ 1 / q ^ 2 :=
    (diam_digitCylinderRange_le ha hv hvV).2.le.trans
      (one_div_le_one_div_of_le (sq_pos_of_pos hq)
        (by have hv1 : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv; nlinarith [sq_pos_of_pos hq]))
  refine ⟨?_, hhi⟩
  have hV_le : (V : ℝ) ≤ 3 * (M : ℝ) + 2 * (c₁ * A₁ ^ (n + 1)) + 2 * (c₂ * A₂ ^ n) := by
    dsimp [V]; rw [sparseDigitUpper_def]
    split_ifs with h1 h2 h3
    · obtain ⟨k, hk⟩ := h1
      have hceil := (burst_lower_upper_bounds (hc₁ k)).2.2.2.1
      rw [← hk, ← mul_assoc] at hceil; linarith
    · obtain ⟨k, hk⟩ := h2
      have hnk : n = nSeq k := by omega
      have hceil := (burst_lower_upper_bounds (hc₂ k)).2.2.2.1
      rw [← hnk, ← mul_assoc] at hceil; simp only [Nat.add_sub_cancel] at *; linarith
    · push_cast; linarith
    · linarith
  have hv_le : (v : ℝ) ≤ V := Nat.cast_le.mpr hvV
  have h3V_le_B : 3 * (V : ℝ) ≤ B := by dsimp [B]; linarith
  have h8vV : 8 * (v : ℝ) * (V : ℝ) ≤ B ^ 2 := by
    calc 8 * (v : ℝ) * (V : ℝ) ≤ 9 * (V : ℝ) ^ 2 := by nlinarith
      _ = (3 * (V : ℝ)) ^ 2 := by ring
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) h3V_le_B 2
  have hlen1 : 1 ≤ (V : ℝ) + 1 - (v : ℝ) := by linarith
  refine le_trans ?_ (one_div_eight_mul_le_diam_digitCylinderRange ha hv hvV)
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h8vV (sq_nonneg q),
    mul_le_mul_of_nonneg_right hlen1 (by positivity : 0 ≤ B ^ 2 * q ^ 2)]

end LengthEstimation

/-! ### Section 2: Margin and Sibling Gap Estimation (`\label{l3}`) -/

section GapEstimation

/-- Left margin of `digitCylinderRange a n v V` inside `closedCylinder a n` at the `v`-end
(`t = 1` vs `t = 1 / v`): `0` when `v ≤ 1`, and
`((v - 1)) / ((q_n + q_{n-1}) * (v * q_n + q_{n-1}))` for `v ≥ 2`. -/
noncomputable def rangeLeftMargin (a : ℕ → ℕ) (n v : ℕ) : ℝ :=
  if v ≤ 1 then 0
  else ((v : ℝ) - 1) /
    (((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
      ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))

theorem rangeLeftMargin_def (a : ℕ → ℕ) (n v : ℕ) :
    rangeLeftMargin a n v = if v ≤ 1 then 0
      else ((v : ℝ) - 1) /
        (((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          ((v : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := rfl

/-- Right margin of `digitCylinderRange a n v V` inside `closedCylinder a n` at the `(V + 1)`-end
(`t = 1 / (V + 1)` vs `t = 0`), strictly positive for every `V : ℕ`. -/
noncomputable def rangeRightMargin (a : ℕ → ℕ) (n V : ℕ) : ℝ :=
  1 / ((cfDenSeq a n : ℝ) * (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))

theorem rangeRightMargin_def (a : ℕ → ℕ) (n V : ℕ) :
    rangeRightMargin a n V =
      1 / ((cfDenSeq a n : ℝ) * (((V : ℝ) + 1) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := rfl

private lemma cfDenSeq_update_succ_eq (a : ℕ → ℕ) (n d : ℕ) :
    cfDenSeq (Function.update a (n + 1) d) (n + 1) = d * cfDenSeq a n + cfDenPrev a n := by
  rw [cfDenSeq_succ_eq_mul_add_prev, Function.update_self,
    cfDenSeq_congr (b := a) (fun j _ h2 ↦ Function.update_of_ne (by omega) _ _),
    cfDenPrev_congr (b := a) (fun j _ h2 ↦ Function.update_of_ne (by omega) _ _)]

/-- Exact geometric identification of `rangeLeftMargin` and `rangeRightMargin` with the distances
from `digitCylinderRange a n v V` to the endpoints of `closedCylinder a n`. -/
theorem rangeMargins_eq_endpoint_sub {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 1 ≤ v) :
    (if Even n then cylinderRight a n - digitCylinderRangeRight a n v V
      else digitCylinderRangeLeft a n v V - cylinderLeft a n) = rangeLeftMargin a n v ∧
    (if Even n then digitCylinderRangeLeft a n v V - cylinderLeft a n
      else cylinderRight a n - digitCylinderRangeRight a n v V) = rangeRightMargin a n V := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hV_pos : (0 : ℝ) < (V : ℝ) + 1 := by positivity
  have ht0 : (0 : ℝ) ≤ 0 := le_rfl
  have ht1 : (0 : ℝ) ≤ 1 := zero_le_one
  have htv : (0 : ℝ) ≤ 1 / (v : ℝ) := by positivity
  have htV : (0 : ℝ) ≤ 1 / ((V : ℝ) + 1) := by positivity
  rw [cylinderLeft_def, cylinderRight_def, digitCylinderRangeLeft_eq_param ha hv,
    digitCylinderRangeRight_eq_param ha hv]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hv with rfl | hv2
    · have hle1 : (1 : ℕ) ≤ 1 := le_rfl
      simp only [rangeLeftMargin_def, hle1, ↓reduceIte]
      rcases Nat.even_or_odd n with he | ho
      · simp [he]
      · simp [Nat.not_even_iff_odd.mpr ho]
    · have hnot1 : ¬ v ≤ 1 := by omega
      simp only [rangeLeftMargin_def, hnot1, ↓reduceIte]
      rcases Nat.even_or_odd n with he | ho
      · simp only [he, ↓reduceIte]
        rw [cylinderParamEval_sub ha htv ht1, he.neg_one_pow, one_mul,
          div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha ht1)
            (cylinderParamEval_den_pos ha htv)).ne' (by positivity)]
        field_simp [hv_pos.ne']
      · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
        rw [cylinderParamEval_sub ha ht1 htv, ho.neg_one_pow, neg_one_mul,
          div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha htv)
            (cylinderParamEval_den_pos ha ht1)).ne' (by positivity)]
        field_simp [hv_pos.ne']; ring
  · rw [rangeRightMargin_def]
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte]
      rw [cylinderParamEval_sub ha ht0 htV, he.neg_one_pow, one_mul,
        div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha htV)
          (cylinderParamEval_den_pos ha ht0)).ne' (by positivity)]
      field_simp [hV_pos.ne']; ring
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
      rw [cylinderParamEval_sub ha htV ht0, ho.neg_one_pow, neg_one_mul,
        div_eq_div_iff (mul_pos (cylinderParamEval_den_pos ha ht0)
          (cylinderParamEval_den_pos ha htV)).ne' (by positivity)]
      field_simp [hV_pos.ne']; ring

/-- Strict positivity of `rangeRightMargin a n V` for every positive prefix `a`. -/
theorem rangeRightMargin_pos {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (V : ℕ) :
    0 < rangeRightMargin a n V := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  rw [rangeRightMargin_def]; positivity

/-- Nonnegativity of `rangeLeftMargin a n v` for every positive prefix `a`. -/
theorem rangeLeftMargin_nonneg {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (v : ℕ) : 0 ≤ rangeLeftMargin a n v := by
  rw [rangeLeftMargin_def]; split_ifs with h
  · rfl
  · have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
    have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
    have hv_r : (2 : ℝ) ≤ v := by exact_mod_cast (by omega : 2 ≤ v)
    exact div_nonneg (by linarith) (by positivity)

/-- Strict positivity of `rangeLeftMargin a n v` whenever `2 ≤ v`. -/
theorem rangeLeftMargin_pos {a : ℕ → ℕ} {n v : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hv : 2 ≤ v) : 0 < rangeLeftMargin a n v := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hv_r : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hnot1 : ¬ v ≤ 1 := by omega
  simp only [rangeLeftMargin_def, hnot1, ↓reduceIte]
  exact div_pos (by linarith) (by positivity)

/-- Lower bound on the separation between closures of sibling child ranges
`digitCylinderRange (Function.update a (n + 1) d₁) (n + 1) v V` and `d₂` (`1 ≤ d₁ < d₂`):
at child level `n + 1`, the `d₁`-side contributes `rangeLeftMargin` (`t = 1` vs `1 / v`, adjacent
to `1 / (d₁ + 1)`) while the `d₂`-side contributes `rangeRightMargin` (`t = 0` vs `1 / (V + 1)`,
adjacent to `1 / d₂`)! -/
theorem sibling_digitCylinderRange_gap {a : ℕ → ℕ} {n d₁ d₂ v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) (hv : 1 ≤ v) :
    rangeLeftMargin (Function.update a (n + 1) d₁) (n + 1) v +
        rangeRightMargin (Function.update a (n + 1) d₂) (n + 1) V ≤
      if Even n then
        digitCylinderRangeLeft (Function.update a (n + 1) d₁) (n + 1) v V -
          digitCylinderRangeRight (Function.update a (n + 1) d₂) (n + 1) v V
      else
        digitCylinderRangeLeft (Function.update a (n + 1) d₂) (n + 1) v V -
          digitCylinderRangeRight (Function.update a (n + 1) d₁) (n + 1) v V := by
  have had₁ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₁ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have had₂ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₂ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁.trans hlt.le
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  obtain ⟨hL₁, _⟩ := rangeMargins_eq_endpoint_sub had₁ hv (V := V)
  obtain ⟨_, hR₂⟩ := rangeMargins_eq_endpoint_sub had₂ hv (V := V)
  rcases Nat.even_or_odd n with he | ho
  · have ho1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr (he.add_odd odd_one)
    simp only [he, ho1, ↓reduceIte] at hL₁ hR₂ ⊢
    linarith [cylinderRight_update_le_cylinderLeft_update_of_even ha he hd₁ hlt]
  · have he1 : Even (n + 1) := ho.add_odd odd_one
    simp only [Nat.not_even_iff_odd.mpr ho, he1, ↓reduceIte] at hL₁ hR₂ ⊢
    linarith [cylinderRight_update_le_cylinderLeft_update_of_odd ha ho hd₁ hlt]

/-- Pointwise separation `|x - y|` for any `x` and `y` in distinct sibling basic cylinders
`sparseBasicCylinder ... (Function.update a (n + 1) d₁) (n + 1)` and `d₂` (`1 ≤ d₁ < d₂`). -/
theorem le_abs_sub_of_mem_sibling_sparseBasicCylinder {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) {c₁ c₂ A₁ A₂ : ℝ}
    (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) {a : ℕ → ℕ}
    {n d₁ d₂ : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂)
    {x y : ℝ}
    (hx : x ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (n + 1) d₁) (n + 1))
    (hy : y ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (n + 1) d₂) (n + 1)) :
    rangeLeftMargin (Function.update a (n + 1) d₁) (n + 1)
        (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)) +
      rangeRightMargin (Function.update a (n + 1) d₂) (n + 1)
        (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) ≤ |x - y| := by
  obtain ⟨hv, _, _⟩ := sparseDigitFinset_eq_Icc h0 hstep N hM hc₁ hc₂ (m := n + 2) (by omega)
  have had₁ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₁ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have had₂ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₂ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁.trans hlt.le
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  rw [sparseBasicCylinder_eq_digitCylinderRange h0 hstep N hM hc₁ hc₂] at hx hy
  change x ∈ digitCylinderRange _ (n + 1) (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2))
    (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) at hx
  change y ∈ digitCylinderRange _ (n + 1) (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2))
    (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) at hy
  have hx_icc := digitCylinderRange_subset_Icc had₁ hv hx
  have hy_icc := digitCylinderRange_subset_Icc had₂ hv hy
  have hgap := sibling_digitCylinderRange_gap ha hd₁ hlt hv
    (V := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2))
  have hL_nn := rangeLeftMargin_nonneg had₁ (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2))
  have hR_pos := rangeRightMargin_pos had₂ (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2))
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte] at hgap
    have hyx : y ≤ x := by linarith [hx_icc.1, hy_icc.2]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith [hx_icc.1, hy_icc.2]
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hgap
    have hxy : x ≤ y := by linarith [hx_icc.2, hy_icc.1]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [hx_icc.2, hy_icc.1]

/-- Symmetric pointwise separation `|x - y|` for any distinct sibling digits `d₁ ≠ d₂` (`1 ≤ d₁`,
`1 ≤ d₂`), bounded below by `min (rangeLeftMargin ... d₁ ...) (rangeRightMargin ... d₁ ...)`. -/
theorem min_margin_le_abs_sub_of_mem_sibling_sparseBasicCylinder {nSeq : ℕ → ℕ}
    (h0 : 1 ≤ nSeq 0) (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k)
    {a : ℕ → ℕ} {n d₁ d₂ : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) {x y : ℝ}
    (hx : x ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (n + 1) d₁) (n + 1))
    (hy : y ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (n + 1) d₂) (n + 1)) :
    min
      (rangeLeftMargin (Function.update a (n + 1) d₁) (n + 1)
        (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)))
      (rangeRightMargin (Function.update a (n + 1) d₁) (n + 1)
        (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2))) ≤ |x - y| := by
  have had₂ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₂ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₂
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hsep :=
      le_abs_sub_of_mem_sibling_sparseBasicCylinder h0 hstep N hM hc₁ hc₂ ha hd₁ hlt hx hy
    have hR := rangeRightMargin_pos had₂ (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2))
    exact (min_le_left _ _).trans (by linarith)
  · exact absurd rfl hne
  · have hsep :=
      le_abs_sub_of_mem_sibling_sparseBasicCylinder h0 hstep N hM hc₁ hc₂ ha hd₂ hgt hy hx
    rw [abs_sub_comm] at hsep
    have hL := rangeLeftMargin_nonneg had₂ (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2))
    exact (min_le_right _ _).trans (by linarith)

/-- Right-margin comparison to `Metric.diam (cylinder)`:
`1 / (2 * (V + 1)) * Metric.diam (cylinder b m) ≤ rangeRightMargin b m V` for every positive
sequence prefix `b` of length `m` and every `V : ℕ`. -/
theorem one_div_two_mul_add_one_le_rangeRightMargin {b : ℕ → ℕ} {m : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j) (V : ℕ) :
    1 / (2 * ((V : ℝ) + 1)) * Metric.diam (cylinder b m) ≤ rangeRightMargin b m V := by
  rw [diam_cylinder hb, rangeRightMargin_def]
  set q : ℝ := (cfDenSeq b m : ℝ)
  set q' : ℝ := (cfDenPrev b m : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos hb)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq hb)
  rw [one_div_mul_one_div_rev, one_div_le_one_div (by positivity) (by positivity)]
  have h1 : ((V : ℝ) + 1) * q + q' ≤ 2 * ((V : ℝ) + 1) * q := by nlinarith
  have h2 : q ≤ q + q' := by linarith
  exact (mul_le_mul_of_nonneg_left h1 hq.le).trans
    (by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ((V : ℝ) + 1) * q by positivity)])

/-- Left-margin comparison to `Metric.diam (cylinder)` when `2 ≤ v`:
`1 / 6 * Metric.diam (cylinder b m) ≤ rangeLeftMargin b m v`. -/
theorem one_div_six_mul_le_rangeLeftMargin {b : ℕ → ℕ} {m v : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j) (hv : 2 ≤ v) :
    (1 / 6 : ℝ) * Metric.diam (cylinder b m) ≤ rangeLeftMargin b m v := by
  have hnot1 : ¬ v ≤ 1 := by omega
  rw [diam_cylinder hb, rangeLeftMargin_def]; simp only [hnot1, ↓reduceIte]
  set q : ℝ := (cfDenSeq b m : ℝ)
  set q' : ℝ := (cfDenPrev b m : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos hb)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq hb)
  have hv_r : (2 : ℝ) ≤ v := by exact_mod_cast hv
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h3 : (v : ℝ) * q + q' ≤ 3 * ((v : ℝ) - 1) * q := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ q + q' by positivity)]

/-- Child cylinder vs sibling right-margin bound for `[1, M]` word slots: if `d, d₀ ∈ [1, M]`,
then `Metric.diam (digitCylinderRange (Function.update a (n + 1) d) (n + 1) 1 M)` is bounded by
`2 * (M + 1) ^ 2 * (V + 1)` times `rangeRightMargin (Function.update a (n + 1) d₀) (n + 1) V`. -/
theorem diam_child_le_mul_rangeRightMargin_update {a : ℕ → ℕ} {n d d₀ M V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd : d ∈ Finset.Icc 1 M)
    (hd₀ : d₀ ∈ Finset.Icc 1 M) :
    Metric.diam (digitCylinderRange (Function.update a (n + 1) d) (n + 1) 1 M) ≤
      2 * ((M : ℝ) + 1) ^ 2 * ((V : ℝ) + 1) *
        rangeRightMargin (Function.update a (n + 1) d₀) (n + 1) V := by
  obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
  obtain ⟨hd₀1, hd₀M⟩ := Finset.mem_Icc.mp hd₀
  have hM1 : 1 ≤ M := hd1.trans hdM
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd1
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have had₀ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₀ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₀1
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  set q : ℝ := (cfDenSeq a n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqd_ge : q ≤ (cfDenSeq (Function.update a (n + 1) d) (n + 1) : ℝ) := by
    have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_update_succ_eq a n d)
    push_cast at hrec; rw [hrec]
    have hd_r : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
    nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)]
  have hqd₀_le : (cfDenSeq (Function.update a (n + 1) d₀) (n + 1) : ℝ) ≤ ((M : ℝ) + 1) * q := by
    have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_update_succ_eq a n d₀)
    push_cast at hrec; rw [hrec]
    have hd₀_r : (d₀ : ℝ) ≤ M := Nat.cast_le.mpr hd₀M
    have hprev_le : (cfDenPrev a n : ℝ) ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
    nlinarith
  have hdiam_le : Metric.diam (digitCylinderRange (Function.update a (n + 1) d) (n + 1) 1 M) ≤
      1 / q ^ 2 := by
    refine (diam_digitCylinderRange_le had le_rfl hM1).2.le.trans ?_
    rw [Nat.cast_one, one_mul]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hq) (pow_le_pow_left₀ hq.le hqd_ge 2)
  have hgap_ge : 1 / (2 * ((M : ℝ) + 1) ^ 2 * ((V : ℝ) + 1) * q ^ 2) ≤
      rangeRightMargin (Function.update a (n + 1) d₀) (n + 1) V := by
    rw [rangeRightMargin_def]
    set qd₀ : ℝ := (cfDenSeq (Function.update a (n + 1) d₀) (n + 1) : ℝ)
    have hqd₀_pos : 0 < qd₀ := Nat.cast_pos.mpr (cfDenSeq_pos had₀)
    have hprev₀ : (cfDenPrev (Function.update a (n + 1) d₀) (n + 1) : ℝ) ≤ qd₀ :=
      Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq had₀)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 : qd₀ * (((V : ℝ) + 1) * qd₀ +
        (cfDenPrev (Function.update a (n + 1) d₀) (n + 1) : ℝ)) ≤
        2 * ((V : ℝ) + 1) * qd₀ ^ 2 := by nlinarith
    have h3 : qd₀ ^ 2 ≤ ((M : ℝ) + 1) ^ 2 * q ^ 2 :=
      (pow_le_pow_left₀ hqd₀_pos.le hqd₀_le 2).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * ((V : ℝ) + 1) by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hgap_ge
    (show 0 ≤ 2 * ((M : ℝ) + 1) ^ 2 * ((V : ℝ) + 1) by positivity)
  have hsimp : 2 * ((M : ℝ) + 1) ^ 2 * ((V : ℝ) + 1) *
      (1 / (2 * ((M : ℝ) + 1) ^ 2 * ((V : ℝ) + 1) * q ^ 2)) = 1 / q ^ 2 := by
    field_simp
  exact hdiam_le.trans (hsimp ▸ hmul)

/-- Margin-to-diameter lower bound when `2 ≤ v`: for positive prefix `a` of length `n` and
`2 ≤ v ≤ V`, both `rangeLeftMargin a n v` and `rangeRightMargin a n V` are at least
`(v / (4 * (V + 1 - v))) * Metric.diam (digitCylinderRange a n v V)`. -/
theorem mul_diam_digitCylinderRange_le_margins_of_two_le {a : ℕ → ℕ} {n v V : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hv : 2 ≤ v) (hvV : v ≤ V) :
    ((v : ℝ) / (4 * ((V : ℝ) + 1 - (v : ℝ)))) * Metric.diam (digitCylinderRange a n v V) ≤
        rangeLeftMargin a n v ∧
      ((v : ℝ) / (4 * ((V : ℝ) + 1 - (v : ℝ)))) * Metric.diam (digitCylinderRange a n v V) ≤
        rangeRightMargin a n V := by
  have hv1 : 1 ≤ v := by omega
  have hnot1 : ¬ v ≤ 1 := by omega
  set q : ℝ := (cfDenSeq a n : ℝ)
  set q' : ℝ := (cfDenPrev a n : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hv_r : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hvV_r : (v : ℝ) < (V : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hvV
  have hdiam_le : Metric.diam (digitCylinderRange a n v V) ≤
      ((V : ℝ) + 1 - (v : ℝ)) / ((v : ℝ) * (((V : ℝ) + 1) * q + q') * q) := by
    rw [diam_digitCylinderRange ha hv1 hvV, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (v : ℝ) * q ≤ (v : ℝ) * q + q' := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (((V : ℝ) + 1 - (v : ℝ))) * (((V : ℝ) + 1) * q + q') by positivity)]
  have hlhs_le : ((v : ℝ) / (4 * ((V : ℝ) + 1 - (v : ℝ)))) *
      Metric.diam (digitCylinderRange a n v V) ≤
      1 / (4 * q * (((V : ℝ) + 1) * q + q')) := by
    refine (mul_le_mul_of_nonneg_left hdiam_le (by positivity)).trans_eq ?_
    have hne : (V : ℝ) + 1 - (v : ℝ) ≠ 0 := (sub_pos.mpr hvV_r).ne'
    have hv_ne : (v : ℝ) ≠ 0 := by positivity
    field_simp [hne, hv_ne]
  refine ⟨hlhs_le.trans ?_, hlhs_le.trans ?_⟩
  · rw [rangeLeftMargin_def]; simp only [hnot1, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : q + q' ≤ 2 * q := by linarith
    have h2 : (v : ℝ) * q + q' ≤ (((V : ℝ) + 1) * q + q') := by nlinarith
    have h3 : (q + q') * ((v : ℝ) * q + q') ≤ 2 * q * (((V : ℝ) + 1) * q + q') :=
      (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    have h4 : 1 ≤ 2 * ((v : ℝ) - 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ (v : ℝ) - 1 by linarith),
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * q * (((V : ℝ) + 1) * q + q') by positivity)]
  · rw [rangeRightMargin_def]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_pos hq (show 0 < ((V : ℝ) + 1) * q + q' by positivity)])

end GapEstimation

/-! ### Section 3: Dyadic Burst Child-Cylinder Ball Counting -/

section BurstBallCounting

private lemma abs_cylinderParamEval_inv_sub {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    |cylinderParamEval a n (1 / z₂) - cylinderParamEval a n (1 / z₁)| =
      |z₂ - z₁| /
        ((z₁ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (z₂ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hsub := cylinderParamEval_sub ha (show 0 ≤ 1 / z₁ by positivity)
    (show 0 ≤ 1 / z₂ by positivity)
  have hden1 := cylinderParamEval_den_pos ha (show 0 ≤ 1 / z₁ by positivity)
  have hden2 := cylinderParamEval_den_pos ha (show 0 ≤ 1 / z₂ by positivity)
  have hprod_pos : 0 < (z₁ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
      (z₂ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by positivity
  have halg : (1 / z₂ - 1 / z₁) /
      (((cfDenSeq a n : ℝ) + 1 / z₂ * (cfDenPrev a n : ℝ)) *
        ((cfDenSeq a n : ℝ) + 1 / z₁ * (cfDenPrev a n : ℝ))) =
      -(z₂ - z₁) /
        ((z₁ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) *
          (z₂ * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
    rw [div_eq_div_iff (mul_pos hden2 hden1).ne' hprod_pos.ne']
    field_simp [hz₁.ne', hz₂.ne']; ring
  rw [hsub, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, halg, abs_div,
    abs_neg, abs_of_pos hprod_pos]

private lemma sub_le_mul_abs_cylinderParamEval_inv_sub {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {X z₁ z₂ : ℝ} (hX : 1 ≤ X)
    (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 2 * X + 1) :
    z₂ - z₁ ≤ 16 * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 *
      |cylinderParamEval a n (1 / z₂) - cylinderParamEval a n (1 / z₁)| := by
  set q1 : ℝ := (cfDenSeq a n : ℝ)
  set q0 : ℝ := (cfDenPrev a n : ℝ)
  have hq1 : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq0 : 0 ≤ q0 := Nat.cast_nonneg _
  have hq_le : q0 ≤ q1 := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hz₂_pos : 0 < z₂ := hz₁.trans_le hz₁₂
  rw [abs_cylinderParamEval_inv_sub ha hz₁ hz₂_pos, abs_of_nonneg (sub_nonneg.mpr hz₁₂)]
  have hprod : (z₁ * q1 + q0) * (z₂ * q1 + q0) ≤ 16 * X ^ 2 * q1 ^ 2 :=
    (mul_le_mul (show z₁ * q1 + q0 ≤ 4 * X * q1 by nlinarith)
      (show z₂ * q1 + q0 ≤ 4 * X * q1 by nlinarith)
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hz₁₂)]

private lemma closedCylinder_update_subset_param_Icc {a : ℕ → ℕ} {n d : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ closedCylinder (Function.update a (n + 1) d) (n + 1)) :
    ∃ u ∈ Set.Icc (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)), cylinderParamEval a n u = x := by
  have had : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [closedCylinder_eq_image had] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  have hpos : 0 < (Function.update a (n + 1) d (n + 1) : ℝ) + t := by simpa using by linarith
  rw [cylinderParamEval_succ _ n hpos, Function.update_self,
    cylinderParamEval_congr (b := a) (fun j _ h2 ↦ by simp [show j ≠ n + 1 by omega]),
    gaussBranch_eq_inv]
  exact ⟨((d : ℝ) + t)⁻¹, ⟨by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith),
    by rw [one_div]; exact inv_anti₀ hd_pos (by linarith)⟩, rfl⟩

/-- **Dyadic burst digit localization**: if `x` and `y` lie in child `closedCylinder`s for digits
`d₀, d ∈ sparseBurstRange c A (n + 1)` and `y ∈ Metric.ball x r`, then
`d ∈ [d₀ - K, d₀ + K]` with `K = ⌊16 * r * (c * A ^ (n + 1)) ^ 2 * q_n ^ 2⌋₊ + 1`. -/
theorem mem_Icc_of_mem_closedCylinder_of_mem_ball {a : ℕ → ℕ} {n d d₀ : ℕ} {c A x y r : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hge : 1 ≤ c * A ^ (n + 1))
    (hd : d ∈ sparseBurstRange c A (n + 1)) (hd₀ : d₀ ∈ sparseBurstRange c A (n + 1))
    (hx : x ∈ closedCylinder (Function.update a (n + 1) d₀) (n + 1))
    (hy : y ∈ closedCylinder (Function.update a (n + 1) d) (n + 1))
    (hyB : y ∈ Metric.ball x r) :
    d ∈ Finset.Icc
      (d₀ - (⌊16 * r * (c * A ^ (n + 1)) ^ 2 * (cfDenSeq a n : ℝ) ^ 2⌋₊ + 1))
      (d₀ + (⌊16 * r * (c * A ^ (n + 1)) ^ 2 * (cfDenSeq a n : ℝ) ^ 2⌋₊ + 1)) := by
  set X : ℝ := c * A ^ (n + 1)
  set K : ℕ := ⌊16 * r * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2⌋₊ + 1
  have hd1 := one_le_of_mem_sparseBurstRange hd
  have hd₀1 := one_le_of_mem_sparseBurstRange hd₀
  have hd_hi : (d : ℝ) < 2 * X := by
    have h := (mem_sparseBurstRange_iff.mp hd).2; rwa [mul_assoc] at h
  have hd₀_hi : (d₀ : ℝ) < 2 * X := by
    have h := (mem_sparseBurstRange_iff.mp hd₀).2; rwa [mul_assoc] at h
  obtain ⟨u₀, hu₀, rfl⟩ := closedCylinder_update_subset_param_Icc ha hd₀1 hx
  obtain ⟨u, hu, rfl⟩ := closedCylinder_update_subset_param_Icc ha hd1 hy
  rw [Metric.mem_ball, Real.dist_eq] at hyB
  have hK_gt : 16 * r * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 < (K : ℝ) := by
    dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have hparam_dist : ∀ {z₁ z₂ : ℝ}, 0 < z₁ → z₁ ≤ z₂ →
      ((u ≤ 1 / z₂ ∧ 1 / z₁ ≤ u₀) ∨ (u₀ ≤ 1 / z₂ ∧ 1 / z₁ ≤ u)) →
      |cylinderParamEval a n (1 / z₂) - cylinderParamEval a n (1 / z₁)| < r := by
    intro z₁ z₂ hz₁ hz₁₂ hsep
    have hz₂ : 0 < z₂ := hz₁.trans_le hz₁₂
    have hu_nn : u ∈ Ici (0 : ℝ) := le_trans (by positivity) hu.1
    have hu₀_nn : u₀ ∈ Ici (0 : ℝ) := le_trans (by positivity) hu₀.1
    have hz₁_nn : 1 / z₁ ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
    have hz₂_nn : 1 / z₂ ∈ Ici (0 : ℝ) := show 0 ≤ _ by positivity
    have hinv_le : 1 / z₂ ≤ 1 / z₁ := one_div_le_one_div_of_le hz₁ hz₁₂
    rcases Nat.even_or_odd n with he | ho
    · have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
      have h12 := hm hz₂_nn hz₁_nn hinv_le
      rcases hsep with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hL := hm hu_nn hz₂_nn hA; have hR := hm hz₁_nn hu₀_nn hB
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [le_abs_self (cylinderParamEval a n u - cylinderParamEval a n u₀),
          neg_le_abs (cylinderParamEval a n u - cylinderParamEval a n u₀)]
      · have hL := hm hu₀_nn hz₂_nn hA; have hR := hm hz₁_nn hu_nn hB
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [le_abs_self (cylinderParamEval a n u - cylinderParamEval a n u₀),
          neg_le_abs (cylinderParamEval a n u - cylinderParamEval a n u₀)]
    · have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
      have h12 := hm hz₂_nn hz₁_nn hinv_le
      rcases hsep with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hR := hm hu_nn hz₂_nn hA; have hL := hm hz₁_nn hu₀_nn hB
        rw [abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [le_abs_self (cylinderParamEval a n u - cylinderParamEval a n u₀),
          neg_le_abs (cylinderParamEval a n u - cylinderParamEval a n u₀)]
      · have hR := hm hu₀_nn hz₂_nn hA; have hL := hm hz₁_nn hu_nn hB
        rw [abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [le_abs_self (cylinderParamEval a n u - cylinderParamEval a n u₀),
          neg_le_abs (cylinderParamEval a n u - cylinderParamEval a n u₀)]
  rw [Finset.mem_Icc]; refine ⟨?_, ?_⟩
  · by_cases hle : d + 1 ≤ d₀
    · have hleR : (d : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast hle
      have hsub := sub_le_mul_abs_cylinderParamEval_inv_sub ha hge
        (by positivity : 0 < (d : ℝ) + 1) hleR (by linarith : (d₀ : ℝ) ≤ 2 * X + 1)
      have hlt_r := hparam_dist (by positivity : 0 < (d : ℝ) + 1) hleR (Or.inr ⟨hu₀.2, hu.1⟩)
      have hmul := mul_le_mul_of_nonneg_left hlt_r.le
        (show 0 ≤ 16 * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 by positivity)
      have hnat : d₀ < d + 1 + K := by exact_mod_cast (by linarith : (d₀ : ℝ) < (d : ℝ) + 1 + K)
      omega
    · omega
  · by_cases hle : d₀ + 1 ≤ d
    · have hleR : (d₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hle
      have hsub := sub_le_mul_abs_cylinderParamEval_inv_sub ha hge
        (by positivity : 0 < (d₀ : ℝ) + 1) hleR (by linarith : (d : ℝ) ≤ 2 * X + 1)
      have hlt_r := hparam_dist (by positivity : 0 < (d₀ : ℝ) + 1) hleR (Or.inl ⟨hu.2, hu₀.1⟩)
      have hmul := mul_le_mul_of_nonneg_left hlt_r.le
        (show 0 ≤ 16 * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 by positivity)
      have hnat : d < d₀ + 1 + K := by exact_mod_cast (by linarith : (d : ℝ) < (d₀ : ℝ) + 1 + K)
      omega
    · omega

/-- **Dyadic burst child-counting lemma**: if `x` lies in the child `closedCylinder` at digit
`d₀ ∈ sparseBurstRange c A (n + 1)` and `r ≥ rangeRightMargin (update a (n + 1) d₀) (n + 1) V`,
there is a subset `S ⊆ sparseBurstRange c A (n + 1)` containing every burst digit whose child
`closedCylinder` meets `Metric.ball x r`, with both
`S.card ≤ (sparseBurstRange c A (n + 1)).card` and
`(S.card : ℝ) ≤ 90 * (V + 2) * r * (c * A ^ (n + 1)) ^ 2 * q_n ^ 2`. -/
theorem card_sparseBurstRange_children_inter_ball_le {a : ℕ → ℕ} {n d₀ V : ℕ} {c A x r : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hge : 1 ≤ c * A ^ (n + 1))
    (hd₀ : d₀ ∈ sparseBurstRange c A (n + 1))
    (hx : x ∈ closedCylinder (Function.update a (n + 1) d₀) (n + 1))
    (hr : rangeRightMargin (Function.update a (n + 1) d₀) (n + 1) V ≤ r) :
    ∃ S : Finset ℕ, S ⊆ sparseBurstRange c A (n + 1) ∧
      (∀ d ∈ sparseBurstRange c A (n + 1),
        (closedCylinder (Function.update a (n + 1) d) (n + 1) ∩ Metric.ball x r).Nonempty →
          d ∈ S) ∧
      S.card ≤ (sparseBurstRange c A (n + 1)).card ∧
      (S.card : ℝ) ≤ 90 * ((V : ℝ) + 2) * r * (c * A ^ (n + 1)) ^ 2 * (cfDenSeq a n : ℝ) ^ 2 := by
  set X : ℝ := c * A ^ (n + 1)
  set K : ℕ := ⌊16 * r * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2⌋₊ + 1
  let S := sparseBurstRange c A (n + 1) ∩ Finset.Icc (d₀ - K) (d₀ + K)
  refine ⟨S, Finset.inter_subset_left, ?_, Finset.card_le_card Finset.inter_subset_left, ?_⟩
  · intro d hd ⟨y, hyC, hyB⟩
    exact Finset.mem_inter.mpr
      ⟨hd, mem_Icc_of_mem_closedCylinder_of_mem_ball ha hge hd hd₀ hx hyC hyB⟩
  · have hd₀1 := one_le_of_mem_sparseBurstRange hd₀
    have had₀ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₀ j := fun j h1 h2 ↦ by
      rcases eq_or_lt_of_le h2 with rfl | _
      · simpa using hd₀1
      · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
    have hr0 : 0 ≤ r := (rangeRightMargin_pos had₀ V).le.trans hr
    have hcard_K : S.card ≤ 2 * K + 1 := by
      have h : S.card ≤ (Finset.Icc (d₀ - K) (d₀ + K)).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Nat.card_Icc] at h; omega
    have hS : (S.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast hcard_K
    have hK_le : (K : ℝ) ≤ 16 * r * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 + 1 := by
      dsimp only [K]; push_cast
      linarith [Nat.floor_le (show 0 ≤ 16 * r * X ^ 2 * (cfDenSeq a n : ℝ) ^ 2 by positivity)]
    set q : ℝ := (cfDenSeq a n : ℝ)
    set qd₀ : ℝ := (cfDenSeq (Function.update a (n + 1) d₀) (n + 1) : ℝ)
    have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
    have hqd₀_pos : 0 < qd₀ := Nat.cast_pos.mpr (cfDenSeq_pos had₀)
    have hd₀_hi : (d₀ : ℝ) < 2 * X := by
      have h := (mem_sparseBurstRange_iff.mp hd₀).2; rwa [mul_assoc] at h
    have hqd₀_le : qd₀ ≤ 3 * X * q := by
      have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_update_succ_eq a n d₀)
      push_cast at hrec; dsimp [qd₀]; rw [hrec]
      have hprev_le : (cfDenPrev a n : ℝ) ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
      nlinarith
    have hprev₀ : (cfDenPrev (Function.update a (n + 1) d₀) (n + 1) : ℝ) ≤ qd₀ :=
      Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq had₀)
    have h1_le_margin : 1 ≤ 9 * ((V : ℝ) + 2) * X ^ 2 * q ^ 2 *
        rangeRightMargin (Function.update a (n + 1) d₀) (n + 1) V := by
      rw [rangeRightMargin_def, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      have hden : qd₀ * (((V : ℝ) + 1) * qd₀ +
          (cfDenPrev (Function.update a (n + 1) d₀) (n + 1) : ℝ)) ≤
          ((V : ℝ) + 2) * qd₀ ^ 2 := by nlinarith
      have hsq : qd₀ ^ 2 ≤ 9 * X ^ 2 * q ^ 2 :=
        (pow_le_pow_left₀ hqd₀_pos.le hqd₀_le 2).trans_eq (by ring)
      nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (V : ℝ) + 2 by positivity)]
    have h1_le : 1 ≤ 9 * ((V : ℝ) + 2) * X ^ 2 * q ^ 2 * r :=
      h1_le_margin.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    have hprod_nn : 0 ≤ r * X ^ 2 * q ^ 2 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) V]

end BurstBallCounting

/-! ### Section 4: Compiling Counterexamples and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Strict positivity of the sibling basic-cylinder separation for all `1 ≤ d₁ < d₂` (even when
`sparseDigitLower ... (n + 2) = 1`), driven by `rangeRightMargin` on the `d₂`-side. -/
theorem sibling_sparseBasicCylinder_gap_pos (nSeq : ℕ → ℕ) (N M : ℕ) (c₁ c₂ A₁ A₂ : ℝ)
    {a : ℕ → ℕ} {n d₁ d₂ : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hd₁ : 1 ≤ d₁)
    (hlt : d₁ < d₂) :
    0 < rangeLeftMargin (Function.update a (n + 1) d₁) (n + 1)
          (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)) +
        rangeRightMargin (Function.update a (n + 1) d₂) (n + 1)
          (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) := by
  have had₁ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₁ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  have had₂ : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d₂ j := fun j h1 h2 ↦ by
    rcases eq_or_lt_of_le h2 with rfl | _
    · simpa using hd₁.trans hlt.le
    · simpa [show j ≠ n + 1 by omega] using ha j h1 (by omega)
  exact add_pos_of_nonneg_of_pos (rangeLeftMargin_nonneg had₁ _) (rangeRightMargin_pos had₂ _)

/-- Boundary-margin witness: when `v = 1`, `digitCylinderRange (Function.update a 1 1) 1 1 M`
touches the left endpoint `1 / 2` of `closedCylinder (Function.update a 1 1) 1`
(`rangeLeftMargin = 0`), while the sibling at `d₂ = 2` has strictly positive right margin
`1 / (4 * M + 6)`. -/
theorem erratum_gap_left_margin_zero_witness (M : ℕ) (hM : 1 ≤ M) :
    let a : ℕ → ℕ := fun _ ↦ 1
    let J₁ := digitCylinderRange (Function.update a 1 1) 1 1 M
    (1 / 2 : ℝ) = cylinderLeft (Function.update a 1 1) 1 ∧
      (1 / 2 : ℝ) ∈ closure J₁ ∧
      rangeLeftMargin (Function.update a 1 1) 1 1 = 0 ∧
      rangeRightMargin (Function.update a 1 2) 1 M = 1 / (4 * (M : ℝ) + 6) := by
  intro a J₁
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ Function.update a 1 1 j := fun j _ _ ↦ by
    by_cases hj : j = 1 <;> simp [hj, a]
  have hcl1 := closure_digitCylinderRange ha1 le_rfl hM
  have hnot_even : ¬ Even (1 : ℕ) := by decide
  have hcylL : (1 / 2 : ℝ) = cylinderLeft (Function.update a 1 1) 1 := by
    rw [cylinderLeft_of_odd _ odd_one]
    simp [a, cfNumZeroPrev_one, cfDenPrev_one]; norm_num
  have hL1 : digitCylinderRangeLeft (Function.update a 1 1) 1 1 M = 1 / 2 := by
    rw [digitCylinderRangeLeft_def]; simp [hnot_even, a]; norm_num
  have hlt1 := digitCylinderRangeLeft_lt_right ha1 le_rfl hM
  have hmem : (1 / 2 : ℝ) ∈ closure J₁ := by
    dsimp [J₁]; rw [hcl1]; exact ⟨by linarith, by linarith⟩
  have hL0 : rangeLeftMargin (Function.update a 1 1) 1 1 = 0 := by simp [rangeLeftMargin_def]
  have hR2 : rangeRightMargin (Function.update a 1 2) 1 M = 1 / (4 * (M : ℝ) + 6) := by
    rw [rangeRightMargin_def]; simp only [cfDenSeq_one, Function.update_self, cfDenPrev_one]
    push_cast; field_simp; ring
  exact ⟨hcylL, hmem, hL0, hR2⟩

/-- Counterexample to the literal `1 / M` gap lower bound: for every `M ≥ 2`, the exact gap between
`J_1(1)` and its adjacent order-1 basic cylinder `J_1(2)` (with `a_2 ∈ {1, ..., M}`) is
`1 / (2 * (2 * M + 3))`, which is strictly smaller than
`(1 / M) * |J_1(1)| = 1 / (2 * (M + 2))`. -/
theorem erratum_gap_bound_literal_counterexample (M : ℕ) (hM : 2 ≤ M) :
    let a : ℕ → ℕ := fun _ ↦ 1
    let gap := digitCylinderRangeLeft (Function.update a 1 1) 1 1 M -
      digitCylinderRangeRight (Function.update a 1 2) 1 1 M
    let diam1 := Metric.diam (digitCylinderRange (Function.update a 1 1) 1 1 M)
    gap = 1 / (2 * (2 * (M : ℝ) + 3)) ∧
      (1 / (M : ℝ)) * diam1 = 1 / (2 * ((M : ℝ) + 2)) ∧
      gap < (1 / (M : ℝ)) * diam1 := by
  intro a gap diam1
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ Function.update a 1 1 j := fun j _ _ ↦ by
    by_cases hj : j = 1 <;> simp [hj, a]
  have hnot_even : ¬ Even (1 : ℕ) := by decide
  have hL1 : digitCylinderRangeLeft (Function.update a 1 1) 1 1 M = 1 / 2 := by
    rw [digitCylinderRangeLeft_def]; simp [hnot_even, a]; norm_num
  have hR2 : digitCylinderRangeRight (Function.update a 1 2) 1 1 M =
      ((M : ℝ) + 1) / (2 * (M : ℝ) + 3) := by
    rw [digitCylinderRangeRight_def]
    simp only [hnot_even, ↓reduceIte, cfNumSeqInt_one, cfNumZeroPrev_one, cfDenSeq_one,
      cfDenPrev_one, Function.update_self, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add]
    push_cast; field_simp; ring
  have hgap : gap = 1 / (2 * (2 * (M : ℝ) + 3)) := by
    dsimp [gap]; rw [hL1, hR2]; field_simp; ring
  have hdiam : (1 / (M : ℝ)) * diam1 = 1 / (2 * ((M : ℝ) + 2)) := by
    dsimp [diam1]
    rw [diam_digitCylinderRange ha1 le_rfl hM1]
    simp only [cfDenSeq_one, cfDenPrev_one, Function.update_self, Nat.cast_one]
    field_simp [hM_pos.ne']; ring
  refine ⟨hgap, hdiam, ?_⟩
  rw [hgap, hdiam, one_div_lt_one_div (by positivity) (by positivity)]
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- Polynomial-$M$ factor witness: at `M = 20`, comparing a child cylinder at `d = 1` against the
right margin of its sibling at `d₀ = M` exceeds `16 * M`, demonstrating why
`diam_child_le_mul_rangeRightMargin_update` carries the cubic `(M + 1) ^ 2 * (V + 1)` factor. -/
theorem erratum_gap_linear_factor_counterexample :
    let a : ℕ → ℕ := fun _ ↦ 1
    let M : ℕ := 20
    Metric.diam (digitCylinderRange (Function.update a 1 1) 1 1 M) >
      16 * (M : ℝ) * rangeRightMargin (Function.update a 1 M) 1 M := by
  intro a M
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ Function.update a 1 1 j := fun j _ _ ↦ by
    by_cases hj : j = 1 <;> simp [hj, a]
  rw [diam_digitCylinderRange ha1 le_rfl (by decide : 1 ≤ M), rangeRightMargin_def]
  simp only [cfDenSeq_one, Function.update_self, cfDenPrev_one, M]; norm_num

/-- **Non-vacuity witness**: for any admissible sparse parameters (`1 ≤ nSeq 0`,
`∀ k, nSeq k + 2 ≤ nSeq (k + 1)`, `1 ≤ N`, `1 ≤ M`, `1 ≤ c₁ * A₁ ^ nSeq k`,
`1 ≤ c₂ * A₂ ^ nSeq k`), `sparseCantorSet nSeq N M c₁ c₂ A₁ A₂` is nonempty and contained in
`consecBandSet c₁ c₂ A₁ A₂`. -/
theorem sparseCantorSet_nonempty {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M)
    {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : ∀ k, 1 ≤ c₁ * A₁ ^ nSeq k) (hc₂ : ∀ k, 1 ≤ c₂ * A₂ ^ nSeq k) :
    (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂).Nonempty := by
  let ω : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ := fun k ↦
    (fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hM⟩⟩,
      ⟨(sparseBurstRange_nonempty (hc₁ k)).choose,
        (sparseBurstRange_nonempty (hc₁ k)).choose_spec⟩,
      ⟨(sparseBurstRange_nonempty (hc₂ k)).choose,
        (sparseBurstRange_nonempty (hc₂ k)).choose_spec⟩)
  exact ⟨sparseBlockEval nSeq N ω, sparseBlockEval_mem_sparseCantorSet h0 hstep hN ω⟩

end ErrataAndWitnesses

end Papers.arxiv_2208_09091
