module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05290.KachurovskiiRates

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pointwise Scaling Exponents and Logarithmic Ergodic Decay Rates

For a unitary operator `U` on a complex Hilbert space `H` and vector `ψ : H`, this module relates
the lower and upper pointwise scaling exponents of
`(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)` at `1 : Circle` to the logarithmic
decay quotients of `‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2`, proves the two-sided
asymptotic envelope when the exponents coincide, constructs a critical `d = 2` example on
`Circle.mulZUnitary` whose squared ergodic error is not eventually bounded by `K ^ (-2)`, and
instantiates the `d = 1` Haar benchmark, all proved under standard Lean axioms.

## Main declarations

- Pointwise exponent bounds and identities: `liminf_log_ergodicAvgOp_le_lowerPointwiseExpAtOne`,
  `limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne`,
  `liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne`,
  `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record`,
  `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq`,
  `tendsto_log_ergodicAvgOp_of_eq_pointwiseExpAtOne`,
  `eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne`.
- Critical `d = 2` witness and Haar `d = 1` benchmark:
  `exists_eq_two_pointwiseExpAtOne_and_not_eventually_le_inv_sq`,
  `tendsto_log_ergodicAvgOp_mulZUnitary_constOneLp`,
  `eventually_rpow_le_norm_sq_ergodicAvgOp_mulZUnitary_constOneLp`.

## Source correspondence

Corresponds to M. Aloisio, S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral
measures and convergence rates in von Neumann's Ergodic Theorem*
(`sn-article.tex`, `arXiv:2209.05290`):
- Theorem 3 (`\label{maintheorem}`, `\eqref{eq0020}`, `\eqref{eq0010}`, `\eqref{eq0a}`,
  `\eqref{eq0b}`, `\eqref{eq05dd}`, lines 196–203, 356–446):
  `liminf_log_ergodicAvgOp_le_lowerPointwiseExpAtOne`,
  `limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne`,
  `liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne`,
  `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record`,
  `limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq`,
  `tendsto_log_ergodicAvgOp_of_eq_pointwiseExpAtOne`.
- Remark 3 (envelope and `d = 2` sharpness, lines 205–214):
  `eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne`,
  `exists_eq_two_pointwiseExpAtOne_and_not_eventually_le_inv_sq`.

## Formalization Notes

In the proof of `\eqref{eq0010}` of Theorem 3 (`sn-article.tex`, lines 423–436), extracting a
subsequence `K_{l_m}` from `K_l` satisfying `\eqref{eq04cccc}` that also achieves the running
maxima `\eqref{eq05dd}` over `1 ≤ j ≤ K_{l_m}` is not valid in general, and unamended
`\eqref{eq0010}` can fail under the stated hypotheses; see `README.md#formalization-notes`
and `Papers/arxiv_2209_05290/Counterexamples.lean`. Equation `\eqref{eq0020}`, `\eqref{eq0a}`–
`\eqref{eq0b}`, and Remark 3 hold as stated, while `\eqref{eq0010}` holds under `\eqref{eq05dd}`
(`limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record`) or when the lower and
upper pointwise exponents coincide (`limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq`).
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### Pointwise scaling exponent identities and asymptotic envelopes -/

private lemma tendsto_log_succ_div_log :
    Tendsto (fun K : ℕ ↦ Real.log ((K : ℝ) + 1) / Real.log (K : ℝ)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun K : ℕ ↦ Real.log (1 + 1 / (K : ℝ))) atTop (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
        (tendsto_const_nhds.add hinv0)
  have h10 : Tendsto (fun K : ℕ ↦ (1 : ℝ) + Real.log (1 + 1 / (K : ℝ)) / Real.log (K : ℝ))
      atTop (𝓝 1) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog1.div_atTop hlog_top)
  refine h10.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
  rw [show (K : ℝ) + 1 = (K : ℝ) * (1 + 1 / (K : ℝ)) by field_simp [hK_pos.ne'],
    Real.log_mul hK_pos.ne' (by positivity), add_div, div_self hlog_pos.ne']

private lemma tendsto_const_div_log (c : ℝ) :
    Tendsto (fun K : ℕ ↦ c / Real.log (K : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_ereal_le_of_eventually_le_add_zero {u v r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hle : ∀ᶠ K : ℕ in atTop, u K ≤ v K + r K) :
    Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top; · exact le_top
  rcases eq_or_ne b ⊥ with rfl | hb_bot; · exact absurd hb not_lt_bot
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  obtain ⟨c, hvc, hcb⟩ : ∃ c : ℝ,
      Filter.limsup (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop < (c : EReal) ∧ c < b := by
    rcases eq_or_ne (Filter.limsup (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop) ⊥ with hv | hv
    · exact ⟨b - 1, hv ▸ EReal.bot_lt_coe _, by linarith⟩
    · lift (Filter.limsup (fun K : ℕ ↦ ((v K : ℝ) : EReal)) atTop) to ℝ using
        ⟨ne_of_lt (hb.trans (EReal.coe_lt_top b)), hv⟩ with a
      have hab : a < b := EReal.coe_lt_coe_iff.1 hb
      exact ⟨(a + b) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hle, (Filter.eventually_lt_of_limsup_lt hvc).mono fun _ h ↦
    EReal.coe_lt_coe_iff.1 h, hr.eventually (gt_mem_nhds (sub_pos.2 hcb))] with K hK hvK hrK
  exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma measureReal_halfOpenArc_pos_of_eventually {μ : Measure Circle} [IsFiniteMeasure μ]
    (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)) {ε : ℝ} (hε : 0 < ε) :
    0 < μ.real (halfOpenArc ε) := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hpos : 0 < μ (halfOpenArc ε) :=
    (hsub ⟨lt_min hε (half_pos hδ₀), (min_le_right _ _).trans_lt (half_lt_self hδ₀)⟩).trans_le
      (measure_mono (halfOpenArc_mono (min_le_left _ _)))
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)

section SpectralRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma log_ergodicAvgOp_div_le_of_le_inv (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε_le : ε ≤ 1 / (K : ℝ))
    (hμ_pos : 0 <
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε)) :
    Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) / (-Real.log (K : ℝ)) ≤
      (Real.log
        (((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε)) -
        Real.log 4) / (-Real.log (K : ℝ)) := by
  have hlogK_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
  have h1 := Real.log_le_log (div_pos hμ_pos (by norm_num))
    (measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp_of_le_inv U hU ψ
      (le_trans (by decide : 1 ≤ 2) hK) hε_le)
  rw [Real.log_div hμ_pos.ne' (by norm_num)] at h1
  rw [div_neg, div_neg, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h1 hlogK_pos.le

private lemma neg_sub_log_div_le_log_ergodicAvgOp (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) {C β : ℝ} (hC : 0 < C) {K : ℕ} (hK : 2 ≤ K)
    (hpos : 0 < ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖)
    (hle : ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C * (K : ℝ) ^ β) :
    -β - Real.log C / Real.log (K : ℝ) ≤
      Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) / (-Real.log (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
  have hlogK_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
  have h1 := Real.log_le_log (sq_pos_of_pos hpos) hle
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hK_pos β).ne', Real.log_rpow hK_pos] at h1
  have hdiv : (Real.log C + β * Real.log (K : ℝ)) / (-Real.log (K : ℝ)) ≤
      Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) / (-Real.log (K : ℝ)) := by
    rw [div_neg, div_neg, neg_le_neg_iff]; exact div_le_div_of_nonneg_right h1 hlogK_pos.le
  exact (le_of_eq (by field_simp [hlogK_pos.ne']; ring)).trans hdiv

/-- Unconditional lower-exponent upper bound: the limit inferior of the logarithmic ergodic decay
quotient never exceeds `lowerPointwiseExpAtOne` of the deflated spectral measure. -/
theorem liminf_log_ergodicAvgOp_le_lowerPointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) :
    Filter.liminf (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop ≤
      lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  change Filter.liminf _ atTop ≤ lowerPointwiseExpAtOne μ
  by_cases htop : lowerPointwiseExpAtOne μ = ⊤; · rw [htop]; exact le_top
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) := by
    by_contra hnot; exact htop (lowerPointwiseExpAtOne_of_not_eventually_pos hnot)
  lift (lowerPointwiseExpAtOne μ) to ℝ using
    ⟨htop, ne_of_gt ((EReal.bot_lt_coe 0).trans_le lowerPointwiseExpAtOne_nonneg)⟩ with d hd
  have hd₀ : 0 ≤ d := EReal.coe_nonneg.1 (hd ▸ lowerPointwiseExpAtOne_nonneg)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top; · exact le_top
  lift b to ℝ using ⟨hb_top, ne_of_gt ((EReal.bot_lt_coe d).trans hb)⟩
  let r' : ℝ := (d + b) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith [EReal.coe_lt_coe_iff.1 hb]
  have hr'b : r' < b := by dsimp only [r']; linarith [EReal.coe_lt_coe_iff.1 hb]
  have hlim_f : Tendsto (fun K : ℕ ↦
      r' * (Real.log ((K : ℝ) + 1) / Real.log (K : ℝ)) + Real.log 4 / Real.log (K : ℝ))
      atTop (𝓝 r') := by
    simpa [mul_one, add_zero] using
      (tendsto_const_nhds.mul tendsto_log_succ_div_log).add (tendsto_const_div_log _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop 2).and (hlim_f.eventually (gt_mem_nhds hr'b)))
  have hfreq_ε : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Real.log (μ.real (halfOpenArc ε)) / Real.log ε < r' := by
    have h1 : Filter.liminf
        (fun ε : ℝ ↦ ((Real.log (μ.real (halfOpenArc ε)) / Real.log ε) : EReal))
        (𝓝[>] (0 : ℝ)) < (r' : EReal) := by
      rw [← lowerPointwiseExpAtOne_of_eventually_pos hev, ← hd]
      exact EReal.coe_lt_coe_iff.2 (by dsimp only [r']; linarith [EReal.coe_lt_coe_iff.1 hb])
    exact (Filter.frequently_lt_of_liminf_lt (h := h1)).mono fun _ h ↦ EReal.coe_lt_coe_iff.1 h
  refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.2 fun N ↦ ?_)
  let M : ℕ := max N N₀
  obtain ⟨ε, ⟨hε₀, hε_hi⟩, hquot⟩ := Filter.frequently_iff.1 hfreq_ε
    (Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < 1 / ((M : ℝ) + 1) by positivity) zero_lt_one))
  let K : ℕ := Nat.floor (1 / ε)
  have hM1_lt : ((M : ℝ) + 1) < 1 / ε := (lt_div_iff₀ hε₀).2 (by
    linarith [(lt_div_iff₀ (show (0 : ℝ) < (M : ℝ) + 1 by positivity)).1
      (lt_of_lt_of_le hε_hi (min_le_left _ _))])
  have hMK : M ≤ K := (Nat.le_succ M).trans (Nat.le_floor (by push_cast; exact hM1_lt.le))
  obtain ⟨hK2, hfK⟩ := hN₀ K ((le_max_right N N₀).trans hMK)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK2)
  have hlogK_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK2))
  have hε_le_invK : ε ≤ 1 / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos, mul_comm]; exact (le_div_iff₀ hε₀).1 (Nat.floor_le (by positivity))
  have hinvK1_lt_ε : 1 / ((K : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε₀).1 (Nat.lt_floor_add_one (1 / ε))]
  have hlogε_gt : -Real.log ((K : ℝ) + 1) < Real.log ε := by
    simpa [one_div, Real.log_inv] using Real.log_lt_log (by positivity) hinvK1_lt_ε
  have hlogμ_gt : -r' * Real.log ((K : ℝ) + 1) < Real.log (μ.real (halfOpenArc ε)) := by
    have h1 := (div_lt_iff_of_neg
      (Real.log_neg hε₀ (lt_of_lt_of_le hε_hi (min_le_right _ _)))).1 hquot
    linarith [mul_lt_mul_of_pos_left hlogε_gt hr'_pos]
  have hle_q := log_ergodicAvgOp_div_le_of_le_inv U hU ψ hK2 hε_le_invK
    (measureReal_halfOpenArc_pos_of_eventually hev hε₀)
  have hlt_q : (Real.log (μ.real (halfOpenArc ε)) - Real.log 4) / (-Real.log (K : ℝ)) <
      (-r' * Real.log ((K : ℝ) + 1) - Real.log 4) / (-Real.log (K : ℝ)) := by
    rw [div_neg, div_neg, neg_lt_neg_iff]; exact div_lt_div_of_pos_right (by linarith) hlogK_pos
  have hrew : (-r' * Real.log ((K : ℝ) + 1) - Real.log 4) / (-Real.log (K : ℝ)) =
      r' * (Real.log ((K : ℝ) + 1) / Real.log (K : ℝ)) +
        Real.log 4 / Real.log (K : ℝ) := by field_simp [hlogK_pos.ne']; ring
  have hq_le_b : Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
      (-Real.log (K : ℝ)) ≤ b := (hle_q.trans_lt (hlt_q.trans_eq hrew)).le.trans hfK.le
  exact ⟨K, (le_max_left N N₀).trans hMK, EReal.coe_le_coe_iff.2 hq_le_b⟩

/-- Unconditional upper-exponent upper bound: the limit superior of the logarithmic ergodic decay
quotient never exceeds `upperPointwiseExpAtOne` of the deflated spectral measure. -/
theorem limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) :
    Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop ≤
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  change Filter.limsup _ atTop ≤ upperPointwiseExpAtOne μ
  by_cases hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)
  · rw [upperPointwiseExpAtOne_of_eventually_pos hev]
    have hcomp_tendsto : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        ((eventually_ge_atTop 1).mono fun K hK ↦
          Set.mem_Ioi.2 (one_div_pos.2 (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK))))
    have hstep1 := limsup_ereal_le_of_eventually_le_add_zero
      (u := fun K : ℕ ↦ Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ)))
      (v := fun K : ℕ ↦ Real.log (μ.real (halfOpenArc (1 / (K : ℝ)))) / Real.log (1 / (K : ℝ)))
      (tendsto_const_div_log (Real.log 4)) ((eventually_ge_atTop 2).mono fun K hK ↦ by
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
        have hlogK_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
        refine (log_ergodicAvgOp_div_le_of_le_inv U hU ψ hK le_rfl
          (measureReal_halfOpenArc_pos_of_eventually hev (by positivity))).trans_eq ?_
        dsimp only [μ]; rw [one_div, Real.log_inv]; field_simp [hlogK_pos.ne']; ring)
    exact hstep1.trans (le_of_forall_gt_imp_ge_of_dense fun b hb ↦
      Filter.limsup_le_of_le (by isBoundedDefault)
        ((hcomp_tendsto.eventually (Filter.eventually_lt_of_limsup_lt hb)).mono fun _ h ↦ h.le))
  · rw [upperPointwiseExpAtOne_of_not_eventually_pos hev]; exact le_top

/-- Exact lower scaling exponent identity: whenever `upperPointwiseExpAtOne` of the deflated
spectral measure is at most `2`, the limit inferior of the logarithmic ergodic decay quotient
equals `lowerPointwiseExpAtOne`. -/
theorem liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H)
    (h : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ≤ 2) :
    Filter.liminf (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop =
      lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  refine le_antisymm (liminf_log_ergodicAvgOp_le_lowerPointwiseExpAtOne U hU ψ) ?_
  change lowerPointwiseExpAtOne μ ≤ _
  have hlt_top : upperPointwiseExpAtOne μ < ⊤ := h.trans_lt (EReal.coe_lt_top 2)
  have hd_le2 := (lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne μ).trans h
  lift (lowerPointwiseExpAtOne μ) to ℝ using
    ⟨(hd_le2.trans_lt (EReal.coe_lt_top 2)).ne,
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le lowerPointwiseExpAtOne_nonneg)⟩ with d hd
  rcases eq_or_lt_of_le (EReal.coe_nonneg.1 (hd ▸ lowerPointwiseExpAtOne_nonneg)) with
    rfl | hd_pos
  · rw [EReal.coe_zero, ← Filter.liminf_const (f := (atTop : Filter ℕ)) (b := (0 : EReal))]
    refine Filter.liminf_le_liminf ?_
    have hnorm0 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_ergodicAvgOp_invariantProj U hU ψ)
    filter_upwards [eventually_ge_atTop 2, hnorm0.eventually (gt_mem_nhds zero_lt_one)] with
      K hK hnorm1
    have hpos := norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top
      U hU hlt_top (le_trans (by decide : 1 ≤ 2) hK)
    have hsq_le : ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm1.le 2
    exact EReal.coe_nonneg.2 (div_nonneg_of_nonpos (Real.log_nonpos (by positivity) hsq_le)
      (neg_lt_zero.2 (Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK)))).le)
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊥ with rfl | hb_bot; · exact bot_le
    lift b to ℝ using ⟨(hb.trans (EReal.coe_lt_top d)).ne, hb_bot⟩
    let α : ℝ := max b (d / 2)
    have hα₀ : 0 < α := lt_of_lt_of_le (half_pos hd_pos) (le_max_right _ _)
    have hαd : α < d := max_lt (EReal.coe_lt_coe_iff.1 hb) (half_lt_self hd_pos)
    obtain ⟨C', hC'₀, hC'⟩ := exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le
      U hU ψ (hαd.trans_le (EReal.coe_le_coe_iff.1 hd_le2))
      (exists_measure_halfOpenArc_le_rpow_of_lt_lowerPointwiseExpAtOne hα₀.le
        (hd.symm ▸ EReal.coe_lt_coe_iff.2 hαd))
    have hlim : Tendsto (fun K : ℕ ↦ ((α - Real.log C' / Real.log (K : ℝ) : ℝ) : EReal))
        atTop (𝓝 (α : EReal)) := EReal.tendsto_coe.2
      (by simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_log (Real.log C')))
    refine (EReal.coe_le_coe_iff.2 (le_max_left b (d / 2))).trans ?_
    rw [← hlim.liminf_eq]
    refine Filter.liminf_le_liminf ((eventually_ge_atTop 2).mono fun K hK ↦ ?_)
    have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
    have hle_pow : ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C' * (K : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (Nat.cast_nonneg K), ← div_eq_mul_inv]; exact hC' K hK1
    have hdiv := neg_sub_log_div_le_log_ergodicAvgOp U hU ψ hC'₀ hK
      (norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top U hU hlt_top hK1)
      hle_pow
    rw [neg_neg] at hdiv; exact EReal.coe_le_coe_iff.2 hdiv

/-- Upper scaling exponent identity under the record-subsequence hypothesis: if
`upperPointwiseExpAtOne` of the deflated spectral measure `μ` is at most `2` and for every `ε > 0`
there exist arbitrarily large `K` achieving both `μ.real (piDivArc K) ≤ K ^ (ε / 2 - d)` and the
running maximum of `j ^ (2 + ε / 2) * μ.real (piDivArc j)` on `1 ≤ j ≤ K`, then the limit superior
of the logarithmic ergodic decay quotient equals `upperPointwiseExpAtOne μ`. -/
theorem limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_frequently_record (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H)
    (h : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ≤ 2)
    (hrec : ∀ ε > 0, ∃ᶠ K : ℕ in atTop,
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc K) ≤
        (K : ℝ) ^ (ε / 2 -
          (upperPointwiseExpAtOne
            ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ))).toReal) ∧
      ∀ j ∈ Finset.Icc 1 K,
        (j : ℝ) ^ (2 + ε / 2) *
          ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc j) ≤
        (K : ℝ) ^ (2 + ε / 2) *
          ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc K)) :
    Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop =
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  refine le_antisymm (limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne U hU ψ) ?_
  change upperPointwiseExpAtOne μ ≤ _
  have hlt_top : upperPointwiseExpAtOne μ < ⊤ := h.trans_lt (EReal.coe_lt_top 2)
  have hlt_top' :
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) < ⊤ :=
    hlt_top
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc δ) := by
    by_contra hnot; exact hlt_top.ne (upperPointwiseExpAtOne_of_not_eventually_pos hnot)
  lift (upperPointwiseExpAtOne μ) to ℝ using
    ⟨hlt_top.ne, ne_of_gt ((EReal.bot_lt_coe 0).trans_le upperPointwiseExpAtOne_nonneg)⟩ with d hd
  have htoReal : (upperPointwiseExpAtOne μ).toReal = d := by rw [← hd]; simp
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊥ with rfl | hb_bot; · exact bot_le
  lift b to ℝ using ⟨(hb.trans (EReal.coe_lt_top d)).ne, hb_bot⟩
  let ε : ℝ := (d - b) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith [EReal.coe_lt_coe_iff.1 hb]
  have hsup_lt : Filter.limsup
      (fun δ : ℝ ↦ ((Real.log (μ.real (halfOpenArc δ)) / Real.log δ) : EReal))
      (𝓝[>] (0 : ℝ)) < ((2 + ε / 4 : ℝ) : EReal) := by
    rw [← upperPointwiseExpAtOne_of_eventually_pos hev_pos]
    exact h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hlower_ev : ∀ᶠ K : ℕ in atTop, (K : ℝ) ^ (-(2 + ε / 4)) ≤ μ.real (piDivArc K) := by
    have hcomp : Tendsto (fun K : ℕ ↦ Real.pi / (K : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        ((eventually_ge_atTop 1).mono fun K hK ↦ Set.mem_Ioi.2
          (div_pos Real.pi_pos (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK))))
    filter_upwards [hcomp.eventually ((Filter.eventually_lt_of_limsup_lt hsup_lt).and
      (Ioo_mem_nhdsGT zero_lt_one)), eventually_ge_atTop 4] with K ⟨hltK, hδ₀, hδ₁⟩ _
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hquot : Real.log (μ.real (piDivArc K)) / Real.log (Real.pi / (K : ℝ)) < 2 + ε / 4 := by
      have hlt_real : Real.log (μ.real (halfOpenArc (Real.pi / (K : ℝ)))) /
          Real.log (Real.pi / (K : ℝ)) < 2 + ε / 4 := EReal.coe_lt_coe_iff.1 hltK
      rwa [piDivArc_def]
    have hlog_gt : (2 + ε / 4) * Real.log (Real.pi / (K : ℝ)) < Real.log (μ.real (piDivArc K)) :=
      by linarith [(div_lt_iff_of_neg (Real.log_neg hδ₀ hδ₁)).1 hquot]
    have hpi_gt : Real.log (1 / (K : ℝ)) < Real.log (Real.pi / (K : ℝ)) :=
      Real.log_lt_log (by positivity)
        (div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) hK_pos)
    have hlog_pow : Real.log ((K : ℝ) ^ (-(2 + ε / 4))) < Real.log (μ.real (piDivArc K)) := by
      rw [Real.log_rpow hK_pos, show -(2 + ε / 4) * Real.log (K : ℝ) =
        (2 + ε / 4) * Real.log (1 / (K : ℝ)) by rw [one_div, Real.log_inv]; ring]
      exact (mul_lt_mul_of_pos_left hpi_gt (by positivity)).trans hlog_gt
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hK_pos _)
      (piDivArc_def K ▸ measureReal_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top hlt_top' hδ₀)
      ).1 hlog_pow |>.le
  have hsumm : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (1 + ε / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by linarith)
  let S : ℝ := ∑' j : ℕ, ((j : ℝ) ^ (1 + ε / 2))⁻¹
  let Cε : ℝ := μ.real (piDivArc 1) + 3 * S + 1
  have hCε_pos : 0 < Cε := by
    have : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
    dsimp only [Cε]; linarith [measureReal_nonneg (μ := μ) (s := piDivArc 1)]
  refine Filter.le_limsup_of_frequently_le (((hrec ε hε).and_eventually
    ((eventually_ge_atTop 2).and (hlower_ev.and
      ((tendsto_const_div_log (Real.log Cε)).eventually (gt_mem_nhds hε))))).mono ?_)
    (by isBoundedDefault)
  intro K ⟨⟨hK_rec1, hK_rec2⟩, hK2, hK_low, hK_logC⟩
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hinvK2 : 1 / (K : ℝ) ^ 2 ≤ (K : ℝ) ^ (ε / 2) * μ.real (piDivArc K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hK_low (by positivity))
    rw [← Real.rpow_add hK_pos, show ε / 2 + -(2 + ε / 4) = ε / 4 - 2 by ring,
      Real.rpow_sub hK_pos, Real.rpow_two]
    exact div_le_div_of_nonneg_right
      (Real.one_le_rpow (Nat.one_le_cast.2 hK1) (by positivity)) (by positivity)
  have hsum_le : (1 / (K : ℝ) ^ 2) *
      ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤
        3 * S * ((K : ℝ) ^ (ε / 2) * μ.real (piDivArc K)) := by
    have hterm : ∀ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤
        3 * ((K : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc K)) * ((j : ℝ) ^ (1 + ε / 2))⁻¹ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)
      have h2j : 2 * (j : ℝ) + 1 ≤ 3 * (j : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).2 hj1]
      have hsplit : (j : ℝ) * μ.real (piDivArc j) =
          ((j : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc j)) * ((j : ℝ) ^ (1 + ε / 2))⁻¹ := by
        rw [mul_right_comm, ← Real.rpow_neg hj_pos.le, ← Real.rpow_add hj_pos,
          show (2 + ε / 2) + -(1 + ε / 2) = 1 by ring, Real.rpow_one]
      have hrec_j := hK_rec2 j (Finset.mem_Icc.2 ⟨hj1, (Finset.mem_Ico.1 hj).2.le⟩)
      calc
        (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤ 3 * ((j : ℝ) * μ.real (piDivArc j)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2j measureReal_nonneg
        _ = 3 * ((j : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc j)) * ((j : ℝ) ^ (1 + ε / 2))⁻¹ := by
          rw [hsplit]; ring
        _ ≤ 3 * ((K : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc K)) * ((j : ℝ) ^ (1 + ε / 2))⁻¹ := by
          gcongr
    have hfin := hsumm.sum_le_tsum (Finset.Ico 1 K) (fun _ _ ↦ by positivity)
    calc
      (1 / (K : ℝ) ^ 2) * ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j)
          ≤ (1 / (K : ℝ) ^ 2) * (3 * ((K : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc K)) *
            ∑ j ∈ Finset.Ico 1 K, ((j : ℝ) ^ (1 + ε / 2))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / (K : ℝ) ^ 2) * (3 * ((K : ℝ) ^ (2 + ε / 2) * μ.real (piDivArc K)) * S) := by
        gcongr
      _ = 3 * S * ((K : ℝ) ^ (ε / 2) * μ.real (piDivArc K)) := by
        have hk2 : (K : ℝ) ^ (2 + ε / 2) / (K : ℝ) ^ 2 = (K : ℝ) ^ (ε / 2) := by
          rw [Real.rpow_add hK_pos, Real.rpow_two,
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hK_pos.ne')]
        rw [← hk2]; ring
  have hnorm_le : ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ Cε * (K : ℝ) ^ (ε - d) := by
    rw [htoReal] at hK_rec1
    calc
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2
          ≤ (μ.real (piDivArc 1) + 3 * S) * ((K : ℝ) ^ (ε / 2) * μ.real (piDivArc K)) := by
        rw [add_mul]
        refine (norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc U hU ψ hK1).trans
          (add_le_add ?_ hsum_le)
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinvK2 measureReal_nonneg
      _ ≤ Cε * ((K : ℝ) ^ (ε / 2) * (K : ℝ) ^ (ε / 2 - d)) :=
        mul_le_mul (by dsimp only [Cε]; linarith) (by gcongr)
          (mul_nonneg (by positivity) measureReal_nonneg) hCε_pos.le
      _ = Cε * (K : ℝ) ^ (ε - d) := by
        rw [← Real.rpow_add hK_pos, show ε / 2 + (ε / 2 - d) = ε - d by ring]
  have hdiv := neg_sub_log_div_le_log_ergodicAvgOp U hU ψ hCε_pos hK2
    (norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top U hU hlt_top' hK1)
    hnorm_le
  have hb_le : b ≤ Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
      (-Real.log (K : ℝ)) := by dsimp only [ε] at hK_logC hdiv; linarith
  exact EReal.coe_le_coe_iff.2 hb_le

/-- When the lower and upper pointwise exponents at `1` coincide and are at most `2`, the limit
superior of the logarithmic ergodic decay quotient equals the common pointwise exponent. -/
theorem limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H)
    (heq : lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) =
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)))
    (hle :
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ≤ 2) :
    Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop =
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) :=
  le_antisymm (limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne U hU ψ)
    (heq.symm.trans (liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne U hU ψ hle).symm
      |>.trans_le Filter.liminf_le_limsup)

/-- When the lower and upper pointwise exponents at `1` equal a real number `d ≤ 2`, the
logarithmic ergodic decay quotient converges to `d`. -/
theorem tendsto_log_ergodicAvgOp_of_eq_pointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {d : ℝ}
    (hlo : lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = d)
    (hhi : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = d)
    (hd : d ≤ 2) :
    Tendsto (fun K : ℕ ↦
      Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) / (-Real.log (K : ℝ)))
      atTop (𝓝 d) := by
  have hle :
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ≤ 2 :=
    hhi ▸ EReal.coe_le_coe_iff.2 hd
  have hinf := liminf_log_ergodicAvgOp_eq_lowerPointwiseExpAtOne U hU ψ hle
  have hsup :=
    limsup_log_ergodicAvgOp_eq_upperPointwiseExpAtOne_of_eq U hU ψ (hlo.trans hhi.symm) hle
  rw [hlo] at hinf; rw [hhi] at hsup
  exact EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le hinf.ge hsup.le)

/-- Two-sided power-law asymptotic envelope when the lower and upper pointwise exponents at `1`
coincide and equal `d ≤ 2`: for every `ε > 0`, eventually
`K ^ (-ε - d) ≤ ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ K ^ (ε - d)`. -/
theorem eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {d : ℝ}
    (hlo : lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = d)
    (hhi : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = d)
    (hd : d ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      (K : ℝ) ^ (-ε - d) ≤ ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ∧
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ (K : ℝ) ^ (ε - d) := by
  have hlim := tendsto_log_ergodicAvgOp_of_eq_pointwiseExpAtOne U hU ψ hlo hhi hd
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (lt_mem_nhds (by linarith : d - ε < d)),
    hlim.eventually (gt_mem_nhds (by linarith : d < d + ε))] with K hK hgt hlt
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hlogK_pos := Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
  have hpos := norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top
    U hU (hhi ▸ EReal.coe_lt_top d) hK1
  have hsq_pos : 0 < ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by positivity
  refine ⟨(Real.log_lt_log_iff (Real.rpow_pos_of_pos hK_pos _) hsq_pos).1 ?_ |>.le,
    (Real.log_lt_log_iff hsq_pos (Real.rpow_pos_of_pos hK_pos _)).1 ?_ |>.le⟩
  · rw [Real.log_rpow hK_pos]; linarith [(div_lt_iff_of_neg (neg_lt_zero.2 hlogK_pos)).1 hlt]
  · rw [Real.log_rpow hK_pos]; linarith [(lt_div_iff_of_neg (neg_lt_zero.2 hlogK_pos)).1 hgt]

end SpectralRates

/-! ### Critical `d = 2` sharpness witness and Haar `d = 1` benchmark on `Circle.mulZUnitary` -/

private lemma mul_neg_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    x * (-Real.log x) ≤ x ^ (1 - δ) / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-δ))
  rw [Real.log_rpow hx] at h1
  calc
    x * (-Real.log x) ≤ x * (x ^ (-δ) / δ) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ).2 (by linarith)) hx.le
    _ = (x ^ (1 : ℝ) * x ^ (-δ)) / δ := by rw [Real.rpow_one, mul_div_assoc]
    _ = x ^ (1 - δ) / δ := by rw [← Real.rpow_add hx, sub_eq_add_neg]

private lemma tendsto_log_const_mul_rpow_div_log {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((Real.log (c * ε ^ α) / Real.log ε : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((α : ℝ) : EReal)) := by
  refine EReal.tendsto_coe.2 ?_
  have h0 : Tendsto (fun ε : ℝ ↦ Real.log c / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have hlim : Tendsto (fun ε : ℝ ↦ α + Real.log c / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 α) := by
    simpa [add_zero] using tendsto_const_nhds.add h0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε₀, hε₁⟩
  symm
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hε₀ α).ne', Real.log_rpow hε₀, add_div,
    mul_div_cancel_right₀ _ (Real.log_neg hε₀ hε₁).ne, add_comm]

/-- Critical `d = 2` sharpness witness on `Circle.mulZUnitary`: there exists a nonzero vector
`ψ : Lp ℂ 2 Circle.haarCircle` whose deflated spectral measure has lower and upper pointwise
exponents both equal to `2` at `1`, yet
`‖ergodicAvgOp Circle.mulZUnitary K ψ - invariantProj ... ψ‖ ^ 2` is not eventually bounded by
`K ^ (-2)`. -/
theorem exists_eq_two_pointwiseExpAtOne_and_not_eventually_le_inv_sq :
    ∃ ψ : Lp ℂ 2 Circle.haarCircle, ψ ≠ 0 ∧
      lowerPointwiseExpAtOne
        ((Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
          (ψ - invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ)) = 2 ∧
      upperPointwiseExpAtOne
        ((Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
          (ψ - invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ)) = 2 ∧
      ¬ ∀ᶠ K : ℕ in atTop,
        ‖ergodicAvgOp Circle.mulZUnitary K ψ -
          invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ ^ 2 ≤
          (K : ℝ) ^ (-2 : ℝ) := by
  let w : Circle → ℝ := fun z ↦
    if |(z : ℂ).arg| ∈ Set.Ioc (0 : ℝ) (1 / 2) then
      |(z : ℂ).arg| * (-Real.log |(z : ℂ).arg|) else 0
  let f : Circle → ℂ := fun z ↦ (Real.sqrt (w z) : ℂ)
  have hw_nn (z : Circle) : 0 ≤ w z := by
    dsimp only [w]; split_ifs with hz
    · exact mul_nonneg hz.1.le (neg_nonneg.2 (Real.log_nonpos hz.1.le (hz.2.trans (by norm_num))))
    · exact le_rfl
  have hw_le_two (z : Circle) : w z ≤ 2 := by
    dsimp only [w]; split_ifs with hz
    · linarith [mul_neg_log_le_rpow_div hz.1 (by norm_num : (0 : ℝ) < 1 / 2),
        Real.rpow_le_one hz.1.le (hz.2.trans (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
    · norm_num
  have hw_meas : Measurable w := Measurable.ite
    (measurableSet_Ioc.preimage (continuous_abs.measurable.comp measurable_coe_arg))
    (by fun_prop) measurable_const
  have hf_lp : MemLp f 2 Circle.haarCircle := MemLp.of_bound
    ((Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hw_meas)
      ).aestronglyMeasurable) (Real.sqrt 2) (Eventually.of_forall fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hw_le_two z))
  let ψ : Lp ℂ 2 Circle.haarCircle := hf_lp.toLp f
  let μ := (Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
    (ψ - invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ)
  have hμ_eq : μ = Circle.haarCircle.withDensity (fun z ↦ ENNReal.ofReal (w z)) := by
    dsimp only [μ]
    rw [invariantProj_mulZUnitary_eq_zero, sub_zero, Circle.circleSpectralPVM_diag_mulZUnitary]
    refine withDensity_congr_ae (hf_lp.coeFn_toLp.mono fun z hz ↦ ?_)
    dsimp only [ψ, f]
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw_nn z)]
  have hlow_arc {ε : ℝ} (hε₀ : 0 < ε) (hε_half : ε ≤ 1 / 2) :
      (ε ^ 2 / (4 * Real.pi)) * (-Real.log ε) ≤ μ.real (halfOpenArc ε) := by
    have hεπ : ε ≤ Real.pi := hε_half.trans (by linarith [Real.two_le_pi])
    have hε₁ : ε < 1 := hε_half.trans_lt (by norm_num)
    let A : Set Circle := halfOpenArc ε \ halfOpenArc (ε / 2)
    have hA_meas : MeasurableSet A :=
      (measurableSet_halfOpenArc ε).diff (measurableSet_halfOpenArc (ε / 2))
    have hhaar_A : Circle.haarCircle.real A = ε / (2 * Real.pi) := by
      have hadd : Circle.haarCircle (halfOpenArc ε) =
          Circle.haarCircle (halfOpenArc (ε / 2)) + Circle.haarCircle A := by
        conv_lhs =>
          rw [(Set.union_sdiff_cancel (halfOpenArc_mono (by linarith : ε / 2 ≤ ε))).symm]
        exact measure_union disjoint_sdiff_self_right hA_meas
      have hreal : Circle.haarCircle.real (halfOpenArc ε) =
          Circle.haarCircle.real (halfOpenArc (ε / 2)) + Circle.haarCircle.real A := by
        simp only [measureReal_def]
        rw [hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [haarCircle_real_halfOpenArc hε₀ hεπ,
        haarCircle_real_halfOpenArc (half_pos hε₀) (by linarith)] at hreal
      linarith [show ε / Real.pi = 2 * (ε / (2 * Real.pi)) by ring,
        show ε / 2 / Real.pi = ε / (2 * Real.pi) by ring]
    have hw_on_A : ∀ z ∈ A, (ε / 2) * (-Real.log ε) ≤ w z := fun z ⟨hz1, hz2⟩ ↦ by
      have harg1 := (mem_halfOpenArc_iff hεπ z).1 hz1
      have habs_le : |(z : ℂ).arg| ≤ ε := abs_le.2 ⟨harg1.1.le, harg1.2⟩
      have habs_ge : ε / 2 ≤ |(z : ℂ).arg| := by
        rcases le_or_gt (z : ℂ).arg (-(ε / 2)) with hle | hgt
        · rw [abs_of_neg (hle.trans_lt (neg_lt_zero.2 (half_pos hε₀)))]; linarith
        · have hgt' : ε / 2 < (z : ℂ).arg := lt_of_not_ge fun hc ↦
            hz2 ((mem_halfOpenArc_iff (by linarith) z).2 ⟨hgt, hc⟩)
          rw [abs_of_pos ((half_pos hε₀).trans hgt')]; exact hgt'.le
      have habs_pos : 0 < |(z : ℂ).arg| := (half_pos hε₀).trans_le habs_ge
      have hmem_Ioc : |(z : ℂ).arg| ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨habs_pos, habs_le.trans hε_half⟩
      dsimp only [w]; simp only [hmem_Ioc, ↓reduceIte]
      exact mul_le_mul habs_ge (neg_le_neg (Real.log_le_log habs_pos habs_le))
        (neg_nonneg.2 (Real.log_nonpos hε₀.le hε₁.le)) habs_pos.le
    have hμA_le : ENNReal.ofReal ((ε / 2) * (-Real.log ε)) * Circle.haarCircle A ≤
        μ (halfOpenArc ε) := by
      calc
        ENNReal.ofReal ((ε / 2) * (-Real.log ε)) * Circle.haarCircle A
            = ∫⁻ _z in A, ENNReal.ofReal ((ε / 2) * (-Real.log ε)) ∂Circle.haarCircle := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ z in A, ENNReal.ofReal (w z) ∂Circle.haarCircle :=
          lintegral_mono_ae ((ae_restrict_mem hA_meas).mono fun z hz ↦
            ENNReal.ofReal_le_ofReal (hw_on_A z hz))
        _ = μ A := by rw [hμ_eq, withDensity_apply _ hA_meas]
        _ ≤ μ (halfOpenArc ε) := measure_mono sdiff_subset
    have htoReal := ENNReal.toReal_mono (measure_ne_top μ _) hμA_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (neg_nonneg.2 (Real.log_nonpos hε₀.le hε₁.le)))] at htoReal
    simp only [← measureReal_def] at htoReal; rw [hhaar_A] at htoReal
    exact (le_of_eq (by ring)).trans htoReal
  have hup_arc {δ ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε₀ : 0 < ε) (hε_half : ε ≤ 1 / 2) :
      μ.real (halfOpenArc ε) ≤ (1 / (δ * Real.pi)) * ε ^ (2 - δ) := by
    have hεπ : ε ≤ Real.pi := hε_half.trans (by linarith [Real.two_le_pi])
    have hw_on_arc : ∀ z ∈ halfOpenArc ε, w z ≤ ε ^ (1 - δ) / δ := fun z hz ↦ by
      have harg := (mem_halfOpenArc_iff hεπ z).1 hz
      dsimp only [w]; split_ifs with hmem
      · exact (mul_neg_log_le_rpow_div hmem.1 hδ₀).trans (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hmem.1.le (abs_le.2 ⟨harg.1.le, harg.2⟩) (sub_nonneg.2 hδ₁.le))
          hδ₀.le)
      · positivity
    have hμ_le : μ (halfOpenArc ε) ≤
        ENNReal.ofReal (ε ^ (1 - δ) / δ) * Circle.haarCircle (halfOpenArc ε) := by
      rw [hμ_eq, withDensity_apply _ (measurableSet_halfOpenArc ε), ← Measure.restrict_apply_univ,
        ← lintegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem (measurableSet_halfOpenArc ε)).mono fun z hz ↦
        ENNReal.ofReal_le_ofReal (hw_on_arc z hz))
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hμ_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
    simp only [← measureReal_def] at htoReal; rw [haarCircle_real_halfOpenArc hε₀ hεπ] at htoReal
    have hexp : ε ^ (1 - δ) * ε = ε ^ (2 - δ) := by
      nth_rw 2 [← Real.rpow_one ε]; rw [← Real.rpow_add hε₀]; congr 1; ring
    exact htoReal.trans_eq (by
      rw [show (ε ^ (1 - δ) / δ) * (ε / Real.pi) =
        (1 / (δ * Real.pi)) * (ε ^ (1 - δ) * ε) by ring, hexp])
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε₀, hε_hi⟩
    have hlog_pos : 0 < -Real.log ε := neg_pos.2 (Real.log_neg hε₀ (hε_hi.trans (by norm_num)))
    exact (ENNReal.toReal_pos_iff.1 (by
      rw [← measureReal_def]
      exact (by positivity : 0 < (ε ^ 2 / (4 * Real.pi)) * (-Real.log ε)).trans_le
        (hlow_arc hε₀ hε_hi.le))).1
  have hup_le : upperPointwiseExpAtOne μ ≤ 2 := by
    let c₀ : ℝ := Real.log 2 / (4 * Real.pi)
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
    rw [upperPointwiseExpAtOne_of_eventually_pos hev_pos,
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      ← (tendsto_log_const_mul_rpow_div_log hc₀ 2).limsup_eq]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε₀, hε_hi⟩
    have hlog2 : Real.log 2 ≤ -Real.log ε := by
      have h1 := Real.log_le_log hε₀ (by linarith : ε ≤ (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h1; linarith
    have hc_le : c₀ * ε ^ (2 : ℝ) ≤ μ.real (halfOpenArc ε) := by
      rw [Real.rpow_two]; exact (le_of_eq (by dsimp only [c₀]; ring)).trans
        ((mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans (hlow_arc hε₀ hε_hi.le))
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonpos_of_le
      (Real.log_neg hε₀ (hε_hi.trans (by norm_num))).le
      (Real.log_le_log (by dsimp only [c₀]; positivity) hc_le))
  have hlo_ge : (2 : EReal) ≤ lowerPointwiseExpAtOne μ := by
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊥ with rfl | hb_bot; · exact bot_le
    lift b to ℝ using ⟨(hb.trans (EReal.coe_lt_top 2)).ne, hb_bot⟩
    have hb2 : b < 2 := EReal.coe_lt_coe_iff.1 (show (b : EReal) < ((2 : ℝ) : EReal) from hb)
    let δ : ℝ := min ((2 - b) / 2) (1 / 2)
    have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine (EReal.coe_le_coe_iff.2
      (by linarith [min_le_left ((2 - b) / 2) (1 / 2)] : b ≤ 2 - δ)).trans ?_
    rw [lowerPointwiseExpAtOne_of_eventually_pos hev_pos,
      ← (tendsto_log_const_mul_rpow_div_log
          (by positivity : 0 < 1 / (δ * Real.pi)) (2 - δ)).liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hev_pos] with
      ε ⟨hε₀, hε_hi⟩ hμ_pos
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonpos_of_le
      (Real.log_neg hε₀ (hε_hi.trans (by norm_num))).le
      (Real.log_le_log (ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _))
        (hup_arc hδ₀ hδ₁ hε₀ hε_hi.le)))
  have hlo_eq : lowerPointwiseExpAtOne μ = 2 :=
    le_antisymm ((lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne μ).trans hup_le) hlo_ge
  have hhi_eq : upperPointwiseExpAtOne μ = 2 :=
    le_antisymm hup_le (hlo_ge.trans (lowerPointwiseExpAtOne_le_upperPointwiseExpAtOne μ))
  refine ⟨ψ, ne_zero_of_upperPointwiseExpAtOne_lt_top Circle.mulZUnitary
    Circle.mulZUnitary_mem_unitary (hhi_eq ▸ EReal.coe_lt_top 2), hlo_eq, hhi_eq, fun hev_K ↦ ?_⟩
  have hlog_gt : ∀ᶠ K : ℕ in atTop, 16 * Real.pi < Real.log (K : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (16 * Real.pi)
  obtain ⟨K, ⟨hK2, hK_log⟩, hK_ub⟩ := (eventually_ge_atTop 2 |>.and hlog_gt |>.and hev_K).exists
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hlb1 := measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp_of_le_inv
    Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ hK1 le_rfl
  have hlb2 := hlow_arc (by positivity : 0 < 1 / (K : ℝ))
    (one_div_le_one_div_of_le zero_lt_two (Nat.ofNat_le_cast.2 hK2))
  rw [one_div, Real.log_inv, neg_neg, ← one_div] at hlb2
  have hgt_inv : (K : ℝ) ^ (-2 : ℝ) <
      ((1 / (K : ℝ)) ^ 2 / (4 * Real.pi)) * Real.log (K : ℝ) / 4 := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_two, ← one_div]
    exact (le_of_eq (by ring)).trans_lt
      ((mul_lt_mul_of_pos_left ((one_lt_div (by positivity)).2 hK_log)
        (by positivity : 0 < 1 / (K : ℝ) ^ 2)).trans_eq (by ring))
  exact (hgt_inv.trans_le ((div_le_div_of_nonneg_right hlb2 (by norm_num)).trans
    (hlb1.trans hK_ub))).false

private lemma diag_sub_invariantProj_constOneLp :
    (Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
      (Circle.constOneLp -
        invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary Circle.constOneLp) =
      Circle.haarCircle := by
  rw [invariantProj_mulZUnitary_constOneLp, sub_zero,
    Circle.circleSpectralPVM_diag_mulZUnitary_constOneLp]

/-- Benchmark instantiation of the pointwise exponent limit on `Circle.mulZUnitary` and
`Circle.constOneLp`: the logarithmic ergodic decay quotient converges to `1`. -/
theorem tendsto_log_ergodicAvgOp_mulZUnitary_constOneLp :
    Tendsto (fun K : ℕ ↦
      Real.log (‖ergodicAvgOp Circle.mulZUnitary K Circle.constOneLp‖ ^ 2) / (-Real.log (K : ℝ)))
      atTop (𝓝 1) := by
  simpa [invariantProj_mulZUnitary_constOneLp] using
    tendsto_log_ergodicAvgOp_of_eq_pointwiseExpAtOne
      Circle.mulZUnitary Circle.mulZUnitary_mem_unitary Circle.constOneLp (d := 1)
      (by rw [diag_sub_invariantProj_constOneLp, lowerPointwiseExpAtOne_haarCircle]; rfl)
      (by rw [diag_sub_invariantProj_constOneLp, upperPointwiseExpAtOne_haarCircle]; rfl)
      (by norm_num)

/-- Benchmark instantiation of the two-sided power-law envelope on `Circle.mulZUnitary` and
`Circle.constOneLp`: for every `ε > 0`, eventually
`K ^ (-ε - 1) ≤ ‖ergodicAvgOp Circle.mulZUnitary K Circle.constOneLp‖ ^ 2 ≤ K ^ (ε - 1)`. -/
theorem eventually_rpow_le_norm_sq_ergodicAvgOp_mulZUnitary_constOneLp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      (K : ℝ) ^ (-ε - 1) ≤ ‖ergodicAvgOp Circle.mulZUnitary K Circle.constOneLp‖ ^ 2 ∧
      ‖ergodicAvgOp Circle.mulZUnitary K Circle.constOneLp‖ ^ 2 ≤ (K : ℝ) ^ (ε - 1) := by
  simpa [invariantProj_mulZUnitary_constOneLp] using
    eventually_rpow_le_norm_sq_ergodicAvgOp_le_rpow_of_eq_pointwiseExpAtOne
      Circle.mulZUnitary Circle.mulZUnitary_mem_unitary Circle.constOneLp (d := 1)
      (by rw [diag_sub_invariantProj_constOneLp, lowerPointwiseExpAtOne_haarCircle]; rfl)
      (by rw [diag_sub_invariantProj_constOneLp, upperPointwiseExpAtOne_haarCircle]; rfl)
      (by norm_num) hε

end Papers.arxiv_2209_05290
