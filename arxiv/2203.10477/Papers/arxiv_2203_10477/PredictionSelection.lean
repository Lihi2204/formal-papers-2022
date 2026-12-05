module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Wei, Anna Zhao, "A Non-iterative
   Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation", arXiv:2203.10477v1,
   https://arxiv.org/abs/2203.10477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10477.Defs

import PaperLib.Analysis.PDE.Wave1D.Cone
import PaperLib.Analysis.PDE.Wave1D.Reflection

/-!
# Prediction and Selection Analysis for Two-Subdomain RSWR (`arXiv:2203.10477v1`)

This module formalizes Section 2.3 (Prediction) and Section 2.4 (Selection) of Fei Wei and
Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation*,
`arXiv:2203.10477v1`, together with characteristic-cone exactness theorems and explicit
closed-form counterexamples clarifying the transit-time cap required in Selection.

All declarations live in `namespace Papers.arxiv_2203_10477` and are proved under standard Lean
axioms using `Wave1D.IsWave1DSolOn`, characteristic-cone uniqueness from
`PaperLib.Analysis.PDE.Wave1D.Cone`, and causal wave reflection builders from
`PaperLib.Analysis.PDE.Wave1D.Reflection`.

## Main declarations

* `Papers.arxiv_2203_10477.pointAgreementSpans`,
  `Papers.arxiv_2203_10477.maxPointTimeSpan`,
  `Papers.arxiv_2203_10477.isGreatest_maxPointTimeSpan`,
  `Papers.arxiv_2203_10477.isGreatest_maxPointTimeSpan_of_isPredictiveSol`:
  admissible pointwise agreement spans on $[T_{\mathrm{start}}, T_{\mathrm{start}} +
  \Delta \hat T_{\mathrm{predict}}]$, guarded supremum $\Delta T_{\max}^k(x)$, and maximum
  attainment (`IsGreatest`) under temporal continuity (Definition 2.8, `main.tex:430-435`).
* `Papers.arxiv_2203_10477.OverlapPartition2.literalMaxWaveformTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapPartition2.uniformOverlapTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapPartition2.selectedWaveformTimeSpan`:
  the literal supremum $\sup_{x \in O_{1,2}} \Delta T_{\max}^k(x)$ (`main.tex:436-440`), the
  uniform overlap infimum $\inf_{x \in O_{1,2}} \Delta T_{\max}^k(x)$, and the transit-capped
  selection span $\min(\Delta T_{\max}^k, \Delta \tau)$.
* `Papers.arxiv_2203_10477.predictiveSol1_eq_true_on_leftCone`,
  `Papers.arxiv_2203_10477.predictiveSol1_spaceDeriv_eq_true_on_leftCone`,
  `Papers.arxiv_2203_10477.predictiveSol2_eq_true_on_rightCone`,
  `Papers.arxiv_2203_10477.predictiveSol2_spaceDeriv_eq_true_on_rightCone`:
  exact agreement of $\hat p_1$, $\hat p_2$ and their spatial derivatives with the true solution
  $u$ on the left and right characteristic cones before artificial zero-Neumann reflections
  arrive.
* `Papers.arxiv_2203_10477.predict_theorem_repaired`,
  `Papers.arxiv_2203_10477.predict_theorem_repaired_of_isTrueSolutionOn`:
  repaired Theorem 2.9 and Equations (2.10)--(2.11)
  (`main.tex:442-445, 471-489`), proving exact output-boundary value and spatial-flux waveform
  agreement for every $\Delta T \le \Delta \tau = (X_{1B} - X_{2A}) / a$.
* `Papers.arxiv_2203_10477.velocity_theorem_prescriptive_valid`,
  `Papers.arxiv_2203_10477.overlapCone_nonempty_iff`,
  `Papers.arxiv_2203_10477.min_half_transit_le_literalMaxWaveformTimeSpan`,
  `Papers.arxiv_2203_10477.selectedWaveformTimeSpan_valid`:
  prescriptive validity when $\Delta T < \Delta \tau / 2$ (Theorem 2.10,
  , Eq. (2.9), `main.tex:449-459`), overlap-cone diamond
  characterization of $\Delta \tau / 2$, and unconditional midpoint lower bound
  $\min(\Delta \hat T_{\mathrm{predict}}, \Delta \tau / 2) \le \Delta T_{\max}^k$.
* `Papers.arxiv_2203_10477.velocity_theorem_literal_counterexample`,
  `Papers.arxiv_2203_10477.predict_theorem_literal_counterexample`,
  `Papers.arxiv_2203_10477.predict_and_velocity_literal_counterexample`,
  `Papers.arxiv_2203_10477.predict_theorem_repaired_nonzero_flux_witness`:
  closed-form $C^2$ physical wave witnesses on $[-4, 1] \cup [-1, 4]$ and $[-2, 1] \cup [-1, 4]$
  using `Wave1D.posCube`.

## Source correspondence

* `main.tex:430-440` (Definition 2.8): `pointAgreementSpans`, `maxPointTimeSpan`,
  `isGreatest_maxPointTimeSpan`, `OverlapPartition2.literalMaxWaveformTimeSpan`,
  `OverlapPartition2.uniformOverlapTimeSpan`.
* `main.tex:442-445, 471-489` (Theorem 2.9 , Eqs. (2.10)--(2.11)):
  `predict_theorem_repaired`, `predict_theorem_repaired_of_isTrueSolutionOn`,
  `predict_theorem_literal_counterexample`.
* `main.tex:449-459` (Theorem 2.10 , Eq. (2.9)):
  `velocity_theorem_prescriptive_valid`, `overlapCone_nonempty_iff`,
  `min_half_transit_le_literalMaxWaveformTimeSpan`, `selectedWaveformTimeSpan_valid`,
  `velocity_theorem_literal_counterexample`, `predict_and_velocity_literal_counterexample`.

## Formalization Notes

* In `arXiv:2203.10477v1`, Definition 2.8 (`main.tex:430-440`) defines $\Delta T_{\max}^k =
  \max_{x \in \Omega_1 \cap \Omega_2} \Delta T_{\max}^k(x)$ solely from pointwise agreement
  $\hat p_1 = \hat p_2$, Theorem 2.9 (`main.tex:442-445`, proof deferred to `"To be complemented"`
  in Appendix A `main.tex:687-689`) asserts exactness of output waveforms on
  $[T_{\mathrm{start}}^k, T_{\mathrm{start}}^k + \Delta T_{\max}^k]$, and `main.tex:456-459`
  after Theorem 2.10 writes $\Delta T_{\max} < \Delta X_{\mathrm{overlap}} / (2a)$
  unconditionally. On the symmetric overlapping partition $[-4, 1] \cup [-1, 4]$ with $a = 1$,
  $\Delta \hat T_{\mathrm{predict}} = 8$, and nonzero $C^2$ forcing $f_A = f_B =
  \mathrm{posCube}$, symmetry gives $\hat p_1(t, 0) = \hat p_2(t, 0)$ for all $t \in [0, 8]$ (so
  $\Delta T_{\max}^1 = 8 > 1 = \Delta \tau / 2$, while even the uniform infimum is $\ge 3 > 1$),
  and at $t = 6 \le \Delta T_{\max}^1$ both output values and spatial fluxes disagree with the
  true solution (`predict_and_velocity_literal_counterexample`). Capping the selected time span
  by $\Delta T \le \Delta \tau$ (in particular $\Delta T < \Delta \tau / 2$ as prescribed in
  Theorem 2.10) restores unconditional exactness (`predict_theorem_repaired`,
  `velocity_theorem_prescriptive_valid`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10477

open Filter Function Set Topology Wave1D

/-! ### 1. Guarded Pointwise and Overlap Waveform Time Spans (Section 2.4, Definition 2.8) -/

/-- Set of admissible time spans $\Delta T \in [0, \Delta \hat T_{\mathrm{predict}}]$ along which
two predictive fields `pHat₁` and `pHat₂` agree identically at spatial point `x` on
$[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T]$. -/
def pointAgreementSpans (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {ΔT ∈ Icc 0 ΔT_pred | ∀ t ∈ Icc T_start (T_start + ΔT), pHat₁ t x = pHat₂ t x}

/-- Definitional unfolding of `pointAgreementSpans`. -/
theorem pointAgreementSpans_def (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) (x : ℝ) :
    pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x =
      {ΔT ∈ Icc 0 ΔT_pred | ∀ t ∈ Icc T_start (T_start + ΔT), pHat₁ t x = pHat₂ t x} := by
  rfl

/-- Membership characterization for `pointAgreementSpans`. -/
@[simp, grind =]
theorem mem_pointAgreementSpans_iff {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x ΔT : ℝ} :
    ΔT ∈ pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x ↔
      ΔT ∈ Icc 0 ΔT_pred ∧ ∀ t ∈ Icc T_start (T_start + ΔT), pHat₁ t x = pHat₂ t x := by
  rfl

/-- Zero belongs to `pointAgreementSpans` whenever `0 ≤ ΔT_pred` and `pHat₁`, `pHat₂` agree at
`(T_start, x)`. -/
theorem zero_mem_pointAgreementSpans {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x) :
    (0 : ℝ) ∈ pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x := by
  rw [mem_pointAgreementSpans_iff]
  refine ⟨⟨le_rfl, hΔT⟩, fun t ht ↦ ?_⟩
  have hteq : t = T_start := by linarith [ht.1, ht.2]
  rw [hteq, hx]

/-- Nonemptiness of `pointAgreementSpans` when `0 ≤ ΔT_pred` and `pHat₁ T_start x` equals
`pHat₂ T_start x`. -/
theorem nonempty_pointAgreementSpans {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x) :
    (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x).Nonempty :=
  ⟨0, zero_mem_pointAgreementSpans hΔT hx⟩

/-- `pointAgreementSpans` is bounded above by the prediction horizon `ΔT_pred`. -/
theorem bddAbove_pointAgreementSpans (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) (x : ℝ) :
    BddAbove (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) :=
  ⟨ΔT_pred, fun _ h ↦ (mem_pointAgreementSpans_iff.mp h).1.2⟩

/-- Downward closure of `pointAgreementSpans` on `[0, ΔT]`. -/
theorem mem_pointAgreementSpans_of_le {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    {x ΔT' ΔT : ℝ} (h0 : 0 ≤ ΔT') (hle : ΔT' ≤ ΔT)
    (hmem : ΔT ∈ pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) :
    ΔT' ∈ pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x := by
  rw [mem_pointAgreementSpans_iff] at hmem ⊢
  exact ⟨⟨h0, hle.trans hmem.1.2⟩, fun t ht ↦ hmem.2 t ⟨ht.1, by linarith [ht.2]⟩⟩

/-- Maximum point time span $\Delta T_{\max}^k(x) = \sup S(x)$ over admissible agreement spans in
`[0, ΔT_pred]` at spatial coordinate `x`. -/
def maxPointTimeSpan (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x)

/-- Definitional unfolding of `maxPointTimeSpan`. -/
theorem maxPointTimeSpan_def (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) (x : ℝ) :
    maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x =
      sSup (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) := by
  rfl

/-- Any admissible pointwise agreement span is bounded above by `maxPointTimeSpan`. -/
theorem le_maxPointTimeSpan {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x ΔT : ℝ}
    (h : ΔT ∈ pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) :
    ΔT ≤ maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x := by
  rw [maxPointTimeSpan_def]
  exact le_csSup (bddAbove_pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) h

/-- Nonnegativity of `maxPointTimeSpan` when `0 ≤ ΔT_pred` and initial values agree at `x`. -/
theorem maxPointTimeSpan_nonneg {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x) :
    0 ≤ maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x :=
  le_maxPointTimeSpan (zero_mem_pointAgreementSpans hΔT hx)

/-- Upper bound `maxPointTimeSpan ≤ ΔT_pred` when `0 ≤ ΔT_pred` and initial values agree at
`x`. -/
theorem maxPointTimeSpan_le_pred {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x) :
    maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x ≤ ΔT_pred := by
  rw [maxPointTimeSpan_def]
  exact csSup_le (nonempty_pointAgreementSpans hΔT hx) fun _ h ↦
    (mem_pointAgreementSpans_iff.mp h).1.2

private lemma eq_before_maxPointTimeSpan {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    {x t : ℝ} (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x)
    (ht : t ∈ Ico T_start (T_start + maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x)) :
    pHat₁ t x = pHat₂ t x := by
  have hlt : t - T_start < sSup (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x) := by
    rw [← maxPointTimeSpan_def]
    linarith [ht.2]
  obtain ⟨ΔT, hmem, hΔT_gt⟩ :=
    (lt_csSup_iff (bddAbove_pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x)
      (nonempty_pointAgreementSpans hΔT hx)).mp hlt
  exact (mem_pointAgreementSpans_iff.mp hmem).2 t ⟨ht.1, by linarith⟩

/-- Under temporal continuity on `[T_start, T_start + ΔT_pred]`, the supremum `maxPointTimeSpan`
belongs to `pointAgreementSpans` (so the supremum is attained as a true maximum). -/
theorem maxPointTimeSpan_mem_pointAgreementSpans {T_start ΔT_pred : ℝ}
    {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ} (hΔT : 0 ≤ ΔT_pred)
    (hx : pHat₁ T_start x = pHat₂ T_start x)
    (hcont₁ : ContinuousOn (fun t ↦ pHat₁ t x) (Icc T_start (T_start + ΔT_pred)))
    (hcont₂ : ContinuousOn (fun t ↦ pHat₂ t x) (Icc T_start (T_start + ΔT_pred))) :
    maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x ∈
      pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x := by
  set M := maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x
  have hM0 : 0 ≤ M := maxPointTimeSpan_nonneg hΔT hx
  have hMle : M ≤ ΔT_pred := maxPointTimeSpan_le_pred hΔT hx
  rw [mem_pointAgreementSpans_iff]
  refine ⟨⟨hM0, hMle⟩, fun t ht ↦ ?_⟩
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact eq_before_maxPointTimeSpan hΔT hx ⟨ht.1, hlt⟩
  · rcases eq_or_lt_of_le hM0 with hMeq | hMpos
    · have hteq : T_start + M = T_start := by linarith
      rw [hteq, hx]
    · set t₀ := T_start + M
      have ht₀_mem : t₀ ∈ Icc T_start (T_start + ΔT_pred) := ⟨by linarith, by linarith⟩
      have hd_cont : ContinuousWithinAt (fun τ ↦ pHat₁ τ x - pHat₂ τ x)
          (Ico T_start t₀) t₀ :=
        ((hcont₁.sub hcont₂) t₀ ht₀_mem).mono
          (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))
      have hd_zero : EqOn (fun τ ↦ pHat₁ τ x - pHat₂ τ x) (fun _ ↦ (0 : ℝ)) (Ico T_start t₀) :=
        fun τ hτ ↦ sub_eq_zero.mpr (eq_before_maxPointTimeSpan hΔT hx hτ)
      have hcl : t₀ ∈ closure (Ico T_start t₀) := by
        rw [closure_Ico (by linarith : T_start ≠ t₀)]
        exact ⟨by linarith, le_rfl⟩
      have hne : NeBot (𝓝[Ico T_start t₀] t₀) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Tendsto (fun _ ↦ (0 : ℝ)) (𝓝[Ico T_start t₀] t₀)
          (𝓝 (pHat₁ t₀ x - pHat₂ t₀ x)) :=
        hd_cont.tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn hd_zero)
      exact sub_eq_zero.mp (tendsto_nhds_unique htend tendsto_const_nhds)

/-- Under temporal continuity on `[T_start, T_start + ΔT_pred]`, `maxPointTimeSpan` is the
greatest element (`IsGreatest`) of `pointAgreementSpans`. -/
theorem isGreatest_maxPointTimeSpan {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hΔT : 0 ≤ ΔT_pred) (hx : pHat₁ T_start x = pHat₂ T_start x)
    (hcont₁ : ContinuousOn (fun t ↦ pHat₁ t x) (Icc T_start (T_start + ΔT_pred)))
    (hcont₂ : ContinuousOn (fun t ↦ pHat₂ t x) (Icc T_start (T_start + ΔT_pred))) :
    IsGreatest (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x)
      (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x) :=
  ⟨maxPointTimeSpan_mem_pointAgreementSpans hΔT hx hcont₁ hcont₂,
    fun _ h ↦ le_maxPointTimeSpan h⟩

private lemma continuousOn_time_slice_of_isWave1DSolOn {a : ℝ} {I Ω : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsWave1DSolOn a I Ω w) {x : ℝ} (hx : x ∈ Ω) :
    ContinuousOn (fun t ↦ w t x) I :=
  hw.contDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ ht ↦ ⟨ht, hx⟩

private lemma predictiveSol_eq_at_start_on_overlap {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) {x : ℝ}
    (hx : x ∈ P.overlap) :
    pHat₁ T_start x = pHat₂ T_start x := by
  rw [(isPredictiveSol1_iff.mp hp₁).2.1 x hx.1, (isPredictiveSol2_iff.mp hp₂).2.1 x hx.2]

/-- For predictive solutions `pHat₁` and `pHat₂`, `maxPointTimeSpan` is unconditionally the
greatest element of `pointAgreementSpans` at every overlap point `x ∈ P.overlap`. -/
theorem isGreatest_maxPointTimeSpan_of_isPredictiveSol {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) {x : ℝ}
    (hx : x ∈ P.overlap) :
    IsGreatest (pointAgreementSpans T_start ΔT_pred pHat₁ pHat₂ x)
      (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x) :=
  isGreatest_maxPointTimeSpan hΔT (predictiveSol_eq_at_start_on_overlap hp₁ hp₂ hx)
    (continuousOn_time_slice_of_isWave1DSolOn (isPredictiveSol1_iff.mp hp₁).1 hx.1)
    (continuousOn_time_slice_of_isWave1DSolOn (isPredictiveSol2_iff.mp hp₂).1 hx.2)

namespace OverlapPartition2

variable (P : OverlapPartition2)

/-- Literal maximum waveform time span $\Delta T_{\max}^k = \sup_{x \in \Omega_1 \cap \Omega_2}
\Delta T_{\max}^k(x)$ over the overlapping region. -/
def literalMaxWaveformTimeSpan (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) : ℝ :=
  sSup (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap)

/-- Definitional unfolding of `literalMaxWaveformTimeSpan`. -/
theorem literalMaxWaveformTimeSpan_def (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) :
    P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ =
      sSup (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap) := by
  rfl

/-- Uniform overlap waveform time span $\inf_{x \in \Omega_1 \cap \Omega_2} \Delta T_{\max}^k(x)$
characterizing simultaneous agreement across the entire overlap region. -/
def uniformOverlapTimeSpan (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) : ℝ :=
  sInf (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap)

/-- Definitional unfolding of `uniformOverlapTimeSpan`. -/
theorem uniformOverlapTimeSpan_def (T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) :
    P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ =
      sInf (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap) := by
  rfl

/-- Transit-capped selected waveform time span $\min(\Delta T_{\max}^k, \Delta \tau)$. -/
def selectedWaveformTimeSpan (a T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) : ℝ :=
  min (P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂) (P.minTransitTime a)

/-- Definitional unfolding of `selectedWaveformTimeSpan`. -/
theorem selectedWaveformTimeSpan_def (a T_start ΔT_pred : ℝ) (pHat₁ pHat₂ : ℝ → ℝ → ℝ) :
    P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ =
      min (P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂) (P.minTransitTime a) := by
  rfl

/-- Upper boundedness of the image `maxPointTimeSpan '' P.overlap` by `ΔT_pred`. -/
theorem bddAbove_image_maxPointTimeSpan {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred) (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    BddAbove (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap) := by
  refine ⟨ΔT_pred, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact maxPointTimeSpan_le_pred hΔT (h0 x hx)

/-- Lower boundedness of the image `maxPointTimeSpan '' P.overlap` by `0`. -/
theorem bddBelow_image_maxPointTimeSpan {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred) (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    BddBelow (maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ '' P.overlap) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact maxPointTimeSpan_nonneg hΔT (h0 x hx)

/-- Pointwise bound `maxPointTimeSpan x ≤ P.literalMaxWaveformTimeSpan` for `x ∈ P.overlap`. -/
theorem maxPointTimeSpan_le_literalMaxWaveformTimeSpan {T_start ΔT_pred : ℝ}
    {pHat₁ pHat₂ : ℝ → ℝ → ℝ} (hΔT : 0 ≤ ΔT_pred)
    (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) {x : ℝ} (hx : x ∈ P.overlap) :
    maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x ≤
      P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  rw [P.literalMaxWaveformTimeSpan_def]
  exact le_csSup (P.bddAbove_image_maxPointTimeSpan hΔT h0) (mem_image_of_mem _ hx)

/-- Nonnegativity `0 ≤ P.literalMaxWaveformTimeSpan`. -/
theorem literalMaxWaveformTimeSpan_nonneg {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred) (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    0 ≤ P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  obtain ⟨x, hx⟩ := P.overlap_nonempty
  exact (maxPointTimeSpan_nonneg hΔT (h0 x hx)).trans
    (P.maxPointTimeSpan_le_literalMaxWaveformTimeSpan hΔT h0 hx)

/-- Upper bound `P.literalMaxWaveformTimeSpan ≤ ΔT_pred`. -/
theorem literalMaxWaveformTimeSpan_le_pred {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred) (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ ≤ ΔT_pred := by
  rw [P.literalMaxWaveformTimeSpan_def]
  refine csSup_le (P.overlap_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact maxPointTimeSpan_le_pred hΔT (h0 x hx)

/-- Pointwise bound `P.uniformOverlapTimeSpan ≤ maxPointTimeSpan x` for `x ∈ P.overlap`. -/
theorem uniformOverlapTimeSpan_le_maxPointTimeSpan {T_start ΔT_pred : ℝ}
    {pHat₁ pHat₂ : ℝ → ℝ → ℝ} (hΔT : 0 ≤ ΔT_pred)
    (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) {x : ℝ} (hx : x ∈ P.overlap) :
    P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ ≤
      maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x := by
  rw [P.uniformOverlapTimeSpan_def]
  exact csInf_le (P.bddBelow_image_maxPointTimeSpan hΔT h0) (mem_image_of_mem _ hx)

/-- Nonnegativity `0 ≤ P.uniformOverlapTimeSpan`. -/
theorem uniformOverlapTimeSpan_nonneg {T_start ΔT_pred : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (hΔT : 0 ≤ ΔT_pred) (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    0 ≤ P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  rw [P.uniformOverlapTimeSpan_def]
  refine le_csInf (P.overlap_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact maxPointTimeSpan_nonneg hΔT (h0 x hx)

/-- Ordering `P.uniformOverlapTimeSpan ≤ P.literalMaxWaveformTimeSpan`. -/
theorem uniformOverlapTimeSpan_le_literalMaxWaveformTimeSpan {T_start ΔT_pred : ℝ}
    {pHat₁ pHat₂ : ℝ → ℝ → ℝ} (hΔT : 0 ≤ ΔT_pred)
    (h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x) :
    P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ ≤
      P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  obtain ⟨x, hx⟩ := P.overlap_nonempty
  exact (P.uniformOverlapTimeSpan_le_maxPointTimeSpan hΔT h0 hx).trans
    (P.maxPointTimeSpan_le_literalMaxWaveformTimeSpan hΔT h0 hx)

/-- Uniform agreement across `P.overlap` on `[T_start, T_start + ΔT]` implies
`ΔT ≤ P.uniformOverlapTimeSpan`. -/
theorem le_uniformOverlapTimeSpan_of_eq {T_start ΔT_pred ΔT : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (h0 : 0 ≤ ΔT) (hle : ΔT ≤ ΔT_pred)
    (heq : ∀ x ∈ P.overlap, ∀ t ∈ Icc T_start (T_start + ΔT), pHat₁ t x = pHat₂ t x) :
    ΔT ≤ P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  rw [P.uniformOverlapTimeSpan_def]
  refine le_csInf (P.overlap_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_maxPointTimeSpan (mem_pointAgreementSpans_iff.mpr ⟨⟨h0, hle⟩, heq x hx⟩)

/-- Under temporal continuity on `P.overlap`, an admissible span `ΔT ∈ [0, ΔT_pred]` satisfies
`ΔT ≤ P.uniformOverlapTimeSpan` if and only if `pHat₁` and `pHat₂` agree across all of
`[T_start, T_start + ΔT] ×ˢ P.overlap`. -/
theorem le_uniformOverlapTimeSpan_iff {T_start ΔT_pred ΔT : ℝ} {pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (h0 : 0 ≤ ΔT) (hle : ΔT ≤ ΔT_pred)
    (hinit : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x)
    (hcont₁ : ∀ x ∈ P.overlap,
      ContinuousOn (fun t ↦ pHat₁ t x) (Icc T_start (T_start + ΔT_pred)))
    (hcont₂ : ∀ x ∈ P.overlap,
      ContinuousOn (fun t ↦ pHat₂ t x) (Icc T_start (T_start + ΔT_pred))) :
    ΔT ≤ P.uniformOverlapTimeSpan T_start ΔT_pred pHat₁ pHat₂ ↔
      ∀ x ∈ P.overlap, ∀ t ∈ Icc T_start (T_start + ΔT), pHat₁ t x = pHat₂ t x := by
  have hΔT_pred : 0 ≤ ΔT_pred := h0.trans hle
  constructor
  · intro hΔT x hx t ht
    have hxM : ΔT ≤ maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ x :=
      hΔT.trans (P.uniformOverlapTimeSpan_le_maxPointTimeSpan hΔT_pred hinit hx)
    have hmem := maxPointTimeSpan_mem_pointAgreementSpans hΔT_pred (hinit x hx)
      (hcont₁ x hx) (hcont₂ x hx)
    exact (mem_pointAgreementSpans_iff.mp (mem_pointAgreementSpans_of_le h0 hxM hmem)).2 t ht
  · exact P.le_uniformOverlapTimeSpan_of_eq h0 hle

/-- Midpoint `(X₂A + X₁B) / 2` of the overlap region lies in `P.overlap`. -/
theorem midpoint_mem_overlap : (P.X₂A + P.X₁B) / 2 ∈ P.overlap := by
  rw [P.overlap_eq_Icc]
  exact ⟨by linarith [P.lt_overlap], by linarith [P.lt_overlap]⟩

end OverlapPartition2

/-! ### 2. Characteristic-Cone Exactness and Repaired Theorems 2.9 & 2.10 (Section 2.4) -/

/-- Exactness of predictive solution `pHat₁` on the left characteristic cone
`x + a * (t - T_start) ≤ X₁B` in `Ω₁`. -/
theorem predictiveSol1_eq_true_on_leftCone {P : OverlapPartition2} {a T_start ΔT_pred : ℝ}
    {I_u : Set ℝ} {f_A : ℝ → ℝ} {u pHat₁ : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    {t x : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT_pred)) (hx : x ∈ P.subdomain1)
    (hcone : x + a * (t - T_start) ≤ P.X₁B) :
    pHat₁ t x = u t x := by
  obtain ⟨hp₁_wave, hp₁_u0, hp₁_ut0, hp₁_bc, _⟩ := isPredictiveSol1_iff.mp hp₁
  rcases eq_or_lt_of_le hΔT_pred with rfl | hpos
  · have hteq : t = T_start := by linarith [ht.1, ht.2]
    rw [hteq]
    exact hp₁_u0 x hx
  · set I_pred := Icc T_start (T_start + ΔT_pred)
    have hUI : UniqueDiffOn ℝ I_pred := uniqueDiffOn_Icc (by linarith)
    have hUΩ₁ : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
    have hUΩ : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
    have hu_sub : IsWave1DSolOn a I_pred P.subdomain1 u :=
      hu.mono hUI hI_u hUΩ₁ hUΩ hsubI P.subdomain1_subset_domain
    refine eqOn_leftCone_of_isWave1DSolOn ha (by linarith) P.lt_sub1 hp₁_wave hu_sub hp₁_u0
      (fun y hy ↦ ?_) (Or.inl fun τ hτ ↦ (hp₁_bc τ hτ).trans (hu_A τ hτ).symm) ht hx hcone
    rw [hp₁_ut0 y hy,
      timeDerivWithin_mono hu.contDiffOn hUI hI_u hsubI ⟨le_rfl, by linarith⟩
        (P.subdomain1_subset_domain hy)]

/-- Exactness of the spatial derivative of `pHat₁` on the left characteristic cone
`x + a * (t - T_start) ≤ X₁B` in `Ω₁`. -/
theorem predictiveSol1_spaceDeriv_eq_true_on_leftCone {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A : ℝ → ℝ} {u pHat₁ : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    {t x : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT_pred)) (hx : x ∈ P.subdomain1)
    (hcone : x + a * (t - T_start) ≤ P.X₁B) :
    spaceDerivWithin P.subdomain1 pHat₁ t x = spaceDerivWithin P.domain u t x := by
  obtain ⟨hp₁_wave, hp₁_u0, hp₁_ut0, hp₁_bc, _⟩ := isPredictiveSol1_iff.mp hp₁
  have hUΩ₁ : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
  have hUΩ : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hmono : spaceDerivWithin P.subdomain1 u t x = spaceDerivWithin P.domain u t x :=
    spaceDerivWithin_mono hu.contDiffOn hUΩ₁ hUΩ P.subdomain1_subset_domain (hsubI ht) hx
  rcases eq_or_lt_of_le hΔT_pred with rfl | hpos
  · have hteq : t = T_start := by linarith [ht.1, ht.2]
    subst hteq
    exact (spaceDerivWithin_congrOn hx hp₁_u0).trans hmono
  · set I_pred := Icc T_start (T_start + ΔT_pred)
    have hUI : UniqueDiffOn ℝ I_pred := uniqueDiffOn_Icc (by linarith)
    have hu_sub : IsWave1DSolOn a I_pred P.subdomain1 u :=
      hu.mono hUI hI_u hUΩ₁ hUΩ hsubI P.subdomain1_subset_domain
    have heq : spaceDerivWithin P.subdomain1 pHat₁ t x = spaceDerivWithin P.subdomain1 u t x :=
      spaceDerivWithin_eqOn_leftCone_of_isWave1DSolOn ha (by linarith) P.lt_sub1 hp₁_wave hu_sub
        hp₁_u0 (fun y hy ↦ by
          rw [hp₁_ut0 y hy,
            timeDerivWithin_mono hu.contDiffOn hUI hI_u hsubI ⟨le_rfl, by linarith⟩
              (P.subdomain1_subset_domain hy)])
        (Or.inl fun τ hτ ↦ (hp₁_bc τ hτ).trans (hu_A τ hτ).symm) ht hx hcone
    exact heq.trans hmono

/-- Exactness of predictive solution `pHat₂` on the right characteristic cone
`X₂A + a * (t - T_start) ≤ x` in `Ω₂`. -/
theorem predictiveSol2_eq_true_on_rightCone {P : OverlapPartition2} {a T_start ΔT_pred : ℝ}
    {I_u : Set ℝ} {f_B : ℝ → ℝ} {u pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t x : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT_pred)) (hx : x ∈ P.subdomain2)
    (hcone : P.X₂A + a * (t - T_start) ≤ x) :
    pHat₂ t x = u t x := by
  obtain ⟨hp₂_wave, hp₂_u0, hp₂_ut0, _, hp₂_bc⟩ := isPredictiveSol2_iff.mp hp₂
  rcases eq_or_lt_of_le hΔT_pred with rfl | hpos
  · have hteq : t = T_start := by linarith [ht.1, ht.2]
    rw [hteq]
    exact hp₂_u0 x hx
  · set I_pred := Icc T_start (T_start + ΔT_pred)
    have hUI : UniqueDiffOn ℝ I_pred := uniqueDiffOn_Icc (by linarith)
    have hUΩ₂ : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
    have hUΩ : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
    have hu_sub : IsWave1DSolOn a I_pred P.subdomain2 u :=
      hu.mono hUI hI_u hUΩ₂ hUΩ hsubI P.subdomain2_subset_domain
    refine eqOn_rightCone_of_isWave1DSolOn ha (by linarith) P.lt_sub2 hp₂_wave hu_sub hp₂_u0
      (fun y hy ↦ ?_) (Or.inl fun τ hτ ↦ (hp₂_bc τ hτ).trans (hu_B τ hτ).symm) ht hx hcone
    rw [hp₂_ut0 y hy,
      timeDerivWithin_mono hu.contDiffOn hUI hI_u hsubI ⟨le_rfl, by linarith⟩
        (P.subdomain2_subset_domain hy)]

/-- Exactness of the spatial derivative of `pHat₂` on the right characteristic cone
`X₂A + a * (t - T_start) ≤ x` in `Ω₂`. -/
theorem predictiveSol2_spaceDeriv_eq_true_on_rightCone {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_B : ℝ → ℝ} {u pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 ≤ a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t x : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT_pred)) (hx : x ∈ P.subdomain2)
    (hcone : P.X₂A + a * (t - T_start) ≤ x) :
    spaceDerivWithin P.subdomain2 pHat₂ t x = spaceDerivWithin P.domain u t x := by
  obtain ⟨hp₂_wave, hp₂_u0, hp₂_ut0, _, hp₂_bc⟩ := isPredictiveSol2_iff.mp hp₂
  have hUΩ₂ : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
  have hUΩ : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hmono : spaceDerivWithin P.subdomain2 u t x = spaceDerivWithin P.domain u t x :=
    spaceDerivWithin_mono hu.contDiffOn hUΩ₂ hUΩ P.subdomain2_subset_domain (hsubI ht) hx
  rcases eq_or_lt_of_le hΔT_pred with rfl | hpos
  · have hteq : t = T_start := by linarith [ht.1, ht.2]
    subst hteq
    exact (spaceDerivWithin_congrOn hx hp₂_u0).trans hmono
  · set I_pred := Icc T_start (T_start + ΔT_pred)
    have hUI : UniqueDiffOn ℝ I_pred := uniqueDiffOn_Icc (by linarith)
    have hu_sub : IsWave1DSolOn a I_pred P.subdomain2 u :=
      hu.mono hUI hI_u hUΩ₂ hUΩ hsubI P.subdomain2_subset_domain
    have heq : spaceDerivWithin P.subdomain2 pHat₂ t x = spaceDerivWithin P.subdomain2 u t x :=
      spaceDerivWithin_eqOn_rightCone_of_isWave1DSolOn ha (by linarith) P.lt_sub2 hp₂_wave hu_sub
        hp₂_u0 (fun y hy ↦ by
          rw [hp₂_ut0 y hy,
            timeDerivWithin_mono hu.contDiffOn hUI hI_u hsubI ⟨le_rfl, by linarith⟩
              (P.subdomain2_subset_domain hy)])
        (Or.inl fun τ hτ ↦ (hp₂_bc τ hτ).trans (hu_B τ hτ).symm) ht hx hcone
    exact heq.trans hmono

/-- Within any time span `ΔT` bounded above by both the prediction horizon `ΔT_pred` and the
characteristic overlap transit time `P.minTransitTime a`, both predictive solutions match the true
solution `u` in value and spatial-flux output waveform along their respective output boundaries
`X₂A` and `X₁B` for all `t ∈ [T_start, T_start + ΔT]`. -/
theorem predict_theorem_repaired {P : OverlapPartition2} {a T_start ΔT ΔT_pred : ℝ}
    {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT0 : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_transit : ΔT ≤ P.minTransitTime a) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT)) :
    pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
      pHat₂ t P.outputBoundary2 = u t P.outputBoundary2 ∧
      P.boundaryOutputWaveform1 (Icc T_start (T_start + ΔT)) pHat₁ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₂A ∧
      P.boundaryOutputWaveform2 (Icc T_start (T_start + ΔT)) pHat₂ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₁B := by
  have hpred0 : 0 ≤ ΔT_pred := hΔT0.trans hΔT_pred
  have ht_pred : t ∈ Icc T_start (T_start + ΔT_pred) := ⟨ht.1, by linarith [ht.2]⟩
  have hmul : a * ΔT ≤ P.X₁B - P.X₂A := by
    have h1 : ΔT * a ≤ P.X₁B - P.X₂A := (le_div_iff₀ ha).mp hΔT_transit
    linarith
  have hstep : a * (t - T_start) ≤ a * ΔT :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) ha.le
  have hcone : P.X₂A + a * (t - T_start) ≤ P.X₁B := by linarith
  have hx₁ : P.outputBoundary1 ∈ P.subdomain1 := ⟨P.lt_left.le, P.lt_overlap.le⟩
  have hx₂ : P.outputBoundary2 ∈ P.subdomain2 := ⟨P.lt_overlap.le, P.lt_right.le⟩
  refine ⟨predictiveSol1_eq_true_on_leftCone ha.le hpred0 hI_u hsubI hu hu_A hp₁
      ht_pred hx₁ hcone,
    predictiveSol2_eq_true_on_rightCone ha.le hpred0 hI_u hsubI hu hu_B hp₂ ht_pred hx₂ hcone,
    ?_, ?_⟩
  · rw [P.boundaryOutputWaveform1_apply]
    exact predictiveSol1_spaceDeriv_eq_true_on_leftCone ha.le hpred0 hI_u hsubI hu hu_A hp₁
      ht_pred hx₁ hcone
  · rw [P.boundaryOutputWaveform2_apply]
    exact predictiveSol2_spaceDeriv_eq_true_on_rightCone ha.le hpred0 hI_u hsubI hu hu_B hp₂
      ht_pred hx₂ hcone

/-- Specialization of `predict_theorem_repaired` when `u` satisfies `IsTrueSolutionOn` on
`I_u`. -/
theorem predict_theorem_repaired_of_isTrueSolutionOn {P : OverlapPartition2}
    {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT0 : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_transit : ΔT ≤ P.minTransitTime a) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsTrueSolutionOn a P.X₁A P.X₂B I_u f_A f_B u)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT)) :
    pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
      pHat₂ t P.outputBoundary2 = u t P.outputBoundary2 ∧
      P.boundaryOutputWaveform1 (Icc T_start (T_start + ΔT)) pHat₁ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₂A ∧
      P.boundaryOutputWaveform2 (Icc T_start (T_start + ΔT)) pHat₂ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₁B := by
  obtain ⟨hu_wave, _, _, hu_A, hu_B⟩ := isTrueSolutionOn_iff.mp hu
  exact predict_theorem_repaired ha hΔT0 hΔT_pred hΔT_transit hI_u hsubI hu_wave
    (fun τ hτ ↦ hu_A τ (hsubI hτ)) (fun τ hτ ↦ hu_B τ (hsubI hτ)) hp₁ hp₂ ht

/-- Prescriptive validity of any selected waveform time span satisfying
`ΔT < P.minTransitTime a / 2`: both output boundary values and both output boundary spatial-flux
waveforms match the true solution on `[T_start, T_start + ΔT]`. -/
theorem velocity_theorem_prescriptive_valid {P : OverlapPartition2}
    {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT0 : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_half : ΔT < P.minTransitTime a / 2) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT)) :
    pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
      pHat₂ t P.outputBoundary2 = u t P.outputBoundary2 ∧
      P.boundaryOutputWaveform1 (Icc T_start (T_start + ΔT)) pHat₁ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₂A ∧
      P.boundaryOutputWaveform2 (Icc T_start (T_start + ΔT)) pHat₂ ⟨t, ht⟩ =
        spaceDerivWithin P.domain u t P.X₁B := by
  have hτ_pos : 0 < P.minTransitTime a := P.minTransitTime_pos ha
  exact predict_theorem_repaired ha hΔT0 hΔT_pred (by linarith) hI_u hsubI hu hu_A hu_B hp₁ hp₂ ht

private lemma mul_sub_le_half_overlapWidth {P : OverlapPartition2} {a T_start t : ℝ}
    (ha : 0 < a) (hhalf : t - T_start ≤ P.minTransitTime a / 2) :
    a * (t - T_start) ≤ (P.X₁B - P.X₂A) / 2 := by
  have h1 : t - T_start ≤ ((P.X₁B - P.X₂A) / 2) / a := by
    convert hhalf using 1
    change ((P.X₁B - P.X₂A) / 2) / a = ((P.X₁B - P.X₂A) / a) / 2
    ring
  have h2 := (le_div_iff₀ ha).mp h1
  linarith

/-- For `a > 0`, the joint uncorrupted characteristic diamond
`{x ∈ O_{1,2} | X₂A + a(t - T_start) ≤ x ∧ x + a(t - T_start) ≤ X₁B}` is nonempty if and only if
`t - T_start ≤ P.minTransitTime a / 2`. -/
theorem overlapCone_nonempty_iff (P : OverlapPartition2) {a T_start t : ℝ} (ha : 0 < a) :
    (∃ x ∈ P.overlap, P.X₂A + a * (t - T_start) ≤ x ∧ x + a * (t - T_start) ≤ P.X₁B) ↔
      t - T_start ≤ P.minTransitTime a / 2 := by
  constructor
  · rintro ⟨x, _, h1, h2⟩
    have hsum : (t - T_start) * (2 * a) ≤ P.X₁B - P.X₂A := by linarith
    have hdiv : t - T_start ≤ (P.X₁B - P.X₂A) / (2 * a) :=
      (le_div_iff₀ (by positivity)).mpr hsum
    have heq : (P.X₁B - P.X₂A) / (2 * a) = P.minTransitTime a / 2 := by
      change (P.X₁B - P.X₂A) / (2 * a) = ((P.X₁B - P.X₂A) / a) / 2
      ring
    rwa [heq] at hdiv
  · intro hhalf
    have hmul := mul_sub_le_half_overlapWidth ha hhalf
    exact ⟨(P.X₂A + P.X₁B) / 2, P.midpoint_mem_overlap, by linarith, by linarith⟩

/-- At the overlap midpoint `(X₂A + X₁B) / 2`, both predictive solutions match `u` (and hence each
other) for all `t ∈ [T_start, T_start + ΔT_pred]` with `t - T_start ≤ P.minTransitTime a / 2`. -/
theorem predictiveSol1_eq_predictiveSol2_at_midpoint {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    {t : ℝ} (ht : t ∈ Icc T_start (T_start + ΔT_pred))
    (hhalf : t - T_start ≤ P.minTransitTime a / 2) :
    pHat₁ t ((P.X₂A + P.X₁B) / 2) = u t ((P.X₂A + P.X₁B) / 2) ∧
      pHat₂ t ((P.X₂A + P.X₁B) / 2) = u t ((P.X₂A + P.X₁B) / 2) ∧
      pHat₁ t ((P.X₂A + P.X₁B) / 2) = pHat₂ t ((P.X₂A + P.X₁B) / 2) := by
  have hmid := P.midpoint_mem_overlap
  have hmul := mul_sub_le_half_overlapWidth ha hhalf
  have h1 := predictiveSol1_eq_true_on_leftCone ha.le hΔT_pred hI_u hsubI hu hu_A hp₁ ht hmid.1
    (by linarith)
  have h2 := predictiveSol2_eq_true_on_rightCone ha.le hΔT_pred hI_u hsubI hu hu_B hp₂ ht hmid.2
    (by linarith)
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- Midpoint lower bound `min ΔT_pred (P.minTransitTime a / 2) ≤ maxPointTimeSpan` at
`(X₂A + X₁B) / 2`. -/
theorem min_half_transit_le_maxPointTimeSpan_midpoint {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) :
    min ΔT_pred (P.minTransitTime a / 2) ≤
      maxPointTimeSpan T_start ΔT_pred pHat₁ pHat₂ ((P.X₂A + P.X₁B) / 2) := by
  have hτ2 : 0 ≤ P.minTransitTime a / 2 := div_nonneg (P.minTransitTime_pos ha).le zero_le_two
  refine le_maxPointTimeSpan (mem_pointAgreementSpans_iff.mpr ⟨⟨le_min hΔT_pred hτ2,
    min_le_left _ _⟩, fun t ht ↦ ?_⟩)
  have ht_pred : t ∈ Icc T_start (T_start + ΔT_pred) :=
    ⟨ht.1, by linarith [ht.2, min_le_left ΔT_pred (P.minTransitTime a / 2)]⟩
  have hhalf : t - T_start ≤ P.minTransitTime a / 2 := by
    linarith [ht.2, min_le_right ΔT_pred (P.minTransitTime a / 2)]
  exact (predictiveSol1_eq_predictiveSol2_at_midpoint ha hΔT_pred hI_u hsubI hu hu_A hu_B
    hp₁ hp₂ ht_pred hhalf).2.2

/-- Lower bound `min ΔT_pred (P.minTransitTime a / 2) ≤ P.literalMaxWaveformTimeSpan`, showing
that `literalMaxWaveformTimeSpan` is strictly positive whenever `0 < ΔT_pred` and `0 < a`. -/
theorem min_half_transit_le_literalMaxWaveformTimeSpan {P : OverlapPartition2}
    {a T_start ΔT_pred : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_pred : 0 ≤ ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) :
    min ΔT_pred (P.minTransitTime a / 2) ≤
      P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ := by
  have h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x :=
    fun _ hx ↦ predictiveSol_eq_at_start_on_overlap hp₁ hp₂ hx
  exact (min_half_transit_le_maxPointTimeSpan_midpoint ha hΔT_pred hI_u hsubI hu hu_A hu_B
    hp₁ hp₂).trans (P.maxPointTimeSpan_le_literalMaxWaveformTimeSpan hΔT_pred h0
      P.midpoint_mem_overlap)

/-- Strict positivity of `P.literalMaxWaveformTimeSpan` whenever `0 < a` and `0 < ΔT_pred`. -/
theorem literalMaxWaveformTimeSpan_pos {P : OverlapPartition2} {a T_start ΔT_pred : ℝ}
    {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_pred : 0 < ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) :
    0 < P.literalMaxWaveformTimeSpan T_start ΔT_pred pHat₁ pHat₂ :=
  (lt_min hΔT_pred (half_pos (P.minTransitTime_pos ha))).trans_le
    (min_half_transit_le_literalMaxWaveformTimeSpan ha hΔT_pred.le hI_u hsubI hu hu_A hu_B
      hp₁ hp₂)

/-- The transit-capped selection time span `P.selectedWaveformTimeSpan` is strictly positive for
`0 < a` and `0 < ΔT_pred` and guarantees exactness of both output-boundary values and output
boundary spatial-flux waveforms on `[T_start, T_start + P.selectedWaveformTimeSpan ...]`. -/
theorem selectedWaveformTimeSpan_valid {P : OverlapPartition2} {a T_start ΔT_pred : ℝ}
    {I_u : Set ℝ} {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_pred : 0 < ΔT_pred) (hI_u : UniqueDiffOn ℝ I_u)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (hu_A : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (hu_B : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hp₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hp₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂) :
    0 < P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ ∧
      P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ ≤ ΔT_pred ∧
      ∀ t (ht : t ∈ Icc T_start
          (T_start + P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂)),
        pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
          pHat₂ t P.outputBoundary2 = u t P.outputBoundary2 ∧
          P.boundaryOutputWaveform1
              (Icc T_start (T_start + P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂))
              pHat₁ ⟨t, ht⟩ =
            spaceDerivWithin P.domain u t P.X₂A ∧
          P.boundaryOutputWaveform2
              (Icc T_start (T_start + P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂))
              pHat₂ ⟨t, ht⟩ =
            spaceDerivWithin P.domain u t P.X₁B := by
  have h0 : ∀ x ∈ P.overlap, pHat₁ T_start x = pHat₂ T_start x :=
    fun _ hx ↦ predictiveSol_eq_at_start_on_overlap hp₁ hp₂ hx
  have hpos : 0 < P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ := by
    rw [P.selectedWaveformTimeSpan_def]
    exact lt_min
      (literalMaxWaveformTimeSpan_pos ha hΔT_pred hI_u hsubI hu hu_A hu_B hp₁ hp₂)
      (P.minTransitTime_pos ha)
  have hle_pred : P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ ≤ ΔT_pred := by
    rw [P.selectedWaveformTimeSpan_def]
    exact (min_le_left _ _).trans (P.literalMaxWaveformTimeSpan_le_pred hΔT_pred.le h0)
  have hle_τ : P.selectedWaveformTimeSpan a T_start ΔT_pred pHat₁ pHat₂ ≤ P.minTransitTime a := by
    rw [P.selectedWaveformTimeSpan_def]
    exact min_le_right _ _
  refine ⟨hpos, hle_pred, fun t ht ↦ ?_⟩
  exact predict_theorem_repaired ha hpos.le hle_pred hle_τ hI_u hsubI hu hu_A hu_B hp₁ hp₂ ht

/-! ### 3. Closed-Form `posCube` Counterexamples and Non-Vacuity Witnesses -/

private abbrev symPartition : OverlapPartition2 where
  X₁A := -4
  X₂A := -1
  X₁B := 1
  X₂B := 4
  lt_left := by norm_num
  lt_overlap := by norm_num
  lt_right := by norm_num

private abbrev symTrueSol : ℝ → ℝ → ℝ :=
  rightCausalWave 1 (-4) posCube + leftCausalWave 1 4 posCube

private abbrev symPredSol1 : ℝ → ℝ → ℝ :=
  neumannReflect 1 (rightCausalWave 1 (-4) posCube)

private abbrev symPredSol2 : ℝ → ℝ → ℝ :=
  neumannReflect (-1) (leftCausalWave 1 4 posCube)

private lemma posCube_zero_of_nonpos : ∀ s ≤ 0, posCube s = 0 :=
  fun _ hs ↦ posCube_of_nonpos hs

private lemma differentiable_posCube : Differentiable ℝ posCube :=
  fun s ↦ (hasDerivAt_posCube s).differentiableAt

private lemma symTrueSol_isTrueSolutionOn :
    IsTrueSolutionOn 1 symPartition.X₁A symPartition.X₂B (Icc 0 8)
      posCube posCube symTrueSol := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 8) := uniqueDiffOn_Icc (by norm_num)
  have hΩ : UniqueDiffOn ℝ (Icc (-4 : ℝ) 4) := uniqueDiffOn_Icc (by norm_num)
  have hwL : IsWave1DSolOn 1 (Icc 0 8) (Icc (-4) 4) (rightCausalWave 1 (-4) posCube) :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hI hΩ
  have hwR : IsWave1DSolOn 1 (Icc 0 8) (Icc (-4) 4) (leftCausalWave 1 4 posCube) :=
    isWave1DSolOn_leftCausalWave contDiff_posCube hI hΩ
  rw [isTrueSolutionOn_iff]
  refine ⟨hwL.add hwR hI hΩ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change rightCausalWave 1 (-4) posCube 0 x + leftCausalWave 1 4 posCube 0 x = 0
    rw [rightCausalWave_zero_time posCube_zero_of_nonpos 1 hx.1,
      leftCausalWave_zero_time posCube_zero_of_nonpos 1 hx.2, add_zero]
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 8 := ⟨le_rfl, by norm_num⟩
    change timeDerivWithin (Icc 0 8)
      (rightCausalWave 1 (-4) posCube + leftCausalWave 1 4 posCube) 0 x = 0
    rw [timeDerivWithin_add hwL.contDiffOn hwR.contDiffOn hI h0 hx,
      timeDerivWithin_rightCausalWave_zero_time posCube_zero_of_nonpos differentiable_posCube
        hI h0 hx.1,
      timeDerivWithin_leftCausalWave_zero_time posCube_zero_of_nonpos differentiable_posCube
        hI h0 hx.2,
      add_zero]
  · change rightCausalWave 1 (-4) posCube t (-4) + leftCausalWave 1 4 posCube t (-4) = posCube t
    rw [rightCausalWave_self, one_mul,
      leftCausalWave_eq_zero_of_le posCube_zero_of_nonpos (by linarith [ht.2]), add_zero]
  · change rightCausalWave 1 (-4) posCube t 4 + leftCausalWave 1 4 posCube t 4 = posCube t
    rw [rightCausalWave_eq_zero_of_le posCube_zero_of_nonpos (by linarith [ht.2]),
      leftCausalWave_self, one_mul, zero_add]

private lemma symPredSol1_isPredictiveSol1 :
    IsPredictiveSol1 symPartition 1 0 8 (Icc 0 8) posCube symTrueSol symPredSol1 := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 8) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 8 := ⟨le_rfl, by norm_num⟩
  have hu := isTrueSolutionOn_iff.mp symTrueSol_isTrueSolutionOn
  rw [isPredictiveSol1_iff]
  have hIeq : Icc (0 : ℝ) (0 + 8) = Icc 0 8 := by rw [zero_add]
  rw [hIeq]
  refine ⟨isWave1DSolOn_neumannReflect_rightCausalWave symPartition.lt_sub1 contDiff_posCube hI,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · rw [hu.2.1 x (symPartition.subdomain1_subset_domain hx)]
    exact neumannReflect_rightCausalWave_zero_time posCube_zero_of_nonpos hx
  · rw [hu.2.2.1 x (symPartition.subdomain1_subset_domain hx)]
    exact timeDerivWithin_neumannReflect_rightCausalWave_zero_time posCube_zero_of_nonpos
      differentiable_posCube hI h0 hx
  · have hbc := neumannReflect_rightCausalWave_left_of_le (a := 1) (X_A := -4) (X_B := 1)
      (t := t) posCube_zero_of_nonpos (by linarith [ht.2])
    simpa [symPredSol1, symPartition] using hbc
  · exact spaceDerivWithin_neumannReflect_rightCausalWave_right symPartition.lt_sub1
      contDiff_posCube t

private lemma symPredSol2_isPredictiveSol2 :
    IsPredictiveSol2 symPartition 1 0 8 (Icc 0 8) posCube symTrueSol symPredSol2 := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 8) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 8 := ⟨le_rfl, by norm_num⟩
  have hu := isTrueSolutionOn_iff.mp symTrueSol_isTrueSolutionOn
  rw [isPredictiveSol2_iff]
  have hIeq : Icc (0 : ℝ) (0 + 8) = Icc 0 8 := by rw [zero_add]
  rw [hIeq]
  refine ⟨isWave1DSolOn_neumannReflect_leftCausalWave symPartition.lt_sub2 contDiff_posCube hI,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hu.2.1 x (symPartition.subdomain2_subset_domain hx)]
    exact neumannReflect_leftCausalWave_zero_time posCube_zero_of_nonpos hx
  · rw [hu.2.2.1 x (symPartition.subdomain2_subset_domain hx)]
    exact timeDerivWithin_neumannReflect_leftCausalWave_zero_time posCube_zero_of_nonpos
      differentiable_posCube hI h0 hx
  · exact spaceDerivWithin_neumannReflect_leftCausalWave_left symPartition.lt_sub2
      contDiff_posCube t
  · have hbc := neumannReflect_leftCausalWave_right_of_le (a := 1) (X_A := -1) (X_B := 4)
      (t := t) posCube_zero_of_nonpos (by linarith [ht.2])
    simpa [symPredSol2, symPartition] using hbc

private lemma symPredSol_eq_at_zero (t : ℝ) : symPredSol1 t 0 = symPredSol2 t 0 := by
  simp only [symPredSol1, symPredSol2, neumannReflect_apply, rightCausalWave_apply,
    leftCausalWave_apply]
  ring_nf

private lemma symPartition_literalMaxWaveformTimeSpan :
    symPartition.literalMaxWaveformTimeSpan 0 8 symPredSol1 symPredSol2 = 8 := by
  have h0 : ∀ x ∈ symPartition.overlap, symPredSol1 0 x = symPredSol2 0 x :=
    fun _ hx ↦ predictiveSol_eq_at_start_on_overlap symPredSol1_isPredictiveSol1
      symPredSol2_isPredictiveSol2 hx
  have hle : symPartition.literalMaxWaveformTimeSpan 0 8 symPredSol1 symPredSol2 ≤ 8 :=
    symPartition.literalMaxWaveformTimeSpan_le_pred (by norm_num) h0
  have hmem0 : (0 : ℝ) ∈ symPartition.overlap := by
    rw [symPartition.overlap_eq_Icc]
    exact ⟨by norm_num, by norm_num⟩
  have h8_mem : (8 : ℝ) ∈ pointAgreementSpans 0 8 symPredSol1 symPredSol2 0 :=
    mem_pointAgreementSpans_iff.mpr ⟨⟨by norm_num, le_rfl⟩, fun t _ ↦ symPredSol_eq_at_zero t⟩
  have hge : 8 ≤ symPartition.literalMaxWaveformTimeSpan 0 8 symPredSol1 symPredSol2 :=
    (le_maxPointTimeSpan h8_mem).trans
      (symPartition.maxPointTimeSpan_le_literalMaxWaveformTimeSpan (by norm_num) h0 hmem0)
  exact le_antisymm hle hge

private lemma symPartition_three_le_uniformOverlapTimeSpan :
    3 ≤ symPartition.uniformOverlapTimeSpan 0 8 symPredSol1 symPredSol2 := by
  refine symPartition.le_uniformOverlapTimeSpan_of_eq (by norm_num) (by norm_num)
    fun x hx t ht ↦ ?_
  rw [symPartition.overlap_eq_Icc] at hx
  have hx1 : -1 ≤ x := hx.1
  have hx2 : x ≤ 1 := hx.2
  have ht2 : t ≤ 3 := by linarith [ht.2]
  have h1 : symPredSol1 t x = 0 := by
    simp only [symPredSol1, neumannReflect_apply, rightCausalWave_apply]
    rw [posCube_of_nonpos (by linarith), posCube_of_nonpos (by linarith), add_zero]
  have h2 : symPredSol2 t x = 0 := by
    simp only [symPredSol2, neumannReflect_apply, leftCausalWave_apply]
    rw [posCube_of_nonpos (by linarith), posCube_of_nonpos (by linarith), add_zero]
  rw [h1, h2]

private lemma sym_disagreement_at_six (ht6_mem : (6 : ℝ) ∈ Icc (0 : ℝ) (0 + 8)) :
    symPredSol1 6 symPartition.outputBoundary1 ≠ symTrueSol 6 symPartition.outputBoundary1 ∧
      symPredSol2 6 symPartition.outputBoundary2 ≠ symTrueSol 6 symPartition.outputBoundary2 ∧
      symPartition.boundaryOutputWaveform1 (Icc 0 (0 + 8)) symPredSol1 ⟨6, ht6_mem⟩ ≠
        spaceDerivWithin symPartition.domain symTrueSol 6 symPartition.X₂A ∧
      symPartition.boundaryOutputWaveform2 (Icc 0 (0 + 8)) symPredSol2 ⟨6, ht6_mem⟩ ≠
        spaceDerivWithin symPartition.domain symTrueSol 6 symPartition.X₁B := by
  have hval1 : symPredSol1 6 symPartition.outputBoundary1 = 27 := by
    change neumannReflect 1 (rightCausalWave 1 (-4) posCube) 6 (-1) = 27
    simp only [neumannReflect_apply, rightCausalWave_apply]
    have h3 : posCube (1 * 6 - (-1 - -4)) = 27 := by
      rw [show (1 : ℝ) * 6 - (-1 - -4) = 3 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    have hm1 : posCube (1 * 6 - (2 * 1 - -1 - -4)) = 0 := by
      rw [show (1 : ℝ) * 6 - (2 * 1 - -1 - -4) = -1 by ring, posCube_of_nonpos (by norm_num)]
    linarith
  have htrue1 : symTrueSol 6 symPartition.outputBoundary1 = 28 := by
    change rightCausalWave 1 (-4) posCube 6 (-1) + leftCausalWave 1 4 posCube 6 (-1) = 28
    simp only [rightCausalWave_apply, leftCausalWave_apply]
    have h3 : posCube (1 * 6 - (-1 - -4)) = 27 := by
      rw [show (1 : ℝ) * 6 - (-1 - -4) = 3 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    have h1 : posCube (1 * 6 - (4 - -1)) = 1 := by
      rw [show (1 : ℝ) * 6 - (4 - -1) = 1 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    linarith
  have hval2 : symPredSol2 6 symPartition.outputBoundary2 = 27 := by
    change neumannReflect (-1) (leftCausalWave 1 4 posCube) 6 1 = 27
    simp only [neumannReflect_apply, leftCausalWave_apply]
    have h3 : posCube (1 * 6 - (4 - 1)) = 27 := by
      rw [show (1 : ℝ) * 6 - (4 - 1) = 3 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    have hm1 : posCube (1 * 6 - (4 - (2 * -1 - 1))) = 0 := by
      rw [show (1 : ℝ) * 6 - (4 - (2 * -1 - 1)) = -1 by ring, posCube_of_nonpos (by norm_num)]
    linarith
  have htrue2 : symTrueSol 6 symPartition.outputBoundary2 = 28 := by
    change rightCausalWave 1 (-4) posCube 6 1 + leftCausalWave 1 4 posCube 6 1 = 28
    simp only [rightCausalWave_apply, leftCausalWave_apply]
    have h1 : posCube (1 * 6 - (1 - -4)) = 1 := by
      rw [show (1 : ℝ) * 6 - (1 - -4) = 1 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    have h3 : posCube (1 * 6 - (4 - 1)) = 27 := by
      rw [show (1 : ℝ) * 6 - (4 - 1) = 3 by ring, posCube_of_nonneg (by norm_num)]
      norm_num
    linarith
  have hUΩ : UniqueDiffOn ℝ symPartition.domain := uniqueDiffOn_Icc symPartition.lt_dom
  have hUΩ₁ : UniqueDiffOn ℝ symPartition.subdomain1 := uniqueDiffOn_Icc symPartition.lt_sub1
  have hUΩ₂ : UniqueDiffOn ℝ symPartition.subdomain2 := uniqueDiffOn_Icc symPartition.lt_sub2
  have ht6 : (6 : ℝ) ∈ Icc (0 : ℝ) 8 := ⟨by norm_num, by norm_num⟩
  have hflux1 :
      symPartition.boundaryOutputWaveform1 (Icc 0 (0 + 8)) symPredSol1 ⟨6, ht6_mem⟩ = -27 := by
    rw [symPartition.boundaryOutputWaveform1_apply]
    have hnr := spaceDerivWithin_neumannReflect (x₀ := 1) (I := Icc (0 : ℝ) 8)
      (Ω := symPartition.subdomain1) (Ω' := univ)
      (contDiff_rightCausalWave 1 (-4) contDiff_posCube).contDiffOn
      hUΩ₁ uniqueDiffOn_univ (subset_univ _) (mapsTo_univ _ _) ht6
      (⟨by norm_num, by norm_num⟩ : symPartition.X₂A ∈ symPartition.subdomain1)
    rw [hnr, spaceDerivWithin_rightCausalWave differentiable_posCube uniqueDiffOn_univ 6
      (mem_univ _),
      spaceDerivWithin_rightCausalWave differentiable_posCube uniqueDiffOn_univ 6 (mem_univ _)]
    change -deriv posCube (1 * 6 - (-1 - -4)) - -deriv posCube (1 * 6 - (2 * 1 - -1 - -4)) = -27
    rw [show (1 : ℝ) * 6 - (-1 - -4) = 3 by ring,
      show (1 : ℝ) * 6 - (2 * 1 - -1 - -4) = -1 by ring,
      deriv_posCube 3, deriv_posCube (-1), max_eq_left (by norm_num : (0 : ℝ) ≤ 3),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    norm_num
  have htrue_flux1 :
      spaceDerivWithin symPartition.domain symTrueSol 6 symPartition.X₂A = -24 := by
    have hx : symPartition.X₂A ∈ symPartition.domain := ⟨by norm_num, by norm_num⟩
    change spaceDerivWithin symPartition.domain
      (rightCausalWave 1 (-4) posCube + leftCausalWave 1 4 posCube) 6 symPartition.X₂A = -24
    rw [spaceDerivWithin_add (contDiff_rightCausalWave 1 (-4) contDiff_posCube).contDiffOn
      (contDiff_leftCausalWave 1 4 contDiff_posCube).contDiffOn hUΩ ht6 hx,
      spaceDerivWithin_rightCausalWave differentiable_posCube hUΩ 6 hx,
      spaceDerivWithin_leftCausalWave differentiable_posCube hUΩ 6 hx]
    change -deriv posCube (1 * 6 - (-1 - -4)) + deriv posCube (1 * 6 - (4 - -1)) = -24
    rw [show (1 : ℝ) * 6 - (-1 - -4) = 3 by ring,
      show (1 : ℝ) * 6 - (4 - -1) = 1 by ring,
      deriv_posCube 3, deriv_posCube 1,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 3), max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hflux2 :
      symPartition.boundaryOutputWaveform2 (Icc 0 (0 + 8)) symPredSol2 ⟨6, ht6_mem⟩ = 27 := by
    rw [symPartition.boundaryOutputWaveform2_apply]
    have hnr := spaceDerivWithin_neumannReflect (x₀ := -1) (I := Icc (0 : ℝ) 8)
      (Ω := symPartition.subdomain2) (Ω' := univ)
      (contDiff_leftCausalWave 1 4 contDiff_posCube).contDiffOn
      hUΩ₂ uniqueDiffOn_univ (subset_univ _) (mapsTo_univ _ _) ht6
      (⟨by norm_num, by norm_num⟩ : symPartition.X₁B ∈ symPartition.subdomain2)
    rw [hnr, spaceDerivWithin_leftCausalWave differentiable_posCube uniqueDiffOn_univ 6
      (mem_univ _),
      spaceDerivWithin_leftCausalWave differentiable_posCube uniqueDiffOn_univ 6 (mem_univ _)]
    change deriv posCube (1 * 6 - (4 - 1)) - deriv posCube (1 * 6 - (4 - (2 * -1 - 1))) = 27
    rw [show (1 : ℝ) * 6 - (4 - 1) = 3 by ring,
      show (1 : ℝ) * 6 - (4 - (2 * -1 - 1)) = -1 by ring,
      deriv_posCube 3, deriv_posCube (-1), max_eq_left (by norm_num : (0 : ℝ) ≤ 3),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    norm_num
  have htrue_flux2 :
      spaceDerivWithin symPartition.domain symTrueSol 6 symPartition.X₁B = 24 := by
    have hx : symPartition.X₁B ∈ symPartition.domain := ⟨by norm_num, by norm_num⟩
    change spaceDerivWithin symPartition.domain
      (rightCausalWave 1 (-4) posCube + leftCausalWave 1 4 posCube) 6 symPartition.X₁B = 24
    rw [spaceDerivWithin_add (contDiff_rightCausalWave 1 (-4) contDiff_posCube).contDiffOn
      (contDiff_leftCausalWave 1 4 contDiff_posCube).contDiffOn hUΩ ht6 hx,
      spaceDerivWithin_rightCausalWave differentiable_posCube hUΩ 6 hx,
      spaceDerivWithin_leftCausalWave differentiable_posCube hUΩ 6 hx]
    change -deriv posCube (1 * 6 - (1 - -4)) + deriv posCube (1 * 6 - (4 - 1)) = 24
    rw [show (1 : ℝ) * 6 - (1 - -4) = 1 by ring,
      show (1 : ℝ) * 6 - (4 - 1) = 3 by ring,
      deriv_posCube 1, deriv_posCube 3,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit closed-form $C^2$ wave counterexample on $[-4, 1] \cup [-1, 4]$ with wave velocity
$a = 1$, prediction horizon $\Delta \hat T_{\mathrm{predict}} = 8$, and nonzero smooth boundary
forcing `posCube` simultaneously refuting both the unguarded inequality
$\Delta T_{\max} < \Delta \tau / 2$ (for both `literalMaxWaveformTimeSpan` and
`uniformOverlapTimeSpan`) and unguarded output-waveform exactness when $\Delta T_{\max}$ is not
capped by the characteristic transit bound $\Delta \tau$. -/
theorem predict_and_velocity_literal_counterexample :
    ∃ (P : OverlapPartition2) (a ΔT_pred : ℝ) (f_A f_B : ℝ → ℝ) (u pHat₁ pHat₂ : ℝ → ℝ → ℝ),
      0 < a ∧ 0 < ΔT_pred ∧
      ContDiff ℝ 2 f_A ∧ ContDiff ℝ 2 f_B ∧
      (∃ t ∈ Icc 0 ΔT_pred, f_A t ≠ 0) ∧ (∃ t ∈ Icc 0 ΔT_pred, f_B t ≠ 0) ∧
      IsTrueSolutionOn a P.X₁A P.X₂B (Icc 0 ΔT_pred) f_A f_B u ∧
      IsPredictiveSol1 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_A u pHat₁ ∧
      IsPredictiveSol2 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_B u pHat₂ ∧
      P.minTransitTime a < P.literalMaxWaveformTimeSpan 0 ΔT_pred pHat₁ pHat₂ ∧
      P.minTransitTime a < P.uniformOverlapTimeSpan 0 ΔT_pred pHat₁ pHat₂ ∧
      ¬ (P.literalMaxWaveformTimeSpan 0 ΔT_pred pHat₁ pHat₂ < P.minTransitTime a / 2) ∧
      ¬ (P.uniformOverlapTimeSpan 0 ΔT_pred pHat₁ pHat₂ < P.minTransitTime a / 2) ∧
      ∃ t ∈ Icc 0 (P.literalMaxWaveformTimeSpan 0 ΔT_pred pHat₁ pHat₂),
        ∃ ht : t ∈ Icc 0 (0 + ΔT_pred),
          pHat₁ t P.outputBoundary1 ≠ u t P.outputBoundary1 ∧
          pHat₂ t P.outputBoundary2 ≠ u t P.outputBoundary2 ∧
          P.boundaryOutputWaveform1 (Icc 0 (0 + ΔT_pred)) pHat₁ ⟨t, ht⟩ ≠
            spaceDerivWithin P.domain u t P.X₂A ∧
          P.boundaryOutputWaveform2 (Icc 0 (0 + ΔT_pred)) pHat₂ ⟨t, ht⟩ ≠
            spaceDerivWithin P.domain u t P.X₁B := by
  have ht6_mem : (6 : ℝ) ∈ Icc (0 : ℝ) (0 + 8) := ⟨by norm_num, by norm_num⟩
  refine ⟨symPartition, 1, 8, posCube, posCube, symTrueSol, symPredSol1, symPredSol2,
    by norm_num, by norm_num, contDiff_posCube, contDiff_posCube,
    ⟨1, ⟨by norm_num, by norm_num⟩, (posCube_pos_of_pos zero_lt_one).ne'⟩,
    ⟨1, ⟨by norm_num, by norm_num⟩, (posCube_pos_of_pos zero_lt_one).ne'⟩,
    symTrueSol_isTrueSolutionOn, symPredSol1_isPredictiveSol1, symPredSol2_isPredictiveSol2,
    ?_, ?_, ?_, ?_, 6, ?_, ht6_mem, sym_disagreement_at_six ht6_mem⟩
  · rw [symPartition_literalMaxWaveformTimeSpan]
    change (1 - -1) / 1 < (8 : ℝ)
    norm_num
  · have h3 := symPartition_three_le_uniformOverlapTimeSpan
    have hτ : symPartition.minTransitTime 1 = 2 := by
      change (1 - -1) / 1 = (2 : ℝ)
      norm_num
    linarith
  · rw [symPartition_literalMaxWaveformTimeSpan]
    change ¬ ((8 : ℝ) < ((1 - -1) / 1) / 2)
    norm_num
  · have h3 := symPartition_three_le_uniformOverlapTimeSpan
    have hτ : symPartition.minTransitTime 1 / 2 = 1 := by
      change ((1 - -1) / 1) / 2 = (1 : ℝ)
      norm_num
    linarith
  · rw [symPartition_literalMaxWaveformTimeSpan]
    exact ⟨by norm_num, by norm_num⟩

/-- Counterexample showing that neither `literalMaxWaveformTimeSpan` nor `uniformOverlapTimeSpan`
satisfies the strict upper bound `< P.minTransitTime a / 2` unconditionally, even for nonzero
$C^2$ solutions with nonzero boundary forcing. -/
theorem velocity_theorem_literal_counterexample :
    ∃ (P : OverlapPartition2) (a ΔT_pred : ℝ) (f_A f_B : ℝ → ℝ) (u pHat₁ pHat₂ : ℝ → ℝ → ℝ),
      0 < a ∧ 0 < ΔT_pred ∧
      (∃ t ∈ Icc 0 ΔT_pred, f_A t ≠ 0) ∧ (∃ t ∈ Icc 0 ΔT_pred, f_B t ≠ 0) ∧
      IsTrueSolutionOn a P.X₁A P.X₂B (Icc 0 ΔT_pred) f_A f_B u ∧
      IsPredictiveSol1 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_A u pHat₁ ∧
      IsPredictiveSol2 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_B u pHat₂ ∧
      ¬ (P.literalMaxWaveformTimeSpan 0 ΔT_pred pHat₁ pHat₂ < P.minTransitTime a / 2) ∧
      ¬ (P.uniformOverlapTimeSpan 0 ΔT_pred pHat₁ pHat₂ < P.minTransitTime a / 2) := by
  obtain ⟨P, a, ΔT_pred, f_A, f_B, u, pHat₁, pHat₂, ha, hΔT, _, _, hfA, hfB, hu, hp₁, hp₂,
    _, _, hnot1, hnot2, _⟩ := predict_and_velocity_literal_counterexample
  exact ⟨P, a, ΔT_pred, f_A, f_B, u, pHat₁, pHat₂, ha, hΔT, hfA, hfB, hu, hp₁, hp₂, hnot1, hnot2⟩

/-- Counterexample showing that without capping `literalMaxWaveformTimeSpan` by the characteristic
transit time `P.minTransitTime a`, predictive output values and predictive output spatial-flux
waveforms can disagree with the true solution at times in `[0, literalMaxWaveformTimeSpan]`. -/
theorem predict_theorem_literal_counterexample :
    ∃ (P : OverlapPartition2) (a ΔT_pred : ℝ) (f_A f_B : ℝ → ℝ) (u pHat₁ pHat₂ : ℝ → ℝ → ℝ)
        (t : ℝ),
      0 < a ∧ 0 < ΔT_pred ∧
      IsTrueSolutionOn a P.X₁A P.X₂B (Icc 0 ΔT_pred) f_A f_B u ∧
      IsPredictiveSol1 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_A u pHat₁ ∧
      IsPredictiveSol2 P a 0 ΔT_pred (Icc 0 ΔT_pred) f_B u pHat₂ ∧
      t ∈ Icc 0 (P.literalMaxWaveformTimeSpan 0 ΔT_pred pHat₁ pHat₂) ∧
      ∃ ht : t ∈ Icc 0 (0 + ΔT_pred),
        pHat₁ t P.outputBoundary1 ≠ u t P.outputBoundary1 ∧
        pHat₂ t P.outputBoundary2 ≠ u t P.outputBoundary2 ∧
        P.boundaryOutputWaveform1 (Icc 0 (0 + ΔT_pred)) pHat₁ ⟨t, ht⟩ ≠
          spaceDerivWithin P.domain u t P.X₂A ∧
        P.boundaryOutputWaveform2 (Icc 0 (0 + ΔT_pred)) pHat₂ ⟨t, ht⟩ ≠
          spaceDerivWithin P.domain u t P.X₁B := by
  obtain ⟨P, a, ΔT_pred, f_A, f_B, u, pHat₁, pHat₂, ha, hΔT, _, _, _, _, hu, hp₁, hp₂,
    _, _, _, _, t, ht, htle, hdis⟩ := predict_and_velocity_literal_counterexample
  exact ⟨P, a, ΔT_pred, f_A, f_B, u, pHat₁, pHat₂, t, ha, hΔT, hu, hp₁, hp₂, ht, htle, hdis⟩

/-- Non-vacuity witness for `predict_theorem_repaired` on $[-2, 1] \cup [-1, 4]$ with $a = 1$ and
$\Delta T = \Delta \tau = 2$, exhibiting a classical wave IBVP whose output-boundary value and
output-boundary spatial-flux waveform are strictly nonzero and match the true solution. -/
theorem predict_theorem_repaired_nonzero_flux_witness :
    ∃ (P : OverlapPartition2) (f_A f_B : ℝ → ℝ) (u pHat₁ pHat₂ : ℝ → ℝ → ℝ),
      IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) f_A f_B u ∧
      IsPredictiveSol1 P 1 0 2 (Icc 0 2) f_A u pHat₁ ∧
      IsPredictiveSol2 P 1 0 2 (Icc 0 2) f_B u pHat₂ ∧
      2 ≤ P.minTransitTime 1 ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) (0 + 2)),
        pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
          P.boundaryOutputWaveform1 (Icc 0 (0 + 2)) pHat₁ ⟨t, ht⟩ =
            spaceDerivWithin P.domain u t P.X₂A) ∧
      ∃ ht2 : (2 : ℝ) ∈ Icc (0 : ℝ) (0 + 2),
        P.boundaryOutputWaveform1 (Icc 0 (0 + 2)) pHat₁ ⟨2, ht2⟩ ≠ 0 := by
  let P : OverlapPartition2 :=
    { X₁A := -2, X₂A := -1, X₁B := 1, X₂B := 4
      lt_left := by norm_num
      lt_overlap := by norm_num
      lt_right := by norm_num }
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 (-2) posCube
  let pHat₁ : ℝ → ℝ → ℝ := neumannReflect 1 (rightCausalWave 1 (-2) posCube)
  let pHat₂ : ℝ → ℝ → ℝ := 0
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hΩ : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hIeq : Icc (0 : ℝ) (0 + 2) = Icc 0 2 := by rw [zero_add]
  have hu : IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) posCube 0 u := by
    rw [isTrueSolutionOn_iff]
    refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hI hΩ,
      fun x hx ↦ rightCausalWave_zero_time posCube_zero_of_nonpos 1 hx.1,
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time posCube_zero_of_nonpos
        differentiable_posCube hI h0 hx.1,
      fun t _ ↦ by
        change rightCausalWave 1 (-2) posCube t (-2) = posCube t
        rw [rightCausalWave_self, one_mul],
      fun t ht ↦ rightCausalWave_eq_zero_of_le posCube_zero_of_nonpos (by linarith [ht.2])⟩
  have hp₁ : IsPredictiveSol1 P 1 0 2 (Icc 0 2) posCube u pHat₁ := by
    rw [isPredictiveSol1_iff, hIeq]
    refine ⟨isWave1DSolOn_neumannReflect_rightCausalWave P.lt_sub1 contDiff_posCube hI,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rw [(isTrueSolutionOn_iff.mp hu).2.1 x (P.subdomain1_subset_domain hx)]
      exact neumannReflect_rightCausalWave_zero_time posCube_zero_of_nonpos hx
    · rw [(isTrueSolutionOn_iff.mp hu).2.2.1 x (P.subdomain1_subset_domain hx)]
      exact timeDerivWithin_neumannReflect_rightCausalWave_zero_time posCube_zero_of_nonpos
        differentiable_posCube hI h0 hx
    · have hbc := neumannReflect_rightCausalWave_left_of_le (a := 1) (X_A := -2) (X_B := 1)
        (t := t) posCube_zero_of_nonpos (by linarith [ht.2])
      simpa [pHat₁, P] using hbc
    · exact spaceDerivWithin_neumannReflect_rightCausalWave_right P.lt_sub1 contDiff_posCube t
  have hp₂ : IsPredictiveSol2 P 1 0 2 (Icc 0 2) 0 u pHat₂ := by
    rw [isPredictiveSol2_iff, hIeq]
    refine ⟨IsWave1DSolOn.zero 1 (Icc 0 2) P.subdomain2,
      fun x hx ↦ ((isTrueSolutionOn_iff.mp hu).2.1 x (P.subdomain2_subset_domain hx)).symm,
      fun x hx ↦ ?_, fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
    · rw [(isTrueSolutionOn_iff.mp hu).2.2.1 x (P.subdomain2_subset_domain hx),
        timeDerivWithin_zero]
    · exact spaceDerivWithin_zero _ _ _
  have hτ : 2 ≤ P.minTransitTime 1 := by
    change (2 : ℝ) ≤ (1 - -1) / 1
    norm_num
  have hsubI : Icc (0 : ℝ) (0 + 2) ⊆ Icc 0 2 := by rw [hIeq]
  have hexact : ∀ t (ht : t ∈ Icc (0 : ℝ) (0 + 2)),
      pHat₁ t P.outputBoundary1 = u t P.outputBoundary1 ∧
        P.boundaryOutputWaveform1 (Icc 0 (0 + 2)) pHat₁ ⟨t, ht⟩ =
          spaceDerivWithin P.domain u t P.X₂A := by
    intro t ht
    have hrep := predict_theorem_repaired_of_isTrueSolutionOn (P := P) (a := 1) (T_start := 0)
      (ΔT := 2) (ΔT_pred := 2) zero_lt_one (by norm_num) le_rfl hτ hI hsubI hu hp₁ hp₂ ht
    exact ⟨hrep.1, hrep.2.2.1⟩
  have ht2 : (2 : ℝ) ∈ Icc (0 : ℝ) (0 + 2) := ⟨by norm_num, by norm_num⟩
  have hnz : P.boundaryOutputWaveform1 (Icc 0 (0 + 2)) pHat₁ ⟨2, ht2⟩ ≠ 0 := by
    rw [(hexact 2 ht2).2]
    have hx : P.X₂A ∈ P.domain := ⟨by norm_num, by norm_num⟩
    rw [spaceDerivWithin_rightCausalWave differentiable_posCube hΩ 2 hx]
    change -deriv posCube (1 * 2 - (-1 - -2)) ≠ 0
    rw [show (1 : ℝ) * 2 - (-1 - -2) = 1 by ring, deriv_posCube 1,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  exact ⟨P, posCube, 0, u, pHat₁, pHat₂, hu, hp₁, hp₂, hτ, hexact, ht2, hnz⟩

end Papers.arxiv_2203_10477
