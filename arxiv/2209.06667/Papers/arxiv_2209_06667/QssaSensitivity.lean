module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.ZeroAndLargeL
public import Papers.arxiv_2209_06667.LargeVQssa

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Algebraic and Zero-Order QSSA Sensitivity Analysis with Respect to `κ`

This module formalizes under standard Lean axioms the algebraic and zero-order QSSA sensitivity
analysis with respect to the dimensionless transacylation parameter `κ` in Section 6 of Elias,
Fellner, Hofer, Oberer, Schreiber, and Zechner (`arXiv:2209.06667v1`, lines 1682–1736): implicit
`κ`-differentiation of `qssaRoot`, global well-posedness of the zero-order QSSA `κ`-sensitivity ODE
system, sharp bounds and trajectory counterexamples for `m₁'(s̃)`, genuine `κ`-differentiability of
`zeroOrderQssaSol*`, strict global sign laws (`d s̃ / d κ > 0`, `d p̃ / d κ < 0`), and asymptotic
decay to `0` as `t → ∞`.

## Main declarations

- `Papers.arxiv_2209_06667.qssaMu`, `Papers.arxiv_2209_06667.hasDerivWithinAt_qssaRoot_kappa`,
  `Papers.arxiv_2209_06667.hasDerivAt_qssaRoot_kappa`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_qssaRoot_comp_kappa`,
  `Papers.arxiv_2209_06667.hasDerivAt_qssaRoot_comp_kappa`: positive derivative bracket `μ(q̃)`
  and partial and coupled `κ`-derivatives of `qssaRoot`.
- `Papers.arxiv_2209_06667.abs_m1_sub_le`, `Papers.arxiv_2209_06667.m1_sub_m1Deriv_bound`:
  Lipschitz and quadratic Taylor remainder bounds for `m1` on `[0, ∞)`.
- `Papers.arxiv_2209_06667.IsQssaKappaSensitivitySolution`,
  `Papers.arxiv_2209_06667.qssa_sensitivity_conservation`,
  `Papers.arxiv_2209_06667.qssa_sensitivity_coeff_bounds`,
  `Papers.arxiv_2209_06667.errata_qssa_sensitivity_m1Deriv_bounds`,
  `Papers.arxiv_2209_06667.existsUnique_qssaKappaSensitivitySolution`,
  `Papers.arxiv_2209_06667.qssaSensS`, `Papers.arxiv_2209_06667.qssaSensP`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_qssaSensS_zero`,
  `Papers.arxiv_2209_06667.qssaSensS_pos_and_qssaSensP_neg`,
  `Papers.arxiv_2209_06667.tendsto_qssaSens_zero`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_zeroOrderQssaSol_kappa`,
  `Papers.arxiv_2209_06667.hasDerivAt_zeroOrderQssaSol_kappa`: zero-order QSSA `κ`-sensitivity
  ODE system, conservation law, coefficient bounds, sharp `m₁'` interval and counterexamples, global
  well-posedness, strict sign laws on `(0, ∞)`, asymptotic decay to `0`, and genuine
  `κ`-differentiability of `zeroOrderQssaSolS`, `zeroOrderQssaSolP`, and `zeroOrderQssaSolF`.

## Source correspondence

- `ArXiv.tex`, Section 6 (`\eqref{eq:06}`, lines 1699–1736):
  `qssaMu`, `hasDerivWithinAt_qssaRoot_kappa`, `hasDerivAt_qssaRoot_kappa`,
  `hasDerivWithinAt_qssaRoot_comp_kappa`, `hasDerivAt_qssaRoot_comp_kappa`,
  `IsQssaKappaSensitivitySolution`, `qssa_sensitivity_conservation`,
  `qssa_sensitivity_coeff_bounds`,
  `errata_qssa_sensitivity_m1Deriv_bounds`, `existsUnique_qssaKappaSensitivitySolution`,
  `qssaSensS`, `qssaSensP`, `hasDerivWithinAt_qssaSensS_zero`, `qssaSensS_pos_and_qssaSensP_neg`,
  `tendsto_qssaSens_zero`, `hasDerivWithinAt_zeroOrderQssaSol_kappa`,
  `hasDerivAt_zeroOrderQssaSol_kappa`.

## Formalization Notes

In `arXiv:2209.06667v1`, Section 6 (line 1714), the underbrace on the QSSA substrate sensitivity
equation annotates `m₁'(s̃) ∈ [1 / (K + 1)², 1 / K²]` for `s̃ ∈ [0, 1]`, omitting the numerator
factor `K` from `m₁'(s) = K / (K + s)²`. The sharp interval on `[0, 1]` is `[K / (K + 1)², 1 / K]`.
Along the canonical QSSA solution `zeroOrderQssaSolS 2 1 1` (`K = 2`), `m₁'(s̃(t)) → 1 / 2 > 1 / 4`,
and at `t = 0` for `K = 1 / 2, V = 1, κ = 1`, `m₁'(1) = 2 / 9 < 4 / 9 = 1 / (K + 1)²`
(`errata_qssa_sensitivity_m1Deriv_bounds`).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Algebraic `κ`-Sensitivity of `qssaRoot` -/

/-- Positive derivative bracket `μ(q̃) = 1 / (1 + q̃) ^ 2 + 4 * κ * q̃` appearing in the
`κ`-sensitivity of the QSSA root `qssaRoot K V κ s`. -/
def qssaMu (κ qTilde : ℝ) : ℝ :=
  1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde

/-- Defining equality for `qssaMu`. -/
theorem qssaMu_def (κ qTilde : ℝ) :
    qssaMu κ qTilde = 1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde := rfl

@[simp, grind =]
theorem qssaMu_zero (κ : ℝ) : qssaMu κ 0 = 1 := by
  rw [qssaMu_def]; ring

/-- Strict positivity `0 < qssaMu κ qTilde` whenever `0 ≤ κ` and `0 ≤ qTilde`. -/
theorem qssaMu_pos {κ qTilde : ℝ} (hκ : 0 ≤ κ) (hq : 0 ≤ qTilde) : 0 < qssaMu κ qTilde := by
  rw [qssaMu_def]
  exact add_pos_of_pos_of_nonneg (div_pos zero_lt_one (sq_pos_of_pos (by linarith)))
    (mul_nonneg (mul_nonneg (by norm_num) hκ) hq)

/-- Global `(1 / K)`-Lipschitz bound for `m1 K` on `[0, ∞)`. -/
theorem abs_m1_sub_le {K s₁ s₀ : ℝ} (hK : 0 < K) (hs₁ : 0 ≤ s₁) (hs₀ : 0 ≤ s₀) :
    |m1 K s₁ - m1 K s₀| ≤ (1 / K) * |s₁ - s₀| := by
  have h1 : 0 < K + s₁ := by linarith
  have h0 : 0 < K + s₀ := by linarith
  have hid : m1 K s₁ - m1 K s₀ = K * (s₁ - s₀) / ((K + s₁) * (K + s₀)) := by
    rw [m1_def, m1_def]; field_simp [h1.ne', h0.ne']; ring
  have hden : K ^ 2 ≤ (K + s₁) * (K + s₀) := by rw [sq]; nlinarith
  calc |m1 K s₁ - m1 K s₀|
    _ = K * |s₁ - s₀| / ((K + s₁) * (K + s₀)) := by
        rw [hid, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos h1 h0)]
    _ ≤ K * |s₁ - s₀| / K ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK) hden
    _ = (1 / K) * |s₁ - s₀| := by field_simp [hK.ne']

private lemma dgLoss_sub_eq {κ₁ κ₂ q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    dgLoss κ₁ q₁ - dgLoss κ₂ q₂ =
      (q₁ - q₂) * qpiBracket κ₁ q₂ (q₁ - q₂) + 2 * (κ₁ - κ₂) * q₂ ^ 2 := by
  rw [dgLoss_def, dgLoss_def, m2_def, m2_def, qpiBracket_def]
  field_simp [(by linarith : 1 + q₁ ≠ 0), (by linarith : 1 + q₂ ≠ 0)]; ring

private lemma qssaRoot_antitone_kappa {K V κ₁ κ₂ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ : κ₁ ≤ κ₂)
    (hs : 0 ≤ s) (hadm₁ : 0 < κ₁ ∨ m1 K s < V) (hadm₂ : 0 < κ₂ ∨ m1 K s < V) :
    qssaRoot K V κ₂ s ≤ qssaRoot K V κ₁ s := by
  by_contra hlt; push Not at hlt
  have h1 := qssaRoot_spec hK hV hκ₁ hs hadm₁
  have h2 := qssaRoot_spec hK hV hκ₂ hs hadm₂
  have hdg := strictMonoOn_dgLoss hκ₁ (qssaRoot_nonneg _ _ _ _) (qssaRoot_nonneg _ _ _ _) hlt
  rw [dgLoss_def] at h1 h2
  have hdg' : m2 (qssaRoot K V κ₁ s) + 2 * κ₁ * (qssaRoot K V κ₁ s) ^ 2 <
      m2 (qssaRoot K V κ₂ s) + 2 * κ₁ * (qssaRoot K V κ₂ s) ^ 2 := by
    simpa only [dgLoss_def] using hdg
  have hV_lt := mul_lt_mul_of_pos_left hdg' hV
  have hsq : 0 ≤ V * (2 * (κ₂ - κ₁) * (qssaRoot K V κ₂ s) ^ 2) := by
    have : 0 ≤ κ₂ - κ₁ := sub_nonneg.mpr hκ; positivity
  linarith

private lemma qssaRoot_sub_diff_bound {K V κ₁ κ₂ s₁ s₂ qMax : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hadm₁ : 0 < κ₁ ∨ m1 K s₁ < V) (hadm₂ : 0 < κ₂ ∨ m1 K s₂ < V)
    (hq₁_le : qssaRoot K V κ₁ s₁ ≤ qMax) (hq₂_le : qssaRoot K V κ₂ s₂ ≤ qMax) :
    let q₁ := qssaRoot K V κ₁ s₁; let q₂ := qssaRoot K V κ₂ s₂;
    V * (q₁ - q₂) * qpiBracket κ₁ q₂ (q₁ - q₂) =
      (m1 K s₁ - m1 K s₂) - 2 * V * (κ₁ - κ₂) * q₂ ^ 2 ∧
    |q₁ - q₂| ≤ ((1 + qMax) ^ 2 / (K * V)) * |s₁ - s₂| +
      2 * (1 + qMax) ^ 2 * qMax ^ 2 * |κ₁ - κ₂| := by
  intro q₁ q₂
  have hq₁ := qssaRoot_nonneg K V κ₁ s₁; have hq₂ := qssaRoot_nonneg K V κ₂ s₂
  have hqMax : 0 ≤ qMax := hq₁.trans hq₁_le
  have hspec₁ := qssaRoot_spec hK hV hκ₁ hs₁ hadm₁
  have hspec₂ := qssaRoot_spec hK hV hκ₂ hs₂ hadm₂
  have hid : V * (q₁ - q₂) * qpiBracket κ₁ q₂ (q₁ - q₂) =
      (m1 K s₁ - m1 K s₂) - 2 * V * (κ₁ - κ₂) * q₂ ^ 2 := by
    have hmul : V * (dgLoss κ₁ q₁ - dgLoss κ₂ q₂) = m1 K s₁ - m1 K s₂ := by linarith
    linear_combination hmul - V * dgLoss_sub_eq hq₁ hq₂
  refine ⟨hid, ?_⟩
  have hbr_lb : 1 / (1 + qMax) ^ 2 ≤ qpiBracket κ₁ q₂ (q₁ - q₂) := by
    rw [qpiBracket_def, show 1 + q₂ + (q₁ - q₂) = 1 + q₁ by ring,
      show 2 * q₂ + (q₁ - q₂) = q₁ + q₂ by ring]
    have hinv : 1 / (1 + qMax) ^ 2 ≤ 1 / ((1 + q₂) * (1 + q₁)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith)) (by nlinarith)
    linarith [show 0 ≤ 2 * κ₁ * (q₁ + q₂) by positivity]
  have hbr_pos : 0 < qpiBracket κ₁ q₂ (q₁ - q₂) := qpiBracket_pos hκ₁ hq₂ (by linarith)
  have hden_pos : 0 < V / (1 + qMax) ^ 2 := div_pos hV (sq_pos_of_pos (by positivity))
  have h1 : (V / (1 + qMax) ^ 2) * |q₁ - q₂| ≤ |V * (q₁ - q₂) * qpiBracket κ₁ q₂ (q₁ - q₂)| := by
    rw [abs_mul, abs_mul, abs_of_pos hV, abs_of_pos hbr_pos,
      show (V / (1 + qMax) ^ 2) * |q₁ - q₂| = V * (1 / (1 + qMax) ^ 2) * |q₁ - q₂| by ring,
      show V * |q₁ - q₂| * qpiBracket κ₁ q₂ (q₁ - q₂) =
        V * qpiBracket κ₁ q₂ (q₁ - q₂) * |q₁ - q₂| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_lb hV.le) (abs_nonneg _)
  have h2 : |(m1 K s₁ - m1 K s₂) - 2 * V * (κ₁ - κ₂) * q₂ ^ 2| ≤
      (1 / K) * |s₁ - s₂| + 2 * V * qMax ^ 2 * |κ₁ - κ₂| := by
    refine (abs_sub _ _).trans (add_le_add (abs_m1_sub_le hK hs₁ hs₂) ?_)
    rw [show 2 * V * (κ₁ - κ₂) * q₂ ^ 2 = (2 * V * q₂ ^ 2) * (κ₁ - κ₂) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      (abs_nonneg _)
  have hm : |q₁ - q₂| ≤ ((1 / K) * |s₁ - s₂| + 2 * V * qMax ^ 2 * |κ₁ - κ₂|) /
      (V / (1 + qMax) ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact h1.trans (hid ▸ h2))
  exact hm.trans_eq (by field_simp [hK.ne', hV.ne', (by positivity : 1 + qMax ≠ 0)])

/-- Coupled chain-rule `κ`-derivative within `[0, ∞)` for `κ' ↦ qssaRoot K V κ' (sFam κ')`. -/
theorem hasDerivWithinAt_qssaRoot_comp_kappa {K V κ : ℝ} {sFam : ℝ → ℝ} {S_κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hs_diff : HasDerivWithinAt sFam S_κ (Ici 0) κ)
    (hs_nn : ∀ᶠ κ' in 𝓝[Ici 0] κ, 0 ≤ sFam κ')
    (hadm : 0 < κ ∨ m1 K (sFam κ) < V) :
    let q₀ := qssaRoot K V κ (sFam κ);
    HasDerivWithinAt (fun κ' ↦ qssaRoot K V κ' (sFam κ'))
      ((1 / qssaMu κ q₀) * ((m1Deriv K (sFam κ) / V) * S_κ - 2 * q₀ ^ 2)) (Ici 0) κ := by
  intro q₀
  have hsκ : 0 ≤ sFam κ := hs_nn.self_of_nhdsWithin (mem_Ici.mpr hκ)
  have hq₀ : 0 ≤ q₀ := qssaRoot_nonneg K V κ (sFam κ)
  have hmu_pos : 0 < qssaMu κ q₀ := qssaMu_pos hκ hq₀
  have hcont_s : ContinuousWithinAt sFam (Ici 0) κ := hs_diff.continuousWithinAt
  have hev_data : ∃ qM ≥ 0, ∀ᶠ κ' in 𝓝[Ici 0] κ,
      0 ≤ sFam κ' ∧ (0 < κ' ∨ m1 K (sFam κ') < V) ∧ qssaRoot K V κ' (sFam κ') ≤ qM := by
    rcases hadm with hκ_pos | hm1_lt
    · have hs_le := (hcont_s.eventually (Iio_mem_nhds (lt_add_one (sFam κ)))).mono fun _ h ↦ h.le
      have hκ'_ev := eventually_nhdsWithin_of_eventually_nhds (s := Ici 0)
        (Filter.Eventually.mono (Ioi_mem_nhds (half_lt_self hκ_pos)) fun _ h ↦ h.le)
      refine ⟨qssaRoot K V (κ / 2) (sFam κ + 1), qssaRoot_nonneg _ _ _ _, ?_⟩
      filter_upwards [hs_nn, hs_le, hκ'_ev] with κ' hs'_nn hs'_le hκ'_ge
      have hκ'_pos : 0 < κ' := (half_pos hκ_pos).trans_le hκ'_ge
      exact ⟨hs'_nn, Or.inl hκ'_pos, ((strictMonoOn_qssaRoot hK hV hκ'_pos.le).monotoneOn
          ⟨hs'_nn, Or.inl hκ'_pos⟩ ⟨by linarith, Or.inl hκ'_pos⟩ hs'_le).trans
        (qssaRoot_antitone_kappa hK hV (half_pos hκ_pos).le hκ'_pos.le hκ'_ge (by linarith)
          (Or.inl (half_pos hκ_pos)) (Or.inl hκ'_pos))⟩
    · have hm1_ev := ((hasDerivAt_m1 (by linarith)).continuousAt.comp_continuousWithinAt
        hcont_s).eventually (Iio_mem_nhds (by linarith : m1 K (sFam κ) < (V + m1 K (sFam κ)) / 2))
      let M : ℝ := (V + m1 K (sFam κ)) / 2
      have hMV : M < V := by dsimp only [M]; linarith
      have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [m1_nonneg hK hsκ]
      refine ⟨M / (V - M), div_nonneg hM_nn (by linarith), ?_⟩
      filter_upwards [hs_nn, hm1_ev, self_mem_nhdsWithin] with κ' hs'_nn hm1' (hκ'_nn : 0 ≤ κ')
      have hm1'_V : m1 K (sFam κ') < V := hm1'.trans hMV
      have hspec := qssaRoot_spec hK hV hκ'_nn hs'_nn (Or.inr hm1'_V)
      have hq_nn := qssaRoot_nonneg K V κ' (sFam κ')
      have hsq_nn : 0 ≤ V * (2 * κ' * (qssaRoot K V κ' (sFam κ')) ^ 2) := by positivity
      rw [dgLoss_def] at hspec
      have hm2_le : m2 (qssaRoot K V κ' (sFam κ')) ≤ M / V := by
        rw [le_div_iff₀ hV]; dsimp only [M]; linarith [show m1 K (sFam κ') < _ from hm1']
      rw [m2_def, div_le_div_iff₀ (by linarith) hV] at hm2_le
      exact ⟨hs'_nn, Or.inr hm1'_V, (le_div_iff₀ (by linarith : 0 < V - M)).mpr (by nlinarith)⟩
  obtain ⟨qM, hqM_nn, hbound_ev⟩ := hev_data
  let qF : ℝ → ℝ := fun κ' ↦ qssaRoot K V κ' (sFam κ')
  have hq_cont : ContinuousWithinAt qF (Ici 0) κ := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    let Lq : ℝ := (1 + max qM q₀) ^ 2 / (K * V)
    let Cκ : ℝ := 2 * (1 + max qM q₀) ^ 2 * (max qM q₀) ^ 2
    have hLq_pos : 0 < Lq + 1 := by positivity
    have hCκ_pos : 0 < Cκ + 1 := by positivity
    filter_upwards [hbound_ev, hcont_s.eventually (Metric.ball_mem_nhds (sFam κ) (by positivity :
        0 < ε / (2 * (Lq + 1)))),
      continuousWithinAt_id.eventually (Metric.ball_mem_nhds κ (by positivity :
        0 < ε / (2 * (Cκ + 1)))),
      self_mem_nhdsWithin] with κ' ⟨hs'_nn, hadm', hq'_le⟩ hs'_d hκ'_d hκ'_nn
    have hbd := (qssaRoot_sub_diff_bound hK hV hκ'_nn hκ hs'_nn hsκ hadm' hadm
      (hq'_le.trans (le_max_left _ _)) (le_max_right _ _)).2
    rw [Real.dist_eq] at hs'_d hκ'_d ⊢
    change |κ' - κ| < ε / (2 * (Cκ + 1)) at hκ'_d
    calc |qF κ' - q₀|
      _ ≤ Lq * |sFam κ' - sFam κ| + Cκ * |κ' - κ| := hbd
      _ ≤ (Lq + 1) * |sFam κ' - sFam κ| + (Cκ + 1) * |κ' - κ| := by gcongr <;> linarith
      _ < (Lq + 1) * (ε / (2 * (Lq + 1))) + (Cκ + 1) * (ε / (2 * (Cκ + 1))) := by gcongr
      _ = ε := by field_simp [hLq_pos.ne', hCκ_pos.ne']; ring
  let denom : ℝ → ℝ := fun κ' ↦ V * qpiBracket κ' q₀ (qF κ' - q₀)
  let num : ℝ → ℝ := fun κ' ↦ (m1 K (sFam κ') - m1 K (sFam κ)) - 2 * V * (κ' - κ) * q₀ ^ 2
  have hden_cont : ContinuousWithinAt denom (Ici 0) κ := by
    have h1 : ContinuousWithinAt (fun κ' ↦ 2 * κ' * (2 * q₀ + (qF κ' - q₀))) (Ici 0) κ :=
      (continuousWithinAt_const.mul continuousWithinAt_id).mul
        (continuousWithinAt_const.add (hq_cont.sub continuousWithinAt_const))
    have h2 : ContinuousWithinAt (fun κ' ↦ 1 / ((1 + q₀) * (1 + q₀ + (qF κ' - q₀)))) (Ici 0) κ :=
      continuousWithinAt_const.div (continuousWithinAt_const.mul
        (continuousWithinAt_const.add (hq_cont.sub continuousWithinAt_const)))
        (by change (1 + q₀) * (1 + q₀ + (q₀ - q₀)) ≠ 0; rw [sub_self, add_zero]; positivity)
    exact ((continuousWithinAt_const (b := V)).mul (h1.add h2)).congr
      (fun κ' _ ↦ by change V * qpiBracket κ' q₀ (qF κ' - q₀) = _; rw [qpiBracket_def]; rfl)
      (by change V * qpiBracket κ q₀ (qF κ - q₀) = _; rw [qpiBracket_def]; rfl)
  have hden_lim : Tendsto denom (𝓝[Ici 0 \ {κ}] κ) (𝓝 (V * qssaMu κ q₀)) := by
    have h0 : denom κ = V * qssaMu κ q₀ := by
      dsimp only [denom, qF]; rw [sub_self, qpiBracket_zero, qssaMu_def]
    exact (hden_cont.tendsto.mono_left (nhdsWithin_mono κ sdiff_subset)).trans_eq (congrArg 𝓝 h0)
  have hnum_slope : Tendsto (fun κ' ↦ (κ' - κ)⁻¹ * num κ') (𝓝[Ici 0 \ {κ}] κ)
      (𝓝 (m1Deriv K (sFam κ) * S_κ - 2 * V * q₀ ^ 2)) := by
    have hm1_d := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hasDerivAt_m1_eq_m1Deriv (K := K) (by linarith)).comp_hasDerivWithinAt κ hs_diff)
    have h1 : Tendsto (fun κ' ↦ (κ' - κ)⁻¹ * (m1 K (sFam κ') - m1 K (sFam κ)))
        (𝓝[Ici 0 \ {κ}] κ) (𝓝 (m1Deriv K (sFam κ) * S_κ)) :=
      hm1_d.congr (fun _ ↦ by rw [slope_def_field, inv_mul_eq_div]; rfl)
    have h2 : Tendsto (fun κ' ↦ (κ' - κ)⁻¹ * (2 * V * (κ' - κ) * q₀ ^ 2))
        (𝓝[Ici 0 \ {κ}] κ) (𝓝 (2 * V * q₀ ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with κ' hκ'
      field_simp [sub_ne_zero.mpr hκ'.2]
    exact (h1.sub h2).congr (fun κ' ↦ by dsimp only [num]; ring)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev_slope : (fun κ' ↦ ((κ' - κ)⁻¹ * num κ') / denom κ') =ᶠ[𝓝[Ici 0 \ {κ}] κ]
      slope qF κ := by
    filter_upwards [hbound_ev.filter_mono (nhdsWithin_mono κ sdiff_subset), self_mem_nhdsWithin]
      with κ' ⟨hs'_nn, hadm', _⟩ (hκ' : κ' ∈ Ici 0 \ {κ})
    have hspec_eq := (qssaRoot_sub_diff_bound hK hV hκ'.1 hκ hs'_nn hsκ hadm' hadm
      (le_max_left _ _) (le_max_right _ _)).1
    have hqpi_ne : qpiBracket κ' q₀ (qF κ' - q₀) ≠ 0 := (qpiBracket_pos hκ'.1 hq₀
      (by dsimp only [qF]; linarith [qssaRoot_nonneg K V κ' (sFam κ')])).ne'
    rw [slope_def_field]
    change ((κ' - κ)⁻¹ * ((m1 K (sFam κ') - m1 K (sFam κ)) - 2 * V * (κ' - κ) * q₀ ^ 2)) /
        (V * qpiBracket κ' q₀ (qF κ' - q₀)) = (qF κ' - qF κ) / (κ' - κ)
    have hnum_eq : (m1 K (sFam κ') - m1 K (sFam κ)) - 2 * V * (κ' - κ) * q₀ ^ 2 =
        V * (qF κ' - q₀) * qpiBracket κ' q₀ (qF κ' - q₀) := by
      simpa only [qF, q₀] using hspec_eq.symm
    rw [hnum_eq]; field_simp [sub_ne_zero.mpr hκ'.2, hV.ne', hqpi_ne]; rfl
  have hlim_eq : (m1Deriv K (sFam κ) * S_κ - 2 * V * q₀ ^ 2) / (V * qssaMu κ q₀) =
      (1 / qssaMu κ q₀) * ((m1Deriv K (sFam κ) / V) * S_κ - 2 * q₀ ^ 2) := by
    field_simp [hV.ne', hmu_pos.ne']
  exact hlim_eq ▸ (hnum_slope.div hden_lim (mul_pos hV hmu_pos).ne').congr' hev_slope

/-- Two-sided coupled chain-rule `κ`-derivative for `κ' ↦ qssaRoot K V κ' (sFam κ')` at `0 < κ`. -/
theorem hasDerivAt_qssaRoot_comp_kappa {K V κ : ℝ} {sFam : ℝ → ℝ} {S_κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ)
    (hs_diff : HasDerivAt sFam S_κ κ)
    (hs_nn : ∀ᶠ κ' in 𝓝 κ, 0 ≤ sFam κ') :
    let q₀ := qssaRoot K V κ (sFam κ);
    HasDerivAt (fun κ' ↦ qssaRoot K V κ' (sFam κ'))
      ((1 / qssaMu κ q₀) * ((m1Deriv K (sFam κ) / V) * S_κ - 2 * q₀ ^ 2)) κ :=
  (hasDerivWithinAt_qssaRoot_comp_kappa hK hV hκ.le hs_diff.hasDerivWithinAt
    (hs_nn.filter_mono nhdsWithin_le_nhds) (Or.inl hκ)).hasDerivAt (Ici_mem_nhds hκ)

/-- Partial right-hand derivative within `[0, ∞)` of `κ' ↦ qssaRoot K V κ' s` at `κ ≥ 0`:
`(∂ q̃ / ∂ κ)(κ) = -2 * q̃(κ) ^ 2 / qssaMu κ (q̃(κ))`. -/
theorem hasDerivWithinAt_qssaRoot_kappa {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hadm : 0 < κ ∨ m1 K s < V) :
    HasDerivWithinAt (fun κ' ↦ qssaRoot K V κ' s)
      (-2 * (qssaRoot K V κ s) ^ 2 / qssaMu κ (qssaRoot K V κ s)) (Ici 0) κ := by
  have h := hasDerivWithinAt_qssaRoot_comp_kappa (sFam := fun _ ↦ s) (S_κ := 0)
    hK hV hκ (hasDerivWithinAt_const κ (Ici 0) s) (Eventually.of_forall fun _ ↦ hs) hadm
  exact h.congr_deriv (by ring)

/-- Two-sided partial `κ`-derivative of `κ' ↦ qssaRoot K V κ' s` at any `0 < κ`. -/
theorem hasDerivAt_qssaRoot_kappa {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ) (hs : 0 ≤ s) :
    HasDerivAt (fun κ' ↦ qssaRoot K V κ' s)
      (-2 * (qssaRoot K V κ s) ^ 2 / qssaMu κ (qssaRoot K V κ s)) κ :=
  (hasDerivWithinAt_qssaRoot_kappa hK hV hκ.le hs (Or.inl hκ)).hasDerivAt (Ici_mem_nhds hκ)

/-! ## 2. Zero-Order QSSA `κ`-Sensitivity ODE, `m₁'` Errata, Sign Laws, and Decay -/

/-- Solution predicate on `[0, ∞)` for the zero-order QSSA `κ`-sensitivity ODE governing
`(d s̃ / d κ, d p̃ / d κ)` along a QSSA substrate trajectory `sTilde`. -/
def IsQssaKappaSensitivitySolution (K V κ : ℝ) (sTilde sSens pSens : ℝ → ℝ) : Prop :=
  sSens 0 = 0 ∧ pSens 0 = 0 ∧
  ∀ t ∈ Ici (0 : ℝ),
    let qT := qssaRoot K V κ (sTilde t);
    let mu := qssaMu κ qT;
    let rhsS :=
      -m1Deriv K (sTilde t) * ((2 * κ * qT + 1 / (1 + qT) ^ 2) / mu) * sSens t +
        V * qT ^ 2 * ((1 / (1 + qT) ^ 2) / mu);
    HasDerivWithinAt sSens rhsS (Ici 0) t ∧
    HasDerivWithinAt pSens (-rhsS) (Ici 0) t

/-- Defining equality for `IsQssaKappaSensitivitySolution`. -/
theorem isQssaKappaSensitivitySolution_def (K V κ : ℝ) (sTilde sSens pSens : ℝ → ℝ) :
    IsQssaKappaSensitivitySolution K V κ sTilde sSens pSens =
      (sSens 0 = 0 ∧ pSens 0 = 0 ∧
        ∀ t ∈ Ici (0 : ℝ),
          let qT := qssaRoot K V κ (sTilde t);
          let mu := qssaMu κ qT;
          let rhsS :=
            -m1Deriv K (sTilde t) * ((2 * κ * qT + 1 / (1 + qT) ^ 2) / mu) * sSens t +
              V * qT ^ 2 * ((1 / (1 + qT) ^ 2) / mu);
          HasDerivWithinAt sSens rhsS (Ici 0) t ∧
          HasDerivWithinAt pSens (-rhsS) (Ici 0) t) := rfl

@[simp, grind =]
theorem isQssaKappaSensitivitySolution_iff {K V κ : ℝ} {sTilde sSens pSens : ℝ → ℝ} :
    IsQssaKappaSensitivitySolution K V κ sTilde sSens pSens ↔
      (sSens 0 = 0 ∧ pSens 0 = 0 ∧
        ∀ t ∈ Ici (0 : ℝ),
          let qT := qssaRoot K V κ (sTilde t);
          let mu := qssaMu κ qT;
          let rhsS :=
            -m1Deriv K (sTilde t) * ((2 * κ * qT + 1 / (1 + qT) ^ 2) / mu) * sSens t +
              V * qT ^ 2 * ((1 / (1 + qT) ^ 2) / mu);
          HasDerivWithinAt sSens rhsS (Ici 0) t ∧
          HasDerivWithinAt pSens (-rhsS) (Ici 0) t) := Iff.rfl

/-- Algebraic rearrangement and bounds for the QSSA `κ`-sensitivity coefficients:
1. `1 - 2 * κ * q̃ / μ(q̃) = (2 * κ * q̃ + 1 / (1 + q̃) ^ 2) / μ(q̃) ∈ [1 / 2, 1]`,
2. `1 - 4 * κ * q̃ / μ(q̃) = (1 / (1 + q̃) ^ 2) / μ(q̃)`,
3. `q̃ ^ 2 * (1 / (1 + q̃) ^ 2) / μ(q̃) ∈ [0, 1 / (16 * κ)]` (hence `[0, 1 / (8 * κ)]`)
   for `κ > 0`. -/
theorem qssa_sensitivity_coeff_bounds {κ qTilde : ℝ} (hκ : 0 ≤ κ) (hq : 0 ≤ qTilde) :
    let mu := qssaMu κ qTilde;
    1 - 2 * κ * qTilde / mu = (2 * κ * qTilde + 1 / (1 + qTilde) ^ 2) / mu ∧
    1 - 4 * κ * qTilde / mu = (1 / (1 + qTilde) ^ 2) / mu ∧
    (2 * κ * qTilde + 1 / (1 + qTilde) ^ 2) / mu ∈ Icc (1 / 2) 1 ∧
    (0 < κ → qTilde ^ 2 * (1 / (1 + qTilde) ^ 2) / mu ∈ Icc 0 (1 / (16 * κ)) ∧
      qTilde ^ 2 * (1 / (1 + qTilde) ^ 2) / mu ≤ 1 / (8 * κ)) := by
  intro mu
  have hmu_pos : 0 < mu := qssaMu_pos hκ hq
  have hmu_ne : mu ≠ 0 := hmu_pos.ne'
  have h1q_pos : 0 < 1 + qTilde := by linarith
  have h1 : 1 - 2 * κ * qTilde / mu = (2 * κ * qTilde + 1 / (1 + qTilde) ^ 2) / mu := by
    dsimp only [mu]; rw [qssaMu_def]; field_simp [hmu_ne]; ring
  have h2 : 1 - 4 * κ * qTilde / mu = (1 / (1 + qTilde) ^ 2) / mu := by
    dsimp only [mu]; rw [qssaMu_def]; field_simp [hmu_ne]; ring
  have hm2p_nn : 0 ≤ 1 / (1 + qTilde) ^ 2 := by positivity
  have h2κq_nn : 0 ≤ 2 * κ * qTilde := by positivity
  have hbd1 : (2 * κ * qTilde + 1 / (1 + qTilde) ^ 2) / mu ∈ Icc (1 / 2) 1 := by
    rw [mem_Icc, le_div_iff₀ hmu_pos, div_le_one hmu_pos]
    dsimp only [mu]; rw [qssaMu_def]
    exact ⟨by linarith, by linarith⟩
  refine ⟨h1, h2, hbd1, fun hκ_pos ↦ ?_⟩
  have hq_nn : 0 ≤ qTilde ^ 2 * (1 / (1 + qTilde) ^ 2) / mu := by positivity
  have h1q_ge : 4 * qTilde ≤ (1 + qTilde) ^ 2 := by nlinarith [sq_nonneg (1 - qTilde)]
  have h16_le : qTilde ^ 2 * (1 / (1 + qTilde) ^ 2) / mu ≤ 1 / (16 * κ) := by
    rw [div_le_iff₀ hmu_pos]
    have hmul_mu : (1 / (16 * κ)) * mu = 1 / (16 * κ * (1 + qTilde) ^ 2) + qTilde / 4 := by
      dsimp only [mu]; rw [qssaMu_def]; field_simp [hκ_pos.ne', h1q_pos.ne']; ring
    have h4_le : qTilde ^ 2 * (1 / (1 + qTilde) ^ 2) ≤ qTilde / 4 := by
      rcases eq_or_lt_of_le hq with rfl | hq_pos
      · simp
      · have hdiv : qTilde / (1 + qTilde) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos h1q_pos) (by norm_num : (0 : ℝ) < 4)]; linarith
        calc qTilde ^ 2 * (1 / (1 + qTilde) ^ 2)
          _ = qTilde * (qTilde / (1 + qTilde) ^ 2) := by ring
          _ ≤ qTilde * (1 / 4) := mul_le_mul_of_nonneg_left hdiv hq_pos.le
          _ = qTilde / 4 := by ring
    have hpos_rem : 0 ≤ 1 / (16 * κ * (1 + qTilde) ^ 2) := by positivity
    linarith
  have h8_le : 1 / (16 * κ) ≤ 1 / (8 * κ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  exact ⟨⟨hq_nn, h16_le⟩, h16_le.trans h8_le⟩

/-- Sharp bounds for `m1Deriv K s = K / (K + s) ^ 2` on `[0, 1]` together with counterexamples on
canonical `zeroOrderQssaSolS` trajectories refuting the unscaled interval
`[1 / (K + 1) ^ 2, 1 / K ^ 2]`:
1. Sharp interval: for `0 < K` and `s ∈ Icc 0 1`, `m1Deriv K s ∈ Icc (K / (K + 1) ^ 2) (1 / K)`.
2. At `K = 2, V = 1, κ = 1`, `zeroOrderQssaSolS 2 1 1` decays to `0`, so for sufficiently large
   `t ≥ 0`, `m1Deriv 2 (zeroOrderQssaSolS 2 1 1 t) > 1 / 2 ^ 2 = 1 / 4` (its limit is `1 / 2`).
3. At `K = 1 / 2, V = 1, κ = 1, t = 0`, `zeroOrderQssaSolS (1 / 2) 1 1 0 = 1`, giving
   `m1Deriv (1 / 2) (zeroOrderQssaSolS (1 / 2) 1 1 0) = 2 / 9 < 4 / 9 = 1 / (1 / 2 + 1) ^ 2`. -/
theorem errata_qssa_sensitivity_m1Deriv_bounds :
    (∀ K s : ℝ, 0 < K → s ∈ Icc 0 1 →
      m1Deriv K s ∈ Icc (K / (K + 1) ^ 2) (1 / K)) ∧
    (∃ t : ℝ, 0 ≤ t ∧
      1 / (2 : ℝ) ^ 2 < m1Deriv 2 (zeroOrderQssaSolS 2 1 1 t)) ∧
    (m1Deriv (1 / 2) (zeroOrderQssaSolS (1 / 2) 1 1 0) = 2 / 9 ∧
      m1Deriv (1 / 2) (zeroOrderQssaSolS (1 / 2) 1 1 0) < 1 / ((1 / 2 : ℝ) + 1) ^ 2) := by
  refine ⟨fun K s hK hs ↦ ?_, ?_, ?_⟩
  · refine ⟨?_, m1Deriv_le_inv_K hK hs.1⟩
    rw [m1Deriv_def]
    exact div_le_div_of_nonneg_left hK.le (sq_pos_of_pos (by linarith [hs.1]))
      (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) 2)
  · have htend := (tendsto_zeroOrderQssaSol_equilibrium
      (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_le_one (Or.inl zero_lt_one)).1
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let t : ℝ := max T 0
    refine ⟨t, le_max_right T 0, ?_⟩
    have hs_nn : 0 ≤ zeroOrderQssaSolS 2 1 1 t :=
      (zeroOrderQssaSolS_pos_and_le_one (by norm_num) zero_lt_one zero_le_one
        (Or.inl zero_lt_one) (le_max_right T 0)).2.1.le
    have hs_lt : zeroOrderQssaSolS 2 1 1 t < 1 / 2 := hT t (le_max_left T 0)
    rw [m1Deriv_def]
    have hden : (2 + zeroOrderQssaSolS 2 1 1 t) ^ 2 < 25 / 4 := by nlinarith
    have hval : (1 : ℝ) / 2 ^ 2 < 2 / (25 / 4) := by norm_num
    exact hval.trans (div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos (by linarith)) hden)
  · have hs0 : zeroOrderQssaSolS (1 / 2) 1 1 0 = 1 :=
      zeroOrderQssaSolS_zero (by norm_num) zero_lt_one zero_le_one (Or.inl zero_lt_one)
    rw [hs0, m1Deriv_def]
    exact ⟨by norm_num, by norm_num⟩

private noncomputable def qssaSensField (K V κ : ℝ) (t u : ℝ) : ℝ :=
  let sT := zeroOrderQssaSolS K V κ t;
  let qT := qssaRoot K V κ sT;
  let mu := qssaMu κ qT;
  -m1Deriv K sT * ((2 * κ * qT + 1 / (1 + qT) ^ 2) / mu) * u +
    V * qT ^ 2 * ((1 / (1 + qT) ^ 2) / mu)

private lemma continuousOn_qssaSensField_coeffs {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let s := zeroOrderQssaSolS K V κ;
    let q : ℝ → ℝ := fun t ↦ qssaRoot K V κ (s t);
    let eta : ℝ → ℝ := fun t ↦
      m1Deriv K (s t) * ((2 * κ * q t + 1 / (1 + q t) ^ 2) / qssaMu κ (q t));
    let g : ℝ → ℝ := fun t ↦ V * q t ^ 2 * ((1 / (1 + q t) ^ 2) / qssaMu κ (q t));
    ContinuousOn s (Ici 0) ∧ ContinuousOn q (Ici 0) ∧
    ContinuousOn eta (Ici 0) ∧ ContinuousOn g (Ici 0) := by
  intro s q eta g
  obtain ⟨hcan, _, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ hadm
  have hs_c : ContinuousOn s (Ici 0) := hcan.continuousOn_s
  have hq_c : ContinuousOn q (Ici 0) := (continuousOn_qssaRoot hK hV hκ).comp hs_c fun t ht ↦ by
    obtain ⟨_, hs_pos, _, hadm_t⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht
    exact ⟨hs_pos.le, hadm_t⟩
  have hm1d_c : ContinuousOn (fun t ↦ m1Deriv K (s t)) (Ici 0) := fun t ht ↦ by
    have hpos : 0 < K + s t := by
      linarith [(zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht).2.1]
    exact (hasDerivAt_m1Deriv hpos.ne').continuousAt.comp_continuousWithinAt (hs_c t ht)
  have h1q_c : ContinuousOn (fun t ↦ 1 / (1 + q t) ^ 2) (Ici 0) :=
    continuousOn_const.div ((continuousOn_const.add hq_c).pow 2) fun t _ ↦ by
      have hqnn : 0 ≤ q t := qssaRoot_nonneg K V κ (s t)
      exact ne_of_gt (sq_pos_of_pos (by linarith))
  have hmu_c : ContinuousOn (fun t ↦ qssaMu κ (q t)) (Ici 0) :=
    (h1q_c.add ((hq_c.const_mul (4 * κ)))).congr fun t _ ↦ by
      rw [qssaMu_def]; rfl
  have hmu_ne : ∀ t ∈ Ici (0 : ℝ), qssaMu κ (q t) ≠ 0 := fun t _ ↦
    (qssaMu_pos hκ (qssaRoot_nonneg K V κ (s t))).ne'
  have heta_c : ContinuousOn eta (Ici 0) :=
    hm1d_c.mul (((hq_c.const_mul (2 * κ)).add h1q_c).div hmu_c hmu_ne)
  have hg_c : ContinuousOn g (Ici 0) :=
    ((hq_c.pow 2).const_mul V).mul (h1q_c.div hmu_c hmu_ne)
  exact ⟨hs_c, hq_c, heta_c, hg_c⟩

/-- Global existence and uniqueness on `[0, ∞)` for the zero-order QSSA `κ`-sensitivity ODE
system along `zeroOrderQssaSolS K V κ`. -/
theorem existsUnique_qssaKappaSensitivitySolution {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    ∃ sSens pSens : ℝ → ℝ,
      IsQssaKappaSensitivitySolution K V κ (zeroOrderQssaSolS K V κ) sSens pSens ∧
      ∀ sSens' pSens' : ℝ → ℝ,
        IsQssaKappaSensitivitySolution K V κ (zeroOrderQssaSolS K V κ) sSens' pSens' →
        EqOn sSens' sSens (Ici 0) ∧ EqOn pSens' pSens (Ici 0) := by
  obtain ⟨hs_c, hq_c, heta_c, hg_c⟩ := continuousOn_qssaSensField_coeffs hK hV hκ hadm
  let f := qssaSensField K V κ
  have hf_cont : ∀ u : ℝ, ContinuousOn (fun t ↦ f t u) (Ici 0) := fun u ↦
    ((heta_c.neg.mul_const u).add hg_c).congr fun t _ ↦ by
      dsimp only [f, qssaSensField, Pi.add_apply, Pi.neg_apply]; ring
  have hLip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖f t u - f t v‖ ≤ (1 / K) * ‖u - v‖ := by
    intro t ht u v
    obtain ⟨_, hs_pos, _, _⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht
    have hbd1 : m1Deriv K (zeroOrderQssaSolS K V κ t) ≤ 1 / K := m1Deriv_le_inv_K hK hs_pos.le
    have hbd2 := (qssa_sensitivity_coeff_bounds hκ
      (qssaRoot_nonneg K V κ (zeroOrderQssaSolS K V κ t))).2.2.1
    have hprod_le : m1Deriv K (zeroOrderQssaSolS K V κ t) *
        ((2 * κ * qssaRoot K V κ (zeroOrderQssaSolS K V κ t) +
          1 / (1 + qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) ^ 2) /
          qssaMu κ (qssaRoot K V κ (zeroOrderQssaSolS K V κ t))) ≤ 1 / K := by
      have hm1d_nn : 0 ≤ m1Deriv K (zeroOrderQssaSolS K V κ t) :=
        (m1Deriv_pos hK (by linarith)).le
      calc _ ≤ m1Deriv K (zeroOrderQssaSolS K V κ t) * 1 :=
            mul_le_mul_of_nonneg_left hbd2.2 hm1d_nn
        _ ≤ 1 / K := by linarith
    have hprod_nn : 0 ≤ m1Deriv K (zeroOrderQssaSolS K V κ t) *
        ((2 * κ * qssaRoot K V κ (zeroOrderQssaSolS K V κ t) +
          1 / (1 + qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) ^ 2) /
          qssaMu κ (qssaRoot K V κ (zeroOrderQssaSolS K V κ t))) :=
      mul_nonneg (m1Deriv_pos hK (by linarith)).le (le_trans (by norm_num) hbd2.1)
    have hdiff : f t u - f t v =
        -(m1Deriv K (zeroOrderQssaSolS K V κ t) *
          ((2 * κ * qssaRoot K V κ (zeroOrderQssaSolS K V κ t) +
            1 / (1 + qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) ^ 2) /
            qssaMu κ (qssaRoot K V κ (zeroOrderQssaSolS K V κ t)))) * (u - v) := by
      dsimp only [f, qssaSensField]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, abs_neg, abs_of_nonneg hprod_nn]
    exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  obtain ⟨sSens, hs_ode⟩ := ODE.exists_isGlobalODESolutionIci (f := f) (L := fun _ ↦ 1 / K)
    continuousOn_const hf_cont hLip 0
  refine ⟨sSens, fun t ↦ -sSens t, ⟨hs_ode.apply_zero, by simp [hs_ode.apply_zero],
    fun t ht ↦ ⟨hs_ode.hasDerivWithinAt ht, (hs_ode.hasDerivWithinAt ht).neg⟩⟩, ?_⟩
  intro s' p' ⟨hs'0, hp'0, hs'p'⟩
  have hs'_ode : ODE.IsGlobalODESolutionIci f 0 s' :=
    ⟨fun t ht ↦ (hs'p' t ht).1.continuousWithinAt, hs'0, fun t ht ↦ (hs'p' t ht).1⟩
  have heqS := ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const hLip hs'_ode hs_ode
  refine ⟨heqS, fun t ht ↦ ?_⟩
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ s' τ + p' τ)
    (fun τ hτ ↦ ((hs'p' τ hτ).1.add (hs'p' τ hτ).2).congr_deriv (by ring)) ht
  rw [hs'0, hp'0, add_zero] at hconst
  linarith [heqS ht]

/-- Canonical global zero-order QSSA substrate `κ`-sensitivity `d s̃ / d κ` on `[0, ∞)`. -/
def qssaSensS (K V κ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) then
    (existsUnique_qssaKappaSensitivitySolution h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Defining equality for `qssaSensS`. -/
theorem qssaSensS_def (K V κ : ℝ) :
    qssaSensS K V κ =
      if h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) then
        (existsUnique_qssaKappaSensitivitySolution h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := rfl

/-- Canonical global zero-order QSSA monoacylglycerol `κ`-sensitivity `d p̃ / d κ` on `[0, ∞)`. -/
def qssaSensP (K V κ : ℝ) (t : ℝ) : ℝ := -qssaSensS K V κ t

/-- Defining equality for `qssaSensP`. -/
theorem qssaSensP_def (K V κ t : ℝ) : qssaSensP K V κ t = -qssaSensS K V κ t := rfl

/-- Defining properties of `(qssaSensS K V κ, qssaSensP K V κ)`. -/
theorem isQssaKappaSensitivitySolution_qssaSens {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    IsQssaKappaSensitivitySolution K V κ (zeroOrderQssaSolS K V κ)
      (qssaSensS K V κ) (qssaSensP K V κ) := by
  have h : 0 < K ∧ 0 < V ∧ 0 ≤ κ ∧ (0 < κ ∨ m1 K 1 < V) := ⟨hK, hV, hκ, hadm⟩
  have hspec :=
    (existsUnique_qssaKappaSensitivitySolution hK hV hκ hadm).choose_spec.choose_spec
  have hS_eq : qssaSensS K V κ =
      (existsUnique_qssaKappaSensitivitySolution hK hV hκ hadm).choose := by
    rw [qssaSensS_def, dite_eq_left_of_eq_true (eq_true h)]
  have hS0 : qssaSensS K V κ 0 = 0 := by rw [hS_eq]; exact hspec.1.1
  refine ⟨hS0, by simp [qssaSensP_def, hS0], fun t ht ↦ ?_⟩
  have h1 := (hspec.1.2.2 t ht).1
  have h1' : HasDerivWithinAt (qssaSensS K V κ)
      (-m1Deriv K (zeroOrderQssaSolS K V κ t) *
          ((2 * κ * qssaRoot K V κ (zeroOrderQssaSolS K V κ t) +
            1 / (1 + qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) ^ 2) /
            qssaMu κ (qssaRoot K V κ (zeroOrderQssaSolS K V κ t))) * qssaSensS K V κ t +
        V * qssaRoot K V κ (zeroOrderQssaSolS K V κ t) ^ 2 *
          ((1 / (1 + qssaRoot K V κ (zeroOrderQssaSolS K V κ t)) ^ 2) /
            qssaMu κ (qssaRoot K V κ (zeroOrderQssaSolS K V κ t)))) (Ici 0) t := by
    rw [hS_eq]; exact h1
  exact ⟨h1', h1'.neg⟩

/-- Conservation law `pSens t = -sSens t` on `[0, ∞)` for any solution `(sSens, pSens)` of
`IsQssaKappaSensitivitySolution K V κ sTilde`. -/
theorem qssa_sensitivity_conservation {K V κ : ℝ} {sTilde sSens pSens : ℝ → ℝ}
    (hsol : IsQssaKappaSensitivitySolution K V κ sTilde sSens pSens) {t : ℝ} (ht : 0 ≤ t) :
    pSens t = -sSens t := by
  have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ sSens τ + pSens τ)
    (fun τ hτ ↦ ((hsol.2.2 τ hτ).1.add (hsol.2.2 τ hτ).2).congr_deriv (by ring)) ht
  linarith [hconst, hsol.1, hsol.2.1]

/-- Initial velocity of `qssaSensS K V κ` at `t = 0`:
`HasDerivWithinAt (qssaSensS K V κ) (V * q̃(1) ^ 2 / (1 + 4 * κ * q̃(1) * (1 + q̃(1)) ^ 2))`
with strictly positive value. -/
theorem hasDerivWithinAt_qssaSensS_zero {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let q1 := qssaRoot K V κ 1;
    let v0 := V * q1 ^ 2 / (1 + 4 * κ * q1 * (1 + q1) ^ 2);
    HasDerivWithinAt (qssaSensS K V κ) v0 (Ici 0) 0 ∧ 0 < v0 := by
  intro q1 v0
  have hsol := isQssaKappaSensitivitySolution_qssaSens hK hV hκ hadm
  have hs0 : zeroOrderQssaSolS K V κ 0 = 1 := zeroOrderQssaSolS_zero hK hV hκ hadm
  have hq1_pos : 0 < q1 := qssaRoot_pos hK hV hκ zero_lt_one hadm
  have h1q_pos : 0 < 1 + q1 := by linarith
  have hden_pos : 0 < 1 + 4 * κ * q1 * (1 + q1) ^ 2 := by positivity
  have hv0_pos : 0 < v0 := div_pos (mul_pos hV (sq_pos_of_pos hq1_pos)) hden_pos
  refine ⟨(hsol.2.2 0 le_rfl).1.congr_deriv ?_, hv0_pos⟩
  rw [hsol.1, hs0, mul_zero, zero_add, qssaMu_def]
  change V * q1 ^ 2 * ((1 / (1 + q1) ^ 2) / (1 / (1 + q1) ^ 2 + 4 * κ * q1)) = v0
  dsimp only [v0]
  have hmu_pos : 0 < 1 / (1 + q1) ^ 2 + 4 * κ * q1 := by positivity
  field_simp [h1q_pos.ne', hmu_pos.ne', hden_pos.ne']

/-- Global strict positivity `0 < qssaSensS K V κ t` and strict negativity `qssaSensP K V κ t < 0`
for every `t > 0` in the admissible regime. -/
theorem qssaSensS_pos_and_qssaSensP_neg {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 < t) :
    0 < qssaSensS K V κ t ∧ qssaSensP K V κ t < 0 := by
  have hsol := isQssaKappaSensitivitySolution_qssaSens hK hV hκ hadm
  obtain ⟨hs_c, hq_c, heta_c, hg_c⟩ := continuousOn_qssaSensField_coeffs hK hV hκ hadm
  let s := zeroOrderQssaSolS K V κ
  let q : ℝ → ℝ := fun τ ↦ qssaRoot K V κ (s τ)
  let eta : ℝ → ℝ := fun τ ↦
    m1Deriv K (s τ) * ((2 * κ * q τ + 1 / (1 + q τ) ^ 2) / qssaMu κ (q τ))
  let g : ℝ → ℝ := fun τ ↦ V * q τ ^ 2 * ((1 / (1 + q τ) ^ 2) / qssaMu κ (q τ))
  let E : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, eta u
  have hE_c : ContinuousOn E (Icc 0 t) := by
    have hI : IntegrableOn eta (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]; exact (heta_c.mono Icc_subset_Ici_self).integrableOn_Icc
    simpa only [E, uIcc_of_le ht.le] using continuousOn_primitive_interval hI
  have hE_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt E (eta τ) τ := fun τ hτ ↦
    integral_hasDerivAt_right
      ((heta_c.mono (by rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((heta_c.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi τ hτ.1)
      (heta_c.continuousAt (Ici_mem_nhds hτ.1))
  let F : ℝ → ℝ := fun τ ↦ Real.exp (E τ) * qssaSensS K V κ τ
  have hS_c : ContinuousOn (qssaSensS K V κ) (Ici 0) := fun τ hτ ↦
    (hsol.2.2 τ hτ).1.continuousWithinAt
  have hF_c : ContinuousOn F (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn hE_c).mul (hS_c.mono Icc_subset_Ici_self)
  have hF_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt F (Real.exp (E τ) * g τ) τ := fun τ hτ ↦ by
    have hS_d : HasDerivAt (qssaSensS K V κ) (-eta τ * qssaSensS K V κ τ + g τ) τ :=
      ((hsol.2.2 τ hτ.1.le).1.hasDerivAt (Ici_mem_nhds hτ.1)).congr_deriv
        (by dsimp only [eta, g]; ring)
    exact ((hE_deriv τ hτ).exp.mul hS_d).congr_deriv (by ring)
  have hg_pos : ∀ τ ∈ Ico 0 t, 0 < g τ := fun τ hτ ↦ by
    obtain ⟨_, hs_pos, _, hadm_τ⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm hτ.1
    have hq_pos : 0 < q τ := qssaRoot_pos hK hV hκ hs_pos hadm_τ
    have h1q_pos : 0 < 1 + q τ := by linarith
    have hmu_pos : 0 < qssaMu κ (q τ) := qssaMu_pos hκ hq_pos.le
    dsimp only [g]; positivity
  have hF_mono : StrictMonoOn F (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hF_c fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    rw [(hF_deriv τ hτ).deriv]
    exact mul_pos (Real.exp_pos _) (hg_pos τ (Ioo_subset_Ico_self hτ))
  have hF0 : F 0 = 0 := by simp [F, E, hsol.1]
  have hFt_pos : 0 < F t := hF0 ▸ hF_mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hSt_pos : 0 < qssaSensS K V κ t := pos_of_mul_pos_right hFt_pos (Real.exp_pos _).le
  exact ⟨hSt_pos, by rw [qssaSensP_def]; linarith⟩

/-- Asymptotic decay `qssaSensS K V κ t → 0` and `qssaSensP K V κ t → 0` as `t → ∞`. -/
theorem tendsto_qssaSens_zero {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    Tendsto (qssaSensS K V κ) atTop (𝓝 0) ∧ Tendsto (qssaSensP K V κ) atTop (𝓝 0) := by
  have hsol := isQssaKappaSensitivitySolution_qssaSens hK hV hκ hadm
  obtain ⟨_, hq_c, heta_c, hg_c⟩ := continuousOn_qssaSensField_coeffs hK hV hκ hadm
  let s := zeroOrderQssaSolS K V κ
  let q : ℝ → ℝ := fun τ ↦ qssaRoot K V κ (s τ)
  let eta : ℝ → ℝ := fun τ ↦
    m1Deriv K (s τ) * ((2 * κ * q τ + 1 / (1 + q τ) ^ 2) / qssaMu κ (q τ))
  let g : ℝ → ℝ := fun τ ↦ V * q τ ^ 2 * ((1 / (1 + q τ) ^ 2) / qssaMu κ (q τ))
  let c₀ : ℝ := K / (2 * (K + 1) ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have heta_lb : ∀ t ∈ Ici (0 : ℝ), c₀ ≤ eta t := fun t ht ↦ by
    obtain ⟨_, hs_pos, hs_le, _⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ hadm ht
    have hm1d_lb : K / (K + 1) ^ 2 ≤ m1Deriv K (s t) :=
      (errata_qssa_sensitivity_m1Deriv_bounds.1 K (s t) hK ⟨hs_pos.le, hs_le⟩).1
    have hbd2 := (qssa_sensitivity_coeff_bounds hκ (qssaRoot_nonneg K V κ (s t))).2.2.1
    have hq_nn : 0 ≤ q t := qssaRoot_nonneg K V κ (s t)
    have hmu_pos : 0 < qssaMu κ (q t) := qssaMu_pos hκ hq_nn
    have hden_pos : 0 < 2 * (K + 1) ^ 2 := by positivity
    dsimp only [eta, c₀]
    calc K / (2 * (K + 1) ^ 2) = (K / (K + 1) ^ 2) * (1 / 2) := by
          field_simp [(by positivity : K + 1 ≠ 0)]
      _ ≤ m1Deriv K (s t) * ((2 * κ * q t + 1 / (1 + q t) ^ 2) / qssaMu κ (q t)) :=
          mul_le_mul hm1d_lb hbd2.1 (by norm_num) (m1Deriv_pos hK (by linarith)).le
  have hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
    have hq_nn := qssaRoot_nonneg K V κ (s t)
    have hmu_pos := qssaMu_pos hκ hq_nn
    dsimp only [g]; positivity
  have hS_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ qssaSensS K V κ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hsol.1]
    · exact (qssaSensS_pos_and_qssaSensP_neg hK hV hκ hadm ht_pos).1.le
  have hS_cont : ContinuousOn (qssaSensS K V κ) (Ici 0) := fun t ht ↦
    (hsol.2.2 t ht).1.continuousWithinAt
  let B : ℝ → ℝ := fun t ↦ Real.exp (-(∫ u in (0 : ℝ)..t, eta u)) *
    (qssaSensS K V κ 0 + ∫ τ in (0 : ℝ)..t, Real.exp (∫ u in (0 : ℝ)..τ, eta u) * g τ)
  have hS_le_B : ∀ t ∈ Ici (0 : ℝ), qssaSensS K V κ t ≤ B t := fun t ht ↦ by
    refine ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
      (hS_cont.mono Icc_subset_Ici_self) (heta_c.mono Icc_subset_Ici_self)
      (hg_c.mono Icc_subset_Ici_self) (fun τ hτ r hr ↦ ?_) t ⟨ht, le_rfl⟩
    have hsl : Tendsto (slope (qssaSensS K V κ) τ) (𝓝[>] τ)
        (𝓝 (-eta τ * qssaSensS K V κ τ + g τ)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).mp
        (((hsol.2.2 τ hτ.1).1.mono (Ici_subset_Ici.mpr hτ.1)).congr_deriv
          (by dsimp only [eta, g]; ring)).Ioi_of_Ici
    exact (hsl.eventually (gt_mem_nhds hr)).frequently
  have heta_int : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, eta u) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ c₀ * t) atTop atTop :=
      Tendsto.const_mul_atTop hc₀_pos tendsto_id
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) hlin
    have hint_eta : IntervalIntegrable eta volume 0 t :=
      (heta_c.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    calc c₀ * t = ∫ _ in (0 : ℝ)..t, c₀ := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in (0 : ℝ)..t, eta u :=
          intervalIntegral.integral_mono_on ht intervalIntegrable_const hint_eta
            fun u hu ↦ heta_lb u hu.1
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hq_tend := (tendsto_zeroOrderQssaSol_equilibrium hK hV hκ hadm).2.1
    have hm2d_tend : Tendsto (fun t ↦ 1 / (1 + q t) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ (1 + q t) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hq_tend).pow 2
      simpa [one_div] using h1.inv₀ (by norm_num)
    have hmu_tend : Tendsto (fun t ↦ qssaMu κ (q t)) atTop (𝓝 1) := by
      have h2 := hm2d_tend.add ((tendsto_const_nhds (x := 4 * κ)).mul hq_tend)
      simpa [qssaMu_def] using h2
    have hq2_tend : Tendsto (fun t ↦ V * q t ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := V)).mul (hq_tend.pow 2)
    simpa [g] using hq2_tend.mul (hm2d_tend.div hmu_tend one_ne_zero)
  have hratio : Tendsto (fun t ↦ g t / eta t) atTop (𝓝 0) := by
    have hev : ∀ᶠ t in atTop, 0 ≤ g t / eta t ∧ g t / eta t ≤ g t / c₀ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact ⟨div_nonneg (hg_nn t ht) (hc₀_pos.trans_le (heta_lb t ht)).le,
        div_le_div_of_nonneg_left (hg_nn t ht) hc₀_pos (heta_lb t ht)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hg_tend.div_const c₀) (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hB_tend : Tendsto B atTop (𝓝 0) :=
    ODE.tendsto_exp_neg_integral_mul_add_integral_zero heta_c hg_c
      (fun t ht ↦ hc₀_pos.trans_le (heta_lb t ht)) hg_nn heta_int hratio (qssaSensS K V κ 0)
  have hS_tend : Tendsto (qssaSensS K V κ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hS_nn t ht⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hS_le_B t ht⟩)
  refine ⟨hS_tend, ?_⟩
  have hneg : Tendsto (fun t ↦ -qssaSensS K V κ t) atTop (𝓝 0) := by simpa using hS_tend.neg
  exact hneg.congr fun t ↦ (qssaSensP_def K V κ t).symm

/-- Quadratic Taylor remainder bound for `m1 K` around `s₀ ≥ 0` on `[0, ∞)`. -/
theorem m1_sub_m1Deriv_bound {K s₁ s₀ : ℝ}
    (hK : 0 < K) (hs₁ : 0 ≤ s₁) (hs₀ : 0 ≤ s₀) :
    |m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)| ≤ (1 / K ^ 2) * (s₁ - s₀) ^ 2 := by
  have h1 : 0 < K + s₁ := by linarith
  have h0 : 0 < K + s₀ := by linarith
  have hid : m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀) =
      -(K * (s₁ - s₀) ^ 2 / ((K + s₁) * (K + s₀) ^ 2)) := by
    rw [m1_def, m1_def, m1Deriv_def]; field_simp [h1.ne', h0.ne']; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  have hden : K ^ 3 ≤ (K + s₁) * (K + s₀) ^ 2 := by
    calc K ^ 3 = K * K ^ 2 := by ring
      _ ≤ (K + s₁) * (K + s₀) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hK.le (by linarith) 2) (by positivity) h1.le
  calc K * (s₁ - s₀) ^ 2 / ((K + s₁) * (K + s₀) ^ 2)
    _ ≤ K * (s₁ - s₀) ^ 2 / K ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (1 / K ^ 2) * (s₁ - s₀) ^ 2 := by field_simp [hK.ne']

private lemma gronwallBound_zero_le {A ε t T : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (htT : t ≤ T) :
    gronwallBound 0 A ε t ≤ (ε / A) * (Real.exp (A * T) - 1) := by
  rw [gronwallBound_of_K_ne_0 hA.ne']
  dsimp only; rw [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hA.le)]) (div_nonneg hε hA.le)

private lemma nhdsWithin_Icc_kappa_mem {κ κ_lo κ_hi : ℝ}
    (hκ : 0 ≤ κ) (hlo : κ_lo = κ / 2) (hhi : κ_hi = κ + 1) :
    Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ := by
  subst hlo hhi
  rcases eq_or_lt_of_le hκ with rfl | _
  · rw [zero_div, zero_add]
    exact mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds zero_lt_one))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  · exact nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))

private lemma hasDerivWithinAt_of_quad_bound {f : ℝ → ℝ} {κ df κ_lo κ_hi C : ℝ}
    (hmem : Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ)
    (hquad : ∀ κ' ∈ Icc κ_lo κ_hi, |f κ' - f κ - (κ' - κ) * df| ≤ C * (κ' - κ) ^ 2) :
    HasDerivWithinAt f df (Ici 0) κ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ κ' in 𝓝[Ici 0 \ {κ}] κ, ‖slope f κ κ' - df‖ ≤ C * |κ' - κ| := by
    filter_upwards [nhdsWithin_mono κ sdiff_subset hmem, self_mem_nhdsWithin]
      with κ' hκ' (hdiff : κ' ∈ Ici 0 \ {κ})
    have hne : κ' - κ ≠ 0 := sub_ne_zero.mpr hdiff.2
    rw [Real.norm_eq_abs, slope_def_field,
      show (f κ' - f κ) / (κ' - κ) - df = (f κ' - f κ - (κ' - κ) * df) / (κ' - κ) by
        field_simp [hne], abs_div]
    calc |f κ' - f κ - (κ' - κ) * df| / |κ' - κ|
      _ ≤ (C * (κ' - κ) ^ 2) / |κ' - κ| := div_le_div_of_nonneg_right (hquad κ' hκ') (abs_nonneg _)
      _ = C * |κ' - κ| := by
          rw [← sq_abs (κ' - κ), sq, mul_div_assoc]; field_simp [abs_ne_zero.mpr hne]
  have hlim : Tendsto (fun κ' ↦ C * |κ' - κ|) (𝓝[Ici 0 \ {κ}] κ) (𝓝 0) := by
    have h0 : Tendsto (fun κ' ↦ C * |κ' - κ|) (𝓝 κ) (𝓝 (C * |κ - κ|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto κ
    simp only [sub_self, abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim)

private lemma zeroOrderQssaSolS_lip_kappa {K V κ κ_lo κ_hi T : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ_lo : 0 ≤ κ_lo) (hadm_lo : 0 < κ_lo ∨ m1 K 1 < V)
    (hκ : κ ∈ Icc κ_lo κ_hi) (hT : 0 ≤ T) :
    let qMax := qssaRoot K V κ_lo 1;
    let Lq := (1 + qMax) ^ 2 / (K * V);
    let Cκ := 2 * (1 + qMax) ^ 2 * qMax ^ 2;
    let A_S := 1 / K + 2 * V * κ_hi * qMax * Lq;
    let B_S := V * qMax ^ 2 + 2 * V * κ_hi * qMax * Cκ;
    let C_S := (B_S / A_S) * (Real.exp (A_S * T) - 1);
    0 ≤ C_S ∧ ∀ {κ' : ℝ}, κ' ∈ Icc κ_lo κ_hi → ∀ τ ∈ Icc 0 T,
      |zeroOrderQssaSolS K V κ' τ - zeroOrderQssaSolS K V κ τ| ≤ C_S * |κ' - κ| := by
  intro qMax Lq Cκ A_S B_S C_S
  have hqMax : 0 ≤ qMax := qssaRoot_nonneg K V κ_lo 1
  have hκ_hi : 0 ≤ κ_hi := hκ_lo.trans (hκ.1.trans hκ.2)
  have hA_pos : 0 < A_S := by positivity
  have hB_nn : 0 ≤ B_S := by positivity
  refine ⟨mul_nonneg (div_nonneg hB_nn hA_pos.le)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hA_pos.le hT))), fun {κ'} hκ' τ hτ ↦ ?_⟩
  have hκ'_nn : 0 ≤ κ' := hκ_lo.trans hκ'.1; have hκ0_nn : 0 ≤ κ := hκ_lo.trans hκ.1
  have hadm' : 0 < κ' ∨ m1 K 1 < V := hadm_lo.imp (fun h ↦ h.trans_le hκ'.1) id
  have hadm0 : 0 < κ ∨ m1 K 1 < V := hadm_lo.imp (fun h ↦ h.trans_le hκ.1) id
  obtain ⟨hsol', hs'0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ'_nn hadm'
  obtain ⟨hsol0, hs0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ0_nn hadm0
  let s₁ := zeroOrderQssaSolS K V κ'; let s₀ := zeroOrderQssaSolS K V κ
  have hbd : ∀ u ∈ Ico 0 T,
      ‖(-m1 K (s₁ u) + V * κ' * (qssaRoot K V κ' (s₁ u)) ^ 2) -
        (-m1 K (s₀ u) + V * κ * (qssaRoot K V κ (s₀ u)) ^ 2)‖ ≤
        A_S * ‖s₁ u - s₀ u‖ + B_S * |κ' - κ| := fun u hu ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨_, hs₁_pos, hs₁_le, hadm₁⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ'_nn hadm' hu.1
    obtain ⟨_, hs₀_pos, hs₀_le, hadm₀⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ0_nn hadm0 hu.1
    let q₁ := qssaRoot K V κ' (s₁ u); let q₀ := qssaRoot K V κ (s₀ u)
    have hq₁_nn := qssaRoot_nonneg K V κ' (s₁ u); have hq₀_nn := qssaRoot_nonneg K V κ (s₀ u)
    have hq₁_le : q₁ ≤ qMax := ((strictMonoOn_qssaRoot hK hV hκ'_nn).monotoneOn
      ⟨hs₁_pos.le, hadm₁⟩ ⟨zero_le_one, hadm'⟩ hs₁_le).trans
      (qssaRoot_antitone_kappa hK hV hκ_lo hκ'_nn hκ'.1 zero_le_one hadm_lo hadm')
    have hq₀_le : q₀ ≤ qMax := ((strictMonoOn_qssaRoot hK hV hκ0_nn).monotoneOn
      ⟨hs₀_pos.le, hadm₀⟩ ⟨zero_le_one, hadm0⟩ hs₀_le).trans
      (qssaRoot_antitone_kappa hK hV hκ_lo hκ0_nn hκ.1 zero_le_one hadm_lo hadm0)
    have hq_diff := (qssaRoot_sub_diff_bound hK hV hκ'_nn hκ0_nn hs₁_pos.le hs₀_pos.le
      hadm₁ hadm₀ hq₁_le hq₀_le).2
    have hm1_diff := abs_m1_sub_le hK hs₁_pos.le hs₀_pos.le
    have hq₂_bd : |q₁ ^ 2 - q₀ ^ 2| ≤ 2 * qMax * (Lq * |s₁ u - s₀ u| + Cκ * |κ' - κ|) := by
      rw [show q₁ ^ 2 - q₀ ^ 2 = (q₁ + q₀) * (q₁ - q₀) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hq₁_nn hq₀_nn)]
      exact mul_le_mul (by linarith) hq_diff (abs_nonneg _) (by positivity)
    rw [show (-m1 K (s₁ u) + V * κ' * q₁ ^ 2) - (-m1 K (s₀ u) + V * κ * q₀ ^ 2) =
      -(m1 K (s₁ u) - m1 K (s₀ u)) + V * (κ' - κ) * q₀ ^ 2 + V * κ' * (q₁ ^ 2 - q₀ ^ 2) by ring]
    have htri : |-(m1 K (s₁ u) - m1 K (s₀ u)) + V * (κ' - κ) * q₀ ^ 2 +
          V * κ' * (q₁ ^ 2 - q₀ ^ 2)| ≤
        |m1 K (s₁ u) - m1 K (s₀ u)| + V * |κ' - κ| * q₀ ^ 2 + V * κ' * |q₁ ^ 2 - q₀ ^ 2| := by
      have h1 := (abs_add_le (-(m1 K (s₁ u) - m1 K (s₀ u)) + V * (κ' - κ) * q₀ ^ 2)
        (V * κ' * (q₁ ^ 2 - q₀ ^ 2))).trans
        (add_le_add (abs_add_le (-(m1 K (s₁ u) - m1 K (s₀ u))) (V * (κ' - κ) * q₀ ^ 2)) le_rfl)
      rwa [abs_neg, abs_mul (V * (κ' - κ)), abs_mul V (κ' - κ), abs_of_pos hV,
        abs_of_nonneg (sq_nonneg q₀), abs_mul (V * κ'),
        abs_of_nonneg (mul_nonneg hV.le hκ'_nn)] at h1
    have ht2 : V * |κ' - κ| * q₀ ^ 2 ≤ V * |κ' - κ| * qMax ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀_nn hq₀_le 2) (by positivity)
    have ht3 : V * κ' * |q₁ ^ 2 - q₀ ^ 2| ≤
        V * κ_hi * (2 * qMax * (Lq * |s₁ u - s₀ u| + Cκ * |κ' - κ|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hκ'.2 hV.le) hq₂_bd (abs_nonneg _) (by positivity)
    have hid : (1 / K) * |s₁ u - s₀ u| + V * |κ' - κ| * qMax ^ 2 +
        V * κ_hi * (2 * qMax * (Lq * |s₁ u - s₀ u| + Cκ * |κ' - κ|)) =
        A_S * |s₁ u - s₀ u| + B_S * |κ' - κ| := by dsimp only [A_S, B_S]; ring
    exact htri.trans (by linarith)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    ((hsol'.continuousOn_s.sub hsol0.continuousOn_s).mono Icc_subset_Ici_self)
    (fun u hu ↦ ((hsol' u hu.1).1.sub (hsol0 u hu.1).1).mono (Ici_subset_Ici.mpr hu.1))
    (by simp [s₁, s₀, hs'0, hs0] : ‖s₁ 0 - s₀ 0‖ ≤ (0 : ℝ)) hbd τ hτ
  rw [Real.norm_eq_abs, sub_zero] at hgron
  exact hgron.trans ((gronwallBound_zero_le hA_pos (mul_nonneg hB_nn (abs_nonneg (κ' - κ)))
    hτ.2).trans_eq (by dsimp only [C_S]; ring))

private lemma qpiBracket_mu_diff_bound {κ' κ q₁ q₀ qMax C_Q : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₀ : 0 ≤ q₀) (hq₁M : q₁ ≤ qMax) (hq₀M : q₀ ≤ qMax)
    (hκ : 0 ≤ κ) (hqd : |q₁ - q₀| ≤ C_Q * |κ' - κ|) :
    |qpiBracket κ' q₀ (q₁ - q₀) - qssaMu κ q₀| ≤
      (4 * qMax + (2 * κ + 1) * C_Q) * |κ' - κ| := by
  have hid : qpiBracket κ' q₀ (q₁ - q₀) - qssaMu κ q₀ =
      2 * (κ' - κ) * (q₁ + q₀) +
        (2 * κ * (q₁ - q₀) - (q₁ - q₀) / ((1 + q₀) ^ 2 * (1 + q₁))) := by
    rw [qpiBracket_def, qssaMu_def]
    field_simp [(by linarith : 1 + q₀ ≠ 0), (by linarith : 1 + q₁ ≠ 0),
      (by linarith : 1 + q₀ + (q₁ - q₀) ≠ 0)]
    ring
  have hden : 1 ≤ (1 + q₀) ^ 2 * (1 + q₁) := by nlinarith [sq_nonneg (1 + q₀)]
  have ha : |2 * (κ' - κ) * (q₁ + q₀)| ≤ 4 * qMax * |κ' - κ| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (add_nonneg hq₁ hq₀)]
    linarith [mul_le_mul_of_nonneg_left (show q₁ + q₀ ≤ 2 * qMax by linarith)
      (by positivity : 0 ≤ 2 * |κ' - κ|)]
  have hb : |2 * κ * (q₁ - q₀) - (q₁ - q₀) / ((1 + q₀) ^ 2 * (1 + q₁))| ≤
      (2 * κ + 1) * C_Q * |κ' - κ| := by
    have hsub := abs_sub (2 * κ * (q₁ - q₀)) ((q₁ - q₀) / ((1 + q₀) ^ 2 * (1 + q₁)))
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hκ), abs_div,
      abs_of_pos (zero_lt_one.trans_le hden)] at hsub
    have hdiv := div_le_self (abs_nonneg (q₁ - q₀)) hden
    linarith [mul_le_mul_of_nonneg_left hqd (by positivity : 0 ≤ 2 * κ + 1)]
  exact hid ▸ (abs_add_le _ _).trans (by linarith)

private lemma qssa_quad_split {K V κ κ' s₁ s₀ q₁ q₀ S : ℝ}
    (hV : 0 < V) (hmu : 0 < qssaMu κ q₀) :
    let h := κ' - κ; let mu := qssaMu κ q₀;
    let eta := m1Deriv K s₀ * ((2 * κ * q₀ + 1 / (1 + q₀) ^ 2) / mu);
    let remQ := (q₁ - q₀) - ((m1Deriv K s₀ / (V * mu)) * (s₁ - s₀) - 2 * q₀ ^ 2 / mu * h);
    (-m1 K s₁ + V * κ' * q₁ ^ 2) - (-m1 K s₀ + V * κ * q₀ ^ 2) -
        h * (-m1Deriv K s₀ * ((2 * κ * q₀ + 1 / (1 + q₀) ^ 2) / mu) * S +
          V * q₀ ^ 2 * ((1 / (1 + q₀) ^ 2) / mu)) =
      -eta * (s₁ - s₀ - h * S) +
        (-(m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) +
          V * h * (q₁ ^ 2 - q₀ ^ 2) + V * κ * (q₁ - q₀) ^ 2 + 2 * V * κ * q₀ * remQ) := by
  intro h mu eta remQ
  have hmu_eq : mu = 1 / (1 + q₀) ^ 2 + 4 * κ * q₀ := qssaMu_def κ q₀
  have hη : 2 * κ * q₀ + 1 / (1 + q₀) ^ 2 = mu - 2 * κ * q₀ := by linarith
  have hμ1 : 1 / (1 + q₀) ^ 2 = mu - 4 * κ * q₀ := by linarith
  dsimp only [eta, remQ, h]; rw [hη, hμ1]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  field_simp [hV.ne', hmu_ne]
  ring

private lemma qssa_remQ_bound {K V κ κ' s₁ s₀ q₁ q₀ qMax C_S C_Q : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₁ : 0 ≤ q₁) (hq₀ : 0 ≤ q₀)
    (hq₁M : q₁ ≤ qMax) (hq₀M : q₀ ≤ qMax) (hs₁ : 0 ≤ s₁) (hs₀ : 0 ≤ s₀) (hC_Q : 0 ≤ C_Q)
    (hsd : |s₁ - s₀| ≤ C_S * |κ' - κ|) (hqd : |q₁ - q₀| ≤ C_Q * |κ' - κ|)
    (hid : V * (q₁ - q₀) * qpiBracket κ' q₀ (q₁ - q₀) =
      (m1 K s₁ - m1 K s₀) - 2 * V * (κ' - κ) * q₀ ^ 2) :
    let mu := qssaMu κ q₀;
    |(q₁ - q₀) - ((m1Deriv K s₀ / (V * mu)) * (s₁ - s₀) - 2 * q₀ ^ 2 / mu * (κ' - κ))| ≤
      ((1 + qMax) ^ 2 / V) *
        (C_S ^ 2 / K ^ 2 + V * C_Q * (4 * qMax + (2 * κ + 1) * C_Q)) * (κ' - κ) ^ 2 := by
  intro mu
  let remQ := (q₁ - q₀) - ((m1Deriv K s₀ / (V * mu)) * (s₁ - s₀) - 2 * q₀ ^ 2 / mu * (κ' - κ))
  have hqMax : 0 ≤ qMax := hq₀.trans hq₀M
  have hmu_pos : 0 < mu := qssaMu_pos hκ hq₀
  have hVmu_id : V * mu * remQ =
      (m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) -
        V * (q₁ - q₀) * (qpiBracket κ' q₀ (q₁ - q₀) - mu) := by
    have h1 : V * mu * remQ = V * mu * (q₁ - q₀) - m1Deriv K s₀ * (s₁ - s₀) +
        2 * V * (κ' - κ) * q₀ ^ 2 := by dsimp only [remQ]; field_simp [hV.ne', hmu_pos.ne']; ring
    linarith
  have hm1_b : |m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)| ≤
      (C_S ^ 2 / K ^ 2) * (κ' - κ) ^ 2 := by
    have hsq : (s₁ - s₀) ^ 2 ≤ (C_S * |κ' - κ|) ^ 2 := by
      rw [← sq_abs (s₁ - s₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hsd 2
    exact ((m1_sub_m1Deriv_bound hK hs₁ hs₀).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hVmu_abs : V * mu * |remQ| ≤
      (C_S ^ 2 / K ^ 2 + V * C_Q * (4 * qMax + (2 * κ + 1) * C_Q)) * (κ' - κ) ^ 2 := by
    rw [← abs_of_pos (mul_pos hV hmu_pos), ← abs_mul, hVmu_id]
    have htri := abs_sub (m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀))
      (V * (q₁ - q₀) * (qpiBracket κ' q₀ (q₁ - q₀) - mu))
    rw [abs_mul, abs_mul, abs_of_pos hV] at htri
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hqd hV.le)
      (qpiBracket_mu_diff_bound hq₁ hq₀ hq₁M hq₀M hκ hqd) (abs_nonneg _) (by positivity)
    exact htri.trans ((add_le_add hm1_b hprod).trans_eq (by rw [← sq_abs (κ' - κ)]; ring))
  have hmu_lb : 1 / (1 + qMax) ^ 2 ≤ mu := by
    dsimp only [mu]; rw [qssaMu_def]
    linarith [div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (by linarith : 0 < 1 + q₀))
      (pow_le_pow_left₀ (by linarith) (by linarith : 1 + q₀ ≤ 1 + qMax) 2),
      show 0 ≤ 4 * κ * q₀ by positivity]
  have hdiv : |remQ| ≤ (C_S ^ 2 / K ^ 2 + V * C_Q * (4 * qMax + (2 * κ + 1) * C_Q)) *
      (κ' - κ) ^ 2 / (V / (1 + qMax) ^ 2) := by
    rw [le_div_iff₀ (div_pos hV (sq_pos_of_pos (by linarith)))]
    exact (mul_le_mul_of_nonneg_left ((show V / (1 + qMax) ^ 2 = V * (1 / (1 + qMax) ^ 2) by
      ring) ▸ mul_le_mul_of_nonneg_left hmu_lb hV.le) (abs_nonneg _)).trans
      ((by ring : |remQ| * (V * mu) = V * mu * |remQ|).symm ▸ hVmu_abs)
  exact hdiv.trans_eq (by field_simp [hV.ne', (by linarith : 1 + qMax ≠ 0)])

private lemma zeroOrderQssaSolS_quad_kappa {K V κ κ_lo κ_hi T C_S : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ_lo : 0 ≤ κ_lo) (hadm_lo : 0 < κ_lo ∨ m1 K 1 < V)
    (hκ : κ ∈ Icc κ_lo κ_hi) (hC_S : 0 ≤ C_S)
    (hlip : ∀ {κ' : ℝ}, κ' ∈ Icc κ_lo κ_hi → ∀ τ ∈ Icc 0 T,
      |zeroOrderQssaSolS K V κ' τ - zeroOrderQssaSolS K V κ τ| ≤ C_S * |κ' - κ|)
    {κ' t : ℝ} (hκ' : κ' ∈ Icc κ_lo κ_hi) (ht : t ∈ Icc 0 T) :
    let qMax := qssaRoot K V κ_lo 1;
    let C_Q := ((1 + qMax) ^ 2 / (K * V)) * C_S + 2 * (1 + qMax) ^ 2 * qMax ^ 2;
    let M_R := C_S ^ 2 / K ^ 2 + V * (2 * qMax * C_Q) + V * κ * C_Q ^ 2 +
      2 * κ * qMax * (1 + qMax) ^ 2 *
        (C_S ^ 2 / K ^ 2 + V * C_Q * (4 * qMax + (2 * κ + 1) * C_Q));
    |zeroOrderQssaSolS K V κ' t - zeroOrderQssaSolS K V κ t - (κ' - κ) * qssaSensS K V κ t| ≤
      (M_R * K * (Real.exp ((1 / K) * T) - 1)) * (κ' - κ) ^ 2 := by
  intro qMax C_Q M_R
  have hκ'_nn : 0 ≤ κ' := hκ_lo.trans hκ'.1; have hκ0_nn : 0 ≤ κ := hκ_lo.trans hκ.1
  have hadm' : 0 < κ' ∨ m1 K 1 < V := hadm_lo.imp (fun h ↦ h.trans_le hκ'.1) id
  have hadm0 : 0 < κ ∨ m1 K 1 < V := hadm_lo.imp (fun h ↦ h.trans_le hκ.1) id
  have hqMax : 0 ≤ qMax := qssaRoot_nonneg K V κ_lo 1
  have hC_Q : 0 ≤ C_Q := by positivity
  have hM_R : 0 ≤ M_R := by positivity
  obtain ⟨hsol', hs'0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ'_nn hadm'
  obtain ⟨hsol0, hs0, _, _⟩ := isZeroOrderQSSASolution_zeroOrderQssaSol hK hV hκ0_nn hadm0
  have hsol_sens := isQssaKappaSensitivitySolution_qssaSens hK hV hκ0_nn hadm0
  let s₁ := zeroOrderQssaSolS K V κ'; let s₀ := zeroOrderQssaSolS K V κ
  let S := qssaSensS K V κ; let h := κ' - κ; let e : ℝ → ℝ := fun u ↦ s₁ u - s₀ u - h * S u
  have he_c : ContinuousOn e (Icc 0 T) :=
    ((hsol'.continuousOn_s.sub hsol0.continuousOn_s).mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul fun u hu ↦
        (hsol_sens.2.2 u hu.1).1.continuousWithinAt.mono Icc_subset_Ici_self)
  have he_d : ∀ u ∈ Ico 0 T, HasDerivWithinAt e
      ((-m1 K (s₁ u) + V * κ' * (qssaRoot K V κ' (s₁ u)) ^ 2) -
        (-m1 K (s₀ u) + V * κ * (qssaRoot K V κ (s₀ u)) ^ 2) -
        h * (-m1Deriv K (s₀ u) *
          ((2 * κ * qssaRoot K V κ (s₀ u) + 1 / (1 + qssaRoot K V κ (s₀ u)) ^ 2) /
            qssaMu κ (qssaRoot K V κ (s₀ u))) * S u +
          V * (qssaRoot K V κ (s₀ u)) ^ 2 *
            ((1 / (1 + qssaRoot K V κ (s₀ u)) ^ 2) /
              qssaMu κ (qssaRoot K V κ (s₀ u))))) (Ici u) u := fun u hu ↦
    (((hsol' u hu.1).1.sub (hsol0 u hu.1).1).sub
      ((hsol_sens.2.2 u hu.1).1.const_mul h)).mono (Ici_subset_Ici.mpr hu.1)
  have hbd : ∀ u ∈ Ico 0 T,
      ‖(-m1 K (s₁ u) + V * κ' * (qssaRoot K V κ' (s₁ u)) ^ 2) -
        (-m1 K (s₀ u) + V * κ * (qssaRoot K V κ (s₀ u)) ^ 2) -
        h * (-m1Deriv K (s₀ u) *
          ((2 * κ * qssaRoot K V κ (s₀ u) + 1 / (1 + qssaRoot K V κ (s₀ u)) ^ 2) /
            qssaMu κ (qssaRoot K V κ (s₀ u))) * S u +
          V * (qssaRoot K V κ (s₀ u)) ^ 2 *
            ((1 / (1 + qssaRoot K V κ (s₀ u)) ^ 2) /
              qssaMu κ (qssaRoot K V κ (s₀ u))))‖ ≤
        (1 / K) * ‖e u‖ + M_R * h ^ 2 := fun u hu ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨_, hs₁_pos, hs₁_le, hadm₁⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ'_nn hadm' hu.1
    obtain ⟨_, hs₀_pos, hs₀_le, hadm₀⟩ := zeroOrderQssaSolS_pos_and_le_one hK hV hκ0_nn hadm0 hu.1
    let q₁ := qssaRoot K V κ' (s₁ u); let q₀ := qssaRoot K V κ (s₀ u); let mu := qssaMu κ q₀
    have hq₁_nn := qssaRoot_nonneg K V κ' (s₁ u); have hq₀_nn := qssaRoot_nonneg K V κ (s₀ u)
    have hq₁_le : q₁ ≤ qMax := ((strictMonoOn_qssaRoot hK hV hκ'_nn).monotoneOn
      ⟨hs₁_pos.le, hadm₁⟩ ⟨zero_le_one, hadm'⟩ hs₁_le).trans
      (qssaRoot_antitone_kappa hK hV hκ_lo hκ'_nn hκ'.1 zero_le_one hadm_lo hadm')
    have hq₀_le : q₀ ≤ qMax := ((strictMonoOn_qssaRoot hK hV hκ0_nn).monotoneOn
      ⟨hs₀_pos.le, hadm₀⟩ ⟨zero_le_one, hadm0⟩ hs₀_le).trans
      (qssaRoot_antitone_kappa hK hV hκ_lo hκ0_nn hκ.1 zero_le_one hadm_lo hadm0)
    have hqsub := qssaRoot_sub_diff_bound hK hV hκ'_nn hκ0_nn hs₁_pos.le hs₀_pos.le
      hadm₁ hadm₀ hq₁_le hq₀_le
    have hs_u := hlip hκ' u (Ico_subset_Icc_self hu)
    have hq_u : |q₁ - q₀| ≤ C_Q * |h| := hqsub.2.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hs_u (by positivity : 0 ≤ (1 + qMax) ^ 2 / (K * V)))
      le_rfl).trans_eq (by dsimp only [C_Q]; ring))
    let eta := m1Deriv K (s₀ u) * ((2 * κ * q₀ + 1 / (1 + q₀) ^ 2) / mu)
    let remQ := (q₁ - q₀) - ((m1Deriv K (s₀ u) / (V * mu)) * (s₁ u - s₀ u) - 2 * q₀ ^ 2 / mu * h)
    have hsplit := qssa_quad_split (K := K) (κ := κ) (κ' := κ') (s₁ := s₁ u) (s₀ := s₀ u)
      (q₁ := q₁) (S := S u) hV (qssaMu_pos hκ0_nn hq₀_nn)
    have heta_nn : 0 ≤ eta := mul_nonneg (m1Deriv_pos hK (by linarith)).le
      (le_trans (by norm_num) (qssa_sensitivity_coeff_bounds hκ0_nn hq₀_nn).2.2.1.1)
    have heta_le : eta ≤ 1 / K := (mul_le_mul_of_nonneg_left
      (qssa_sensitivity_coeff_bounds hκ0_nn hq₀_nn).2.2.1.2 (m1Deriv_pos hK (by linarith)).le).trans
      (by linarith [m1Deriv_le_inv_K hK hs₀_pos.le])
    have h1 : |m1 K (s₁ u) - m1 K (s₀ u) - m1Deriv K (s₀ u) * (s₁ u - s₀ u)| ≤
        (C_S ^ 2 / K ^ 2) * h ^ 2 := by
      have hsq : (s₁ u - s₀ u) ^ 2 ≤ (C_S * |h|) ^ 2 := by
        rw [← sq_abs (s₁ u - s₀ u)]; exact pow_le_pow_left₀ (abs_nonneg _) hs_u 2
      exact ((m1_sub_m1Deriv_bound hK hs₁_pos.le hs₀_pos.le).trans
        (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by rw [mul_pow, sq_abs]; ring)
    have h2 : |V * h * (q₁ ^ 2 - q₀ ^ 2)| ≤ V * (2 * qMax * C_Q) * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hV, show q₁ ^ 2 - q₀ ^ 2 = (q₁ + q₀) * (q₁ - q₀) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hq₁_nn hq₀_nn)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (show q₁ + q₀ ≤ 2 * qMax by linarith) hq_u
        (abs_nonneg _) (by positivity)) (by positivity)).trans_eq (by rw [← sq_abs h]; ring)
    have h3 : |V * κ * (q₁ - q₀) ^ 2| ≤ V * κ * C_Q ^ 2 * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hV.le hκ0_nn), abs_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hq_u 2)
        (by positivity)).trans_eq (by rw [mul_pow, sq_abs]; ring)
    have h4 : |2 * V * κ * q₀ * remQ| ≤ 2 * κ * qMax * (1 + qMax) ^ 2 *
        (C_S ^ 2 / K ^ 2 + V * C_Q * (4 * qMax + (2 * κ + 1) * C_Q)) * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * V * κ * q₀ by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hq₀_le (by positivity))
        (qssa_remQ_bound hK hV hκ0_nn hq₁_nn hq₀_nn hq₁_le hq₀_le hs₁_pos.le hs₀_pos.le hC_Q
          hs_u hq_u hqsub.1) (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hV.ne']; ring)
    have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
      (abs_add_le (a + b + c) d).trans (add_le_add
        ((abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
    rw [show (-m1 K (s₁ u) + V * κ' * q₁ ^ 2) - (-m1 K (s₀ u) + V * κ * q₀ ^ 2) -
        h * (-m1Deriv K (s₀ u) * ((2 * κ * q₀ + 1 / (1 + q₀) ^ 2) / mu) * S u +
          V * q₀ ^ 2 * (1 / (1 + q₀) ^ 2 / mu)) =
      -eta * e u + (-(m1 K (s₁ u) - m1 K (s₀ u) - m1Deriv K (s₀ u) * (s₁ u - s₀ u)) +
        V * h * (q₁ ^ 2 - q₀ ^ 2) + V * κ * (q₁ - q₀) ^ 2 + 2 * V * κ * q₀ * remQ) from hsplit]
    have ha : |-eta * e u| ≤ (1 / K) * |e u| := by
      rw [abs_mul, abs_neg, abs_of_nonneg heta_nn]
      exact mul_le_mul_of_nonneg_right heta_le (abs_nonneg _)
    have hsum := htri4 (-(m1 K (s₁ u) - m1 K (s₀ u) - m1Deriv K (s₀ u) * (s₁ u - s₀ u)))
      (V * h * (q₁ ^ 2 - q₀ ^ 2)) (V * κ * (q₁ - q₀) ^ 2) (2 * V * κ * q₀ * remQ)
    rw [abs_neg] at hsum
    exact (abs_add_le (-eta * e u) _).trans
      (add_le_add ha (hsum.trans (by dsimp only [M_R]; linarith)))
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le he_c he_d
    (by simp [e, s₁, s₀, S, hs'0, hs0, hsol_sens.1] : ‖e 0‖ ≤ (0 : ℝ)) hbd t ht
  rw [Real.norm_eq_abs, sub_zero] at hgron
  exact hgron.trans ((gronwallBound_zero_le (div_pos one_pos hK)
    (mul_nonneg hM_R (sq_nonneg h)) ht.2).trans_eq (by field_simp [hK.ne']; ring))

/-- Genuine `κ`-differentiability within `[0, ∞)` of `zeroOrderQssaSolS`, `zeroOrderQssaSolP`, and
`zeroOrderQssaSolF` at any admissible `(K, V, κ)`:
1. `HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolS K V κ' t) (qssaSensS K V κ t) (Ici 0) κ`,
2. `HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (qssaSensP K V κ t) (Ici 0) κ`,
3. `HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolF K V κ' t) (-2 * qssaSensS K V κ t) (Ici 0) κ`. -/
theorem hasDerivWithinAt_zeroOrderQssaSol_kappa {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolS K V κ' t) (qssaSensS K V κ t) (Ici 0) κ ∧
    HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (qssaSensP K V κ t) (Ici 0) κ ∧
    HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolF K V κ' t) (-2 * qssaSensS K V κ t) (Ici 0) κ := by
  let κ_lo : ℝ := κ / 2; let κ_hi : ℝ := κ + 1
  have hκ_lo : 0 ≤ κ_lo := by positivity
  have hadm_lo : 0 < κ_lo ∨ m1 K 1 < V := hadm.imp (fun h ↦ half_pos h) id
  have hκ_mem : κ ∈ Icc κ_lo κ_hi :=
    ⟨by dsimp only [κ_lo]; linarith, by dsimp only [κ_hi]; linarith⟩
  let T : ℝ := max t 1
  obtain ⟨hC_S, hlip⟩ := zeroOrderQssaSolS_lip_kappa hK hV hκ_lo hadm_lo hκ_mem
    (zero_le_one.trans (le_max_right t 1))
  have hmem : Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ := nhdsWithin_Icc_kappa_mem hκ rfl rfl
  have hs_deriv : HasDerivWithinAt (fun κ' ↦ zeroOrderQssaSolS K V κ' t)
      (qssaSensS K V κ t) (Ici 0) κ :=
    hasDerivWithinAt_of_quad_bound hmem fun κ' hκ' ↦
      zeroOrderQssaSolS_quad_kappa hK hV hκ_lo hadm_lo hκ_mem hC_S hlip hκ' ⟨ht, le_max_left t 1⟩
  have hev_p : (fun κ' ↦ zeroOrderQssaSolP K V κ' t) =ᶠ[𝓝[Ici 0] κ]
      fun κ' ↦ 1 - zeroOrderQssaSolS K V κ' t :=
    mem_of_superset hmem fun κ' hκ' ↦ zeroOrderQssaSolP_eq_one_sub_s hK hV (hκ_lo.trans hκ'.1)
      (hadm_lo.imp (fun h ↦ h.trans_le hκ'.1) id) ht
  have hev_f : (fun κ' ↦ zeroOrderQssaSolF K V κ' t) =ᶠ[𝓝[Ici 0] κ]
      fun κ' ↦ 2 - 2 * zeroOrderQssaSolS K V κ' t :=
    mem_of_superset hmem fun κ' hκ' ↦ zeroOrderQssaSolF_eq_two_sub_two_s hK hV (hκ_lo.trans hκ'.1)
      (hadm_lo.imp (fun h ↦ h.trans_le hκ'.1) id) ht
  exact ⟨hs_deriv,
    (((hasDerivWithinAt_const κ (Ici 0) 1).sub hs_deriv).congr_of_eventuallyEq
      hev_p (zeroOrderQssaSolP_eq_one_sub_s hK hV hκ hadm ht)).congr_deriv
        (by rw [qssaSensP_def]; ring),
    (((hasDerivWithinAt_const κ (Ici 0) 2).sub (hs_deriv.const_mul 2)).congr_of_eventuallyEq
      hev_f (zeroOrderQssaSolF_eq_two_sub_two_s hK hV hκ hadm ht)).congr_deriv (by ring)⟩

/-- Two-sided genuine `κ`-differentiability of `zeroOrderQssaSolS`, `zeroOrderQssaSolP`, and
`zeroOrderQssaSolF` at any `0 < κ`. -/
theorem hasDerivAt_zeroOrderQssaSol_kappa {K V κ : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun κ' ↦ zeroOrderQssaSolS K V κ' t) (qssaSensS K V κ t) κ ∧
    HasDerivAt (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (qssaSensP K V κ t) κ ∧
    HasDerivAt (fun κ' ↦ zeroOrderQssaSolF K V κ' t) (-2 * qssaSensS K V κ t) κ :=
  have ⟨hs, hp, hf⟩ := hasDerivWithinAt_zeroOrderQssaSol_kappa hK hV hκ.le (Or.inl hκ) ht
  ⟨hs.hasDerivAt (Ici_mem_nhds hκ), hp.hasDerivAt (Ici_mem_nhds hκ),
    hf.hasDerivAt (Ici_mem_nhds hκ)⟩


end Papers.arxiv_2209_06667
end
