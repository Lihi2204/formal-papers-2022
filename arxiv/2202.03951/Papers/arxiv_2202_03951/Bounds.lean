module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "On Sibson's $\alpha$-Mutual Information", arXiv:2202.03951
   (v1), https://arxiv.org/abs/2202.03951. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03951.Defs
public import PaperLib.MeasureTheory.Integral.ReverseHolder
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Basic

/-!
# Expectation and Event Bounds via Sibson $\alpha$-Mutual Information (`arXiv:2202.03951v1`)

This module formalizes Section V ("Bound", `conference_041818.tex:354-419`) of Amedeo Roberto
Esposito, Adrien Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual Information"*
(`arXiv:2202.03951v1`), under standard Lean axioms on canonical `Mathlib` and `PaperLib`
measure-theoretic carriers:

- **Theorem 4**: iterated Reverse Hölder expectation lower bound in
  both extended nonnegative (`ℝ≥0∞`) and guarded Bochner (`ℝ`) forms.
- **Corollary 1**: unified expectation lower bound for
  $\alpha < 1$, $\alpha \ne 0$ with Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$
  ($\frac{1}{\alpha} + \frac{1}{\beta} = 1$), the $\beta' \to -\infty$ ($\alpha' \to 1^-$) limit
  step, the zero-floor degeneracy remark for indicator functions when $0 < \alpha < 1$, and a
  counterexample refuting the inverted prose expression $\beta = \frac{\alpha - 1}{\alpha}$ at
  $\alpha = -1$.
- **Corollary 2**: event-probability multiplicative and
  exponential lower bounds (Equations (29)–(30)) for $\alpha < 0$, together with the
  $\alpha = -\infty$ maximal-cost leakage bounds (Equations (31)–(32)).
- **Corollary 3**: expectation upper bound for $\alpha > 1$ with
  Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$, together with a counterexample refuting
  the inverted prose expression $\beta = \frac{\alpha - 1}{\alpha}$ at $\alpha = 2$.

Section VI ("Bayesian Risk", `conference_041818.tex:420-461`) is formalized in the companion leaf
`Papers.arxiv_2202_03951.BayesianRisk`.

## Main declarations

- `Papers.arxiv_2202_03951.lintegral_joint_ge_double_reverseHolder`,
  `Papers.arxiv_2202_03951.lintegral_rv_ge_double_reverseHolder`,
  `Papers.arxiv_2202_03951.integral_rv_ge_double_reverseHolder`: Theorem 4.
- `Papers.arxiv_2202_03951.lintegral_joint_ge_essInf_mul_exp_realSibsonMI`,
  `Papers.arxiv_2202_03951.lintegral_rv_ge_essInf_mul_exp_rvRealSibsonMI`,
  `Papers.arxiv_2202_03951.tendsto_rpow_lintegral_atBot_essInf`,
  `Papers.arxiv_2202_03951.essInf_indicator_rpow_eq_zero_of_pos_lt_one`,
  `Papers.arxiv_2202_03951.corollary1_beta_inversion_counterexample`: Corollary 1, limit step,
  indicator degeneracy remark, and exponent-inversion counterexample.
- `Papers.arxiv_2202_03951.measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI`,
  `Papers.arxiv_2202_03951.measure_joint_ge_exp_sub_negSibsonMI`,
  `Papers.arxiv_2202_03951.measure_joint_ge_iInf_rpow_mul_exp_negSibsonMI`,
  `Papers.arxiv_2202_03951.lintegral_joint_ge_essInf_mul_exp_maximalCostLeakage`,
  `Papers.arxiv_2202_03951.measure_joint_ge_essInf_mul_exp_negInftySibsonMI`,
  `Papers.arxiv_2202_03951.measure_joint_ge_essInf_mul_exp_maximalCostLeakage`: Corollary 2.
- `Papers.arxiv_2202_03951.lintegral_joint_le_essSup_mul_exp_posSibsonMI`,
  `Papers.arxiv_2202_03951.lintegral_rv_le_essSup_mul_exp_rvPosSibsonMI`,
  `Papers.arxiv_2202_03951.corollary3_beta_inversion_counterexample`: Corollary 3 and
  exponent-inversion counterexample.

## Source correspondence

- Theorem 4,  (`conference_041818.tex:355-370`).
- Corollary 1,  and following remark
  (`conference_041818.tex:371-379`).
- Corollary 2,  (`conference_041818.tex:379-389`).
- Table I, , and Corollary 3,
  (`conference_041818.tex:390-416`).

## Formalization Notes

In the prose statements of Corollary 1 (`conference_041818.tex:373`) and Corollary 3
(`conference_041818.tex:412`), $\beta$ is written as $\frac{\alpha - 1}{\alpha}$ instead of the
Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$ ($\frac{1}{\alpha} + \frac{1}{\beta} = 1$,
so $\frac{1}{\beta} = \frac{\alpha - 1}{\alpha}$) inherited from Theorem 4 and used throughout
Table I (`conference_041818.tex:400`) and Equations (30), (37), and (40). Both counterexamples
(`corollary1_beta_inversion_counterexample` and `corollary3_beta_inversion_counterexample`) are
proved below; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_03951

/-! ### Internal helpers for conjugate exponents, product slices, and Sibson partition integrals -/

section Helpers

private noncomputable def ennrealRpowOrderIso (c : ℝ) (hc : 0 < c) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := x ^ c
  invFun x := x ^ c⁻¹
  left_inv x := by dsimp only; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hc.ne', ENNReal.rpow_one]
  right_inv x := by dsimp only; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hc.ne', ENNReal.rpow_one]
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have h' := ENNReal.rpow_le_rpow h (inv_nonneg.2 hc.le)
      simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hc.ne'] using h'
    · exact fun h ↦ ENNReal.rpow_le_rpow h hc.le

private lemma ennreal_rpow_essInf {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (g : Y → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    essInf g μ ^ c = essInf (fun y ↦ g y ^ c) μ :=
  (ennrealRpowOrderIso c hc).essInf_apply g μ

private lemma conj_inv_add_inv {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    α⁻¹ + (α / (α - 1))⁻¹ = 1 := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
  rw [inv_div]
  field_simp [hα₀, hsub]
  ring

private lemma holderConjugate_conj_of_one_lt {α : ℝ} (hα : 1 < α) :
    (α / (α - 1)).HolderConjugate α := by
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have h1 : 1 < α / (α - 1) := by rw [one_lt_div hsub]; linarith
  refine Real.holderConjugate_iff.2 ⟨h1, ?_⟩
  have h := conj_inv_add_inv (zero_lt_one.trans hα).ne' hα.ne'
  linarith

private lemma ereal_le_coe_toENNReal (x : EReal) : x ≤ (x.toENNReal : EReal) := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (EReal.coe_ennreal_nonneg _)
  · rw [EReal.coe_toENNReal hx]

private lemma ereal_neg_nonpos_of_nonneg {x : EReal} (hx : 0 ≤ x) : -x ≤ 0 := by
  rw [← neg_zero, EReal.neg_le_neg_iff]
  exact hx

private lemma ereal_coe_mul_mono {c : ℝ} (hc : 0 ≤ c) {u v : EReal} (huv : u ≤ v) :
    (c : EReal) * u ≤ (c : EReal) * v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  induction u with
  | bot => rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  | coe r =>
    induction v with
    | bot => exact absurd huv (by simp)
    | coe s =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 huv) hc
    | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
  | top => rw [top_unique huv]

private lemma ereal_coe_mul_anti {c : ℝ} (hc : c < 0) {u v : EReal} (huv : u ≤ v) :
    (c : EReal) * v ≤ (c : EReal) * u := by
  have hneg : 0 < -c := neg_pos.2 hc
  have h_eq : ∀ x : EReal, ((-c : ℝ) : EReal) * x = -((c : EReal) * x) := fun x ↦ by
    induction x <;> simp [EReal.coe_mul_bot_of_pos hneg, EReal.coe_mul_top_of_pos hneg,
      EReal.coe_mul_bot_of_neg hc, EReal.coe_mul_top_of_neg hc, ← EReal.coe_mul, ← EReal.coe_neg]
  have h1 := ereal_coe_mul_mono hneg.le huv
  rwa [h_eq u, h_eq v, EReal.neg_le_neg_iff] at h1

private lemma ereal_coe_mul_neg (c : ℝ) (x : EReal) :
    (c : EReal) * (-x) = -((c : EReal) * x) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · induction x <;> simp [EReal.coe_mul_top_of_neg hc, EReal.coe_mul_bot_of_neg hc,
      ← EReal.coe_neg, ← EReal.coe_mul]
  · simp
  · induction x <;> simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc,
      ← EReal.coe_neg, ← EReal.coe_mul]

private lemma ereal_coe_mul_coe_mul (a b : ℝ) (x : EReal) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a : EReal) * ((b : EReal) * x) = ((a * b : ℝ) : EReal) * x := by
  induction x with
  | bot =>
    rcases lt_or_gt_of_ne ha with halt | hagt <;> rcases lt_or_gt_of_ne hb with hblt | hbgt
    · rw [EReal.coe_mul_bot_of_neg hblt, EReal.coe_mul_top_of_neg halt,
        EReal.coe_mul_bot_of_pos (mul_pos_of_neg_of_neg halt hblt)]
    · rw [EReal.coe_mul_bot_of_pos hbgt, EReal.coe_mul_bot_of_neg halt,
        EReal.coe_mul_bot_of_neg (mul_neg_of_neg_of_pos halt hbgt)]
    · rw [EReal.coe_mul_bot_of_neg hblt, EReal.coe_mul_top_of_pos hagt,
        EReal.coe_mul_bot_of_neg (mul_neg_of_pos_of_neg hagt hblt)]
    · rw [EReal.coe_mul_bot_of_pos hbgt, EReal.coe_mul_bot_of_pos hagt,
        EReal.coe_mul_bot_of_pos (mul_pos hagt hbgt)]
  | coe r => simp only [← EReal.coe_mul, mul_assoc]
  | top =>
    rcases lt_or_gt_of_ne ha with halt | hagt <;> rcases lt_or_gt_of_ne hb with hblt | hbgt
    · rw [EReal.coe_mul_top_of_neg hblt, EReal.coe_mul_bot_of_neg halt,
        EReal.coe_mul_top_of_pos (mul_pos_of_neg_of_neg halt hblt)]
    · rw [EReal.coe_mul_top_of_pos hbgt, EReal.coe_mul_top_of_neg halt,
        EReal.coe_mul_top_of_neg (mul_neg_of_neg_of_pos halt hbgt)]
    · rw [EReal.coe_mul_top_of_neg hblt, EReal.coe_mul_bot_of_pos hagt,
        EReal.coe_mul_top_of_neg (mul_neg_of_pos_of_neg hagt hblt)]
    · rw [EReal.coe_mul_top_of_pos hbgt, EReal.coe_mul_top_of_pos hagt,
        EReal.coe_mul_top_of_pos (mul_pos hagt hbgt)]

private lemma ennreal_mul_rpow_of_pos_ne_top (a : ℝ≥0∞) {b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb_top : b ≠ ∞)
    (r : ℝ) : (a * b) ^ r = a ^ r * b ^ r := by
  rcases le_or_gt 0 r with hr | hr
  · exact ENNReal.mul_rpow_of_nonneg a b hr
  · have hb_r_pos : b ^ r ≠ 0 := fun h0 ↦ by
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    rcases eq_or_ne a 0 with rfl | ha₀
    · rw [zero_mul, ENNReal.zero_rpow_of_neg hr, ENNReal.top_mul hb_r_pos]
    rcases eq_or_ne a ∞ with rfl | ha_top
    · rw [ENNReal.top_mul hb₀, ENNReal.top_rpow_of_neg hr, zero_mul]
    exact ENNReal.mul_rpow_of_ne_top ha_top hb_top r

private lemma ae_slice_of_ae_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f g : X × Y → ℝ≥0∞} (hfg : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ y ∂ν, (fun x ↦ f (x, y)) =ᵐ[μ] (fun x ↦ g (x, y)) := by
  let N : Set (X × Y) := toMeasurable (μ.prod ν) {p | f p ≠ g p}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : (μ.prod ν) N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hfg
  have hN_ae : ∀ᵐ p ∂(μ.prod ν), p ∉ N :=
    ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hN_null)
  have h2 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∉ N :=
    (Measure.ae_ae_comm hN_meas.compl).1 (Measure.ae_ae_of_ae_prod hN_ae)
  exact h2.mono fun y hy ↦ hy.mono fun x hx ↦
    by_contra fun hne ↦ hx (subset_toMeasurable _ _ hne)

private noncomputable def sibsonZ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ) (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ y, (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ α⁻¹ ∂PXY.snd

/-- Unified dominating-measure decomposition for `PXY` and `PX × QY` with respect to
`PX × (PY + QY)`, shared across all three regimes $\alpha < 0$, $0 < \alpha < 1$, and $\alpha > 1$.
-/
private lemma sibsonZ_dominating_decomp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) (QY : Measure Y) [IsProbabilityMeasure QY]
    {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    let PX := PXY.fst
    let PY := PXY.snd
    let ν₀ := PY + QY
    let ρ := PX.prod ν₀
    let pY := PY.rnDeriv ν₀
    let qY := QY.rnDeriv ν₀
    let r := PXY.rnDeriv (PX.prod PY)
    let F := fun y : Y ↦ ∫⁻ x, (r (x, y) * pY y) ^ α ∂PX
    let G := fun y : Y ↦ qY y ^ (1 - α)
    PXY ≪ ρ ∧ PX.prod QY ≪ ρ ∧
      PX.prod QY = ρ.withDensity (fun z ↦ qY z.2) ∧
      (PXY.rnDeriv ρ =ᵐ[ρ] fun z ↦ r z * pY z.2) ∧
      ((PX.prod QY).rnDeriv ρ =ᵐ[ρ] fun z ↦ qY z.2) ∧
      Measurable F ∧ Measurable G ∧
      (∫⁻ z, (r z * pY z.2) ^ α * qY z.2 ^ (1 - α) ∂ρ = ∫⁻ y, F y * G y ∂ν₀) ∧
      (∫⁻ y, G y ^ (1 - α)⁻¹ ∂ν₀) ^ (1 - α) = 1 ∧
      (∫⁻ y, F y ^ α⁻¹ ∂ν₀ = sibsonZ α PXY) := by
  intro PX PY ν₀ ρ pY qY r F G
  have hPY_ν₀ : PY ≪ ν₀ := fun s hs ↦ (add_eq_zero.1 hs).1
  have hQY_ν₀ : QY ≪ ν₀ := fun s hs ↦ (add_eq_zero.1 hs).2
  have hpY_meas : Measurable pY := PY.measurable_rnDeriv ν₀
  have hqY_meas : Measurable qY := QY.measurable_rnDeriv ν₀
  have hr_meas : Measurable r := PXY.measurable_rnDeriv (PX.prod PY)
  have hPXPY_eq : PX.prod PY = ρ.withDensity (fun z ↦ pY z.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq PY ν₀ hPY_ν₀]
    exact prod_withDensity_right hpY_meas
  have hPXQY_eq : PX.prod QY = ρ.withDensity (fun z ↦ qY z.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq QY ν₀ hQY_ν₀]
    exact prod_withDensity_right hqY_meas
  have hPXPY_ρ : PX.prod PY ≪ ρ := hPXPY_eq ▸ withDensity_absolutelyContinuous ρ _
  have hPXQY_ρ : PX.prod QY ≪ ρ := hPXQY_eq ▸ withDensity_absolutelyContinuous ρ _
  have hPXY_ρ : PXY ≪ ρ := h_ac.trans hPXPY_ρ
  have hrn_QY : (PX.prod QY).rnDeriv ρ =ᵐ[ρ] fun z ↦ qY z.2 := by
    rw [hPXQY_eq]; exact Measure.rnDeriv_withDensity ρ (hqY_meas.comp measurable_snd)
  have hrn_PY : (PX.prod PY).rnDeriv ρ =ᵐ[ρ] fun z ↦ pY z.2 := by
    rw [hPXPY_eq]; exact Measure.rnDeriv_withDensity ρ (hpY_meas.comp measurable_snd)
  have hrn_PXY : PXY.rnDeriv ρ =ᵐ[ρ] fun z ↦ r z * pY z.2 := by
    have hmul := (Measure.rnDeriv_mul_rnDeriv (κ := ρ) h_ac).symm
    filter_upwards [hmul, hrn_PY] with z hz₁ hz₂
    rw [hz₁, Pi.mul_apply, hz₂]
  have hF_meas : Measurable F :=
    ((hr_meas.mul (hpY_meas.comp measurable_snd)).pow_const α).lintegral_prod_left'
  have hG_meas : Measurable G := hqY_meas.pow_const (1 - α)
  have hprod : ∫⁻ z, (r z * pY z.2) ^ α * qY z.2 ^ (1 - α) ∂ρ = ∫⁻ y, F y * G y ∂ν₀ := by
    change ∫⁻ z, (r z * pY z.2) ^ α * qY z.2 ^ (1 - α) ∂(PX.prod ν₀) = ∫⁻ y, F y * G y ∂ν₀
    rw [lintegral_prod_symm (fun z : X × Y ↦ (r z * pY z.2) ^ α * qY z.2 ^ (1 - α))
      (((hr_meas.mul (hpY_meas.comp measurable_snd)).pow_const α).mul
        ((hqY_meas.comp measurable_snd).pow_const (1 - α))).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    dsimp only
    exact lintegral_mul_const (G y)
      (((hr_meas.comp measurable_prodMk_right).mul measurable_const).pow_const α)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα₁.symm
  have hG_int : (∫⁻ y, G y ^ (1 - α)⁻¹ ∂ν₀) ^ (1 - α) = 1 := by
    have hG_pow : ∀ y, G y ^ (1 - α)⁻¹ = qY y := fun y ↦ by
      dsimp [G]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1α, ENNReal.rpow_one]
    simp_rw [hG_pow]
    rw [Measure.lintegral_rnDeriv hQY_ν₀, measure_univ, ENNReal.one_rpow]
  have hpY_lt_top : ∀ᵐ y ∂ν₀, pY y < ∞ := by
    refine ae_lt_top hpY_meas ?_
    rw [Measure.lintegral_rnDeriv hPY_ν₀, measure_univ]
    exact ENNReal.one_ne_top
  have hF_int : ∫⁻ y, F y ^ α⁻¹ ∂ν₀ = sibsonZ α PXY := by
    have hF_ae : (fun y ↦ F y ^ α⁻¹) =ᵐ[ν₀]
        fun y ↦ pY y * (∫⁻ x, r (x, y) ^ α ∂PX) ^ α⁻¹ := by
      filter_upwards [hpY_lt_top] with y hy_top
      rcases eq_or_ne (pY y) 0 with hy0 | hy0
      · rcases lt_or_gt_of_ne hα₀ with hneg | hpos
        · have hF_top : F y = ∞ := by
            dsimp [F]
            simp_rw [hy0, mul_zero, ENNReal.zero_rpow_of_neg hneg, lintegral_const, measure_univ,
              mul_one]
          rw [hF_top, hy0, zero_mul, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hneg)]
        · have hF_zero : F y = 0 := by
            dsimp [F]; simp_rw [hy0, mul_zero, ENNReal.zero_rpow_of_pos hpos, lintegral_zero]
          rw [hF_zero, hy0, zero_mul, ENNReal.zero_rpow_of_pos (inv_pos.2 hpos)]
      · have hF_val : F y = (∫⁻ x, r (x, y) ^ α ∂PX) * pY y ^ α := by
          dsimp [F]
          simp_rw [ennreal_mul_rpow_of_pos_ne_top _ hy0 hy_top.ne α]
          exact lintegral_mul_const _ ((hr_meas.comp measurable_prodMk_right).pow_const α)
        have hpYα_pos : pY y ^ α ≠ 0 := fun h0 ↦ by
          rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hy0 h1
          · exact hy_top.ne h1
        have hpYα_top : pY y ^ α ≠ ∞ := fun htop ↦ by
          rcases ENNReal.rpow_eq_top_iff.1 htop with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hy0 h1
          · exact hy_top.ne h1
        rw [hF_val, ennreal_mul_rpow_of_pos_ne_top _ hpYα_pos hpYα_top α⁻¹,
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀, ENNReal.rpow_one, mul_comm]
    rw [lintegral_congr_ae hF_ae]
    exact lintegral_rnDeriv_mul hPY_ν₀
      ((hr_meas.pow_const α).lintegral_prod_left'.pow_const α⁻¹).aemeasurable
  exact ⟨hPXY_ρ, hPXQY_ρ, hPXQY_eq, hrn_PXY, hrn_QY, hF_meas, hG_meas, hprod, hG_int, hF_int⟩

private lemma exp_neg_mul_negSibsonMI_le_sibsonZ {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0) :
    EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMI α PXY : EReal)) ≤
      sibsonZ α PXY := by
  have hsub : α - 1 < 0 := by linarith
  have hc_pos : 0 < (α - 1) / α := div_pos_of_neg_of_neg hsub hα
  have hH_all : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      sibsonZ α PXY ^ α ≤ negHellingerIntegral α PXY (PXY.fst.prod QY) := by
    intro QY hQY
    have : IsProbabilityMeasure QY := hQY
    obtain ⟨hPXY_ρ, hPXQY_ρ, _, hrn_PXY, hrn_QY, hF_meas, hG_meas, hprod, hG_int, hF_int⟩ :=
      sibsonZ_dominating_decomp PXY h_ac QY hα.ne (by linarith)
    have hH_eq := (negHellingerIntegral_eq_lintegral_rnDeriv_mul hPXY_ρ hPXQY_ρ hα).trans
      ((lintegral_congr_ae
        (by filter_upwards [hrn_PXY, hrn_QY] with z hz₁ hz₂; rw [hz₁, hz₂])).trans hprod)
    have hconj : (α⁻¹)⁻¹ + ((1 - α)⁻¹)⁻¹ = 1 := by simp
    have hrh := lintegral_rpow_mul_lintegral_rpow_le (PXY.snd + QY) hF_meas.aemeasurable
      hG_meas.aemeasurable (inv_ne_zero hα.ne) ((inv_lt_zero.2 hα).trans zero_lt_one) hconj
    rw [inv_inv, inv_inv, hF_int, hG_int, mul_one, ← hH_eq] at hrh
    exact hrh
  have h_sup : sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
      {QY : Measure Y | IsProbabilityMeasure QY}) ≤
      ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) := by
    refine sSup_le ?_
    rintro _ ⟨QY, hQY, rfl⟩
    dsimp only
    have hlog : ((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) ≤
        ENNReal.log (negHellingerIntegral α PXY (PXY.fst.prod QY)) := by
      rw [← ENNReal.log_rpow]; exact ENNReal.log_monotone (hH_all QY hQY)
    rw [negRenyiDiv_def]
    calc (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (negHellingerIntegral α PXY (PXY.fst.prod QY))
        ≤ (((α - 1)⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) :=
          ereal_coe_mul_anti (inv_lt_zero.2 hsub) hlog
      _ = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) := by
          rw [ereal_coe_mul_coe_mul _ _ _ (inv_ne_zero hsub.ne) hα.ne, inv_mul_eq_div]
  rw [← neg_coe_negSibsonMI_eq_sSup hα PXY] at h_sup
  have h_mul : (((α - 1) / α : ℝ) : EReal) * (-(negSibsonMI α PXY : EReal)) ≤
      ENNReal.log (sibsonZ α PXY) := by
    calc (((α - 1) / α : ℝ) : EReal) * (-(negSibsonMI α PXY : EReal))
        ≤ (((α - 1) / α : ℝ) : EReal) *
            (((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) :=
          ereal_coe_mul_mono hc_pos.le h_sup
      _ = ENNReal.log (sibsonZ α PXY) := by
          rw [ereal_coe_mul_coe_mul _ _ _ hc_pos.ne' (div_ne_zero hα.ne hsub.ne),
            div_mul_div_cancel₀ hα.ne, div_self hsub.ne, EReal.coe_one, one_mul]
  have h_eq : -(((α - 1) / α : ℝ) : EReal) * (negSibsonMI α PXY : EReal) =
      (((α - 1) / α : ℝ) : EReal) * (-(negSibsonMI α PXY : EReal)) := by
    rw [EReal.neg_mul, ereal_coe_mul_neg]
  rw [h_eq, ← ENNReal.exp_log (sibsonZ α PXY)]
  exact EReal.exp_monotone h_mul

private lemma le_posSibsonMI_of_forall {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℝ≥0∞) (PXY : Measure (X × Y)) (b : EReal)
    (hb : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      b ≤ (renyiDiv α PXY (PXY.fst.prod QY) : EReal)) :
    b ≤ (posSibsonMI α PXY : EReal) := by
  rw [posSibsonMI_def]
  rcases le_or_gt b 0 with hle0 | hgt0
  · exact hle0.trans (EReal.coe_ennreal_nonneg _)
  rw [← EReal.coe_toENNReal hgt0.le, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine le_sInf ?_
  rintro _ ⟨QY, hQY, rfl⟩
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hb QY hQY)

private lemma exp_mul_posSibsonMI_le_sibsonZ_of_pos_lt_one {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) *
      (posSibsonMI (ENNReal.ofReal α) PXY : EReal)) ≤ sibsonZ α PXY := by
  have hsub : α - 1 < 0 := sub_lt_zero.2 hα₁
  have hc_neg : (α - 1) / α < 0 := div_neg_of_neg_of_pos hsub hα₀
  have hH_all : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      hellingerIntegral α PXY (PXY.fst.prod QY) ≤ sibsonZ α PXY ^ α := by
    intro QY hQY
    have : IsProbabilityMeasure QY := hQY
    obtain ⟨_, hPXQY_ρ, _, hrn_PXY, hrn_QY, hF_meas, hG_meas, hprod, hG_int, hF_int⟩ :=
      sibsonZ_dominating_decomp PXY h_ac QY hα₀.ne' hα₁.ne
    have hH_eq := (hellingerIntegral_eq_lintegral_rnDeriv_mul hPXQY_ρ hα₀ hα₁).trans
      ((lintegral_congr_ae
        (by filter_upwards [hrn_PXY, hrn_QY] with z hz₁ hz₂; rw [hz₁, hz₂])).trans hprod)
    have hpq : (α⁻¹).HolderConjugate ((1 - α)⁻¹) :=
      Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ hα₀).2 hα₁, by simp⟩
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (PXY.snd + QY) hpq
      hF_meas.aemeasurable hG_meas.aemeasurable
    simp only [Pi.mul_apply, one_div, inv_inv, hF_int, hG_int, mul_one, ← hH_eq] at hhold
    exact hhold
  have h_inf : ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) ≤
      (posSibsonMI (ENNReal.ofReal α) PXY : EReal) :=
    le_posSibsonMI_of_forall _ PXY _ fun QY hQY ↦ by
      have hlog : ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY)) ≤
          ((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) := by
        rw [← ENNReal.log_rpow]; exact ENNReal.log_monotone (hH_all QY hQY)
      rw [renyiDiv_ofReal hα₀ hα₁.ne]
      refine (?_ : _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY))).trans
        (ereal_le_coe_toENNReal _)
      calc ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)
          = (((α - 1)⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) := by
            rw [ereal_coe_mul_coe_mul _ _ _ (inv_ne_zero hsub.ne) hα₀.ne', inv_mul_eq_div]
        _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) *
              ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY)) :=
            ereal_coe_mul_anti (inv_lt_zero.2 hsub) hlog
  have h_mul : (((α - 1) / α : ℝ) : EReal) * (posSibsonMI (ENNReal.ofReal α) PXY : EReal) ≤
      ENNReal.log (sibsonZ α PXY) := by
    calc (((α - 1) / α : ℝ) : EReal) * (posSibsonMI (ENNReal.ofReal α) PXY : EReal)
        ≤ (((α - 1) / α : ℝ) : EReal) *
            (((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) :=
          ereal_coe_mul_anti hc_neg h_inf
      _ = ENNReal.log (sibsonZ α PXY) := by
          rw [ereal_coe_mul_coe_mul _ _ _ hc_neg.ne (div_ne_zero hα₀.ne' hsub.ne),
            div_mul_div_cancel₀ hα₀.ne', div_self hsub.ne, EReal.coe_one, one_mul]
  rw [← ENNReal.exp_log (sibsonZ α PXY)]
  exact EReal.exp_monotone h_mul

private lemma sibsonZ_le_exp_mul_posSibsonMI_of_one_lt {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : 1 < α) :
    sibsonZ α PXY ≤ EReal.exp ((((α - 1) / α : ℝ) : EReal) *
      (posSibsonMI (ENNReal.ofReal α) PXY : EReal)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hc_pos : 0 < (α - 1) / α := div_pos hsub hα₀
  have hH_all : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      sibsonZ α PXY ^ α ≤ hellingerIntegral α PXY (PXY.fst.prod QY) := by
    intro QY hQY
    have : IsProbabilityMeasure QY := hQY
    by_cases h_ac_Q : PXY ≪ PXY.fst.prod QY
    swap
    · rw [hellingerIntegral_of_one_lt_of_not_ac hα h_ac_Q]; exact le_top
    obtain ⟨_, _, hPXQY_eq, hrn_PXY, hrn_QY, hF_meas, hG_meas, hprod, hG_int, hF_int⟩ :=
      sibsonZ_dominating_decomp PXY h_ac QY hα₀.ne' hα.ne'
    set ν₀ := PXY.snd + QY
    set ρ := PXY.fst.prod ν₀
    set qY := QY.rnDeriv ν₀
    have hqY_meas : Measurable qY := QY.measurable_rnDeriv ν₀
    have hQY_ν₀ : QY ≪ ν₀ := fun s hs ↦ (add_eq_zero.1 hs).2
    set rQ := PXY.rnDeriv (PXY.fst.prod QY)
    have hrQ_meas : Measurable rQ := PXY.measurable_rnDeriv (PXY.fst.prod QY)
    have hrn_PXY_QY : PXY.rnDeriv ρ =ᵐ[ρ] fun z ↦ rQ z * qY z.2 := by
      have hmul := (Measure.rnDeriv_mul_rnDeriv (κ := ρ) h_ac_Q).symm
      filter_upwards [hmul, hrn_QY] with z hz₁ hz₂
      rw [hz₁, Pi.mul_apply, hz₂]
    have hqY_lt_top : ∀ᵐ z ∂ρ, qY z.2 < ∞ := by
      refine ae_lt_top (hqY_meas.comp measurable_snd) ?_
      have h1 : ∫⁻ z, qY z.2 ∂(PXY.fst.prod ν₀) = 1 := by
        rw [lintegral_prod_symm (fun z : X × Y ↦ qY z.2)
          (hqY_meas.comp measurable_snd).aemeasurable]
        dsimp only
        simp_rw [lintegral_const, measure_univ, mul_one]
        exact (Measure.lintegral_rnDeriv hQY_ν₀).trans measure_univ
      change (∫⁻ z, qY z.2 ∂(PXY.fst.prod ν₀)) ≠ ∞
      rw [h1]
      exact ENNReal.one_ne_top
    have hH_step : ∫⁻ z, rQ z ^ α ∂(PXY.fst.prod QY) =
        ∫⁻ z, (PXY.rnDeriv (PXY.fst.prod PXY.snd) z * PXY.snd.rnDeriv ν₀ z.2) ^ α *
          qY z.2 ^ (1 - α) ∂ρ := by
      have hq_snd : Measurable (fun z : X × Y ↦ qY z.2) := hqY_meas.comp measurable_snd
      have hrQ_pow : Measurable (fun z : X × Y ↦ rQ z ^ α) := hrQ_meas.pow_const α
      rw [hPXQY_eq, lintegral_withDensity_eq_lintegral_mul ρ hq_snd hrQ_pow]
      refine lintegral_congr_ae ?_
      filter_upwards [hrn_PXY, hrn_PXY_QY, hqY_lt_top] with z hz₁ hz₂ hq_top
      rw [Pi.mul_apply, ← hz₁, hz₂]
      rcases eq_or_ne (qY z.2) 0 with hq0 | hq0
      · rw [hq0, zero_mul, mul_zero, ENNReal.zero_rpow_of_pos hα₀, zero_mul]
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc,
          ← ENNReal.rpow_add _ _ hq0 hq_top.ne, add_sub_cancel, ENNReal.rpow_one, mul_comm]
    have hH_eq := ((hellingerIntegral_of_one_lt_of_ac hα h_ac_Q).trans hH_step).trans hprod
    have hconj : (α⁻¹)⁻¹ + ((1 - α)⁻¹)⁻¹ = 1 := by simp
    have hrh := lintegral_rpow_mul_lintegral_rpow_le ν₀ hF_meas.aemeasurable
      hG_meas.aemeasurable (inv_ne_zero hα₀.ne') (inv_lt_one_of_one_lt₀ hα) hconj
    rw [inv_inv, inv_inv, hF_int, hG_int, mul_one, ← hH_eq] at hrh
    exact hrh
  have h_inf : ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) ≤
      (posSibsonMI (ENNReal.ofReal α) PXY : EReal) :=
    le_posSibsonMI_of_forall _ PXY _ fun QY hQY ↦ by
      have hlog : ((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY) ≤
          ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY)) := by
        rw [← ENNReal.log_rpow]; exact ENNReal.log_monotone (hH_all QY hQY)
      rw [renyiDiv_ofReal hα₀ hα.ne']
      refine (?_ : _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) *
          ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY))).trans
        (ereal_le_coe_toENNReal _)
      calc ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)
          = (((α - 1)⁻¹ : ℝ) : EReal) * (((α : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) := by
            rw [ereal_coe_mul_coe_mul _ _ _ (inv_ne_zero hsub.ne') hα₀.ne', inv_mul_eq_div]
        _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) *
              ENNReal.log (hellingerIntegral α PXY (PXY.fst.prod QY)) :=
            ereal_coe_mul_mono (inv_pos.2 hsub).le hlog
  have h_mul : ENNReal.log (sibsonZ α PXY) ≤
      (((α - 1) / α : ℝ) : EReal) * (posSibsonMI (ENNReal.ofReal α) PXY : EReal) := by
    calc ENNReal.log (sibsonZ α PXY)
        = (((α - 1) / α : ℝ) : EReal) *
            (((α / (α - 1) : ℝ) : EReal) * ENNReal.log (sibsonZ α PXY)) := by
          rw [ereal_coe_mul_coe_mul _ _ _ hc_pos.ne' (div_ne_zero hα₀.ne' hsub.ne'),
            div_mul_div_cancel₀ hα₀.ne', div_self hsub.ne', EReal.coe_one, one_mul]
      _ ≤ (((α - 1) / α : ℝ) : EReal) * (posSibsonMI (ENNReal.ofReal α) PXY : EReal) :=
          ereal_coe_mul_mono hc_pos.le h_inf
  rw [← ENNReal.exp_log (sibsonZ α PXY)]
  exact EReal.exp_monotone h_mul

private noncomputable def uniformBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rcases b <;> simp [uniformBoolMeasure]

private def counterexampleBoolFn : Bool × Bool → ℝ≥0∞ := fun p ↦
  if p.1 then ((4 : ℝ≥0) : ℝ≥0∞) else ((1 : ℝ≥0) : ℝ≥0∞)

private lemma counterexampleBoolFn_pos (p : Bool × Bool) : 0 < counterexampleBoolFn p := by
  rcases p with ⟨(_ | _), _⟩ <;> simp [counterexampleBoolFn]

private lemma lintegral_counterexampleBoolFn :
    ∫⁻ p, counterexampleBoolFn p ∂(uniformBoolMeasure.prod uniformBoolMeasure) =
      ((5 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  rw [lintegral_prod _ (measurable_of_finite counterexampleBoolFn).aemeasurable]
  have h_in : ∀ x : Bool, ∫⁻ y, counterexampleBoolFn (x, y) ∂uniformBoolMeasure =
      if x then ((4 : ℝ≥0) : ℝ≥0∞) else ((1 : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    dsimp only [counterexampleBoolFn]
    exact (lintegral_const (μ := uniformBoolMeasure)
      (if x then ((4 : ℝ≥0) : ℝ≥0∞) else ((1 : ℝ≥0) : ℝ≥0∞))).trans
      (by rw [measure_univ, mul_one])
  simp_rw [h_in]
  rw [lintegral_fintype, Fintype.sum_bool, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton]
  simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (4 : ℝ≥0) * (1 / 2) + 1 * (1 / 2) = 5 / 2)

private lemma integral_pos_of_forall_pos {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {g : Z → ℝ} (hg : ∀ z, 0 < g z) (hgi : Integrable g μ) :
    0 < ∫ z, g z ∂μ := by
  have hsupp : Function.support g = Set.univ := eq_univ_of_forall fun z ↦ (hg z).ne'
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hg z).le) hgi, hsupp, measure_univ]
  exact zero_lt_one

end Helpers

/-! ### Theorem 4: Iterated Reverse Hölder Expectation Lower Bound -/

section Theorem4

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Theorem 4 (, extended nonnegative measure-theoretic form)**:
for a joint probability measure $P_{XY}$ on $X \times Y$ with $P_{XY} \ll P_X \times P_Y$, any
a.e. measurable function $f : X \times Y \to [0, \infty]$, and Reverse Hölder exponent pairs
$(\alpha, \beta)$ and $(\alpha', \beta')$ satisfying $\alpha, \alpha' < 1$, $\alpha, \alpha' \ne 0$,
and $\frac{1}{\alpha} + \frac{1}{\beta} = 1 = \frac{1}{\alpha'} + \frac{1}{\beta'}$,
$$\int f \, dP_{XY} \ge
  \left(\int \left(\int f(x, y)^\beta \, dP_X(x)\right)^{\beta'/\beta} dP_Y(y)\right)^{1/\beta'}
  \left(\int \left(\int \left(\frac{dP_{XY}}{d(P_X \times P_Y)}(x, y)\right)^\alpha
    dP_X(x)\right)^{\alpha'/\alpha} dP_Y(y)\right)^{1/\alpha'}.$$ -/
theorem lintegral_joint_ge_double_reverseHolder (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (PXY.fst.prod PXY.snd))
    {α β α' β' : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hα'₀ : α' ≠ 0) (hα'₁ : α' < 1) (hα'β' : α'⁻¹ + β'⁻¹ = 1) :
    (∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂PXY.fst) ^ (β' / β) ∂PXY.snd) ^ β'⁻¹ *
      (∫⁻ y, (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ (α' / α)
        ∂PXY.snd) ^ α'⁻¹ ≤
      ∫⁻ p, f p ∂PXY := by
  have hr_meas : AEMeasurable (PXY.rnDeriv (PXY.fst.prod PXY.snd)) (PXY.fst.prod PXY.snd) :=
    (PXY.measurable_rnDeriv (PXY.fst.prod PXY.snd)).aemeasurable
  calc (∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂PXY.fst) ^ (β' / β) ∂PXY.snd) ^ β'⁻¹ *
        (∫⁻ y, (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ (α' / α)
          ∂PXY.snd) ^ α'⁻¹
      ≤ ∫⁻ p, f p * PXY.rnDeriv (PXY.fst.prod PXY.snd) p ∂(PXY.fst.prod PXY.snd) :=
        lintegral_prod_rpow_mul_le PXY.fst PXY.snd hf hr_meas hα₀ hα₁ hαβ hα'₀ hα'₁ hα'β'
    _ = ∫⁻ p, PXY.rnDeriv (PXY.fst.prod PXY.snd) p * f p ∂(PXY.fst.prod PXY.snd) :=
        lintegral_congr fun p ↦ mul_comm _ _
    _ = ∫⁻ p, f p ∂PXY := lintegral_rnDeriv_mul h_ac hf

/-- **Theorem 4 (, random-variable `ℝ≥0∞` form)**: expectation lower
bound for measurable random variables $X : \Omega \to X$ and $Y : \Omega \to Y$ under $P$. -/
theorem lintegral_rv_ge_double_reverseHolder (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (h_ac : jointLaw P X_rv Y_rv ≪ (P.map X_rv).prod (P.map Y_rv))
    {f : X × Y → ℝ≥0∞} (hf : Measurable f)
    {α β α' β' : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hα'₀ : α' ≠ 0) (hα'₁ : α' < 1) (hα'β' : α'⁻¹ + β'⁻¹ = 1) :
    (∫⁻ y, (∫⁻ x, f (x, y) ^ β ∂(P.map X_rv)) ^ (β' / β) ∂(P.map Y_rv)) ^ β'⁻¹ *
      (∫⁻ y, (∫⁻ x, (jointLaw P X_rv Y_rv).rnDeriv ((P.map X_rv).prod (P.map Y_rv)) (x, y) ^ α
        ∂(P.map X_rv)) ^ (α' / α) ∂(P.map Y_rv)) ^ α'⁻¹ ≤
      ∫⁻ ω, f (X_rv ω, Y_rv ω) ∂P := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  have h_ac' : jointLaw P X_rv Y_rv ≪ (jointLaw P X_rv Y_rv).fst.prod (jointLaw P X_rv Y_rv).snd :=
    by rwa [fst_jointLaw P hX hY, snd_jointLaw P hX hY]
  have hmain := lintegral_joint_ge_double_reverseHolder (jointLaw P X_rv Y_rv) h_ac'
    hf.aemeasurable hα₀ hα₁ hαβ hα'₀ hα'₁ hα'β'
  rw [fst_jointLaw P hX hY, snd_jointLaw P hX hY] at hmain
  refine hmain.trans_eq ?_
  rw [jointLaw_def, lintegral_map hf (hX.prodMk hY)]

/-- **Theorem 4 (, guarded real Bochner expectation form)**: for strictly
positive measurable $f : X \times Y \to \mathbb{R}$ and strictly positive joint density
$\frac{dP_{XY}}{d(P_X \times P_Y)}$ with finite outer and joint expectations, the real Bochner
expectation satisfies Theorem 4's double Reverse Hölder lower bound. -/
theorem integral_rv_ge_double_reverseHolder (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (h_ac : jointLaw P X_rv Y_rv ≪ (P.map X_rv).prod (P.map Y_rv))
    {f : X × Y → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ p, 0 < f p)
    {r : X × Y → ℝ} (hr_pos : ∀ p, 0 < r p)
    (hr_rn : (jointLaw P X_rv Y_rv).rnDeriv ((P.map X_rv).prod (P.map Y_rv)) =ᵐ[(P.map X_rv).prod
      (P.map Y_rv)] fun p ↦ ENNReal.ofReal (r p))
    {α β α' β' : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) (hαβ : α⁻¹ + β⁻¹ = 1)
    (hα'₀ : α' ≠ 0) (hα'₁ : α' < 1) (hα'β' : α'⁻¹ + β'⁻¹ = 1)
    (hf_slice : ∀ y, Integrable (fun x ↦ f (x, y) ^ β) (P.map X_rv))
    (hr_slice : ∀ y, Integrable (fun x ↦ r (x, y) ^ α) (P.map X_rv))
    (hf_outer : Integrable (fun y ↦ (∫ x, f (x, y) ^ β ∂(P.map X_rv)) ^ (β' / β)) (P.map Y_rv))
    (hr_outer : Integrable (fun y ↦ (∫ x, r (x, y) ^ α ∂(P.map X_rv)) ^ (α' / α)) (P.map Y_rv))
    (hf_joint : Integrable (fun ω ↦ f (X_rv ω, Y_rv ω)) P) :
    (∫ y, (∫ x, f (x, y) ^ β ∂(P.map X_rv)) ^ (β' / β) ∂(P.map Y_rv)) ^ β'⁻¹ *
      (∫ y, (∫ x, r (x, y) ^ α ∂(P.map X_rv)) ^ (α' / α) ∂(P.map Y_rv)) ^ α'⁻¹ ≤
      ∫ ω, f (X_rv ω, Y_rv ω) ∂P := by
  set PX := P.map X_rv
  set PY := P.map Y_rv
  have : IsProbabilityMeasure PX :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure PY :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hIf_y_pos : ∀ y, 0 < ∫ x, f (x, y) ^ β ∂PX := fun y ↦
    integral_pos_of_forall_pos PX (fun x ↦ Real.rpow_pos_of_pos (hf_pos (x, y)) β) (hf_slice y)
  have hIr_y_pos : ∀ y, 0 < ∫ x, r (x, y) ^ α ∂PX := fun y ↦
    integral_pos_of_forall_pos PX (fun x ↦ Real.rpow_pos_of_pos (hr_pos (x, y)) α) (hr_slice y)
  have hOf_pos : 0 < ∫ y, (∫ x, f (x, y) ^ β ∂PX) ^ (β' / β) ∂PY :=
    integral_pos_of_forall_pos PY (fun y ↦ Real.rpow_pos_of_pos (hIf_y_pos y) _) hf_outer
  have hOr_pos : 0 < ∫ y, (∫ x, r (x, y) ^ α ∂PX) ^ (α' / α) ∂PY :=
    integral_pos_of_forall_pos PY (fun y ↦ Real.rpow_pos_of_pos (hIr_y_pos y) _) hr_outer
  have hRHS_nn : 0 ≤ ∫ ω, f (X_rv ω, Y_rv ω) ∂P :=
    integral_nonneg fun ω ↦ (hf_pos _).le
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hOf_pos β'⁻¹).le,
    ← ENNReal.ofReal_rpow_of_pos hOf_pos, ← ENNReal.ofReal_rpow_of_pos hOr_pos]
  have hOf_eq : ENNReal.ofReal (∫ y, (∫ x, f (x, y) ^ β ∂PX) ^ (β' / β) ∂PY) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f (x, y)) ^ β ∂PX) ^ (β' / β) ∂PY := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_outer
      (Eventually.of_forall fun y ↦ (Real.rpow_pos_of_pos (hIf_y_pos y) _).le)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_pos (hIf_y_pos y),
      ofReal_integral_eq_lintegral_ofReal (hf_slice y)
        (Eventually.of_forall fun x ↦ (Real.rpow_pos_of_pos (hf_pos (x, y)) β).le)]
    congr 1
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_pos (hf_pos (x, y))).symm
  have hOr_eq : ENNReal.ofReal (∫ y, (∫ x, r (x, y) ^ α ∂PX) ^ (α' / α) ∂PY) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (r (x, y)) ^ α ∂PX) ^ (α' / α) ∂PY := by
    rw [ofReal_integral_eq_lintegral_ofReal hr_outer
      (Eventually.of_forall fun y ↦ (Real.rpow_pos_of_pos (hIr_y_pos y) _).le)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_pos (hIr_y_pos y),
      ofReal_integral_eq_lintegral_ofReal (hr_slice y)
        (Eventually.of_forall fun x ↦ (Real.rpow_pos_of_pos (hr_pos (x, y)) α).le)]
    congr 1
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_rpow_of_pos (hr_pos (x, y))).symm
  have hRHS_eq : ENNReal.ofReal (∫ ω, f (X_rv ω, Y_rv ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (f (X_rv ω, Y_rv ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hf_joint (Eventually.of_forall fun ω ↦ (hf_pos _).le)
  rw [hOf_eq, hOr_eq, hRHS_eq]
  have hOr_rn : ∫⁻ y, (∫⁻ x, ENNReal.ofReal (r (x, y)) ^ α ∂PX) ^ (α' / α) ∂PY =
      ∫⁻ y, (∫⁻ x, (jointLaw P X_rv Y_rv).rnDeriv (PX.prod PY) (x, y) ^ α ∂PX) ^ (α' / α) ∂PY :=
    lintegral_congr_ae ((ae_slice_of_ae_prod PX PY hr_rn.symm).mono fun _ hy ↦
      congrArg (· ^ (α' / α)) (lintegral_congr_ae (hy.mono fun _ hx ↦ congrArg (· ^ α) hx)))
  rw [hOr_rn]
  exact lintegral_rv_ge_double_reverseHolder P hX hY h_ac hf_meas.ennreal_ofReal
    hα₀ hα₁ hαβ hα'₀ hα'₁ hα'β'

end Theorem4

/-! ### Corollary 1: Expectation Bound for $\alpha < 1$ -/

section Corollary1

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Corollary 1 (, general measure-theoretic form)**: for any joint
probability measure $P_{XY}$ with $P_{XY} \ll P_X \times P_Y$, any a.e. measurable nonnegative
function $f : X \times Y \to [0, \infty]$, and any $\alpha < 1$ with $\alpha \ne 0$ and Hölder
conjugate $\beta = \frac{\alpha}{\alpha - 1}$ ($\frac{1}{\alpha} + \frac{1}{\beta} = 1$),
$$\int f \, dP_{XY} \ge
  \mathrm{ess\,inf}_{P_Y}\left[\left(\int f(x, \cdot)^\beta \, dP_X(x)\right)^{1/\beta}\right]
  \cdot \exp\left(\mathrm{sign}(\alpha) \frac{\alpha - 1}{\alpha} I_\alpha(P_{XY})\right).$$
-/
theorem lintegral_joint_ge_essInf_mul_exp_realSibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (PXY.fst.prod PXY.snd))
    {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) :
    let β := α / (α - 1)
    essInf (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂PXY.fst) ^ (1 / β)) PXY.snd *
      EReal.exp (((Real.sign α * ((α - 1) / α) : ℝ) : EReal) *
        (realSibsonMI α PXY : EReal)) ≤
      ∫⁻ p, f p ∂PXY := by
  intro β
  set PX : Measure X := PXY.fst
  set PY : Measure Y := PXY.snd
  set f' : X × Y → ℝ≥0∞ := hf.mk f
  have hf'_meas : Measurable f' := hf.measurable_mk
  set r : X × Y → ℝ≥0∞ := PXY.rnDeriv (PX.prod PY)
  have hr_meas : Measurable r := PXY.measurable_rnDeriv (PX.prod PY)
  have hf_slice := ae_slice_of_ae_prod PX PY hf.ae_eq_mk
  have hess_eq : essInf (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂PX) ^ (1 / β)) PY =
      essInf (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ β⁻¹) PY := by
    rw [one_div]
    refine essInf_congr_ae (hf_slice.mono fun y hy ↦ ?_)
    exact congrArg (· ^ β⁻¹) (lintegral_congr_ae (hy.mono fun x hx ↦ congrArg (· ^ β) hx))
  rw [hess_eq]
  have hconj : β⁻¹ + α⁻¹ = 1 := by
    rw [add_comm]; exact conj_inv_add_inv hα₀ hα₁.ne
  have hβ₀ : β ≠ 0 := div_ne_zero hα₀ (sub_ne_zero.2 hα₁.ne)
  have hβ₁ : β < 1 := by
    rcases lt_or_gt_of_ne hα₀ with hneg | hpos
    · have hsub : α - 1 < 0 := by linarith
      rw [div_lt_one_of_neg hsub]; linarith
    · exact (div_neg_of_pos_of_neg hpos (sub_lt_zero.2 hα₁)).trans zero_lt_one
  have hstep1 : essInf (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ β⁻¹) PY * sibsonZ α PXY ≤
      ∫⁻ p, f p ∂PXY := by
    have h_ae := ae_essInf_le (μ := PY) (f := fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ β⁻¹)
    calc essInf (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ β⁻¹) PY * sibsonZ α PXY
        = ∫⁻ y, essInf (fun y' ↦ (∫⁻ x, f' (x, y') ^ β ∂PX) ^ β⁻¹) PY *
            (∫⁻ x, r (x, y) ^ α ∂PX) ^ α⁻¹ ∂PY :=
          (lintegral_const_mul _
            ((hr_meas.pow_const α).lintegral_prod_left'.pow_const α⁻¹)).symm
      _ ≤ ∫⁻ y, (∫⁻ x, f' (x, y) ^ β ∂PX) ^ β⁻¹ * (∫⁻ x, r (x, y) ^ α ∂PX) ^ α⁻¹ ∂PY :=
          lintegral_mono_ae (h_ae.mono fun y hy ↦ by gcongr)
      _ ≤ ∫⁻ y, ∫⁻ x, f' (x, y) * r (x, y) ∂PX ∂PY :=
          lintegral_mono fun y ↦ lintegral_rpow_mul_lintegral_rpow_le PX
            (hf'_meas.comp measurable_prodMk_right).aemeasurable
            (hr_meas.comp measurable_prodMk_right).aemeasurable hβ₀ hβ₁ hconj
      _ = ∫⁻ p, r p * f' p ∂(PX.prod PY) := by
          rw [← lintegral_prod_symm (fun p ↦ f' p * r p) (hf'_meas.mul hr_meas).aemeasurable]
          exact lintegral_congr fun p ↦ mul_comm _ _
      _ = ∫⁻ p, r p * f p ∂(PX.prod PY) :=
          lintegral_congr_ae (hf.ae_eq_mk.mono fun p hp ↦ by dsimp only; rw [hp])
      _ = ∫⁻ p, f p ∂PXY := lintegral_rnDeriv_mul h_ac hf
  have hZ : EReal.exp (((Real.sign α * ((α - 1) / α) : ℝ) : EReal) *
      (realSibsonMI α PXY : EReal)) ≤ sibsonZ α PXY := by
    rcases lt_or_gt_of_ne hα₀ with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul, EReal.coe_neg, realSibsonMI_of_neg hneg]
      exact exp_neg_mul_negSibsonMI_le_sibsonZ PXY h_ac hneg
    · rw [Real.sign_of_pos hpos, one_mul, realSibsonMI_of_nonneg hpos.le]
      exact exp_mul_posSibsonMI_le_sibsonZ_of_pos_lt_one PXY h_ac hpos hα₁
  exact (mul_le_mul_right hZ _).trans hstep1

/-- **Corollary 1 (, random-variable form)**: expectation lower bound
for measurable random variables $X, Y$ under $P$ and $\alpha < 1$, $\alpha \ne 0$. -/
theorem lintegral_rv_ge_essInf_mul_exp_rvRealSibsonMI (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (h_ac : jointLaw P X_rv Y_rv ≪ (P.map X_rv).prod (P.map Y_rv))
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α < 1) :
    let β := α / (α - 1)
    essInf (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂(P.map X_rv)) ^ (1 / β)) (P.map Y_rv) *
      EReal.exp (((Real.sign α * ((α - 1) / α) : ℝ) : EReal) *
        (rvRealSibsonMI α P X_rv Y_rv : EReal)) ≤
      ∫⁻ ω, f (X_rv ω, Y_rv ω) ∂P := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  have h_ac' : jointLaw P X_rv Y_rv ≪ (jointLaw P X_rv Y_rv).fst.prod (jointLaw P X_rv Y_rv).snd :=
    by rwa [fst_jointLaw P hX hY, snd_jointLaw P hX hY]
  have hmain := lintegral_joint_ge_essInf_mul_exp_realSibsonMI (jointLaw P X_rv Y_rv) h_ac'
    hf.aemeasurable hα₀ hα₁
  rw [fst_jointLaw P hX hY, snd_jointLaw P hX hY, ← rvRealSibsonMI_def] at hmain
  refine hmain.trans_eq ?_
  rw [jointLaw_def, lintegral_map hf (hX.prodMk hY)]

/-- **Limit verification (`conference_041818.tex:371`)**: on a finite output space $Y$, as
$\beta' \to -\infty$ ($\alpha' \to 1^-$), the $\beta'$-power mean
$\left(\int F(y)^{\beta'} dP_Y(y)\right)^{1/\beta'}$ of a positive function $F : Y \to (0, \infty)$
converges to $\mathrm{ess\,inf}_{P_Y} F$. -/
theorem tendsto_rpow_lintegral_atBot_essInf [Finite Y]
    [MeasurableSingletonClass Y] (PY : Measure Y) [IsProbabilityMeasure PY]
    {F : Y → ℝ≥0∞} (hF₀ : ∀ y, F y ≠ 0) (hF_top : ∀ y, F y ≠ ∞) :
    Tendsto (fun β' : ℝ ↦ (∫⁻ y, F y ^ β' ∂PY) ^ β'⁻¹) atBot (𝓝 (essInf F PY)) := by
  classical
  cases nonempty_fintype Y
  set S : Finset Y := Finset.univ.filter fun y ↦ PY {y} ≠ 0
  have huniv_sum : ∑ y : Y, PY {y} = 1 := by simp
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : ∑ y : Y, PY {y} = 0 := Finset.sum_eq_zero fun y _ ↦ by
      by_contra hne
      have : y ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ y, hne⟩
      rw [h_empty] at this
      exact Finset.notMem_empty y this
    exact one_ne_zero (huniv_sum.symm.trans h0)
  obtain ⟨y₀, hy₀S, hy₀_min⟩ := S.exists_min_image F hS_ne
  have hess : essInf F PY = F y₀ := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hle := (measure_mono (singleton_subset_iff.2 hlt)).trans_eq
        (meas_lt_essInf (μ := PY) (f := F))
      exact (Finset.mem_filter.1 hy₀S).2 (nonpos_iff_eq_zero.1 hle)
    · refine le_essInf_of_ae_le _ ?_
      change ∀ᵐ y ∂PY, F y₀ ≤ F y
      rw [ae_iff]
      have hmeas_set : MeasurableSet {y : Y | ¬F y₀ ≤ F y} := MeasurableSet.of_discrete
      have hint0 : ∫⁻ y, {y : Y | ¬F y₀ ≤ F y}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂PY = 0 := by
        rw [lintegral_fintype]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hyS : y ∈ S
        · simp [hy₀_min y hyS]
        · have hy0 : PY {y} = 0 := by simpa [S] using hyS
          rw [hy0, mul_zero]
      rwa [lintegral_indicator hmeas_set, lintegral_const, Measure.restrict_apply_univ,
        one_mul] at hint0
  rw [hess]
  have hsum_eq : ∀ β' : ℝ, ∫⁻ y, F y ^ β' ∂PY = ∑ y ∈ S, F y ^ β' * PY {y} := fun β' ↦ by
    rw [lintegral_fintype, ← Finset.sum_subset (Finset.subset_univ S)]
    intro y _ hyS
    have hy0 : PY {y} = 0 := by simpa [S] using hyS
    rw [hy0, mul_zero]
  have h_le : ∀ᶠ β' : ℝ in atBot,
      (PY {y₀}) ^ β'⁻¹ * F y₀ ≥ (∫⁻ y, F y ^ β' ∂PY) ^ β'⁻¹ ∧
      (∫⁻ y, F y ^ β' ∂PY) ^ β'⁻¹ ≥ F y₀ := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with β' hβ'
    have hβ'inv : β'⁻¹ < 0 := inv_lt_zero.2 hβ'
    have hterm_le : PY {y₀} * F y₀ ^ β' ≤ ∫⁻ y, F y ^ β' ∂PY := by
      rw [hsum_eq, mul_comm]
      exact Finset.single_le_sum (f := fun y ↦ F y ^ β' * PY {y}) (fun _ _ ↦ zero_le) hy₀S
    have hsum_le : ∫⁻ y, F y ^ β' ∂PY ≤ F y₀ ^ β' := by
      rw [hsum_eq]
      calc ∑ y ∈ S, F y ^ β' * PY {y}
          ≤ ∑ y ∈ S, F y₀ ^ β' * PY {y} := Finset.sum_le_sum fun y hy ↦ by
            have hpow : F y ^ β' ≤ F y₀ ^ β' := by
              rw [← ENNReal.inv_le_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
              exact ENNReal.rpow_le_rpow (hy₀_min y hy) (neg_nonneg.2 hβ'.le)
            gcongr
        _ = F y₀ ^ β' * ∑ y ∈ S, PY {y} := (Finset.mul_sum _ _ _).symm
        _ ≤ F y₀ ^ β' * 1 := by
            gcongr
            exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le).trans_eq huniv_sum
        _ = F y₀ ^ β' := mul_one _
    have hFy₀β_pos : F y₀ ^ β' ≠ 0 := fun h0 ↦ by
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hF₀ y₀ h1
      · exact hF_top y₀ h1
    have hFy₀β_top : F y₀ ^ β' ≠ ∞ := fun htop ↦ by
      rcases ENNReal.rpow_eq_top_iff.1 htop with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hF₀ y₀ h1
      · exact hF_top y₀ h1
    constructor
    · have h1 : (∫⁻ y, F y ^ β' ∂PY) ^ β'⁻¹ ≤ (PY {y₀} * F y₀ ^ β') ^ β'⁻¹ := by
        rw [← ENNReal.inv_le_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
        exact ENNReal.rpow_le_rpow hterm_le (neg_nonneg.2 hβ'inv.le)
      refine h1.trans_eq ?_
      rw [ennreal_mul_rpow_of_pos_ne_top _ hFy₀β_pos hFy₀β_top β'⁻¹, ← ENNReal.rpow_mul,
        mul_inv_cancel₀ hβ'.ne, ENNReal.rpow_one]
    · have h2 : (F y₀ ^ β') ^ β'⁻¹ ≤ (∫⁻ y, F y ^ β' ∂PY) ^ β'⁻¹ := by
        rw [← ENNReal.inv_le_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
        exact ENNReal.rpow_le_rpow hsum_le (neg_nonneg.2 hβ'inv.le)
      simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hβ'.ne] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (h_le.mono fun _ h ↦ h.2) (h_le.mono fun _ h ↦ h.1)
  have hpy₀_pos : PY {y₀} ≠ 0 := (Finset.mem_filter.1 hy₀S).2
  have hpy₀_top : PY {y₀} ≠ ∞ := measure_ne_top PY {y₀}
  have htend_prod : Tendsto (fun r : ℝ ↦ (PY {y₀}) ^ r * F y₀) (𝓝 0) (𝓝 (F y₀)) := by
    have h_eq : (fun r : ℝ ↦ (PY {y₀}) ^ r * F y₀) =
        fun r : ℝ ↦ EReal.exp ((r : EReal) * ENNReal.log (PY {y₀}) + ENNReal.log (F y₀)) := by
      ext r; rw [EReal.exp_add, ← ENNReal.rpow_eq_exp_mul_log, ENNReal.exp_log]
    rw [h_eq]
    have hL_bot : ENNReal.log (PY {y₀}) ≠ ⊥ := by simp [hpy₀_pos]
    have hL_top : ENNReal.log (PY {y₀}) ≠ ⊤ := by simp [hpy₀_top]
    have hM_bot : ENNReal.log (F y₀) ≠ ⊥ := by simp [hF₀ y₀]
    have hM_top : ENNReal.log (F y₀) ≠ ⊤ := by simp [hF_top y₀]
    lift ENNReal.log (PY {y₀}) to ℝ using ⟨hL_top, hL_bot⟩ with L
    lift ENNReal.log (F y₀) to ℝ using ⟨hM_top, hM_bot⟩ with M hM
    have hreal : Tendsto (fun r : ℝ ↦ r * L + M) (𝓝 0) (𝓝 M) := by
      have hc : Continuous (fun r : ℝ ↦ r * L + M) :=
        (continuous_id.mul continuous_const).add continuous_const
      have ht := hc.tendsto 0
      rwa [zero_mul, zero_add] at ht
    have hereal : Tendsto (fun r : ℝ ↦ ((r * L + M : ℝ) : EReal)) (𝓝 0) (𝓝 (M : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    have hexp := (ENNReal.continuous_exp.tendsto (M : EReal)).comp hereal
    have hM_exp : EReal.exp (M : EReal) = F y₀ := by rw [hM, ENNReal.exp_log]
    rw [hM_exp] at hexp
    exact hexp.congr fun _ ↦ by simp [EReal.coe_add, EReal.coe_mul]
  exact htend_prod.comp tendsto_inv_atBot_zero

/-- **Zero-floor degeneracy remark (`conference_041818.tex:378-379`)**: when $0 < \alpha < 1$ (so
$\beta = \frac{\alpha}{\alpha - 1} < 0$), for any event $E \subseteq X \times Y$ whose $y$-slices
miss a positive-$P_X$-measure subset $A \subseteq X$ for $P_Y$-almost every $y$, Corollary 1's
essential-infimum factor
$\mathrm{ess\,inf}_{P_Y} (\int \mathbf{1}_E(x, y)^\beta dP_X)^{1/\beta}$ collapses to $0$.
-/
theorem essInf_indicator_rpow_eq_zero_of_pos_lt_one (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {E : Set (X × Y)} {A : Set X} (hA : MeasurableSet A)
    (hA_pos : 0 < PXY.fst A) (hdisj : ∀ᵐ y ∂PXY.snd, ∀ x ∈ A, (x, y) ∉ E) :
    let β := α / (α - 1)
    essInf (fun y ↦ (∫⁻ x, E.indicator 1 (x, y) ^ β ∂PXY.fst) ^ (1 / β)) PXY.snd = 0 := by
  intro β
  have hβ_neg : β < 0 := div_neg_of_pos_of_neg hα₀ (sub_lt_zero.2 hα₁)
  have h1β_neg : 1 / β < 0 := one_div_neg.2 hβ_neg
  have h_ae_zero : (fun y ↦ (∫⁻ x, E.indicator 1 (x, y) ^ β ∂PXY.fst) ^ (1 / β)) =ᵐ[PXY.snd]
      fun _ ↦ 0 := by
    filter_upwards [hdisj] with y hy
    have h_int_top : ∫⁻ x, E.indicator 1 (x, y) ^ β ∂PXY.fst = ∞ := by
      have hle : ∫⁻ x, A.indicator (fun _ ↦ ∞) x ∂PXY.fst ≤
          ∫⁻ x, E.indicator 1 (x, y) ^ β ∂PXY.fst := lintegral_mono fun x ↦ by
        by_cases hxA : x ∈ A
        · simp [hxA, hy x hxA, ENNReal.zero_rpow_of_neg hβ_neg]
        · simp [hxA]
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ,
        ENNReal.top_mul hA_pos.ne'] at hle
      exact top_unique hle
    rw [h_int_top, ENNReal.top_rpow_of_neg h1β_neg]
  rw [essInf_congr_ae h_ae_zero, essInf_const' 0]

/-- **Counterexample refuting $\beta = \frac{\alpha - 1}{\alpha}$ in Corollary 1 at $\alpha = -1$**:
on independent uniform binary random variables (`PXY = PX.prod PY` on `Bool × Bool`, where
$I_{-1}(P_{XY}) = 0$ and $P_{XY} \ll P_X \times P_Y$) with strictly positive $f(\mathrm{false}, y)
= 1$, $f(\mathrm{true}, y) = 4$, setting $\beta_{\mathrm{inv}} = \frac{\alpha - 1}{\alpha} = 2$
makes the RHS of Corollary 1 equal $\sqrt{17/2} > 5/2 = \mathbb{E}_{P_{XY}}[f]$. -/
theorem corollary1_beta_inversion_counterexample :
    ∃ (PXY : Measure (Bool × Bool)) (f : Bool × Bool → ℝ≥0∞),
      IsProbabilityMeasure PXY ∧
      PXY ≪ PXY.fst.prod PXY.snd ∧
      Measurable f ∧
      (∀ p, 0 < f p) ∧
      let α : ℝ := -1
      let β_inv : ℝ := (α - 1) / α
      ¬ (essInf (fun y ↦ (∫⁻ x, f (x, y) ^ β_inv ∂PXY.fst) ^ (1 / β_inv)) PXY.snd *
          EReal.exp (((Real.sign α * ((α - 1) / α) : ℝ) : EReal) *
            (realSibsonMI α PXY : EReal)) ≤
          ∫⁻ p, f p ∂PXY) := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let PXY : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hfst : PXY.fst = uniformBoolMeasure := Measure.fst_prod
  have hsnd : PXY.snd = uniformBoolMeasure := Measure.snd_prod
  have h_ac : PXY ≪ PXY.fst.prod PXY.snd := by rw [hfst, hsnd]
  refine ⟨PXY, counterexampleBoolFn, inferInstance, h_ac, measurable_of_finite _,
    counterexampleBoolFn_pos, ?_⟩
  dsimp only
  have hI0 : realSibsonMI (-1) PXY = 0 := by
    rw [realSibsonMI_of_neg (by norm_num)]
    apply le_antisymm _ zero_le
    have hle := negSibsonMI_le_of_isProbabilityMeasure (-1) PXY uniformBoolMeasure
    have hself : PXY.fst.prod uniformBoolMeasure = PXY := by rw [hfst]
    rwa [hself, negRenyiDiv_self PXY (by norm_num), neg_zero, EReal.toENNReal_zero] at hle
  have hexp : EReal.exp (((Real.sign (-1 : ℝ) * (((-1 : ℝ) - 1) / (-1 : ℝ)) : ℝ) : EReal) *
      (realSibsonMI (-1) PXY : EReal)) = 1 := by
    rw [hI0, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero]
  have hβ_val : ((-1 : ℝ) - 1) / (-1 : ℝ) = 2 := by norm_num
  have hslice : ∀ y : Bool,
      (∫⁻ x, counterexampleBoolFn (x, y) ^ (2 : ℝ) ∂uniformBoolMeasure) ^ (1 / (2 : ℝ)) =
        (((17 / 2 : ℝ≥0) : ℝ≥0∞)) ^ (1 / (2 : ℝ)) := fun y ↦ by
    congr 1
    rw [lintegral_fintype, Fintype.sum_bool, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton]
    simp only [counterexampleBoolFn, Bool.false_eq_true, ↓reduceIte,
      ← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.coe_mul,
      ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (4 : ℝ≥0) ^ (2 : ℝ) * (1 / 2) + (1 : ℝ≥0) ^ (2 : ℝ) * (1 / 2)
      = 17 / 2)
  have hess : essInf (fun y ↦ (∫⁻ x, counterexampleBoolFn (x, y) ^ (((-1 : ℝ) - 1) / (-1 : ℝ))
      ∂PXY.fst) ^ (1 / (((-1 : ℝ) - 1) / (-1 : ℝ)))) PXY.snd =
        (((17 / 2 : ℝ≥0) : ℝ≥0∞)) ^ (1 / (2 : ℝ)) := by
    rw [hβ_val, hfst, hsnd]; simp_rw [hslice]; exact essInf_const' _
  rw [hess, hexp, mul_one, lintegral_counterexampleBoolFn]
  intro hle
  have hsq := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.coe_le_coe, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast] at hsq
  exact absurd (NNReal.coe_le_coe.2 hsq) (by norm_num)

end Corollary1

/-! ### Corollary 2: Event-Probability Lower Bounds -/

section Corollary2

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Corollary 2, Equation (29) (, `essInf` form)**: for any
joint probability measure $P_{XY}$ with $P_{XY} \ll P_X \times P_Y$, any measurable event
$E \subseteq X \times Y$ with slices $E_y = \{x \in X \mid (x, y) \in E\}$, and any $\alpha < 0$
with Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$
($\frac{1}{\beta} = \frac{\alpha - 1}{\alpha}$),
$$P_{XY}(E) \ge \left(\mathrm{ess\,inf}_{P_Y} P_X(E_y)\right)^{1/\beta}
  \exp\left(-\frac{\alpha - 1}{\alpha} I_\alpha(P_{XY})\right).$$ -/
theorem measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {E : Set (X × Y)} (hE : MeasurableSet E) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd ^ (1 / β) *
      EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMI α PXY : EReal)) ≤
      PXY E := by
  intro β
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hα (by linarith)
  have h1β_pos : 0 < 1 / β := one_div_pos.2 hβ_pos
  have hf_meas : Measurable (E.indicator (1 : X × Y → ℝ≥0∞)) := measurable_one.indicator hE
  have hcor1 := lintegral_joint_ge_essInf_mul_exp_realSibsonMI PXY h_ac hf_meas.aemeasurable
    hα.ne (hα.trans zero_lt_one)
  dsimp only at hcor1
  have hslice : ∀ y : Y,
      ∫⁻ x, (E.indicator (1 : X × Y → ℝ≥0∞) (x, y)) ^ β ∂PXY.fst =
        PXY.fst {x | (x, y) ∈ E} := fun y ↦ by
    have hind : (fun x ↦ (E.indicator (1 : X × Y → ℝ≥0∞) (x, y)) ^ β) =
        {x | (x, y) ∈ E}.indicator (fun _ ↦ 1) := by
      ext x
      by_cases hx : (x, y) ∈ E
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hβ_pos]
    have hEy : MeasurableSet {x : X | (x, y) ∈ E} := measurable_prodMk_right hE
    rw [hind, lintegral_indicator hEy, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hess_eq : essInf (fun y ↦ (∫⁻ x, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ^ β ∂PXY.fst) ^
      (1 / β)) PXY.snd = essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E} ^ (1 / β)) PXY.snd :=
    essInf_congr_ae (Eventually.of_forall fun y ↦ congrArg (· ^ (1 / β)) (hslice y))
  have hE_int : ∫⁻ p, E.indicator (1 : X × Y → ℝ≥0∞) p ∂PXY = PXY E := by
    change ∫⁻ p, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂PXY = PXY E
    rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [ennreal_rpow_essInf PXY.snd _ h1β_pos]
  rw [hess_eq, Real.sign_of_neg hα, neg_one_mul, EReal.coe_neg, realSibsonMI_of_neg hα,
    hE_int] at hcor1
  exact hcor1

/-- **Corollary 2, Equation (29) ↔ Equation (30) algebraic identity**: for $\alpha < 0$ and
$\beta = \frac{\alpha}{\alpha - 1}$, the multiplicative and single-exponential forms in Corollary 2
coincide for every probability value $m \le 1$ and every $I \in [0, \infty]$. -/
theorem rpow_mul_exp_negSibsonMI_eq_exp_sub {α : ℝ} (hα : α < 0) {m : ℝ≥0∞} (hm : m ≤ 1)
    (I : ℝ≥0∞) :
    let β := α / (α - 1)
    m ^ (1 / β) * EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (I : EReal)) =
      EReal.exp (((1 / β : ℝ) : EReal) * (ENNReal.log m - (I : EReal))) := by
  intro β
  have hsub : α - 1 < 0 := by linarith
  have h1β : 1 / β = (α - 1) / α := one_div_div α (α - 1)
  have hc_pos : 0 < 1 / β := h1β ▸ div_pos_of_neg_of_neg hsub hα
  rw [← h1β, ENNReal.rpow_eq_exp_mul_log, ← EReal.exp_add]
  congr 1
  have hm_log_le : ENNReal.log m ≤ 0 := by simpa using ENNReal.log_monotone hm
  have hI_neg_le : -(I : EReal) ≤ 0 := ereal_neg_nonpos_of_nonneg (EReal.coe_ennreal_nonneg I)
  have hm_ne_top : ENNReal.log m ≠ ⊤ := (hm_log_le.trans_lt EReal.zero_lt_top).ne
  have hI_ne_top : -(I : EReal) ≠ ⊤ := (hI_neg_le.trans_lt EReal.zero_lt_top).ne
  rw [sub_eq_add_neg]
  rcases eq_or_ne (ENNReal.log m) ⊥ with hm_bot | hm_bot
  · rw [hm_bot, EReal.coe_mul_bot_of_pos hc_pos, EReal.bot_add, EReal.bot_add,
      EReal.coe_mul_bot_of_pos hc_pos]
  rcases eq_or_ne (-(I : EReal)) ⊥ with hI_bot | hI_bot
  · have hI_top : (I : EReal) = ⊤ := EReal.neg_eq_bot_iff.1 hI_bot
    rw [hI_bot, EReal.add_bot, EReal.coe_mul_bot_of_pos hc_pos, hI_top, EReal.neg_mul,
      EReal.coe_mul_top_of_pos hc_pos, EReal.neg_top, EReal.add_bot]
  lift ENNReal.log m to ℝ using ⟨hm_ne_top, hm_bot⟩ with L
  lift -(I : EReal) to ℝ using ⟨hI_ne_top, hI_bot⟩ with K hK
  have hI_eq : (I : EReal) = ((-K : ℝ) : EReal) := by
    rw [← neg_neg (I : EReal), ← hK, EReal.coe_neg]
  rw [hI_eq]
  simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

/-- **Corollary 2, Equation (30) (, exponential form)**:
$$P_{XY}(E) \ge \exp\left(\frac{1}{\beta}\left(\log\left(\mathrm{ess\,inf}_{P_Y}
  P_X(E_y)\right) - I_\alpha(P_{XY})\right)\right).$$ -/
theorem measure_joint_ge_exp_sub_negSibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {E : Set (X × Y)} (hE : MeasurableSet E) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    EReal.exp (((1 / β : ℝ) : EReal) *
      (ENNReal.log (essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd) -
        (negSibsonMI α PXY : EReal))) ≤
      PXY E := by
  intro β
  have hm_le : essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd ≤ 1 := by
    have h_ae : (fun y ↦ PXY.fst {x | (x, y) ∈ E}) ≤ᵐ[PXY.snd] fun _ ↦ (1 : ℝ≥0∞) :=
      Eventually.of_forall fun _ ↦ prob_le_one
    exact (essInf_mono_ae h_ae).trans_eq (essInf_const' 1)
  have hid := rpow_mul_exp_negSibsonMI_eq_exp_sub hα hm_le (negSibsonMI α PXY)
  dsimp only at hid
  rw [← hid]
  exact measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI PXY h_ac hE hα

/-- **Corollary 2, Equation (29) (, pointwise `⨅` / $\min_y$
form)**: specializing `essInf` to the pointwise infimum $\inf_y P_X(E_y)$. -/
theorem measure_joint_ge_iInf_rpow_mul_exp_negSibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {E : Set (X × Y)} (hE : MeasurableSet E) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    (⨅ y : Y, PXY.fst {x | (x, y) ∈ E}) ^ (1 / β) *
      EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMI α PXY : EReal)) ≤
      PXY E := by
  intro β
  have h1β_nn : 0 ≤ 1 / β := (one_div_pos.2 (div_pos_of_neg_of_neg hα (by linarith))).le
  have hiInf_le : (⨅ y : Y, PXY.fst {x | (x, y) ∈ E}) ≤
      essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd :=
    le_essInf_of_ae_le _ (Eventually.of_forall (iInf_le _))
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hiInf_le h1β_nn) _).trans ?_
  exact measure_joint_ge_essInf_rpow_mul_exp_negSibsonMI PXY h_ac hE hα

/-- **General $\alpha = -\infty$ expectation lower bound via maximal-cost leakage**: for ANY joint
probability measure $P_{XY}$ (without requiring $P_{XY} \ll P_X \times P_Y$) and any measurable
$f : X \times Y \to [0, \infty]$,
$$\int f \, dP_{XY} \ge \mathrm{ess\,inf}_{P_Y}\left[\int f(x, \cdot) \, dP_X(x)\right]
  \cdot \exp\left(-\mathcal{L}^c(P_{XY})\right).$$ -/
theorem lintegral_joint_ge_essInf_mul_exp_maximalCostLeakage (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    essInf (fun y ↦ ∫⁻ x, f (x, y) ∂PXY.fst) PXY.snd *
      EReal.exp (-(maximalCostLeakage PXY : EReal)) ≤
      ∫⁻ p, f p ∂PXY := by
  set m : ℝ≥0∞ := essInf (fun y ↦ ∫⁻ x, f (x, y) ∂PXY.fst) PXY.snd
  have h_all : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      m * EReal.exp (-(maxDiv (PXY.fst.prod QY) PXY : EReal)) ≤ ∫⁻ p, f p ∂PXY := by
    intro QY hQY
    have : IsProbabilityMeasure QY := hQY
    set c : ℝ≥0∞ := maxDiv (PXY.fst.prod QY) PXY
    rcases eq_or_ne c ∞ with hc_top | hc_top
    · rw [hc_top, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot, mul_zero]
      exact zero_le
    have hle : PXY.fst.prod QY ≤ EReal.exp (c : EReal) • PXY :=
      (maxDiv_le_iff hc_top).1 le_rfl
    have hQY_ac : QY ≪ PXY.snd := by
      intro B hB0
      set B' := toMeasurable PXY.snd B
      have hB'_meas : MeasurableSet B' := measurableSet_toMeasurable PXY.snd B
      have hB'0 : PXY.snd B' = 0 := by rwa [measure_toMeasurable]
      have hPXY_B' : PXY (Set.univ ×ˢ B') = 0 := by
        have hpre : (Set.univ : Set X) ×ˢ B' = Prod.snd ⁻¹' B' := by ext p; simp
        rw [hpre, ← Measure.map_apply measurable_snd hB'_meas]
        exact hB'0
      have hprod_B' : (PXY.fst.prod QY) (Set.univ ×ˢ B') ≤
          EReal.exp (c : EReal) * PXY (Set.univ ×ˢ B') := hle (Set.univ ×ˢ B')
      rw [Measure.prod_prod, measure_univ, one_mul, hPXY_B', mul_zero] at hprod_B'
      exact le_bot_iff.1 ((measure_mono (subset_toMeasurable PXY.snd B)).trans hprod_B')
    have hm_ae_QY : ∀ᵐ y ∂QY, m ≤ ∫⁻ x, f (x, y) ∂PXY.fst :=
      hQY_ac.ae_le (ae_essInf_le (μ := PXY.snd))
    have hm_le_prod : m ≤ ∫⁻ p, f p ∂(PXY.fst.prod QY) := by
      calc m = ∫⁻ _, m ∂QY := by simp
        _ ≤ ∫⁻ y, ∫⁻ x, f (x, y) ∂PXY.fst ∂QY := lintegral_mono_ae hm_ae_QY
        _ = ∫⁻ p, f p ∂(PXY.fst.prod QY) := (lintegral_prod_symm f hf.aemeasurable).symm
    have hprod_le : ∫⁻ p, f p ∂(PXY.fst.prod QY) ≤ EReal.exp (c : EReal) * ∫⁻ p, f p ∂PXY :=
      (lintegral_mono' hle le_rfl).trans_eq (lintegral_smul_measure _ _)
    have hexp_pos : EReal.exp (c : EReal) ≠ 0 := by simp
    have hexp_top : EReal.exp (c : EReal) ≠ ∞ := by simp [hc_top]
    rw [EReal.exp_neg]
    calc m * (EReal.exp (c : EReal))⁻¹
        ≤ (EReal.exp (c : EReal) * ∫⁻ p, f p ∂PXY) * (EReal.exp (c : EReal))⁻¹ :=
          mul_le_mul_left (hm_le_prod.trans hprod_le) _
      _ = (∫⁻ p, f p ∂PXY) * (EReal.exp (c : EReal) * (EReal.exp (c : EReal))⁻¹) := by
          rw [mul_comm (EReal.exp (c : EReal)), mul_assoc]
      _ = ∫⁻ p, f p ∂PXY := by rw [ENNReal.mul_inv_cancel hexp_pos hexp_top, mul_one]
  set T : Set ℝ≥0∞ := (fun QY : Measure Y ↦ maxDiv (PXY.fst.prod QY) PXY) ''
    {QY : Measure Y | IsProbabilityMeasure QY}
  rcases eq_or_ne (maximalCostLeakage PXY) ∞ with htop | hntop
  · rw [htop, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot, mul_zero]
    exact zero_le
  obtain ⟨c₀, hc₀T, hc₀_top⟩ : ∃ c₀ ∈ T, c₀ ≠ ∞ := by
    by_contra hall
    push Not at hall
    have htop_T : sInf T = ∞ := le_antisymm le_top (le_sInf fun d hd ↦ top_le_iff.2 (hall d hd))
    exact hntop (maximalCostLeakage_def PXY ▸ htop_T)
  have hsInf_exp : EReal.exp (-(maximalCostLeakage PXY : EReal)) =
      ⨆ (QY : Measure Y) (_ : IsProbabilityMeasure QY),
        EReal.exp (-(maxDiv (PXY.fst.prod QY) PXY : EReal)) := by
    apply le_antisymm
    · rw [EReal.exp_neg]
      by_contra hlt
      push Not at hlt
      set U := ⨆ (QY : Measure Y) (_ : IsProbabilityMeasure QY),
        EReal.exp (-(maxDiv (PXY.fst.prod QY) PXY : EReal))
      have hU_le_one : U ≤ 1 := iSup₂_le fun QY _ ↦ by
        rw [EReal.exp_le_one_iff]; exact ereal_neg_nonpos_of_nonneg (EReal.coe_ennreal_nonneg _)
      have hd_all : ∀ QY : Measure Y, IsProbabilityMeasure QY →
          ENNReal.log U⁻¹ ≤ (maxDiv (PXY.fst.prod QY) PXY : EReal) := by
        intro QY hQY
        have hle_U : EReal.exp (-(maxDiv (PXY.fst.prod QY) PXY : EReal)) ≤ U :=
          le_iSup₂_of_le QY hQY le_rfl
        rw [EReal.exp_neg] at hle_U
        have hinv : U⁻¹ ≤ EReal.exp (maxDiv (PXY.fst.prod QY) PXY : EReal) := by
          simpa using ENNReal.inv_le_inv.2 hle_U
        simpa using ENNReal.log_monotone hinv
      have hlog_nn : 0 ≤ ENNReal.log U⁻¹ := by
        rw [ENNReal.zero_le_log_iff, ENNReal.one_le_inv]; exact hU_le_one
      have hinf_ge : (ENNReal.log U⁻¹).toENNReal ≤ maximalCostLeakage PXY := by
        rw [maximalCostLeakage_def]
        refine le_sInf ?_
        rintro _ ⟨QY, hQY, rfl⟩
        dsimp only
        simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hd_all QY hQY)
      have h1 : ENNReal.log U⁻¹ ≤ (maximalCostLeakage PXY : EReal) := by
        rw [← EReal.coe_toENNReal hlog_nn, EReal.coe_ennreal_le_coe_ennreal_iff]
        exact hinf_ge
      have h2 := EReal.exp_monotone h1
      rw [ENNReal.exp_log] at h2
      have h3 : (EReal.exp (maximalCostLeakage PXY : EReal))⁻¹ ≤ U := by
        simpa using ENNReal.inv_le_inv.2 h2
      exact (hlt.trans_le h3).false
    · refine iSup₂_le fun QY hQY ↦ EReal.exp_monotone ?_
      rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff, maximalCostLeakage_def]
      exact sInf_le ⟨QY, hQY, rfl⟩
  rw [hsInf_exp, ENNReal.mul_iSup]
  refine iSup_le fun QY ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun hQY ↦ h_all QY hQY

/-- **Corollary 2, Equation (31) (, $I_{-\infty}$ form)**:
$$P_{XY}(E) \ge \mathrm{ess\,inf}_{P_Y} P_X(E_y) \cdot \exp(-I_{-\infty}(P_{XY})).$$ -/
theorem measure_joint_ge_essInf_mul_exp_negInftySibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd *
      EReal.exp (-(negInftySibsonMI PXY : EReal)) ≤
      PXY E := by
  rw [negInftySibsonMI_eq_maximalCostLeakage]
  have h := lintegral_joint_ge_essInf_mul_exp_maximalCostLeakage PXY
    (measurable_one.indicator hE)
  have hslice : ∀ y : Y, ∫⁻ x, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂PXY.fst =
      PXY.fst {x | (x, y) ∈ E} := fun y ↦ by
    have hind : (fun x ↦ E.indicator (1 : X × Y → ℝ≥0∞) (x, y)) =
        {x | (x, y) ∈ E}.indicator (fun _ ↦ 1) := by ext x; by_cases hx : (x, y) ∈ E <;> simp [hx]
    have hEy : MeasurableSet {x : X | (x, y) ∈ E} := measurable_prodMk_right hE
    rw [hind, lintegral_indicator hEy, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hE_int : ∫⁻ p, E.indicator (1 : X × Y → ℝ≥0∞) p ∂PXY = PXY E := by
    change ∫⁻ p, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂PXY = PXY E
    rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ, one_mul]
  simpa only [hslice, hE_int] using h

/-- **Corollary 2, Equation (32) (, maximal-cost leakage form)**:
$$P_{XY}(E) \ge \mathrm{ess\,inf}_{P_Y} P_X(E_y) \cdot \exp(-\mathcal{L}^c(P_{XY})).$$ -/
theorem measure_joint_ge_essInf_mul_exp_maximalCostLeakage (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd *
      EReal.exp (-(maximalCostLeakage PXY : EReal)) ≤
      PXY E := by
  rw [← negInftySibsonMI_eq_maximalCostLeakage]
  exact measure_joint_ge_essInf_mul_exp_negInftySibsonMI PXY hE

/-- **Corollary 2, Equation (32) (, pointwise `⨅` form)**:
$P_{XY}(E) \ge (\inf_y P_X(E_y)) \exp(-\mathcal{L}^c(P_{XY}))$. -/
theorem measure_joint_ge_iInf_mul_exp_maximalCostLeakage (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    (⨅ y : Y, PXY.fst {x | (x, y) ∈ E}) *
      EReal.exp (-(maximalCostLeakage PXY : EReal)) ≤
      PXY E := by
  have hiInf_le : (⨅ y : Y, PXY.fst {x | (x, y) ∈ E}) ≤
      essInf (fun y ↦ PXY.fst {x | (x, y) ∈ E}) PXY.snd :=
    le_essInf_of_ae_le _ (Eventually.of_forall (iInf_le _))
  exact (mul_le_mul_left hiInf_le _).trans
    (measure_joint_ge_essInf_mul_exp_maximalCostLeakage PXY hE)

/-- **Limit remark (`conference_041818.tex:385`)**: as $\alpha \to -\infty$, the Hölder conjugate
$\beta(\alpha) = \frac{\alpha}{\alpha - 1}$ converges to $1$. -/
theorem tendsto_conj_atBot_one :
    Tendsto (fun α : ℝ ↦ α / (α - 1)) atBot (𝓝 1) := by
  have h_eq : (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) =ᶠ[atBot] (fun α : ℝ ↦ α / (α - 1)) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    have hα₀ : α ≠ 0 := hα.ne
    have hsub : α - 1 ≠ 0 := by linarith
    field_simp [hα₀, hsub]
  refine Tendsto.congr' h_eq ?_
  have h1 : Tendsto (fun α : ℝ ↦ 1 - α⁻¹) atBot (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atBot_zero
  rw [sub_zero] at h1
  simpa using h1.inv₀ one_ne_zero

end Corollary2

/-! ### Corollary 3: Expectation Upper Bound for $\alpha > 1$ -/

section Corollary3

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Corollary 3 (, general measure-theoretic form)**: for any joint
probability measure $P_{XY}$ with $P_{XY} \ll P_X \times P_Y$, any a.e. measurable nonnegative
function $f : X \times Y \to [0, \infty]$, and any $\alpha > 1$ with Hölder conjugate
$\beta = \frac{\alpha}{\alpha - 1}$ ($\frac{1}{\alpha} + \frac{1}{\beta} = 1$),
$$\int f \, dP_{XY} \le
  \mathrm{ess\,sup}_{P_Y}\left[\left(\int f(x, \cdot)^\beta \, dP_X(x)\right)^{1/\beta}\right]
  \cdot \exp\left(\frac{\alpha - 1}{\alpha} I_\alpha(P_{XY})\right).$$ -/
theorem lintegral_joint_le_essSup_mul_exp_posSibsonMI (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (PXY.fst.prod PXY.snd))
    {α : ℝ} (hα : 1 < α) :
    let β := α / (α - 1)
    ∫⁻ p, f p ∂PXY ≤
      essSup (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂PXY.fst) ^ (1 / β)) PXY.snd *
        EReal.exp ((((α - 1) / α : ℝ) : EReal) *
          (posSibsonMI (ENNReal.ofReal α) PXY : EReal)) := by
  intro β
  set PX : Measure X := PXY.fst
  set PY : Measure Y := PXY.snd
  set f' : X × Y → ℝ≥0∞ := hf.mk f
  have hf'_meas : Measurable f' := hf.measurable_mk
  set r : X × Y → ℝ≥0∞ := PXY.rnDeriv (PX.prod PY)
  have hr_meas : Measurable r := PXY.measurable_rnDeriv (PX.prod PY)
  have hf_slice := ae_slice_of_ae_prod PX PY hf.ae_eq_mk
  have hess_eq : essSup (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂PX) ^ (1 / β)) PY =
      essSup (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ (1 / β)) PY :=
    essSup_congr_ae (hf_slice.mono fun y hy ↦
      congrArg (· ^ (1 / β)) (lintegral_congr_ae (hy.mono fun x hx ↦ congrArg (· ^ β) hx)))
  rw [hess_eq]
  have hpq : β.HolderConjugate α := holderConjugate_conj_of_one_lt hα
  have hstep1 : ∫⁻ p, f p ∂PXY ≤
      essSup (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ (1 / β)) PY * sibsonZ α PXY := by
    have h_ae := ae_le_essSup (μ := PY) (f := fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ (1 / β))
    calc ∫⁻ p, f p ∂PXY
        = ∫⁻ p, r p * f p ∂(PX.prod PY) := (lintegral_rnDeriv_mul h_ac hf).symm
      _ = ∫⁻ p, f' p * r p ∂(PX.prod PY) :=
          lintegral_congr_ae (hf.ae_eq_mk.mono fun p hp ↦ by dsimp only; rw [hp, mul_comm])
      _ = ∫⁻ y, ∫⁻ x, f' (x, y) * r (x, y) ∂PX ∂PY :=
          lintegral_prod_symm (fun p ↦ f' p * r p) (hf'_meas.mul hr_meas).aemeasurable
      _ ≤ ∫⁻ y, (∫⁻ x, f' (x, y) ^ β ∂PX) ^ (1 / β) *
            (∫⁻ x, r (x, y) ^ α ∂PX) ^ (1 / α) ∂PY :=
          lintegral_mono fun y ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq PX hpq
            (hf'_meas.comp measurable_prodMk_right).aemeasurable
            (hr_meas.comp measurable_prodMk_right).aemeasurable
      _ ≤ ∫⁻ y, essSup (fun y' ↦ (∫⁻ x, f' (x, y') ^ β ∂PX) ^ (1 / β)) PY *
            (∫⁻ x, r (x, y) ^ α ∂PX) ^ α⁻¹ ∂PY := by
          refine lintegral_mono_ae (h_ae.mono fun y hy ↦ ?_)
          rw [one_div α]
          gcongr
      _ = essSup (fun y ↦ (∫⁻ x, f' (x, y) ^ β ∂PX) ^ (1 / β)) PY * sibsonZ α PXY :=
          lintegral_const_mul _ ((hr_meas.pow_const α).lintegral_prod_left'.pow_const α⁻¹)
  exact hstep1.trans (mul_le_mul_right (sibsonZ_le_exp_mul_posSibsonMI_of_one_lt PXY h_ac hα) _)

/-- **Corollary 3 (, random-variable form)**: expectation upper bound
for measurable random variables $X, Y$ under $P$ and $\alpha > 1$. -/
theorem lintegral_rv_le_essSup_mul_exp_rvPosSibsonMI (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (h_ac : jointLaw P X_rv Y_rv ≪ (P.map X_rv).prod (P.map Y_rv))
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) {α : ℝ} (hα : 1 < α) :
    let β := α / (α - 1)
    ∫⁻ ω, f (X_rv ω, Y_rv ω) ∂P ≤
      essSup (fun y ↦ (∫⁻ x, f (x, y) ^ β ∂(P.map X_rv)) ^ (1 / β)) (P.map Y_rv) *
        EReal.exp ((((α - 1) / α : ℝ) : EReal) *
          (rvPosSibsonMI (ENNReal.ofReal α) P X_rv Y_rv : EReal)) := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  have h_ac' : jointLaw P X_rv Y_rv ≪ (jointLaw P X_rv Y_rv).fst.prod (jointLaw P X_rv Y_rv).snd :=
    by rwa [fst_jointLaw P hX hY, snd_jointLaw P hX hY]
  have hmain := lintegral_joint_le_essSup_mul_exp_posSibsonMI (jointLaw P X_rv Y_rv) h_ac'
    hf.aemeasurable hα
  rw [fst_jointLaw P hX hY, snd_jointLaw P hX hY, ← rvPosSibsonMI_def] at hmain
  refine (?_ : ∫⁻ ω, f (X_rv ω, Y_rv ω) ∂P = _).trans_le hmain
  rw [jointLaw_def, lintegral_map hf (hX.prodMk hY)]

/-- **Counterexample refuting $\beta = \frac{\alpha - 1}{\alpha}$ in Corollary 3 at $\alpha = 2$**:
on independent uniform binary random variables (`PXY = PX.prod PY` on `Bool × Bool`, where
$I_2(P_{XY}) = 0$) with strictly positive $f(\mathrm{false}, y) = 1$, $f(\mathrm{true}, y) = 4$,
setting $\beta_{\mathrm{inv}} = \frac{\alpha - 1}{\alpha} = \frac{1}{2}$ makes the RHS of
Corollary 3 equal $(3/2)^2 = 9/4 < 5/2 = \mathbb{E}_{P_{XY}}[f]$. -/
theorem corollary3_beta_inversion_counterexample :
    ∃ (PXY : Measure (Bool × Bool)) (f : Bool × Bool → ℝ≥0∞),
      IsProbabilityMeasure PXY ∧
      PXY ≪ PXY.fst.prod PXY.snd ∧
      Measurable f ∧
      (∀ p, 0 < f p) ∧
      let α : ℝ := 2
      let β_inv : ℝ := (α - 1) / α
      ¬ (∫⁻ p, f p ∂PXY ≤
          essSup (fun y ↦ (∫⁻ x, f (x, y) ^ β_inv ∂PXY.fst) ^ (1 / β_inv)) PXY.snd *
            EReal.exp ((((α - 1) / α : ℝ) : EReal) *
              (posSibsonMI (ENNReal.ofReal α) PXY : EReal))) := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let PXY : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hfst : PXY.fst = uniformBoolMeasure := Measure.fst_prod
  have hsnd : PXY.snd = uniformBoolMeasure := Measure.snd_prod
  have h_ac : PXY ≪ PXY.fst.prod PXY.snd := by rw [hfst, hsnd]
  refine ⟨PXY, counterexampleBoolFn, inferInstance, h_ac, measurable_of_finite _,
    counterexampleBoolFn_pos, ?_⟩
  dsimp only
  have hI0 : posSibsonMI (ENNReal.ofReal 2) PXY = 0 := by
    apply le_antisymm _ zero_le
    rw [posSibsonMI_def]
    refine sInf_le ⟨uniformBoolMeasure, inferInstance, ?_⟩
    change renyiDiv (ENNReal.ofReal 2) PXY (PXY.fst.prod uniformBoolMeasure) = 0
    rw [hfst, renyiDiv_self]
  have hexp : EReal.exp (((((2 : ℝ) - 1) / (2 : ℝ) : ℝ) : EReal) *
      (posSibsonMI (ENNReal.ofReal 2) PXY : EReal)) = 1 := by
    rw [hI0, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero]
  have hβ_val : ((2 : ℝ) - 1) / (2 : ℝ) = 1 / 2 := by norm_num
  have h4_sqrt : ((4 : ℝ≥0) : ℝ≥0∞) ^ ((1 : ℝ) / 2) = ((2 : ℝ≥0) : ℝ≥0∞) := by
    have h4 : ((4 : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
      rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast]
      exact_mod_cast (by norm_num : (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2)
    rw [h4, ← ENNReal.rpow_mul]; norm_num
  have hslice : ∀ y : Bool,
      (∫⁻ x, counterexampleBoolFn (x, y) ^ ((1 : ℝ) / 2) ∂uniformBoolMeasure) ^
        (1 / ((1 : ℝ) / 2)) = ((9 / 4 : ℝ≥0) : ℝ≥0∞) := fun y ↦ by
    have h1div : (1 : ℝ) / ((1 : ℝ) / 2) = 2 := by norm_num
    rw [h1div, lintegral_fintype, Fintype.sum_bool, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton]
    have hf_f : ((1 : ℝ≥0) : ℝ≥0∞) ^ ((1 : ℝ) / 2) = ((1 : ℝ≥0) : ℝ≥0∞) := by simp
    change (((4 : ℝ≥0) : ℝ≥0∞) ^ ((1 : ℝ) / 2) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
      ((1 : ℝ≥0) : ℝ≥0∞) ^ ((1 : ℝ) / 2) * ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ^ (2 : ℝ) =
        ((9 / 4 : ℝ≥0) : ℝ≥0∞)
    rw [h4_sqrt, hf_f, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NNReal.rpow_natCast]
    exact_mod_cast (by norm_num : ((2 : ℝ≥0) * (1 / 2) + 1 * (1 / 2)) ^ 2 = 9 / 4)
  have hess : essSup (fun y ↦ (∫⁻ x, counterexampleBoolFn (x, y) ^ (((2 : ℝ) - 1) / (2 : ℝ))
      ∂PXY.fst) ^ (1 / (((2 : ℝ) - 1) / (2 : ℝ)))) PXY.snd = ((9 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [hβ_val, hfst, hsnd]; simp_rw [hslice]; exact essSup_const' _
  rw [hess, hexp, mul_one, lintegral_counterexampleBoolFn, ENNReal.coe_le_coe]
  intro hle
  exact absurd (NNReal.coe_le_coe.2 hle) (by norm_num)

end Corollary3

end Papers.arxiv_2202_03951
