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
import PaperLib.MeasureTheory.Integral.NegativeMinkowski

/-!
# Closed-Form Expression and $-\infty$ Limit of Negative-Order Sibson MI (`arXiv:2202.03951v1`)

This module formalizes Section III of Amedeo Roberto Esposito, Adrien Vandenbroucque, and Michael
Gastpar, *"On Sibson's $\alpha$-Mutual Information"* (`arXiv:2202.03951v1`), under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations and source correspondence

- Definition 3 & Remark 2 (`conference_041818.tex:202-211`): `negSibsonMI` (defined in
  `Defs.lean`).
- Theorem 1 (, `conference_041818.tex:213-242`):
  `negSibsonInnerFactor`, `negSibsonPartition`, `negSibsonTiltedMeasure`,
  `negRenyiDiv_le_closedForm`, `isProbabilityMeasure_negSibsonTiltedMeasure`,
  `prod_negSibsonTiltedMeasure_ac`, `negRenyiDiv_negSibsonTiltedMeasure_eq`,
  `negSibsonMI_eq_closedForm`, `negSibsonMI_eq_closedForm_one_sub`, `rvNegSibsonMI_eq_closedForm`,
  `negSibsonTiltedMeasure_singleton_fintype`.
- Remark 3 (`conference_041818.tex:243-251`): `ac_prod_marginals_of_finite`,
  `negSibsonPartition_eq_sum_cond_fst_fintype`, `negSibsonPartition_eq_sum_cond_snd_fintype`,
  `negSibsonMI_eq_sum_cond_fst_fintype`, `negSibsonMI_eq_sum_cond_snd_fintype`.
- Theorem 2 (`conference_041818.tex:252-266`): `negInftySibsonMI_eq_fintype`,
  `rvNegInftySibsonMI_eq_fintype`, `tendsto_negSibsonPartition_atBot_fintype`,
  `tendsto_negSibsonMI_atBot_finite`.
- Remark 4 (`conference_041818.tex:267-273`): `negInftySibsonMI_eq_maximalCostLeakage` (in
  `Defs.lean`), `rvNegInftySibsonMI_eq_rvMaximalCostLeakage`, `maximalCostLeakage_eq_fintype`,
  `tendsto_negSibsonMI_atBot_maximalCostLeakage_finite`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for full paper notes).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2202_03951

/-! ### General measure-theoretic partition functional and closed-form expression -/

section MeasureTheoreticClosedForm

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

private lemma ennreal_rpow_anti {a b : ℝ≥0∞} (hab : a ≤ b) {p : ℝ} (hp : p ≤ 0) :
    b ^ p ≤ a ^ p := by
  have h1 : a ^ (-p) ≤ b ^ (-p) := ENNReal.rpow_le_rpow hab (neg_nonneg.2 hp)
  have h2 := ENNReal.inv_le_inv.2 h1
  rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h2

private lemma ereal_mul_le_mul_of_nonpos_left {a b : EReal} (hab : a ≤ b) {c : ℝ}
    (hc : c ≤ 0) :
    (c : EReal) * b ≤ (c : EReal) * a := by
  rcases eq_or_lt_of_le hc with rfl | hneg
  · simp
  · induction a with
    | bot =>
      rw [EReal.coe_mul_bot_of_neg hneg]
      exact le_top
    | coe x =>
      induction b with
      | bot => exact absurd hab (by simp)
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonpos_left (EReal.coe_le_coe_iff.1 hab) hneg.le
      | top =>
        rw [EReal.coe_mul_top_of_neg hneg]
        exact bot_le
    | top =>
      have hb : b = ⊤ := top_le_iff.1 hab
      rw [hb]


/-- Inner conditional $L^\alpha(P_X)$ factor
$$g_\alpha(y) =
  \left(\int_X
    \left(\frac{dP_{XY}}{d(P_X \times P_Y)}(x, y)\right)^\alpha dP_X(x)\right)^{1/\alpha}$$
associated with a joint measure $P_{XY}$ on $X \times Y$. -/
noncomputable def negSibsonInnerFactor (α : ℝ) (PXY : Measure (X × Y)) (y : Y) : ℝ≥0∞ :=
  (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ α⁻¹

/-- Unapplied definitional unfolding of `negSibsonInnerFactor`. -/
theorem negSibsonInnerFactor_def (α : ℝ) (PXY : Measure (X × Y)) :
    negSibsonInnerFactor α PXY =
      fun y ↦ (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ α⁻¹ :=
  (rfl)

/-- Pointwise evaluation of `negSibsonInnerFactor`. -/
@[simp, grind =]
theorem negSibsonInnerFactor_apply (α : ℝ) (PXY : Measure (X × Y)) (y : Y) :
    negSibsonInnerFactor α PXY y =
      (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ α⁻¹ :=
  (rfl)

/-- **Negative-order Sibson partition functional**
$$Z_\alpha(P_{XY}) =
  \mathbb{E}_{P_Y}\left[\mathbb{E}_{P_X}^{1/\alpha}
    \left[\left(\frac{dP_{XY}}{d(P_X \times P_Y)}\right)^\alpha\right]\right].$$ -/
noncomputable def negSibsonPartition (α : ℝ) (PXY : Measure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ y, negSibsonInnerFactor α PXY y ∂PXY.snd

/-- Definitional unfolding of `negSibsonPartition`. -/
theorem negSibsonPartition_def (α : ℝ) (PXY : Measure (X × Y)) :
    negSibsonPartition α PXY = ∫⁻ y, negSibsonInnerFactor α PXY y ∂PXY.snd :=
  (rfl)

/-- **Optimal tilted output measure** $Q_Y^\star$ for negative-order Sibson $\alpha$-mutual
information, defined with density $Z_\alpha(P_{XY})^{-1} g_\alpha(y)$ with respect to $P_Y$. -/
noncomputable def negSibsonTiltedMeasure (α : ℝ) (PXY : Measure (X × Y)) : Measure Y :=
  PXY.snd.withDensity fun y ↦ (negSibsonPartition α PXY)⁻¹ * negSibsonInnerFactor α PXY y

/-- Definitional unfolding of `negSibsonTiltedMeasure`. -/
theorem negSibsonTiltedMeasure_def (α : ℝ) (PXY : Measure (X × Y)) :
    negSibsonTiltedMeasure α PXY =
      PXY.snd.withDensity fun y ↦ (negSibsonPartition α PXY)⁻¹ * negSibsonInnerFactor α PXY y :=
  (rfl)

/-- Measurability of `negSibsonInnerFactor` whenever the first marginal $P_X$ is `SFinite`. -/
theorem measurable_negSibsonInnerFactor (α : ℝ) (PXY : Measure (X × Y)) [SFinite PXY.fst] :
    Measurable (negSibsonInnerFactor α PXY) := by
  rw [negSibsonInnerFactor_def]
  exact (((Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)).pow_const
    α).lintegral_prod_left').pow_const α⁻¹

private lemma lintegral_rnDeriv_fst_eq_one_ae {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) :
    (fun y : Y ↦ ∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ∂PXY.fst) =ᵐ[PXY.snd]
      fun _ ↦ (1 : ℝ≥0∞) := by
  let r := PXY.rnDeriv (PXY.fst.prod PXY.snd)
  have hr_meas : Measurable r := Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hr_meas.lintegral_prod_left'
    measurable_const fun B hB _ ↦ ?_
  have h1 : ∫⁻ y in B, (∫⁻ x, r (x, y) ∂PXY.fst) ∂PXY.snd =
      ∫⁻ p in univ ×ˢ B, r p ∂(PXY.fst.prod PXY.snd) := by
    rw [← lintegral_indicator hB, ← lintegral_indicator (MeasurableSet.univ.prod hB),
      lintegral_prod_symm _ (hr_meas.indicator (MeasurableSet.univ.prod hB)).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> simp [hy]
  have hsnd : PXY (univ ×ˢ B) = PXY.snd B := by
    rw [Measure.snd_apply hB]
    congr 1
    ext ⟨x, y⟩
    simp
  rw [h1, Measure.setLIntegral_rnDeriv' h_ac (MeasurableSet.univ.prod hB), hsnd,
    setLIntegral_const, one_mul]

/-- Under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$, the inner factor satisfies
`negSibsonInnerFactor α PXY y ≤ 1` for $P_Y$-almost every $y$ by reverse Jensen's inequality. -/
theorem negSibsonInnerFactor_le_one_ae {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0) :
    ∀ᵐ y ∂PXY.snd, negSibsonInnerFactor α PXY y ≤ 1 := by
  have hPX_ne0 : PXY.fst ≠ 0 := IsProbabilityMeasure.ne_zero PXY.fst
  have hr_meas : Measurable (PXY.rnDeriv (PXY.fst.prod PXY.snd)) :=
    Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)
  filter_upwards [lintegral_rnDeriv_fst_eq_one_ae h_ac] with y hy
  rw [negSibsonInnerFactor_apply]
  have hslice_meas : Measurable (fun x : X ↦ PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y)) :=
    hr_meas.comp (measurable_id.prodMk (measurable_const (a := y)))
  have hjensen := lintegral_rpow_neg_le hPX_ne0 hslice_meas.aemeasurable hα
  rw [hy, measure_univ, ENNReal.one_rpow, ENNReal.one_rpow, one_mul] at hjensen
  calc (∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α ∂PXY.fst) ^ α⁻¹
      ≤ (1 : ℝ≥0∞) ^ α⁻¹ := ennreal_rpow_anti hjensen (inv_nonpos.2 hα.le)
    _ = 1 := ENNReal.one_rpow _

/-- Under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$, `negSibsonPartition α PXY ≤ 1`. -/
theorem negSibsonPartition_le_one {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0) :
    negSibsonPartition α PXY ≤ 1 := by
  rw [negSibsonPartition_def]
  calc ∫⁻ y, negSibsonInnerFactor α PXY y ∂PXY.snd
      ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂PXY.snd := lintegral_mono_ae (negSibsonInnerFactor_le_one_ae h_ac hα)
    _ = 1 := by simp

private lemma prod_withDensity_snd (PX : Measure X) [SigmaFinite PX]
    (PY : Measure Y) [SigmaFinite PY] {q : Y → ℝ≥0∞} (hq : Measurable q)
    [SigmaFinite (PY.withDensity q)] :
    PX.prod (PY.withDensity q) = (PX.prod PY).withDensity (fun p : X × Y ↦ q p.2) := by
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB)]
  have hfact : (A ×ˢ B).indicator (fun p : X × Y ↦ q p.2) =
      fun p : X × Y ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * (B.indicator q) p.2 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  rw [hfact, lintegral_prod_mul (measurable_const.indicator hA).aemeasurable
    (hq.indicator hB).aemeasurable, lintegral_indicator hA, setLIntegral_const, one_mul,
    lintegral_indicator hB, withDensity_apply _ hB]

private lemma negHellingerIntegral_prod_eq {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {QY : Measure Y} [IsProbabilityMeasure QY]
    (h_prod_ac : PXY.fst.prod QY ≪ PXY) {α : ℝ} (hα : α < 0) :
    negHellingerIntegral α PXY (PXY.fst.prod QY) =
      ∫⁻ y, negSibsonInnerFactor α PXY y ^ α * QY.rnDeriv PXY.snd y ^ (1 - α) ∂PXY.snd := by
  have hprod_ac_0 : PXY.fst.prod QY ≪ PXY.fst.prod PXY.snd := h_prod_ac.trans h_ac
  have hQY_ac : QY ≪ PXY.snd := Measure.AbsolutelyContinuous.mk fun B hB hPYB ↦ by
    have h0 : (PXY.fst.prod PXY.snd) (univ ×ˢ B) = 0 := by
      rw [Measure.prod_prod, hPYB, mul_zero]
    have hQ0 := hprod_ac_0 h0
    rwa [Measure.prod_prod, measure_univ, one_mul] at hQ0
  let q := QY.rnDeriv PXY.snd
  have hq_meas : Measurable q := Measure.measurable_rnDeriv QY PXY.snd
  have hq_sf : SigmaFinite (PXY.snd.withDensity q) := by
    rw [Measure.withDensity_rnDeriv_eq QY PXY.snd hQY_ac]
    infer_instance
  have hwd : PXY.fst.prod QY = (PXY.fst.prod PXY.snd).withDensity (fun p ↦ q p.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq QY PXY.snd hQY_ac]
    exact prod_withDensity_snd PXY.fst PXY.snd hq_meas
  have hrn_prod : (PXY.fst.prod QY).rnDeriv (PXY.fst.prod PXY.snd) =ᵐ[PXY.fst.prod PXY.snd]
      fun p : X × Y ↦ q p.2 := by
    conv_lhs => rw [hwd]
    exact Measure.rnDeriv_withDensity (PXY.fst.prod PXY.snd) (hq_meas.comp measurable_snd)
  rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul h_ac hprod_ac_0 hα]
  have hcongr : ∫⁻ p, PXY.rnDeriv (PXY.fst.prod PXY.snd) p ^ α *
        (PXY.fst.prod QY).rnDeriv (PXY.fst.prod PXY.snd) p ^ (1 - α)
          ∂(PXY.fst.prod PXY.snd) =
      ∫⁻ p, PXY.rnDeriv (PXY.fst.prod PXY.snd) p ^ α * q p.2 ^ (1 - α)
          ∂(PXY.fst.prod PXY.snd) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_prod] with p hp using by rw [hp]
  have hf_meas : Measurable (fun p : X × Y ↦
      PXY.rnDeriv (PXY.fst.prod PXY.snd) p ^ α * q p.2 ^ (1 - α)) :=
    ((Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)).pow_const α).mul
      ((hq_meas.comp measurable_snd).pow_const (1 - α))
  rw [hcongr, lintegral_prod_symm _ hf_meas.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hslice_meas : Measurable (fun x : X ↦ PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α) :=
    ((Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)).comp
      (measurable_id.prodMk (measurable_const (a := y)))).pow_const α
  change ∫⁻ x, PXY.rnDeriv (PXY.fst.prod PXY.snd) (x, y) ^ α * q y ^ (1 - α) ∂PXY.fst = _
  rw [lintegral_mul_const (q y ^ (1 - α)) hslice_meas, negSibsonInnerFactor_apply,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hα.ne, ENNReal.rpow_one]

private lemma partition_rpow_le_negHellingerIntegral {PXY : Measure (X × Y)}
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd)
    (QY : Measure Y) [IsProbabilityMeasure QY] {α : ℝ} (hα : α < 0) :
    negSibsonPartition α PXY ^ α ≤ negHellingerIntegral α PXY (PXY.fst.prod QY) := by
  by_cases h_prod_ac : PXY.fst.prod QY ≪ PXY
  · set H := negHellingerIntegral α PXY (PXY.fst.prod QY)
    set Z := negSibsonPartition α PXY
    rcases eq_or_ne H ∞ with hHtop | hHtop
    · rw [hHtop]; exact le_top
    have hH_eq := negHellingerIntegral_prod_eq h_ac h_prod_ac hα
    have hQY_ac : QY ≪ PXY.snd := Measure.AbsolutelyContinuous.mk fun B hB hPYB ↦ by
      have h0 : (PXY.fst.prod PXY.snd) (univ ×ˢ B) = 0 := by
        rw [Measure.prod_prod, hPYB, mul_zero]
      have hQ0 := (h_prod_ac.trans h_ac) h0
      rwa [Measure.prod_prod, measure_univ, one_mul] at hQ0
    let g := negSibsonInnerFactor α PXY
    let q := QY.rnDeriv PXY.snd
    have hg_meas : Measurable g := measurable_negSibsonInnerFactor α PXY
    have hq_meas : Measurable q := Measure.measurable_rnDeriv QY PXY.snd
    have h1α : 1 < 1 - α := by linarith
    have h1α_pos : 0 < 1 - α := zero_lt_one.trans h1α
    set r_exp : ℝ := 1 - α
    set s_exp : ℝ := (1 - α) / (-α)
    have hrs : r_exp.HolderConjugate s_exp := by
      rw [Real.holderConjugate_iff]
      refine ⟨h1α, ?_⟩
      dsimp [r_exp, s_exp]
      rw [inv_div, inv_eq_one_div, ← add_div, show (1 : ℝ) + -α = 1 - α by ring,
        div_self h1α_pos.ne']
    have hInt_lt_top : ∀ᵐ y ∂PXY.snd, g y ^ α * q y ^ (1 - α) < ∞ :=
      ae_lt_top' ((hg_meas.pow_const α).mul (hq_meas.pow_const (1 - α))).aemeasurable
        (by rwa [← hH_eq])
    have hq_le : ∀ᵐ y ∂PXY.snd,
        q y ≤ (g y ^ α * q y ^ (1 - α)) ^ (1 / r_exp) * g y ^ (1 / s_exp) := by
      filter_upwards [hInt_lt_top, negSibsonInnerFactor_le_one_ae h_ac hα,
        Measure.rnDeriv_lt_top QY PXY.snd] with y hy_fin hg_le1 hq_lt
      rcases eq_or_ne (q y) 0 with hq0 | hq0
      · simp [hq0]
      · have hg0 : g y ≠ 0 := by
          intro hg0
          rw [hg0, ENNReal.zero_rpow_of_neg hα,
            ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hq0) hq_lt.ne).ne'] at hy_fin
          exact lt_irrefl ∞ hy_fin
        have hg_top : g y ≠ ∞ := (lt_of_le_of_lt hg_le1 ENNReal.one_lt_top).ne
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hrs.pos).le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        have hexp_q : (1 - α) * (1 / r_exp) = 1 := by
          dsimp [r_exp]; exact mul_one_div_cancel h1α_pos.ne'
        have hexp_g : α * (1 / r_exp) + 1 / s_exp = 0 := by
          dsimp [r_exp, s_exp]
          have hna : -α ≠ 0 := (neg_pos.2 hα).ne'
          field_simp [h1α_pos.ne', hna]
          ring
        rw [hexp_q, ENNReal.rpow_one, mul_comm (g y ^ _) (q y), mul_assoc,
          ← ENNReal.rpow_add _ _ hg0 hg_top, hexp_g, ENNReal.rpow_zero, mul_one]
    have h1_le : (1 : ℝ≥0∞) ≤ H ^ (1 / r_exp) * Z ^ (1 / s_exp) := by
      have hq_int : ∫⁻ y, q y ∂PXY.snd = 1 := by
        rw [Measure.lintegral_rnDeriv hQY_ac, measure_univ]
      calc (1 : ℝ≥0∞) = ∫⁻ y, q y ∂PXY.snd := hq_int.symm
        _ ≤ ∫⁻ y, (g y ^ α * q y ^ (1 - α)) ^ (1 / r_exp) * g y ^ (1 / s_exp) ∂PXY.snd :=
              lintegral_mono_ae hq_le
        _ ≤ (∫⁻ y, ((g y ^ α * q y ^ (1 - α)) ^ (1 / r_exp)) ^ r_exp ∂PXY.snd) ^ (1 / r_exp) *
              (∫⁻ y, (g y ^ (1 / s_exp)) ^ s_exp ∂PXY.snd) ^ (1 / s_exp) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq PXY.snd hrs
                (((hg_meas.pow_const α).mul
                  (hq_meas.pow_const (1 - α))).pow_const _).aemeasurable
                (hg_meas.pow_const _).aemeasurable
        _ = H ^ (1 / r_exp) * Z ^ (1 / s_exp) := by
              have h1 : ∀ y, ((g y ^ α * q y ^ (1 - α)) ^ (1 / r_exp)) ^ r_exp =
                  g y ^ α * q y ^ (1 - α) := fun y ↦ by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.pos.ne', ENNReal.rpow_one]
              have h2 : ∀ y, (g y ^ (1 / s_exp)) ^ s_exp = g y := fun y ↦ by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hrs.symm.pos.ne', ENNReal.rpow_one]
              simp_rw [h1, h2]
              rw [← hH_eq, ← negSibsonPartition_def]
    have hpow := ENNReal.rpow_le_rpow h1_le h1α_pos.le
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ h1α_pos.le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul] at hpow
    have he1 : 1 / r_exp * r_exp = 1 := one_div_mul_cancel h1α_pos.ne'
    have he2 : 1 / s_exp * r_exp = -α := by
      have h1ne : (1 : ℝ) - α ≠ 0 := h1α_pos.ne'
      dsimp [r_exp, s_exp]
      field_simp [h1ne]
    rw [he1, he2, ENNReal.rpow_one] at hpow
    have hZ0 : Z ≠ 0 := by
      intro hZ0
      rw [hZ0, ENNReal.zero_rpow_of_pos (neg_pos.2 hα), mul_zero] at hpow
      exact zero_lt_one.not_ge hpow
    have hZ_top : Z ≠ ∞ :=
      (lt_of_le_of_lt (negSibsonPartition_le_one h_ac hα) ENNReal.one_lt_top).ne
    calc Z ^ α = 1 * Z ^ α := (one_mul _).symm
      _ ≤ (H * Z ^ (-α)) * Z ^ α := by gcongr
      _ = H * (Z ^ (-α) * Z ^ α) := mul_assoc _ _ _
      _ = H := by
          rw [← ENNReal.rpow_add _ _ hZ0 hZ_top, neg_add_cancel, ENNReal.rpow_zero, mul_one]
  · rw [negHellingerIntegral_of_not_ac_right h_prod_ac hα]
    exact le_top

private lemma inv_sub_one_mul_log_rpow {α : ℝ} (hα : α < 0) (Z : ℝ≥0∞) :
    (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (Z ^ α) =
      ((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z := by
  rw [ENNReal.log_rpow]
  have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  have hdiv_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (by linarith)
  induction hL : ENNReal.log Z with
  | bot =>
    rw [EReal.coe_mul_bot_of_neg hα, EReal.coe_mul_top_of_neg hinv_neg,
      EReal.coe_mul_bot_of_pos hdiv_pos]
  | coe x =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1; ring
  | top =>
    rw [EReal.coe_mul_top_of_neg hα, EReal.coe_mul_bot_of_neg hinv_neg,
      EReal.coe_mul_top_of_pos hdiv_pos]

/-- **Universal negative-order divergence bound**: under $P_{XY} \ll P_X \times P_Y$ and
$\alpha < 0$, for every output probability measure $Q_Y$ on $Y$,
$$D_\alpha(P_{XY} \Vert P_X \times Q_Y) \le
  \frac{\alpha}{\alpha - 1} \log Z_\alpha(P_{XY}).$$ -/
theorem negRenyiDiv_le_closedForm {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) (QY : Measure Y) [IsProbabilityMeasure QY]
    {α : ℝ} (hα : α < 0) :
    negRenyiDiv α PXY (PXY.fst.prod QY) ≤
      ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (negSibsonPartition α PXY) := by
  rw [negRenyiDiv_def, ← inv_sub_one_mul_log_rpow hα (negSibsonPartition α PXY)]
  exact ereal_mul_le_mul_of_nonpos_left
    (ENNReal.log_monotone (partition_rpow_le_negHellingerIntegral h_ac QY hα))
    (inv_nonpos.2 (by linarith))

/-- When `0 < negSibsonPartition α PXY` (under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$),
the optimal tilted measure `negSibsonTiltedMeasure α PXY` is a probability measure on $Y$. -/
theorem isProbabilityMeasure_negSibsonTiltedMeasure {PXY : Measure (X × Y)}
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0)
    (hZ : 0 < negSibsonPartition α PXY) :
    IsProbabilityMeasure (negSibsonTiltedMeasure α PXY) := ⟨by
  have hZ_top : negSibsonPartition α PXY ≠ ∞ :=
    (lt_of_le_of_lt (negSibsonPartition_le_one h_ac hα) ENNReal.one_lt_top).ne
  rw [negSibsonTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_const_mul _ (measurable_negSibsonInnerFactor α PXY),
    ← negSibsonPartition_def, ENNReal.inv_mul_cancel hZ.ne' hZ_top]⟩

/-- When `0 < negSibsonPartition α PXY` (under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$),
the product measure $P_X \times Q_Y^\star$ is absolutely continuous with respect to $P_{XY}$. -/
theorem prod_negSibsonTiltedMeasure_ac {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0)
    (hZ : 0 < negSibsonPartition α PXY) :
    PXY.fst.prod (negSibsonTiltedMeasure α PXY) ≪ PXY := by
  have hQ_prob : IsProbabilityMeasure (negSibsonTiltedMeasure α PXY) :=
    isProbabilityMeasure_negSibsonTiltedMeasure h_ac hα hZ
  refine Measure.AbsolutelyContinuous.mk fun E hE hPXY_E ↦ ?_
  let r := PXY.rnDeriv (PXY.fst.prod PXY.snd)
  have hr_meas : Measurable r := Measure.measurable_rnDeriv PXY (PXY.fst.prod PXY.snd)
  have h0 : ∫⁻ y, (∫⁻ x, E.indicator r (x, y) ∂PXY.fst) ∂PXY.snd = 0 := by
    rw [← lintegral_prod_symm _ (hr_meas.indicator hE).aemeasurable, lintegral_indicator hE,
      Measure.setLIntegral_rnDeriv' h_ac hE, hPXY_E]
  have hae_y : ∀ᵐ y ∂PXY.snd, ∫⁻ x, E.indicator r (x, y) ∂PXY.fst = 0 :=
    (lintegral_eq_zero_iff (hr_meas.indicator hE).lintegral_prod_left').1 h0
  let qstar : Y → ℝ≥0∞ :=
    fun y ↦ (negSibsonPartition α PXY)⁻¹ * negSibsonInnerFactor α PXY y
  have hqstar_meas : Measurable qstar :=
    measurable_const.mul (measurable_negSibsonInnerFactor α PXY)
  have hsf_qstar : SigmaFinite (PXY.snd.withDensity qstar) := by
    rw [← negSibsonTiltedMeasure_def]
    infer_instance
  have hind_meas : Measurable (E.indicator fun p : X × Y ↦ qstar p.2) :=
    (hqstar_meas.comp measurable_snd).indicator hE
  rw [negSibsonTiltedMeasure_def, prod_withDensity_snd PXY.fst PXY.snd hqstar_meas,
    withDensity_apply _ hE, ← lintegral_indicator hE,
    lintegral_prod_symm _ hind_meas.aemeasurable]
  refine (lintegral_eq_zero_iff hind_meas.lintegral_prod_left').2 ?_
  filter_upwards [hae_y] with y hy
  rcases eq_or_ne (negSibsonInnerFactor α PXY y) 0 with hg0 | hg_pos
  · have hqy0 : qstar y = 0 := by dsimp [qstar]; rw [hg0, mul_zero]
    dsimp only [Pi.zero_apply]
    have hzero : ∀ x : X, E.indicator (fun p : X × Y ↦ qstar p.2) (x, y) = 0 := fun x ↦ by
      by_cases hx : (x, y) ∈ E <;> simp [hx, hqy0]
    simp_rw [hzero]
    exact lintegral_zero
  · have hA_lt_top : ∫⁻ x, r (x, y) ^ α ∂PXY.fst < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      exact hg_pos (by
        rw [negSibsonInnerFactor_apply, htop, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hα)])
    have hr_pos_ae : ∀ᵐ x ∂PXY.fst, r (x, y) ≠ 0 := by
      filter_upwards [ae_lt_top'
        ((hr_meas.comp (measurable_id.prodMk (measurable_const (a := y)))).pow_const
          α).aemeasurable hA_lt_top.ne] with x hx hrx0
      change r (x, y) ^ α < ∞ at hx
      rw [hrx0, ENNReal.zero_rpow_of_neg hα] at hx
      exact lt_irrefl ∞ hx
    have hind_zero : ∀ᵐ x ∂PXY.fst, E.indicator r (x, y) = 0 :=
      (lintegral_eq_zero_iff
        ((hr_meas.indicator hE).comp (measurable_id.prodMk (measurable_const (a := y))))).1 hy
    refine (lintegral_eq_zero_iff
      (hind_meas.comp (measurable_id.prodMk (measurable_const (a := y))))).2 ?_
    filter_upwards [hr_pos_ae, hind_zero] with x hrx hix
    dsimp only [Function.comp_apply, id_eq] at hix ⊢
    by_cases hxE : (x, y) ∈ E
    · exact absurd (by simpa [hxE] using hix) hrx
    · simp [hxE]

/-- **Attainment of the closed-form value at the tilted output measure $Q_Y^\star$**: when
`0 < negSibsonPartition α PXY` (under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$),
$$D_\alpha(P_{XY} \Vert P_X \times Q_Y^\star) =
  \frac{\alpha}{\alpha - 1} \log Z_\alpha(P_{XY}).$$ -/
theorem negRenyiDiv_negSibsonTiltedMeasure_eq {PXY : Measure (X × Y)}
    [IsProbabilityMeasure PXY] (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0)
    (hZ : 0 < negSibsonPartition α PXY) :
    negRenyiDiv α PXY (PXY.fst.prod (negSibsonTiltedMeasure α PXY)) =
      ((α / (α - 1) : ℝ) : EReal) * ENNReal.log (negSibsonPartition α PXY) := by
  have : IsProbabilityMeasure (negSibsonTiltedMeasure α PXY) :=
    isProbabilityMeasure_negSibsonTiltedMeasure h_ac hα hZ
  set Z := negSibsonPartition α PXY
  have hZ_top : Z ≠ ∞ :=
    (lt_of_le_of_lt (negSibsonPartition_le_one h_ac hα) ENNReal.one_lt_top).ne
  let g := negSibsonInnerFactor α PXY
  have hg_meas : Measurable g := measurable_negSibsonInnerFactor α PXY
  have hrn_Qstar : (negSibsonTiltedMeasure α PXY).rnDeriv PXY.snd =ᵐ[PXY.snd]
      fun y ↦ Z⁻¹ * g y := by
    conv_lhs => rw [negSibsonTiltedMeasure_def]
    exact Measure.rnDeriv_withDensity PXY.snd (measurable_const.mul hg_meas)
  have hH_eq : negHellingerIntegral α PXY (PXY.fst.prod (negSibsonTiltedMeasure α PXY)) =
      Z ^ α := by
    rw [negHellingerIntegral_prod_eq h_ac (prod_negSibsonTiltedMeasure_ac h_ac hα hZ) hα]
    have h1α_pos : 0 < 1 - α := by linarith
    have hcongr : ∫⁻ y, g y ^ α * (negSibsonTiltedMeasure α PXY).rnDeriv PXY.snd y ^ (1 - α)
          ∂PXY.snd =
        ∫⁻ y, Z ^ (α - 1) * g y ∂PXY.snd := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn_Qstar, negSibsonInnerFactor_le_one_ae h_ac hα] with y hy hg_le1
      rw [hy]
      rcases eq_or_ne (g y) 0 with hg0 | hg0
      · simp [hg0, ENNReal.zero_rpow_of_pos h1α_pos]
      · have hg_top : g y ≠ ∞ := (lt_of_le_of_lt hg_le1 ENNReal.one_lt_top).ne
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1α_pos.le, ENNReal.inv_rpow,
          ← ENNReal.rpow_neg, show -(1 - α) = α - 1 by ring,
          mul_comm (g y ^ α), mul_assoc, ← ENNReal.rpow_add _ _ hg0 hg_top,
          sub_add_cancel, ENNReal.rpow_one]
    rw [hcongr, lintegral_const_mul _ hg_meas, ← negSibsonPartition_def]
    calc Z ^ (α - 1) * Z = Z ^ (α - 1) * Z ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = Z ^ α := by rw [← ENNReal.rpow_add _ _ hZ.ne' hZ_top]; simp
  rw [negRenyiDiv_def, hH_eq, inv_sub_one_mul_log_rpow hα Z]

/-- **Closed-form expression for negative-order Sibson $\alpha$-mutual information**: for any
joint probability measure $P_{XY}$ on $X \times Y$ satisfying $P_{XY} \ll P_X \times P_Y$ and any
$\alpha < 0$,
$$I_\alpha(P_{XY}) = -\frac{\alpha}{\alpha - 1}
  \log \mathbb{E}_{P_Y}\left[\mathbb{E}_{P_X}^{1/\alpha}
    \left[\left(\frac{dP_{XY}}{d(P_X \times P_Y)}\right)^\alpha\right]\right].$$ -/
theorem negSibsonMI_eq_closedForm {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0) :
    negSibsonMI α PXY =
      ((-((α / (α - 1) : ℝ) : EReal)) * ENNReal.log (negSibsonPartition α PXY)).toENNReal := by
  set Z := negSibsonPartition α PXY
  set S : Set EReal := (fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
    {QY : Measure Y | IsProbabilityMeasure QY}
  have hsSup_eq : sSup S = ((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨QY, hQY, rfl⟩
      have : IsProbabilityMeasure QY := hQY
      exact negRenyiDiv_le_closedForm h_ac QY hα
    · rcases eq_or_ne Z 0 with hZ0 | hZ0
      · have hdiv_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (by linarith)
        rw [hZ0, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hdiv_pos]
        exact bot_le
      · have hZ_pos : 0 < Z := pos_iff_ne_zero.2 hZ0
        have hQstar : IsProbabilityMeasure (negSibsonTiltedMeasure α PXY) :=
          isProbabilityMeasure_negSibsonTiltedMeasure h_ac hα hZ_pos
        rw [← negRenyiDiv_negSibsonTiltedMeasure_eq h_ac hα hZ_pos]
        exact le_sSup ⟨negSibsonTiltedMeasure α PXY, hQstar, rfl⟩
  rw [negSibsonMI_def, hsSup_eq]
  have hneg_mul : -(((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z) =
      (-((α / (α - 1) : ℝ) : EReal)) * ENNReal.log Z := by
    have hdiv_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (by linarith)
    have hndiv_neg : -(α / (α - 1)) < 0 := neg_lt_zero.2 hdiv_pos
    induction ENNReal.log Z with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hdiv_pos, EReal.neg_bot, ← EReal.coe_neg,
        EReal.coe_mul_bot_of_neg hndiv_neg]
    | coe x =>
      rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul, neg_mul]
    | top =>
      rw [EReal.coe_mul_top_of_pos hdiv_pos, EReal.neg_top, ← EReal.coe_neg,
        EReal.coe_mul_top_of_neg hndiv_neg]
  rw [hneg_mul]

/-- Closed-form expression for `negSibsonMI` written with the positive-denominator prefactor
$\alpha / (1 - \alpha)$. -/
theorem negSibsonMI_eq_closedForm_one_sub {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    (h_ac : PXY ≪ PXY.fst.prod PXY.snd) {α : ℝ} (hα : α < 0) :
    negSibsonMI α PXY =
      (((α / (1 - α) : ℝ) : EReal) * ENNReal.log (negSibsonPartition α PXY)).toENNReal := by
  have hsign : -(α / (α - 1)) = α / (1 - α) := by
    have h1 : α - 1 ≠ 0 := by linarith
    have h2 : 1 - α ≠ 0 := by linarith
    field_simp
    ring
  rw [negSibsonMI_eq_closedForm h_ac hα, ← EReal.coe_neg, hsign]

/-- **Random-variable closed-form expression for negative-order Sibson $\alpha$-mutual
information** under $P_{XY} \ll P_X \times P_Y$ and $\alpha < 0$. -/
theorem rvNegSibsonMI_eq_closedForm (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (h_ac : jointLaw P X_rv Y_rv ≪ (jointLaw P X_rv Y_rv).fst.prod (jointLaw P X_rv Y_rv).snd)
    {α : ℝ} (hα : α < 0) :
    rvNegSibsonMI α P X_rv Y_rv =
      ((-((α / (α - 1) : ℝ) : EReal)) *
        ENNReal.log (negSibsonPartition α (jointLaw P X_rv Y_rv))).toENNReal := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  rw [rvNegSibsonMI_def, negSibsonMI_eq_closedForm h_ac hα]

/-- **Random-variable equivalence $I_{-\infty}(X, Y) = \mathcal{L}^c(X \to Y)$**: for any pair of
random variables $X, Y$ under $P$,
`rvNegInftySibsonMI P X_rv Y_rv = rvMaximalCostLeakage P X_rv Y_rv`. -/
theorem rvNegInftySibsonMI_eq_rvMaximalCostLeakage (P : Measure Ω)
    (X_rv : Ω → X) (Y_rv : Ω → Y) :
    rvNegInftySibsonMI P X_rv Y_rv = rvMaximalCostLeakage P X_rv Y_rv := by
  rw [rvNegInftySibsonMI_def, rvMaximalCostLeakage_def, negInftySibsonMI_eq_maximalCostLeakage]

end MeasureTheoreticClosedForm

/-! ### Discrete closed-form PMF expressions, $-\infty$ limit, and maximal-cost leakage -/

section DiscreteClosedFormAndLimit

private lemma nonempty_pos_singleton {Z : Type*} [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] :
    Nonempty {z : Z // 0 < μ {z}} := by
  cases nonempty_fintype Z
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h1 : μ univ = 0 := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun z _ ↦
      nonpos_iff_eq_zero.1 (not_lt.1 fun hz ↦ hemp.false ⟨z, hz⟩)
  rw [measure_univ] at h1
  exact one_ne_zero h1

private lemma rnDeriv_singleton_of_ne_zero {Z : Type*} [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ ν : Measure Z) [IsFiniteMeasure ν]
    (h_ac : μ ≪ ν) {z : Z} (hz : ν {z} ≠ 0) :
    μ.rnDeriv ν z = μ {z} / ν {z} := by
  cases nonempty_fintype Z
  have hint : ∫⁻ w in {z}, μ.rnDeriv ν w ∂ν = μ {z} :=
    Measure.setLIntegral_rnDeriv' h_ac (measurableSet_singleton z)
  rw [← lintegral_indicator (measurableSet_singleton z), lintegral_fintype,
    Finset.sum_eq_single z (fun w _ hw ↦ by simp [hw]) (by simp),
    indicator_of_mem (mem_singleton z)] at hint
  rw [← hint, ENNReal.mul_div_cancel_right hz (measure_ne_top ν _)]

private lemma ennreal_mul_rpow_of_pos_ne_top {u v : ℝ≥0∞} (hu0 : u ≠ 0) (hut : u ≠ ∞)
    (hv0 : v ≠ 0) (hvt : v ≠ ∞) (p : ℝ) :
    (u * v) ^ p = u ^ p * v ^ p := by
  lift u to ℝ≥0 using hut
  lift v to ℝ≥0 using hvt
  have hup : 0 < (u : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hu0))
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hv0))
  have hu_of : (u : ℝ≥0∞) = ENNReal.ofReal (u : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  have hv_of : (v : ℝ≥0∞) = ENNReal.ofReal (v : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  have huv_of : (u : ℝ≥0∞) * (v : ℝ≥0∞) = ENNReal.ofReal ((u : ℝ) * (v : ℝ)) := by
    rw [hu_of, hv_of, ENNReal.ofReal_mul hup.le]
  rw [huv_of, hu_of, hv_of, ENNReal.ofReal_rpow_of_pos (mul_pos hup hvp),
    ENNReal.ofReal_rpow_of_pos hup, ENNReal.ofReal_rpow_of_pos hvp,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hup.le _), Real.mul_rpow hup.le hvp.le]

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (continuous_add.tendsto _).comp
      ((hf i (Finset.mem_insert_self i t)).prodMk_nhds
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- On finite measurable singleton spaces $X$ and $Y$, every joint measure $P_{XY}$ satisfies
$P_{XY} \ll P_X \times P_Y$ unconditionally. -/
theorem ac_prod_marginals_of_finite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) :
    PXY ≪ PXY.fst.prod PXY.snd := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  classical
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy ↦ ?_
  have h0 : (PXY.fst.prod PXY.snd) {(x, y)} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hxy)) hs
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at h0
  rcases h0 with hx0 | hy0
  · exact le_antisymm
      ((measure_mono
        (show ({(x, y)} : Set (X × Y)) ⊆ Prod.fst ⁻¹' {x} by simp)).trans_eq
        (by rw [← Measure.fst_apply (measurableSet_singleton x), hx0])) zero_le
  · exact le_antisymm
      ((measure_mono
        (show ({(x, y)} : Set (X × Y)) ⊆ Prod.snd ⁻¹' {y} by simp)).trans_eq
        (by rw [← Measure.snd_apply (measurableSet_singleton y), hy0])) zero_le

/-- **First discrete PMF representation of `negSibsonPartition`**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$ and $\alpha \in \mathbb{R}$,
$$Z_\alpha(P_{XY}) = \sum_{y \in Y} p_Y(y)
  \left(\sum_{x \in X}
    \left(\frac{p_{X \mid Y = y}(x)}{p_X(x)}\right)^\alpha p_X(x)\right)^{1/\alpha}$$
where $p_{X \mid Y = y}(x) = P_{XY}(\{(x, y)\}) / P_Y(\{y\})$. -/
theorem negSibsonPartition_eq_sum_cond_fst_fintype {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] (α : ℝ) :
    negSibsonPartition α PXY =
      ∑ y : Y, PXY.snd {y} *
        (∑ x : X, ((PXY {(x, y)} / PXY.snd {y}) / PXY.fst {x}) ^ α * PXY.fst {x}) ^ α⁻¹ := by
  have h_ac := ac_prod_marginals_of_finite PXY
  rw [negSibsonPartition_def, lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : PXY.snd {y} = 0
  · simp [hy0]
  · rw [mul_comm _ (PXY.snd {y})]
    congr 1
    rw [negSibsonInnerFactor_apply, lintegral_fintype]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : PXY.fst {x} = 0
    · simp [hx0]
    · have hprod0 : (PXY.fst.prod PXY.snd) {(x, y)} ≠ 0 := by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod]
        exact mul_ne_zero hx0 hy0
      rw [rnDeriv_singleton_of_ne_zero PXY (PXY.fst.prod PXY.snd) h_ac hprod0,
        ← Set.singleton_prod_singleton, Measure.prod_prod]
      congr 2
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl hx0) (Or.inr hy0), mul_assoc]

/-- **Second discrete PMF representation of `negSibsonPartition`**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$ and $\alpha < 0$,
$$Z_\alpha(P_{XY}) = \sum_{y \in Y}
  \left(\sum_{x \in X} p_{Y \mid X = x}(y)^\alpha p_X(x)\right)^{1/\alpha}$$
where $p_{Y \mid X = x}(y) = P_{XY}(\{(x, y)\}) / P_X(\{x\})$. -/
theorem negSibsonPartition_eq_sum_cond_snd_fintype {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] {α : ℝ} (hα : α < 0) :
    negSibsonPartition α PXY =
      ∑ y : Y, (∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}) ^ α⁻¹ := by
  rw [negSibsonPartition_eq_sum_cond_fst_fintype PXY α]
  obtain ⟨⟨x₀, hx₀_pos⟩⟩ := nonempty_pos_singleton PXY.fst
  have hx₀ : PXY.fst {x₀} ≠ 0 := hx₀_pos.ne'
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : PXY.snd {y} = 0
  · have hxy0 : PXY {(x₀, y)} = 0 :=
      le_antisymm
        ((measure_mono
          (show ({(x₀, y)} : Set (X × Y)) ⊆ Prod.snd ⁻¹' {y} by simp)).trans_eq
          (by rw [← Measure.snd_apply (measurableSet_singleton y), hy0])) zero_le
    have hsum_top : (∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}) = ∞ := by
      rw [← top_le_iff]
      calc (∞ : ℝ≥0∞) = (PXY {(x₀, y)} / PXY.fst {x₀}) ^ α * PXY.fst {x₀} := by
            rw [hxy0, ENNReal.zero_div, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul hx₀]
        _ ≤ ∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x} :=
            Finset.single_le_sum (f := fun x : X ↦ (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x})
              (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)
    rw [hy0, zero_mul, hsum_top, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hα)]
  · have hy_top : PXY.snd {y} ≠ ∞ := measure_ne_top PXY.snd _
    have hfactor : ∀ x : X,
        ((PXY {(x, y)} / PXY.snd {y}) / PXY.fst {x}) ^ α * PXY.fst {x} =
          (PXY.snd {y}) ^ (-α) * ((PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}) := fun x ↦ by
      by_cases hx : PXY.fst {x} = 0
      · simp [hx]
      · have hdiv_eq : (PXY {(x, y)} / PXY.snd {y}) / PXY.fst {x} =
            (PXY.snd {y})⁻¹ * (PXY {(x, y)} / PXY.fst {x}) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ← mul_assoc, mul_comm (PXY.fst {x})⁻¹, mul_assoc]
        rw [hdiv_eq]
        rcases eq_or_ne (PXY {(x, y)}) 0 with hxy0 | hxy0
        · rw [hxy0, ENNReal.zero_div, mul_zero, ENNReal.zero_rpow_of_neg hα,
            ENNReal.top_mul hx,
            ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hy0) hy_top).ne']
        · rw [ennreal_mul_rpow_of_pos_ne_top (ENNReal.inv_ne_zero.2 hy_top)
              (ENNReal.inv_ne_top.2 hy0)
              (ENNReal.div_pos hxy0 (measure_ne_top PXY.fst _)).ne'
              (ENNReal.div_ne_top (measure_ne_top PXY _) hx) α,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc]
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    set S_x := ∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}
    have hpy_pos : 0 < PXY.snd {y} := pos_iff_ne_zero.2 hy0
    have hpy_pow_pos : (PXY.snd {y}) ^ (-α) ≠ 0 := (ENNReal.rpow_pos hpy_pos hy_top).ne'
    have hpy_pow_top : (PXY.snd {y}) ^ (-α) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.2 hα.le) hy_top
    rcases eq_or_ne S_x ∞ with hStop | hStop
    · rw [hStop, ENNReal.mul_top hpy_pow_pos, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hα),
        mul_zero]
    rcases eq_or_ne S_x 0 with hS0 | hS0
    · exfalso
      rw [Finset.sum_eq_zero_iff] at hS0
      have h0 := hS0 x₀ (Finset.mem_univ x₀)
      have hpow0 := (mul_eq_zero.1 h0).resolve_right hx₀
      have hdiv_top : PXY {(x₀, y)} / PXY.fst {x₀} ≠ ∞ :=
        ENNReal.div_ne_top (measure_ne_top PXY _) hx₀
      rcases eq_or_ne (PXY {(x₀, y)} / PXY.fst {x₀}) 0 with hd0 | hd0
      · rw [hd0, ENNReal.zero_rpow_of_neg hα] at hpow0
        exact ENNReal.top_ne_zero hpow0
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hd0) hdiv_top).ne' hpow0
    · rw [ennreal_mul_rpow_of_pos_ne_top hpy_pow_pos hpy_pow_top hS0 hStop α⁻¹,
        ← ENNReal.rpow_mul,
        show -α * α⁻¹ = -1 by rw [neg_mul, mul_inv_cancel₀ hα.ne],
        ENNReal.rpow_neg_one, ← mul_assoc, ENNReal.mul_inv_cancel hy0 hy_top, one_mul]

/-- **First discrete closed-form expression for `negSibsonMI`**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$ and $\alpha < 0$,
$$I_\alpha(P_{XY}) = \frac{\alpha}{1 - \alpha} \log \sum_{y \in Y} p_Y(y)
  \left(\sum_{x \in X}
    \left(\frac{p_{X \mid Y = y}(x)}{p_X(x)}\right)^\alpha p_X(x)\right)^{1/\alpha}.$$ -/
theorem negSibsonMI_eq_sum_cond_fst_fintype {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] {α : ℝ} (hα : α < 0) :
    negSibsonMI α PXY =
      (((α / (1 - α) : ℝ) : EReal) * ENNReal.log
        (∑ y : Y, PXY.snd {y} *
          (∑ x : X,
            ((PXY {(x, y)} / PXY.snd {y}) / PXY.fst {x}) ^ α * PXY.fst {x}) ^ α⁻¹)).toENNReal := by
  rw [negSibsonMI_eq_closedForm_one_sub (ac_prod_marginals_of_finite PXY) hα,
    negSibsonPartition_eq_sum_cond_fst_fintype PXY α]

/-- **Second discrete closed-form expression for `negSibsonMI`**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$ and $\alpha < 0$,
$$I_\alpha(P_{XY}) = \frac{\alpha}{1 - \alpha} \log \sum_{y \in Y}
  \left(\sum_{x \in X} p_{Y \mid X = x}(y)^\alpha p_X(x)\right)^{1/\alpha}.$$ -/
theorem negSibsonMI_eq_sum_cond_snd_fintype {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] {α : ℝ} (hα : α < 0) :
    negSibsonMI α PXY =
      (((α / (1 - α) : ℝ) : EReal) * ENNReal.log
        (∑ y : Y, (∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}) ^ α⁻¹)).toENNReal := by
  rw [negSibsonMI_eq_closedForm_one_sub (ac_prod_marginals_of_finite PXY) hα,
    negSibsonPartition_eq_sum_cond_snd_fintype PXY hα]

/-- **Discrete singleton formula for the optimal tilted distribution $Q_Y^\star$**: on finite
measurable singleton spaces $X$ and $Y$, for $\alpha < 0$,
$$Q_Y^\star(\{y\}) =
  \frac{p_Y(y) \left(\sum_x p_{X \mid Y = y}(x)^\alpha p_X(x)^{1 - \alpha}\right)^{1/\alpha}}
    {Z_\alpha(P_{XY})}.$$ -/
theorem negSibsonTiltedMeasure_singleton_fintype {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] {α : ℝ} (hα : α < 0) (y : Y) :
    negSibsonTiltedMeasure α PXY {y} =
      (negSibsonPartition α PXY)⁻¹ *
        (PXY.snd {y} *
          (∑ x : X, (PXY {(x, y)} / PXY.snd {y}) ^ α * PXY.fst {x} ^ (1 - α)) ^ α⁻¹) := by
  cases nonempty_fintype Y
  have h_ac := ac_prod_marginals_of_finite PXY
  rw [negSibsonTiltedMeasure_def, withDensity_apply _ (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton y), lintegral_fintype,
    Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy']) (by simp),
    indicator_of_mem (mem_singleton y)]
  by_cases hy0 : PXY.snd {y} = 0
  · simp [hy0]
  · rw [mul_assoc, mul_comm (negSibsonInnerFactor α PXY y) (PXY.snd {y})]
    congr 2
    rw [negSibsonInnerFactor_apply, lintegral_fintype]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1α_pos : 0 < 1 - α := by linarith
    by_cases hx0 : PXY.fst {x} = 0
    · simp [hx0, ENNReal.zero_rpow_of_pos h1α_pos]
    · have hprod0 : (PXY.fst.prod PXY.snd) {(x, y)} ≠ 0 := by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod]
        exact mul_ne_zero hx0 hy0
      rw [rnDeriv_singleton_of_ne_zero PXY (PXY.fst.prod PXY.snd) h_ac hprod0,
        ← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
      have hdiv_eq : PXY {(x, y)} / (PXY.fst {x} * PXY.snd {y}) =
          (PXY.fst {x})⁻¹ * (PXY {(x, y)} / PXY.snd {y}) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl hx0) (Or.inr hy0), mul_assoc]
      rw [hdiv_eq]
      rcases eq_or_ne (PXY {(x, y)}) 0 with hxy0 | hxy0
      · rw [hxy0, ENNReal.zero_div, mul_zero, ENNReal.zero_rpow_of_neg hα,
          ENNReal.top_mul hx0,
          ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hx0)
            (measure_ne_top PXY.fst _)).ne']
      · rw [ennreal_mul_rpow_of_pos_ne_top
            (ENNReal.inv_ne_zero.2 (measure_ne_top PXY.fst _))
            (ENNReal.inv_ne_top.2 hx0)
            (ENNReal.div_pos hxy0 (measure_ne_top PXY.snd _)).ne'
            (ENNReal.div_ne_top (measure_ne_top PXY _) hy0) α,
          ENNReal.inv_rpow, ← ENNReal.rpow_neg,
          mul_comm ((PXY.fst {x}) ^ (-α)), mul_assoc]
        congr 1
        calc PXY.fst {x} ^ (-α) * PXY.fst {x}
            = PXY.fst {x} ^ (-α) * PXY.fst {x} ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = PXY.fst {x} ^ (1 - α) := by
            rw [← ENNReal.rpow_add _ _ hx0 (measure_ne_top PXY.fst _),
              show -α + 1 = 1 - α by ring]

/-! #### Discrete closed-form and $\alpha \to -\infty$ limit for $I_{-\infty}(X, Y)$ -/

/-- **Discrete closed-form expression for $I_{-\infty}(P_{XY})$**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$,
$$I_{-\infty}(P_{XY}) =
  -\log \sum_{y \in Y}
    \left(\min_{x : P_X(\{x\}) > 0} \frac{P_{XY}(\{(x, y)\})}{P_X(\{x\})}\right).$$ -/
theorem negInftySibsonMI_eq_fintype {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    negInftySibsonMI PXY =
      (-ENNReal.log (∑ y : Y,
        ⨅ x : {x : X // 0 < PXY.fst {x}}, PXY {(x.1, y)} / PXY.fst {x.1})).toENNReal := by
  cases nonempty_fintype X
  let PX := PXY.fst
  have hne : Nonempty {x : X // 0 < PX {x}} := nonempty_pos_singleton PX
  obtain ⟨x₀⟩ := hne
  let m : Y → ℝ≥0∞ := fun y ↦ ⨅ x : {x : X // 0 < PX {x}}, PXY {(x.1, y)} / PX {x.1}
  let S_min : ℝ≥0∞ := ∑ y : Y, m y
  have hS_le1 : S_min ≤ 1 := by
    have hsum_x0 : ∑ y : Y, PXY {(x₀.1, y)} = PX {x₀.1} := by
      rw [Measure.fst_apply (measurableSet_singleton x₀.1)]
      have hpre : Prod.fst ⁻¹' ({x₀.1} : Set X) =
          (Finset.univ.map ⟨fun y : Y ↦ (x₀.1, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :
            Set (X × Y)) := by
        ext ⟨x', y'⟩
        simp only [mem_preimage, mem_singleton_iff, Finset.coe_map, mem_image, Finset.mem_coe,
          Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨y', h.symm, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx.symm⟩
      rw [hpre, ← sum_measure_singleton, Finset.sum_map]
      rfl
    calc S_min = ∑ y : Y, m y := rfl
      _ ≤ ∑ y : Y, PXY {(x₀.1, y)} / PX {x₀.1} :=
          Finset.sum_le_sum fun y _ ↦ iInf_le _ x₀
      _ = PX {x₀.1} / PX {x₀.1} := by
          rw [← hsum_x0, ENNReal.div_eq_inv_mul, Finset.mul_sum]
          simp_rw [ENNReal.div_eq_inv_mul]
      _ = 1 := ENNReal.div_self x₀.2.ne' (measure_ne_top PX _)
  have hS_top : S_min ≠ ∞ := (lt_of_le_of_lt hS_le1 ENNReal.one_lt_top).ne
  rw [negInftySibsonMI_eq_maximalCostLeakage, maximalCostLeakage_def]
  change sInf ((fun QY : Measure Y ↦ maxDiv (PX.prod QY) PXY) '' {QY | IsProbabilityMeasure QY}) =
    (-ENNReal.log S_min).toENNReal
  have hlower : ∀ QY : Measure Y, IsProbabilityMeasure QY →
      (-ENNReal.log S_min).toENNReal ≤ maxDiv (PX.prod QY) PXY := fun QY hQY ↦ by
    have : IsProbabilityMeasure QY := hQY
    have : Nonempty {x : X // 0 < PX {x}} := ⟨x₀⟩
    by_cases htop : maxDiv (PX.prod QY) PXY = ∞
    · rw [htop]; exact le_top
    · have hle := (maxDiv_le_iff htop).1 le_rfl
      set k : ℝ≥0∞ := EReal.exp (maxDiv (PX.prod QY) PXY : EReal)
      have hk_top : k ≠ ∞ := by
        intro hktop
        have := congrArg ENNReal.log hktop
        rw [EReal.log_exp, ENNReal.log_top, EReal.coe_ennreal_eq_top_iff] at this
        exact htop this
      have hQY_le : ∀ y : Y, QY {y} ≤ k * m y := fun y ↦ by
        obtain ⟨xm, hxm⟩ := Finite.exists_min fun x : {x : X // 0 < PX {x}} ↦
          PXY {(x.1, y)} / PX {x.1}
        have hm_eq : m y = PXY {(xm.1, y)} / PX {xm.1} :=
          le_antisymm (iInf_le _ xm) (le_iInf hxm)
        rw [hm_eq]
        have hsing := hle ({(xm.1, y)} : Set (X × Y))
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, smul_apply,
          smul_eq_mul, Set.singleton_prod_singleton] at hsing
        have hdiv : QY {y} ≤ (k * PXY {(xm.1, y)}) / PX {xm.1} :=
          ENNReal.le_div_iff_mul_le (Or.inl xm.2.ne') (Or.inl (measure_ne_top PX _)) |>.2
            (by simpa [mul_comm] using hsing)
        rwa [mul_div_assoc] at hdiv
      have h1_le : 1 ≤ k * S_min := by
        calc (1 : ℝ≥0∞) = ∑ y : Y, QY {y} := by
              rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
          _ ≤ ∑ y : Y, k * m y := Finset.sum_le_sum fun y _ ↦ hQY_le y
          _ = k * S_min := (Finset.mul_sum _ _ _).symm
      have hS0 : S_min ≠ 0 := by
        intro hS0
        rw [hS0, mul_zero] at h1_le
        exact zero_lt_one.not_ge h1_le
      have hinv_le : S_min⁻¹ ≤ k := by
        calc S_min⁻¹ = S_min⁻¹ * 1 := (mul_one _).symm
          _ ≤ S_min⁻¹ * (k * S_min) := by gcongr
          _ = k * (S_min⁻¹ * S_min) := by ring
          _ = k := by rw [ENNReal.inv_mul_cancel hS0 hS_top, mul_one]
      have hlog := ENNReal.log_monotone hinv_le
      rw [ENNReal.log_inv, EReal.log_exp] at hlog
      exact (EReal.toENNReal_le_toENNReal hlog).trans_eq EReal.toENNReal_coe
  refine le_antisymm ?_ (le_sInf fun _ ⟨QY, hQY, hz⟩ ↦ hz ▸ hlower QY hQY)
  rcases eq_or_ne S_min 0 with hS0 | hS0
  · rw [hS0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]
    exact le_top
  · let Qmin : Measure Y := S_min⁻¹ • Measure.sum fun y : Y ↦ m y • Measure.dirac y
    have hQmin_apply : ∀ y : Y, Qmin {y} = S_min⁻¹ * m y := fun y ↦ by
      rw [smul_apply, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype,
        Finset.sum_eq_single y (fun y' _ hy' ↦ by
          rw [smul_apply, Measure.dirac_apply' y' (measurableSet_singleton y),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hy'), smul_zero]) (by simp)]
      simp [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y)]
    have hQmin_prob : IsProbabilityMeasure Qmin := ⟨by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      simp_rw [hQmin_apply]
      rw [← Finset.mul_sum, ENNReal.inv_mul_cancel hS0 hS_top]⟩
    have hmem : maxDiv (PX.prod Qmin) PXY ∈
        (fun QY : Measure Y ↦ maxDiv (PX.prod QY) PXY) '' {QY | IsProbabilityMeasure QY} :=
      ⟨Qmin, hQmin_prob, rfl⟩
    refine (sInf_le hmem).trans ?_
    set c : ℝ≥0∞ := (-ENNReal.log S_min).toENNReal
    have h1_le_inv : 1 ≤ S_min⁻¹ := by
      rw [← inv_one]
      exact ENNReal.inv_le_inv.2 hS_le1
    have hc_eq : c = (ENNReal.log S_min⁻¹).toENNReal := by rw [ENNReal.log_inv]
    have hc_top : c ≠ ∞ := by
      rw [hc_eq]
      have hlt : ENNReal.log S_min⁻¹ < ⊤ :=
        (ENNReal.log_strictMono (lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2 hS0))).trans_eq
          ENNReal.log_top
      intro hctop
      exact hlt.ne (EReal.toENNReal_eq_top_iff.1 hctop)
    rw [maxDiv_le_iff hc_top]
    have hexp_c : EReal.exp (c : EReal) = S_min⁻¹ := by
      rw [hc_eq, EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 h1_le_inv), ENNReal.exp_log]
    rw [hexp_c]
    intro s
    classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, smul_apply,
      ← sum_measure_singleton, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hQmin_apply,
      Set.singleton_prod_singleton]
    by_cases hx : 0 < PX {x}
    · have hm_le : m y ≤ PXY {(x, y)} / PX {x} :=
        iInf_le (fun z : {z : X // 0 < PX {z}} ↦ PXY {(z.1, y)} / PX {z.1}) ⟨x, hx⟩
      have hmul : PX {x} * m y ≤ PXY {(x, y)} := by
        rw [mul_comm]
        exact (ENNReal.le_div_iff_mul_le (Or.inl hx.ne')
          (Or.inl (measure_ne_top PX _))).1 hm_le
      calc PX {x} * (S_min⁻¹ * m y) = S_min⁻¹ * (PX {x} * m y) := by ring
        _ ≤ S_min⁻¹ * PXY {(x, y)} := by gcongr
    · have hx0 : PX {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
      simp [hx0]

/-- Random-variable form of the discrete closed-form expression for $I_{-\infty}(X, Y)$. -/
theorem rvNegInftySibsonMI_eq_fintype {Ω X Y : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    rvNegInftySibsonMI P X_rv Y_rv =
      (-ENNReal.log (∑ y : Y,
        ⨅ x : {x : X // 0 < (P.map X_rv) {x}},
          jointLaw P X_rv Y_rv {(x.1, y)} / (P.map X_rv) {x.1})).toENNReal := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  rw [rvNegInftySibsonMI_def, negInftySibsonMI_eq_fintype, fst_jointLaw P hX hY]

/-- **Convergence of `negSibsonPartition` as $\alpha \to -\infty$**: on finite measurable
singleton spaces $X$ and $Y$, the negative-order partition functional converges to
$\sum_{y \in Y} \min_{x : P_X(\{x\}) > 0} P_{Y \mid X = x}(y)$ as $\alpha \to -\infty$. -/
theorem tendsto_negSibsonPartition_atBot_fintype {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    Tendsto (fun α : ℝ ↦ negSibsonPartition α PXY) atBot
      (𝓝 (∑ y : Y, ⨅ x : {x : X // 0 < PXY.fst {x}}, PXY {(x.1, y)} / PXY.fst {x.1})) := by
  cases nonempty_fintype X
  let PX := PXY.fst
  have : Nonempty {x : X // 0 < PX {x}} := nonempty_pos_singleton PX
  have heq : (fun α : ℝ ↦ ∑ y : Y,
      (∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x}) ^ α⁻¹) =ᶠ[atBot]
      fun α : ℝ ↦ negSibsonPartition α PXY := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    exact (negSibsonPartition_eq_sum_cond_snd_fintype PXY hα).symm
  refine Tendsto.congr' heq (tendsto_sum_finset Finset.univ fun y _ ↦ ?_)
  let v : {x : X // 0 < PX {x}} → ℝ≥0∞ := fun x ↦ PXY {(x.1, y)} / PX {x.1}
  obtain ⟨xm, hxm⟩ := Finite.exists_min v
  have hinf_eq : (⨅ x : {x : X // 0 < PX {x}}, v x) = v xm :=
    le_antisymm (iInf_le v xm) (le_iInf hxm)
  rw [hinf_eq]
  rcases eq_or_ne (v xm) 0 with hvm0 | hvm0
  · rw [hvm0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    symm
    have htop : (∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x}) = ∞ := by
      rw [← top_le_iff]
      calc (∞ : ℝ≥0∞) = (v xm) ^ α * PX {xm.1} := by
            rw [hvm0, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul xm.2.ne']
        _ ≤ ∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x} :=
            Finset.single_le_sum (f := fun x : X ↦ (PXY {(x, y)} / PX {x}) ^ α * PX {x})
              (fun _ _ ↦ zero_le) (Finset.mem_univ xm.1)
    rw [htop, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hα)]
  · have hvm_top : v xm ≠ ∞ := ENNReal.div_ne_top (measure_ne_top PXY _) xm.2.ne'
    have hpxm_pos : 0 < (PX {xm.1}).toReal :=
      ENNReal.toReal_pos xm.2.ne' (measure_ne_top PX _)
    have hupper_lim : Tendsto (fun α : ℝ ↦ (PX {xm.1}) ^ α⁻¹ * v xm) atBot (𝓝 (v xm)) := by
      have hinv0 : Tendsto (fun α : ℝ ↦ α⁻¹) atBot (𝓝 (0 : ℝ)) := tendsto_inv_atBot_zero
      have hrpow1 : Tendsto (fun α : ℝ ↦ (PX {xm.1}) ^ α⁻¹) atBot (𝓝 (1 : ℝ≥0∞)) := by
        have hconv : (fun α : ℝ ↦ ENNReal.ofReal (Real.exp (Real.log (PX {xm.1}).toReal * α⁻¹))) =
            fun α : ℝ ↦ (PX {xm.1}) ^ α⁻¹ := by
          ext α
          rw [← Real.rpow_def_of_pos hpxm_pos, ← ENNReal.ofReal_rpow_of_pos hpxm_pos,
            ENNReal.ofReal_toReal (measure_ne_top PX _)]
        rw [← hconv, ← ENNReal.ofReal_one, ← Real.exp_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp ?_)
        simpa using hinv0.const_mul (Real.log (PX {xm.1}).toReal)
      simpa using ENNReal.Tendsto.mul_const hrpow1 (Or.inr hvm_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
      have hsum_le : ∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x} ≤ (v xm) ^ α := by
        calc ∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x}
            ≤ ∑ x : X, (v xm) ^ α * PX {x} := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              by_cases hx : 0 < PX {x}
              · have hv_le := ennreal_rpow_anti (hxm ⟨x, hx⟩) hα.le
                gcongr
              · have hx0 : PX {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
                simp [hx0]
          _ = (v xm) ^ α * ∑ x : X, PX {x} := (Finset.mul_sum _ _ _).symm
          _ = (v xm) ^ α := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
      calc v xm = ((v xm) ^ α) ^ α⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα.ne, ENNReal.rpow_one]
        _ ≤ (∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x}) ^ α⁻¹ :=
            ennreal_rpow_anti hsum_le (inv_nonpos.2 hα.le)
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
      have hsingle : (v xm) ^ α * PX {xm.1} ≤
          ∑ x : X, (PXY {(x, y)} / PX {x}) ^ α * PX {x} :=
        Finset.single_le_sum (f := fun x : X ↦ (PXY {(x, y)} / PX {x}) ^ α * PX {x})
          (fun _ _ ↦ zero_le) (Finset.mem_univ xm.1)
      have hle := ennreal_rpow_anti hsingle (inv_nonpos.2 hα.le)
      have hvpow_pos : (v xm) ^ α ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hvm0) hvm_top).ne'
      have hvpow_top : (v xm) ^ α ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hvm0) hvm_top
      rw [ennreal_mul_rpow_of_pos_ne_top hvpow_pos hvpow_top xm.2.ne'
          (measure_ne_top PX _) α⁻¹,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hα.ne, ENNReal.rpow_one, mul_comm] at hle
      exact hle

/-- **Convergence of `negSibsonMI α PXY` to `negInftySibsonMI PXY` as $\alpha \to -\infty$**:
on finite measurable singleton spaces $X$ and $Y$,
$\lim_{\alpha \to -\infty} I_\alpha(P_{XY}) = I_{-\infty}(P_{XY})$. -/
theorem tendsto_negSibsonMI_atBot_finite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    Tendsto (fun α : ℝ ↦ negSibsonMI α PXY) atBot (𝓝 (negInftySibsonMI PXY)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  let S_min : ℝ≥0∞ :=
    ∑ y : Y, ⨅ x : {x : X // 0 < PXY.fst {x}}, PXY {(x.1, y)} / PXY.fst {x.1}
  rw [negInftySibsonMI_eq_fintype]
  change Tendsto (fun α : ℝ ↦ negSibsonMI α PXY) atBot (𝓝 (-ENNReal.log S_min).toENNReal)
  rcases eq_or_ne S_min 0 with hS0 | hS0
  · rw [hS0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    symm
    have hZ0 : negSibsonPartition α PXY = 0 := by
      rw [negSibsonPartition_eq_sum_cond_snd_fintype PXY hα]
      have hS_each := Finset.sum_eq_zero_iff.1 hS0
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have : Nonempty {x : X // 0 < PXY.fst {x}} := nonempty_pos_singleton PXY.fst
      obtain ⟨xm, hxm⟩ := Finite.exists_min fun x : {x : X // 0 < PXY.fst {x}} ↦
        PXY {(x.1, y)} / PXY.fst {x.1}
      have hvm0 : PXY {(xm.1, y)} / PXY.fst {xm.1} = 0 := by
        have := hS_each y (Finset.mem_univ y)
        rwa [le_antisymm (iInf_le _ xm) (le_iInf hxm)] at this
      have htop : (∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x}) = ∞ := by
        rw [← top_le_iff]
        calc (∞ : ℝ≥0∞) = (PXY {(xm.1, y)} / PXY.fst {xm.1}) ^ α * PXY.fst {xm.1} := by
              rw [hvm0, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul xm.2.ne']
          _ ≤ ∑ x : X, (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x} :=
              Finset.single_le_sum (f := fun x : X ↦ (PXY {(x, y)} / PXY.fst {x}) ^ α * PXY.fst {x})
                (fun _ _ ↦ zero_le) (Finset.mem_univ xm.1)
      rw [htop, ENNReal.top_rpow_of_neg (inv_lt_zero.2 hα)]
    rw [negSibsonMI_eq_closedForm_one_sub (ac_prod_marginals_of_finite PXY) hα, hZ0,
      ENNReal.log_zero,
      EReal.coe_mul_bot_of_neg (div_neg_of_neg_of_pos hα (by linarith)),
      EReal.toENNReal_top]
  · have hZ_lim := tendsto_negSibsonPartition_atBot_fintype PXY
    have hS_le1 : S_min ≤ 1 :=
      le_of_tendsto hZ_lim (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
        exact negSibsonPartition_le_one (ac_prod_marginals_of_finite PXY) hα)
    have hS_ne_top : S_min ≠ ∞ := (lt_of_le_of_lt hS_le1 ENNReal.one_lt_top).ne
    have hS_pos : 0 < S_min.toReal := ENNReal.toReal_pos hS0 hS_ne_top
    have hZ_real_lim : Tendsto (fun α : ℝ ↦ (negSibsonPartition α PXY).toReal) atBot
        (𝓝 S_min.toReal) :=
      (ENNReal.tendsto_toReal hS_ne_top).comp hZ_lim
    have hcoef_lim : Tendsto (fun α : ℝ ↦ α / (1 - α)) atBot (𝓝 (-1 : ℝ)) := by
      have heq_c : (fun α : ℝ ↦ (α⁻¹ - 1)⁻¹) =ᶠ[atBot] fun α : ℝ ↦ α / (1 - α) := by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
        field_simp [hα.ne]
      refine Tendsto.congr' heq_c ?_
      have hsub : Tendsto (fun α : ℝ ↦ α⁻¹ - (1 : ℝ)) atBot (𝓝 (0 - (1 : ℝ))) :=
        tendsto_inv_atBot_zero.sub tendsto_const_nhds
      simpa using hsub.inv₀ (by norm_num)
    have hreal : Tendsto (fun α : ℝ ↦
        ENNReal.ofReal ((α / (1 - α)) * Real.log (negSibsonPartition α PXY).toReal))
        atBot (𝓝 (ENNReal.ofReal ((-1 : ℝ) * Real.log S_min.toReal))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hcoef_lim.mul ((Real.continuousAt_log hS_pos.ne').tendsto.comp hZ_real_lim))
    have hlogS : ENNReal.log S_min = (Real.log S_min.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hS_ne_top]
      exact ENNReal.log_ofReal_of_pos hS_pos
    have htarget : ENNReal.ofReal ((-1 : ℝ) * Real.log S_min.toReal) =
        (-ENNReal.log S_min).toENNReal := by
      rw [hlogS, ← EReal.coe_neg, EReal.real_coe_toENNReal, neg_one_mul]
    rw [← htarget]
    have hZ_pos_ev : ∀ᶠ α : ℝ in atBot, 0 < (negSibsonPartition α PXY).toReal :=
      hZ_real_lim.eventually (lt_mem_nhds hS_pos)
    refine hreal.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ), hZ_pos_ev] with α hα hZp
    have hZ_ne_top : negSibsonPartition α PXY ≠ ∞ :=
      (lt_of_le_of_lt (negSibsonPartition_le_one (ac_prod_marginals_of_finite PXY) hα)
        ENNReal.one_lt_top).ne
    have hlogZ : ENNReal.log (negSibsonPartition α PXY) =
        (Real.log (negSibsonPartition α PXY).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hZ_ne_top]
      exact ENNReal.log_ofReal_of_pos hZp
    rw [negSibsonMI_eq_closedForm_one_sub (ac_prod_marginals_of_finite PXY) hα,
      hlogZ, ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-! #### Maximal-Cost Leakage discrete formula and limit -/

/-- **Discrete closed-form expression for Maximal-Cost Leakage**: on finite measurable singleton
spaces $X$ and $Y$, for any joint probability measure $P_{XY}$,
$$\mathcal{L}^c(X \to Y) =
  -\log \sum_{y \in Y}
    \left(\min_{x : P_X(\{x\}) > 0} \frac{P_{XY}(\{(x, y)\})}{P_X(\{x\})}\right).$$ -/
theorem maximalCostLeakage_eq_fintype {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    maximalCostLeakage PXY =
      (-ENNReal.log (∑ y : Y,
        ⨅ x : {x : X // 0 < PXY.fst {x}}, PXY {(x.1, y)} / PXY.fst {x.1})).toENNReal := by
  rw [← negInftySibsonMI_eq_maximalCostLeakage, negInftySibsonMI_eq_fintype]

/-- **Convergence of `negSibsonMI` to Maximal-Cost Leakage as $\alpha \to -\infty$**: on finite
measurable singleton spaces $X$ and $Y$,
$\lim_{\alpha \to -\infty} I_\alpha(P_{XY}) = \mathcal{L}^c(X \to Y)$. -/
theorem tendsto_negSibsonMI_atBot_maximalCostLeakage_finite {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    Tendsto (fun α : ℝ ↦ negSibsonMI α PXY) atBot (𝓝 (maximalCostLeakage PXY)) := by
  rw [← negInftySibsonMI_eq_maximalCostLeakage]
  exact tendsto_negSibsonMI_atBot_finite PXY

end DiscreteClosedFormAndLimit

end Papers.arxiv_2202_03951
