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

public import Mathlib.Probability.Kernel.Composition.Comp
public import Papers.arxiv_2202_03951.Defs
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import PaperLib.MeasureTheory.Integral.NegativeMinkowski
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Properties of Negative-Order Sibson $\alpha$-Mutual Information (`arXiv:2202.03951v1`)

This module formalizes Section IV, Theorem 3 (Properties 1–6) of Amedeo Roberto Esposito, Adrien
Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual Information"*
(`arXiv:2202.03951v1`), proved under standard Lean axioms on general measurable spaces:

1. **Non-negativity and independence**: `negSibsonMI_nonneg`, `sSup_negRenyiDiv_prod_nonpos`,
   `negSibsonMI_eq_zero_iff`, `rvNegSibsonMI_eq_zero_iff_indepFun` (,
   `conference_041818.tex:279,289-291`).
2. **Asymmetry**: `exists_rvNegSibsonMI_ne_comm` and `exists_bool_negSibsonMI_swap_ne_lt_top`
   (, `conference_041818.tex:280,292`).
3. **Order monotonicity**: `negSibsonMI_anti`, `negSibsonMI_le_of_lt`, `antitoneOn_negSibsonMI`,
   `rvNegSibsonMI_anti` (, `conference_041818.tex:281,293-302`).
4. **Maximal-cost leakage upper bound**: `negSibsonMI_le_negInftySibsonMI`,
   `negSibsonMI_le_maximalCostLeakage`, `rvNegSibsonMI_le_rvMaximalCostLeakage`
   (, `conference_041818.tex:282,303`).
5. **Data processing inequality**: `negSibsonMutualInfo_comp_le_min` and
   `IsMarkovTriple.rvNegSibsonMI_le_min` (, `conference_041818.tex:283,304-318`).
6. **Concavity and channel convexity**: `kernelMix`, `le_exp_negSibsonMutualInfo_kernelMix`,
   `negSibsonMutualInfo_kernelMix_le`, `negSibsonMutualInfo_kernelMix_le_of_countable`
   (, `conference_041818.tex:284,319-322`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_03951

private lemma ereal_coe_mul_le_of_nonpos {c : ℝ} (hc : c ≤ 0) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * y ≤ (c : EReal) * x := by
  have h1 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (neg_nonneg.2 hc))
  rwa [EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff] at h1

/-! ### Property 1: Non-negativity and characterization of independence -/

section Property1

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Variational non-positivity underlying non-negativity of $I_\alpha$: for $\alpha < 0$ and any
joint probability measure $P_{XY}$, $\sup_{Q_Y} D_\alpha(P_{XY} \Vert P_X \times Q_Y) \le 0$. -/
theorem sSup_negRenyiDiv_prod_nonpos {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
      {QY : Measure Y | IsProbabilityMeasure QY}) ≤ 0 := by
  refine sSup_le ?_; rintro _ ⟨QY, hQY, rfl⟩
  have : IsProbabilityMeasure QY := hQY; exact negRenyiDiv_nonpos hα

/-- Non-negativity of negative-order Sibson $\alpha$-mutual information (`Theorem 3, Property 1`,
, `conference_041818.tex:279`). -/
theorem negSibsonMI_nonneg (α : ℝ) (PXY : Measure (X × Y)) : 0 ≤ negSibsonMI α PXY := zero_le

/-- Non-negativity of `rvNegSibsonMI` for random variables. -/
theorem rvNegSibsonMI_nonneg (α : ℝ) (P : Measure Ω) (X_rv : Ω → X) (Y_rv : Ω → Y) :
    0 ≤ rvNegSibsonMI α P X_rv Y_rv := zero_le

private lemma prob_le_add_symm {M : Type*} [MeasurableSpace M] {π R : Measure M}
    [IsProbabilityMeasure π] [IsProbabilityMeasure R] {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → π A ≤ R A + δ) {A : Set M} (hA : MeasurableSet A) :
    R A ≤ π A + δ := by
  refine (ENNReal.add_le_add_iff_right (measure_ne_top π Aᶜ)).1 ?_
  calc R A + π Aᶜ ≤ R A + (R Aᶜ + δ) := add_le_add le_rfl (h Aᶜ hA.compl)
    _ = (R A + R Aᶜ) + δ := (add_assoc _ _ _).symm
    _ = (π A + π Aᶜ) + δ := by
      rw [measure_add_measure_compl hA, measure_add_measure_compl hA, measure_univ, measure_univ]
    _ = (π A + δ) + π Aᶜ := by ac_rfl

private lemma prod_event_le_add {μ : Measure X} [IsProbabilityMeasure μ]
    {Q M : Measure Y} [SigmaFinite Q] [SigmaFinite M] {δ : ℝ≥0∞}
    (h : ∀ B, MeasurableSet B → Q B ≤ M B + δ) {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ.prod Q) E ≤ (μ.prod M) E + δ := by
  rw [Measure.prod_apply hE, Measure.prod_apply hE]
  exact (lintegral_mono fun x ↦ h _ (measurable_prodMk_left hE)).trans_eq
    (by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one])

private lemma joint_prod_event_bounds {PXY : Measure (X × Y)} [IsProbabilityMeasure PXY]
    {Q : Measure Y} [IsProbabilityMeasure Q] {δ : ℝ≥0∞}
    (htv : etvDist (PXY.fst.prod Q) PXY ≤ 2 * δ) {E : Set (X × Y)} (hE : MeasurableSet E) :
    PXY E ≤ (PXY.fst.prod PXY.snd) E + 2 * δ ∧
      (PXY.fst.prod PXY.snd) E ≤ PXY E + 2 * δ := by
  have hfwd := (etvDist_le_two_mul_iff (by simp)).1 htv
  have hbwd := fun A (hA : MeasurableSet A) ↦ prob_le_add_symm hfwd hA
  have hsnd_Q : ∀ B, MeasurableSet B → Q B ≤ PXY.snd B + δ := fun B hB ↦ by
    rw [← Measure.snd_prod (μ := PXY.fst) (ν := Q), Measure.snd_apply hB, Measure.snd_apply hB]
    exact hfwd _ (measurable_snd hB)
  have hsnd_P : ∀ B, MeasurableSet B → PXY.snd B ≤ Q B + δ := fun B hB ↦ by
    rw [← Measure.snd_prod (μ := PXY.fst) (ν := Q), Measure.snd_apply hB, Measure.snd_apply hB]
    exact hbwd _ (measurable_snd hB)
  refine ⟨(hbwd E hE).trans ((add_le_add_left (prod_event_le_add hsnd_Q hE) δ).trans_eq
      (by rw [add_assoc, ← two_mul])),
    (prod_event_le_add hsnd_P hE).trans ((add_le_add_left (hfwd E hE) δ).trans_eq
      (by rw [add_assoc, ← two_mul]))⟩

/-- **Characterization of independence for negative-order Sibson $\alpha$-mutual information**
(`Theorem 3, Property 1`, , `conference_041818.tex:279,289-291`): for any
$\alpha < 0$ and any joint probability measure $P_{XY}$ on arbitrary measurable spaces,
$I_\alpha(P_{XY}) = 0$ if and only if $P_{XY} = P_X \times P_Y$. -/
theorem negSibsonMI_eq_zero_iff {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    negSibsonMI α PXY = 0 ↔ PXY = PXY.fst.prod PXY.snd := by
  refine ⟨fun h0 ↦ ?_, fun hprod ↦ ?_⟩
  · let c : ℝ≥0∞ := ENNReal.ofReal (α / (α - 1))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (div_pos_of_neg_of_neg hα (by linarith))
    have h1α : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - α) := ENNReal.one_le_ofReal.2 (by linarith)
    have hsSup : sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
        {QY : Measure Y | IsProbabilityMeasure QY}) = 0 := by
      simpa [h0] using (neg_coe_negSibsonMI_eq_sSup hα PXY).symm
    have hpair : ∀ {E : Set (X × Y)}, MeasurableSet E → ∀ ε : ℝ≥0, 0 < ε →
        PXY E ≤ (PXY.fst.prod PXY.snd) E + ε ∧ (PXY.fst.prod PXY.snd) E ≤ PXY E + ε := by
      intro E hE ε hε
      let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
      have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
      let t : ℝ≥0∞ := c * (2 * δ ^ 2)
      have ht_pos : 0 < t := ENNReal.mul_pos hc_pos.ne'
        (ENNReal.mul_pos (by norm_num) (ENNReal.pow_pos hδ_pos 2).ne').ne'
      have hlt_sSup : -(t : EReal) < sSup ((fun QY ↦ negRenyiDiv α PXY (PXY.fst.prod QY)) ''
          {QY : Measure Y | IsProbabilityMeasure QY}) := by
        rw [hsSup]; simpa using EReal.neg_lt_neg_iff.2 (EReal.coe_ennreal_pos.2 ht_pos)
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_lt⟩ := lt_sSup_iff.1 hlt_sSup
      have : IsProbabilityMeasure Q := hQ
      have hneg_lt : -negRenyiDiv α PXY (PXY.fst.prod Q) < (t : EReal) := by
        simpa using EReal.neg_lt_neg_iff.2 hQ_lt
      rw [neg_negRenyiDiv_eq hα, EReal.coe_ennreal_lt_coe_ennreal_iff] at hneg_lt
      have htv_sq : (2 * c) * etvDist (PXY.fst.prod Q) PXY ^ 2 < (2 * c) * (2 * δ) ^ 2 :=
        calc (2 * c) * etvDist (PXY.fst.prod Q) PXY ^ 2
            ≤ (2 * c) * (2 * renyiDiv (ENNReal.ofReal (1 - α)) (PXY.fst.prod Q) PXY) :=
              mul_le_mul_of_nonneg_left (etvDist_sq_le_two_mul_renyiDiv h1α) zero_le
          _ = (c * renyiDiv (ENNReal.ofReal (1 - α)) (PXY.fst.prod Q) PXY) * 4 := by ring
          _ < t * 4 := ENNReal.mul_lt_mul_left (by norm_num) ENNReal.ofNat_ne_top hneg_lt
          _ = (2 * c) * (2 * δ) ^ 2 := by dsimp [t]; ring
      have htv : etvDist (PXY.fst.prod Q) PXY ≤ 2 * δ := by
        by_contra! hgt
        exact (htv_sq.trans_le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left' hgt.le 2) zero_le)).false
      have h2δ : 2 * δ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
      simpa [h2δ] using joint_prod_event_bounds htv hE
    ext E hE
    exact le_antisymm
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (hpair hE ε hε).1)
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (hpair hE ε hε).2)
  · refine nonpos_iff_eq_zero.1 ((negSibsonMI_le_of_isProbabilityMeasure α PXY PXY.snd).trans ?_)
    rw [← hprod, negRenyiDiv_self PXY hα, neg_zero, EReal.toENNReal_zero]

/-- Kernel-form independence characterization: $I_\alpha(\mu, \kappa) = 0$ iff
$\mu \otimes \kappa = \mu \times (\kappa \circ \mu)$ for $\alpha < 0$. -/
theorem negSibsonMutualInfo_eq_zero_iff {α : ℝ} (hα : α < 0) (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    negSibsonMutualInfo α μ κ = 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  rw [← negSibsonMI_compProd, negSibsonMI_eq_zero_iff hα, Measure.fst_compProd,
    Measure.snd_compProd]

/-- **Random-variable characterization of independence** (`Theorem 3, Property 1`,
, `conference_041818.tex:279`): for $\alpha < 0$ and measurable random
variables $X, Y$, $I_\alpha(X, Y) = 0$ if and only if $X$ and $Y$ are independent under $P$. -/
theorem rvNegSibsonMI_eq_zero_iff_indepFun {α : ℝ} (hα : α < 0) {P : Measure Ω}
    [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    rvNegSibsonMI α P X_rv Y_rv = 0 ↔ IndepFun X_rv Y_rv P := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  rw [rvNegSibsonMI_def, negSibsonMI_eq_zero_iff hα, indepFun_iff_jointLaw_eq_prod hX hY]

end Property1

/-! ### Property 2: Asymmetry of $I_\alpha(X, Y)$ -/

section Property2

private lemma negRenyiDiv_toENNReal_lt_top {M : Type*} [MeasurableSpace M]
    {μ ν : Measure M} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α < 0) (hH : negHellingerIntegral α μ ν < ∞) :
    (-negRenyiDiv α μ ν).toENNReal < ∞ := by
  have hlt : ENNReal.log (negHellingerIntegral α μ ν) < ⊤ := ENNReal.log_lt_top_iff.2 hH
  have hnn : 0 ≤ ENNReal.log (negHellingerIntegral α μ ν) :=
    ENNReal.zero_le_log_iff.2 (one_le_negHellingerIntegral hα)
  rw [negRenyiDiv_def]
  induction heq : ENNReal.log (negHellingerIntegral α μ ν) using EReal.rec with
  | bot => rw [heq] at hnn; exact (not_le_of_gt EReal.bot_lt_zero hnn).elim
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_lt_top
  | top => rw [heq] at hlt; exact (lt_irrefl ⊤ hlt).elim

/-- **Universal asymmetry witness across all negative orders** (`Theorem 3, Property 2`,
, `conference_041818.tex:280,292`): there exist a probability space and
measurable discrete random variables $X, Y$ with $P_{XY} \ll P_X \times P_Y$ such that
$I_\alpha(X, Y) \ne I_\alpha(Y, X)$ for every $\alpha < 0$. -/
theorem exists_rvNegSibsonMI_ne_comm :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X_rv : Ω → Bool) (Y_rv : Ω → Fin 3),
      Measurable X_rv ∧ Measurable Y_rv ∧
      jointLaw P X_rv Y_rv ≪ (P.map X_rv).prod (P.map Y_rv) ∧
      ∀ α : ℝ, α < 0 → rvNegSibsonMI α P X_rv Y_rv ≠ rvNegSibsonMI α P Y_rv X_rv := by
  let w : Bool × Fin 3 → ℝ≥0∞ := fun p ↦
    match p with
    | (false, 0) | (false, 2) | (true, 1) | (true, 2) => ENNReal.ofReal (1 / 4)
    | _ => 0
  let P : Measure (Bool × Fin 3) := Measure.sum fun p ↦ w p • Measure.dirac p
  have hP_sing : ∀ p, P {p} = w p := fun _ ↦ Measure.sum_smul_dirac_singleton
  have hq4 : ENNReal.ofReal (1 / 4 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hP_prob : IsProbabilityMeasure P := ⟨by
    dsimp only [P]; rw [Measure.sum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.sum_univ_three, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, w, zero_add, add_zero]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have hid : (fun ω : Bool × Fin 3 ↦ (ω.1, ω.2)) = id := rfl
  refine ⟨Bool × Fin 3, inferInstance, P, hP_prob, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, ?_, ?_⟩
  · rw [jointLaw_def, hid, Measure.map_id]
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
    rw [← Measure.tsum_indicator_apply_singleton P E hE, tsum_eq_zero_iff]
    intro ⟨b, y⟩
    by_cases hmem : (b, y) ∈ E
    · have h0_s : ((P.map Prod.fst).prod (P.map Prod.snd)) ({b} ×ˢ {y}) = 0 :=
        measure_mono_null (fun q hq ↦ by
          rcases hq with ⟨rfl : q.1 = b, rfl : q.2 = y⟩; exact hmem) h0
      rw [Measure.prod_prod] at h0_s
      have hfst_ne : P.map Prod.fst {b} ≠ 0 := by
        rw [Measure.map_apply measurable_fst (.singleton b)]
        cases b
        · exact fun hz ↦ hq4 ((hP_sing (false, 2)).symm.trans (measure_mono_null (by simp) hz))
        · exact fun hz ↦ hq4 ((hP_sing (true, 2)).symm.trans (measure_mono_null (by simp) hz))
      have hsnd_ne : P.map Prod.snd {y} ≠ 0 := by
        rw [Measure.map_apply measurable_snd (.singleton y)]
        fin_cases y
        · exact fun hz ↦ hq4 ((hP_sing (false, 0)).symm.trans (measure_mono_null (by simp) hz))
        · exact fun hz ↦ hq4 ((hP_sing (true, 1)).symm.trans (measure_mono_null (by simp) hz))
        · exact fun hz ↦ hq4 ((hP_sing (false, 2)).symm.trans (measure_mono_null (by simp) hz))
      exact (mul_ne_zero hfst_ne hsnd_ne h0_s).elim
    · simp [hmem]
  · intro α hα
    rw [rvNegSibsonMI_def, rvNegSibsonMI_def, jointLaw_def, hid, Measure.map_id,
      jointLaw_def P Prod.snd Prod.fst]
    have hlt_top : negSibsonMI α P < ∞ := by
      let Q0 : Measure (Fin 3) := Measure.dirac 2
      refine (negSibsonMI_le_of_isProbabilityMeasure α P Q0).trans_lt
        (negRenyiDiv_toENNReal_lt_top hα ?_)
      rw [negHellingerIntegral_fintype P (P.fst.prod Q0) hα]
      refine ENNReal.sum_lt_top.2 fun ⟨b, y⟩ _ ↦ ?_
      by_cases hy2 : y = 2
      · subst hy2
        have hPb : P {(b, 2)} = ENNReal.ofReal (1 / 4) := by cases b <;> simp [hP_sing, w]
        rw [hPb, ENNReal.ofReal_rpow_of_pos (by norm_num)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) (prob_le_one.trans_lt ENNReal.one_lt_top).ne)
      · have hQ0 : (P.fst.prod Q0) {(b, y)} = 0 := by
          rw [show ({(b, y)} : Set (Bool × Fin 3)) = {b} ×ˢ {y} by
            ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod]; simp [Q0, hy2]
        rw [hQ0, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]; exact ENNReal.zero_lt_top
    have heq_top : negSibsonMI α (P.map Prod.swap) = ∞ := by
      rw [negSibsonMI_def]
      have hS_bot : sSup ((fun QX : Measure Bool ↦
          negRenyiDiv α (P.map Prod.swap) ((P.map Prod.swap).fst.prod QX)) ''
            {QX : Measure Bool | IsProbabilityMeasure QX}) = ⊥ := by
        refine sSup_eq_bot.2 fun z ⟨QX, hQX, hz⟩ ↦ ?_
        subst hz; have : IsProbabilityMeasure QX := hQX
        refine negRenyiDiv_eq_bot_of_not_ac (fun hac ↦ ?_) hα
        have hne : QX {false} ≠ 0 ∨ QX {true} ≠ 0 := by
          by_contra! hboth; have h1 : QX univ = 1 := measure_univ
          rw [show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
            measure_union (Set.disjoint_singleton.2 Bool.false_ne_true) (.singleton true),
            hboth.1, hboth.2, add_zero] at h1
          exact zero_ne_one h1
        have hsw : ∀ y b, P.map Prod.swap {(y, b)} = w (b, y) := fun y b ↦ by
          rw [Measure.map_apply measurable_swap (.singleton _),
            show Prod.swap ⁻¹' ({(y, b)} : Set (Fin 3 × Bool)) = {(b, y)} by
              ext ⟨u, v⟩; simp [Prod.ext_iff, and_comm], hP_sing]
        rcases hne with hf | ht
        · refine mul_ne_zero (fun hz ↦ ?_) hf (by
            have h0 := hac (hsw 1 false)
            rwa [show ({(1, false)} : Set (Fin 3 × Bool)) = {1} ×ˢ {false} by
              ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod] at h0)
          rw [Measure.fst_apply (.singleton _)] at hz
          exact hq4 ((hsw 1 true).symm.trans (measure_mono_null (by simp) hz))
        · refine mul_ne_zero (fun hz ↦ ?_) ht (by
            have h0 := hac (hsw 0 true)
            rwa [show ({(0, true)} : Set (Fin 3 × Bool)) = {0} ×ˢ {true} by
              ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod] at h0)
          rw [Measure.fst_apply (.singleton _)] at hz
          exact hq4 ((hsw 0 false).symm.trans (measure_mono_null (by simp) hz))
      rw [hS_bot, EReal.neg_bot, EReal.toENNReal_top]
    change negSibsonMI α P ≠ negSibsonMI α (P.map Prod.swap)
    rw [heq_top]; exact hlt_top.ne

/-- **Strictly finite asymmetry witness on `Bool × Bool`**: there exists a joint probability
measure $P_{XY}$ on `Bool × Bool` with all four joint atoms strictly positive such that both
$I_{-1}(P_{XY})$ and $I_{-1}(P_{YX})$ are strictly finite and
$I_{-1}(P_{XY}) \ne I_{-1}(P_{YX})$. -/
theorem exists_bool_negSibsonMI_swap_ne_lt_top :
    ∃ PXY : Measure (Bool × Bool),
      IsProbabilityMeasure PXY ∧
      (∀ p : Bool × Bool, 0 < PXY {p}) ∧
      negSibsonMI (-1) PXY < ∞ ∧
      negSibsonMI (-1) (PXY.map Prod.swap) < ∞ ∧
      negSibsonMI (-1) PXY ≠ negSibsonMI (-1) (PXY.map Prod.swap) := by
  let wt : Bool × Bool → ℝ := fun p ↦
    match p with
    | (false, false) => 3 / 8 | (false, true) => 1 / 8
    | (true, false) => 1 / 4 | (true, true) => 1 / 4
  let PXY : Measure (Bool × Bool) := Measure.sum fun p ↦ ENNReal.ofReal (wt p) • Measure.dirac p
  have hsing : ∀ p, PXY {p} = ENNReal.ofReal (wt p) := fun _ ↦ Measure.sum_smul_dirac_singleton
  have hswap_sing : ∀ b₁ b₂, (PXY.map Prod.swap) {(b₁, b₂)} = ENNReal.ofReal (wt (b₂, b₁)) :=
    fun b₁ b₂ ↦ by
      rw [Measure.map_apply measurable_swap (.singleton _),
        show Prod.swap ⁻¹' ({(b₁, b₂)} : Set (Bool × Bool)) = {(b₂, b₁)} by
          ext ⟨u, v⟩; simp [Prod.ext_iff, and_comm], hsing]
  have hprob : IsProbabilityMeasure PXY := ⟨by
    dsimp only [PXY]; rw [Measure.sum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, wt]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have hpos : ∀ p : Bool × Bool, 0 < PXY {p} := by
    rintro ⟨b₁, b₂⟩; rw [hsing]; cases b₁ <;> cases b₂ <;> simp [wt]
  have hfst_split : ∀ (m : Measure (Bool × Bool)) (b : Bool),
      m.fst {b} = m {(b, false)} + m {(b, true)} := fun m b ↦ by
    cases b
    · rw [Measure.fst_apply (.singleton _),
        show Prod.fst ⁻¹' ({false} : Set Bool) = {(false, false)} ∪ {(false, true)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp,
        measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _)]
    · rw [Measure.fst_apply (.singleton _),
        show Prod.fst ⁻¹' ({true} : Set Bool) = {(true, false)} ∪ {(true, true)} by
          ext ⟨u, v⟩; cases u <;> cases v <;> simp,
        measure_union (Set.disjoint_singleton.2 (by decide)) (.singleton _)]
  have hfst : ∀ b : Bool, PXY.fst {b} = ENNReal.ofReal (1 / 2) := fun b ↦ by
    rw [hfst_split, hsing, hsing]; cases b <;> dsimp only [wt] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hsnd : ∀ b : Bool, (PXY.map Prod.swap).fst {b} =
      ENNReal.ofReal (if b then 3 / 8 else 5 / 8) := fun b ↦ by
    rw [hfst_split, hswap_sing, hswap_sing]; cases b <;> dsimp only [wt] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hprod_ap : ∀ (m₁ m₂ : Measure Bool) (b₁ b₂ : Bool),
      (m₁.prod m₂) {(b₁, b₂)} = m₁ {b₁} * m₂ {b₂} := fun m₁ m₂ b₁ b₂ ↦ by
    rw [show ({(b₁, b₂)} : Set (Bool × Bool)) = {b₁} ×ˢ {b₂} by
      ext ⟨u, v⟩; simp [Prod.ext_iff], Measure.prod_prod]
  have h_le1 : negSibsonMI (-1) PXY ≤ ENNReal.ofReal (2⁻¹ * Real.log (15 / 14)) := by
    let QY : Measure Bool := Measure.sum fun b ↦
      ENNReal.ofReal (if b then 5 / 14 else 9 / 14) • Measure.dirac b
    have hQY_sing : ∀ b, QY {b} = ENNReal.ofReal (if b then 5 / 14 else 9 / 14) :=
      fun _ ↦ Measure.sum_smul_dirac_singleton
    have hQY : IsProbabilityMeasure QY := ⟨by
      dsimp only [QY]; rw [Measure.sum_fintype]
      simp only [Fintype.sum_bool, add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one, ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
    refine (negSibsonMI_le_of_isProbabilityMeasure (-1) PXY QY).trans_eq ?_
    have hH : negHellingerIntegral (-1) PXY (PXY.fst.prod QY) = ENNReal.ofReal (15 / 14) := by
      rw [negHellingerIntegral_fintype PXY (PXY.fst.prod QY) (by norm_num), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, hprod_ap, hsing, hfst, hQY_sing, wt, ite_true,
        Bool.false_eq_true, ite_false, show (1 : ℝ) - -1 = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ENNReal.rpow_neg_one]
      repeat rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      repeat rw [← ENNReal.ofReal_pow (by positivity)]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; norm_num
    rw [negRenyiDiv_def, hH, ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul,
      ← EReal.coe_neg, EReal.real_coe_toENNReal]; congr 1; ring
  have h_fin2 : negSibsonMI (-1) (PXY.map Prod.swap) < ∞ := by
    refine (negSibsonMI_le_of_isProbabilityMeasure (-1) (PXY.map Prod.swap)
      (Measure.dirac false)).trans_lt (negRenyiDiv_toENNReal_lt_top (by norm_num) ?_)
    rw [negHellingerIntegral_fintype _ _ (by norm_num)]
    refine ENNReal.sum_lt_top.2 fun ⟨b₁, b₂⟩ _ ↦ ?_
    rw [ENNReal.rpow_neg_one, show (1 : ℝ) - -1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      hswap_sing]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by rw [← hsing]; exact hpos (b₂, b₁)))
      (ENNReal.pow_lt_top (prob_le_one.trans_lt ENNReal.one_lt_top))
  have h_ge2 : ENNReal.ofReal (2⁻¹ * Real.log (221 / 206)) ≤
      negSibsonMI (-1) (PXY.map Prod.swap) := by
    rw [negSibsonMI_def]
    have hsup_le : sSup ((fun QX : Measure Bool ↦
        negRenyiDiv (-1) (PXY.map Prod.swap) ((PXY.map Prod.swap).fst.prod QX)) ''
          {QX : Measure Bool | IsProbabilityMeasure QX}) ≤
        ((-(2⁻¹ * Real.log (221 / 206)) : ℝ) : EReal) := by
      refine sSup_le ?_; rintro _ ⟨QX, hQX, rfl⟩
      have : IsProbabilityMeasure QX := hQX
      let q : ℝ := (QX {false}).toReal
      have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
      have hsum : QX {false} + QX {true} = 1 := by
        rw [← measure_union (Set.disjoint_singleton.2 Bool.false_ne_true) (.singleton true),
          ← show (univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp, measure_univ]
      have hQf : QX {false} = ENNReal.ofReal q := (ENNReal.ofReal_toReal (measure_ne_top QX _)).symm
      have hQt : QX {true} = ENNReal.ofReal (1 - q) := by
        have h1q : (QX {true}).toReal = 1 - q := by
          have := congrArg ENNReal.toReal hsum
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
            at this; linarith
        rw [← h1q, ENNReal.ofReal_toReal (measure_ne_top QX _)]
      have h1q_nn : 0 ≤ 1 - q := by
        simpa [q] using
          ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := QX) (s := {false}))
      have hH_ge : ENNReal.ofReal (221 / 206) ≤
          negHellingerIntegral (-1) (PXY.map Prod.swap) ((PXY.map Prod.swap).fst.prod QX) := by
        rw [negHellingerIntegral_fintype _ _ (by norm_num), Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, hprod_ap, hswap_sing, hsnd, wt, hQf, hQt, ite_true,
          Bool.false_eq_true, ite_false, show (1 : ℝ) - -1 = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ENNReal.rpow_neg_one]
        repeat rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
        repeat rw [← ENNReal.ofReal_pow (by positivity)]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : 0 ≤ (103 / 24 : ℝ) * (q - 51 / 103) ^ 2 := by positivity
        linarith
      dsimp only; rw [negRenyiDiv_def]
      refine (ereal_coe_mul_le_of_nonpos (by norm_num)
        (ENNReal.log_le_log_iff.2 hH_ge)).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul]; congr 1; ring
    have hneg_ge : (((2⁻¹ * Real.log (221 / 206) : ℝ) : EReal)) ≤
        -sSup ((fun QX : Measure Bool ↦
          negRenyiDiv (-1) (PXY.map Prod.swap) ((PXY.map Prod.swap).fst.prod QX)) ''
            {QX : Measure Bool | IsProbabilityMeasure QX}) := by
      have := EReal.neg_le_neg_iff.2 hsup_le; rwa [← EReal.coe_neg, neg_neg] at this
    exact (EReal.real_coe_toENNReal _).symm.trans_le (EReal.toENNReal_le_toENNReal hneg_ge)
  have hlt_strict : ENNReal.ofReal (2⁻¹ * Real.log (15 / 14)) <
      ENNReal.ofReal (2⁻¹ * Real.log (221 / 206)) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))).2
      (mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num))
  exact ⟨PXY, hprob, hpos, h_le1.trans_lt ENNReal.ofReal_lt_top, h_fin2,
    (h_le1.trans_lt (hlt_strict.trans_le h_ge2)).ne⟩

end Property2

/-! ### Property 3: Non-increasing monotonicity on $(-\infty, 0)$ -/

section Property3

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Order monotonicity of negative-order Sibson $\alpha$-mutual information**
(`Theorem 3, Property 3`, , `conference_041818.tex:281,293-302`):
for $\alpha_2 \le \alpha_1 < 0$, $I_{\alpha_1}(P_{XY}) \le I_{\alpha_2}(P_{XY})$. -/
theorem negSibsonMI_anti {α₁ α₂ : ℝ} (hα₁ : α₁ < 0) (h12 : α₂ ≤ α₁)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    negSibsonMI α₁ PXY ≤ negSibsonMI α₂ PXY := by
  have hα₂ : α₂ < 0 := h12.trans_lt hα₁
  rw [negSibsonMI_def, negSibsonMI_def]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (sSup_le ?_))
  rintro _ ⟨QY, hQY, rfl⟩; have : IsProbabilityMeasure QY := hQY
  refine le_trans ?_ (le_sSup ⟨QY, hQY, rfl⟩)
  dsimp only; rw [← extRenyiDiv_coe_of_neg hα₂, ← extRenyiDiv_coe_of_neg hα₁]
  exact extRenyiDiv_mono (EReal.coe_le_coe_iff.2 h12)

/-- Strict-order phrasing matching $0 > \alpha_1 > \alpha_2$ in `conference_041818.tex:281`. -/
theorem negSibsonMI_le_of_lt {α₁ α₂ : ℝ} (hα₁ : α₁ < 0) (h12 : α₂ < α₁)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    negSibsonMI α₁ PXY ≤ negSibsonMI α₂ PXY :=
  negSibsonMI_anti hα₁ h12.le PXY

/-- `AntitoneOn` formulation of negative-order Sibson $\alpha$-mutual information on
$(-\infty, 0)$. -/
theorem antitoneOn_negSibsonMI (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    AntitoneOn (fun α : ℝ ↦ negSibsonMI α PXY) (Iio 0) :=
  fun _ _ _ hα₁ h12 ↦ negSibsonMI_anti hα₁ h12 PXY

/-- Kernel-form order monotonicity: for $\alpha_2 \le \alpha_1 < 0$,
$I_{\alpha_1}(\mu, \kappa) \le I_{\alpha_2}(\mu, \kappa)$. -/
theorem negSibsonMutualInfo_anti {α₁ α₂ : ℝ} (hα₁ : α₁ < 0) (h12 : α₂ ≤ α₁)
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    negSibsonMutualInfo α₁ μ κ ≤ negSibsonMutualInfo α₂ μ κ := by
  rw [← negSibsonMI_compProd, ← negSibsonMI_compProd]; exact negSibsonMI_anti hα₁ h12 (μ ⊗ₘ κ)

/-- Random-variable order monotonicity (`Theorem 3, Property 3`). -/
theorem rvNegSibsonMI_anti {α₁ α₂ : ℝ} (hα₁ : α₁ < 0) (h12 : α₂ ≤ α₁)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    rvNegSibsonMI α₁ P X_rv Y_rv ≤ rvNegSibsonMI α₂ P X_rv Y_rv := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  rw [rvNegSibsonMI_def, rvNegSibsonMI_def]; exact negSibsonMI_anti hα₁ h12 (jointLaw P X_rv Y_rv)

end Property3

/-! ### Property 4: Upper bound by maximal-cost leakage $\mathcal{L}^c(X \to Y)$ -/

section Property4

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- For every $\alpha < 0$, $I_\alpha(P_{XY}) \le I_{-\infty}(P_{XY})$. -/
theorem negSibsonMI_le_negInftySibsonMI {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    negSibsonMI α PXY ≤ negInftySibsonMI PXY := by
  rw [negSibsonMI_def, negInftySibsonMI_def]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (sSup_le ?_))
  rintro _ ⟨QY, hQY, rfl⟩; have : IsProbabilityMeasure QY := hQY
  refine le_trans ?_ (le_sSup ⟨QY, hQY, rfl⟩)
  dsimp only; rw [← extRenyiDiv_coe_of_neg hα]; exact extRenyiDiv_mono bot_le

/-- **Upper bound by maximal-cost leakage** (`Theorem 3, Property 4`, ,
`conference_041818.tex:282,303`): for every $-\infty < \alpha < 0$,
$I_\alpha(P_{XY}) \le \mathcal{L}^c(P_{XY})$. -/
theorem negSibsonMI_le_maximalCostLeakage {α : ℝ} (hα : α < 0) (PXY : Measure (X × Y))
    [IsProbabilityMeasure PXY] :
    negSibsonMI α PXY ≤ maximalCostLeakage PXY := by
  rw [← negInftySibsonMI_eq_maximalCostLeakage]; exact negSibsonMI_le_negInftySibsonMI hα PXY

/-- Kernel-form maximal-cost leakage bound: for $\alpha < 0$,
$I_\alpha(\mu, \kappa) \le \mathcal{L}^c(\mu, \kappa)$. -/
theorem negSibsonMutualInfo_le_kernelMaximalCostLeakage {α : ℝ} (hα : α < 0)
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    negSibsonMutualInfo α μ κ ≤ kernelMaximalCostLeakage μ κ := by
  rw [← negSibsonMI_compProd, ← maximalCostLeakage_compProd]
  exact negSibsonMI_le_maximalCostLeakage hα (μ ⊗ₘ κ)

/-- Random-variable maximal-cost leakage bound (`Theorem 3, Property 4`). -/
theorem rvNegSibsonMI_le_rvMaximalCostLeakage {α : ℝ} (hα : α < 0)
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) :
    rvNegSibsonMI α P X_rv Y_rv ≤ rvMaximalCostLeakage P X_rv Y_rv := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  rw [rvNegSibsonMI_def, rvMaximalCostLeakage_def]
  exact negSibsonMI_le_maximalCostLeakage hα (jointLaw P X_rv Y_rv)

end Property4

/-! ### Property 5: Data processing inequality for Markov chains $X - Y - Z$ -/

section Property5

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

private def projXZ (p : (X × Y) × Z) : X × Z := (p.1.1, p.2)
private def projYZ (p : (X × Y) × Z) : Y × Z := (p.1.2, p.2)

private lemma measurable_projXZ : Measurable (projXZ : (X × Y) × Z → X × Z) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

private lemma measurable_projYZ : Measurable (projYZ : (X × Y) × Z → Y × Z) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

private lemma fst_map_projXZ_compProd (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    ((PXY ⊗ₘ (κYZ.prodMkLeft X)).map projXZ).fst = PXY.fst := by
  rw [Measure.fst, Measure.map_map measurable_fst measurable_projXZ]
  have hcomp : Prod.fst ∘ (projXZ : (X × Y) × Z → X × Z) = Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
  change (PXY ⊗ₘ (κYZ.prodMkLeft X)).fst.fst = PXY.fst; rw [Measure.fst_compProd]

private lemma map_projXZ_prod_compProd (μ : Measure X) [IsProbabilityMeasure μ]
    (QY : Measure Y) [IsProbabilityMeasure QY] (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    (((μ.prod QY) ⊗ₘ (κYZ.prodMkLeft X)).map projXZ) = μ.prod (κYZ ∘ₘ QY) := by
  symm; refine Measure.prod_eq fun A C hA hC ↦ ?_
  rw [Measure.map_apply measurable_projXZ (hA.prod hC),
    show projXZ ⁻¹' (A ×ˢ C) = (A ×ˢ (univ : Set Y)) ×ˢ C by ext ⟨⟨x, y⟩, z⟩; simp [projXZ],
    Measure.compProd_apply ((hA.prod MeasurableSet.univ).prod hC)]
  have hind : ∀ xy : X × Y,
      κYZ.prodMkLeft X xy (Prod.mk xy ⁻¹' ((A ×ˢ (univ : Set Y)) ×ˢ C)) =
        A.indicator 1 xy.1 * κYZ xy.2 C := fun ⟨x, y⟩ ↦ by
    by_cases hx : x ∈ A
    · rw [show Prod.mk (x, y) ⁻¹' ((A ×ˢ (univ : Set Y)) ×ˢ C) = C by ext z; simp [hx]]
      simp [hx]
    · rw [show Prod.mk (x, y) ⁻¹' ((A ×ˢ (univ : Set Y)) ×ˢ C) = ∅ by ext z; simp [hx]]
      simp [hx]
  simp_rw [hind]
  rw [lintegral_prod_mul (measurable_one.indicator hA).aemeasurable
      (κYZ.measurable_coe hC).aemeasurable,
    lintegral_indicator_one hA, Measure.bind_apply hC κYZ.aemeasurable]

private lemma map_projYZ_compProd (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    (PXY ⊗ₘ (κYZ.prodMkLeft X)).map projYZ = PXY.snd ⊗ₘ κYZ := by
  ext E hE
  rw [Measure.map_apply measurable_projYZ hE, Measure.compProd_apply (measurable_projYZ hE),
    Measure.compProd_apply hE, Measure.snd,
    lintegral_map (κYZ.measurable_kernel_prodMk_left hE) measurable_snd]; rfl

private lemma map_projYZ_prod (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (QZ : Measure Z) [IsProbabilityMeasure QZ] :
    (PXY.prod QZ).map projYZ = PXY.snd.prod QZ := by
  symm; refine Measure.prod_eq fun B C hB hC ↦ ?_
  rw [Measure.map_apply measurable_projYZ (hB.prod hC),
    show projYZ ⁻¹' (B ×ˢ C) = ((univ : Set X) ×ˢ B) ×ˢ C by ext ⟨⟨x, y⟩, z⟩; simp [projYZ],
    Measure.prod_prod, Measure.snd_apply hB,
    show Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B by ext ⟨x, y⟩; simp]

private lemma map_projXZ_prod (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (QZ : Measure Z) [IsProbabilityMeasure QZ] :
    (PXY.prod QZ).map projXZ = PXY.fst.prod QZ := by
  symm; refine Measure.prod_eq fun A C hA hC ↦ ?_
  rw [Measure.map_apply measurable_projXZ (hA.prod hC),
    show projXZ ⁻¹' (A ×ˢ C) = (A ×ˢ (univ : Set Y)) ×ˢ C by ext ⟨⟨x, y⟩, z⟩; simp [projXZ],
    Measure.prod_prod, Measure.fst_apply hA,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) by ext ⟨x, y⟩; simp]

private lemma map_projXZ_compProd_comp (μ : Measure X) [IsProbabilityMeasure μ]
    (κXY : Kernel X Y) [IsMarkovKernel κXY] (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    (((μ ⊗ₘ κXY) ⊗ₘ (κYZ.prodMkLeft X)).map projXZ) = μ ⊗ₘ (κYZ ∘ₖ κXY) := by
  ext E hE
  rw [Measure.map_apply measurable_projXZ hE,
    Measure.compProd_apply (measurable_projXZ hE), Measure.compProd_apply hE]
  have hm : Measurable (fun xy : X × Y ↦ κYZ xy.2 (Prod.mk xy.1 ⁻¹' E)) :=
    (κYZ.prodMkLeft X).measurable_kernel_prodMk_left (measurable_projXZ hE)
  change ∫⁻ xy, κYZ xy.2 (Prod.mk xy.1 ⁻¹' E) ∂(μ ⊗ₘ κXY) = _
  rw [Measure.lintegral_compProd hm]
  exact lintegral_congr fun x ↦ (Kernel.comp_apply' _ _ _ (measurable_prodMk_left hE)).symm

private lemma negRenyiDiv_compProd_left {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    {μ ν : Measure M} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel M N) [IsMarkovKernel κ] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ κ) = negRenyiDiv α μ ν := by
  rw [negRenyiDiv_eq_mul_renyiDiv_one_sub hα, negRenyiDiv_eq_mul_renyiDiv_one_sub hα,
    renyiDiv_compProd_left]

private lemma negSibsonMI_map_projXZ_le_left {α : ℝ} (hα : α < 0)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    negSibsonMI α ((PXY ⊗ₘ (κYZ.prodMkLeft X)).map projXZ) ≤ negSibsonMI α PXY := by
  rw [negSibsonMI_def, negSibsonMI_def]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (sSup_le ?_))
  rintro _ ⟨QY, hQY, rfl⟩; have : IsProbabilityMeasure QY := hQY
  refine le_trans ?_ (le_sSup ⟨κYZ ∘ₘ QY, inferInstance, rfl⟩); dsimp only
  rw [← negRenyiDiv_compProd_left (κYZ.prodMkLeft X) hα, fst_map_projXZ_compProd,
    ← map_projXZ_prod_compProd PXY.fst QY κYZ]
  exact negRenyiDiv_le_map measurable_projXZ hα

private lemma prod_eq_withDensity_projYZ_of_ac (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] (QZ : Measure Z) [IsProbabilityMeasure QZ]
    (hac : PXY.snd.prod QZ ≪ PXY.snd ⊗ₘ κYZ) :
    PXY.prod QZ = (PXY ⊗ₘ (κYZ.prodMkLeft X)).withDensity
      (fun p ↦ (PXY.snd.prod QZ).rnDeriv (PXY.snd ⊗ₘ κYZ) (projYZ p)) := by
  let w : Y × Z → ℝ≥0∞ := (PXY.snd.prod QZ).rnDeriv (PXY.snd ⊗ₘ κYZ)
  have hw_meas : Measurable w := Measure.measurable_rnDeriv _ _
  refine Measure.prod_eq fun E C hE hC ↦ ?_
  rw [withDensity_apply _ (hE.prod hC)]
  let νE : Measure Y := (PXY.restrict E).map Prod.snd
  have hνE_le : νE ≤ PXY.snd := Measure.map_mono Measure.restrict_le_self measurable_snd
  have hνE_fin : IsFiniteMeasure νE := ⟨(hνE_le univ).trans_lt (measure_lt_top PXY.snd univ)⟩
  let hE_rn : Y → ℝ≥0∞ := νE.rnDeriv PXY.snd
  have hhE_meas : Measurable hE_rn := Measure.measurable_rnDeriv νE PXY.snd
  have hνE_eq : PXY.snd.withDensity hE_rn = νE :=
    Measure.withDensity_rnDeriv_eq νE PXY.snd (Measure.absolutelyContinuous_of_le hνE_le)
  have hN₁_eq : (PXY.snd ⊗ₘ κYZ).withDensity w = PXY.snd.prod QZ :=
    Measure.withDensity_rnDeriv_eq _ _ hac
  let φ : Y → ℝ≥0∞ := fun y ↦ ∫⁻ z, ((univ : Set Y) ×ˢ C).indicator w (y, z) ∂(κYZ y)
  have hφ_meas : Measurable φ :=
    Measurable.lintegral_kernel_prod_right (f := fun y z ↦ ((univ : Set Y) ×ˢ C).indicator w (y, z))
      (hw_meas.indicator (MeasurableSet.univ.prod hC))
  have hstep1 : ∫⁻ p in E ×ˢ C, w (projYZ p) ∂(PXY ⊗ₘ (κYZ.prodMkLeft X)) =
      ∫⁻ xy in E, φ xy.2 ∂PXY := by
    rw [← lintegral_indicator (hE.prod hC),
      Measure.lintegral_compProd (f := (E ×ˢ C).indicator (fun p' ↦ w (projYZ p')))
        ((hw_meas.comp measurable_projYZ).indicator (hE.prod hC)), ← lintegral_indicator hE]
    refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
    by_cases hxE : (x, y) ∈ E
    · simp only [hxE, indicator_of_mem]
      exact lintegral_congr fun z ↦ by by_cases hzC : z ∈ C <;> simp [hxE, hzC, projYZ]
    · simp [hxE]
  have hstep2 : ∫⁻ xy in E, φ xy.2 ∂PXY = ∫⁻ y, hE_rn y * φ y ∂PXY.snd := by
    have hmap : ∫⁻ xy in E, φ xy.2 ∂PXY = ∫⁻ y, φ y ∂νE :=
      (lintegral_map hφ_meas measurable_snd).symm
    rw [hmap, ← hνE_eq, lintegral_withDensity_eq_lintegral_mul _ hhE_meas hφ_meas]; rfl
  have hstep3 : ∫⁻ y, hE_rn y * φ y ∂PXY.snd =
      ∫⁻ yz, ((univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz) * w yz ∂(PXY.snd ⊗ₘ κYZ) := by
    have hm_rhs : Measurable (fun yz : Y × Z ↦
        ((univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz) * w yz) :=
      ((hhE_meas.comp measurable_fst).indicator (MeasurableSet.univ.prod hC)).mul hw_meas
    rw [Measure.lintegral_compProd hm_rhs]
    refine lintegral_congr fun y ↦ (lintegral_const_mul (hE_rn y)
      ((hw_meas.indicator (MeasurableSet.univ.prod hC)).comp
        (measurable_prodMk_left (x := y)))).symm.trans
      (lintegral_congr fun z ↦ by by_cases hzC : z ∈ C <;> simp [hzC])
  have hstep4 : ∫⁻ yz, ((univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz) * w yz
      ∂(PXY.snd ⊗ₘ κYZ) = PXY E * QZ C := by
    have hm_ind : Measurable ((univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1)) :=
      (hhE_meas.comp measurable_fst).indicator (MeasurableSet.univ.prod hC)
    have hwd : ∫⁻ yz, ((univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz) * w yz
        ∂(PXY.snd ⊗ₘ κYZ) =
          ∫⁻ yz, (univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz ∂(PXY.snd.prod QZ) := by
      rw [← hN₁_eq, lintegral_withDensity_eq_lintegral_mul _ hw_meas hm_ind]
      exact lintegral_congr fun _ ↦ mul_comm _ _
    rw [hwd]
    have hsplit : ∀ yz : Y × Z, (univ ×ˢ C).indicator (fun q : Y × Z ↦ hE_rn q.1) yz =
        hE_rn yz.1 * C.indicator 1 yz.2 := fun ⟨y, z⟩ ↦ by by_cases hzC : z ∈ C <;> simp [hzC]
    simp_rw [hsplit]
    rw [lintegral_prod_mul hhE_meas.aemeasurable (measurable_one.indicator hC).aemeasurable,
      lintegral_indicator_one hC]
    have hmass := congrArg (fun m : Measure Y ↦ m univ) hνE_eq
    dsimp only [νE] at hmass
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at hmass
    rw [hmass]
  rw [hstep1, hstep2, hstep3, hstep4]

private lemma negRenyiDiv_lift_projYZ {α : ℝ} (hα : α < 0)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] (QZ : Measure Z) [IsProbabilityMeasure QZ] :
    negRenyiDiv α (PXY.snd ⊗ₘ κYZ) (PXY.snd.prod QZ) =
      negRenyiDiv α (PXY ⊗ₘ (κYZ.prodMkLeft X)) (PXY.prod QZ) := by
  by_cases hac : PXY.snd.prod QZ ≪ PXY.snd ⊗ₘ κYZ
  · have hM₂_eq := prod_eq_withDensity_projYZ_of_ac PXY κYZ QZ hac
    have hac_M : PXY.prod QZ ≪ PXY ⊗ₘ (κYZ.prodMkLeft X) :=
      hM₂_eq ▸ withDensity_absolutelyContinuous _ _
    let w : Y × Z → ℝ≥0∞ := (PXY.snd.prod QZ).rnDeriv (PXY.snd ⊗ₘ κYZ)
    have hw_meas : Measurable w := Measure.measurable_rnDeriv _ _
    have hrn_M : (PXY.prod QZ).rnDeriv (PXY ⊗ₘ (κYZ.prodMkLeft X)) =ᵐ[PXY ⊗ₘ (κYZ.prodMkLeft X)]
        fun p ↦ w (projYZ p) := by
      rw [hM₂_eq]; exact Measure.rnDeriv_withDensity _ (hw_meas.comp measurable_projYZ)
    have h1α : 1 < 1 - α := by linarith
    have hH_eq : negHellingerIntegral α (PXY.snd ⊗ₘ κYZ) (PXY.snd.prod QZ) =
        negHellingerIntegral α (PXY ⊗ₘ (κYZ.prodMkLeft X)) (PXY.prod QZ) := by
      rw [negHellingerIntegral_eq_hellingerIntegral_one_sub hα,
        negHellingerIntegral_eq_hellingerIntegral_one_sub hα,
        hellingerIntegral_of_one_lt_of_ac h1α hac, hellingerIntegral_of_one_lt_of_ac h1α hac_M]
      have h1 : ∫⁻ q, w q ^ (1 - α) ∂(PXY.snd ⊗ₘ κYZ) =
          ∫⁻ p, w (projYZ p) ^ (1 - α) ∂(PXY ⊗ₘ (κYZ.prodMkLeft X)) := by
        rw [← map_projYZ_compProd PXY κYZ,
          lintegral_map (hw_meas.pow_const (1 - α)) measurable_projYZ]
      exact h1.trans
        (lintegral_congr_ae (hrn_M.symm.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]))
    rw [negRenyiDiv_def, negRenyiDiv_def, hH_eq]
  · have hnot_M : ¬ (PXY.prod QZ ≪ PXY ⊗ₘ (κYZ.prodMkLeft X)) := fun hac_M ↦ hac (by
      rw [← map_projYZ_prod PXY QZ, ← map_projYZ_compProd PXY κYZ]
      exact hac_M.map measurable_projYZ)
    rw [negRenyiDiv_eq_bot_of_not_ac hac hα, negRenyiDiv_eq_bot_of_not_ac hnot_M hα]

private lemma negSibsonMI_map_projXZ_le_right {α : ℝ} (hα : α < 0)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    negSibsonMI α ((PXY ⊗ₘ (κYZ.prodMkLeft X)).map projXZ) ≤ negSibsonMI α (PXY.snd ⊗ₘ κYZ) := by
  rw [negSibsonMI_def, negSibsonMI_def]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (sSup_le ?_))
  rintro _ ⟨QZ, hQZ, rfl⟩; have : IsProbabilityMeasure QZ := hQZ
  refine le_trans ?_ (le_sSup ⟨QZ, hQZ, rfl⟩); dsimp only
  rw [Measure.fst_compProd, negRenyiDiv_lift_projYZ hα PXY κYZ QZ,
    fst_map_projXZ_compProd, ← map_projXZ_prod PXY QZ]
  exact negRenyiDiv_le_map measurable_projXZ hα

/-- **Kernel Data Processing Inequality for negative-order Sibson $\alpha$-mutual information**
(`Theorem 3, Property 5`, , `conference_041818.tex:283,304-318`): for any input
probability measure $\mu$ on $X$, Markov kernels $\kappa_{XY} : X \to Y$ and
$\kappa_{YZ} : Y \to Z$, and $\alpha < 0$,
$$I_\alpha(\mu, \kappa_{YZ} \circ \kappa_{XY}) \le
  \min\{I_\alpha(\mu, \kappa_{XY}), I_\alpha(\kappa_{XY} \circ \mu, \kappa_{YZ})\}.$$ -/
theorem negSibsonMutualInfo_comp_le_min {α : ℝ} (hα : α < 0)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κXY : Kernel X Y) [IsMarkovKernel κXY] (κYZ : Kernel Y Z) [IsMarkovKernel κYZ] :
    negSibsonMutualInfo α μ (κYZ ∘ₖ κXY) ≤
      min (negSibsonMutualInfo α μ κXY) (negSibsonMutualInfo α (κXY ∘ₘ μ) κYZ) := by
  rw [← negSibsonMI_compProd, ← negSibsonMI_compProd, ← negSibsonMI_compProd,
    ← map_projXZ_compProd_comp μ κXY κYZ, ← Measure.snd_compProd μ κXY]
  exact le_min (negSibsonMI_map_projXZ_le_left hα (μ ⊗ₘ κXY) κYZ)
    (negSibsonMI_map_projXZ_le_right hα (μ ⊗ₘ κXY) κYZ)

/-- **Markov-chain Data Processing Inequality for random variables** (`Theorem 3, Property 5`,
, `conference_041818.tex:283,304-318`): if $X - Y - Z$ is a Markov chain
(`IsMarkovTriple P X_rv Y_rv Z_rv`) under a probability measure $P$, then for every $\alpha < 0$,
$$I_\alpha(X, Z) \le \min\{I_\alpha(X, Y), I_\alpha(Y, Z)\}.$$ -/
theorem IsMarkovTriple.rvNegSibsonMI_le_min {α : ℝ} (hα : α < 0) {P : Measure Ω}
    [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y} {Z_rv : Ω → Z}
    (hM : IsMarkovTriple P X_rv Y_rv Z_rv) :
    rvNegSibsonMI α P X_rv Z_rv ≤
      min (rvNegSibsonMI α P X_rv Y_rv) (rvNegSibsonMI α P Y_rv Z_rv) := by
  obtain ⟨hX, hY, hZ, κXY, κYZ, hκXY, hκYZ, hXYZ⟩ := (isMarkovTriple_iff P X_rv Y_rv Z_rv).1 hM
  have : IsProbabilityMeasure (P.map X_rv) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  have hPXY : jointLaw P X_rv Y_rv = (P.map X_rv) ⊗ₘ κXY := by
    have := congrArg (fun m : Measure ((X × Y) × Z) ↦ m.map Prod.fst) hXYZ
    rw [Measure.map_map measurable_fst ((hX.prodMk hY).prodMk hZ),
      ← Measure.fst, Measure.fst_compProd] at this
    rw [jointLaw_def]; exact this
  have hPYZ : jointLaw P Y_rv Z_rv = (jointLaw P X_rv Y_rv).snd ⊗ₘ κYZ := by
    have := congrArg (fun m : Measure ((X × Y) × Z) ↦ m.map projYZ) hXYZ
    rw [Measure.map_map measurable_projYZ ((hX.prodMk hY).prodMk hZ)] at this
    have hcomp : projYZ ∘ (fun ω ↦ ((X_rv ω, Y_rv ω), Z_rv ω)) = fun ω ↦ (Y_rv ω, Z_rv ω) := rfl
    rw [hcomp, ← hPXY, map_projYZ_compProd] at this; rw [jointLaw_def]; exact this
  have hPXZ : jointLaw P X_rv Z_rv = ((jointLaw P X_rv Y_rv) ⊗ₘ (κYZ.prodMkLeft X)).map projXZ := by
    have := congrArg (fun m : Measure ((X × Y) × Z) ↦ m.map projXZ) hXYZ
    rw [Measure.map_map measurable_projXZ ((hX.prodMk hY).prodMk hZ)] at this
    have hcomp : projXZ ∘ (fun ω ↦ ((X_rv ω, Y_rv ω), Z_rv ω)) = fun ω ↦ (X_rv ω, Z_rv ω) := rfl
    rw [hcomp, ← hPXY] at this; rw [jointLaw_def]; exact this
  rw [rvNegSibsonMI_def, rvNegSibsonMI_def, rvNegSibsonMI_def, hPXZ, hPYZ]
  exact le_min (negSibsonMI_map_projXZ_le_left hα (jointLaw P X_rv Y_rv) κYZ)
    (negSibsonMI_map_projXZ_le_right hα (jointLaw P X_rv Y_rv) κYZ)

end Property5

/-! ### Property 6: Concavity of $\exp(-\frac{\alpha - 1}{\alpha} I_\alpha)$ and convexity of
$I_\alpha$ in the transition kernel -/

section Property6

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Convex mixture $a \kappa_0 + b \kappa_1$ of two transition kernels $\kappa_0, \kappa_1 :
X \to Y$ with real weights $a, b$ (coerced via `ENNReal.ofReal`). -/
noncomputable def kernelMix (a b : ℝ) (κ₀ κ₁ : Kernel X Y) : Kernel X Y where
  toFun x := ENNReal.ofReal a • κ₀ x + ENNReal.ofReal b • κ₁ x
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (measurable_const.mul (κ₀.measurable_coe hs)).add
      (measurable_const.mul (κ₁.measurable_coe hs))

/-- Definitional unfolding of `kernelMix` on inputs. -/
@[simp, grind =]
theorem kernelMix_apply (a b : ℝ) (κ₀ κ₁ : Kernel X Y) (x : X) :
    kernelMix a b κ₀ κ₁ x = ENNReal.ofReal a • κ₀ x + ENNReal.ofReal b • κ₁ x := (rfl)

/-- For $a, b \ge 0$ with $a + b = 1$, `kernelMix a b κ₀ κ₁` is a Markov kernel whenever
`κ₀` and `κ₁` are Markov kernels. -/
theorem isMarkovKernel_kernelMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    IsMarkovKernel (kernelMix a b κ₀ κ₁) :=
  ⟨fun x ↦ ⟨by
    simp only [kernelMix_apply, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

private lemma compProd_kernelMix (μ : Measure X) [SFinite μ] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    have : IsMarkovKernel (kernelMix a b κ₀ κ₁) := isMarkovKernel_kernelMix ha hb hab κ₀ κ₁
    μ ⊗ₘ kernelMix a b κ₀ κ₁ =
      ENNReal.ofReal a • (μ ⊗ₘ κ₀) + ENNReal.ofReal b • (μ ⊗ₘ κ₁) := by
  let _ : IsMarkovKernel (kernelMix a b κ₀ κ₁) := isMarkovKernel_kernelMix ha hb hab κ₀ κ₁
  ext E hE
  rw [Measure.compProd_apply hE, add_apply, smul_apply, smul_apply,
    Measure.compProd_apply hE, Measure.compProd_apply hE, smul_eq_mul, smul_eq_mul]
  have hpt : ∀ x : X, kernelMix a b κ₀ κ₁ x (Prod.mk x ⁻¹' E) =
      ENNReal.ofReal a * κ₀ x (Prod.mk x ⁻¹' E) +
        ENNReal.ofReal b * κ₁ x (Prod.mk x ⁻¹' E) := fun x ↦ by simp [kernelMix_apply, smul_eq_mul]
  simp_rw [hpt]
  rw [lintegral_add_left (f := fun x ↦ ENNReal.ofReal a * κ₀ x (Prod.mk x ⁻¹' E))
      (measurable_const.mul (κ₀.measurable_kernel_prodMk_left hE)),
    lintegral_const_mul _ (κ₀.measurable_kernel_prodMk_left hE),
    lintegral_const_mul _ (κ₁.measurable_kernel_prodMk_left hE)]

private lemma rpow_inv_rpow_of_neg {α : ℝ} (hα : α < 0) (u : ℝ≥0∞) : (u ^ α⁻¹) ^ α = u := by
  have hinv : α⁻¹ < 0 := inv_lt_zero.2 hα
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [ENNReal.zero_rpow_of_neg hinv, ENNReal.top_rpow_of_neg hα]
  rcases eq_or_ne u ∞ with rfl | hutop
  · rw [ENNReal.top_rpow_of_neg hinv, ENNReal.zero_rpow_of_neg hα]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hα.ne, ENNReal.rpow_one]

private lemma div_rpow_mul_self_eq {g q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {α : ℝ} (hα : α < 0) : (g / q) ^ α * q = g ^ α * q ^ (1 - α) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqtop).symm
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [ENNReal.zero_div, ENNReal.zero_rpow_of_neg hα, ENNReal.top_mul hq0,
      ENNReal.top_mul (by
        rw [hq_eq, ENNReal.ofReal_rpow_of_pos hq_pos]
        exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hq_pos _)).ne')]
  rcases eq_or_ne g ∞ with rfl | hgtop
  · rw [ENNReal.top_div_of_lt_top hqtop.lt_top, ENNReal.top_rpow_of_neg hα, zero_mul, zero_mul]
  have hg_pos : 0 < g.toReal := ENNReal.toReal_pos hg0 hgtop
  rw [← ENNReal.ofReal_toReal hgtop, hq_eq, ← ENNReal.ofReal_div_of_pos hq_pos,
    ENNReal.ofReal_rpow_of_pos (div_pos hg_pos hq_pos),
    ENNReal.ofReal_rpow_of_pos hg_pos, ENNReal.ofReal_rpow_of_pos hq_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hg_pos.le hq_pos.le, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le, mul_assoc,
    ← Real.rpow_add_one hq_pos.ne', show -α + 1 = 1 - α by ring]

private lemma prod_withDensity_snd (PX : Measure X) [SigmaFinite PX]
    (ρ : Measure Y) [SigmaFinite ρ] {u : Y → ℝ≥0∞} (hu : Measurable u)
    [IsFiniteMeasure (ρ.withDensity u)] :
    (PX.prod ρ).withDensity (fun p ↦ u p.2) = PX.prod (ρ.withDensity u) := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB)]
  have hsplit : ∀ p : X × Y, (A ×ˢ B).indicator (fun p' : X × Y ↦ u p'.2) p =
      A.indicator 1 p.1 * B.indicator u p.2 := fun ⟨x, y⟩ ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  simp_rw [hsplit]
  rw [lintegral_prod_mul (measurable_one.indicator hA).aemeasurable (hu.indicator hB).aemeasurable,
    lintegral_indicator_one hA, lintegral_indicator hB, ← withDensity_apply _ hB]

private lemma exp_negSibsonMI_eq_lintegral {α : ℝ} (hα : α < 0)
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (ρ : Measure Y) [SigmaFinite ρ] (hac : PXY ≪ PXY.fst.prod ρ) :
    EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMI α PXY : EReal)) =
      ∫⁻ y, (∫⁻ x, PXY.rnDeriv (PXY.fst.prod ρ) (x, y) ^ α ∂PXY.fst) ^ α⁻¹ ∂ρ := by
  let PX : Measure X := PXY.fst
  let f : X × Y → ℝ≥0∞ := PXY.rnDeriv (PX.prod ρ)
  have hf_meas : Measurable f := Measure.measurable_rnDeriv PXY (PX.prod ρ)
  have hPXY_wd : (PX.prod ρ).withDensity f = PXY :=
    Measure.withDensity_rnDeriv_eq PXY (PX.prod ρ) hac
  let g : Y → ℝ≥0∞ := fun y ↦ (∫⁻ x, f (x, y) ^ α ∂PX) ^ α⁻¹
  have hg_meas : Measurable g := ((hf_meas.pow_const α).lintegral_prod_left).pow_const α⁻¹
  let Z : ℝ≥0∞ := ∫⁻ y, g y ∂ρ
  have hinv_neg : α⁻¹ < 0 := inv_lt_zero.2 hα
  have hZ_le_one : Z ≤ 1 := by
    have hg_le : ∀ y : Y, g y ≤ ∫⁻ x, f (x, y) ∂PX := fun y ↦ by
      have hj := lintegral_rpow_neg_le (IsProbabilityMeasure.ne_zero PX)
        (g := fun x ↦ f (x, y)) (hf_meas.comp (measurable_prodMk_right (y := y))).aemeasurable hα
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
      have hr := ENNReal.rpow_le_rpow_of_nonpos hj hinv_neg.le
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hα.ne, ENNReal.rpow_one] at hr
    calc Z ≤ ∫⁻ y, (∫⁻ x, f (x, y) ∂PX) ∂ρ := lintegral_mono hg_le
      _ = ∫⁻ p, f p ∂(PX.prod ρ) := (lintegral_prod_symm f hf_meas.aemeasurable).symm
      _ = ((PX.prod ρ).withDensity f) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = 1 := by rw [hPXY_wd, measure_univ]
  have hupper_div : ∀ (QY : Measure Y), IsProbabilityMeasure QY →
      negRenyiDiv α PXY (PX.prod QY) ≤ ((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z := by
    intro QY hQY
    by_cases hqp : PX.prod QY ≪ PXY
    · have hqp_ρ : PX.prod QY ≪ PX.prod ρ := hqp.trans hac
      have hQY_ρ : QY ≪ ρ := Measure.AbsolutelyContinuous.mk fun B _ hρB ↦ by
        have h1 := hqp_ρ (by rw [Measure.prod_prod, hρB, mul_zero] : (PX.prod ρ) (univ ×ˢ B) = 0)
        rwa [Measure.prod_prod, measure_univ, one_mul] at h1
      let q : Y → ℝ≥0∞ := QY.rnDeriv ρ
      have hq_meas : Measurable q := Measure.measurable_rnDeriv QY ρ
      have hQY_wd : ρ.withDensity q = QY := Measure.withDensity_rnDeriv_eq QY ρ hQY_ρ
      have : IsFiniteMeasure (ρ.withDensity q) := by rw [hQY_wd]; infer_instance
      have hrn_prod : (PX.prod QY).rnDeriv (PX.prod ρ) =ᵐ[PX.prod ρ] fun p ↦ q p.2 := by
        rw [← hQY_wd, ← prod_withDensity_snd PX ρ hq_meas]
        exact Measure.rnDeriv_withDensity (PX.prod ρ) (hq_meas.comp measurable_snd)
      have hH_eq : negHellingerIntegral α PXY (PX.prod QY) =
          ∫⁻ y, g y ^ α * q y ^ (1 - α) ∂ρ := by
        rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul hac hqp_ρ hα]
        refine (lintegral_congr_ae
          (f := fun p ↦ f p ^ α * (PX.prod QY).rnDeriv (PX.prod ρ) p ^ (1 - α))
          (g := fun p ↦ f p ^ α * q p.2 ^ (1 - α))
          (hrn_prod.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])).trans ?_
        rw [lintegral_prod_symm (fun p : X × Y ↦ f p ^ α * q p.2 ^ (1 - α))
          ((hf_meas.pow_const α).mul
            ((hq_meas.comp measurable_snd).pow_const (1 - α))).aemeasurable]
        refine lintegral_congr fun y ↦ ?_; dsimp only
        rw [lintegral_mul_const _ (f := fun x ↦ f (x, y) ^ α)
            ((hf_meas.comp (measurable_prodMk_right (y := y))).pow_const α),
          rpow_inv_rpow_of_neg hα]
      have hZ_pow_le : Z ^ α ≤ negHellingerIntegral α PXY (PX.prod QY) := by
        rw [hH_eq]
        let S : Set Y := {y : Y | q y ≠ 0 ∧ q y ≠ ∞}
        have hS_meas : MeasurableSet S :=
          (hq_meas (measurableSet_singleton 0)).compl.inter
            (hq_meas (measurableSet_singleton ∞)).compl
        have hq_lt_top_ρ : ∀ᵐ y ∂ρ, q y < ∞ := ae_lt_top hq_meas (by
          have := congrArg (fun m : Measure Y ↦ m univ) hQY_wd
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at this
          exact (this.trans_lt ENNReal.one_lt_top).ne)
        have hS_ae_QY : ∀ᵐ y ∂QY, y ∈ S := by
          rw [← hQY_wd, ae_withDensity_iff hq_meas]
          exact hq_lt_top_ρ.mono fun y hy hq0 ↦ ⟨hq0, hy.ne⟩
        have hdiv_int : ∫⁻ y, g y / q y ∂QY ≤ Z := by
          rw [lintegral_congr_ae (hS_ae_QY.mono fun y hy ↦
              (indicator_of_mem hy (fun y' ↦ g y' / q y')).symm),
            ← hQY_wd, lintegral_withDensity_eq_lintegral_mul₀
              (g := S.indicator (fun y' ↦ g y' / q y')) hq_meas.aemeasurable
              ((hg_meas.div hq_meas).indicator hS_meas).aemeasurable]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ S
          · simp only [Pi.mul_apply, hy, indicator_of_mem]
            rw [mul_comm, ENNReal.div_mul_cancel hy.1 hy.2]
          · simp [hy]
        have hjensen : (∫⁻ y, g y / q y ∂QY) ^ α ≤ ∫⁻ y, (g y / q y) ^ α ∂QY := by
          have hj := lintegral_rpow_neg_le (IsProbabilityMeasure.ne_zero QY)
            (hg_meas.div hq_meas).aemeasurable hα
          rwa [measure_univ, ENNReal.one_rpow, one_mul] at hj
        have hrhs_le : ∫⁻ y, (g y / q y) ^ α ∂QY ≤ ∫⁻ y, g y ^ α * q y ^ (1 - α) ∂ρ := by
          rw [lintegral_congr_ae (hS_ae_QY.mono fun y hy ↦
              (indicator_of_mem hy (fun y' ↦ (g y' / q y') ^ α)).symm),
            ← hQY_wd, lintegral_withDensity_eq_lintegral_mul₀
              (g := S.indicator (fun y' ↦ (g y' / q y') ^ α)) hq_meas.aemeasurable
              (((hg_meas.div hq_meas).pow_const α).indicator hS_meas).aemeasurable]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ S
          · simp only [Pi.mul_apply, hy, indicator_of_mem]
            rw [mul_comm, div_rpow_mul_self_eq hy.1 hy.2 hα]
          · simp [hy]
        exact (ENNReal.rpow_le_rpow_of_nonpos hdiv_int hα.le).trans (hjensen.trans hrhs_le)
      rw [negRenyiDiv_def]
      refine (ereal_coe_mul_le_of_nonpos (inv_nonpos.2 (by linarith))
        (ENNReal.log_le_log_iff.2 hZ_pow_le)).trans_eq ?_
      rw [ENNReal.log_rpow, ← mul_assoc, ← EReal.coe_mul,
        show (α - 1)⁻¹ * α = α / (α - 1) by ring]
    · rw [negRenyiDiv_eq_bot_of_not_ac hqp hα]; exact bot_le
  have hSup_eq : sSup ((fun QY : Measure Y ↦ negRenyiDiv α PXY (PX.prod QY)) ''
      {QY : Measure Y | IsProbabilityMeasure QY}) =
        ((α / (α - 1) : ℝ) : EReal) * ENNReal.log Z := by
    apply le_antisymm
    · refine sSup_le ?_; rintro _ ⟨QY, hQY, rfl⟩; exact hupper_div QY hQY
    · rcases eq_or_ne Z 0 with hZ0 | hZ0
      · rw [hZ0, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (div_pos_of_neg_of_neg hα (by linarith))]; exact bot_le
      · have hZ_top : Z ≠ ∞ := (hZ_le_one.trans_lt ENNReal.one_lt_top).ne
        let Qstar : Measure Y := ρ.withDensity (fun y ↦ g y / Z)
        have hQstar_prob : IsProbabilityMeasure Qstar := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          simp_rw [div_eq_mul_inv]; rw [lintegral_mul_const _ hg_meas]
          exact ENNReal.mul_inv_cancel hZ0 hZ_top⟩
        refine le_trans ?_ (le_sSup ⟨Qstar, hQstar_prob, rfl⟩); dsimp only
        have hqp_star : PX.prod Qstar ≪ PXY := Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ by
          rw [← hPXY_wd, withDensity_apply _ hE, ← lintegral_indicator hE,
            lintegral_prod_symm _ (hf_meas.indicator hE).aemeasurable,
            lintegral_eq_zero_iff (Measurable.lintegral_prod_left
              (f := fun x y ↦ E.indicator f (x, y)) (hf_meas.indicator hE))] at hPE
          rw [Measure.prod_apply_symm hE, show Qstar = ρ.withDensity (fun y ↦ g y / Z) from rfl,
            lintegral_withDensity_eq_lintegral_mul₀ (f := fun y ↦ g y / Z)
              (g := fun y ↦ PX ((fun x ↦ (x, y)) ⁻¹' E))
              (hg_meas.div measurable_const).aemeasurable
              (measurable_measure_prodMk_right hE).aemeasurable]
          simp_rw [Pi.mul_apply]
          rw [lintegral_eq_zero_iff (f := fun y ↦ (g y / Z) * PX ((fun x ↦ (x, y)) ⁻¹' E))
            ((hg_meas.div measurable_const).mul (measurable_measure_prodMk_right hE))]
          refine hPE.mono fun y hy ↦ ?_
          by_cases hg0 : g y = 0
          · simp [hg0]
          · have hf_pos_ae : ∀ᵐ x ∂PX, f (x, y) ≠ 0 := by
              have hint_lt : ∫⁻ x, f (x, y) ^ α ∂PX ≠ ∞ := fun htop ↦ hg0 (by
                dsimp [g]; rw [htop, ENNReal.top_rpow_of_neg hinv_neg])
              refine (ae_lt_top ((hf_meas.comp (measurable_prodMk_right (y := y))).pow_const α)
                hint_lt).mono fun x hx hfx0 ↦ ?_
              dsimp only [Function.comp_apply] at hx
              rw [hfx0, ENNReal.zero_rpow_of_neg hα] at hx; exact lt_irrefl ∞ hx
            change (∫⁻ x, E.indicator f (x, y) ∂PX) = 0 at hy
            rw [lintegral_eq_zero_iff (f := fun x ↦ E.indicator f (x, y))
              ((hf_meas.indicator hE).comp (measurable_prodMk_right (y := y)))] at hy
            have hPX_Ey : PX ((fun x ↦ (x, y)) ⁻¹' E) = 0 :=
              measure_eq_zero_iff_ae_notMem.2 ((hf_pos_ae.and hy).mono fun x ⟨hnz, hiz⟩ hxE ↦ by
                have hmem : (x, y) ∈ E := hxE
                exact hnz ((indicator_of_mem hmem f) ▸ hiz))
            simp [hPX_Ey]
        have hrn_prod : (PX.prod Qstar).rnDeriv (PX.prod ρ) =ᵐ[PX.prod ρ] fun p ↦ g p.2 / Z := by
          have : IsFiniteMeasure (ρ.withDensity (fun y ↦ g y / Z)) := by
            change IsFiniteMeasure Qstar; infer_instance
          rw [show Qstar = ρ.withDensity (fun y ↦ g y / Z) from rfl,
            ← prod_withDensity_snd PX ρ (u := fun y ↦ g y / Z) (hg_meas.div measurable_const)]
          exact Measure.rnDeriv_withDensity (PX.prod ρ)
            ((hg_meas.div measurable_const).comp measurable_snd)
        have hg_lt_top : ∀ᵐ y ∂ρ, g y < ∞ := ae_lt_top hg_meas hZ_top
        have hH_star : negHellingerIntegral α PXY (PX.prod Qstar) = Z ^ α := by
          rw [negHellingerIntegral_eq_lintegral_rnDeriv_mul hac (hqp_star.trans hac) hα]
          refine (lintegral_congr_ae
            (f := fun p ↦ f p ^ α * (PX.prod Qstar).rnDeriv (PX.prod ρ) p ^ (1 - α))
            (g := fun p ↦ f p ^ α * (g p.2 / Z) ^ (1 - α))
            (hrn_prod.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])).trans ?_
          rw [lintegral_prod_symm (fun p : X × Y ↦ f p ^ α * (g p.2 / Z) ^ (1 - α))
            ((hf_meas.pow_const α).mul
              (((hg_meas.div measurable_const).comp measurable_snd).pow_const
                (1 - α))).aemeasurable]
          have hae_y : ∀ᵐ y ∂ρ,
              (∫⁻ x, f (x, y) ^ α * (g y / Z) ^ (1 - α) ∂PX) = g y * Z ^ (α - 1) := by
            refine hg_lt_top.mono fun y hgy_lt ↦ ?_
            rw [lintegral_mul_const _ (f := fun x ↦ f (x, y) ^ α)
                ((hf_meas.comp (measurable_prodMk_right (y := y))).pow_const α)]
            have hg_pow : ∫⁻ x, f (x, y) ^ α ∂PX = g y ^ α :=
              (rpow_inv_rpow_of_neg hα (∫⁻ x, f (x, y) ^ α ∂PX)).symm
            rw [hg_pow]
            rcases eq_or_ne (g y) 0 with hgy0 | hgy0
            · rw [hgy0, ENNReal.zero_rpow_of_neg hα, ENNReal.zero_div,
                ENNReal.zero_rpow_of_pos (by linarith), mul_zero, zero_mul]
            · have hgy_pos : 0 < (g y).toReal := ENNReal.toReal_pos hgy0 hgy_lt.ne
              have hZ_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZ_top
              rw [← ENNReal.ofReal_toReal hgy_lt.ne, ← ENNReal.ofReal_toReal hZ_top,
                ← ENNReal.ofReal_div_of_pos hZ_pos, ENNReal.ofReal_rpow_of_pos hgy_pos,
                ENNReal.ofReal_rpow_of_pos (div_pos hgy_pos hZ_pos),
                ENNReal.ofReal_rpow_of_pos hZ_pos, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow hgy_pos.le hZ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hZ_pos.le,
                ← mul_assoc, ← Real.rpow_add hgy_pos, show α + (1 - α) = 1 by ring,
                Real.rpow_one, show -(1 - α) = α - 1 by ring]
          rw [lintegral_congr_ae hae_y, lintegral_mul_const _ hg_meas]
          have hZ_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZ_top
          change Z * Z ^ (α - 1) = Z ^ α
          rw [← ENNReal.ofReal_toReal hZ_top, ENNReal.ofReal_rpow_of_pos hZ_pos,
            ← ENNReal.ofReal_mul hZ_pos.le, ENNReal.ofReal_rpow_of_pos hZ_pos]
          congr 1
          rw [← Real.rpow_one_add' hZ_pos.le (by linarith), show 1 + (α - 1) = α by ring]
        rw [negRenyiDiv_def, hH_star, ENNReal.log_rpow, ← mul_assoc, ← EReal.coe_mul,
          show (α - 1)⁻¹ * α = α / (α - 1) by ring]
  have hlog_le : ENNReal.log Z ≤ 0 := ENNReal.log_le_zero_iff.2 hZ_le_one
  have hc_pos : 0 < (α / (α - 1) : ℝ) := div_pos_of_neg_of_neg hα (by linarith)
  have hc2_neg : -((α - 1) / α) < 0 := neg_lt_zero.2 (div_pos_of_neg_of_neg (by linarith) hα)
  rw [negSibsonMI_def, hSup_eq]
  induction hlog_eq : ENNReal.log Z using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hc_pos, EReal.neg_bot, EReal.toENNReal_top,
      EReal.coe_ennreal_top, ← EReal.coe_neg, EReal.coe_mul_top_of_neg hc2_neg, EReal.exp_bot]
    exact (ENNReal.log_eq_bot_iff.1 hlog_eq).symm
  | coe r =>
    rw [hlog_eq] at hlog_le
    have hmr_nn : 0 ≤ -(α / (α - 1) * r) :=
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (EReal.coe_le_coe_iff.1 hlog_le))
    have hinner : (-(((α / (α - 1) : ℝ) : EReal) * (r : EReal))).toENNReal =
        ENNReal.ofReal (-(α / (α - 1) * r)) := by
      rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [hinner, EReal.coe_ennreal_ofReal, max_eq_left hmr_nn, ← EReal.coe_neg, ← EReal.coe_mul]
    have hcancel : -((α - 1) / α) * -(α / (α - 1) * r) = r := by
      have : α - 1 ≠ 0 := by linarith
      field_simp [hα.ne, this]
    rw [hcancel, ← hlog_eq, ENNReal.exp_log]
  | top => rw [hlog_eq] at hlog_le; exact (not_le_of_gt EReal.zero_lt_top hlog_le).elim

/-- **Concavity of $\exp(-\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa))$ in the transition
kernel $\kappa$** (`Theorem 3, Property 6`, , `conference_041818.tex:284,
319-320`): for any input probability measure $\mu$ on $X$, Markov kernels $\kappa_0, \kappa_1 :
X \to Y$ satisfying $\mu \otimes \kappa_i \ll \mu \times (\kappa_i \circ \mu)$, weights
$a, b \ge 0$ with $a + b = 1$, and $\alpha < 0$,
$$a \exp\left(-\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa_0)\right) +
  b \exp\left(-\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa_1)\right) \le
  \exp\left(-\frac{\alpha - 1}{\alpha} I_\alpha(\mu, a \kappa_0 + b \kappa_1)\right).$$ -/
theorem le_exp_negSibsonMutualInfo_kernelMix {α a b : ℝ} (hα : α < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hac₀ : μ ⊗ₘ κ₀ ≪ μ.prod (κ₀ ∘ₘ μ)) (hac₁ : μ ⊗ₘ κ₁ ≪ μ.prod (κ₁ ∘ₘ μ)) :
    ENNReal.ofReal a *
        EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₀ : EReal)) +
      ENNReal.ofReal b *
        EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₁ : EReal)) ≤
      EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
        (negSibsonMutualInfo α μ (kernelMix a b κ₀ κ₁) : EReal)) := by
  let _ : IsMarkovKernel (kernelMix a b κ₀ κ₁) := isMarkovKernel_kernelMix ha hb hab κ₀ κ₁
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; have hmix : kernelMix 0 1 κ₀ κ₁ = κ₁ := by ext x s hs; simp
    simp [hmix]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; have hmix : kernelMix 1 0 κ₀ κ₁ = κ₀ := by ext x s hs; simp
    simp [hmix]
  let ρ : Measure Y := (κ₀ ∘ₘ μ) + (κ₁ ∘ₘ μ)
  have hac₀_ρ : μ ⊗ₘ κ₀ ≪ μ.prod ρ := hac₀.trans
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl)))
  have hac₁_ρ : μ ⊗ₘ κ₁ ≪ μ.prod ρ := hac₁.trans
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl)))
  have hcomp_mix : μ ⊗ₘ kernelMix a b κ₀ κ₁ =
      ENNReal.ofReal a • (μ ⊗ₘ κ₀) + ENNReal.ofReal b • (μ ⊗ₘ κ₁) :=
    compProd_kernelMix μ ha hb hab κ₀ κ₁
  have hac_mix_ρ : μ ⊗ₘ kernelMix a b κ₀ κ₁ ≪ μ.prod ρ :=
    Measure.AbsolutelyContinuous.mk fun E _ h0 ↦ by
      simp [hcomp_mix, add_apply, smul_apply, hac₀_ρ h0, hac₁_ρ h0]
  rw [← negSibsonMI_compProd, ← negSibsonMI_compProd, ← negSibsonMI_compProd,
    exp_negSibsonMI_eq_lintegral hα (μ ⊗ₘ κ₀) ρ (by rwa [Measure.fst_compProd]),
    exp_negSibsonMI_eq_lintegral hα (μ ⊗ₘ κ₁) ρ (by rwa [Measure.fst_compProd]),
    exp_negSibsonMI_eq_lintegral hα (μ ⊗ₘ kernelMix a b κ₀ κ₁) ρ (by rwa [Measure.fst_compProd])]
  simp only [Measure.fst_compProd]
  let f₀ : X × Y → ℝ≥0∞ := (μ ⊗ₘ κ₀).rnDeriv (μ.prod ρ)
  let f₁ : X × Y → ℝ≥0∞ := (μ ⊗ₘ κ₁).rnDeriv (μ.prod ρ)
  let fm : X × Y → ℝ≥0∞ := (μ ⊗ₘ kernelMix a b κ₀ κ₁).rnDeriv (μ.prod ρ)
  have hf₀_meas : Measurable f₀ := Measure.measurable_rnDeriv _ _
  have hf₁_meas : Measurable f₁ := Measure.measurable_rnDeriv _ _
  have hfm_ae : fm =ᵐ[μ.prod ρ] fun p ↦ ENNReal.ofReal a * f₀ p + ENNReal.ofReal b * f₁ p := by
    have hwd : (μ.prod ρ).withDensity
        (fun p ↦ ENNReal.ofReal a * f₀ p + ENNReal.ofReal b * f₁ p) =
          μ ⊗ₘ kernelMix a b κ₀ κ₁ := by
      ext E hE
      rw [withDensity_apply _ hE, ← lintegral_indicator hE, hcomp_mix, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
      have hsp : ∀ p : X × Y,
          E.indicator (fun p' ↦ ENNReal.ofReal a * f₀ p' + ENNReal.ofReal b * f₁ p') p =
            ENNReal.ofReal a * E.indicator f₀ p + ENNReal.ofReal b * E.indicator f₁ p := fun p ↦ by
        by_cases hp : p ∈ E <;> simp [hp]
      simp_rw [hsp]
      rw [lintegral_add_left (f := fun p ↦ ENNReal.ofReal a * E.indicator f₀ p)
          (measurable_const.mul (hf₀_meas.indicator hE)),
        lintegral_const_mul _ (hf₀_meas.indicator hE),
        lintegral_const_mul _ (hf₁_meas.indicator hE),
        lintegral_indicator hE, lintegral_indicator hE,
        ← withDensity_apply _ hE, ← withDensity_apply _ hE,
        Measure.withDensity_rnDeriv_eq _ _ hac₀_ρ, Measure.withDensity_rnDeriv_eq _ _ hac₁_ρ]
    dsimp only [fm]; rw [← hwd]
    exact Measure.rnDeriv_withDensity (μ.prod ρ)
      ((measurable_const.mul hf₀_meas).add (measurable_const.mul hf₁_meas))
  have hfm_ae_y : ∀ᵐ y ∂ρ, ∀ᵐ x ∂μ,
      fm (x, y) = ENNReal.ofReal a * f₀ (x, y) + ENNReal.ofReal b * f₁ (x, y) := by
    have hswap : ∀ᵐ q : Y × X ∂(ρ.prod μ),
        fm q.swap = ENNReal.ofReal a * f₀ q.swap + ENNReal.ofReal b * f₁ q.swap := by
      rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_eq_fun ((Measure.measurable_rnDeriv _ _).comp measurable_swap)
          (((measurable_const.mul hf₀_meas).add
            (measurable_const.mul hf₁_meas)).comp measurable_swap))).2 (hfm_ae.mono fun _ h ↦ h)
    exact Measure.ae_ae_of_ae_prod hswap
  rw [← lintegral_const_mul _ (((hf₀_meas.pow_const α).lintegral_prod_left).pow_const α⁻¹),
    ← lintegral_const_mul _ (((hf₁_meas.pow_const α).lintegral_prod_left).pow_const α⁻¹),
    ← lintegral_add_left (f := fun y ↦ ENNReal.ofReal a * (∫⁻ x, f₀ (x, y) ^ α ∂μ) ^ α⁻¹)
      (measurable_const.mul (((hf₀_meas.pow_const α).lintegral_prod_left).pow_const α⁻¹))]
  refine lintegral_mono_ae (hfm_ae_y.mono fun y hy ↦ ?_)
  change ENNReal.ofReal a * (∫⁻ x, f₀ (x, y) ^ α ∂μ) ^ α⁻¹ +
      ENNReal.ofReal b * (∫⁻ x, f₁ (x, y) ^ α ∂μ) ^ α⁻¹ ≤ (∫⁻ x, fm (x, y) ^ α ∂μ) ^ α⁻¹
  have hfm_int : ∫⁻ x, fm (x, y) ^ α ∂μ =
      ∫⁻ x, (ENNReal.ofReal a * f₀ (x, y) + ENNReal.ofReal b * f₁ (x, y)) ^ α ∂μ :=
    lintegral_congr_ae (hy.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hfm_int]
  let νB : Measure Bool := Measure.dirac true + Measure.dirac false
  let F : X → Bool → ℝ≥0∞ := fun x bl ↦
    if bl then ENNReal.ofReal a * f₀ (x, y) else ENNReal.ofReal b * f₁ (x, y)
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      (measurable_const.mul (hf₀_meas.comp (measurable_fst.prodMk measurable_const)))
      (measurable_const.mul (hf₁_meas.comp (measurable_fst.prodMk measurable_const)))
  have hmink := lintegral_minkowski_neg (μ := μ) (ν := νB) hF_meas.aemeasurable hα
  rw [one_div] at hmink
  have hνB_sum : ∀ h : Bool → ℝ≥0∞, ∫⁻ bl, h bl ∂νB = h true + h false := fun h ↦ by
    simp [νB, lintegral_add_measure]
  simp_rw [hνB_sum] at hmink
  have hscale_pt : ∀ (c : ℝ) (hc : 0 < c) (u : ℝ≥0∞),
      (ENNReal.ofReal c * u) ^ α = ENNReal.ofReal (c ^ α) * u ^ α := fun c hc u ↦ by
    rcases eq_or_ne u ∞ with rfl | hutop
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', ENNReal.top_rpow_of_neg hα, mul_zero]
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hutop, ENNReal.ofReal_rpow_of_pos hc]
  have hscale : ∀ (c : ℝ) (hc : 0 < c) (g_x : X → ℝ≥0∞) (hgx : Measurable g_x),
      (∫⁻ x, (ENNReal.ofReal c * g_x x) ^ α ∂μ) ^ α⁻¹ =
        ENNReal.ofReal c * (∫⁻ x, g_x x ^ α ∂μ) ^ α⁻¹ := fun c hc g_x hgx ↦ by
    have hinv_neg : α⁻¹ < 0 := inv_lt_zero.2 hα
    simp_rw [hscale_pt c hc]; rw [lintegral_const_mul _ (hgx.pow_const α)]
    rcases eq_or_ne (∫⁻ x, g_x x ^ α ∂μ) ∞ with htop | hutop
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc α)).ne',
        ENNReal.top_rpow_of_neg hinv_neg, mul_zero]
    · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hutop,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc α),
        ← Real.rpow_mul hc.le, mul_inv_cancel₀ hα.ne, Real.rpow_one]
  simp only [F, ↓reduceIte, Bool.false_eq_true] at hmink
  rwa [hscale a ha_pos (fun x ↦ f₀ (x, y)) (hf₀_meas.comp (measurable_prodMk_right (y := y))),
    hscale b hb_pos (fun x ↦ f₁ (x, y)) (hf₁_meas.comp (measurable_prodMk_right (y := y)))] at hmink

/-- **Convexity of negative-order Sibson $\alpha$-mutual information $I_\alpha(\mu, \kappa)$ in the
transition kernel $\kappa$** (`Theorem 3, Property 6`, ,
`conference_041818.tex:284,321-322`): for any input probability measure $\mu$ on $X$, Markov
kernels $\kappa_0, \kappa_1 : X \to Y$ satisfying
$\mu \otimes \kappa_i \ll \mu \times (\kappa_i \circ \mu)$, weights $a, b \ge 0$ with $a + b = 1$,
and $\alpha < 0$,
$$I_\alpha(\mu, a \kappa_0 + b \kappa_1) \le
  a I_\alpha(\mu, \kappa_0) + b I_\alpha(\mu, \kappa_1).$$ -/
theorem negSibsonMutualInfo_kernelMix_le {α a b : ℝ} (hα : α < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hac₀ : μ ⊗ₘ κ₀ ≪ μ.prod (κ₀ ∘ₘ μ)) (hac₁ : μ ⊗ₘ κ₁ ≪ μ.prod (κ₁ ∘ₘ μ)) :
    negSibsonMutualInfo α μ (kernelMix a b κ₀ κ₁) ≤
      ENNReal.ofReal a * negSibsonMutualInfo α μ κ₀ +
        ENNReal.ofReal b * negSibsonMutualInfo α μ κ₁ := by
  let _ : IsMarkovKernel (kernelMix a b κ₀ κ₁) := isMarkovKernel_kernelMix ha hb hab κ₀ κ₁
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; have hmix : kernelMix 0 1 κ₀ κ₁ = κ₁ := by ext x s hs; simp
    simp [hmix]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; have hmix : kernelMix 1 0 κ₀ κ₁ = κ₀ := by ext x s hs; simp
    simp [hmix]
  have hc_pos : 0 < α / (α - 1) := div_pos_of_neg_of_neg hα (by linarith)
  have hc2_neg : -((α - 1) / α) < 0 := neg_lt_zero.2 (div_pos_of_neg_of_neg (by linarith) hα)
  have hexp_le_one : ∀ u : ℝ≥0∞, EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (u : EReal)) ≤ 1 := by
    intro u; rw [← EReal.exp_zero]; refine EReal.exp_monotone ?_; rw [← EReal.coe_neg]
    simpa using ereal_coe_mul_le_of_nonpos hc2_neg.le (EReal.coe_ennreal_nonneg u)
  have hinv_exp : ∀ u : ℝ≥0∞,
      u = ((-(α / (α - 1) : ℝ) : EReal) *
        ENNReal.log (EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (u : EReal)))).toENNReal := by
    intro u; rw [EReal.log_exp]
    have hneg1 : -(((α - 1) / α : ℝ) : EReal) = ((-((α - 1) / α) : ℝ) : EReal) :=
      (EReal.coe_neg _).symm
    have hneg2 : -((α / (α - 1) : ℝ) : EReal) = ((-(α / (α - 1)) : ℝ) : EReal) :=
      (EReal.coe_neg _).symm
    rw [hneg1, hneg2]
    rcases eq_or_ne u ∞ with rfl | hutop
    · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_neg hc2_neg,
        EReal.coe_mul_bot_of_neg (neg_lt_zero.2 hc_pos), EReal.toENNReal_top]
    · rw [← ENNReal.ofReal_toReal hutop, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_mul]
      have hcancel : -(α / (α - 1)) * (-((α - 1) / α) * u.toReal) = u.toReal := by
        have : α - 1 ≠ 0 := by linarith
        field_simp [hα.ne, this]
      rw [hcancel, EReal.real_coe_toENNReal]
  let Z₀ := EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₀ : EReal))
  let Z₁ := EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₁ : EReal))
  let Zm := EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
    (negSibsonMutualInfo α μ (kernelMix a b κ₀ κ₁) : EReal))
  have hconc := le_exp_negSibsonMutualInfo_kernelMix hα ha hb hab μ κ₀ κ₁ hac₀ hac₁
  have hZ₀_le : Z₀ ≤ 1 := hexp_le_one _
  have hZ₁_le : Z₁ ≤ 1 := hexp_le_one _
  have hZm_le : Zm ≤ 1 := hexp_le_one _
  rcases eq_or_ne Z₀ 0 with hZ₀_0 | hZ₀_0
  · have htop₀ : negSibsonMutualInfo α μ κ₀ = ∞ := by
      rw [hinv_exp (negSibsonMutualInfo α μ κ₀), show EReal.exp _ = Z₀ from rfl, hZ₀_0,
        ENNReal.log_zero, ← EReal.coe_neg, EReal.coe_mul_bot_of_neg (neg_lt_zero.2 hc_pos),
        EReal.toENNReal_top]
    rw [htop₀, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha_pos).ne', top_add]; exact le_top
  rcases eq_or_ne Z₁ 0 with hZ₁_0 | hZ₁_0
  · have htop₁ : negSibsonMutualInfo α μ κ₁ = ∞ := by
      rw [hinv_exp (negSibsonMutualInfo α μ κ₁), show EReal.exp _ = Z₁ from rfl, hZ₁_0,
        ENNReal.log_zero, ← EReal.coe_neg, EReal.coe_mul_bot_of_neg (neg_lt_zero.2 hc_pos),
        EReal.toENNReal_top]
    rw [htop₁, ENNReal.mul_top (ENNReal.ofReal_pos.2 hb_pos).ne', add_top]; exact le_top
  have hZ₀_top : Z₀ ≠ ∞ := (hZ₀_le.trans_lt ENNReal.one_lt_top).ne
  have hZ₁_top : Z₁ ≠ ∞ := (hZ₁_le.trans_lt ENNReal.one_lt_top).ne
  have hZm_top : Zm ≠ ∞ := (hZm_le.trans_lt ENNReal.one_lt_top).ne
  have hZ₀_pos : 0 < Z₀.toReal := ENNReal.toReal_pos hZ₀_0 hZ₀_top
  have hZ₁_pos : 0 < Z₁.toReal := ENNReal.toReal_pos hZ₁_0 hZ₁_top
  have hcomb_pos : 0 < a * Z₀.toReal + b * Z₁.toReal := by positivity
  have hZm_ge_real : a * Z₀.toReal + b * Z₁.toReal ≤ Zm.toReal := by
    have h1 : ENNReal.ofReal (a * Z₀.toReal + b * Z₁.toReal) =
        ENNReal.ofReal a * Z₀ + ENNReal.ofReal b * Z₁ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal hZ₀_top, ENNReal.ofReal_toReal hZ₁_top]
    have hmono := ENNReal.toReal_mono hZm_top (h1 ▸ hconc)
    rwa [ENNReal.toReal_ofReal hcomb_pos.le] at hmono
  have hZm_pos : 0 < Zm.toReal := hcomb_pos.trans_le hZm_ge_real
  have hlog_tot : a * Real.log Z₀.toReal + b * Real.log Z₁.toReal ≤ Real.log Zm.toReal :=
    (strictConcaveOn_log_Ioi.concaveOn.2 hZ₀_pos hZ₁_pos ha hb hab).trans
      (Real.log_le_log hcomb_pos hZm_ge_real)
  have hreal_ineq : -(α / (α - 1)) * Real.log Zm.toReal ≤
      a * (-(α / (α - 1)) * Real.log Z₀.toReal) +
        b * (-(α / (α - 1)) * Real.log Z₁.toReal) := by
    have := mul_le_mul_of_nonpos_left hlog_tot (neg_nonpos.2 hc_pos.le); linarith
  have hto_ofReal : ∀ (u : ℝ≥0∞) (Z : ℝ≥0∞),
      Z = EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (u : EReal)) →
      0 < Z.toReal → Z ≠ ∞ → u = ENNReal.ofReal (-(α / (α - 1)) * Real.log Z.toReal) := by
    intro u Z hZ hZpos hZtop
    rw [hinv_exp u, ← hZ, ← ENNReal.ofReal_toReal hZtop, ENNReal.log_ofReal_of_pos hZpos,
      ← EReal.coe_neg, ← EReal.coe_mul, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal hZpos.le]
  rw [hto_ofReal _ Zm rfl hZm_pos hZm_top, hto_ofReal _ Z₀ rfl hZ₀_pos hZ₀_top,
    hto_ofReal _ Z₁ rfl hZ₁_pos hZ₁_top]
  have hnn₀ : 0 ≤ -(α / (α - 1)) * Real.log Z₀.toReal :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hc_pos.le)
      (Real.log_nonpos hZ₀_pos.le (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ₀_le))
  have hnn₁ : 0 ≤ -(α / (α - 1)) * Real.log Z₁.toReal :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hc_pos.le)
      (Real.log_nonpos hZ₁_pos.le (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ₁_le))
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha hnn₀) (mul_nonneg hb hnn₁)]
  exact ENNReal.ofReal_le_ofReal hreal_ineq

private lemma compProd_ac_prod_comp_of_countable [Countable Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
  rw [Measure.prod_apply_symm hE, lintegral_countable', tsum_eq_zero_iff] at h0
  rw [Measure.compProd_apply hE]
  have hsum_y : ∀ x : X, κ x (Prod.mk x ⁻¹' E) =
      ∑' y : Y, ((fun x' : X ↦ (x', y)) ⁻¹' E).indicator (fun x' ↦ κ x' {y}) x := fun x ↦ by
    rw [← Measure.tsum_indicator_apply_singleton (κ x) _ (measurable_prodMk_left hE)]
    exact tsum_congr fun y ↦ by by_cases hxy : (x, y) ∈ E <;> simp [hxy]
  simp_rw [hsum_y]
  rw [lintegral_tsum fun y ↦
    ((κ.measurable_coe (.singleton y)).indicator (measurable_prodMk_right hE)).aemeasurable]
  refine tsum_eq_zero_iff.2 fun y ↦ ?_
  rcases mul_eq_zero.1 (h0 y) with hμ0 | hκ0
  · rw [lintegral_indicator (measurable_prodMk_right hE), setLIntegral_measure_zero _ _ hμ0]
  · rw [Measure.bind_apply (.singleton y) κ.aemeasurable] at hκ0
    exact nonpos_iff_eq_zero.1 ((lintegral_mono fun x ↦ indicator_le_self _ _ x).trans hκ0.le)

/-- **Discrete-output concavity of $\exp(-\frac{\alpha - 1}{\alpha} I_\alpha(\mu, \kappa))$**
(unconditional when `[Countable Y] [MeasurableSingletonClass Y]`, matching Section III's discrete
setting). -/
theorem le_exp_negSibsonMutualInfo_kernelMix_of_countable [Countable Y]
    [MeasurableSingletonClass Y] {α a b : ℝ} (hα : α < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ENNReal.ofReal a *
        EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₀ : EReal)) +
      ENNReal.ofReal b *
        EReal.exp (-(((α - 1) / α : ℝ) : EReal) * (negSibsonMutualInfo α μ κ₁ : EReal)) ≤
      EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
        (negSibsonMutualInfo α μ (kernelMix a b κ₀ κ₁) : EReal)) :=
  le_exp_negSibsonMutualInfo_kernelMix hα ha hb hab μ κ₀ κ₁
    (compProd_ac_prod_comp_of_countable μ κ₀) (compProd_ac_prod_comp_of_countable μ κ₁)

/-- **Discrete-output convexity of $I_\alpha(\mu, \kappa)$ in $\kappa$** (unconditional when
`[Countable Y] [MeasurableSingletonClass Y]`). -/
theorem negSibsonMutualInfo_kernelMix_le_of_countable [Countable Y]
    [MeasurableSingletonClass Y] {α a b : ℝ} (hα : α < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    negSibsonMutualInfo α μ (kernelMix a b κ₀ κ₁) ≤
      ENNReal.ofReal a * negSibsonMutualInfo α μ κ₀ +
        ENNReal.ofReal b * negSibsonMutualInfo α μ κ₁ :=
  negSibsonMutualInfo_kernelMix_le hα ha hb hab μ κ₀ κ₁
    (compProd_ac_prod_comp_of_countable μ κ₀) (compProd_ac_prod_comp_of_countable μ κ₁)

end Property6

end Papers.arxiv_2202_03951
