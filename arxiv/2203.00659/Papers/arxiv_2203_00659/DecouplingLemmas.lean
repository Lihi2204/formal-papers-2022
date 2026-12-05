module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Generalized Hanson-Wright
   Inequality for Random Tensors", arXiv:2203.00659, https://arxiv.org/abs/2203.00659. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00659.TensorNorms
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Decoupling Preparation Lemmas and Bonami Hypercontractivity for Random Tensors

This module formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the Section 4.1 preparation lemmas of *Generalized Hanson-Wright Inequality for Random Tensors*
(`arXiv:2203.00659v2`, `Gen_HW_E_Prod_v2.tex`), together with Bonami's `(4, 2)` hypercontractivity
inequality for finite Rademacher polynomial chaoses.

## Main declarations

* Lemma `\ref{lma:lemma1}` (`Section41Lemma1`): `prob_kyFanNorm_ge_le_three_mul_add`,
  `prob_kyFanNorm_gt_le_three_mul_add`, `prob_kyFanNorm_ge_le_three_mul_add_of_zeroMean`.
* Lemma `\ref{lma:prop1}` (`Section41Prop1`): `prob_nonneg_ge_quarter_sq_abs_div_sq`,
  `prob_kyFanNorm_add_ge_of_functional`, `prob_kyFanNorm_add_ge_sInf`.
* Bonami `(4, 2)` hypercontractivity (`BonamiHypercontractivity`):
  `bonami_rademacherChaos_l4_le`.
* Lemma `\ref{lma:lemma2}` (`Section41Lemma2`): `rademacherChaos_kyFanNorm_add_ge`,
  `rademacherChaos_kyFanNorm_add_gt_of_lt`.

## Source correspondence

`Gen_HW_E_Prod_v2.tex` (`arXiv:2203.00659v2`):
* Lemma `\ref{lma:lemma1}` (lines 625–654): `prob_kyFanNorm_ge_le_three_mul_add`,
  `prob_kyFanNorm_gt_le_three_mul_add`, `prob_kyFanNorm_ge_le_three_mul_add_of_zeroMean`.
* Lemma `\ref{lma:prop1}` (lines 658–680): `prob_nonneg_ge_quarter_sq_abs_div_sq`,
  `prob_kyFanNorm_add_ge_of_functional`, `prob_kyFanNorm_add_ge_sInf`.
* Lemma `\ref{lma:lemma2}` (lines 683–700): `bonami_rademacherChaos_l4_le`,
  `rademacherChaos_kyFanNorm_add_ge`, `rademacherChaos_kyFanNorm_add_gt_of_lt` (giving the
  explicit universal constant `1 / (4 * 9 ^ m)` independent of `B`, `A`, `n`, and `k`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_00659

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Section41Lemma1

private lemma prod_triple_map_pair {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY_indep : IndepFun X Y P) (hXY_ident : IdentDistrib X Y P P)
    {π : Ω × Ω × Ω → Ω × Ω} (hπ_meas : Measurable π)
    (hπ_map : (P.prod (P.prod P)).map π = P.prod P) :
    (P.prod (P.prod P)).map (fun ω ↦ (X (π ω).1, X (π ω).2)) =
      P.map (fun ω ↦ (X ω, Y ω)) := by
  have hcomp : (fun ω ↦ (X (π ω).1, X (π ω).2)) = Prod.map X X ∘ π := rfl
  rw [hcomp, ← Measure.map_map (hX.prodMap hX) hπ_meas, hπ_map,
    ← Measure.map_prod_map _ _ hX hX,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY_indep,
    hXY_ident.map_eq]

private lemma measurable_add_einsteinTensor {M : ℕ} {I : Fin M → ℕ} :
    Measurable (fun p : EinsteinTensor I I ℂ × EinsteinTensor I I ℂ ↦ p.1 + p.2) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.add_apply]
  exact measurable_fst.eval_matrix.add measurable_snd.eval_matrix

private lemma kyFanNorm_double_le_triple_sum {M : ℕ} {I : Fin M → ℕ} (k : ℕ)
    (A B C : EinsteinTensor I I ℂ) :
    2 * kyFanNorm k A ≤
      kyFanNorm k (A + B) + kyFanNorm k (A + C) + kyFanNorm k (B + C) := by
  have hid : (2 : ℝ) • A = (A + B) + (A + C) - (B + C) := by
    ext i j; simp [Complex.real_smul]; ring
  calc 2 * kyFanNorm k A = |2| * kyFanNorm k A := by norm_num
    _ = kyFanNorm k ((2 : ℝ) • A) := (kyFanNorm_real_smul k 2 A).symm
    _ = kyFanNorm k ((A + B) + (A + C) - (B + C)) := by rw [hid]
    _ ≤ kyFanNorm k ((A + B) + (A + C)) + kyFanNorm k (B + C) :=
        kyFanNorm_sub_le k ((A + B) + (A + C)) (B + C)
    _ ≤ kyFanNorm k (A + B) + kyFanNorm k (A + C) + kyFanNorm k (B + C) :=
        add_le_add (kyFanNorm_add_le k (A + B) (A + C)) le_rfl

private lemma prob_kyFanNorm_event_le_three_mul_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ}
    {X Y : Ω → EinsteinTensor I I ℂ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hXY_indep : IndepFun X Y P) (hXY_ident : IdentDistrib X Y P P)
    {T : Set (EinsteinTensor I I ℂ)} (hT : MeasurableSet T)
    {S : Set (EinsteinTensor I I ℂ × EinsteinTensor I I ℂ)} (hS : MeasurableSet S)
    (hcover : ∀ A B C : EinsteinTensor I I ℂ,
      A ∈ T → (A, B) ∈ S ∨ (A, C) ∈ S ∨ (B, C) ∈ S) :
    (P (X ⁻¹' T)).toReal ≤ 3 * (P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S)).toReal := by
  let Q : Measure (Ω × Ω × Ω) := P.prod (P.prod P)
  let X₁ : Ω × Ω × Ω → EinsteinTensor I I ℂ := fun ω ↦ X ω.1
  let π₁₂ : Ω × Ω × Ω → Ω × Ω := fun ω ↦ (ω.1, ω.2.1)
  let π₁₃ : Ω × Ω × Ω → Ω × Ω := fun ω ↦ (ω.1, ω.2.2)
  let π₂₃ : Ω × Ω × Ω → Ω × Ω := fun ω ↦ (ω.2.1, ω.2.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk measurable_snd.fst
  have hπ₁₃ : Measurable π₁₃ := measurable_fst.prodMk measurable_snd.snd
  have hπ₂₃ : Measurable π₂₃ := measurable_snd
  have hmap₁₂ : Q.map π₁₂ = P.prod P := by
    have hcomp : π₁₂ = Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap₁₃ : Q.map π₁₃ = P.prod P := by
    have hcomp : π₁₃ = Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hmap₂₃ : Q.map π₂₃ = P.prod P := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hQ₁ : Q (X₁ ⁻¹' T) = P (X ⁻¹' T) := by
    change Q ((X ∘ Prod.fst) ⁻¹' T) = P (X ⁻¹' T)
    rw [← Measure.map_apply (hX_meas.comp measurable_fst) hT,
      ← Measure.map_map hX_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_apply hX_meas hT]
  have hpair (π : Ω × Ω × Ω → Ω × Ω) (hπ : Measurable π) (hm : Q.map π = P.prod P) :
      Q ((fun ω ↦ (X (π ω).1, X (π ω).2)) ⁻¹' S) = P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) := by
    let g : Ω × Ω × Ω → EinsteinTensor I I ℂ × EinsteinTensor I I ℂ :=
      fun ω ↦ (X (π ω).1, X (π ω).2)
    change Q (g ⁻¹' S) = _
    have hg : Measurable g :=
      ((hX_meas.comp measurable_fst).prodMk (hX_meas.comp measurable_snd)).comp hπ
    rw [← Measure.map_apply hg hS,
      prod_triple_map_pair P hX_meas hY_meas hXY_indep hXY_ident hπ hm,
      Measure.map_apply (hX_meas.prodMk hY_meas) hS]
  have hsub : X₁ ⁻¹' T ⊆
      (fun ω ↦ (X (π₁₂ ω).1, X (π₁₂ ω).2)) ⁻¹' S ∪
        ((fun ω ↦ (X (π₁₃ ω).1, X (π₁₃ ω).2)) ⁻¹' S ∪
          (fun ω ↦ (X (π₂₃ ω).1, X (π₂₃ ω).2)) ⁻¹' S) := fun ω hω ↦ by
    simpa [X₁, π₁₂, π₁₃, π₂₃, Set.mem_union] using hcover (X ω.1) (X ω.2.1) (X ω.2.2) hω
  have hle : Q (X₁ ⁻¹' T) ≤
      Q ((fun ω ↦ (X (π₁₂ ω).1, X (π₁₂ ω).2)) ⁻¹' S) +
        Q ((fun ω ↦ (X (π₁₃ ω).1, X (π₁₃ ω).2)) ⁻¹' S) +
        Q ((fun ω ↦ (X (π₂₃ ω).1, X (π₂₃ ω).2)) ⁻¹' S) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add le_rfl (measure_union_le _ _)).trans_eq (add_assoc _ _ _).symm))
  rw [hQ₁, hpair π₁₂ hπ₁₂ hmap₁₂, hpair π₁₃ hπ₁₃ hmap₁₃, hpair π₂₃ hπ₂₃ hmap₂₃] at hle
  have hfin : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) ≠ ⊤ := measure_ne_top P _
  have hreal := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hfin,
    ENNReal.toReal_add hfin hfin] at hreal
  linarith

/-- Lemma `\ref{lma:lemma1}` (non-strict tail version, without unnecessary mean-zero or
Hermiticity assumptions): for independent identically distributed measurable random tensors
`X, Y`, `P(‖X‖_{(k)} ≥ θ) ≤ 3 * P(‖X + Y‖_{(k)} ≥ 2θ/3)`. -/
theorem prob_kyFanNorm_ge_le_three_mul_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ}
    (k : ℕ) {X Y : Ω → EinsteinTensor I I ℂ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hXY_indep : IndepFun X Y P) (hXY_ident : IdentDistrib X Y P P)
    {θ : ℝ} (_hθ : 0 < θ) :
    (P {ω | θ ≤ kyFanNorm k (X ω)}).toReal ≤
      3 * (P {ω | (2 * θ / 3) ≤ kyFanNorm k (X ω + Y ω)}).toReal := by
  refine prob_kyFanNorm_event_le_three_mul_add hX_meas hY_meas hXY_indep hXY_ident
    (measurableSet_le measurable_const (measurable_kyFanNorm k))
    (measurableSet_le measurable_const
      ((measurable_kyFanNorm k).comp measurable_add_einsteinTensor))
    fun A B C hA ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def] at hA ⊢
  have htri := kyFanNorm_double_le_triple_sum k A B C
  by_contra! hlt; linarith

/-- Strict tail variant of Lemma `\ref{lma:lemma1}` for `thm:decoupling`:
`P(‖X‖_{(k)} > θ) ≤ 3 * P(‖X + Y‖_{(k)} > 2θ/3)`. -/
theorem prob_kyFanNorm_gt_le_three_mul_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ}
    (k : ℕ) {X Y : Ω → EinsteinTensor I I ℂ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hXY_indep : IndepFun X Y P) (hXY_ident : IdentDistrib X Y P P)
    {θ : ℝ} (_hθ : 0 < θ) :
    (P {ω | θ < kyFanNorm k (X ω)}).toReal ≤
      3 * (P {ω | (2 * θ / 3) < kyFanNorm k (X ω + Y ω)}).toReal := by
  refine prob_kyFanNorm_event_le_three_mul_add hX_meas hY_meas hXY_indep hXY_ident
    (measurableSet_lt measurable_const (measurable_kyFanNorm k))
    (measurableSet_lt measurable_const
      ((measurable_kyFanNorm k).comp measurable_add_einsteinTensor))
    fun A B C hA ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def] at hA ⊢
  have htri := kyFanNorm_double_le_triple_sum k A B C
  by_contra! hle; linarith

section ZeroMean

open scoped Matrix.Norms.L2Operator

/-- Lemma `\ref{lma:lemma1}` (`Gen_HW_E_Prod_v2.tex`, lines 625–636): exact paper statement for
independent identically distributed zero-mean random Hermitian tensors `X, Y`. -/
theorem prob_kyFanNorm_ge_le_three_mul_add_of_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ}
    (k : ℕ) {X Y : Ω → EinsteinTensor I I ℂ}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (_hX_herm : ∀ ω, (X ω).IsHermitian) (_hY_herm : ∀ ω, (Y ω).IsHermitian)
    (_hX_mean : ∫ ω, X ω ∂P = 0) (_hY_mean : ∫ ω, Y ω ∂P = 0)
    (hXY_indep : IndepFun X Y P) (hXY_ident : IdentDistrib X Y P P)
    {θ : ℝ} (hθ : 0 < θ) :
    (P {ω | θ ≤ kyFanNorm k (X ω)}).toReal ≤
      3 * (P {ω | (2 * θ / 3) ≤ kyFanNorm k (X ω + Y ω)}).toReal :=
  prob_kyFanNorm_ge_le_three_mul_add k hX_meas hY_meas hXY_indep hXY_ident hθ

end ZeroMean

end Section41Lemma1

section Section41Prop1

/-- Scalar mean-zero lower bound used in Lemma `\ref{lma:prop1}`:
`(E[|Z|])^2 ≤ 4 * E[Z^2] * P(Z ≥ 0)` for `Z ∈ L²(P)` with `E[Z] = 0`. -/
theorem prob_nonneg_ge_quarter_sq_abs_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hZ_mean : ∫ ω, Z ω ∂P = 0) :
    (∫ ω, |Z ω| ∂P) ^ 2 ≤ 4 * (∫ ω, Z ω ^ 2 ∂P) * (P {ω | 0 ≤ Z ω}).toReal := by
  let Z' : Ω → ℝ := hZ.aestronglyMeasurable.aemeasurable.mk Z
  have hZZ' : Z =ᵐ[P] Z' := hZ.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hZ'_meas : Measurable Z' := hZ.aestronglyMeasurable.aemeasurable.measurable_mk
  have hZ'_mem : MemLp Z' 2 P := hZ.ae_eq hZZ'
  have hZ'_mean : ∫ ω, Z' ω ∂P = 0 := (integral_congr_ae hZZ'.symm).trans hZ_mean
  let g : Ω → ℝ := {ω | 0 ≤ Z' ω}.indicator (fun _ ↦ 1)
  have hg_meas : Measurable g :=
    measurable_const.indicator (measurableSet_le measurable_const hZ'_meas)
  have hg_mem : MemLp g 2 P :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [g, Set.indicator, Set.mem_ofPred_eq, Real.norm_eq_abs]
        split_ifs <;> norm_num)
  have habs_mem : MemLp (fun ω ↦ |Z' ω|) 2 P := hZ'_mem.abs
  let posPart : Ω → ℝ := fun ω ↦ max (Z' ω) 0
  let negPart : Ω → ℝ := fun ω ↦ max (-Z' ω) 0
  have hpos_int : Integrable posPart P :=
    (habs_mem.integrable one_le_two).mono' (hZ'_meas.max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [posPart]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (Z' ω) 0)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hneg_int : Integrable negPart P :=
    (habs_mem.integrable one_le_two).mono' (hZ'_meas.neg.max measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [negPart]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-Z' ω) 0)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hsub : (fun ω ↦ posPart ω - negPart ω) = Z' := funext fun ω ↦ by
    rcases le_total 0 (Z' ω) with h | h <;> simp [posPart, negPart, h]
  have hadd : (fun ω ↦ posPart ω + negPart ω) = fun ω ↦ |Z' ω| := funext fun ω ↦ by
    rcases le_total 0 (Z' ω) with h | h <;>
      simp [posPart, negPart, h, abs_of_nonneg, abs_of_nonpos]
  have hpos_eq_neg : ∫ ω, posPart ω ∂P = ∫ ω, negPart ω ∂P := by
    have h0 : ∫ ω, posPart ω ∂P - ∫ ω, negPart ω ∂P = 0 := by
      rw [← integral_sub hpos_int hneg_int, hsub, hZ'_mean]
    linarith
  have habs_eq_two_pos : ∫ ω, |Z' ω| ∂P = 2 * ∫ ω, posPart ω ∂P := by
    rw [← hadd, integral_add hpos_int hneg_int, hpos_eq_neg, two_mul]
  have hmul_eq_pos : (fun ω ↦ |Z' ω| * g ω) = posPart := funext fun ω ↦ by
    dsimp only [g, posPart, Set.indicator, Set.mem_ofPred_eq]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h, max_eq_left h]
    · rw [mul_zero, max_eq_right (not_le.mp h).le]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq habs_mem hg_mem
  rw [hmul_eq_pos] at hcs
  have hg_sq : (fun ω ↦ g ω ^ 2) = g := funext fun ω ↦ by
    dsimp only [g, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> norm_num
  have hg_int : ∫ ω, g ω ∂P = (P {ω | 0 ≤ Z' ω}).toReal := by
    dsimp only [g]
    rw [integral_indicator (measurableSet_le measurable_const hZ'_meas)]
    simp [measureReal_def]
  have hset_eq : P {ω | 0 ≤ Z' ω} = P {ω | 0 ≤ Z ω} := by
    refine measure_congr ?_
    filter_upwards [hZZ'] with ω hω
    rw [hω]
  have habs_eq : ∫ ω, |Z' ω| ∂P = ∫ ω, |Z ω| ∂P :=
    integral_congr_ae (hZZ'.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hsq_eq : ∫ ω, |Z' ω| ^ 2 ∂P = ∫ ω, Z ω ^ 2 ∂P :=
    integral_congr_ae (hZZ'.symm.mono fun ω hω ↦ by dsimp only; rw [sq_abs, hω])
  rw [hg_sq, hg_int, hset_eq, hsq_eq] at hcs
  rw [← habs_eq, habs_eq_two_pos]
  linarith

private structure KyFanWrap {M : ℕ} (I : Fin M → ℕ) (k : ℕ) where
  val : EinsteinTensor I I ℂ

private lemma exists_kyFan_dual_functional {M : ℕ} {I : Fin M → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {A : EinsteinTensor I I ℂ} (hA : 0 < kyFanNorm k A) :
    ∃ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
      f A = kyFanNorm k A ∧ ∀ B, |f B| ≤ kyFanNorm k B := by
  let _instAdd : AddCommGroup (KyFanWrap I k) :=
    { add := fun x y ↦ ⟨x.val + y.val⟩
      add_assoc := fun x y z ↦ congrArg KyFanWrap.mk (add_assoc x.val y.val z.val)
      zero := ⟨0⟩
      zero_add := fun x ↦ congrArg KyFanWrap.mk (zero_add x.val)
      add_zero := fun x ↦ congrArg KyFanWrap.mk (add_zero x.val)
      nsmul := fun n x ↦ ⟨n • x.val⟩
      nsmul_zero := fun x ↦ congrArg KyFanWrap.mk (zero_smul ℕ x.val)
      nsmul_succ := fun n x ↦ congrArg KyFanWrap.mk (AddMonoid.nsmul_succ n x.val)
      neg := fun x ↦ ⟨-x.val⟩
      zsmul := fun n x ↦ ⟨n • x.val⟩
      zsmul_zero' := fun x ↦ congrArg KyFanWrap.mk (zero_smul ℤ x.val)
      zsmul_succ' := fun n x ↦ congrArg KyFanWrap.mk (SubNegMonoid.zsmul_succ' n x.val)
      zsmul_neg' := fun n x ↦ congrArg KyFanWrap.mk (SubNegMonoid.zsmul_neg' n x.val)
      neg_add_cancel := fun x ↦ congrArg KyFanWrap.mk (neg_add_cancel x.val)
      add_comm := fun x y ↦ congrArg KyFanWrap.mk (add_comm x.val y.val) }
  let _instMod : Module ℝ (KyFanWrap I k) :=
    { smul := fun r x ↦ ⟨r • x.val⟩
      one_smul := fun x ↦ congrArg KyFanWrap.mk (one_smul ℝ x.val)
      mul_smul := fun r s x ↦ congrArg KyFanWrap.mk (mul_smul r s x.val)
      smul_zero := fun r ↦ congrArg KyFanWrap.mk (smul_zero r)
      smul_add := fun r x y ↦ congrArg KyFanWrap.mk (smul_add r x.val y.val)
      add_smul := fun r s x ↦ congrArg KyFanWrap.mk (add_smul r s x.val)
      zero_smul := fun x ↦ congrArg KyFanWrap.mk (zero_smul ℝ x.val) }
  let _instNorm : Norm (KyFanWrap I k) := ⟨fun x ↦ kyFanNorm k x.val⟩
  have hcore : NormedSpace.Core ℝ (KyFanWrap I k) :=
    { norm_nonneg := fun x ↦ kyFanNorm_nonneg k x.val
      norm_smul := fun r x ↦ by
        change kyFanNorm k (r • x.val) = ‖r‖ * kyFanNorm k x.val
        rw [kyFanNorm_real_smul, Real.norm_eq_abs]
      norm_triangle := fun x y ↦ kyFanNorm_add_le k x.val y.val
      norm_eq_zero_iff := fun x ↦ by
        change kyFanNorm k x.val = 0 ↔ x = ⟨0⟩
        rw [kyFanNorm_eq_zero_iff hk]
        exact ⟨fun h ↦ by cases x; simp_all, fun h ↦ by subst h; rfl⟩ }
  let _instNACG : NormedAddCommGroup (KyFanWrap I k) := NormedAddCommGroup.ofCore hcore
  let _instNS : NormedSpace ℝ (KyFanWrap I k) := NormedSpace.ofCore hcore
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (⟨A⟩ : KyFanWrap I k) (ne_of_gt hA)
  let e : EinsteinTensor I I ℂ →ₗ[ℝ] KyFanWrap I k :=
    { toFun := fun B ↦ ⟨B⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨g.toLinearMap.comp e, hg_val, fun B ↦ ?_⟩
  calc |g.toLinearMap (e B)| = ‖g ⟨B⟩‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖g‖ * ‖(⟨B⟩ : KyFanWrap I k)‖ := g.le_opNorm ⟨B⟩
    _ = kyFanNorm k B := by rw [hg_norm, one_mul]; rfl

section Prop1L2Op

open scoped Matrix.Norms.L2Operator

private lemma prob_kyFanNorm_add_ge_of_functional_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {A : EinsteinTensor I I ℂ} (hA_pos : 0 < kyFanNorm k A)
    {X : Ω → EinsteinTensor I I ℂ} (hX_mem : MemLp X 2 P) (hX_mean : ∫ ω, X ω ∂P = 0)
    {c : ℝ} (hc_le : c ≤ 1)
    (hc : ∀ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
      0 < ∫ ω, f (X ω) ^ 2 ∂P →
      c ≤ (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P) :
    c / 4 ≤ (P {ω | kyFanNorm k A ≤ kyFanNorm k (A + X ω)}).toReal := by
  obtain ⟨f, hfA, hf_bound⟩ := exists_kyFan_dual_functional hk hA_pos
  let fCLM : EinsteinTensor I I ℂ →L[ℝ] ℝ :=
    { toLinearMap := f, cont := LinearMap.continuous_of_finiteDimensional f }
  have hf_mem : MemLp (fun ω ↦ f (X ω)) 2 P := fCLM.comp_memLp' hX_mem
  have hf_mean : ∫ ω, f (X ω) ∂P = 0 := by
    have hcomp : ∫ ω, fCLM (X ω) ∂P = fCLM (∫ ω, X ω ∂P) :=
      fCLM.integral_comp_comm (hX_mem.integrable one_le_two)
    simpa [fCLM, hX_mean] using hcomp
  have hsub : {ω | 0 ≤ f (X ω)} ⊆ {ω | kyFanNorm k A ≤ kyFanNorm k (A + X ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc kyFanNorm k A = f A := hfA.symm
      _ ≤ f A + f (X ω) := le_add_of_nonneg_right hω
      _ = f (A + X ω) := (map_add f A (X ω)).symm
      _ ≤ |f (A + X ω)| := le_abs_self _
      _ ≤ kyFanNorm k (A + X ω) := hf_bound (A + X ω)
  have hprob_mono : (P {ω | 0 ≤ f (X ω)}).toReal ≤
      (P {ω | kyFanNorm k A ≤ kyFanNorm k (A + X ω)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hsq_nonneg : 0 ≤ ∫ ω, f (X ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hsq_nonneg.lt_or_eq with hsq_pos | hsq_zero
  · have hbound := prob_nonneg_ge_quarter_sq_abs_div_sq hf_mem hf_mean
    have h1 : c * ∫ ω, f (X ω) ^ 2 ∂P ≤ (∫ ω, |f (X ω)| ∂P) ^ 2 :=
      (le_div_iff₀ hsq_pos).mp (hc f hsq_pos)
    have hquarter : c / 4 ≤ (P {ω | 0 ≤ f (X ω)}).toReal := by nlinarith [h1.trans hbound]
    exact hquarter.trans hprob_mono
  · have hae_zero : (fun ω ↦ f (X ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hf_mem.integrable_sq).mp hsq_zero.symm
    have hcompl : P {ω | 0 ≤ f (X ω)}ᶜ = 0 := ae_iff.mp <|
      hae_zero.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
    have hle_one : P {ω | 0 ≤ f (X ω)} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hge_one : 1 ≤ P {ω | 0 ≤ f (X ω)} :=
      measure_univ.symm.trans_le <|
        (measure_mono (Set.union_compl_self {ω | 0 ≤ f (X ω)}).ge).trans <|
          (measure_union_le _ _).trans_eq (by rw [hcompl, add_zero])
    have hprob_one : (P {ω | 0 ≤ f (X ω)}).toReal = 1 := by
      rw [le_antisymm hle_one hge_one, ENNReal.toReal_one]
    linarith

/-- Hahn–Banach norming-functional step for Lemma `\ref{lma:prop1}`:
for `1 ≤ k`, `0 < ‖A‖_{(k)}`, `X ∈ L²(P)` Hermitian with `E[X] = 0`, if `c ≤ 1` bounds
`(E[|f(X)|])^2 / E[f(X)^2]` over all nondegenerate `ℝ`-linear functionals `f`, then
`c / 4 ≤ P(‖A + X‖_{(k)} ≥ ‖A‖_{(k)})`. -/
theorem prob_kyFanNorm_add_ge_of_functional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {A : EinsteinTensor I I ℂ} (hA_pos : 0 < kyFanNorm k A)
    {X : Ω → EinsteinTensor I I ℂ} (hX_mem : MemLp X 2 P)
    (_hX_herm : ∀ ω, (X ω).IsHermitian) (hX_mean : ∫ ω, X ω ∂P = 0)
    {c : ℝ} (hc_le : c ≤ 1)
    (hc : ∀ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
      0 < ∫ ω, f (X ω) ^ 2 ∂P →
      c ≤ (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P) :
    c / 4 ≤ (P {ω | kyFanNorm k A ≤ kyFanNorm k (A + X ω)}).toReal :=
  prob_kyFanNorm_add_ge_of_functional_aux hk hA_pos hX_mem hX_mean hc_le hc

/-- Lemma `\ref{lma:prop1}` (`Gen_HW_E_Prod_v2.tex`, lines 658–680):
lower bound for `P(‖A + X‖_{(k)} ≥ ‖A‖_{(k)})` in terms of the infimum over nondegenerate
`ℝ`-linear functionals `f`. -/
theorem prob_kyFanNorm_add_ge_sInf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {I : Fin M → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {A : EinsteinTensor I I ℂ} (_hA_herm : A.IsHermitian) (hA_pos : 0 < kyFanNorm k A)
    {X : Ω → EinsteinTensor I I ℂ} (hX_mem : MemLp X 2 P)
    (hX_herm : ∀ ω, (X ω).IsHermitian) (hX_mean : ∫ ω, X ω ∂P = 0) :
    (1 / 4 : ℝ) * sInf { r : ℝ | ∃ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
      0 < ∫ ω, f (X ω) ^ 2 ∂P ∧
      r = (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P } ≤
      (P {ω | kyFanNorm k A ≤ kyFanNorm k (A + X ω)}).toReal := by
  let S : Set ℝ := { r : ℝ | ∃ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
    0 < ∫ ω, f (X ω) ^ 2 ∂P ∧
    r = (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P }
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨f, hf_pos, rfl⟩
    exact div_nonneg (sq_nonneg _) hf_pos.le
  have hsInf_le_one : sInf S ≤ 1 := by
    by_cases hne : S.Nonempty
    · obtain ⟨r, hr⟩ := hne
      obtain ⟨f, hf_pos, rfl⟩ := hr
      let fCLM : EinsteinTensor I I ℂ →L[ℝ] ℝ :=
        { toLinearMap := f
          cont := LinearMap.continuous_of_finiteDimensional f }
      have hf_mem : MemLp (fun ω ↦ |f (X ω)|) 2 P := (fCLM.comp_memLp' hX_mem).abs
      have hone_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hone_mem
      simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, sq_abs] at hcs
      have hr_le : (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P ≤ 1 :=
        (div_le_one hf_pos).mpr (by simpa using hcs)
      exact (csInf_le hbdd ⟨f, hf_pos, rfl⟩).trans hr_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      norm_num
  have hc : ∀ f : EinsteinTensor I I ℂ →ₗ[ℝ] ℝ,
      0 < ∫ ω, f (X ω) ^ 2 ∂P →
      sInf S ≤ (∫ ω, |f (X ω)| ∂P) ^ 2 / ∫ ω, f (X ω) ^ 2 ∂P :=
    fun f hf_pos ↦ csInf_le hbdd ⟨f, hf_pos, rfl⟩
  have hmain := prob_kyFanNorm_add_ge_of_functional hk hA_pos hX_mem hX_herm hX_mean
    hsInf_le_one hc
  linarith

end Prop1L2Op

end Section41Prop1

section BonamiHypercontractivity

private noncomputable def unifBoolCube (n : ℕ) : Measure (Fin n → Bool) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • Measure.count

private lemma unifBoolCube_map_boolSign (n : ℕ) :
    (unifBoolCube n).map
        (fun (x : Fin n → Bool) (i : Fin n) ↦ CommunicationComplexity.boolSign (x i)) =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  let Φ : (Fin n → Bool) → (Fin n → ℝ) := fun x i ↦ CommunicationComplexity.boolSign (x i)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦
      (measurable_from_top : Measurable CommunicationComplexity.boolSign).comp
        (measurable_pi_apply i)
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
  let t : Fin n → Finset Bool := fun i ↦ Finset.univ.filter fun b ↦
    CommunicationComplexity.boolSign b ∈ s i
  have hpre : Φ ⁻¹' (Set.pi Set.univ s) =
      ((Fintype.piFinset t : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    ext x
    simp [Φ, t, Set.mem_pi]
  rw [hpre, unifBoolCube, smul_apply, Measure.count_apply_finset, smul_eq_mul,
    Fintype.card_piFinset, Nat.cast_prod, mul_comm]
  have hprod_eq : (∏ i : Fin n, ((t i).card : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ n)⁻¹ =
      ∏ i : Fin n, ((t i).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.inv_pow]
  rw [hprod_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply' _ (hs i), Measure.dirac_apply' _ (hs i)]
  have hcard : ((t i).card : ℝ≥0∞) =
      (if (1 : ℝ) ∈ s i then 1 else 0) + (if (-1 : ℝ) ∈ s i then 1 else 0) := by
    have hsplit : t i = (if (1 : ℝ) ∈ s i then {false} else ∅) ∪
        (if (-1 : ℝ) ∈ s i then {true} else ∅) := by
      ext b
      cases b <;> by_cases h1 : (1 : ℝ) ∈ s i <;> by_cases h2 : (-1 : ℝ) ∈ s i <;>
        simp [t, h1, h2, CommunicationComplexity.boolSign_false,
          CommunicationComplexity.boolSign_true]
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> norm_num
    · split_ifs <;> simp
  rw [hcard]
  by_cases h1 : (1 : ℝ) ∈ s i <;> by_cases h2 : (-1 : ℝ) ∈ s i
  all_goals simp [h1, h2, Set.indicator]
  ring

private lemma integral_unifBoolCube_eq_cubeExpect (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂unifBoolCube n = BooleanFunction.cubeExpect g := by
  rw [unifBoolCube, integral_smul_measure, BooleanFunction.cubeExpect_def]
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]
  have hcnt : ∫ x, g x ∂Measure.count = ∑ x : Fin n → Bool, g x := by
    rw [integral_fintype Integrable.of_finite]
    simp [measureReal_def]
  rw [hcnt, inv_mul_eq_div, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private def rademacherChaosPoly {n m : ℕ}
    (c : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
    c j p * ∏ r, y (p.1 r)

private lemma continuous_rademacherChaosPoly {n m : ℕ}
    (c : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } → ℝ) :
    Continuous (rademacherChaosPoly c) := by
  unfold rademacherChaosPoly
  fun_prop

private lemma hasFourierDegreeLE_sum {ι α : Type*} [Fintype ι] {d : ℕ} (s : Finset α)
    (f : α → (ι → Bool) → ℝ) (hf : ∀ a ∈ s, BooleanFunction.HasFourierDegreeLE d (f a)) :
    BooleanFunction.HasFourierDegreeLE d (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact BooleanFunction.hasFourierDegreeLE_zero d
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hasFourierDegreeLE_rademacherChaosPoly {n m : ℕ}
    (c : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } → ℝ) :
    BooleanFunction.HasFourierDegreeLE m
      (fun x : Fin n → Bool ↦
        rademacherChaosPoly c (fun i ↦ CommunicationComplexity.boolSign (x i))) := by
  refine hasFourierDegreeLE_sum (Finset.univ : Finset (Fin m)) _ fun j _ ↦
    hasFourierDegreeLE_sum
      (Finset.univ : Finset { p : Fin (j.1 + 1) → Fin n // Function.Injective p }) _ fun p _ ↦ ?_
  have hprod : (fun x : Fin n → Bool ↦
      c j p * ∏ r : Fin (j.1 + 1), CommunicationComplexity.boolSign (x (p.1 r))) =
      fun x ↦ c j p * BooleanFunction.walshChar (Finset.univ.image p.1) x := by
    ext x
    rw [BooleanFunction.walshChar_def, Finset.prod_image (fun r₁ _ r₂ _ h ↦ p.2 h)]
  rw [hprod]
  refine (BooleanFunction.hasFourierDegreeLE_walshChar ?_).smul (c j p)
  rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin (j.1 + 1))) p.2,
    Finset.card_univ, Fintype.card_fin]
  exact j.2

/-- Bonami `(4, 2)` hypercontractivity for degree-`≤ m` real Rademacher multilinear chaoses:
`E[Q^4] ≤ 9^m (E[Q^2])^2`. -/
theorem bonami_rademacherChaos_l4_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} {β : Fin n → Ω → ℝ}
    (hβ_law : ∀ i : Fin n, P.map (β i) = TauCeti.Probability.rademacherMeasure)
    (hβ_indep : iIndepFun β P)
    (c : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } → ℝ) :
    ∫ ω, (∑ j : Fin m,
      ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
        c j p * ∏ r, β (p.1 r) ω) ^ 4 ∂P ≤
      (9 : ℝ) ^ m * (∫ ω, (∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          c j p * ∏ r, β (p.1 r) ω) ^ 2 ∂P) ^ 2 := by
  have hβ_aemeas : ∀ i : Fin n, AEMeasurable (β i) P :=
    fun i ↦ TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hβ_law i)
  have hvec_aemeas : AEMeasurable (fun ω (i : Fin n) ↦ β i ω) P :=
    AEMeasurable.of_eval fun i ↦ hβ_aemeas i
  have hmap_eq : P.map (fun ω (i : Fin n) ↦ β i ω) =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
    rw [hβ_indep.map_fun_eq_pi_map hβ_aemeas, funext hβ_law]
  let Φ : (Fin n → Bool) → (Fin n → ℝ) := fun x i ↦ CommunicationComplexity.boolSign (x i)
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun i ↦
      (measurable_from_top : Measurable CommunicationComplexity.boolSign).comp
        (measurable_pi_apply i)
  have hcube_map := unifBoolCube_map_boolSign n
  have hpow_eq (d : ℕ) :
      ∫ ω, rademacherChaosPoly c (fun i ↦ β i ω) ^ d ∂P =
        BooleanFunction.cubeExpect
          (fun x : Fin n → Bool ↦ rademacherChaosPoly c (Φ x) ^ d) := by
    have hcont : Continuous (fun y : Fin n → ℝ ↦ rademacherChaosPoly c y ^ d) :=
      (continuous_rademacherChaosPoly c).pow d
    calc ∫ ω, rademacherChaosPoly c (fun i ↦ β i ω) ^ d ∂P
        = ∫ y, rademacherChaosPoly c y ^ d ∂(P.map (fun ω i ↦ β i ω)) :=
          (integral_map hvec_aemeas hcont.aestronglyMeasurable).symm
      _ = ∫ y, rademacherChaosPoly c y ^ d ∂((unifBoolCube n).map Φ) := by
          rw [hmap_eq, ← hcube_map]
      _ = ∫ x, rademacherChaosPoly c (Φ x) ^ d ∂unifBoolCube n :=
          integral_map hΦ_meas.aemeasurable hcont.aestronglyMeasurable
      _ = BooleanFunction.cubeExpect (fun x : Fin n → Bool ↦ rademacherChaosPoly c (Φ x) ^ d) :=
          integral_unifBoolCube_eq_cubeExpect n _
  have hmain : BooleanFunction.cubeExpect
      (fun x : Fin n → Bool ↦ rademacherChaosPoly c (Φ x) ^ 4) ≤
      (9 : ℝ) ^ m * BooleanFunction.cubeExpect
        (fun x : Fin n → Bool ↦ rademacherChaosPoly c (Φ x) ^ 2) ^ 2 :=
    (hasFourierDegreeLE_rademacherChaosPoly c).cubeExpect_pow_four_le
  rw [← hpow_eq 4, ← hpow_eq 2] at hmain
  exact hmain

end BonamiHypercontractivity

section Section41Lemma2

open scoped Matrix.Norms.L2Operator

private lemma integrable_finset_sum_eq {Ω E α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] (s : Finset α) (f : α → Ω → E)
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_eq {Ω E α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → Ω → E) (hf : ∀ a ∈ s, Integrable (f a) P) :
    ∫ ω, ∑ a ∈ s, f a ω ∂P = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_int : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      integrable_finset_sum_eq s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private lemma ae_bounded_rademacherChaos_tensor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M n m : ℕ} {I : Fin M → ℕ}
    {β : Fin n → Ω → ℝ}
    (hβ_law : ∀ i : Fin n, P.map (β i) = TauCeti.Probability.rademacherMeasure)
    (A : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } →
      EinsteinTensor I I ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P,
      ‖∑ j : Fin m, ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
        (∏ r, β (p.1 r) ω) • A j p‖ ≤ C := by
  have hae : ∀ i : Fin n, ∀ᵐ ω ∂P, β i ω = 1 ∨ β i ω = -1 :=
    fun i ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hβ_law i)
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, β i ω = 1 ∨ β i ω = -1 :=
    Filter.eventually_all.mpr hae
  refine ⟨∑ j : Fin m, ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p }, ‖A j p‖,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ norm_nonneg _, ?_⟩
  filter_upwards [hae_all] with ω hω
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hprod_abs : |∏ r : Fin (j.1 + 1), β (p.1 r) ω| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rcases hω (p.1 r) with h1 | h1 <;> simp [h1]
  rw [norm_smul, Real.norm_eq_abs, hprod_abs, one_mul]

private lemma rademacherChaos_tensor_memLp_and_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n m : ℕ} {I : Fin M → ℕ}
    {β : Fin n → Ω → ℝ}
    (hβ_law : ∀ i : Fin n, P.map (β i) = TauCeti.Probability.rademacherMeasure)
    (hβ_indep : iIndepFun β P)
    (A : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } →
      EinsteinTensor I I ℂ) :
    let Q : Ω → EinsteinTensor I I ℂ := fun ω ↦ ∑ j : Fin m,
      ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
        (∏ r, β (p.1 r) ω) • A j p
    MemLp Q 2 P ∧ ∫ ω, Q ω ∂P = 0 := by
  intro Q
  have hβ_aesm : ∀ i : Fin n, AEStronglyMeasurable (β i) P :=
    fun i ↦ (TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure
      (hβ_law i)).aestronglyMeasurable
  have hQ_aesm : AEStronglyMeasurable Q P := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ ?_
    exact (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ hβ_aesm (p.1 r)).smul
      aestronglyMeasurable_const
  obtain ⟨C, _, hC⟩ := ae_bounded_rademacherChaos_tensor hβ_law A
  have hQ_mem : MemLp Q 2 P := MemLp.of_bound hQ_aesm C hC
  have hprod_int_eq_zero (j : Fin m)
      (p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p }) :
      ∫ ω, ∏ r, β (p.1 r) ω ∂P = 0 := by
    have hind_p : iIndepFun (fun r ω ↦ β (p.1 r) ω) P := hβ_indep.precomp p.2
    rw [hind_p.integral_fun_prod_eq_prod_integral (fun r ↦ hβ_aesm (p.1 r))]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (j.1 + 1))) ?_
    have hmean_i : ∀ i : Fin n, ∫ ω, β i ω ∂P = 0 := fun i ↦ by
      change ∫ ω, id (β i ω) ∂P = 0
      rw [← integral_map (hβ_aesm i).aemeasurable aestronglyMeasurable_id, hβ_law i]
      simp
    exact hmean_i (p.1 0)
  have hterm_int (j : Fin m)
      (p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p }) :
      Integrable (fun ω ↦ (∏ r, β (p.1 r) ω) • A j p) P := by
    have hprod_aesm : AEStronglyMeasurable (fun ω ↦ ∏ r, β (p.1 r) ω) P :=
      Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦ hβ_aesm (p.1 r)
    have hprod_bdd : ∀ᵐ ω ∂P, ‖∏ r : Fin (j.1 + 1), β (p.1 r) ω‖ ≤ 1 := by
      have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, β i ω = 1 ∨ β i ω = -1 :=
        Filter.eventually_all.mpr fun i ↦
          TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hβ_law i)
      filter_upwards [hae_all] with ω hω
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact le_of_eq (Finset.prod_eq_one fun r _ ↦ by rcases hω (p.1 r) with h1 | h1 <;> simp [h1])
    exact ((MemLp.of_bound hprod_aesm 1 hprod_bdd).integrable one_le_two).smul_const (A j p)
  have hinner_int (j : Fin m) :
      Integrable (fun ω ↦ ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
        (∏ r, β (p.1 r) ω) • A j p) P :=
    integrable_finset_sum_eq Finset.univ _ fun p _ ↦ hterm_int j p
  have hQ_mean : ∫ ω, Q ω ∂P = 0 := by
    dsimp only [Q]
    rw [integral_finset_sum_eq Finset.univ _ fun j _ ↦ hinner_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finset_sum_eq Finset.univ _ fun p _ ↦ hterm_int j p]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [integral_smul_const, hprod_int_eq_zero j p, zero_smul]
  exact ⟨hQ_mem, hQ_mean⟩

private lemma l4_holder_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu_aesm : AEStronglyMeasurable u P)
    {M C : ℝ} (hC_pos : 0 < C) (hu_bdd : ∀ᵐ ω ∂P, |u ω| ≤ M)
    (hu_pos : 0 < ∫ ω, u ω ^ 2 ∂P)
    (hbon : ∫ ω, u ω ^ 4 ∂P ≤ C * (∫ ω, u ω ^ 2 ∂P) ^ 2) :
    1 / C ≤ (∫ ω, |u ω| ∂P) ^ 2 / ∫ ω, u ω ^ 2 ∂P := by
  have hmem (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
      MemLp (fun ω ↦ |u ω| ^ q) (ENNReal.ofReal p) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ |u ω| ^ q) P :=
      (hu_aesm.norm.aemeasurable.pow_const q).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
    refine MemLp.of_bound haesm (M ^ q) (hu_bdd.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hω hq
  have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (u ω)) _)
    (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg (u ω)) _)
    (hmem (3 / 2) (2 / 3) (by norm_num) (by norm_num))
    (hmem 3 (4 / 3) (by norm_num) (by norm_num))
  have hprod_eq (ω : Ω) : |u ω| ^ (2 / 3 : ℝ) * |u ω| ^ (4 / 3 : ℝ) = u ω ^ 2 := by
    by_cases h0 : |u ω| = 0
    · simp [abs_eq_zero.mp h0]
    · rw [← Real.rpow_add (abs_pos.mpr (abs_ne_zero.mp h0))]; norm_num
  have hg₁_pow (ω : Ω) : (|u ω| ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = |u ω| := by
    rw [← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hg₂_pow (ω : Ω) : (|u ω| ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = u ω ^ 4 := by
    rw [← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  simp_rw [hprod_eq, hg₁_pow, hg₂_pow] at hhold
  have hpow3 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hhold 3
  have hE1_nn : 0 ≤ ∫ ω, |u ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hE4_nn : 0 ≤ ∫ ω, u ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
  have hrhs3 :
      ((∫ ω, |u ω| ∂P) ^ (1 / (3 / 2 : ℝ)) * (∫ ω, u ω ^ 4 ∂P) ^ (1 / 3 : ℝ)) ^ 3 =
        (∫ ω, |u ω| ∂P) ^ 2 * ∫ ω, u ω ^ 4 ∂P := by
    rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hE1_nn,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hE4_nn]
    norm_num
  rw [hrhs3] at hpow3
  have hchain : (∫ ω, u ω ^ 2 ∂P) ^ 3 ≤
      (∫ ω, |u ω| ∂P) ^ 2 * (C * (∫ ω, u ω ^ 2 ∂P) ^ 2) :=
    hpow3.trans (mul_le_mul_of_nonneg_left hbon (sq_nonneg _))
  rw [le_div_iff₀ hu_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hC_pos]
  nlinarith [sq_pos_of_pos hu_pos]

/-- Lemma `\ref{lma:lemma2}` (`Gen_HW_E_Prod_v2.tex`, lines 683–700):
for any tensor `B` and degree-`≤ m` Rademacher tensor chaos `Q`,
`P(‖B + Q‖_{(k)} ≥ ‖B‖_{(k)}) ≥ 1 / (4 * 9 ^ m)` independently of `B`, `A`, `n`, and `k`. -/
theorem rademacherChaos_kyFanNorm_add_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n m : ℕ} {I : Fin M → ℕ}
    (k : ℕ) {β : Fin n → Ω → ℝ}
    (hβ_law : ∀ i : Fin n, P.map (β i) = TauCeti.Probability.rademacherMeasure)
    (hβ_indep : iIndepFun β P)
    (B : EinsteinTensor I I ℂ)
    (A : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } →
      EinsteinTensor I I ℂ) :
    1 / (4 * (9 : ℝ) ^ m) ≤
      (P {ω | kyFanNorm k B ≤ kyFanNorm k (B + ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          (∏ r, β (p.1 r) ω) • A j p)}).toReal := by
  have hc_le : 1 / (9 : ℝ) ^ m ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  by_cases hB : 0 < kyFanNorm k B
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
      simp [hk0, kyFanNorm_zero_right] at hB
    obtain ⟨hQ_mem, hQ_mean⟩ := rademacherChaos_tensor_memLp_and_mean_zero hβ_law hβ_indep A
    rw [show (1 / (4 * (9 : ℝ) ^ m)) = (1 / (9 : ℝ) ^ m) / 4 from by ring]
    refine prob_kyFanNorm_add_ge_of_functional_aux hk hB hQ_mem hQ_mean hc_le
      fun f hf_pos ↦ ?_
    let Q : Ω → EinsteinTensor I I ℂ := fun ω ↦ ∑ j : Fin m,
      ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
        (∏ r, β (p.1 r) ω) • A j p
    have hfQ_eq (ω : Ω) : f (Q ω) = ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          f (A j p) * ∏ r, β (p.1 r) ω := by
      simp only [Q, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hbon := bonami_rademacherChaos_l4_le hβ_law hβ_indep (fun j p ↦ f (A j p))
    simp_rw [← hfQ_eq] at hbon
    let fCLM : EinsteinTensor I I ℂ →L[ℝ] ℝ :=
      { toLinearMap := f, cont := LinearMap.continuous_of_finiteDimensional f }
    obtain ⟨CQ, _, hCQ⟩ := ae_bounded_rademacherChaos_tensor hβ_law A
    have hf_bdd : ∀ᵐ ω ∂P, |f (Q ω)| ≤ ‖fCLM‖ * CQ := hCQ.mono fun ω hω ↦
      ((Real.norm_eq_abs _).symm.trans_le (fCLM.le_opNorm (Q ω))).trans
        (mul_le_mul_of_nonneg_left hω (norm_nonneg fCLM))
    exact l4_holder_ratio (fCLM.comp_memLp' hQ_mem).aestronglyMeasurable (by positivity)
      hf_bdd hf_pos hbon
  · have hB0 : kyFanNorm k B = 0 := le_antisymm (not_lt.mp hB) (kyFanNorm_nonneg k B)
    have huniv : {ω | kyFanNorm k B ≤ kyFanNorm k (B + ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          (∏ r, β (p.1 r) ω) • A j p)} = Set.univ := by
      ext ω; simp [hB0, kyFanNorm_nonneg]
    rw [huniv, measure_univ, ENNReal.toReal_one]
    linarith [show (1 / (4 * (9 : ℝ) ^ m)) = (1 / (9 : ℝ) ^ m) / 4 from by ring]

/-- Strict `>` tail corollary of Lemma `\ref{lma:lemma2}` for `thm:decoupling`:
whenever `θ < ‖B‖_{(k)}`, `P(‖B + Q‖_{(k)} > θ) ≥ 1 / (4 * 9 ^ m)`. -/
theorem rademacherChaos_kyFanNorm_add_gt_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n m : ℕ} {I : Fin M → ℕ}
    (k : ℕ) {β : Fin n → Ω → ℝ}
    (hβ_law : ∀ i : Fin n, P.map (β i) = TauCeti.Probability.rademacherMeasure)
    (hβ_indep : iIndepFun β P)
    (B : EinsteinTensor I I ℂ)
    (A : (j : Fin m) → { p : Fin (j.1 + 1) → Fin n // Function.Injective p } →
      EinsteinTensor I I ℂ)
    {θ : ℝ} (hθ : θ < kyFanNorm k B) :
    1 / (4 * (9 : ℝ) ^ m) ≤
      (P {ω | θ < kyFanNorm k (B + ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          (∏ r, β (p.1 r) ω) • A j p)}).toReal := by
  have hsub :
      {ω | kyFanNorm k B ≤ kyFanNorm k (B + ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          (∏ r, β (p.1 r) ω) • A j p)} ⊆
      {ω | θ < kyFanNorm k (B + ∑ j : Fin m,
        ∑ p : { p : Fin (j.1 + 1) → Fin n // Function.Injective p },
          (∏ r, β (p.1 r) ω) • A j p)} :=
    fun ω hω ↦ hθ.trans_le hω
  exact (rademacherChaos_kyFanNorm_add_ge k hβ_law hβ_indep B A).trans
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

end Section41Lemma2

end Papers.arxiv_2203_00659
