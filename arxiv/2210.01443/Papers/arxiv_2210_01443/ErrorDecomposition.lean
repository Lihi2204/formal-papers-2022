module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.OffsetSquaredLoss
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2210_01443.LocalOptimization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Error Decomposition and Truncated Regression Risk Bounds

Conditional expectation orthogonality, truncated regression function `m_β = E[T_β Y | X]`,
exponential-square moment tail bounds, population `L_2` excess-risk equivalence, and
deterministic Step 1–2 empirical/population truncation discrepancy estimates (`\label{se4sub2}`,
Section 4.2 Steps 1–2) under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* **Conditional expectation and truncated regression**:
  `condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero`, `truncRegFn`, `measurable_truncRegFn`,
  `abs_truncRegFn_le`, `truncRegFn_ae_eq_condExp`, `integral_truncBeta_sub_truncRegFn_mul_eq_zero`.
* **Exponential-square moments and truncation error bounds (Steps 1–2)**:
  `integrable_sq_of_integrable_exp_sq`, `integral_abs_truncBeta_sub_le_of_exp_sq`,
  `integral_abs_sub_truncRegFn_le`, `integral_sq_sub_truncRegFn_le`, `l2_error_eq_pop_excess`,
  `abs_l2_error_sub_trunc_le`, `abs_emp_trunc_diff_le`, `integral_emp_abs_sub_truncRegFn`.

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}`
  (lines 1308–1530): conditional expectation orthogonality, truncation error, and Step 1–2 bounds.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Conditional Expectation and Truncated Regression Function -/

section ConditionalExpectation

variable {α : Type*} [MeasurableSpace α]

private abbrev fstComap : MeasurableSpace (α × ℝ) :=
  MeasurableSpace.comap Prod.fst inferInstance

private lemma fstComap_le :
    fstComap ≤ (inferInstance : MeasurableSpace (α × ℝ)) :=
  (measurable_fst (α := α) (β := ℝ)).comap_le

/-- Characterization of `m(x) = E[Y | X = x]` via bounded measurable orthogonality
`∫ (y - m(x)) * h(x) dP(x, y) = 0`. -/
theorem condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero (P : Measure (α × ℝ))
    [IsProbabilityMeasure P] (hY_int : Integrable (fun z : α × ℝ ↦ z.2) P) {m : α → ℝ}
    (hm_meas : Measurable m) (hm_bdd : ∃ M : ℝ, ∀ x, |m x| ≤ M) :
    (fun z : α × ℝ ↦ m z.1) =ᵐ[P] P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] ↔
      ∀ h : α → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
        ∫ z : α × ℝ, (z.2 - m z.1) * h z.1 ∂P = 0 := by
  have hm_le := fstComap_le (α := α)
  obtain ⟨M, hM⟩ := hm_bdd
  have hm_comp_meas : StronglyMeasurable[fstComap] (fun z : α × ℝ ↦ m z.1) :=
    hm_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hm_int : Integrable (fun z : α × ℝ ↦ m z.1) P :=
    Integrable.of_bound (hm_meas.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hM z.1))
  constructor
  · intro hce h hh ⟨C, hC⟩
    have hh_comp_s : StronglyMeasurable[fstComap] (fun z : α × ℝ ↦ h z.1) :=
      hh.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    have hh_comp_ae : AEStronglyMeasurable[fstComap] (fun z : α × ℝ ↦ h z.1) P :=
      hh_comp_s.aestronglyMeasurable
    have hyh_int : Integrable (fun z : α × ℝ ↦ z.2 * h z.1) P := by
      refine (hY_int.norm.mul_const C).mono'
        ((measurable_snd.mul (hh.comp measurable_fst)).aestronglyMeasurable)
        (ae_of_all P fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC z.1) (abs_nonneg _)
    have hmh_int : Integrable (fun z : α × ℝ ↦ m z.1 * h z.1) P :=
      Integrable.of_bound
        (((hm_meas.comp measurable_fst).mul (hh.comp measurable_fst)).aestronglyMeasurable)
        (|M| * |C| + 1) (ae_of_all P fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |m z.1| ≤ |M| := (hM z.1).trans (le_abs_self M)
          have h2 : |h z.1| ≤ |C| := (hC z.1).trans (le_abs_self C)
          nlinarith [abs_nonneg (m z.1), abs_nonneg (h z.1)])
    have hmul_int : Integrable (fun z : α × ℝ ↦ h z.1 * z.2) P := by
      simpa [mul_comm] using hyh_int
    have hpull := condExp_mul_of_aestronglyMeasurable_left hh_comp_ae hmul_int hY_int
    have hce_mul : P[fun z : α × ℝ ↦ h z.1 * z.2 | fstComap] =ᵐ[P]
        fun z : α × ℝ ↦ h z.1 * m z.1 :=
      hpull.trans (hce.symm.mono fun z hz ↦ by
        change P[Prod.snd | fstComap] z = m z.1 at hz
        dsimp only [Pi.mul_apply]; rw [hz])
    have hint_eq : ∫ z : α × ℝ, z.2 * h z.1 ∂P = ∫ z : α × ℝ, m z.1 * h z.1 ∂P := by
      calc ∫ z : α × ℝ, z.2 * h z.1 ∂P = ∫ z : α × ℝ, h z.1 * z.2 ∂P := by
            simp_rw [mul_comm]
        _ = ∫ z : α × ℝ, (P[fun z : α × ℝ ↦ h z.1 * z.2 | fstComap]) z ∂P :=
            (integral_condExp hm_le).symm
        _ = ∫ z : α × ℝ, h z.1 * m z.1 ∂P := integral_congr_ae hce_mul
        _ = ∫ z : α × ℝ, m z.1 * h z.1 ∂P := by simp_rw [mul_comm]
    simp_rw [sub_mul]
    rw [integral_sub hyh_int hmh_int, hint_eq, sub_self]
  · intro horth
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hY_int (fun _ _ _ ↦ hm_int.integrableOn)
      ?_ hm_comp_meas.aestronglyMeasurable
    rintro A ⟨B, hB, rfl⟩ _
    let h : α → ℝ := B.indicator 1
    have hh_meas : Measurable h := (measurable_const (a := (1 : ℝ))).indicator hB
    have hh_bdd : ∃ C : ℝ, ∀ x, |h x| ≤ C := ⟨1, fun x ↦ by
      dsimp [h, Set.indicator]; split_ifs <;> norm_num⟩
    have hzero := horth h hh_meas hh_bdd
    have hind_y : (fun z : α × ℝ ↦ (Prod.fst ⁻¹' B).indicator (fun z : α × ℝ ↦ z.2) z) =
        fun z ↦ z.2 * h z.1 := by
      ext z; by_cases hz : z.1 ∈ B <;> simp [h, hz]
    have hind_m : (fun z : α × ℝ ↦ (Prod.fst ⁻¹' B).indicator (fun z : α × ℝ ↦ m z.1) z) =
        fun z ↦ m z.1 * h z.1 := by
      ext z; by_cases hz : z.1 ∈ B <;> simp [h, hz]
    have hmeas_pre : MeasurableSet (Prod.fst ⁻¹' B : Set (α × ℝ)) := measurable_fst hB
    have hyh_int : Integrable (fun z : α × ℝ ↦ z.2 * h z.1) P := by
      rw [← hind_y]; exact hY_int.indicator hmeas_pre
    have hmh_int : Integrable (fun z : α × ℝ ↦ m z.1 * h z.1) P := by
      rw [← hind_m]; exact hm_int.indicator hmeas_pre
    rw [← integral_indicator hmeas_pre, ← integral_indicator hmeas_pre, hind_y, hind_m]
    simp_rw [sub_mul] at hzero
    linarith [integral_sub hyh_int hmh_int]

/-- Doob–Dynkin factorization of `E[T_β Y | X]` as a measurable function composed with
`Prod.fst`. -/
theorem exists_truncBeta_condExp_comp (P : Measure (α × ℝ)) (β : ℝ) :
    ∃ f : α → ℝ, Measurable f ∧
      (P[fun z : α × ℝ ↦ truncBeta β z.2 | MeasurableSpace.comap Prod.fst inferInstance]) =
        f ∘ Prod.fst := by
  have hsm := stronglyMeasurable_condExp (μ := P)
    (m := MeasurableSpace.comap Prod.fst inferInstance) (f := fun z : α × ℝ ↦ truncBeta β z.2)
  obtain ⟨f, hf_sm, hfeq⟩ := hsm.exists_eq_measurable_comp
  exact ⟨f, hf_sm.measurable, hfeq⟩

/-- Measurable, globally `β`-bounded truncated regression function `m_β(x) = E[T_β Y | X = x]`,
extracted via the Doob–Dynkin factorization of conditional expectation. -/
def truncRegFn (P : Measure (α × ℝ)) (β : ℝ) (x : α) : ℝ :=
  truncBeta β ((exists_truncBeta_condExp_comp P β).choose x)

/-- Measurability of `truncRegFn P β`. -/
theorem measurable_truncRegFn (P : Measure (α × ℝ)) (β : ℝ) : Measurable (truncRegFn P β) :=
  (measurable_truncBeta β).comp (exists_truncBeta_condExp_comp P β).choose_spec.1

/-- Global uniform bound `|truncRegFn P β x| ≤ β` when `0 ≤ β`. -/
theorem abs_truncRegFn_le (P : Measure (α × ℝ)) {β : ℝ} (hβ : 0 ≤ β) (x : α) :
    |truncRegFn P β x| ≤ β :=
  abs_truncBeta_le hβ _

/-- Almost-sure equality between `truncRegFn P β ∘ Prod.fst` and
`P[truncBeta β ∘ Prod.snd | comap Prod.fst]`. -/
theorem truncRegFn_ae_eq_condExp (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) :
    (fun z : α × ℝ ↦ truncRegFn P β z.1) =ᵐ[P]
      P[fun z : α × ℝ ↦ truncBeta β z.2 | MeasurableSpace.comap Prod.fst inferInstance] := by
  have hm_le := fstComap_le (α := α)
  let f := (exists_truncBeta_condExp_comp P β).choose
  have hfeq : P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap] = f ∘ Prod.fst :=
    (exists_truncBeta_condExp_comp P β).choose_spec.2
  have hT_int : Integrable (fun z : α × ℝ ↦ truncBeta β z.2) P :=
    Integrable.of_bound ((measurable_truncBeta β).comp measurable_snd).aestronglyMeasurable β
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_truncBeta_le hβ z.2))
  have h_le : P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap] ≤ᵐ[P] fun _ ↦ β := by
    have hmono := condExp_mono hT_int (integrable_const β) (m := fstComap)
      (ae_of_all P fun z ↦ (abs_le.mp (abs_truncBeta_le hβ z.2)).2)
    rwa [condExp_const (μ := P) hm_le β] at hmono
  have h_ge : (fun _ : α × ℝ ↦ -β) ≤ᵐ[P] P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap] := by
    have hmono := condExp_mono (integrable_const (-β)) hT_int (m := fstComap)
      (ae_of_all P fun z ↦ (abs_le.mp (abs_truncBeta_le hβ z.2)).1)
    rwa [condExp_const (μ := P) hm_le (-β)] at hmono
  filter_upwards [h_le, h_ge] with z hzu hzl
  have hfz : |f z.1| ≤ β := by
    have hce : P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap] z = f z.1 := congrFun hfeq z
    rw [hce] at hzu hzl
    exact abs_le.mpr ⟨hzl, hzu⟩
  have hceq : P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap] z = f z.1 := congrFun hfeq z
  rw [hceq, truncRegFn, truncBeta_eq_self hfz]

/-- Bounded-measurable orthogonality of `(T_β Y - m_β(X))` under `P`. -/
theorem integral_truncBeta_sub_truncRegFn_mul_eq_zero (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ h : α → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      ∫ z : α × ℝ, (truncBeta β z.2 - truncRegFn P β z.1) * h z.1 ∂P = 0 := by
  let gmap : α × ℝ → α × ℝ := fun z ↦ (z.1, truncBeta β z.2)
  let P_t : Measure (α × ℝ) := P.map gmap
  have hm_map : Measurable gmap :=
    measurable_fst.prodMk ((measurable_truncBeta β).comp measurable_snd)
  have : IsProbabilityMeasure P_t :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  have hT_int_P : Integrable (fun z : α × ℝ ↦ truncBeta β z.2) P :=
    Integrable.of_bound ((measurable_truncBeta β).comp measurable_snd).aestronglyMeasurable β
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_truncBeta_le hβ z.2))
  have hY_int_Pt : Integrable (fun z : α × ℝ ↦ z.2) P_t := by
    rw [integrable_map_measure measurable_snd.aestronglyMeasurable hm_map.aemeasurable]
    exact hT_int_P
  have hm_le := fstComap_le (α := α)
  have hmβ_int_Pt : Integrable (fun z : α × ℝ ↦ truncRegFn P β z.1) P_t :=
    Integrable.of_bound ((measurable_truncRegFn P β).comp measurable_fst).aestronglyMeasurable β
      (ae_of_all P_t fun z ↦ (Real.norm_eq_abs _).trans_le (abs_truncRegFn_le P hβ z.1))
  have hmβ_sm : StronglyMeasurable[fstComap] (fun z : α × ℝ ↦ truncRegFn P β z.1) :=
    (measurable_truncRegFn P β).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hce_Pt : (fun z : α × ℝ ↦ truncRegFn P β z.1) =ᵐ[P_t] P_t[Prod.snd | fstComap] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hY_int_Pt
      (fun _ _ _ ↦ hmβ_int_Pt.integrableOn) ?_ hmβ_sm.aestronglyMeasurable
    rintro A ⟨B, hB, rfl⟩ _
    have hmeas_pre : MeasurableSet (Prod.fst ⁻¹' B : Set (α × ℝ)) := measurable_fst hB
    have hpre_eq : gmap ⁻¹' (Prod.fst ⁻¹' B) = Prod.fst ⁻¹' B := by ext z; rfl
    have heq_LHS : ∫ z in Prod.fst ⁻¹' B, truncRegFn P β z.1 ∂P_t =
        ∫ z in Prod.fst ⁻¹' B, truncRegFn P β z.1 ∂P := by
      rw [setIntegral_map (μ := P) (g := gmap) (f := fun z : α × ℝ ↦ truncRegFn P β z.1)
        hmeas_pre ((measurable_truncRegFn P β).comp measurable_fst).aestronglyMeasurable
        hm_map.aemeasurable, hpre_eq]
    have heq_RHS : ∫ z in Prod.fst ⁻¹' B, z.2 ∂P_t =
        ∫ z in Prod.fst ⁻¹' B, truncBeta β z.2 ∂P := by
      rw [setIntegral_map (μ := P) (g := gmap) (f := fun z : α × ℝ ↦ z.2)
        hmeas_pre measurable_snd.aestronglyMeasurable hm_map.aemeasurable, hpre_eq]
    rw [heq_LHS, heq_RHS]
    have hmeas_s : MeasurableSet[fstComap] (Prod.fst ⁻¹' B) := ⟨B, hB, rfl⟩
    calc ∫ z in Prod.fst ⁻¹' B, truncRegFn P β z.1 ∂P =
          ∫ z in Prod.fst ⁻¹' B, (P[fun z : α × ℝ ↦ truncBeta β z.2 | fstComap]) z ∂P :=
            setIntegral_congr_ae hmeas_pre
              ((truncRegFn_ae_eq_condExp P hβ).mono fun z hz _ ↦ hz)
      _ = ∫ z in Prod.fst ⁻¹' B, truncBeta β z.2 ∂P := setIntegral_condExp hm_le hT_int_P hmeas_s
  intro h hh ⟨C, hC⟩
  have h_orth_Pt := (condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero P_t hY_int_Pt
    (measurable_truncRegFn P β) ⟨β, abs_truncRegFn_le P hβ⟩).mp hce_Pt h hh ⟨C, hC⟩
  have hf_meas : StronglyMeasurable (fun z : α × ℝ ↦ (z.2 - truncRegFn P β z.1) * h z.1) :=
    ((measurable_snd.sub ((measurable_truncRegFn P β).comp measurable_fst)).mul
      (hh.comp measurable_fst)).stronglyMeasurable
  rw [← h_orth_Pt]
  exact (integral_map hm_map.aemeasurable hf_meas.aestronglyMeasurable).symm

end ConditionalExpectation

/-! ### 2. Exponential-Square Moment Bounds and Truncation Error (Steps 1–2) -/

section TruncationError

variable {α : Type*} [MeasurableSpace α]

/-- Exponential-square integrability `∫ exp(c5 * Y^2) dP < ∞` (`c5 > 0`) implies `Y^2` and `Y`
are `P`-integrable. -/
theorem integrable_sq_of_integrable_exp_sq (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {c5 : ℝ} (hc5 : 0 < c5) (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P) :
    Integrable (fun z : α × ℝ ↦ z.2 ^ 2) P ∧ Integrable (fun z : α × ℝ ↦ z.2) P := by
  have hsq : Integrable (fun z : α × ℝ ↦ z.2 ^ 2) P := by
    refine (hexp.const_mul (1 / c5)).mono' (measurable_snd.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : c5 * z.2 ^ 2 ≤ Real.exp (c5 * z.2 ^ 2) := by
      linarith [Real.add_one_le_exp (c5 * z.2 ^ 2)]
    calc z.2 ^ 2 = (1 / c5) * (c5 * z.2 ^ 2) := by field_simp [hc5.ne']
      _ ≤ (1 / c5) * Real.exp (c5 * z.2 ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hy : Integrable (fun z : α × ℝ ↦ z.2) P := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' measurable_snd.aestronglyMeasurable
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|z.2| - 1), sq_abs z.2]
  exact ⟨hsq, hy⟩

/-- Tail truncation `L_1` bound under exponential-square moment:
`∫ |T_β Y - Y| dP ≤ (2 + 4 / c5) * exp (-c5 * β^2 / 2) * ∫ exp (c5 * Y^2) dP`. -/
theorem integral_abs_truncBeta_sub_le_of_exp_sq (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {c5 β : ℝ} (hc5 : 0 < c5) (hβ : 0 ≤ β)
    (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P) :
    ∫ z : α × ℝ, |truncBeta β z.2 - z.2| ∂P ≤
      (2 + 4 / c5) * Real.exp (-c5 * β ^ 2 / 2) * ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P := by
  have hy_int := (integrable_sq_of_integrable_exp_sq P hc5 hexp).2
  have hLHS_int : Integrable (fun z : α × ℝ ↦ |truncBeta β z.2 - z.2|) P := by
    refine ((integrable_const β).add hy_int.norm).mono'
      (continuous_abs.measurable.comp
        (((measurable_truncBeta β).comp measurable_snd).sub measurable_snd)).aestronglyMeasurable
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [Pi.add_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_truncBeta_le hβ z.2) le_rfl)
  have hpt : ∀ y : ℝ, |truncBeta β y - y| ≤
      (2 + 4 / c5) * Real.exp (-c5 * β ^ 2 / 2) * Real.exp (c5 * y ^ 2) := fun y ↦ by
    by_cases hyβ : |y| ≤ β
    · rw [truncBeta_eq_self hyβ, sub_self, abs_zero]
      positivity
    · have hβ_lt : β < |y| := not_le.mp hyβ
      have hdiff_le : |truncBeta β y - y| ≤ 2 * |y| :=
        (abs_sub _ _).trans (by linarith [abs_truncBeta_le hβ y])
      have hy_exp_half : |y| ≤ (1 + 2 / c5) * Real.exp (c5 * y ^ 2 / 2) := by
        by_cases hy1 : |y| ≤ 1
        · have hexp1 : (1 : ℝ) ≤ Real.exp (c5 * y ^ 2 / 2) :=
            Real.one_le_exp (by positivity)
          have h12 : (1 : ℝ) ≤ 1 + 2 / c5 := le_add_of_nonneg_right (by positivity)
          exact hy1.trans ((le_mul_of_one_le_left (by positivity) h12).trans
            (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
        · have hy1' : 1 ≤ |y| := (not_le.mp hy1).le
          have hy_sq : |y| ≤ y ^ 2 := by nlinarith [sq_abs y]
          have hexp_u : c5 * y ^ 2 / 2 ≤ Real.exp (c5 * y ^ 2 / 2) := by
            linarith [Real.add_one_le_exp (c5 * y ^ 2 / 2)]
          calc |y| ≤ y ^ 2 := hy_sq
            _ = (2 / c5) * (c5 * y ^ 2 / 2) := by field_simp [hc5.ne']
            _ ≤ (2 / c5) * Real.exp (c5 * y ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left hexp_u (by positivity)
            _ ≤ (1 + 2 / c5) * Real.exp (c5 * y ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hsq_le : β ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact (sq_le_sq₀ hβ (abs_nonneg y)).mpr hβ_lt.le
      have hexp_split : Real.exp (c5 * y ^ 2 / 2) ≤
          Real.exp (-c5 * β ^ 2 / 2) * Real.exp (c5 * y ^ 2) := by
        rw [← Real.exp_add, show -c5 * β ^ 2 / 2 + c5 * y ^ 2 =
          c5 * y ^ 2 / 2 + c5 * (y ^ 2 - β ^ 2) / 2 by ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc |truncBeta β y - y| ≤ 2 * |y| := hdiff_le
        _ ≤ 2 * ((1 + 2 / c5) * Real.exp (c5 * y ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hy_exp_half zero_le_two
        _ = (2 + 4 / c5) * Real.exp (c5 * y ^ 2 / 2) := by ring
        _ ≤ (2 + 4 / c5) * (Real.exp (-c5 * β ^ 2 / 2) * Real.exp (c5 * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = (2 + 4 / c5) * Real.exp (-c5 * β ^ 2 / 2) * Real.exp (c5 * y ^ 2) := by ring
  calc ∫ z : α × ℝ, |truncBeta β z.2 - z.2| ∂P
      ≤ ∫ z : α × ℝ, (2 + 4 / c5) * Real.exp (-c5 * β ^ 2 / 2) * Real.exp (c5 * z.2 ^ 2) ∂P :=
        integral_mono hLHS_int (hexp.const_mul _) fun z ↦ hpt z.2
    _ = (2 + 4 / c5) * Real.exp (-c5 * β ^ 2 / 2) * ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P :=
        integral_const_mul _ _

/-- `L_1` discrepancy between `m(X)` and `m_β(X) = E[T_β Y | X]` via bounded orthogonality
`horth` and `integral_truncBeta_sub_truncRegFn_mul_eq_zero`. -/
theorem integral_abs_sub_truncRegFn_le (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {c5 β : ℝ} (hc5 : 0 < c5) (hβ : 0 ≤ β)
    (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∃ M : ℝ, ∀ x, |m x| ≤ M)
    (hcond : (fun z : α × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance]) :
    ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P ≤
      ∫ z : α × ℝ, |truncBeta β z.2 - z.2| ∂P := by
  have hy_int := (integrable_sq_of_integrable_exp_sq P hc5 hexp).2
  have horth := (condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero P hy_int hm_meas hm_bdd).mp hcond
  have horth_β := integral_truncBeta_sub_truncRegFn_mul_eq_zero P hβ
  let h : α → ℝ := fun x ↦ if 0 ≤ truncRegFn P β x - m x then 1 else -1
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_le measurable_const ((measurable_truncRegFn P β).sub hm_meas))
      measurable_const measurable_const
  have hh_bdd : ∀ x, |h x| ≤ 1 := fun x ↦ by dsimp [h]; split_ifs <;> norm_num
  have hzero1 := horth h hh_meas ⟨1, hh_bdd⟩
  have hzero2 := horth_β h hh_meas ⟨1, hh_bdd⟩
  obtain ⟨M, hM⟩ := hm_bdd
  have hm_int : Integrable (fun z : α × ℝ ↦ m z.1 * h z.1) P :=
    Integrable.of_bound
      (((hm_meas.comp measurable_fst).mul (hh_meas.comp measurable_fst)).aestronglyMeasurable)
      (|M| + 1) (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |m z.1| * |h z.1| ≤ |M| * 1 :=
              mul_le_mul ((hM z.1).trans (le_abs_self M)) (hh_bdd z.1) (abs_nonneg _)
                (abs_nonneg _)
          _ ≤ |M| + 1 := by linarith)
  have hmβ_int : Integrable (fun z : α × ℝ ↦ truncRegFn P β z.1 * h z.1) P :=
    Integrable.of_bound
      ((((measurable_truncRegFn P β).comp measurable_fst).mul
        (hh_meas.comp measurable_fst)).aestronglyMeasurable)
      β (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |truncRegFn P β z.1| * |h z.1| ≤ β * 1 :=
              mul_le_mul (abs_truncRegFn_le P hβ z.1) (hh_bdd z.1) (abs_nonneg _) hβ
          _ = β := mul_one _)
  have hyh_int : Integrable (fun z : α × ℝ ↦ z.2 * h z.1) P := by
    refine hy_int.norm.mono'
      ((measurable_snd.mul (hh_meas.comp measurable_fst)).aestronglyMeasurable)
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh_bdd z.1)
  have hTyh_int : Integrable (fun z : α × ℝ ↦ truncBeta β z.2 * h z.1) P :=
    Integrable.of_bound
      ((((measurable_truncBeta β).comp measurable_snd).mul
        (hh_meas.comp measurable_fst)).aestronglyMeasurable)
      β (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_truncBeta_le hβ z.2) (hh_bdd z.1) (abs_nonneg _) hβ).trans_eq
          (mul_one β))
  have hm_eq : ∫ z : α × ℝ, m z.1 * h z.1 ∂P = ∫ z : α × ℝ, z.2 * h z.1 ∂P := by
    simp_rw [sub_mul] at hzero1; linarith [integral_sub hyh_int hm_int]
  have hmβ_eq : ∫ z : α × ℝ, truncRegFn P β z.1 * h z.1 ∂P =
      ∫ z : α × ℝ, truncBeta β z.2 * h z.1 ∂P := by
    simp_rw [sub_mul] at hzero2; linarith [integral_sub hTyh_int hmβ_int]
  have habs_eq : (fun z : α × ℝ ↦ |m z.1 - truncRegFn P β z.1|) =
      fun z ↦ truncRegFn P β z.1 * h z.1 - m z.1 * h z.1 := by
    ext z; dsimp [h]; split_ifs with hs
    · rw [abs_sub_comm, abs_of_nonneg hs]; ring
    · rw [abs_sub_comm, abs_of_neg (not_le.mp hs)]; ring
  have hrhs_int : Integrable (fun z : α × ℝ ↦ |truncBeta β z.2 - z.2|) P := by
    refine ((integrable_const β).add hy_int.norm).mono'
      (continuous_abs.measurable.comp
        (((measurable_truncBeta β).comp measurable_snd).sub measurable_snd)).aestronglyMeasurable
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp only [Pi.add_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_truncBeta_le hβ z.2) le_rfl)
  rw [habs_eq, integral_sub hmβ_int hm_int, hmβ_eq, hm_eq, ← integral_sub hTyh_int hyh_int]
  refine integral_mono (hTyh_int.sub hyh_int) hrhs_int fun z ↦ ?_
  calc truncBeta β z.2 * h z.1 - z.2 * h z.1 = (truncBeta β z.2 - z.2) * h z.1 := by ring
    _ ≤ |(truncBeta β z.2 - z.2) * h z.1| := le_abs_self _
    _ = |truncBeta β z.2 - z.2| * |h z.1| := abs_mul _ _
    _ ≤ |truncBeta β z.2 - z.2| * 1 := mul_le_mul_of_nonneg_left (hh_bdd z.1) (abs_nonneg _)
    _ = |truncBeta β z.2 - z.2| := mul_one _

/-- `L_2^2` discrepancy between `m(X)` and `m_β(X)` bounded by `2 β ∫ |m - m_β|`. -/
theorem integral_sq_sub_truncRegFn_le (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ β) :
    ∫ z : α × ℝ, (m z.1 - truncRegFn P β z.1) ^ 2 ∂P ≤
      2 * β * ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
  have h2b (z : α × ℝ) : |m z.1 - truncRegFn P β z.1| ≤ 2 * β :=
    ((abs_sub _ _).trans (add_le_add (hm_bdd z.1) (abs_truncRegFn_le P hβ z.1))).trans_eq
      (two_mul β).symm
  have hm1 : Integrable (fun z : α × ℝ ↦ (m z.1 - truncRegFn P β z.1) ^ 2) P :=
    Integrable.of_bound
      ((((hm_meas.sub (measurable_truncRegFn P β)).comp measurable_fst).pow_const 2)
        |>.aestronglyMeasurable)
      (4 * β ^ 2) (ae_of_all P fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h := h2b z
        nlinarith [abs_nonneg (m z.1 - truncRegFn P β z.1)])
  have hm2 : Integrable (fun z : α × ℝ ↦ |m z.1 - truncRegFn P β z.1|) P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp
        ((hm_meas.sub (measurable_truncRegFn P β)).comp measurable_fst)).aestronglyMeasurable
      (2 * β) (ae_of_all P fun z ↦ by rw [Real.norm_eq_abs, abs_abs]; exact h2b z)
  rw [← integral_const_mul]
  refine integral_mono hm1 (hm2.const_mul (2 * β)) fun z ↦ ?_
  rw [← sq_abs (m z.1 - truncRegFn P β z.1), sq]
  exact mul_le_mul_of_nonneg_right (h2b z) (abs_nonneg _)

/-- Population `L_2` error identity `∫ (g(x) - m(x))^2 dP_X = E[(g(X) - Y)^2 - (m(X) - Y)^2]`. -/
theorem l2_error_eq_pop_excess (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {c5 : ℝ} (hc5 : 0 < c5) (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∃ M : ℝ, ∀ x, |m x| ≤ M)
    (hcond : (fun z : α × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance])
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ G : ℝ, ∀ x, |g x| ≤ G) :
    ∫ x : α, (g x - m x) ^ 2 ∂(P.map Prod.fst) =
      ∫ z : α × ℝ, ((g z.1 - z.2) ^ 2 - (m z.1 - z.2) ^ 2) ∂P := by
  obtain ⟨_, hY_int⟩ := integrable_sq_of_integrable_exp_sq P hc5 hexp
  have horth := (condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero P hY_int hm_meas hm_bdd).mp hcond
  obtain ⟨M, hM⟩ := hm_bdd
  obtain ⟨G, hG⟩ := hg_bdd
  have hgm_sq : Integrable (fun x : α ↦ (g x - m x) ^ 2) (P.map Prod.fst) :=
    Integrable.of_bound ((hg_meas.sub hm_meas).pow_const 2).aestronglyMeasurable ((|G| + |M|) ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |g x - m x| ≤ |G| + |M| :=
          (abs_sub _ _).trans (add_le_add ((hG x).trans (le_abs_self G))
            ((hM x).trans (le_abs_self M)))
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1)
  have hgm_P : Integrable (fun z : α × ℝ ↦ (g z.1 - m z.1) ^ 2) P :=
    (integrable_map_measure (f := (Prod.fst : α × ℝ → α)) (g := fun x : α ↦ (g x - m x) ^ 2)
      ((hg_meas.sub hm_meas).pow_const 2).aestronglyMeasurable
      (measurable_fst (β := ℝ)).aemeasurable).mp hgm_sq
  have hcross_int : Integrable (fun z : α × ℝ ↦ 2 * ((z.2 - m z.1) * (g z.1 - m z.1))) P := by
    refine ((hY_int.norm.add (integrable_const |M|)).const_mul (2 * (|G| + |M|))).mono'
      ((measurable_const.mul ((measurable_snd.sub (hm_meas.comp measurable_fst)).mul
        ((hg_meas.comp measurable_fst).sub (hm_meas.comp measurable_fst)))).aestronglyMeasurable)
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    dsimp only [Pi.mul_apply, Pi.add_apply]
    have h1 : |z.2 - m z.1| ≤ ‖z.2‖ + |M| :=
      (abs_sub _ _).trans (add_le_add (by rw [Real.norm_eq_abs]) ((hM z.1).trans (le_abs_self M)))
    have h2 : |g z.1 - m z.1| ≤ |G| + |M| :=
      (abs_sub _ _).trans (add_le_add ((hG z.1).trans (le_abs_self G))
        ((hM z.1).trans (le_abs_self M)))
    calc 2 * (|z.2 - m z.1| * |g z.1 - m z.1|) ≤ 2 * ((‖z.2‖ + |M|) * (|G| + |M|)) := by
          gcongr
      _ = 2 * (|G| + |M|) * (‖z.2‖ + |M|) := by ring
  have hcross_zero : ∫ z : α × ℝ, 2 * ((z.2 - m z.1) * (g z.1 - m z.1)) ∂P = 0 := by
    rw [integral_const_mul, horth (fun x ↦ g x - m x) (hg_meas.sub hm_meas) ⟨|G| + |M|, fun x ↦
      (abs_sub _ _).trans (add_le_add ((hG x).trans (le_abs_self G))
        ((hM x).trans (le_abs_self M)))⟩, mul_zero]
  have hrew : (fun z : α × ℝ ↦ (g z.1 - z.2) ^ 2 - (m z.1 - z.2) ^ 2) =
      fun z ↦ (g z.1 - m z.1) ^ 2 - 2 * ((z.2 - m z.1) * (g z.1 - m z.1)) := by
    ext z; ring
  have hmap := integral_map (μ := P) (φ := (Prod.fst : α × ℝ → α))
    (f := fun x : α ↦ (g x - m x) ^ 2)
    (measurable_fst (α := α) (β := ℝ)).aemeasurable
    ((hg_meas.sub hm_meas).pow_const 2).aestronglyMeasurable
  rw [hmap, hrew, integral_sub hgm_P hcross_int, hcross_zero, sub_zero]

/-- Deterministic Step 1 bound: for any measurable `g` bounded by `β` and `m` bounded by `β`,
`|∫ (g - m)^2 dP_X - ∫ (g - m_β)^2 dP_X| ≤ 4 β ∫ |m - m_β| dP`. -/
theorem abs_l2_error_sub_trunc_le (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) {m g : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ β)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ β) :
    |∫ x : α, (g x - m x) ^ 2 ∂(P.map Prod.fst) -
        ∫ x : α, (g x - truncRegFn P β x) ^ 2 ∂(P.map Prod.fst)| ≤
      4 * β * ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
  have hm1 : Integrable (fun z : α × ℝ ↦ (g z.1 - m z.1) ^ 2) P :=
    Integrable.of_bound
      ((((hg_meas.sub hm_meas).comp measurable_fst).pow_const 2).aestronglyMeasurable) (4 * β ^ 2)
      (ae_of_all P fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h : |g z.1 - m z.1| ≤ 2 * β :=
          ((abs_sub _ _).trans (add_le_add (hg_bdd z.1) (hm_bdd z.1))).trans_eq (two_mul β).symm
        nlinarith [abs_nonneg (g z.1 - m z.1)])
  have hm2 : Integrable (fun z : α × ℝ ↦ (g z.1 - truncRegFn P β z.1) ^ 2) P :=
    Integrable.of_bound
      ((((hg_meas.sub (measurable_truncRegFn P β)).comp measurable_fst).pow_const 2)
        |>.aestronglyMeasurable)
      (4 * β ^ 2) (ae_of_all P fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h : |g z.1 - truncRegFn P β z.1| ≤ 2 * β :=
          ((abs_sub _ _).trans
            (add_le_add (hg_bdd z.1) (abs_truncRegFn_le P hβ z.1))).trans_eq (two_mul β).symm
        nlinarith [abs_nonneg (g z.1 - truncRegFn P β z.1)])
  have hm3 : Integrable (fun z : α × ℝ ↦ |m z.1 - truncRegFn P β z.1|) P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp
        ((hm_meas.sub (measurable_truncRegFn P β)).comp measurable_fst)).aestronglyMeasurable
      (2 * β) (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact ((abs_sub _ _).trans
          (add_le_add (hm_bdd z.1) (abs_truncRegFn_le P hβ z.1))).trans_eq (two_mul β).symm)
  have hmap1 := integral_map (μ := P) (φ := (Prod.fst : α × ℝ → α))
    (f := fun x : α ↦ (g x - m x) ^ 2)
    (measurable_fst (α := α) (β := ℝ)).aemeasurable
    ((hg_meas.sub hm_meas).pow_const 2).aestronglyMeasurable
  have hmap2 := integral_map (μ := P) (φ := (Prod.fst : α × ℝ → α))
    (f := fun x : α ↦ (g x - truncRegFn P β x) ^ 2)
    (measurable_fst (α := α) (β := ℝ)).aemeasurable
    ((hg_meas.sub (measurable_truncRegFn P β)).pow_const 2).aestronglyMeasurable
  rw [hmap1, hmap2]
  change |∫ z : α × ℝ, (g z.1 - m z.1) ^ 2 ∂P -
      ∫ z : α × ℝ, (g z.1 - truncRegFn P β z.1) ^ 2 ∂P| ≤ _
  rw [← integral_sub hm1 hm2]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hm1.sub hm2).abs (hm3.const_mul (4 * β)) fun z ↦ ?_
  have hfac : (g z.1 - m z.1) ^ 2 - (g z.1 - truncRegFn P β z.1) ^ 2 =
      (truncRegFn P β z.1 - m z.1) * (2 * g z.1 - m z.1 - truncRegFn P β z.1) := by ring
  rw [hfac, abs_mul, abs_sub_comm (truncRegFn P β z.1) (m z.1)]
  have h4b : |2 * g z.1 - m z.1 - truncRegFn P β z.1| ≤ 4 * β := by
    have h1 := hg_bdd z.1
    have h2 := hm_bdd z.1
    have h3 := abs_truncRegFn_le P hβ z.1
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  calc |m z.1 - truncRegFn P β z.1| * |2 * g z.1 - m z.1 - truncRegFn P β z.1| ≤
        |m z.1 - truncRegFn P β z.1| * (4 * β) :=
      mul_le_mul_of_nonneg_left h4b (abs_nonneg _)
    _ = 4 * β * |m z.1 - truncRegFn P β z.1| := by ring

/-- Deterministic Step 2 (and reverse Step 5) bound on samples satisfying `∀ i, |(z i).2| ≤ β`:
for any `g : α → ℝ` and `|m x| ≤ β`,
`|offsetEmpExcessRisk z_trunc m_β g - offsetEmpExcessRisk z m g|` depends only on the average
`L_1` discrepancy of `m` and `m_β`. -/
theorem abs_emp_trunc_diff_le (P : Measure (α × ℝ)) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (z : Fin n → α × ℝ) (hz : ∀ i : Fin n, |(z i).2| ≤ β) {m : α → ℝ} (hm_bdd : ∀ x, |m x| ≤ β)
    (g : α → ℝ) :
    |offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2)) (truncRegFn P β) g -
        offsetEmpExcessRisk z m g| ≤
      4 * β * (if n = 0 then 0 else
        (n : ℝ)⁻¹ * ∑ i : Fin n, |m (z i).1 - truncRegFn P β (z i).1|) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [offsetEmpExcessRisk_of_ne_zero hn, offsetEmpExcessRisk_of_ne_zero hn]
    simp only [hn, ↓reduceIte]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n,
          (offsetExcessLoss (truncRegFn P β) g ((z i).1, truncBeta β (z i).2) -
            offsetExcessLoss m g (z i))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * β * |m (z i).1 - truncRegFn P β (z i).1| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))
          rw [offsetExcessLoss_apply, offsetExcessLoss_apply, truncBeta_eq_self (hz i)]
          have hfac : ((g (z i).1 - (z i).2) ^ 2 - (truncRegFn P β (z i).1 - (z i).2) ^ 2) -
              ((g (z i).1 - (z i).2) ^ 2 - (m (z i).1 - (z i).2) ^ 2) =
              (m (z i).1 - truncRegFn P β (z i).1) *
                (m (z i).1 + truncRegFn P β (z i).1 - 2 * (z i).2) := by ring
          rw [hfac, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 := hm_bdd (z i).1
          have h2 := abs_truncRegFn_le P hβ (z i).1
          have h3 := hz i
          rw [abs_le] at h1 h2 h3 ⊢
          constructor <;> linarith
      _ = 4 * β * ((n : ℝ)⁻¹ * ∑ i : Fin n, |m (z i).1 - truncRegFn P β (z i).1|) := by
          rw [← Finset.mul_sum]; ring

/-- Expectation of the empirical average `|m(X_i) - m_β(X_i)|` equals `∫ |m(x) - m_β(x)| dP`. -/
theorem integral_emp_abs_sub_truncRegFn (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : 0 ≤ β) {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ β)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → α × ℝ, (n : ℝ)⁻¹ * ∑ i : Fin n, |m (z i).1 - truncRegFn P β (z i).1|
        ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let f : α × ℝ → ℝ := fun z ↦ |m z.1 - truncRegFn P β z.1|
  have hf_int_P : Integrable f P :=
    Integrable.of_bound
      (continuous_abs.measurable.comp
        ((hm_meas.sub (measurable_truncRegFn P β)).comp measurable_fst)).aestronglyMeasurable
      (2 * β) (ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact ((abs_sub _ _).trans
          (add_le_add (hm_bdd z.1) (abs_truncRegFn_le P hβ z.1))).trans_eq (two_mul β).symm)
  have hterm_int (i : Fin n) : Integrable (fun z : Fin n → α × ℝ ↦ f (z i)) μn :=
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hf_int_P
  have hterm_eq (i : Fin n) : ∫ z : Fin n → α × ℝ, f (z i) ∂μn = ∫ z : α × ℝ, f z ∂P := by
    have hmap : Measure.map (fun z : Fin n → α × ℝ ↦ z i) μn = P :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
    calc ∫ z : Fin n → α × ℝ, f (z i) ∂μn
        = ∫ w : α × ℝ, f w ∂Measure.map (fun z : Fin n → α × ℝ ↦ z i) μn :=
          (integral_map (measurable_pi_apply i).aemeasurable
            (hmap.symm ▸ hf_int_P.aestronglyMeasurable)).symm
      _ = ∫ w : α × ℝ, f w ∂P := by rw [hmap]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_mul_cancel_left₀ hn_ne _

end TruncationError

end Papers.arxiv_2210_01443

end

