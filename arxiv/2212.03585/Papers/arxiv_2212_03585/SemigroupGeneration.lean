module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.DomainDensity
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Semigroup Generation for the Linear Porous-Elastic Delay Operator (Lemma 3.1)

This module solves the resolvent system `(I - 𝒜) U = V` via Lax–Milgram on
`H¹₀(0, 1) × H¹₀(0, 1)` coupled with the integrating-factor delay transport solver, deduces
m-dissipativity of `𝒜`, and applies the Lumer–Phillips theorem together with `dense_operatorDomain`
to prove Lemma 3.1 (`\label{L:3:1}`): `𝒜` generates a strongly continuous semigroup of
contractions on `ℋ`.

## Main declarations

* `surjective_id_sub_porousElasticOperator`: surjectivity of `U ↦ (U : ℋ) - 𝒜 U` onto `ℋ`.
* `isMDissipative_porousElasticOperator`: m-dissipativity of `𝒜`.
* `exists_contractionSemigroup_porousElastic`: Lemma 3.1 (`\label{L:3:1}`).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: `\eqref{3:1a}` (`porousElasticOperator`), `\eqref{3:2}` (`operatorDomain`),
    `\eqref{3:4}`.
  - Section 3: Lemma 3.1 `\label{L:3:1}` (`exists_contractionSemigroup_porousElastic`),
    `\eqref{3:8}`–`\eqref{3:16}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalSG : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareSG : IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

private lemma ae_prod_of_ae_fst_IooSG {Q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)) :
    ∀ᵐ p ∂unitSquareMeasure, Q p := by
  let S := toMeasurable unitIntervalMeasure {x | ¬ ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)}
  have hS_null : unitIntervalMeasure S = 0 := by
    rw [measure_toMeasurable, ae_iff] at *
    exact h
  have hprod_null : unitSquareMeasure (S ×ˢ univ ∪ univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [unitSquareMeasure_def, Measure.prod_prod, hS_null, zero_mul]
    · rw [unitSquareMeasure_def, Measure.prod_prod]
      have h2 : unitIntervalMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl,
          compl_inter_self, measure_empty]
      rw [h2, mul_zero]
  rw [Filter.Eventually, mem_ae_iff]
  refine measure_mono_null (fun p hp => ?_) hprod_null
  simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_prod, mem_univ,
    and_true, true_and] at hp ⊢
  by_cases hy : p.2 ∈ Ioo (0 : ℝ) 1
  · exact Or.inl (subset_toMeasurable _ _ fun hall => hp (hall p.2 hy))
  · exact Or.inr hy

private lemma ae_uIoc_of_ae_unitIntervalSG {P : ℝ → Prop}
    (h : ∀ᵐ s ∂unitIntervalMeasure, P s) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ᵐ s, s ∈ uIoc 0 y → P s := by
  rw [uIoc_of_le hy0]
  have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), P s := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact h
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy1) h_ioc)

private lemma sq_integral_abs_le_integral_sq {f : ℝ → ℝ}
    (hix : Integrable f unitIntervalMeasure)
    (hsqx : Integrable (fun s => (f s) ^ 2) unitIntervalMeasure) :
    (∫ s in Ioo (0 : ℝ) 1, |f s|) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 1, (f s) ^ 2 := by
  have hvar : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (|f s| - ∫ t in Ioo (0 : ℝ) 1, |f t|) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  set m : ℝ := ∫ t in Ioo (0 : ℝ) 1, |f t|
  have hint_exp : ∫ s in Ioo (0 : ℝ) 1, (|f s| - m) ^ 2 =
      (∫ s in Ioo (0 : ℝ) 1, (f s) ^ 2) - m ^ 2 := by
    let f1 : ℝ → ℝ := fun s => (f s) ^ 2
    let f2 : ℝ → ℝ := fun s => -(2 * m * ‖f s‖)
    let f3 : ℝ → ℝ := fun _ => m ^ 2
    have hcongr : (fun s => (|f s| - m) ^ 2) =ᵐ[unitIntervalMeasure]
        fun s => f1 s + (f2 s + f3 s) :=
      ae_of_all _ fun s => by
        dsimp only [f1, f2, f3]
        simp only [Real.norm_eq_abs, sub_sq, sq_abs]
        ring
    have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (|f s| - m) ^ 2 =
        ∫ s, (f1 s + (f2 s + f3 s)) ∂unitIntervalMeasure :=
      integral_congr_ae hcongr
    have hi2 : Integrable f2 unitIntervalMeasure := (hix.norm.const_mul (2 * m)).neg
    have hi3 : Integrable f3 unitIntervalMeasure := integrable_const (m ^ 2)
    have hi23 : Integrable (fun s => f2 s + f3 s) unitIntervalMeasure := hi2.add hi3
    rw [hint_eq]
    rw [integral_add hsqx hi23, integral_add hi2 hi3]
    dsimp only [f1, f2, f3]
    rw [integral_neg, integral_const_mul, integral_const,
      Measure.real, unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    simp only [Real.norm_eq_abs]
    change (∫ s in Ioo (0 : ℝ) 1, (f s) ^ 2) + (-(2 * m * m) + m ^ 2) = _
    ring
  linarith

/-! ### Section 1: Integrating-factor solver for the delay transport equation -/

private lemma ode_exp_primitive_identity (τ c₀ : ℝ) (h : L2Space) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let P : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, Real.exp (τ * s) * h s
    let g : ℝ → ℝ := fun r => Real.exp (-τ * r) * (c₀ + τ * P r)
    g y = c₀ + ∫ r in (0 : ℝ)..y, (τ * h r - τ * g r) := by
  intro P g
  have hint_h : IntegrableOn h (Ioo (0 : ℝ) 1) := (Lp.memLp h).integrable (by norm_num)
  have hint_eh : IntegrableOn (fun s => Real.exp (τ * s) * h s) (Ioo (0 : ℝ) 1) :=
    (hint_h.norm.const_mul (Real.exp |τ|)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hint_h.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle : τ * s ≤ |τ| := by
          calc τ * s ≤ |τ * s| := le_abs_self _
            _ = |τ| * |s| := abs_mul _ _
            _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
                (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩) (abs_nonneg _)
            _ = |τ| := mul_one _
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _))
  have hint_P : IntervalIntegrable (fun s => Real.exp (τ * s) * h s) volume 0 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy0]
    exact hint_eh.mono_set (Ioo_subset_Ioo_right hy1)
  have hP_cont : ContinuousOn P (Icc 0 1) := by
    simpa [P] using TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hint_eh (left_mem_Icc.2 zero_le_one)
  have hg_int : IntervalIntegrable g volume 0 y := by
    have hcont_exp : ContinuousOn (fun r => Real.exp (-τ * r)) (Icc 0 y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont_P : ContinuousOn (fun r => c₀ + τ * P r) (Icc 0 y) :=
      continuousOn_const.add (continuousOn_const.mul (hP_cont.mono (Icc_subset_Icc_right hy1)))
    exact (hcont_exp.mul hcont_P).intervalIntegrable_of_Icc hy0
  have hint_hy : IntervalIntegrable h volume 0 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy0]
    exact hint_h.mono_set (Ioo_subset_Ioo_right hy1)
  let φ : ℝ → ℝ := fun r => Real.exp (-τ * r)
  have hφ : ContDiff ℝ 1 φ := by unfold φ; fun_prop
  have hφ_deriv : ∀ r : ℝ, deriv φ r = -τ * Real.exp (-τ * r) := by
    intro r
    have hd : HasDerivAt φ (-τ * Real.exp (-τ * r)) r := by
      simpa [φ, mul_comm] using ((hasDerivAt_id r).const_mul (-τ)).exp
    exact hd.deriv
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
    hy0 hφ hint_P
  have hprod_id : ∀ r : ℝ, φ r • (Real.exp (τ * r) * h r) = h r := by
    intro r
    dsimp only [φ]
    rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    have hexp0 : -τ * r + τ * r = 0 := by ring
    rw [hexp0, Real.exp_zero, one_mul]
  have hint_prod : ∫ r in (0 : ℝ)..y, φ r • (Real.exp (τ * r) * h r) = ∫ r in (0 : ℝ)..y, h r :=
    intervalIntegral.integral_congr fun r _ => hprod_id r
  have hint_exp : ∫ r in (0 : ℝ)..y, (-τ * Real.exp (-τ * r) * c₀) =
      Real.exp (-τ * y) * c₀ - c₀ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (by
        have hd : HasDerivAt (fun t => Real.exp (-τ * t) * c₀) (-τ * Real.exp (-τ * r) * c₀) r := by
          simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-τ)).exp).mul_const c₀
        exact hd))
      ((by fun_prop : Continuous fun r : ℝ => -τ * Real.exp (-τ * r) * c₀).intervalIntegrable 0 y)
    simpa using hftc
  have hsplit : ∫ r in (0 : ℝ)..y, (τ * h r - τ * g r) =
      τ * (∫ r in (0 : ℝ)..y, h r) + (∫ r in (0 : ℝ)..y, (-τ * Real.exp (-τ * r) * c₀)) +
        τ * (∫ r in (0 : ℝ)..y, deriv φ r • P r) := by
    have heq : (fun r => τ * h r - τ * g r) =
        fun r => (τ * h r + (-τ * Real.exp (-τ * r) * c₀)) + τ * (deriv φ r • P r) := by
      ext r; rw [hφ_deriv r]; dsimp only [g]; rw [smul_eq_mul]; ring
    rw [heq]
    have i1 : IntervalIntegrable (fun r => τ * h r) volume 0 y := hint_hy.const_mul τ
    have i2 : IntervalIntegrable (fun r => -τ * Real.exp (-τ * r) * c₀) volume 0 y :=
      (by fun_prop : Continuous fun r : ℝ => -τ * Real.exp (-τ * r) * c₀).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun r => τ * (deriv φ r • P r)) volume 0 y := by
      have heq3 : (fun r => τ * (deriv φ r • P r)) =
          fun r => (-τ) * (Real.exp (-τ * r) * (τ * P r)) := by
        ext r; rw [hφ_deriv r, smul_eq_mul]; ring
      rw [heq3]
      have hg_sub : (fun r => Real.exp (-τ * r) * (τ * P r)) =
          fun r => g r - Real.exp (-τ * r) * c₀ := by
        ext r; dsimp only [g]; ring
      change IntervalIntegrable (fun r => (-τ) * ((fun r => Real.exp (-τ * r) * (τ * P r)) r))
        volume 0 y
      rw [hg_sub]
      exact (hg_int.sub ((by fun_prop : Continuous fun r : ℝ =>
        Real.exp (-τ * r) * c₀).intervalIntegrable _ _)).const_mul (-τ)
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, hint_exp, hibp, hint_prod]
  dsimp only [g, φ, P]
  simp only [smul_eq_mul]
  ring

private lemma exists_delayResolventBoundary (τ : ℝ) (f5 : L2SquareSpace) :
    ∃ zB : L2Space,
      ∀ᵐ x ∂unitIntervalMeasure,
        zB x = τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s) := by
  let mf5 := (Lp.aestronglyMeasurable f5).mk f5
  let g_mk : ℝ → ℝ := fun x => τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * mf5 (x, s)
  have hm_meas : StronglyMeasurable g_mk := by
    have hprod : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-τ * (1 - q.2)) * mf5 q) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_snd))).stronglyMeasurable.mul
        (Lp.aestronglyMeasurable f5).stronglyMeasurable_mk
    exact stronglyMeasurable_const.mul (hprod.integral_prod_right' (ν := unitIntervalMeasure))
  have hf5_sq : Integrable (fun p : ℝ × ℝ => (f5 p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f5).norm.integrable_sq
  have hf5_int : Integrable (fun p : ℝ × ℝ => f5 p) unitSquareMeasure :=
    (Lp.memLp f5).integrable (by norm_num)
  have hae_m : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f5 (x, y) = mf5 (x, y) := by
    have hae := (Lp.aestronglyMeasurable f5).ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hae
  have hsq_x : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (f5 (x, y)) ^ 2) unitIntervalMeasure := hf5_sq.prod_right_ae
  have hi_x : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => f5 (x, y)) unitIntervalMeasure := hf5_int.prod_right_ae
  have hmem : MemLp g_mk 2 unitIntervalMeasure := by
    let B : ℝ → ℝ := fun x => τ ^ 2 * Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2
    have hB_int : Integrable B unitIntervalMeasure := by
      exact hf5_sq.integral_prod_left.const_mul _
    rw [memLp_two_iff_integrable_sq hm_meas.aestronglyMeasurable]
    refine hB_int.mono' (hm_meas.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hae_m, hsq_x, hi_x] with x hmx hsqx hix
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have heq_int : (∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * mf5 (x, s)) =
        ∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s) := by
      refine integral_congr_ae ?_
      filter_upwards [hmx] with s hs; rw [hs]
    dsimp only [g_mk, B]
    rw [heq_int, mul_pow]
    have habs : |∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)| ≤
        Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)| := by
      have hint_bnd : Integrable (fun s => Real.exp |τ| * |f5 (x, s)|) unitIntervalMeasure :=
        hix.norm.const_mul _
      have hexp_le : ∀ s ∈ Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) ≤ Real.exp |τ| := by
        intro s hs
        apply Real.exp_le_exp.mpr
        calc -τ * (1 - s) ≤ |-τ * (1 - s)| := le_abs_self _
          _ = |τ| * |1 - s| := by rw [abs_mul, abs_neg]
          _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩) (abs_nonneg _)
          _ = |τ| := mul_one _
      calc |∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)|
          ≤ ∫ s in Ioo (0 : ℝ) 1, |Real.exp (-τ * (1 - s)) * f5 (x, s)| := by
            simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (fun s => Real.exp (-τ * (1 - s)) * f5 (x, s)) :
                ‖∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)‖ ≤
                  ∫ s in Ioo (0 : ℝ) 1, ‖Real.exp (-τ * (1 - s)) * f5 (x, s)‖)
        _ ≤ ∫ s in Ioo (0 : ℝ) 1, Real.exp |τ| * |f5 (x, s)| :=
            integral_mono_ae
              (hint_bnd.mono'
                (((Real.continuous_exp.comp
                  (continuous_const.mul
                    (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
                  hix.aestronglyMeasurable).norm)
                (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul_of_nonneg_right (hexp_le s hs) (abs_nonneg _)))
              hint_bnd
              (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
                dsimp only
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (hexp_le s hs) (abs_nonneg _))
        _ = Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)| := integral_const_mul _ _
    have hcs := sq_integral_abs_le_integral_sq hix hsqx
    have hsq1 : (∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)) ^ 2 ≤
        (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hexp2 : (Real.exp |τ|) ^ 2 = Real.exp (2 * |τ|) := by
      rw [sq, ← Real.exp_add, two_mul]
    calc τ ^ 2 * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)) ^ 2
        ≤ τ ^ 2 * ((Real.exp |τ|) ^ 2 * (∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) ^ 2) := by
          have hmul : (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) ^ 2 =
              (Real.exp |τ|) ^ 2 * (∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) ^ 2 := mul_pow _ _ 2
          gcongr
          exact hsq1.trans_eq hmul
      _ ≤ τ ^ 2 * (Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2) := by
          rw [hexp2]; gcongr
      _ = τ ^ 2 * Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2 := by ring
  refine ⟨hmem.toLp g_mk, ?_⟩
  filter_upwards [hmem.coeFn_toLp, hae_m] with x hx hmx
  rw [hx]
  dsimp only [g_mk]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hmx] with s hs; rw [hs]

private lemma exists_delayResolvent (τ : ℝ) (z0 : L2Space) (f5 : L2SquareSpace) (zB : L2Space)
    (hzB_ae : ∀ᵐ x ∂unitIntervalMeasure,
      zB x = τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-τ * (1 - s)) * f5 (x, s)) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧
      delayDerivY z = τ • f5 - τ • z ∧
      delayTraceZero z = z0 ∧
      delayTraceOne z = Real.exp (-τ) • z0 + zB := by
  let mz0 := (Lp.aestronglyMeasurable z0).mk z0
  let mf5 := (Lp.aestronglyMeasurable f5).mk f5
  let K : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    if q.2 < q.1.2 then Real.exp (-τ * (q.1.2 - q.2)) * mf5 (q.1.1, q.2) else 0
  have hK_meas : StronglyMeasurable K := by
    refine StronglyMeasurable.ite
      (isOpen_lt continuous_snd (continuous_snd.comp continuous_fst)).measurableSet ?_
      stronglyMeasurable_const
    exact (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_snd.comp continuous_fst).sub
        continuous_snd))).stronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f5).stronglyMeasurable_mk.comp_measurable
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let g_mk : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-τ * p.2) * mz0 p.1 + τ * ∫ s in Ioo (0 : ℝ) 1, K (p, s)
  have hg_mk_meas : StronglyMeasurable g_mk := by
    have h1 : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-τ * p.2) * mz0 p.1) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)).stronglyMeasurable.mul
        ((Lp.aestronglyMeasurable z0).stronglyMeasurable_mk.comp_measurable measurable_fst)
    exact h1.add (stronglyMeasurable_const.mul
      (hK_meas.integral_prod_right' (ν := unitIntervalMeasure)))
  have hf5_sq : Integrable (fun p : ℝ × ℝ => (f5 p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f5).norm.integrable_sq
  have hf5_int : Integrable (fun p : ℝ × ℝ => f5 p) unitSquareMeasure :=
    (Lp.memLp f5).integrable (by norm_num)
  have hae_mf5 : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f5 (x, y) = mf5 (x, y) := by
    have hae := (Lp.aestronglyMeasurable f5).ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hae
  have hsq_x : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (f5 (x, y)) ^ 2) unitIntervalMeasure := hf5_sq.prod_right_ae
  have hi_x : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => f5 (x, y)) unitIntervalMeasure := hf5_int.prod_right_ae
  let B : ℝ → ℝ := fun x =>
    2 * Real.exp (2 * |τ|) * (z0 x) ^ 2 +
      2 * τ ^ 2 * Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2
  have hB_int : Integrable B unitIntervalMeasure := by
    have hz0_sq : Integrable (fun x => (z0 x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z0).norm.integrable_sq
    exact (hz0_sq.const_mul _).add (hf5_sq.integral_prod_left.const_mul _)
  have hg_memLp : MemLp g_mk 2 unitSquareMeasure := by
    rw [memLp_two_iff_integrable_sq hg_mk_meas.aestronglyMeasurable]
    have hB_prod : Integrable (fun p : ℝ × ℝ => B p.1) unitSquareMeasure := by
      rw [unitSquareMeasure_def]; exact hB_int.comp_fst (ν := unitIntervalMeasure)
    refine hB_prod.mono' (hg_mk_meas.aestronglyMeasurable.pow 2) ?_
    refine ae_prod_of_ae_fst_IooSG ?_
    filter_upwards [(Lp.aestronglyMeasurable z0).ae_eq_mk, hae_mf5, hi_x, hsq_x] with
      x hz0x hmx hix hsqx y hyIoo
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hprim_eq : (∫ s in Ioo (0 : ℝ) 1, K ((x, y), s)) =
        ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s) := by
      dsimp only [K]
      set Sy : Set ℝ := {s : ℝ | s < y}
      have hSy : MeasurableSet Sy := (isOpen_lt continuous_id continuous_const).measurableSet
      have hsub : Ioo (0 : ℝ) y = Sy ∩ Ioo (0 : ℝ) 1 := by
        ext s
        simp only [Sy, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2, h.1, h.2.trans hyIoo.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
      have hind : (fun s => if s < y then Real.exp (-τ * (y - s)) * mf5 (x, s) else 0) =
          Sy.indicator (fun s => Real.exp (-τ * (y - s)) * mf5 (x, s)) := by
        ext s; simp only [Sy, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hind, integral_indicator hSy, Measure.restrict_restrict hSy, ← hsub]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right hyIoo.2.le) hmx] with s hs
      rw [hs]
    have h1 : |Real.exp (-τ * y) * mz0 x| ≤ Real.exp |τ| * |z0 x| := by
      change |Real.exp (-τ * y) * (Lp.aestronglyMeasurable z0).mk z0 x| ≤ Real.exp |τ| * |z0 x|
      rw [← hz0x, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : -τ * y ≤ |τ| := by
        calc -τ * y ≤ |-τ * y| := le_abs_self _
          _ = |τ| * |y| := by rw [abs_mul, abs_neg]
          _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hyIoo.1], hyIoo.2.le⟩) (abs_nonneg _)
          _ = |τ| := mul_one _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _)
    have h2 : |∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| ≤
        Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)| := by
      have hexp_le : ∀ s ∈ Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) ≤ Real.exp |τ| := by
        intro s hs
        apply Real.exp_le_exp.mpr
        calc -τ * (y - s) ≤ |-τ * (y - s)| := le_abs_self _
          _ = |τ| * |y - s| := by rw [abs_mul, abs_neg]
          _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hs.2, hyIoo.2], by linarith [hs.1, hyIoo.2]⟩)
              (abs_nonneg _)
          _ = |τ| := mul_one _
      have hix_on : IntegrableOn (fun s => f5 (x, s)) (Ioo (0 : ℝ) 1) := hix
      have hix_norm_on : IntegrableOn (fun s => ‖f5 (x, s)‖) (Ioo (0 : ℝ) 1) := hix_on.norm
      have hint_sub : Integrable (fun s => Real.exp (-τ * (y - s)) * f5 (x, s))
          (volume.restrict (Ioo (0 : ℝ) y)) :=
        (hix_norm_on.mono_set (Ioo_subset_Ioo_right hyIoo.2.le)).const_mul
          (Real.exp |τ|) |>.mono'
          (((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            (hix_on.mono_set (Ioo_subset_Ioo_right hyIoo.2.le)).aestronglyMeasurable))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (hexp_le s hs) (abs_nonneg _))
      calc |∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)|
          ≤ ∫ s in Ioo (0 : ℝ) y, |Real.exp (-τ * (y - s)) * f5 (x, s)| := by
            simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (fun s => Real.exp (-τ * (y - s)) * f5 (x, s)) :
                ‖∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)‖ ≤
                  ∫ s in Ioo (0 : ℝ) y, ‖Real.exp (-τ * (y - s)) * f5 (x, s)‖)
        _ ≤ ∫ s in Ioo (0 : ℝ) y, Real.exp |τ| * |f5 (x, s)| :=
            integral_mono_ae hint_sub.norm
              ((hix_norm_on.mono_set (Ioo_subset_Ioo_right hyIoo.2.le)).const_mul _)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
                dsimp only
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_right (hexp_le s hs) (abs_nonneg _))
        _ ≤ ∫ s in Ioo (0 : ℝ) 1, Real.exp |τ| * |f5 (x, s)| :=
            setIntegral_mono_set (hix.norm.const_mul _) (ae_of_all _ fun _ => by positivity)
              (ae_of_all _ fun s hs => ⟨hs.1, hs.2.trans hyIoo.2⟩)
        _ = Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)| := integral_const_mul _ _
    have hcs := sq_integral_abs_le_integral_sq hix hsqx
    dsimp only [g_mk, B]
    rw [hprim_eq]
    have htri : |Real.exp (-τ * y) * mz0 x +
        τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| ≤
        Real.exp |τ| * |z0 x| + |τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) := by
      have habs_tau : |τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| =
          |τ| * |∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| := abs_mul _ _
      calc |Real.exp (-τ * y) * mz0 x +
            τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)|
          ≤ |Real.exp (-τ * y) * mz0 x| +
              |τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| := abs_add_le _ _
        _ = |Real.exp (-τ * y) * mz0 x| +
              |τ| * |∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)| := by
            rw [habs_tau]
        _ ≤ Real.exp |τ| * |z0 x| +
              |τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have hsq1 : (Real.exp (-τ * y) * mz0 x +
        τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)) ^ 2 ≤
        (Real.exp |τ| * |z0 x| + |τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq2 :
        (Real.exp |τ| * |z0 x| +
          |τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|)) ^ 2 ≤
        2 * (Real.exp |τ| * |z0 x|) ^ 2 +
          2 * (|τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp |τ| * |z0 x| -
        |τ| * (Real.exp |τ| * ∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|))]
    have hexp2 : (Real.exp |τ|) ^ 2 = Real.exp (2 * |τ|) := by
      rw [sq, ← Real.exp_add, two_mul]
    calc (Real.exp (-τ * y) * mz0 x +
          τ * ∫ s in Ioo (0 : ℝ) y, Real.exp (-τ * (y - s)) * f5 (x, s)) ^ 2
        ≤ 2 * ((Real.exp |τ|) ^ 2 * |z0 x| ^ 2) +
            2 * (|τ| ^ 2 * ((Real.exp |τ|) ^ 2 * (∫ s in Ioo (0 : ℝ) 1, |f5 (x, s)|) ^ 2)) := by
          refine hsq1.trans (hsq2.trans_eq ?_); ring
      _ ≤ 2 * (Real.exp (2 * |τ|) * (z0 x) ^ 2) +
            2 * (τ ^ 2 * (Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2)) := by
          rw [hexp2, sq_abs, sq_abs]; gcongr
      _ = 2 * Real.exp (2 * |τ|) * (z0 x) ^ 2 +
            2 * τ ^ 2 * Real.exp (2 * |τ|) * ∫ s in Ioo (0 : ℝ) 1, (f5 (x, s)) ^ 2 := by ring
  let z : L2SquareSpace := hg_memLp.toLp g_mk
  let z1 : L2Space := Real.exp (-τ) • z0 + zB
  have hg_xy_all : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1,
      g_mk (x, y) = Real.exp (-τ * y) *
        (mz0 x + τ * ∫ s in (0 : ℝ)..y, Real.exp (τ * s) * f5 (x, s)) := by
    filter_upwards [hae_mf5] with x hmx y hyIoo
    have hprim_eq : (∫ s in Ioo (0 : ℝ) 1, K ((x, y), s)) =
        ∫ s in (0 : ℝ)..y, Real.exp (-τ * (y - s)) * f5 (x, s) := by
      dsimp only [K]
      set Sy : Set ℝ := {s : ℝ | s < y}
      have hSy : MeasurableSet Sy := (isOpen_lt continuous_id continuous_const).measurableSet
      have hsub : Ioo (0 : ℝ) y = Sy ∩ Ioo (0 : ℝ) 1 := by
        ext s
        simp only [Sy, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2, h.1, h.2.trans hyIoo.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
      have hind : (fun s => if s < y then Real.exp (-τ * (y - s)) * mf5 (x, s) else 0) =
          Sy.indicator (fun s => Real.exp (-τ * (y - s)) * mf5 (x, s)) := by
        ext s; simp only [Sy, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hind, integral_indicator hSy, Measure.restrict_restrict hSy, ← hsub,
        intervalIntegral.integral_of_le hyIoo.1.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right hyIoo.2.le) hmx] with s hs
      rw [hs]
    have hfactor : (∫ s in (0 : ℝ)..y, Real.exp (-τ * (y - s)) * f5 (x, s)) =
        Real.exp (-τ * y) * ∫ s in (0 : ℝ)..y, Real.exp (τ * s) * f5 (x, s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    dsimp only [g_mk]
    rw [hprim_eq, hfactor]
    ring
  have hz_xy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = Real.exp (-τ * y) *
        (z0 x + τ * ∫ s in (0 : ℝ)..y, Real.exp (τ * s) * f5 (x, s)) := by
    have hprod := hg_memLp.coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_prod hprod, (Lp.aestronglyMeasurable z0).ae_eq_mk,
      hg_xy_all] with x hx hz0x hgx
    have hy_mem : ∀ᵐ y ∂unitIntervalMeasure, y ∈ Ioo (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hx, hy_mem] with y hy hyIoo
    rw [hy, hgx y hyIoo]
    change Real.exp (-τ * y) * ((Lp.aestronglyMeasurable z0).mk z0 x + _) =
      Real.exp (-τ * y) * (z0 x + _)
    rw [← hz0x]
  have hsub_ae : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      (τ • f5 - τ • z) (x, y) = τ * f5 (x, y) - τ * z (x, y) := by
    have hprod := Lp.coeFn_sub (τ • f5) (τ • z)
    have hsm1 := Lp.coeFn_smul τ f5
    have hsm2 := Lp.coeFn_smul τ z
    filter_upwards [Measure.ae_ae_of_ae_prod hprod, Measure.ae_ae_of_ae_prod hsm1,
      Measure.ae_ae_of_ae_prod hsm2] with x a1 a2 a3
    filter_upwards [a1, a2, a3] with y b1 b2 b3
    rw [b1, Pi.sub_apply, b2, b3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1_gm : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1,
      g_mk (x, y) = mz0 x + ∫ s in (0 : ℝ)..y, (τ • f5 - τ • z) (x, s) := by
    filter_upwards [hg_xy_all, hz_xy, hsub_ae, hsq_x, hae_mf5,
      (Lp.aestronglyMeasurable z0).ae_eq_mk] with x hgx hzx hsubx hsqx hmx hz0x
    have hmeas_x : AEStronglyMeasurable (fun s => f5 (x, s)) unitIntervalMeasure := by
      have hm : StronglyMeasurable (fun s : ℝ => mf5 (x, s)) :=
        (Lp.aestronglyMeasurable f5).stronglyMeasurable_mk.comp_measurable
          (measurable_const.prodMk measurable_id)
      exact hm.aestronglyMeasurable.congr (hmx.mono fun _ hy => hy.symm)
    have hmem_x : MemLp (fun s => f5 (x, s)) 2 unitIntervalMeasure := by
      rw [memLp_two_iff_integrable_sq hmeas_x]; exact hsqx
    let fxL2 : L2Space := hmem_x.toLp (fun s => f5 (x, s))
    have hy_mem : ∀ᵐ y ∂unitIntervalMeasure, y ∈ Ioo (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Ioo
    intro y hyIoo
    have hint_f : ∫ s in (0 : ℝ)..y, Real.exp (τ * s) * f5 (x, s) =
        ∫ s in (0 : ℝ)..y, Real.exp (τ * s) * fxL2 s :=
      intervalIntegral.integral_congr_ae
        ((ae_uIoc_of_ae_unitIntervalSG hmem_x.coeFn_toLp hyIoo.1.le hyIoo.2.le).mono
          fun _ hs hr => by rw [hs hr])
    have hint_rhs : ∫ s in (0 : ℝ)..y, (τ • f5 - τ • z) (x, s) =
        ∫ s in (0 : ℝ)..y, (τ * fxL2 s - τ * (Real.exp (-τ * s) *
          (mz0 x + τ * ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_all : ∀ᵐ s ∂unitIntervalMeasure,
          (τ • f5 - τ • z) (x, s) = τ * fxL2 s - τ * (Real.exp (-τ * s) *
            (mz0 x + τ * ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r)) := by
        filter_upwards [hsubx, hzx, hmem_x.coeFn_toLp, hy_mem] with s hs1 hs2 hs3 hsIoo
        have hint_sr : ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * f5 (x, r) =
            ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r :=
          intervalIntegral.integral_congr_ae
            ((ae_uIoc_of_ae_unitIntervalSG hmem_x.coeFn_toLp hsIoo.1.le hsIoo.2.le).mono
              fun _ hr hr' => by rw [hr hr'])
        rw [hs1, hs2, hs3, hint_sr]
        dsimp only [mz0]
        rw [hz0x]
      exact ae_uIoc_of_ae_unitIntervalSG h_all hyIoo.1.le hyIoo.2.le
    rw [hgx y hyIoo, hint_f, hint_rhs]
    exact ode_exp_primitive_identity τ (mz0 x) fxL2 hyIoo.1.le hyIoo.2.le
  have h1 : ∀ᵐ p ∂unitSquareMeasure,
      z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, (τ • f5 - τ • z) (p.1, s) := by
    have hfst_z0 : ∀ᵐ p ∂unitSquareMeasure, z0 p.1 = mz0 p.1 :=
      ae_prod_of_ae_fst_IooSG (Q := fun p => z0 p.1 = mz0 p.1)
        ((Lp.aestronglyMeasurable z0).ae_eq_mk.mono fun _ hx _ _ => hx)
    have h1_prod := ae_prod_of_ae_fst_IooSG
      (Q := fun p => g_mk p = mz0 p.1 + ∫ s in (0 : ℝ)..p.2, (τ • f5 - τ • z) (p.1, s)) h1_gm
    filter_upwards [hg_memLp.coeFn_toLp, hfst_z0, h1_prod] with p hpz hpz0 hp1
    rw [hpz, hpz0]
    exact hp1
  have h2 : ∀ᵐ x ∂unitIntervalMeasure,
      z1 x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), (τ • f5 - τ • z) (x, s) := by
    filter_upwards [hz_xy, hsub_ae, hsq_x, hae_mf5, hzB_ae,
      Lp.coeFn_add (Real.exp (-τ) • z0) zB, Lp.coeFn_smul (Real.exp (-τ)) z0] with
      x hzx hsubx hsqx hmx hbx hz1_add hz1_smul
    have hmeas_x : AEStronglyMeasurable (fun s => f5 (x, s)) unitIntervalMeasure := by
      have hm : StronglyMeasurable (fun s : ℝ => mf5 (x, s)) :=
        (Lp.aestronglyMeasurable f5).stronglyMeasurable_mk.comp_measurable
          (measurable_const.prodMk measurable_id)
      exact hm.aestronglyMeasurable.congr (hmx.mono fun _ hy => hy.symm)
    have hmem_x : MemLp (fun s => f5 (x, s)) 2 unitIntervalMeasure := by
      rw [memLp_two_iff_integrable_sq hmeas_x]; exact hsqx
    let fxL2 : L2Space := hmem_x.toLp (fun s => f5 (x, s))
    have hint_rhs : ∫ s in (0 : ℝ)..(1 : ℝ), (τ • f5 - τ • z) (x, s) =
        ∫ s in (0 : ℝ)..(1 : ℝ), (τ * fxL2 s - τ * (Real.exp (-τ * s) *
          (z0 x + τ * ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_all : ∀ᵐ s ∂unitIntervalMeasure,
          (τ • f5 - τ • z) (x, s) = τ * fxL2 s - τ * (Real.exp (-τ * s) *
            (z0 x + τ * ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r)) := by
        filter_upwards [hsubx, hzx, hmem_x.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
          s hs1 hs2 hs3 hsIoo
        have hint_sr : ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * f5 (x, r) =
            ∫ r in (0 : ℝ)..s, Real.exp (τ * r) * fxL2 r :=
          intervalIntegral.integral_congr_ae
            ((ae_uIoc_of_ae_unitIntervalSG hmem_x.coeFn_toLp hsIoo.1.le hsIoo.2.le).mono
              fun _ hr hr' => by rw [hr hr'])
        rw [hs1, hs2, hs3, hint_sr]
      exact ae_uIoc_of_ae_unitIntervalSG h_all zero_le_one le_rfl
    have h_ode1 := ode_exp_primitive_identity τ (z0 x) fxL2 zero_le_one le_rfl
    dsimp only at h_ode1
    rw [mul_one] at h_ode1
    have hfactor1 : (∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (-τ * (1 - s)) * f5 (x, s)) =
        Real.exp (-τ) * ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (τ * s) * fxL2 s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_unitIntervalSG hmem_x.coeFn_toLp zero_le_one le_rfl] with s hs
      intro hsIoo
      rw [hs hsIoo, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hz1_val : z1 x = Real.exp (-τ) * (z0 x +
        τ * ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (τ * s) * fxL2 s) := by
      dsimp only [z1]
      rw [hz1_add, Pi.add_apply, hz1_smul, Pi.smul_apply, smul_eq_mul, hbx,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hfactor1]
      ring
    rw [hz1_val, hint_rhs, ← h_ode1]
  obtain ⟨hzy_eq, hz0_eq, hz1_eq⟩ := delayDerivY_eq_of_spec h1 h2
  exact ⟨z, (isH1Delay_iff z).mpr ⟨τ • f5 - τ • z, z0, z1, h1, h2⟩, hzy_eq, hz0_eq, hz1_eq⟩

/-! ### Section 2: Lax–Milgram elliptic system, m-dissipativity, and Lemma 3.1 -/

private abbrev H10Pair : Type := WithLp 2 (H10Space × H10Space)

private def ellipticResolventRaw (ρ μ δ ξ b κ : ℝ) (P Q : H10Pair) : ℝ :=
  let u := P.ofLp.1; let φ := P.ofLp.2
  let u' := Q.ofLp.1; let φ' := Q.ofLp.2
  ∫ x in Ioo (0 : ℝ) 1,
    (μ * h10Deriv u x * h10Deriv u' x +
      b * (h10Deriv u x * h10Val φ' x + h10Deriv u' x * h10Val φ x) +
      ξ * h10Val φ x * h10Val φ' x + δ * h10Deriv φ x * h10Deriv φ' x +
      ρ * h10Val u x * h10Val u' x + κ * h10Val φ x * h10Val φ' x)

private lemma ellipticResolventRaw_bound (ρ μ δ ξ b κ : ℝ) (P Q : H10Pair) :
    |ellipticResolventRaw ρ μ δ ξ b κ P Q| ≤
      (|μ| + 2 * |b| + |ξ| + |δ| + |ρ| + |κ|) * ‖P‖ * ‖Q‖ := by
  dsimp only [ellipticResolventRaw]
  let u := P.ofLp.1; let φ := P.ofLp.2
  let u' := Q.ofLp.1; let φ' := Q.ofLp.2
  have hP_sq : ‖u‖ ^ 2 + ‖φ‖ ^ 2 = ‖P‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 P).symm
  have hQ_sq : ‖u'‖ ^ 2 + ‖φ'‖ ^ 2 = ‖Q‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 Q).symm
  have hdu : ‖h10Deriv u‖ ≤ ‖P‖ := by
    have h1 : ‖h10Deriv u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h := h10_norm_sq_eq u; linarith [sq_nonneg ‖h10Val u‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hP_sq, sq_nonneg ‖φ‖])
  have hu : ‖h10Val u‖ ≤ ‖P‖ := by
    have h1 : ‖h10Val u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h := h10_norm_sq_eq u; linarith [sq_nonneg ‖h10Deriv u‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hP_sq, sq_nonneg ‖φ‖])
  have hdφ : ‖h10Deriv φ‖ ≤ ‖P‖ := by
    have h1 : ‖h10Deriv φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      have h := h10_norm_sq_eq φ; linarith [sq_nonneg ‖h10Val φ‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hP_sq, sq_nonneg ‖u‖])
  have hφ : ‖h10Val φ‖ ≤ ‖P‖ := by
    have h1 : ‖h10Val φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      have h := h10_norm_sq_eq φ; linarith [sq_nonneg ‖h10Deriv φ‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hP_sq, sq_nonneg ‖u‖])
  have hdu' : ‖h10Deriv u'‖ ≤ ‖Q‖ := by
    have h1 : ‖h10Deriv u'‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
      have h := h10_norm_sq_eq u'; linarith [sq_nonneg ‖h10Val u'‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hQ_sq, sq_nonneg ‖φ'‖])
  have hu' : ‖h10Val u'‖ ≤ ‖Q‖ := by
    have h1 : ‖h10Val u'‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
      have h := h10_norm_sq_eq u'; linarith [sq_nonneg ‖h10Deriv u'‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hQ_sq, sq_nonneg ‖φ'‖])
  have hdφ' : ‖h10Deriv φ'‖ ≤ ‖Q‖ := by
    have h1 : ‖h10Deriv φ'‖ ^ 2 ≤ ‖φ'‖ ^ 2 := by
      have h := h10_norm_sq_eq φ'; linarith [sq_nonneg ‖h10Val φ'‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hQ_sq, sq_nonneg ‖u'‖])
  have hφ' : ‖h10Val φ'‖ ≤ ‖Q‖ := by
    have h1 : ‖h10Val φ'‖ ^ 2 ≤ ‖φ'‖ ^ 2 := by
      have h := h10_norm_sq_eq φ'; linarith [sq_nonneg ‖h10Deriv φ'‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [h1, hQ_sq, sq_nonneg ‖u'‖])
  have hl2_inner : ∀ f g : L2Space, |∫ x in Ioo (0 : ℝ) 1, f x * g x| ≤ ‖f‖ * ‖g‖ := by
    intro f g
    have heq : ⟪f, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, f x * g x := by
      rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
    rw [← heq]
    exact abs_real_inner_le_norm f g
  have hsplit : (∫ x in Ioo (0 : ℝ) 1,
      (μ * h10Deriv u x * h10Deriv u' x +
        b * (h10Deriv u x * h10Val φ' x + h10Deriv u' x * h10Val φ x) +
        ξ * h10Val φ x * h10Val φ' x + δ * h10Deriv φ x * h10Deriv φ' x +
        ρ * h10Val u x * h10Val u' x + κ * h10Val φ x * h10Val φ' x)) =
      μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
      b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
      b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) +
      ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) +
      δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x) +
      ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x) +
      κ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) := by
    have i1 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Deriv u'))).const_mul μ
    have i2 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul b
    have i3 := ((Lp.memLp (h10Deriv u')).integrable_mul (Lp.memLp (h10Val φ))).const_mul b
    have i4 := ((Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul ξ
    have i5 := ((Lp.memLp (h10Deriv φ)).integrable_mul (Lp.memLp (h10Deriv φ'))).const_mul δ
    have i6 := ((Lp.memLp (h10Val u)).integrable_mul (Lp.memLp (h10Val u'))).const_mul ρ
    have i7 := ((Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul κ
    have i12 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
        b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x)) unitIntervalMeasure := i1.add i2
    have i123 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
        b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
        b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x)) unitIntervalMeasure := i12.add i3
    have i1234 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
        b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
        b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x) +
        ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) unitIntervalMeasure := i123.add i4
    have i12345 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
        b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
        b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x) +
        ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x) +
        δ * ((⇑(h10Deriv φ) * ⇑(h10Deriv φ')) x)) unitIntervalMeasure := i1234.add i5
    have i123456 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
        b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
        b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x) +
        ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x) +
        δ * ((⇑(h10Deriv φ) * ⇑(h10Deriv φ')) x) +
        ρ * ((⇑(h10Val u) * ⇑(h10Val u')) x)) unitIntervalMeasure := i12345.add i6
    have hsum : (∫ x in Ioo (0 : ℝ) 1,
        (μ * h10Deriv u x * h10Deriv u' x +
          b * (h10Deriv u x * h10Val φ' x + h10Deriv u' x * h10Val φ x) +
          ξ * h10Val φ x * h10Val φ' x + δ * h10Deriv φ x * h10Deriv φ' x +
          ρ * h10Val u x * h10Val u' x + κ * h10Val φ x * h10Val φ' x)) =
        (∫ x in Ioo (0 : ℝ) 1, μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x)) +
        (∫ x in Ioo (0 : ℝ) 1, b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x)) +
        (∫ x in Ioo (0 : ℝ) 1, b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x)) +
        (∫ x in Ioo (0 : ℝ) 1, ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) +
        (∫ x in Ioo (0 : ℝ) 1, δ * ((⇑(h10Deriv φ) * ⇑(h10Deriv φ')) x)) +
        (∫ x in Ioo (0 : ℝ) 1, ρ * ((⇑(h10Val u) * ⇑(h10Val u')) x)) +
        (∫ x in Ioo (0 : ℝ) 1, κ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) := by
      rw [← unitIntervalMeasure_def, ← integral_add i1 i2, ← integral_add i12 i3,
        ← integral_add i123 i4, ← integral_add i1234 i5, ← integral_add i12345 i6,
        ← integral_add i123456 i7]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]; ring
    rw [hsum, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [Pi.mul_apply]
  rw [hsplit]
  have b1 : |μ * ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x| ≤ |μ| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hdu hdu' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have b2 : |b * ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x| ≤ |b| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hdu hφ' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have b3 : |b * ∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x| ≤ |b| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hdu' hφ (norm_nonneg _) (norm_nonneg _)))
      (by positivity) |>.trans_eq (by ring)
  have b4 : |ξ * ∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x| ≤ |ξ| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hφ hφ' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have b5 : |δ * ∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x| ≤ |δ| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hdφ hdφ' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have b6 : |ρ * ∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x| ≤ |ρ| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hu hu' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have b7 : |κ * ∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x| ≤ |κ| * (‖P‖ * ‖Q‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((hl2_inner _ _).trans (mul_le_mul hφ hφ' (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  calc |μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
        b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
        b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) +
        ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) +
        δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x) +
        ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x) +
        κ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x)|
      ≤ |μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
          b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
          b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) +
          ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) +
          δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x) +
          ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x)| +
        |κ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x)| := abs_add_le _ _
    _ ≤ _ := by
        have t1 := abs_add_le
          (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) +
            ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) +
            δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x))
          (ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x))
        have t2 := abs_add_le
          (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) +
            ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x))
          (δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x))
        have t3 := abs_add_le
          (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x))
          (ξ * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x))
        have t4 := abs_add_le
          (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x))
          (b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x))
        have t5 := abs_add_le
          (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x))
          (b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x))
        linarith

private def ellipticResolventRight (ρ μ δ ξ b κ : ℝ) (P : H10Pair) : H10Pair →L[ℝ] ℝ :=
  let M : ℝ := |μ| + 2 * |b| + |ξ| + |δ| + |ρ| + |κ|
  LinearMap.mkContinuous
    { toFun := fun Q => ellipticResolventRaw ρ μ δ ξ b κ P Q
      map_add' := fun Q₁ Q₂ => by
        dsimp only [ellipticResolventRaw]
        let u := P.ofLp.1; let φ := P.ofLp.2
        have hi : ∀ R : H10Pair,
            Integrable (fun x =>
              μ * h10Deriv u x * h10Deriv R.ofLp.1 x +
              b * (h10Deriv u x * h10Val R.ofLp.2 x + h10Deriv R.ofLp.1 x * h10Val φ x) +
              ξ * h10Val φ x * h10Val R.ofLp.2 x + δ * h10Deriv φ x * h10Deriv R.ofLp.2 x +
              ρ * h10Val u x * h10Val R.ofLp.1 x + κ * h10Val φ x * h10Val R.ofLp.2 x)
            unitIntervalMeasure := fun R => by
          have c1 := ((Lp.memLp (h10Deriv u)).integrable_mul
            (Lp.memLp (h10Deriv R.ofLp.1))).const_mul μ
          have c2 := (((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val R.ofLp.2))).add
            ((Lp.memLp (h10Deriv R.ofLp.1)).integrable_mul (Lp.memLp (h10Val φ)))).const_mul b
          have c3 := ((Lp.memLp (h10Val φ)).integrable_mul
            (Lp.memLp (h10Val R.ofLp.2))).const_mul ξ
          have c4 := ((Lp.memLp (h10Deriv φ)).integrable_mul
            (Lp.memLp (h10Deriv R.ofLp.2))).const_mul δ
          have c5 := ((Lp.memLp (h10Val u)).integrable_mul
            (Lp.memLp (h10Val R.ofLp.1))).const_mul ρ
          have c6 := ((Lp.memLp (h10Val φ)).integrable_mul
            (Lp.memLp (h10Val R.ofLp.2))).const_mul κ
          convert (((((c1.add c2).add c3).add c4).add c5).add c6) using 1
          ext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
        change (∫ x, _ ∂unitIntervalMeasure) =
          (∫ x, _ ∂unitIntervalMeasure) + (∫ x, _ ∂unitIntervalMeasure)
        rw [← integral_add (hi Q₁) (hi Q₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (h10Deriv Q₁.ofLp.1) (h10Deriv Q₂.ofLp.1),
          Lp.coeFn_add (h10Deriv Q₁.ofLp.2) (h10Deriv Q₂.ofLp.2),
          Lp.coeFn_add (h10Val Q₁.ofLp.1) (h10Val Q₂.ofLp.1),
          Lp.coeFn_add (h10Val Q₁.ofLp.2) (h10Val Q₂.ofLp.2)] with x hd1 hd2 hv1 hv2
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, h10Deriv_add, h10Val_add,
          hd1, hd2, hv1, hv2, Pi.add_apply]
        ring
      map_smul' := fun c Q => by
        dsimp only [ellipticResolventRaw]
        simp only [RingHom.id_apply, smul_eq_mul]
        change (∫ x, _ ∂unitIntervalMeasure) = c * (∫ x, _ ∂unitIntervalMeasure)
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (h10Deriv Q.ofLp.1),
          Lp.coeFn_smul c (h10Deriv Q.ofLp.2),
          Lp.coeFn_smul c (h10Val Q.ofLp.1),
          Lp.coeFn_smul c (h10Val Q.ofLp.2)] with x hd1 hd2 hv1 hv2
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, h10Deriv_smul, h10Val_smul,
          hd1, hd2, hv1, hv2, Pi.smul_apply, smul_eq_mul]
        ring }
    (M * ‖P‖) fun Q => ellipticResolventRaw_bound ρ μ δ ξ b κ P Q

private def ellipticResolventBilin (ρ μ J δ ξ b τ μ₁ μ₂ : ℝ) :
    H10Pair →L[ℝ] H10Pair →L[ℝ] ℝ :=
  let κ : ℝ := J + μ₁ + μ₂ * Real.exp (-τ)
  let M : ℝ := |μ| + 2 * |b| + |ξ| + |δ| + |ρ| + |κ|
  LinearMap.mkContinuous
    ({ toFun := fun P => ellipticResolventRight ρ μ δ ξ b κ P
       map_add' := fun P₁ P₂ => by
        ext Q
        rw [add_apply]
        dsimp only [ellipticResolventRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ellipticResolventRaw]
        let u' := Q.ofLp.1; let φ' := Q.ofLp.2
        have hi : ∀ R : H10Pair,
            Integrable (fun x =>
              μ * h10Deriv R.ofLp.1 x * h10Deriv u' x +
              b * (h10Deriv R.ofLp.1 x * h10Val φ' x + h10Deriv u' x * h10Val R.ofLp.2 x) +
              ξ * h10Val R.ofLp.2 x * h10Val φ' x + δ * h10Deriv R.ofLp.2 x * h10Deriv φ' x +
              ρ * h10Val R.ofLp.1 x * h10Val u' x + κ * h10Val R.ofLp.2 x * h10Val φ' x)
            unitIntervalMeasure := fun R => by
          have c1 := ((Lp.memLp (h10Deriv R.ofLp.1)).integrable_mul
            (Lp.memLp (h10Deriv u'))).const_mul μ
          have c2 := (((Lp.memLp (h10Deriv R.ofLp.1)).integrable_mul (Lp.memLp (h10Val φ'))).add
            ((Lp.memLp (h10Deriv u')).integrable_mul (Lp.memLp (h10Val R.ofLp.2)))).const_mul b
          have c3 := ((Lp.memLp (h10Val R.ofLp.2)).integrable_mul
            (Lp.memLp (h10Val φ'))).const_mul ξ
          have c4 := ((Lp.memLp (h10Deriv R.ofLp.2)).integrable_mul
            (Lp.memLp (h10Deriv φ'))).const_mul δ
          have c5 := ((Lp.memLp (h10Val R.ofLp.1)).integrable_mul
            (Lp.memLp (h10Val u'))).const_mul ρ
          have c6 := ((Lp.memLp (h10Val R.ofLp.2)).integrable_mul
            (Lp.memLp (h10Val φ'))).const_mul κ
          convert (((((c1.add c2).add c3).add c4).add c5).add c6) using 1
          ext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
        change (∫ x, _ ∂unitIntervalMeasure) =
          (∫ x, _ ∂unitIntervalMeasure) + (∫ x, _ ∂unitIntervalMeasure)
        rw [← integral_add (hi P₁) (hi P₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (h10Deriv P₁.ofLp.1) (h10Deriv P₂.ofLp.1),
          Lp.coeFn_add (h10Deriv P₁.ofLp.2) (h10Deriv P₂.ofLp.2),
          Lp.coeFn_add (h10Val P₁.ofLp.1) (h10Val P₂.ofLp.1),
          Lp.coeFn_add (h10Val P₁.ofLp.2) (h10Val P₂.ofLp.2)] with x hd1 hd2 hv1 hv2
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, h10Deriv_add, h10Val_add,
          hd1, hd2, hv1, hv2, Pi.add_apply]
        ring
       map_smul' := fun c P => by
        ext Q
        simp only [ellipticResolventRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, ellipticResolventRaw]
        change (∫ x, _ ∂unitIntervalMeasure) = c * (∫ x, _ ∂unitIntervalMeasure)
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (h10Deriv P.ofLp.1),
          Lp.coeFn_smul c (h10Deriv P.ofLp.2),
          Lp.coeFn_smul c (h10Val P.ofLp.1),
          Lp.coeFn_smul c (h10Val P.ofLp.2)] with x hd1 hd2 hv1 hv2
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, h10Deriv_smul, h10Val_smul,
          hd1, hd2, hv1, hv2, Pi.smul_apply, smul_eq_mul]
        ring } : H10Pair →ₗ[ℝ] (H10Pair →L[ℝ] ℝ))
    M fun P => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [M]; positivity) fun Q => ?_
      dsimp only [ellipticResolventRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact (ellipticResolventRaw_bound ρ μ δ ξ b κ P Q).trans_eq (by ring)

private lemma ellipticResolventBilin_apply (ρ μ J δ ξ b τ μ₁ μ₂ : ℝ) (P Q : H10Pair) :
    ellipticResolventBilin ρ μ J δ ξ b τ μ₁ μ₂ P Q =
      ellipticResolventRaw ρ μ δ ξ b (J + μ₁ + μ₂ * Real.exp (-τ)) P Q := rfl

private lemma ellipticResolventBilin_coercive {ρ μ J δ ξ b τ μ₁ μ₂ : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : 0 < J) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) :
    IsCoercive (ellipticResolventBilin ρ μ J δ ξ b τ μ₁ μ₂) := by
  obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds hρ hμ hJ hδ hξ zero_lt_one hb hb_bound
  refine ⟨c₁, hc₁, fun P => ?_⟩
  let u := P.ofLp.1; let φ := P.ofLp.2
  have h1 := (hbnd (u, 0, φ, 0, 0)).1
  rw [energyNormSq_eq] at h1
  have hnorm_sq : ‖P‖ ^ 2 = ‖u‖ ^ 2 + ‖φ‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 P
  have hzero_int : (∫ x in Ioo (0 : ℝ) 1,
      (ρ * ((0 : L2Space) x) ^ 2 + J * ((0 : L2Space) x) ^ 2 + δ * (h10Deriv φ x) ^ 2 +
        μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val φ x +
        ξ * (h10Val φ x) ^ 2)) =
      ∫ x in Ioo (0 : ℝ) 1,
        (δ * (h10Deriv φ x) ^ 2 + μ * (h10Deriv u x) ^ 2 +
          2 * b * h10Deriv u x * h10Val φ x + ξ * (h10Val φ x) ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply]; ring
  have hzero_sq : (∫ p, ((0 : L2SquareSpace) p) ^ 2 ∂unitSquareMeasure) = 0 := by
    rw [← l2Square_norm_sq_eq_integral, norm_zero, zero_pow two_ne_zero]
  rw [hzero_int, hzero_sq, mul_zero, add_zero] at h1
  have hpos_extra : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
      (ρ * (h10Val u x) ^ 2 + (J + μ₁ + μ₂ * Real.exp (-τ)) * (h10Val φ x) ^ 2) := by
    refine integral_nonneg (μ := unitIntervalMeasure) fun x => ?_
    have hκ : 0 ≤ J + μ₁ + μ₂ * Real.exp (-τ) := by positivity
    positivity
  have hadd : (∫ x in Ioo (0 : ℝ) 1,
      (δ * (h10Deriv φ x) ^ 2 + μ * (h10Deriv u x) ^ 2 +
        2 * b * h10Deriv u x * h10Val φ x + ξ * (h10Val φ x) ^ 2)) +
      (∫ x in Ioo (0 : ℝ) 1,
        (ρ * (h10Val u x) ^ 2 + (J + μ₁ + μ₂ * Real.exp (-τ)) * (h10Val φ x) ^ 2)) =
      ellipticResolventBilin ρ μ J δ ξ b τ μ₁ μ₂ P P := by
    have i1 : Integrable (fun x => δ * (h10Deriv φ x) ^ 2 + μ * (h10Deriv u x) ^ 2 +
        2 * b * h10Deriv u x * h10Val φ x + ξ * (h10Val φ x) ^ 2) unitIntervalMeasure := by
      have a1 := ((Lp.memLp (h10Deriv φ)).norm.integrable_sq).const_mul δ
      have a2 := ((Lp.memLp (h10Deriv u)).norm.integrable_sq).const_mul μ
      have a3 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val φ))).const_mul (2 * b)
      have a4 := ((Lp.memLp (h10Val φ)).norm.integrable_sq).const_mul ξ
      convert (((a1.add a2).add a3).add a4) using 1
      ext x; simp [Real.norm_eq_abs, sq_abs]; ring
    have i2 : Integrable (fun x => ρ * (h10Val u x) ^ 2 +
        (J + μ₁ + μ₂ * Real.exp (-τ)) * (h10Val φ x) ^ 2) unitIntervalMeasure := by
      have a1 := ((Lp.memLp (h10Val u)).norm.integrable_sq).const_mul ρ
      have a2 := ((Lp.memLp (h10Val φ)).norm.integrable_sq).const_mul (J + μ₁ + μ₂ * Real.exp (-τ))
      convert a1.add a2 using 1
      ext x; simp [Real.norm_eq_abs, sq_abs]
    rw [ellipticResolventBilin_apply]
    dsimp only [ellipticResolventRaw]
    change (∫ x, _ ∂unitIntervalMeasure) + (∫ x, _ ∂unitIntervalMeasure) =
      ∫ x, _ ∂unitIntervalMeasure
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  have hnorm_P : c₁ * ‖P‖ * ‖P‖ ≤
      c₁ * (‖u‖ ^ 2 + ‖(0 : L2Space)‖ ^ 2 + ‖φ‖ ^ 2 + ‖(0 : L2Space)‖ ^ 2 +
        ‖(0 : L2SquareSpace)‖ ^ 2) := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [← hnorm_sq]; nlinarith
  linarith

/-- **Surjectivity of `I - 𝒜` (Lemma 3.1 `\label{L:3:1}`)**: for every `V ∈ ℋ`, there exists
`U ∈ D(𝒜)` such that `(U : ℋ) - 𝒜 U = V`. -/
theorem surjective_id_sub_porousElasticOperator {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Function.Surjective fun U : (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain =>
      (U : EnergySpace ρ μ J δ ξ b η) -
        porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ U := by
  have hρ : 0 < ρ := Fact.out
  have hμ : 0 < μ := Fact.out
  have hJ : 0 < J := Fact.out
  have hδ : 0 < δ := Fact.out
  have hξ : 0 < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  intro V
  let f1 := V.toState.1
  let f2 := V.toState.2.1
  let f3 := V.toState.2.2.1
  let f4 := V.toState.2.2.2.1
  let f5 := V.toState.2.2.2.2
  obtain ⟨zB, hzB_ae⟩ := exists_delayResolventBoundary τ f5
  set κ : ℝ := J + μ₁ + μ₂ * Real.exp (-τ)
  let G1 : L2Space := ρ • (f2 + h10Val f1)
  let G2 : L2Space := J • f4 + κ • h10Val f3 - μ₂ • zB
  let ℓ : StrongDual ℝ H10Pair :=
    LinearMap.mkContinuous
      { toFun := fun Q => ⟪G1, h10Val Q.ofLp.1⟫_ℝ + ⟪G2, h10Val Q.ofLp.2⟫_ℝ
        map_add' := fun Q₁ Q₂ => by
          simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, h10Val_add, inner_add_right]
          ring
        map_smul' := fun c Q => by
          simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, h10Val_smul, inner_smul_right,
            RingHom.id_apply, smul_eq_mul]
          ring }
      (‖G1‖ + ‖G2‖) fun Q => by
        have hQ_sq : ‖Q.ofLp.1‖ ^ 2 + ‖Q.ofLp.2‖ ^ 2 = ‖Q‖ ^ 2 :=
          (WithLp.prod_norm_sq_eq_of_L2 Q).symm
        have h1 : ‖h10Val Q.ofLp.1‖ ≤ ‖Q‖ := by
          have ha : ‖h10Val Q.ofLp.1‖ ^ 2 ≤ ‖Q.ofLp.1‖ ^ 2 := by
            have h := h10_norm_sq_eq Q.ofLp.1; linarith [sq_nonneg ‖h10Deriv Q.ofLp.1‖]
          exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
            (by linarith [ha, hQ_sq, sq_nonneg ‖Q.ofLp.2‖])
        have h2 : ‖h10Val Q.ofLp.2‖ ≤ ‖Q‖ := by
          have ha : ‖h10Val Q.ofLp.2‖ ^ 2 ≤ ‖Q.ofLp.2‖ ^ 2 := by
            have h := h10_norm_sq_eq Q.ofLp.2; linarith [sq_nonneg ‖h10Deriv Q.ofLp.2‖]
          exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
            (by linarith [ha, hQ_sq, sq_nonneg ‖Q.ofLp.1‖])
        calc |⟪G1, h10Val Q.ofLp.1⟫_ℝ + ⟪G2, h10Val Q.ofLp.2⟫_ℝ|
            ≤ |⟪G1, h10Val Q.ofLp.1⟫_ℝ| + |⟪G2, h10Val Q.ofLp.2⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖G1‖ * ‖h10Val Q.ofLp.1‖ + ‖G2‖ * ‖h10Val Q.ofLp.2‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ ‖G1‖ * ‖Q‖ + ‖G2‖ * ‖Q‖ := by gcongr
          _ = (‖G1‖ + ‖G2‖) * ‖Q‖ := by ring
  obtain ⟨P, hP, _⟩ :=
    (ellipticResolventBilin_coercive (τ := τ) hρ hμ hJ hδ hξ hμ₁ hμ₂
      hb hb_bound).existsUnique_forall_eq ℓ
  let u := P.ofLp.1
  let φ := P.ofLp.2
  have hu_eq : ∀ u' : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val u' x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x ∧
      IsH2Dirichlet u ∧
      (-μ⁻¹) • (G1 - ρ • h10Val u + b • h10Deriv φ) = weakSecondDeriv u := by
    intro u'
    have htest := hP (WithLp.toLp 2 (u', (0 : H10Space)))
    rw [ellipticResolventBilin_apply] at htest
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ℓ, LinearMap.mkContinuous_apply,
      WithLp.ofLp_toLp, ellipticResolventRaw] at htest
    rw [h10Deriv_zero, h10Val_zero] at htest
    simp only [inner_zero_right, add_zero] at htest
    have htest0 : (∫ x in Ioo (0 : ℝ) 1,
        (μ * h10Deriv u x * h10Deriv u' x + b * (h10Deriv u' x * h10Val φ x) +
          ρ * h10Val u x * h10Val u' x)) = ⟪G1, h10Val u'⟫_ℝ := by
      rw [← htest]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx0
      rw [hx0, Pi.zero_apply]
      dsimp only [u, φ]
      ring
    have hibp := h10_ibp_first φ u'
    have hsplit1 : (∫ x in Ioo (0 : ℝ) 1,
        (μ * h10Deriv u x * h10Deriv u' x + b * (h10Deriv u' x * h10Val φ x) +
          ρ * h10Val u x * h10Val u' x)) =
        μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv u' x) -
          b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val u' x) +
          ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val u' x) := by
      have i1 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Deriv u'))).const_mul μ
      have i2 := ((Lp.memLp (h10Deriv u')).integrable_mul (Lp.memLp (h10Val φ))).const_mul b
      have i3 := ((Lp.memLp (h10Val u)).integrable_mul (Lp.memLp (h10Val u'))).const_mul ρ
      have i12 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x) +
          b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x)) unitIntervalMeasure := i1.add i2
      have hsum : (∫ x in Ioo (0 : ℝ) 1,
          (μ * h10Deriv u x * h10Deriv u' x + b * (h10Deriv u' x * h10Val φ x) +
            ρ * h10Val u x * h10Val u' x)) =
          (∫ x in Ioo (0 : ℝ) 1, μ * ((⇑(h10Deriv u) * ⇑(h10Deriv u')) x)) +
          (∫ x in Ioo (0 : ℝ) 1, b * ((⇑(h10Deriv u') * ⇑(h10Val φ)) x)) +
          (∫ x in Ioo (0 : ℝ) 1, ρ * ((⇑(h10Val u) * ⇑(h10Val u')) x)) := by
        rw [← unitIntervalMeasure_def, ← integral_add i1 i2, ← integral_add i12 i3]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.mul_apply]; ring
      rw [hsum, integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [Pi.mul_apply]
      have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Deriv u' x * h10Val φ x) =
          ∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Deriv u' x :=
        integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      rw [hcomm, hibp]
      ring
    have hinner1 : ⟪G1, h10Val u'⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, G1 x * h10Val u' x := by
      rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
    rw [hsplit1, hinner1] at htest0
    let wu : L2Space := (-μ⁻¹) • (G1 - ρ • h10Val u + b • h10Deriv φ)
    have hwu_spec : ∀ w' : H10Space,
        ∫ x in Ioo (0 : ℝ) 1, wu x * h10Val w' x =
          - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv w' x := by
      intro w'
      have htest' := hP (WithLp.toLp 2 (w', (0 : H10Space)))
      rw [ellipticResolventBilin_apply] at htest'
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ℓ, LinearMap.mkContinuous_apply,
        WithLp.ofLp_toLp, ellipticResolventRaw] at htest'
      rw [h10Deriv_zero, h10Val_zero] at htest'
      simp only [inner_zero_right, add_zero] at htest'
      have htest0' : (∫ x in Ioo (0 : ℝ) 1,
          (μ * h10Deriv u x * h10Deriv w' x + b * (h10Deriv w' x * h10Val φ x) +
            ρ * h10Val u x * h10Val w' x)) = ⟪G1, h10Val w'⟫_ℝ := by
        rw [← htest']
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx0
        rw [hx0, Pi.zero_apply]
        dsimp only [u, φ]
        ring
      have hibp' := h10_ibp_first φ w'
      have hs' : (∫ x in Ioo (0 : ℝ) 1,
          (μ * h10Deriv u x * h10Deriv w' x + b * (h10Deriv w' x * h10Val φ x) +
            ρ * h10Val u x * h10Val w' x)) =
          μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv w' x) -
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val w' x) +
            ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val w' x) := by
        have i1 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Deriv w'))).const_mul μ
        have i2 := ((Lp.memLp (h10Deriv w')).integrable_mul (Lp.memLp (h10Val φ))).const_mul b
        have i3 := ((Lp.memLp (h10Val u)).integrable_mul (Lp.memLp (h10Val w'))).const_mul ρ
        have i12 : Integrable (fun x => μ * ((⇑(h10Deriv u) * ⇑(h10Deriv w')) x) +
            b * ((⇑(h10Deriv w') * ⇑(h10Val φ)) x)) unitIntervalMeasure := i1.add i2
        have hsum : (∫ x in Ioo (0 : ℝ) 1,
            (μ * h10Deriv u x * h10Deriv w' x + b * (h10Deriv w' x * h10Val φ x) +
              ρ * h10Val u x * h10Val w' x)) =
            (∫ x in Ioo (0 : ℝ) 1, μ * ((⇑(h10Deriv u) * ⇑(h10Deriv w')) x)) +
            (∫ x in Ioo (0 : ℝ) 1, b * ((⇑(h10Deriv w') * ⇑(h10Val φ)) x)) +
            (∫ x in Ioo (0 : ℝ) 1, ρ * ((⇑(h10Val u) * ⇑(h10Val w')) x)) := by
          rw [← unitIntervalMeasure_def, ← integral_add i1 i2, ← integral_add i12 i3]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [Pi.mul_apply]; ring
        rw [hsum, integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [Pi.mul_apply]
        have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Deriv w' x * h10Val φ x) =
            ∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Deriv w' x :=
          integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
        rw [hcomm, hibp']
        ring
      have hin' : ⟪G1, h10Val w'⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, G1 x * h10Val w' x := by
        rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
      rw [hs', hin'] at htest0'
      have i1 := ((Lp.memLp G1).integrable_mul (Lp.memLp (h10Val w'))).const_mul (-μ⁻¹)
      have i2 :=
        (((Lp.memLp (h10Val u)).integrable_mul (Lp.memLp (h10Val w'))).const_mul ρ).const_mul (-μ⁻¹)
      have i3 := (((Lp.memLp (h10Deriv φ)).integrable_mul
        (Lp.memLp (h10Val w'))).const_mul b).const_mul (-μ⁻¹)
      have i12 : Integrable (fun x => (-μ⁻¹) * ((⇑G1 * ⇑(h10Val w')) x) -
          (-μ⁻¹) * (ρ * ((⇑(h10Val u) * ⇑(h10Val w')) x))) unitIntervalMeasure := i1.sub i2
      have hsplit2 : (∫ x in Ioo (0 : ℝ) 1, wu x * h10Val w' x) =
          (∫ x in Ioo (0 : ℝ) 1, (-μ⁻¹) * ((⇑G1 * ⇑(h10Val w')) x)) -
          (∫ x in Ioo (0 : ℝ) 1, (-μ⁻¹) * (ρ * ((⇑(h10Val u) * ⇑(h10Val w')) x))) +
          (∫ x in Ioo (0 : ℝ) 1, (-μ⁻¹) * (b * ((⇑(h10Deriv φ) * ⇑(h10Val w')) x))) := by
        rw [← unitIntervalMeasure_def, ← integral_sub i1 i2, ← integral_add i12 i3]
        refine integral_congr_ae ?_
        dsimp only [wu]
        filter_upwards [Lp.coeFn_smul (-μ⁻¹) (G1 - ρ • h10Val u + b • h10Deriv φ),
          Lp.coeFn_add (G1 - ρ • h10Val u) (b • h10Deriv φ),
          Lp.coeFn_sub G1 (ρ • h10Val u),
          Lp.coeFn_smul ρ (h10Val u), Lp.coeFn_smul b (h10Deriv φ)] with x a1 a2 a3 a4 a5
        rw [a1, Pi.smul_apply, a2, Pi.add_apply, a3, Pi.sub_apply, a4, a5,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        ring
      rw [hsplit2, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
      simp only [Pi.mul_apply]
      have hlin : (∫ x in Ioo (0 : ℝ) 1, G1 x * h10Val w' x) -
          ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val w' x) +
          b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val w' x) =
          μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv w' x) := by linarith
      calc (-μ⁻¹) * (∫ x in Ioo (0 : ℝ) 1, G1 x * h10Val w' x) -
            (-μ⁻¹) * (ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val w' x)) +
            (-μ⁻¹) * (b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val w' x))
          = (-μ⁻¹) * ((∫ x in Ioo (0 : ℝ) 1, G1 x * h10Val w' x) -
              ρ * (∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Val w' x) +
              b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val w' x)) := by ring
        _ = (-μ⁻¹) * (μ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv w' x)) := by rw [hlin]
        _ = - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv w' x := by field_simp [hμ.ne']
    have huH2 : IsH2Dirichlet u := (isH2Dirichlet_iff u).mpr ⟨wu, hwu_spec⟩
    exact ⟨weakSecondDeriv_spec huH2 u', huH2, (weakSecondDeriv_eq_of_spec hwu_spec).symm⟩
  have hφ_eq : IsH2Dirichlet φ ∧
      (-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ) = weakSecondDeriv φ := by
    let wφ : L2Space := (-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)
    have hwφ_spec : ∀ φ' : H10Space,
        ∫ x in Ioo (0 : ℝ) 1, wφ x * h10Val φ' x =
          - ∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x := by
      intro φ'
      have htest' := hP (WithLp.toLp 2 ((0 : H10Space), φ'))
      rw [ellipticResolventBilin_apply] at htest'
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ℓ, LinearMap.mkContinuous_apply,
        WithLp.ofLp_toLp, ellipticResolventRaw] at htest'
      rw [h10Deriv_zero, h10Val_zero] at htest'
      simp only [inner_zero_right, zero_add] at htest'
      have htest0' : (∫ x in Ioo (0 : ℝ) 1,
          (μ * h10Deriv P.ofLp.1 x * (0 : L2Space) x +
            b * (h10Deriv P.ofLp.1 x * h10Val φ' x + (0 : L2Space) x * h10Val P.ofLp.2 x) +
            ξ * h10Val P.ofLp.2 x * h10Val φ' x + δ * h10Deriv P.ofLp.2 x * h10Deriv φ' x +
            ρ * h10Val P.ofLp.1 x * (0 : L2Space) x + κ * h10Val P.ofLp.2 x * h10Val φ' x)) =
          ∫ x in Ioo (0 : ℝ) 1,
            (b * (h10Deriv u x * h10Val φ' x) + ξ * h10Val φ x * h10Val φ' x +
              δ * h10Deriv φ x * h10Deriv φ' x + κ * h10Val φ x * h10Val φ' x) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx0
        rw [hx0, Pi.zero_apply]; dsimp only [u, φ]; ring
      rw [htest0'] at htest'
      have hs' : (∫ x in Ioo (0 : ℝ) 1,
          (b * (h10Deriv u x * h10Val φ' x) + ξ * h10Val φ x * h10Val φ' x +
            δ * h10Deriv φ x * h10Deriv φ' x + κ * h10Val φ x * h10Val φ' x)) =
          δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x) +
            b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) +
            (ξ + κ) * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) := by
        have i1 := ((Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul b
        have i2 := ((Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul ξ
        have i3 := ((Lp.memLp (h10Deriv φ)).integrable_mul (Lp.memLp (h10Deriv φ'))).const_mul δ
        have i4 := ((Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp (h10Val φ'))).const_mul κ
        have i12 : Integrable (fun x => b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
            ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) unitIntervalMeasure := i1.add i2
        have i123 : Integrable (fun x => b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x) +
            ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x) +
            δ * ((⇑(h10Deriv φ) * ⇑(h10Deriv φ')) x)) unitIntervalMeasure := i12.add i3
        have hsum : (∫ x in Ioo (0 : ℝ) 1,
            (b * (h10Deriv u x * h10Val φ' x) + ξ * h10Val φ x * h10Val φ' x +
              δ * h10Deriv φ x * h10Deriv φ' x + κ * h10Val φ x * h10Val φ' x)) =
            (∫ x in Ioo (0 : ℝ) 1, b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x)) +
            (∫ x in Ioo (0 : ℝ) 1, ξ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) +
            (∫ x in Ioo (0 : ℝ) 1, δ * ((⇑(h10Deriv φ) * ⇑(h10Deriv φ')) x)) +
            (∫ x in Ioo (0 : ℝ) 1, κ * ((⇑(h10Val φ) * ⇑(h10Val φ')) x)) := by
          rw [← unitIntervalMeasure_def, ← integral_add i1 i2, ← integral_add i12 i3,
            ← integral_add i123 i4]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [Pi.mul_apply]; ring
        rw [hsum, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [Pi.mul_apply]
        ring
      have hin' : ⟪G2, h10Val φ'⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, G2 x * h10Val φ' x := by
        rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
      rw [hs', hin'] at htest'
      have i1 := ((Lp.memLp G2).integrable_mul (Lp.memLp (h10Val φ'))).const_mul (-δ⁻¹)
      have i2 := (((Lp.memLp (h10Deriv u)).integrable_mul
        (Lp.memLp (h10Val φ'))).const_mul b).const_mul (-δ⁻¹)
      have i3 := (((Lp.memLp (h10Val φ)).integrable_mul
        (Lp.memLp (h10Val φ'))).const_mul (ξ + κ)).const_mul (-δ⁻¹)
      have i12 : Integrable (fun x => (-δ⁻¹) * ((⇑G2 * ⇑(h10Val φ')) x) -
          (-δ⁻¹) * (b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x))) unitIntervalMeasure := i1.sub i2
      have hsplit2 : (∫ x in Ioo (0 : ℝ) 1, wφ x * h10Val φ' x) =
          (∫ x in Ioo (0 : ℝ) 1, (-δ⁻¹) * ((⇑G2 * ⇑(h10Val φ')) x)) -
          (∫ x in Ioo (0 : ℝ) 1, (-δ⁻¹) * (b * ((⇑(h10Deriv u) * ⇑(h10Val φ')) x))) -
          (∫ x in Ioo (0 : ℝ) 1, (-δ⁻¹) * ((ξ + κ) * ((⇑(h10Val φ) * ⇑(h10Val φ')) x))) := by
        rw [← unitIntervalMeasure_def, ← integral_sub i1 i2, ← integral_sub i12 i3]
        refine integral_congr_ae ?_
        dsimp only [wφ]
        filter_upwards [Lp.coeFn_smul (-δ⁻¹) (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ),
          Lp.coeFn_sub (G2 - b • h10Deriv u) ((ξ + κ) • h10Val φ),
          Lp.coeFn_sub G2 (b • h10Deriv u),
          Lp.coeFn_smul b (h10Deriv u), Lp.coeFn_smul (ξ + κ) (h10Val φ)] with x a1 a2 a3 a4 a5
        rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, Pi.sub_apply, a4, a5,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        ring
      rw [hsplit2, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
      simp only [Pi.mul_apply]
      have hlin : (∫ x in Ioo (0 : ℝ) 1, G2 x * h10Val φ' x) -
          b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) -
          (ξ + κ) * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x) =
          δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x) := by linarith
      calc (-δ⁻¹) * (∫ x in Ioo (0 : ℝ) 1, G2 x * h10Val φ' x) -
            (-δ⁻¹) * (b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x)) -
            (-δ⁻¹) * ((ξ + κ) * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x))
          = (-δ⁻¹) * ((∫ x in Ioo (0 : ℝ) 1, G2 x * h10Val φ' x) -
              b * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val φ' x) -
              (ξ + κ) * (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Val φ' x)) := by ring
        _ = (-δ⁻¹) * (δ * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x)) := by rw [hlin]
        _ = - ∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Deriv φ' x := by field_simp [hδ.ne']
    exact ⟨(isH2Dirichlet_iff φ).mpr ⟨wφ, hwφ_spec⟩, (weakSecondDeriv_eq_of_spec hwφ_spec).symm⟩
  obtain ⟨z, hzH1, hzy_eq, hz0_eq, hz1_eq⟩ :=
    exists_delayResolvent τ (h10Val (φ - f3)) f5 zB hzB_ae
  let U_elem : EnergySpace ρ μ J δ ξ b η :=
    ⟨(u, h10Val (u - f1), φ, h10Val (φ - f3), z)⟩
  have hU_dom : U_elem ∈ operatorDomain ρ μ J δ ξ b η :=
    ⟨(hu_eq 0).2.1, ⟨u - f1, rfl⟩, hφ_eq.1, ⟨φ - f3, rfl⟩, hzH1, hz0_eq.symm⟩
  refine ⟨⟨U_elem, hU_dom⟩, ?_⟩
  apply EnergySpace.ext
  rw [EnergySpace.toState_sub, porousElasticOperator_apply]
  dsimp only [U_elem, EnergySpace.toState]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [Prod.fst_sub]
    rw [h10Lift_h10Val]
    abel
  · simp only [Prod.fst_sub, Prod.snd_sub]
    rw [← (hu_eq 0).2.2, h10Val_sub]
    ext
    filter_upwards [Lp.coeFn_sub (h10Val u - h10Val f1)
        ((μ / ρ) • ((-μ⁻¹) • (G1 - ρ • h10Val u + b • h10Deriv φ)) + (b / ρ) • h10Deriv φ),
      Lp.coeFn_sub (h10Val u) (h10Val f1),
      Lp.coeFn_add ((μ / ρ) • ((-μ⁻¹) • (G1 - ρ • h10Val u + b • h10Deriv φ)))
        ((b / ρ) • h10Deriv φ),
      Lp.coeFn_smul (μ / ρ) ((-μ⁻¹) • (G1 - ρ • h10Val u + b • h10Deriv φ)),
      Lp.coeFn_smul (-μ⁻¹) (G1 - ρ • h10Val u + b • h10Deriv φ),
      Lp.coeFn_add (G1 - ρ • h10Val u) (b • h10Deriv φ),
      Lp.coeFn_sub G1 (ρ • h10Val u),
      Lp.coeFn_smul ρ (h10Val u), Lp.coeFn_smul b (h10Deriv φ),
      Lp.coeFn_smul (b / ρ) (h10Deriv φ),
      Lp.coeFn_smul ρ (f2 + h10Val f1), Lp.coeFn_add f2 (h10Val f1)] with
      x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.add_apply, a4, Pi.smul_apply,
      a5, Pi.smul_apply, a6, Pi.add_apply, a7, Pi.sub_apply, a8, Pi.smul_apply,
      a9, Pi.smul_apply, a10, Pi.smul_apply, a11, Pi.smul_apply, a12, Pi.add_apply]
    simp only [smul_eq_mul]
    field_simp [hμ.ne', hρ.ne']
    ring
  · simp only [Prod.fst_sub, Prod.snd_sub]
    rw [h10Lift_h10Val]
    abel
  · simp only [Prod.fst_sub, Prod.snd_sub]
    rw [← hφ_eq.2, hz1_eq, h10Val_sub]
    ext
    filter_upwards [Lp.coeFn_sub (h10Val φ - h10Val f3)
        ((δ / J) • ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)) -
          (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • (h10Val φ - h10Val f3) -
          (μ₂ / J) • (Real.exp (-τ) • (h10Val φ - h10Val f3) + zB)),
      Lp.coeFn_sub (h10Val φ) (h10Val f3),
      Lp.coeFn_sub ((δ / J) • ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)) -
        (b / J) • h10Deriv u - (ξ / J) • h10Val φ - (μ₁ / J) • (h10Val φ - h10Val f3))
        ((μ₂ / J) • (Real.exp (-τ) • (h10Val φ - h10Val f3) + zB)),
      Lp.coeFn_sub ((δ / J) • ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)) -
        (b / J) • h10Deriv u - (ξ / J) • h10Val φ) ((μ₁ / J) • (h10Val φ - h10Val f3)),
      Lp.coeFn_sub ((δ / J) • ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)) -
        (b / J) • h10Deriv u) ((ξ / J) • h10Val φ),
      Lp.coeFn_sub ((δ / J) • ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)))
        ((b / J) • h10Deriv u),
      Lp.coeFn_smul (δ / J) ((-δ⁻¹) • (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ)),
      Lp.coeFn_smul (-δ⁻¹) (G2 - b • h10Deriv u - (ξ + κ) • h10Val φ),
      Lp.coeFn_sub (G2 - b • h10Deriv u) ((ξ + κ) • h10Val φ),
      Lp.coeFn_sub G2 (b • h10Deriv u),
      Lp.coeFn_smul b (h10Deriv u), Lp.coeFn_smul (ξ + κ) (h10Val φ),
      Lp.coeFn_smul (b / J) (h10Deriv u), Lp.coeFn_smul (ξ / J) (h10Val φ),
      Lp.coeFn_smul (μ₁ / J) (h10Val φ - h10Val f3),
      Lp.coeFn_smul (μ₂ / J) (Real.exp (-τ) • (h10Val φ - h10Val f3) + zB),
      Lp.coeFn_add (Real.exp (-τ) • (h10Val φ - h10Val f3)) zB,
      Lp.coeFn_smul (Real.exp (-τ)) (h10Val φ - h10Val f3),
      Lp.coeFn_sub (J • f4 + κ • h10Val f3) (μ₂ • zB),
      Lp.coeFn_add (J • f4) (κ • h10Val f3),
      Lp.coeFn_smul J f4, Lp.coeFn_smul κ (h10Val f3), Lp.coeFn_smul μ₂ zB] with
      x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
    rw [a1, Pi.sub_apply, a3, Pi.sub_apply, a4, Pi.sub_apply, a5, Pi.sub_apply, a6, Pi.sub_apply,
      a7, Pi.smul_apply, a8, Pi.smul_apply, a9, Pi.sub_apply, a10, Pi.sub_apply,
      a11, Pi.smul_apply, a12, Pi.smul_apply, a13, Pi.smul_apply, a14, Pi.smul_apply,
      a15, Pi.smul_apply, a16, Pi.smul_apply, a17, Pi.add_apply, a18, Pi.smul_apply,
      a19, Pi.sub_apply, a20, Pi.add_apply, a21, Pi.smul_apply, a22, Pi.smul_apply,
      a23, Pi.smul_apply, a2, Pi.sub_apply]
    simp only [smul_eq_mul, κ]
    field_simp [hδ.ne', hJ.ne']
    ring
  · simp only [Prod.snd_sub]
    have hdelay_id : (-τ⁻¹) • (τ • f5 - τ • z) = -f5 + z := by
      rw [smul_sub, smul_smul, smul_smul]
      simp [hτ.ne']
    rw [hzy_eq, hdelay_id]
    abel

/-- **Maximal dissipativity of `𝒜` (Lemma 3.1 `\label{L:3:1}`)**: under `\eqref{3:4}`
(`τ μ₂ ≤ η ≤ τ (2 μ₁ - μ₂)` with `τ, μ₁, μ₂ > 0`), `𝒜` is m-dissipative on `ℋ`. -/
theorem isMDissipative_porousElasticOperator {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂)) :
    TauCeti.Semigroups.IsMDissipative (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂) := by
  refine (isDissipative_porousElasticOperator hτ hμ₂ hη_lo hη_hi).isMDissipative zero_lt_one ?_
  simpa only [one_smul] using
    surjective_id_sub_porousElasticOperator
      (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) hτ hμ₁ hμ₂

/-- **Lemma 3.1 (`\label{L:3:1}`)**: the linear operator `𝒜` is the infinitesimal generator of a
strongly continuous contraction semigroup `{S(t)}_{t ≥ 0}` on the Hilbert space `ℋ`. -/
theorem exists_contractionSemigroup_porousElastic {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂)) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η),
      S.toStronglyContinuousSemigroup.generator =
        porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ :=
  (isMDissipative_porousElasticOperator hτ hμ₁ hμ₂ hη_lo hη_hi)
    |>.exists_contractionSemigroup_generator_eq
      (dense_operatorDomain (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η))

end Papers.arxiv_2212_03585

end
