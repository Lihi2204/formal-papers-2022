module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.MultilinearConfig

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_10004.CountingForms
import Papers.arxiv_2206_10004.HeatTelescoping
import Papers.arxiv_2206_10004.MultilinearConvolution
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Inductive Multiscale Cancellation Bound for Multilinear Singular Forms

This module proves the inductive multiscale cancellation bound `inductive_cancellation_bound`
for `thetaForm` ($\Theta^{(v)}_{L,a,b,\alpha}(A)$) and `thetaTildeForm`
($\widetilde{\Theta}^{(v,w,m)}_{L,\varphi,a,b,\alpha}(A)$) defined in `MultilinearConfig`, using
the Laplacian convolution identity and positivity criterion from `MultilinearConvolution`.

## Main declarations

- `inductive_cancellation_bound`

## Source correspondence

Formalizes the reduction, Cauchy–Schwarz bound, and downward induction of Section 4
(`\label{lemma:ind}`, `\eqref{tobd}`–`\eqref{xibound}`, lines 436–548) of
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1).

## Formalization Notes

- In display `\eqref{tobd}` (`main.tex:461`), applying `\eqref{khhconv}` introduces a harmless
  factor of `2` on the right-hand side (`|\Theta^{(v)}| \le 2 \sum_{w,m} \widetilde{\Theta}`);
  also `\varphi = |\partial_m g|` is integrable (`L^1`) rather than smooth at `0`, so
  `inductive_cancellation_bound` is stated for all `Integrable φ` with explicit `L¹` norm
  `∫ y, |φ y|`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal

/-! ### Reduction from `thetaForm` to `thetaTildeForm`, Cauchy–Schwarz, and Induction -/

section InductiveCancellation

private lemma pos_update_v0_local {n : ℕ} {l : Fin n → ℕ} {v : Fin n} (w : Fin (l v))
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) (i : Fin n)
    (r : Fin (l i + 1)) :
    0 < Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)) i r := by
  rcases eq_or_ne i v with rfl | hi
  · simp only [Function.update_self]
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [Function.update_self]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα i w.succ)
    · simp only [Function.update_of_ne hr]; exact hα i r
  · simp only [Function.update_of_ne hi]; exact hα i r

private lemma integrable_thetaTilde_qp {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hφ : Integrable φ)
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Integrable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
      |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
      muWeightDensity l v w φ s α qp.1 qp.2) := by
  have hm : AEStronglyMeasurable
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
        muWeightDensity l v w φ s α qp.1 qp.2) volume :=
    ((((measurable_const.indicator (measurableSet_unitCubeProd k)).comp
      (measurable_restOrigin.comp measurable_snd)).mul
      (continuous_abs.measurable.comp ((measurable_innerOscInt m (s * α v w.succ) hAm).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).aestronglyMeasurable).mul
      (aestronglyMeasurable_muWeightDensity v w hφ s α)
  have hφ_abs : Integrable (fun y ↦ |φ y|) := by
    simpa only [Real.norm_eq_abs] using hφ.norm
  refine ((integrable_cs2_qp v w hφ_abs (fun _ ↦ abs_nonneg _) hs hα).const_mul
      (∫ y, |unitGaussianPartial (k v + 1) m y|)).mono' hm (ae_of_all _ fun qp ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_abs,
    abs_muWeightDensity φ hs hα]
  have h1 := abs_innerOscInt_le m (mul_pos hs (hα v w.succ)) A qp.1 qp.2.2
  have h2 : 0 ≤ muWeightDensity l v w (fun y ↦ |φ y|) s α qp.1 qp.2 :=
    muWeightDensity_nonneg (fun _ ↦ abs_nonneg _) hs hα qp.1 qp.2
  have h3 : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc _ ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          (∫ y, |unitGaussianPartial (k v + 1) m y|) *
          muWeightDensity l v w (fun y ↦ |φ y|) s α qp.1 qp.2 := by gcongr
    _ = _ := by ring

private lemma thetaTildeForm_eq_innerOscInt {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) (a b : ℝ)
    (α : (i : Fin n) → Fin (l i + 1) → ℝ) (A : Set (TargetSpace k)) :
    thetaTildeForm l v w m φ a b α A =
      ∫ s in a..b, s⁻¹ *
        ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          muWeightDensity l v w φ s α qp.1 qp.2 := by
  rw [thetaTildeForm_def]
  refine intervalIntegral.integral_congr fun s _ ↦ congrArg (s⁻¹ * ·) ?_
  refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
  dsimp only
  rw [innerOscInt_eq_filter w m (s * α v w.succ) A qp.1 qp.2]

private lemma integrable_thetaTilde_s_Ioc_of_measurable {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    (w : Fin (l v)) (m : Fin (k v + 1)) {φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ}
    (hφ : Integrable φ) (hφm : Measurable φ) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹ *
      ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
        muWeightDensity l v w φ s α qp.1 qp.2) (Set.Ioc a b) := by
  have hm_joint : Measurable
      (fun sqp : ℝ × (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin sqp.2.2) *
        |innerOscInt m (sqp.1 * α v w.succ) A sqp.2.1 sqp.2.2.2| *
        muWeightDensity l v w φ sqp.1 α sqp.2.1 sqp.2.2) := by
    have hm_mu : Measurable
        (fun sqp : ℝ × (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
          muWeightDensity l v w φ sqp.1 α sqp.2.1 sqp.2.2) := by
      simp_rw [muWeightDensity_apply, rescaledKernel_apply]
      refine (Measurable.mul ?_ ?_).mul ?_
      · exact ((measurable_fst.mul measurable_const).pow_const _).mul
          (hφm.comp (((measurable_fst.mul measurable_const).inv).smul
            ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
              (measurable_fst.comp measurable_snd))))
      · exact Finset.measurable_prod _ fun r _ ↦
          ((measurable_fst.mul measurable_const).pow_const _).mul
            ((continuous_unitGaussian _).measurable.comp
              (((measurable_fst.mul measurable_const).inv).smul
                (((measurable_pi_apply r).comp (measurable_snd.comp (measurable_fst.comp
                  (measurable_snd.comp measurable_snd)))).sub
                  (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp
                    measurable_snd))))))
      · refine Finset.measurable_prod _ fun i _ ↦ ?_
        simp_rw [prodRescaledGaussian_apply, rescaledKernel_apply]
        have hm_xo : Measurable fun sqp : ℝ × (EuclideanSpace ℝ (Fin (k v + 1)) ×
            ConfigRest k l v w) ↦ sqp.2.2.2 i :=
          (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
        exact Finset.measurable_prod _ fun r _ ↦
          ((measurable_fst.mul measurable_const).pow_const _).mul
            ((continuous_unitGaussian _).measurable.comp
              (((measurable_fst.mul measurable_const).inv).smul
                (((measurable_pi_apply r.succ).comp hm_xo).sub
                  ((measurable_pi_apply 0).comp hm_xo))))
    exact ((((measurable_const.indicator (measurableSet_unitCubeProd k)).comp
      (measurable_restOrigin.comp (measurable_snd.comp measurable_snd))).mul
      (continuous_abs.measurable.comp ((measurable_innerOscInt_joint m (α v w.succ) hAm).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))).mul hm_mu
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  have : SigmaFinite
      (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w)) := inferInstance
  refine Integrable.of_bound
    (measurable_id.inv.aestronglyMeasurable.mul
      hm_joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (a⁻¹ * ((∫ y, |unitGaussianPartial (k v + 1) m y|) * ∫ y, |φ y|)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun s hs ↦ ?_
  have hs_pos : 0 < s := ha.trans hs.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
  have hint_le : |∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
      |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
      muWeightDensity l v w φ s α qp.1 qp.2| ≤
      (∫ y, |unitGaussianPartial (k v + 1) m y|) * ∫ y, |φ y| := by
    rw [← Real.norm_eq_abs]
    have hφ_abs : Integrable (fun y ↦ |φ y|) := by simpa only [Real.norm_eq_abs] using hφ.norm
    have hdom := (integrable_cs2_qp v w hφ_abs (fun _ ↦ abs_nonneg _) hs_pos hα).const_mul
      (∫ y, |unitGaussianPartial (k v + 1) m y|)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_thetaTilde_qp v w m hφ hs_pos hα hAm).norm hdom fun qp ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_abs,
        abs_muWeightDensity φ hs_pos hα]
      have h1 := abs_innerOscInt_le m (mul_pos hs_pos (hα v w.succ)) A qp.1 qp.2.2
      have h3 : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) le_rfl
        (muWeightDensity_nonneg (fun _ ↦ abs_nonneg _) hs_pos hα qp.1 qp.2)
        (mul_nonneg h3 (integral_nonneg fun _ ↦ abs_nonneg _))).trans_eq (by ring)
    · rw [integral_const_mul, integral_cs2_qp v w hφ_abs (fun _ ↦ abs_nonneg _) hs_pos hα]
  exact mul_le_mul (inv_anti₀ ha hs.1.le) hint_le (abs_nonneg _) (inv_pos.2 ha).le

private lemma thetaTildeForm_congr_ae_φ {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {φ ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hφψ : φ =ᵐ[volume] ψ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) (A : Set (TargetSpace k)) :
    thetaTildeForm l v w m φ a b α A = thetaTildeForm l v w m ψ a b α A := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  rw [thetaTildeForm_eq_innerOscInt, thetaTildeForm_eq_innerOscInt,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (s⁻¹ * ·) ?_
  have hs_pos : 0 < s := ha.trans hs.1
  have hqmp : QuasiMeasurePreserving
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
        (s * α v 0)⁻¹ • (qp.2.1.1 - qp.1)) volume volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1))))
      (inv_ne_zero (mul_pos hs_pos (hα v 0)).ne')).comp
      ((qmp_sub_E (k v + 1)).comp
        ((MeasurePreserving.id volume).quasiMeasurePreserving.prodMap
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)))
  refine integral_congr_ae ?_
  filter_upwards [hqmp.ae hφψ] with qp hqp
  simp only [muWeightDensity_apply, rescaledKernel_apply, hqp]

private lemma integrable_thetaTilde_s_Ioc {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hφ : Integrable φ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹ *
      ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
        muWeightDensity l v w φ s α qp.1 qp.2) (Set.Ioc a b) := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  let ψ := hφ.aestronglyMeasurable.mk φ
  have hψm : Measurable ψ := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφψ : φ =ᵐ[volume] ψ := hφ.aestronglyMeasurable.ae_eq_mk
  have hψ : Integrable ψ := hφ.congr hφψ
  refine (integrable_thetaTilde_s_Ioc_of_measurable v w m hψ hψm ha hab hα hAm).congr_fun
    (fun s hs ↦ congrArg (s⁻¹ * ·) ?_) measurableSet_Ioc
  have hs_pos : 0 < s := ha.trans hs.1
  have hqmp : QuasiMeasurePreserving
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
        (s * α v 0)⁻¹ • (qp.2.1.1 - qp.1)) volume volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1))))
      (inv_ne_zero (mul_pos hs_pos (hα v 0)).ne')).comp
      ((qmp_sub_E (k v + 1)).comp
        ((MeasurePreserving.id volume).quasiMeasurePreserving.prodMap
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)))
  refine integral_congr_ae ?_
  filter_upwards [hqmp.ae hφψ.symm] with qp hqp
  simp only [muWeightDensity_apply, rescaledKernel_apply, hqp]

private lemma abs_thetaTildeForm_le_abs_φ {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hφ : Integrable φ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    |thetaTildeForm l v w m φ a b α A| ≤
      thetaTildeForm l v w m (fun y ↦ |φ y|) a b α A := by
  have hφ_abs : Integrable (fun y ↦ |φ y|) := by
    simpa only [Real.norm_eq_abs] using hφ.norm
  rw [thetaTildeForm_eq_innerOscInt, thetaTildeForm_eq_innerOscInt,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrable_thetaTilde_s_Ioc v w m hφ ha hab hα hAm).norm
    (integrable_thetaTilde_s_Ioc v w m hφ_abs ha hab hα hAm)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)))
  have hs_pos : 0 < s := ha.trans hs.1
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hs_pos).le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_thetaTilde_qp v w m hφ hs_pos hα hAm).norm
    (integrable_thetaTilde_qp v w m hφ_abs hs_pos hα hAm) fun qp ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_abs,
    abs_muWeightDensity φ hs_pos hα]

/-- **Reduction of `thetaForm` to `thetaTildeForm`** (`\eqref{tobd}`, `main.tex:461`). -/
private lemma abs_thetaForm_le_sum_thetaTildeForm {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    |thetaForm l v a b α A| ≤
      2 * ∑ w : Fin (l v), ∑ m : Fin (k v + 1),
        thetaTildeForm l v w m (fun y ↦ |unitGaussianPartial (k v + 1) m y|) a b
          (Function.update α v (Function.update (Function.update (α v) 0
            ((Real.sqrt 2)⁻¹ * α v w.succ)) w.succ ((Real.sqrt 2)⁻¹ * α v w.succ))) A := by
  let α_w : Fin (l v) → (i : Fin n) → Fin (l i + 1) → ℝ := fun w ↦
    Function.update α v (Function.update (Function.update (α v) 0
      ((Real.sqrt 2)⁻¹ * α v w.succ)) w.succ ((Real.sqrt 2)⁻¹ * α v w.succ))
  have hαw_pos : ∀ w i r, 0 < α_w w i r := fun w i r ↦ by
    rcases eq_or_ne i v with rfl | hi
    · simp only [α_w, Function.update_self]
      rcases eq_or_ne r w.succ with rfl | hrw
      · simp only [Function.update_self]
        exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα i w.succ)
      · simp only [Function.update_of_ne hrw]
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [Function.update_self]
          exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα i w.succ)
        · simp only [Function.update_of_ne hr0]; exact hα i r
    · simp only [α_w, Function.update_of_ne hi]; exact hα i r
  have hαw_v0 : ∀ w, α_w w v 0 = (Real.sqrt 2)⁻¹ * α v w.succ := fun w ↦ by
    simp [α_w, (Fin.succ_ne_zero w).symm]
  have hαw_vw : ∀ w, α_w w v w.succ = (Real.sqrt 2)⁻¹ * α v w.succ := fun w ↦ by simp [α_w]
  have hαw_vr : ∀ w (r : {r : Fin (l v) // r ≠ w}), α_w w v r.1.succ = α v r.1.succ := fun w r ↦ by
    have hne : r.1.succ ≠ w.succ := fun h ↦ r.2 (Fin.succ_injective _ h)
    simp [α_w, Function.update_of_ne hne]
  have hαw_ne : ∀ w (i : {i : Fin n // i ≠ v}), α_w w i.1 = α i.1 := fun w i ↦ by simp [α_w, i.2]
  have hφ_abs : ∀ m : Fin (k v + 1),
      Integrable (fun y ↦ |unitGaussianPartial (k v + 1) m y|) := fun m ↦ by
    simpa only [Real.norm_eq_abs] using (integrable_unitGaussianPartial _ m).norm
  rw [thetaForm_def, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab]
  simp_rw [thetaTildeForm_eq_innerOscInt, intervalIntegral.integral_of_le hab]
  have hint_rhs : IntegrableOn (fun s : ℝ ↦
      2 * ∑ w : Fin (l v), ∑ m : Fin (k v + 1), s⁻¹ *
        ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          |innerOscInt m (s * α_w w v w.succ) A qp.1 qp.2.2| *
          muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s (α_w w) qp.1 qp.2)
      (Set.Ioc a b) :=
    (integrable_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun m _ ↦
      integrable_thetaTilde_s_Ioc v w m (hφ_abs m) ha hab (hαw_pos w) hAm).const_mul 2
  have hpt_s : ∀ s ∈ Set.Ioc a b,
      ‖-(s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
        (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i)))‖ ≤
      2 * ∑ w : Fin (l v), ∑ m : Fin (k v + 1), s⁻¹ *
        ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          |innerOscInt m (s * α_w w v w.succ) A qp.1 qp.2.2| *
          muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s (α_w w)
            qp.1 qp.2 := by
    intro s hs
    have hs_pos : 0 < s := ha.trans hs.1
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
    have hsum_x : -(∫ x : ConfigSpace k l, hypergraphProdInd A x *
        (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) =
        ∑ w : Fin (l v), -(∫ x : ConfigSpace k l, hypergraphProdInd A x *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
              (diffConfig x v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
                (diffConfig x v r)) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) := by
      rw [Finset.sum_neg_distrib]; congr 1
      have hterm_int : ∀ w : Fin (l v), Integrable (fun x : ConfigSpace k l ↦
          hypergraphProdInd A x *
            ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
                (diffConfig x v w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
                  (diffConfig x v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) := by
        intro w
        have hm_w : Measurable (fun x : ConfigSpace k l ↦ hypergraphProdInd A x *
            ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
                (diffConfig x v w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
                  (diffConfig x v r)) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s
                (diffConfig x i))) := by
          refine (measurable_hypergraphProdInd hAm).mul (Measurable.mul (Measurable.mul ?_ ?_) ?_)
          · exact (measurable_rescaledKernel_cont (continuous_unitGaussianLaplacian _) _).comp
              ((measurable_pi_apply w).comp (measurable_diffConfig v))
          · exact Finset.measurable_prod _ fun r _ ↦
              (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
                ((measurable_pi_apply r).comp (measurable_diffConfig v))
          · refine Finset.measurable_prod _ fun i _ ↦ ?_
            simp_rw [prodRescaledGaussian_apply]
            exact Finset.measurable_prod _ fun r _ ↦
              (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
                ((measurable_pi_apply r).comp (measurable_diffConfig i))
        rw [← (volume_preserving_configOriginDiffEquiv k l).integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        obtain ⟨C_w, _, hCw_bd⟩ :=
          exists_bound_thetaForm_summand_of_Icc k l hs_pos le_rfl hα v w
        have hdom_w := (integrable_xiForm_originDiff l
          (mul_pos (Real.sqrt_pos.2 zero_lt_two) hs_pos) hα hA hAm).const_mul
          (2 * Real.pi * s * C_w)
        refine hdom_w.mono' (hm_w.comp (configOriginDiffEquiv k l).measurable).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        simp only [Function.comp_def, configOriginDiffEquiv_apply, diffConfig_configOfOriginDiff]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hypergraphProdInd_nonneg A _)]
        have hpt_q := hCw_bd (Set.left_mem_Icc.2 le_rfl) q.2
        have hpi_s : 0 < 2 * Real.pi * s := mul_pos Real.two_pi_pos hs_pos
        have hmul_q : |((rescaledKernel (k v + 1) (s * α v w.succ)
                (unitGaussianLaplacian (k v + 1)) (q.2 v w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (q.2 v r)) *
              ∏ i ∈ Finset.univ.erase v,
                prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (q.2 i))| ≤
            (2 * Real.pi * s * C_w) *
              ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ)
                (Real.sqrt 2 * s) (q.2 i) := by
          have heq : |(rescaledKernel (k v + 1) (s * α v w.succ)
                  (unitGaussianLaplacian (k v + 1)) (q.2 v w) *
                ∏ r ∈ Finset.univ.erase w,
                  rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1)) (q.2 v r)) *
                ∏ i ∈ Finset.univ.erase v,
                  prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (q.2 i)| =
              (2 * Real.pi * s) * |(2 * Real.pi * s)⁻¹ *
                ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
                    (q.2 v w) *
                  ∏ r ∈ Finset.univ.erase w,
                    rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
                      (q.2 v r)) *
                  ∏ i ∈ Finset.univ.erase v,
                    prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (q.2 i))| := by
            rw [← abs_of_pos hpi_s, ← abs_mul, abs_of_pos hpi_s]
            congr 1; field_simp [hpi_s.ne']
          rw [heq]
          exact (mul_le_mul_of_nonneg_left hpt_q hpi_s.le).trans_eq (by ring)
        calc hypergraphProdInd A (configOfOriginDiff q.1 q.2) * |_ * _|
            ≤ hypergraphProdInd A (configOfOriginDiff q.1 q.2) *
                ((2 * Real.pi * s * C_w) * ∏ i : Fin n, prodRescaledGaussian (k i + 1) (l i)
                  (fun r ↦ α i r.succ) (Real.sqrt 2 * s) (q.2 i)) :=
              mul_le_mul_of_nonneg_left hmul_q (hypergraphProdInd_nonneg A _)
          _ = _ := by ring
      rw [← integral_finsetSum Finset.univ fun w _ ↦ hterm_int w]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [prodRescaledGaussianLaplacian_apply, Finset.sum_mul, Finset.mul_sum]
    rw [← abs_neg, hsum_x]
    calc s⁻¹ * |∑ w : Fin (l v), _|
        ≤ s⁻¹ * ∑ w : Fin (l v), |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hs_pos).le
      _ ≤ 2 * ∑ w : Fin (l v), ∑ m : Fin (k v + 1), s⁻¹ *
            ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
              (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
              |innerOscInt m (s * α_w w v w.succ) A qp.1 qp.2.2| *
              muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s (α_w w)
                qp.1 qp.2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [neg_spatial_laplacian_summand_eq v w hs_pos hα hA hAm, abs_mul,
            abs_of_pos zero_lt_two, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          refine ((mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (inv_pos.2 hs_pos).le).trans_eq
            (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hs_pos).le
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hmu_eq : ∀ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
              |muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s
                (Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)))
                qp.1 qp.2| =
              muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s (α_w w)
                qp.1 qp.2 := fun qp ↦ by
            rw [muWeightDensity_apply, muWeightDensity_apply, abs_mul, abs_mul,
              show Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ))
                v 0 = α_w w v 0 by simp [hαw_v0],
              abs_rescaledKernel (mul_pos hs_pos (hαw_pos w v 0)),
              abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
                rescaledKernel_nonneg (mul_pos hs_pos (pos_update_v0_local w hα v r.1.succ)).le
                  unitGaussian_nonneg _),
              abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                prodRescaledGaussian_nonneg (fun r ↦ (pos_update_v0_local w hα i.1 r.succ).le)
                  hs_pos.le _)]
            congr 1
            · congr 1
              exact Finset.prod_congr rfl fun r _ ↦ by simp [Fin.succ_ne_zero, hαw_vr w r]
            · exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2, hαw_ne w i]
          have hdom_qp := integrable_thetaTilde_qp v w m (hφ_abs m) hs_pos (hαw_pos w) hAm
          have hpt_qp : ∀ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
              ‖(sliceInd A qp.2.1.1 qp.2.2 *
                  ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
                innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) A qp.1 qp.2.2 *
                muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s
                  (Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)))
                  qp.1 qp.2‖ ≤
              (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
              |innerOscInt m (s * α_w w v w.succ) A qp.1 qp.2.2| *
              muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s (α_w w)
                qp.1 qp.2 := fun qp ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, hmu_eq qp, hαw_vw w,
              abs_of_nonneg (mul_nonneg (sliceInd_nonneg _ _ _)
                (Finset.prod_nonneg fun _ _ ↦ sliceInd_nonneg _ _ _))]
            have h1 : sliceInd A qp.2.1.1 qp.2.2 *
                ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2 ≤
                (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
              rw [indicator_restOrigin_eq_mul]
              refine (mul_le_of_le_one_right (sliceInd_nonneg _ _ _)
                ((Finset.prod_le_prod₀ (fun _ _ ↦ sliceInd_nonneg _ _ _)
                  (fun _ _ ↦ sliceInd_le_one _ _ _)).trans (by simp))).trans
                (sliceInd_le_cube hA qp.2.1.1 qp.2.2)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (muWeightDensity_nonneg (fun _ ↦ abs_nonneg _) hs_pos (hαw_pos w) qp.1 qp.2)
          have hlhs_meas : AEStronglyMeasurable
              (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
                (sliceInd A qp.2.1.1 qp.2.2 *
                  ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
                innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) A qp.1 qp.2.2 *
                muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s
                  (Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)))
                  qp.1 qp.2) volume := by
            have hm_sl : Measurable
                (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
                  sliceInd A qp.2.1.1 qp.2.2 *
                    ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) := by
              refine ((measurable_sliceInd hAm).comp
                ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
                  (measurable_snd.comp measurable_snd))).mul
                (Finset.measurable_prod Finset.univ fun (r : {r : Fin (l v) // r ≠ w}) _ ↦ ?_)
              have hm_r : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) ×
                  ConfigRest k l v w ↦ (qp.2.1.2 r, qp.2.2)) :=
                ((measurable_pi_apply r).comp (measurable_snd.comp (measurable_fst.comp
                  measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
              exact (measurable_sliceInd hAm).comp hm_r
            have hm_osc : Measurable
                (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
                  innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) A qp.1 qp.2.2) :=
              (measurable_innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) hAm).comp
                (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
            exact ((hm_sl.mul hm_osc).aestronglyMeasurable).mul
              (aestronglyMeasurable_muWeightDensity v w (integrable_unitGaussianPartial _ m) s
                (Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ))))
          have hlhs_int : Integrable
              (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
                ‖(sliceInd A qp.2.1.1 qp.2.2 *
                  ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
                innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) A qp.1 qp.2.2 *
                muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s
                  (Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)))
                  qp.1 qp.2‖) :=
            (hdom_qp.mono' hlhs_meas (ae_of_all _ hpt_qp)).norm
          exact integral_mono hlhs_int hdom_qp hpt_qp
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ -(s⁻¹ * ∫ x : ConfigSpace k l, hypergraphProdInd A x *
      (prodRescaledGaussianLaplacian (k v + 1) (l v) (fun r ↦ α v r.succ) s (diffConfig x v) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))))
      (Set.Ioc a b) :=
    integrable_thetaForm_s_Ioc l v ha hab hα hA hAm
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint_lhs.norm hint_rhs
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hpt_s))).trans_eq ?_)
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun w _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
      integrable_thetaTilde_s_Ioc v w m (hφ_abs m) ha hab (hαw_pos w) hAm]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦
    integrable_thetaTilde_s_Ioc v w m (hφ_abs m) ha hab (hαw_pos w) hAm]

private lemma integrable_p1_psi_gaussian {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : Integrable ψ) (hψm : Measurable ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) :
    Integrable (fun p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))) ↦
      rescaledKernel (k v + 1) (s * α v 0) ψ (p1.1 - q) *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p1.2 r - p1.1)) := by
  have hm : Measurable (fun p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
      ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))) ↦
      rescaledKernel (k v + 1) (s * α v 0) ψ (p1.1 - q) *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p1.2 r - p1.1)) := by
    refine (((hψm.comp (measurable_const_smul _)).const_mul _).comp
      (measurable_fst.sub measurable_const)).mul (Finset.measurable_prod _ fun r _ ↦ ?_)
    exact (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
      (((measurable_pi_apply r).comp measurable_snd).sub measurable_fst)
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x0 ↦ ?_, ?_⟩
  · rw [volume_pi]; dsimp only
    exact (Integrable.fintype_prod
      (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
        rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0))
      fun r ↦
        (integrable_rescaledKernel (s * α v r.1.succ) (integrable_unitGaussian _)).comp_sub_right
          x0).const_mul _
  · have hev : ∀ x0 : EuclideanSpace ℝ (Fin (k v + 1)),
        ∫ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
          ‖rescaledKernel (k v + 1) (s * α v 0) ψ (x0 - q) *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0)‖ =
        rescaledKernel (k v + 1) (s * α v 0) ψ (x0 - q) := fun x0 ↦ by
      have hnn : ∀ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
          0 ≤ rescaledKernel (k v + 1) (s * α v 0) ψ (x0 - q) *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0) :=
        fun _ ↦ mul_nonneg (rescaledKernel_nonneg (mul_pos hs (hα v 0)).le hψ_nn _)
          (Finset.prod_nonneg fun r _ ↦
            rescaledKernel_nonneg (mul_pos hs (hα v r.1.succ)).le unitGaussian_nonneg _)
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _), integral_const_mul]
      rw [integral_fintype_prod_volume_eq_prod
        (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0)),
        Finset.prod_eq_one fun r _ ↦ by
          rw [integral_sub_right_eq_self,
            integral_rescaledKernel_unitGaussian (mul_pos hs (hα v r.1.succ))], mul_one]
    simp_rw [hev]
    exact (integrable_rescaledKernel (s * α v 0) hψ).comp_sub_right q

private lemma integral_p1_psi_gaussian {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : Integrable ψ) (hψm : Measurable ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) :
    ∫ p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))),
      rescaledKernel (k v + 1) (s * α v 0) ψ (p1.1 - q) *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p1.2 r - p1.1) = ∫ y, ψ y := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_p1_psi_gaussian v w hψ hψm hψ_nn hs hα q)]
  have hinner : ∀ x0 : EuclideanSpace ℝ (Fin (k v + 1)),
      ∫ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
        rescaledKernel (k v + 1) (s * α v 0) ψ (x0 - q) *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0) =
      rescaledKernel (k v + 1) (s * α v 0) ψ (x0 - q) := fun x0 ↦ by
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
        rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0)),
      Finset.prod_eq_one fun r _ ↦ by
        rw [integral_sub_right_eq_self,
          integral_rescaledKernel_unitGaussian (mul_pos hs (hα v r.1.succ))], mul_one]
  rw [integral_congr_ae (ae_of_all _ hinner), integral_sub_right_eq_self,
    integral_rescaledKernel (mul_pos hs (hα v 0))]

private lemma integrable_innerOscInt_sq_mul_other {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    (m : Fin (k v + 1)) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Integrable (fun qo : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) ↦
      innerOscInt m t A qo.1 qo.2 ^ 2 *
        ∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qo.2 i r.succ - qo.2 i 0)) := by
  let E_v := EuclideanSpace ℝ (Fin (k v + 1))
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  let B : ℝ := ∫ y, |unitGaussianPartial (k v + 1) m y|
  let G : E_v → ℝ := fun q ↦
    ∫ z : E_v, (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z *
      |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)|
  have hm_qz : Measurable (fun qz : E_v × E_v ↦
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) qz.2 *
        |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (qz.2 - qz.1)|) :=
    ((measurable_const.indicator (EuclideanSpace.measurableSet_unitCube _)).comp measurable_snd).mul
      (continuous_abs.measurable.comp
        ((measurable_rescaledKernel_cont (continuous_unitGaussianPartial _ m) t).comp
          (measurable_snd.sub measurable_fst)))
  have hqz_int : Integrable (fun qz : E_v × E_v ↦
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) qz.2 *
        |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (qz.2 - qz.1)|) := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff' hm_qz.aestronglyMeasurable).2 ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · dsimp only
      exact ((integrable_rescaledKernel t (integrable_unitGaussianPartial _ m)).norm.comp_sub_left
        z).const_mul _
    · have hq_int : ∀ z : E_v, ∫ q : E_v,
          ‖(EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) (q, z).2 *
            |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m)
              ((q, z).2 - (q, z).1)|‖ =
          B * (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
        dsimp only
        simp only [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), abs_abs]
        rw [integral_const_mul]
        simp_rw [abs_rescaledKernel ht]
        change _ * ∫ q : E_v, rescaledKernel (k v + 1) t
            (fun u ↦ |unitGaussianPartial (k v + 1) m u|) (z - q) = _
        rw [integral_sub_left_eq_self (μ := volume) (fun x ↦ rescaledKernel (k v + 1) t
            (fun u ↦ |unitGaussianPartial (k v + 1) m u|) x) z,
          integral_rescaledKernel ht, mul_comm]
      simp_rw [hq_int]
      exact (integrable_unitCube_ind (k v + 1)).const_mul B
  have hG_int : Integrable G volume := by simpa only [G] using hqz_int.integral_prod_left
  have hm_lhs : Measurable (fun qo : E_v × O ↦
      innerOscInt m t A qo.1 qo.2 ^ 2 *
        ∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qo.2 i r.succ - qo.2 i 0)) :=
    (((measurable_innerOscInt m t hAm).pow_const 2).mul
      ((measurable_otherFactors_gaussian s α).comp measurable_snd))
  have hdom :=
    (hG_int.mul_prod (integrable_otherFactors_cube_gaussian (k := k) (v := v) s α)).const_mul B
  refine hdom.mono' hm_lhs.aestronglyMeasurable (ae_of_all _ fun ⟨q, xo⟩ ↦ ?_)
  have hprod_nn : 0 ≤ ∏ i : {i : Fin n // i ≠ v},
      prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
        (fun r ↦ xo i r.succ - xo i 0) :=
    Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hprod_nn]
  have hosc_B : |innerOscInt m t A q xo| ≤ B := abs_innerOscInt_le m ht A q xo
  have hint_slice : Integrable (fun z : E_v ↦
      ‖sliceInd A z xo *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)‖) := by
    refine ((integrable_rescaledKernel t (integrable_unitGaussianPartial _ m)).norm.comp_sub_right
      q).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (((measurable_sliceInd hAm).comp (measurable_id.prodMk measurable_const)).mul
        ((measurable_rescaledKernel_cont (continuous_unitGaussianPartial _ m) t).comp
          (measurable_id.sub measurable_const))).norm.aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sliceInd_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sliceInd_le_one _ _ _)
  have hint_cube : Integrable (fun z : E_v ↦
      (∏ i : {i : Fin n // i ≠ v},
        (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0)) *
      ((EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z *
        |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)|)) := by
    refine (((integrable_rescaledKernel t (integrable_unitGaussianPartial _ m)).norm.comp_sub_right
      q).const_mul (1 : ℝ)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (measurable_const.mul
        ((measurable_const.indicator (EuclideanSpace.measurableSet_unitCube _)).mul
          (continuous_abs.measurable.comp
            ((measurable_rescaledKernel_cont (continuous_unitGaussianPartial _ m) t).comp
              (measurable_id.sub measurable_const))))).aestronglyMeasurable
    · have hnn1 : 0 ≤ ∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0) :=
        Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hnn2 : 0 ≤ (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_abs]
      have hpr1 : ∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          fun _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      have hcub1 : (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 :=
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z
      calc _ ≤ 1 * (1 * |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)|) :=
            by gcongr
        _ = _ := by ring
  have hosc_G : |innerOscInt m t A q xo| ≤ (∏ i : {i : Fin n // i ≠ v},
        (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0)) * G q := by
    rw [← Real.norm_eq_abs, innerOscInt_def]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_slice hint_cube fun z ↦
      ?_).trans_eq (integral_const_mul _ _))
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sliceInd_nonneg _ _ _), Real.norm_eq_abs]
    have hsc := sliceInd_le_cube hA z xo
    have hkr := abs_nonneg (rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q))
    exact (mul_le_mul_of_nonneg_right hsc hkr).trans_eq (by ring)
  have hsq_le : innerOscInt m t A q xo ^ 2 ≤ B * (G q * ∏ i : {i : Fin n // i ≠ v},
        (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0)) := by
    rw [← sq_abs (innerOscInt m t A q xo), sq]
    exact (mul_le_mul hosc_B hosc_G (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq
      (by ring)
  calc innerOscInt m t A q xo ^ 2 * _
      ≤ (B * (G q * ∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (xo i 0))) * _ :=
        mul_le_mul_of_nonneg_right hsq_le hprod_nn
    _ = _ := by ring

/-- **Cauchy–Schwarz square estimate for `thetaTildeForm`** (`\eqref{cs11}`–`\eqref{theta-2}`):
For `ψ ≥ 0` integrable, `(thetaTildeForm l v w m ψ a b α A) ^ 2 ≤
  (1 / 2) * (∫ y, ψ y) ^ 2 * Real.log (b / a) * thetaForm l' v a b α' A`, where `l' = update l v 1`
and `α' = update α v (fun _ ↦ √2 * α v w.succ)`. -/
private lemma sq_thetaTildeForm_le {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : Integrable ψ)
    (hψ_nn : ∀ y, 0 ≤ ψ y) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    thetaTildeForm l v w m ψ a b α A ^ 2 ≤
      (1 / 2) * (∫ y, ψ y) ^ 2 * Real.log (b / a) *
        thetaForm (Function.update l v 1) v a b
          (fun i ↦ if hi : i = v then fun _ ↦ Real.sqrt 2 * α v w.succ
            else fun r ↦ α i (r.cast (by simp [Function.update_of_ne hi]))) A := by
  let ψ0 := hψ.aestronglyMeasurable.mk ψ
  let ψ' : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ := fun y ↦ max (ψ0 y) 0
  have hψ'm : Measurable ψ' := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max
    measurable_const
  have hψ'_nn : ∀ y, 0 ≤ ψ' y := fun _ ↦ le_max_right _ _
  have hψψ' : ψ =ᵐ[volume] ψ' := by
    filter_upwards [hψ.aestronglyMeasurable.ae_eq_mk] with y hy
    dsimp only [ψ', ψ0]
    rw [← hy, max_eq_left (hψ_nn y)]
  have hψ' : Integrable ψ' := hψ.congr hψψ'
  rw [thetaTildeForm_congr_ae_φ v w m hψψ' ha hab hα A, integral_congr_ae hψψ']
  let E_v := EuclideanSpace ℝ (Fin (k v + 1))
  let P₁ := E_v × ({r : Fin (l v) // r ≠ w} → E_v)
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  have : SigmaFinite (volume : Measure (E_v × ConfigRest k l v w)) := inferInstance
  let μ : Measure (ℝ × (E_v × ConfigRest k l v w)) :=
    (volume.restrict (Set.Ioc a b)).prod volume
  let f : ℝ × (E_v × ConfigRest k l v w) → ℝ := fun sqp ↦
    Real.sqrt (sqp.1⁻¹ * muWeightDensity l v w ψ' sqp.1 α sqp.2.1 sqp.2.2) *
      |innerOscInt m (sqp.1 * α v w.succ) A sqp.2.1 sqp.2.2.2|
  let g : ℝ × (E_v × ConfigRest k l v w) → ℝ := fun sqp ↦
    Real.sqrt (sqp.1⁻¹ * muWeightDensity l v w ψ' sqp.1 α sqp.2.1 sqp.2.2) *
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin sqp.2.2)
  have hm_mu : Measurable (fun sqp : ℝ × (E_v × ConfigRest k l v w) ↦
      muWeightDensity l v w ψ' sqp.1 α sqp.2.1 sqp.2.2) := by
    simp_rw [muWeightDensity_apply, rescaledKernel_apply]
    refine (Measurable.mul ?_ ?_).mul ?_
    · exact ((measurable_fst.mul measurable_const).pow_const _).mul
        (hψ'm.comp (((measurable_fst.mul measurable_const).inv).smul
          ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
            (measurable_fst.comp measurable_snd))))
    · exact Finset.measurable_prod _ fun r _ ↦
        ((measurable_fst.mul measurable_const).pow_const _).mul
          ((continuous_unitGaussian _).measurable.comp
            (((measurable_fst.mul measurable_const).inv).smul
              (((measurable_pi_apply r).comp (measurable_snd.comp (measurable_fst.comp
                (measurable_snd.comp measurable_snd)))).sub
                (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp
                  measurable_snd))))))
    · refine Finset.measurable_prod _ fun i _ ↦ ?_
      simp_rw [prodRescaledGaussian_apply, rescaledKernel_apply]
      have hm_xo : Measurable
          (fun sqp : ℝ × (E_v × ConfigRest k l v w) ↦ sqp.2.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact Finset.measurable_prod _ fun r _ ↦
        ((measurable_fst.mul measurable_const).pow_const _).mul
          ((continuous_unitGaussian _).measurable.comp
            (((measurable_fst.mul measurable_const).inv).smul
              (((measurable_pi_apply r.succ).comp hm_xo).sub
                ((measurable_pi_apply 0).comp hm_xo))))
  have hm_f : Measurable f :=
    (Real.continuous_sqrt.measurable.comp (measurable_fst.inv.mul hm_mu)).mul
      (continuous_abs.measurable.comp ((measurable_innerOscInt_joint m (α v w.succ) hAm).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hm_g : Measurable g :=
    (Real.continuous_sqrt.measurable.comp (measurable_fst.inv.mul hm_mu)).mul
      ((measurable_const.indicator (measurableSet_unitCubeProd k)).comp
        (measurable_restOrigin.comp (measurable_snd.comp measurable_snd)))
  have hae_s : ∀ᵐ sqp ∂μ, sqp.1 ∈ Set.Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hg2_eq : ∀ᵐ sqp ∂μ, g sqp ^ 2 =
      sqp.1⁻¹ * ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin sqp.2.2) *
        muWeightDensity l v w ψ' sqp.1 α sqp.2.1 sqp.2.2) := by
    filter_upwards [hae_s] with ⟨s, qp⟩ hs
    have hs_pos : 0 < s := ha.trans hs.1
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_pos.2 hs_pos).le
      (muWeightDensity_nonneg hψ'_nn hs_pos hα qp.1 qp.2))]
    have hind2 : ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2)) ^ 2 =
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
      by_cases hm : restOrigin qp.2 ∈ unitCubeProd k <;> simp [hm]
    rw [hind2]; ring
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg2_int : Integrable (fun sqp ↦ g sqp ^ 2) μ := by
    refine (integrable_prod_iff (hm_g.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs ↦ ?_
      have hs_pos : 0 < s := ha.trans hs.1
      refine ((integrable_cs2_qp v w hψ' hψ'_nn hs_pos hα).const_mul s⁻¹).congr
        (ae_of_all _ fun qp ↦ ?_)
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_pos.2 hs_pos).le
        (muWeightDensity_nonneg hψ'_nn hs_pos hα qp.1 qp.2))]
      have hind2 : ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2)) ^ 2 =
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
        by_cases hm : restOrigin qp.2 ∈ unitCubeProd k <;> simp [hm]
      rw [hind2]; ring
    · refine Integrable.of_bound
        ((hm_g.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (a⁻¹ * ∫ y, ψ' y) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs ↦ ?_
      have hs_pos : 0 < s := ha.trans hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hev : ∫ qp : E_v × ConfigRest k l v w, ‖g (s, qp) ^ 2‖ =
          s⁻¹ * ∫ y, ψ' y := by
        calc _ = ∫ qp, s⁻¹ * ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
              muWeightDensity l v w ψ' s α qp.1 qp.2) :=
              integral_congr_ae (ae_of_all _ fun qp ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                dsimp only [g]
                rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_pos.2 hs_pos).le
                  (muWeightDensity_nonneg hψ'_nn hs_pos hα qp.1 qp.2))]
                have hind2 : ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2)) ^ 2 =
                    (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
                  by_cases hm : restOrigin qp.2 ∈ unitCubeProd k <;> simp [hm]
                rw [hind2]; ring)
          _ = s⁻¹ * ∫ y, ψ' y := by
              rw [integral_const_mul, integral_cs2_qp v w hψ' hψ'_nn hs_pos hα]
      rw [hev]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hs.1.le) (integral_nonneg hψ'_nn)
  have hg2_val : ∫ sqp, g sqp ^ 2 ∂μ = Real.log (b / a) * ∫ y, ψ' y := by
    rw [integral_prod _ hg2_int]
    have hinner : ∀ s ∈ Set.Ioc a b,
        ∫ qp : E_v × ConfigRest k l v w, g (s, qp) ^ 2 = s⁻¹ * ∫ y, ψ' y := fun s hs ↦ by
      have hs_pos : 0 < s := ha.trans hs.1
      calc _ = ∫ qp, s⁻¹ * ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
            muWeightDensity l v w ψ' s α qp.1 qp.2) :=
            integral_congr_ae (ae_of_all _ fun qp ↦ by
              dsimp only [g]
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_pos.2 hs_pos).le
                (muWeightDensity_nonneg hψ'_nn hs_pos hα qp.1 qp.2))]
              have hind2 : ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2)) ^ 2 =
                  (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
                by_cases hm : restOrigin qp.2 ∈ unitCubeProd k <;> simp [hm]
              rw [hind2]; ring)
        _ = _ := by rw [integral_const_mul, integral_cs2_qp v w hψ' hψ'_nn hs_pos hα]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_mul_const,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  let l' : Fin n → ℕ := Function.update l v 1
  let α' : (i : Fin n) → Fin (l' i + 1) → ℝ := fun i ↦
    if hi : i = v then fun _ ↦ Real.sqrt 2 * α v w.succ
    else fun r ↦ α i (r.cast (by simp [l', Function.update_of_ne hi]))
  have hα'_pos : ∀ i r, 0 < α' i r := fun i r ↦ by
    by_cases hi : i = v
    · simp only [α', hi, ↓reduceDIte]; exact mul_pos (Real.sqrt_pos.2 zero_lt_two) (hα v w.succ)
    · simp only [α', hi, ↓reduceDIte]; exact hα i _
  have hinner_sq_le : ∀ s ∈ Set.Ioc a b,
      Integrable (fun qp : E_v × ConfigRest k l v w ↦ f (s, qp) ^ 2) ∧
      ∫ qp : E_v × ConfigRest k l v w, f (s, qp) ^ 2 ≤
        (1 / 2) * (∫ y, ψ' y) * (s⁻¹ * -(∫ x : ConfigSpace k l', hypergraphProdInd A x *
          (prodRescaledGaussianLaplacian (k v + 1) (l' v) (fun r ↦ α' v r.succ) s
              (diffConfig x v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l' i) (fun r ↦ α' i r.succ) s
                (diffConfig x i)))) := by
    intro s hs
    have hs_pos : 0 < s := ha.trans hs.1
    have : SigmaFinite (volume : Measure O) := inferInstance
    have : SigmaFinite (volume : Measure P₁) := inferInstance
    have hmp_re := mp_reorgEquiv_vol E_v O P₁
    let F_re : (E_v × O) × P₁ → ℝ := fun qop ↦
      s⁻¹ * ((rescaledKernel (k v + 1) (s * α v 0) ψ' (qop.2.1 - qop.1.1) *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
              (qop.2.2 r - qop.2.1)) *
        (innerOscInt m (s * α v w.succ) A qop.1.1 qop.1.2 ^ 2 *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qop.1.2 i r.succ - qop.1.2 i 0)))
    have hcomp_eq : (fun qop : (E_v × O) × P₁ ↦ f (s, reorgEquiv E_v O P₁ qop) ^ 2) = F_re := by
      ext ⟨⟨q, xo⟩, p1⟩
      dsimp only [f, F_re]
      rw [reorgEquiv_apply, mul_pow, Real.sq_sqrt (mul_nonneg (inv_pos.2 hs_pos).le
        (muWeightDensity_nonneg hψ'_nn hs_pos hα q (p1, xo))), sq_abs, muWeightDensity_apply]
      ring
    have hm_F : Measurable F_re := by
      have hm1 : Measurable (fun qop : (E_v × O) × P₁ ↦
          rescaledKernel (k v + 1) (s * α v 0) ψ' (qop.2.1 - qop.1.1) *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
              (qop.2.2 r - qop.2.1)) := by
        refine (((hψ'm.comp (measurable_const_smul _)).const_mul _).comp
          ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).mul
          (Finset.measurable_prod _ fun r _ ↦
            (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
              (((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)).sub
                (measurable_fst.comp measurable_snd)))
      have hm2 : Measurable (fun qop : (E_v × O) × P₁ ↦
          innerOscInt m (s * α v w.succ) A qop.1.1 qop.1.2 ^ 2 *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qop.1.2 i r.succ - qop.1.2 i 0)) :=
        (((measurable_innerOscInt m (s * α v w.succ) hAm).comp measurable_fst).pow_const 2).mul
          ((measurable_otherFactors_gaussian s α).comp (measurable_snd.comp measurable_fst))
      exact measurable_const.mul (hm1.mul hm2)
    have hF_int : Integrable F_re volume := by
      rw [Measure.volume_eq_prod]
      refine (integrable_prod_iff hm_F.aestronglyMeasurable).2 ⟨ae_of_all _ fun qo ↦ ?_, ?_⟩
      · have hmul := ((integrable_p1_psi_gaussian v w hψ' hψ'm hψ'_nn hs_pos hα qo.1).mul_const
            (innerOscInt m (s * α v w.succ) A qo.1 qo.2 ^ 2 *
              ∏ i : {i : Fin n // i ≠ v}, prodRescaledGaussian (k i.1 + 1) (l i.1)
                (fun r ↦ α i.1 r.succ) s (fun r ↦ qo.2 i r.succ - qo.2 i 0))).const_mul s⁻¹
        simpa only [F_re] using hmul
      · have hnorm_eq : ∀ qo : E_v × O, ∫ p1 : P₁, ‖F_re (qo, p1)‖ =
            (s⁻¹ * (∫ y, ψ' y)) * (innerOscInt m (s * α v w.succ) A qo.1 qo.2 ^ 2 *
              ∏ i : {i : Fin n // i ≠ v},
                prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                  (fun r ↦ qo.2 i r.succ - qo.2 i 0)) := fun qo ↦ by
          have hnn : ∀ p1 : P₁, 0 ≤ F_re (qo, p1) := fun p1 ↦
            mul_nonneg (inv_pos.2 hs_pos).le (mul_nonneg
              (mul_nonneg (rescaledKernel_nonneg (mul_pos hs_pos (hα v 0)).le hψ'_nn _)
                (Finset.prod_nonneg fun r _ ↦
                  rescaledKernel_nonneg (mul_pos hs_pos (hα v r.1.succ)).le unitGaussian_nonneg _))
              (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦
                prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs_pos.le _)))
          rw [show (∫ p1 : P₁, ‖F_re (qo, p1)‖) = ∫ p1 : P₁, F_re (qo, p1) from
            integral_congr_ae (ae_of_all _ fun p1 ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hnn p1)])]
          dsimp only [F_re]
          rw [integral_const_mul, integral_mul_const,
            integral_p1_psi_gaussian v w hψ' hψ'm hψ'_nn hs_pos hα qo.1]
          ring
        simp_rw [hnorm_eq]
        exact (integrable_innerOscInt_sq_mul_other v m (mul_pos hs_pos (hα v w.succ)) hs_pos hα hA
          hAm).const_mul _
    have hf2_int : Integrable (fun qp : E_v × ConfigRest k l v w ↦ f (s, qp) ^ 2) := by
      rw [← hmp_re.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simpa only [Function.comp_def, hcomp_eq] using hF_int
    refine ⟨hf2_int, ?_⟩
    have hf2_val : ∫ qp : E_v × ConfigRest k l v w, f (s, qp) ^ 2 =
        s⁻¹ * (∫ y, ψ' y) * ∫ qo : E_v × O,
          innerOscInt m (s * α v w.succ) A qo.1 qo.2 ^ 2 *
            ∏ i : {i : Fin n // i ≠ v},
              prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                (fun r ↦ qo.2 i r.succ - qo.2 i 0) := by
      rw [← hmp_re.integral_comp']
      simp only [hcomp_eq]
      rw [Measure.volume_eq_prod, integral_prod _ hF_int]
      have hinner : ∀ qo : E_v × O, ∫ p1 : P₁, F_re (qo, p1) =
          (s⁻¹ * (∫ y, ψ' y)) * (innerOscInt m (s * α v w.succ) A qo.1 qo.2 ^ 2 *
            ∏ i : {i : Fin n // i ≠ v},
              prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                (fun r ↦ qo.2 i r.succ - qo.2 i 0)) := fun qo ↦ by
        dsimp only [F_re]
        rw [integral_const_mul, integral_mul_const,
          integral_p1_psi_gaussian v w hψ' hψ'm hψ'_nn hs_pos hα qo.1]
        ring
      simp_rw [hinner, integral_const_mul]
    let O' := (i : {i : Fin n // i ≠ v}) → Fin (l' i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
    let e_fin : ∀ i : {i : Fin n // i ≠ v}, Fin (l' i.1 + 1) ≃ Fin (l i.1 + 1) := fun i ↦
      finCongr (by simp [l', Function.update_of_ne i.2])
    let e_O' : O' ≃ᵐ O := MeasurableEquiv.piCongrRight fun i ↦
      MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin (k i.1 + 1))) (e_fin i)
    have mp_O' : MeasurePreserving e_O' volume volume := by
      rw [volume_pi, volume_pi]
      exact measurePreserving_pi _ _ fun i ↦
        volume_measurePreserving_piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin (k i.1 + 1))) (e_fin i)
    have mp_EO' : MeasurePreserving ((MeasurableEquiv.refl E_v).prodCongr e_O') volume volume :=
      (MeasurePreserving.id volume).prod mp_O'
    have hO_eq : (∫ qo : E_v × O,
        innerOscInt m (s * α v w.succ) A qo.1 qo.2 ^ 2 *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qo.2 i r.succ - qo.2 i 0)) =
        ∫ qo' : E_v × O',
          innerOscInt (l := l') m (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩)) A
              qo'.1 qo'.2 ^ 2 *
            ∏ i : {i : Fin n // i ≠ v},
              prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
                (fun r ↦ qo'.2 i r.succ - qo'.2 i 0) := by
      rw [← mp_EO'.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun ⟨q, xo'⟩ ↦ ?_)
      have hprod_ev : ((MeasurableEquiv.refl E_v).prodCongr e_O') (q, xo') = (q, e_O' xo') := rfl
      dsimp only [Function.comp_def]
      rw [hprod_ev]
      have hscale : s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩) = s * α v w.succ := by
        have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
        simp only [α', ↓reduceDIte]; field_simp [hrt2]
      have hslice : ∀ z : E_v, sliceInd (l := l) A z (e_O' xo') = sliceInd (l := l') A z xo' := by
        intro z; simp only [sliceInd_def]
        let e_h : ((i : {i : Fin n // i ≠ v}) → Fin (l' i.1 + 1)) ≃
            ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) :=
          Equiv.piCongrRight fun i ↦ e_fin i
        refine (Fintype.prod_equiv e_h _ _ fun h' ↦ ?_).symm
        congr 1; ext i j
        by_cases hi : i = v
        · subst hi; simp [sliceProj_def, Equiv.piSplitAt]
        · have hev : e_O' xo' ⟨i, hi⟩ (e_h h' ⟨i, hi⟩) = xo' ⟨i, hi⟩ (h' ⟨i, hi⟩) := by
            change MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin (k i + 1)))
              (e_fin ⟨i, hi⟩) (xo' ⟨i, hi⟩) (e_fin ⟨i, hi⟩ (h' ⟨i, hi⟩)) = _
            rw [MeasurableEquiv.piCongrLeft_apply_apply]
          simp [sliceProj_def, Equiv.piSplitAt, hi, hev]
      have hosc : innerOscInt (l := l) m (s * α v w.succ) A q (e_O' xo') =
          innerOscInt (l := l') m (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩)) A q xo' := by
        simp only [innerOscInt_def, hscale, hslice]
      have hother : (∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ e_O' xo' i r.succ - e_O' xo' i 0)) =
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
              (fun r ↦ xo' i r.succ - xo' i 0) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [prodRescaledGaussian_apply]
        let e_r : Fin (l' i.1) ≃ Fin (l i.1) := finCongr (by simp [l', Function.update_of_ne i.2])
        refine (Fintype.prod_equiv e_r _ _ fun r ↦ ?_).symm
        have hr_succ : (e_r r).succ = e_fin i r.succ := by ext; simp [e_r, e_fin]
        have h0 : (0 : Fin (l i.1 + 1)) = e_fin i 0 := by ext; simp [e_fin]
        have hev1 : e_O' xo' i (e_fin i r.succ) = xo' i r.succ := by
          change MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin (k i.1 + 1)))
            (e_fin i) (xo' i) (e_fin i r.succ) = _
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
        have hev0 : e_O' xo' i (e_fin i 0) = xo' i 0 := by
          change MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin (k i.1 + 1)))
            (e_fin i) (xo' i) (e_fin i 0) = _
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
        have hα_eq : α' i.1 r.succ = α i.1 (e_r r).succ := by simp only [α', i.2, ↓reduceDIte]; rfl
        rw [hα_eq, hr_succ, h0, hev1, hev0]
      rw [hosc, hother]
    have hsum_bd : (∫ qo' : E_v × O',
        innerOscInt (l := l') m (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩)) A qo'.1 qo'.2 ^ 2 *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
              (fun r ↦ qo'.2 i r.succ - qo'.2 i 0)) ≤
        (1 / 2) * -(∫ x : ConfigSpace k l', hypergraphProdInd A x *
          (prodRescaledGaussianLaplacian (k v + 1) (l' v) (fun r ↦ α' v r.succ) s
              (diffConfig x v) *
            ∏ i ∈ Finset.univ.erase v,
              prodRescaledGaussian (k i + 1) (l' i) (fun r ↦ α' i r.succ) s
                (diffConfig x i))) := by
      rw [neg_spatial_thetaForm_eq_sum_sq (l := l') v hs_pos hα'_pos (by simp [l']) hA hAm]
      have hterm_le : ∫ qo' : E_v × O',
          innerOscInt (l := l') m (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩))
              A qo'.1 qo'.2 ^ 2 *
            ∏ i : {i : Fin n // i ≠ v},
              prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
                (fun r ↦ qo'.2 i r.succ - qo'.2 i 0) ≤
          ∑ m' : Fin (k v + 1), ∫ qo' : E_v × O',
            innerOscInt (l := l') m' (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩))
                A qo'.1 qo'.2 ^ 2 *
              ∏ i : {i : Fin n // i ≠ v},
                prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
                  (fun r ↦ qo'.2 i r.succ - qo'.2 i 0) :=
        Finset.single_le_sum
          (f := fun m' : Fin (k v + 1) ↦ ∫ qo' : E_v × O',
            innerOscInt (l := l') m' (s * ((Real.sqrt 2)⁻¹ * α' v ⟨1, by simp [l']⟩))
                A qo'.1 qo'.2 ^ 2 *
              ∏ i : {i : Fin n // i ≠ v},
                prodRescaledGaussian (k i.1 + 1) (l' i.1) (fun r ↦ α' i.1 r.succ) s
                  (fun r ↦ qo'.2 i r.succ - qo'.2 i 0))
          (fun m' _ ↦ integral_nonneg fun qo' ↦
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun (i : {i : Fin n // i ≠ v}) _ ↦
              prodRescaledGaussian_nonneg (fun r ↦ (hα'_pos i.1 r.succ).le) hs_pos.le _))
          (Finset.mem_univ m)
      nlinarith
    rw [hf2_val, hO_eq]
    have hfac_nn : 0 ≤ s⁻¹ * (∫ y, ψ' y) :=
      mul_nonneg (inv_pos.2 hs_pos).le (integral_nonneg hψ'_nn)
    calc s⁻¹ * (∫ y, ψ' y) * _
        ≤ s⁻¹ * (∫ y, ψ' y) * ((1 / 2) * -(∫ x : ConfigSpace k l', _)) :=
          mul_le_mul_of_nonneg_left hsum_bd hfac_nn
      _ = (1 / 2) * (∫ y, ψ' y) * (s⁻¹ * -(∫ x : ConfigSpace k l', _)) := by ring
  have hf2_joint : Integrable (fun sqp ↦ f sqp ^ 2) μ := by
    refine (integrable_prod_iff (hm_f.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun s hs ↦ (hinner_sq_le s hs).1
    · have hint_theta := (integrable_thetaForm_s_Ioc l' v ha hab hα'_pos hA hAm).const_mul
        ((1 / 2) * ∫ y, ψ' y)
      refine hint_theta.mono'
        ((hm_f.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_eq : ∫ qp : E_v × ConfigRest k l v w, ‖f (s, qp) ^ 2‖ =
          ∫ qp : E_v × ConfigRest k l v w, f (s, qp) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun qp ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [hnorm_eq]
      exact (hinner_sq_le s hs).2.trans_eq (by ring)
  have hf_lp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hm_f.aestronglyMeasurable).2 hf2_joint
  have hg_lp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hm_g.aestronglyMeasurable).2 hg2_int
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_lp hg_lp
  have hfg_eq : ∫ sqp, f sqp * g sqp ∂μ = thetaTildeForm l v w m ψ' a b α A := by
    have hfg_int : Integrable (fun sqp ↦ f sqp * g sqp) μ := hf_lp.integrable_mul hg_lp
    rw [integral_prod _ hfg_int, thetaTildeForm_eq_innerOscInt, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := ha.trans hs.1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
    dsimp only [f, g]
    have hw_nn : 0 ≤ s⁻¹ * muWeightDensity l v w ψ' s α qp.1 qp.2 :=
      mul_nonneg (inv_pos.2 hs_pos).le (muWeightDensity_nonneg hψ'_nn hs_pos hα qp.1 qp.2)
    calc Real.sqrt (s⁻¹ * muWeightDensity l v w ψ' s α qp.1 qp.2) *
          |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2| *
          (Real.sqrt (s⁻¹ * muWeightDensity l v w ψ' s α qp.1 qp.2) *
            (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2))
        = (Real.sqrt (s⁻¹ * muWeightDensity l v w ψ' s α qp.1 qp.2) *
            Real.sqrt (s⁻¹ * muWeightDensity l v w ψ' s α qp.1 qp.2)) *
          ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
            |innerOscInt m (s * α v w.succ) A qp.1 qp.2.2|) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hw_nn]; ring
  have hf2_bd : ∫ sqp, f sqp ^ 2 ∂μ ≤
      (1 / 2) * (∫ y, ψ' y) * thetaForm l' v a b α' A := by
    rw [integral_prod _ hf2_joint, thetaForm_def, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hab, ← integral_const_mul]
    refine integral_mono_ae ?_
      ((integrable_thetaForm_s_Ioc l' v ha hab hα'_pos hA hAm).const_mul ((1 / 2) * ∫ y, ψ' y)) ?_
    · exact (hf2_joint.integral_prod_left).mono'
        ((hm_f.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)])
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        (hinner_sq_le s hs).2.trans_eq (by ring)
  rw [hfg_eq, hg2_val] at hcs
  have hg2_nn : 0 ≤ Real.log (b / a) * ∫ y, ψ' y := by
    rw [← hg2_val]; exact integral_nonneg fun _ ↦ sq_nonneg _
  exact hcs.trans ((mul_le_mul_of_nonneg_right hf2_bd hg2_nn).trans_eq (by ring))

/-- **Inductive Multiscale Cancellation Estimate** (`\label{lemma:ind}`, `\eqref{thetabd}`,
`main.tex:436-441`). For `0 < n`, `k : Fin n → ℕ`, `0 < a`, `2 * a ≤ b`, `1 ≤ l i ≤ k i`,
positive weights `α`, and measurable `A ⊆ unitCubeProd k`, there exists `C > 0` depending only on
`n` and `k` such that both `thetaForm` and `thetaTildeForm` satisfy the logarithmic cancellation
bound with exponent `1 - 2 ^ (-n)`. -/
theorem inductive_cancellation_bound {n : ℕ} (hn : 0 < n) (k : Fin n → ℕ) :
    ∃ C > 0, ∀ (l : Fin n → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ k i) →
      ∀ (α : (i : Fin n) → Fin (l i + 1) → ℝ), (∀ i r, 0 < α i r) →
      ∀ {a b : ℝ}, 0 < a → 2 * a ≤ b →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
      (∀ v : Fin n,
        |thetaForm l v a b α A| ≤ C * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) ∧
      (∀ (v : Fin n) (w : Fin (l v)) (m : Fin (k v + 1))
        (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ), Integrable φ →
        |thetaTildeForm l v w m φ a b α A| ≤
          C * (∫ y, |φ y|) * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) := by
  have hind : ∀ d : ℕ, d ≤ n →
      ∃ C_Θ > 0, ∃ C_t > 0,
        ∀ (S : Finset (Fin n)), S.card = n - d →
        ∀ (l : Fin n → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ k i) →
        ∀ (α : (i : Fin n) → Fin (l i + 1) → ℝ), (∀ i r, 0 < α i r) →
        (∀ i ∈ S, ∃ hli : l i = 1, α i 0 = α i ⟨1, by omega⟩) →
        ∀ {a b : ℝ}, 0 < a → 2 * a ≤ b →
        ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        (∀ v : Fin n,
          |thetaForm l v a b α A| ≤
            C_Θ * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(d : ℤ)))) ∧
        (∀ (v : Fin n), v ∉ S → ∀ (w : Fin (l v)) (m : Fin (k v + 1))
          (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ), Integrable φ →
          |thetaTildeForm l v w m φ a b α A| ≤
            C_t * (∫ y, |φ y|) * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(d : ℤ)))) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨2 * Real.pi, by positivity, 1, zero_lt_one, ?_⟩
      intro S hS l _ α hα hS_eq a b ha h2ab A hA hAm
      have hab : a ≤ b := by linarith
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS])
      constructor
      · intro v
        have hnn : ∀ z : Fin n, 0 ≤ thetaForm l z a b α A := fun z ↦ by
          obtain ⟨hlz, _⟩ := hS_eq z (hS_univ ▸ Finset.mem_univ z)
          exact thetaForm_nonneg_of_eq l z ha hab hα hlz hA hAm
        rw [abs_of_nonneg (hnn v)]
        simp only [Nat.cast_zero, neg_zero, zpow_zero, sub_self, Real.rpow_zero, mul_one]
        have hle_sum : thetaForm l v a b α A ≤ ∑ z : Fin n, thetaForm l z a b α A :=
          Finset.single_le_sum (fun z _ ↦ hnn z) (Finset.mem_univ v)
        rw [sum_thetaForm_eq_xiForm_sub l ha hab hα hA hAm] at hle_sum
        have hxi_a := xiForm_le_one l ha hα hA hAm
        have hxi_b := xiForm_nonneg l (ha.trans_le hab).le (fun i r ↦ (hα i r).le) A
        nlinarith [Real.pi_pos]
      · intro v hv; exact (hv (hS_univ ▸ Finset.mem_univ v)).elim
    | succ d ih =>
      intro hdn
      obtain ⟨C_Θ', hCΘ', C_t', _, hIH⟩ := ih (Nat.le_of_succ_le hdn)
      let C_t : ℝ := Real.sqrt (C_Θ' / 2)
      have hCt_pos : 0 < C_t := Real.sqrt_pos.2 (by positivity)
      let M_k : ℝ := ∑ v : Fin n, (k v : ℝ) * ∑ m : Fin (k v + 1),
        ∫ y, |unitGaussianPartial (k v + 1) m y|
      let C_out : ℝ := 2 * C_t * (M_k + 1)
      have hMk_nn : 0 ≤ M_k := Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      have hCout_pos : 0 < C_out := by positivity
      let C_Θ : ℝ := 2 * Real.pi * (Real.log 2)⁻¹ + (n : ℝ) * C_out + C_out
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hCΘ_pos : 0 < C_Θ := by positivity
      refine ⟨C_Θ, hCΘ_pos, C_t, hCt_pos, ?_⟩
      intro S hS l hl α0 hα0 hS_eq0 a b ha h2ab A hA hAm
      have hab : a ≤ b := by linarith
      have hL_ge : Real.log 2 ≤ Real.log (b / a) :=
        Real.log_le_log zero_lt_two (by rw [le_div_iff₀ ha]; exact h2ab)
      have hL_pos : 0 < Real.log (b / a) := hlog2_pos.trans_le hL_ge
      have htilde : ∀ (α : (i : Fin n) → Fin (l i + 1) → ℝ), (∀ i r, 0 < α i r) →
          (∀ i ∈ S, ∃ hli : l i = 1, α i 0 = α i ⟨1, by omega⟩) →
          ∀ (v : Fin n), v ∉ S → ∀ (w : Fin (l v)) (m : Fin (k v + 1))
            (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ), Integrable φ →
            |thetaTildeForm l v w m φ a b α A| ≤
              C_t * (∫ y, |φ y|) *
                Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
        intro α hα hS_eq v hv w m φ hφ
        refine (abs_thetaTildeForm_le_abs_φ v w m hφ ha hab hα hAm).trans ?_
        have hsq := sq_thetaTildeForm_le v w m hφ.norm (fun _ ↦ abs_nonneg _) ha hab hα hA hAm
        simp only [Real.norm_eq_abs] at hsq
        let l' : Fin n → ℕ := Function.update l v 1
        let α' : (i : Fin n) → Fin (l' i + 1) → ℝ := fun i ↦
          if hi : i = v then fun _ ↦ Real.sqrt 2 * α v w.succ
          else fun r ↦ α i (r.cast (by simp [l', Function.update_of_ne hi]))
        have hl' : ∀ i, 1 ≤ l' i ∧ l' i ≤ k i := fun i ↦ by
          rcases eq_or_ne i v with rfl | hi
          · simp only [l', Function.update_self]; exact ⟨le_rfl, (hl i).1.trans (hl i).2⟩
          · simp only [l', Function.update_of_ne hi]; exact hl i
        have hα' : ∀ i r, 0 < α' i r := fun i r ↦ by
          by_cases hi : i = v
          · simp only [α', hi, ↓reduceDIte]
            exact mul_pos (Real.sqrt_pos.2 zero_lt_two) (hα v w.succ)
          · simp only [α', hi, ↓reduceDIte]; exact hα i _
        have hS'card : (insert v S).card = n - d := by
          rw [Finset.card_insert_of_notMem hv, hS]; omega
        have hS'_eq : ∀ i ∈ insert v S, ∃ hli : l' i = 1, α' i 0 = α' i ⟨1, by omega⟩ := by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hiS
          · refine ⟨by simp [l'], ?_⟩; simp [α']
          · have hiv : i ≠ v := fun h ↦ hv (h ▸ hiS)
            obtain ⟨hli, hαi⟩ := hS_eq i hiS
            refine ⟨by simp [l', Function.update_of_ne hiv, hli], ?_⟩
            simp only [α', hiv, ↓reduceDIte]; exact hαi
        have hIH_v := (hIH (insert v S) hS'card l' hl' α' hα' hS'_eq ha h2ab hA hAm).1 v
        have hθ_le : thetaForm l' v a b α' A ≤
            C_Θ' * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) := (le_abs_self _).trans hIH_v
        have hsq_le : thetaTildeForm l v w m (fun y ↦ |φ y|) a b α A ^ 2 ≤
            (C_t * (∫ y, |φ y|) *
              Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) ^ 2 := by
          have hmul : (1 / 2) * (∫ y, |φ y|) ^ 2 * Real.log (b / a) * thetaForm l' v a b α' A ≤
              (1 / 2) * (∫ y, |φ y|) ^ 2 * Real.log (b / a) *
                (C_Θ' * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(d : ℤ)))) :=
            mul_le_mul_of_nonneg_left hθ_le (by positivity)
          refine hsq.trans (hmul.trans_eq ?_)
          have hexp : 2 * (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) =
              1 + (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
            have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(d : ℤ)) := by
              rw [show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero,
                zpow_one]; ring
            linarith
          have hrpow : (Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) ^ 2 =
              Real.log (b / a) * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(d : ℤ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, Nat.cast_ofNat, mul_comm, hexp,
              Real.rpow_add hL_pos, Real.rpow_one]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow]; ring
        have hrhs_nn : 0 ≤ C_t * (∫ y, |φ y|) *
            Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
          mul_nonneg (mul_nonneg hCt_pos.le (integral_nonneg fun _ ↦ abs_nonneg _))
            (Real.rpow_nonneg hL_pos.le _)
        exact le_of_sq_le_sq hsq_le hrhs_nn
      have htheta_out : ∀ v : Fin n, v ∉ S →
          |thetaForm l v a b α0 A| ≤
            C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
        intro v hv
        refine (abs_thetaForm_le_sum_thetaTildeForm v ha hab hα0 hA hAm).trans ?_
        have hsum_le : ∑ w : Fin (l v), ∑ m : Fin (k v + 1),
            thetaTildeForm l v w m (fun y ↦ |unitGaussianPartial (k v + 1) m y|) a b
              (Function.update α0 v (Function.update (Function.update (α0 v) 0
                ((Real.sqrt 2)⁻¹ * α0 v w.succ)) w.succ ((Real.sqrt 2)⁻¹ * α0 v w.succ))) A ≤
            (l v : ℝ) * (∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y|) *
              (C_t * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) := by
          calc _ ≤ ∑ _w : Fin (l v), ∑ m : Fin (k v + 1),
                C_t * (∫ y, |unitGaussianPartial (k v + 1) m y|) *
                  Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
                refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
                let α_w := Function.update α0 v (Function.update (Function.update (α0 v) 0
                  ((Real.sqrt 2)⁻¹ * α0 v w.succ)) w.succ ((Real.sqrt 2)⁻¹ * α0 v w.succ))
                have hαw_pos : ∀ i r, 0 < α_w i r := fun i r ↦ by
                  rcases eq_or_ne i v with rfl | hi
                  · simp only [α_w, Function.update_self]
                    rcases eq_or_ne r w.succ with rfl | hrw
                    · simp only [Function.update_self]
                      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα0 i w.succ)
                    · simp only [Function.update_of_ne hrw]
                      rcases eq_or_ne r 0 with rfl | hr0
                      · simp only [Function.update_self]
                        exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα0 i w.succ)
                      · simp only [Function.update_of_ne hr0]; exact hα0 i r
                  · simp only [α_w, Function.update_of_ne hi]; exact hα0 i r
                have hSw_eq : ∀ i ∈ S, ∃ hli : l i = 1, α_w i 0 = α_w i ⟨1, by omega⟩ := by
                  intro i hi; have hiv : i ≠ v := fun h ↦ hv (h ▸ hi)
                  simpa only [α_w, Function.update_of_ne hiv] using hS_eq0 i hi
                have hφ_int : Integrable (fun y ↦ |unitGaussianPartial (k v + 1) m y|) := by
                  simpa only [Real.norm_eq_abs] using (integrable_unitGaussianPartial _ m).norm
                have hbd := htilde α_w hαw_pos hSw_eq v hv w m _ hφ_int
                simpa only [abs_abs] using (le_abs_self _).trans hbd
            _ = _ := by
                simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
                  ← Finset.mul_sum]; ring
        have hl_le : (l v : ℝ) * (∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y|) ≤
            M_k + 1 := by
          have h1 : (l v : ℝ) * (∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y|) ≤
              (k v : ℝ) * ∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y| :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hl v).2)
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          have h2 : (k v : ℝ) * (∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y|) ≤
              M_k := by
            dsimp only [M_k]
            exact Finset.single_le_sum
              (f := fun i : Fin n ↦
                (k i : ℝ) * ∑ m : Fin (k i + 1), ∫ y, |unitGaussianPartial (k i + 1) m y|)
              (fun (i : Fin n) _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
              (Finset.mem_univ v)
          linarith
        have hfac_nn : 0 ≤ C_t * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
          mul_nonneg hCt_pos.le (Real.rpow_nonneg hL_pos.le _)
        calc 2 * ∑ w : Fin (l v), ∑ m : Fin (k v + 1), _
            ≤ 2 * ((l v : ℝ) * (∑ m : Fin (k v + 1), ∫ y, |unitGaussianPartial (k v + 1) m y|) *
                (C_t * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))))) :=
              mul_le_mul_of_nonneg_left hsum_le zero_le_two
          _ ≤ 2 * ((M_k + 1) * (C_t * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl_le hfac_nn) zero_le_two
          _ = C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by ring
      refine ⟨fun v ↦ ?_, htilde α0 hα0 hS_eq0⟩
      by_cases hv : v ∈ S
      · have hnn_S : ∀ z ∈ S, 0 ≤ thetaForm l z a b α0 A := fun z hz ↦ by
          obtain ⟨hlz, _⟩ := hS_eq0 z hz
          exact thetaForm_nonneg_of_eq l z ha hab hα0 hlz hA hAm
        rw [abs_of_nonneg (hnn_S v hv)]
        have hle_S : thetaForm l v a b α0 A ≤ ∑ z ∈ S, thetaForm l z a b α0 A :=
          Finset.single_le_sum hnn_S hv
        have hsplit : ∑ z ∈ S, thetaForm l z a b α0 A + ∑ z ∈ Sᶜ, thetaForm l z a b α0 A =
            2 * Real.pi * (xiForm l a α0 A - xiForm l b α0 A) := by
          rw [Finset.sum_add_sum_compl, sum_thetaForm_eq_xiForm_sub l ha hab hα0 hA hAm]
        have hxi_bd : 2 * Real.pi * (xiForm l a α0 A - xiForm l b α0 A) ≤ 2 * Real.pi := by
          have := xiForm_le_one l ha hα0 hA hAm
          have := xiForm_nonneg l (ha.trans_le hab).le (fun i r ↦ (hα0 i r).le) A
          nlinarith [Real.pi_pos]
        have hcompl_bd : -∑ z ∈ Sᶜ, thetaForm l z a b α0 A ≤
            (n : ℝ) * C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
          calc -∑ z ∈ Sᶜ, thetaForm l z a b α0 A
              ≤ |∑ z ∈ Sᶜ, thetaForm l z a b α0 A| := neg_le_abs _
            _ ≤ ∑ z ∈ Sᶜ, |thetaForm l z a b α0 A| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _z ∈ Sᶜ, C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
                Finset.sum_le_sum fun z hz ↦ htheta_out z (Finset.mem_compl.1 hz)
            _ = (Sᶜ.card : ℝ) *
                  (C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)))) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2
                  (by simpa [Fintype.card_fin] using Finset.card_le_univ Sᶜ))
                  (mul_nonneg hCout_pos.le (Real.rpow_nonneg hL_pos.le _))
            _ = _ := by ring
        have hone_le : 1 ≤ (Real.log 2)⁻¹ *
            Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hexp_nn : 0 ≤ 1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
            have : (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) ≤ 1 := by
              rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
            linarith
          have hexp_le1 : 1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) ≤ 1 := by
            have : 0 ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by positivity
            linarith
          have h1 : Real.log 2 ≤ Real.log 2 ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
            conv_lhs => rw [← Real.rpow_one (Real.log 2)]
            exact Real.rpow_le_rpow_of_exponent_ge hlog2_pos hlog2_le1 hexp_le1
          have h2 : Real.log 2 ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) ≤
              Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
            Real.rpow_le_rpow hlog2_pos.le hL_ge hexp_nn
          calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2_pos.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.2 hlog2_pos).le
        have hpi_bd : 2 * Real.pi ≤ 2 * Real.pi * (Real.log 2)⁻¹ *
            Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
          have := mul_le_mul_of_nonneg_left hone_le (show 0 ≤ 2 * Real.pi by positivity); linarith
        have hsum_bd : ∑ z ∈ S, thetaForm l z a b α0 A ≤
            2 * Real.pi + (-∑ z ∈ Sᶜ, thetaForm l z a b α0 A) := by linarith
        calc thetaForm l v a b α0 A
            ≤ 2 * Real.pi + (-∑ z ∈ Sᶜ, thetaForm l z a b α0 A) := hle_S.trans hsum_bd
          _ ≤ 2 * Real.pi * (Real.log 2)⁻¹ *
                Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) +
              (n : ℝ) * C_out * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
              add_le_add hpi_bd hcompl_bd
          _ ≤ C_Θ * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
              have hCout_nn : 0 ≤ C_out *
                  Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
                mul_nonneg hCout_pos.le (Real.rpow_nonneg hL_pos.le _)
              dsimp only [C_Θ]; linarith
      · refine (htheta_out v hv).trans ?_
        have hC_le : C_out ≤ C_Θ := by
          have : 0 ≤ 2 * Real.pi * (Real.log 2)⁻¹ + (n : ℝ) * C_out := by positivity
          dsimp only [C_Θ]; linarith
        exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hL_pos.le _)
  obtain ⟨C_Θ, hCΘ, C_t, _, hP⟩ := hind n le_rfl
  refine ⟨max C_Θ C_t, lt_max_of_lt_left hCΘ, ?_⟩
  intro l hl α hα a b ha h2ab A hA hAm
  have hL_nn : 0 ≤ Real.log (b / a) :=
    (Real.log_pos one_lt_two).le.trans
      (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ ha]; exact h2ab))
  have ⟨h1, h2⟩ := hP ∅ (by simp) l hl α hα (by simp) ha h2ab hA hAm
  refine ⟨fun v ↦ (h1 v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg hL_nn _)), fun v w m φ hφ ↦ (h2 v (by simp) w m φ hφ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _ ↦ abs_nonneg _))
    (Real.rpow_nonneg hL_nn _)

end InductiveCancellation

end Papers.arxiv_2206_10004

end
end
