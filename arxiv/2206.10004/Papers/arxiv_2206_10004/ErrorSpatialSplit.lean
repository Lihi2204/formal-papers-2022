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

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.ErrorReduction
public import Papers.arxiv_2206_10004.MultilinearConfig
public import Papers.arxiv_2206_10004.MultilinearConvolution
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_10004.ErrorSpatialOsc
import Papers.arxiv_2206_10004.HeatTelescoping
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Spatial Config-Split Decomposition for `errorSpatialForm`

This module establishes continuity and integrability of `simplexMeasureConvGaussian` and the
Laplacian-split summands of `errorSpatialForm`, proving `errorSpatialForm_eq_sum_configSplit` which
decomposes `errorSpatialForm` along `configSplitEquiv` into a sum over `w : Fin (k v)`.

## Main declarations

- `errorSpatialForm_eq_sum_configSplit`

## Source correspondence

Formalizes the Laplacian coordinate splitting `\eqref{laplaciansplit}` and `\eqref{Nform-2}` in
Section 4 (lines 313–325) of `main.tex`
(Polona Durcik and Mario Stipčić, *Quantitative bounds for products of simplices in subsets of
the unit cube*, arXiv:2206.10004v1).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

section SpatialSplit

private lemma continuous_prodRescaledGaussian (d l : ℕ) (α : Fin l → ℝ) (s : ℝ) :
    Continuous (prodRescaledGaussian d l α s) := by
  rw [prodRescaledGaussian_def]
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_const.mul ((continuous_unitGaussian d).comp
      (continuous_const_smul (s * α r)⁻¹))).comp (continuous_apply r)

private lemma prodRescaledGaussian_le {d l : ℕ} {α : Fin l → ℝ} {s : ℝ}
    (hs : 0 < s) (hα : ∀ r, 0 < α r) (z : Fin l → EuclideanSpace ℝ (Fin d)) :
    prodRescaledGaussian d l α s z ≤ ∏ r : Fin l, (s * α r) ^ (-((d : ℕ) : ℝ)) := by
  rw [prodRescaledGaussian_apply]
  refine Finset.prod_le_prod₀
    (fun r _ ↦ rescaledKernel_nonneg (mul_pos hs (hα r)).le unitGaussian_nonneg _) fun r _ ↦ ?_
  rw [rescaledKernel_apply]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (mul_pos hs (hα r)) _).le
    (unitGaussian_le_one _)

private lemma continuous_simplexMeasureConvGaussian {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (simplexMeasureConvGaussian v lam s) := by
  rw [show simplexMeasureConvGaussian v lam s = fun z : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p) ∂simplexMeasure v lam from
    funext fun z ↦ simplexMeasureConvGaussian_def v lam s z]
  refine continuous_of_dominated
    (bound := fun _ ↦ ∏ _r : Fin d, (s * 1) ^ (-((d + 1 : ℕ) : ℝ))) ?_ ?_ ?_ ?_
  · intro z
    refine ((continuous_prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s).comp ?_)
      |>.aestronglyMeasurable
    exact continuous_pi fun r ↦ continuous_const.sub (continuous_apply r)
  · intro z
    refine ae_of_all _ fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)]
    exact prodRescaledGaussian_le hs (fun _ ↦ zero_lt_one) (z - p)
  · exact integrable_const _
  · refine ae_of_all _ fun p ↦ ?_
    refine (continuous_prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s).comp ?_
    exact continuous_pi fun r ↦ (continuous_apply r).sub continuous_const

private lemma lintegral_simplexMeasureConvGaussian_eq_one {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z, ENNReal.ofReal (simplexMeasureConvGaussian v lam s z) = 1 := by
  have hm : Measurable (fun zp : (Fin d → EuclideanSpace ℝ (Fin (d + 1))) ×
      (Fin d → EuclideanSpace ℝ (Fin (d + 1))) ↦
      prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (zp.1 - zp.2)) := by
    rw [show (fun zp : (Fin d → EuclideanSpace ℝ (Fin (d + 1))) ×
          (Fin d → EuclideanSpace ℝ (Fin (d + 1))) ↦
          prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (zp.1 - zp.2)) =
        fun zp ↦ ∏ r : Fin d, rescaledKernel (d + 1) s (unitGaussian (d + 1))
          (zp.1 r - zp.2 r) by
      ext zp; simp only [prodRescaledGaussian_apply, mul_one]; rfl]
    exact Finset.measurable_prod Finset.univ fun r _ ↦
      (continuous_const.mul ((continuous_unitGaussian (d + 1)).comp
        (continuous_const_smul s⁻¹))).measurable.comp
        (((measurable_pi_apply r).comp measurable_fst).sub
          ((measurable_pi_apply r).comp measurable_snd))
  have heq : (fun z ↦ ENNReal.ofReal (simplexMeasureConvGaussian v lam s z)) = fun z ↦
      ∫⁻ p, ENNReal.ofReal (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p))
        ∂simplexMeasure v lam := by
    ext z
    rw [simplexMeasureConvGaussian_def]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun p ↦
      prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)
    have hm_p : Measurable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
        prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p)) := by
      rw [show (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
            prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p)) =
          fun p ↦ ∏ r : Fin d, rescaledKernel (d + 1) s (unitGaussian (d + 1))
            (z r - p r) by
        ext p; simp only [prodRescaledGaussian_apply, mul_one]; rfl]
      exact Finset.measurable_prod Finset.univ fun r _ ↦
        (continuous_const.mul ((continuous_unitGaussian (d + 1)).comp
          (continuous_const_smul s⁻¹))).measurable.comp
          (measurable_const.sub (measurable_pi_apply r))
    refine Integrable.of_bound hm_p.aestronglyMeasurable
      (∏ _r : Fin d, (s * 1) ^ (-((d + 1 : ℕ) : ℝ))) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le _)]
    exact prodRescaledGaussian_le hs (fun _ ↦ zero_lt_one) (z - p)
  simp only [heq]
  rw [MeasureTheory.lintegral_lintegral_swap
    (f := fun z p ↦ ENNReal.ofReal (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p)))
    (ENNReal.measurable_ofReal.comp hm).aemeasurable]
  have hinner : ∀ p, ∫⁻ z, ENNReal.ofReal
      (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s (z - p)) = 1 := fun p ↦ by
    rw [lintegral_sub_right_eq_self (μ := volume)
        (fun z : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
          ENNReal.ofReal (prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s z)) p,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_prodRescaledGaussian (d + 1) d (fun _ ↦ 1) s)
        (ae_of_all _ fun z ↦ prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hs.le z),
      integral_prodRescaledGaussian (fun _ ↦ zero_lt_one) hs, ENNReal.ofReal_one]
  simp [hinner]

private lemma integrable_simplexMeasureConvGaussian {d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (simplexMeasureConvGaussian v lam s) volume := by
  refine ⟨(continuous_simplexMeasureConvGaussian v lam hs).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun z ↦ simplexMeasureConvGaussian_nonneg v lam hs.le z),
    lintegral_simplexMeasureConvGaussian_eq_one v lam hs]
  exact ENNReal.one_lt_top

private lemma integrable_laplacian_summand_p {d : ℕ} (v_d : Fin d → EuclideanSpace ℝ (Fin d))
    (lam t : ℝ) (ht : 0 < t) (hlam : 0 < lam) (w : Fin d)
    (z : Fin d → EuclideanSpace ℝ (Fin (d + 1))) :
    Integrable (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      rescaledKernel (d + 1) (t * lam) (unitGaussianLaplacian (d + 1)) (z w - p w) *
        ∏ r ∈ Finset.univ.erase w,
          rescaledKernel (d + 1) (t * lam) (unitGaussian (d + 1)) (z r - p r))
      (simplexMeasure v_d lam) := by
  have htl : 0 < t * lam := mul_pos ht hlam
  have hcont : Continuous (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
      rescaledKernel (d + 1) (t * lam) (unitGaussianLaplacian (d + 1)) (z w - p w) *
        ∏ r ∈ Finset.univ.erase w,
          rescaledKernel (d + 1) (t * lam) (unitGaussian (d + 1)) (z r - p r)) :=
    ((continuous_const.mul ((continuous_unitGaussianLaplacian (d + 1)).comp
      (continuous_const_smul (t * lam)⁻¹))).comp (continuous_const.sub (continuous_apply w))).mul
      (continuous_finsetProd _ fun r _ ↦ (continuous_const.mul
        ((continuous_unitGaussian (d + 1)).comp (continuous_const_smul (t * lam)⁻¹))).comp
        (continuous_const.sub (continuous_apply r)))
  let M : ℝ := ((2 * Real.pi * ↑(d + 1) + 8 * Real.pi) *
      (√2 * (t * lam) / (t * lam)) ^ ((d + 1 : ℕ) : ℝ) *
      (√2 * (t * lam)) ^ (-((d + 1 : ℕ) : ℝ))) *
      ∏ _r ∈ Finset.univ.erase w, (t * lam) ^ (-((d + 1 : ℕ) : ℝ))
  refine Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ rescaledKernel_nonneg htl.le unitGaussian_nonneg _)]
  have h1 : |rescaledKernel (d + 1) (t * lam) (unitGaussianLaplacian (d + 1)) (z w - p w)| ≤
      (2 * Real.pi * ↑(d + 1) + 8 * Real.pi) *
        (√2 * (t * lam) / (t * lam)) ^ ((d + 1 : ℕ) : ℝ) *
        (√2 * (t * lam)) ^ (-((d + 1 : ℕ) : ℝ)) := by
    refine (abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc (d := d + 1)
      htl le_rfl le_rfl (z w - p w)).trans ?_
    rw [rescaledKernel_apply, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (unitGaussian_le_one _)
  have h2 : ∏ r ∈ Finset.univ.erase w,
      rescaledKernel (d + 1) (t * lam) (unitGaussian (d + 1)) (z r - p r) ≤
      ∏ _r ∈ Finset.univ.erase w, (t * lam) ^ (-((d + 1 : ℕ) : ℝ)) :=
    Finset.prod_le_prod₀
      (fun r _ ↦ rescaledKernel_nonneg htl.le unitGaussian_nonneg _) fun r _ ↦ by
      rw [rescaledKernel_apply]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos htl _).le (unitGaussian_le_one _)
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg fun r _ ↦ rescaledKernel_nonneg htl.le unitGaussian_nonneg _)
    (by positivity)

private lemma integrable_errorTerm_x {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    (w : Fin (k v)) :
    Integrable (fun x : ConfigSpace k k ↦
      hypergraphProdInd A x *
        ((∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
              (diffConfig x v w - p w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                  (diffConfig x v r - p r)
            ∂simplexMeasure (V v) lam) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))) volume := by
  have htl : 0 < t * lam := mul_pos ht hlam
  let e := configOriginDiffEquiv k k
  have hmp : MeasurePreserving e volume volume := volume_preserving_configOriginDiffEquiv k k
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  let C_lap : ℝ :=
    (2 * Real.pi * ↑(k v + 1) + 8 * Real.pi) *
        (√2 * (t * lam) / (t * lam)) ^ ((k v + 1 : ℕ) : ℝ) *
      ∏ _r ∈ Finset.univ.erase w, (√2 * (t * lam) / (t * lam)) ^ ((k v + 1 : ℕ) : ℝ)
  let dom : TargetSpace k × ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) → ℝ :=
    fun p ↦ C_lap * (unitCubeProd k).indicator (fun _ ↦ 1) p.1 *
      (simplexMeasureConvGaussian (V v) lam (√2 * (t * lam)) (p.2 v) *
        ∏ i ∈ Finset.univ.erase v,
          simplexMeasureConvGaussian (V i) lam (t * lam) (p.2 i))
  have hdom_int : Integrable dom volume := by
    have hprod_y : Integrable (fun y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)) ↦
        ∏ i : Fin n, simplexMeasureConvGaussian (V i) lam
          (if i = v then √2 * (t * lam) else t * lam) (y i)) volume := by
      rw [MeasureTheory.volume_pi]
      refine Integrable.fintype_prod_dep (fun i ↦ ?_)
      split_ifs
      · exact integrable_simplexMeasureConvGaussian (V i) lam (by positivity)
      · exact integrable_simplexMeasureConvGaussian (V i) lam htl
    have hprod_y' : Integrable (fun y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)) ↦
        simplexMeasureConvGaussian (V v) lam (√2 * (t * lam)) (y v) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (y i)) volume := by
      refine hprod_y.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]
    have hind : Integrable (fun x₀ : TargetSpace k ↦
        C_lap * (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) x₀) volume :=
      ((integrable_indicator_iff (measurableSet_unitCubeProd k)).mpr
        (integrableOn_const (by rw [volume_unitCubeProd]; exact ENNReal.one_lt_top.ne))).const_mul
        C_lap
    have hmul : Integrable (fun z : TargetSpace k ×
        ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        (C_lap * (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) z.1) *
          (simplexMeasureConvGaussian (V v) lam (√2 * (t * lam)) (z.2 v) *
            ∏ i ∈ Finset.univ.erase v,
              simplexMeasureConvGaussian (V i) lam (t * lam) (z.2 i)))
        (volume.prod volume) := hind.mul_prod hprod_y'
    have hvol : (volume : Measure (TargetSpace k ×
        ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))))) = volume.prod volume := rfl
    rw [hvol]
    exact hmul.congr (ae_of_all _ fun p ↦ by simp [dom, mul_assoc])
  have hmeas_int : Measurable
      (fun zp : ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ×
          (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ↦
        rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1)) (zp.1 v w - zp.2 w) *
          ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1)) (zp.1 v r - zp.2 r)) :=
    ((continuous_const.mul ((continuous_unitGaussianLaplacian (k v + 1)).comp
      (continuous_const_smul (t * lam)⁻¹))).comp
      (((continuous_apply w).comp ((continuous_apply v).comp continuous_fst)).sub
        ((continuous_apply w).comp continuous_snd))).measurable.mul
      (continuous_finsetProd _ fun r _ ↦ (continuous_const.mul
        ((continuous_unitGaussian (k v + 1)).comp (continuous_const_smul (t * lam)⁻¹))).comp
        (((continuous_apply r).comp ((continuous_apply v).comp continuous_fst)).sub
          ((continuous_apply r).comp continuous_snd))).measurable
  have hmeas_lhs : AEStronglyMeasurable (fun x₀y : TargetSpace k ×
      ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
      hypergraphProdInd A (e x₀y) *
        ((∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
            (diffConfig (e x₀y) v w - p w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                (diffConfig (e x₀y) v r - p r)
            ∂simplexMeasure (V v) lam) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig (e x₀y) i))) volume := by
    have hm1 : Measurable (fun x₀y : TargetSpace k ×
        ((i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))) ↦
        hypergraphProdInd A (configOfOriginDiff x₀y.1 x₀y.2)) :=
      (measurable_hypergraphProdInd hAm).comp (measurable_configOfOriginDiff k k)
    have hm_p : AEStronglyMeasurable (fun y : (i : Fin n) → Fin (k i) →
          EuclideanSpace ℝ (Fin (k i + 1)) ↦
        ∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1)) (y v w - p w) *
          ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1)) (y v r - p r)
          ∂simplexMeasure (V v) lam) volume :=
      AEStronglyMeasurable.integral_prod_right' hmeas_int.aestronglyMeasurable
    simp_rw [e, configOriginDiffEquiv_apply, diffConfig_configOfOriginDiff]
    rw [Measure.volume_eq_prod]
    exact hm1.aestronglyMeasurable.mul
      ((hm_p.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd)).mul
        (Finset.measurable_prod (Finset.univ.erase v) fun i _ ↦
          ((continuous_simplexMeasureConvGaussian (V i) lam htl).measurable.comp
            (measurable_pi_apply i)).comp measurable_snd).aestronglyMeasurable)
  refine hdom_int.mono' hmeas_lhs (ae_of_all _ fun x₀y ↦ ?_)
  dsimp only [Function.comp_apply]
  simp only [e, configOriginDiffEquiv_apply, diffConfig_configOfOriginDiff]
  have hhyp_nn : 0 ≤ hypergraphProdInd A (configOfOriginDiff x₀y.1 x₀y.2) :=
    hypergraphProdInd_nonneg A _
  have hother_nn : 0 ≤ ∏ i ∈ Finset.univ.erase v,
      simplexMeasureConvGaussian (V i) lam (t * lam) (x₀y.2 i) :=
    Finset.prod_nonneg fun i _ ↦ simplexMeasureConvGaussian_nonneg (V i) lam htl.le _
  have hhyp_le : hypergraphProdInd A (configOfOriginDiff x₀y.1 x₀y.2) ≤
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) x₀y.1 := by
    simpa [configOfOriginDiff_apply_zero] using
      hypergraphProdInd_le_unitCubeProd_origin hA (configOfOriginDiff x₀y.1 x₀y.2)
  have hlap_le : |∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
        (x₀y.2 v w - p w) *
        ∏ r ∈ Finset.univ.erase w,
          rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
            (x₀y.2 v r - p r)
        ∂simplexMeasure (V v) lam| ≤
      C_lap * simplexMeasureConvGaussian (V v) lam (√2 * (t * lam)) (x₀y.2 v) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [simplexMeasureConvGaussian_def, ← integral_const_mul C_lap]
    have hint_g : Integrable (fun p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)) ↦
        prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1) (√2 * (t * lam)) (x₀y.2 v - p))
        (simplexMeasure (V v) lam) :=
      Integrable.of_bound
        ((continuous_prodRescaledGaussian (k v + 1) (k v) (fun _ ↦ 1) (√2 * (t * lam))).comp
          (continuous_pi fun r ↦ continuous_const.sub (continuous_apply r))).aestronglyMeasurable
        _ (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one)
            (by positivity) _)]
          exact prodRescaledGaussian_le (by positivity) (fun _ ↦ zero_lt_one) (x₀y.2 v - p))
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hint_g.const_mul C_lap) (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
      rescaledKernel_nonneg htl.le unitGaussian_nonneg _), prodRescaledGaussian_apply]
    have h1 := abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc (d := k v + 1)
      htl le_rfl le_rfl (x₀y.2 v w - p w)
    have hle_rt : t * lam ≤ √2 * (t * lam) := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : ∏ r ∈ Finset.univ.erase w,
        rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1)) (x₀y.2 v r - p r) ≤
        ∏ r ∈ Finset.univ.erase w, (√2 * (t * lam) / (t * lam)) ^ ((k v + 1 : ℕ) : ℝ) *
          rescaledKernel (k v + 1) (√2 * (t * lam)) (unitGaussian (k v + 1))
            (x₀y.2 v r - p r) :=
      Finset.prod_le_prod₀
        (fun r _ ↦ rescaledKernel_nonneg htl.le unitGaussian_nonneg _)
        fun r _ ↦ rescaledKernel_unitGaussian_le_of_Icc htl le_rfl hle_rt _
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h2
    calc
      |rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1)) (x₀y.2 v w - p w)| *
          ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1)) (x₀y.2 v r - p r)
        ≤ ((2 * Real.pi * ↑(k v + 1) + 8 * Real.pi) *
            (√2 * (t * lam) / (t * lam)) ^ ((k v + 1 : ℕ) : ℝ) *
            rescaledKernel (k v + 1) (√2 * (t * lam)) (unitGaussian (k v + 1))
              (x₀y.2 v w - p w)) *
            (((√2 * (t * lam) / (t * lam)) ^ ((k v + 1 : ℕ) : ℝ)) ^
                (Finset.univ.erase w).card *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (√2 * (t * lam)) (unitGaussian (k v + 1))
                  (x₀y.2 v r - p r)) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun r _ ↦
            rescaledKernel_nonneg htl.le unitGaussian_nonneg _)
            (mul_nonneg (by positivity)
              (rescaledKernel_nonneg (by positivity) unitGaussian_nonneg _))
      _ = C_lap * ∏ r : Fin (k v),
            rescaledKernel (k v + 1) (√2 * (t * lam) * 1) (unitGaussian (k v + 1))
              (x₀y.2 v r - p r) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
          simp only [C_lap, Finset.prod_const, mul_one]
          ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hhyp_nn, abs_of_nonneg hother_nn]
  exact (mul_le_mul hhyp_le (mul_le_mul_of_nonneg_right hlap_le hother_nn)
    (mul_nonneg (abs_nonneg _) hother_nn)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans_eq (by dsimp only [dom]; ring)

/-- Config-split expansion of `errorSpatialForm V v lam t A` as a sum over `w : Fin (k v)`. -/
lemma errorSpatialForm_eq_sum_configSplit {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    errorSpatialForm V v lam t A =
      ∑ w : Fin (k v),
        ∫ qp_rest : ConfigRest k k v w,
          (sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r, sliceInd A (qp_rest.1.2 r) qp_rest.2) *
            (∏ i : {i // i ≠ v},
              simplexMeasureConvGaussian (V i.1) lam (t * lam)
                (fun r ↦ qp_rest.2 i r.succ - qp_rest.2 i 0)) *
            ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
              sliceInd A z qp_rest.2 *
                ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
                  rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                      ((z - qp_rest.1.1) - p w) *
                    ∏ r' : {r' // r' ≠ w},
                      rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                        (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
                  ∂simplexMeasure (V v) lam := by
  rw [errorSpatialForm_def]
  have hsplit_x : (fun x : ConfigSpace k k ↦
      hypergraphProdInd A x *
        (simplexMeasureConvLaplacian (V v) lam (t * lam) (diffConfig x v) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))) =
      fun x ↦ ∑ w : Fin (k v),
        hypergraphProdInd A x *
          ((∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                  (diffConfig x v w - p w) *
                ∏ r ∈ Finset.univ.erase w,
                  rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                    (diffConfig x v r - p r)
              ∂simplexMeasure (V v) lam) *
            ∏ i ∈ Finset.univ.erase v,
              simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i)) := by
    ext x
    rw [← Finset.mul_sum, ← Finset.sum_mul, simplexMeasureConvLaplacian_def]
    simp only [prodRescaledGaussianLaplacian_def, Pi.sub_apply, mul_one]
    rw [integral_finsetSum _ fun w _ ↦ integrable_laplacian_summand_p (V v) lam t ht hlam w _]
  rw [hsplit_x, integral_finsetSum _ fun w _ ↦ integrable_errorTerm_x V v hlam ht hA hAm w]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_configSpace_eq_configSplit k k v w]
  have : SigmaFinite (volume : Measure (ConfigRest k k v w)) := sigmaFinite_configRest k k v w
  have hint_zp : Integrable (fun zp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
      hypergraphProdInd A ((configSplitEquiv k k v w) zp) *
        ((∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
            (diffConfig ((configSplitEquiv k k v w) zp) v w - p w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                (diffConfig ((configSplitEquiv k k v w) zp) v r - p r)
            ∂simplexMeasure (V v) lam) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam)
              (diffConfig ((configSplitEquiv k k v w) zp) i))) (volume.prod volume) := by
    have hvol : (volume.prod volume :
        Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w)) = volume := rfl
    rw [hvol, show (fun zp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
        hypergraphProdInd A ((configSplitEquiv k k v w) zp) *
          ((∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
              (diffConfig ((configSplitEquiv k k v w) zp) v w - p w) *
              ∏ r ∈ Finset.univ.erase w,
                rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                  (diffConfig ((configSplitEquiv k k v w) zp) v r - p r)
              ∂simplexMeasure (V v) lam) *
            ∏ i ∈ Finset.univ.erase v,
              simplexMeasureConvGaussian (V i) lam (t * lam)
                (diffConfig ((configSplitEquiv k k v w) zp) i))) =
        (fun x : ConfigSpace k k ↦
          hypergraphProdInd A x *
            ((∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                (diffConfig x v w - p w) *
                ∏ r ∈ Finset.univ.erase w,
                  rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                    (diffConfig x v r - p r)
                ∂simplexMeasure (V v) lam) *
              ∏ i ∈ Finset.univ.erase v,
                simplexMeasureConvGaussian (V i) lam (t * lam) (diffConfig x i))) ∘
          configSplitEquiv k k v w from rfl,
      (volume_preserving_configSplitEquiv k k v w).integrable_comp_emb
        (configSplitEquiv k k v w).measurableEmbedding]
    exact integrable_errorTerm_x V v hlam ht hA hAm w
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w)) =
      volume.prod volume from rfl, integral_prod_symm _ hint_zp]
  refine integral_congr_ae (ae_of_all _ fun qp_rest ↦ ?_)
  let fac : ℝ :=
    (sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r, sliceInd A (qp_rest.1.2 r) qp_rest.2) *
      (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
        (fun r ↦ qp_rest.2 i r.succ - qp_rest.2 i 0))
  have hinner : (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
      hypergraphProdInd A ((configSplitEquiv k k v w) (z, qp_rest)) *
        ((∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
            (diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) v w - p w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                (diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) v r - p r)
            ∂simplexMeasure (V v) lam) *
          ∏ i ∈ Finset.univ.erase v,
            simplexMeasureConvGaussian (V i) lam (t * lam)
              (diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) i))) =
      fun z ↦ fac * (sliceInd A z qp_rest.2 *
        ∫ p, rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
            ((z - qp_rest.1.1) - p w) *
          ∏ r' : {r' // r' ≠ w},
            rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
              (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
          ∂simplexMeasure (V v) lam) := by
    ext z
    rw [hypergraphProdInd_configSplitEquiv]
    have hdiff_w : diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) v w = z - qp_rest.1.1 := by
      simp [configSplitEquiv_apply_self_succ_self, configSplitEquiv_apply_self_zero]
    have hdiff_other : ∀ i : {i // i ≠ v},
        diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) i.1 =
          fun r ↦ qp_rest.2 i r.succ - qp_rest.2 i 0 := fun i ↦ by
      ext r
      simp [configSplitEquiv_apply_ne z qp_rest i.2]
    have hprod_other : (∏ i ∈ Finset.univ.erase v,
        simplexMeasureConvGaussian (V i) lam (t * lam)
          (diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) i)) =
        ∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r ↦ qp_rest.2 i r.succ - qp_rest.2 i 0) := by
      rw [prod_erase_eq_subtype v]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hdiff_other i]
    have hprod_w : ∀ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
        (∏ r ∈ Finset.univ.erase w,
          rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
            (diffConfig ((configSplitEquiv k k v w) (z, qp_rest)) v r - p r)) =
        ∏ r' : {r' // r' ≠ w},
          rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
            (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1) := fun p ↦ by
      rw [prod_erase_eq_subtype w]
      refine Finset.prod_congr rfl fun r' _ ↦ ?_
      simp [configSplitEquiv_apply_self_succ_ne z qp_rest r'.2, configSplitEquiv_apply_self_zero]
    rw [hprod_other]
    simp_rw [hdiff_w, hprod_w]
    dsimp only [fac]; ring
  dsimp only
  rw [hinner, integral_const_mul]

end SpatialSplit

end Papers.arxiv_2206_10004

end
end
