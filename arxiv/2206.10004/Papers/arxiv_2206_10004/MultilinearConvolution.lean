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
public import Papers.arxiv_2206_10004.MultilinearConfig

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multilinear Weight Integrability, Slice Indicators, and Laplacian Convolution Identity

This module establishes the Fubini normalization of the auxiliary weight `muWeightDensity`,
defines the slice indicator `sliceInd` and oscillatory inner integral `innerOscInt`, proves the
Gaussian Laplacian convolution identity `neg_spatial_laplacian_summand_eq` and its `l z = 1`
quadratic specialization `neg_spatial_thetaForm_eq_sum_sq`, and deduces positivity of `thetaForm`
when `l z = 1` (`thetaForm_nonneg_of_eq`) under standard Lean axioms.

## Main declarations

- `qmp_sub_E`, `aestronglyMeasurable_muWeightDensity`, `muWeightDensity_nonneg`
- `abs_muWeightDensity`, `integrable_cs2_qp`, `integral_cs2_qp`
- `sliceProj`, `sliceInd`, `hypergraphProdInd_configSplitEquiv`
- `innerOscInt`, `innerOscInt_eq_filter`, `abs_innerOscInt_le`
- `neg_spatial_laplacian_summand_eq`, `neg_spatial_thetaForm_eq_sum_sq`, `thetaForm_nonneg_of_eq`

## Source correspondence

Formalizes the Laplacian convolution decomposition and positivity step of Section 4
(`main.tex:445-525`) in `main.tex`
(Polona Durcik and Mario Stipčić, arXiv:2206.10004v1).

## Formalization Notes

None for the identities and positivity results in this module. In `main.tex:518`, positivity of
`thetaForm` is stated under `l z = 1` and `α z 0 = α z 1`; since `thetaForm` depends only on
`α z r.succ` (`r : Fin (l z)`), `thetaForm_nonneg_of_eq` assumes only `l z = 1` (strictly
stronger).
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal

/-! ### Weight Integrability, Slice Indicators, and Laplacian Convolution Identity -/

section ConvolutionIdentity

/-- Integrability of a single unit-cube origin indicator times product rescaled Gaussians. -/
lemma integrable_singleFactor_cube_gaussian (d m : ℕ) (β : Fin m → ℝ) (s : ℝ) :
    Integrable (fun u : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) (u 0) *
        prodRescaledGaussian d m β s (fun r ↦ u r.succ - u 0)) := by
  have heq := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm
  rw [← heq.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hcomp : ((fun u : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) (u 0) *
          prodRescaledGaussian d m β s (fun r ↦ u r.succ - u 0)) ∘
      (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm) =
      fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          prodRescaledGaussian d m β s (fun r ↦ p.2 r - p.1) := by
    ext ⟨u₀, y⟩
    dsimp only [Function.comp_def]
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    simp [Fin.cons_zero, Fin.cons_succ]
  rw [hcomp]
  have hmG : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        prodRescaledGaussian d m β s (fun r ↦ p.2 r - p.1)) := by
    refine ((measurable_const.indicator (EuclideanSpace.measurableSet_unitCube d)).comp
      measurable_fst).mul ?_
    simp_rw [prodRescaledGaussian_apply]
    exact Finset.measurable_prod _ fun r _ ↦
      (measurable_rescaledKernel_cont (continuous_unitGaussian d) _).comp
        (((measurable_pi_apply r).comp measurable_snd).sub measurable_fst)
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hmG.aestronglyMeasurable).2 ⟨ae_of_all _ fun u₀ ↦ ?_, ?_⟩
  · have hpi : Integrable (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦
        prodRescaledGaussian d m β s (fun r ↦ y r - u₀)) := by
      simp_rw [prodRescaledGaussian_apply]
      rw [volume_pi]
      exact Integrable.fintype_prod
        (f := fun r (z : EuclideanSpace ℝ (Fin d)) ↦
          rescaledKernel d (s * β r) (unitGaussian d) (z - u₀))
        fun r ↦ (integrable_rescaledKernel (s * β r) (integrable_unitGaussian d)).comp_sub_right u₀
    dsimp only; exact hpi.const_mul _
  · refine ((integrable_unitCube_ind d).const_mul
        (∏ r : Fin m, ∫ x, |rescaledKernel d (s * β r) (unitGaussian d) x|)).mono'
      hmG.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun u₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _), integral_const_mul]
    simp_rw [prodRescaledGaussian_apply, Finset.abs_prod]
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun r (z : EuclideanSpace ℝ (Fin d)) ↦
        |rescaledKernel d (s * β r) (unitGaussian d) (z - u₀)|), mul_comm]
    refine le_of_eq ?_
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ integral_sub_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin d) ↦ |rescaledKernel d (s * β r) (unitGaussian d) z|) u₀

/-- Normalization of a single unit-cube origin indicator times product rescaled Gaussians. -/
lemma integral_singleFactor_cube_gaussian {d m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ r, 0 < β r) {s : ℝ} (hs : 0 < s) :
    ∫ u : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) (u 0) *
        prodRescaledGaussian d m β s (fun r ↦ u r.succ - u 0) = 1 := by
  have heq := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm
  rw [← heq.integral_comp']
  have hcomp : ∀ p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)),
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ))
        (((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm p) 0) *
        prodRescaledGaussian d m β s (fun r ↦
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm p) r.succ -
          ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) 0).symm p) 0) =
      (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        prodRescaledGaussian d m β s (fun r ↦ p.2 r - p.1) := by
    rintro ⟨u₀, y⟩
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    simp [Fin.cons_zero, Fin.cons_succ]
  have hint' := (heq.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
    (integrable_singleFactor_cube_gaussian d m β s)
  simp only [Function.comp_def] at hint' ⊢
  simp_rw [hcomp] at hint' ⊢
  rw [Measure.volume_eq_prod, integral_prod _ hint']
  have hinner : ∀ u₀ : EuclideanSpace ℝ (Fin d),
      ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) u₀ *
          prodRescaledGaussian d m β s (fun r ↦ y r - u₀) =
        (EuclideanSpace.unitCube d).indicator (fun _ ↦ (1 : ℝ)) u₀ := fun u₀ ↦ by
    rw [integral_const_mul]; simp_rw [prodRescaledGaussian_apply]
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun r (z : EuclideanSpace ℝ (Fin d)) ↦
        rescaledKernel d (s * β r) (unitGaussian d) (z - u₀)),
      Finset.prod_eq_one fun r _ ↦ by
        rw [integral_sub_right_eq_self, integral_rescaledKernel_unitGaussian (mul_pos hs (hβ r))],
      mul_one]
  rw [integral_congr_ae (ae_of_all _ hinner)]
  exact integral_unitCube_ind d

/-- Factorization of the `restOrigin` unit-cube indicator across `p.1.1` and `p.2`. -/
lemma indicator_restOrigin_eq_mul {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (p : ConfigRest k l v w) :
    (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin p) =
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
        ∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i 0) := by
  by_cases hmem : restOrigin p ∈ unitCubeProd k
  · rw [Set.indicator_of_mem hmem]
    have hall := mem_unitCubeProd_iff.1 hmem
    rw [Set.indicator_of_mem (f := fun _ ↦ (1 : ℝ))
      (by simpa only [restOrigin_apply_self] using hall v), one_mul]
    exact (Finset.prod_eq_one fun (i : {i : Fin n // i ≠ v}) _ ↦ Set.indicator_of_mem
      (f := fun _ ↦ (1 : ℝ)) (by simpa only [restOrigin_apply_ne p i.2] using hall i.1)).symm
  · rw [Set.indicator_of_notMem hmem, mem_unitCubeProd_iff] at *
    push Not at hmem; obtain ⟨i₀, hi₀⟩ := hmem
    by_cases hiv : i₀ = v
    · subst hiv; rw [restOrigin_apply_self] at hi₀; rw [Set.indicator_of_notMem hi₀, zero_mul]
    · rw [restOrigin_apply_ne p hiv] at hi₀
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hiv⟩) (Set.indicator_of_notMem hi₀ _), mul_zero]

/-- Integrability of the `i ≠ v` product of cube indicators and rescaled Gaussians. -/
lemma integrable_otherFactors_cube_gaussian {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (s : ℝ) (α : (i : Fin n) → Fin (l i + 1) → ℝ) :
    Integrable (fun x_other : (i : {i : Fin n // i ≠ v}) →
        Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)) ↦
      (∏ i : {i : Fin n // i ≠ v},
        (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (x_other i 0)) *
      (∏ i : {i : Fin n // i ≠ v},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ x_other i r.succ - x_other i 0))) := by
  simp_rw [← Finset.prod_mul_distrib]; rw [volume_pi]
  exact Integrable.fintype_prod_dep fun (i : {i : Fin n // i ≠ v}) ↦
    integrable_singleFactor_cube_gaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s

/-- Normalization of the `i ≠ v` product of cube indicators and rescaled Gaussians to `1`. -/
lemma integral_otherFactors_cube_gaussian {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) :
    ∫ x_other : (i : {i : Fin n // i ≠ v}) →
        Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)),
      (∏ i : {i : Fin n // i ≠ v},
        (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (x_other i 0)) *
      (∏ i : {i : Fin n // i ≠ v},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ x_other i r.succ - x_other i 0)) = 1 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun (i : {i : Fin n // i ≠ v})
        (u : Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) ↦
      (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (u 0) *
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ u r.succ - u 0))]
  exact Finset.prod_eq_one fun i _ ↦ integral_singleFactor_cube_gaussian (fun r ↦ hα i.1 r.succ) hs

/-- Integrability of the `p.1` cube-Gaussian factor in `ConfigRest`. -/
lemma integrable_p1_cube_gaussian {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) :
    Integrable (fun p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))) ↦
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p1.1 *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p1.2 r - p1.1)) := by
  have hm : Measurable (fun p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
      ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))) ↦
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p1.1 *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (p1.2 r - p1.1)) :=
    ((measurable_const.indicator (EuclideanSpace.measurableSet_unitCube _)).comp
      measurable_fst).mul (Finset.measurable_prod _ fun r _ ↦
        (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
          (((measurable_pi_apply r).comp measurable_snd).sub measurable_fst))
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x0 ↦ ?_, ?_⟩
  · have hpi : Integrable (fun xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0)) := by
      rw [volume_pi]
      exact Integrable.fintype_prod
        (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0))
        fun r ↦
          (integrable_rescaledKernel (s * α v r.1.succ) (integrable_unitGaussian _)).comp_sub_right
            x0
    dsimp only; exact hpi.const_mul _
  · have hev : ∀ x0 : EuclideanSpace ℝ (Fin (k v + 1)),
        ∫ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
          ‖(EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) x0 *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0)‖ =
        (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) x0 := fun x0 ↦ by
      have hnn : ∀ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
          0 ≤ (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) x0 *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0) :=
        fun _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.prod_nonneg fun r _ ↦
            rescaledKernel_nonneg (mul_pos hs (hα v r.1.succ)).le unitGaussian_nonneg _)
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _), integral_const_mul]
      rw [integral_fintype_prod_volume_eq_prod
        (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0))]
      rw [Finset.prod_eq_one fun r _ ↦ by
        rw [integral_sub_right_eq_self,
          integral_rescaledKernel_unitGaussian (mul_pos hs (hα v r.1.succ))], mul_one]
    simp_rw [hev]; exact integrable_unitCube_ind (k v + 1)

/-- Normalization of the `p.1` cube-Gaussian factor in `ConfigRest` to `1`. -/
lemma integral_p1_cube_gaussian {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) :
    ∫ p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))),
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p1.1 *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p1.2 r - p1.1) = 1 := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_p1_cube_gaussian v w hs hα)]
  have hinner : ∀ x0 : EuclideanSpace ℝ (Fin (k v + 1)),
      ∫ xr : {r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1)),
        (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) x0 *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (xr r - x0) =
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) x0 := fun x0 ↦ by
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
      (f := fun (r : {r : Fin (l v) // r ≠ w}) (z : EuclideanSpace ℝ (Fin (k v + 1))) ↦
        rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (z - x0)),
      Finset.prod_eq_one fun r _ ↦ by
        rw [integral_sub_right_eq_self,
          integral_rescaledKernel_unitGaussian (mul_pos hs (hα v r.1.succ))], mul_one]
  rw [integral_congr_ae (ae_of_all _ hinner)]
  exact integral_unitCube_ind (k v + 1)

/-- Measurability of the `i ≠ v` product of rescaled Gaussians. -/
lemma measurable_otherFactors_gaussian {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (s : ℝ) (α : (i : Fin n) → Fin (l i + 1) → ℝ) :
    Measurable (fun x_other : (i : {i : Fin n // i ≠ v}) →
        Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)) ↦
      ∏ i : {i : Fin n // i ≠ v},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ x_other i r.succ - x_other i 0)) := by
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  simp_rw [prodRescaledGaussian_apply]
  refine Finset.measurable_prod _ fun r _ ↦ ?_
  have hi_m : Measurable fun x_other : O ↦ x_other i := measurable_pi_apply i
  have hdiff : Measurable fun x_other : O ↦ x_other i r.succ - x_other i 0 :=
    ((measurable_pi_apply r.succ).comp hi_m).sub ((measurable_pi_apply (0 : Fin (l i.1 + 1))).comp
      hi_m)
  exact (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp hdiff

/-- Difference map `(a, b) ↦ b - a` on `EuclideanSpace ℝ (Fin d)` is quasi-measure-preserving. -/
lemma qmp_sub_E (d : ℕ) :
    QuasiMeasurePreserving (fun ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ab.2 - ab.1) volume volume := by
  have heq : (fun ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ab.2 - ab.1) =
      (fun ab ↦ ab.1 - ab.2) ∘ Prod.swap := by ext ⟨x, y⟩; rfl
  rw [heq, Measure.volume_eq_prod]
  exact (quasiMeasurePreserving_sub (volume : Measure (EuclideanSpace ℝ (Fin d))) volume).comp
    (Measure.measurePreserving_swap (α := EuclideanSpace ℝ (Fin d))
      (β := EuclideanSpace ℝ (Fin d))).quasiMeasurePreserving

/-- Joint `AEStronglyMeasurable` property of `(q, p) ↦ muWeightDensity l v w φ s α q p`. -/
lemma aestronglyMeasurable_muWeightDensity {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    (w : Fin (l v)) {φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hφ : Integrable φ)
    (s : ℝ) (α : (i : Fin n) → Fin (l i + 1) → ℝ) :
    AEStronglyMeasurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
      muWeightDensity l v w φ s α qp.1 qp.2) volume := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  have hqmp : QuasiMeasurePreserving
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦ qp.2.1.1 - qp.1)
      volume volume :=
    (qmp_sub_E (k v + 1)).comp
      ((MeasurePreserving.id volume).quasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst))
  have hm1 : AEStronglyMeasurable
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
        rescaledKernel (k v + 1) (s * α v 0) φ (qp.2.1.1 - qp.1)) volume :=
    (integrable_rescaledKernel (s * α v 0) hφ).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hm2 : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
      ∏ r : {r : Fin (l v) // r ≠ w},
        rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
          (qp.2.1.2 r - qp.2.1.1)) :=
    Finset.measurable_prod _ fun r _ ↦
      (measurable_rescaledKernel_cont (continuous_unitGaussian _) _).comp
        (((measurable_pi_apply r).comp (measurable_snd.comp (measurable_fst.comp
          measurable_snd))).sub (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hm3 : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
      ∏ i : {i : Fin n // i ≠ v},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0)) :=
    (measurable_otherFactors_gaussian s α).comp (measurable_snd.comp measurable_snd)
  simp_rw [muWeightDensity_apply]
  exact (hm1.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable

/-- Nonnegativity of `muWeightDensity` for nonnegative kernel `ψ`, `0 < s`, and `0 < α`. -/
lemma muWeightDensity_nonneg {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : ∀ y, 0 ≤ ψ y) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    0 ≤ muWeightDensity l v w ψ s α q p := by
  rw [muWeightDensity_apply]
  exact mul_nonneg (mul_nonneg
    (rescaledKernel_nonneg (mul_pos hs (hα v 0)).le hψ _)
    (Finset.prod_nonneg fun r _ ↦
      rescaledKernel_nonneg (mul_pos hs (hα v r.1.succ)).le unitGaussian_nonneg _))
    (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs.le _)

/-- Absolute value commutes with `muWeightDensity` in `φ` for `0 < s` and `0 < α`. -/
lemma abs_muWeightDensity {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} {w : Fin (l v)}
    (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (q : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    |muWeightDensity l v w φ s α q p| =
      muWeightDensity l v w (fun y ↦ |φ y|) s α q p := by
  rw [muWeightDensity_apply, muWeightDensity_apply, abs_mul, abs_mul,
    abs_rescaledKernel (mul_pos hs (hα v 0)),
    abs_of_nonneg (Finset.prod_nonneg fun r _ ↦
      rescaledKernel_nonneg (mul_pos hs (hα v r.1.succ)).le unitGaussian_nonneg _),
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs.le _)]

private lemma integral_q_cs2_qp {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (p : ConfigRest k l v w) :
    ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin p) *
        muWeightDensity l v w ψ s α q p =
    (∫ y, ψ y) *
      (((EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
            (p.1.2 r - p.1.1)) *
        ((∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i 0)) *
        ∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ p.2 i r.succ - p.2 i 0))) := by
  simp_rw [indicator_restOrigin_eq_mul, muWeightDensity_apply]
  have hq1 : ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
      rescaledKernel (k v + 1) (s * α v 0) ψ (p.1.1 - q) = ∫ y, ψ y := by
    rw [integral_sub_left_eq_self, integral_rescaledKernel (mul_pos hs (hα v 0))]
  have hrew : (fun q : EuclideanSpace ℝ (Fin (k v + 1)) ↦
      ((EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
          ∏ i : {i : Fin n // i ≠ v},
            (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i 0)) *
        (rescaledKernel (k v + 1) (s * α v 0) ψ (p.1.1 - q) *
          (∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
              (p.1.2 r - p.1.1)) *
          (∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ p.2 i r.succ - p.2 i 0)))) =
      fun q ↦ rescaledKernel (k v + 1) (s * α v 0) ψ (p.1.1 - q) *
        (((EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
              (p.1.2 r - p.1.1)) *
          ((∏ i : {i : Fin n // i ≠ v},
            (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i 0)) *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ p.2 i r.succ - p.2 i 0))) := by ext q; ring
  rw [hrew, integral_mul_const, hq1]

/-- Joint integrability of the cube-truncated auxiliary weight density over `(q, p)`. -/
lemma integrable_cs2_qp {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : Integrable ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) :
    Integrable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        muWeightDensity l v w ψ s α qp.1 qp.2) := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  have haesm : AEStronglyMeasurable
      (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          muWeightDensity l v w ψ s α qp.1 qp.2) volume :=
    (((measurable_const.indicator (measurableSet_unitCubeProd k)).comp
      (measurable_restOrigin.comp measurable_snd)).aestronglyMeasurable).mul
      (aestronglyMeasurable_muWeightDensity v w hψ s α)
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff' haesm).2 ⟨ae_of_all _ fun p ↦ ?_, ?_⟩
  · simp only [muWeightDensity_apply]
    exact (((integrable_rescaledKernel (s * α v 0) hψ).comp_sub_left p.1.1).mul_const _).mul_const
      _ |>.const_mul _
  · have hq : ∀ p : ConfigRest k l v w,
        ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          ‖(unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin p) *
            muWeightDensity l v w ψ s α q p‖ =
        (∫ y, ψ y) *
          (((EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1))
                (p.1.2 r - p.1.1)) *
            ((∏ i : {i : Fin n // i ≠ v},
              (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i 0)) *
            ∏ i : {i : Fin n // i ≠ v},
              prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                (fun r ↦ p.2 i r.succ - p.2 i 0))) := fun p ↦ by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (muWeightDensity_nonneg hψ_nn hs hα _ p))]
      exact integral_q_cs2_qp v w hs hα p
    simp_rw [hq]
    exact ((integrable_p1_cube_gaussian v w hs hα).mul_prod
      (integrable_otherFactors_cube_gaussian s α)).const_mul _

/-- Total integral of the cube-truncated auxiliary weight density equals `∫ y, ψ y`. -/
lemma integral_cs2_qp {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    {ψ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ} (hψ : Integrable ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r) :
    ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        muWeightDensity l v w ψ s α qp.1 qp.2 = ∫ y, ψ y := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_cs2_qp v w hψ hψ_nn hs hα)]
  simp_rw [integral_q_cs2_qp v w hs hα, integral_const_mul]
  rw [Measure.volume_eq_prod,
    integral_prod_mul
      (f := fun p1 : EuclideanSpace ℝ (Fin (k v + 1)) ×
          ({r : Fin (l v) // r ≠ w} → EuclideanSpace ℝ (Fin (k v + 1))) ↦
        (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) p1.1 *
          ∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α v r.1.succ) (unitGaussian (k v + 1)) (p1.2 r - p1.1))
      (g := fun x_other : (i : {i : Fin n // i ≠ v}) →
          Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)) ↦
        (∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (x_other i 0)) *
        ∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ x_other i r.succ - x_other i 0)),
    integral_p1_cube_gaussian v w hs hα, integral_otherFactors_cube_gaussian hs hα,
    mul_one, mul_one]

/-- Target-space slice projection inserting `z` at coordinate `v` and `x_other i (h_other i)` at
`i ≠ v`. -/
def sliceProj {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))
    (h_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) : TargetSpace k :=
  (Equiv.piSplitAt v (fun i ↦ EuclideanSpace ℝ (Fin (k i + 1)))).symm
    (z, fun i ↦ x_other i (h_other i))

/-- Definitional unfolding of `sliceProj`. -/
lemma sliceProj_def {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))
    (h_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) :
    sliceProj z x_other h_other =
      (Equiv.piSplitAt v (fun i ↦ EuclideanSpace ℝ (Fin (k i + 1)))).symm
        (z, fun i ↦ x_other i (h_other i)) := by rfl

/-- Product of `A`-indicators over all complementary hypergraph indices `h_other` at fixed
vertex `z` and complementary tuples `x_other`. -/
def sliceInd {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (A : Set (TargetSpace k))
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    ℝ :=
  ∏ h_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1),
    A.indicator (fun _ ↦ (1 : ℝ)) (sliceProj z x_other h_other)

/-- Definitional unfolding of `sliceInd`. -/
lemma sliceInd_def {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (A : Set (TargetSpace k))
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    sliceInd A z x_other =
      ∏ h_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1),
        A.indicator (fun _ ↦ (1 : ℝ)) (sliceProj z x_other h_other) := by rfl

/-- Nonnegativity of `sliceInd`. -/
lemma sliceInd_nonneg {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (A : Set (TargetSpace k))
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    0 ≤ sliceInd A z x_other :=
  Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `sliceInd` is bounded above by `1`. -/
lemma sliceInd_le_one {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (A : Set (TargetSpace k))
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    sliceInd A z x_other ≤ 1 := by
  refine (Finset.prod_le_prod₀
    (fun (_ : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _)
    (fun (_ : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) _ ↦
      Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _)).trans ?_
  simp

/-- When `A ⊆ unitCubeProd k`, `sliceInd A z x_other` is bounded by the product of cube indicators
at `z` and `(x_other i 0)_{i ≠ v}`. -/
lemma sliceInd_le_cube {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k)
    (z : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    sliceInd A z x_other ≤
      (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) z *
        ∏ i : {i : Fin n // i ≠ v},
          (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) (x_other i 0) := by
  let h0 : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) := fun _ ↦ 0
  have h1 : sliceInd A z x_other ≤ A.indicator (fun _ ↦ (1 : ℝ)) (sliceProj z x_other h0) := by
    rw [sliceInd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h0)]
    refine mul_le_of_le_one_right (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ?_
    refine (Finset.prod_le_prod₀
      (fun (_ : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) _ ↦
        Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _)
      (fun (_ : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1)) _ ↦
        Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _)).trans ?_
    simp
  refine h1.trans ((Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le_one) _).trans_eq ?_)
  by_cases hm : sliceProj z x_other h0 ∈ unitCubeProd k
  · rw [Set.indicator_of_mem hm]
    have hall := mem_unitCubeProd_iff.1 hm
    rw [Set.indicator_of_mem (f := fun _ ↦ (1 : ℝ))
      (by simpa [sliceProj, Equiv.piSplitAt] using hall v), one_mul]
    exact (Finset.prod_eq_one fun (i : {i : Fin n // i ≠ v}) _ ↦ Set.indicator_of_mem
      (f := fun _ ↦ (1 : ℝ))
      (by simpa [sliceProj, Equiv.piSplitAt, h0, i.2] using hall i.1)).symm
  · rw [Set.indicator_of_notMem hm, mem_unitCubeProd_iff] at *
    push Not at hm; obtain ⟨i₀, hi₀⟩ := hm
    by_cases hiv : i₀ = v
    · subst hiv
      have hz : z ∉ EuclideanSpace.unitCube (k i₀ + 1) := by
        simpa [sliceProj, Equiv.piSplitAt] using hi₀
      rw [Set.indicator_of_notMem hz, zero_mul]
    · have hi : x_other ⟨i₀, hiv⟩ 0 ∉ EuclideanSpace.unitCube (k i₀ + 1) := by
        simpa [sliceProj, Equiv.piSplitAt, hiv, h0] using hi₀
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hiv⟩) (Set.indicator_of_notMem hi _), mul_zero]

/-- Joint measurability of `(z, x_other) ↦ sliceInd A z x_other` for measurable `A`. -/
lemma measurable_sliceInd {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Measurable (fun p : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) ↦
      sliceInd A p.1 p.2) := by
  refine Finset.measurable_prod _ fun h_other _ ↦
    (measurable_const.indicator hAm).comp (Measurable.of_eval fun i ↦ ?_)
  by_cases hi : i = v
  · subst hi; simpa [sliceProj, Equiv.piSplitAt] using measurable_fst
  · have h_ev : (fun p : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((j : {j : Fin n // j ≠ v}) → Fin (l j.1 + 1) → EuclideanSpace ℝ (Fin (k j.1 + 1))) ↦
        sliceProj p.1 p.2 h_other i) =
      fun p ↦ p.2 ⟨i, hi⟩ (h_other ⟨i, hi⟩) := by
      funext p; simp [sliceProj, Equiv.piSplitAt, hi]
    rw [h_ev]
    exact (measurable_pi_apply (h_other ⟨i, hi⟩)).comp
      ((measurable_pi_apply (⟨i, hi⟩ : {j : Fin n // j ≠ v})).comp measurable_snd)

/-- Fiberwise hypergraph indicator product with `h v = r₀` equals `sliceInd`. -/
lemma prod_filter_eq_sliceInd {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (A : Set (TargetSpace k)) (x : ConfigSpace k l) (r₀ : Fin (l v + 1)) :
    (∏ h ∈ Finset.univ.filter (fun h : HypergraphIndex l ↦ h v = r₀),
      A.indicator (fun _ ↦ (1 : ℝ)) (simplexProj h x)) =
      sliceInd A (x v r₀) (fun i ↦ x i.1) := by
  refine Finset.prod_nbij' (fun h (i : {i : Fin n // i ≠ v}) ↦ h i.1)
    (fun h_other ↦ (Equiv.piSplitAt v (fun i ↦ Fin (l i + 1))).symm (r₀, h_other))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp [Equiv.piSplitAt])
    (fun h hh ↦ by
      have hhv : h v = r₀ := (Finset.mem_filter.1 hh).2
      ext i; by_cases hi : i = v
      · subst hi; simp [Equiv.piSplitAt, hhv]
      · simp [Equiv.piSplitAt, hi])
    (fun _ _ ↦ by ext i; simp [Equiv.piSplitAt, i.2]) (fun h hh ↦ ?_)
  have hhv : h v = r₀ := (Finset.mem_filter.1 hh).2
  congr 1; ext i j; by_cases hi : i = v
  · subst hi; simp [simplexProj_apply, sliceProj, Equiv.piSplitAt, hhv]
  · simp [simplexProj_apply, sliceProj, Equiv.piSplitAt, hi]

/-- Factorization of `hypergraphProdInd A (configSplitEquiv k l v w (z, p))` across `z`, `p.1.1`,
and `(p.1.2 r)_{r ≠ w}`. -/
lemma hypergraphProdInd_configSplitEquiv {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    (w : Fin (l v)) (A : Set (TargetSpace k))
    (z : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    hypergraphProdInd A (configSplitEquiv k l v w (z, p)) =
      sliceInd A z p.2 *
        (sliceInd A p.1.1 p.2 *
          ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (p.1.2 r) p.2) := by
  have hoth : (fun i : {i : Fin n // i ≠ v} ↦ configSplitEquiv k l v w (z, p) i.1) = p.2 := by
    funext i; exact configSplitEquiv_apply_ne z p i.2
  rw [hypergraphProdInd_def,
    ← Finset.prod_fiberwise_of_maps_to (g := fun h : HypergraphIndex l ↦ h v)
      (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [prod_filter_eq_sliceInd]
  rw [hoth, Fin.prod_univ_succ, configSplitEquiv_apply_self_zero,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
    configSplitEquiv_apply_self_succ_self]
  rw [Finset.prod_subtype (Finset.univ.erase w) (p := fun r : Fin (l v) ↦ r ≠ w) (by simp)]
  · have her : (∏ r : {r : Fin (l v) // r ≠ w},
        sliceInd A (configSplitEquiv k l v w (z, p) v r.1.succ) p.2) =
        ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (p.1.2 r) p.2 :=
      Finset.prod_congr rfl fun r _ ↦ by rw [configSplitEquiv_apply_self_succ_ne z p r.2]
    rw [her]; ring

/-- Oscillatory inner integral of `sliceInd A z x_other` against the rescaled partial derivative
`(∂_m g)_t(z - q)`. -/
def innerOscInt {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (m : Fin (k v + 1)) (t : ℝ)
    (A : Set (TargetSpace k)) (q : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
    sliceInd A z x_other *
      rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)

/-- Definitional unfolding of `innerOscInt`. -/
lemma innerOscInt_def {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (m : Fin (k v + 1)) (t : ℝ)
    (A : Set (TargetSpace k)) (q : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    innerOscInt m t A q x_other =
      ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
        sliceInd A z x_other *
          rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q) := by rfl

/-- Identification of the `thetaTildeForm` inner `z`-integral with `innerOscInt`. -/
lemma innerOscInt_eq_filter {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (w : Fin (l v))
    (m : Fin (k v + 1)) (t : ℝ) (A : Set (TargetSpace k))
    (q : EuclideanSpace ℝ (Fin (k v + 1))) (p : ConfigRest k l v w) :
    ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
      (∏ h ∈ Finset.univ.filter (fun h : HypergraphIndex l ↦ h v = w.succ),
        A.indicator (fun _ ↦ (1 : ℝ))
          (simplexProj h (configSplitEquiv k l v w (z, p)))) *
      rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q) =
    innerOscInt m t A q p.2 := by
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hoth : (fun i : {i : Fin n // i ≠ v} ↦ configSplitEquiv k l v w (z, p) i.1) = p.2 := by
    funext i; exact configSplitEquiv_apply_ne z p i.2
  rw [prod_filter_eq_sliceInd, configSplitEquiv_apply_self_succ_self, hoth]

/-- Pointwise `L¹` bound on `|innerOscInt m t A q x_other|`. -/
lemma abs_innerOscInt_le {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (m : Fin (k v + 1))
    {t : ℝ} (ht : 0 < t) (A : Set (TargetSpace k)) (q : EuclideanSpace ℝ (Fin (k v + 1)))
    (x_other : (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) :
    |innerOscInt m t A q x_other| ≤ ∫ y, |unitGaussianPartial (k v + 1) m y| := by
  have h1 : |innerOscInt m t A q x_other| ≤ ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
      ‖sliceInd A z x_other *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)‖ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
      |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)|) :=
    (integrable_rescaledKernel t (integrable_unitGaussianPartial (k v + 1) m)).norm.comp_sub_right q
  have h2 : ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
      ‖sliceInd A z x_other *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)‖ ≤
      ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
        |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)| := by
    by_cases h : Integrable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ‖sliceInd A z x_other *
          rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q)‖)
    · refine integral_mono h hdom fun z ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sliceInd_nonneg A z x_other), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (sliceInd_le_one A z x_other)
    · rw [integral_undef h]; exact integral_nonneg fun _ ↦ abs_nonneg _
  refine (h1.trans h2).trans_eq ?_
  simp_rw [abs_rescaledKernel ht]
  rw [integral_sub_right_eq_self, integral_rescaledKernel ht]

/-- Joint measurability of `(s, q, x_other) ↦ innerOscInt m (s * lam) A q x_other`. -/
lemma measurable_innerOscInt_joint {n : ℕ} {k l : Fin n → ℕ} {v : Fin n}
    (m : Fin (k v + 1)) (lam : ℝ) {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))) ↦
      innerOscInt m (p.1 * lam) A p.2.1 p.2.2) := by
  let E_v := EuclideanSpace ℝ (Fin (k v + 1))
  let O := (i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))
  have hm : StronglyMeasurable (fun pz : (ℝ × E_v × O) × E_v ↦
      sliceInd A pz.2 pz.1.2.2 *
        rescaledKernel (k v + 1) (pz.1.1 * lam) (unitGaussianPartial (k v + 1) m)
          (pz.2 - pz.1.2.1)) :=
    (((measurable_sliceInd hAm).comp
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
      ((measurable_rescaledKernel_scale_cont (continuous_unitGaussianPartial (k v + 1) m) lam).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.sub (measurable_fst.comp (measurable_snd.comp
            measurable_fst)))))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' hm).measurable

/-- Joint measurability of `(q, x_other) ↦ innerOscInt m t A q x_other`. -/
lemma measurable_innerOscInt {n : ℕ} {k l : Fin n → ℕ} {v : Fin n} (m : Fin (k v + 1))
    (t : ℝ) {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Measurable (fun p : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((i : {i : Fin n // i ≠ v}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))) ↦
      innerOscInt m t A p.1 p.2) := by
  have hm := (measurable_innerOscInt_joint (k := k) (l := l) (v := v) m 1 hAm).comp
    (measurable_const (a := t).prodMk measurable_id)
  simpa only [Function.comp_def, mul_one, id_eq] using hm

private lemma pos_update_v0 {n : ℕ} {l : Fin n → ℕ} {v : Fin n} (w : Fin (l v))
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

private lemma integrable_neg_spatial_G {n : ℕ} {k l : Fin n → ℕ} (v : Fin n) (w : Fin (l v))
    (m : Fin (k v + 1)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {α' : (i : Fin n) → Fin (l i + 1) → ℝ} (hα' : ∀ i r, 0 < α' i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    Integrable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
      (sliceInd A zqp.2.2.1.1 zqp.2.2.2 *
        ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zqp.2.2.1.2 r) zqp.2.2.2) *
      (sliceInd A zqp.1 zqp.2.2.2 *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zqp.1 - zqp.2.1)) *
      muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' zqp.2.1 zqp.2.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w))) := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  have hm_s : Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
      (sliceInd A zqp.2.2.1.1 zqp.2.2.2 *
        ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zqp.2.2.1.2 r) zqp.2.2.2) *
      (sliceInd A zqp.1 zqp.2.2.2 *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zqp.1 - zqp.2.1))) := by
    have hz : Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦ zqp.1) := measurable_fst
    have hq : Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦ zqp.2.1) :=
      measurable_fst.comp measurable_snd
    have hp0 : Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦ zqp.2.2.1.1) :=
      measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hpr : ∀ r : {r : Fin (l v) // r ≠ w},
        Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
          (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦ zqp.2.2.1.2 r) := fun r ↦
      (measurable_pi_apply r).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have ho : Measurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦ zqp.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm_slice : ∀ f : EuclideanSpace ℝ (Fin (k v + 1)) ×
          (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) →
          EuclideanSpace ℝ (Fin (k v + 1)),
        Measurable f →
        Measurable (fun zqp ↦ sliceInd A (f zqp) zqp.2.2.2) := fun f hf ↦
      (measurable_sliceInd hAm).comp (hf.prodMk ho)
    exact ((hm_slice _ hp0).mul (Finset.measurable_prod _ fun r _ ↦ hm_slice _ (hpr r))).mul
      ((hm_slice _ hz).mul
        ((measurable_rescaledKernel_cont (continuous_unitGaussianPartial _ m) t).comp (hz.sub hq)))
  have hmu : AEStronglyMeasurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
      muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' zqp.2.1 zqp.2.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w))) :=
    (aestronglyMeasurable_muWeightDensity v w
      (integrable_unitGaussianPartial _ m) s α').comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hsm : AEStronglyMeasurable (fun zqp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ↦
      (sliceInd A zqp.2.2.1.1 zqp.2.2.2 *
        ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zqp.2.2.1.2 r) zqp.2.2.2) *
      (sliceInd A zqp.1 zqp.2.2.2 *
        rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zqp.1 - zqp.2.1)) *
      muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' zqp.2.1 zqp.2.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w))) :=
    hm_s.aestronglyMeasurable.mul hmu
  have hpt_z : ∀ (qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w)
      (z : EuclideanSpace ℝ (Fin (k v + 1))),
      ‖(sliceInd A qp.2.1.1 qp.2.2 *
          ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
        (sliceInd A z qp.2.2 *
          rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)) *
        muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' qp.1 qp.2‖ ≤
      |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)| *
      ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s α' qp.1 qp.2) :=
    fun qp z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_muWeightDensity _ hs hα',
        abs_of_nonneg (mul_nonneg (sliceInd_nonneg _ _ _)
          (Finset.prod_nonneg fun _ _ ↦ sliceInd_nonneg _ _ _)),
        abs_mul, abs_of_nonneg (sliceInd_nonneg _ _ _)]
      have h1 : sliceInd A qp.2.1.1 qp.2.2 *
          ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2 ≤
          (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
        rw [indicator_restOrigin_eq_mul]
        refine mul_le_of_le_one_right (sliceInd_nonneg _ _ _) ?_ |>.trans
          (sliceInd_le_cube hA qp.2.1.1 qp.2.2)
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ sliceInd_nonneg _ _ _)
          (fun _ _ ↦ sliceInd_le_one _ _ _)).trans (by simp)
      have h2 := sliceInd_le_one A z qp.2.2
      have hmu_nn : 0 ≤ muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|)
          s α' qp.1 qp.2 :=
        muWeightDensity_nonneg (fun _ ↦ abs_nonneg _) hs hα' qp.1 qp.2
      have hk_nn : 0 ≤ |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m)
          (z - qp.1)| := abs_nonneg _
      have hs_nn : 0 ≤ sliceInd A z qp.2.2 := sliceInd_nonneg _ _ _
      have hind_nn : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hprod_nn : 0 ≤ sliceInd A qp.2.1.1 qp.2.2 *
          ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2 :=
        mul_nonneg (sliceInd_nonneg _ _ _) (Finset.prod_nonneg fun _ _ ↦ sliceInd_nonneg _ _ _)
      calc (sliceInd A qp.2.1.1 qp.2.2 *
              ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
            (sliceInd A z qp.2.2 *
              |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)|) *
            muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|) s α' qp.1 qp.2
          ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
              (1 * |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)|) *
              muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|)
                s α' qp.1 qp.2 := by gcongr
        _ = _ := by ring
  have hdom_z : ∀ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
      Integrable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
        |rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)| *
        ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
          muWeightDensity l v w (fun y ↦ |unitGaussianPartial (k v + 1) m y|)
            s α' qp.1 qp.2)) :=
    fun qp ↦ ((integrable_rescaledKernel t
      (integrable_unitGaussianPartial _ m)).norm.comp_sub_right qp.1).mul_const _
  refine (integrable_prod_iff' hsm).2 ⟨?_, ?_⟩
  · filter_upwards [hsm.prodMk_right] with qp hsm_qp
    exact (hdom_z qp).mono' hsm_qp (ae_of_all _ fun z ↦ hpt_z qp z)
  · have hφ_int : Integrable (fun y ↦ |unitGaussianPartial (k v + 1) m y|) := by
      simpa only [Real.norm_eq_abs] using (integrable_unitGaussianPartial (k v + 1) m).norm
    refine ((integrable_cs2_qp v w hφ_int (fun _ ↦ abs_nonneg _) hs hα').const_mul
        (∫ y, |unitGaussianPartial (k v + 1) m y|)).mono'
      hsm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hsm.prodMk_right] with qp hsm_qp
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_lhs : Integrable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ‖(sliceInd A qp.2.1.1 qp.2.2 *
            ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
          (sliceInd A z qp.2.2 *
            rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - qp.1)) *
          muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' qp.1 qp.2‖) :=
      (hdom_z qp).mono' hsm_qp.norm (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt_z qp z)
    refine (integral_mono hint_lhs (hdom_z qp) (hpt_z qp)).trans_eq ?_
    rw [integral_mul_const]; simp_rw [abs_rescaledKernel ht]
    rw [integral_sub_right_eq_self, integral_rescaledKernel ht]

/-- **Gaussian Laplacian convolution decomposition** of the negated spatial integral summand of
`thetaForm` (`\eqref{khhconv}`). -/
lemma neg_spatial_laplacian_summand_eq {n : ℕ} {k l : Fin n → ℕ} (v : Fin n)
    (w : Fin (l v)) {s : ℝ} (hs : 0 < s)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    -(∫ x : ConfigSpace k l,
        hypergraphProdInd A x *
          ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
              (diffConfig x v w) *
            ∏ r ∈ Finset.univ.erase w,
              rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
                (diffConfig x v r)) *
          ∏ i ∈ Finset.univ.erase v,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) =
      2 * ∑ m : Fin (k v + 1),
        ∫ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
          (sliceInd A qp.2.1.1 qp.2.2 *
            ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (qp.2.1.2 r) qp.2.2) *
          innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α v w.succ)) A qp.1 qp.2.2 *
          muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s
            (Function.update α v
              (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ)))
            qp.1 qp.2 := by
  have : SigmaFinite (volume : Measure (ConfigRest k l v w)) := sigmaFinite_configRest k l v w
  let t : ℝ := s * ((Real.sqrt 2)⁻¹ * α v w.succ)
  have ht_pos : 0 < t :=
    mul_pos hs (mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα v w.succ))
  have hrt_t : Real.sqrt 2 * t = s * α v w.succ := by
    simp only [t]; have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'; field_simp [h0]
  let α' : (i : Fin n) → Fin (l i + 1) → ℝ :=
    Function.update α v (Function.update (α v) 0 ((Real.sqrt 2)⁻¹ * α v w.succ))
  have hα'_pos : ∀ i r, 0 < α' i r := pos_update_v0 w hα
  have hα'_v0 : s * α' v 0 = t := by simp [α', t]
  rw [← integral_neg, integral_configSpace_eq_configSplit k l v w]
  have hpt : ∀ zp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w,
      -(hypergraphProdInd A (configSplitEquiv k l v w zp) *
        ((rescaledKernel (k v + 1) (s * α v w.succ) (unitGaussianLaplacian (k v + 1))
            (diffConfig (configSplitEquiv k l v w zp) v w) *
          ∏ r ∈ Finset.univ.erase w,
            rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
              (diffConfig (configSplitEquiv k l v w zp) v r)) *
        ∏ i ∈ Finset.univ.erase v,
          prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s
            (diffConfig (configSplitEquiv k l v w zp) i))) =
      2 * ∑ m : Fin (k v + 1), ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          (sliceInd A zp.2.1.1 zp.2.2 *
            ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zp.2.1.2 r) zp.2.2) *
          (sliceInd A zp.1 zp.2.2 *
            rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zp.1 - q)) *
          muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' q zp.2 := by
    rintro ⟨z, p⟩
    have hpr_r : ∏ r ∈ Finset.univ.erase w,
        rescaledKernel (k v + 1) (s * α v r.succ) (unitGaussian (k v + 1))
          (diffConfig (configSplitEquiv k l v w (z, p)) v r) =
        ∏ r : {r : Fin (l v) // r ≠ w},
          rescaledKernel (k v + 1) (s * α' v r.1.succ) (unitGaussian (k v + 1))
            (p.1.2 r - p.1.1) := by
      rw [Finset.prod_subtype (p := fun r : Fin (l v) ↦ r ≠ w) (Finset.univ.erase w) (by simp)]
      exact Finset.prod_congr rfl fun r _ ↦ by simp [diffConfig_apply, r.2, α', Fin.succ_ne_zero]
    have hpr_i : ∏ i ∈ Finset.univ.erase v,
        prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s
          (diffConfig (configSplitEquiv k l v w (z, p)) i) =
        ∏ i : {i : Fin n // i ≠ v},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α' i.1 r.succ) s
            (fun r ↦ p.2 i r.succ - p.2 i 0) := by
      rw [Finset.prod_subtype (p := fun i : Fin n ↦ i ≠ v) (Finset.univ.erase v) (by simp)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [prodRescaledGaussian_apply, diffConfig_apply, configSplitEquiv_apply_ne z p i.2,
        α', Function.update_of_ne i.2]
    have hdiff_w : diffConfig (configSplitEquiv k l v w (z, p)) v w = z - p.1.1 := by
      simp [diffConfig_apply]
    rw [hypergraphProdInd_configSplitEquiv v w A z p, hdiff_w, hpr_r, hpr_i, ← hrt_t]
    have hconv := neg_half_rescaledKernel_unitGaussianLaplacian_eq_sum_conv ht_pos z p.1.1
    have hneg_lap : -rescaledKernel (k v + 1) (Real.sqrt 2 * t) (unitGaussianLaplacian (k v + 1))
        (z - p.1.1) = 2 * ∑ m : Fin (k v + 1), ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (z - q) *
            rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (p.1.1 - q) := by linarith
    have hmul :
        -(sliceInd A z p.2 *
          (sliceInd A p.1.1 p.2 * ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (p.1.2 r) p.2) *
          ((rescaledKernel (k v + 1) (Real.sqrt 2 * t) (unitGaussianLaplacian (k v + 1))
              (z - p.1.1) *
            ∏ r : {r : Fin (l v) // r ≠ w},
              rescaledKernel (k v + 1) (s * α' v r.1.succ) (unitGaussian (k v + 1))
                (p.1.2 r - p.1.1)) *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α' i.1 r.succ) s
              (fun r ↦ p.2 i r.succ - p.2 i 0))) =
        (-rescaledKernel (k v + 1) (Real.sqrt 2 * t) (unitGaussianLaplacian (k v + 1))
            (z - p.1.1)) *
        ((sliceInd A p.1.1 p.2 * ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (p.1.2 r) p.2) *
          sliceInd A z p.2 *
          (∏ r : {r : Fin (l v) // r ≠ w},
            rescaledKernel (k v + 1) (s * α' v r.1.succ) (unitGaussian (k v + 1))
              (p.1.2 r - p.1.1)) *
          ∏ i : {i : Fin n // i ≠ v},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α' i.1 r.succ) s
              (fun r ↦ p.2 i r.succ - p.2 i 0)) := by ring
    rw [hmul, hneg_lap, mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by simp only [muWeightDensity_apply, hα'_v0]; ring)
  simp_rw [hpt, integral_const_mul]; congr 1
  let F_m : Fin (k v + 1) →
      (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) ×
        EuclideanSpace ℝ (Fin (k v + 1)) → ℝ := fun m zpq ↦
    (sliceInd A zpq.1.2.1.1 zpq.1.2.2 *
      ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zpq.1.2.1.2 r) zpq.1.2.2) *
    (sliceInd A zpq.1.1 zpq.1.2.2 *
      rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zpq.1.1 - zpq.2)) *
    muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' zpq.2 zpq.1.2
  let G_m : Fin (k v + 1) →
      EuclideanSpace ℝ (Fin (k v + 1)) ×
        (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w) → ℝ := fun m zqp ↦
    (sliceInd A zqp.2.2.1.1 zqp.2.2.2 *
      ∏ r : {r : Fin (l v) // r ≠ w}, sliceInd A (zqp.2.2.1.2 r) zqp.2.2.2) *
    (sliceInd A zqp.1 zqp.2.2.2 *
      rescaledKernel (k v + 1) t (unitGaussianPartial (k v + 1) m) (zqp.1 - zqp.2.1)) *
    muWeightDensity l v w (unitGaussianPartial (k v + 1) m) s α' zqp.2.1 zqp.2.2
  have hcomp_F : ∀ m : Fin (k v + 1),
      G_m m ∘ reorgEquiv (EuclideanSpace ℝ (Fin (k v + 1))) (ConfigRest k l v w)
        (EuclideanSpace ℝ (Fin (k v + 1))) = F_m m := fun m ↦ by
    ext ⟨⟨z, p⟩, q⟩
    simp only [Function.comp_apply, reorgEquiv_apply, F_m, G_m]
  have hmp_r := mp_reorgEquiv_vol (EuclideanSpace ℝ (Fin (k v + 1))) (ConfigRest k l v w)
    (EuclideanSpace ℝ (Fin (k v + 1)))
  have hjoint' : ∀ m : Fin (k v + 1), Integrable (G_m m)
      ((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w))) := fun m ↦
    integrable_neg_spatial_G v w m hs ht_pos hα'_pos hA hAm
  have hjoint : ∀ m : Fin (k v + 1),
      Integrable (F_m m)
        ((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w)).prod
          volume) := fun m ↦ by
    rw [← Measure.volume_eq_prod, ← hcomp_F m]
    exact (hmp_r.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (hjoint' m)
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hjoint m).integral_prod_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← integral_prod _ (hjoint m), ← hcomp_F m]
  simp only [Function.comp_apply]
  rw [← Measure.volume_eq_prod, hmp_r.integral_comp' (G_m m)]
  change (∫ y, G_m m y
      ∂((volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k l v w)))) = _
  rw [integral_prod_symm _ (hjoint' m)]
  refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
  dsimp only [G_m]
  rw [integral_mul_const, integral_const_mul]; rfl

/-- When `l z = 1`, the negated spatial integral of `thetaForm l z` at scale `s` equals
`2 * ∑ m, ∫ (q, x_other), (innerOscInt m (s * α z 1 / √2) A q x_other)^2 * ∏_{i ≠ z} g`. -/
lemma neg_spatial_thetaForm_eq_sum_sq {n : ℕ} {k l : Fin n → ℕ} (z : Fin n)
    {s : ℝ} (hs : 0 < s) {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (hlz : l z = 1) {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    -(∫ x : ConfigSpace k l, hypergraphProdInd A x *
        (prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) s (diffConfig x z) *
          ∏ i ∈ Finset.univ.erase z,
            prodRescaledGaussian (k i + 1) (l i) (fun r ↦ α i r.succ) s (diffConfig x i))) =
      2 * ∑ m : Fin (k z + 1),
        ∫ qo : EuclideanSpace ℝ (Fin (k z + 1)) ×
            ((i : {i : Fin n // i ≠ z}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1))),
          innerOscInt m (s * ((Real.sqrt 2)⁻¹ * α z ⟨1, by omega⟩)) A qo.1 qo.2 ^ 2 *
            ∏ i : {i : Fin n // i ≠ z},
              prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                (fun r ↦ qo.2 i r.succ - qo.2 i 0) := by
  let w0 : Fin (l z) := ⟨0, by omega⟩
  have : SigmaFinite (volume : Measure (ConfigRest k l z w0)) := sigmaFinite_configRest k l z w0
  have hw0_succ : w0.succ = ⟨1, by omega⟩ := rfl
  have hlap_eq : ∀ x : ConfigSpace k l,
      prodRescaledGaussianLaplacian (k z + 1) (l z) (fun r ↦ α z r.succ) s (diffConfig x z) =
        rescaledKernel (k z + 1) (s * α z w0.succ) (unitGaussianLaplacian (k z + 1))
            (diffConfig x z w0) *
          ∏ r ∈ Finset.univ.erase w0,
            rescaledKernel (k z + 1) (s * α z r.succ) (unitGaussian (k z + 1))
              (diffConfig x z r) := fun x ↦ by
    rw [prodRescaledGaussianLaplacian_apply]
    have hu : (Finset.univ : Finset (Fin (l z))) = {w0} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, w0]; omega
    rw [hu, Finset.sum_singleton, ← hu]
  simp_rw [hlap_eq]
  rw [neg_spatial_laplacian_summand_eq z w0 hs hα hA hAm, hw0_succ]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hempty : IsEmpty {r : Fin (l z) // r ≠ w0} :=
    ⟨fun ⟨r, hr⟩ ↦ hr (Fin.ext (by dsimp [w0]; omega))⟩
  let t : ℝ := s * ((Real.sqrt 2)⁻¹ * α z ⟨1, by omega⟩)
  have ht_pos : 0 < t := mul_pos hs (mul_pos (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)) (hα z _))
  let α' : (i : Fin n) → Fin (l i + 1) → ℝ :=
    Function.update α z (Function.update (α z) 0 ((Real.sqrt 2)⁻¹ * α z ⟨1, by omega⟩))
  have hα'_pos : ∀ i r, 0 < α' i r := by
    simpa only [hw0_succ] using pos_update_v0 w0 hα
  have hpt : ∀ qp : EuclideanSpace ℝ (Fin (k z + 1)) × ConfigRest k l z w0,
      (sliceInd A qp.2.1.1 qp.2.2 *
        ∏ r : {r : Fin (l z) // r ≠ w0}, sliceInd A (qp.2.1.2 r) qp.2.2) *
      innerOscInt m t A qp.1 qp.2.2 *
      muWeightDensity l z w0 (unitGaussianPartial (k z + 1) m) s α' qp.1 qp.2 =
      (sliceInd A qp.2.1.1 qp.2.2 *
        rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (qp.2.1.1 - qp.1)) *
      (innerOscInt m t A qp.1 qp.2.2 *
        ∏ i : {i : Fin n // i ≠ z},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0)) := fun qp ↦ by
    have he1 : ∏ r : {r : Fin (l z) // r ≠ w0}, sliceInd A (qp.2.1.2 r) qp.2.2 = 1 :=
      Finset.prod_eq_one fun r _ ↦ hempty.elim r
    have he2 : ∏ r : {r : Fin (l z) // r ≠ w0},
        rescaledKernel (k z + 1) (s * α' z r.1.succ) (unitGaussian (k z + 1))
          (qp.2.1.2 r - qp.2.1.1) = 1 := Finset.prod_eq_one fun r _ ↦ hempty.elim r
    have hpr : ∏ i : {i : Fin n // i ≠ z},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α' i.1 r.succ) s
          (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0) =
        ∏ i : {i : Fin n // i ≠ z},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [prodRescaledGaussian_apply, α', Function.update_of_ne i.2]
    rw [muWeightDensity_apply, show s * α' z 0 = t by simp [α', t], he1, he2, hpr]; ring
  change (∫ qp : EuclideanSpace ℝ (Fin (k z + 1)) × ConfigRest k l z w0,
      (sliceInd A qp.2.1.1 qp.2.2 *
        ∏ r : {r : Fin (l z) // r ≠ w0}, sliceInd A (qp.2.1.2 r) qp.2.2) *
      innerOscInt m t A qp.1 qp.2.2 *
      muWeightDensity l z w0 (unitGaussianPartial (k z + 1) m) s α' qp.1 qp.2) = _
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have hint_qp : Integrable (fun qp : EuclideanSpace ℝ (Fin (k z + 1)) × ConfigRest k l z w0 ↦
      (sliceInd A qp.2.1.1 qp.2.2 *
        rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (qp.2.1.1 - qp.1)) *
      (innerOscInt m t A qp.1 qp.2.2 *
        ∏ i : {i : Fin n // i ≠ z},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0))) := by
    have hm : Measurable (fun qp : EuclideanSpace ℝ (Fin (k z + 1)) × ConfigRest k l z w0 ↦
        (sliceInd A qp.2.1.1 qp.2.2 *
          rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (qp.2.1.1 - qp.1)) *
        (innerOscInt m t A qp.1 qp.2.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0))) :=
      (((measurable_sliceInd hAm).comp
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))).mul
        ((measurable_rescaledKernel_cont (continuous_unitGaussianPartial _ m) t).comp
          ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub measurable_fst))).mul
        (((measurable_innerOscInt m t hAm).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
          ((measurable_otherFactors_gaussian s α).comp (measurable_snd.comp measurable_snd)))
    have hφ_int : Integrable (fun y ↦ |unitGaussianPartial (k z + 1) m y|) := by
      simpa only [Real.norm_eq_abs] using (integrable_unitGaussianPartial (k z + 1) m).norm
    refine ((integrable_cs2_qp z w0 hφ_int (fun _ ↦ abs_nonneg _) hs hα'_pos).const_mul
        (∫ y, |unitGaussianPartial (k z + 1) m y|)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun qp ↦ ?_)
    have hon' : 0 ≤ ∏ i : {i : Fin n // i ≠ z},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0) :=
      Finset.prod_nonneg fun i _ ↦ prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs.le _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sliceInd_nonneg _ _ _),
      abs_rescaledKernel ht_pos, abs_of_nonneg hon']
    have hs0 : sliceInd A qp.2.1.1 qp.2.2 ≤
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) := by
      rw [indicator_restOrigin_eq_mul]; exact sliceInd_le_cube hA qp.2.1.1 qp.2.2
    have hosc := abs_innerOscInt_le m ht_pos A qp.1 qp.2.2
    have hmu : muWeightDensity l z w0 (fun y ↦ |unitGaussianPartial (k z + 1) m y|) s α' qp.1 qp.2 =
        rescaledKernel (k z + 1) t (fun y ↦ |unitGaussianPartial (k z + 1) m y|) (qp.2.1.1 - qp.1) *
        ∏ i : {i : Fin n // i ≠ z},
          prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
            (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0) := by
      rw [muWeightDensity_apply, show s * α' z 0 = t by simp [α', t],
        Finset.prod_eq_one (fun r _ ↦ hempty.elim r), mul_one]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [prodRescaledGaussian_apply, α', Function.update_of_ne i.2]
    rw [hmu]
    have hkn : 0 ≤ rescaledKernel (k z + 1) t (fun y ↦ |unitGaussianPartial (k z + 1) m y|)
        (qp.2.1.1 - qp.1) := rescaledKernel_nonneg ht_pos.le (fun _ ↦ abs_nonneg _) _
    have hind_nn : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hmul_nn : 0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
        rescaledKernel (k z + 1) t (fun y ↦ |unitGaussianPartial (k z + 1) m y|)
          (qp.2.1.1 - qp.1) := mul_nonneg hind_nn hkn
    have hon : 0 ≤ ∏ i : {i : Fin n // i ≠ z},
        prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
          (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0) :=
      Finset.prod_nonneg fun i _ ↦ prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs.le _
    calc _ ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.2) *
            rescaledKernel (k z + 1) t (fun y ↦ |unitGaussianPartial (k z + 1) m y|)
              (qp.2.1.1 - qp.1) *
          ((∫ y, |unitGaussianPartial (k z + 1) m y|) *
            ∏ i : {i : Fin n // i ≠ z},
              prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
                (fun r ↦ qp.2.2 i r.succ - qp.2.2 i 0)) := by gcongr
      _ = _ := by ring
  have hmp_sq := mp_reorgEquiv_vol (EuclideanSpace ℝ (Fin (k z + 1)))
    ((i : {i : Fin n // i ≠ z}) → Fin (l i.1 + 1) → EuclideanSpace ℝ (Fin (k i.1 + 1)))
    (EuclideanSpace ℝ (Fin (k z + 1)) ×
      ({r : Fin (l z) // r ≠ w0} → EuclideanSpace ℝ (Fin (k z + 1))))
  have hint_sq := (hmp_sq.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint_qp
  simp only [Function.comp_def, reorgEquiv_apply] at hint_sq
  rw [← hmp_sq.integral_comp']
  simp only [reorgEquiv_apply]
  rw [Measure.volume_eq_prod, integral_prod _ hint_sq]
  refine integral_congr_ae (ae_of_all _ fun qo ↦ ?_)
  dsimp only
  have hfac : ∀ y : EuclideanSpace ℝ (Fin (k z + 1)) ×
      ({r : Fin (l z) // r ≠ w0} → EuclideanSpace ℝ (Fin (k z + 1))),
      sliceInd A (qo, y).2.1 (qo, y).1.2 *
        rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) ((qo, y).2.1 - (qo, y).1.1) *
        (innerOscInt m t A (qo, y).1.1 (qo, y).1.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ (qo, y).1.2 i r.succ - (qo, y).1.2 i 0)) =
      ((sliceInd A y.1 qo.2 *
          rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (y.1 - qo.1)) *
        (innerOscInt m t A qo.1 qo.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qo.2 i r.succ - qo.2 i 0))) * (1 : ℝ) := fun y ↦ by dsimp only; ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin (k z + 1)) ×
        ({r : Fin (l z) // r ≠ w0} → EuclideanSpace ℝ (Fin (k z + 1))) ↦
      sliceInd A (qo, y).2.1 (qo, y).1.2 *
        rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) ((qo, y).2.1 - (qo, y).1.1) *
        (innerOscInt m t A (qo, y).1.1 (qo, y).1.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ (qo, y).1.2 i r.succ - (qo, y).1.2 i 0))) =
      fun y ↦ ((sliceInd A y.1 qo.2 *
          rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (y.1 - qo.1)) *
        (innerOscInt m t A qo.1 qo.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qo.2 i r.succ - qo.2 i 0))) * (1 : ℝ) := funext hfac
  rw [hfun, Measure.volume_eq_prod,
    integral_prod_mul
      (f := fun y1 : EuclideanSpace ℝ (Fin (k z + 1)) ↦
        (sliceInd A y1 qo.2 *
          rescaledKernel (k z + 1) t (unitGaussianPartial (k z + 1) m) (y1 - qo.1)) *
        (innerOscInt m t A qo.1 qo.2 *
          ∏ i : {i : Fin n // i ≠ z},
            prodRescaledGaussian (k i.1 + 1) (l i.1) (fun r ↦ α i.1 r.succ) s
              (fun r ↦ qo.2 i r.succ - qo.2 i 0)))
      (g := fun _ : {r : Fin (l z) // r ≠ w0} → EuclideanSpace ℝ (Fin (k z + 1)) ↦ (1 : ℝ)),
    integral_const, smul_eq_mul, mul_one, measureReal_def, volume_pi, Measure.pi_univ,
    Finset.prod_eq_one (fun r _ ↦ hempty.elim r), ENNReal.toReal_one, mul_one, integral_mul_const]
  change innerOscInt m t A qo.1 qo.2 * (innerOscInt m t A qo.1 qo.2 * _) = _
  ring

/-- **Positivity of `thetaForm` when `l z = 1`.**
Generalizes the positivity observation in `main.tex:517-522` (dropping the unneeded `α z 0 = α z 1`
constraint). -/
theorem thetaForm_nonneg_of_eq {n : ℕ} {k : Fin n → ℕ} (l : Fin n → ℕ) (z : Fin n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {α : (i : Fin n) → Fin (l i + 1) → ℝ} (hα : ∀ i r, 0 < α i r)
    (hlz : l z = 1)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    0 ≤ thetaForm l z a b α A := by
  rw [thetaForm_def, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  have hs_pos : 0 < s := ha.trans hs.1
  rw [show -(s⁻¹ * ∫ x : ConfigSpace k l, _) = s⁻¹ * -(∫ x : ConfigSpace k l, _) by ring]
  refine mul_nonneg (inv_pos.2 hs_pos).le ?_
  rw [neg_spatial_thetaForm_eq_sum_sq z hs_pos hα hlz hA hAm]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun m _ ↦ integral_nonneg fun qo ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦
      prodRescaledGaussian_nonneg (fun r ↦ (hα i.1 r.succ).le) hs_pos.le _))

end ConvolutionIdentity

end Papers.arxiv_2206_10004

end
end
