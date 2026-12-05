/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Diffusive Maxwell Equations and Fictitious Wave Domain Equivalence

This module formalizes Section 2 (`\label{sec:forward}`) and the VTI resistivity formula on line
499 of Pengliang Yang's *3D fictitious wave domain CSEM inversion by adjoint source estimation*
(`arXiv:2211.16665`), building on `PaperLib.Analysis.Electromagnetism.Basic`.

## Main declarations

* 3D real vector calculus and box integration by parts: `curl3DR`, `div3DR`,
  `div3DR_crossProduct_eq`, `div3DC_crossProduct_eq`, `div3DC_crossProduct_conj_eq`,
  `integral_box_curl3DR_dot_eq`, `integral_box_curl3DC_dot_eq`,
  `integral_box_curl3DC_hermitian_eq`.
* Conductivity media and resistivity tensor: `IsSymmetricConductivity`,
  `IsIsotropicConductivity`, `IsVTIConductivity`, `resistivityTensor`,
  `resistivityTensor_mul_self`, `erratum_entrywise_resistivity_ne_inv`,
  `erratum_vti_resistivity_subscript_swap`.
* Diffusive Maxwell and Mittet fictitious-wave equivalence: `SatisfiesDiffusiveMaxwell`,
  `satisfiesDiffusiveMaxwell_iff_satisfiesMaxwellEquations`, `fictitiousPermittivity`,
  `fictitiousFrequency`, `mittetMagneticScale`, `SatisfiesFictitiousWaveFreq`,
  `satisfiesDiffusiveMaxwell_iff_satisfiesFictitiousWaveFreq`.
* Time-domain fictitious wave PDE, continuous DTFT, exponential decay, and discrete DTFT:
  `SatisfiesFictitiousWaveTime`, `fictitiousWaveDTFT`, `curl3DC_fictitiousWaveDTFT`,
  `fictitiousWaveDTFT_maxwell_boundary_identities`,
  `fictitiousWaveDTFT_satisfiesFictitiousWaveFreq_of_time`,
  `tendsto_exp_fictitiousFrequency_mul_atTop`, `discreteFictitiousDTFT`.
* Intended-domain witnesses: `exists_nontrivial_diffusive_fictitious_wave_solution`,
  `exists_not_satisfiesDiffusiveMaxwell`.

## Source correspondence

Corresponds to `CSEM_inversion.tex`:
* `\label{eq:freq}` (lines 74–79): `SatisfiesDiffusiveMaxwell`,
  `satisfiesDiffusiveMaxwell_iff_satisfiesMaxwellEquations`.
* Conductivity classifications & resistivity (lines 82–87, 499): `IsSymmetricConductivity`,
  `IsIsotropicConductivity`, `IsVTIConductivity`, `resistivityTensor`, `vti_resistivityTensor`.
* `\label{eq:mittet}` (lines 89–103): `fictitiousPermittivity`, `fictitiousFrequency`,
  `mittetMagneticScale`, `SatisfiesFictitiousWaveFreq`,
  `satisfiesDiffusiveMaxwell_iff_satisfiesFictitiousWaveFreq`.
* `\label{eq:fictitiouswave}` & `\label{eq:dtft}` (lines 106–116):
  `SatisfiesFictitiousWaveTime`, `fictitiousWaveDTFT`, `fictitiousWaveDTFT_kernel_factorization`,
  `fictitiousWaveDTFT_maxwell_boundary_identities`,
  `fictitiousWaveDTFT_satisfiesFictitiousWaveFreq_of_time`,
  `tendsto_exp_fictitiousFrequency_mul_atTop`.
* `\label{eq:dft}` (lines 120–123): `discreteFictitiousDTFT`,
  `discreteFictitiousDTFT_eq_sum_exp`.

## Formalization notes

* Line 87 defines the resistivity tensor entrywise as $\rho_{ij} = 1/\sigma_{ij}$ rather than as
  the matrix inverse $\rho = \sigma^{-1}$ (`erratum_entrywise_resistivity_ne_inv`).
* Line 499 writes $\rho_v = 1/\sigma_h$ and $\rho_h = 1/\sigma_v$ with VTI vertical and
  horizontal subscripts swapped relative to lines 86–87 (`erratum_vti_resistivity_subscript_swap`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate Interval

/-! ### Real 3D Vector Calculus and Box Integration by Parts -/

section VectorCalculus

/-- Classical three-dimensional curl $\nabla \times u$ of a real vector field. -/
noncomputable def curl3DR (u : Vec3R → Vec3R) (x : Vec3R) : Vec3R :=
  ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
    partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
    partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x]

theorem curl3DR_def (u : Vec3R → Vec3R) (x : Vec3R) :
    curl3DR u x =
      ![partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x,
        partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x,
        partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x] := rfl

@[simp, grind =]
theorem curl3DR_apply_zero (u : Vec3R → Vec3R) (x : Vec3R) :
    curl3DR u x 0 = partialDerivC 1 (fun y ↦ u y 2) x - partialDerivC 2 (fun y ↦ u y 1) x := rfl

@[simp, grind =]
theorem curl3DR_apply_one (u : Vec3R → Vec3R) (x : Vec3R) :
    curl3DR u x 1 = partialDerivC 2 (fun y ↦ u y 0) x - partialDerivC 0 (fun y ↦ u y 2) x := rfl

@[simp, grind =]
theorem curl3DR_apply_two (u : Vec3R → Vec3R) (x : Vec3R) :
    curl3DR u x 2 = partialDerivC 0 (fun y ↦ u y 1) x - partialDerivC 1 (fun y ↦ u y 0) x := rfl

@[simp]
theorem curl3DR_zero (x : Vec3R) : curl3DR 0 x = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem curl3DR_const (c : Vec3R) (x : Vec3R) : curl3DR (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i <;> simp

private lemma differentiableAt_vec3R_apply {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x hu

private lemma differentiableAt_vec3C_apply {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp x hu

/-- Additivity of `curl3DR`. -/
theorem curl3DR_add {u v : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl3DR (fun y ↦ u y + v y) x = curl3DR u x + curl3DR v x := by
  have hu' := differentiableAt_vec3R_apply hu
  have hv' := differentiableAt_vec3R_apply hv
  ext i; fin_cases i <;> · simp [partialDerivC_add (hu' _) (hv' _)]; ring

/-- Scalar homogeneity of `curl3DR`. -/
theorem curl3DR_smul (c : ℝ) (u : Vec3R → Vec3R) (x : Vec3R) :
    curl3DR (fun y ↦ c • u y) x = c • curl3DR u x := by
  have hsmul : ∀ i j : Fin 3,
      partialDerivC i (fun y ↦ c * u y j) x = c * partialDerivC i (fun y ↦ u y j) x :=
    fun i j ↦ partialDerivC_smul_real c (fun y ↦ u y j) x i
  ext i; fin_cases i <;> · simp [hsmul]; ring

private lemma partialDerivC_ofReal {f : Vec3R → ℝ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ (f y : ℂ)) x = (partialDerivC (E := ℝ) i f x : ℂ) := by
  have hc : HasFDerivAt (fun y ↦ (f y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDerivC_def, hc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    partialDerivC_def]

/-- Embedding a real differentiable field into $\mathbb{C}^3$ commutes with curl. -/
theorem realToComplexVec_curl3DR {u : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) :
    realToComplexVec (curl3DR u x) = curl3DC (fun y ↦ realToComplexVec (u y)) x := by
  have hu' := differentiableAt_vec3R_apply hu
  ext i; fin_cases i <;> simp [partialDerivC_ofReal (hu' _)]

/-- Classical three-dimensional divergence $\nabla \cdot u = \sum_{i=0}^2 \partial_i u_i$ of a real
vector field. -/
noncomputable def div3DR (u : Vec3R → Vec3R) (x : Vec3R) : ℝ :=
  ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x

theorem div3DR_def (u : Vec3R → Vec3R) (x : Vec3R) :
    div3DR u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl

@[grind =]
theorem div3DR_apply (u : Vec3R → Vec3R) (x : Vec3R) :
    div3DR u x = ∑ i : Fin 3, partialDerivC i (fun y ↦ u y i) x := rfl

@[simp]
theorem div3DR_zero (x : Vec3R) : div3DR 0 x = 0 := by simp [div3DR]

@[simp]
theorem div3DR_const (c : Vec3R) (x : Vec3R) : div3DR (fun _ ↦ c) x = 0 := by simp [div3DR]

private lemma partialDerivC_mul_real {f g : Vec3R → ℝ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivC i (fun y ↦ f y * g y) x =
      partialDerivC i f x * g x + f x * partialDerivC i g x := by
  have hmul : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [partialDerivC_def, hmul.fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialDerivC_def, ← partialDerivC_def]
  ring

private lemma partialDerivC_conj {f : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDerivC i (fun y ↦ star (f y)) x = star (partialDerivC i f x) := by
  have hc : HasFDerivAt (fun y ↦ star (f y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDerivC_def, hc.fderiv, ContinuousLinearMap.comp_apply, partialDerivC_def]
  rfl

/-- Real cross-product divergence identity:
$\nabla \cdot (u \times v) = (\nabla \times u) \cdot v - u \cdot (\nabla \times v)$. -/
theorem div3DR_crossProduct_eq {u v : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    div3DR (fun y ↦ u y ⨯₃ v y) x = curl3DR u x ⬝ᵥ v x - u x ⬝ᵥ curl3DR v x := by
  have hu' := differentiableAt_vec3R_apply hu
  have hv' := differentiableAt_vec3R_apply hv
  have hd : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ u y a * v y b) x :=
    fun a b ↦ (hu' a).mul (hv' b)
  rw [div3DR_def, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, partialDerivC_sub (hd _ _) (hd _ _),
    partialDerivC_mul_real (hu' _) (hv' _), dotProduct, Fin.sum_univ_three,
    curl3DR_apply_zero, curl3DR_apply_one, curl3DR_apply_two]
  ring

/-- Complex bilinear cross-product divergence identity:
$\nabla \cdot (u \times v) = (\nabla \times u) \cdot v - u \cdot (\nabla \times v)$. -/
theorem div3DC_crossProduct_eq {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    div3DC (fun y ↦ u y ⨯₃ v y) x = curl3DC u x ⬝ᵥ v x - u x ⬝ᵥ curl3DC v x := by
  have hu' := differentiableAt_vec3C_apply hu
  have hv' := differentiableAt_vec3C_apply hv
  have hd : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ u y a * v y b) x :=
    fun a b ↦ (hu' a).mul (hv' b)
  rw [div3DC_def, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, partialDerivC_sub (hd _ _) (hd _ _),
    partialDerivC_smul_field (hu' _) (hv' _), dotProduct, Fin.sum_univ_three,
    curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two]
  ring

/-- Conjugated complex cross-product divergence identity:
$\nabla \cdot (\overline{u} \times v) = \langle \nabla \times u, v \rangle -
\langle u, \nabla \times v \rangle$. -/
theorem div3DC_crossProduct_conj_eq {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    div3DC (fun y ↦ (fun i ↦ star (u y i)) ⨯₃ v y) x =
      hermitianDot (curl3DC u x) (v x) - hermitianDot (u x) (curl3DC v x) := by
  have hu' := differentiableAt_vec3C_apply hu
  have hsu' : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ star (u y j)) x :=
    fun j ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hu' j)
  have hv' := differentiableAt_vec3C_apply hv
  have hd : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ star (u y a) * v y b) x :=
    fun a b ↦ (hsu' a).mul (hv' b)
  rw [div3DC_def, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, partialDerivC_sub (hd _ _) (hd _ _),
    partialDerivC_smul_field (hsu' _) (hv' _), partialDerivC_conj (hu' _),
    hermitianDot_def, Fin.sum_univ_three, curl3DC_apply_zero, curl3DC_apply_one,
    curl3DC_apply_two, star_sub]
  ring

private lemma insertNth_mem_Icc_of_mem {a b : Vec3R} {i : Fin 3} {t : ℝ}
    (ht : t ∈ Set.Icc (a i) (b i)) {x : Fin 2 → ℝ}
    (hx : x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth t x ∈ Set.Icc a b := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    · rcases eq_or_ne j i with rfl | hne
      · simp [ht.1, ht.2]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        rw [Fin.insertNth_apply_succAbove]
        first | exact hx.1 k | exact hx.2 k

private lemma integral_box_div_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Vec3R} (hab : a ≤ b) {W : Vec3R → (Fin 3 → E)}
    (hWc : ContinuousOn W (Set.Icc a b))
    (hWd : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ W x)
    (hdiv_int : IntegrableOn (fun x ↦ ∑ i : Fin 3, partialDerivC i (fun y ↦ W y i) x)
      (Set.Icc a b))
    (hbdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → W x i = 0) :
    ∫ x in Set.Icc a b, ∑ i : Fin 3, partialDerivC i (fun y ↦ W y i) x = 0 := by
  let f : Fin 3 → Vec3R → E := fun i x ↦ W x i
  let f' : Fin 3 → Vec3R → Vec3R →L[ℝ] E := fun i x ↦ fderiv ℝ (fun y ↦ W y i) x
  have hfc : ∀ i : Fin 3, ContinuousOn (f i) (Set.Icc a b) :=
    fun i ↦ (continuous_apply i).comp_continuousOn hWc
  have hfd : ∀ x ∈ (Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))) \ (∅ : Set Vec3R),
      ∀ i : Fin 3, HasFDerivAt (f i) (f' i x) x := by
    intro x hx i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ E) i).differentiableAt.comp
      x (hWd x hx.1)).hasFDerivAt
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅
    countable_empty hfc hfd hdiv_int
  have hzero : ∀ i : Fin 3,
      (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) x)) -
        ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) x) = 0 := by
    intro i
    have hfront : ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        f i (i.insertNth (b i) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact hbdy i _ (insertNth_mem_Icc_of_mem (Set.right_mem_Icc.mpr (hab i)) hx)
        (Or.inr (Fin.insertNth_apply_same _ _ _))
    have hback : ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        f i (i.insertNth (a i) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact hbdy i _ (insertNth_mem_Icc_of_mem (Set.left_mem_Icc.mpr (hab i)) hx)
        (Or.inl (Fin.insertNth_apply_same _ _ _))
    rw [hfront, hback, sub_zero]
  rw [Finset.sum_congr rfl (fun i _ ↦ hzero i), Finset.sum_const_zero] at hdiv
  exact hdiv

private lemma integral_box_sub_eq_zero_of_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Vec3R} (hab : a ≤ b) {W : Vec3R → (Fin 3 → E)}
    {lhs rhs : Vec3R → E} (hWc : ContinuousOn W (Set.Icc a b))
    (hWd : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ W x)
    (hdiv_eq : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      (∑ i : Fin 3, partialDerivC i (fun y ↦ W y i) x) = lhs x - rhs x)
    (hlhs_int : IntegrableOn lhs (Set.Icc a b)) (hrhs_int : IntegrableOn rhs (Set.Icc a b))
    (hbdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → W x i = 0) :
    ∫ x in Set.Icc a b, lhs x = ∫ x in Set.Icc a b, rhs x := by
  have hae : (fun x ↦ ∑ i : Fin 3, partialDerivC i (fun y ↦ W y i) x) =ᵐ[volume.restrict
      (Set.Icc a b)] (fun x ↦ lhs x - rhs x) := by
    rw [volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
    exact (ae_restrict_mem
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet).mono hdiv_eq
  have hdiv_int : IntegrableOn (fun x ↦ ∑ i : Fin 3, partialDerivC i (fun y ↦ W y i) x)
      (Set.Icc a b) :=
    (hlhs_int.sub hrhs_int).congr hae.symm
  have h0 := integral_box_div_eq_zero hab hWc hWd hdiv_int hbdy
  rw [integral_congr_ae hae, integral_sub hlhs_int hrhs_int, sub_eq_zero] at h0
  exact h0

private lemma continuousOn_crossProduct_real {u v : Vec3R → Vec3R} {s : Set Vec3R}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun y ↦ u y ⨯₃ v y) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;>
    exact ((continuous_apply _ |>.comp_continuousOn hu).mul
        (continuous_apply _ |>.comp_continuousOn hv)).sub
      ((continuous_apply _ |>.comp_continuousOn hu).mul
        (continuous_apply _ |>.comp_continuousOn hv))

private lemma differentiableAt_crossProduct_real {u v : Vec3R → Vec3R} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ u y ⨯₃ v y) x := by
  have hu' := differentiableAt_vec3R_apply hu
  have hv' := differentiableAt_vec3R_apply hv
  refine differentiableAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> exact ((hu' _).mul (hv' _)).sub ((hu' _).mul (hv' _))

private lemma continuousOn_crossProduct_complex {u v : Vec3R → Vec3C} {s : Set Vec3R}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun y ↦ u y ⨯₃ v y) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;>
    exact ((continuous_apply _ |>.comp_continuousOn hu).mul
        (continuous_apply _ |>.comp_continuousOn hv)).sub
      ((continuous_apply _ |>.comp_continuousOn hu).mul
        (continuous_apply _ |>.comp_continuousOn hv))

private lemma differentiableAt_crossProduct_complex {u v : Vec3R → Vec3C} {x : Vec3R}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ u y ⨯₃ v y) x := by
  have hu' := differentiableAt_vec3C_apply hu
  have hv' := differentiableAt_vec3C_apply hv
  refine differentiableAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> exact ((hu' _).mul (hv' _)).sub ((hu' _).mul (hv' _))

/-- Three-dimensional box integration by parts for the real curl operator: if $u, v$ are
continuous on $[a, b]$, differentiable on the open box, $u \times v$ vanishes on the faces of
$[a, b]$, and both dot products are integrable on $[a, b]$, then
$\int_{[a,b]} (\nabla \times u) \cdot v = \int_{[a,b]} u \cdot (\nabla \times v)$. -/
theorem integral_box_curl3DR_dot_eq {a b : Vec3R} (hab : a ≤ b) {u v : Vec3R → Vec3R}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ u x)
    (hv_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ v x)
    (hlhs_int : IntegrableOn (fun x ↦ curl3DR u x ⬝ᵥ v x) (Set.Icc a b))
    (hrhs_int : IntegrableOn (fun x ↦ u x ⬝ᵥ curl3DR v x) (Set.Icc a b))
    (hbdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → (u x ⨯₃ v x) i = 0) :
    ∫ x in Set.Icc a b, curl3DR u x ⬝ᵥ v x = ∫ x in Set.Icc a b, u x ⬝ᵥ curl3DR v x :=
  integral_box_sub_eq_zero_of_div hab (continuousOn_crossProduct_real hu_cont hv_cont)
    (fun x hx ↦ differentiableAt_crossProduct_real (hu_diff x hx) (hv_diff x hx))
    (fun x hx ↦ div3DR_crossProduct_eq (hu_diff x hx) (hv_diff x hx)) hlhs_int hrhs_int hbdy

/-- Three-dimensional box integration by parts for the complex bilinear curl operator:
$\int_{[a,b]} (\nabla \times u) \cdot v = \int_{[a,b]} u \cdot (\nabla \times v)$ when $u \times v$
vanishes on the boundary faces of $[a, b]$. -/
theorem integral_box_curl3DC_dot_eq {a b : Vec3R} (hab : a ≤ b) {u v : Vec3R → Vec3C}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ u x)
    (hv_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ v x)
    (hlhs_int : IntegrableOn (fun x ↦ curl3DC u x ⬝ᵥ v x) (Set.Icc a b))
    (hrhs_int : IntegrableOn (fun x ↦ u x ⬝ᵥ curl3DC v x) (Set.Icc a b))
    (hbdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) → (u x ⨯₃ v x) i = 0) :
    ∫ x in Set.Icc a b, curl3DC u x ⬝ᵥ v x = ∫ x in Set.Icc a b, u x ⬝ᵥ curl3DC v x :=
  integral_box_sub_eq_zero_of_div hab (continuousOn_crossProduct_complex hu_cont hv_cont)
    (fun x hx ↦ differentiableAt_crossProduct_complex (hu_diff x hx) (hv_diff x hx))
    (fun x hx ↦ div3DC_crossProduct_eq (hu_diff x hx) (hv_diff x hx)) hlhs_int hrhs_int hbdy

/-- Three-dimensional box integration by parts for the complex Hermitian curl inner product:
$\int_{[a,b]} \langle \nabla \times u, v \rangle = \int_{[a,b]} \langle u, \nabla \times v \rangle$
when $\overline{u} \times v$ vanishes on the boundary faces of $[a, b]$. -/
theorem integral_box_curl3DC_hermitian_eq {a b : Vec3R} (hab : a ≤ b) {u v : Vec3R → Vec3C}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ u x)
    (hv_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ v x)
    (hlhs_int : IntegrableOn (fun x ↦ hermitianDot (curl3DC u x) (v x)) (Set.Icc a b))
    (hrhs_int : IntegrableOn (fun x ↦ hermitianDot (u x) (curl3DC v x)) (Set.Icc a b))
    (hbdy : ∀ i : Fin 3, ∀ x ∈ Set.Icc a b, (x i = a i ∨ x i = b i) →
      ((fun j ↦ star (u x j)) ⨯₃ v x) i = 0) :
    ∫ x in Set.Icc a b, hermitianDot (curl3DC u x) (v x) =
      ∫ x in Set.Icc a b, hermitianDot (u x) (curl3DC v x) := by
  have hsu_cont : ContinuousOn (fun y (j : Fin 3) ↦ star (u y j)) (Set.Icc a b) :=
    continuousOn_pi.mpr fun j ↦
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn
        ((continuous_apply j).comp_continuousOn hu_cont)
  have hsu_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      DifferentiableAt ℝ (fun y (j : Fin 3) ↦ star (u y j)) x := fun x hx ↦
    differentiableAt_pi.mpr fun j ↦
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (differentiableAt_vec3C_apply
        (hu_diff x hx) j)
  exact integral_box_sub_eq_zero_of_div hab (continuousOn_crossProduct_complex hsu_cont hv_cont)
    (fun x hx ↦ differentiableAt_crossProduct_complex (hsu_diff x hx) (hv_diff x hx))
    (fun x hx ↦ div3DC_crossProduct_conj_eq (hu_diff x hx) (hv_diff x hx))
    hlhs_int hrhs_int hbdy

end VectorCalculus

/-! ### Conductivity Media and Resistivity Tensor -/

section ConductivityMedia

/-- Symmetry predicate for a $3 \times 3$ conductivity tensor $\sigma^T = \sigma$. -/
def IsSymmetricConductivity (σ : Mat3R) : Prop := σ.IsSymm

theorem isSymmetricConductivity_def (σ : Mat3R) :
    IsSymmetricConductivity σ ↔ σ.IsSymm := Iff.rfl

@[simp, grind =]
theorem isSymmetricConductivity_iff {σ : Mat3R} :
    IsSymmetricConductivity σ ↔ σᵀ = σ := Iff.rfl

/-- Isotropic conductivity predicate: $\sigma = \sigma_0 I_3$ for a scalar
$\sigma_0 \in \mathbb{R}$. -/
def IsIsotropicConductivity (σ : Mat3R) : Prop := ∃ σ₀ : ℝ, σ = σ₀ • (1 : Mat3R)

theorem isIsotropicConductivity_def (σ : Mat3R) :
    IsIsotropicConductivity σ ↔ ∃ σ₀ : ℝ, σ = σ₀ • (1 : Mat3R) := Iff.rfl

/-- Entrywise characterization of an isotropic $3 \times 3$ conductivity tensor. -/
theorem isIsotropicConductivity_iff_entries {σ : Mat3R} :
    IsIsotropicConductivity σ ↔
      σ 0 0 = σ 1 1 ∧ σ 0 0 = σ 2 2 ∧ ∀ i j : Fin 3, i ≠ j → σ i j = 0 := by
  constructor
  · rintro ⟨σ₀, rfl⟩
    refine ⟨by simp, by simp, fun i j hij ↦ by simp [hij]⟩
  · rintro ⟨h01, h02, hoff⟩
    refine ⟨σ 0 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i
      · simp
      · simp [← h01]
      · simp [← h02]
    · simp [hij, hoff i j hij]

/-- Vertical transverse isotropic (VTI) conductivity predicate:
$\sigma = \mathrm{diag}(\sigma_h, \sigma_h, \sigma_v)$. -/
def IsVTIConductivity (σ : Mat3R) : Prop :=
  ∃ σh σv : ℝ, σ = Matrix.diagonal ![σh, σh, σv]

theorem isVTIConductivity_def (σ : Mat3R) :
    IsVTIConductivity σ ↔ ∃ σh σv : ℝ, σ = Matrix.diagonal ![σh, σh, σv] := Iff.rfl

/-- Entrywise characterization of a VTI $3 \times 3$ conductivity tensor. -/
theorem isVTIConductivity_iff_entries {σ : Mat3R} :
    IsVTIConductivity σ ↔
      σ 0 0 = σ 1 1 ∧ ∀ i j : Fin 3, i ≠ j → σ i j = 0 := by
  constructor
  · rintro ⟨σh, σv, rfl⟩
    refine ⟨by simp, fun i j hij ↦ by simp [hij]⟩
  · rintro ⟨h01, hoff⟩
    refine ⟨σ 0 0, σ 2 2, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [h01]
    · simp [hij, hoff i j hij]

/-- Every isotropic conductivity tensor is VTI. -/
theorem IsIsotropicConductivity.isVTIConductivity {σ : Mat3R}
    (h : IsIsotropicConductivity σ) : IsVTIConductivity σ := by
  rcases isIsotropicConductivity_iff_entries.mp h with ⟨h01, _, hoff⟩
  exact isVTIConductivity_iff_entries.mpr ⟨h01, hoff⟩

/-- Every VTI conductivity tensor is symmetric. -/
theorem IsVTIConductivity.isSymmetricConductivity {σ : Mat3R}
    (h : IsVTIConductivity σ) : IsSymmetricConductivity σ := by
  rcases h with ⟨σh, σv, rfl⟩
  simp [isSymmetricConductivity_iff, Matrix.diagonal_transpose]

/-- Resistivity tensor defined as the matrix inverse $\rho = \sigma^{-1}$. -/
noncomputable def resistivityTensor (σ : Mat3R) : Mat3R := σ⁻¹

theorem resistivityTensor_def (σ : Mat3R) : resistivityTensor σ = σ⁻¹ := rfl

/-- When $\sigma$ is invertible, `resistivityTensor σ` satisfies $\sigma^{-1} \sigma = I$. -/
theorem resistivityTensor_mul_self {σ : Mat3R} (hσ : IsUnit σ.det) :
    resistivityTensor σ * σ = 1 :=
  Matrix.nonsing_inv_mul σ hσ

/-- When $\sigma$ is invertible, `resistivityTensor σ` satisfies $\sigma \sigma^{-1} = I$. -/
theorem self_mul_resistivityTensor {σ : Mat3R} (hσ : IsUnit σ.det) :
    σ * resistivityTensor σ = 1 :=
  Matrix.mul_nonsing_inv σ hσ

/-- For a diagonal VTI medium $\sigma = \mathrm{diag}(\sigma_h, \sigma_h, \sigma_v)$ with nonzero
$\sigma_h, \sigma_v$, the resistivity tensor is $\mathrm{diag}(\sigma_h^{-1}, \sigma_h^{-1},
\sigma_v^{-1})$. -/
theorem vti_resistivityTensor {σh σv : ℝ} (hh : σh ≠ 0) (hv : σv ≠ 0) :
    resistivityTensor (Matrix.diagonal ![σh, σh, σv]) = Matrix.diagonal ![σh⁻¹, σh⁻¹, σv⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hh, hv]

/-- For a nonzero isotropic medium $\sigma = \sigma_0 I_3$, $\rho = \sigma_0^{-1} I_3$. -/
theorem isotropic_resistivityTensor {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    resistivityTensor (σ₀ • (1 : Mat3R)) = σ₀⁻¹ • (1 : Mat3R) := by
  have hv := vti_resistivityTensor hσ hσ
  have h1 : σ₀ • (1 : Mat3R) = Matrix.diagonal ![σ₀, σ₀, σ₀] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : σ₀⁻¹ • (1 : Mat3R) = Matrix.diagonal ![σ₀⁻¹, σ₀⁻¹, σ₀⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, h2, hv]

/-- Source erratum witness for line 87: on the symmetric positive-definite conductivity tensor
with diagonal entries `3` and off-diagonal entries `1` (every entry strictly positive, so no zero
reciprocal is involved), the entrywise reciprocal matrix is neither the matrix inverse $\sigma^{-1}$
nor a right/left matrix inverse. -/
theorem erratum_entrywise_resistivity_ne_inv :
    let σ : Mat3R := Matrix.of fun i j : Fin 3 ↦ if i = j then 3 else 1
    let ρ_entry : Mat3R := Matrix.of fun i j ↦ (σ i j)⁻¹
    IsSymmetricConductivity σ ∧ IsUnit σ.det ∧ (∀ i j : Fin 3, 0 < σ i j) ∧
      ρ_entry ≠ resistivityTensor σ ∧ ρ_entry * σ ≠ 1 := by
  intro σ ρ_entry
  have hsym : IsSymmetricConductivity σ := by
    rw [isSymmetricConductivity_iff]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet_val : σ.det = 20 := by
    simp [σ, Matrix.det_fin_three]; norm_num
  have hdet : IsUnit σ.det := hdet_val ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  have hpos : ∀ i j : Fin 3, 0 < σ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [σ]
  have hne_mul : ρ_entry * σ ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ρ_entry, σ, Matrix.of_apply,
      Matrix.one_apply_eq] at h00
    norm_num at h00
  have hne_inv : ρ_entry ≠ resistivityTensor σ := fun h ↦
    hne_mul (h ▸ resistivityTensor_mul_self hdet)
  exact ⟨hsym, hdet, hpos, hne_inv, hne_mul⟩

/-- Source erratum witness for line 499: for any VTI conductivity tensor
$\sigma = \mathrm{diag}(\sigma_h, \sigma_h, \sigma_v)$ with $\sigma_h \ne 0$, $\sigma_v \ne 0$, and
$\sigma_h \ne \sigma_v$, the horizontal resistivity component `(σ⁻¹) 0 0` equals $\sigma_h^{-1}$
(not $\sigma_v^{-1}$) and the vertical resistivity component `(σ⁻¹) 2 2` equals $\sigma_v^{-1}$
(not $\sigma_h^{-1}$). -/
theorem erratum_vti_resistivity_subscript_swap {σh σv : ℝ} (hh : σh ≠ 0) (hv : σv ≠ 0)
    (hne : σh ≠ σv) :
    let σ := Matrix.diagonal ![σh, σh, σv]
    resistivityTensor σ 0 0 = σh⁻¹ ∧ resistivityTensor σ 2 2 = σv⁻¹ ∧
      resistivityTensor σ 0 0 ≠ σv⁻¹ ∧ resistivityTensor σ 2 2 ≠ σh⁻¹ := by
  intro σ
  have hinv := vti_resistivityTensor hh hv
  have h00 : resistivityTensor σ 0 0 = σh⁻¹ := by rw [hinv]; simp
  have h22 : resistivityTensor σ 2 2 = σv⁻¹ := by rw [hinv]; simp
  refine ⟨h00, h22, ?_, ?_⟩
  · rw [h00]; exact inv_inj.ne.mpr hne
  · rw [h22]; exact inv_inj.ne.mpr hne.symm

end ConductivityMedia

/-! ### Diffusive Maxwell Equations and Mittet Fictitious-Wave Equivalence -/

section FrequencyEquivalence

/-- Frequency-domain diffusive Maxwell equations (`\label{eq:freq}`):
$\nabla \times E - i \omega \mu H = M$ and $\nabla \times H - \sigma E = J$ on $X$. -/
def SatisfiesDiffusiveMaxwell (X : Set Vec3R) (σ μ : Vec3R → Mat3R)
    (J M : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ X,
    curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) = M x ∧
    curl3DC H x - (realToComplexMat (σ x) *ᵥ E x) = J x

theorem satisfiesDiffusiveMaxwell_def (X : Set Vec3R) (σ μ : Vec3R → Mat3R)
    (J M : Vec3R → Vec3C) (ω : ℝ) (E H : Vec3R → Vec3C) :
    SatisfiesDiffusiveMaxwell X σ μ J M ω E H ↔
      ∀ x ∈ X,
        curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) = M x ∧
        curl3DC H x - (realToComplexMat (σ x) *ᵥ E x) = J x := Iff.rfl

@[simp, grind =]
theorem satisfiesDiffusiveMaxwell_iff {X : Set Vec3R} {σ μ : Vec3R → Mat3R}
    {J M : Vec3R → Vec3C} {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesDiffusiveMaxwell X σ μ J M ω E H ↔
      ∀ x ∈ X,
        curl3DC E x - (Complex.I * (ω : ℂ)) • (realToComplexMat (μ x) *ᵥ H x) = M x ∧
        curl3DC H x - (realToComplexMat (σ x) *ᵥ E x) = J x := Iff.rfl

/-- Bridge to `Electromagnetism.SatisfiesMaxwellEquations` with zero displacement permittivity
($\varepsilon = 0$), zero magnetic source ($M = 0$), and nonzero frequency $\omega \ne 0$. -/
theorem satisfiesDiffusiveMaxwell_iff_satisfiesMaxwellEquations (X : Set Vec3R)
    (σ μ : Vec3R → Mat3R) (J : Vec3R → Vec3C) {ω : ℝ} (hω : ω ≠ 0) (E H : Vec3R → Vec3C) :
    SatisfiesDiffusiveMaxwell X σ μ J 0 ω E H ↔
      SatisfiesMaxwellEquations X (fun _ ↦ 0) μ σ J ω E H := by
  simp only [satisfiesDiffusiveMaxwell_iff, satisfiesMaxwellEquations_iff, Pi.zero_apply,
    sub_eq_zero]
  refine forall₂_congr fun x _ ↦ and_congr Iff.rfl ?_
  have hrel : (-Complex.I * (ω : ℂ)) • (relPermittivity (fun _ ↦ 0) σ ω x *ᵥ E x) =
      realToComplexMat (σ x) *ᵥ E x := by
    rw [← Matrix.smul_mulVec, neg_I_mul_omega_smul_relPermittivity _ σ hω x,
      realToComplexMat_zero, smul_zero, zero_add]
  rw [hrel, sub_eq_iff_eq_add, add_comm]

/-- Fictitious dielectric permittivity $\varepsilon(x) = \frac{1}{2\omega_0} \sigma(x)$. -/
noncomputable def fictitiousPermittivity (ω₀ : ℝ) (σ : Vec3R → Mat3R) (x : Vec3R) : Mat3R :=
  (2 * ω₀)⁻¹ • σ x

theorem fictitiousPermittivity_def (ω₀ : ℝ) (σ : Vec3R → Mat3R) (x : Vec3R) :
    fictitiousPermittivity ω₀ σ x = (2 * ω₀)⁻¹ • σ x := rfl

/-- Reconstruction $\sigma(x) = 2\omega_0 \varepsilon(x)$ when $\omega_0 \ne 0$. -/
theorem two_omega₀_smul_fictitiousPermittivity {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (σ : Vec3R → Mat3R) (x : Vec3R) :
    (2 * ω₀) • fictitiousPermittivity ω₀ σ x = σ x := by
  rw [fictitiousPermittivity_def, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hω₀),
    one_smul]

/-- Complex fictitious frequency $\omega' = (1 + i)\sqrt{\omega \omega_0}$. -/
noncomputable def fictitiousFrequency (ω ω₀ : ℝ) : ℂ :=
  (1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ)

theorem fictitiousFrequency_def (ω ω₀ : ℝ) :
    fictitiousFrequency ω ω₀ = (1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ) := rfl

/-- Mittet magnetic and electric-source scaling factor $\sqrt{-i\omega / (2\omega_0)}$. -/
noncomputable def mittetMagneticScale (ω ω₀ : ℝ) : ℂ :=
  Complex.sqrt (-Complex.I * (ω : ℂ) / (2 * (ω₀ : ℂ)))

theorem mittetMagneticScale_def (ω ω₀ : ℝ) :
    mittetMagneticScale ω ω₀ = Complex.sqrt (-Complex.I * (ω : ℂ) / (2 * (ω₀ : ℂ))) := rfl

/-- Closed-form evaluation $\sqrt{-i\omega / (2\omega_0)} = \frac{1 - i}{2}\sqrt{\omega / \omega_0}$
for $\omega, \omega_0 > 0$. -/
theorem mittetMagneticScale_eq {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    mittetMagneticScale ω ω₀ = ((1 - Complex.I) / 2) * (Real.sqrt (ω / ω₀) : ℂ) := by
  let a : ℂ := -Complex.I * (ω : ℂ) / (2 * (ω₀ : ℂ))
  have ha_eq : a = (-(ω / (2 * ω₀)) : ℝ) * Complex.I := by
    simp only [a]
    push_cast
    ring
  have ha_re : a.re = 0 := by rw [ha_eq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have ha_im : a.im = -(ω / (2 * ω₀)) := by rw [ha_eq, Complex.mul_I_im, Complex.ofReal_re]
  have ha_im_neg : ¬ (0 ≤ a.im) := by
    rw [ha_im]; linarith [div_pos hω (mul_pos two_pos hω₀)]
  have ha_norm : ‖a‖ = ω / (2 * ω₀) := by
    have hpos : 0 < ω / (2 * ω₀) := div_pos hω (mul_pos two_pos hω₀)
    rw [ha_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hpos]
  rw [mittetMagneticScale_def, Complex.sqrt_eq_real_add_ite]
  change Real.sqrt ((‖a‖ + a.re) / 2) +
      (if 0 ≤ a.im then 1 else -1) * Real.sqrt ((‖a‖ - a.re) / 2) * Complex.I = _
  rw [ha_re, ha_norm]
  simp only [ha_im_neg, ↓reduceIte]
  have hdiv : ω / (2 * ω₀) / 2 = ω / ω₀ * (1 / 4) := by ring
  have hrt : Real.sqrt (ω / ω₀ * (1 / 4)) = Real.sqrt (ω / ω₀) / 2 := by
    rw [Real.sqrt_mul (div_pos hω hω₀).le, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [add_zero, sub_zero, hdiv, hrt]
  push_cast
  ring

/-- Non-vanishing of `mittetMagneticScale ω ω₀` for $\omega, \omega_0 > 0$. -/
theorem mittetMagneticScale_ne_zero {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    mittetMagneticScale ω ω₀ ≠ 0 := by
  rw [mittetMagneticScale_eq hω hω₀]
  refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hω hω₀)).ne')
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- Squaring relation $\bigl(\sqrt{-i\omega / (2\omega_0)}\bigr)^2 = -i\omega / (2\omega_0)$. -/
theorem mittetMagneticScale_sq {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    (mittetMagneticScale ω ω₀) ^ 2 = -Complex.I * (ω : ℂ) / (2 * (ω₀ : ℂ)) := by
  rw [mittetMagneticScale_eq hω hω₀, mul_pow]
  have hrt : ((Real.sqrt (ω / ω₀) : ℂ)) ^ 2 = (ω / ω₀ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (div_pos hω hω₀).le
  have hc : ((1 - Complex.I) / 2) ^ 2 = -Complex.I / 2 := by
    calc ((1 - Complex.I) / 2) ^ 2 = (1 - 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
      _ = -Complex.I / 2 := by rw [Complex.I_sq]; ring
  rw [hc, hrt]
  have hω₀C : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
  field_simp [hω₀C]

/-- Exact frequency product identity:
$i \omega' \sqrt{-i\omega / (2\omega_0)} = i \omega$. -/
theorem I_mul_fictitiousFrequency_mul_mittetMagneticScale {ω ω₀ : ℝ} (hω : 0 < ω)
    (hω₀ : 0 < ω₀) :
    Complex.I * fictitiousFrequency ω ω₀ * mittetMagneticScale ω ω₀ = Complex.I * (ω : ℂ) := by
  rw [fictitiousFrequency_def, mittetMagneticScale_eq hω hω₀]
  have hsqrt : Real.sqrt (ω * ω₀) * Real.sqrt (ω / ω₀) = ω := by
    rw [← Real.sqrt_mul (mul_pos hω hω₀).le]
    have hsimp : ω * ω₀ * (ω / ω₀) = ω ^ 2 := by field_simp [hω₀.ne']
    rw [hsimp, Real.sqrt_sq hω.le]
  calc Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ)) *
        ((1 - Complex.I) / 2 * (Real.sqrt (ω / ω₀) : ℂ))
      = (Complex.I * (1 + Complex.I) * (1 - Complex.I) / 2) *
          ((Real.sqrt (ω * ω₀) * Real.sqrt (ω / ω₀) : ℝ) : ℂ) := by push_cast; ring
    _ = Complex.I * (ω : ℂ) := by
        rw [hsqrt]
        have h1 : (1 + Complex.I) * (1 - Complex.I) = 2 := by
          calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
            _ = 2 := by rw [Complex.I_sq]; norm_num
        rw [mul_assoc Complex.I (1 + Complex.I), h1]
        ring

/-- Exact permittivity scaling identity:
$i \omega' / (2\omega_0) = -\sqrt{-i\omega / (2\omega_0)}$. -/
theorem I_mul_fictitiousFrequency_div_two_omega₀ {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    Complex.I * fictitiousFrequency ω ω₀ / (2 * (ω₀ : ℂ)) = -(mittetMagneticScale ω ω₀) := by
  rw [fictitiousFrequency_def, mittetMagneticScale_eq hω hω₀]
  have hsqrt : Real.sqrt (ω * ω₀) / ω₀ = Real.sqrt (ω / ω₀) := by
    rw [show ω * ω₀ = (ω / ω₀) * ω₀ ^ 2 by field_simp [hω₀.ne'],
      Real.sqrt_mul (div_pos hω hω₀).le, Real.sqrt_sq hω₀.le, mul_div_cancel_right₀ _ hω₀.ne']
  calc Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ)) / (2 * (ω₀ : ℂ))
      = ((Complex.I + Complex.I ^ 2) / 2) * ((Real.sqrt (ω * ω₀) / ω₀ : ℝ) : ℂ) := by
          push_cast; ring
    _ = -((1 - Complex.I) / 2 * (Real.sqrt (ω / ω₀) : ℂ)) := by
          rw [hsqrt, Complex.I_sq]; ring

/-- Real-imaginary split $i \omega' = -\sqrt{\omega \omega_0} + i \sqrt{\omega \omega_0}$. -/
theorem I_mul_fictitiousFrequency_eq (ω ω₀ : ℝ) :
    Complex.I * fictitiousFrequency ω ω₀ =
      (-(Real.sqrt (ω * ω₀) : ℝ) : ℂ) + (Real.sqrt (ω * ω₀) : ℂ) * Complex.I := by
  rw [fictitiousFrequency_def]
  calc Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ))
      = (Complex.I + Complex.I ^ 2) * (Real.sqrt (ω * ω₀) : ℂ) := by ring
    _ = (-(Real.sqrt (ω * ω₀) : ℝ) : ℂ) + (Real.sqrt (ω * ω₀) : ℂ) * Complex.I := by
          rw [Complex.I_sq]; ring

/-- Root representation of $-i\omega'$ appearing in `\label{eq:adj2}`:
$-i \omega' = \sqrt{-i \cdot 2 \omega \omega_0}$ for $\omega, \omega_0 > 0$. -/
theorem neg_I_mul_fictitiousFrequency_eq_sqrt {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    -Complex.I * fictitiousFrequency ω ω₀ =
      Complex.sqrt (-Complex.I * 2 * (ω : ℂ) * (ω₀ : ℂ)) := by
  let a : ℂ := -Complex.I * 2 * (ω : ℂ) * (ω₀ : ℂ)
  have ha_re : a.re = 0 := by simp [a]
  have ha_im : a.im = -(2 * ω * ω₀) := by simp [a]
  have ha_im_neg : ¬ (0 ≤ a.im) := by
    rw [ha_im]; linarith [mul_pos (mul_pos two_pos hω) hω₀]
  have ha_norm : ‖a‖ = 2 * ω * ω₀ := by
    have hpos : 0 < 2 * ω * ω₀ := mul_pos (mul_pos two_pos hω) hω₀
    have ha_eq : a = (-(2 * ω * ω₀) : ℝ) * Complex.I := by
      simp only [a, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [ha_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hpos]
  rw [Complex.sqrt_eq_real_add_ite]
  change _ = Real.sqrt ((‖a‖ + a.re) / 2) +
      (if 0 ≤ a.im then 1 else -1) * Real.sqrt ((‖a‖ - a.re) / 2) * Complex.I
  rw [ha_re, ha_norm, add_zero, sub_zero,
    show (2 * ω * ω₀) / 2 = ω * ω₀ by ring, fictitiousFrequency_def]
  simp only [ha_im_neg, ↓reduceIte]
  calc -Complex.I * ((1 + Complex.I) * (Real.sqrt (ω * ω₀) : ℂ))
      = (-Complex.I - Complex.I ^ 2) * (Real.sqrt (ω * ω₀) : ℂ) := by ring
    _ = (Real.sqrt (ω * ω₀) : ℂ) + (-1 : ℂ) * (Real.sqrt (ω * ω₀) : ℂ) * Complex.I := by
          rw [Complex.I_sq]; ring

/-- Frequency-domain fictitious-wave Maxwell equations (`\label{eq:mittet}`):
$\nabla \times E' - i \omega' \mu H' = M'$ and $\nabla \times H' + i \omega' \varepsilon E' = J'$
on $X$. -/
def SatisfiesFictitiousWaveFreq (X : Set Vec3R) (ε μ : Vec3R → Mat3R)
    (J' M' : Vec3R → Vec3C) (ω ω₀ : ℝ) (E' H' : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ X,
    curl3DC E' x - (Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (μ x) *ᵥ H' x) = M' x ∧
    curl3DC H' x + (Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (ε x) *ᵥ E' x) = J' x

theorem satisfiesFictitiousWaveFreq_def (X : Set Vec3R) (ε μ : Vec3R → Mat3R)
    (J' M' : Vec3R → Vec3C) (ω ω₀ : ℝ) (E' H' : Vec3R → Vec3C) :
    SatisfiesFictitiousWaveFreq X ε μ J' M' ω ω₀ E' H' ↔
      ∀ x ∈ X,
        curl3DC E' x - (Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (μ x) *ᵥ H' x) = M' x ∧
        curl3DC H' x + (Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (ε x) *ᵥ E' x) = J' x := Iff.rfl

@[simp, grind =]
theorem satisfiesFictitiousWaveFreq_iff {X : Set Vec3R} {ε μ : Vec3R → Mat3R}
    {J' M' : Vec3R → Vec3C} {ω ω₀ : ℝ} {E' H' : Vec3R → Vec3C} :
    SatisfiesFictitiousWaveFreq X ε μ J' M' ω ω₀ E' H' ↔
      ∀ x ∈ X,
        curl3DC E' x - (Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (μ x) *ᵥ H' x) = M' x ∧
        curl3DC H' x + (Complex.I * fictitiousFrequency ω ω₀) •
            (realToComplexMat (ε x) *ᵥ E' x) = J' x := Iff.rfl

/-- Mittet correspondence equivalence between frequency-domain diffusive Maxwell equations
(`\label{eq:freq}`) and frequency-domain fictitious-wave Maxwell equations (`\label{eq:mittet}`)
for $\omega, \omega_0 > 0$, assuming spatial differentiability of $H$ (for scaling $\nabla \times
(c H) = c \nabla \times H$). -/
theorem satisfiesDiffusiveMaxwell_iff_satisfiesFictitiousWaveFreq (X : Set Vec3R)
    (σ μ : Vec3R → Mat3R) (J M : Vec3R → Vec3C) {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀)
    (E H : Vec3R → Vec3C) (hH : ∀ x ∈ X, DifferentiableAt ℝ H x) :
    SatisfiesDiffusiveMaxwell X σ μ J M ω E H ↔
      SatisfiesFictitiousWaveFreq X (fictitiousPermittivity ω₀ σ) μ
        (fun x ↦ mittetMagneticScale ω ω₀ • J x) M ω ω₀ E
        (fun x ↦ mittetMagneticScale ω ω₀ • H x) := by
  let c : ℂ := mittetMagneticScale ω ω₀
  have hc_ne : c ≠ 0 := mittetMagneticScale_ne_zero hω hω₀
  have hfreq_prod : Complex.I * fictitiousFrequency ω ω₀ * c = Complex.I * (ω : ℂ) :=
    I_mul_fictitiousFrequency_mul_mittetMagneticScale hω hω₀
  have hperm_scale : ∀ x : Vec3R,
      (Complex.I * fictitiousFrequency ω ω₀) •
          (realToComplexMat (fictitiousPermittivity ω₀ σ x) *ᵥ E x) =
        -(c • (realToComplexMat (σ x) *ᵥ E x)) := by
    intro x
    have hcoeff : Complex.I * fictitiousFrequency ω ω₀ * (((2 * ω₀)⁻¹ : ℝ) : ℂ) = -c := by
      rw [← I_mul_fictitiousFrequency_div_two_omega₀ hω hω₀, div_eq_mul_inv]
      push_cast; rfl
    rw [fictitiousPermittivity_def, realToComplexMat_smul, Matrix.smul_mulVec, smul_smul,
      hcoeff, neg_smul]
  refine forall₂_congr fun x hx ↦ and_congr ?_ ?_
  · rw [Matrix.mulVec_smul, smul_smul, hfreq_prod]
  · rw [curl3DC_smul c (hH x hx), hperm_scale x, ← sub_eq_add_neg, ← smul_sub,
      smul_right_inj hc_ne]

end FrequencyEquivalence

/-! ### Time-Domain Fictitious Wave Equations, Continuous DTFT, and Discrete DTFT -/

section TimeDomainAndDTFT

/-- Time-domain fictitious-wave Maxwell equations (`\label{eq:fictitiouswave}`):
$\nabla \times E'(x, t') + \mu(x) \partial_{t'} H'(x, t') = M'(x, t')$ and
$\nabla \times H'(x, t') - \varepsilon(x) \partial_{t'} E'(x, t') = J'(x, t')$. -/
def SatisfiesFictitiousWaveTime (X : Set Vec3R) (T : Set ℝ) (ε μ : Vec3R → Mat3R)
    (J' M' : Vec3R → ℝ → Vec3C) (E' H' : Vec3R → ℝ → Vec3C) : Prop :=
  ∀ x ∈ X, ∀ t ∈ T,
    curl3DC (fun y ↦ E' y t) x + realToComplexMat (μ x) *ᵥ deriv (fun s ↦ H' x s) t = M' x t ∧
    curl3DC (fun y ↦ H' y t) x - realToComplexMat (ε x) *ᵥ deriv (fun s ↦ E' x s) t = J' x t

theorem satisfiesFictitiousWaveTime_def (X : Set Vec3R) (T : Set ℝ) (ε μ : Vec3R → Mat3R)
    (J' M' : Vec3R → ℝ → Vec3C) (E' H' : Vec3R → ℝ → Vec3C) :
    SatisfiesFictitiousWaveTime X T ε μ J' M' E' H' ↔
      ∀ x ∈ X, ∀ t ∈ T,
        curl3DC (fun y ↦ E' y t) x + realToComplexMat (μ x) *ᵥ deriv (fun s ↦ H' x s) t =
          M' x t ∧
        curl3DC (fun y ↦ H' y t) x - realToComplexMat (ε x) *ᵥ deriv (fun s ↦ E' x s) t =
          J' x t := Iff.rfl

@[simp, grind =]
theorem satisfiesFictitiousWaveTime_iff {X : Set Vec3R} {T : Set ℝ} {ε μ : Vec3R → Mat3R}
    {J' M' : Vec3R → ℝ → Vec3C} {E' H' : Vec3R → ℝ → Vec3C} :
    SatisfiesFictitiousWaveTime X T ε μ J' M' E' H' ↔
      ∀ x ∈ X, ∀ t ∈ T,
        curl3DC (fun y ↦ E' y t) x + realToComplexMat (μ x) *ᵥ deriv (fun s ↦ H' x s) t =
          M' x t ∧
        curl3DC (fun y ↦ H' y t) x - realToComplexMat (ε x) *ᵥ deriv (fun s ↦ E' x s) t =
          J' x t := Iff.rfl

/-- Continuous fictitious-wave DTFT integral (`\label{eq:dtft}`):
$\widehat{u}(\omega) = \int_0^{T_{\max}} e^{i \omega' t'} u(t') \, \mathrm{d}t'$. -/
noncomputable def fictitiousWaveDTFT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (T_max ω₀ ω : ℝ) (u : ℝ → E) : E :=
  ∫ t in (0 : ℝ)..T_max, Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • u t

theorem fictitiousWaveDTFT_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (T_max ω₀ ω : ℝ) (u : ℝ → E) :
    fictitiousWaveDTFT T_max ω₀ ω u =
      ∫ t in (0 : ℝ)..T_max,
        Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • u t := rfl

/-- Exact kernel factorization from `\label{eq:dtft}`:
$e^{i\omega' t'} = e^{-\sqrt{\omega \omega_0} t'} e^{i \sqrt{\omega \omega_0} t'}$. -/
theorem fictitiousWaveDTFT_kernel_factorization (ω ω₀ t : ℝ) :
    Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) =
      (Real.exp (-Real.sqrt (ω * ω₀) * t) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (ω * ω₀) : ℂ) * (t : ℂ)) := by
  rw [I_mul_fictitiousFrequency_eq, add_mul, Complex.exp_add, Complex.ofReal_exp]
  congr 1
  · push_cast; ring_nf
  · ring_nf

/-- Exponential attenuation norm of the fictitious-wave kernel:
$\|e^{i \omega' t} v\| = e^{-\sqrt{\omega \omega_0} t} \|v\|$. -/
theorem norm_exp_fictitiousFrequency_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω ω₀ t : ℝ) (v : E) :
    ‖Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • v‖ =
      Real.exp (-Real.sqrt (ω * ω₀) * t) * ‖v‖ := by
  rw [fictitiousWaveDTFT_kernel_factorization, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have him : ‖Complex.exp (Complex.I * (Real.sqrt (ω * ω₀) : ℂ) * (t : ℂ))‖ = 1 := by
    have hmul : Complex.I * (Real.sqrt (ω * ω₀) : ℂ) * (t : ℂ) =
        ((Real.sqrt (ω * ω₀) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [him, mul_one]

/-- Steady-state exponential decay as $t \to \infty$ when $\omega, \omega_0 > 0$:
$e^{i \omega' t} v \to 0$. -/
theorem tendsto_exp_fictitiousFrequency_mul_atTop {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ω ω₀ : ℝ} (hω : 0 < ω) (hω₀ : 0 < ω₀) (v : E) :
    Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • v)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_exp_fictitiousFrequency_mul]
  have hneg : -Real.sqrt (ω * ω₀) < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (mul_pos hω hω₀))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-Real.sqrt (ω * ω₀) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
  simpa using hexp.mul_const ‖v‖

private lemma intervalIntegral_fictitious_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] {T_max ω₀ ω : ℝ} {u v : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T_max) (hv : IntervalIntegrable v volume 0 T_max) :
    fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u t + v t) =
      fictitiousWaveDTFT T_max ω₀ ω u + fictitiousWaveDTFT T_max ω₀ ω v := by
  have hw_cont : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  simp only [fictitiousWaveDTFT_def, smul_add]
  exact intervalIntegral.integral_add (hu.continuousOn_smul hw_cont.continuousOn)
    (hv.continuousOn_smul hw_cont.continuousOn)

private lemma intervalIntegral_fictitious_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] {T_max ω₀ ω : ℝ} {u v : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T_max) (hv : IntervalIntegrable v volume 0 T_max) :
    fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u t - v t) =
      fictitiousWaveDTFT T_max ω₀ ω u - fictitiousWaveDTFT T_max ω₀ ω v := by
  have hw_cont : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  simp only [fictitiousWaveDTFT_def, smul_sub]
  exact intervalIntegral.integral_sub (hu.continuousOn_smul hw_cont.continuousOn)
    (hv.continuousOn_smul hw_cont.continuousOn)

private lemma fictitiousWaveDTFT_vec3C_apply {T_max ω₀ ω : ℝ} {u : ℝ → Vec3C}
    (hu : ContinuousOn u (Set.uIcc 0 T_max)) (j : Fin 3) :
    fictitiousWaveDTFT T_max ω₀ ω u j =
      fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u t j) := by
  have hw_cont : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint : IntervalIntegrable
      (fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • u t)
      volume 0 T_max :=
    (hu.intervalIntegrable).continuousOn_smul hw_cont.continuousOn
  let projL : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  have hcomm := projL.intervalIntegral_comp_comm hint
  simpa [fictitiousWaveDTFT_def, projL] using hcomm.symm

private lemma fictitiousWaveDTFT_mulVec {T_max ω₀ ω : ℝ} (A : Mat3C) {u : ℝ → Vec3C}
    (hu : ContinuousOn u (Set.uIcc 0 T_max)) :
    fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ A *ᵥ u t) =
      A *ᵥ fictitiousWaveDTFT T_max ω₀ ω u := by
  have hw_cont : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint : IntervalIntegrable
      (fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ)) • u t)
      volume 0 T_max :=
    (hu.intervalIntegrable).continuousOn_smul hw_cont.continuousOn
  let mulL : Vec3C →L[ℝ] Vec3C :=
    (Matrix.mulVecLin A).toContinuousLinearMap.restrictScalars ℝ
  have hcomm := mulL.intervalIntegral_comp_comm hint
  simpa [fictitiousWaveDTFT_def, mulL, Matrix.mulVec_smul] using hcomm

private lemma partialDerivC_fictitiousWaveDTFT_scalar {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max)
    {f : Vec3R → ℝ → ℂ} {x : Vec3R} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn (fun p : Vec3R × ℝ ↦ f p.1 p.2)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hdiff : ∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ f y t) (Metric.ball x r))
    (hdcont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max)) (i : Fin 3) :
    partialDerivC i (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (f y)) x =
      fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ partialDerivC i (fun y ↦ f y t) x) := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (t : ℂ))
  have hw_cont : Continuous w :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  let F : Vec3R → ℝ → ℂ := fun y t ↦ w t * f y t
  let k : Set ℝ := Set.Icc 0 T_max
  have hF_cont : ContinuousOn F.uncurry (Metric.ball x r ×ˢ k) :=
    (hw_cont.comp continuous_snd).continuousOn.mul hcont
  have hF_diff : ∀ t ∈ k, DifferentiableOn ℝ (fun y ↦ F y t) (Metric.ball x r) := by
    intro t ht y hy
    exact ((hdiff t ht y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
      |>.const_mul (w t)).differentiableWithinAt
  have hF'_eq : ∀ p ∈ Metric.ball x r ×ˢ k,
      fderiv ℝ (fun y ↦ F y p.2) p.1 = w p.2 • fderiv ℝ (fun y ↦ f y p.2) p.1 := by
    intro p hp
    have hd_at : DifferentiableAt ℝ (fun y ↦ f y p.2) p.1 :=
      (hdiff p.2 hp.2 p.1 hp.1).differentiableAt (Metric.isOpen_ball.mem_nhds hp.1)
    exact (hd_at.hasFDerivAt.const_smul (w p.2)).fderiv
  have hF'_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (Metric.ball x r ×ˢ k) :=
    ContinuousOn.congr ((hw_cont.comp continuous_snd).continuousOn.smul hdcont)
      (fun p hp ↦ hF'_eq p hp)
  have hfderiv_int := hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := (volume : Measure ℝ)) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    isCompact_Icc measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    Subset.rfl hF_cont hF_diff hF'_cont
  have heq_int : (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (f y)) =
      fun y ↦ ∫ t in k, F y t := by
    ext y
    rw [fictitiousWaveDTFT_def, intervalIntegral.integral_of_le hT,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    rfl
  rw [partialDerivC_def, heq_int, hfderiv_int.fderiv]
  have hint_deriv : IntegrableOn (fun t ↦ fderiv ℝ (fun y ↦ F y t) x) k :=
    ContinuousOn.integrableOn_Icc <|
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Metric.mem_ball_self hr, ht⟩)
  rw [ContinuousLinearMap.integral_apply hint_deriv (stdBasisR i), fictitiousWaveDTFT_def,
    intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hf_at := hF'_eq (x, t) ⟨Metric.mem_ball_self hr, ht⟩
  simp only [hf_at, smul_apply, smul_eq_mul, partialDerivC_def]
  rfl

private lemma continuousOn_partialDerivC_time {T_max : ℝ} {u : Vec3R → ℝ → Vec3C}
    {x : Vec3R} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ u y t) (Metric.ball x r))
    (hdcont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max)) (i k : Fin 3) :
    ContinuousOn (fun t ↦ partialDerivC i (fun y ↦ u y t k) x) (Set.Icc 0 T_max) := by
  let evL : (Vec3R →L[ℝ] Vec3C) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp
      (ContinuousLinearMap.apply ℝ Vec3C (stdBasisR i))
  refine ContinuousOn.congr (evL.continuous.comp_continuousOn
    (hdcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Metric.mem_ball_self hr, ht⟩)) fun t ht ↦ ?_
  have hd_at := (hdiff t ht x (Metric.mem_ball_self hr)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hproj :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).hasFDerivAt.comp
      x hd_at.hasFDerivAt).fderiv
  have hfun : (fun y ↦ u y t k) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k) ∘ fun y ↦ u y t := rfl
  rw [partialDerivC_def, hfun, hproj]
  rfl

private lemma continuousOn_curl3DC_time {T_max : ℝ} {u : Vec3R → ℝ → Vec3C}
    {x : Vec3R} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ u y t) (Metric.ball x r))
    (hdcont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max)) :
    ContinuousOn (fun t ↦ curl3DC (fun y ↦ u y t) x) (Set.Icc 0 T_max) := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  have hpd := continuousOn_partialDerivC_time hr hdiff hdcont
  fin_cases j <;> exact (hpd _ _).sub (hpd _ _)

/-- Commutation of `curl3DC` with the continuous fictitious-wave DTFT integral on $[0, T_{\max}]$
for $T_{\max} \ge 0$, via dominated differentiation under the integral. -/
theorem curl3DC_fictitiousWaveDTFT {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max) {u : Vec3R → ℝ → Vec3C}
    {x : Vec3R} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hdiff : ∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ u y t) (Metric.ball x r))
    (hdcont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1)
      (Metric.ball x r ×ˢ Set.Icc 0 T_max)) :
    curl3DC (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (u y)) x =
      fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ curl3DC (fun y ↦ u y t) x) := by
  have hcomp : ∀ j : Fin 3,
      partialDerivC (0 : Fin 3) (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (u y) j) x =
        fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ partialDerivC 0 (fun y ↦ u y t j) x) ∧
      partialDerivC (1 : Fin 3) (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (u y) j) x =
        fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ partialDerivC 1 (fun y ↦ u y t j) x) ∧
      partialDerivC (2 : Fin 3) (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (u y) j) x =
        fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ partialDerivC 2 (fun y ↦ u y t j) x) := by
    intro j
    have hu_eq : ∀ y ∈ Metric.ball x r,
        fictitiousWaveDTFT T_max ω₀ ω (u y) j =
          fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u y t j) := fun y hy ↦ by
      refine fictitiousWaveDTFT_vec3C_apply ?_ j
      rw [Set.uIcc_of_le hT]
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hy, ht⟩
    have hp_cont : ContinuousOn (fun p : Vec3R × ℝ ↦ u p.1 p.2 j)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max) :=
      (continuous_apply j).comp_continuousOn hcont
    have hp_diff : ∀ t ∈ Set.Icc 0 T_max,
        DifferentiableOn ℝ (fun y ↦ u y t j) (Metric.ball x r) := fun t ht y hy ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt
        |>.comp_differentiableWithinAt y (hdiff t ht y hy)
    have hp_dcont : ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2 j) p.1)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max) := by
      let prL : (Vec3R →L[ℝ] Vec3C) →L[ℝ] (Vec3R →L[ℝ] ℂ) :=
        ContinuousLinearMap.compL ℝ Vec3R Vec3C ℂ
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j)
      refine ContinuousOn.congr (prL.continuous.comp_continuousOn hdcont) fun p hp ↦ ?_
      have hd_at := (hdiff p.2 hp.2 p.1 hp.1).differentiableAt
        (Metric.isOpen_ball.mem_nhds hp.1)
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp
        p.1 hd_at.hasFDerivAt).fderiv
      have hfun : (fun y ↦ u y p.2 j) =
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j) ∘ fun y ↦ u y p.2 :=
        rfl
      rw [hfun, hfd]
      rfl
    have hcongr : (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (u y) j) =ᶠ[nhds x]
        (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u y t j)) :=
      Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hu_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [partialDerivC_congr_nhds hcongr 0]
      exact partialDerivC_fictitiousWaveDTFT_scalar hT hr hp_cont hp_diff hp_dcont 0
    · rw [partialDerivC_congr_nhds hcongr 1]
      exact partialDerivC_fictitiousWaveDTFT_scalar hT hr hp_cont hp_diff hp_dcont 1
    · rw [partialDerivC_congr_nhds hcongr 2]
      exact partialDerivC_fictitiousWaveDTFT_scalar hT hr hp_cont hp_diff hp_dcont 2
  have hd_part : ∀ (i j : Fin 3),
      IntervalIntegrable (fun t ↦ partialDerivC i (fun y ↦ u y t j) x) volume 0 T_max :=
    fun i j ↦ (Set.uIcc_of_le hT ▸
      continuousOn_partialDerivC_time hr hdiff hdcont i j).intervalIntegrable
  have hcurl_cont : ContinuousOn (fun t ↦ curl3DC (fun y ↦ u y t) x) (Set.uIcc 0 T_max) := by
    rw [Set.uIcc_of_le hT]
    exact continuousOn_curl3DC_time hr hdiff hdcont
  ext j
  rw [fictitiousWaveDTFT_vec3C_apply hcurl_cont j]
  fin_cases j
  · change curl3DC _ x 0 = fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ curl3DC (fun y ↦ u y t) x 0)
    simp only [curl3DC_apply_zero]
    rw [hcomp 2 |>.2.1, hcomp 1 |>.2.2]
    exact (intervalIntegral_fictitious_sub (hd_part 1 2) (hd_part 2 1)).symm
  · change curl3DC _ x 1 = fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ curl3DC (fun y ↦ u y t) x 1)
    simp only [curl3DC_apply_one]
    rw [hcomp 0 |>.2.2, hcomp 2 |>.1]
    exact (intervalIntegral_fictitious_sub (hd_part 2 0) (hd_part 0 2)).symm
  · change curl3DC _ x 2 = fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ curl3DC (fun y ↦ u y t) x 2)
    simp only [curl3DC_apply_two]
    rw [hcomp 1 |>.1, hcomp 0 |>.2.1]
    exact (intervalIntegral_fictitious_sub (hd_part 0 1) (hd_part 1 0)).symm

/-- Integration by parts for the continuous fictitious-wave DTFT: for any `Vec3C`-valued time
signal $u$ differentiable on $[0, T_{\max}]$ with continuous time derivative on $[0, T_{\max}]$,
$$\widehat{\partial_t u}(\omega) = e^{i \omega' T_{\max}} u(T_{\max}) - u(0)
  - i \omega' \widehat{u}(\omega).$$ -/
theorem fictitiousWaveDTFT_deriv {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max) {u : ℝ → Vec3C}
    (hu_diff : ∀ t ∈ Set.Icc 0 T_max, DifferentiableAt ℝ u t)
    (hu'_cont : ContinuousOn (deriv u) (Set.Icc 0 T_max)) :
    fictitiousWaveDTFT T_max ω₀ ω (deriv u) =
      (Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (T_max : ℂ)) • u T_max - u 0) -
        (Complex.I * fictitiousFrequency ω ω₀) • fictitiousWaveDTFT T_max ω₀ ω u := by
  let c : ℂ := Complex.I * fictitiousFrequency ω ω₀
  let w : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ))
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (c * w t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa [w, mul_comm] using hlin.cexp
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hw'_cont : Continuous (fun t ↦ c * w t) := continuous_const.mul hw_cont
  have hu_cont : ContinuousOn u (Set.Icc 0 T_max) :=
    fun t ht ↦ (hu_diff t ht).continuousAt.continuousWithinAt
  have hcomp_deriv : ∀ (j : Fin 3) (t : ℝ), t ∈ Set.Icc 0 T_max →
      HasDerivAt (fun s ↦ u s j) (deriv u t j) t := fun j t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt
      t (hu_diff t ht).hasDerivAt
  have hdtft_deriv_apply : ∀ j : Fin 3,
      fictitiousWaveDTFT T_max ω₀ ω (deriv u) j =
        fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ deriv u t j) := fun j ↦ by
    refine fictitiousWaveDTFT_vec3C_apply ?_ j
    rwa [Set.uIcc_of_le hT]
  have hdtft_u_apply : ∀ j : Fin 3,
      fictitiousWaveDTFT T_max ω₀ ω u j =
        fictitiousWaveDTFT T_max ω₀ ω (fun t ↦ u t j) := fun j ↦ by
    refine fictitiousWaveDTFT_vec3C_apply ?_ j
    rwa [Set.uIcc_of_le hT]
  ext j
  rw [hdtft_deriv_apply j, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, hdtft_u_apply j]
  simp only [fictitiousWaveDTFT_def, smul_eq_mul]
  change (∫ t in (0 : ℝ)..T_max, w t * deriv u t j) = _
  have hu_j_cont : ContinuousOn (fun t ↦ u t j) [[0, T_max]] := by
    rw [Set.uIcc_of_le hT]
    exact (continuous_apply j).comp_continuousOn hu_cont
  have hu'_j_int : IntervalIntegrable (fun t ↦ deriv u t j) volume 0 T_max := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    exact (continuous_apply j).comp_continuousOn hu'_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hw_cont.continuousOn hu_j_cont (fun t _ ↦ hw_deriv t)
    (fun t ht ↦ hcomp_deriv j t ⟨(min_eq_left hT ▸ ht.1.le), (max_eq_right hT ▸ ht.2.le)⟩)
    (hw'_cont.intervalIntegrable 0 T_max) hu'_j_int
  rw [hibp]
  have hw0 : w 0 = 1 := by simp [w]
  rw [hw0, one_mul]
  have hmul : ∫ t in (0 : ℝ)..T_max, (c * w t) * u t j =
      c * ∫ t in (0 : ℝ)..T_max, w t * u t j := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c (fun t ↦ w t * u t j)
  rw [hmul]

/-- Exact frequency-domain Maxwell equations satisfied by the continuous DTFT of any
time-domain fictitious-wave solution (`\label{eq:fictitiouswave}`), tracking the exact initial and
terminal boundary remainders at $t' = 0$ and $t' = T_{\max}$. -/
theorem fictitiousWaveDTFT_maxwell_boundary_identities {X : Set Vec3R}
    {ε μ : Vec3R → Mat3R} {J' M' E' H' : Vec3R → ℝ → Vec3C}
    {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max)
    (hpde : SatisfiesFictitiousWaveTime X (Set.Icc 0 T_max) ε μ J' M' E' H')
    (hE_space : ∀ x ∈ X, ∃ r > 0,
      ContinuousOn (fun p : Vec3R × ℝ ↦ E' p.1 p.2) (Metric.ball x r ×ˢ Set.Icc 0 T_max) ∧
      (∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ E' y t) (Metric.ball x r)) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ E' y p.2) p.1)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hH_space : ∀ x ∈ X, ∃ r > 0,
      ContinuousOn (fun p : Vec3R × ℝ ↦ H' p.1 p.2) (Metric.ball x r ×ˢ Set.Icc 0 T_max) ∧
      (∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ H' y t) (Metric.ball x r)) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ H' y p.2) p.1)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hE_time : ∀ x ∈ X, (∀ t ∈ Set.Icc 0 T_max, DifferentiableAt ℝ (E' x) t) ∧
      ContinuousOn (deriv (E' x)) (Set.Icc 0 T_max))
    (hH_time : ∀ x ∈ X, (∀ t ∈ Set.Icc 0 T_max, DifferentiableAt ℝ (H' x) t) ∧
      ContinuousOn (deriv (H' x)) (Set.Icc 0 T_max))
    (x : Vec3R) (hx : x ∈ X) :
    let Ehat : Vec3R → Vec3C := fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (E' y)
    let Hhat : Vec3R → Vec3C := fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (H' y)
    let wT : ℂ := Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (T_max : ℂ))
    curl3DC Ehat x - (Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (μ x) *ᵥ Hhat x) =
      fictitiousWaveDTFT T_max ω₀ ω (M' x) -
        realToComplexMat (μ x) *ᵥ (wT • H' x T_max - H' x 0) ∧
    curl3DC Hhat x + (Complex.I * fictitiousFrequency ω ω₀) •
        (realToComplexMat (ε x) *ᵥ Ehat x) =
      fictitiousWaveDTFT T_max ω₀ ω (J' x) +
        realToComplexMat (ε x) *ᵥ (wT • E' x T_max - E' x 0) := by
  intro Ehat Hhat wT
  rcases hE_space x hx with ⟨rE, hrE, hEc, hEd, hEdc⟩
  rcases hH_space x hx with ⟨rH, hrH, hHc, hHd, hHdc⟩
  have hE_curl := curl3DC_fictitiousWaveDTFT (ω₀ := ω₀) (ω := ω) hT hrE hEc hEd hEdc
  have hH_curl := curl3DC_fictitiousWaveDTFT (ω₀ := ω₀) (ω := ω) hT hrH hHc hHd hHdc
  have hE_t := fictitiousWaveDTFT_deriv (ω₀ := ω₀) (ω := ω) hT
    (hE_time x hx).1 (hE_time x hx).2
  have hH_t := fictitiousWaveDTFT_deriv (ω₀ := ω₀) (ω := ω) hT
    (hH_time x hx).1 (hH_time x hx).2
  have hpde_x : ∀ t ∈ Set.Icc 0 T_max,
      M' x t = curl3DC (fun y ↦ E' y t) x +
        realToComplexMat (μ x) *ᵥ deriv (H' x) t ∧
      J' x t = curl3DC (fun y ↦ H' y t) x -
        realToComplexMat (ε x) *ᵥ deriv (E' x) t := fun t ht ↦ by
    have h := hpde x hx t ht
    exact ⟨h.1.symm, h.2.symm⟩
  have hH'_int : IntervalIntegrable (fun t ↦ realToComplexMat (μ x) *ᵥ deriv (H' x) t)
      volume 0 T_max := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    exact (Matrix.mulVecLin
      (realToComplexMat (μ x))).toContinuousLinearMap.continuous.comp_continuousOn
      (hH_time x hx).2
  have hE'_int : IntervalIntegrable (fun t ↦ realToComplexMat (ε x) *ᵥ deriv (E' x) t)
      volume 0 T_max := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    exact (Matrix.mulVecLin
      (realToComplexMat (ε x))).toContinuousLinearMap.continuous.comp_continuousOn
      (hE_time x hx).2
  have hcurlE_int : IntervalIntegrable (fun t ↦ curl3DC (fun y ↦ E' y t) x) volume 0 T_max :=
    (Set.uIcc_of_le hT ▸ continuousOn_curl3DC_time hrE hEd hEdc).intervalIntegrable
  have hcurlH_int : IntervalIntegrable (fun t ↦ curl3DC (fun y ↦ H' y t) x) volume 0 T_max :=
    (Set.uIcc_of_le hT ▸ continuousOn_curl3DC_time hrH hHd hHdc).intervalIntegrable
  have hM_congr : fictitiousWaveDTFT T_max ω₀ ω (M' x) =
      fictitiousWaveDTFT T_max ω₀ ω
        (fun t ↦ curl3DC (fun y ↦ E' y t) x + realToComplexMat (μ x) *ᵥ deriv (H' x) t) := by
    simp only [fictitiousWaveDTFT_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [(hpde_x t ht).1]
  have hJ_congr : fictitiousWaveDTFT T_max ω₀ ω (J' x) =
      fictitiousWaveDTFT T_max ω₀ ω
        (fun t ↦ curl3DC (fun y ↦ H' y t) x - realToComplexMat (ε x) *ᵥ deriv (E' x) t) := by
    simp only [fictitiousWaveDTFT_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [(hpde_x t ht).2]
  have hH_deriv_mul : fictitiousWaveDTFT T_max ω₀ ω
      (fun t ↦ realToComplexMat (μ x) *ᵥ deriv (H' x) t) =
      realToComplexMat (μ x) *ᵥ fictitiousWaveDTFT T_max ω₀ ω (deriv (H' x)) := by
    refine fictitiousWaveDTFT_mulVec _ ?_
    rw [Set.uIcc_of_le hT]
    exact (hH_time x hx).2
  have hE_deriv_mul : fictitiousWaveDTFT T_max ω₀ ω
      (fun t ↦ realToComplexMat (ε x) *ᵥ deriv (E' x) t) =
      realToComplexMat (ε x) *ᵥ fictitiousWaveDTFT T_max ω₀ ω (deriv (E' x)) := by
    refine fictitiousWaveDTFT_mulVec _ ?_
    rw [Set.uIcc_of_le hT]
    exact (hE_time x hx).2
  rw [hM_congr, intervalIntegral_fictitious_add hcurlE_int hH'_int, hH_deriv_mul, hH_t]
  rw [hJ_congr, intervalIntegral_fictitious_sub hcurlH_int hE'_int, hE_deriv_mul, hE_t]
  rw [← hE_curl, ← hH_curl]
  change _ = _ ∧ _ = _
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul]
  exact ⟨by abel, by abel⟩

/-- Time-to-frequency equivalence (`\label{eq:fictitiouswave}` + `\label{eq:dtft}` →
`\label{eq:mittet}`): when the forward time-domain fields vanish at $t' = 0$ and reach steady state
$E'(\cdot, T_{\max}) = H'(\cdot, T_{\max}) = 0$, their continuous DTFTs satisfy
`SatisfiesFictitiousWaveFreq`. -/
theorem fictitiousWaveDTFT_satisfiesFictitiousWaveFreq_of_time {X : Set Vec3R}
    {ε μ : Vec3R → Mat3R} {J' M' E' H' : Vec3R → ℝ → Vec3C}
    {T_max ω₀ ω : ℝ} (hT : 0 ≤ T_max)
    (hpde : SatisfiesFictitiousWaveTime X (Set.Icc 0 T_max) ε μ J' M' E' H')
    (hE_space : ∀ x ∈ X, ∃ r > 0,
      ContinuousOn (fun p : Vec3R × ℝ ↦ E' p.1 p.2) (Metric.ball x r ×ˢ Set.Icc 0 T_max) ∧
      (∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ E' y t) (Metric.ball x r)) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ E' y p.2) p.1)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hH_space : ∀ x ∈ X, ∃ r > 0,
      ContinuousOn (fun p : Vec3R × ℝ ↦ H' p.1 p.2) (Metric.ball x r ×ˢ Set.Icc 0 T_max) ∧
      (∀ t ∈ Set.Icc 0 T_max, DifferentiableOn ℝ (fun y ↦ H' y t) (Metric.ball x r)) ∧
      ContinuousOn (fun p : Vec3R × ℝ ↦ fderiv ℝ (fun y ↦ H' y p.2) p.1)
        (Metric.ball x r ×ˢ Set.Icc 0 T_max))
    (hE_time : ∀ x ∈ X, (∀ t ∈ Set.Icc 0 T_max, DifferentiableAt ℝ (E' x) t) ∧
      ContinuousOn (deriv (E' x)) (Set.Icc 0 T_max))
    (hH_time : ∀ x ∈ X, (∀ t ∈ Set.Icc 0 T_max, DifferentiableAt ℝ (H' x) t) ∧
      ContinuousOn (deriv (H' x)) (Set.Icc 0 T_max))
    (hE0 : ∀ x ∈ X, E' x 0 = 0) (hH0 : ∀ x ∈ X, H' x 0 = 0)
    (hET : ∀ x ∈ X, E' x T_max = 0) (hHT : ∀ x ∈ X, H' x T_max = 0) :
    SatisfiesFictitiousWaveFreq X ε μ
      (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (J' x))
      (fun x ↦ fictitiousWaveDTFT T_max ω₀ ω (M' x)) ω ω₀
      (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (E' y))
      (fun y ↦ fictitiousWaveDTFT T_max ω₀ ω (H' y)) := by
  intro x hx
  have hb := fictitiousWaveDTFT_maxwell_boundary_identities (ω₀ := ω₀) (ω := ω) hT hpde
    hE_space hH_space hE_time hH_time x hx
  simp only [hE0 x hx, hH0 x hx, hET x hx, hHT x hx, smul_zero, sub_zero,
    Matrix.mulVec_zero, add_zero] at hb
  exact hb

/-- Discrete time Fourier transform (DTFT) (`\label{eq:dft}`, line 121):
$u(\omega_k) = \sum_{n=0}^{N_t - 1} e^{-\sqrt{\omega_k \omega_0} t'_n}
e^{i \sqrt{\omega_k \omega_0} t'_n} u(t'_n)$ with $t'_n = n \Delta t$. -/
noncomputable def discreteFictitiousDTFT {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (dt ω₀ : ℝ) (N_t : ℕ) (u : ℕ → E) (ω_k : ℝ) : E :=
  ∑ n ∈ Finset.range N_t,
    ((Real.exp (-Real.sqrt (ω_k * ω₀) * ((n : ℝ) * dt)) : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt (ω_k * ω₀) : ℂ) * (((n : ℝ) * dt : ℝ) : ℂ))) •
      u n

theorem discreteFictitiousDTFT_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (dt ω₀ : ℝ) (N_t : ℕ) (u : ℕ → E) (ω_k : ℝ) :
    discreteFictitiousDTFT dt ω₀ N_t u ω_k =
      ∑ n ∈ Finset.range N_t,
        ((Real.exp (-Real.sqrt (ω_k * ω₀) * ((n : ℝ) * dt)) : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt (ω_k * ω₀) : ℂ) * (((n : ℝ) * dt : ℝ) : ℂ))) •
          u n := rfl

/-- Equivalence of `discreteFictitiousDTFT` with the single complex exponential kernel
$\sum_{n=0}^{N_t - 1} e^{i \omega'_k t'_n} u(t'_n)$. -/
theorem discreteFictitiousDTFT_eq_sum_exp {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (dt ω₀ : ℝ) (N_t : ℕ) (u : ℕ → E) (ω_k : ℝ) :
    discreteFictitiousDTFT dt ω₀ N_t u ω_k =
      ∑ n ∈ Finset.range N_t,
        Complex.exp (Complex.I * fictitiousFrequency ω_k ω₀ * (((n : ℝ) * dt : ℝ) : ℂ)) •
          u n := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← fictitiousWaveDTFT_kernel_factorization]

end TimeDomainAndDTFT

/-! ### Intended-Domain Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness connecting `SatisfiesDiffusiveMaxwell` and `SatisfiesFictitiousWaveFreq`:
on $X = [0, 1]^3$ with isotropic conductivity $\sigma = 2 I_3$, $\mu = I_3$, $\omega = 1$,
$\omega_0 = 1$, and zero sources ($J = M = 0$), the damped diffusive plane wave
$E(x) = e^{i(1+i) x_0} e_1$ and $H(x) = (1+i) E_{\text{phase}}(x) e_2$ satisfies both the
frequency-domain diffusive Maxwell equations and the Mittet fictitious-wave equations. -/
theorem exists_nontrivial_diffusive_fictitious_wave_solution :
    ∃ (X : Set Vec3R) (σ μ : Vec3R → Mat3R) (ω ω₀ : ℝ) (E H : Vec3R → Vec3C),
      X.Nonempty ∧ 0 < ω ∧ 0 < ω₀ ∧ (∀ x ∈ X, IsIsotropicConductivity (σ x)) ∧
        E ≠ 0 ∧ H ≠ 0 ∧ SatisfiesDiffusiveMaxwell X σ μ 0 0 ω E H ∧
        SatisfiesFictitiousWaveFreq X (fictitiousPermittivity ω₀ σ) μ 0 0 ω ω₀
          E (fun x ↦ mittetMagneticScale ω ω₀ • H x) := by
  let X : Set Vec3R := Set.Icc (0 : Vec3R) 1
  let σ : Vec3R → Mat3R := fun _ ↦ (2 : ℝ) • (1 : Mat3R)
  let μ : Vec3R → Mat3R := fun _ ↦ (1 : Mat3R)
  let k : ℂ := 1 + Complex.I
  let ph : Vec3R → ℂ := fun x ↦ Complex.exp (Complex.I * k * (x 0 : ℂ))
  let E : Vec3R → Vec3C := fun x ↦ ![0, ph x, 0]
  let H : Vec3R → Vec3C := fun x ↦ ![0, 0, k * ph x]
  have hph_fd : ∀ x : Vec3R,
      HasFDerivAt (fun y : Vec3R ↦ Complex.I * k * (y 0 : ℂ))
        ((Complex.I * k) • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0))) x := fun x ↦
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt).const_smul
      (Complex.I * k)
  have hph_diff : ∀ x : Vec3R,
      HasFDerivAt ph ((Complex.I * k * ph x) • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0))) x := fun x ↦ by
    have h0 := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x (hph_fd x)
    rw [smul_smul, mul_comm (Complex.exp _) (Complex.I * k)] at h0
    exact h0
  have hpd_ph : ∀ (i : Fin 3) (x : Vec3R),
      partialDerivC i ph x = if i = 0 then Complex.I * k * ph x else 0 := fun i x ↦ by
    rw [partialDerivC_def, (hph_diff x).fderiv]
    fin_cases i <;> simp [stdBasisR_apply]
  have hpd_kph : ∀ (i : Fin 3) (x : Vec3R),
      partialDerivC i (fun y ↦ k * ph y) x =
        if i = 0 then Complex.I * k ^ 2 * ph x else 0 := fun i x ↦ by
    rw [show (fun y ↦ k * ph y) = fun y ↦ k • ph y from rfl,
      partialDerivC_smul_complex k (hph_diff x).differentiableAt i, hpd_ph]
    split_ifs <;> ring
  have hk2 : Complex.I * k ^ 2 = -2 := by
    calc Complex.I * (1 + Complex.I) ^ 2 = Complex.I * (1 + 2 * Complex.I + Complex.I ^ 2) := by
          ring
      _ = Complex.I * (2 * Complex.I) := by rw [Complex.I_sq]; ring
      _ = 2 * Complex.I ^ 2 := by ring
      _ = -2 := by rw [Complex.I_sq]; norm_num
  have hdiff_H : ∀ x : Vec3R, DifferentiableAt ℝ H x := fun x ↦
    differentiableAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
      · exact ((hph_diff x).differentiableAt).const_mul k
  have hmax : SatisfiesDiffusiveMaxwell X σ μ 0 0 1 E H := by
    intro x _
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · simp [curl3DC_apply_zero, E, H, μ, hpd_ph]
      · simp [curl3DC_apply_one, E, H, μ]
      · simp [curl3DC_apply_two, E, H, μ, hpd_ph]; ring
    · ext i; fin_cases i
      · simp [curl3DC_apply_zero, E, H, σ, hpd_kph, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [curl3DC_apply_one, E, H, σ, hpd_kph, hk2, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
      · simp [curl3DC_apply_two, E, H, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hfw := (satisfiesDiffusiveMaxwell_iff_satisfiesFictitiousWaveFreq X σ μ 0 0
    zero_lt_one zero_lt_one E H (fun x _ ↦ hdiff_H x)).mp hmax
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [E, ph] at h01
  have hH_ne : H ≠ 0 := fun h ↦ by
    have h02 := congr_fun (congr_fun h 0) 2
    have hk_ne : k ≠ 0 := fun hk ↦ by
      have hre := congrArg Complex.re hk
      norm_num [k] at hre
    simp [H, ph, hk_ne] at h02
  refine ⟨X, σ, μ, 1, 1, E, H, ⟨0, Set.left_mem_Icc.mpr (by intro i; norm_num)⟩,
    zero_lt_one, zero_lt_one, fun _ _ ↦ ⟨2, rfl⟩, hE_ne, hH_ne, hmax, ?_⟩
  simpa using hfw

/-- Non-tautology witness for `SatisfiesDiffusiveMaxwell`: nonzero constant fields fail
to solve the source-free diffusive Maxwell equations with $\sigma = I_3, \mu = I_3, \omega = 1$. -/
theorem exists_not_satisfiesDiffusiveMaxwell :
    ∃ (X : Set Vec3R) (σ μ : Vec3R → Mat3R) (J M : Vec3R → Vec3C) (ω : ℝ)
      (E H : Vec3R → Vec3C),
      X.Nonempty ∧ ¬ SatisfiesDiffusiveMaxwell X σ μ J M ω E H := by
  let c : Vec3C := ![1, 0, 0]
  refine ⟨Set.univ, fun _ ↦ 1, fun _ ↦ 1, 0, 0, 1, fun _ ↦ c, fun _ ↦ c,
    Set.univ_nonempty, fun h ↦ ?_⟩
  have h0 := (h 0 (Set.mem_univ 0)).1
  rw [curl3DC_const] at h0
  have hc0 := congr_fun h0 0
  simp [c] at hc0

end Witnesses

end Papers.arxiv_2211_16665
