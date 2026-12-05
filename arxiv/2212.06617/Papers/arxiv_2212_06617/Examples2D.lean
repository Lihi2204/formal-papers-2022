module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_06617.Objectivization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Papers.arxiv_2212_06617.Optimization
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Two-Dimensional Planar Examples (Section 4.1)

This module formalizes Section 4.1 of Kaszás, Pedergnana, and Haller (`arXiv:2212.06617v1`) on
canonical `Mathlib`, `TauCeti`, and `Papers.arxiv_2212_06617` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `planarExtendVel`, `planarSlabSet`, `planarSlabMeasure`, `planar_optimalAngularVel`:
  Three-dimensional planar-slab extension $(x_0, x_1, x_2) \mapsto (u_0(x_0, x_1), u_1(x_0, x_1),
  0)$ on $D \times [-1, 1]$ and exact reduction of $\boldsymbol{\omega}$ to $(0, 0, \omega_d)$.
- `boxDomain2D`, `vel2DExample1`, `vel2DExample1Symmetric`, `optimalAngularVel_vel2DExample1`,
  `optimalAngularVel_vel2DExample1Symmetric`, `vel2DExample1Symmetric_div_free`: Example 1
  (`eq:2dsystem`) on $[-a, a]^2 \times [-1, 1]$, proving $\omega_d = -2 - \frac{11}{3000}a^2$ for
  the printed asymmetric cubic field and $\omega_d = -2$ plus incompressibility for the symmetric
  Navier–Stokes field (matching the saddle in `fig1.pdf` panel (d)).
- `vel2DExample2`, `optimalAngularVel_vel2DExample2`, `comovingQRB2DExample2`,
  `isComovingFrame_vel2DExample2`, `isComovingFrame_vel2DExample2_unique`: Example 2
  (`eq:2dsystemB`) with $\omega_d = -\frac{1}{2}$ and unique co-moving frame $(\mathbf{R}_z(-t/2),
  \mathbf{0})$.
- `diskDomain2D`, `gyreStreamFn`, `vel2DExample3`, `vel2DExample3_eq_symplecticGrad_gyreStreamFn`,
  `centerOfMass_diskSlab`, `meanVel_vel2DExample3`, `optimalAngularVel_vel2DExample3`,
  `deformationVel_vel2DExample3`, `deformationVel_vel2DExample3_boundary_stagnation`,
  `vel2DExample3_interior_stagnation`: Example 3 (`eq:streamfn`) on the circular tank
  $x_0^2 + x_1^2 \le 1$, recovering $\omega_d = \omega_s$ and proving boundary/interior stagnation
  behavior (Figure 3(a)–(b)).

## Source correspondence

- Section 4.1 (`eq:2dsystem`–`eq:streamfn`, lines 739–898) and Figures 1–3 in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- In Example 1 (`eq:2dsystem`, lines 756–771), the second cubic component is printed as
  $-0.005\,x(3x^2 - y^2)$, which yields $\omega_d = -2 - \frac{11}{3000}a^2$ on $[-a, a]^2$
  (matching panel (d) of Figure 1 at $a = 30$, $\omega_d = -5.3$), whereas replacing it by
  $-0.005\,y(3x^2 - y^2)$ restores $\omega_d = -2$ for all $a > 0$. Both formulas are proved here.
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Planar-Slab Extension and Symmetry Helpers -/

/-- Planar extension of a two-dimensional velocity field $u : \mathbb{R}^2 \to \mathbb{R}^2$ to
$\mathbb{R}^3$ with identically zero $z$-component (`lines 765–767`). -/
@[expose] def planarExtendVel (u : ℝ → ℝ → ℝ × ℝ) (x : Vec3) : Vec3 :=
  ![(u (x 0) (x 1)).1, (u (x 0) (x 1)).2, 0]

/-- Unfolding lemma for `planarExtendVel`. -/
lemma planarExtendVel_def (u : ℝ → ℝ → ℝ × ℝ) (x : Vec3) :
    planarExtendVel u x = ![(u (x 0) (x 1)).1, (u (x 0) (x 1)).2, 0] := rfl

/-- Three-dimensional slab $D \times [-1, 1] \subset \mathbb{R}^3$ over a planar domain $D$. -/
@[expose] def planarSlabSet (D : Set (ℝ × ℝ)) : Set Vec3 :=
  {x : Vec3 | (x 0, x 1) ∈ D ∧ x 2 ∈ Set.Icc (-1 : ℝ) 1}

/-- Unfolding lemma for `planarSlabSet`. -/
lemma planarSlabSet_def (D : Set (ℝ × ℝ)) :
    planarSlabSet D = {x : Vec3 | (x 0, x 1) ∈ D ∧ x 2 ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Uniform unit-density mass measure on the planar slab $D \times [-1, 1]$. -/
@[expose] noncomputable def planarSlabMeasure (D : Set (ℝ × ℝ)) : Measure Vec3 :=
  massMeasure (planarSlabSet D) (fun _ ↦ 1)

/-- Unfolding lemma for `planarSlabMeasure`. -/
lemma planarSlabMeasure_def (D : Set (ℝ × ℝ)) :
    planarSlabMeasure D = massMeasure (planarSlabSet D) (fun _ ↦ 1) := rfl

private lemma planarSlabMeasure_eq_restrict (D : Set (ℝ × ℝ)) :
    planarSlabMeasure D = volume.restrict (planarSlabSet D) := by
  rw [planarSlabMeasure, massMeasure_def]; simp only [ENNReal.ofReal_one]
  exact MeasureTheory.withDensity_one

private def reflectCoord (i : Fin 3) (x : Vec3) : Vec3 :=
  Function.update x i (-x i)

private lemma reflectCoord_involutive (i : Fin 3) (x : Vec3) :
    reflectCoord i (reflectCoord i x) = x := by
  ext j; by_cases h : j = i <;> simp [reflectCoord, h]

private lemma continuous_reflectCoord (i : Fin 3) : Continuous (reflectCoord i) := by
  rw [continuous_pi_iff]; intro j
  by_cases h : j = i
  · subst h; simp only [reflectCoord, Function.update_self]; exact (continuous_apply j).neg
  · simp only [reflectCoord, Function.update_of_ne h]; exact continuous_apply j

private def reflectCoordHomeo (i : Fin 3) : Vec3 ≃ₜ Vec3 where
  toFun := reflectCoord i
  invFun := reflectCoord i
  left_inv := reflectCoord_involutive i
  right_inv := reflectCoord_involutive i
  continuous_toFun := continuous_reflectCoord i
  continuous_invFun := continuous_reflectCoord i

private lemma volume_real_neg_mp :
    MeasurePreserving Neg.neg (volume : Measure ℝ) volume := by
  refine ⟨measurable_neg, (Measure.ext_of_Ioc _ _ fun c d _ ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_neg measurableSet_Ioc, Real.volume_Ioc,
    show Neg.neg ⁻¹' Set.Ioc c d = Set.Ico (-d) (-c) by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    Real.volume_Ico]
  ring_nf

private lemma measurePreserving_reflectCoord (i : Fin 3) :
    MeasurePreserving (reflectCoord i) (volume : Measure Vec3) volume := by
  rw [show reflectCoord i = fun x : Vec3 ↦ fun j ↦ (if j = i then Neg.neg else id) (x j) by
    ext x j; simp only [reflectCoord,
      Function.update_apply]; split_ifs with hji <;> [subst hji; skip] <;> rfl]
  refine MeasureTheory.volume_preserving_pi fun j ↦ ?_
  split_ifs
  · exact volume_real_neg_mp
  · exact MeasurePreserving.id volume

private lemma integral_restrict_eq_zero_of_reflectCoord_neg {U : Set Vec3}
    (hU : MeasurableSet U) (i : Fin 3) (hinv : reflectCoord i ⁻¹' U = U)
    {f : Vec3 → ℝ} (hf : ∀ x, f (reflectCoord i x) = -f x) :
    ∫ x in U, f x = 0 := by
  have hmp : MeasurePreserving (reflectCoord i) (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_reflectCoord i).restrict_preimage hU; rwa [hinv] at h
  have hmap : Measure.map (⇑(reflectCoordHomeo i)) (volume.restrict U) = volume.restrict U :=
    hmp.map_eq
  have heq : ∫ x, f (reflectCoord i x) ∂(volume.restrict U) =
      ∫ x, f x ∂(volume.restrict U) :=
    ((reflectCoordHomeo i).measurableEmbedding.integral_map f).symm.trans (by erw [hmap])
  simp_rw [hf] at heq; rw [integral_neg] at heq; linarith

private def reflectXY (x : Vec3) : Vec3 :=
  reflectCoord 0 (reflectCoord 1 x)

private def reflectXYHomeo : Vec3 ≃ₜ Vec3 :=
  (reflectCoordHomeo 1).trans (reflectCoordHomeo 0)

private lemma reflectXY_apply (x : Vec3) :
    reflectXY x = ![-x 0, -x 1, x 2] := by
  ext i; fin_cases i <;> dsimp only <;> simp [reflectXY, reflectCoord, Fin.isValue]

private lemma planarSlabSet_measurableSet {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    MeasurableSet (planarSlabSet D) :=
  (hD.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).inter
    (measurableSet_Icc.preimage (measurable_pi_apply 2))

private lemma reflectCoord2_preimage_planarSlabSet (D : Set (ℝ × ℝ)) :
    reflectCoord 2 ⁻¹' planarSlabSet D = planarSlabSet D := by
  ext x
  simp only [Set.mem_preimage, planarSlabSet, Set.mem_ofPred_eq, reflectCoord,
    Function.update_apply, Fin.reduceEq, ite_false, ite_true, Set.mem_Icc]
  exact ⟨fun ⟨hD, h1, h2⟩ ↦ ⟨hD, by linarith, by linarith⟩,
    fun ⟨hD, h1, h2⟩ ↦ ⟨hD, by linarith, by linarith⟩⟩

/-- Planar-slab reduction (`lines 764–769`): on $U = D \times [-1, 1]$ with a planar velocity
field $\mathbf{v}(x_0, x_1, x_2) = (u_0(x_0, x_1), u_1(x_0, x_1), 0)$ having $\bar{\mathbf{x}} =
\mathbf{0}$ and $\bar{\mathbf{v}} = \mathbf{0}$, if $\int_U (x_0 u_1 - x_1 u_0)\,d\mu =
\omega_d \int_U (x_0^2 + x_1^2)\,d\mu$, then $\boldsymbol{\omega} = (0, 0, \omega_d)$. -/
theorem planar_optimalAngularVel {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    {u : ℝ → ℝ → ℝ × ℝ} {ωd : ℝ}
    (hM : 0 < (planarSlabMeasure D).real Set.univ)
    (hPos : (inertiaTensor (planarSlabMeasure D)).PosDef)
    (hxbar : centerOfMass (planarSlabMeasure D) = 0)
    (hvbar : meanVel (planarSlabMeasure D) (planarExtendVel u) = 0)
    (hCrossInt : Integrable
      (fun x ↦ (x - centerOfMass (planarSlabMeasure D)) ⨯₃
        (planarExtendVel u x - meanVel (planarSlabMeasure D) (planarExtendVel u)))
      (planarSlabMeasure D))
    (hMoment : ∫ x in planarSlabSet D, x 0 * (u (x 0) (x 1)).2 - x 1 * (u (x 0) (x 1)).1 =
      ωd * ∫ x in planarSlabSet D, (x 0 ^ 2 + x 1 ^ 2)) :
    optimalAngularVel (planarSlabMeasure D) (planarExtendVel u) = ![0, 0, ωd] := by
  let v := planarExtendVel u
  have hμ_eq : planarSlabMeasure D = volume.restrict (planarSlabSet D) :=
    planarSlabMeasure_eq_restrict D
  have hU_meas : MeasurableSet (planarSlabSet D) := planarSlabSet_measurableSet hD
  have hinv2 := reflectCoord2_preimage_planarSlabSet D
  refine (eq_optimalAngularVel_of_inertiaTensor_mulVec_eq hPos.isUnit ?_).symm
  ext i
  fin_cases i
  · change (inertiaTensor (planarSlabMeasure D) *ᵥ ![0, 0, ωd]) 0 =
      angularMomentum (planarSlabMeasure D) v 0
    have hL0 : angularMomentum (planarSlabMeasure D) v 0 = 0 := by
      rw [angularMomentum_eq_integral hM]
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
        (∫ x, (x - centerOfMass (planarSlabMeasure D)) ⨯₃
          (v x - meanVel (planarSlabMeasure D) v) ∂(planarSlabMeasure D)) = 0
      rw [← ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) hCrossInt,
        hxbar, hvbar, hμ_eq]
      simp only [ContinuousLinearMap.proj_apply]
      exact integral_restrict_eq_zero_of_reflectCoord_neg hU_meas 2 hinv2 fun x ↦ by
        simp [planarExtendVel, reflectCoord, cross_apply]
    have hT02 : inertiaTensor (planarSlabMeasure D) 0 2 = 0 := by
      rw [inertiaTensor_apply_eq_integral hM, hxbar, hμ_eq]
      exact integral_restrict_eq_zero_of_reflectCoord_neg hU_meas 2 hinv2 fun x ↦ by
        simp [inertiaIntegrand_def, reflectCoord, Matrix.vecMulVec_apply]
    rw [hL0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, hT02, mul_zero, zero_add, zero_mul]
  · change (inertiaTensor (planarSlabMeasure D) *ᵥ ![0, 0, ωd]) 1 =
      angularMomentum (planarSlabMeasure D) v 1
    have hL1 : angularMomentum (planarSlabMeasure D) v 1 = 0 := by
      rw [angularMomentum_eq_integral hM]
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)
        (∫ x, (x - centerOfMass (planarSlabMeasure D)) ⨯₃
          (v x - meanVel (planarSlabMeasure D) v) ∂(planarSlabMeasure D)) = 0
      rw [← ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) hCrossInt,
        hxbar, hvbar, hμ_eq]
      simp only [ContinuousLinearMap.proj_apply]
      exact integral_restrict_eq_zero_of_reflectCoord_neg hU_meas 2 hinv2 fun x ↦ by
        simp [planarExtendVel, reflectCoord, cross_apply]
    have hT12 : inertiaTensor (planarSlabMeasure D) 1 2 = 0 := by
      rw [inertiaTensor_apply_eq_integral hM, hxbar, hμ_eq]
      exact integral_restrict_eq_zero_of_reflectCoord_neg hU_meas 2 hinv2 fun x ↦ by
        simp [inertiaIntegrand_def, reflectCoord, Matrix.vecMulVec_apply]
    rw [hL1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, hT12, mul_zero, zero_add, zero_mul]
  · change (inertiaTensor (planarSlabMeasure D) *ᵥ ![0, 0, ωd]) 2 =
      angularMomentum (planarSlabMeasure D) v 2
    have hL2 : angularMomentum (planarSlabMeasure D) v 2 =
        ∫ x in planarSlabSet D, (x 0 * (u (x 0) (x 1)).2 - x 1 * (u (x 0) (x 1)).1) := by
      rw [angularMomentum_eq_integral hM]
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)
        (∫ x, (x - centerOfMass (planarSlabMeasure D)) ⨯₃
          (v x - meanVel (planarSlabMeasure D) v) ∂(planarSlabMeasure D)) = _
      rw [← ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) hCrossInt,
        hxbar, hvbar, hμ_eq]
      simp only [ContinuousLinearMap.proj_apply]
      congr 1
      funext x
      simp [planarExtendVel, cross_apply]
    have hT22 : inertiaTensor (planarSlabMeasure D) 2 2 =
        ∫ x in planarSlabSet D, (x 0 ^ 2 + x 1 ^ 2) := by
      rw [inertiaTensor_apply_eq_integral hM, hxbar, hμ_eq]
      congr 1
      funext x
      simp [inertiaIntegrand_def, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply]
      ring
    rw [hL2, hMoment]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hT22,
      mul_zero, zero_add]
    ring

/-! ### 2. Box Integration Helpers on $[-a, a]^2 \times [-1, 1]$ -/

/-- Square planar domain $U_a = [-a, a]^2 \subset \mathbb{R}^2$ (`line 762`). -/
@[expose] def boxDomain2D (a : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-a) a ×ˢ Set.Icc (-a) a

/-- Unfolding lemma for `boxDomain2D`. -/
lemma boxDomain2D_def (a : ℝ) : boxDomain2D a = Set.Icc (-a) a ×ˢ Set.Icc (-a) a := rfl

private lemma boxDomain2D_measurableSet (a : ℝ) : MeasurableSet (boxDomain2D a) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma boxSlabSet_eq_pi (a : ℝ) :
    planarSlabSet (boxDomain2D a) =
      Set.univ.pi fun i : Fin 3 ↦ Set.Icc (if i = 2 then (-1 : ℝ) else -a)
        (if i = 2 then (1 : ℝ) else a) := by
  ext x
  simp only [planarSlabSet, boxDomain2D, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> dsimp only <;> simp [Fin.isValue, h0, h1, h2],
    fun h ↦ ⟨⟨by simpa using h 0, by simpa using h 1⟩, by simpa using h 2⟩⟩

private lemma boxSlabSet_isCompact (a : ℝ) : IsCompact (planarSlabSet (boxDomain2D a)) := by
  rw [boxSlabSet_eq_pi a]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma boxSlabMeasure_pos {a : ℝ} (ha : 0 < a) :
    0 < (planarSlabMeasure (boxDomain2D a)).real Set.univ := by
  let U := planarSlabSet (boxDomain2D a)
  let U₀ : Set Vec3 := Set.univ.pi fun i : Fin 3 ↦
    Set.Ioc (if i = 2 then (-1 : ℝ) else -a) (if i = 2 then (1 : ℝ) else a)
  have hsub : U₀ ⊆ U := by
    dsimp only [U]; rw [boxSlabSet_eq_pi a]
    exact Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
  have hvol_pos : (0 : ℝ≥0∞) < volume U := by
    have hprod : (0 : ℝ≥0∞) < volume U₀ := by
      rw [Real.volume_pi_Ioc]
      simp only [Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ite_false, ite_true]
      exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact lt_of_lt_of_le hprod (measure_mono hsub)
  rw [planarSlabMeasure_eq_restrict, Measure.real, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos hvol_pos.ne' (boxSlabSet_isCompact a).measure_lt_top.ne

private lemma planarSlab_inertia_posDef_of_sub_box {D : Set (ℝ × ℝ)} {a : ℝ} (ha : 0 < a)
    (hD_compact : IsCompact (planarSlabSet D))
    (hsub : planarSlabSet (boxDomain2D a) ⊆ planarSlabSet D) :
    (inertiaTensor (planarSlabMeasure D)).PosDef := by
  let U := planarSlabSet D
  have hμ_eq := planarSlabMeasure_eq_restrict D
  have hM : 0 < (planarSlabMeasure D).real Set.univ := by
    have hM0 := boxSlabMeasure_pos ha
    have hle : (planarSlabMeasure (boxDomain2D a)).real Set.univ ≤
        (planarSlabMeasure D).real Set.univ := by
      rw [planarSlabMeasure_eq_restrict, planarSlabMeasure_eq_restrict]
      simp only [Measure.real, Measure.restrict_apply_univ]
      exact ENNReal.toReal_mono hD_compact.measure_lt_top.ne (measure_mono hsub)
    linarith
  have hInt : ∀ i j, Integrable
      (fun x ↦ inertiaIntegrand x (centerOfMass (planarSlabMeasure D)) i j)
      (planarSlabMeasure D) := fun i j ↦ by
    rw [hμ_eq]
    have hc : Continuous
        (fun x : Vec3 ↦ inertiaIntegrand x (centerOfMass (volume.restrict U)) i j) := by
      simp only [inertiaIntegrand_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
      fun_prop
    exact hc.continuousOn.integrableOn_compact hD_compact
  refine inertiaTensor_posDef hM hInt fun ω hω ↦ ?_
  let r := min (a / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  let U₀ : Set Vec3 := Set.univ.pi fun i : Fin 3 ↦
    Set.Ioo (if i = 2 then (-1 : ℝ) else -a) (if i = 2 then (1 : ℝ) else a)
  have hU₀_open : IsOpen U₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU₀_sub : U₀ ⊆ U := Set.Subset.trans
    (by rw [boxSlabSet_eq_pi a]; exact Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self) hsub
  let S : Set Vec3 := {x | ω ⨯₃ (x - centerOfMass (planarSlabMeasure D)) ≠ 0}
  have hS_cont : Continuous (fun x ↦ ω ⨯₃ (x - centerOfMass (planarSlabMeasure D))) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp only [cross_apply, Pi.sub_apply] <;>
      fun_prop
  have hS_open : IsOpen S := isOpen_ne_fun hS_cont continuous_const
  have hne : (U₀ ∩ S).Nonempty := by
    have hj : ∃ j : Fin 3, ω ⨯₃ Pi.single j 1 ≠ 0 := by
      by_contra hall; push Not at hall; apply hω
      have h0 := congr_fun (hall 0) 1; have h1 := congr_fun (hall 0) 2
      have h2 := congr_fun (hall 1) 2; simp [cross_apply] at h0 h1 h2
      ext i; fin_cases i <;> dsimp only <;> simp [Fin.isValue] <;> linarith
    obtain ⟨j, hj⟩ := hj
    let p : Vec3 := r • Pi.single j 1
    have h0_in : (0 : Vec3) ∈ U₀ := fun i _ ↦ by
      simp only [Pi.zero_apply, Set.mem_Ioo]; split_ifs <;> constructor <;> linarith
    have hp_in : p ∈ U₀ := fun i _ ↦ by
      have hr_a : r < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr_1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      simp only [p, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Set.mem_Ioo]
      split_ifs <;> constructor <;> linarith
    by_cases h0S : (0 : Vec3) ∈ S
    · exact ⟨0, h0_in, h0S⟩
    · refine ⟨p, hp_in, fun hp0 ↦ ?_⟩
      simp only [S, Set.mem_ofPred_eq, not_not] at h0S hp0
      have hsub_eq : ω ⨯₃ p = 0 := by
        rw [show p = (p - centerOfMass (planarSlabMeasure D)) -
            (0 - centerOfMass (planarSlabMeasure D)) by abel, map_sub, hp0, h0S, sub_zero]
      exact hj ((smul_eq_zero.mp (by simpa [p] using hsub_eq)).resolve_left hr.ne')
  have hvol : 0 < volume (U₀ ∩ S) := (hU₀_open.inter hS_open).measure_pos volume hne
  have hsub_meas : volume (U₀ ∩ S) ≤ (volume.restrict U) S := by
    rw [Measure.restrict_apply hS_open.measurableSet, Set.inter_comm]
    exact measure_mono (Set.inter_subset_inter_right S hU₀_sub)
  have hpos_res : 0 < (volume.restrict U) S := lt_of_lt_of_le hvol hsub_meas
  dsimp only [S] at hpos_res; rw [hμ_eq] at hpos_res ⊢; exact hpos_res.ne'

private lemma boxSlabMeasure_inertia_posDef {a : ℝ} (ha : 0 < a) :
    (inertiaTensor (planarSlabMeasure (boxDomain2D a))).PosDef :=
  planarSlab_inertia_posDef_of_sub_box ha (boxSlabSet_isCompact a) Set.Subset.rfl

private lemma integral_boxSlab_prod {a : ℝ} (ha : 0 ≤ a) (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ x in planarSlabSet (boxDomain2D a), f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      (∫ t in (-a)..a, f₀ t) * (∫ t in (-a)..a, f₁ t) * (∫ t in (-1 : ℝ)..1, f₂ t) := by
  let s : Fin 3 → Set ℝ := fun i ↦ Set.Icc (if i = 2 then (-1 : ℝ) else -a)
    (if i = 2 then (1 : ℝ) else a)
  let g : Fin 3 → ℝ → ℝ := fun i ↦ (s i).indicator (fun t ↦
    if i = 0 then f₀ t else if i = 1 then f₁ t else f₂ t)
  have hs_meas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [boxSlabSet_eq_pi a, ← MeasureTheory.integral_indicator hs_meas]
  have hind : (Set.univ.pi s).indicator (fun x : Vec3 ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) =
      fun x : Vec3 ↦ ∏ i : Fin 3, g i (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · simp [Set.indicator_of_mem hx, Fin.prod_univ_three, g,
        Set.indicator_of_mem (hx 0 (Set.mem_univ 0)), Set.indicator_of_mem (hx 1 (Set.mem_univ 1)),
        Set.indicator_of_mem (hx 2 (Set.mem_univ 2))]
    · simp only [Set.indicator_of_notMem hx, Fin.prod_univ_three, g, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false]
      by_cases hx0 : x 0 ∈ s 0
      · by_cases hx1 : x 1 ∈ s 1
        · have hx2 : x 2 ∉ s 2 := fun h2 ↦
            hx fun i _ ↦ by fin_cases i <;> first | exact hx0 | exact hx1 | exact h2
          simp [Set.indicator_of_notMem hx2]
        · simp [Set.indicator_of_notMem hx1]
      · simp [Set.indicator_of_notMem hx0]
  rw [hind, MeasureTheory.integral_fin_nat_prod_volume_eq_prod g]
  have hs0 : s 0 = Set.Icc (-a) a := by simp [s]
  have hs1 : s 1 = Set.Icc (-a) a := by simp [s]
  have hs2 : s 2 = Set.Icc (-1 : ℝ) 1 := by simp [s]
  simp only [Fin.prod_univ_three, g, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    MeasureTheory.integral_indicator measurableSet_Icc,
    hs0, hs1, hs2, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma integral_boxSlab_x0_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in planarSlabSet (boxDomain2D a), x 0 ^ 2 = (8 / 3 : ℝ) * a ^ 4 := by
  rw [show (fun x : Vec3 ↦ x 0 ^ 2) = fun x ↦ x 0 ^ 2 * (1 : ℝ) * (1 : ℝ) by ext; ring,
    integral_boxSlab_prod ha (· ^ 2) (fun _ ↦ 1) (fun _ ↦ 1), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

private lemma integral_boxSlab_x1_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in planarSlabSet (boxDomain2D a), x 1 ^ 2 = (8 / 3 : ℝ) * a ^ 4 := by
  rw [show (fun x : Vec3 ↦ x 1 ^ 2) = fun x ↦ (1 : ℝ) * x 1 ^ 2 * (1 : ℝ) by ext; ring,
    integral_boxSlab_prod ha (fun _ ↦ 1) (· ^ 2) (fun _ ↦ 1), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

private lemma integral_boxSlab_x0_pow4 {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in planarSlabSet (boxDomain2D a), x 0 ^ 4 = (8 / 5 : ℝ) * a ^ 6 := by
  rw [show (fun x : Vec3 ↦ x 0 ^ 4) = fun x ↦ x 0 ^ 4 * (1 : ℝ) * (1 : ℝ) by ext; ring,
    integral_boxSlab_prod ha (· ^ 4) (fun _ ↦ 1) (fun _ ↦ 1), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

private lemma integral_boxSlab_x0_sq_x1_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in planarSlabSet (boxDomain2D a), x 0 ^ 2 * x 1 ^ 2 = (8 / 9 : ℝ) * a ^ 6 := by
  rw [show (fun x : Vec3 ↦ x 0 ^ 2 * x 1 ^ 2) = fun x ↦ x 0 ^ 2 * x 1 ^ 2 * (1 : ℝ) by
    ext; ring, integral_boxSlab_prod ha (· ^ 2) (· ^ 2) (fun _ ↦ 1), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

private lemma reflectCoord_preimage_boxSlab (a : ℝ) (i : Fin 3) :
    reflectCoord i ⁻¹' planarSlabSet (boxDomain2D a) = planarSlabSet (boxDomain2D a) := by
  ext x
  simp only [Set.mem_preimage, boxSlabSet_eq_pi a, Set.mem_pi, Set.mem_univ, forall_true_left,
    reflectCoord, Function.update_apply, Set.mem_Icc]
  constructor <;> intro hx j <;> have h := hx j <;> by_cases hji : j = i
  · subst hji; simp only [ite_true] at h
    by_cases hj2 : j = 2 <;> simp only [hj2, ite_true, ite_false] at h ⊢ <;>
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · simpa only [hji, ite_false] using h
  · subst hji; simp only [ite_true]
    by_cases hj2 : j = 2 <;> simp only [hj2, ite_true, ite_false] at h ⊢ <;>
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · simpa only [hji, ite_false] using h

private lemma integral_boxSlab_eq_zero_of_reflect_neg (a : ℝ) (i : Fin 3) {f : Vec3 → ℝ}
    (hf : ∀ x, f (reflectCoord i x) = -f x) :
    ∫ x in planarSlabSet (boxDomain2D a), f x = 0 :=
  integral_restrict_eq_zero_of_reflectCoord_neg
    (planarSlabSet_measurableSet (boxDomain2D_measurableSet a)) i
    (reflectCoord_preimage_boxSlab a i) hf

private lemma integral_boxSlab_eq_zero_of_reflectXY_neg (a : ℝ) {f : Vec3 → ℝ}
    (hf : ∀ x, f (reflectXY x) = -f x) :
    ∫ x in planarSlabSet (boxDomain2D a), f x = 0 := by
  let U := planarSlabSet (boxDomain2D a)
  have hU : MeasurableSet U := planarSlabSet_measurableSet (boxDomain2D_measurableSet a)
  have hmp_vol : MeasurePreserving reflectXY volume volume :=
    (measurePreserving_reflectCoord 0).comp (measurePreserving_reflectCoord 1)
  have hinv : reflectXY ⁻¹' U = U := by
    change (reflectCoord 0 ∘ reflectCoord 1) ⁻¹' U = U
    rw [Set.preimage_comp, reflectCoord_preimage_boxSlab, reflectCoord_preimage_boxSlab]
  have hmp : MeasurePreserving reflectXY (volume.restrict U) (volume.restrict U) := by
    have h := hmp_vol.restrict_preimage hU
    rwa [hinv] at h
  have hmap : Measure.map (⇑reflectXYHomeo) (volume.restrict U) = volume.restrict U :=
    hmp.map_eq
  have heq : ∫ x, f (reflectXY x) ∂(volume.restrict U) =
      ∫ x, f x ∂(volume.restrict U) :=
    (reflectXYHomeo.measurableEmbedding.integral_map f).symm.trans (by rw [hmap])
  simp_rw [hf] at heq
  rw [integral_neg] at heq
  linarith

private lemma centerOfMass_boxSlab {a : ℝ} :
    centerOfMass (planarSlabMeasure (boxDomain2D a)) = 0 := by
  let μ := planarSlabMeasure (boxDomain2D a)
  have hμ_eq : μ = volume.restrict (planarSlabSet (boxDomain2D a)) :=
    planarSlabMeasure_eq_restrict (boxDomain2D a)
  have hx : Integrable (fun x : Vec3 ↦ x) μ := by
    rw [hμ_eq]
    exact continuous_id.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  ext j
  change (μ.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, x ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hx, hμ_eq]
  simp only [ContinuousLinearMap.proj_apply]
  have hz : ∫ x in planarSlabSet (boxDomain2D a), x j = 0 :=
    integral_boxSlab_eq_zero_of_reflect_neg a j fun x ↦ by simp [reflectCoord]
  rw [hz, mul_zero]

private lemma integrable_cross_planarSlab {D : Set (ℝ × ℝ)}
    (hD_compact : IsCompact (planarSlabSet D)) {v : Vec3 → Vec3} (hv_cont : Continuous v) :
    Integrable (fun x ↦ (x - centerOfMass (planarSlabMeasure D)) ⨯₃
      (v x - meanVel (planarSlabMeasure D) v)) (planarSlabMeasure D) := by
  rw [planarSlabMeasure_eq_restrict]
  have hc : Continuous (fun x ↦ (x - centerOfMass (volume.restrict (planarSlabSet D))) ⨯₃
      (v x - meanVel (volume.restrict (planarSlabSet D)) v)) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp only [cross_apply, Pi.sub_apply] <;>
      fun_prop
  exact hc.continuousOn.integrableOn_compact hD_compact

private lemma meanVel_boxSlab_eq_zero {a : ℝ} {v : Vec3 → Vec3} (hv_cont : Continuous v)
    (hz : ∀ j : Fin 3, ∫ x in planarSlabSet (boxDomain2D a), v x j = 0) :
    meanVel (planarSlabMeasure (boxDomain2D a)) v = 0 := by
  let μ := planarSlabMeasure (boxDomain2D a)
  have hμ_eq : μ = volume.restrict (planarSlabSet (boxDomain2D a)) :=
    planarSlabMeasure_eq_restrict (boxDomain2D a)
  have hvInt : Integrable v μ := by
    rw [hμ_eq]
    exact hv_cont.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  ext j
  change (μ.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, v x ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hvInt, hμ_eq]
  simp only [ContinuousLinearMap.proj_apply, hz j, mul_zero]

private lemma integral_boxSlab_x0_sq_add_x1_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in planarSlabSet (boxDomain2D a), (x 0 ^ 2 + x 1 ^ 2) = (16 / 3 : ℝ) * a ^ 4 := by
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g →
      IntegrableOn g (planarSlabSet (boxDomain2D a)) volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
    integral_boxSlab_x0_sq ha, integral_boxSlab_x1_sq ha]
  ring

private lemma boxSlab_optimalAngularVel {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ → ℝ × ℝ} {ωd : ℝ}
    (hv_cont : Continuous (planarExtendVel u))
    (hz : ∀ j : Fin 3, ∫ x in planarSlabSet (boxDomain2D a), planarExtendVel u x j = 0)
    (hMoment : ∫ x in planarSlabSet (boxDomain2D a),
      x 0 * (u (x 0) (x 1)).2 - x 1 * (u (x 0) (x 1)).1 =
      ωd * ∫ x in planarSlabSet (boxDomain2D a), (x 0 ^ 2 + x 1 ^ 2)) :
    optimalAngularVel (planarSlabMeasure (boxDomain2D a)) (planarExtendVel u) = ![0, 0, ωd] :=
  planar_optimalAngularVel (boxDomain2D_measurableSet a) (boxSlabMeasure_pos ha)
    (boxSlabMeasure_inertia_posDef ha) centerOfMass_boxSlab
    (meanVel_boxSlab_eq_zero hv_cont hz)
    (integrable_cross_planarSlab (boxSlabSet_isCompact a) hv_cont) hMoment

private lemma continuous_planarExtendVel {u : ℝ → ℝ → ℝ × ℝ}
    (h1 : Continuous fun x : Vec3 ↦ (u (x 0) (x 1)).1)
    (h2 : Continuous fun x : Vec3 ↦ (u (x 0) (x 1)).2) :
    Continuous (planarExtendVel u) :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact continuous_const]

/-! ### 3. Example 1 (`eq:2dsystem`): Asymmetric Printed System and Symmetric Repair -/

/-- Two-dimensional velocity field of Example 1 (`eq:2dsystem`, lines 746–759) in
`arXiv:2212.06617v1`. -/
@[expose] noncomputable def vel2DExample1 (t x y : ℝ) : ℝ × ℝ :=
  (Real.sin (4 * t) * x + (Real.cos (4 * t) + 2) * y + 0.005 * (x * (x ^ 2 - 3 * y ^ 2)),
   (Real.cos (4 * t) - 2) * x - Real.sin (4 * t) * y - 0.005 * (x * (3 * x ^ 2 - y ^ 2)))

/-- Unfolding lemma for `vel2DExample1`. -/
lemma vel2DExample1_def (t x y : ℝ) :
    vel2DExample1 t x y =
      (Real.sin (4 * t) * x + (Real.cos (4 * t) + 2) * y + 0.005 * (x * (x ^ 2 - 3 * y ^ 2)),
       (Real.cos (4 * t) - 2) * x - Real.sin (4 * t) * y - 0.005 * (x * (3 * x ^ 2 - y ^ 2))) :=
  rfl

/-- Symmetric divergence-free Navier–Stokes velocity field corresponding to Example 1
(`eq:2dsystem`) with the cubic typo $-0.005\,x(3x^2 - y^2)$ repaired to $-0.005\,y(3x^2 - y^2)$. -/
@[expose] noncomputable def vel2DExample1Symmetric (t x y : ℝ) : ℝ × ℝ :=
  (Real.sin (4 * t) * x + (Real.cos (4 * t) + 2) * y + 0.005 * (x * (x ^ 2 - 3 * y ^ 2)),
   (Real.cos (4 * t) - 2) * x - Real.sin (4 * t) * y - 0.005 * (y * (3 * x ^ 2 - y ^ 2)))

/-- Unfolding lemma for `vel2DExample1Symmetric`. -/
lemma vel2DExample1Symmetric_def (t x y : ℝ) :
    vel2DExample1Symmetric t x y =
      (Real.sin (4 * t) * x + (Real.cos (4 * t) + 2) * y + 0.005 * (x * (x ^ 2 - 3 * y ^ 2)),
       (Real.cos (4 * t) - 2) * x - Real.sin (4 * t) * y - 0.005 * (y * (3 * x ^ 2 - y ^ 2))) :=
  rfl

/-- Exact optimal rigid-body angular velocity for the printed velocity field (`eq:2dsystem`) on
$[-a, a]^2 \times [-1, 1]$ ($a > 0$): $\boldsymbol{\omega} = (0, 0, -2 - \frac{11}{3000}a^2)$
(giving $\omega_d = -5.3$ and an elliptic origin at $a = 30$, whereas Figure 1(d) plots the
symmetric field's saddle). -/
theorem optimalAngularVel_vel2DExample1 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    optimalAngularVel (planarSlabMeasure (boxDomain2D a)) (planarExtendVel (vel2DExample1 t)) =
      ![0, 0, -2 - (11 / 3000 : ℝ) * a ^ 2] := by
  let U := planarSlabSet (boxDomain2D a)
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  have hv_cont : Continuous (planarExtendVel (vel2DExample1 t)) :=
    continuous_planarExtendVel (by simp only [vel2DExample1]; fun_prop)
      (by simp only [vel2DExample1]; fun_prop)
  refine boxSlab_optimalAngularVel ha hv_cont (fun j ↦ ?_) ?_
  · fin_cases j
    · change ∫ x in U, planarExtendVel (vel2DExample1 t) x 0 = 0
      exact integral_boxSlab_eq_zero_of_reflectXY_neg a fun x ↦ by
        simp [planarExtendVel, vel2DExample1, reflectXY_apply]; ring
    · change ∫ x in U, planarExtendVel (vel2DExample1 t) x 1 = 0
      exact integral_boxSlab_eq_zero_of_reflectXY_neg a fun x ↦ by
        simp [planarExtendVel, vel2DExample1, reflectXY_apply]; ring
    · change ∫ x in U, planarExtendVel (vel2DExample1 t) x 2 = 0
      simp [planarExtendVel]
  · have hdecomp :
        (fun x : Vec3 ↦ x 0 * (vel2DExample1 t (x 0) (x 1)).2 -
          x 1 * (vel2DExample1 t (x 0) (x 1)).1) =
        fun x ↦ ((Real.cos (4 * t) - 2) * x 0 ^ 2 - (Real.cos (4 * t) + 2) * x 1 ^ 2 -
          0.015 * x 0 ^ 4 + 0.005 * (x 0 ^ 2 * x 1 ^ 2)) +
          (-2 * Real.sin (4 * t) * (x 0 * x 1) - 0.005 * (x 0 ^ 3 * x 1) +
            0.015 * (x 0 * x 1 ^ 3)) := by
      ext x; simp only [vel2DExample1]; ring
    have hodd : ∫ x in U, (-2 * Real.sin (4 * t) * (x 0 * x 1) - 0.005 * (x 0 ^ 3 * x 1) +
        0.015 * (x 0 * x 1 ^ 3)) = 0 :=
      integral_boxSlab_eq_zero_of_reflect_neg a 0 fun x ↦ by
        simp only [reflectCoord, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne]; ring
    have heven : ∫ x in U, ((Real.cos (4 * t) - 2) * x 0 ^ 2 - (Real.cos (4 * t) + 2) * x 1 ^ 2 -
        0.015 * x 0 ^ 4 + 0.005 * (x 0 ^ 2 * x 1 ^ 2)) =
        (Real.cos (4 * t) - 2) * ((8 / 3 : ℝ) * a ^ 4) -
          (Real.cos (4 * t) + 2) * ((8 / 3 : ℝ) * a ^ 4) -
          0.015 * ((8 / 5 : ℝ) * a ^ 6) + 0.005 * ((8 / 9 : ℝ) * a ^ 6) := by
      rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_boxSlab_x0_sq ha.le, integral_boxSlab_x1_sq ha.le,
        integral_boxSlab_x0_pow4 ha.le, integral_boxSlab_x0_sq_x1_sq ha.le]
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      heven, hodd, integral_boxSlab_x0_sq_add_x1_sq ha.le]; ring

/-- For the symmetric divergence-free Navier–Stokes field `vel2DExample1Symmetric`, the optimal
rigid-body angular velocity is $\boldsymbol{\omega} = (0, 0, -2)$ for every $a > 0$ and $t \in
\mathbb{R}$ (`line 771`). -/
theorem optimalAngularVel_vel2DExample1Symmetric {a : ℝ} (ha : 0 < a) (t : ℝ) :
    optimalAngularVel (planarSlabMeasure (boxDomain2D a))
      (planarExtendVel (vel2DExample1Symmetric t)) = ![0, 0, -2] := by
  let U := planarSlabSet (boxDomain2D a)
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  have hv_cont : Continuous (planarExtendVel (vel2DExample1Symmetric t)) :=
    continuous_planarExtendVel (by simp only [vel2DExample1Symmetric]; fun_prop)
      (by simp only [vel2DExample1Symmetric]; fun_prop)
  refine boxSlab_optimalAngularVel ha hv_cont (fun j ↦ ?_) ?_
  · fin_cases j
    · change ∫ x in U, planarExtendVel (vel2DExample1Symmetric t) x 0 = 0
      exact integral_boxSlab_eq_zero_of_reflectXY_neg a fun x ↦ by
        simp [planarExtendVel, vel2DExample1Symmetric, reflectXY_apply]; ring
    · change ∫ x in U, planarExtendVel (vel2DExample1Symmetric t) x 1 = 0
      exact integral_boxSlab_eq_zero_of_reflectXY_neg a fun x ↦ by
        simp [planarExtendVel, vel2DExample1Symmetric, reflectXY_apply]; ring
    · change ∫ x in U, planarExtendVel (vel2DExample1Symmetric t) x 2 = 0
      simp [planarExtendVel]
  · have hdecomp :
        (fun x : Vec3 ↦ x 0 * (vel2DExample1Symmetric t (x 0) (x 1)).2 -
          x 1 * (vel2DExample1Symmetric t (x 0) (x 1)).1) =
        fun x ↦ ((Real.cos (4 * t) - 2) * x 0 ^ 2 - (Real.cos (4 * t) + 2) * x 1 ^ 2) +
          (-2 * Real.sin (4 * t) * (x 0 * x 1) - 0.02 * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3)) := by
      ext x; simp only [vel2DExample1Symmetric]; ring
    have hodd : ∫ x in U, (-2 * Real.sin (4 * t) * (x 0 * x 1) -
        0.02 * (x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3)) = 0 :=
      integral_boxSlab_eq_zero_of_reflect_neg a 0 fun x ↦ by
        simp only [reflectCoord, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne]; ring
    have heven : ∫ x in U, ((Real.cos (4 * t) - 2) * x 0 ^ 2 - (Real.cos (4 * t) + 2) * x 1 ^ 2) =
        (Real.cos (4 * t) - 2) * ((8 / 3 : ℝ) * a ^ 4) -
          (Real.cos (4 * t) + 2) * ((8 / 3 : ℝ) * a ^ 4) := by
      rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_const_mul, integral_const_mul,
        integral_boxSlab_x0_sq ha.le, integral_boxSlab_x1_sq ha.le]
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      heven, hodd, integral_boxSlab_x0_sq_add_x1_sq ha.le]; ring

private lemma velGrad_eq_of_hasDerivAt {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) {i j : Fin 3} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ v (x + s • (Pi.single j (1 : ℝ) : Vec3)) i) d (0 : ℝ)) :
    velGrad v x i j = d := by
  rw [velGrad_apply]
  have hdiff_i : DifferentiableAt ℝ (fun y ↦ v y i) x := (differentiableAt_pi.mp hv) i
  have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (Pi.single j (1 : ℝ) : Vec3))
      (Pi.single j (1 : ℝ) : Vec3) (0 : ℝ) := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Vec3)).const_add x
  have hdiffx : HasFDerivAt (fun y ↦ v y i) (fderiv ℝ (fun y ↦ v y i) x)
      (x + (0 : ℝ) • (Pi.single j (1 : ℝ) : Vec3)) := by
    rw [zero_smul, add_zero]
    exact hdiff_i.hasFDerivAt
  have hline : HasDerivAt ((fun y ↦ v y i) ∘ fun s : ℝ ↦ x + s • (Pi.single j (1 : ℝ) : Vec3))
      (fderiv ℝ (fun y ↦ v y i) x (Pi.single j (1 : ℝ))) (0 : ℝ) :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiffx hpath
  exact hline.unique hd

private lemma velGrad_at_zero_eq_of_hasDerivAt {v : Vec3 → Vec3}
    (hv : DifferentiableAt ℝ v 0) {i j : Fin 3} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ v (s • (Pi.single j (1 : ℝ) : Vec3)) i) d (0 : ℝ)) :
    velGrad v 0 i j = d :=
  velGrad_eq_of_hasDerivAt hv (by simpa only [zero_add] using hd)

/-- Incompressibility of the symmetric Navier–Stokes velocity field `vel2DExample1Symmetric`:
$\partial_x v_0 + \partial_y v_1 = 0$ everywhere (`lines 756–771`). -/
theorem vel2DExample1Symmetric_div_free (t : ℝ) (x : Vec3) :
    let v := planarExtendVel (vel2DExample1Symmetric t)
    velGrad v x 0 0 + velGrad v x 1 1 = 0 := by
  dsimp only
  let v := planarExtendVel (vel2DExample1Symmetric t)
  have hv_diff : DifferentiableAt ℝ v x := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · change DifferentiableAt ℝ (fun y : Vec3 ↦ (vel2DExample1Symmetric t (y 0) (y 1)).1) x
      simp only [vel2DExample1Symmetric]; fun_prop
    · change DifferentiableAt ℝ (fun y : Vec3 ↦ (vel2DExample1Symmetric t (y 0) (y 1)).2) x
      simp only [vel2DExample1Symmetric]; fun_prop
    · exact differentiableAt_const _
  have h00 : velGrad v x 0 0 = Real.sin (4 * t) + 0.005 * (3 * x 0 ^ 2 - 3 * x 1 ^ 2) := by
    refine velGrad_eq_of_hasDerivAt hv_diff ?_
    have hfun : (fun s : ℝ ↦ v (x + s • Pi.single 0 (1 : ℝ)) 0) = fun s ↦
        Real.sin (4 * t) * (x 0 + s) + (Real.cos (4 * t) + 2) * x 1 +
          0.005 * ((x 0 + s) * ((x 0 + s) ^ 2 - 3 * x 1 ^ 2)) := by
      ext s; simp only [v, planarExtendVel, vel2DExample1Symmetric, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero,
        mul_one, mul_zero, add_zero]
    rw [hfun]
    have hx0 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hd := ((hx0.const_mul (Real.sin (4 * t))).add
      (hasDerivAt_const 0 ((Real.cos (4 * t) + 2) * x 1))).add
      ((hx0.mul ((hx0.pow 2).sub_const (3 * x 1 ^ 2))).const_mul (0.005 : ℝ))
    refine hd.congr_deriv ?_; norm_num; ring
  have h11 : velGrad v x 1 1 = -Real.sin (4 * t) - 0.005 * (3 * x 0 ^ 2 - 3 * x 1 ^ 2) := by
    refine velGrad_eq_of_hasDerivAt hv_diff ?_
    have hfun : (fun s : ℝ ↦ v (x + s • Pi.single 1 (1 : ℝ)) 1) = fun s ↦
        (Real.cos (4 * t) - 2) * x 0 - Real.sin (4 * t) * (x 1 + s) -
          0.005 * ((x 1 + s) * (3 * x 0 ^ 2 - (x 1 + s) ^ 2)) := by
      ext s; simp only [v, planarExtendVel, vel2DExample1Symmetric, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
    rw [hfun]
    have hx1 : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hd := ((hasDerivAt_const 0 ((Real.cos (4 * t) - 2) * x 0)).sub
      (hx1.const_mul (Real.sin (4 * t)))).sub
      ((hx1.mul ((hasDerivAt_const 0 (3 * x 0 ^ 2)).sub (hx1.pow 2))).const_mul (0.005 : ℝ))
    refine hd.congr_deriv ?_; norm_num; ring
  rw [h00, h11]; ring

/-- At $t = 0$, the original symmetric velocity field `vel2DExample1Symmetric` has elliptic-center
planar Jacobian $\begin{pmatrix} 0 & 3 \\ -1 & 0 \end{pmatrix}$ ($\det = 3 > 0$) at the origin,
whereas its deformation velocity $\mathbf{v}_d$ has hyperbolic-saddle planar Jacobian
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\det = -1 < 0$) at the origin (`lines 781–794`). -/
theorem velGrad_vel2DExample1Symmetric_center_to_saddle {a : ℝ} (ha : 0 < a) :
    let μ := planarSlabMeasure (boxDomain2D a)
    let v := planarExtendVel (vel2DExample1Symmetric 0)
    (velGrad v 0 0 0 * velGrad v 0 1 1 - velGrad v 0 0 1 * velGrad v 0 1 0 = 3) ∧
    (velGrad (deformationVel μ v) 0 0 0 * velGrad (deformationVel μ v) 0 1 1 -
      velGrad (deformationVel μ v) 0 0 1 * velGrad (deformationVel μ v) 0 1 0 = -1) := by
  dsimp only
  let μ := planarSlabMeasure (boxDomain2D a)
  let v := planarExtendVel (vel2DExample1Symmetric 0)
  have hv0 : ∀ y : Vec3, v y 0 = (3 : ℝ) * y 1 + 0.005 * (y 0 * (y 0 ^ 2 - 3 * y 1 ^ 2)) := by
    intro y; simp only [v, planarExtendVel, vel2DExample1Symmetric, Matrix.cons_val_zero,
      mul_zero, Real.sin_zero, Real.cos_zero]; ring
  have hv1 : ∀ y : Vec3, v y 1 = -(1 : ℝ) * y 0 - 0.005 * (y 1 * (3 * y 0 ^ 2 - y 1 ^ 2)) := by
    intro y; simp only [v, planarExtendVel, vel2DExample1Symmetric, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, Real.sin_zero, Real.cos_zero]; ring
  have hv_diff : DifferentiableAt ℝ v 0 := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · change DifferentiableAt ℝ (fun y ↦ v y 0) 0; simp_rw [hv0]; fun_prop
    · change DifferentiableAt ℝ (fun y ↦ v y 1) 0; simp_rw [hv1]; fun_prop
    · exact differentiableAt_const _
  have h00 : velGrad v 0 0 0 = 0 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 0) = fun s ↦ 0.005 * s ^ 3 by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul (0.005 : ℝ) using 1; norm_num
  have h01 : velGrad v 0 0 1 = 3 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 0) = fun s ↦ 3 * s by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)
  have h10 : velGrad v 0 1 0 = -1 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 1) = fun s ↦ -1 * s by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-1 : ℝ)
  have h11 : velGrad v 0 1 1 = 0 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 1) = fun s ↦ 0.005 * s ^ 3 by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul (0.005 : ℝ) using 1; norm_num
  refine ⟨by rw [h00, h01, h10, h11]; norm_num, ?_⟩
  rw [velGrad_deformationVel μ hv_diff, optimalAngularVel_vel2DExample1Symmetric ha 0]
  simp only [Matrix.sub_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h00, h01, h10, h11]
  norm_num

/-! ### 4. Example 2 (`eq:2dsystemB`): False-Negative Vortex Flow and Co-Moving Frame -/

/-- Two-dimensional velocity field of Example 2 (`eq:2dsystemB`, lines 808–821). -/
@[expose] noncomputable def vel2DExample2 (t x y : ℝ) : ℝ × ℝ :=
  (Real.sin (4 * t) * x + (Real.cos (4 * t) + 1 / 2) * y - 0.015 * (x ^ 2 - y ^ 2),
   (Real.cos (4 * t) - 1 / 2) * x - Real.sin (4 * t) * y + 0.03 * (x * y))

/-- Unfolding lemma for `vel2DExample2`. -/
lemma vel2DExample2_def (t x y : ℝ) :
    vel2DExample2 t x y =
      (Real.sin (4 * t) * x + (Real.cos (4 * t) + 1 / 2) * y - 0.015 * (x ^ 2 - y ^ 2),
       (Real.cos (4 * t) - 1 / 2) * x - Real.sin (4 * t) * y + 0.03 * (x * y)) := rfl

private lemma vel2DExample2_integral_eq_zero {a : ℝ} (ha : 0 < a) (t : ℝ) (j : Fin 3) :
    ∫ x in planarSlabSet (boxDomain2D a), planarExtendVel (vel2DExample2 t) x j = 0 := by
  let v := planarExtendVel (vel2DExample2 t)
  let U := planarSlabSet (boxDomain2D a)
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  fin_cases j
  · change ∫ x in U, v x 0 = 0
    have hdecomp : (fun x : Vec3 ↦ v x 0) = fun x ↦
        (Real.sin (4 * t) * x 0 + (Real.cos (4 * t) + 1 / 2) * x 1) -
          (0.015 * x 0 ^ 2 - 0.015 * x 1 ^ 2) := by
      ext x; simp [v, planarExtendVel, vel2DExample2]; ring
    have hlin : ∫ x in U, (Real.sin (4 * t) * x 0 + (Real.cos (4 * t) + 1 / 2) * x 1) = 0 := by
      rw [integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_boxSlab_eq_zero_of_reflect_neg a 0 (fun x ↦ by simp [reflectCoord]),
        integral_boxSlab_eq_zero_of_reflect_neg a 1 (fun x ↦ by simp [reflectCoord]), add_zero]
    have hquad : ∫ x in U, (0.015 * x 0 ^ 2 - 0.015 * x 1 ^ 2) = 0 := by
      rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_const_mul, integral_const_mul,
        integral_boxSlab_x0_sq ha.le, integral_boxSlab_x1_sq ha.le, sub_self]
    rw [hdecomp, integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      hlin, hquad, sub_zero]
  · change ∫ x in U, v x 1 = 0
    have hdecomp : (fun x : Vec3 ↦ v x 1) = fun x ↦
        ((Real.cos (4 * t) - 1 / 2) * x 0) +
          (-Real.sin (4 * t) * x 1 + 0.03 * (x 0 * x 1)) := by
      ext x; simp [v, planarExtendVel, vel2DExample2]; ring
    have hx0 : ∫ x in U, (Real.cos (4 * t) - 1 / 2) * x 0 = 0 :=
      integral_boxSlab_eq_zero_of_reflect_neg a 0 fun x ↦ by simp [reflectCoord]
    have hx1 : ∫ x in U, (-Real.sin (4 * t) * x 1 + 0.03 * (x 0 * x 1)) = 0 :=
      integral_boxSlab_eq_zero_of_reflect_neg a 1 fun x ↦ by simp [reflectCoord]; ring
    rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      hx0, hx1, add_zero]
  · change ∫ x in U, v x 2 = 0; dsimp only [v]; simp [planarExtendVel]

private lemma vel2DExample2_continuous (t : ℝ) :
    Continuous (planarExtendVel (vel2DExample2 t)) :=
  continuous_planarExtendVel (by simp only [vel2DExample2]; fun_prop)
    (by simp only [vel2DExample2]; fun_prop)

private lemma meanVel_vel2DExample2 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    meanVel (planarSlabMeasure (boxDomain2D a)) (planarExtendVel (vel2DExample2 t)) = 0 :=
  meanVel_boxSlab_eq_zero (vel2DExample2_continuous t) (vel2DExample2_integral_eq_zero ha t)

/-- Exact optimal rigid-body angular velocity for Example 2 (`eq:2dsystemB`, line 829) on
$[-a, a]^2 \times [-1, 1]$ ($a > 0$): $\boldsymbol{\omega} = (0, 0, -1/2)$ for all $a > 0$ and
$t \in \mathbb{R}$. -/
theorem optimalAngularVel_vel2DExample2 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    optimalAngularVel (planarSlabMeasure (boxDomain2D a)) (planarExtendVel (vel2DExample2 t)) =
      ![0, 0, -(1 / 2 : ℝ)] := by
  let U := planarSlabSet (boxDomain2D a)
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact (boxSlabSet_isCompact a)
  refine boxSlab_optimalAngularVel ha (vel2DExample2_continuous t)
    (vel2DExample2_integral_eq_zero ha t) ?_
  have hdecomp :
      (fun x : Vec3 ↦ x 0 * (vel2DExample2 t (x 0) (x 1)).2 -
        x 1 * (vel2DExample2 t (x 0) (x 1)).1) =
      fun x ↦ ((Real.cos (4 * t) - 1 / 2) * x 0 ^ 2 - (Real.cos (4 * t) + 1 / 2) * x 1 ^ 2) +
        (-2 * Real.sin (4 * t) * (x 0 * x 1) + 0.045 * (x 0 ^ 2 * x 1) - 0.015 * x 1 ^ 3) := by
    ext x; simp only [vel2DExample2]; ring
  have hodd : ∫ x in U, (-2 * Real.sin (4 * t) * (x 0 * x 1) + 0.045 * (x 0 ^ 2 * x 1) -
      0.015 * x 1 ^ 3) = 0 :=
    integral_boxSlab_eq_zero_of_reflect_neg a 1 fun x ↦ by simp [reflectCoord]; ring
  have heven : ∫ x in U, ((Real.cos (4 * t) - 1 / 2) * x 0 ^ 2 -
      (Real.cos (4 * t) + 1 / 2) * x 1 ^ 2) =
      (Real.cos (4 * t) - 1 / 2) * ((8 / 3 : ℝ) * a ^ 4) -
        (Real.cos (4 * t) + 1 / 2) * ((8 / 3 : ℝ) * a ^ 4) := by
    rw [integral_sub (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
      integral_const_mul, integral_const_mul,
      integral_boxSlab_x0_sq ha.le, integral_boxSlab_x1_sq ha.le]
  rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
    heven, hodd, integral_boxSlab_x0_sq_add_x1_sq ha.le]; ring

/-- Explicit co-moving rotation matrix $\mathbf{Q}_{RB}(t) = \mathbf{R}_z(-t/2)$ for Example 2
(`lines 837–840`). -/
@[expose] noncomputable def comovingQRB2DExample2 (t : ℝ) : Mat3 :=
  !![Real.cos (-(1 / 2 : ℝ) * t), -Real.sin (-(1 / 2 : ℝ) * t), 0;
     Real.sin (-(1 / 2 : ℝ) * t), Real.cos (-(1 / 2 : ℝ) * t), 0;
     0, 0, 1]

/-- Unfolding lemma for `comovingQRB2DExample2`. -/
lemma comovingQRB2DExample2_def (t : ℝ) :
    comovingQRB2DExample2 t =
      !![Real.cos (-(1 / 2 : ℝ) * t), -Real.sin (-(1 / 2 : ℝ) * t), 0;
         Real.sin (-(1 / 2 : ℝ) * t), Real.cos (-(1 / 2 : ℝ) * t), 0;
         0, 0, 1] := rfl

/-- Verification that $(\mathbf{Q}_{RB}(t), \mathbf{0})$ with $\mathbf{Q}_{RB}(t) =
\mathbf{R}_z(-t/2)$ solves the co-moving observer system `IsComovingFrame` for Example 2
(`lines 834–842`). -/
theorem isComovingFrame_vel2DExample2 {a : ℝ} (ha : 0 < a) :
    IsComovingFrame (fun _ ↦ planarSlabMeasure (boxDomain2D a))
      (fun t ↦ planarExtendVel (vel2DExample2 t)) comovingQRB2DExample2 (fun _ ↦ 0) 0 := by
  rw [isComovingFrame_def]
  refine ⟨?_, rfl, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;> simp [comovingQRB2DExample2,
    Fin.isValue]
  · rw [optimalAngularVel_vel2DExample2 ha t]
    have hrow : ∀ i : Fin 3, HasDerivAt (fun s : ℝ ↦ comovingQRB2DExample2 s i)
        ((TauCeti.crossProductMatrix ℝ ![0, 0, -(1 / 2 : ℝ)] *
          comovingQRB2DExample2 t) i) t := fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ (2⁻¹ : ℝ) * s) (2⁻¹ : ℝ) t := by
        simpa using (hasDerivAt_id' t).const_mul (2⁻¹ : ℝ)
      fin_cases i <;> fin_cases j <;>
        simp only [comovingQRB2DExample2, one_div, neg_mul, Real.cos_neg, Real.sin_neg,
          neg_neg, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, TauCeti.crossProductMatrix_apply,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.head_fin_const, neg_zero, Matrix.mul_apply, Fin.sum_univ_three, zero_mul,
          mul_neg, zero_add, mul_zero, add_zero, mul_one, Fin.reduceFinMk] <;>
        try exact hasDerivAt_const t _
      · rw [show -(2⁻¹ * Real.sin (2⁻¹ * t)) = -Real.sin (2⁻¹ * t) * 2⁻¹ by ring]
        exact (Real.hasDerivAt_cos (2⁻¹ * t)).comp t harg
      · rw [mul_comm (2⁻¹ : ℝ)]; exact (Real.hasDerivAt_sin (2⁻¹ * t)).comp t harg
      · rw [mul_comm (2⁻¹ : ℝ)]; exact ((Real.hasDerivAt_sin (2⁻¹ * t)).comp t harg).neg
      · rw [show -(2⁻¹ * Real.sin (2⁻¹ * t)) = -Real.sin (2⁻¹ * t) * 2⁻¹ by ring]
        exact (Real.hasDerivAt_cos (2⁻¹ * t)).comp t harg
    exact hasDerivAt_pi.mpr hrow
  · let μ := planarSlabMeasure (boxDomain2D a)
    let v := planarExtendVel (vel2DExample2 t)
    have hzero : TauCeti.crossProductMatrix ℝ (optimalAngularVel μ v) *ᵥ (0 : Vec3) +
        meanVel μ v - TauCeti.crossProductMatrix ℝ (optimalAngularVel μ v) *ᵥ centerOfMass μ =
        0 := by
      dsimp only [μ, v]; rw [centerOfMass_boxSlab, meanVel_vel2DExample2 ha t]; simp
    rw [hzero]; exact hasDerivAt_const t (0 : Vec3)

/-- Uniqueness of the co-moving observer frame for Example 2 (`lines 834–840`): any solution
$(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$ of `IsComovingFrame` at $t_0 = 0$ equals
$(\mathbf{R}_z(-t/2), \mathbf{0})$. -/
theorem isComovingFrame_vel2DExample2_unique {a : ℝ} (ha : 0 < a) {QRB : ℝ → Mat3}
    {bRB : ℝ → Vec3}
    (h : IsComovingFrame (fun _ ↦ planarSlabMeasure (boxDomain2D a))
      (fun t ↦ planarExtendVel (vel2DExample2 t)) QRB bRB 0) :
    QRB = comovingQRB2DExample2 ∧ bRB = fun _ ↦ 0 :=
  isComovingFrame_unique h (isComovingFrame_vel2DExample2 ha)

/-- At $t = 0$, both `vel2DExample2` and its deformation velocity $\mathbf{v}_d$ have
hyperbolic-saddle planar Jacobians at the origin ($\det = -3/4 < 0$ and $\det = -1 < 0$),
confirming that the streamline geometry near $(0, 0)$ is preserved (`lines 825–830`,
Figure 2(a)–(b)). -/
theorem velGrad_vel2DExample2_saddle_preserved {a : ℝ} (ha : 0 < a) :
    let μ := planarSlabMeasure (boxDomain2D a)
    let v := planarExtendVel (vel2DExample2 0)
    (velGrad v 0 0 0 * velGrad v 0 1 1 - velGrad v 0 0 1 * velGrad v 0 1 0 = -(3 / 4 : ℝ)) ∧
    (velGrad (deformationVel μ v) 0 0 0 * velGrad (deformationVel μ v) 0 1 1 -
      velGrad (deformationVel μ v) 0 0 1 * velGrad (deformationVel μ v) 0 1 0 = -1) := by
  dsimp only
  let μ := planarSlabMeasure (boxDomain2D a)
  let v := planarExtendVel (vel2DExample2 0)
  have hv0 : ∀ y : Vec3, v y 0 = (3 / 2 : ℝ) * y 1 - 0.015 * (y 0 ^ 2 - y 1 ^ 2) := by
    intro y
    simp only [v, planarExtendVel, vel2DExample2, Matrix.cons_val_zero, mul_zero,
      Real.sin_zero, Real.cos_zero]
    ring
  have hv1 : ∀ y : Vec3, v y 1 = (1 / 2 : ℝ) * y 0 + 0.03 * (y 0 * y 1) := by
    intro y
    simp only [v, planarExtendVel, vel2DExample2, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero, Real.sin_zero, Real.cos_zero]
    ring
  have hv_diff : DifferentiableAt ℝ v 0 := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · change DifferentiableAt ℝ (fun y ↦ v y 0) 0; simp_rw [hv0]; fun_prop
    · change DifferentiableAt ℝ (fun y ↦ v y 1) 0; simp_rw [hv1]; fun_prop
    · exact differentiableAt_const _
  have h00 : velGrad v 0 0 0 = 0 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 0) = fun s ↦ -0.015 * s ^ 2 by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-0.015 : ℝ) using 1; norm_num
  have h01 : velGrad v 0 0 1 = 3 / 2 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 0) =
        fun s ↦ (3 / 2 : ℝ) * s + 0.015 * s ^ 2 by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (3 / 2 : ℝ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (0.015 : ℝ)) using 1; norm_num
  have h10 : velGrad v 0 1 0 = 1 / 2 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 1) = fun s ↦ (1 / 2 : ℝ) * s by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2 : ℝ)
  have h11 : velGrad v 0 1 1 = 0 := velGrad_at_zero_eq_of_hasDerivAt hv_diff <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 1) = fun _ ↦ 0 by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    exact hasDerivAt_const (0 : ℝ) _
  refine ⟨by rw [h00, h01, h10, h11]; norm_num, ?_⟩
  rw [velGrad_deformationVel μ hv_diff, optimalAngularVel_vel2DExample2 ha 0]
  simp only [Matrix.sub_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h00, h01, h10, h11]
  norm_num

/-! ### 5. Example 3 (`eq:streamfn`): Unsteady Circular Gyre and Boundary Stagnation Points -/

/-- Unit circular disk $U = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$ (`line 883`). -/
@[expose] def diskDomain2D : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- Unfolding lemma for `diskDomain2D`. -/
lemma diskDomain2D_def : diskDomain2D = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := rfl

/-- Stream function $\Psi(\mathbf{x}, t) = (|\mathbf{x}|^2 - 1)(x\sin\omega_s t +
y\cos\omega_s t) - \frac{1}{2}\omega_s|\mathbf{x}|^2$ of Example 3 (`eq:streamfn`, line 881). -/
@[expose] noncomputable def gyreStreamFn (ωs t x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2 - 1) * (x * Real.sin (ωs * t) + y * Real.cos (ωs * t)) -
    (1 / 2 : ℝ) * ωs * (x ^ 2 + y ^ 2)

/-- Unfolding lemma for `gyreStreamFn`. -/
lemma gyreStreamFn_def (ωs t x y : ℝ) :
    gyreStreamFn ωs t x y =
      (x ^ 2 + y ^ 2 - 1) * (x * Real.sin (ωs * t) + y * Real.cos (ωs * t)) -
        (1 / 2 : ℝ) * ωs * (x ^ 2 + y ^ 2) := rfl

/-- Two-dimensional Hamiltonian velocity field $(\partial_y \Psi, -\partial_x \Psi)$ derived from
`gyreStreamFn` (`eq:streamfn`). -/
@[expose] noncomputable def vel2DExample3 (ωs t x y : ℝ) : ℝ × ℝ :=
  ((x ^ 2 + 3 * y ^ 2 - 1) * Real.cos (ωs * t) + 2 * x * y * Real.sin (ωs * t) - ωs * y,
   -(3 * x ^ 2 + y ^ 2 - 1) * Real.sin (ωs * t) - 2 * x * y * Real.cos (ωs * t) + ωs * x)

/-- Unfolding lemma for `vel2DExample3`. -/
lemma vel2DExample3_def (ωs t x y : ℝ) :
    vel2DExample3 ωs t x y =
      ((x ^ 2 + 3 * y ^ 2 - 1) * Real.cos (ωs * t) + 2 * x * y * Real.sin (ωs * t) - ωs * y,
       -(3 * x ^ 2 + y ^ 2 - 1) * Real.sin (ωs * t) - 2 * x * y * Real.cos (ωs * t) + ωs * x) :=
  rfl

/-- The velocity field `vel2DExample3` equals the Hamiltonian symplectic gradient
$(\partial_y \Psi, -\partial_x \Psi)$ of the stream function `gyreStreamFn` (`eq:streamfn`,
line 881). -/
theorem vel2DExample3_eq_symplecticGrad_gyreStreamFn (ωs t x y : ℝ) :
    HasDerivAt (fun y' ↦ gyreStreamFn ωs t x y') (vel2DExample3 ωs t x y).1 y ∧
    HasDerivAt (fun x' ↦ gyreStreamFn ωs t x' y) (-(vel2DExample3 ωs t x y).2) x := by
  refine ⟨?_, ?_⟩
  · have hy :=
      (((((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y)).sub_const 1).mul
        ((hasDerivAt_const y (x * Real.sin (ωs * t))).add
          ((hasDerivAt_id y).mul_const (Real.cos (ωs * t))))).sub
        (((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y)).const_mul
          ((1 / 2 : ℝ) * ωs)))
    refine hy.congr_deriv ?_; simp only [vel2DExample3, Nat.cast_ofNat]; norm_num; ring
  · have hx :=
      (((((hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))).sub_const 1).mul
        (((hasDerivAt_id x).mul_const (Real.sin (ωs * t))).add
          (hasDerivAt_const x (y * Real.cos (ωs * t))))).sub
        (((hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))).const_mul
          ((1 / 2 : ℝ) * ωs)))
    refine hx.congr_deriv ?_; simp only [vel2DExample3, Nat.cast_ofNat]; norm_num; ring

private lemma vel2DExample3_continuous (ωs t : ℝ) :
    Continuous (planarExtendVel (vel2DExample3 ωs t)) :=
  continuous_planarExtendVel (by simp only [vel2DExample3]; fun_prop)
    (by simp only [vel2DExample3]; fun_prop)

private lemma diskDomain2D_measurableSet : MeasurableSet diskDomain2D :=
  (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

private lemma diskSlabSet_isCompact : IsCompact (planarSlabSet diskDomain2D) := by
  have h1 : IsClosed {x : Vec3 | x 0 ^ 2 + x 1 ^ 2 ≤ 1} :=
    isClosed_le (((continuous_apply (0 : Fin 3)).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)) continuous_const
  have h2 : IsClosed {x : Vec3 | x 2 ∈ Set.Icc (-1 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_apply (2 : Fin 3))
  have hsub1 : planarSlabSet diskDomain2D ⊆ planarSlabSet (boxDomain2D 1) := fun x hx ↦ by
    simp only [planarSlabSet, diskDomain2D, boxDomain2D, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Icc] at hx ⊢
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hx.2⟩
  exact (boxSlabSet_isCompact 1).of_isClosed_subset (h1.inter h2) hsub1

private lemma boxSlab_half_subset_diskSlab :
    planarSlabSet (boxDomain2D (1 / 2)) ⊆ planarSlabSet diskDomain2D := fun x hx ↦ by
  simp only [planarSlabSet, diskDomain2D, boxDomain2D, Set.mem_ofPred_eq, Set.mem_prod,
    Set.mem_Icc] at hx ⊢
  exact ⟨by nlinarith [hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2], hx.2⟩

private lemma diskSlabMeasure_pos : 0 < (planarSlabMeasure diskDomain2D).real Set.univ := by
  have hM0 := boxSlabMeasure_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hle : (planarSlabMeasure (boxDomain2D (1 / 2))).real Set.univ ≤
      (planarSlabMeasure diskDomain2D).real Set.univ := by
    rw [planarSlabMeasure_eq_restrict, planarSlabMeasure_eq_restrict]
    simp only [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono diskSlabSet_isCompact.measure_lt_top.ne
      (measure_mono boxSlab_half_subset_diskSlab)
  linarith

private lemma diskSlabMeasure_inertia_posDef :
    (inertiaTensor (planarSlabMeasure diskDomain2D)).PosDef :=
  planarSlab_inertia_posDef_of_sub_box (by norm_num) diskSlabSet_isCompact
    boxSlab_half_subset_diskSlab

private lemma integral_diskSlab_eq_zero_of_reflect_neg (i : Fin 3) {f : Vec3 → ℝ}
    (hf : ∀ x, f (reflectCoord i x) = -f x) :
    ∫ x in planarSlabSet diskDomain2D, f x = 0 := by
  refine integral_restrict_eq_zero_of_reflectCoord_neg
    (planarSlabSet_measurableSet diskDomain2D_measurableSet) i ?_ hf
  ext x
  simp only [Set.mem_preimage, planarSlabSet, diskDomain2D, Set.mem_ofPred_eq, reflectCoord,
    Function.update_apply, Set.mem_Icc]
  fin_cases i
  · simp [Fin.isValue]
  · simp [Fin.isValue]
  · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- Center of mass of the circular disk slab `diskDomain2D × [-1, 1]` vanishes by odd
reflection symmetry. -/
theorem centerOfMass_diskSlab :
    centerOfMass (planarSlabMeasure diskDomain2D) = 0 := by
  let μ := planarSlabMeasure diskDomain2D
  have hμ_eq : μ = volume.restrict (planarSlabSet diskDomain2D) :=
    planarSlabMeasure_eq_restrict diskDomain2D
  have hx : Integrable (fun x : Vec3 ↦ x) μ := by
    rw [hμ_eq]
    exact continuous_id.continuousOn.integrableOn_compact diskSlabSet_isCompact
  ext j
  change (μ.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, x ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hx, hμ_eq]
  simp only [ContinuousLinearMap.proj_apply]
  rw [integral_diskSlab_eq_zero_of_reflect_neg j fun x ↦ by simp [reflectCoord], mul_zero]

private lemma integral_diskSlab_quad_vanish :
    ∫ x in planarSlabSet diskDomain2D, (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) = 0 := by
  let e : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
  have he_apply : ∀ x : Vec3, e x = (x 2, (x 0, x 1)) := fun _ ↦ rfl
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ))
  have hpre : e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ diskDomain2D) = planarSlabSet diskDomain2D := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, he_apply, planarSlabSet, Set.mem_ofPred_eq]
    exact and_comm
  have hfub : ∫ x in planarSlabSet diskDomain2D, (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) =
      ∫ q in Set.Icc (-1 : ℝ) 1 ×ˢ diskDomain2D, (q.2.1 ^ 2 + 3 * q.2.2 ^ 2 - 1) := by
    rw [Measure.volume_eq_prod, ← hmp.map_eq, e.measurableEmbedding.setIntegral_map, hpre]
    refine MeasureTheory.setIntegral_congr_fun
      (planarSlabSet_measurableSet diskDomain2D_measurableSet) fun x _ ↦ by simp [he_apply]
  have hprod : ∫ q in Set.Icc (-1 : ℝ) 1 ×ˢ diskDomain2D, (q.2.1 ^ 2 + 3 * q.2.2 ^ 2 - 1) =
      (2 : ℝ) * (∫ p in diskDomain2D, (p.1 ^ 2 + 3 * p.2 ^ 2 - 1)) := by
    have hm := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ))) (fun _ : ℝ ↦ (1 : ℝ))
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 3 * p.2 ^ 2 - 1) (Set.Icc (-1 : ℝ) 1) diskDomain2D
    simp only [one_mul, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc] at hm
    norm_num at hm; rw [Measure.volume_eq_prod]; exact hm
  let A : Set ℂ := {z : ℂ | (0 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1}
  have hpreC : Complex.measurableEquivRealProd ⁻¹' diskDomain2D = A := by
    ext z
    simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, diskDomain2D,
      Set.mem_ofPred_eq, A, sub_zero, norm_nonneg, true_and]
    rw [← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]; ring_nf
  have hdiskC : ∫ p in diskDomain2D, (p.1 ^ 2 + 3 * p.2 ^ 2 - 1) =
      ∫ z in A, (z.re ^ 2 + 3 * z.im ^ 2 - 1) := by
    rw [← Complex.volume_preserving_equiv_real_prod.map_eq,
      Complex.measurableEquivRealProd.measurableEmbedding.setIntegral_map, hpreC]; rfl
  have hcontA : ContinuousOn (fun z : ℂ ↦ z.re ^ 2 + 3 * z.im ^ 2 - 1) A := by fun_prop
  have hpolar : ∫ z in A, (z.re ^ 2 + 3 * z.im ^ 2 - 1) =
      ∫ r in (0 : ℝ)..1, r • ∫ θ in (-Real.pi)..Real.pi,
        ((circleMap 0 r θ).re ^ 2 + 3 * (circleMap 0 r θ).im ^ 2 - 1) :=
    TauCeti.integral_annulus_eq_integral_circleMap (z₀ := 0) le_rfl zero_le_one hcontA
  have htheta : ∀ r : ℝ, ∫ θ in (-Real.pi)..Real.pi,
      ((circleMap 0 r θ).re ^ 2 + 3 * (circleMap 0 r θ).im ^ 2 - 1) =
      2 * Real.pi * (2 * r ^ 2 - 1) := fun r ↦ by
    have hfun : (fun θ : ℝ ↦ (circleMap 0 r θ).re ^ 2 + 3 * (circleMap 0 r θ).im ^ 2 - 1) =
        fun θ ↦ (r ^ 2 - 1) + 2 * r ^ 2 * Real.sin θ ^ 2 := by
      ext θ
      simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_im]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun θ ↦ 2 * r ^ 2 * Real.sin θ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [smul_eq_mul, Real.sin_neg, Real.sin_pi]; ring
  rw [hfub, hprod, hdiskC, hpolar]
  simp_rw [htheta, smul_eq_mul]
  rw [show (fun r : ℝ ↦ r * (2 * Real.pi * (2 * r ^ 2 - 1))) =
      fun r ↦ (4 * Real.pi) * r ^ 3 - (2 * Real.pi) * r by ext r; ring,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r ↦ (4 * Real.pi) * r ^ 3).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r ↦ (2 * Real.pi) * r).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num; ring

/-- On the unit circular disk $D = \{x_0^2 + x_1^2 \le 1\}$, the mass-weighted mean velocity of
the unsteady gyre `vel2DExample3` (`eq:streamfn`, line 884) vanishes for all $\omega_s, t \in
\mathbb{R}$. -/
theorem meanVel_vel2DExample3 (ωs t : ℝ) :
    meanVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t)) = 0 := by
  let μ := planarSlabMeasure diskDomain2D
  let v := planarExtendVel (vel2DExample3 ωs t)
  let U := planarSlabSet diskDomain2D
  have hμ_eq : μ = volume.restrict U := planarSlabMeasure_eq_restrict diskDomain2D
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact diskSlabSet_isCompact
  have hvInt : Integrable v μ := by
    rw [hμ_eq]
    exact (vel2DExample3_continuous ωs t).continuousOn.integrableOn_compact diskSlabSet_isCompact
  ext j
  change (μ.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, v x ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hvInt, hμ_eq]
  simp only [ContinuousLinearMap.proj_apply]
  have hz : ∫ x in U, v x j = 0 := by
    fin_cases j
    · change ∫ x in U, v x 0 = 0
      have hdecomp : (fun x : Vec3 ↦ v x 0) = fun x ↦
          Real.cos (ωs * t) * (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) +
            (2 * Real.sin (ωs * t) * (x 0 * x 1) - ωs * x 1) := by
        ext x; simp [v, planarExtendVel, vel2DExample3]; ring
      have hodd : ∫ x in U, (2 * Real.sin (ωs * t) * (x 0 * x 1) - ωs * x 1) = 0 :=
        integral_diskSlab_eq_zero_of_reflect_neg 1 fun x ↦ by simp [reflectCoord]; ring
      rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_const_mul, integral_diskSlab_quad_vanish, hodd, mul_zero, add_zero]
    · change ∫ x in U, v x 1 = 0
      have hdecomp : (fun x : Vec3 ↦ v x 1) = fun x ↦
          -Real.sin (ωs * t) * (3 * x 0 ^ 2 + x 1 ^ 2 - 1) +
            (-2 * Real.cos (ωs * t) * (x 0 * x 1) + ωs * x 0) := by
        ext x; simp [v, planarExtendVel, vel2DExample3]; ring
      have hodd : ∫ x in U, (-2 * Real.cos (ωs * t) * (x 0 * x 1) + ωs * x 0) = 0 :=
        integral_diskSlab_eq_zero_of_reflect_neg 0 fun x ↦ by simp [reflectCoord]; ring
      have hswap : ∫ x in U, (3 * x 0 ^ 2 + x 1 ^ 2 - 1) =
          ∫ x in U, (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) := by
        let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
        let sw : Vec3 ≃ᵐ Vec3 := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e
        have hmp01 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ ℝ) e
        have hsw (x : Vec3) : sw x 0 = x 1 ∧ sw x 1 = x 0 ∧ sw x 2 = x 2 :=
          ⟨by simpa [sw, e] using
              MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ) e x 1,
           by simpa [sw, e] using
              MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ) e x 0,
           by simpa [sw, e, show e 2 = 2 by decide] using
              MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ) e x 2⟩
        have hpre01 : sw ⁻¹' U = U := by
          ext x; simp only [Set.mem_preimage, U, planarSlabSet, diskDomain2D, Set.mem_ofPred_eq,
            (hsw x).1, (hsw x).2.1, (hsw x).2.2, add_comm]
        have heq : ∫ x in sw ⁻¹' U, (x 1 ^ 2 + 3 * x 0 ^ 2 - 1) =
            ∫ y in U, (y 0 ^ 2 + 3 * y 1 ^ 2 - 1) := by
          conv_rhs => rw [← hmp01.map_eq]
          rw [sw.measurableEmbedding.setIntegral_map, hpre01]
          refine MeasureTheory.setIntegral_congr_fun
            (planarSlabSet_measurableSet diskDomain2D_measurableSet) fun x _ ↦ by
              rw [(hsw x).1, (hsw x).2.1]
        rw [hpre01] at heq
        simpa only [show (fun x : Vec3 ↦ x 1 ^ 2 + 3 * x 0 ^ 2 - 1) =
          fun x ↦ 3 * x 0 ^ 2 + x 1 ^ 2 - 1 by ext x; ring] using heq
      rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
        integral_const_mul, hswap, integral_diskSlab_quad_vanish, hodd, mul_zero, add_zero]
    · change ∫ x in U, v x 2 = 0; simp [v, planarExtendVel]
  rw [hz, mul_zero]

/-- On the unit circular disk $D = \{x_0^2 + x_1^2 \le 1\}$, the optimal rigid-body angular
velocity of the unsteady gyre `vel2DExample3` (`eq:streamfn`, line 884) recovers
$\boldsymbol{\omega} = (0, 0, \omega_s)$ for all $\omega_s, t \in \mathbb{R}$. -/
theorem optimalAngularVel_vel2DExample3 (ωs t : ℝ) :
    optimalAngularVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t)) =
      ![0, 0, ωs] := by
  let U := planarSlabSet diskDomain2D
  have hint_fn : ∀ (g : Vec3 → ℝ), Continuous g → IntegrableOn g U volume := fun g hg ↦
    hg.continuousOn.integrableOn_compact diskSlabSet_isCompact
  refine planar_optimalAngularVel diskDomain2D_measurableSet diskSlabMeasure_pos
    diskSlabMeasure_inertia_posDef centerOfMass_diskSlab (meanVel_vel2DExample3 ωs t)
    (integrable_cross_planarSlab diskSlabSet_isCompact (vel2DExample3_continuous ωs t)) ?_
  have hdecomp :
      (fun x : Vec3 ↦ x 0 * (vel2DExample3 ωs t (x 0) (x 1)).2 -
        x 1 * (vel2DExample3 ωs t (x 0) (x 1)).1) =
      fun x ↦ ωs * (x 0 ^ 2 + x 1 ^ 2) +
        (-(3 * x 0 ^ 3 + 3 * x 0 * x 1 ^ 2 - x 0) * Real.sin (ωs * t) -
          (3 * x 0 ^ 2 * x 1 + 3 * x 1 ^ 3 - x 1) * Real.cos (ωs * t)) := by
    ext x; simp only [vel2DExample3]; ring
  have hodd1 : ∫ x in U, (-(3 * x 0 ^ 3 + 3 * x 0 * x 1 ^ 2 - x 0) * Real.sin (ωs * t)) = 0 :=
    integral_diskSlab_eq_zero_of_reflect_neg 0 fun x ↦ by simp [reflectCoord]; ring
  have hodd2 : ∫ x in U, (-(3 * x 0 ^ 2 * x 1 + 3 * x 1 ^ 3 - x 1) * Real.cos (ωs * t)) = 0 :=
    integral_diskSlab_eq_zero_of_reflect_neg 1 fun x ↦ by simp [reflectCoord]; ring
  have hodd : ∫ x in U, (-(3 * x 0 ^ 3 + 3 * x 0 * x 1 ^ 2 - x 0) * Real.sin (ωs * t) -
      (3 * x 0 ^ 2 * x 1 + 3 * x 1 ^ 3 - x 1) * Real.cos (ωs * t)) = 0 := by
    rw [show (fun x : Vec3 ↦ -(3 * x 0 ^ 3 + 3 * x 0 * x 1 ^ 2 - x 0) * Real.sin (ωs * t) -
          (3 * x 0 ^ 2 * x 1 + 3 * x 1 ^ 3 - x 1) * Real.cos (ωs * t)) =
        fun x ↦ (-(3 * x 0 ^ 3 + 3 * x 0 * x 1 ^ 2 - x 0) * Real.sin (ωs * t)) +
          (-(3 * x 0 ^ 2 * x 1 + 3 * x 1 ^ 3 - x 1) * Real.cos (ωs * t)) by ext x; ring,
      integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)), hodd1, hodd2, add_zero]
  rw [hdecomp, integral_add (hint_fn _ (by fun_prop)) (hint_fn _ (by fun_prop)),
    integral_const_mul, hodd, add_zero]

/-- Exact deformation velocity of `vel2DExample3` on the circular tank `diskDomain2D`:
$\mathbf{v}_d(\mathbf{x}) = \mathbf{v}(\mathbf{x}) - (0, 0, \omega_s)^T \times \mathbf{x}$. -/
theorem deformationVel_vel2DExample3 (ωs t : ℝ) (x : Vec3) :
    deformationVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t)) x =
      planarExtendVel (vel2DExample3 ωs t) x - rigidBodyVel 0 0 ![0, 0, ωs] x := by
  rw [deformationVel_def, optimalRigidBodyVel_def, centerOfMass_diskSlab,
    meanVel_vel2DExample3, optimalAngularVel_vel2DExample3]

/-- Along the circular tank boundary $x_0^2 + x_1^2 = 1$ ($x_2 = 0$), the deformation velocity
$\mathbf{v}_d$ of `vel2DExample3` on `diskDomain2D` vanishes at and only at the two diametrically
opposite stagnation points $\pm(-\cos(\omega_s t), \sin(\omega_s t), 0)$, whereas the original
velocity field $\mathbf{v}$ has no boundary stagnation points whenever $|\omega_s| > 2$
(`lines 869–890`, Figure 3). -/
theorem deformationVel_vel2DExample3_boundary_stagnation (ωs t : ℝ) :
    let vd :=
      deformationVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t))
    let pPlus : Vec3 := ![-Real.cos (ωs * t), Real.sin (ωs * t), 0]
    let pMinus : Vec3 := ![Real.cos (ωs * t), -Real.sin (ωs * t), 0]
    ((pPlus 0, pPlus 1) ∈ diskDomain2D ∧ pPlus 0 ^ 2 + pPlus 1 ^ 2 = 1 ∧ vd pPlus = 0) ∧
    ((pMinus 0, pMinus 1) ∈ diskDomain2D ∧ pMinus 0 ^ 2 + pMinus 1 ^ 2 = 1 ∧ vd pMinus = 0) ∧
    (∀ x : Vec3, x 2 = 0 → x 0 ^ 2 + x 1 ^ 2 = 1 → (vd x = 0 ↔ x = pPlus ∨ x = pMinus)) ∧
    (∀ x : Vec3, x 0 ^ 2 + x 1 ^ 2 = 1 → 2 < |ωs| →
      planarExtendVel (vel2DExample3 ωs t) x ≠ 0) := by
  dsimp only
  have hpPlus_unit : (-Real.cos (ωs * t)) ^ 2 + (Real.sin (ωs * t)) ^ 2 = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (ωs * t)]
  have hpMinus_unit : (Real.cos (ωs * t)) ^ 2 + (-Real.sin (ωs * t)) ^ 2 = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (ωs * t)]
  have hvd_bdry : ∀ x : Vec3, x 2 = 0 → x 0 ^ 2 + x 1 ^ 2 = 1 →
      deformationVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t)) x =
        ![2 * x 1 * (x 1 * Real.cos (ωs * t) + x 0 * Real.sin (ωs * t)),
          -2 * x 0 * (x 1 * Real.cos (ωs * t) + x 0 * Real.sin (ωs * t)), 0] := by
    intro x hx2 hx
    rw [deformationVel_vel2DExample3]; ext i; fin_cases i
    · change (planarExtendVel (vel2DExample3 ωs t) x - rigidBodyVel 0 0 ![0, 0, ωs] x) 0 = _
      simp [planarExtendVel, vel2DExample3, rigidBodyVel_def, cross_apply]
      linear_combination (Real.cos (ωs * t)) * hx
    · change (planarExtendVel (vel2DExample3 ωs t) x - rigidBodyVel 0 0 ![0, 0, ωs] x) 1 = _
      simp [planarExtendVel, vel2DExample3, rigidBodyVel_def, cross_apply]
      linear_combination -(Real.sin (ωs * t)) * hx
    · change (planarExtendVel (vel2DExample3 ωs t) x - rigidBodyVel 0 0 ![0, 0, ωs] x) 2 = 0
      simp [planarExtendVel, rigidBodyVel_def, cross_apply]
  have hpPlus_zero :
      deformationVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t))
        ![-Real.cos (ωs * t), Real.sin (ωs * t), 0] = 0 := by
    rw [hvd_bdry _ rfl hpPlus_unit]; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]; ring
    · rfl
  have hpMinus_zero :
      deformationVel (planarSlabMeasure diskDomain2D) (planarExtendVel (vel2DExample3 ωs t))
        ![Real.cos (ωs * t), -Real.sin (ωs * t), 0] = 0 := by
    rw [hvd_bdry _ rfl hpMinus_unit]; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]; ring
    · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]; ring
    · rfl
  refine ⟨⟨by simp [diskDomain2D], hpPlus_unit, hpPlus_zero⟩,
    ⟨by simp [diskDomain2D], hpMinus_unit, hpMinus_zero⟩, ?_, ?_⟩
  · intro x hx2 hx
    constructor
    · intro hvd
      rw [hvd_bdry x hx2 hx] at hvd
      let c := x 1 * Real.cos (ωs * t) + x 0 * Real.sin (ωs * t)
      let s := x 0 * Real.cos (ωs * t) - x 1 * Real.sin (ωs * t)
      have h0 : 2 * x 1 * c = 0 := by simpa [c] using congr_fun hvd 0
      have h1 : -2 * x 0 * c = 0 := by simpa [c] using congr_fun hvd 1
      have hc0 : c = 0 := by
        by_contra hne
        have hx1 : x 1 = 0 := by
          rcases mul_eq_zero.mp h0 with h2x1 | hc
          · linarith [(mul_eq_zero.mp h2x1).resolve_left (by norm_num)]
          · exact absurd hc hne
        have hx0 : x 0 = 0 := by
          rcases mul_eq_zero.mp h1 with h2x0 | hc
          · linarith [(mul_eq_zero.mp h2x0).resolve_left (by norm_num)]
          · exact absurd hc hne
        rw [hx0, hx1] at hx; norm_num at hx
      have hid : c ^ 2 + s ^ 2 =
          (x 0 ^ 2 + x 1 ^ 2) * (Real.cos (ωs * t) ^ 2 + Real.sin (ωs * t) ^ 2) := by
        dsimp only [c, s]; ring
      rw [hc0, hx, Real.cos_sq_add_sin_sq] at hid
      have hs_sq : s ^ 2 = 1 := by linarith
      have hx0_s : x 0 = s * Real.cos (ωs * t) := by
        dsimp only [c, s] at hc0 ⊢
        linear_combination Real.sin (ωs * t) * hc0 - x 0 * Real.cos_sq_add_sin_sq (ωs * t)
      have hx1_s : x 1 = -s * Real.sin (ωs * t) := by
        dsimp only [c, s] at hc0 ⊢
        linear_combination Real.cos (ωs * t) * hc0 - x 1 * Real.cos_sq_add_sin_sq (ωs * t)
      rcases sq_eq_one_iff.mp hs_sq with hs1 | hs1
      · right; ext i; fin_cases i <;> simp [hx0_s, hx1_s, hs1, hx2]
      · left; ext i; fin_cases i <;> simp [hx0_s, hx1_s, hs1, hx2]
    · rintro (rfl | rfl)
      · exact hpPlus_zero
      · exact hpMinus_zero
  · intro x hx hωs hv0
    have hv0_0 : (planarExtendVel (vel2DExample3 ωs t) x) 0 = 0 := congr_fun hv0 0
    have hv0_1 : (planarExtendVel (vel2DExample3 ωs t) x) 1 = 0 := congr_fun hv0 1
    simp only [planarExtendVel, vel2DExample3, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv0_0 hv0_1
    let c := x 1 * Real.cos (ωs * t) + x 0 * Real.sin (ωs * t)
    have heq0 : x 1 * (2 * c - ωs) = 0 := by
      dsimp only [c]; linear_combination hv0_0 - Real.cos (ωs * t) * hx
    have heq1 : x 0 * (2 * c - ωs) = 0 := by
      dsimp only [c]; linear_combination -hv0_1 - Real.sin (ωs * t) * hx
    have h2c : 2 * c - ωs = 0 := by
      by_contra hne
      have hx1 : x 1 = 0 := (mul_eq_zero.mp heq0).resolve_right hne
      have hx0 : x 0 = 0 := (mul_eq_zero.mp heq1).resolve_right hne
      rw [hx0, hx1] at hx; norm_num at hx
    have hc_bound : |c| ≤ 1 := by
      have hsq : c ^ 2 ≤ 1 := by
        have hid : c ^ 2 + (x 0 * Real.cos (ωs * t) - x 1 * Real.sin (ωs * t)) ^ 2 =
            (x 0 ^ 2 + x 1 ^ 2) * (Real.cos (ωs * t) ^ 2 + Real.sin (ωs * t) ^ 2) := by
          dsimp only [c]; ring
        rw [hx, Real.cos_sq_add_sin_sq] at hid
        nlinarith [sq_nonneg (x 0 * Real.cos (ωs * t) - x 1 * Real.sin (ωs * t))]
      nlinarith [abs_nonneg c, sq_abs c]
    have habs : |ωs| ≤ 2 := by
      rw [show ωs = 2 * c by linarith, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith

/-- Figure 3(a)–(b) (`lines 870–898`): at $t = \pi/10$ and $\omega_s = 4$, the original gyre
velocity `vel2DExample3` has an interior stagnation point and zero boundary stagnation points,
whereas its deformation velocity $\mathbf{v}_d$ has the two diametrically opposite boundary
stagnation points `pPlus` and `pMinus`. -/
theorem vel2DExample3_interior_stagnation :
    let v := planarExtendVel (vel2DExample3 4 (Real.pi / 10))
    let vd := deformationVel (planarSlabMeasure diskDomain2D) v
    let pPlus : Vec3 := ![-Real.cos (4 * (Real.pi / 10)), Real.sin (4 * (Real.pi / 10)), 0]
    let pMinus : Vec3 := ![Real.cos (4 * (Real.pi / 10)), -Real.sin (4 * (Real.pi / 10)), 0]
    (∃ x : Vec3, x 0 ^ 2 + x 1 ^ 2 < 1 ∧ x 2 = 0 ∧ v x = 0) ∧
    (∀ x : Vec3, x 0 ^ 2 + x 1 ^ 2 = 1 → v x ≠ 0) ∧
    (∀ x : Vec3, x 2 = 0 → x 0 ^ 2 + x 1 ^ 2 = 1 → (vd x = 0 ↔ x = pPlus ∨ x = pMinus)) := by
  dsimp only
  obtain ⟨_, _, hbdry_vd, hbdry_v⟩ :=
    deformationVel_vel2DExample3_boundary_stagnation 4 (Real.pi / 10)
  refine ⟨?_, fun x hx ↦ hbdry_v x hx (by norm_num), hbdry_vd⟩
  let θ : ℝ := 4 * (Real.pi / 10)
  let w : ℝ := (2 - Real.sqrt 7) / 3
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hgt : (2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hw2 : w ^ 2 < 1 := by dsimp only [w]; nlinarith
  have hpoly : 3 * w ^ 2 - 4 * w - 1 = 0 := by dsimp only [w]; nlinarith
  refine ⟨![w * Real.sin θ, w * Real.cos θ, 0], ?_, rfl, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm : (w * Real.sin θ) ^ 2 + (w * Real.cos θ) ^ 2 = w ^ 2 := by
      linear_combination w ^ 2 * Real.cos_sq_add_sin_sq θ
    linarith
  · ext i; fin_cases i
    · simp only [planarExtendVel, vel2DExample3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]
      change ((w * Real.sin θ) ^ 2 + 3 * (w * Real.cos θ) ^ 2 - 1) * Real.cos θ +
          2 * (w * Real.sin θ) * (w * Real.cos θ) * Real.sin θ - 4 * (w * Real.cos θ) = 0
      calc
        ((w * Real.sin θ) ^ 2 + 3 * (w * Real.cos θ) ^ 2 - 1) * Real.cos θ +
            2 * (w * Real.sin θ) * (w * Real.cos θ) * Real.sin θ - 4 * (w * Real.cos θ)
          = Real.cos θ * (3 * w ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 4 * w - 1) := by ring
        _ = Real.cos θ * (3 * w ^ 2 - 4 * w - 1) := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = 0 := by rw [hpoly, mul_zero]
    · simp only [planarExtendVel, vel2DExample3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply]
      change -(3 * (w * Real.sin θ) ^ 2 + (w * Real.cos θ) ^ 2 - 1) * Real.sin θ -
          2 * (w * Real.sin θ) * (w * Real.cos θ) * Real.cos θ + 4 * (w * Real.sin θ) = 0
      calc
        -(3 * (w * Real.sin θ) ^ 2 + (w * Real.cos θ) ^ 2 - 1) * Real.sin θ -
            2 * (w * Real.sin θ) * (w * Real.cos θ) * Real.cos θ + 4 * (w * Real.sin θ)
          = -Real.sin θ * (3 * w ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 4 * w - 1) := by ring
        _ = -Real.sin θ * (3 * w ^ 2 - 4 * w - 1) := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = 0 := by rw [hpoly, mul_zero]
    · rfl

end Papers.arxiv_2212_06617
