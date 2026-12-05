/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaratheodoryPropagator
public import Papers.arxiv_2212_05308.PeriodicLinear
public import Papers.arxiv_2212_05308.PoincareGeometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Extended Homogeneous Control System and Induced Flows on the Poincaré Sphere

Formalizes the dynamical core of Section 5 (and the state-space gnomonic projection used in
Section 7) of Colonius, Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean axioms:

1. **Extended homogeneous linear system** (`\eqref{ext}`): block operators `extendedA`,
   `extendedBCol`, and `extendedGen` on `EuclideanSpace ℝ (Fin (d + 1))`, block sum identities,
   local integrability for `A ∈ L¹_loc` and `B, u ∈ L^∞`, explicit propagator action on
   `poincareLift d x₀ z₀`, specializations at `z₀ = 1` (`controlTrajectory`) and `z₀ = 0`
   (`ODE.l1LinearPropagator`), and nonvanishing away from the origin.
2. **Induced control system on `PoincareSphere d`** (`\eqref{5.3}`): tangent vector field
   `poincareVectorField`, exact coordinate decomposition `poincareVectorField_poincareLift`,
   projected trajectory `poincareTrajectory`, cocycle and period-shift laws, global Carathéodory
   ODE existence and uniqueness on `PoincareSphere d`, forward/backward invariance of
   `poincareEquator d` and `poincareUpperHemisphere d`, restricted trajectory
   `poincareUpperTrajectory`, and gnomonic conjugacy intertwining with `controlTrajectory`.
3. **Induced homogeneous equation on `S^{d-1}`** (`\eqref{hom_S}`): vector field
   `sphereHomVectorField`, trajectory `sphereHomTrajectory`, global Carathéodory ODE existence
   and uniqueness on `Metric.sphere 0 1`, period-shift invariance, autonomized skew-product flow
   `sphereSkewFlow`, and control-independent equator intertwining (`Proposition 5.2`).

## Main declarations

- `Papers.arxiv_2212_05308.extendedA`, `Papers.arxiv_2212_05308.extendedBCol`,
  `Papers.arxiv_2212_05308.extendedGen`,
  `Papers.arxiv_2212_05308.extendedA_add_sum_extendedBCol`,
  `Papers.arxiv_2212_05308.locallyIntegrable_extendedGen`,
  `Papers.arxiv_2212_05308.l1LinearPropagator_extendedGen_poincareLift`
- `Papers.arxiv_2212_05308.poincareVectorField`,
  `Papers.arxiv_2212_05308.poincareVectorField_poincareLift`,
  `Papers.arxiv_2212_05308.poincareTrajectory`,
  `Papers.arxiv_2212_05308.eq_poincareTrajectory_iff_ae_hasDerivAt`,
  `Papers.arxiv_2212_05308.existsUnique_ae_hasDerivAt_poincareTrajectory`,
  `Papers.arxiv_2212_05308.poincareTrajectory_mem_equator_iff`,
  `Papers.arxiv_2212_05308.poincareTrajectory_mem_upperHemisphere_iff`
- `Papers.arxiv_2212_05308.poincareUpperTrajectory`,
  `Papers.arxiv_2212_05308.poincareUpperTrajectory_poincarePointHomeomorph`,
  `Papers.arxiv_2212_05308.poincareHomeomorph_intertwine`
- `Papers.arxiv_2212_05308.sphereHomVectorField`,
  `Papers.arxiv_2212_05308.sphereHomTrajectory`,
  `Papers.arxiv_2212_05308.eq_sphereHomTrajectory_iff_ae_hasDerivAt`,
  `Papers.arxiv_2212_05308.existsUnique_ae_hasDerivAt_sphereHomTrajectory`,
  `Papers.arxiv_2212_05308.poincareTrajectory_equatorPointHomeomorph`,
  `Papers.arxiv_2212_05308.sphereSkewFlow`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 5 (`lines 1370–1426`, `\eqref{ext}`): `extendedA`, `extendedBCol`, `extendedGen`,
    `sum_extendedBCol_apply`, `extendedA_add_sum_extendedBCol`,
    `l1LinearPropagator_extendedGen_poincareLift`,
    `l1LinearPropagator_extendedGen_poincareLift_one`.
  - Section 5 (`lines 1427–1545`, `\eqref{5.3}`): `poincareVectorField`,
    `poincareVectorField_eq_radial_decomp`, `poincareVectorField_poincareLift`,
    `poincareTrajectory`, `eq_poincareTrajectory_iff_ae_hasDerivAt`,
    `existsUnique_ae_hasDerivAt_poincareTrajectory`.
  - Section 5 (`lines 1555–1575`, `\eqref{hom_S}`): `poincareTrajectory_mem_equator_iff`,
    `poincareTrajectory_mem_upperHemisphere_iff`, `sphereHomVectorField`,
    `poincareVectorField_poincareLift_zero`, `sphereHomTrajectory`,
    `eq_sphereHomTrajectory_iff_ae_hasDerivAt`,
    `existsUnique_ae_hasDerivAt_sphereHomTrajectory`, `sphereSkewFlow`.
  - Section 5, Proposition 5.2 (, `lines 1596–1642`) & Section 7
    (`lines 2227–2237`): `poincareUpperTrajectory`,
    `poincareUpperTrajectory_poincarePointHomeomorph`,
    `poincareTrajectory_poincarePointHomeomorph`,
    `poincarePointHomeomorph_symm_poincareUpperTrajectory`, `poincareHomeomorph_intertwine`,
    `poincareTrajectory_equatorPointHomeomorph`,
    `poincareEquatorTrajectory_equatorPointHomeomorph`, `equatorHomeomorph_sphereSkewFlow_coe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Topology

/-! ### Private foundation: sphere-projected linear Carathéodory ODEs -/

section SphereProjectedLinear

private noncomputable def sphereNormalize {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s₀ : Metric.sphere (0 : H) 1) (w : H) : Metric.sphere (0 : H) 1 := by
  classical
  exact if hw : w = 0 then s₀ else ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

private lemma coe_sphereNormalize_of_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s₀ : Metric.sphere (0 : H) 1) {w : H} (hw : w ≠ 0) :
    (sphereNormalize s₀ w : H) = ‖w‖⁻¹ • w := by
  classical simp [sphereNormalize, hw]

private lemma sphereNormalize_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s₀ : Metric.sphere (0 : H) 1) : sphereNormalize s₀ s₀.1 = s₀ := by
  classical
  apply Subtype.ext
  by_cases h : (s₀ : H) = 0 <;> simp [sphereNormalize, h, norm_eq_of_mem_sphere s₀]

private lemma sphereNormalize_smul_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s₀ s₁ : Metric.sphere (0 : H) 1) {c : ℝ} (hc : 0 < c) {w : H} (hw : w ≠ 0) :
    sphereNormalize s₀ (c • w) = sphereNormalize s₁ w := by
  apply Subtype.ext
  rw [coe_sphereNormalize_of_ne_zero s₀ (smul_ne_zero hc.ne' hw),
    coe_sphereNormalize_of_ne_zero s₁ hw, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private lemma l1LinearPropagator_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → E →L[ℝ] E} (hG : LocallyIntegrable G volume)
    (t t₀ : ℝ) {w₀ : E} (hw₀ : w₀ ≠ 0) :
    ODE.l1LinearPropagator G t t₀ w₀ ≠ 0 := fun h0 ↦
  hw₀ (by simpa [h0] using (DFunLike.congr_fun (ODE.l1LinearPropagator_inv hG t₀ t) w₀).symm)

private lemma sphere_mem_ne_zero {H : Type*} [NormedAddCommGroup H]
    (s₀ : Metric.sphere (0 : H) 1) : (s₀ : H) ≠ 0 := fun h0 ↦ by
  have hn : ‖(s₀ : H)‖ = 1 := norm_eq_of_mem_sphere s₀
  simp [h0] at hn

private noncomputable def projVF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : ℝ → H →L[ℝ] H) (t : ℝ) (w : H) : H :=
  G t w - ⟪w, G t w⟫_ℝ • w

private lemma norm_projVF_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {w₁ w₂ : H} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    ‖(T w₁ - ⟪w₁, T w₁⟫_ℝ • w₁) - (T w₂ - ⟪w₂, T w₂⟫_ℝ • w₂)‖ ≤ 4 * ‖T‖ * ‖w₁ - w₂‖ := by
  have hdecomp : (T w₁ - ⟪w₁, T w₁⟫_ℝ • w₁) - (T w₂ - ⟪w₂, T w₂⟫_ℝ • w₂) =
      T (w₁ - w₂) - ⟪w₁ - w₂, T w₁⟫_ℝ • w₁ - ⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁ -
        ⟪w₂, T w₂⟫_ℝ • (w₁ - w₂) := by
    simp only [map_sub, inner_sub_left, inner_sub_right, sub_smul, smul_sub]; abel
  have h1 : ‖T (w₁ - w₂)‖ ≤ ‖T‖ * ‖w₁ - w₂‖ := T.le_opNorm (w₁ - w₂)
  have h2 : ‖⟪w₁ - w₂, T w₁⟫_ℝ • w₁‖ ≤ ‖T‖ * ‖w₁ - w₂‖ := by
    rw [norm_smul, hw₁, mul_one, Real.norm_eq_abs]
    have hcs := (abs_real_inner_le_norm (w₁ - w₂) (T w₁)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm w₁) (norm_nonneg _))
    rwa [hw₁, mul_one, mul_comm] at hcs
  have h3 : ‖⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁‖ ≤ ‖T‖ * ‖w₁ - w₂‖ := by
    rw [norm_smul, hw₁, mul_one, Real.norm_eq_abs]
    have hcs := (abs_real_inner_le_norm w₂ (T (w₁ - w₂))).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm (w₁ - w₂)) (norm_nonneg _))
    rwa [hw₂, one_mul] at hcs
  have h4 : ‖⟪w₂, T w₂⟫_ℝ • (w₁ - w₂)‖ ≤ ‖T‖ * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hcs := (abs_real_inner_le_norm w₂ (T w₂)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm w₂) (norm_nonneg _))
    rwa [hw₂, one_mul, mul_one] at hcs
  rw [hdecomp]
  calc ‖T (w₁ - w₂) - ⟪w₁ - w₂, T w₁⟫_ℝ • w₁ - ⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁ -
        ⟪w₂, T w₂⟫_ℝ • (w₁ - w₂)‖
      ≤ ‖T (w₁ - w₂) - ⟪w₁ - w₂, T w₁⟫_ℝ • w₁ - ⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁‖ +
          ‖⟪w₂, T w₂⟫_ℝ • (w₁ - w₂)‖ := norm_sub_le _ _
    _ ≤ ‖T (w₁ - w₂) - ⟪w₁ - w₂, T w₁⟫_ℝ • w₁‖ + ‖⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁‖ +
          ‖⟪w₂, T w₂⟫_ℝ • (w₁ - w₂)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖T (w₁ - w₂)‖ + ‖⟪w₁ - w₂, T w₁⟫_ℝ • w₁‖ + ‖⟪w₂, T (w₁ - w₂)⟫_ℝ • w₁‖ +
          ‖⟪w₂, T w₂⟫_ℝ • (w₁ - w₂)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 4 * ‖T‖ * ‖w₁ - w₂‖ := by linarith

private lemma hasDerivAt_norm_inv_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ℝ → H} {v : H} {t : ℝ} (hw' : HasDerivAt w v t) (hw_ne : w t ≠ 0) :
    HasDerivAt (fun τ ↦ ‖w τ‖⁻¹ • w τ)
      (‖w t‖⁻¹ • v - ⟪‖w t‖⁻¹ • w t, ‖w t‖⁻¹ • v⟫_ℝ • (‖w t‖⁻¹ • w t)) t := by
  have hr_pos : 0 < ‖w t‖ := norm_pos_iff.mpr hw_ne
  have hr_ne : ‖w t‖ ≠ 0 := hr_pos.ne'
  have hinner : HasDerivAt (fun τ ↦ ⟪w τ, w τ⟫_ℝ) (2 * ⟪w t, v⟫_ℝ) t :=
    (hw'.inner ℝ hw').congr_deriv (by rw [real_inner_comm v (w t), two_mul])
  have hsq_ne : ⟪w t, w t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hr_ne
  have hnorm_eq : (fun τ ↦ Real.sqrt ⟪w τ, w τ⟫_ℝ) = fun τ ↦ ‖w τ‖ := by
    ext τ; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : HasDerivAt (fun τ ↦ ‖w τ‖) (⟪w t, v⟫_ℝ / ‖w t‖) t := by
    rw [← hnorm_eq]
    refine (hinner.sqrt hsq_ne).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hr_pos.le]; field_simp [hr_ne]
  refine ((hnorm.inv hr_ne).smul hw').congr_deriv ?_
  dsimp only [Pi.inv_apply]
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, smul_smul]
  have hscalar : -(⟪w t, v⟫_ℝ / ‖w t‖) / ‖w t‖ ^ 2 =
      -(‖w t‖⁻¹ * (‖w t‖⁻¹ * ⟪w t, v⟫_ℝ) * ‖w t‖⁻¹) := by field_simp [hr_ne]
  rw [hscalar, neg_smul]; abel

private lemma sphereNormalize_propagator_ac_and_ae_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {G : ℝ → H →L[ℝ] H} (hG : LocallyIntegrable G volume)
    (t₀ : ℝ) (s₀ : Metric.sphere (0 : H) 1) (a b : ℝ) :
    let y : ℝ → Metric.sphere (0 : H) 1 :=
      fun t ↦ sphereNormalize s₀ (ODE.l1LinearPropagator G t t₀ s₀.1)
    AbsolutelyContinuousOnInterval (fun t ↦ (y t : H)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (y τ : H)) (projVF G t (y t)) t := by
  intro y
  let w : ℝ → H := fun t ↦ ODE.l1LinearPropagator G t t₀ s₀.1
  let ev : (H →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H s₀.1
  have hw_ne : ∀ t, w t ≠ 0 := fun t ↦ l1LinearPropagator_ne_zero hG t t₀ (sphere_mem_ne_zero s₀)
  have hy_eq : (fun t ↦ (y t : H)) = fun t ↦ ‖w t‖⁻¹ • w t :=
    funext fun t ↦ coe_sphereNormalize_of_ne_zero s₀ (hw_ne t)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    ev.lipschitzWith.comp_absolutelyContinuousOnInterval
      (ODE.absolutelyContinuousOnInterval_l1LinearPropagator_of_locallyIntegrable hG t₀ a b)
  have hinv_ac : AbsolutelyContinuousOnInterval (fun t ↦ (‖w t‖)⁻¹) a b :=
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hw_ac).inv
      fun t _ ↦ norm_ne_zero_iff.mpr (hw_ne t)
  refine ⟨hy_eq ▸ (hinv_ac.prodMk hw_ac).comp_of_contDiffAt (φ := fun p : ℝ × H ↦ p.1 • p.2)
    fun _ _ ↦ contDiff_smul.contDiffAt, ?_⟩
  filter_upwards [ODE.ae_hasDerivAt_l1LinearPropagator_of_locallyIntegrable hG t₀ a b] with t ht
  have hw' : HasDerivAt w (G t (w t)) t := ev.hasFDerivAt.comp_hasDerivAt t ht
  have hd := hasDerivAt_norm_inv_smul hw' (hw_ne t)
  have hy_t : (y t : H) = ‖w t‖⁻¹ • w t := congrFun hy_eq t
  rw [hy_eq]; simpa only [projVF, hy_t, map_smul] using hd

private lemma eq_of_sphere_caratheodory
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {G : ℝ → H →L[ℝ] H} (hG : LocallyIntegrable G volume)
    (t₀ : ℝ) {y₁ y₂ : ℝ → Metric.sphere (0 : H) 1} (h₀ : y₁ t₀ = y₂ t₀)
    (hy₁_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun t ↦ (y₁ t : H)) a b)
    (hy₂_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun t ↦ (y₂ t : H)) a b)
    (hy₁_d : ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ (y₁ τ : H)) (projVF G t (y₁ t)) t)
    (hy₂_d : ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ (y₂ τ : H)) (projVF G t (y₂ t)) t) :
    y₁ = y₂ := by
  let z : ℝ → H := fun t ↦ (y₁ t : H) - (y₂ t : H)
  let V : ℝ → H := fun t ↦ projVF G t (y₁ t) - projVF G t (y₂ t)
  let k : ℝ → ℝ := fun t ↦ 4 * ‖G t‖
  have hzt₀ : z t₀ = 0 := sub_eq_zero.mpr (congrArg Subtype.val h₀)
  have hV_le : ∀ s, ‖V s‖ ≤ k s * ‖z s‖ := fun s ↦
    norm_projVF_sub_le (G s) (norm_eq_of_mem_sphere (y₁ s)) (norm_eq_of_mem_sphere (y₂ s))
  have hz_ac : ∀ a b, AbsolutelyContinuousOnInterval z a b := fun a b ↦
    (hy₁_ac a b).sub (hy₂_ac a b)
  have hz_d : ∀ a b, ∀ᵐ s, s ∈ uIoc a b → HasDerivAt z (V s) s := fun a b ↦ by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp (hy₁_d (min a b) (max a b))
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp (hy₂_d (min a b) (max a b))
    filter_upwards [h1, h2] with s hs1 hs2 hs_mem
    exact (hs1 (uIoc_subset_uIcc hs_mem)).sub (hs2 (uIoc_subset_uIcc hs_mem))
  have hmul_int : ∀ a b, IntegrableOn k (Icc a b) → ContinuousOn (fun s ↦ ‖z s‖) (Icc a b) →
      IntegrableOn (fun s ↦ k s * ‖z s‖) (Icc a b) := fun a b hk hz_c ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_c
    refine (hk.norm.mul_const (max M 0)).mono'
      (hk.aestronglyMeasurable.mul (hz_c.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hzs : ‖z s‖ ≤ max M 0 := by
      have hMs := hM s hs
      rw [Real.norm_of_nonneg (norm_nonneg (z s))] at hMs
      exact hMs.trans (le_max_left M 0)
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (z s))]
    exact mul_le_mul_of_nonneg_left hzs (norm_nonneg (k s))
  ext1 t; apply Subtype.ext
  suffices hz0 : ‖z t‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp hz0)
  rcases le_total t₀ t with ht | ht
  · have hu_cont : ContinuousOn (fun s ↦ ‖z s‖) (Icc t₀ t) :=
      continuous_norm.comp_continuousOn (uIcc_of_le ht ▸ (hz_ac t₀ t).continuousOn)
    have hk_int : IntegrableOn k (Icc t₀ t) :=
      ((hG.integrableOn_isCompact isCompact_Icc).norm).const_mul 4
    have hku_int := hmul_int t₀ t hk_int hu_cont
    have hle : ∀ r ∈ Icc t₀ t, ‖z r‖ ≤ 0 + ∫ s in t₀..r, k s * ‖z s‖ := fun r hr ↦ by
      rw [zero_add]
      have hftc := (hz_ac t₀ r).integral_eq_sub_of_ae_hasDerivAt (hz_d t₀ r)
      rw [hzt₀, sub_zero] at hftc; rw [← hftc]
      exact (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        (intervalIntegral.integral_mono_on hr.1
          ((hz_ac t₀ r).intervalIntegrable_of_ae_hasDerivAt (hz_d t₀ r)).norm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hku_int.mono_set (Icc_subset_Icc_right hr.2)))
          fun s _ ↦ hV_le s)
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_monotone hu_cont
      continuousOn_const (monotoneOn_const (c := (0 : ℝ))) hk_int
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hle t ⟨ht, le_rfl⟩
    rw [zero_mul] at hgron; exact le_antisymm hgron (norm_nonneg _)
  · let T₀ : ℝ := t₀ - t
    let u : ℝ → ℝ := fun τ ↦ ‖z (t₀ - τ)‖
    let kR : ℝ → ℝ := fun τ ↦ k (t₀ - τ)
    have hz_cont : ContinuousOn (fun s ↦ ‖z s‖) (Icc t t₀) :=
      continuous_norm.comp_continuousOn (uIcc_of_le ht ▸ (hz_ac t t₀).continuousOn)
    have hu_cont : ContinuousOn u (Icc 0 T₀) :=
      hz_cont.comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦
        ⟨by dsimp [T₀] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
    have hk_int : IntegrableOn k (Icc t t₀) :=
      ((hG.integrableOn_isCompact isCompact_Icc).norm).const_mul 4
    have hkR_int : IntegrableOn kR (Icc 0 T₀) :=
      (((locallyIntegrable_reversedA hG t₀).integrableOn_isCompact
        (isCompact_Icc (a := 0) (b := T₀))).norm.const_mul 4).congr
        (Filter.Eventually.of_forall fun τ ↦ by simp [kR, k, reversedA_apply])
    have hku_int := hmul_int t t₀ hk_int hz_cont
    have hle : ∀ τ ∈ Icc 0 T₀, u τ ≤ 0 + ∫ σ in 0..τ, kR σ * u σ := fun τ hτ ↦ by
      rw [zero_add]
      set r : ℝ := t₀ - τ
      have hr : r ∈ Icc t t₀ := ⟨by dsimp [r, T₀] at hτ ⊢; linarith [hτ.2], by linarith [hτ.1]⟩
      have hftc := (hz_ac r t₀).integral_eq_sub_of_ae_hasDerivAt (hz_d r t₀)
      rw [hzt₀, zero_sub] at hftc
      have hbound : ‖z r‖ ≤ ∫ s in r..t₀, k s * ‖z s‖ := by
        rw [← norm_neg, ← hftc]
        exact (intervalIntegral.norm_integral_le_integral_norm hr.2).trans
          (intervalIntegral.integral_mono_on hr.2
            ((hz_ac r t₀).intervalIntegrable_of_ae_hasDerivAt (hz_d r t₀)).norm
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
              (hku_int.mono_set (Icc_subset_Icc_left hr.1)))
            fun s _ ↦ hV_le s)
      have hchg : (∫ σ in 0..τ, kR σ * u σ) = ∫ s in r..t₀, k s * ‖z s‖ := by
        dsimp only [kR, u]
        rw [intervalIntegral.integral_comp_sub_left (fun s ↦ k s * ‖z s‖) t₀, sub_zero,
          intervalIntegral.integral_symm]
      rwa [hchg]
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_monotone hu_cont
      continuousOn_const (monotoneOn_const (c := (0 : ℝ))) hkR_int
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [kR, k]; positivity) hle T₀
      ⟨sub_nonneg.mpr ht, le_rfl⟩
    rw [zero_mul] at hgron
    have hut : u T₀ = ‖z t‖ := by simp [u, T₀]
    rw [hut] at hgron; exact le_antisymm hgron (norm_nonneg _)

end SphereProjectedLinear

/-! ### 1. Extended homogeneous linear system -/

section ExtendedLinearSystem

private lemma clm_comp_locallyIntegrable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : ℝ → X}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun t ↦ L (f t)) volume :=
  fun x ↦ let ⟨s, hs, hfs⟩ := hf x; ⟨s, hs, L.integrable_comp hfs⟩

private lemma euclideanSpace_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
    (fun i : Fin m ↦ v.ofLp i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
  change (EuclideanSpace.proj (𝕜 := ℝ) j) v = _
  rw [eq_comm]; refine hsum.trans ?_; simp

section Defs

variable {d m : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (u : ℝ → EuclideanSpace ℝ (Fin m))

/-- Homogeneous state block mapping `(x, z) ↦ (A(t) x, 0)` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def extendedA (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (poincareLiftCLM d).comp
    (((A t).comp (poincareProjCLM d)).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))

theorem extendedA_def (t : ℝ) :
    extendedA A t = (poincareLiftCLM d).comp
      (((A t).comp (poincareProjCLM d)).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) := by
  rfl

@[simp] theorem extendedA_apply (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    extendedA A t w = poincareLift d (A t (poincareProj d w)) 0 := by simp [extendedA_def]

theorem extendedA_poincareLift (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    extendedA A t (poincareLift d x z) = poincareLift d (A t x) 0 := by simp

/-- Column control block mapping `(x, z) ↦ (z • B(t) e_i, 0)` on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def extendedBCol (i : Fin m) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (poincareLiftCLM d).comp
    ((ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
        (B t (EuclideanSpace.single i 1))).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))

theorem extendedBCol_def (i : Fin m) (t : ℝ) :
    extendedBCol B i t = (poincareLiftCLM d).comp
      ((ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
          (B t (EuclideanSpace.single i 1))).prod
        (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) := by rfl

@[simp] theorem extendedBCol_apply (i : Fin m) (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    extendedBCol B i t w =
      poincareLift d ((w (Fin.last d)) • B t (EuclideanSpace.single i 1)) 0 := by
  simp [extendedBCol_def]

theorem extendedBCol_poincareLift (i : Fin m) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    extendedBCol B i t (poincareLift d x z) =
      poincareLift d (z • B t (EuclideanSpace.single i 1)) 0 := by simp

/-- Generator of the extended homogeneous linear control system on
`EuclideanSpace ℝ (Fin (d + 1))`, mapping `(x, z) ↦ (A(t) x + z • B(t) u(t), 0)`. -/
noncomputable def extendedGen (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (poincareLiftCLM d).comp
    ((((A t).comp (poincareProjCLM d)) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
        (B t (u t))).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))

theorem extendedGen_def (t : ℝ) :
    extendedGen A B u t = (poincareLiftCLM d).comp
      ((((A t).comp (poincareProjCLM d)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
          (B t (u t))).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) := by rfl

@[simp] theorem extendedGen_apply (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    extendedGen A B u t w =
      poincareLift d (A t (poincareProj d w) + (w (Fin.last d)) • B t (u t)) 0 := by
  simp [extendedGen_def]

theorem extendedGen_poincareLift (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    extendedGen A B u t (poincareLift d x z) = poincareLift d (A t x + z • B t (u t)) 0 := by
  simp

/-- Column expansion `\sum_i u_i(t) B(t) e_i = B(t) u(t)`. -/
theorem sum_smul_single_eq_apply (t : ℝ) :
    (∑ i : Fin m, (u t).ofLp i • B t (EuclideanSpace.single i 1)) = B t (u t) := by
  conv_rhs => rw [euclideanSpace_eq_sum_single (u t)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((B t).map_smul ((u t).ofLp i) _).symm

/-- Action of the control-column linear combination `\sum_i u_i(t) extendedBCol B i t`. -/
theorem sum_extendedBCol_apply (t : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    (∑ i : Fin m, (u t).ofLp i • extendedBCol B i t) w =
      poincareLift d ((w (Fin.last d)) • B t (u t)) 0 := by
  ext j
  rw [FunLike.coe_sum, Finset.sum_apply, ← sum_smul_single_eq_apply B u t, Finset.smul_sum]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  refine Fin.lastCases ?_ ?_ j
  · exact (map_sum (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
      (fun i : Fin m ↦ (u t).ofLp i • extendedBCol B i t w) Finset.univ).trans (by simp)
  · intro k
    have hR := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
      (fun i : Fin m ↦ w (Fin.last d) • ((u t).ofLp i • B t (EuclideanSpace.single i 1)))
      Finset.univ
    rw [poincareLift_castSucc]
    refine ((map_sum (EuclideanSpace.proj (𝕜 := ℝ) k.castSucc)
      (fun i : Fin m ↦ (u t).ofLp i • extendedBCol B i t w) Finset.univ).trans ?_).trans hR.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, extendedBCol_apply,
      poincareLift_castSucc]
    ring

/-- Block decomposition `extendedA A t + ∑ i, u_i(t) • extendedBCol B i t = extendedGen A B u t`. -/
theorem extendedA_add_sum_extendedBCol (t : ℝ) :
    extendedA A t + ∑ i : Fin m, (u t).ofLp i • extendedBCol B i t = extendedGen A B u t := by
  ext w j
  rw [FunLike.coe_add, Pi.add_apply, sum_extendedBCol_apply, extendedA_apply, extendedGen_apply,
    ← poincareLift_add, add_zero]

end Defs

section Propagator

variable {d m : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Local integrability of `extendedGen A B u` when `A` and `t ↦ B t (u t)` are locally
integrable. -/
theorem locallyIntegrable_extendedGen_of_locallyIntegrable
    (hA : LocallyIntegrable A volume) (hBu : LocallyIntegrable (fun t ↦ B t (u t)) volume) :
    LocallyIntegrable (extendedGen A B u) volume := by
  let LA_lin : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
    { toFun := fun M ↦ (poincareLiftCLM d).comp
        ((M.comp (poincareProjCLM d)).prod (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))
      map_add' := fun _ _ ↦ by ext w j; refine Fin.lastCases ?_ ?_ j <;> simp
      map_smul' := fun _ _ ↦ by ext w j; refine Fin.lastCases ?_ ?_ j <;> simp }
  let LB_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
    { toFun := fun v ↦ (poincareLiftCLM d).comp
        ((ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)) v).prod
          (0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))
      map_add' := fun _ _ ↦ by ext w j; refine Fin.lastCases ?_ ?_ j <;> simp [smul_add]
      map_smul' := fun _ _ ↦ by
        ext w j; refine Fin.lastCases ?_ ?_ j
        · simp
        · intro k
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
            zero_apply, poincareLiftCLM_apply, poincareLift_castSucc, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }
  let LA := LA_lin.toContinuousLinearMap
  let LB := LB_lin.toContinuousLinearMap
  have heq : extendedGen A B u = fun t ↦ LA (A t) + LB (B t (u t)) := by
    ext t w j
    change extendedGen A B u t w j = (LA_lin (A t) w + LB_lin (B t (u t)) w) j
    refine Fin.lastCases ?_ ?_ j <;> simp [LA_lin, LB_lin]
  rw [heq]
  exact (clm_comp_locallyIntegrable LA hA).add (clm_comp_locallyIntegrable LB hBu)

/-- Local integrability of `extendedGen A B u` for `A ∈ L¹_loc` and `B, u ∈ L^∞`. -/
theorem locallyIntegrable_extendedGen (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hu : MemLp u ⊤ volume) : LocallyIntegrable (extendedGen A B u) volume :=
  locallyIntegrable_extendedGen_of_locallyIntegrable hA (locallyIntegrable_clm_apply hB hu)

/-- Explicit action of `ODE.l1LinearPropagator (extendedGen A B u)` on `poincareLift d x₀ z₀`
when `A` and `t ↦ B t (u t)` are locally integrable. -/
theorem l1LinearPropagator_extendedGen_poincareLift_of_locallyIntegrable
    (hA : LocallyIntegrable A volume) (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume)
    (t t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (z₀ : ℝ) :
    ODE.l1LinearPropagator (extendedGen A B u) t t₀ (poincareLift d x₀ z₀) =
      poincareLift d
        (ODE.l1LinearPropagator A t t₀ x₀ +
          z₀ • ∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u s))) z₀ := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ z₀ • B s (u s)
  have hg : LocallyIntegrable g volume := hBu.smul z₀
  have hG := locallyIntegrable_extendedGen_of_locallyIntegrable hA hBu
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (poincareLiftCLM d).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  let x : ℝ → EuclideanSpace ℝ (Fin d) := ODE.l1VariationOfConstants A g t₀ x₀
  let w : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun r ↦ poincareLift d (x r) z₀
  have hw_clm : w = fun r ↦ L₀ (x r) + poincareLift d 0 z₀ := by
    ext r j; refine Fin.lastCases ?_ ?_ j <;> simp [w, L₀]
  have hw_eq : w = ODE.l1VariationOfConstants (extendedGen A B u) 0 t₀ (poincareLift d x₀ z₀) := by
    refine (ODE.existsUnique_ae_hasDerivAt_l1VariationOfConstants hG (locallyIntegrable_const 0)
      t₀ (poincareLift d x₀ z₀)).unique ⟨by simp [w, x], ?_, ?_⟩
      ⟨ODE.l1VariationOfConstants_self _ _ _ _,
        ODE.absolutelyContinuousOnInterval_l1VariationOfConstants hG (locallyIntegrable_const 0)
          t₀ _,
        ODE.ae_hasDerivAt_l1VariationOfConstants hG (locallyIntegrable_const 0) t₀ _⟩
    · intro a b
      rw [hw_clm]
      exact (L₀.lipschitzWith.comp_absolutelyContinuousOnInterval
        (ODE.absolutelyContinuousOnInterval_l1VariationOfConstants hA hg t₀ x₀ a b)).add
        (LipschitzWith.const (poincareLift d 0 z₀)).lipschitzOnWith.absolutelyContinuousOnInterval
    · intro a b
      filter_upwards [ODE.ae_hasDerivAt_l1VariationOfConstants hA hg t₀ x₀ a b] with r hr
      have hd := (L₀.hasFDerivAt.comp_hasDerivAt r hr).add_const (poincareLift d 0 z₀)
      rw [hw_clm]
      exact hd.congr_deriv (by simp [L₀, x, g, poincareProj_add])
  have hval := congrFun hw_eq t
  rw [ODE.l1VariationOfConstants_def] at hval
  simpa [w, x, g, ODE.l1VariationOfConstants_def, intervalIntegral.integral_smul] using hval.symm

/-- Explicit action of `ODE.l1LinearPropagator (extendedGen A B u)` on `poincareLift d x₀ z₀`
for `A ∈ L¹_loc` and `B, u ∈ L^∞`. -/
theorem l1LinearPropagator_extendedGen_poincareLift (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (z₀ : ℝ) :
    ODE.l1LinearPropagator (extendedGen A B u) t t₀ (poincareLift d x₀ z₀) =
      poincareLift d
        (ODE.l1LinearPropagator A t t₀ x₀ +
          z₀ • ∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u s))) z₀ :=
  l1LinearPropagator_extendedGen_poincareLift_of_locallyIntegrable hA
    (locallyIntegrable_clm_apply hB hu) t t₀ x₀ z₀

/-- At height `z₀ = 1`, the extended linear propagator recovers `controlTrajectory`. -/
theorem l1LinearPropagator_extendedGen_poincareLift_one (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ODE.l1LinearPropagator (extendedGen A B u) t t₀ (poincareLift d x₀ 1) =
      poincareLift d (controlTrajectory A B t₀ x₀ u t) 1 := by
  rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu, one_smul,
    controlTrajectory_eq_propagator_add_integral]

/-- At height `z₀ = 0`, the extended linear propagator evolves by `ODE.l1LinearPropagator A`. -/
theorem l1LinearPropagator_extendedGen_poincareLift_zero (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ODE.l1LinearPropagator (extendedGen A B u) t t₀ (poincareLift d x₀ 0) =
      poincareLift d (ODE.l1LinearPropagator A t t₀ x₀) 0 := by
  rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu, zero_smul, add_zero]

/-- Nonvanishing of the extended linear propagator away from the origin. -/
theorem l1LinearPropagator_extendedGen_ne_zero (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t t₀ : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin (d + 1))} (hw₀ : w₀ ≠ 0) :
    ODE.l1LinearPropagator (extendedGen A B u) t t₀ w₀ ≠ 0 :=
  l1LinearPropagator_ne_zero (locallyIntegrable_extendedGen hA hB hu) t t₀ hw₀

end Propagator

end ExtendedLinearSystem

/-! ### 2. Induced control system on the Poincaré sphere -/

section PoincareSphereSystem

section VectorFieldAndDef

variable {d m : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))

/-- Radially projected ambient vector field of the induced control system on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def poincareVectorField (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  extendedGen A B u t w - ⟪w, extendedGen A B u t w⟫_ℝ • w

theorem poincareVectorField_def (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareVectorField A B u t w =
      extendedGen A B u t w - ⟪w, extendedGen A B u t w⟫_ℝ • w := by rfl

@[simp] theorem poincareVectorField_apply (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareVectorField A B u t w =
      extendedGen A B u t w - ⟪w, extendedGen A B u t w⟫_ℝ • w := by rfl

/-- Decomposition of `poincareVectorField` into the radial projections of `extendedA` and
`extendedBCol`. -/
theorem poincareVectorField_eq_radial_decomp (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareVectorField A B u t w =
      (extendedA A t w - ⟪w, extendedA A t w⟫_ℝ • w) +
        ∑ i : Fin m, (u t).ofLp i •
          (extendedBCol B i t w - ⟪w, extendedBCol B i t w⟫_ℝ • w) := by
  rw [poincareVectorField_def, ← extendedA_add_sum_extendedBCol A B u t,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    inner_add_right, inner_sum, add_smul, Finset.sum_smul]
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_right, smul_sub, smul_smul,
    Finset.sum_sub_distrib]
  abel

/-- Coordinate formula for `poincareVectorField` on `poincareLift d s z`. -/
theorem poincareVectorField_poincareLift (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    poincareVectorField A B u t (poincareLift d s z) =
      poincareLift d
        ((A t s - ⟪s, A t s⟫_ℝ • s) +
          ∑ i : Fin m, (u t).ofLp i •
            (-(⟪s, B t (EuclideanSpace.single i 1)⟫_ℝ * z) • s +
              z • B t (EuclideanSpace.single i 1)))
        (-(⟪s, A t s⟫_ℝ * z) +
          ∑ i : Fin m, (u t).ofLp i * (-(⟪s, B t (EuclideanSpace.single i 1)⟫_ℝ * z ^ 2))) := by
  rw [poincareVectorField_eq_radial_decomp]
  ext j
  refine Fin.lastCases ?_ ?_ j
  · have hL := map_sum (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d))
      (fun i : Fin m ↦ (u t).ofLp i •
        (extendedBCol B i t (poincareLift d s z) -
          ⟪poincareLift d s z, extendedBCol B i t (poincareLift d s z)⟫_ℝ • poincareLift d s z))
      Finset.univ
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      extendedA_poincareLift, inner_poincareLift, poincareLift_last, mul_zero, add_zero, zero_sub]
    congr 1
    refine hL.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      extendedBCol_poincareLift, inner_poincareLift, poincareLift_last, inner_smul_right]
    ring
  · intro k
    have hL := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k.castSucc)
      (fun i : Fin m ↦ (u t).ofLp i •
        (extendedBCol B i t (poincareLift d s z) -
          ⟪poincareLift d s z, extendedBCol B i t (poincareLift d s z)⟫_ℝ • poincareLift d s z))
      Finset.univ
    have hR := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
      (fun i : Fin m ↦ (u t).ofLp i •
        (-(⟪s, B t (EuclideanSpace.single i 1)⟫_ℝ * z) • s +
          z • B t (EuclideanSpace.single i 1))) Finset.univ
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      extendedA_poincareLift, inner_poincareLift, poincareLift_castSucc, mul_zero, add_zero]
    congr 1
    refine (hL.trans ?_).trans hR.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      extendedBCol_poincareLift, inner_poincareLift, poincareLift_castSucc, inner_smul_right]
    ring

/-- Projected trajectory on `PoincareSphere d` obtained by radial normalization of
`ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1`. -/
noncomputable def poincareTrajectory (t₀ : ℝ) (s₀ : PoincareSphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : PoincareSphere d :=
  sphereNormalize s₀ (ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1)

@[simp] theorem poincareTrajectory_self (t₀ : ℝ) (s₀ : PoincareSphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : poincareTrajectory A B t₀ s₀ u t₀ = s₀ := by
  simpa [poincareTrajectory] using sphereNormalize_self s₀

end VectorFieldAndDef

section TrajectoryProperties

variable {d m : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Radial-normalization formula for `poincareTrajectory` when `extendedGen A B u` is locally
integrable. -/
theorem coe_poincareTrajectory_of_locallyIntegrable
    (hG : LocallyIntegrable (extendedGen A B u) volume) (t₀ : ℝ) (s₀ : PoincareSphere d)
    (t : ℝ) :
    (poincareTrajectory A B t₀ s₀ u t : EuclideanSpace ℝ (Fin (d + 1))) =
      ‖ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1‖⁻¹ •
        ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1 :=
  coe_sphereNormalize_of_ne_zero s₀ (l1LinearPropagator_ne_zero hG t t₀ (sphere_mem_ne_zero s₀))

/-- Radial-normalization formula for `poincareTrajectory` for `A ∈ L¹_loc` and `B, u ∈ L^∞`. -/
theorem coe_poincareTrajectory (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    (poincareTrajectory A B t₀ s₀ u t : EuclideanSpace ℝ (Fin (d + 1))) =
      ‖ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1‖⁻¹ •
        ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1 :=
  coe_poincareTrajectory_of_locallyIntegrable (locallyIntegrable_extendedGen hA hB hu) t₀ s₀ t

/-- Controls agreeing almost everywhere on `uIoc t₀ t` induce the same `poincareTrajectory` at
time `t`. -/
theorem poincareTrajectory_congr_ae {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hu₁ : MemLp u₁ ⊤ volume) (hu₂ : MemLp u₂ ⊤ volume) {t₀ t : ℝ} (s₀ : PoincareSphere d)
    (hu : ∀ᵐ s ∂volume.restrict (uIoc t₀ t), u₁ s = u₂ s) :
    poincareTrajectory A B t₀ s₀ u₁ t = poincareTrajectory A B t₀ s₀ u₂ t := by
  rw [ae_restrict_iff' measurableSet_uIoc] at hu
  have hint : (∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u₁ s))) =
      ∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u₂ s)) :=
    intervalIntegral.integral_congr_ae (hu.mono fun s hs hm ↦ by rw [hs hm])
  have hext : ODE.l1LinearPropagator (extendedGen A B u₁) t t₀ s₀.1 =
      ODE.l1LinearPropagator (extendedGen A B u₂) t t₀ s₀.1 := by
    conv_lhs => rw [← poincareLift_poincareProj_last d s₀.1]
    conv_rhs => rw [← poincareLift_poincareProj_last d s₀.1]
    rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu₁,
      l1LinearPropagator_extendedGen_poincareLift hA hB hu₂, hint]
  simp only [poincareTrajectory, hext]

/-- Continuity of `t ↦ poincareTrajectory A B t₀ s₀ u t`. -/
theorem continuous_poincareTrajectory (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d) :
    Continuous (poincareTrajectory A B t₀ s₀ u) := by
  have hG := locallyIntegrable_extendedGen hA hB hu
  rw [continuous_induced_rng]
  have hw_cont : Continuous (fun t ↦ ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1) :=
    (ContinuousLinearMap.apply ℝ _ s₀.1).continuous.comp
      (ODE.continuous_l1LinearPropagator_left hG t₀)
  exact (((continuous_norm.comp hw_cont).inv₀ fun t ↦ norm_ne_zero_iff.mpr
    (l1LinearPropagator_ne_zero hG t t₀ (sphere_mem_ne_zero s₀))).smul hw_cont).congr
    fun t ↦ (coe_poincareTrajectory hA hB hu t₀ s₀ t).symm

/-- Cocycle concatenation law for `poincareTrajectory`. -/
theorem poincareTrajectory_comp (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    (hu : MemLp u ⊤ volume) (t₀ r : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    poincareTrajectory A B r (poincareTrajectory A B t₀ s₀ u r) u t =
      poincareTrajectory A B t₀ s₀ u t := by
  have hG := locallyIntegrable_extendedGen hA hB hu
  have hwr := l1LinearPropagator_ne_zero hG r t₀ (sphere_mem_ne_zero s₀)
  have hwt := l1LinearPropagator_ne_zero hG t t₀ (sphere_mem_ne_zero s₀)
  have hprop : ODE.l1LinearPropagator (extendedGen A B u) t r
      (poincareTrajectory A B t₀ s₀ u r).1 =
      ‖ODE.l1LinearPropagator (extendedGen A B u) r t₀ s₀.1‖⁻¹ •
        ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1 := by
    rw [coe_poincareTrajectory_of_locallyIntegrable hG, map_smul]
    exact congrArg _
      (DFunLike.congr_fun (ODE.l1LinearPropagator_comp_of_locallyIntegrable hG t r t₀) s₀.1)
  change sphereNormalize _ (ODE.l1LinearPropagator (extendedGen A B u) t r
      (poincareTrajectory A B t₀ s₀ u r).1) =
    sphereNormalize s₀ (ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1)
  rw [hprop]
  exact sphereNormalize_smul_pos _ s₀ (inv_pos.mpr (norm_pos_iff.mpr hwr)) hwt

/-- Integer-period shift law for `poincareTrajectory` when `A` and `B` are `T`-periodic. -/
theorem poincareTrajectory_add_int_mul_period (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) {T : ℝ} (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (k : ℤ) (t₀ : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    poincareTrajectory A B (t₀ + k * T) s₀ u (t + k * T) =
      poincareTrajectory A B t₀ s₀ (fun s ↦ u (s + k * T)) t := by
  have hu_shift : MemLp (fun s ↦ u (s + k * T)) ⊤ volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume (k * T))
  have hint : (∫ s in (t₀ + k * T)..(t + k * T),
      ODE.l1LinearPropagator A (t + k * T) s (B s (u s))) =
      ∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u (s + k * T))) := by
    rw [← intervalIntegral.integral_comp_add_right
      (fun s ↦ ODE.l1LinearPropagator A (t + k * T) s (B s (u s))) (k * T)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [ODE.l1LinearPropagator_add_int_mul hA hAper k t s, hBper.int_mul k s]
  have heq : ODE.l1LinearPropagator (extendedGen A B u) (t + k * T) (t₀ + k * T) s₀.1 =
      ODE.l1LinearPropagator (extendedGen A B (fun s ↦ u (s + k * T))) t t₀ s₀.1 := by
    conv_lhs => rw [← poincareLift_poincareProj_last d s₀.1]
    conv_rhs => rw [← poincareLift_poincareProj_last d s₀.1]
    rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu,
      l1LinearPropagator_extendedGen_poincareLift hA hB hu_shift,
      ODE.l1LinearPropagator_add_int_mul hA hAper k t t₀, hint]
  simp only [poincareTrajectory, heq]

/-- Natural-period shift law for `poincareTrajectory` when `A` and `B` are `T`-periodic. -/
theorem poincareTrajectory_add_nat_mul_period (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) {T : ℝ} (hAper : Function.Periodic A T)
    (hBper : Function.Periodic B T) (k : ℕ) (t₀ : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    poincareTrajectory A B (t₀ + k * T) s₀ u (t + k * T) =
      poincareTrajectory A B t₀ s₀ (fun s ↦ u (s + k * T)) t := by
  simpa only [Int.cast_natCast] using
    poincareTrajectory_add_int_mul_period hA hB hu hAper hBper (k : ℤ) t₀ s₀ t

/-- Characterization of `poincareTrajectory A B t₀ s₀ u` as the global locally absolutely
continuous Carathéodory solution on `PoincareSphere d`. -/
theorem eq_poincareTrajectory_iff_ae_hasDerivAt (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d)
    (y : ℝ → PoincareSphere d) :
    y = poincareTrajectory A B t₀ s₀ u ↔
      y t₀ = s₀ ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : EuclideanSpace ℝ (Fin (d + 1)))) a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (y τ : EuclideanSpace ℝ (Fin (d + 1))))
          (poincareVectorField A B u t (y t)) t := by
  have hG := locallyIntegrable_extendedGen hA hB hu
  have hex := fun a b ↦ sphereNormalize_propagator_ac_and_ae_hasDerivAt hG t₀ s₀ a b
  refine ⟨fun h ↦ h ▸ ⟨poincareTrajectory_self A B t₀ s₀ u,
      fun a b ↦ (hex a b).1, fun a b ↦ (hex a b).2⟩, ?_⟩
  rintro ⟨hy₀, hy_ac, hy_d⟩
  exact eq_of_sphere_caratheodory hG t₀ (hy₀.trans (poincareTrajectory_self A B t₀ s₀ u).symm)
    hy_ac (fun a b ↦ (hex a b).1) hy_d (fun a b ↦ (hex a b).2)

/-- Global Carathéodory ODE existence and uniqueness for `poincareVectorField` on
`PoincareSphere d`. -/
theorem existsUnique_ae_hasDerivAt_poincareTrajectory (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d) :
    ∃! y : ℝ → PoincareSphere d,
      y t₀ = s₀ ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : EuclideanSpace ℝ (Fin (d + 1)))) a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (y τ : EuclideanSpace ℝ (Fin (d + 1))))
          (poincareVectorField A B u t (y t)) t :=
  ⟨poincareTrajectory A B t₀ s₀ u,
    (eq_poincareTrajectory_iff_ae_hasDerivAt hA hB hu t₀ s₀ _).mp rfl,
    fun _ hy ↦ (eq_poincareTrajectory_iff_ae_hasDerivAt hA hB hu t₀ s₀ _).mpr hy⟩

/-- Forward and backward invariance of `poincareEquator d` under `poincareTrajectory`. -/
theorem poincareTrajectory_mem_equator_iff (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    poincareTrajectory A B t₀ s₀ u t ∈ poincareEquator d ↔ s₀ ∈ poincareEquator d := by
  have hw_ne := l1LinearPropagator_extendedGen_ne_zero hA hB hu t t₀ (sphere_mem_ne_zero s₀)
  have hlast : (ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1) (Fin.last d) =
      (s₀ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
    conv_lhs => rw [← poincareLift_poincareProj_last d s₀.1]
    rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu, poincareLift_last]
  rw [mem_poincareEquator_iff, mem_poincareEquator_iff, coe_poincareTrajectory hA hB hu,
    PiLp.smul_apply, smul_eq_mul, hlast, mul_eq_zero, inv_eq_zero, norm_eq_zero]
  exact or_iff_right hw_ne

/-- Forward and backward invariance of `poincareUpperHemisphere d` under `poincareTrajectory`. -/
theorem poincareTrajectory_mem_upperHemisphere_iff (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t₀ : ℝ) (s₀ : PoincareSphere d) (t : ℝ) :
    poincareTrajectory A B t₀ s₀ u t ∈ poincareUpperHemisphere d ↔
      s₀ ∈ poincareUpperHemisphere d := by
  have hw_pos : 0 < ‖ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr
      (l1LinearPropagator_extendedGen_ne_zero hA hB hu t t₀ (sphere_mem_ne_zero s₀)))
  have hlast : (ODE.l1LinearPropagator (extendedGen A B u) t t₀ s₀.1) (Fin.last d) =
      (s₀ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
    conv_lhs => rw [← poincareLift_poincareProj_last d s₀.1]
    rw [l1LinearPropagator_extendedGen_poincareLift hA hB hu, poincareLift_last]
  rw [mem_poincareUpperHemisphere_iff, mem_poincareUpperHemisphere_iff,
    coe_poincareTrajectory hA hB hu, PiLp.smul_apply, smul_eq_mul, hlast]
  exact mul_pos_iff_of_pos_left hw_pos

/-- Ambient-sphere form of gnomonic trajectory intertwining. -/
theorem poincareTrajectory_poincarePointHomeomorph (hA : LocallyIntegrable A volume)
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    poincareTrajectory A B t₀ (poincarePointHomeomorph d x₀).1 u t =
      (poincarePointHomeomorph d (controlTrajectory A B t₀ x₀ u t)).1 := by
  apply Subtype.ext
  have hc_pos : 0 < ‖poincareLift d x₀ 1‖⁻¹ := inv_pos.mpr (norm_poincareLift_one_pos d x₀)
  have hprop : ODE.l1LinearPropagator (extendedGen A B u) t t₀
      ((poincarePointHomeomorph d x₀ : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      ‖poincareLift d x₀ 1‖⁻¹ • poincareLift d (controlTrajectory A B t₀ x₀ u t) 1 := by
    rw [coe_coe_poincarePointHomeomorph_eq_norm_inv, map_smul,
      l1LinearPropagator_extendedGen_poincareLift_one hA hB hu]
  rw [coe_poincareTrajectory hA hB hu, hprop, coe_coe_poincarePointHomeomorph_eq_norm_inv,
    norm_smul, Real.norm_of_nonneg hc_pos.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc_pos.ne', mul_one]

end TrajectoryProperties

section UpperHemisphere

variable {d m : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)

/-- Restriction of `poincareTrajectory` to the invariant open upper hemisphere
`poincareUpperHemisphere d`. -/
noncomputable def poincareUpperTrajectory (t₀ : ℝ) (s₀ : poincareUpperHemisphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    poincareUpperHemisphere d :=
  ⟨poincareTrajectory A B t₀ s₀.1 u t,
    (poincareTrajectory_mem_upperHemisphere_iff hA hB hu t₀ s₀.1 t).mpr s₀.2⟩

theorem poincareUpperTrajectory_def (t₀ : ℝ) (s₀ : poincareUpperHemisphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    poincareUpperTrajectory A B hA hB t₀ s₀ u hu t =
      ⟨poincareTrajectory A B t₀ s₀.1 u t,
        (poincareTrajectory_mem_upperHemisphere_iff hA hB hu t₀ s₀.1 t).mpr s₀.2⟩ := by rfl

@[simp] theorem coe_poincareUpperTrajectory (t₀ : ℝ) (s₀ : poincareUpperHemisphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    (poincareUpperTrajectory A B hA hB t₀ s₀ u hu t : PoincareSphere d) =
      poincareTrajectory A B t₀ s₀.1 u t := by rfl

@[simp] theorem poincareUpperTrajectory_self (t₀ : ℝ) (s₀ : poincareUpperHemisphere d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) :
    poincareUpperTrajectory A B hA hB t₀ s₀ u hu t₀ = s₀ := by
  apply Subtype.ext; simp

/-- Gnomonic conjugacy intertwining: `poincarePointHomeomorph d` conjugates `controlTrajectory`
on `EuclideanSpace ℝ (Fin d)` with `poincareUpperTrajectory` on `poincareUpperHemisphere d`. -/
theorem poincareUpperTrajectory_poincarePointHomeomorph (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume)
    (t : ℝ) :
    poincareUpperTrajectory A B hA hB t₀ (poincarePointHomeomorph d x₀) u hu t =
      poincarePointHomeomorph d (controlTrajectory A B t₀ x₀ u t) :=
  Subtype.ext (poincareTrajectory_poincarePointHomeomorph hA hB hu t₀ x₀ t)

/-- Inverse gnomonic conjugacy intertwining from `poincareUpperHemisphere d` to
`EuclideanSpace ℝ (Fin d)`. -/
theorem poincarePointHomeomorph_symm_poincareUpperTrajectory (t₀ : ℝ)
    (s₀ : poincareUpperHemisphere d) (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume)
    (t : ℝ) :
    (poincarePointHomeomorph d).symm (poincareUpperTrajectory A B hA hB t₀ s₀ u hu t) =
      controlTrajectory A B t₀ ((poincarePointHomeomorph d).symm s₀) u t := by
  conv_lhs => rw [← (poincarePointHomeomorph d).apply_symm_apply s₀]
  rw [poincareUpperTrajectory_poincarePointHomeomorph, Homeomorph.symm_apply_apply]

/-- Phase-augmented gnomonic conjugacy intertwining for `poincareHomeomorph T d`. -/
theorem poincareHomeomorph_intertwine (T τ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    poincareHomeomorph T d
        (phaseShift T t (τ₀ : AddCircle T), controlTrajectory A B τ₀ x₀ u (t + τ₀)) =
      (phaseShift T t (τ₀ : AddCircle T),
        poincareUpperTrajectory A B hA hB τ₀ (poincarePointHomeomorph d x₀) u hu (t + τ₀)) := by
  rw [poincareHomeomorph_apply, poincareUpperTrajectory_poincarePointHomeomorph]

end UpperHemisphere

end PoincareSphereSystem

/-! ### 3. Induced homogeneous equation on the unit sphere and equator conjugacy -/

section SphereHomogeneous

section Defs

variable {d m : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

/-- Radially projected homogeneous vector field `s ↦ A(t) s - ⟪s, A(t) s⟫_ℝ • s` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sphereHomVectorField (t : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  A t s - ⟪s, A t s⟫_ℝ • s

theorem sphereHomVectorField_def (t : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    sphereHomVectorField A t s = A t s - ⟪s, A t s⟫_ℝ • s := by rfl

@[simp] theorem sphereHomVectorField_apply (t : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    sphereHomVectorField A t s = A t s - ⟪s, A t s⟫_ℝ • s := by rfl

/-- On the equator `z = 0`, `poincareVectorField` reduces to `sphereHomVectorField` in the first
`d` coordinates and `0` in the last coordinate. -/
theorem poincareVectorField_poincareLift_zero
    (B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    poincareVectorField A B u t (poincareLift d s 0) =
      poincareLift d (sphereHomVectorField A t s) 0 := by
  rw [poincareVectorField_poincareLift]; simp

/-- Trajectory of the projected homogeneous equation on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` via radial normalization of
`ODE.l1LinearPropagator A t t₀ s₀.1`. -/
noncomputable def sphereHomTrajectory (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨‖ODE.l1LinearPropagator A t t₀ s₀.1‖⁻¹ • ODE.l1LinearPropagator A t t₀ s₀.1, by
    have hw := l1LinearPropagator_ne_zero hA t t₀ (sphere_mem_ne_zero s₀)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

@[simp] theorem coe_sphereHomTrajectory (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    (sphereHomTrajectory A hA t₀ s₀ t : EuclideanSpace ℝ (Fin d)) =
      ‖ODE.l1LinearPropagator A t t₀ s₀.1‖⁻¹ • ODE.l1LinearPropagator A t t₀ s₀.1 := by rfl

private lemma sphereHomTrajectory_eq_sphereNormalize (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    sphereHomTrajectory A hA t₀ s₀ t =
      sphereNormalize s₀ (ODE.l1LinearPropagator A t t₀ s₀.1) :=
  Subtype.ext (coe_sphereNormalize_of_ne_zero s₀
    (l1LinearPropagator_ne_zero hA t t₀ (sphere_mem_ne_zero s₀))).symm

@[simp] theorem sphereHomTrajectory_self (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereHomTrajectory A hA t₀ s₀ t₀ = s₀ := by
  rw [sphereHomTrajectory_eq_sphereNormalize]; simp [sphereNormalize_self]

/-- Cocycle concatenation law for `sphereHomTrajectory`. -/
theorem sphereHomTrajectory_comp (hA : LocallyIntegrable A volume) (t₀ r : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    sphereHomTrajectory A hA r (sphereHomTrajectory A hA t₀ s₀ r) t =
      sphereHomTrajectory A hA t₀ s₀ t := by
  have hwr := l1LinearPropagator_ne_zero hA r t₀ (sphere_mem_ne_zero s₀)
  have hwt := l1LinearPropagator_ne_zero hA t t₀ (sphere_mem_ne_zero s₀)
  have hprop : ODE.l1LinearPropagator A t r (sphereHomTrajectory A hA t₀ s₀ r).1 =
      ‖ODE.l1LinearPropagator A r t₀ s₀.1‖⁻¹ • ODE.l1LinearPropagator A t t₀ s₀.1 := by
    rw [coe_sphereHomTrajectory, map_smul]
    exact congrArg _
      (DFunLike.congr_fun (ODE.l1LinearPropagator_comp_of_locallyIntegrable hA t r t₀) s₀.1)
  rw [sphereHomTrajectory_eq_sphereNormalize A hA r,
    sphereHomTrajectory_eq_sphereNormalize A hA t₀ s₀ t, hprop]
  exact sphereNormalize_smul_pos _ s₀ (inv_pos.mpr (norm_pos_iff.mpr hwr)) hwt

/-- Continuity of `t ↦ sphereHomTrajectory A hA t₀ s₀ t`. -/
theorem continuous_sphereHomTrajectory (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (sphereHomTrajectory A hA t₀ s₀) := by
  rw [continuous_induced_rng]
  have hw_cont : Continuous (fun t ↦ ODE.l1LinearPropagator A t t₀ s₀.1) :=
    (ContinuousLinearMap.apply ℝ _ s₀.1).continuous.comp
      (ODE.continuous_l1LinearPropagator_left hA t₀)
  exact ((continuous_norm.comp hw_cont).inv₀ fun t ↦ norm_ne_zero_iff.mpr
    (l1LinearPropagator_ne_zero hA t t₀ (sphere_mem_ne_zero s₀))).smul hw_cont

end Defs

section Properties

variable {d m : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- Period-shift invariance of `sphereHomTrajectory` for `T`-periodic `A`. -/
theorem sphereHomTrajectory_add_period (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    sphereHomTrajectory A hA (t₀ + T) s₀ (t + T) = sphereHomTrajectory A hA t₀ s₀ t := by
  apply Subtype.ext; simp [ODE.l1LinearPropagator_add_period hA hAper t t₀]

/-- Integer-period shift invariance of `sphereHomTrajectory` for `T`-periodic `A`. -/
theorem sphereHomTrajectory_add_int_mul_period (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (k : ℤ) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    sphereHomTrajectory A hA (t₀ + k * T) s₀ (t + k * T) = sphereHomTrajectory A hA t₀ s₀ t := by
  apply Subtype.ext; simp [ODE.l1LinearPropagator_add_int_mul hA hAper k t t₀]

/-- Characterization of `sphereHomTrajectory A hA t₀ s₀` as the global locally absolutely
continuous Carathéodory solution on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem eq_sphereHomTrajectory_iff_ae_hasDerivAt (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    y = sphereHomTrajectory A hA t₀ s₀ ↔
      y t₀ = s₀ ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : EuclideanSpace ℝ (Fin d))) a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (y τ : EuclideanSpace ℝ (Fin d)))
          (sphereHomVectorField A t (y t)) t := by
  have hfn : sphereHomTrajectory A hA t₀ s₀ =
      fun t ↦ sphereNormalize s₀ (ODE.l1LinearPropagator A t t₀ s₀.1) :=
    funext (sphereHomTrajectory_eq_sphereNormalize A hA t₀ s₀)
  have hex : ∀ a b,
      AbsolutelyContinuousOnInterval
        (fun t ↦ (sphereHomTrajectory A hA t₀ s₀ t : EuclideanSpace ℝ (Fin d))) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (sphereHomTrajectory A hA t₀ s₀ τ : EuclideanSpace ℝ (Fin d)))
          (sphereHomVectorField A t (sphereHomTrajectory A hA t₀ s₀ t)) t := fun a b ↦ by
    rw [hfn]; exact sphereNormalize_propagator_ac_and_ae_hasDerivAt hA t₀ s₀ a b
  refine ⟨fun h ↦ h ▸ ⟨sphereHomTrajectory_self A hA t₀ s₀,
      fun a b ↦ (hex a b).1, fun a b ↦ (hex a b).2⟩, ?_⟩
  rintro ⟨hy₀, hy_ac, hy_d⟩
  exact eq_of_sphere_caratheodory hA t₀ (hy₀.trans (sphereHomTrajectory_self A hA t₀ s₀).symm)
    hy_ac (fun a b ↦ (hex a b).1) hy_d (fun a b ↦ (hex a b).2)

/-- Global Carathéodory ODE existence and uniqueness for `sphereHomVectorField` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem existsUnique_ae_hasDerivAt_sphereHomTrajectory (hA : LocallyIntegrable A volume) (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃! y : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      y t₀ = s₀ ∧
      (∀ a b : ℝ,
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : EuclideanSpace ℝ (Fin d))) a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ (y τ : EuclideanSpace ℝ (Fin d)))
          (sphereHomVectorField A t (y t)) t :=
  ⟨sphereHomTrajectory A hA t₀ s₀,
    (eq_sphereHomTrajectory_iff_ae_hasDerivAt hA t₀ s₀ _).mp rfl,
    fun _ hy ↦ (eq_sphereHomTrajectory_iff_ae_hasDerivAt hA t₀ s₀ _).mpr hy⟩

/-- Equator trajectory intertwining: on `poincareEquator d`, `poincareTrajectory` is independent
of `(B, u)` and intertwines with `sphereHomTrajectory` via `equatorPointHomeomorph d`. -/
theorem poincareTrajectory_equatorPointHomeomorph
    {B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume)
    (t₀ : ℝ) (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    poincareTrajectory A B t₀ (equatorPointHomeomorph d s₀).1 u t =
      (equatorPointHomeomorph d (sphereHomTrajectory A hA t₀ s₀ t)).1 := by
  apply Subtype.ext
  let v : EuclideanSpace ℝ (Fin d) := ODE.l1LinearPropagator A t t₀ s₀.1
  have hprop : ODE.l1LinearPropagator (extendedGen A B u) t t₀
      ((equatorPointHomeomorph d s₀ : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      poincareLift d v 0 := by
    rw [coe_coe_equatorPointHomeomorph_apply,
      l1LinearPropagator_extendedGen_poincareLift_zero hA hB hu]
  have hnorm : ‖poincareLift d v 0‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (poincareLift d v 0)), norm_poincareLift_sq]
    simp [Real.sqrt_sq (norm_nonneg v)]
  rw [coe_poincareTrajectory hA hB hu, hprop, hnorm, ← poincareLift_smul, mul_zero,
    coe_coe_equatorPointHomeomorph_apply, coe_sphereHomTrajectory]

end Properties

section EquatorAndSkewFlow

variable {d m : ℕ} (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)

/-- Restriction of `poincareTrajectory` to the invariant equator `poincareEquator d`. -/
noncomputable def poincareEquatorTrajectory (t₀ : ℝ) (q₀ : poincareEquator d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) : poincareEquator d :=
  ⟨poincareTrajectory A B t₀ q₀.1 u t,
    (poincareTrajectory_mem_equator_iff hA hB hu t₀ q₀.1 t).mpr q₀.2⟩

@[simp] theorem coe_poincareEquatorTrajectory (t₀ : ℝ) (q₀ : poincareEquator d)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    (poincareEquatorTrajectory A B hA hB t₀ q₀ u hu t : PoincareSphere d) =
      poincareTrajectory A B t₀ q₀.1 u t := by rfl

/-- Equator homeomorphism intertwining on `poincareEquator d`. -/
theorem poincareEquatorTrajectory_equatorPointHomeomorph (t₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    poincareEquatorTrajectory A B hA hB t₀ (equatorPointHomeomorph d s₀) u hu t =
      equatorPointHomeomorph d (sphereHomTrajectory A hA t₀ s₀ t) :=
  Subtype.ext (poincareTrajectory_equatorPointHomeomorph hA hB hu t₀ s₀ t)

/-- Autonomized skew-product flow on `AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
induced by the projected homogeneous equation. -/
noncomputable def sphereSkewFlow (T : ℝ) (hAper : Function.Periodic A T) (t : ℝ)
    (p : AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (phaseShift T t p.1,
    ⟨‖propagatorAt A hA T hAper t p.1 p.2.1‖⁻¹ • propagatorAt A hA T hAper t p.1 p.2.1, by
      have hw : propagatorAt A hA T hAper t p.1 p.2.1 ≠ 0 :=
        (propagatorAt A hA T hAper t p.1).map_ne_zero_iff.mpr (sphere_mem_ne_zero p.2)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩)

@[simp] theorem sphereSkewFlow_coe (T : ℝ) (hAper : Function.Periodic A T) (t τ₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereSkewFlow A hA T hAper t ((τ₀ : AddCircle T), s₀) =
      (((t + τ₀ : ℝ) : AddCircle T), sphereHomTrajectory A hA τ₀ s₀ (t + τ₀)) :=
  Prod.ext (by simp [sphereSkewFlow]) (Subtype.ext (by simp [sphereSkewFlow]))

@[simp] theorem sphereSkewFlow_zero (T : ℝ) (hAper : Function.Periodic A T)
    (p : AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereSkewFlow A hA T hAper 0 p = p := by
  rcases p with ⟨τ, s₀⟩
  induction τ using QuotientAddGroup.induction_on with
  | H τ₀ => simp [sphereSkewFlow_coe]

/-- Flow group law for `sphereSkewFlow`. -/
theorem sphereSkewFlow_add (T : ℝ) (hAper : Function.Periodic A T) (t₁ t₂ : ℝ)
    (p : AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereSkewFlow A hA T hAper (t₁ + t₂) p =
      sphereSkewFlow A hA T hAper t₁ (sphereSkewFlow A hA T hAper t₂ p) := by
  rcases p with ⟨τ, s₀⟩
  induction τ using QuotientAddGroup.induction_on with
  | H τ₀ =>
    rw [sphereSkewFlow_coe, sphereSkewFlow_coe, sphereSkewFlow_coe]
    refine Prod.ext (by rw [show t₁ + t₂ + τ₀ = t₁ + (t₂ + τ₀) by ring]) ?_
    rw [show t₁ + (t₂ + τ₀) = (t₁ + t₂) + τ₀ by ring,
      sphereHomTrajectory_comp A hA τ₀ (t₂ + τ₀) s₀ ((t₁ + t₂) + τ₀)]

/-- Joint continuity of `sphereSkewFlow`. -/
theorem continuous_sphereSkewFlow (T : ℝ) (hAper : Function.Periodic A T) :
    Continuous
      (fun q : ℝ × (AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        sphereSkewFlow A hA T hAper q.1 q.2) := by
  refine Continuous.prodMk
    ((continuous_phaseShift T).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))) ?_
  rw [continuous_induced_rng]
  have hw : Continuous
      (fun q : ℝ × (AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        propagatorAt A hA T hAper q.1 q.2.1 q.2.2.1) :=
    ((continuous_propagatorAt A hA T hAper).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  exact ((continuous_norm.comp hw).inv₀ fun q ↦ norm_ne_zero_iff.mpr
    ((propagatorAt A hA T hAper q.1 q.2.1).map_ne_zero_iff.mpr
      (sphere_mem_ne_zero q.2.2))).smul hw

/-- Phase-augmented equator conjugacy relating `sphereSkewFlow` and `poincareEquatorTrajectory`
via `equatorHomeomorph T d`. -/
theorem equatorHomeomorph_sphereSkewFlow_coe (T : ℝ) (hAper : Function.Periodic A T) (τ₀ : ℝ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u ⊤ volume) (t : ℝ) :
    equatorHomeomorph T d (sphereSkewFlow A hA T hAper t ((τ₀ : AddCircle T), s₀)) =
      (phaseShift T t (τ₀ : AddCircle T),
        poincareEquatorTrajectory A B hA hB τ₀ (equatorPointHomeomorph d s₀) u hu (t + τ₀)) := by
  rw [sphereSkewFlow_coe, equatorHomeomorph_apply, phaseShift_coe,
    poincareEquatorTrajectory_equatorPointHomeomorph]

end EquatorAndSkewFlow

end SphereHomogeneous

end Papers.arxiv_2212_05308
