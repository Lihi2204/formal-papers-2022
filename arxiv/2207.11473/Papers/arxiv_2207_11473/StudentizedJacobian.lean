module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11473.StudentizedTransform

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Jacobians and Change of Variables for Studentized Transformations

This module formalizes in Lean with standard axioms the Fréchet differentiability and Jacobian
determinants of the inverse Studentized transformations $(T_1^*)^{-1}$ and $(T_2^*)^{-1}$, and
the change-of-variables formulas between $\mathbf{D}_n^*$ and $\mathbf{R}_n^*$ (Lemma 3).

## Main declarations
* `Papers.arxiv_2207_11473.packStudentizedCoord`,
  `Papers.arxiv_2207_11473.unpackStudentizedCoord`: measure-preserving coordinate packing between
  $\mathbb{R}^{n-2} \times \mathbb{R} \times \mathbb{R}$ and $\mathbb{R}^n$.
* `Papers.arxiv_2207_11473.studentizedJacobian1`,
  `Papers.arxiv_2207_11473.studentizedJacobian2`: explicit Jacobian determinant functions
  $|J_1^*|$ and $|J_2^*|$.
* `Papers.arxiv_2207_11473.hasFDerivAt_studentizedTransform1Inv_unpack`,
  `Papers.arxiv_2207_11473.hasFDerivAt_studentizedTransform2Inv_unpack`: Fréchet derivatives and
  Jacobian determinants of $(T_1^*)^{-1}$ and $(T_2^*)^{-1}$.
* `Papers.arxiv_2207_11473.lintegral_orderedPosDomain_eq_lintegral_studentizedRange`,
  `Papers.arxiv_2207_11473.integral_orderedPosDomain_eq_integral_studentizedRange`,
  `Papers.arxiv_2207_11473.integrableOn_orderedPosDomain_iff_studentizedRange`: change of
  variables for $T_2^*$ between $\mathbf{D}_n^*$ and $\mathbf{R}_n^*$ (Lemma 3).

## Source correspondence
`main.tex`:
* Section 4, Lemma 3, lines 516--529: `studentizedJacobian2`,
  `lintegral_orderedPosDomain_eq_lintegral_studentizedRange`,
  `integral_orderedPosDomain_eq_integral_studentizedRange`,
  `integrableOn_orderedPosDomain_iff_studentizedRange`.

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2207_11473

/-! ### Coordinate Packing Between `(Fin (n - 2) → ℝ) × ℝ × ℝ` and `Fin n → ℝ` -/

/-- Packs `(t, w₁, w₂) : (Fin (n - 2) → ℝ) × ℝ × ℝ` into `Fin n → ℝ` by placing `t` in the
first `n - 2` coordinates, `w₁` at index `n - 2`, and `w₂` at index `n - 1`. -/
def packStudentizedCoord {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) : Fin n → ℝ :=
  fun r ↦ if h : (r : ℕ) < n - 2 then p.1 ⟨r, h⟩
    else if (r : ℕ) = n - 2 then p.2.1 else p.2.2

/-- Unpacks `y : Fin n → ℝ` into `(t, w₁, w₂) : (Fin (n - 2) → ℝ) × ℝ × ℝ` (`3 ≤ n`). -/
def unpackStudentizedCoord {n : ℕ} (hn : 3 ≤ n) (y : Fin n → ℝ) :
    (Fin (n - 2) → ℝ) × ℝ × ℝ :=
  (fun k : Fin (n - 2) ↦ y ⟨k.val, by omega⟩, y ⟨n - 2, by omega⟩, y ⟨n - 1, by omega⟩)

@[simp]
theorem unpackStudentizedCoord_packStudentizedCoord {n : ℕ} (hn : 3 ≤ n)
    (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    unpackStudentizedCoord hn (packStudentizedCoord p) = p := by
  rcases p with ⟨t, w₁, w₂⟩
  ext k
  · simp [unpackStudentizedCoord, packStudentizedCoord]
  · simp [unpackStudentizedCoord, packStudentizedCoord]
  · have h1 : ¬ n - 1 < n - 2 := by omega
    have h2 : n - 1 ≠ n - 2 := by omega
    simp [unpackStudentizedCoord, packStudentizedCoord, h1, h2]

@[simp]
theorem packStudentizedCoord_unpackStudentizedCoord {n : ℕ} (hn : 3 ≤ n) (y : Fin n → ℝ) :
    packStudentizedCoord (unpackStudentizedCoord hn y) = y := by
  ext r; rcases lt_trichotomy (r : ℕ) (n - 2) with hlt | heq | hgt
  · simp [packStudentizedCoord, unpackStudentizedCoord, hlt]
  · have hr : r = ⟨n - 2, by omega⟩ := Fin.ext heq
    rw [hr]; dsimp [packStudentizedCoord, unpackStudentizedCoord]
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  · have hr : r = ⟨n - 1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
    rw [hr]; dsimp [packStudentizedCoord, unpackStudentizedCoord]
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Continuous linear equivalence between `(Fin (n - 2) → ℝ) × ℝ × ℝ` and `Fin n → ℝ`
(`3 ≤ n`). -/
def packStudentizedCoordCLE {n : ℕ} (hn : 3 ≤ n) :
    ((Fin (n - 2) → ℝ) × ℝ × ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toFun := packStudentizedCoord
  invFun := unpackStudentizedCoord hn
  left_inv := unpackStudentizedCoord_packStudentizedCoord hn
  right_inv := packStudentizedCoord_unpackStudentizedCoord hn
  map_add' p q := by
    ext r; dsimp [packStudentizedCoord]; split_ifs <;> rfl
  map_smul' c p := by
    ext r; dsimp [packStudentizedCoord]; split_ifs <;> rfl
  continuous_toFun := continuous_pi fun r ↦ by
    dsimp [packStudentizedCoord]
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun k ↦ continuous_apply _)
    ((continuous_apply _).prodMk (continuous_apply _))

@[simp]
theorem packStudentizedCoordCLE_apply {n : ℕ} (hn : 3 ≤ n)
    (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    packStudentizedCoordCLE hn p = packStudentizedCoord p := by
  unfold packStudentizedCoordCLE; rfl

@[simp]
theorem packStudentizedCoordCLE_symm_apply {n : ℕ} (hn : 3 ≤ n) (y : Fin n → ℝ) :
    (packStudentizedCoordCLE hn).symm y = unpackStudentizedCoord hn y := by
  unfold packStudentizedCoordCLE; rfl

/-- `packStudentizedCoord` preserves Lebesgue `volume` (`3 ≤ n`). -/
theorem measurePreserving_packStudentizedCoord {n : ℕ} (hn : 3 ≤ n) :
    MeasurePreserving (packStudentizedCoord (n := n)) volume volume := by
  let e1 : (Fin n → ℝ) ≃ᵐ (Fin ((n - 1) + 1) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega))).symm
  let e2 : (Fin ((n - 1) + 1) → ℝ) ≃ᵐ (ℝ × (Fin (n - 1) → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 1) + 1) ↦ ℝ) (Fin.last (n - 1))
  let e3 : (Fin (n - 1) → ℝ) ≃ᵐ (Fin ((n - 2) + 1) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega))).symm
  let e4 : (Fin ((n - 2) + 1) → ℝ) ≃ᵐ (ℝ × (Fin (n - 2) → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 2) + 1) ↦ ℝ) (Fin.last (n - 2))
  have h1 : MeasurePreserving e1 volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega))).symm
  have h2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin ((n - 1) + 1) ↦ ℝ) (Fin.last (n - 1))
  have h3 : MeasurePreserving e3 volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega))).symm
  have h4 : MeasurePreserving e4 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin ((n - 2) + 1) ↦ ℝ) (Fin.last (n - 2))
  let eSwap1 : (ℝ × (ℝ × (Fin (n - 2) → ℝ))) ≃ᵐ ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
    { toFun := fun q ↦ (q.2.2, q.2.1, q.1)
      invFun := fun p ↦ (p.2.2, p.2.1, p.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_fst)
      measurable_invFun := measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_fst) }
  have hSwap1 : MeasurePreserving eSwap1 volume volume := by
    let eAssoc : ((ℝ × ℝ) × (Fin (n - 2) → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin (n - 2) → ℝ)) :=
      MeasurableEquiv.prodAssoc
    let eComm1 : ((ℝ × ℝ) × (Fin (n - 2) → ℝ)) ≃ᵐ ((Fin (n - 2) → ℝ) × (ℝ × ℝ)) :=
      MeasurableEquiv.prodComm
    let eComm2 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodComm
    have ha : MeasurePreserving eAssoc.symm volume volume :=
      MeasurePreserving.symm _
        { measurable := eAssoc.measurable
          map_eq := by
            change Measure.map MeasurableEquiv.prodAssoc
              ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (Fin (n - 2) → ℝ))) =
              (volume : Measure ℝ).prod (volume : Measure (ℝ × (Fin (n - 2) → ℝ)))
            rw [Measure.volume_eq_prod ℝ ℝ, Measure.volume_eq_prod ℝ (Fin (n - 2) → ℝ),
              Measure.prodAssoc_prod] }
    have hb : MeasurePreserving eComm1 volume volume := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (Fin (n - 2) → ℝ),
        Measure.volume_eq_prod (Fin (n - 2) → ℝ) (ℝ × ℝ)]
      exact Measure.measurePreserving_swap
    have hc : MeasurePreserving ((MeasurableEquiv.refl (Fin (n - 2) → ℝ)).prodCongr eComm2)
        volume volume := by
      refine (MeasurePreserving.id volume).prod ?_
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact Measure.measurePreserving_swap
    have heq : (eSwap1 : (ℝ × ℝ × (Fin (n - 2) → ℝ)) → ((Fin (n - 2) → ℝ) × ℝ × ℝ)) =
        ((MeasurableEquiv.refl (Fin (n - 2) → ℝ)).prodCongr eComm2) ∘
          (eComm1 ∘ eAssoc.symm) := by
      ext ⟨w₂, w₁, t⟩ <;> rfl
    simpa only [heq] using hc.comp (hb.comp ha)
  let eFull : (Fin n → ℝ) ≃ᵐ ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
    e1.trans (e2.trans (((MeasurableEquiv.refl ℝ).prodCongr (e3.trans e4)).trans eSwap1))
  have hmpFull : MeasurePreserving eFull volume volume :=
    hSwap1.comp (((MeasurePreserving.id volume).prod (h4.comp h3)).comp (h2.comp h1))
  have heq : (packStudentizedCoord (n := n)) = eFull.symm := by
    ext ⟨t, w₁, w₂⟩ r
    have hunpack : ∀ y : Fin n → ℝ, eFull y = unpackStudentizedCoord hn y := fun y ↦ by
      have he1 : ∀ j : Fin ((n - 1) + 1), e1 y j = y ⟨j.val, by omega⟩ := fun _ ↦ rfl
      have he2 : e2 (e1 y) = (y ⟨n - 1, by omega⟩, fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩) := by
        refine Prod.ext ?_ (funext fun i ↦ ?_)
        · change e1 y (Fin.last (n - 1)) = _; rfl
        · change (Fin.last (n - 1)).removeNth (e1 y) i = _
          rw [Fin.removeNth_apply, Fin.succAbove_last]; rfl
      have he34 : e4 (e3 (e2 (e1 y)).2) =
          (y ⟨n - 2, by omega⟩, fun k : Fin (n - 2) ↦ y ⟨k.val, by omega⟩) := by
        rw [he2]
        refine Prod.ext ?_ (funext fun k ↦ ?_)
        · change (e3 fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩) (Fin.last (n - 2)) = _; rfl
        · change (Fin.last (n - 2)).removeNth (e3 fun i : Fin (n - 1) ↦ y ⟨i.val, by omega⟩) k = _
          rw [Fin.removeNth_apply, Fin.succAbove_last]; rfl
      change eSwap1 ((e2 (e1 y)).1, e4 (e3 (e2 (e1 y)).2)) = unpackStudentizedCoord hn y
      rw [he34, he2]; rfl
    have hinv : eFull.symm (t, w₁, w₂) = packStudentizedCoord (t, w₁, w₂) := by
      have := hunpack (eFull.symm (t, w₁, w₂))
      rw [eFull.apply_symm_apply] at this
      rw [← packStudentizedCoord_unpackStudentizedCoord hn (eFull.symm (t, w₁, w₂)), ← this]
    exact congrFun hinv.symm r
  simpa only [heq] using hmpFull.symm

/-! ### Explicit Jacobians of `(T₁*)⁻¹` and `(T₂*)⁻¹` -/

/-- Absolute Jacobian determinant $|J_1^*(t, w_2)| = \sqrt{n}\,(n - 1)^{(n - 1)/2}\,
|w_2|^{n - 2}\, g_{n - 2}(t)^{-1/2}$ of $(T_1^*)^{-1}$. -/
def studentizedJacobian1 (n : ℕ) (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) : ℝ :=
  Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |p.2.2| ^ (n - 2) *
    (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `studentizedJacobian1`. -/
theorem studentizedJacobian1_def (n : ℕ) (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    studentizedJacobian1 n p =
      Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |p.2.2| ^ (n - 2) *
        (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ)) := by
  unfold studentizedJacobian1; rfl

/-- Absolute Jacobian determinant $|J_2^*(t, w_1, w_3)| = \sqrt{n}\,(n - 1)^{(n - 1)/2}\,
w_1^{n - 1}\, w_3^{n - 2}\, g_{n - 2}(t)^{-1/2}$ of $(T_2^*)^{-1}$ (Lemma 3). -/
def studentizedJacobian2 (n : ℕ) (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) : ℝ :=
  Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |p.2.1| ^ (n - 1) * |p.2.2| ^ (n - 2) *
    (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `studentizedJacobian2`. -/
theorem studentizedJacobian2_def (n : ℕ) (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    studentizedJacobian2 n p =
      Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |p.2.1| ^ (n - 1) * |p.2.2| ^ (n - 2) *
        (sphereResidual (n - 2) p.1) ^ (-(1 / 2 : ℝ)) := by
  unfold studentizedJacobian2; rfl

/-- On `w₁ > 0, w₃ > 0`, `studentizedJacobian2` simplifies to
`√n * (n - 1)^((n - 1)/2) * w₁^(n - 1) * w₃^(n - 2) * g^(-1/2)`. -/
theorem studentizedJacobian2_eq_of_pos {n : ℕ} {t : Fin (n - 2) → ℝ} {w₁ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₃ : 0 < w₃) :
    studentizedJacobian2 n (t, w₁, w₃) =
      Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * w₁ ^ (n - 1) * w₃ ^ (n - 2) *
        (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by
  rw [studentizedJacobian2_def, abs_of_pos hw₁, abs_of_pos hw₃]

private def finSplitThreeEquiv {n : ℕ} (hn : 3 ≤ n) : Fin (n - 2) ⊕ Unit ⊕ Unit ≃ Fin n where
  toFun x := match x with
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr (Sum.inl ()) => ⟨n - 2, by omega⟩
    | Sum.inr (Sum.inr ()) => ⟨n - 1, by omega⟩
  invFun r := if h : (r : ℕ) < n - 2 then Sum.inl ⟨r, h⟩
    else if (r : ℕ) = n - 2 then Sum.inr (Sum.inl ()) else Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with k | ⟨⟨⟩ | ⟨⟩⟩
    · simp
    · simp
    · simp [show ¬ n - 1 < n - 2 by omega, show n - 1 ≠ n - 2 by omega]
  right_inv r := by
    rcases lt_trichotomy (r : ℕ) (n - 2) with hlt | heq | hgt
    · simp [hlt]
    · simp only [heq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]; exact Fin.ext heq.symm
    · have := r.isLt; have hne : (r : ℕ) ≠ n - 2 := by omega
      simp only [dite_eq_right hgt.not_gt, ite_eq_right hne]; exact Fin.ext (by dsimp; omega)

private lemma prod_fin_split_head {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∏ r : Fin n, f r =
      (∏ k : Fin (n - 2), f ⟨k.val, by omega⟩) * f ⟨n - 2, by omega⟩ * f ⟨n - 1, by omega⟩ := by
  rw [← Equiv.prod_comp (finSplitThreeEquiv hn) f, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [finSplitThreeEquiv, mul_assoc]

private lemma sum_fin_split_three {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∑ r : Fin n, f r =
      (∑ k : Fin (n - 2), f ⟨k.val, by omega⟩) + f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ := by
  rw [← Equiv.sum_comp (finSplitThreeEquiv hn) f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [finSplitThreeEquiv, add_assoc]

private lemma hasFDerivAt_sphereResidual_full {n : ℕ} (t : Fin (n - 2) → ℝ) :
    HasFDerivAt (fun s : Fin (n - 2) → ℝ ↦ sphereResidual (n - 2) s)
      (∑ k : Fin (n - 2), (-2 * t k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) k)
      t := by
  have heq : (fun s : Fin (n - 2) → ℝ ↦ sphereResidual (n - 2) s) =
      ((fun _ ↦ (1 : ℝ)) - ∑ k : Fin (n - 2), fun s : Fin (n - 2) → ℝ ↦ s k ^ 2) := by
    ext s; simp [sphereResidual_full]
  rw [heq]
  have hterm : ∀ k : Fin (n - 2),
      HasFDerivAt (fun s : Fin (n - 2) → ℝ ↦ s k ^ 2)
        ((2 * t k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) k) t :=
    fun k ↦ by
      have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) k).hasFDerivAt
        (x := t)
      simpa [two_mul, smul_eq_mul, mul_comm] using hk.pow 2
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  refine ((hasFDerivAt_const (1 : ℝ) t).sub hsum).congr_fderiv ?_
  ext dt
  simp only [sum_apply, neg_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasFDerivAt_helmertPreimage {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (hg : 0 < sphereResidual (n - 2) t) :
    HasFDerivAt (helmertPreimage (n := n))
      (ContinuousLinearMap.pi fun r : Fin n ↦
        if hr : (r : ℕ) < n - 2 then
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) ⟨r, hr⟩
        else if (r : ℕ) = n - 2 then
          ∑ k : Fin (n - 2), (t k / Real.sqrt (sphereResidual (n - 2) t)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) k
        else 0) t := by
  refine hasFDerivAt_pi.mpr fun r ↦ ?_
  rcases lt_trichotomy (r : ℕ) (n - 2) with hlt | heq | hgt
  · simp only [dite_eq_left hlt]
    have hfun : (fun s : Fin (n - 2) → ℝ ↦ helmertPreimage s r) = fun s ↦ s ⟨r, hlt⟩ :=
      funext fun s ↦ helmertPreimage_lt s hlt
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) ⟨r, hlt⟩).hasFDerivAt
  · simp only [dite_eq_right (not_lt_of_ge heq.ge), ite_eq_left heq]
    have hfun : (fun s : Fin (n - 2) → ℝ ↦ helmertPreimage s r) =
        fun s ↦ -Real.sqrt (sphereResidual (n - 2) s) :=
      funext fun s ↦ helmertPreimage_eq_sub_two s heq
    rw [hfun]
    have hsqrt := HasFDerivAt.sqrt (hasFDerivAt_sphereResidual_full t) hg.ne'
    refine hsqrt.neg.congr_fderiv ?_
    ext dt
    simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hne : (r : ℕ) ≠ n - 2 := by omega
    have hrlast : (r : ℕ) + 1 = n := by have := r.isLt; omega
    simp only [dite_eq_right hgt.not_gt, ite_eq_right hne]
    have hfun : (fun s : Fin (n - 2) → ℝ ↦ helmertPreimage s r) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ helmertPreimage_last hn s hrlast
    rw [hfun]
    exact hasFDerivAt_const (0 : ℝ) t

private def studentizedJacMatrix1 {n : ℕ} (t : Fin (n - 2) → ℝ) (w₂ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r j ↦
    if hr : (r : ℕ) < n - 2 then
      if (j : ℕ) = (r : ℕ) then w₂ * Real.sqrt ((n : ℝ) - 1)
      else if (j : ℕ) = n - 1 then Real.sqrt ((n : ℝ) - 1) * t ⟨r, hr⟩
      else 0
    else if (r : ℕ) = n - 2 then
      if hj : (j : ℕ) < n - 2 then
        w₂ * Real.sqrt ((n : ℝ) - 1) * t ⟨j, hj⟩ / Real.sqrt (sphereResidual (n - 2) t)
      else if (j : ℕ) = n - 1 then -Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t)
      else 0
    else
      if (j : ℕ) = n - 2 then Real.sqrt n else 0

private lemma abs_det_studentizedJacMatrix1 {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (hg : 0 < sphereResidual (n - 2) t) (w₂ : ℝ) :
    |(studentizedJacMatrix1 (n := n) t w₂).det| =
      Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |w₂| ^ (n - 2) *
        (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let E : Matrix (Fin n) (Fin n) ℝ := fun r j ↦
    if r = j then 1
    else if (r : ℕ) = n - 2 then
      if hj : (j : ℕ) < n - 2 then -t ⟨j, hj⟩ / Real.sqrt (sphereResidual (n - 2) t) else 0
    else 0
  have hE_lower : E.IsLowerTriangular := by
    intro r j hlt
    have hlt' : (r : ℕ) < (j : ℕ) := hlt
    dsimp only [E]; rw [ite_eq_right (Fin.ne_of_val_ne hlt'.ne)]
    split_ifs with hr hj
    · exfalso; omega
    · rfl
    · rfl
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_lower]
    exact Finset.prod_eq_one fun r _ ↦ by dsimp [E]; simp
  let i1 : Fin n := ⟨n - 2, by omega⟩
  let i2 : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i1 i2
  let M := studentizedJacMatrix1 (n := n) t w₂
  let U : Matrix (Fin n) (Fin n) ℝ := (E * M).submatrix id σ
  have hσ_lt : ∀ j : Fin n, (j : ℕ) < n - 2 → σ j = j := fun j hj ↦ by
    apply Equiv.swap_apply_of_ne_of_ne <;>
      [exact Fin.ne_of_val_ne (by dsimp [i1]; omega); exact Fin.ne_of_val_ne (by dsimp [i2]; omega)]
  have hσ_i1 : σ i1 = i2 := Equiv.swap_apply_left i1 i2
  have hσ_i2 : σ i2 = i1 := Equiv.swap_apply_right i1 i2
  have hEM_lt : ∀ r : Fin n, (r : ℕ) < n - 2 → ∀ j : Fin n, (E * M) r j = M r j := by
    intro r hr j; rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · dsimp [E]; rw [ite_eq_left rfl, one_mul]
    · intro k _ hkr
      have hne : (r : ℕ) ≠ n - 2 := by omega
      dsimp [E]; rw [ite_eq_right hkr.symm, ite_eq_right hne, zero_mul]
    · intro hr'; exact (hr' (Finset.mem_univ r)).elim
  have hEM_sub_two : ∀ j : Fin n, (E * M) i1 j =
      if (j : ℕ) = n - 1 then -Real.sqrt ((n : ℝ) - 1) / Real.sqrt (sphereResidual (n - 2) t)
      else 0 := by
    intro j; rw [Matrix.mul_apply]
    have hsplit : ∑ k : Fin n, E i1 k * M k j =
        (∑ k : Fin (n - 2), E i1 ⟨k.val, by omega⟩ * M ⟨k.val, by omega⟩ j) +
          E i1 i1 * M i1 j := by
      have hlast : E i1 i2 * M i2 j = 0 := by
        dsimp [E, i1, i2]
        have h12 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [ite_eq_right h12, ite_eq_left rfl, dite_eq_right (by omega), zero_mul]
      rw [sum_fin_split_head hn (fun k ↦ E i1 k * M k j) hlast]
    rw [hsplit]
    by_cases hj_lt : (j : ℕ) < n - 2
    · rw [ite_eq_right (by omega)]
      let j' : Fin (n - 2) := ⟨j.val, hj_lt⟩
      have hsum_j : ∑ k : Fin (n - 2), E i1 ⟨k.val, by omega⟩ * M ⟨k.val, by omega⟩ j =
          (-t j' / Real.sqrt (sphereResidual (n - 2) t)) * (w₂ * Real.sqrt ((n : ℝ) - 1)) := by
        rw [Finset.sum_eq_single j']
        · dsimp [E, M, studentizedJacMatrix1, i1, j']
          rw [ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl,
            dite_eq_left hj_lt, dite_eq_left hj_lt, ite_eq_left rfl]
        · intro k _ hkj
          have hk_ne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
          dsimp [M, studentizedJacMatrix1]
          rw [ite_eq_left k.isLt, ite_eq_right hk_ne, ite_eq_right (by omega), mul_zero]
        · intro hj'; exact (hj' (Finset.mem_univ j')).elim
      have hmid : E i1 i1 * M i1 j =
          w₂ * Real.sqrt ((n : ℝ) - 1) * t j' / Real.sqrt (sphereResidual (n - 2) t) := by
        dsimp [E, M, studentizedJacMatrix1, i1, j']
        rw [ite_eq_left rfl, one_mul, dite_eq_right (by omega), ite_eq_left rfl,
          dite_eq_left hj_lt]
      rw [hsum_j, hmid]; ring
    · by_cases hj_mid : (j : ℕ) = n - 2
      · rw [ite_eq_right (by omega)]
        have h1 : ∀ k : Fin (n - 2), E i1 ⟨k.val, by omega⟩ * M ⟨k.val, by omega⟩ j = 0 :=
          fun k ↦ by
            dsimp [M, studentizedJacMatrix1]
            rw [ite_eq_left k.isLt, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
        have h2 : M i1 j = 0 := by
          dsimp [M, studentizedJacMatrix1, i1]
          rw [dite_eq_right (by omega), ite_eq_left rfl, dite_eq_right hj_lt,
            ite_eq_right (by omega)]
        simp [h1, h2]
      · have hj_last : (j : ℕ) = n - 1 := by have := j.isLt; omega
        rw [ite_eq_left hj_last]
        have hsum_t : ∑ k : Fin (n - 2), E i1 ⟨k.val, by omega⟩ * M ⟨k.val, by omega⟩ j =
            -(Real.sqrt ((n : ℝ) - 1) / Real.sqrt (sphereResidual (n - 2) t)) *
              ∑ k : Fin (n - 2), t k ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [E, M, studentizedJacMatrix1, i1]
          rw [ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl,
            ite_eq_left k.isLt, ite_eq_left k.isLt, ite_eq_right (by omega), ite_eq_left hj_last]
          ring
        have hmid : E i1 i1 * M i1 j =
            -Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) := by
          dsimp [E, M, studentizedJacMatrix1, i1]
          rw [ite_eq_left rfl, one_mul, dite_eq_right (by omega), ite_eq_left rfl,
            dite_eq_right hj_lt, ite_eq_left hj_last]
        rw [hsum_t, hmid]
        have hsne : Real.sqrt (sphereResidual (n - 2) t) ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
        have hsq : Real.sqrt (sphereResidual (n - 2) t) ^ 2 = 1 - ∑ k : Fin (n - 2), t k ^ 2 := by
          rw [Real.sq_sqrt hg.le, sphereResidual_full]
        field_simp [hsne]
        nlinarith [hsq]
  have hEM_last : ∀ j : Fin n, (E * M) i2 j = if (j : ℕ) = n - 2 then Real.sqrt n else 0 := by
    intro j; rw [Matrix.mul_apply, Finset.sum_eq_single i2]
    · dsimp [E, M, studentizedJacMatrix1, i2]
      rw [ite_eq_left rfl, one_mul, dite_eq_right (by omega), ite_eq_right (by omega)]
    · intro k _ hki2
      dsimp [E, i2]; rw [ite_eq_right hki2.symm, ite_eq_right (by omega), zero_mul]
    · intro hi2; exact (hi2 (Finset.mem_univ i2)).elim
  have hU_upper : U.IsUpperTriangular := by
    intro r j hlt
    dsimp only [U, Matrix.submatrix_apply, id_eq]
    have hj_lt : (j : ℕ) < (r : ℕ) := hlt
    have := r.isLt; have := j.isLt
    rcases lt_trichotomy (r : ℕ) (n - 2) with hr_lt | hr_eq | hr_gt
    · have hj_lt2 : (j : ℕ) < n - 2 := hj_lt.trans hr_lt
      rw [hσ_lt j hj_lt2, hEM_lt r hr_lt j]
      dsimp [M, studentizedJacMatrix1]
      rw [dite_eq_left hr_lt, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hr_eq' : r = i1 := Fin.ext hr_eq
      have hj_lt2 : (j : ℕ) < n - 2 := by omega
      rw [hr_eq', hσ_lt j hj_lt2, hEM_sub_two j, ite_eq_right (by omega)]
    · have hr_eq' : r = i2 := Fin.ext (by dsimp [i2]; omega)
      rw [hr_eq', hEM_last (σ j)]
      by_cases hj_lt2 : (j : ℕ) < n - 2
      · rw [hσ_lt j hj_lt2, ite_eq_right (by omega)]
      · have hj_i1 : j = i1 := Fin.ext (by dsimp [i1]; omega)
        rw [hj_i1, hσ_i1]; dsimp [i2]; rw [ite_eq_right (by omega)]
  have hU_det : U.det = -((w₂ * Real.sqrt ((n : ℝ) - 1)) ^ (n - 2) *
      (Real.sqrt ((n : ℝ) - 1) / Real.sqrt (sphereResidual (n - 2) t)) * Real.sqrt n) := by
    rw [Matrix.det_of_isUpperTriangular hU_upper, prod_fin_split_head hn]
    have hk_prod : ∏ k : Fin (n - 2), U ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ =
        (w₂ * Real.sqrt ((n : ℝ) - 1)) ^ (n - 2) := by
      have hconst : ∀ k : Fin (n - 2),
          U ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ = w₂ * Real.sqrt ((n : ℝ) - 1) := fun k ↦ by
        dsimp only [U, Matrix.submatrix_apply, id_eq]
        rw [hσ_lt ⟨k.val, by omega⟩ k.isLt, hEM_lt ⟨k.val, by omega⟩ k.isLt]
        dsimp [M, studentizedJacMatrix1]; rw [ite_eq_left k.isLt, ite_eq_left rfl]
      simp [hconst]
    have hi1_val : U i1 i1 = -Real.sqrt ((n : ℝ) - 1) / Real.sqrt (sphereResidual (n - 2) t) := by
      dsimp only [U, Matrix.submatrix_apply, id_eq]
      rw [hσ_i1, hEM_sub_two i2]; simp [i2]
    have hi2_val : U i2 i2 = Real.sqrt n := by
      dsimp only [U, Matrix.submatrix_apply, id_eq]
      rw [hσ_i2, hEM_last i1]; simp [i1]
    rw [hk_prod, hi1_val, hi2_val]; ring
  have hM_abs_det : |M.det| = |U.det| := by
    have h1 : U.det = (Equiv.Perm.sign σ : ℝ) * (E.det * M.det) := by
      dsimp only [U]; rw [Matrix.det_permute', Matrix.det_mul]
    rw [h1, hE_det, one_mul, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_swap
      (Fin.ne_of_val_ne (by dsimp [i1, i2]; omega))]
    norm_num
  rw [show studentizedJacMatrix1 (n := n) t w₂ = M from rfl, hM_abs_det, hU_det, abs_neg,
    abs_mul, abs_mul, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hrpow1 : Real.sqrt ((n : ℝ) - 1) ^ (n - 2) * Real.sqrt ((n : ℝ) - 1) =
      ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (((n : ℝ) - 1) ^ (1 / 2 : ℝ)) (n - 1), ← Real.rpow_mul hn1_pos.le,
      Nat.cast_sub (by omega), Nat.cast_one]
    congr 1; ring
  have hrpow2 : (Real.sqrt (sphereResidual (n - 2) t))⁻¹ =
      (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hg.le]
  rw [div_eq_mul_inv, hrpow2]
  calc |w₂| ^ (n - 2) * Real.sqrt ((n : ℝ) - 1) ^ (n - 2) *
        (Real.sqrt ((n : ℝ) - 1) * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ))) * Real.sqrt n
      = Real.sqrt n * (Real.sqrt ((n : ℝ) - 1) ^ (n - 2) * Real.sqrt ((n : ℝ) - 1)) *
          |w₂| ^ (n - 2) * (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by ring
    _ = Real.sqrt n * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * |w₂| ^ (n - 2) *
          (sphereResidual (n - 2) t) ^ (-(1 / 2 : ℝ)) := by rw [hrpow1]

/-- Fréchet derivative and Jacobian determinant of
`studentizedTransform1Inv ∘ unpackStudentizedCoord hn` whenever
`0 < sphereResidual (n - 2) (unpackStudentizedCoord hn y).1` (`3 ≤ n`). -/
theorem hasFDerivAt_studentizedTransform1Inv_unpack {n : ℕ} (hn : 3 ≤ n) {y : Fin n → ℝ}
    (hg : 0 < sphereResidual (n - 2) (unpackStudentizedCoord hn y).1) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (studentizedTransform1Inv ∘ unpackStudentizedCoord hn) L y ∧
        |LinearMap.det L.toLinearMap| = studentizedJacobian1 n (unpackStudentizedCoord hn y) := by
  set t := (unpackStudentizedCoord hn y).1
  set w₁ := (unpackStudentizedCoord hn y).2.1
  set w₂ := (unpackStudentizedCoord hn y).2.2
  let M := studentizedJacMatrix1 (n := n) t w₂
  let A : Matrix (Fin n) (Fin n) ℝ := (helmertMatrix n)ᵀ * M
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := A.toLin'.toContinuousLinearMap
  refine ⟨L, ?_, ?_⟩
  · have hcomp : (studentizedTransform1Inv ∘ unpackStudentizedCoord hn) = fun z : Fin n → ℝ ↦
        fun i : Fin n ↦ (unpackStudentizedCoord hn z).2.1 +
          (unpackStudentizedCoord hn z).2.2 * Real.sqrt ((n : ℝ) - 1) *
            ((helmertMatrix n)ᵀ *ᵥ helmertPreimage (unpackStudentizedCoord hn z).1) i := by
      ext z i
      simp only [Function.comp_apply, studentizedTransform1Inv_def,
        lambdaTilde_eq_sqrt_mul_transpose_mulVec hn]
      ring
    rw [hcomp]
    have hL_pi : L = ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp L := by
      ext h i; rfl
    rw [hL_pi]
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let cCLE := packStudentizedCoordCLE hn
    have h_u : HasFDerivAt (unpackStudentizedCoord hn) cCLE.symm.toContinuousLinearMap y :=
      cCLE.symm.hasFDerivAt
    have h_w1 : HasFDerivAt (fun z : Fin n → ℝ ↦ (unpackStudentizedCoord hn z).2.1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 2, by omega⟩) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 2, by omega⟩).hasFDerivAt
    have h_w2 : HasFDerivAt (fun z : Fin n → ℝ ↦ (unpackStudentizedCoord hn z).2.2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 1, by omega⟩) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 1, by omega⟩).hasFDerivAt
    let Lt : (Fin n → ℝ) →L[ℝ] (Fin (n - 2) → ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin (n - 2) → ℝ) (ℝ × ℝ)).comp cCLE.symm.toContinuousLinearMap
    have h_t : HasFDerivAt (fun z : Fin n → ℝ ↦ (unpackStudentizedCoord hn z).1) Lt y :=
      (ContinuousLinearMap.fst ℝ (Fin (n - 2) → ℝ) (ℝ × ℝ)).hasFDerivAt.comp y h_u
    let Lpre0 : (Fin (n - 2) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r : Fin n ↦
        if hr : (r : ℕ) < n - 2 then
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) ⟨r, hr⟩
        else if (r : ℕ) = n - 2 then
          ∑ k : Fin (n - 2), (t k / Real.sqrt (sphereResidual (n - 2) t)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 2) ↦ ℝ) k
        else 0
    have h_pre : HasFDerivAt (fun z : Fin n → ℝ ↦ helmertPreimage (unpackStudentizedCoord hn z).1)
        (Lpre0.comp Lt) y := (hasFDerivAt_helmertPreimage hn hg).comp y h_t
    have h_row : HasFDerivAt (fun z : Fin n → ℝ ↦
          ((helmertMatrix n)ᵀ *ᵥ helmertPreimage (unpackStudentizedCoord hn z).1) i)
        (∑ r : Fin n, (helmertMatrix n r i) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).comp
            (Lpre0.comp Lt))) y := by
      have heq : (fun z : Fin n → ℝ ↦
            ((helmertMatrix n)ᵀ *ᵥ helmertPreimage (unpackStudentizedCoord hn z).1) i) =
          fun z ↦ ∑ r : Fin n, helmertMatrix n r i *
            helmertPreimage (unpackStudentizedCoord hn z).1 r := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      have hsum_ind : ∀ s : Finset (Fin n),
          HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ r ∈ s, helmertMatrix n r i *
              helmertPreimage (unpackStudentizedCoord hn z).1 r)
            (∑ r ∈ s, (helmertMatrix n r i) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).comp
                (Lpre0.comp Lt))) y := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) y
        | @insert r s hr ih =>
          simp only [Finset.sum_insert hr]
          have hr' : HasFDerivAt
              (fun z : Fin n → ℝ ↦ helmertMatrix n r i *
                helmertPreimage (unpackStudentizedCoord hn z).1 r)
              ((helmertMatrix n r i) •
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).comp
                  (Lpre0.comp Lt))) y :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.comp
              y h_pre).const_mul (helmertMatrix n r i)
          exact hr'.add ih
      exact hsum_ind Finset.univ
    have h_prod : HasFDerivAt
        (fun z : Fin n → ℝ ↦ ((unpackStudentizedCoord hn z).2.2 * Real.sqrt ((n : ℝ) - 1)) *
          ((helmertMatrix n)ᵀ *ᵥ helmertPreimage (unpackStudentizedCoord hn z).1) i) _ y :=
      (h_w2.mul_const (Real.sqrt ((n : ℝ) - 1))).mul h_row
    refine (h_w1.add h_prod).congr_fderiv ?_
    ext h
    have hLpre_apply : ∀ r : Fin n, Lpre0 (Lt h) r =
        if hr : (r : ℕ) < n - 2 then h ⟨(r : ℕ), by omega⟩
        else if (r : ℕ) = n - 2 then
          ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩
        else 0 := fun r ↦ by
      dsimp only [Lpre0, ContinuousLinearMap.pi_apply]
      split_ifs with hr1 hr2
      · rfl
      · simp [smul_eq_mul]; rfl
      · rfl
    have hLHS : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp L) h =
        ∑ r : Fin n, helmertMatrix n r i * (M *ᵥ h) r := by
      change (A *ᵥ h) i = _
      dsimp only [A]; rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [hLHS]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hLpre_apply, smul_eq_mul]
    have hlast_eq : (helmertMatrix n ⟨n - 1, by omega⟩ i) * Real.sqrt n = 1 := by
      have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
      rw [helmertMatrix_def, Matrix.of_apply, ite_eq_left hlast, one_div_mul_cancel]
      exact (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne'
    have hsplit_lhs : ∑ r : Fin n, helmertMatrix n r i * (M *ᵥ h) r =
        (∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * (M *ᵥ h) ⟨k.val, by omega⟩) +
          helmertMatrix n ⟨n - 2, by omega⟩ i * (M *ᵥ h) ⟨n - 2, by omega⟩ +
          helmertMatrix n ⟨n - 1, by omega⟩ i * (M *ᵥ h) ⟨n - 1, by omega⟩ :=
      sum_fin_split_three hn (fun r ↦ helmertMatrix n r i * (M *ᵥ h) r)
    have hMh_lt : ∀ k : Fin (n - 2), (M *ᵥ h) ⟨k.val, by omega⟩ =
        w₂ * Real.sqrt ((n : ℝ) - 1) * h ⟨k.val, by omega⟩ +
          Real.sqrt ((n : ℝ) - 1) * t k * h ⟨n - 1, by omega⟩ := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_split_three hn (fun j ↦ M ⟨k.val, by omega⟩ j * h j)]
      have h1 : ∑ j : Fin (n - 2), M ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ * h ⟨j.val, by omega⟩ =
          w₂ * Real.sqrt ((n : ℝ) - 1) * h ⟨k.val, by omega⟩ := by
        rw [Finset.sum_eq_single k]
        · dsimp [M, studentizedJacMatrix1]; rw [ite_eq_left k.isLt, ite_eq_left rfl]
        · intro j _ hjk
          dsimp [M, studentizedJacMatrix1]
          have hjk' : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
          rw [ite_eq_left k.isLt, ite_eq_right hjk', ite_eq_right (by omega), zero_mul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have h2 : M ⟨k.val, by omega⟩ ⟨n - 2, by omega⟩ = 0 := by
        dsimp [M, studentizedJacMatrix1]
        rw [ite_eq_left k.isLt, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h3 : M ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩ = Real.sqrt ((n : ℝ) - 1) * t k := by
        dsimp [M, studentizedJacMatrix1]
        rw [ite_eq_left k.isLt, ite_eq_right (by omega), ite_eq_left rfl]
      rw [h1, h2, zero_mul, add_zero, h3]
    have hMh_mid : (M *ᵥ h) ⟨n - 2, by omega⟩ =
        (∑ k : Fin (n - 2), w₂ * Real.sqrt ((n : ℝ) - 1) * t k /
          Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩) -
          Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) * h ⟨n - 1, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_split_three hn (fun j ↦ M ⟨n - 2, by omega⟩ j * h j)]
      have h1 : ∑ k : Fin (n - 2), M ⟨n - 2, by omega⟩ ⟨k.val, by omega⟩ * h ⟨k.val, by omega⟩ =
          ∑ k : Fin (n - 2), w₂ * Real.sqrt ((n : ℝ) - 1) * t k /
            Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_left rfl, ite_eq_left k.isLt]
      have h2 : M ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ = 0 := by
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_left rfl, dite_eq_right (by omega),
          ite_eq_right (by omega)]
      have h3 : M ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ =
          -Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) := by
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_left rfl, dite_eq_right (by omega), ite_eq_left rfl]
      rw [h1, h2, zero_mul, add_zero, h3]; ring
    have hMh_last : (M *ᵥ h) ⟨n - 1, by omega⟩ = Real.sqrt n * h ⟨n - 2, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_split_three hn (fun j ↦ M ⟨n - 1, by omega⟩ j * h j)]
      have h1 : ∑ k : Fin (n - 2), M ⟨n - 1, by omega⟩ ⟨k.val, by omega⟩ * h ⟨k.val, by omega⟩ =
          0 := Finset.sum_eq_zero fun k _ ↦ by
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
      have h2 : M ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = Real.sqrt n := by
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      have h3 : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
        dsimp [M, studentizedJacMatrix1]
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h1, zero_add, h2, h3, zero_mul, add_zero]
    rw [hsplit_lhs]
    simp_rw [hMh_lt, hMh_mid, hMh_last]
    have hrhs_split : ∑ r : Fin n, helmertMatrix n r i *
          (if hr : (r : ℕ) < n - 2 then h ⟨(r : ℕ), by omega⟩
          else if (r : ℕ) = n - 2 then
            ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩
          else 0) =
        (∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * h ⟨k.val, by omega⟩) +
          helmertMatrix n ⟨n - 2, by omega⟩ i *
            ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) *
              h ⟨k.val, by omega⟩ := by
      rw [sum_fin_split_three hn]
      have h1 : ∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i *
            (if hr : (k : ℕ) < n - 2 then h ⟨(k : ℕ), by omega⟩
            else if (k : ℕ) = n - 2 then
              ∑ j : Fin (n - 2), t j / Real.sqrt (sphereResidual (n - 2) t) * h ⟨j.val, by omega⟩
            else 0) =
          ∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * h ⟨k.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [dite_eq_left k.isLt]
      have h2 : (if hr : n - 2 < n - 2 then h ⟨n - 2, by omega⟩
          else if n - 2 = n - 2 then
            ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩
          else 0) =
          ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩ := by
        rw [dite_eq_right (by omega), ite_eq_left rfl]
      have h3 : (if hr : n - 1 < n - 2 then h ⟨n - 1, by omega⟩
          else if n - 1 = n - 2 then
            ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩
          else 0) = 0 := by
        rw [dite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h1, h2, h3, mul_zero, add_zero]
    have hlam_split : ((helmertMatrix n)ᵀ *ᵥ helmertPreimage t) i =
        (∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * t k) +
          helmertMatrix n ⟨n - 2, by omega⟩ i * (-Real.sqrt (sphereResidual (n - 2) t)) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_split_three hn]
      have h1 : ∑ k : Fin (n - 2), (helmertMatrix n)ᵀ i ⟨k.val, by omega⟩ *
            helmertPreimage t ⟨k.val, by omega⟩ =
          ∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * t k := by
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.transpose_apply, helmertPreimage_lt t k.isLt]
      have h2 : (helmertMatrix n)ᵀ i ⟨n - 2, by omega⟩ * helmertPreimage t ⟨n - 2, by omega⟩ =
          helmertMatrix n ⟨n - 2, by omega⟩ i * (-Real.sqrt (sphereResidual (n - 2) t)) := by
        rw [Matrix.transpose_apply, helmertPreimage_eq_sub_two t rfl]
      have h3 : (helmertMatrix n)ᵀ i ⟨n - 1, by omega⟩ *
          helmertPreimage t ⟨n - 1, by omega⟩ = 0 := by
        rw [helmertPreimage_last hn t (by dsimp; omega), mul_zero]
      rw [h1, h2, h3, add_zero]
    rw [hrhs_split, hlam_split]
    have hc_t : ∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i *
          (w₂ * Real.sqrt ((n : ℝ) - 1) * h ⟨k.val, by omega⟩ +
            Real.sqrt ((n : ℝ) - 1) * t k * h ⟨n - 1, by omega⟩) =
        w₂ * Real.sqrt ((n : ℝ) - 1) *
          (∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * h ⟨k.val, by omega⟩) +
        h ⟨n - 1, by omega⟩ * Real.sqrt ((n : ℝ) - 1) *
          (∑ k : Fin (n - 2), helmertMatrix n ⟨k.val, by omega⟩ i * t k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hc_mid : helmertMatrix n ⟨n - 2, by omega⟩ i *
          ((∑ k : Fin (n - 2), w₂ * Real.sqrt ((n : ℝ) - 1) * t k /
            Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩) -
            Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) * h ⟨n - 1, by omega⟩) =
        w₂ * Real.sqrt ((n : ℝ) - 1) * (helmertMatrix n ⟨n - 2, by omega⟩ i *
          ∑ k : Fin (n - 2), t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩) +
        h ⟨n - 1, by omega⟩ * Real.sqrt ((n : ℝ) - 1) *
          (helmertMatrix n ⟨n - 2, by omega⟩ i * (-Real.sqrt (sphereResidual (n - 2) t))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hs : ∑ k : Fin (n - 2), helmertMatrix n ⟨n - 2, by omega⟩ i *
            (w₂ * Real.sqrt ((n : ℝ) - 1) * t k / Real.sqrt (sphereResidual (n - 2) t) *
              h ⟨k.val, by omega⟩) =
          ∑ k : Fin (n - 2), w₂ * Real.sqrt ((n : ℝ) - 1) *
            (helmertMatrix n ⟨n - 2, by omega⟩ i *
              (t k / Real.sqrt (sphereResidual (n - 2) t) * h ⟨k.val, by omega⟩)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
    have hc_last : helmertMatrix n ⟨n - 1, by omega⟩ i * (Real.sqrt n * h ⟨n - 2, by omega⟩) =
        h ⟨n - 2, by omega⟩ := by
      rw [← mul_assoc, hlast_eq, one_mul]
    rw [hc_t, hc_mid, hc_last]
    ring
  · change |LinearMap.det A.toLin'| = _
    rw [LinearMap.det_toLin', show A = (helmertMatrix n)ᵀ * M from rfl, Matrix.det_mul,
      Matrix.det_transpose, abs_mul, abs_det_helmertMatrix n, one_mul,
      abs_det_studentizedJacMatrix1 hn hg w₂, studentizedJacobian1_def]

/-- Fréchet derivative and Jacobian determinant of
`studentizedTransform2Inv ∘ unpackStudentizedCoord hn` whenever
`0 < sphereResidual (n - 2) (unpackStudentizedCoord hn y).1` (`3 ≤ n`). -/
theorem hasFDerivAt_studentizedTransform2Inv_unpack {n : ℕ} (hn : 3 ≤ n) {y : Fin n → ℝ}
    (hg : 0 < sphereResidual (n - 2) (unpackStudentizedCoord hn y).1) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      HasFDerivAt (studentizedTransform2Inv ∘ unpackStudentizedCoord hn) L y ∧
        |LinearMap.det L.toLinearMap| = studentizedJacobian2 n (unpackStudentizedCoord hn y) := by
  set t := (unpackStudentizedCoord hn y).1
  set w₁ := (unpackStudentizedCoord hn y).2.1
  set w₃ := (unpackStudentizedCoord hn y).2.2
  let shear : (Fin n → ℝ) → (Fin n → ℝ) := fun z r ↦
    if (r : ℕ) = n - 1 then z ⟨n - 2, by omega⟩ * z ⟨n - 1, by omega⟩ else z r
  have h_eq : (studentizedTransform2Inv ∘ unpackStudentizedCoord hn) =
      (studentizedTransform1Inv ∘ unpackStudentizedCoord hn) ∘ shear := by
    ext z i
    simp only [Function.comp_apply, studentizedTransform2Inv_eq_transform1Inv]
    congr 1
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_)
    · simp [unpackStudentizedCoord, shear, show (k : ℕ) ≠ n - 1 by have := k.isLt; omega]
    · simp [unpackStudentizedCoord, shear, show n - 2 ≠ n - 1 by omega]
    · simp [unpackStudentizedCoord, shear]
  have h_shear_unpack : (unpackStudentizedCoord hn (shear y)).1 = t := by
    ext k; simp [unpackStudentizedCoord, shear, show (k : ℕ) ≠ n - 1 by have := k.isLt; omega, t]
  have hg' : 0 < sphereResidual (n - 2) (unpackStudentizedCoord hn (shear y)).1 := by
    rwa [h_shear_unpack]
  obtain ⟨L₁, hL₁, hdet₁⟩ := hasFDerivAt_studentizedTransform1Inv_unpack hn hg'
  let S : Matrix (Fin n) (Fin n) ℝ := fun r j ↦
    if (r : ℕ) = n - 1 then
      if (j : ℕ) = n - 2 then w₃ else if (j : ℕ) = n - 1 then w₁ else 0
    else if r = j then 1 else 0
  have hS_lower : S.IsLowerTriangular := by
    intro r j hlt
    have hlt' : (r : ℕ) < (j : ℕ) := hlt
    have := j.isLt
    dsimp only [S]
    have hne : (r : ℕ) ≠ n - 1 := by omega
    rw [ite_eq_right hne, ite_eq_right (Fin.ne_of_val_ne hlt'.ne)]
  have hS_det : S.det = w₁ := by
    rw [Matrix.det_of_isLowerTriangular S hS_lower, prod_fin_split_head hn]
    have h1 : ∏ k : Fin (n - 2), S ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        dsimp [S]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have h2 : S ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ = 1 := by
      dsimp [S]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have h3 : S ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = w₁ := by
      dsimp [S]; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    rw [h1, one_mul, h2, one_mul, h3]
  let SL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := S.toLin'.toContinuousLinearMap
  have h_shear : HasFDerivAt shear SL y := by
    have hSL_pi : SL = ContinuousLinearMap.pi fun r ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).comp SL := by
      ext h r; rfl
    rw [hSL_pi]
    refine hasFDerivAt_pi.mpr fun r ↦ ?_
    by_cases hr : (r : ℕ) = n - 1
    · have hfun : (fun z : Fin n → ℝ ↦ shear z r) =
          fun z ↦ z ⟨n - 2, by omega⟩ * z ⟨n - 1, by omega⟩ := funext fun z ↦ by
        dsimp [shear]; rw [ite_eq_left hr]
      rw [hfun]
      let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 2, by omega⟩
      let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨n - 1, by omega⟩
      have hmul := (p1.hasFDerivAt (x := y)).mul (p2.hasFDerivAt (x := y))
      refine hmul.congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, SL, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, p1, p2,
        ContinuousLinearMap.proj_apply, add_apply, smul_apply, smul_eq_mul]
      rw [sum_fin_split_three hn]
      have h0 : ∑ k : Fin (n - 2), S r ⟨k.val, by omega⟩ * h ⟨k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          dsimp [S]; rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
      have hm : S r ⟨n - 2, by omega⟩ = w₃ := by
        dsimp [S]; rw [ite_eq_left hr, ite_eq_left rfl]
      have hl : S r ⟨n - 1, by omega⟩ = w₁ := by
        dsimp [S]; rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_left rfl]
      rw [h0, zero_add, hm, hl]
      dsimp only [w₁, w₃, unpackStudentizedCoord]; ring
    · have hfun : (fun z : Fin n → ℝ ↦ shear z r) = fun z ↦ z r := funext fun z ↦ by
        dsimp [shear]; rw [ite_eq_right hr]
      rw [hfun]
      refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt
        (x := y)).congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, SL, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ContinuousLinearMap.proj_apply]
      rw [Finset.sum_eq_single r]
      · dsimp [S]; rw [ite_eq_right hr, ite_eq_left rfl, one_mul]
      · intro j _ hjr
        dsimp [S]; rw [ite_eq_right hr, ite_eq_right hjr.symm, zero_mul]
      · intro hr'; exact (hr' (Finset.mem_univ r)).elim
  refine ⟨L₁.comp SL, h_eq ▸ hL₁.comp y h_shear, ?_⟩
  change |LinearMap.det (L₁.toLinearMap.comp S.toLin')| = _
  rw [LinearMap.det_comp, abs_mul, hdet₁, LinearMap.det_toLin', hS_det]
  have h_unpack_shear : unpackStudentizedCoord hn (shear y) = (t, w₁, w₁ * w₃) := by
    refine Prod.ext h_shear_unpack (Prod.ext ?_ ?_)
    · simp [unpackStudentizedCoord, shear, w₁, show n - 2 ≠ n - 1 by omega]
    · simp [unpackStudentizedCoord, shear, w₁, w₃]
  rw [h_unpack_shear, studentizedJacobian1_def, studentizedJacobian2_def, abs_mul, mul_pow]
  have hexp : n - 1 = (n - 2) + 1 := by omega
  dsimp only [t, w₁, w₃]
  rw [hexp, pow_succ]
  ring

/-! ### Lemma 3: Change-of-Variables Formula for `T₂*` -/

private lemma strictRange_cov_data {n : ℕ} (hn : 3 ≤ n) :
    let S : Set (Fin n → ℝ) := packStudentizedCoord '' studentizedStrictRange n
    let Φ₂ : (Fin n → ℝ) → (Fin n → ℝ) := studentizedTransform2Inv ∘ unpackStudentizedCoord hn
    MeasurableSet S ∧
      Φ₂ '' S = orderedPosStrictDomain n ∧
      Set.InjOn Φ₂ S ∧
      (∀ y ∈ S, HasFDerivWithinAt Φ₂ (fderiv ℝ Φ₂ y) S y) ∧
      (orderedPosStrictDomain n : Set (Fin n → ℝ)) =ᵐ[volume] orderedPosDomain n ∧
      (studentizedStrictRange n : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ)) =ᵐ[volume]
        studentizedRange n := by
  intro S Φ₂
  have hS_meas : MeasurableSet S := by
    have hpre : S = (packStudentizedCoordCLE hn).symm ⁻¹' studentizedStrictRange n := by
      ext y; simp only [S, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩
        change unpackStudentizedCoord hn (packStudentizedCoord p) ∈ studentizedStrictRange n
        rwa [unpackStudentizedCoord_packStudentizedCoord hn]
      · intro hy
        exact ⟨unpackStudentizedCoord hn y, hy, packStudentizedCoord_unpackStudentizedCoord hn y⟩
    rw [hpre]
    exact (measurableSet_studentizedStrictRange hn).preimage
      (packStudentizedCoordCLE hn).symm.continuous.measurable
  have hΦ₂_image : Φ₂ '' S = orderedPosStrictDomain n := by
    ext x; simp only [Set.mem_image, S, Φ₂, Function.comp_apply]
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [unpackStudentizedCoord_packStudentizedCoord hn]
      exact studentizedTransform2Inv_mem_orderedPosStrictDomain hn hp
    · intro hx
      obtain ⟨p, hp, rfl⟩ := (bijOn_studentizedTransform2Inv hn).surjOn hx
      exact ⟨packStudentizedCoord p, ⟨p, hp, rfl⟩,
        by rw [unpackStudentizedCoord_packStudentizedCoord hn]⟩
  have hΦ₂_inj : Set.InjOn Φ₂ S := by
    rintro y₁ ⟨p₁, hp₁, rfl⟩ y₂ ⟨p₂, hp₂, rfl⟩ heq
    dsimp only [Φ₂, Function.comp_apply] at heq
    rw [unpackStudentizedCoord_packStudentizedCoord hn,
      unpackStudentizedCoord_packStudentizedCoord hn] at heq
    rw [(bijOn_studentizedTransform2Inv hn).injOn hp₁ hp₂ heq]
  have hΦ₂_fderiv : ∀ y ∈ S, HasFDerivWithinAt Φ₂ (fderiv ℝ Φ₂ y) S y := by
    rintro y ⟨p, hp, rfl⟩
    have hg : 0 < sphereResidual (n - 2)
        (unpackStudentizedCoord hn (packStudentizedCoord p)).1 := by
      rw [unpackStudentizedCoord_packStudentizedCoord hn]
      exact sphereResidual_pos_of_mem_studentizedStrictDomain
        (fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp) (n - 2) le_rfl
    obtain ⟨L, hL, _⟩ := hasFDerivAt_studentizedTransform2Inv_unpack hn hg
    rw [hL.fderiv]; exact hL.hasFDerivWithinAt
  have hD_set : (orderedPosStrictDomain n : Set (Fin n → ℝ)) =ᵐ[volume] orderedPosDomain n := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, volume_orderedPosDomain_diff_strict_eq_zero n⟩
    rw [Set.sdiff_eq_empty.mpr (orderedPosStrictDomain_subset_orderedPosDomain n), measure_empty]
  have hR_set : (studentizedStrictRange n : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ)) =ᵐ[volume]
      studentizedRange n := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, volume_studentizedRange_diff_strict_eq_zero hn⟩
    rw [Set.sdiff_eq_empty.mpr (studentizedStrictRange_subset_studentizedRange n), measure_empty]
  exact ⟨hS_meas, hΦ₂_image, hΦ₂_inj, hΦ₂_fderiv, hD_set, hR_set⟩

private lemma fderiv_abs_det_Φ₂_pack {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ studentizedStrictRange n) :
    |(fderiv ℝ (studentizedTransform2Inv ∘ unpackStudentizedCoord hn)
        (packStudentizedCoord p)).det| = studentizedJacobian2 n p := by
  have hg : 0 < sphereResidual (n - 2) (unpackStudentizedCoord hn (packStudentizedCoord p)).1 := by
    rw [unpackStudentizedCoord_packStudentizedCoord hn]
    exact sphereResidual_pos_of_mem_studentizedStrictDomain
      (fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp) (n - 2) le_rfl
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_studentizedTransform2Inv_unpack hn hg
  rw [hL.fderiv, ContinuousLinearMap.det, hdet, unpackStudentizedCoord_packStudentizedCoord hn]

/-- Tonelli / change-of-variables formula (`ℝ≥0∞`) for `T₂*` between `orderedPosDomain n` and
`studentizedRange n` (`3 ≤ n`, Lemma 3). -/
theorem lintegral_orderedPosDomain_eq_lintegral_studentizedRange {n : ℕ} (hn : 3 ≤ n)
    (φ : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in orderedPosDomain n, φ x =
      ∫⁻ p in studentizedRange n,
        ENNReal.ofReal (studentizedJacobian2 n p) * φ (studentizedTransform2Inv p) := by
  obtain ⟨hS_meas, hΦ₂_image, hΦ₂_inj, hΦ₂_fderiv, hD_set, hR_set⟩ := strictRange_cov_data hn
  rw [← Measure.restrict_congr_set hD_set, ← Measure.restrict_congr_set hR_set]
  have h_pack_emb : MeasurableEmbedding (packStudentizedCoord (n := n)) :=
    (packStudentizedCoordCLE hn).toHomeomorph.measurableEmbedding
  have h_mp := measurePreserving_packStudentizedCoord hn
  rw [← hΦ₂_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas hΦ₂_fderiv
    hΦ₂_inj φ, ← h_mp.setLIntegral_comp_emb h_pack_emb _ (studentizedStrictRange n)]
  refine setLIntegral_congr_fun (measurableSet_studentizedStrictRange hn) fun p hp ↦ ?_
  rw [Function.comp_apply, fderiv_abs_det_Φ₂_pack hn hp,
    unpackStudentizedCoord_packStudentizedCoord hn]

/-- Integrability equivalence for `T₂*` between `orderedPosDomain n` and `studentizedRange n`
(`3 ≤ n`, Lemma 3). -/
theorem integrableOn_orderedPosDomain_iff_studentizedRange {n : ℕ} (hn : 3 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : (Fin n → ℝ) → F) :
    IntegrableOn φ (orderedPosDomain n) volume ↔
      IntegrableOn (fun p ↦ studentizedJacobian2 n p • φ (studentizedTransform2Inv p))
        (studentizedRange n) volume := by
  obtain ⟨hS_meas, hΦ₂_image, hΦ₂_inj, hΦ₂_fderiv, hD_set, hR_set⟩ := strictRange_cov_data hn
  rw [← integrableOn_congr_set_ae hD_set, ← integrableOn_congr_set_ae hR_set]
  have h_pack_emb : MeasurableEmbedding (packStudentizedCoord (n := n)) :=
    (packStudentizedCoordCLE hn).toHomeomorph.measurableEmbedding
  have h_mp := measurePreserving_packStudentizedCoord hn
  rw [← hΦ₂_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas
    hΦ₂_fderiv hΦ₂_inj φ, h_mp.integrableOn_image h_pack_emb]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) (measurableSet_studentizedStrictRange hn)
  dsimp only [Function.comp_apply]
  rw [fderiv_abs_det_Φ₂_pack hn hp, unpackStudentizedCoord_packStudentizedCoord hn]

/-- Bochner change-of-variables formula for `T₂*` between `orderedPosDomain n` and
`studentizedRange n` (`3 ≤ n`, Lemma 3). -/
theorem integral_orderedPosDomain_eq_integral_studentizedRange {n : ℕ} (hn : 3 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : (Fin n → ℝ) → F) :
    ∫ x in orderedPosDomain n, φ x =
      ∫ p in studentizedRange n, studentizedJacobian2 n p • φ (studentizedTransform2Inv p) := by
  obtain ⟨hS_meas, hΦ₂_image, hΦ₂_inj, hΦ₂_fderiv, hD_set, hR_set⟩ := strictRange_cov_data hn
  rw [setIntegral_congr_set hD_set.symm, setIntegral_congr_set hR_set.symm]
  have h_pack_emb : MeasurableEmbedding (packStudentizedCoord (n := n)) :=
    (packStudentizedCoordCLE hn).toHomeomorph.measurableEmbedding
  have h_mp := measurePreserving_packStudentizedCoord hn
  rw [← hΦ₂_image, integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hΦ₂_fderiv
    hΦ₂_inj φ, h_mp.setIntegral_image_emb h_pack_emb _ (studentizedStrictRange n)]
  refine setIntegral_congr_fun (measurableSet_studentizedStrictRange hn) fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [fderiv_abs_det_Φ₂_pack hn hp, unpackStudentizedCoord_packStudentizedCoord hn]

end Papers.arxiv_2207_11473
