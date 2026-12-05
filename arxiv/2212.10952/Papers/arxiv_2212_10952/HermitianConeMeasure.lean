module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Complex Hermitian Cone Measure and Cholesky Change of Variables

Canonical Lebesgue measure `[dΦ]` on `HermitianMat M`, unitary invariance under `Φ ↦ U * Φ * Uᴴ`,
complex Cholesky diffeomorphism `L ↦ L * Lᴴ` onto `posDefHermitianSet M`, its Jacobian
`2 ^ M * ∏ i, (L i i) ^ (2 * (M - 1 - i) + 1)`, and change-of-variables formulas
(`MM.tex`, `arXiv:2212.10952v1`, Section 3, Eqs. (19)–(20)).
-/

public section
noncomputable section
namespace Papers.arxiv_2212_10952

open MeasureTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix

/-! ### 1. Hermitian matrices, coordinates, Lebesgue measure, and cone -/
section Coordinates

/-- The real vector space of `M × M` complex Hermitian matrices. -/
abbrev HermitianMat (M : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)
/-- Strictly lower-triangular matrix positions `(i, j)` with `j < i`. -/
abbrev StrictLowerIdx (M : ℕ) := {p : Fin M × Fin M // p.2 < p.1}
/-- Coordinate space `(Fin M → ℝ) × (StrictLowerIdx M → ℂ)` for `HermitianMat M`. -/
abbrev HermCoord (M : ℕ) := (Fin M → ℝ) × (StrictLowerIdx M → ℂ)

theorem strictLowerIdx_card (M : ℕ) : Fintype.card (StrictLowerIdx M) = M * (M - 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter, show ∀ i : Fin M, Finset.univ.filter (· < i) = Finset.Iio i
    from fun _ ↦ by ext; simp, Fin.card_Iio, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k),
    Finset.sum_range_id]

private lemma hermitian_diag_im {M : ℕ} (Φ : HermitianMat M) (i : Fin M) : (Φ.1 i i).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr Φ.2).eq i) i)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith

private lemma hermitian_apply_swap {M : ℕ} (Φ : HermitianMat M) (i j : Fin M) :
    Φ.1 j i = star (Φ.1 i j) := by simpa [Matrix.conjTranspose_apply] using
  (congrFun (congrFun (Matrix.isHermitian_iff_isSelfAdjoint.mpr Φ.2).eq j) i).symm

/-- Continuous real-linear equivalence between `HermitianMat M` and `HermCoord M`. -/
def hermitianCoordsEquiv (M : ℕ) : HermitianMat M ≃L[ℝ] HermCoord M where
  toFun Φ := (fun i ↦ (Φ.1 i i).re, fun p ↦ Φ.1 p.1.1 p.1.2)
  invFun v := ⟨Matrix.of (fun i j ↦ if h0 : i = j then (v.1 i : ℂ) else if h : j < i then
    v.2 ⟨(i, j), h⟩ else star (v.2 ⟨(j, i), lt_of_le_of_ne (not_lt.1 h) h0⟩)),
    Matrix.isHermitian_iff_isSelfAdjoint.mp (by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h.ne, h.ne', h.not_gt, h]
      · simp
      · simp [h.ne, h.ne', h.not_gt, h])⟩
  map_add' _ _ := by ext <;> simp [Matrix.add_apply]
  map_smul' _ _ := by ext <;> simp [Matrix.smul_apply, Complex.real_smul]
  left_inv Φ := Subtype.ext <| Matrix.ext fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [h.ne, h.not_gt] using (hermitian_apply_swap Φ j i).symm
    · simp only [Matrix.of_apply, ↓reduceDIte]; exact Complex.ext rfl (hermitian_diag_im Φ i).symm
    · simp [h.ne', h]
  right_inv v := by
    ext i
    · simp
    · simp [i.2.ne', i.2]
  continuous_toFun := (continuous_pi fun i ↦ Complex.continuous_re.comp
    (continuous_subtype_val.matrix_elem i i)).prodMk
    (continuous_pi fun p ↦ continuous_subtype_val.matrix_elem p.1.1 p.1.2)
  continuous_invFun := Continuous.subtype_mk (continuous_matrix fun _ _ ↦ by
    dsimp; split_ifs
    · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_star.comp ((continuous_apply _).comp continuous_snd)) _

@[simp] theorem hermitianCoordsEquiv_apply_fst {M : ℕ} (Φ : HermitianMat M) (i : Fin M) :
    (hermitianCoordsEquiv M Φ).1 i = (Φ.1 i i).re := by rfl
@[simp] theorem hermitianCoordsEquiv_apply_snd {M : ℕ} (Φ : HermitianMat M)
    (p : StrictLowerIdx M) : (hermitianCoordsEquiv M Φ).2 p = Φ.1 p.1.1 p.1.2 := by rfl
@[simp] theorem coe_hermitianCoordsEquiv_symm_diag {M : ℕ} (v : HermCoord M) (i : Fin M) :
    ((hermitianCoordsEquiv M).symm v : Matrix (Fin M) (Fin M) ℂ) i i = (v.1 i : ℂ) :=
  Complex.ext (congrFun (congrArg Prod.fst ((hermitianCoordsEquiv M).apply_symm_apply v)) i)
    (hermitian_diag_im _ i)
@[simp] theorem coe_hermitianCoordsEquiv_symm_of_gt {M : ℕ} (v : HermCoord M) {i j : Fin M}
    (h : j < i) : ((hermitianCoordsEquiv M).symm v : Matrix (Fin M) (Fin M) ℂ) i j =
      v.2 ⟨(i, j), h⟩ :=
  congrFun (congrArg Prod.snd ((hermitianCoordsEquiv M).apply_symm_apply v)) ⟨(i, j), h⟩
@[simp] theorem coe_hermitianCoordsEquiv_symm_of_lt {M : ℕ} (v : HermCoord M) {i j : Fin M}
    (h : i < j) : ((hermitianCoordsEquiv M).symm v : Matrix (Fin M) (Fin M) ℂ) i j =
      star (v.2 ⟨(j, i), h⟩) := by
  rw [hermitian_apply_swap ((hermitianCoordsEquiv M).symm v) j i,
    coe_hermitianCoordsEquiv_symm_of_gt v h]

private lemma borelSpace_hermitianMat (M : ℕ) : BorelSpace (HermitianMat M) := Subtype.borelSpace _
@[fun_prop] theorem continuous_hermitianCoordsEquiv (M : ℕ) :
    Continuous (hermitianCoordsEquiv M) := (hermitianCoordsEquiv M).continuous
@[fun_prop] theorem continuous_hermitianCoordsEquiv_symm (M : ℕ) :
    Continuous ((hermitianCoordsEquiv M).symm) := (hermitianCoordsEquiv M).symm.continuous
@[fun_prop] theorem measurable_hermitianCoordsEquiv (M : ℕ) :
    Measurable (hermitianCoordsEquiv M) :=
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  (hermitianCoordsEquiv M).continuous.measurable
@[fun_prop] theorem measurable_hermitianCoordsEquiv_symm (M : ℕ) :
    Measurable ((hermitianCoordsEquiv M).symm) :=
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  (hermitianCoordsEquiv M).symm.continuous.measurable

/-- Canonical Lebesgue measure `[dΦ]` on `HermitianMat M`. -/
def hermitianLebesgue (M : ℕ) : Measure (HermitianMat M) :=
  (volume : Measure (HermCoord M)).map (hermitianCoordsEquiv M).symm
theorem hermitianLebesgue_def (M : ℕ) : hermitianLebesgue M =
    (volume : Measure (HermCoord M)).map (hermitianCoordsEquiv M).symm := by rfl
/-- Measurable equivalence induced by `hermitianCoordsEquiv`. -/
def hermitianCoordsMeasurableEquiv (M : ℕ) : HermitianMat M ≃ᵐ HermCoord M :=
  ⟨(hermitianCoordsEquiv M).toEquiv, measurable_hermitianCoordsEquiv M,
    measurable_hermitianCoordsEquiv_symm M⟩
@[simp] theorem hermitianCoordsMeasurableEquiv_coe (M : ℕ) :
    (hermitianCoordsMeasurableEquiv M : HermitianMat M → HermCoord M) =
      hermitianCoordsEquiv M := by rfl
@[simp] theorem hermitianCoordsMeasurableEquiv_symm_coe (M : ℕ) :
    ((hermitianCoordsMeasurableEquiv M).symm : HermCoord M → HermitianMat M) =
      (hermitianCoordsEquiv M).symm := by rfl
theorem measurePreserving_hermitianCoordsEquiv_symm (M : ℕ) :
    MeasurePreserving (hermitianCoordsEquiv M).symm volume (hermitianLebesgue M) :=
  ⟨measurable_hermitianCoordsEquiv_symm M, by rw [hermitianLebesgue_def]⟩
theorem measurePreserving_hermitianCoordsEquiv (M : ℕ) :
    MeasurePreserving (hermitianCoordsEquiv M) (hermitianLebesgue M) volume := by
  simpa only [MeasurableEquiv.symm_symm, hermitianCoordsMeasurableEquiv_coe] using
    (measurePreserving_hermitianCoordsEquiv_symm M).symm (hermitianCoordsMeasurableEquiv M).symm
theorem hermitianLebesgue_zero : hermitianLebesgue 0 = Measure.dirac 0 := by
  have : IsEmpty (StrictLowerIdx 0) := ⟨fun p ↦ p.1.1.elim0⟩
  have : Unique (HermCoord 0) :=
    ⟨⟨(0, 0)⟩, fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have hvol : (volume : Measure (HermCoord 0)) = Measure.dirac 0 := by
    rw [Measure.volume_eq_prod, volume_pi, Measure.pi_of_empty _ 0, volume_pi,
      Measure.pi_of_empty _ 0, Measure.dirac_prod_dirac]; rfl
  rw [hermitianLebesgue_def, hvol, Measure.map_dirac' (measurable_hermitianCoordsEquiv_symm 0),
    map_zero]

/-- The open cone `ℋ_M^+` of positive-definite `M × M` complex Hermitian matrices. -/
def posDefHermitianSet (M : ℕ) : Set (HermitianMat M) := {Φ | Φ.1.PosDef}
theorem posDefHermitianSet_def (M : ℕ) :
    posDefHermitianSet M = {Φ : HermitianMat M | (Φ : Matrix (Fin M) (Fin M) ℂ).PosDef} := by rfl
@[simp] theorem mem_posDefHermitianSet {M : ℕ} {Φ : HermitianMat M} :
    Φ ∈ posDefHermitianSet M ↔ (Φ : Matrix (Fin M) (Fin M) ℂ).PosDef := by
  rw [posDefHermitianSet_def]; rfl
theorem isOpen_posDefHermitianSet (M : ℕ) : IsOpen (posDefHermitianSet M) :=
  posDefHermitianSet_def M ▸ Matrix.isOpen_setOfPred_posDef_selfAdjoint
theorem measurableSet_posDefHermitianSet (M : ℕ) : MeasurableSet (posDefHermitianSet M) :=
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  (isOpen_posDefHermitianSet M).measurableSet
end Coordinates

/-! ### 2. Real coordinate chart and unitary invariance of `hermitianLebesgue` -/
section UnitaryInvariance

/-- Real index type splitting `HermCoord M` into diagonal, lower real, and lower imag parts. -/
abbrev HermRealIdx (M : ℕ) := Fin M ⊕ (StrictLowerIdx M ⊕ StrictLowerIdx M)
/-- Continuous real-linear equivalence `HermCoord M ≃L[ℝ] (HermRealIdx M → ℝ)`. -/
def hermCoordRealEquiv (M : ℕ) : HermCoord M ≃L[ℝ] (HermRealIdx M → ℝ) where
  toFun x := Sum.elim x.1 (Sum.elim (fun p ↦ (x.2 p).re) (fun p ↦ (x.2 p).im))
  invFun y := (fun i ↦ y (Sum.inl i), fun p ↦
    Complex.equivRealProdCLM.symm (y (Sum.inr (Sum.inl p)), y (Sum.inr (Sum.inr p))))
  map_add' _ _ := by ext k; rcases k with _ | (_ | _) <;> simp
  map_smul' _ _ := by ext k; rcases k with _ | (_ | _) <;> simp
  left_inv _ := by ext _ <;> simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  right_inv _ := by ext k; rcases k with _ | (_ | _) <;> simp [Complex.equivRealProdCLM_symm_apply]
  continuous_toFun := continuous_pi fun
    | Sum.inl i => (continuous_apply i).comp continuous_fst
    | Sum.inr (Sum.inl p) => Complex.continuous_re.comp ((continuous_apply p).comp continuous_snd)
    | Sum.inr (Sum.inr p) => Complex.continuous_im.comp ((continuous_apply p).comp continuous_snd)
  continuous_invFun := (continuous_pi fun _ ↦ continuous_apply _).prodMk <| continuous_pi fun _ ↦
    Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))

@[simp] theorem hermCoordRealEquiv_apply_inl {M : ℕ} (x : HermCoord M) (i : Fin M) :
    hermCoordRealEquiv M x (Sum.inl i) = x.1 i := by rfl
@[simp] theorem hermCoordRealEquiv_apply_inr_inl {M : ℕ} (x : HermCoord M)
    (p : StrictLowerIdx M) : hermCoordRealEquiv M x (Sum.inr (Sum.inl p)) = (x.2 p).re := by rfl
@[simp] theorem hermCoordRealEquiv_apply_inr_inr {M : ℕ} (x : HermCoord M)
    (p : StrictLowerIdx M) : hermCoordRealEquiv M x (Sum.inr (Sum.inr p)) = (x.2 p).im := by rfl
@[simp] theorem hermCoordRealEquiv_symm_fst {M : ℕ} (y : HermRealIdx M → ℝ) (i : Fin M) :
    ((hermCoordRealEquiv M).symm y).1 i = y (Sum.inl i) :=
  congrFun ((hermCoordRealEquiv M).apply_symm_apply y) (Sum.inl i)
@[simp] theorem hermCoordRealEquiv_symm_snd {M : ℕ} (y : HermRealIdx M → ℝ)
    (p : StrictLowerIdx M) : ((hermCoordRealEquiv M).symm y).2 p =
      ⟨y (Sum.inr (Sum.inl p)), y (Sum.inr (Sum.inr p))⟩ :=
  Complex.ext (congrFun ((hermCoordRealEquiv M).apply_symm_apply y) (Sum.inr (Sum.inl p)))
    (congrFun ((hermCoordRealEquiv M).apply_symm_apply y) (Sum.inr (Sum.inr p)))

theorem measurePreserving_hermCoordRealEquiv (M : ℕ) :
    MeasurePreserving (hermCoordRealEquiv M) volume volume := by
  have h5 := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : HermRealIdx M ↦ ℝ)).comp <|
    (MeasurePreserving.id (volume : Measure (Fin M → ℝ))).prod <|
      (volume_measurePreserving_sumPiEquivProdPi_symm _).comp <|
        (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (StrictLowerIdx M)).comp
          (volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_real_prod)
  refine h5.congr (hermCoordRealEquiv M).continuous.measurable (ae_of_all _ fun _ ↦ ?_)
  ext k; rcases k with i | (p | p) <;>
    simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.arrowProdEquivProdArrow]

private lemma isSelfAdjoint_conj_matrix {M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ)
    (Φ : HermitianMat M) : IsSelfAdjoint (V * Φ.1 * Vᴴ) := Matrix.isHermitian_iff_isSelfAdjoint.mp
  <| by change (V * Φ.1 * Vᴴ)ᴴ = _; simp [(Matrix.isHermitian_iff_isSelfAdjoint.mpr Φ.2).eq,
    Matrix.mul_assoc]
private lemma conj_unitary_cancel {M : ℕ} (A B Φ : Matrix (Fin M) (Fin M) ℂ) (h : A * B = 1) :
    A * (B * Φ * A) * B = Φ := by
  calc A * (B * Φ * A) * B
      = (A * B) * Φ * (A * B) := by simp only [Matrix.mul_assoc]
    _ = 1 * Φ * 1 := by rw [h]
    _ = Φ := by simp

private def unitaryConjLinearEquiv {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    HermitianMat M ≃ₗ[ℝ] HermitianMat M where
  toFun Φ := ⟨(U : Matrix _ _ ℂ) * Φ.1 * (U : Matrix _ _ ℂ)ᴴ, isSelfAdjoint_conj_matrix _ Φ⟩
  invFun Φ := ⟨(U : Matrix _ _ ℂ)ᴴ * Φ.1 * (U : Matrix _ _ ℂ), by
    change IsSelfAdjoint _; simpa only [Matrix.conjTranspose_conjTranspose] using
      isSelfAdjoint_conj_matrix (U : Matrix (Fin M) (Fin M) ℂ)ᴴ Φ⟩
  map_add' _ _ := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' r Φ := Subtype.ext <| by
    change _ * (r • Φ.1) * _ = r • (_ * Φ.1 * _); rw [Matrix.mul_smul, Matrix.smul_mul]
  left_inv Φ := Subtype.ext <| by
    have h : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self U
    exact conj_unitary_cancel _ _ Φ.1 h
  right_inv Φ := Subtype.ext <| by
    have h : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self U
    exact conj_unitary_cancel _ _ Φ.1 h

/-- Unitary conjugation `Φ ↦ U * Φ * Uᴴ` as a continuous real-linear automorphism. -/
def unitaryConjHermitian {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    HermitianMat M ≃L[ℝ] HermitianMat M where
  toLinearEquiv := unitaryConjLinearEquiv U
  continuous_toFun := (unitaryConjLinearEquiv U).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (unitaryConjLinearEquiv U).symm.toLinearMap.continuous_of_finiteDimensional

@[simp] theorem coe_unitaryConjHermitian_apply {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ)
    (Φ : HermitianMat M) : (unitaryConjHermitian U Φ : Matrix (Fin M) (Fin M) ℂ) =
      (U : Matrix (Fin M) (Fin M) ℂ) * Φ.1 * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by rfl

private def conjRealLin {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (HermRealIdx M → ℝ) →ₗ[ℝ] (HermRealIdx M → ℝ) :=
  let e := (hermitianCoordsEquiv M).toLinearEquiv.trans (hermCoordRealEquiv M).toLinearEquiv
  e.toLinearMap ∘ₗ
    { toFun := fun Φ ↦ ⟨A * Φ.1 * Aᴴ, isSelfAdjoint_conj_matrix A Φ⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r Φ ↦ Subtype.ext <| by
        change _ * (r • Φ.1) * _ = r • (_ * Φ.1 * _); rw [Matrix.mul_smul, Matrix.smul_mul] } ∘ₗ
    e.symm.toLinearMap

private lemma abs_det_conjRealLin_unitary {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    |LinearMap.det (conjRealLin (U : Matrix (Fin M) (Fin M) ℂ))| = 1 := by
  let e := (hermitianCoordsEquiv M).toLinearEquiv.trans (hermCoordRealEquiv M).toLinearEquiv
  let f : Matrix (Fin M) (Fin M) ℂ → ℝ := fun A ↦ |LinearMap.det (conjRealLin A)|
  have hf_cont : Continuous f := by
    rw [show f = fun A ↦ |(LinearMap.toMatrix (Pi.basisFun ℝ (HermRealIdx M))
      (Pi.basisFun ℝ (HermRealIdx M)) (conjRealLin A)).det| from
        funext fun A ↦ by rw [LinearMap.det_toMatrix]]
    refine Continuous.abs (continuous_id.matrix_det.comp <| continuous_matrix fun r _ ↦ ?_)
    simp_rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    exact (continuous_apply r).comp <| (hermCoordRealEquiv M).continuous.comp <|
      (hermitianCoordsEquiv M).continuous.comp <| Continuous.subtype_mk
        ((continuous_id.matrix_mul continuous_const).matrix_mul
          continuous_id.matrix_conjTranspose) _
  have hf_mul (A B : Matrix (Fin M) (Fin M) ℂ) : f (A * B) = f A * f B := by
    simp [f, show conjRealLin (A * B) = conjRealLin A ∘ₗ conjRealLin B from LinearMap.ext fun _ ↦
      congrArg e (Subtype.ext (by simp [conjRealLin, Matrix.conjTranspose_mul, Matrix.mul_assoc])),
      LinearMap.det_comp, abs_mul]
  have hf_one : f 1 = 1 := by simp [f, show conjRealLin (1 : Matrix (Fin M) (Fin M) ℂ) =
    LinearMap.id from LinearMap.ext fun _ ↦ by simp [conjRealLin]]
  obtain ⟨B, hB⟩ := (TauCeti.Matrix.isCompact_unitaryGroup.image hf_cont).bddAbove
  have hle (V : Matrix.unitaryGroup (Fin M) ℂ) : f (V : Matrix _ _ ℂ) ≤ 1 := by
    have hpow (n : ℕ) : f (V : Matrix _ _ ℂ) ^ n = f ((V : Matrix _ _ ℂ) ^ n) := by
      induction n with | zero => simp [hf_one] | succ n ih => rw [pow_succ, pow_succ, ih, hf_mul]
    by_contra! hgt
    obtain ⟨n, _⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop B).exists
    linarith [hpow n, hB (Set.mem_image_of_mem f (pow_mem V.2 n))]
  have hprod : f (U : Matrix _ _ ℂ) * f ((U⁻¹ : Matrix.unitaryGroup (Fin M) ℂ) : Matrix _ _ ℂ) =
      1 := by rw [← hf_mul, show (U : Matrix _ _ ℂ) * ((U⁻¹ : Matrix.unitaryGroup (Fin M) ℂ) :
      Matrix (Fin M) (Fin M) ℂ) = 1 from congrArg Subtype.val (mul_inv_cancel U), hf_one]
  nlinarith [hle U, hle U⁻¹, (abs_nonneg _ : 0 ≤ f (U : Matrix _ _ ℂ))]

/-- Unitary conjugation `Φ ↦ U * Φ * Uᴴ` preserves `hermitianLebesgue M`. -/
theorem map_unitaryConjHermitian_hermitianLebesgue {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    (hermitianLebesgue M).map (unitaryConjHermitian U) = hermitianLebesgue M := by
  let T := conjRealLin (U : Matrix (Fin M) (Fin M) ℂ); have hdetT := abs_det_conjRealLin_unitary U
  have hT0 : LinearMap.det T ≠ 0 := by intro h0; rw [h0, abs_zero] at hdetT; norm_num at hdetT
  let e := (hermCoordRealEquiv M).toHomeomorph.toMeasurableEquiv
  let eH := hermitianCoordsMeasurableEquiv M
  have hT : Measurable T := (LinearMap.continuous_of_finiteDimensional T).measurable
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  rw [hermitianLebesgue_def, ← hermitianCoordsMeasurableEquiv_symm_coe,
    Measure.map_map (unitaryConjHermitian U).continuous.measurable eH.symm.measurable,
    show (unitaryConjHermitian U : HermitianMat M → HermitianMat M) ∘ eH.symm =
      eH.symm ∘ e.symm ∘ T ∘ e from funext fun x ↦ eH.injective <| e.injective <| by
        dsimp [T, e, eH, unitaryConjHermitian, unitaryConjLinearEquiv, conjRealLin]; simp; rfl,
    ← Measure.map_map eH.symm.measurable (e.symm.measurable.comp (hT.comp e.measurable)),
    ← Measure.map_map e.symm.measurable (hT.comp e.measurable), ← Measure.map_map hT e.measurable,
    show (volume : Measure (HermCoord M)).map e = volume from
      by simpa [e] using (measurePreserving_hermCoordRealEquiv M).map_eq,
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hT0, abs_inv, hdetT, inv_one,
    ENNReal.ofReal_one, one_smul,
    show (volume : Measure (HermRealIdx M → ℝ)).map e.symm = volume from
      by simpa [e] using ((measurePreserving_hermCoordRealEquiv M).symm e).map_eq]

theorem measurePreserving_unitaryConjHermitian {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ) :
    MeasurePreserving (unitaryConjHermitian U) (hermitianLebesgue M) (hermitianLebesgue M) :=
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  ⟨(unitaryConjHermitian U).continuous.measurable, map_unitaryConjHermitian_hermitianLebesgue U⟩

theorem measurePreserving_unitaryConjHermitian_restrict {M : ℕ}
    (U : Matrix.unitaryGroup (Fin M) ℂ) : MeasurePreserving (unitaryConjHermitian U)
      ((hermitianLebesgue M).restrict (posDefHermitianSet M))
      ((hermitianLebesgue M).restrict (posDefHermitianSet M)) := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hU' : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hpre : (unitaryConjHermitian U) ⁻¹' posDefHermitianSet M = posDefHermitianSet M := by
    ext Φ; simp only [Set.mem_preimage, mem_posDefHermitianSet]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
        (Units.isUnit ⟨(U : Matrix (Fin M) (Fin M) ℂ)ᴴ, (U : Matrix (Fin M) (Fin M) ℂ), hU', hU⟩))
      simp only [coe_unitaryConjHermitian_apply, Matrix.conjTranspose_conjTranspose] at h'
      rwa [conj_unitary_cancel _ _ _ hU'] at h'
    · rw [coe_unitaryConjHermitian_apply]; exact h.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_of_isUnit
          (Units.isUnit ⟨(U : Matrix (Fin M) (Fin M) ℂ), (U : Matrix (Fin M) (Fin M) ℂ)ᴴ, hU, hU'⟩))
  simpa [hpre] using (measurePreserving_unitaryConjHermitian U).restrict_preimage
    (measurableSet_posDefHermitianSet M)
end UnitaryInvariance

/-! ### 3. Complex Cholesky decomposition, Jacobian, and change of variables -/
section ComplexCholesky

private lemma sum_fin_prod_split {M : ℕ} (f : Fin M → Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, f i j = (∑ i : Fin M, f i i) +
      (∑ p : StrictLowerIdx M, f p.1.1 p.1.2) + ∑ p : StrictLowerIdx M, f p.1.2 p.1.1 := by
  have hs (g : Fin M → Fin M → ℝ) : ∑ q : Fin M × Fin M, (if q.2 < q.1 then g q.1 q.2 else 0) =
      ∑ p : StrictLowerIdx M, g p.1.1 p.1.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin M × Fin M ↦ q.2 < q.1)
      (fun _ ↦ by simp) fun q ↦ g q.1 q.2, Finset.sum_filter]
  have hq (q : Fin M × Fin M) : f q.1 q.2 = (if q.1 = q.2 then f q.1 q.1 else 0) +
      (if q.2 < q.1 then f q.1 q.2 else 0) + (if q.1 < q.2 then f q.1 q.2 else 0) := by
    rcases lt_trichotomy q.1 q.2 with h | heq | h
    · simp [h.ne, h.not_gt, h]
    · rw [heq]; simp
    · simp [h.ne', h.not_gt, h]
  rw [← Fintype.sum_prod_type (f := fun q : Fin M × Fin M ↦ f q.1 q.2),
    Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_add_distrib, Finset.sum_add_distrib, hs f,
    show ∑ q : Fin M × Fin M, (if q.1 = q.2 then f q.1 q.1 else 0) = ∑ i, f i i from by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    Fintype.sum_equiv (Equiv.prodComm _ _) _ (fun q ↦ if q.2 < q.1 then f q.2 q.1 else 0)
      fun ⟨_, _⟩ ↦ rfl, hs (fun i j ↦ f j i)]

/-- Coordinate space `(Fin M → ℝ) × (StrictLowerIdx M → ℂ)` for lower-triangular matrices. -/
abbrev HermTriCoord (M : ℕ) := (Fin M → ℝ) × (StrictLowerIdx M → ℂ)
/-- The open region of `HermTriCoord M` with positive real diagonal entries. -/
def posDiagTriRegion (M : ℕ) : Set (HermTriCoord M) := {x | ∀ i : Fin M, 0 < x.1 i}
theorem posDiagTriRegion_def (M : ℕ) :
    posDiagTriRegion M = {x : HermTriCoord M | ∀ i : Fin M, 0 < x.1 i} := by rfl
@[simp] theorem mem_posDiagTriRegion {M : ℕ} {x : HermTriCoord M} :
    x ∈ posDiagTriRegion M ↔ ∀ i : Fin M, 0 < x.1 i := by rw [posDiagTriRegion_def]; rfl
theorem isOpen_posDiagTriRegion (M : ℕ) : IsOpen (posDiagTriRegion M) := by
  rw [show posDiagTriRegion M = ⋂ i : Fin M, (fun x : HermTriCoord M ↦ x.1 i) ⁻¹' Set.Ioi 0
    from by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage ((continuous_apply i).comp continuous_fst)
theorem measurableSet_posDiagTriRegion (M : ℕ) : MeasurableSet (posDiagTriRegion M) :=
  (isOpen_posDiagTriRegion M).measurableSet

/-- Real-linear map building the lower-triangular complex matrix from `HermTriCoord M`. -/
def hermTriMatrix (M : ℕ) : HermTriCoord M →ₗ[ℝ] Matrix (Fin M) (Fin M) ℂ where
  toFun x := Matrix.of fun i j ↦
    if i = j then (x.1 i : ℂ) else if h : j < i then x.2 ⟨(i, j), h⟩ else 0
  map_add' _ _ := by ext i j; by_cases hij : i = j <;>
    [simp [hij]; by_cases hji : j < i <;> simp [hij, hji]]
  map_smul' _ _ := by ext i j; by_cases hij : i = j <;>
    [simp [hij, Complex.real_smul]; by_cases hji : j < i <;> simp [hij, hji, Complex.real_smul]]
theorem hermTriMatrix_apply {M : ℕ} (x : HermTriCoord M) (i j : Fin M) : hermTriMatrix M x i j =
    if i = j then (x.1 i : ℂ) else if h : j < i then x.2 ⟨(i, j), h⟩ else 0 := by rfl
@[simp] theorem hermTriMatrix_apply_diag {M : ℕ} (x : HermTriCoord M) (i : Fin M) :
    hermTriMatrix M x i i = (x.1 i : ℂ) := by simp [hermTriMatrix_apply]
@[simp] theorem hermTriMatrix_apply_of_gt {M : ℕ} (x : HermTriCoord M) {i j : Fin M}
    (h : j < i) : hermTriMatrix M x i j = x.2 ⟨(i, j), h⟩ := by simp [hermTriMatrix_apply, h.ne', h]
@[simp] theorem hermTriMatrix_apply_of_lt {M : ℕ} (x : HermTriCoord M) {i j : Fin M}
    (h : i < j) : hermTriMatrix M x i j = 0 := by simp [hermTriMatrix_apply, h.ne, h.not_gt]
theorem isLowerTriangular_hermTriMatrix {M : ℕ} (x : HermTriCoord M) :
    (hermTriMatrix M x).IsLowerTriangular :=
  fun _ _ h ↦ hermTriMatrix_apply_of_lt x (OrderDual.toDual_lt_toDual.mp h)
@[simp] theorem det_hermTriMatrix {M : ℕ} (x : HermTriCoord M) :
    (hermTriMatrix M x).det = ∏ i : Fin M, (x.1 i : ℂ) := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_hermTriMatrix x)]
  exact Finset.prod_congr rfl fun i _ ↦ hermTriMatrix_apply_diag x i
theorem hermTriMatrix_entries {M : ℕ} {L : Matrix (Fin M) (Fin M) ℂ}
    (hL : L.IsLowerTriangular) (him : ∀ i, (L i i).im = 0) :
    hermTriMatrix M (fun i ↦ (L i i).re, fun p ↦ L p.1.1 p.1.2) = L := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hermTriMatrix_apply_of_lt _ hij, hL (OrderDual.toDual_lt_toDual.mpr hij)]
  · rw [hermTriMatrix_apply_diag]; exact Complex.ext rfl (him i).symm
  · rw [hermTriMatrix_apply_of_gt _ hji]

/-- The Hermitian Gram matrix `L * Lᴴ` associated to `x : HermTriCoord M`. -/
def hermTriGram (M : ℕ) (x : HermTriCoord M) : HermitianMat M :=
  ⟨hermTriMatrix M x * (hermTriMatrix M x)ᴴ,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_mul_conjTranspose_self _)⟩
@[simp] theorem coe_hermTriGram {M : ℕ} (x : HermTriCoord M) :
    (hermTriGram M x : Matrix (Fin M) (Fin M) ℂ) =
      hermTriMatrix M x * (hermTriMatrix M x)ᴴ := by rfl
@[fun_prop] theorem continuous_hermTriGram (M : ℕ) : Continuous (hermTriGram M) :=
  let hc : Continuous (hermTriMatrix M) := (hermTriMatrix M).continuous_of_finiteDimensional
  Continuous.subtype_mk (hc.matrix_mul hc.matrix_conjTranspose) _
@[fun_prop] theorem measurable_hermTriGram (M : ℕ) : Measurable (hermTriGram M) :=
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  (continuous_hermTriGram M).measurable
theorem re_det_hermTriGram {M : ℕ} (x : HermTriCoord M) :
    (hermTriGram M x).1.det.re = ∏ i : Fin M, x.1 i ^ 2 := by
  rw [coe_hermTriGram, Matrix.det_mul, Matrix.det_conjTranspose, det_hermTriMatrix,
    ← Complex.ofReal_prod, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (sq (x.1 i)).symm
theorem trace_diagonal_mul_hermTriGram {M : ℕ} (d : Fin M → ℝ) (x : HermTriCoord M) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (hermTriGram M x).1).trace.re =
      (∑ i : Fin M, d i * x.1 i ^ 2) + ∑ p : StrictLowerIdx M, d p.1.1 * ‖x.2 p‖ ^ 2 := by
  let L := hermTriMatrix M x
  have htr : (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (L * Lᴴ)).trace.re =
      ∑ i : Fin M, ∑ j : Fin M, d i * ‖L i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Complex.re_ofReal_mul,
      Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [coe_hermTriGram]; change (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (L * Lᴴ)).trace.re = _
  rw [htr, sum_fin_prod_split (fun i j ↦ d i * ‖L i j‖ ^ 2)]
  simp [L, Complex.norm_real, Real.norm_eq_abs, sq_abs, fun p : StrictLowerIdx M ↦ p.2]
theorem trace_hermTriGram {M : ℕ} (x : HermTriCoord M) : (hermTriGram M x).1.trace.re =
    (∑ i : Fin M, x.1 i ^ 2) + ∑ p : StrictLowerIdx M, ‖x.2 p‖ ^ 2 := by
  simpa [Matrix.diagonal_one] using trace_diagonal_mul_hermTriGram 1 x
theorem posDef_hermTriGram {M : ℕ} {x : HermTriCoord M} (hx : x ∈ posDiagTriRegion M) :
    (hermTriGram M x).1.PosDef := by
  rw [coe_hermTriGram]; refine Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr ?_))
  rw [det_hermTriMatrix, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i).ne'

private lemma isLowerTriangular_eq_one_of_mul_conjTranspose_eq_one {M : ℕ}
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.IsLowerTriangular)
    (hQdiag : ∀ i, 0 ≤ (Q i i).re ∧ (Q i i).im = 0) (hQorth : Q * Qᴴ = 1) : Q = 1 := by
  let _ : Invertible Q := invertibleOfRightInverse Q Qᴴ hQorth
  have hQhtri : Qᴴ.IsLowerTriangular :=
    Matrix.inv_eq_right_inv hQorth ▸ Matrix.blockTriangular_inv_of_blockTriangular hQ
  ext i j; rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hQ (OrderDual.toDual_lt_toDual.mpr hij), Matrix.one_apply_ne hij.ne]
  · have h0 : (Q * Qᴴ) i i = 1 := by rw [hQorth, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)] at h0
    · have hre := congrArg Complex.re h0
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_apply, (hQdiag i).2, mul_zero, add_zero, Complex.one_re, ← sq] at hre
      rw [Matrix.one_apply_eq]
      exact Complex.ext (by rw [Complex.one_re]; nlinarith [(hQdiag i).1]) (hQdiag i).2
    · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [show Qᴴ k i = 0 from hQhtri (OrderDual.toDual_lt_toDual.mpr hlt), mul_zero]
      · rw [show Q i k = 0 from hQ (OrderDual.toDual_lt_toDual.mpr hgt), zero_mul]
  · have h0 : Qᴴ j i = 0 := hQhtri (OrderDual.toDual_lt_toDual.mpr hij)
    rw [Matrix.conjTranspose_apply] at h0
    rw [Matrix.one_apply_ne hij.ne', ← star_star (Q i j), h0, star_zero]

private lemma isLowerTriangular_cholesky_unique {M : ℕ} {L₁ L₂ : Matrix (Fin M) (Fin M) ℂ}
    (h₁ : L₁.IsLowerTriangular) (h₂ : L₂.IsLowerTriangular)
    (hpos₁ : ∀ i, 0 < (L₁ i i).re ∧ (L₁ i i).im = 0)
    (hpos₂ : ∀ i, 0 < (L₂ i i).re ∧ (L₂ i i).im = 0) (hgram : L₁ * L₁ᴴ = L₂ * L₂ᴴ) : L₁ = L₂ := by
  have hdet₁ : IsUnit L₁.det := by
    rw [Matrix.det_of_isLowerTriangular L₁ h₁, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ h0 ↦ (hpos₁ i).1.ne' (by simp [h0])
  let _ : Invertible L₁ := Matrix.invertibleOfIsUnitDet L₁ hdet₁
  have hL₁inv : L₁⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular h₁
  let Q := L₁⁻¹ * L₂
  have hQdiag (i : Fin M) : 0 ≤ (Q i i).re ∧ (Q i i).im = 0 := by
    have hinv1 := congrFun (congrFun (Matrix.nonsing_inv_mul L₁ hdet₁) i) i
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hL₁inv h₁ i, Matrix.one_apply_eq,
      show L₁ i i = ((L₁ i i).re : ℂ) from Complex.ext rfl (hpos₁ i).2] at hinv1
    have hQii : Q i i = (((L₁ i i).re⁻¹ * (L₂ i i).re : ℝ) : ℂ) := by
      change (L₁⁻¹ * L₂) i i = _; rw [Matrix.mul_apply_diag_of_isLowerTriangular hL₁inv h₂ i,
        eq_inv_of_mul_eq_one_left hinv1]; simp [Complex.ext_iff, (hpos₂ i).2]
    rw [hQii, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (inv_nonneg.mpr (hpos₁ i).1.le) (hpos₂ i).1.le, rfl⟩
  have hQorth : Q * Qᴴ = 1 := by
    have hLinvh : L₁ᴴ * (L₁⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul L₁ hdet₁, Matrix.conjTranspose_one]
    calc (L₁⁻¹ * L₂) * (L₁⁻¹ * L₂)ᴴ = L₁⁻¹ * (L₂ * L₂ᴴ) * (L₁⁻¹)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (L₁⁻¹ * L₁) * (L₁ᴴ * (L₁⁻¹)ᴴ) := by rw [← hgram]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul L₁ hdet₁, hLinvh, Matrix.one_mul]
  have hQ1 := isLowerTriangular_eq_one_of_mul_conjTranspose_eq_one (hL₁inv.mul h₂) hQdiag hQorth
  calc L₁ = L₁ * Q := by rw [show Q = 1 from hQ1, Matrix.mul_one]
    _ = L₂ := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L₁ hdet₁, Matrix.one_mul]

private def choleskyMatrixOfPosDef {M : ℕ} {Φ : Matrix (Fin M) (Fin M) ℂ} (hΦ : Φ.PosDef) :
    Matrix (Fin M) (Fin M) ℂ :=
  LDL.lower hΦ * Matrix.diagonal fun i ↦ (Real.sqrt (LDL.diagEntries hΦ i).re : ℂ)
private lemma choleskyMatrixOfPosDef_spec {M : ℕ} {Φ : Matrix (Fin M) (Fin M) ℂ} (hΦ : Φ.PosDef) :
    (choleskyMatrixOfPosDef hΦ).IsLowerTriangular ∧ (∀ i, choleskyMatrixOfPosDef hΦ i i =
      (Real.sqrt (LDL.diagEntries hΦ i).re : ℂ) ∧ 0 < (LDL.diagEntries hΦ i).re) ∧
      choleskyMatrixOfPosDef hΦ * (choleskyMatrixOfPosDef hΦ)ᴴ = Φ := by
  refine ⟨(LDL.isLowerTriangular_lower hΦ).mul (Matrix.blockTriangular_diagonal _), fun i ↦ ⟨?_,
    (Complex.pos_iff.mp (LDL.diagEntries_pos hΦ i)).1⟩, ?_⟩
  · rw [choleskyMatrixOfPosDef, Matrix.mul_apply_diag_of_isLowerTriangular
      (LDL.isLowerTriangular_lower hΦ) (Matrix.blockTriangular_diagonal _), LDL.lower_apply_diag]
    simp
  · let Dsqrt : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal fun i ↦ (Real.sqrt (LDL.diagEntries hΦ i).re : ℂ)
    have hDD : Dsqrt * Dsqrtᴴ = LDL.diag hΦ := by
      ext i j; by_cases hij : i = j
      · subst hij; have hpos := Complex.pos_iff.mp (LDL.diagEntries_pos hΦ i)
        simp only [Dsqrt, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.1.le, LDL.diag]
        exact Complex.ext rfl (by simp [hpos.2])
      · simp [Dsqrt, LDL.diag, hij]
    change (LDL.lower hΦ * Dsqrt) * (LDL.lower hΦ * Dsqrt)ᴴ = Φ
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (LDL.lower hΦ), hDD]
    exact LDL.lower_conj_diag hΦ

/-- Complex Cholesky factor of a Hermitian matrix in `HermTriCoord M`. -/
def choleskyLower (M : ℕ) (Φ : HermitianMat M) : HermTriCoord M :=
  let _ := Classical.propDecidable Φ.1.PosDef
  if hΦ : Φ.1.PosDef then
    let L := choleskyMatrixOfPosDef hΦ; (fun i ↦ (L i i).re, fun p ↦ L p.1.1 p.1.2)
  else 0
theorem choleskyLower_mem_posDiagTriRegion {M : ℕ} {Φ : HermitianMat M} (hΦ : Φ.1.PosDef) :
    choleskyLower M Φ ∈ posDiagTriRegion M := by
  unfold choleskyLower; rw [dite_eq_left hΦ, mem_posDiagTriRegion]
  intro i; obtain ⟨hd, hr⟩ := (choleskyMatrixOfPosDef_spec hΦ).2.1 i; dsimp only
  rw [hd, Complex.ofReal_re]; exact Real.sqrt_pos.mpr hr
@[simp] theorem hermTriGram_choleskyLower {M : ℕ} {Φ : HermitianMat M} (hΦ : Φ.1.PosDef) :
    hermTriGram M (choleskyLower M Φ) = Φ := by
  refine Subtype.ext ?_; unfold choleskyLower; rw [dite_eq_left hΦ, coe_hermTriGram]; dsimp only
  have hs := choleskyMatrixOfPosDef_spec hΦ
  rw [hermTriMatrix_entries hs.1 (fun i ↦ by rw [(hs.2.1 i).1, Complex.ofReal_im])]; exact hs.2.2
@[simp] theorem choleskyLower_hermTriGram {M : ℕ} {x : HermTriCoord M}
    (hx : x ∈ posDiagTriRegion M) : choleskyLower M (hermTriGram M x) = x := by
  have hΦ : (hermTriGram M x).1.PosDef := posDef_hermTriGram hx
  unfold choleskyLower; rw [dite_eq_left hΦ]; have hs := choleskyMatrixOfPosDef_spec hΦ
  have hL : choleskyMatrixOfPosDef hΦ = hermTriMatrix M x := isLowerTriangular_cholesky_unique
    hs.1 (isLowerTriangular_hermTriMatrix x)
    (fun i ↦ by obtain ⟨hd, hp⟩ := hs.2.1 i; rw [hd, Complex.ofReal_re, Complex.ofReal_im]
                exact ⟨Real.sqrt_pos.mpr hp, rfl⟩)
    (fun i ↦ by rw [hermTriMatrix_apply_diag, Complex.ofReal_re, Complex.ofReal_im]
                exact ⟨hx i, rfl⟩) (hs.2.2.trans (coe_hermTriGram x))
  dsimp only; rw [hL]; ext i <;> simp [i.2]
theorem hermTriGram_image_posDiagTriRegion (M : ℕ) :
    hermTriGram M '' posDiagTriRegion M = posDefHermitianSet M := by
  ext Φ; simp only [Set.mem_image, mem_posDefHermitianSet]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ posDef_hermTriGram hx, fun hΦ ↦
    ⟨choleskyLower M Φ, choleskyLower_mem_posDiagTriRegion hΦ, hermTriGram_choleskyLower hΦ⟩⟩
theorem injOn_hermTriGram (M : ℕ) : Set.InjOn (hermTriGram M) (posDiagTriRegion M) :=
  fun _ hx _ hy h ↦ by rw [← choleskyLower_hermTriGram hx, h, choleskyLower_hermTriGram hy]

/-- Bijection between `posDiagTriRegion M` and `posDefHermitianSet M`. -/
def posDefHermitianConeEquiv (M : ℕ) : posDiagTriRegion M ≃ posDefHermitianSet M where
  toFun x := ⟨hermTriGram M x.1, posDef_hermTriGram x.2⟩
  invFun Φ := ⟨choleskyLower M Φ.1, choleskyLower_mem_posDiagTriRegion Φ.2⟩
  left_inv x := Subtype.ext (choleskyLower_hermTriGram x.2)
  right_inv Φ := Subtype.ext (hermTriGram_choleskyLower Φ.2)
@[simp] theorem posDefHermitianConeEquiv_apply (M : ℕ) (x : posDiagTriRegion M) :
    (posDefHermitianConeEquiv M x : HermitianMat M) = hermTriGram M x.1 := by rfl
@[simp] theorem posDefHermitianConeEquiv_symm_apply (M : ℕ) (Φ : posDefHermitianSet M) :
    ((posDefHermitianConeEquiv M).symm Φ : HermTriCoord M) = choleskyLower M Φ.1 := by rfl

/-- Coordinate form of `x ↦ hermTriGram M x` as a map `HermTriCoord M → HermCoord M`. -/
def hermTriCoords (M : ℕ) (x : HermTriCoord M) : HermCoord M :=
  hermitianCoordsEquiv M (hermTriGram M x)
theorem injOn_hermTriCoords (M : ℕ) : Set.InjOn (hermTriCoords M) (posDiagTriRegion M) :=
  fun _ hx _ hy h ↦ injOn_hermTriGram M hx hy ((hermitianCoordsEquiv M).injective h)

private def hermTriGramDeriv (M : ℕ) (x : HermTriCoord M) :
    HermTriCoord M →ₗ[ℝ] HermitianMat M where
  toFun h := ⟨hermTriMatrix M x * (hermTriMatrix M h)ᴴ + hermTriMatrix M h * (hermTriMatrix M x)ᴴ,
    Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      change (_ + _)ᴴ = _; simp [Matrix.conjTranspose_add, add_comm]⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Submodule.coe_add, map_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c h := Subtype.ext <| by
    have hc : (c • hermTriMatrix M h)ᴴ = c • (hermTriMatrix M h)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    simp only [Submodule.coe_smul, RingHom.id_apply, map_smul, hc, Matrix.mul_smul,
      Matrix.smul_mul, smul_add]

/-- The Fréchet derivative of `hermTriCoords M` at `x`. -/
def fderivHermTriCoords (M : ℕ) (x : HermTriCoord M) : HermTriCoord M →L[ℝ] HermCoord M :=
  (hermitianCoordsEquiv M).toContinuousLinearMap.comp (hermTriGramDeriv M x).toContinuousLinearMap

private def hermTriEntryCLM {M : ℕ} (a b : Fin M) : HermTriCoord M →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun h ↦ hermTriMatrix M h a b,
       map_add' := fun _ _ ↦ by rw [map_add, Matrix.add_apply],
       map_smul' := fun (_ : ℝ) _ ↦ by rw [map_smul, Matrix.smul_apply]; rfl } :
      HermTriCoord M →ₗ[ℝ] ℂ)

theorem hasFDerivAt_hermTriCoords {M : ℕ} (x : HermTriCoord M) :
    HasFDerivAt (hermTriCoords M) (fderivHermTriCoords M x) x := by
  let dEntry (i j : Fin M) : HermTriCoord M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ({ toFun := fun h ↦ (hermTriGramDeriv M x h).1 i j,
       map_add' := fun _ _ ↦ by simp [map_add, Matrix.add_apply],
       map_smul' := fun (_ : ℝ) _ ↦ by simp [map_smul, Matrix.smul_apply] } :
      HermTriCoord M →ₗ[ℝ] ℂ)
  have hc (i j : Fin M) :
      HasFDerivAt (fun y : HermTriCoord M ↦ (hermTriGram M y).1 i j) (dEntry i j) x := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (k : Fin M) _ ↦
      (hermTriEntryCLM i k).hasFDerivAt.fun_mul
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hermTriEntryCLM j k).hasFDerivAt)
    refine (hsum.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp [coe_hermTriGram, Matrix.mul_apply, hermTriEntryCLM])).congr_fderiv
      (DFunLike.ext _ _ fun h ↦ ?_)
    simp only [dEntry, hermTriEntryCLM, hermTriGramDeriv, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Complex.star_def]; ring
  have h1 : HasFDerivAt (fun y : HermTriCoord M ↦ fun i ↦ ((hermTriGram M y).1 i i).re)
      (ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (dEntry i i)) x :=
    hasFDerivAt_pi'.mpr fun i ↦ Complex.reCLM.hasFDerivAt.comp x (hc i i)
  have h2 : HasFDerivAt (fun y : HermTriCoord M ↦ fun p : StrictLowerIdx M ↦
      (hermTriGram M y).1 p.1.1 p.1.2)
      (ContinuousLinearMap.pi fun p : StrictLowerIdx M ↦ dEntry p.1.1 p.1.2) x :=
    hasFDerivAt_pi'.mpr fun p : StrictLowerIdx M ↦ hc p.1.1 p.1.2
  exact (h1.prodMk h2).congr_fderiv (DFunLike.ext _ _ fun h ↦ by
    ext <;> simp [fderivHermTriCoords, dEntry, hermTriGramDeriv])
@[fun_prop] theorem differentiable_hermTriCoords (M : ℕ) : Differentiable ℝ (hermTriCoords M) :=
  fun x ↦ (hasFDerivAt_hermTriCoords x).differentiableAt
@[simp] theorem fderiv_hermTriCoords {M : ℕ} (x : HermTriCoord M) :
    fderiv ℝ (hermTriCoords M) x = fderivHermTriCoords M x := (hasFDerivAt_hermTriCoords x).fderiv

private def hermRowIdx {M : ℕ} : HermRealIdx M → Fin M
  | Sum.inl i => i | Sum.inr (Sum.inl p) => p.1.1 | Sum.inr (Sum.inr p) => p.1.1
private def hermColIdx {M : ℕ} : HermRealIdx M → Fin M
  | Sum.inl i => i | Sum.inr (Sum.inl p) => p.1.2 | Sum.inr (Sum.inr p) => p.1.2
private def hermKind {M : ℕ} : HermRealIdx M → Fin 3
  | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2
private def hermKey {M : ℕ} (r : HermRealIdx M) : Fin M ×ₗ Fin M ×ₗ Fin 3 :=
  toLex (hermColIdx r, toLex (hermRowIdx r, hermKind r))
private def hermUnitVal {M : ℕ} : HermRealIdx M → ℂ
  | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => Complex.I
private lemma hermKey_injective {M : ℕ} : Function.Injective (@hermKey M) := by
  rintro (i | (⟨⟨i₁, j₁⟩, _⟩ | ⟨⟨i₁, j₁⟩, _⟩)) (k | (⟨⟨i₂, j₂⟩, _⟩ | ⟨⟨i₂, j₂⟩, _⟩)) h <;>
    simp only [hermKey, hermColIdx, hermRowIdx, hermKind, toLex_inj, Prod.mk.injEq] at h
  all_goals try exact absurd h.2.2 (by decide)
  · exact congrArg Sum.inl h.1
  · exact congrArg (fun q ↦ Sum.inr (Sum.inl q)) (Subtype.ext (Prod.ext h.2.1 h.1))
  · exact congrArg (fun q ↦ Sum.inr (Sum.inr q)) (Subtype.ext (Prod.ext h.2.1 h.1))
private lemma hermColIdx_le_hermRowIdx {M : ℕ} (r : HermRealIdx M) :
    hermColIdx r ≤ hermRowIdx r := by rcases r with i | (p | p); exacts [le_rfl, p.2.le, p.2.le]

private lemma hermTriMatrix_single_real {M : ℕ} (c : HermRealIdx M) :
    hermTriMatrix M ((hermCoordRealEquiv M).symm (Pi.single c 1)) =
      Matrix.single (hermRowIdx c) (hermColIdx c) (hermUnitVal c) := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hermTriMatrix_apply_of_lt _ hij, Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩; exact hij.not_ge (hermColIdx_le_hermRowIdx c)
  · rw [hermTriMatrix_apply_diag, hermCoordRealEquiv_symm_fst, Matrix.single_apply]
    rcases c with ic | (⟨⟨ic, jc⟩, hc⟩ | ⟨⟨ic, jc⟩, hc⟩)
    · by_cases hi : ic = i <;> [subst hi; skip] <;> simp [hermRowIdx, hermColIdx, hermUnitVal, *]
    all_goals simp [hermRowIdx, hermColIdx,
      show ¬(ic = i ∧ jc = i) from fun h ↦ hc.ne (h.2.trans h.1.symm)]
  · rw [hermTriMatrix_apply_of_gt _ hji, hermCoordRealEquiv_symm_snd, Matrix.single_apply]
    rcases c with ic | (pc | pc)
    · refine Complex.ext ?_ ?_ <;>
        simp [hermRowIdx, hermColIdx, show ¬(ic = i ∧ ic = j) from fun h ↦ hji.ne (h.2 ▸ h.1)]
    all_goals
      by_cases h : pc = ⟨(i, j), hji⟩
      · subst h; refine Complex.ext ?_ ?_ <;> simp [hermRowIdx, hermColIdx, hermUnitVal]
      · refine Complex.ext ?_ ?_ <;> simp [hermRowIdx, hermColIdx, h,
          show ¬(pc.1.1 = i ∧ pc.1.2 = j) from fun h' ↦ h (Subtype.ext (Prod.ext h'.1 h'.2))]

private lemma toMatrix_fderivHermTriReal {M : ℕ} (x : HermTriCoord M) (r c : HermRealIdx M) :
    let J := (hermCoordRealEquiv M).toContinuousLinearMap.comp
      ((fderivHermTriCoords M x).comp (hermCoordRealEquiv M).symm.toContinuousLinearMap)
    let L := hermTriMatrix M x
    let z := (if hermColIdx r = hermRowIdx c then
        L (hermRowIdx r) (hermColIdx c) * star (hermUnitVal c) else 0) +
      (if hermRowIdx r = hermRowIdx c then
        hermUnitVal c * star (L (hermColIdx r) (hermColIdx c)) else 0)
    LinearMap.toMatrix (Pi.basisFun ℝ (HermRealIdx M)) (Pi.basisFun ℝ (HermRealIdx M)) J r c =
      match r with
      | Sum.inl _ => z.re | Sum.inr (Sum.inl _) => z.re | Sum.inr (Sum.inr _) => z.im := by
  intro J L z; rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  let H := (hermCoordRealEquiv M).symm (Pi.single c 1)
  have happly (i j : Fin M) : (hermTriGramDeriv M x H).1 i j =
      (if j = hermRowIdx c then L i (hermColIdx c) * star (hermUnitVal c) else 0) +
      (if i = hermRowIdx c then hermUnitVal c * star (L j (hermColIdx c)) else 0) := by
    change (L * (hermTriMatrix M H)ᴴ + hermTriMatrix M H * Lᴴ) i j = _
    rw [hermTriMatrix_single_real c]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    congr 1 <;> [by_cases h : j = hermRowIdx c; by_cases h : i = hermRowIdx c] <;>
      simp [h, apply_ite star, mul_ite, ite_mul, eq_comm]
  change (hermCoordRealEquiv M (hermitianCoordsEquiv M (hermTriGramDeriv M x H))) r = _
  rcases r with ir | (pr | pr)
  · exact congrArg Complex.re (happly ir ir)
  · exact congrArg Complex.re (happly pr.1.1 pr.1.2)
  · exact congrArg Complex.im (happly pr.1.1 pr.1.2)

private lemma blockTriangular_toMatrix_fderivHermTriReal {M : ℕ} (x : HermTriCoord M) :
    let J := (hermCoordRealEquiv M).toContinuousLinearMap.comp
      ((fderivHermTriCoords M x).comp (hermCoordRealEquiv M).symm.toContinuousLinearMap)
    (LinearMap.toMatrix (Pi.basisFun ℝ (HermRealIdx M))
        (Pi.basisFun ℝ (HermRealIdx M)) J).BlockTriangular (OrderDual.toDual ∘ hermKey) := by
  intro J r c h
  simp only [Function.comp_apply, OrderDual.toDual_lt_toDual, hermKey, Prod.Lex.toLex_lt_toLex] at h
  rw [toMatrix_fderivHermTriReal]
  have hle_c := hermColIdx_le_hermRowIdx c; have hle_r := hermColIdx_le_hermRowIdx r
  rcases h with hcol | ⟨hcol_eq, hrow⟩
  · have h1 : hermColIdx r ≠ hermRowIdx c := (lt_of_lt_of_le hcol hle_c).ne
    have hL0 := hermTriMatrix_apply_of_lt x hcol; rcases r with _ | (_ | _) <;> simp [h1, hL0]
  · rcases hrow with hrow_lt | ⟨hrow_eq, hkind⟩
    · have h1 : hermColIdx r ≠ hermRowIdx c := (lt_of_le_of_lt hle_r hrow_lt).ne
      rcases r with _ | (_ | _) <;> simp [h1, hrow_lt.ne]
    · rcases r with ir | (pr | pr) <;> rcases c with ic | (pc | pc)
      all_goals try (simp [hermKind] at hkind; done)
      · have := pc.2; simp only [hermColIdx, hermRowIdx] at hcol_eq hrow_eq; omega
      · have := pc.2; simp only [hermColIdx, hermRowIdx] at hcol_eq hrow_eq; omega
      · have hrow' : pr.1.1 = pc.1.1 := by simpa [hermRowIdx] using hrow_eq
        have hne' : hermColIdx (Sum.inr (Sum.inl pr)) ≠ pc.1.1 := by
          change pr.1.2 ≠ pc.1.1; rw [← hrow']; exact pr.2.ne
        have hLc : hermTriMatrix M x (hermColIdx (Sum.inr (Sum.inl pr)))
            (hermColIdx (Sum.inr (Sum.inr pc))) = (x.1 pc.1.2 : ℂ) := by
          simp only [hermColIdx] at hcol_eq ⊢; rw [hcol_eq, hermTriMatrix_apply_diag]
        simp [hne', hrow', hermRowIdx, hLc, hermUnitVal]

private lemma toMatrix_fderivHermTriReal_diag {M : ℕ} (x : HermTriCoord M) (r : HermRealIdx M) :
    let J := (hermCoordRealEquiv M).toContinuousLinearMap.comp
      ((fderivHermTriCoords M x).comp (hermCoordRealEquiv M).symm.toContinuousLinearMap)
    LinearMap.toMatrix (Pi.basisFun ℝ (HermRealIdx M)) (Pi.basisFun ℝ (HermRealIdx M)) J r r =
      match r with
      | Sum.inl i => 2 * x.1 i | Sum.inr (Sum.inl p) => x.1 p.1.2
      | Sum.inr (Sum.inr p) => x.1 p.1.2 := by
  intro J; rw [toMatrix_fderivHermTriReal]; rcases r with i | (p | p)
  · simp [hermRowIdx, hermColIdx, hermUnitVal]; ring
  · simp [hermRowIdx, hermColIdx, hermUnitVal, p.2.ne]
  · simp [hermRowIdx, hermColIdx, hermUnitVal, p.2.ne]

theorem det_fderiv_hermTriCoords {M : ℕ} (x : HermTriCoord M) : (fderiv ℝ (hermTriCoords M) x).det =
    2 ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1) := by
  let J := (hermCoordRealEquiv M).toContinuousLinearMap.comp
    ((fderivHermTriCoords M x).comp (hermCoordRealEquiv M).symm.toContinuousLinearMap)
  have hdet_eq : (fderiv ℝ (hermTriCoords M) x).det = J.det := by
    rw [fderiv_hermTriCoords]; exact (LinearMap.det_conj (fderivHermTriCoords M x).toLinearMap
      (hermCoordRealEquiv M).toLinearEquiv).symm
  rw [hdet_eq, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (HermRealIdx M)),
    (blockTriangular_toMatrix_fderivHermTriReal x).det_eq_prod_diag
      (OrderDual.toDual.injective.comp hermKey_injective),
    Finset.prod_congr rfl fun r _ ↦ toMatrix_fderivHermTriReal_diag x r,
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hsub : ∏ p : StrictLowerIdx M, x.1 p.1.2 = ∏ j : Fin M, (x.1 j) ^ (M - 1 - (j : ℕ)) := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun q : Fin M × Fin M ↦ q.2 < q.1)
      (fun _ ↦ by simp) fun q ↦ x.1 q.2, Finset.prod_filter, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hfilt : (Finset.univ.filter fun i : Fin M ↦ j < i) = Finset.Ioi j := by ext i; simp
    dsimp only; rw [← Finset.prod_filter, hfilt, Finset.prod_const, Fin.card_Ioi]
  rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, ← pow_succ']; congr 1; omega

theorem abs_det_fderiv_hermTriCoords {M : ℕ} {x : HermTriCoord M} (hx : x ∈ posDiagTriRegion M) :
    |(fderiv ℝ (hermTriCoords M) x).det| =
      2 ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1) :=
  (det_fderiv_hermTriCoords x).symm ▸ abs_of_pos
    (mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ pow_pos (hx i) _))

/-- Jacobian density `2 ^ M * ∏ i, (x.1 i) ^ (2 * (M - 1 - i) + 1)` on `HermTriCoord M`. -/
def hermCholeskyJacobianDensity (M : ℕ) (x : HermTriCoord M) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1))
theorem hermCholeskyJacobianDensity_def (M : ℕ) (x : HermTriCoord M) :
    hermCholeskyJacobianDensity M x =
      ENNReal.ofReal (2 ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1)) := by rfl
@[fun_prop] theorem measurable_hermCholeskyJacobianDensity (M : ℕ) :
    Measurable (hermCholeskyJacobianDensity M) := ENNReal.measurable_ofReal.comp <|
  measurable_const.mul <| Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).pow_const _
@[simp] theorem toReal_hermCholeskyJacobianDensity {M : ℕ} {x : HermTriCoord M}
    (hx : x ∈ posDiagTriRegion M) : (hermCholeskyJacobianDensity M x).toReal =
      2 ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1) :=
  ENNReal.toReal_ofReal <| mul_nonneg (by positivity) <|
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _

private lemma volume_hermCoord_isAddHaarMeasure (M : ℕ) :
    (volume : Measure (HermCoord M)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

theorem measurable_choleskyLower (M : ℕ) : Measurable (choleskyLower M) := by
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat M
  let : (volume : Measure (HermCoord M)).IsAddHaarMeasure := volume_hermCoord_isAddHaarMeasure M
  intro U hU; rw [show choleskyLower M ⁻¹' U = (posDefHermitianSet M ∩ choleskyLower M ⁻¹' U) ∪
    ((posDefHermitianSet M)ᶜ ∩ choleskyLower M ⁻¹' U) from by
      ext Φ; by_cases h : Φ ∈ posDefHermitianSet M <;> simp [h]]
  refine MeasurableSet.union ?_ ?_
  · have himg : posDefHermitianSet M ∩ choleskyLower M ⁻¹' U =
        (hermitianCoordsEquiv M).symm '' (hermTriCoords M '' (posDiagTriRegion M ∩ U)) := by
      rw [← Set.image_comp, show (hermitianCoordsEquiv M).symm ∘ hermTriCoords M = hermTriGram M
        from funext fun x ↦ by simp [hermTriCoords]]
      ext Φ; exact ⟨fun ⟨hΦ, hUΦ⟩ ↦ ⟨choleskyLower M Φ,
        ⟨choleskyLower_mem_posDiagTriRegion hΦ, hUΦ⟩, hermTriGram_choleskyLower hΦ⟩,
        fun ⟨x, ⟨hx, _⟩, h⟩ ↦ h ▸ ⟨posDef_hermTriGram hx, by simpa [choleskyLower_hermTriGram hx]⟩⟩
    have hcoords := measurable_image_of_fderivWithin ((measurableSet_posDiagTriRegion M).inter hU)
      (fun x _ ↦ (hasFDerivAt_hermTriCoords x).hasFDerivWithinAt)
      ((injOn_hermTriCoords M).mono Set.inter_subset_left)
    rw [himg, ← hermitianCoordsMeasurableEquiv_symm_coe]
    exact (hermitianCoordsMeasurableEquiv M).symm.measurableEmbedding.measurableSet_image' hcoords
  · by_cases h0 : (0 : HermTriCoord M) ∈ U <;>
      [convert (measurableSet_posDefHermitianSet M).compl; convert MeasurableSet.empty] <;>
      · ext Φ; unfold choleskyLower; simp +contextual [h0]

/-- **Complex Hermitian Cholesky change of variables**: `hermitianLebesgue M` restricted to
`posDefHermitianSet M` is the pushforward of `volume` on `posDiagTriRegion M` weighted by
`hermCholeskyJacobianDensity M` under `hermTriGram M`. -/
theorem map_cholesky_hermitianLebesgue (M : ℕ) :
    ((volume.restrict (posDiagTriRegion M)).withDensity
        (hermCholeskyJacobianDensity M)).map (hermTriGram M) =
      (hermitianLebesgue M).restrict (posDefHermitianSet M) := by
  let : (volume : Measure (HermCoord M)).IsAddHaarMeasure := volume_hermCoord_isAddHaarMeasure M
  have hdens : (volume.restrict (posDiagTriRegion M)).withDensity (hermCholeskyJacobianDensity M) =
      (volume.restrict (posDiagTriRegion M)).withDensity
        fun x ↦ ENNReal.ofReal |(fderivHermTriCoords M x).det| := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_posDiagTriRegion M)] with x hx
    rw [hermCholeskyJacobianDensity_def, ← fderiv_hermTriCoords, abs_det_fderiv_hermTriCoords hx]
  have hjac := map_withDensity_abs_det_fderiv_eq_addHaar
    (μ := (volume : Measure (HermCoord M))) (measurableSet_posDiagTriRegion M).nullMeasurableSet
    (f' := fderivHermTriCoords M) (fun x _ ↦ (hasFDerivAt_hermTriCoords x).hasFDerivWithinAt)
    (injOn_hermTriCoords M)
  have hcomp : hermTriGram M = ⇑(hermitianCoordsMeasurableEquiv M).symm ∘ hermTriCoords M :=
    funext fun x ↦ by simp [hermTriCoords]
  have he := (hermitianCoordsMeasurableEquiv M).symm.measurableEmbedding
  have himg : ⇑(hermitianCoordsMeasurableEquiv M).symm ''
      (hermTriCoords M '' posDiagTriRegion M) = posDefHermitianSet M := by
    rw [← Set.image_comp, ← hcomp, hermTriGram_image_posDiagTriRegion]
  rw [hdens, hcomp, ← Measure.map_map he.measurable
      (differentiable_hermTriCoords M).continuous.measurable, hjac]
  conv_lhs =>
    rw [← Set.preimage_image_eq (hermTriCoords M '' posDiagTriRegion M) he.injective]
  rw [← he.restrict_map, himg, hermitianCoordsMeasurableEquiv_symm_coe,
    (measurePreserving_hermitianCoordsEquiv_symm M).map_eq]

theorem setLIntegral_posDef_hermitianLebesgue {M : ℕ} {f : HermitianMat M → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ Φ in posDefHermitianSet M, f Φ ∂hermitianLebesgue M =
      ∫⁻ x in posDiagTriRegion M, hermCholeskyJacobianDensity M x * f (hermTriGram M x) := by
  have hg : Measurable fun x ↦ f (hermTriGram M x) := hf.comp (measurable_hermTriGram M)
  rw [← map_cholesky_hermitianLebesgue M, lintegral_map hf (measurable_hermTriGram M),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_hermCholeskyJacobianDensity M) hg]; rfl

theorem integrableOn_posDef_hermitianLebesgue_iff {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HermitianMat M → E}
    (hf : AEStronglyMeasurable f ((hermitianLebesgue M).restrict (posDefHermitianSet M))) :
    IntegrableOn f (posDefHermitianSet M) (hermitianLebesgue M) ↔ IntegrableOn (fun x ↦
      ((2 : ℝ) ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1)) •
        f (hermTriGram M x)) (posDiagTriRegion M) volume := by
  unfold IntegrableOn; rw [← map_cholesky_hermitianLebesgue M] at hf ⊢
  rw [integrable_map_measure hf (measurable_hermTriGram M).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (measurable_hermCholeskyJacobianDensity M)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_; filter_upwards [ae_restrict_mem (measurableSet_posDiagTriRegion M)]
    with x hx; simp only [Function.comp_apply]; rw [toReal_hermCholeskyJacobianDensity hx]

theorem integral_posDef_hermitianLebesgue {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : HermitianMat M → E}
    (hf : AEStronglyMeasurable f ((hermitianLebesgue M).restrict (posDefHermitianSet M))) :
    ∫ Φ in posDefHermitianSet M, f Φ ∂hermitianLebesgue M = ∫ x in posDiagTriRegion M,
      ((2 : ℝ) ^ M * ∏ i : Fin M, (x.1 i) ^ (2 * (M - 1 - (i : ℕ)) + 1)) •
        f (hermTriGram M x) := by
  rw [← map_cholesky_hermitianLebesgue M] at hf ⊢
  rw [integral_map (measurable_hermTriGram M).aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul (measurable_hermCholeskyJacobianDensity M)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun (measurableSet_posDiagTriRegion M) fun x hx ↦
    by rw [toReal_hermCholeskyJacobianDensity hx]

end ComplexCholesky
end Papers.arxiv_2212_10952
