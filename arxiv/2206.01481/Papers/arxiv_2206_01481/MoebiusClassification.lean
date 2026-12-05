module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Omel'chenko, "Periodic orbits in the
   Ott-Antonsen manifold", arXiv:2206.01481 (v1), https://arxiv.org/abs/2206.01481, DOI:
   https://doi.org/10.1088/1361-6544/aca94c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification and Disc-Contraction of Möbius Transformations

This module formalizes the Möbius-transformation theory used in Section 3 of
Oleh Omel'chenko, *Periodic orbits in the Ott-Antonsen manifold* (`arXiv:2206.01481v1`),
verified under the standard Lean axioms.

## Main declarations

* `moebiusEval`, `gl2MoebiusEval`, `gl2_smul_coe_eq_of_den_ne_zero`, `gl2_inv_smul_coe_eq`:
  explicit Möbius formula and its inverse on `OnePoint ℂ` via the `GL (Fin 2) ℂ` action.
* `IsScalarGL2`, `moebiusTraceSq`, `moebiusTraceSq_conj`, `moebiusTraceSq_inv`:
  scalar matrices and the conjugation- and inversion-invariant trace-squared invariant
  `τ(g) = (tr g)² / det g`.
* `IsParabolicMoebius`, `IsEllipticMoebius`, `IsHyperbolicMoebius`, `IsLoxodromicMoebius`,
  `isParabolicMoebius_iff_isParabolic`, `moebius_four_way_classification`:
  four-way classification of non-scalar Möbius transformations.
* `isParabolicMoebius_unique_fixedPoint`, `exists_two_fixedPoints_of_non_parabolic`,
  `exists_conj_diag_of_non_parabolic`, `isEllipticMoebius_iff_norm_multiplier_eq_one`,
  `isHyperbolicMoebius_iff_multiplier_pos_real`, `isLoxodromicMoebius_iff_multiplier`:
  fixed-point multiplicity and multiplier normal forms.
* `MapsClosedDiscIntoOpenDisc`, `mapsClosedDiscIntoOpenDisc_of_boundary`,
  `hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc`:
  boundary criterion for closed-disc contraction into the open unit disc, and the classification,
  fixed-point separation, and geometric convergence theorem on `𝔻`.

## Source correspondence

* Eq. (12) (`Def:M`) and inverse formula (line 330): `moebiusEval`, `gl2MoebiusEval`,
  `gl2_smul_coe_eq_of_den_ne_zero`, `gl2_inv_smul_coe_eq`.
* Section 3 classification and fixed points (lines 336–375): `IsParabolicMoebius` through
  `isLoxodromicMoebius_iff_multiplier`.
* Proposition 3.3 Möbius contraction step (lines 398–408):
  `mapsClosedDiscIntoOpenDisc_of_boundary`,
  `hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

open Complex Filter Matrix Set Topology
open scoped ComplexConjugate MatrixGroups

/-! ### Explicit Möbius formula and inverse on `OnePoint ℂ` -/

/-- The scalar Möbius evaluation `(a * z + b) / (c * z + d)` on `ℂ`. -/
noncomputable def moebiusEval (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- Unfolding formula for `moebiusEval`. -/
lemma moebiusEval_def (a b c d z : ℂ) :
    moebiusEval a b c d z = (a * z + b) / (c * z + d) :=
  rfl

/-- The affine-chart Möbius evaluation associated with a matrix `g : GL (Fin 2) ℂ`. -/
noncomputable def gl2MoebiusEval (g : GL (Fin 2) ℂ) (z : ℂ) : ℂ :=
  moebiusEval (g 0 0) (g 0 1) (g 1 0) (g 1 1) z

/-- Unfolding formula for `gl2MoebiusEval`. -/
lemma gl2MoebiusEval_def (g : GL (Fin 2) ℂ) (z : ℂ) :
    gl2MoebiusEval g z = (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) :=
  rfl

private lemma gl2_inv_matrix (g : GL (Fin 2) ℂ) :
    ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((g : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ •
        Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]] := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := g.det_ne_zero
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (g : Matrix (Fin 2) (Fin 2) ℂ).det :=
    (Matrix.det_fin_two _).symm
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    ((g : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ • Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]]
  have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hd]; linear_combination hdet
    · ring
    · ring
    · field_simp [hd]; linear_combination hdet
  calc ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * B) := by rw [hmul, Matrix.mul_one]
    _ = (((g⁻¹ * g : GL (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * B := by
        rw [← Matrix.mul_assoc, Matrix.GeneralLinearGroup.coe_mul]
    _ = B := by simp

/-- Away from the pole `g 1 0 * z + g 1 1 = 0`, `g` acts on `z : ℂ` by `gl2MoebiusEval g z`. -/
lemma gl2_smul_coe_eq_of_den_ne_zero {g : GL (Fin 2) ℂ} {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    g • (z : OnePoint ℂ) = (gl2MoebiusEval g z : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, ite_eq_right hz]
  rfl

/-- Away from `-g 1 0 * z + g 0 0 = 0`, `g⁻¹` acts on `z : ℂ` by
`(g 1 1 * z - g 0 1) / (-g 1 0 * z + g 0 0)`. -/
lemma gl2_inv_smul_coe_eq {g : GL (Fin 2) ℂ} {z : ℂ}
    (hz : -g 1 0 * z + g 0 0 ≠ 0) :
    g⁻¹ • (z : OnePoint ℂ) =
      (((g 1 1 * z - g 0 1) / (-g 1 0 * z + g 0 0) : ℂ) : OnePoint ℂ) := by
  have hinv := gl2_inv_matrix g
  have h00 : g⁻¹ 0 0 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * g 1 1 := by
    simpa using congrFun (congrFun hinv 0) 0
  have h01 : g⁻¹ 0 1 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * (-g 0 1) := by
    simpa using congrFun (congrFun hinv 0) 1
  have h10 : g⁻¹ 1 0 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * (-g 1 0) := by
    simpa using congrFun (congrFun hinv 1) 0
  have h11 : g⁻¹ 1 1 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * g 0 0 := by
    simpa using congrFun (congrFun hinv 1) 1
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := g.det_ne_zero
  have hden : g⁻¹ 1 0 * z + g⁻¹ 1 1 ≠ 0 := by
    rw [h10, h11]
    have heq : (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * -g 1 0 * z +
        (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * g 0 0 =
        (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * (-g 1 0 * z + g 0 0) := by ring
    rw [heq]
    exact mul_ne_zero (inv_ne_zero hd) hz
  rw [gl2_smul_coe_eq_of_den_ne_zero hden, gl2MoebiusEval_def, h00, h01, h10, h11]
  congr 1
  field_simp [hd, hz]
  ring

/-! ### Trace-squared invariant and four-way classification -/

/-- Predicate holding when `g : GL (Fin 2) ℂ` is a scalar multiple of the identity matrix. -/
def IsScalarGL2 (g : GL (Fin 2) ℂ) : Prop :=
  g.val ∈ Set.range (Matrix.scalar (Fin 2))

/-- Entrywise characterization of scalar `2 × 2` complex matrices. -/
lemma isScalarGL2_iff (g : GL (Fin 2) ℂ) :
    IsScalarGL2 g ↔ g 0 0 = g 1 1 ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)] at h00 h11 h01 h10
    exact ⟨h00.symm.trans h11, h01.symm, h10.symm⟩
  · rintro ⟨h00, h01, h10⟩
    refine ⟨g 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h00, h01, h10]

/-- Conjugation preserves the scalar-matrix predicate `IsScalarGL2`. -/
lemma isScalarGL2_conj_iff (h g : GL (Fin 2) ℂ) :
    IsScalarGL2 (h * g * h⁻¹) ↔ IsScalarGL2 g := by
  suffices H : ∀ a b : GL (Fin 2) ℂ, IsScalarGL2 b → IsScalarGL2 (a * b * a⁻¹) from
    ⟨fun hconj => by simpa [mul_assoc] using H h⁻¹ (h * g * h⁻¹) hconj, H h g⟩
  rintro a b ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hcomm : (a : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) c =
      Matrix.scalar (Fin 2) c * (a : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, ← hc, hcomm,
    Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul]
  simp

/-- The Möbius trace-squared invariant `(tr g)^2 / det g`, invariant under scalar rescaling,
conjugation, and inversion. -/
noncomputable def moebiusTraceSq (g : GL (Fin 2) ℂ) : ℂ :=
  (g 0 0 + g 1 1) ^ 2 / g.det.val

/-- Unfolding formula for `moebiusTraceSq`. -/
lemma moebiusTraceSq_def (g : GL (Fin 2) ℂ) :
    moebiusTraceSq g = (g 0 0 + g 1 1) ^ 2 / g.det.val :=
  rfl

/-- Conjugation preserves `moebiusTraceSq`. -/
theorem moebiusTraceSq_conj (h g : GL (Fin 2) ℂ) :
    moebiusTraceSq (h * g * h⁻¹) = moebiusTraceSq g := by
  have htr_mat : ((h * g * h⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  have htr : ((h * g * h⁻¹) 0 0 + (h * g * h⁻¹) 1 1) = g 0 0 + g 1 1 := by
    simpa [Matrix.trace_fin_two] using htr_mat
  have hdet : (h * g * h⁻¹).det.val = g.det.val := by
    rw [map_mul, map_mul, map_inv]
    simp
  simp only [moebiusTraceSq, htr, hdet]

/-- Matrix inversion preserves `moebiusTraceSq`. -/
theorem moebiusTraceSq_inv (g : GL (Fin 2) ℂ) :
    moebiusTraceSq g⁻¹ = moebiusTraceSq g := by
  have hinv := gl2_inv_matrix g
  have h00 : g⁻¹ 0 0 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * g 1 1 := by
    simpa using congrFun (congrFun hinv 0) 0
  have h11 : g⁻¹ 1 1 = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ * g 0 0 := by
    simpa using congrFun (congrFun hinv 1) 1
  have hdet : (g⁻¹).det.val = (g : Matrix (Fin 2) (Fin 2) ℂ).det⁻¹ := by simp
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := g.det_ne_zero
  rw [moebiusTraceSq, moebiusTraceSq, h00, h11, hdet, Matrix.GeneralLinearGroup.val_det_apply]
  field_simp [hd]
  ring

/-- A Möbius transformation is parabolic when it is non-scalar and `moebiusTraceSq g = 4`. -/
def IsParabolicMoebius (g : GL (Fin 2) ℂ) : Prop :=
  ¬ IsScalarGL2 g ∧ moebiusTraceSq g = 4

/-- A Möbius transformation is elliptic when it is non-scalar and `moebiusTraceSq g ∈ [0, 4)`. -/
def IsEllipticMoebius (g : GL (Fin 2) ℂ) : Prop :=
  ¬ IsScalarGL2 g ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 4 ∧ moebiusTraceSq g = (r : ℂ)

/-- A Möbius transformation is hyperbolic when it is non-scalar and `moebiusTraceSq g ∈ (4, ∞)`. -/
def IsHyperbolicMoebius (g : GL (Fin 2) ℂ) : Prop :=
  ¬ IsScalarGL2 g ∧ ∃ r : ℝ, 4 < r ∧ moebiusTraceSq g = (r : ℂ)

/-- A Möbius transformation is loxodromic when it is non-scalar and
`moebiusTraceSq g ∉ [0, ∞)`. -/
def IsLoxodromicMoebius (g : GL (Fin 2) ℂ) : Prop :=
  ¬ IsScalarGL2 g ∧ ¬ ∃ r : ℝ, 0 ≤ r ∧ moebiusTraceSq g = (r : ℂ)

/-- Equivalence between `IsParabolicMoebius g` and Mathlib's `g.IsParabolic`. -/
theorem isParabolicMoebius_iff_isParabolic {g : GL (Fin 2) ℂ} :
    IsParabolicMoebius g ↔ g.IsParabolic := by
  rw [IsParabolicMoebius, Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic,
    IsScalarGL2, moebiusTraceSq, Matrix.discr_fin_two, Matrix.trace_fin_two,
    Matrix.GeneralLinearGroup.val_det_apply]
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := g.det_ne_zero
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · rw [div_eq_iff hd] at h2
    exact sub_eq_zero.mpr h2
  · rw [div_eq_iff hd]
    exact sub_eq_zero.mp h2

/-- Every non-scalar Möbius transformation falls into exactly one of the four classes:
parabolic, elliptic, hyperbolic, or loxodromic. -/
theorem moebius_four_way_classification {g : GL (Fin 2) ℂ} (hg : ¬ IsScalarGL2 g) :
    (IsParabolicMoebius g ∨ IsEllipticMoebius g ∨ IsHyperbolicMoebius g ∨
      IsLoxodromicMoebius g) ∧
    ¬ (IsParabolicMoebius g ∧ IsEllipticMoebius g) ∧
    ¬ (IsParabolicMoebius g ∧ IsHyperbolicMoebius g) ∧
    ¬ (IsParabolicMoebius g ∧ IsLoxodromicMoebius g) ∧
    ¬ (IsEllipticMoebius g ∧ IsHyperbolicMoebius g) ∧
    ¬ (IsEllipticMoebius g ∧ IsLoxodromicMoebius g) ∧
    ¬ (IsHyperbolicMoebius g ∧ IsLoxodromicMoebius g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hreal : ∃ r : ℝ, 0 ≤ r ∧ moebiusTraceSq g = (r : ℂ)
    · rcases hreal with ⟨r, hr0, hreq⟩
      rcases lt_trichotomy r 4 with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hg, r, hr0, hlt, hreq⟩)
      · exact Or.inl ⟨hg, by simpa using hreq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hg, r, hgt, hreq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hg, hreal⟩))
  · rintro ⟨⟨_, h4⟩, ⟨_, r, _, hr4, hreq⟩⟩
    have hr : r = 4 := Complex.ofReal_inj.mp (by rw [← hreq, h4]; norm_num)
    linarith
  · rintro ⟨⟨_, h4⟩, ⟨_, r, hr4, hreq⟩⟩
    have hr : r = 4 := Complex.ofReal_inj.mp (by rw [← hreq, h4]; norm_num)
    linarith
  · rintro ⟨⟨_, h4⟩, ⟨_, hno⟩⟩
    exact hno ⟨4, by norm_num, by simpa using h4⟩
  · rintro ⟨⟨_, r₁, _, hr1, he1⟩, ⟨_, r₂, hr2, he2⟩⟩
    have hr := Complex.ofReal_inj.mp (he1.symm.trans he2)
    linarith
  · rintro ⟨⟨_, r, hr0, _, hreq⟩, ⟨_, hno⟩⟩
    exact hno ⟨r, hr0, hreq⟩
  · rintro ⟨⟨_, r, hr4, hreq⟩, ⟨_, hno⟩⟩
    exact hno ⟨r, by linarith, hreq⟩

/-- Conjugation preserves parabolicity of Möbius transformations. -/
@[simp]
lemma isParabolicMoebius_conj_iff (h g : GL (Fin 2) ℂ) :
    IsParabolicMoebius (h * g * h⁻¹) ↔ IsParabolicMoebius g := by
  simp [IsParabolicMoebius, isScalarGL2_conj_iff, moebiusTraceSq_conj]

/-- Conjugation preserves ellipticity of Möbius transformations. -/
@[simp]
lemma isEllipticMoebius_conj_iff (h g : GL (Fin 2) ℂ) :
    IsEllipticMoebius (h * g * h⁻¹) ↔ IsEllipticMoebius g := by
  simp [IsEllipticMoebius, isScalarGL2_conj_iff, moebiusTraceSq_conj]

/-- Conjugation preserves hyperbolicity of Möbius transformations. -/
@[simp]
lemma isHyperbolicMoebius_conj_iff (h g : GL (Fin 2) ℂ) :
    IsHyperbolicMoebius (h * g * h⁻¹) ↔ IsHyperbolicMoebius g := by
  simp [IsHyperbolicMoebius, isScalarGL2_conj_iff, moebiusTraceSq_conj]

/-- Conjugation preserves loxodromicity of Möbius transformations. -/
@[simp]
lemma isLoxodromicMoebius_conj_iff (h g : GL (Fin 2) ℂ) :
    IsLoxodromicMoebius (h * g * h⁻¹) ↔ IsLoxodromicMoebius g := by
  simp [IsLoxodromicMoebius, isScalarGL2_conj_iff, moebiusTraceSq_conj]

/-! ### Fixed-point multiplicity and multiplier normal forms -/

/-- A point `p : OnePoint ℂ` is fixed by a parabolic transformation `g` if and only if
`p = g.parabolicFixedPoint`. -/
lemma isParabolicMoebius_smul_eq_self_iff {g : GL (Fin 2) ℂ} (hg : IsParabolicMoebius g)
    {p : OnePoint ℂ} : g • p = p ↔ p = g.parabolicFixedPoint :=
  (isParabolicMoebius_iff_isParabolic.mp hg).smul_eq_self_iff

/-- A parabolic Möbius transformation has a unique fixed point in `OnePoint ℂ`. -/
theorem isParabolicMoebius_unique_fixedPoint {g : GL (Fin 2) ℂ} (hg : IsParabolicMoebius g) :
    ∃! p : OnePoint ℂ, g • p = p :=
  ⟨g.parabolicFixedPoint, (isParabolicMoebius_smul_eq_self_iff hg).mpr rfl,
    fun _ hp => (isParabolicMoebius_smul_eq_self_iff hg).mp hp⟩

private lemma complex_quadratic_factor (p q z : ℂ) :
    let s := Complex.sqrt (p ^ 2 - 4 * q)
    let r₁ := (-p + s) / 2
    let r₂ := (-p - s) / 2
    z ^ 2 + p * z + q = (z - r₁) * (z - r₂) := by
  intro s r₁ r₂
  have hs : s ^ 2 = p ^ 2 - 4 * q := by simp [s, Complex.sqrt]
  dsimp only [r₁, r₂]
  linear_combination (1 / 4 : ℂ) * hs

/-- Every non-scalar, non-parabolic Möbius transformation has exactly two distinct fixed points
in `OnePoint ℂ`. -/
theorem exists_two_fixedPoints_of_non_parabolic {g : GL (Fin 2) ℂ}
    (hns : ¬ IsScalarGL2 g) (hnp : ¬ IsParabolicMoebius g) :
    ∃ p₁ p₂ : OnePoint ℂ, p₁ ≠ p₂ ∧ g • p₁ = p₁ ∧ g • p₂ = p₂ ∧
      ∀ p : OnePoint ℂ, g • p = p → p = p₁ ∨ p = p₂ := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := g.det_ne_zero
  have hdiscr : g.val.discr ≠ 0 := fun h => hnp (isParabolicMoebius_iff_isParabolic.mpr ⟨hns, h⟩)
  by_cases hc : g 1 0 = 0
  · have h11 : g 1 1 ≠ 0 := by
      intro h11; apply hd; rw [Matrix.det_fin_two, hc, h11]; ring
    have h00_ne : g 0 0 ≠ g 1 1 := by
      intro heq; apply hdiscr
      rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hc, heq]; ring
    have hdiff : g 1 1 - g 0 0 ≠ 0 := sub_ne_zero.mpr h00_ne.symm
    let z₁ : ℂ := g 0 1 / (g 1 1 - g 0 0)
    refine ⟨(z₁ : OnePoint ℂ), OnePoint.infty, OnePoint.coe_ne_infty z₁, ?_, ?_, ?_⟩
    · rw [gl2_smul_coe_eq_of_den_ne_zero (by simpa [hc] using h11), gl2MoebiusEval_def, hc]
      congr 1; dsimp only [z₁]; field_simp [h11, hdiff]; ring
    · exact OnePoint.smul_infty_eq_self_iff.mpr hc
    · intro p hp
      cases p with
      | infty => exact Or.inr rfl
      | coe z =>
        left; congr 1
        rw [gl2_smul_coe_eq_of_den_ne_zero (by simpa [hc] using h11), gl2MoebiusEval_def, hc,
          OnePoint.coe_eq_coe, zero_mul, zero_add, div_eq_iff h11] at hp
        dsimp only [z₁]; field_simp [hdiff]; linear_combination -hp
  · let p : ℂ := (g 1 1 - g 0 0) / g 1 0
    let q : ℂ := -g 0 1 / g 1 0
    let s : ℂ := Complex.sqrt (p ^ 2 - 4 * q)
    let r₁ : ℂ := (-p + s) / 2
    let r₂ : ℂ := (-p - s) / 2
    have hΔ_eq : p ^ 2 - 4 * q = g.val.discr / (g 1 0) ^ 2 := by
      dsimp only [p, q]; rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      field_simp [hc]; ring
    have hs2 : s ^ 2 = p ^ 2 - 4 * q := by simp [s, Complex.sqrt]
    have hs_ne : s ≠ 0 := by
      intro hs0; apply hdiscr
      have hΔ0 : p ^ 2 - 4 * q = 0 := by rw [← hs2, hs0]; norm_num
      rw [hΔ_eq, div_eq_zero_iff] at hΔ0
      exact hΔ0.resolve_right (pow_ne_zero 2 hc)
    have hr_ne : r₁ ≠ r₂ := by
      intro heq; apply hs_ne; dsimp only [r₁, r₂] at heq; linear_combination heq
    have hfix_iff : ∀ z : ℂ, g • (z : OnePoint ℂ) = (z : OnePoint ℂ) ↔ z = r₁ ∨ z = r₂ := by
      intro z
      rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
      simp only [Matrix.GeneralLinearGroup.fixpointPolynomial, map_sub, map_mul, map_add,
        Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self_apply]
      have hfac : g 1 0 * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 =
          g 1 0 * (z ^ 2 + p * z + q) := by
        dsimp only [p, q]; field_simp [hc]; ring
      rw [hfac, mul_eq_zero, or_iff_right hc, complex_quadratic_factor p q z, mul_eq_zero,
        sub_eq_zero, sub_eq_zero]
    refine ⟨(r₁ : OnePoint ℂ), (r₂ : OnePoint ℂ), OnePoint.coe_injective.ne hr_ne,
      (hfix_iff r₁).mpr (Or.inl rfl), (hfix_iff r₂).mpr (Or.inr rfl), ?_⟩
    intro x hx
    cases x with
    | infty => exact False.elim (hc (OnePoint.smul_infty_eq_self_iff.mp hx))
    | coe z => rcases (hfix_iff z).mp hx with rfl | rfl <;> tauto

/-- Every non-scalar, non-parabolic `g : GL (Fin 2) ℂ` is conjugate by some `h` of determinant `1`
to a diagonal matrix. -/
theorem exists_conj_diag_of_non_parabolic {g : GL (Fin 2) ℂ}
    (hns : ¬ IsScalarGL2 g) (hnp : ¬ IsParabolicMoebius g) :
    ∃ h : GL (Fin 2) ℂ, h.val.det = 1 ∧
      (h⁻¹ * g * h) 0 1 = 0 ∧ (h⁻¹ * g * h) 1 0 = 0 ∧
      (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1 ≠ 1 := by
  obtain ⟨p₁, p₂, hp12, hp1, hp2, _⟩ := exists_two_fixedPoints_of_non_parabolic hns hnp
  obtain ⟨h, hdet, h0, hinf⟩ := OnePoint.exists_smul_zero_infty_eq hp12
  let g' := h⁻¹ * g * h
  have hg'0 : g' • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simp only [g', mul_smul, h0, hp1]; rw [← h0, inv_smul_smul]
  have hg'inf : g' • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    simp only [g', mul_smul, hinf, hp2]; rw [← hinf, inv_smul_smul]
  have h10 : g' 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hg'inf
  have h11 : g' 1 1 ≠ 0 := by
    intro h11; apply g'.det_ne_zero; rw [Matrix.det_fin_two, h10, h11]; ring
  have h01 : g' 0 1 = 0 := by
    rw [OnePoint.smul_some_eq_ite] at hg'0; simpa [h10, h11] using hg'0
  have hne : g' 0 0 / g' 1 1 ≠ 1 := by
    intro hm; apply hns
    rw [← isScalarGL2_conj_iff h⁻¹ g]
    change IsScalarGL2 g'
    rw [isScalarGL2_iff]
    exact ⟨(div_eq_one_iff_eq h11).mp hm, h01, h10⟩
  exact ⟨h, hdet, h01, h10, hne⟩

private lemma diag_conj_trace_and_scalar {g h : GL (Fin 2) ℂ}
    (h01 : (h⁻¹ * g * h) 0 1 = 0) (h10 : (h⁻¹ * g * h) 1 0 = 0) :
    let g' := h⁻¹ * g * h
    let m := g' 0 0 / g' 1 1
    m ≠ 0 ∧ moebiusTraceSq g = m + 2 + m⁻¹ ∧ (¬ IsScalarGL2 g ↔ m ≠ 1) := by
  let g' := h⁻¹ * g * h
  have hdet : (g' : Matrix (Fin 2) (Fin 2) ℂ).det = g' 0 0 * g' 1 1 := by
    rw [Matrix.det_fin_two, h01, h10]; ring
  have h00 : g' 0 0 ≠ 0 := by
    intro h0; apply g'.det_ne_zero; rw [hdet, h0, zero_mul]
  have h11 : g' 1 1 ≠ 0 := by
    intro h1; apply g'.det_ne_zero; rw [hdet, h1, mul_zero]
  refine ⟨div_ne_zero h00 h11, ?_, ?_⟩
  · have htr' : moebiusTraceSq g' = g' 0 0 / g' 1 1 + 2 + (g' 0 0 / g' 1 1)⁻¹ := by
      rw [moebiusTraceSq, Matrix.GeneralLinearGroup.val_det_apply, hdet]
      field_simp [h00, h11]; ring
    rw [← moebiusTraceSq_conj h⁻¹ g, show h⁻¹ * g * (h⁻¹)⁻¹ = g' by simp [g'], htr']
  · rw [← isScalarGL2_conj_iff h⁻¹ g, show h⁻¹ * g * (h⁻¹)⁻¹ = g' by simp [g'],
      isScalarGL2_iff, not_iff_not]
    change g' 0 0 = g' 1 1 ∧ g' 0 1 = 0 ∧ g' 1 0 = 0 ↔ g' 0 0 / g' 1 1 = 1
    rw [h01, h10]
    simp only [and_self, and_true]
    exact (div_eq_one_iff_eq h11).symm

private lemma add_two_add_inv_im (m : ℂ) :
    (m + 2 + m⁻¹).im = m.im * (1 - (‖m‖ ^ 2)⁻¹) := by
  rw [Complex.add_im, Complex.add_im, show (2 : ℂ).im = 0 from rfl, add_zero, Complex.inv_im,
    Complex.normSq_eq_norm_sq]
  ring

private lemma add_two_add_inv_eq_of_norm_eq_one {m : ℂ} (hm : ‖m‖ = 1) :
    m + 2 + m⁻¹ = ((2 * m.re + 2 : ℝ) : ℂ) := by
  have hns : Complex.normSq m = 1 := by rw [Complex.normSq_eq_norm_sq, hm, one_pow]
  have hinv : m⁻¹ = starRingEnd ℂ m := by
    rw [Complex.inv_def, hns, inv_one, Complex.ofReal_one, mul_one]
  apply Complex.ext <;> simp [hinv]; ring

private lemma add_two_add_inv_real_iff_of_ne_zero {m : ℂ} (hm0 : m ≠ 0) :
    (∃ r : ℝ, 0 ≤ r ∧ r < 4 ∧ m + 2 + m⁻¹ = (r : ℂ)) ↔ ‖m‖ = 1 ∧ m ≠ 1 := by
  constructor
  · rintro ⟨r, hr0, hr4, hreq⟩
    have him : m.im * (1 - (‖m‖ ^ 2)⁻¹) = 0 := by
      rw [← add_two_add_inv_im, hreq, Complex.ofReal_im]
    rcases mul_eq_zero.mp him with him0 | hnorm1
    · have hm_real : m = (m.re : ℂ) := Complex.ext rfl him0
      have hx0 : m.re ≠ 0 := fun hx => hm0 (by rw [hm_real, hx, Complex.ofReal_zero])
      have hreal : (m.re + 1) ^ 2 / m.re = r := by
        have hc : ((m.re : ℂ) + 2 + (m.re : ℂ)⁻¹) = (r : ℂ) := by rwa [← hm_real]
        norm_cast at hc
        field_simp [hx0] at hc ⊢
        linarith
      by_cases hxpos : 0 < m.re
      · exfalso
        have hge : 4 ≤ (m.re + 1) ^ 2 / m.re := by
          have : (m.re + 1) ^ 2 / m.re - 4 = (m.re - 1) ^ 2 / m.re := by
            field_simp [hxpos.ne']; ring
          linarith [div_nonneg (sq_nonneg (m.re - 1)) hxpos.le]
        linarith
      · have hxneg : m.re < 0 := lt_of_le_of_ne (not_lt.mp hxpos) hx0
        have hle : (m.re + 1) ^ 2 / m.re ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg (m.re + 1)) hxneg.le
        have hr0' : (m.re + 1) ^ 2 / m.re = 0 := le_antisymm hle (hreal ▸ hr0)
        rw [div_eq_zero_iff, sq_eq_zero_iff] at hr0'
        have hm1 : m.re = -1 := by linarith [hr0'.resolve_right hx0]
        refine ⟨by rw [hm_real, hm1]; norm_num, fun h1 => ?_⟩
        have hre1 : m.re = 1 := by simpa using congrArg Complex.re h1
        linarith
    · have hn : ‖m‖ = 1 := by nlinarith [inv_eq_one.mp (sub_eq_zero.mp hnorm1).symm, norm_nonneg m]
      refine ⟨hn, fun h1 => ?_⟩
      rw [h1] at hreq
      have hr : r = 4 := Complex.ofReal_inj.mp (by rw [← hreq]; norm_num)
      linarith
  · rintro ⟨hn, hm1⟩
    refine ⟨2 * m.re + 2, ?_, ?_, add_two_add_inv_eq_of_norm_eq_one hn⟩
    · linarith [(abs_le.mp (hn ▸ Complex.abs_re_le_norm m)).1]
    · have hle : m.re ≤ 1 := (abs_le.mp (hn ▸ Complex.abs_re_le_norm m)).2
      have hne : m.re ≠ 1 := by
        intro hre; apply hm1
        have him2 : m.im ^ 2 = 0 := by
          have := Complex.sq_norm_sub_sq_re m; rw [hn, hre] at this; linarith
        exact Complex.ext hre (sq_eq_zero_iff.mp him2)
      linarith [lt_of_le_of_ne hle hne]

private lemma add_two_add_inv_gt_four_iff_of_ne_zero {m : ℂ} (hm0 : m ≠ 0) :
    (∃ r : ℝ, 4 < r ∧ m + 2 + m⁻¹ = (r : ℂ)) ↔ ∃ r : ℝ, 0 < r ∧ r ≠ 1 ∧ m = (r : ℂ) := by
  constructor
  · rintro ⟨r, hr4, hreq⟩
    have him : m.im * (1 - (‖m‖ ^ 2)⁻¹) = 0 := by
      rw [← add_two_add_inv_im, hreq, Complex.ofReal_im]
    rcases mul_eq_zero.mp him with him0 | hnorm1
    · have hm_real : m = (m.re : ℂ) := Complex.ext rfl him0
      have hx0 : m.re ≠ 0 := fun hx => hm0 (by rw [hm_real, hx, Complex.ofReal_zero])
      have hreal : (m.re + 1) ^ 2 / m.re = r := by
        have hc : ((m.re : ℂ) + 2 + (m.re : ℂ)⁻¹) = (r : ℂ) := by rwa [← hm_real]
        norm_cast at hc
        field_simp [hx0] at hc ⊢
        linarith
      have hxpos : 0 < m.re := by
        by_contra hxnp
        have hxneg : m.re < 0 := lt_of_le_of_ne (not_lt.mp hxnp) hx0
        have hle : (m.re + 1) ^ 2 / m.re ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (sq_nonneg (m.re + 1)) hxneg.le
        linarith
      have hx1 : m.re ≠ 1 := by
        intro hx1; rw [hx1] at hreal; norm_num at hreal; linarith
      exact ⟨m.re, hxpos, hx1, hm_real⟩
    · have hn : ‖m‖ = 1 := by nlinarith [inv_eq_one.mp (sub_eq_zero.mp hnorm1).symm, norm_nonneg m]
      exfalso
      have hre : 2 * m.re + 2 = r :=
        Complex.ofReal_inj.mp (by rw [← hreq, add_two_add_inv_eq_of_norm_eq_one hn])
      linarith [(abs_le.mp (hn ▸ Complex.abs_re_le_norm m)).2]
  · rintro ⟨r, hr0, hr1, rfl⟩
    refine ⟨(r + 1) ^ 2 / r, ?_, ?_⟩
    · have : (r + 1) ^ 2 / r - 4 = (r - 1) ^ 2 / r := by field_simp [hr0.ne']; ring
      linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)) hr0]
    · push_cast; field_simp [hr0.ne']; ring

/-- Multiplier characterization of elliptic Möbius transformations in diagonal normal form. -/
theorem isEllipticMoebius_iff_norm_multiplier_eq_one {g h : GL (Fin 2) ℂ}
    (h01 : (h⁻¹ * g * h) 0 1 = 0) (h10 : (h⁻¹ * g * h) 1 0 = 0) :
    IsEllipticMoebius g ↔
      let m := (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1
      ‖m‖ = 1 ∧ m ≠ 1 := by
  obtain ⟨hm0, htsq, hsc⟩ := diag_conj_trace_and_scalar h01 h10
  rw [IsEllipticMoebius, htsq, hsc]
  exact ⟨fun ⟨_, hr⟩ => (add_two_add_inv_real_iff_of_ne_zero hm0).mp hr,
    fun hm => ⟨hm.2, (add_two_add_inv_real_iff_of_ne_zero hm0).mpr hm⟩⟩

/-- Multiplier characterization of hyperbolic Möbius transformations in diagonal normal form. -/
theorem isHyperbolicMoebius_iff_multiplier_pos_real {g h : GL (Fin 2) ℂ}
    (h01 : (h⁻¹ * g * h) 0 1 = 0) (h10 : (h⁻¹ * g * h) 1 0 = 0) :
    IsHyperbolicMoebius g ↔
      let m := (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1
      ∃ r : ℝ, 0 < r ∧ r ≠ 1 ∧ m = (r : ℂ) := by
  obtain ⟨hm0, htsq, hsc⟩ := diag_conj_trace_and_scalar h01 h10
  rw [IsHyperbolicMoebius, htsq, hsc]
  refine ⟨fun ⟨_, hr⟩ => (add_two_add_inv_gt_four_iff_of_ne_zero hm0).mp hr, ?_⟩
  rintro ⟨r, hr0, hr1, hmr⟩
  refine ⟨fun heq => hr1 (Complex.ofReal_inj.mp (by rw [← hmr, heq]; norm_num)),
    (add_two_add_inv_gt_four_iff_of_ne_zero hm0).mpr ⟨r, hr0, hr1, hmr⟩⟩

private lemma eq_one_of_add_two_add_inv_eq_four {m : ℂ} (hm0 : m ≠ 0) (hm4 : m + 2 + m⁻¹ = 4) :
    m = 1 := by
  have hsq : (m - 1) ^ 2 / m = 0 := by
    calc (m - 1) ^ 2 / m = (m + 2 + m⁻¹) - 4 := by field_simp [hm0]; ring
      _ = 0 := by rw [hm4, sub_self]
  rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hsq
  exact hsq.resolve_right hm0

/-- Multiplier characterization of loxodromic Möbius transformations in diagonal normal form. -/
theorem isLoxodromicMoebius_iff_multiplier {g h : GL (Fin 2) ℂ}
    (h01 : (h⁻¹ * g * h) 0 1 = 0) (h10 : (h⁻¹ * g * h) 1 0 = 0) :
    IsLoxodromicMoebius g ↔
      let m := (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1
      ‖m‖ ≠ 1 ∧ ¬ ∃ r : ℝ, 0 < r ∧ m = (r : ℂ) := by
  obtain ⟨hm0, htsq, hsc⟩ := diag_conj_trace_and_scalar h01 h10
  let m := (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1
  rw [IsLoxodromicMoebius, htsq, hsc]
  constructor
  · rintro ⟨hm1, hno⟩
    refine ⟨fun hn => hno ?_, ?_⟩
    · obtain ⟨r, hr0, _, hreq⟩ := (add_two_add_inv_real_iff_of_ne_zero hm0).mpr ⟨hn, hm1⟩
      exact ⟨r, hr0, hreq⟩
    · rintro ⟨r, hr0, hmr⟩
      have hr1 : r ≠ 1 := fun h1 => hm1 (by simpa [h1] using hmr)
      obtain ⟨s, hs4, hseq⟩ := (add_two_add_inv_gt_four_iff_of_ne_zero hm0).mpr ⟨r, hr0, hr1, hmr⟩
      exact hno ⟨s, by linarith, hseq⟩
  · rintro ⟨hn1, hnp⟩
    refine ⟨fun h1 => hn1 (by rw [h1, norm_one]), ?_⟩
    rintro ⟨r, hr0, hreq⟩
    rcases lt_trichotomy r 4 with hlt | rfl | hgt
    · exact hn1 ((add_two_add_inv_real_iff_of_ne_zero hm0).mp ⟨r, hr0, hlt, hreq⟩).1
    · have hm4 : (h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1 + 2 +
          ((h⁻¹ * g * h) 0 0 / (h⁻¹ * g * h) 1 1)⁻¹ = 4 := by
        simpa using hreq
      exact hn1 (by rw [eq_one_of_add_two_add_inv_eq_four hm0 hm4, norm_one])
    · obtain ⟨s, hs0, _, hms⟩ := (add_two_add_inv_gt_four_iff_of_ne_zero hm0).mp ⟨r, hgt, hreq⟩
      exact hnp ⟨s, hs0, hms⟩

/-! ### Unit-disc contraction theorem -/

/-- Predicate holding when `g : GL (Fin 2) ℂ` maps the closed unit disc into the open unit
disc. -/
def MapsClosedDiscIntoOpenDisc (g : GL (Fin 2) ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w : ℂ, ‖w‖ < 1 ∧ g • (z : OnePoint ℂ) = (w : OnePoint ℂ)

/-- Unfolding equivalence for `MapsClosedDiscIntoOpenDisc`. -/
lemma mapsClosedDiscIntoOpenDisc_def (g : GL (Fin 2) ℂ) :
    MapsClosedDiscIntoOpenDisc g ↔
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w : ℂ, ‖w‖ < 1 ∧ g • (z : OnePoint ℂ) = (w : OnePoint ℂ) :=
  Iff.rfl

private lemma norm_lower_lt_of_den_ne_zero {g : GL (Fin 2) ℂ}
    (hden : ∀ z : ℂ, ‖z‖ ≤ 1 → g 1 0 * z + g 1 1 ≠ 0) :
    ‖g 1 0‖ < ‖g 1 1‖ := by
  have hd : g 1 1 ≠ 0 := by simpa using hden 0 (by norm_num)
  by_cases hc : g 1 0 = 0
  · simp [hc, norm_pos_iff.mpr hd]
  · by_contra hle
    have hnorm : ‖-(g 1 1 / g 1 0)‖ ≤ 1 := by
      rw [norm_neg, norm_div]
      exact div_le_one_of_le₀ (not_lt.mp hle) (norm_nonneg _)
    apply hden (-(g 1 1 / g 1 0)) hnorm
    field_simp [hc]; ring

private lemma exists_circle_norm_mul_add (a b : ℂ) :
    ∃ u : Circle, ‖a * (u : ℂ) + b‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · refine ⟨1, ?_⟩; simp [ha]
  by_cases hb : b = 0
  · refine ⟨1, ?_⟩; simp [hb]
  let z : ℂ := (b / (‖b‖ : ℂ)) / (a / (‖a‖ : ℂ))
  have ha' : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hb' : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg b), Real.norm_of_nonneg (norm_nonneg a),
      div_self (norm_ne_zero_iff.mpr hb), div_self (norm_ne_zero_iff.mpr ha), div_one]
  refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, ?_⟩
  have hid : a * z + b = b * ((‖a‖ / ‖b‖ + 1 : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; field_simp [ha, ha', hb']
  change ‖a * z + b‖ = ‖a‖ + ‖b‖
  rw [hid, norm_mul, Complex.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr hb]

private lemma exists_circle_norm_mul_add_sub {c d : ℂ} (hcd : ‖c‖ < ‖d‖) :
    ∃ u : Circle, ‖c * (u : ℂ) + d‖ = ‖d‖ - ‖c‖ := by
  have hd : d ≠ 0 := norm_pos_iff.mp ((norm_nonneg c).trans_lt hcd)
  by_cases hc : c = 0
  · refine ⟨1, ?_⟩; simp [hc]
  let z : ℂ := -((d / (‖d‖ : ℂ)) / (c / (‖c‖ : ℂ)))
  have hc' : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have hd' : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_neg, norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg d), Real.norm_of_nonneg (norm_nonneg c),
      div_self (norm_ne_zero_iff.mpr hd), div_self (norm_ne_zero_iff.mpr hc), div_one]
  refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, ?_⟩
  have hpos : 0 ≤ 1 - ‖c‖ / ‖d‖ := by linarith [(div_lt_one (norm_pos_iff.mpr hd)).mpr hcd]
  have hid : c * z + d = d * ((1 - ‖c‖ / ‖d‖ : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; field_simp [hc, hc', hd']; ring
  change ‖c * z + d‖ = ‖d‖ - ‖c‖
  rw [hid, norm_mul, Complex.norm_of_nonneg hpos]
  field_simp [norm_ne_zero_iff.mpr hd]

private lemma norm_eval_zero_lt_one_of_boundary {g : GL (Fin 2) ℂ}
    (hden : ∀ z : ℂ, ‖z‖ ≤ 1 → g 1 0 * z + g 1 1 ≠ 0)
    (hbdy : ∀ z : Circle, ‖gl2MoebiusEval g z‖ < 1) :
    ‖gl2MoebiusEval g 0‖ < 1 := by
  have hcd : ‖g 1 0‖ < ‖g 1 1‖ := norm_lower_lt_of_den_ne_zero hden
  have hd0 : g 1 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hcd)
  obtain ⟨u₁, hu₁⟩ := exists_circle_norm_mul_add (g 0 0) (g 0 1)
  have hb1 : ‖g 0 0 * (u₁ : ℂ) + g 0 1‖ < ‖g 1 0 * (u₁ : ℂ) + g 1 1‖ := by
    have h := hbdy u₁; rw [gl2MoebiusEval_def, norm_div] at h
    exact (div_lt_one (norm_pos_iff.mpr (hden u₁ u₁.norm_coe.le))).mp h
  have hplus : ‖g 0 0‖ + ‖g 0 1‖ < ‖g 1 0‖ + ‖g 1 1‖ := by
    have htri : ‖g 1 0 * (u₁ : ℂ) + g 1 1‖ ≤ ‖g 1 0‖ + ‖g 1 1‖ := by
      simpa [norm_mul, u₁.norm_coe] using norm_add_le (g 1 0 * (u₁ : ℂ)) (g 1 1)
    linarith
  obtain ⟨u₀, hu₀⟩ := exists_circle_norm_mul_add_sub hcd
  have hb0 : ‖g 0 0 * (u₀ : ℂ) + g 0 1‖ < ‖g 1 0 * (u₀ : ℂ) + g 1 1‖ := by
    have h := hbdy u₀; rw [gl2MoebiusEval_def, norm_div] at h
    exact (div_lt_one (norm_pos_iff.mpr (hden u₀ u₀.norm_coe.le))).mp h
  have hminus : ‖g 0 1‖ - ‖g 0 0‖ < ‖g 1 1‖ - ‖g 1 0‖ := by
    have hrev : ‖g 0 1‖ - ‖g 0 0‖ ≤ ‖g 0 0 * (u₀ : ℂ) + g 0 1‖ := by
      have := norm_sub_norm_le (g 0 1) (-(g 0 0 * (u₀ : ℂ)))
      simpa [norm_neg, norm_mul, u₀.norm_coe, sub_neg_eq_add, add_comm] using this
    linarith
  rw [gl2MoebiusEval_def, mul_zero, zero_add, mul_zero, zero_add, norm_div,
    div_lt_one (norm_pos_iff.mpr hd0)]
  linarith

private noncomputable def discMobiusMatrix (z : ℂ) (hz : ‖z‖ < 1) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, z], ![starRingEnd ℂ z, 1]])
    (by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [mul_one, mul_comm z, Complex.conj_mul']
      have h1 : (1 - ‖z‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg z]
      exact_mod_cast h1)

private lemma discMobiusMatrix_00 {z : ℂ} (hz : ‖z‖ < 1) :
    discMobiusMatrix z hz 0 0 = 1 := rfl

private lemma discMobiusMatrix_01 {z : ℂ} (hz : ‖z‖ < 1) :
    discMobiusMatrix z hz 0 1 = z := rfl

private lemma discMobiusMatrix_10 {z : ℂ} (hz : ‖z‖ < 1) :
    discMobiusMatrix z hz 1 0 = starRingEnd ℂ z := rfl

private lemma discMobiusMatrix_11 {z : ℂ} (hz : ‖z‖ < 1) :
    discMobiusMatrix z hz 1 1 = 1 := rfl

private lemma discMobiusMatrix_smul_zero {z : ℂ} (hz : ‖z‖ < 1) :
    discMobiusMatrix z hz • ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) := by
  have hden : discMobiusMatrix z hz 1 0 * 0 + discMobiusMatrix z hz 1 1 ≠ 0 := by
    rw [discMobiusMatrix_10, discMobiusMatrix_11]; simp
  rw [gl2_smul_coe_eq_of_den_ne_zero hden, gl2MoebiusEval_def, discMobiusMatrix_00,
    discMobiusMatrix_01, discMobiusMatrix_10, discMobiusMatrix_11]
  simp

private lemma discMobiusMatrix_smul_coe {z : ℂ} (hz : ‖z‖ < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    starRingEnd ℂ z * w + 1 ≠ 0 ∧
      ‖(w + z) / (starRingEnd ℂ z * w + 1)‖ ≤ 1 ∧
      discMobiusMatrix z hz • (w : OnePoint ℂ) =
        (((w + z) / (starRingEnd ℂ z * w + 1) : ℂ) : OnePoint ℂ) := by
  have hden0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw
    (by rwa [norm_neg])
  have hden : starRingEnd ℂ z * w + 1 ≠ 0 := by
    have heq : starRingEnd ℂ z * w + 1 = 1 - starRingEnd ℂ (-z) * w := by simp [map_neg, add_comm]
    rwa [heq]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (-z)
  simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at hid
  have hnonneg : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z])
  have hle : ‖w + z‖ ≤ ‖1 + starRingEnd ℂ z * w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; linarith
  have hnorm : ‖(w + z) / (starRingEnd ℂ z * w + 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden), add_comm (starRingEnd ℂ z * w) 1]
    exact hle
  refine ⟨hden, hnorm, ?_⟩
  have hden' : discMobiusMatrix z hz 1 0 * w + discMobiusMatrix z hz 1 1 ≠ 0 := by
    rwa [discMobiusMatrix_10, discMobiusMatrix_11]
  rw [gl2_smul_coe_eq_of_den_ne_zero hden', gl2MoebiusEval_def, discMobiusMatrix_00,
    discMobiusMatrix_01, discMobiusMatrix_10, discMobiusMatrix_11, one_mul]

private lemma discMobiusMatrix_smul_circle {z : ℂ} (hz : ‖z‖ < 1) (w : Circle) :
    ‖(w + z : ℂ) / (starRingEnd ℂ z * w + 1)‖ = 1 := by
  have hden := (discMobiusMatrix_smul_coe hz w.norm_coe.le).1
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w : ℂ) (-z)
  simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg, w.norm_coe, one_pow, sub_self,
    zero_mul] at hid
  have heq : ‖(w : ℂ) + z‖ = ‖1 + starRingEnd ℂ z * w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hid).symm
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden), add_comm (starRingEnd ℂ z * w) 1]
  exact heq

private lemma discMobiusMatrix_inv_smul_coe {z : ℂ} (hz : ‖z‖ < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - starRingEnd ℂ z * w ≠ 0 ∧
      ‖(w - z) / (1 - starRingEnd ℂ z * w)‖ ≤ 1 ∧
      (discMobiusMatrix z hz)⁻¹ • (w : OnePoint ℂ) =
        (((w - z) / (1 - starRingEnd ℂ z * w) : ℂ) : OnePoint ℂ) := by
  have hden : 1 - starRingEnd ℂ z * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw hz
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w z
  have hnonneg : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z])
  have hle : ‖w - z‖ ≤ ‖1 - starRingEnd ℂ z * w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; linarith
  have hnorm : ‖(w - z) / (1 - starRingEnd ℂ z * w)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]; exact hle
  refine ⟨hden, hnorm, ?_⟩
  have hden' : -(discMobiusMatrix z hz 1 0) * w + discMobiusMatrix z hz 0 0 ≠ 0 := by
    rw [discMobiusMatrix_10, discMobiusMatrix_00]
    have heq : -(starRingEnd ℂ z) * w + 1 = 1 - starRingEnd ℂ z * w := by ring
    rwa [heq]
  rw [gl2_inv_smul_coe_eq hden', discMobiusMatrix_11, discMobiusMatrix_01, discMobiusMatrix_10,
    discMobiusMatrix_00, one_mul]
  congr 2; ring

/-- If `g` has no poles on the closed unit disc and maps the unit circle into the open unit disc,
then `g` maps the entire closed unit disc into the open unit disc. -/
theorem mapsClosedDiscIntoOpenDisc_of_boundary {g : GL (Fin 2) ℂ}
    (hden : ∀ z : ℂ, ‖z‖ ≤ 1 → g 1 0 * z + g 1 1 ≠ 0)
    (hbdy : ∀ z : Circle, ‖gl2MoebiusEval g z‖ < 1) :
    MapsClosedDiscIntoOpenDisc g := by
  intro z hz
  rcases hz.eq_or_lt with hz1 | hzlt
  · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz1⟩
    exact ⟨gl2MoebiusEval g u, hbdy u, gl2_smul_coe_eq_of_den_ne_zero (hden z hz1.le)⟩
  · let h := discMobiusMatrix z hzlt
    let M := g * h
    have hdenM : ∀ u : ℂ, ‖u‖ ≤ 1 → M 1 0 * u + M 1 1 ≠ 0 := by
      intro u hu
      obtain ⟨h1u, hnormu, _⟩ := discMobiusMatrix_smul_coe hzlt hu
      have hfac : M 1 0 * u + M 1 1 =
          (starRingEnd ℂ z * u + 1) *
            (g 1 0 * ((u + z) / (starRingEnd ℂ z * u + 1)) + g 1 1) := by
        simp only [M, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [discMobiusMatrix_00, discMobiusMatrix_01, discMobiusMatrix_10, discMobiusMatrix_11]
        field_simp [h1u]; ring
      rw [hfac]
      exact mul_ne_zero h1u (hden _ hnormu)
    have hbdyM : ∀ u : Circle, ‖gl2MoebiusEval M u‖ < 1 := by
      intro u
      have hu_eq : M • (u : OnePoint ℂ) = (gl2MoebiusEval M u : OnePoint ℂ) :=
        gl2_smul_coe_eq_of_den_ne_zero (hdenM u u.norm_coe.le)
      let w : ℂ := ((u : ℂ) + z) / (starRingEnd ℂ z * u + 1)
      have hw_norm : ‖w‖ = 1 := discMobiusMatrix_smul_circle hzlt u
      let wc : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
      have hsmul : M • (u : OnePoint ℂ) = g • (w : OnePoint ℂ) := by
        rw [show M = g * h from rfl, mul_smul, (discMobiusMatrix_smul_coe hzlt u.norm_coe.le).2.2]
      rw [hsmul, gl2_smul_coe_eq_of_den_ne_zero (hden w hw_norm.le), OnePoint.coe_eq_coe] at hu_eq
      rw [← hu_eq]
      exact hbdy wc
    have h0_lt := norm_eval_zero_lt_one_of_boundary hdenM hbdyM
    have h0_smul : M • ((0 : ℂ) : OnePoint ℂ) = (gl2MoebiusEval M 0 : OnePoint ℂ) :=
      gl2_smul_coe_eq_of_den_ne_zero (hdenM 0 (by norm_num))
    rw [show M = g * h from rfl, mul_smul, discMobiusMatrix_smul_zero hzlt] at h0_smul
    exact ⟨gl2MoebiusEval M 0, h0_lt, h0_smul⟩

private lemma mapsClosedDiscIntoOpenDisc_den_and_eval {g : GL (Fin 2) ℂ}
    (hg : MapsClosedDiscIntoOpenDisc g) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g 1 0 * z + g 1 1 ≠ 0 ∧ ‖gl2MoebiusEval g z‖ < 1 := by
  obtain ⟨w, hw, hgw⟩ := hg z hz
  have hne : g • (z : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [hgw]; exact OnePoint.coe_ne_infty w
  have hden : g 1 0 * z + g 1 1 ≠ 0 := mt OnePoint.smul_some_eq_infty_iff.mpr hne
  rw [gl2_smul_coe_eq_of_den_ne_zero hden, OnePoint.coe_eq_coe] at hgw
  exact ⟨hden, hgw ▸ hw⟩

private lemma complex_parallelogram (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private noncomputable def quadDiscPhi (p q : ℂ) : ℝ :=
  ‖q‖ ^ 2 - (‖p‖ ^ 2 + ‖p ^ 2 - 4 * q‖) / 2 + 1

private lemma quadDiscPhi_eq_roots (p q : ℂ) :
    let s := Complex.sqrt (p ^ 2 - 4 * q)
    let r₁ := (-p + s) / 2
    let r₂ := (-p - s) / 2
    (‖r₁‖ ^ 2 - 1) * (‖r₂‖ ^ 2 - 1) = quadDiscPhi p q := by
  intro s r₁ r₂
  have hs : s ^ 2 = p ^ 2 - 4 * q := by simp [s, Complex.sqrt]
  have hprod : r₁ * r₂ = q := by dsimp only [r₁, r₂]; linear_combination (-1 / 4 : ℂ) * hs
  have hnorm_prod : ‖r₁‖ ^ 2 * ‖r₂‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [← mul_pow, ← Complex.norm_mul, hprod]
  have hsum : ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 = (‖p‖ ^ 2 + ‖p ^ 2 - 4 * q‖) / 2 := by
    have hpar := complex_parallelogram (-p) s
    have hr1 : ‖r₁‖ = ‖-p + s‖ / 2 := by dsimp only [r₁]; rw [norm_div, Complex.norm_two]
    have hr2 : ‖r₂‖ = ‖-p - s‖ / 2 := by dsimp only [r₂]; rw [norm_div, Complex.norm_two]
    have hns : ‖s‖ ^ 2 = ‖p ^ 2 - 4 * q‖ := by rw [← Complex.norm_pow, hs]
    rw [hr1, hr2, norm_neg] at *
    linarith [hpar, hns]
  rw [quadDiscPhi]; linarith [hnorm_prod, hsum]

private lemma exists_fixedPoint_unitDisc_and_outside {g : GL (Fin 2) ℂ}
    (hg : MapsClosedDiscIntoOpenDisc g) :
    ∃ z_s : Complex.UnitDisc,
      g • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) ∧
      (∀ z' : Complex.UnitDisc,
        g • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s) ∧
      ∃ z_u : OnePoint ℂ,
        (∀ w : ℂ, ‖w‖ ≤ 1 → z_u ≠ (w : OnePoint ℂ)) ∧ g • z_u = z_u ∧
        ∀ p : OnePoint ℂ, g • p = p → p = ((z_s : ℂ) : OnePoint ℂ) ∨ p = z_u := by
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → g 1 0 * z + g 1 1 ≠ 0 :=
    fun z hz => (mapsClosedDiscIntoOpenDisc_den_and_eval hg hz).1
  have hcd : ‖g 1 0‖ < ‖g 1 1‖ := norm_lower_lt_of_den_ne_zero hden
  have hd0 : g 1 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hcd)
  by_cases hc : g 1 0 = 0
  · obtain ⟨u, hu⟩ := exists_circle_norm_mul_add (g 0 0) (g 0 1)
    have hlt : ‖gl2MoebiusEval g u‖ < 1 :=
      (mapsClosedDiscIntoOpenDisc_den_and_eval hg u.norm_coe.le).2
    rw [gl2MoebiusEval_def, hc, zero_mul, zero_add, norm_div,
      div_lt_one (norm_pos_iff.mpr hd0), hu] at hlt
    have hdiff : ‖g 0 1‖ < ‖g 1 1 - g 0 0‖ := by
      linarith [norm_sub_norm_le (g 1 1) (g 0 0)]
    have hdiff0 : g 1 1 - g 0 0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hdiff)
    let zs_val : ℂ := g 0 1 / (g 1 1 - g 0 0)
    have hzs : ‖zs_val‖ < 1 := by
      dsimp only [zs_val]; rw [norm_div, div_lt_one (norm_pos_iff.mpr hdiff0)]; exact hdiff
    let z_s : Complex.UnitDisc := Complex.UnitDisc.mk zs_val hzs
    have hfix_s : g • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) := by
      rw [gl2_smul_coe_eq_of_den_ne_zero (hden (z_s : ℂ) z_s.norm_lt_one.le),
        gl2MoebiusEval_def, hc]
      congr 1; dsimp only [z_s, Complex.UnitDisc.coe_mk, zs_val]; field_simp [hd0, hdiff0]; ring
    have hfix_all : ∀ p : OnePoint ℂ,
        g • p = p → p = ((z_s : ℂ) : OnePoint ℂ) ∨ p = OnePoint.infty := by
      intro p hp
      cases p with
      | infty => exact Or.inr rfl
      | coe z =>
        left; congr 1
        rw [gl2_smul_coe_eq_of_den_ne_zero (by simpa [hc] using hd0), gl2MoebiusEval_def, hc,
          OnePoint.coe_eq_coe, zero_mul, zero_add, div_eq_iff hd0] at hp
        dsimp only [z_s, Complex.UnitDisc.coe_mk, zs_val]
        field_simp [hdiff0]; linear_combination -hp
    have huniq : ∀ z' : Complex.UnitDisc,
        g • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s := by
      intro z' hz'
      rcases hfix_all _ hz' with h1 | hinf
      · exact Complex.UnitDisc.coe_injective (OnePoint.coe_injective h1)
      · exact False.elim (OnePoint.coe_ne_infty _ hinf)
    exact ⟨z_s, hfix_s, huniq, OnePoint.infty, fun w _ => (OnePoint.coe_ne_infty w).symm,
      OnePoint.smul_infty_eq_self_iff.mpr hc, hfix_all⟩
  · let p : ℝ → ℂ := fun t => (g 1 1 - (t : ℂ) * g 0 0) / g 1 0
    let q : ℝ → ℂ := fun t => -((t : ℂ) * g 0 1) / g 1 0
    let Φ : ℝ → ℝ := fun t => quadDiscPhi (p t) (q t)
    have hcont : Continuous Φ := by dsimp only [Φ, quadDiscPhi, p, q]; fun_prop
    have h0 : Φ 0 < 0 := by
      dsimp only [Φ, quadDiscPhi, p, q]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, neg_zero, zero_div, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      have hgt1 : 1 < ‖g 1 1 / g 1 0‖ := by
        rw [norm_div, one_lt_div (norm_pos_iff.mpr hc)]; exact hcd
      rw [norm_pow]
      nlinarith
    have hne0 : ∀ t ∈ Icc (0 : ℝ) 1, Φ t ≠ 0 := by
      intro t ht hΦ
      dsimp only [Φ] at hΦ
      rw [← quadDiscPhi_eq_roots (p t) (q t)] at hΦ
      let s := Complex.sqrt (p t ^ 2 - 4 * q t)
      let r₁ := (-p t + s) / 2
      let r₂ := (-p t - s) / 2
      have hz_ex : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ 2 + p t * z + q t = 0 := by
        rcases mul_eq_zero.mp hΦ with h1 | h2
        · refine ⟨r₁, by nlinarith [sub_eq_zero.mp h1, norm_nonneg r₁], ?_⟩
          rw [complex_quadratic_factor (p t) (q t) r₁, sub_self, zero_mul]
        · refine ⟨r₂, by nlinarith [sub_eq_zero.mp h2, norm_nonneg r₂], ?_⟩
          rw [complex_quadratic_factor (p t) (q t) r₂, sub_self, mul_zero]
      obtain ⟨z, hz1, hz0⟩ := hz_ex
      have hmul : z * (g 1 0 * z + g 1 1) = (t : ℂ) * (g 0 0 * z + g 0 1) := by
        have hz' : g 1 0 * (z ^ 2 + p t * z + q t) = 0 := by rw [hz0, mul_zero]
        dsimp only [p, q] at hz'; field_simp [hc] at hz'; linear_combination hz'
      have hnorm_eq : ‖g 1 0 * z + g 1 1‖ = t * ‖g 0 0 * z + g 0 1‖ := by
        have h := congrArg (‖·‖) hmul
        rwa [norm_mul, norm_mul, hz1, one_mul, Complex.norm_of_nonneg ht.1] at h
      have hle : ‖g 1 0 * z + g 1 1‖ ≤ ‖g 0 0 * z + g 0 1‖ := by
        rw [hnorm_eq]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hlt : ‖g 0 0 * z + g 0 1‖ < ‖g 1 0 * z + g 1 1‖ := by
        have hev := mapsClosedDiscIntoOpenDisc_den_and_eval hg hz1.le
        rw [gl2MoebiusEval_def, norm_div, div_lt_one (norm_pos_iff.mpr hev.1)] at hev
        exact hev.2
      linarith
    have h1 : Φ 1 < 0 := by
      by_contra hge
      obtain ⟨t, ht, ht0⟩ :=
        intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0.le, not_lt.mp hge⟩
      exact hne0 t ht ht0
    dsimp only [Φ] at h1
    rw [← quadDiscPhi_eq_roots (p 1) (q 1)] at h1
    let s := Complex.sqrt (p 1 ^ 2 - 4 * q 1)
    let r₁ := (-p 1 + s) / 2
    let r₂ := (-p 1 - s) / 2
    have hfix_iff : ∀ z : ℂ, g • (z : OnePoint ℂ) = (z : OnePoint ℂ) ↔ z = r₁ ∨ z = r₂ := by
      intro z
      rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
      simp only [Matrix.GeneralLinearGroup.fixpointPolynomial, map_sub, map_mul, map_add,
        Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self_apply]
      have hfac : g 1 0 * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 =
          g 1 0 * (z ^ 2 + p 1 * z + q 1) := by
        dsimp only [p, q]; push_cast; field_simp [hc]; ring
      rw [hfac, mul_eq_zero, or_iff_right hc, complex_quadratic_factor (p 1) (q 1) z,
        mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hroot_cases : ∃ zs_val zu_val : ℂ, ‖zs_val‖ < 1 ∧ 1 < ‖zu_val‖ ∧
        (zs_val = r₁ ∧ zu_val = r₂ ∨ zs_val = r₂ ∧ zu_val = r₁) := by
      change (‖r₁‖ ^ 2 - 1) * (‖r₂‖ ^ 2 - 1) < 0 at h1
      rcases mul_neg_iff.mp h1 with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
      · exact ⟨r₂, r₁, by nlinarith [norm_nonneg r₂], by nlinarith [norm_nonneg r₁],
          Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨r₁, r₂, by nlinarith [norm_nonneg r₁], by nlinarith [norm_nonneg r₂],
          Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨zs_val, zu_val, hzs, hzu, hcases⟩ := hroot_cases
    let z_s : Complex.UnitDisc := Complex.UnitDisc.mk zs_val hzs
    have hfix_s : g • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) := by
      rw [hfix_iff]; rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    have hfix_u : g • (zu_val : OnePoint ℂ) = (zu_val : OnePoint ℂ) := by
      rw [hfix_iff]; rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
    have hfix_all : ∀ x : OnePoint ℂ,
        g • x = x → x = ((z_s : ℂ) : OnePoint ℂ) ∨ x = (zu_val : OnePoint ℂ) := by
      intro x hx
      cases x with
      | infty => exact False.elim (hc (OnePoint.smul_infty_eq_self_iff.mp hx))
      | coe z =>
        rw [hfix_iff] at hx
        rcases hcases with ⟨hs1, hu2⟩ | ⟨hs2, hu1⟩ <;> rcases hx with rfl | rfl
        · exact Or.inl (by simp [z_s, hs1])
        · exact Or.inr (by simp [hu2])
        · exact Or.inr (by simp [hu1])
        · exact Or.inl (by simp [z_s, hs2])
    have huniq : ∀ z' : Complex.UnitDisc,
        g • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s := by
      intro z' hz'
      rcases hfix_all _ hz' with h1 | h2
      · exact Complex.UnitDisc.coe_injective (OnePoint.coe_injective h1)
      · have hnorm_eq := congrArg (‖·‖) (OnePoint.coe_injective h2)
        linarith [z'.norm_lt_one, hzu]
    have hu_out : ∀ w : ℂ, ‖w‖ ≤ 1 → (zu_val : OnePoint ℂ) ≠ (w : OnePoint ℂ) := by
      intro w hw heq
      have hnorm_eq := congrArg (‖·‖) (OnePoint.coe_injective heq)
      linarith
    exact ⟨z_s, hfix_s, huniq, (zu_val : OnePoint ℂ), hu_out, hfix_u, hfix_all⟩

private lemma conj_pow_unit {G : Type*} [Group G] (h x : G) (n : ℕ) :
    h * (h⁻¹ * x * h) ^ n * h⁻¹ = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; group

private noncomputable def discIterSeq (g : GL (Fin 2) ℂ) (u₀ : ℂ) : ℕ → ℂ
  | 0 => u₀
  | n + 1 => (g 0 0 * discIterSeq g u₀ n) / (g 1 0 * discIterSeq g u₀ n + g 1 1)

private lemma contraction_at_zero_of_mapsClosedDisc {g' : GL (Fin 2) ℂ}
    (hg' : MapsClosedDiscIntoOpenDisc g') (hg'0 : g' 0 1 = 0) :
    (IsHyperbolicMoebius g' ∨ IsLoxodromicMoebius g') ∧
      (∀ u₀ : ℂ, ‖u₀‖ ≤ 1 →
        Tendsto (fun n : ℕ => (g' ^ n) • (u₀ : OnePoint ℂ)) atTop
          (nhds ((0 : ℂ) : OnePoint ℂ))) := by
  have hden : ∀ u : ℂ, ‖u‖ ≤ 1 → g' 1 0 * u + g' 1 1 ≠ 0 :=
    fun u hu => (mapsClosedDiscIntoOpenDisc_den_and_eval hg' hu).1
  have hcd : ‖g' 1 0‖ < ‖g' 1 1‖ := norm_lower_lt_of_den_ne_zero hden
  have hd0 : g' 1 1 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hcd)
  obtain ⟨u, hu⟩ := exists_circle_norm_mul_add_sub hcd
  have hev_u := (mapsClosedDiscIntoOpenDisc_den_and_eval hg' u.norm_coe.le).2
  rw [gl2MoebiusEval_def, hg'0, add_zero, norm_div, norm_mul, u.norm_coe, mul_one, hu,
    div_lt_one (by linarith)] at hev_u
  have hsum_lt : ‖g' 0 0 / g' 1 1‖ + ‖g' 1 0 / g' 1 1‖ < 1 := by
    rw [norm_div, norm_div, ← add_div, div_lt_one (norm_pos_iff.mpr hd0)]; linarith
  have ha0 : g' 0 0 ≠ 0 := by
    intro ha; apply g'.det_ne_zero; rw [Matrix.det_fin_two, ha, hg'0]; ring
  have htype : IsHyperbolicMoebius g' ∨ IsLoxodromicMoebius g' := by
    let m : ℂ := g' 0 0 / g' 1 1
    have hm_lt : ‖m‖ < 1 := by linarith [norm_nonneg (g' 1 0 / g' 1 1)]
    have hm0 : m ≠ 0 := div_ne_zero ha0 hd0
    have hns : ¬ IsScalarGL2 g' := by
      intro hsc; rw [isScalarGL2_iff] at hsc
      have : ‖m‖ = 1 := by simp [m, hsc.1, div_self hd0]
      linarith
    have htr : moebiusTraceSq g' = m + 2 + m⁻¹ := by
      have hdet : g'.det.val = g' 0 0 * g' 1 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hg'0]; ring
      rw [moebiusTraceSq, hdet]; dsimp only [m]; field_simp [ha0, hd0]; ring
    by_cases hreal : ∃ r : ℝ, 0 ≤ r ∧ moebiusTraceSq g' = (r : ℂ)
    · left; obtain ⟨r, hr0, hreq⟩ := hreal; refine ⟨hns, r, ?_, hreq⟩
      by_contra hle
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt4 | rfl
      · linarith [((add_two_add_inv_real_iff_of_ne_zero hm0).mp ⟨r, hr0, hlt4, htr ▸ hreq⟩).1]
      · have hsq0 : (m - 1) ^ 2 / m = 0 := by
          calc (m - 1) ^ 2 / m = (m + 2 + m⁻¹) - 4 := by field_simp [hm0]; ring
            _ = 0 := by rw [← htr]; simpa using sub_eq_zero.mpr hreq
        rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hsq0
        rw [hsq0.resolve_right hm0, norm_one] at hm_lt
        linarith
    · exact Or.inr ⟨hns, hreal⟩
  refine ⟨htype, ?_⟩
  intro u₀ hu₀
  let k₁ : ℝ := ‖g' 0 0 / g' 1 1‖
  let k₂ : ℝ := ‖g' 1 0 / g' 1 1‖
  let ρ : ℝ := k₁ / (1 - k₂)
  have hk2_lt : k₂ < 1 := by linarith [norm_nonneg (g' 0 0 / g' 1 1)]
  have h1k2_pos : 0 < 1 - k₂ := sub_pos.mpr hk2_lt
  have hρ_nonneg : 0 ≤ ρ := div_nonneg (norm_nonneg _) h1k2_pos.le
  have hρ_lt : ρ < 1 := (div_lt_one h1k2_pos).mpr (by linarith)
  let uSeq : ℕ → ℂ := discIterSeq g' u₀
  have hind : ∀ n : ℕ, ‖uSeq n‖ ≤ ρ ^ n * ‖u₀‖ ∧ ‖uSeq n‖ ≤ 1 ∧
      (g' ^ n) • (u₀ : OnePoint ℂ) = (uSeq n : OnePoint ℂ) := by
    intro n
    induction n with
    | zero => simpa [uSeq, discIterSeq] using hu₀
    | succ n ih =>
      rcases ih with ⟨hbound, hle1, hsmul⟩
      have hden_n : g' 1 0 * uSeq n + g' 1 1 ≠ 0 := hden (uSeq n) hle1
      have hden_ratio : 1 - k₂ ≤ ‖(g' 1 0 / g' 1 1) * uSeq n + 1‖ := by
        have hrev := norm_sub_norm_le (1 : ℂ) (-((g' 1 0 / g' 1 1) * uSeq n))
        simp only [norm_one, norm_neg, norm_mul, sub_neg_eq_add, add_comm (1 : ℂ)] at hrev
        linarith [mul_le_of_le_one_right (norm_nonneg (g' 1 0 / g' 1 1)) hle1]
      have hstep_norm : ‖uSeq (n + 1)‖ ≤ ρ * ‖uSeq n‖ := by
        change ‖(g' 0 0 * uSeq n) / (g' 1 0 * uSeq n + g' 1 1)‖ ≤ ρ * ‖uSeq n‖
        have hrew : (g' 0 0 * uSeq n) / (g' 1 0 * uSeq n + g' 1 1) =
            ((g' 0 0 / g' 1 1) * uSeq n) / ((g' 1 0 / g' 1 1) * uSeq n + 1) := by
          field_simp [hd0]
        rw [hrew, norm_div, norm_mul]
        calc k₁ * ‖uSeq n‖ / ‖(g' 1 0 / g' 1 1) * uSeq n + 1‖
            ≤ k₁ * ‖uSeq n‖ / (1 - k₂) :=
              div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                h1k2_pos hden_ratio
          _ = ρ * ‖uSeq n‖ := by dsimp only [ρ]; ring
      have hbound' : ‖uSeq (n + 1)‖ ≤ ρ ^ (n + 1) * ‖u₀‖ := by
        calc ‖uSeq (n + 1)‖ ≤ ρ * ‖uSeq n‖ := hstep_norm
          _ ≤ ρ * (ρ ^ n * ‖u₀‖) := mul_le_mul_of_nonneg_left hbound hρ_nonneg
          _ = ρ ^ (n + 1) * ‖u₀‖ := by rw [pow_succ']; ring
      have hle1' : ‖uSeq (n + 1)‖ ≤ 1 := by
        calc ‖uSeq (n + 1)‖ ≤ ρ ^ (n + 1) * ‖u₀‖ := hbound'
          _ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hρ_nonneg hρ_lt.le) hu₀ (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hsmul' : (g' ^ (n + 1)) • (u₀ : OnePoint ℂ) = (uSeq (n + 1) : OnePoint ℂ) := by
        rw [pow_succ', mul_smul, hsmul, gl2_smul_coe_eq_of_den_ne_zero hden_n, gl2MoebiusEval_def,
          hg'0, add_zero]
        rfl
      exact ⟨hbound', hle1', hsmul'⟩
  have hlim_bound : Tendsto (fun n : ℕ => ρ ^ n * ‖u₀‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const ‖u₀‖
  have hlim_u : Tendsto uSeq atTop (nhds (0 : ℂ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hind n).1) hlim_bound)
  exact (OnePoint.continuous_coe.continuousAt.tendsto.comp hlim_u).congr
    fun n => (hind n).2.2.symm

/-- A Möbius transformation mapping the closed unit disc into the open unit disc is hyperbolic or
loxodromic, has a unique fixed point `z_s` in the open unit disc `𝔻` and a second fixed point
`z_u` outside the closed unit disc, and attracts the entire closed unit disc to `z_s` under
forward iteration. -/
theorem hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc
    {g : GL (Fin 2) ℂ} (hg : MapsClosedDiscIntoOpenDisc g) :
    (IsHyperbolicMoebius g ∨ IsLoxodromicMoebius g) ∧
    ∃ z_s : Complex.UnitDisc,
      g • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) ∧
      (∀ z' : Complex.UnitDisc,
        g • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s) ∧
      (∃ z_u : OnePoint ℂ,
        (∀ w : ℂ, ‖w‖ ≤ 1 → z_u ≠ (w : OnePoint ℂ)) ∧ g • z_u = z_u ∧
        ∀ p : OnePoint ℂ, g • p = p → p = ((z_s : ℂ) : OnePoint ℂ) ∨ p = z_u) ∧
      (∀ z₀ : ℂ, ‖z₀‖ ≤ 1 →
        Tendsto (fun n : ℕ => (g ^ n) • (z₀ : OnePoint ℂ))
          atTop (nhds ((z_s : ℂ) : OnePoint ℂ))) := by
  obtain ⟨z_s, hfix_s, huniq, z_u, hu_out, hfix_u, hfix_all⟩ :=
    exists_fixedPoint_unitDisc_and_outside hg
  let h := discMobiusMatrix (z_s : ℂ) z_s.norm_lt_one
  let g' := h⁻¹ * g * h
  have hg'0 : g' 0 1 = 0 := by
    have hsm : g' • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      simp only [g', mul_smul, h, discMobiusMatrix_smul_zero, hfix_s]
      rw [← discMobiusMatrix_smul_zero z_s.norm_lt_one, inv_smul_smul]
    have h11 : g' 1 1 ≠ 0 := by
      intro h11; rw [OnePoint.smul_some_eq_ite] at hsm; simp [h11] at hsm
    rw [OnePoint.smul_some_eq_ite] at hsm; simpa [h11] using hsm
  have hg'_maps : MapsClosedDiscIntoOpenDisc g' := by
    intro u hu
    obtain ⟨_, h1_norm, h1_smul⟩ := discMobiusMatrix_smul_coe z_s.norm_lt_one hu
    obtain ⟨w, hw_lt, hgw⟩ := hg _ h1_norm
    obtain ⟨_, _, hinv_smul⟩ := discMobiusMatrix_inv_smul_coe z_s.norm_lt_one hw_lt.le
    refine ⟨(w - (z_s : ℂ)) / (1 - starRingEnd ℂ (z_s : ℂ) * w), ?_, ?_⟩
    · have hph := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw_lt z_s.norm_lt_one
      rwa [TauCeti.pseudoHyperbolicExpr_def] at hph
    · change (h⁻¹ * g * h) • (u : OnePoint ℂ) = _
      rw [mul_smul, mul_smul, h1_smul, hgw, hinv_smul]
  obtain ⟨htype', hconv'⟩ := contraction_at_zero_of_mapsClosedDisc hg'_maps hg'0
  have htype : IsHyperbolicMoebius g ∨ IsLoxodromicMoebius g := by
    have hconj_eq : g = h * g' * h⁻¹ := by simp [g', mul_assoc]
    rcases htype' with ⟨hns', r, hr4, hreq⟩ | ⟨hns', hno⟩
    · left; refine ⟨?_, r, hr4, ?_⟩
      · rwa [hconj_eq, isScalarGL2_conj_iff]
      · rwa [hconj_eq, moebiusTraceSq_conj]
    · right; refine ⟨?_, ?_⟩
      · rwa [hconj_eq, isScalarGL2_conj_iff]
      · rwa [hconj_eq, moebiusTraceSq_conj]
  refine ⟨htype, z_s, hfix_s, huniq, ⟨z_u, hu_out, hfix_u, hfix_all⟩, ?_⟩
  intro z₀ hz₀
  obtain ⟨_, hu0_norm, hu0_smul⟩ := discMobiusMatrix_inv_smul_coe z_s.norm_lt_one hz₀
  let u₀ : ℂ := (z₀ - (z_s : ℂ)) / (1 - starRingEnd ℂ (z_s : ℂ) * z₀)
  have hcont_h : Continuous (fun x : OnePoint ℂ => h • x) := continuous_const_smul h
  have hlim : Tendsto (fun n : ℕ => h • ((g' ^ n) • (u₀ : OnePoint ℂ))) atTop
      (nhds (h • ((0 : ℂ) : OnePoint ℂ))) :=
    (hcont_h.tendsto ((0 : ℂ) : OnePoint ℂ)).comp (hconv' u₀ hu0_norm)
  rw [show h • ((0 : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) from
    discMobiusMatrix_smul_zero z_s.norm_lt_one] at hlim
  refine hlim.congr fun n => ?_
  calc h • ((g' ^ n) • (u₀ : OnePoint ℂ))
      = h • ((g' ^ n) • (h⁻¹ • (z₀ : OnePoint ℂ))) := by simp [h, hu0_smul, u₀]
    _ = (h * g' ^ n * h⁻¹) • (z₀ : OnePoint ℂ) := by simp [mul_smul]
    _ = (g ^ n) • (z₀ : OnePoint ℂ) := by rw [conj_pow_unit h g n]

/-- Uniqueness of the attracting fixed point in `𝔻` for a closed-disc contraction. -/
theorem existsUnique_fixedPoint_unitDisc_of_mapsClosedDiscIntoOpenDisc
    {g : GL (Fin 2) ℂ} (hg : MapsClosedDiscIntoOpenDisc g) :
    ∃! z_s : Complex.UnitDisc, g • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) :=
  let ⟨z_s, hfix, huniq, _⟩ := exists_fixedPoint_unitDisc_and_outside hg
  ⟨z_s, hfix, huniq⟩

end Papers.arxiv_2206_01481
