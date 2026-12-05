module

public import PaperLib.Analysis.Complex.UnitDisc.AutomorphismBoundary
public import Papers.arxiv_2207_05274.LinearFractionalClassification
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
public import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion

import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Matrix Representation and Circle Inversion Symmetry for Unit Disc Automorphisms

This module connects `TauCeti.unitDiscAut` to the Möbius action `OnePoint.instGLAction` of
`GL (Fin 2) ℂ` on `OnePoint ℂ` and establishes commutation with unit circle inversion
`OnePoint.unitCircleInversion` used in Proposition 2.11 of Zhen Rong,
*Hypercyclic and mixing composition operators on $H^p$* (`arXiv:2207.05274`, Section 2), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2207_05274.standardDiscAutGL2`, `Papers.arxiv_2207_05274.unitDiscAutMatrix`,
  `Papers.arxiv_2207_05274.unitDiscAutMatrix_eq`:
  representative `GL (Fin 2) ℂ` matrix for `φ : TauCeti.unitDiscAut`.
* `Papers.arxiv_2207_05274.denom_unitDiscAutMatrix_ne_zero`,
  `Papers.arxiv_2207_05274.smul_coe_unitDiscAutMatrix`,
  `Papers.arxiv_2207_05274.unitDiscAut_bijOn_sphere`:
  nonvanishing denominator on `‖z‖ ≤ 1`, compatibility of the `GL (Fin 2) ℂ` action with
  `TauCeti.unitDiscAut.unitDiscAutFormula`, and boundary bijection on `Metric.sphere (0 : ℂ) 1`.
* `Papers.arxiv_2207_05274.smul_eq_of_eqOn_ball`,
  `Papers.arxiv_2207_05274.isIdMobius_unitDiscAutMatrix_iff`,
  `Papers.arxiv_2207_05274.smul_unitDiscAutMatrix_mul`,
  `Papers.arxiv_2207_05274.smul_unitDiscAutMatrix_inv`,
  `Papers.arxiv_2207_05274.smul_unitDiscAutMatrix_pow`:
  uniqueness on `OnePoint ℂ` from action on `Metric.ball (0 : ℂ) 1` and group-action laws.
* `Papers.arxiv_2207_05274.unitCircleInversion_mem_ball_iff`,
  `Papers.arxiv_2207_05274.unitDiscAutMatrix_smul_unitCircleInversion`:
  exterior characterization of `Metric.ball (0 : ℂ) 1` and commutation of every unit disc
  automorphism with `OnePoint.unitCircleInversion`.

## Source correspondence

In `main.tex`:
* Unit disc automorphism boundary bijection (line 335): `unitDiscAut_bijOn_sphere`.
* Unit disc automorphism Möbius representation and reflection symmetry used in Proposition 2.11
  (lines 550–560).
-/

public section

open Complex Filter Metric Set Topology
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2207_05274

/-! ### 1. Matrix Representation of `TauCeti.unitDiscAut` and Compatibility -/

section UnitDiscRep

/-- Canonical matrix in `GL (Fin 2) ℂ` representing
`TauCeti.unitDiscStandardAutomorphismEquiv u a`. -/
noncomputable def standardDiscAutGL2 (u : Circle) (a : Complex.UnitDisc) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(u : ℂ), -(u : ℂ) * (a : ℂ); -starRingEnd ℂ (a : ℂ), 1] (by
      rw [Matrix.det_fin_two_of]
      have ha : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
      have h1 : 1 - (a : ℂ) * starRingEnd ℂ (a : ℂ) ≠ 0 := by
        intro h0
        have hmul : (a : ℂ) * starRingEnd ℂ (a : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        have hnorm : ‖(a : ℂ) * starRingEnd ℂ (a : ℂ)‖ = 1 := by rw [hmul, norm_one]
        rw [norm_mul, Complex.norm_conj, ← sq] at hnorm
        nlinarith [norm_nonneg (a : ℂ)]
      have heq : (u : ℂ) * 1 - (-(u : ℂ) * (a : ℂ)) * (-starRingEnd ℂ (a : ℂ)) =
          (u : ℂ) * (1 - (a : ℂ) * starRingEnd ℂ (a : ℂ)) := by ring
      rw [heq]
      exact mul_ne_zero u.coe_ne_zero h1)

/-- Explicit matrix entries of `standardDiscAutGL2 u a`. -/
@[simp]
theorem coe_standardDiscAutGL2 (u : Circle) (a : Complex.UnitDisc) :
    (standardDiscAutGL2 u a : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(u : ℂ), -(u : ℂ) * (a : ℂ); -starRingEnd ℂ (a : ℂ), 1] := by
  delta standardDiscAutGL2
  rfl

/-- Representative `GL (Fin 2) ℂ` matrix chosen for an automorphism `φ : TauCeti.unitDiscAut`. -/
noncomputable def unitDiscAutMatrix (φ : TauCeti.unitDiscAut) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  standardDiscAutGL2 (TauCeti.unitDiscAutEquivProd φ).1 (TauCeti.unitDiscAutEquivProd φ).2

/-- Definitional unfolding lemma for `unitDiscAutMatrix`. -/
theorem unitDiscAutMatrix_def (φ : TauCeti.unitDiscAut) :
    unitDiscAutMatrix φ =
      standardDiscAutGL2 (TauCeti.unitDiscAutEquivProd φ).1
        (TauCeti.unitDiscAutEquivProd φ).2 := by
  delta unitDiscAutMatrix
  rfl

/-- Parameter witness relating `φ : TauCeti.unitDiscAut` and `unitDiscAutMatrix φ`. -/
lemma unitDiscAutMatrix_eq (φ : TauCeti.unitDiscAut) :
    ∃ (u : Circle) (a : Complex.UnitDisc),
      (φ : Equiv.Perm Complex.UnitDisc) = TauCeti.unitDiscStandardAutomorphismEquiv u a ∧
      unitDiscAutMatrix φ = standardDiscAutGL2 u a :=
  ⟨(TauCeti.unitDiscAutEquivProd φ).1, (TauCeti.unitDiscAutEquivProd φ).2,
    TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl, unitDiscAutMatrix_def φ⟩

/-- Nonvanishing of the denominator of `unitDiscAutMatrix φ` on the closed unit disc
`‖z‖ ≤ 1`. -/
lemma denom_unitDiscAutMatrix_ne_zero (φ : TauCeti.unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (unitDiscAutMatrix φ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
      (unitDiscAutMatrix φ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
  obtain ⟨u, a, _, hM⟩ := unitDiscAutMatrix_eq φ
  rw [hM, coe_standardDiscAutGL2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  intro h0
  have heq : 1 = starRingEnd ℂ (a : ℂ) * z := by linear_combination h0
  have hnorm : (1 : ℝ) = ‖starRingEnd ℂ (a : ℂ) * z‖ := by
    simpa using congrArg norm heq
  rw [norm_mul, Complex.norm_conj] at hnorm
  have ha : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hle : ‖(a : ℂ)‖ * ‖z‖ ≤ ‖(a : ℂ)‖ * 1 :=
    mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  linarith

/-- On `‖z‖ ≤ 1`, `(unitDiscAutMatrix φ) • (z : OnePoint ℂ)` equals
`↑(TauCeti.unitDiscAut.unitDiscAutFormula φ z)`. -/
theorem smul_coe_unitDiscAutMatrix (φ : TauCeti.unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (unitDiscAutMatrix φ) • (z : OnePoint ℂ) = ↑(TauCeti.unitDiscAut.unitDiscAutFormula φ z) := by
  have hden := denom_unitDiscAutMatrix_ne_zero φ hz
  rw [OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hden),
    OnePoint.coe_eq_coe, TauCeti.unitDiscAut.unitDiscAutFormula_apply, unitDiscAutMatrix_def,
    coe_standardDiscAutGL2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Every `φ : TauCeti.unitDiscAut` maps the unit circle `Metric.sphere (0 : ℂ) 1` bijectively
onto itself (line 335 of `arXiv:2207.05274`). -/
theorem unitDiscAut_bijOn_sphere (φ : TauCeti.unitDiscAut) :
    Set.BijOn (TauCeti.unitDiscAut.unitDiscAutFormula φ)
      (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) :=
  TauCeti.unitDiscAut.bijOn_unitDiscAutFormula_sphere φ

/-- Two `GL (Fin 2) ℂ` matrices whose Möbius actions agree on `Metric.ball (0 : ℂ) 1` induce the
exact same action on `OnePoint ℂ`. -/
theorem smul_eq_of_eqOn_ball {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, M₁ • (z : OnePoint ℂ) = M₂ • (z : OnePoint ℂ)) :
    ∀ x : OnePoint ℂ, M₁ • x = M₂ • x := by
  let D := M₁⁻¹ * M₂
  have hfix : ∀ z ∈ Metric.ball (0 : ℂ) 1, D • (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
    intro z hz
    dsimp only [D]
    rw [mul_smul, ← h z hz, inv_smul_smul]
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (D : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z + (D : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        z * ((D : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
          (D : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
    intro z hz
    have hsm := hfix z hz
    rw [OnePoint.smul_some_eq_ite] at hsm
    by_cases hden : (D : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
        (D : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hden hne)] at hsm
      exact absurd hsm.symm (OnePoint.coe_ne_infty z)
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hden), OnePoint.coe_eq_coe] at hsm
      exact (div_eq_iff hden).mp hsm
  have heq0 := hrel 0 (by simp)
  have heq1 := hrel (1 / 2) (by norm_num [Metric.mem_ball])
  have heq2 := hrel (-1 / 2) (by norm_num [Metric.mem_ball])
  have hb0 : (D : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    simpa using heq0
  have hc0 : (D : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    linear_combination -2 * (heq1 + heq2) + 4 * heq0
  have had : (D : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (D : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    linear_combination 2 * heq1 - 2 * heq0 + (1 / 2 : ℂ) * hc0
  have hid : IsIdMobius D := (isIdMobius_iff D).mpr ⟨hb0, hc0, had⟩
  intro x
  have hx : D • x = x := congrFun ((isIdMobius_def D).mp hid) x
  dsimp only [D] at hx
  rw [mul_smul] at hx
  have hx' := congrArg (fun y : OnePoint ℂ ↦ M₁ • y) hx
  rw [smul_inv_smul] at hx'
  exact hx'.symm

/-- `IsIdMobius (unitDiscAutMatrix φ)` if and only if `φ = 1`. -/
theorem isIdMobius_unitDiscAutMatrix_iff (φ : TauCeti.unitDiscAut) :
    IsIdMobius (unitDiscAutMatrix φ) ↔ φ = 1 := by
  constructor
  · intro hid
    ext z
    have h1 := congrFun ((isIdMobius_def _).mp hid) ((z : ℂ) : OnePoint ℂ)
    rw [id_eq, smul_coe_unitDiscAutMatrix φ (le_of_lt z.norm_lt_one),
      TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc, OnePoint.coe_eq_coe] at h1
    exact h1
  · rintro rfl
    rw [isIdMobius_def]
    funext x
    rw [id_eq]
    have hact : unitDiscAutMatrix 1 • x = (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) • x := by
      refine smul_eq_of_eqOn_ball (fun z hz ↦ ?_) x
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      rw [smul_coe_unitDiscAutMatrix 1 hz1, TauCeti.unitDiscAut.unitDiscAutFormula_one, one_smul]
    simpa using hact

/-- Multiplicativity of the `OnePoint ℂ` action for `unitDiscAutMatrix`. -/
theorem smul_unitDiscAutMatrix_mul (φ ψ : TauCeti.unitDiscAut) (x : OnePoint ℂ) :
    (unitDiscAutMatrix (φ * ψ)) • x = (unitDiscAutMatrix φ * unitDiscAutMatrix ψ) • x := by
  refine smul_eq_of_eqOn_ball (fun z hz ↦ ?_) x
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hψ_ball : TauCeti.unitDiscAut.unitDiscAutFormula ψ z ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball ψ hz
  have hψ1 : ‖TauCeti.unitDiscAut.unitDiscAutFormula ψ z‖ ≤ 1 :=
    (mem_ball_zero_iff.mp hψ_ball).le
  rw [smul_coe_unitDiscAutMatrix (φ * ψ) hz1,
    TauCeti.unitDiscAut.unitDiscAutFormula_mul φ ψ hz_cl, mul_smul,
    smul_coe_unitDiscAutMatrix ψ hz1, smul_coe_unitDiscAutMatrix φ hψ1]

/-- Inversion compatibility of the `OnePoint ℂ` action for `unitDiscAutMatrix`. -/
theorem smul_unitDiscAutMatrix_inv (φ : TauCeti.unitDiscAut) (x : OnePoint ℂ) :
    (unitDiscAutMatrix φ⁻¹) • x = (unitDiscAutMatrix φ)⁻¹ • x := by
  refine smul_eq_of_eqOn_ball (fun z hz ↦ ?_) x
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hinv_ball : TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹ z ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ⁻¹ hz
  have hinv1 : ‖TauCeti.unitDiscAut.unitDiscAutFormula φ⁻¹ z‖ ≤ 1 :=
    (mem_ball_zero_iff.mp hinv_ball).le
  apply eq_inv_smul_iff.mpr
  rw [smul_coe_unitDiscAutMatrix φ⁻¹ hz1, smul_coe_unitDiscAutMatrix φ hinv1,
    TauCeti.unitDiscAut.unitDiscAutFormula_apply_inv φ hz_cl]

/-- Power compatibility of the `OnePoint ℂ` action for `unitDiscAutMatrix`. -/
theorem smul_unitDiscAutMatrix_pow (φ : TauCeti.unitDiscAut) (n : ℕ) (x : OnePoint ℂ) :
    (unitDiscAutMatrix (φ ^ n)) • x =
      (fun y : OnePoint ℂ ↦ (unitDiscAutMatrix φ) • y)^[n] x := by
  induction n with
  | zero =>
      have hid : IsIdMobius (unitDiscAutMatrix 1) := (isIdMobius_unitDiscAutMatrix_iff 1).mpr rfl
      simpa using congrFun ((isIdMobius_def _).mp hid) x
  | succ n ih =>
      rw [pow_succ', smul_unitDiscAutMatrix_mul, mul_smul, ih, Function.iterate_succ_apply']

end UnitDiscRep

/-! ### 2. Inversion Across the Unit Circle -/

section CircleInversion

/-- Exterior characterization of `Metric.ball (0 : ℂ) 1` via `OnePoint.unitCircleInversion`. -/
lemma unitCircleInversion_mem_ball_iff (x : OnePoint ℂ) :
    (∃ z : ℂ, ‖z‖ < 1 ∧ x = (z : ℂ)) ↔
      (OnePoint.unitCircleInversion x = OnePoint.infty ∨
        ∃ w : ℂ, 1 < ‖w‖ ∧ OnePoint.unitCircleInversion x = (w : ℂ)) := by
  cases x with
  | infty =>
      simp [OnePoint.unitCircleInversion_infty]
  | coe z =>
      by_cases hz : z = 0
      · subst hz
        simp [OnePoint.unitCircleInversion_zero]
      · simp only [OnePoint.unitCircleInversion_coe hz, OnePoint.coe_eq_coe, exists_eq_right',
          OnePoint.coe_ne_infty, false_or, norm_inv, Complex.norm_conj]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).symm

private noncomputable def unitInversionGL2 : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

private lemma coe_unitInversionGL2 :
    (unitInversionGL2 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] := by
  delta unitInversionGL2
  rfl

private lemma unitCircleInversion_eq_smul_map (x : OnePoint ℂ) :
    OnePoint.unitCircleInversion x = unitInversionGL2 • OnePoint.map (starRingEnd ℂ) x := by
  cases x with
  | infty =>
      simp [OnePoint.unitCircleInversion_infty, coe_unitInversionGL2, OnePoint.smul_infty_eq_ite]
  | coe z =>
      by_cases hz : z = 0
      · subst hz
        simp [OnePoint.unitCircleInversion_zero, coe_unitInversionGL2, OnePoint.smul_some_eq_ite]
      · simp [OnePoint.unitCircleInversion_coe hz, coe_unitInversionGL2, OnePoint.smul_some_eq_ite,
          hz, one_div]

/-- Every unit disc automorphism commutes with `OnePoint.unitCircleInversion` on `OnePoint ℂ`. -/
theorem unitDiscAutMatrix_smul_unitCircleInversion (φ : TauCeti.unitDiscAut) (x : OnePoint ℂ) :
    (unitDiscAutMatrix φ) • (OnePoint.unitCircleInversion x) =
      OnePoint.unitCircleInversion ((unitDiscAutMatrix φ) • x) := by
  obtain ⟨u, a, _, hM⟩ := unitDiscAutMatrix_eq φ
  rw [hM, unitCircleInversion_eq_smul_map, unitCircleInversion_eq_smul_map,
    OnePoint.map_smul (starRingEnd ℂ), ← mul_smul, ← mul_smul]
  let uUnit : ℂˣ := Units.mk0 (u : ℂ) u.coe_ne_zero
  have hmat : standardDiscAutGL2 u a * unitInversionGL2 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) uUnit *
        (unitInversionGL2 * (standardDiscAutGL2 u a).map (starRingEnd ℂ)) := by
    have hu_conj : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_unitInversionGL2, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two, uUnit, ← mul_assoc, hu_conj]
  rw [hmat, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

end CircleInversion

end Papers.arxiv_2207_05274
