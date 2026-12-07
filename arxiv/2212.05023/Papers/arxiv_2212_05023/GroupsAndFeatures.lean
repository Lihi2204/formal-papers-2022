/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Suk, Pim de Haan, Phillip Lippe,
   Christoph Brune, Jelmer M. Wolterink, "Mesh Neural Networks for SE(3)-Equivariant
   Hemodynamics Estimation on the Artery Wall", arXiv:2212.05023 (v2),
   https://arxiv.org/abs/2212.05023, DOI: https://doi.org/10.1016/j.compbiomed.2024.108328.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Symmetry Groups, Representations, and Hemodynamic Wall Shear Stress

Foundational Euclidean symmetry groups (`SO(2)`, `SO(3)`, `SE(3)`), their representations on
matrix and multi-step vector spaces, and the wall shear stress (WSS) operator for
arXiv:2212.05023v2.

## Main declarations

- `Papers.«arxiv-2212.05023».SO3`, `SO2`, `so2ToSO3`, `mem_range_so2ToSO3_iff`: 3D and 2D
  special orthogonal groups and the subgroup embedding fixing the z-axis.
- `Papers.«arxiv-2212.05023».SE3`, `se3RotHom`, `se3Trans`, `mkSE3`, `extendToSE3`: orientation-
  preserving Euclidean rigid motions and translation-invariant representation extensions.
- `Papers.«arxiv-2212.05023».so3ConjRep`, `symmMatrix3EquivFin6`, `timeSeriesVecRep`:
  matrix conjugation representation, symmetric 3x3 compression, and transient output space.
- `Papers.«arxiv-2212.05023».perpProj`, `wallShearStress`, `wallShearStress_se3_equivariant`:
  tangential projection and `SE(3)`-equivariance of wall shear stress.

## Source correspondence

- `content/datasets.tex` (Blood-flow simulation, Eqs. for Navier-Stokes and `\tau`).
- `content/method.tex` (`subsec:features`, `subsec:output`, `prop:equivariance`).
- `appendix/proof.tex` (restriction `\rho|_{SO(2)}`, orthogonal `SO(3)` representations, and
  matrix conjugation `\rho(g)(m) = g m g^T`).
-/

public section

namespace Papers.arxiv_2212_05023

noncomputable section

open Matrix

/-- Ambient three-dimensional Euclidean space `ℝ³`. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Local two-dimensional tangent space `ℝ²`. -/
abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The 3D special orthogonal group `SO(3)`. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The 2D special orthogonal group `SO(2)`. -/
abbrev SO2 : Type := Matrix.specialOrthogonalGroup (Fin 2) ℝ

/-- The standard ambient z-axis unit vector `(0, 0, 1) ∈ ℝ³`. -/
def e3 : Euc3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

@[simp]
theorem e3_apply (i : Fin 3) : e3 i = if i = 2 then 1 else 0 := by
  rw [e3, EuclideanSpace.single]
  fin_cases i <;> simp

@[simp]
theorem norm_e3 : ‖e3‖ = 1 := by
  simp [e3, PiLp.norm_single]

/-- The group homomorphism from `SO(3)` to linear isometry equivalences of `ℝ³`. -/
def so3ToLinearIsometryEquiv : SO3 →* (Euc3 ≃ₗᵢ[ℝ] Euc3) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.comp
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- The action of `R ∈ SO(3)` on `v ∈ ℝ³` by matrix-vector multiplication. -/
def so3Act (R : SO3) (v : Euc3) : Euc3 :=
  so3ToLinearIsometryEquiv R v

theorem so3Act_eq (R : SO3) (v : Euc3) : so3Act R v = so3ToLinearIsometryEquiv R v := by
  rw [so3Act]

theorem so3Act_def (R : SO3) (v : Euc3) :
    so3Act R v = WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) := by
  rw [so3Act_eq, so3ToLinearIsometryEquiv, MonoidHom.comp_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

@[simp]
theorem so3Act_ofLp (R : SO3) (v : Euc3) :
    (so3Act R v).ofLp = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp := by
  rw [so3Act_def]

@[simp]
theorem so3Act_one (v : Euc3) : so3Act 1 v = v := by rw [so3Act_eq, map_one]; rfl

@[simp]
theorem so3Act_mul (R₁ R₂ : SO3) (v : Euc3) :
    so3Act (R₁ * R₂) v = so3Act R₁ (so3Act R₂ v) := by
  rw [so3Act_eq, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← so3Act_eq,
    ← so3Act_eq]

@[simp]
theorem so3Act_inv_cancel (R : SO3) (v : Euc3) : so3Act R⁻¹ (so3Act R v) = v := by
  rw [← so3Act_mul, inv_mul_cancel, so3Act_one]

@[simp]
theorem so3Act_cancel_inv (R : SO3) (v : Euc3) : so3Act R (so3Act R⁻¹ v) = v := by
  rw [← so3Act_mul, mul_inv_cancel, so3Act_one]

@[simp]
theorem norm_so3Act (R : SO3) (v : Euc3) : ‖so3Act R v‖ = ‖v‖ := by
  rw [so3Act_eq]; exact (so3ToLinearIsometryEquiv R).norm_map v

@[simp]
theorem inner_so3Act (R : SO3) (u v : Euc3) :
    inner ℝ (so3Act R u) (so3Act R v) = inner ℝ u v := by
  rw [so3Act_eq, so3Act_eq]; exact (so3ToLinearIsometryEquiv R).inner_map_map u v

@[simp]
theorem dist_so3Act (R : SO3) (u v : Euc3) :
    dist (so3Act R u) (so3Act R v) = dist u v := by
  rw [so3Act_eq, so3Act_eq]; exact (so3ToLinearIsometryEquiv R).dist_map u v

@[simp]
theorem so3Act_zero (R : SO3) : so3Act R 0 = 0 := by rw [so3Act_eq, map_zero]

@[simp]
theorem so3Act_add (R : SO3) (u v : Euc3) : so3Act R (u + v) = so3Act R u + so3Act R v := by
  rw [so3Act_eq, so3Act_eq, so3Act_eq]; exact map_add (so3ToLinearIsometryEquiv R) u v

@[simp]
theorem so3Act_sub (R : SO3) (u v : Euc3) : so3Act R (u - v) = so3Act R u - so3Act R v := by
  rw [so3Act_eq, so3Act_eq, so3Act_eq]; exact map_sub (so3ToLinearIsometryEquiv R) u v

@[simp]
theorem so3Act_smul (R : SO3) (c : ℝ) (v : Euc3) : so3Act R (c • v) = c • so3Act R v := by
  rw [so3Act_eq, so3Act_eq]; exact map_smul (so3ToLinearIsometryEquiv R) c v

theorem so3Act_injective (R : SO3) : Function.Injective (so3Act R) := by
  intro u v huv
  rw [so3Act_eq, so3Act_eq] at huv
  exact (so3ToLinearIsometryEquiv R).injective huv

@[simp]
theorem so3Act_inj {R : SO3} {u v : Euc3} : so3Act R u = so3Act R v ↔ u = v :=
  (so3Act_injective R).eq_iff

@[simp]
theorem so3ToLinearIsometryEquiv_det (R : SO3) :
    LinearMap.det (so3ToLinearIsometryEquiv R).toLinearIsometry.toLinearMap = 1 := by
  rw [so3ToLinearIsometryEquiv, MonoidHom.comp_apply,
    Matrix.UnitaryGroup.det_toLinearIsometryEquiv]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp R.prop).2

theorem so3ToLinearIsometryEquiv_injective :
    Function.Injective so3ToLinearIsometryEquiv := by
  intro R₁ R₂ h
  rw [so3ToLinearIsometryEquiv, MonoidHom.comp_apply, MonoidHom.comp_apply] at h
  exact Submonoid.inclusion_injective Matrix.specialUnitaryGroup_le_unitaryGroup
    (Matrix.UnitaryGroup.toLinearIsometryEquiv_injective h)

/-- Every linear isometry equivalence of `ℝ³` with determinant `1` arises from a unique
matrix in `SO(3)`. -/
theorem exists_so3_of_linearIsometryEquiv_det_one (f : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hf : LinearMap.det f.toLinearIsometry.toLinearMap = 1) :
    ∃! R : SO3, so3ToLinearIsometryEquiv R = f := by
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective f
  have hdet : (U : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    rw [← Matrix.UnitaryGroup.det_toLinearIsometryEquiv U, hU, hf]
  refine ⟨⟨U.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨U.2, hdet⟩⟩,
    hU, fun R hR ↦ so3ToLinearIsometryEquiv_injective (hR.trans hU.symm)⟩

/-- The standard defining 3D representation of `SO(3)` on `ℝ³`. -/
def so3StdRep : Representation ℝ SO3 Euc3 where
  toFun R := (so3ToLinearIsometryEquiv R).toLinearEquiv.toLinearMap
  map_one' := by ext v i; simp
  map_mul' R₁ R₂ := by ext v i; simp [so3ToLinearIsometryEquiv]

@[simp]
theorem so3StdRep_apply (R : SO3) (v : Euc3) : so3StdRep R v = so3Act R v := by
  rw [so3StdRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- The group homomorphism from `SO(2)` to linear isometry equivalences of `ℝ²`. -/
def so2ToLinearIsometryEquiv : SO2 →* (Euc2 ≃ₗᵢ[ℝ] Euc2) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.comp
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- The action of `h ∈ SO(2)` on `v ∈ ℝ²` by matrix-vector multiplication. -/
def so2Act (h : SO2) (v : Euc2) : Euc2 :=
  so2ToLinearIsometryEquiv h v

theorem so2Act_eq (h : SO2) (v : Euc2) : so2Act h v = so2ToLinearIsometryEquiv h v := by
  rw [so2Act]

theorem so2Act_def (h : SO2) (v : Euc2) :
    so2Act h v = WithLp.toLp 2 ((h : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) := by
  rw [so2Act_eq, so2ToLinearIsometryEquiv, MonoidHom.comp_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

@[simp]
theorem so2Act_ofLp (h : SO2) (v : Euc2) :
    (so2Act h v).ofLp = (h : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp := by
  rw [so2Act_def]

@[simp]
theorem so2Act_one (v : Euc2) : so2Act 1 v = v := by rw [so2Act_eq, map_one]; rfl

@[simp]
theorem so2Act_mul (h₁ h₂ : SO2) (v : Euc2) :
    so2Act (h₁ * h₂) v = so2Act h₁ (so2Act h₂ v) := by
  rw [so2Act_eq, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← so2Act_eq,
    ← so2Act_eq]

@[simp]
theorem so2Act_inv_cancel (h : SO2) (v : Euc2) : so2Act h⁻¹ (so2Act h v) = v := by
  rw [← so2Act_mul, inv_mul_cancel, so2Act_one]

@[simp]
theorem so2Act_cancel_inv (h : SO2) (v : Euc2) : so2Act h (so2Act h⁻¹ v) = v := by
  rw [← so2Act_mul, mul_inv_cancel, so2Act_one]

@[simp]
theorem norm_so2Act (h : SO2) (v : Euc2) : ‖so2Act h v‖ = ‖v‖ := by
  rw [so2Act_eq]; exact (so2ToLinearIsometryEquiv h).norm_map v

@[simp]
theorem inner_so2Act (h : SO2) (u v : Euc2) :
    inner ℝ (so2Act h u) (so2Act h v) = inner ℝ u v := by
  rw [so2Act_eq, so2Act_eq]; exact (so2ToLinearIsometryEquiv h).inner_map_map u v

@[simp]
theorem so2Act_zero (h : SO2) : so2Act h 0 = 0 := by rw [so2Act_eq, map_zero]

@[simp]
theorem so2Act_add (h : SO2) (u v : Euc2) : so2Act h (u + v) = so2Act h u + so2Act h v := by
  rw [so2Act_eq, so2Act_eq, so2Act_eq]; exact map_add (so2ToLinearIsometryEquiv h) u v

@[simp]
theorem so2Act_sub (h : SO2) (u v : Euc2) : so2Act h (u - v) = so2Act h u - so2Act h v := by
  rw [so2Act_eq, so2Act_eq, so2Act_eq]; exact map_sub (so2ToLinearIsometryEquiv h) u v

@[simp]
theorem so2Act_smul (h : SO2) (c : ℝ) (v : Euc2) : so2Act h (c • v) = c • so2Act h v := by
  rw [so2Act_eq, so2Act_eq]; exact map_smul (so2ToLinearIsometryEquiv h) c v

theorem so2Act_injective (h : SO2) : Function.Injective (so2Act h) := by
  intro u v huv
  rw [so2Act_eq, so2Act_eq] at huv
  exact (so2ToLinearIsometryEquiv h).injective huv

/-- The standard 2D representation of `SO(2)` on `ℝ²`. -/
def so2StdRep : Representation ℝ SO2 Euc2 where
  toFun h := (so2ToLinearIsometryEquiv h).toLinearEquiv.toLinearMap
  map_one' := by ext v i; simp
  map_mul' h₁ h₂ := by ext v i; simp [so2ToLinearIsometryEquiv]

@[simp]
theorem so2StdRep_apply (h : SO2) (v : Euc2) : so2StdRep h v = so2Act h v := by
  rw [so2StdRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- Block-diagonal 3x3 matrix embedding a 2x2 matrix in the xy-plane while fixing the z-axis. -/
private def embed2x2Matrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, 1]

private lemma embed2x2Matrix_one : embed2x2Matrix (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed2x2Matrix]

private lemma embed2x2Matrix_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    embed2x2Matrix (A * B) = embed2x2Matrix A * embed2x2Matrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed2x2Matrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma embed2x2Matrix_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed2x2Matrix A)ᵀ = embed2x2Matrix Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed2x2Matrix]

private lemma embed2x2Matrix_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed2x2Matrix A).det = A.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [embed2x2Matrix]

/-- The subgroup embedding `SO(2) ↪ SO(3)` leaving the z-axis invariant. -/
def so2ToSO3 : SO2 →* SO3 where
  toFun h := ⟨embed2x2Matrix h.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨by
    rw [Matrix.mem_orthogonalGroup_iff, embed2x2Matrix_transpose, ← embed2x2Matrix_mul]
    have horth : h.1 * h.1ᵀ = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff] using
        (Matrix.mem_specialOrthogonalGroup_iff.mp h.prop).1
    rw [horth, embed2x2Matrix_one],
    by
      rw [embed2x2Matrix_det]
      exact (Matrix.mem_specialOrthogonalGroup_iff.mp h.prop).2⟩⟩
  map_one' := Subtype.ext embed2x2Matrix_one
  map_mul' h₁ h₂ := Subtype.ext (embed2x2Matrix_mul h₁.1 h₂.1)

@[simp]
theorem coe_so2ToSO3 (h : SO2) :
    (so2ToSO3 h : Matrix (Fin 3) (Fin 3) ℝ) =
      !![h.1 0 0, h.1 0 1, 0; h.1 1 0, h.1 1 1, 0; 0, 0, 1] := by
  rw [so2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

theorem so2ToSO3_injective : Function.Injective so2ToSO3 := by
  intro h₁ h₂ h
  ext i j
  have hmat := congrArg (fun x : SO3 ↦ (x : Matrix (Fin 3) (Fin 3) ℝ) i.castSucc j.castSucc) h
  fin_cases i <;> fin_cases j <;> simpa [coe_so2ToSO3] using hmat

@[simp]
theorem so3Act_so2ToSO3_e3 (h : SO2) : so3Act (so2ToSO3 h) e3 = e3 := by
  ext i
  change (so3Act (so2ToSO3 h) e3).ofLp i = e3.ofLp i
  rw [so3Act_ofLp]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Orthogonal projection of a 3D vector onto the horizontal `xy`-plane `ℝ²`. -/
def proj2 (v : Euc3) : Euc2 :=
  WithLp.toLp 2 ![v 0, v 1]

@[simp]
theorem proj2_apply (v : Euc3) (i : Fin 2) : proj2 v i = v i.castSucc := by
  rw [proj2]
  fin_cases i <;> rfl

@[simp]
theorem proj2_add (u v : Euc3) : proj2 (u + v) = proj2 u + proj2 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem proj2_sub (u v : Euc3) : proj2 (u - v) = proj2 u - proj2 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem proj2_smul (c : ℝ) (v : Euc3) : proj2 (c • v) = c • proj2 v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem proj2_so3Act_so2ToSO3 (h : SO2) (v : Euc3) :
    proj2 (so3Act (so2ToSO3 h) v) = so2Act h (proj2 v) := by
  ext i
  rw [proj2_apply]
  change (so3Act (so2ToSO3 h) v).ofLp i.castSucc = (so2Act h (proj2 v)).ofLp i
  rw [so3Act_ofLp, so2Act_ofLp]
  fin_cases i <;>
    simp [coe_so2ToSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]

/-- An element of `SO(3)` lies in the embedded `SO(2)` subgroup iff it fixes the z-axis `e3`. -/
theorem mem_range_so2ToSO3_iff {R : SO3} :
    R ∈ Set.range so2ToSO3 ↔ so3Act R e3 = e3 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact so3Act_so2ToSO3_e3 h
  · intro hfix
    have hcol : ∀ i : Fin 3, (R : Matrix (Fin 3) (Fin 3) ℝ) i 2 = if i = 2 then 1 else 0 := by
      intro i
      have hi := congrArg (fun v : Euc3 ↦ v i) hfix
      change (so3Act R e3).ofLp i = e3 i at hi
      rw [so3Act_ofLp] at hi
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
    have hR22 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by simpa using hcol 2
    have hR02 : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by simpa using hcol 0
    have hR12 : (R : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by simpa using hcol 1
    have hRspec := Matrix.mem_specialOrthogonalGroup_iff.mp R.prop
    have horth : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff] using hRspec.1
    have hrow2 :
        (R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 +
          (R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 +
          (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2 = 1 := by
      have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) horth
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h22
    rw [hR22] at hrow2
    have hR20 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by
      have hle : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hR21 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
      have hle : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 0)]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(R : Matrix (Fin 3) (Fin 3) ℝ) 0 0, (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1;
        (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0, (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1]
    have hA_orth : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      have hij := congrArg
        (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i.castSucc j.castSucc) horth
      fin_cases i <;> fin_cases j <;>
        simpa [A, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hR02, hR12] using hij
    have hA_det : A.det = 1 := by
      have hdet := hRspec.2
      rw [Matrix.det_fin_three] at hdet
      rw [Matrix.det_fin_two]
      simpa [A, hR02, hR12, hR20, hR21, hR22] using hdet
    refine ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hA_orth, hA_det⟩⟩, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_so2ToSO3, A, hR02, hR12, hR20, hR21, hR22]

/-- Restriction of an `SO(3)` representation `ρ` to the z-axis stabilizer `SO(2) ⊂ SO(3)`. -/
def restrictSO2 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) : Representation ℝ SO2 W :=
  ρ.comp so2ToSO3

@[simp]
theorem restrictSO2_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) (h : SO2) (w : W) :
    restrictSO2 ρ h w = ρ (so2ToSO3 h) w := by
  rw [restrictSO2, MonoidHom.comp_apply]

/-- The special Euclidean group `SE(3)` as the subgroup of orientation-preserving affine
isometry equivalences of `ℝ³`. -/
def se3Subgroup : Subgroup (Euc3 ≃ᵃⁱ[ℝ] Euc3) where
  carrier := { g | LinearMap.det (g.linear : Euc3 →ₗ[ℝ] Euc3) = 1 }
  mul_mem' {a b} ha hb := by
    change LinearMap.det ((a * b).linear : Euc3 →ₗ[ℝ] Euc3) = 1
    have hlin : ((a * b).linear : Euc3 →ₗ[ℝ] Euc3) =
        (a.linear : Euc3 →ₗ[ℝ] Euc3).comp (b.linear : Euc3 →ₗ[ℝ] Euc3) := by
      ext v
      rfl
    rw [Set.mem_ofPred_eq] at ha hb
    rw [hlin, LinearMap.det_comp, ha, hb, mul_one]
  one_mem' := by
    change LinearMap.det ((1 : Euc3 ≃ᵃⁱ[ℝ] Euc3).linear : Euc3 →ₗ[ℝ] Euc3) = 1
    have hlin : ((1 : Euc3 ≃ᵃⁱ[ℝ] Euc3).linear : Euc3 →ₗ[ℝ] Euc3) = LinearMap.id := by
      ext v; rfl
    rw [hlin, LinearMap.det_id]
  inv_mem' {a} ha := by
    change LinearMap.det ((a⁻¹).linear : Euc3 →ₗ[ℝ] Euc3) = 1
    have hcomp : (a.linear : Euc3 →ₗ[ℝ] Euc3).comp ((a⁻¹).linear : Euc3 →ₗ[ℝ] Euc3) =
        LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      change a.linear (a⁻¹.linear v) = v
      have h1 : a⁻¹.linear v +ᵥ a⁻¹ (0 : Euc3) = a⁻¹ v := by
        have h := (a⁻¹).map_vadd (0 : Euc3) v
        rw [vadd_eq_add, add_zero] at h
        exact h.symm
      have h2 := a.map_vadd (a⁻¹ (0 : Euc3)) (a⁻¹.linear v)
      have ha1 : ∀ y : Euc3, a (a⁻¹ y) = y := fun y ↦ a.apply_symm_apply y
      rw [h1, ha1 v, ha1 0, vadd_eq_add, add_zero] at h2
      exact h2.symm
    have hmul : LinearMap.det (a.linear : Euc3 →ₗ[ℝ] Euc3) *
        LinearMap.det ((a⁻¹).linear : Euc3 →ₗ[ℝ] Euc3) = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    rw [Set.mem_ofPred_eq] at ha
    rw [ha, one_mul] at hmul
    exact hmul

/-- The special Euclidean group `SE(3)`. -/
abbrev SE3 : Type := se3Subgroup

private lemma se3_det_one (g : SE3) :
    LinearMap.det g.1.linearIsometryEquiv.toLinearIsometry.toLinearMap = 1 := by
  have hlin : g.1.linearIsometryEquiv.toLinearIsometry.toLinearMap =
      (g.1.linear : Euc3 →ₗ[ℝ] Euc3) := by
    ext v
    rfl
  rw [hlin]
  exact g.2

/-- The rotational part `SE(3) →* SO(3)` of a rigid motion. -/
def se3RotHom : SE3 →* SO3 where
  toFun g := Classical.choose
    (exists_so3_of_linearIsometryEquiv_det_one g.1.linearIsometryEquiv (se3_det_one g)).exists
  map_one' := by
    apply so3ToLinearIsometryEquiv_injective
    have hspec := Classical.choose_spec
      (exists_so3_of_linearIsometryEquiv_det_one (1 : SE3).1.linearIsometryEquiv
        (se3_det_one 1)).exists
    rw [hspec, map_one]
    ext v
    rfl
  map_mul' g₁ g₂ := by
    apply so3ToLinearIsometryEquiv_injective
    have hs := Classical.choose_spec
      (exists_so3_of_linearIsometryEquiv_det_one (g₁ * g₂).1.linearIsometryEquiv
        (se3_det_one (g₁ * g₂))).exists
    have hs₁ := Classical.choose_spec
      (exists_so3_of_linearIsometryEquiv_det_one g₁.1.linearIsometryEquiv
        (se3_det_one g₁)).exists
    have hs₂ := Classical.choose_spec
      (exists_so3_of_linearIsometryEquiv_det_one g₂.1.linearIsometryEquiv
        (se3_det_one g₂)).exists
    rw [hs, map_mul, hs₁, hs₂]
    ext v
    rfl

theorem so3ToLinearIsometryEquiv_se3RotHom (g : SE3) :
    so3ToLinearIsometryEquiv (se3RotHom g) = g.1.linearIsometryEquiv :=
  Classical.choose_spec
    (exists_so3_of_linearIsometryEquiv_det_one g.1.linearIsometryEquiv (se3_det_one g)).exists

/-- The translation part `g(0)` of a rigid motion `g ∈ SE(3)`. -/
def se3Trans (g : SE3) : Euc3 :=
  g.1 0

private lemma mkSE3_affine_proof (r : SO3) (t x : Euc3) :
    so3Act r x + t = so3ToLinearIsometryEquiv r (x -ᵥ 0) +ᵥ (so3Act r 0 + t) := by
  have h0 : so3Act r 0 = 0 := map_zero (so3ToLinearIsometryEquiv r)
  rw [vsub_eq_sub, sub_zero, vadd_eq_add, h0, zero_add]
  rfl

/-- Construct an `SE(3)` rigid motion `x ↦ r x + t` from a rotation `r ∈ SO(3)` and
translation `t ∈ ℝ³`. -/
def mkSE3 (r : SO3) (t : Euc3) : SE3 :=
  ⟨AffineIsometryEquiv.mk' (fun x ↦ so3Act r x + t) (so3ToLinearIsometryEquiv r) 0
    (mkSE3_affine_proof r t), by
    change LinearMap.det ((AffineIsometryEquiv.mk' (fun x ↦ so3Act r x + t)
      (so3ToLinearIsometryEquiv r) 0 (mkSE3_affine_proof r t)).linear : Euc3 →ₗ[ℝ] Euc3) = 1
    have hlin : ((AffineIsometryEquiv.mk' (fun x ↦ so3Act r x + t)
        (so3ToLinearIsometryEquiv r) 0 (mkSE3_affine_proof r t)).linear : Euc3 →ₗ[ℝ] Euc3) =
        (so3ToLinearIsometryEquiv r).toLinearIsometry.toLinearMap := by
      ext v
      rfl
    rw [hlin, so3ToLinearIsometryEquiv_det]⟩

@[simp]
theorem mkSE3_apply (r : SO3) (t x : Euc3) : (mkSE3 r t).1 x = so3Act r x + t := by
  rw [mkSE3]
  rfl

@[simp]
theorem se3RotHom_mkSE3 (r : SO3) (t : Euc3) : se3RotHom (mkSE3 r t) = r := by
  apply so3ToLinearIsometryEquiv_injective
  rw [so3ToLinearIsometryEquiv_se3RotHom]
  ext v
  rw [mkSE3]
  rfl

@[simp]
theorem se3Trans_mkSE3 (r : SO3) (t : Euc3) : se3Trans (mkSE3 r t) = t := by
  rw [se3Trans, mkSE3_apply]
  have h0 : so3Act r 0 = 0 := map_zero (so3ToLinearIsometryEquiv r)
  rw [h0, zero_add]

theorem se3_apply_eq (g : SE3) (x : Euc3) :
    g.1 x = so3Act (se3RotHom g) x + se3Trans g := by
  have h := g.1.map_vadd 0 x
  have h0 : x +ᵥ (0 : Euc3) = x := by rw [vadd_eq_add, add_zero]
  have hr : g.1.linearIsometryEquiv x +ᵥ g.1 0 = g.1.linearIsometryEquiv x + g.1 0 := rfl
  rw [h0, hr] at h
  have hlin : g.1.linearIsometryEquiv x = so3Act (se3RotHom g) x := by
    have hs := congrArg (fun e : Euc3 ≃ₗᵢ[ℝ] Euc3 ↦ e x) (so3ToLinearIsometryEquiv_se3RotHom g)
    exact hs.symm
  rw [h, hlin, se3Trans]

theorem se3_sub_eq (g : SE3) (x y : Euc3) :
    g.1 x - g.1 y = so3Act (se3RotHom g) (x - y) := by
  rw [se3_apply_eq, se3_apply_eq, add_sub_add_right_eq_sub, ← so3Act_sub]

theorem dist_se3 (g : SE3) (x y : Euc3) : dist (g.1 x) (g.1 y) = dist x y :=
  g.1.dist_map x y

/-- Translation-invariant extension of an `SO(3)` representation to `SE(3)` via
the rotation projection `se3RotHom`. -/
def extendToSE3 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) : Representation ℝ SE3 W :=
  ρ.comp se3RotHom

@[simp]
theorem extendToSE3_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ SO3 W) (g : SE3) (w : W) :
    extendToSE3 ρ g w = ρ (se3RotHom g) w := by
  rw [extendToSE3, MonoidHom.comp_apply]

/-- An orthogonal representation preserves the Euclidean norm of every feature vector. -/
def IsOrthogonalRep {G W : Type*} [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (ρ : Representation ℝ G W) : Prop :=
  ∀ (g : G) (w : W), ‖ρ g w‖ = ‖w‖

theorem isOrthogonalRep_iff {G W : Type*} [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (ρ : Representation ℝ G W) :
    IsOrthogonalRep ρ ↔ ∀ (g : G) (w : W), ‖ρ g w‖ = ‖w‖ := by
  rw [IsOrthogonalRep]

theorem IsOrthogonalRep.norm_map {G W : Type*} [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : Representation ℝ G W} (hρ : IsOrthogonalRep ρ)
    (g : G) (w : W) : ‖ρ g w‖ = ‖w‖ :=
  (isOrthogonalRep_iff ρ).mp hρ g w

theorem isOrthogonalRep_so3StdRep : IsOrthogonalRep so3StdRep :=
  (isOrthogonalRep_iff so3StdRep).mpr fun R v ↦ by rw [so3StdRep_apply, norm_so3Act]

/-- The conjugation representation of `SO(3)` on 3x3 real matrices: `R ↦ (A ↦ R A Rᵀ)`. -/
def so3ConjRep : Representation ℝ SO3 (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun R :=
    { toFun := fun A ↦ (R : Matrix (Fin 3) (Fin 3) ℝ) * A * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by simp }
  map_one' := by
    ext A i j
    simp
  map_mul' R₁ R₂ := by
    ext A i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp,
      Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem so3ConjRep_apply (R : SO3) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3ConjRep R A = (R : Matrix (Fin 3) (Fin 3) ℝ) * A * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rw [so3ConjRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- Conjugation transforms an outer product `u vᵀ` to `(R u)(R v)ᵀ`. -/
theorem so3ConjRep_vecMulVec (R : SO3) (u v : Euc3) :
    so3ConjRep R (Matrix.vecMulVec u.ofLp v.ofLp) =
      Matrix.vecMulVec (so3Act R u).ofLp (so3Act R v).ofLp := by
  rw [so3ConjRep_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    so3Act_ofLp, so3Act_ofLp]

/-- Conjugation by `SO(3)` preserves symmetry of 3x3 matrices. -/
theorem so3ConjRep_isSymm (R : SO3) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (so3ConjRep R A).IsSymm := by
  rw [Matrix.IsSymm, so3ConjRep_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Explicit bijection between symmetric 3x3 real matrices and 6-dimensional coordinate vectors,
witnessing lossless compression of symmetric outer-product features. -/
def symmMatrix3EquivFin6 :
    { A : Matrix (Fin 3) (Fin 3) ℝ // A.IsSymm } ≃ (Fin 6 → ℝ) where
  toFun A := ![A.1 0 0, A.1 0 1, A.1 0 2, A.1 1 1, A.1 1 2, A.1 2 2]
  invFun v :=
    ⟨!![v 0, v 1, v 2; v 1, v 3, v 4; v 2, v 4, v 5], by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have hs := A.2
    have h01 : A.1 1 0 = A.1 0 1 := (hs.apply 1 0).symm
    have h02 : A.1 2 0 = A.1 0 2 := (hs.apply 2 0).symm
    have h12 : A.1 2 1 = A.1 1 2 := (hs.apply 2 1).symm
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12]
  right_inv v := by
    ext k
    fin_cases k <;> rfl

/-- The 27-dimensional representation of `SO(3)` on triples of 3x3 matrices by entrywise
conjugation. -/
def so3Mat3TupleRep : Representation ℝ SO3 (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) where
  toFun R :=
    { toFun := fun f k ↦ so3ConjRep R (f k)
      map_add' := fun f g ↦ by ext k i j; simp only [Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by ext k i j; simp }
  map_one' := by ext f k i j; simp
  map_mul' R₁ R₂ := by
    ext f k i j
    simp [mul_assoc]

@[simp]
theorem so3Mat3TupleRep_apply (R : SO3) (f : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    so3Mat3TupleRep R f k = so3ConjRep R (f k) := by
  rw [so3Mat3TupleRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- Linear equivalence flattening a triple of 3x3 matrices into `ℝ²⁷`. -/
def mat3TupleEquivFin27 : (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) ≃ₗ[ℝ] (Fin 27 → ℝ) where
  toFun f idx := f ⟨idx.1 / 9, by omega⟩ ⟨(idx.1 % 9) / 3, by omega⟩ ⟨idx.1 % 3, by omega⟩
  invFun v k i j := v ⟨9 * k.1 + 3 * i.1 + j.1, by omega⟩
  left_inv f := by
    ext k i j
    have hk : (9 * k.1 + 3 * i.1 + j.1) / 9 = k.1 := by omega
    have hi : ((9 * k.1 + 3 * i.1 + j.1) % 9) / 3 = i.1 := by omega
    have hj : (9 * k.1 + 3 * i.1 + j.1) % 3 = j.1 := by omega
    simp [hk, hi, hj]
  right_inv v := by
    ext idx
    exact congrArg v (Fin.ext (by dsimp; omega))
  map_add' f g := by ext idx; rfl
  map_smul' c f := by ext idx; rfl

/-- The `SO(3)` representation on `T`-step pulsatile 3D vector fields `Fin T → ℝ³`
(acting identically on each time step). -/
def timeSeriesVecRep (T : ℕ) : Representation ℝ SO3 (Fin T → Euc3) where
  toFun R :=
    { toFun := fun f t ↦ so3Act R (f t)
      map_add' := fun f g ↦ by ext t i; simp
      map_smul' := fun c f ↦ by ext t i; simp }
  map_one' := by ext f t i; simp
  map_mul' R₁ R₂ := by ext f t i; simp

@[simp]
theorem timeSeriesVecRep_apply (T : ℕ) (R : SO3) (f : Fin T → Euc3) (t : Fin T) :
    timeSeriesVecRep T R f t = so3Act R (f t) := by
  rw [timeSeriesVecRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rfl

/-- On Euclidean `L²` time-series vector fields `WithLp 2 (Fin T → Euc3)`, `timeSeriesVecRep`
is norm-preserving (orthogonal). -/
theorem norm_timeSeriesVecRep_toLp (T : ℕ) (R : SO3) (f : Fin T → Euc3) :
    ‖WithLp.toLp 2 (timeSeriesVecRep T R f)‖ = ‖WithLp.toLp 2 f‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [timeSeriesVecRep_apply, norm_so3Act]

/-- Tangential projection `v|_{⊥ n} = v - ⟨v, n⟩ n` orthogonal to a unit normal `n`. -/
def perpProj (n v : Euc3) : Euc3 :=
  v - inner ℝ v n • n

theorem perpProj_def (n v : Euc3) : perpProj n v = v - inner ℝ v n • n := by
  rw [perpProj]

@[simp]
theorem perpProj_inner_self {n : Euc3} (hn : ‖n‖ = 1) (v : Euc3) :
    inner ℝ (perpProj n v) n = 0 := by
  rw [perpProj_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]
  simp

@[simp]
theorem perpProj_add (n u v : Euc3) :
    perpProj n (u + v) = perpProj n u + perpProj n v := by
  rw [perpProj_def, perpProj_def, perpProj_def, inner_add_left, add_smul]
  abel

@[simp]
theorem perpProj_smul (n : Euc3) (c : ℝ) (v : Euc3) :
    perpProj n (c • v) = c • perpProj n v := by
  rw [perpProj_def, perpProj_def, inner_smul_left, starRingEnd_apply, star_trivial, smul_sub,
    smul_smul]

@[simp]
theorem perpProj_so3Act (R : SO3) (n v : Euc3) :
    perpProj (so3Act R n) (so3Act R v) = so3Act R (perpProj n v) := by
  rw [perpProj_def, perpProj_def, inner_so3Act, so3Act_sub, so3Act_smul]

/-- Wall shear stress (WSS) at boundary point `x` for fluid velocity `u : ℝ³ → ℝ³`,
unit surface normal `n : ℝ³ → ℝ³`, and dynamic viscosity `μ`:
`τ(x) = μ · (J_u(x) n(x))|_{⊥ n(x)}`. -/
def wallShearStress (μ : ℝ) (u n : Euc3 → Euc3) (x : Euc3) : Euc3 :=
  μ • perpProj (n x) (fderiv ℝ u x (n x))

theorem wallShearStress_def (μ : ℝ) (u n : Euc3 → Euc3) (x : Euc3) :
    wallShearStress μ u n x = μ • perpProj (n x) (fderiv ℝ u x (n x)) := by
  rw [wallShearStress]

/-- At every boundary point with unit normal `n(x)`, the wall shear stress `τ(x)` lies in
the tangent space `(ℝ · n(x))ᗮ`. -/
theorem wallShearStress_orthogonal (μ : ℝ) (u n : Euc3 → Euc3) {x : Euc3}
    (hx : ‖n x‖ = 1) : inner ℝ (wallShearStress μ u n x) (n x) = 0 := by
  rw [wallShearStress_def, inner_smul_left, perpProj_inner_self hx, mul_zero]

/-- Under a rigid motion `g ∈ SE(3)` transporting velocity field `u` to
`y ↦ R (u (g⁻¹ y))` and surface normal `n` to `y ↦ R (n (g⁻¹ y))`, the wall shear stress
transforms `SE(3)`-equivariantly as `τ'(g x) = R (τ x)`. -/
theorem wallShearStress_se3_equivariant (μ : ℝ) (u n : Euc3 → Euc3) (g : SE3) {x : Euc3}
    (hu : DifferentiableAt ℝ u x) :
    let R := se3RotHom g
    let u' : Euc3 → Euc3 := fun y ↦ so3Act R (u (g.1.symm y))
    let n' : Euc3 → Euc3 := fun y ↦ so3Act R (n (g.1.symm y))
    wallShearStress μ u' n' (g.1 x) = so3Act R (wallShearStress μ u n x) := by
  intro R u' n'
  have hginv : HasFDerivAt (fun y : Euc3 ↦ g.1.symm y)
      ((so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap) (g.1 x) := by
    have hdiff : ∀ y : Euc3, g.1.symm y =
        (so3ToLinearIsometryEquiv R).symm (y - se3Trans g) := by
      intro y
      apply g.1.injective
      rw [g.1.apply_symm_apply, se3_apply_eq]
      change y = so3Act R ((so3ToLinearIsometryEquiv R).symm (y - se3Trans g)) + se3Trans g
      have hact : so3Act R ((so3ToLinearIsometryEquiv R).symm (y - se3Trans g)) = y - se3Trans g :=
        (so3ToLinearIsometryEquiv R).apply_symm_apply (y - se3Trans g)
      rw [hact, sub_add_cancel]
    have hid : HasFDerivAt (fun y : Euc3 ↦ y) (ContinuousLinearMap.id ℝ Euc3) (g.1 x) :=
      hasFDerivAt_id _
    have hsub : HasFDerivAt (fun y : Euc3 ↦ y - se3Trans g)
        (ContinuousLinearMap.id ℝ Euc3) (g.1 x) :=
      hid.sub_const (se3Trans g)
    have hlin : HasFDerivAt (fun y : Euc3 ↦
        (so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap (y - se3Trans g))
        ((so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ Euc3)) (g.1 x) :=
      (so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap.hasFDerivAt.comp (g.1 x) hsub
    simpa [funext hdiff] using hlin
  have hu_at : HasFDerivAt u (fderiv ℝ u x) (g.1.symm (g.1 x)) := by
    simpa using hu.hasFDerivAt
  have hcomp1 : HasFDerivAt (fun y : Euc3 ↦ u (g.1.symm y))
      ((fderiv ℝ u x).comp (so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap) (g.1 x) :=
    hu_at.comp (g.1 x) hginv
  have hcomp2 : HasFDerivAt u'
      ((so3ToLinearIsometryEquiv R).toContinuousLinearMap.comp
        ((fderiv ℝ u x).comp (so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap)) (g.1 x) :=
    (so3ToLinearIsometryEquiv R).toContinuousLinearMap.hasFDerivAt.comp (g.1 x) hcomp1
  rw [wallShearStress_def, hcomp2.fderiv]
  have hn' : n' (g.1 x) = so3Act R (n x) := by
    simp [n']
  have hjac :
      ((so3ToLinearIsometryEquiv R).toContinuousLinearMap.comp
        ((fderiv ℝ u x).comp (so3ToLinearIsometryEquiv R).symm.toContinuousLinearMap))
          (so3Act R (n x)) =
        so3Act R (fderiv ℝ u x (n x)) := by
    change so3Act R (fderiv ℝ u x ((so3ToLinearIsometryEquiv R).symm (so3Act R (n x)))) =
      so3Act R (fderiv ℝ u x (n x))
    congr 2
    exact (so3ToLinearIsometryEquiv R).symm_apply_apply (n x)
  rw [hn', hjac, perpProj_so3Act, wallShearStress_def, so3Act_smul]

open scoped Gradient InnerProductSpace Laplacian

/-- Incompressible Navier-Stokes system on a 3D lumen domain `Ω` with rigid arterial wall
boundary `Γ_wall ⊆ frontier Ω`, positive density `ϱ`, positive dynamic viscosity `μ`, velocity
`u`, and pressure `p`, using `TauCeti.PDE.IsClassicalNavierStokesOn` with kinematic viscosity
`μ / ϱ` and the no-slip boundary condition only on `Γ_wall` (leaving inflow/outflow boundary
segments unconstrained by no-slip). -/
def IsIncompressibleNavierStokes (Ω Γ_wall : Set Euc3) (ϱ μ : ℝ)
    (u : ℝ → Euc3 → Euc3) (p : ℝ → Euc3 → ℝ) : Prop :=
  0 < ϱ ∧
  0 < μ ∧
  Γ_wall ⊆ frontier Ω ∧
  TauCeti.PDE.IsClassicalNavierStokesOn (μ / ϱ) 0 Set.univ Ω
    (fun q ↦ u q.1 q.2) (fun q ↦ ϱ⁻¹ * p q.1 q.2) ∧
  (∀ t, ∀ x ∈ Γ_wall, u t x = 0)

/-- Open 3D cylindrical arterial lumen `Ω = {x | 0 < x₀ < L, x₁² + x₂² < R²}`. -/
def pipeLumen (L R : ℝ) : Set Euc3 :=
  { x : Euc3 | 0 < x 0 ∧ x 0 < L ∧ (x 1) ^ 2 + (x 2) ^ 2 < R ^ 2 }

/-- Rigid arterial wall `Γ_wall = {x | 0 ≤ x₀ ≤ L, x₁² + x₂² = R²}` of the cylindrical lumen. -/
def pipeWall (L R : ℝ) : Set Euc3 :=
  { x : Euc3 | 0 ≤ x 0 ∧ x 0 ≤ L ∧ (x 1) ^ 2 + (x 2) ^ 2 = R ^ 2 }

/-- Open inflow cross-section `Γ_in = {x | x₀ = 0, x₁² + x₂² < R²}` of the cylindrical lumen. -/
def pipeInlet (R : ℝ) : Set Euc3 :=
  { x : Euc3 | x 0 = 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 < R ^ 2 }

/-- Open outflow cross-section `Γ_out = {x | x₀ = L, x₁² + x₂² < R²}` of the cylindrical lumen. -/
def pipeOutlet (L R : ℝ) : Set Euc3 :=
  { x : Euc3 | x 0 = L ∧ (x 1) ^ 2 + (x 2) ^ 2 < R ^ 2 }

private lemma isOpen_pipeLumen (L R : ℝ) : IsOpen (pipeLumen L R) := by
  have h0 : Continuous fun x : Euc3 ↦ x 0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) |>.continuous
  have h1 : Continuous fun x : Euc3 ↦ x 1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) |>.continuous
  have h2 : Continuous fun x : Euc3 ↦ x 2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) |>.continuous
  have hr : Continuous fun x : Euc3 ↦ (x 1) ^ 2 + (x 2) ^ 2 := (h1.pow 2).add (h2.pow 2)
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt hr continuous_const))

private lemma mem_closure_pipeLumen {L R : ℝ} (hL : 0 < L) (hR : 0 < R) {x : Euc3}
    (hx0 : 0 ≤ x 0) (hxL : x 0 ≤ L) (hxr : (x 1) ^ 2 + (x 2) ^ 2 ≤ R ^ 2) :
    x ∈ closure (pipeLumen L R) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : Euc3 := (L / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖c - x‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : Euc3 := (1 - δ) • x + δ • c
  refine ⟨y, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hc0 : c 0 = L / 2 := by simp [c]
    change 0 < (1 - δ) * x 0 + δ * c 0
    rw [hc0]
    nlinarith
  · have hc0 : c 0 = L / 2 := by simp [c]
    change (1 - δ) * x 0 + δ * c 0 < L
    rw [hc0]
    nlinarith
  · have hc1 : c 1 = 0 := by simp [c]
    have hc2 : c 2 = 0 := by simp [c]
    have hy1 : y 1 = (1 - δ) * x 1 := by simp [y, hc1]
    have hy2 : y 2 = (1 - δ) * x 2 := by simp [y, hc2]
    rw [hy1, hy2]
    have hsq_lt : (1 - δ) ^ 2 < 1 := by nlinarith
    have hsq_nonneg : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
    have hsum : ((1 - δ) * x 1) ^ 2 + ((1 - δ) * x 2) ^ 2 =
        (1 - δ) ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) := by ring
    rw [hsum]
    calc (1 - δ) ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2)
        ≤ (1 - δ) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hxr hsq_nonneg
      _ < 1 * R ^ 2 := mul_lt_mul_of_pos_right hsq_lt (sq_pos_of_pos hR)
      _ = R ^ 2 := one_mul _
  · have hxy : x - y = δ • (x - c) := by
      simp only [y]
      module
    rw [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ_le : δ ≤ ε / (2 * (‖c - x‖ + 1)) := min_le_right _ _
    have hnorm : ‖x - c‖ = ‖c - x‖ := norm_sub_rev x c
    rw [hnorm]
    calc δ * ‖c - x‖
        ≤ (ε / (2 * (‖c - x‖ + 1))) * ‖c - x‖ :=
          mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
      _ ≤ (ε / (2 * (‖c - x‖ + 1))) * (‖c - x‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

theorem pipeWall_subset_frontier {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    pipeWall L R ⊆ frontier (pipeLumen L R) := by
  intro x hx
  refine ⟨mem_closure_pipeLumen hL hR hx.1 hx.2.1 (le_of_eq hx.2.2), ?_⟩
  rw [(isOpen_pipeLumen L R).interior_eq]
  intro hmem
  exact absurd hx.2.2 hmem.2.2.ne

theorem pipeInlet_subset_frontier {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    pipeInlet R ⊆ frontier (pipeLumen L R) := by
  intro x hx
  refine ⟨mem_closure_pipeLumen hL hR (by linarith [hx.1]) (by linarith [hx.1]) hx.2.le, ?_⟩
  rw [(isOpen_pipeLumen L R).interior_eq]
  intro hmem
  linarith [hx.1, hmem.1]

theorem pipeOutlet_subset_frontier {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    pipeOutlet L R ⊆ frontier (pipeLumen L R) := by
  intro x hx
  refine ⟨mem_closure_pipeLumen hL hR (by linarith [hx.1]) (by linarith [hx.1]) hx.2.le, ?_⟩
  rw [(isOpen_pipeLumen L R).interior_eq]
  intro hmem
  linarith [hx.1, hmem.2.1]

private def e0 : Euc3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Parabolic Poiseuille pipe velocity field `u(x) = U (1 - (x₁² + x₂²)/R²) e₀`. -/
def poiseuilleVel (R U : ℝ) (x : Euc3) : Euc3 :=
  (U * (1 - ((x 1) ^ 2 + (x 2) ^ 2) / R ^ 2)) • e0

private def poiseuilleVelDeriv (R U : ℝ) (x : Euc3) : Euc3 →L[ℝ] Euc3 :=
  (-(2 * U / R ^ 2) • (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
    x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).smulRight e0

private lemma hasFDerivAt_poiseuilleVel (R U : ℝ) (x : Euc3) :
    HasFDerivAt (poiseuilleVel R U) (poiseuilleVelDeriv R U x) x := by
  let p1 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hp1 : HasFDerivAt (fun y ↦ p1 y) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y ↦ p2 y) p2 x := p2.hasFDerivAt
  have hs1 : HasFDerivAt (fun y ↦ p1 y * p1 y) ((p1 x • p1) + (p1 x • p1)) x := hp1.mul hp1
  have hs2 : HasFDerivAt (fun y ↦ p2 y * p2 y) ((p2 x • p2) + (p2 x • p2)) x := hp2.mul hp2
  have hsum := hs1.add hs2
  have hscal := ((hasFDerivAt_const (1 : ℝ) x).sub (hsum.mul_const (R ^ 2)⁻¹)).const_mul U
  have hsmul := hscal.smul_const e0
  refine hsmul.congr_fderiv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · ext v i
    change ((U • (0 - (R ^ 2)⁻¹ • ((p1 x • p1 + p1 x • p1) +
        (p2 x • p2 + p2 x • p2)))).smulRight e0 v).ofLp i =
      (poiseuilleVelDeriv R U x v).ofLp i
    simp only [poiseuilleVelDeriv, ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply,
      add_apply, zero_apply, PiLp.smul_apply, smul_eq_mul]
    change (U * (0 - (R ^ 2)⁻¹ * (x 1 * v 1 + x 1 * v 1 + (x 2 * v 2 + x 2 * v 2)))) *
        (e0 : Euc3) i =
      (-(2 * U / R ^ 2) * (x 1 * v 1 + x 2 * v 2)) * (e0 : Euc3) i
    ring
  · change poiseuilleVel R U y =
      (U * (1 - (y 1 * y 1 + y 2 * y 2) * (R ^ 2)⁻¹)) • e0
    simp only [poiseuilleVel, pow_two, div_eq_mul_inv]

private lemma fderiv_poiseuilleVel (R U : ℝ) (x : Euc3) :
    fderiv ℝ (poiseuilleVel R U) x = poiseuilleVelDeriv R U x :=
  (hasFDerivAt_poiseuilleVel R U x).fderiv

private lemma trace_poiseuilleVelDeriv (R U : ℝ) (x : Euc3) :
    LinearMap.trace ℝ Euc3 (poiseuilleVelDeriv R U x : Euc3 →ₗ[ℝ] Euc3) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace_fin_three]
  have he0 : ∀ i : Fin 3, (e0 : Euc3) i = if i = 0 then 1 else 0 := by
    intro i; fin_cases i <;> simp [e0]
  have hp1 : ∀ y : Euc3, EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) y = y 1 := fun _ ↦ rfl
  have hp2 : ∀ y : Euc3, EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) y = y 2 := fun _ ↦ rfl
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    poiseuilleVelDeriv, ContinuousLinearMap.smulRight_apply, smul_apply, add_apply,
    PiLp.smul_apply, smul_eq_mul, hp1, hp2, b, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, he0]
  simp [EuclideanSpace.basisFun_apply]

private lemma laplacian_poiseuilleVel (R U : ℝ) (x : Euc3) :
    Δ (poiseuilleVel R U) x = (-(4 * U / R ^ 2)) • e0 := by
  let D : Euc3 →L[ℝ] (Euc3 →L[ℝ] Euc3) :=
    -(2 * U / R ^ 2) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight e0) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e0))
  have hD : fderiv ℝ (poiseuilleVel R U) = ⇑D := by
    ext y v i
    rw [fderiv_poiseuilleVel]
    change (poiseuilleVelDeriv R U y v).ofLp i = (D y v).ofLp i
    simp only [poiseuilleVelDeriv, D, ContinuousLinearMap.smulRight_apply, smul_apply,
      add_apply, PiLp.smul_apply, smul_eq_mul]
    change -(2 * U / R ^ 2) * (y 1 * v 1 + y 2 * v 2) * (e0 : Euc3) i =
      -(2 * U / R ^ 2) * (y 1 * (v 1 * (e0 : Euc3) i) + y 2 * (v 2 * (e0 : Euc3) i))
    ring
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (poiseuilleVel R U)) x := by
    rw [hD]
    exact D.differentiableAt
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
  simp_rw [hD]
  have hstep : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ D y (b i)) x (b i) = D (b i) (b i) := by
    intro i
    have hcomp : (fun y ↦ D y (b i)) = ⇑((ContinuousLinearMap.apply ℝ Euc3 (b i)).comp D) := rfl
    rw [hcomp, ContinuousLinearMap.fderiv]
    rfl
  simp_rw [hstep]
  rw [Fin.sum_univ_three]
  have h0 : D (b 0) (b 0) = 0 := by
    ext i
    change (D (b 0) (b 0)).ofLp i = (0 : Euc3).ofLp i
    simp only [D, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hb01 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (b 0) = 0 := by
      change (b 0).ofLp 1 = 0
      simp [b, EuclideanSpace.basisFun_apply]
    have hb02 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (b 0) = 0 := by
      change (b 0).ofLp 2 = 0
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hb01, hb02]
    simp
  have h1 : D (b 1) (b 1) = (-(2 * U / R ^ 2)) • e0 := by
    ext i
    change (D (b 1) (b 1)).ofLp i = ((-(2 * U / R ^ 2)) • e0).ofLp i
    simp only [D, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hb11 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (b 1) = 1 := by
      change (b 1).ofLp 1 = 1
      simp [b, EuclideanSpace.basisFun_apply]
    have hb12 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (b 1) = 0 := by
      change (b 1).ofLp 2 = 0
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hb11, hb12]
    simp
  have h2 : D (b 2) (b 2) = (-(2 * U / R ^ 2)) • e0 := by
    ext i
    change (D (b 2) (b 2)).ofLp i = ((-(2 * U / R ^ 2)) • e0).ofLp i
    simp only [D, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hb21 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (b 2) = 0 := by
      change (b 2).ofLp 1 = 0
      simp [b, EuclideanSpace.basisFun_apply]
    have hb22 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (b 2) = 1 := by
      change (b 2).ofLp 2 = 1
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hb21, hb22]
    simp
  rw [h0, h1, h2, zero_add, ← add_smul]
  congr 1
  ring

/-- Non-vacuity and proper-wall-subset witness: classical 3D Poiseuille pipe flow in the
cylindrical lumen `pipeLumen L R` satisfies `IsIncompressibleNavierStokes` with no-slip on
`pipeWall L R ⊂ frontier (pipeLumen L R)` and strictly nonzero velocity on the interior, inlet
`pipeInlet R`, and outlet `pipeOutlet L R`. -/
theorem poiseuille_isIncompressibleNavierStokes {L R ϱ μ U : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hϱ : 0 < ϱ) (hμ : 0 < μ) (hU : U ≠ 0) :
    let Ω := pipeLumen L R
    let Γ_wall := pipeWall L R
    let u : ℝ → Euc3 → Euc3 := fun _ x ↦ poiseuilleVel R U x
    let p : ℝ → Euc3 → ℝ := fun _ x ↦ -(4 * μ * U / R ^ 2) * x 0
    IsIncompressibleNavierStokes Ω Γ_wall ϱ μ u p ∧
      (∀ t, ∀ x ∈ Ω, u t x ≠ 0) ∧
      (∀ t, ∀ x ∈ pipeInlet R, u t x ≠ 0) ∧
      (∀ t, ∀ x ∈ pipeOutlet L R, u t x ≠ 0) := by
  intro Ω Γ_wall u p
  have hwall : Γ_wall ⊆ frontier Ω := pipeWall_subset_frontier hL hR
  have hcont_u : ContDiff ℝ ⊤ (poiseuilleVel R U) := by
    have h1 : ContDiff ℝ ⊤ (fun x : Euc3 ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have h2 : ContDiff ℝ ⊤ (fun x : Euc3 ↦ x 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hs : ContDiff ℝ ⊤ (fun x : Euc3 ↦ U * (1 - ((x 1) ^ 2 + (x 2) ^ 2) / R ^ 2)) :=
      contDiff_const.mul (contDiff_const.sub (((h1.pow 2).add (h2.pow 2)).div_const (R ^ 2)))
    exact hs.smul contDiff_const
  have hns : TauCeti.PDE.IsClassicalNavierStokesOn (μ / ϱ) 0 Set.univ Ω
      (fun q ↦ u q.1 q.2) (fun q ↦ ϱ⁻¹ * p q.1 q.2) := by
    intro t _
    have hdiff_p : Differentiable ℝ (fun y : Euc3 ↦ ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0)) := by
      have hp0 : Differentiable ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable
      convert hp0.const_mul (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) using 1
      ext y
      change ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0) = (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) * y 0
      ring
    refine ⟨(hcont_u.of_le (by simp)).contDiffOn, ?_, hdiff_p.differentiableOn, fun x _ ↦ ?_⟩
    · refine ⟨(hcont_u.differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
      rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_poiseuilleVel, trace_poiseuilleVelDeriv]
    · refine ⟨differentiableAt_const (poiseuilleVel R U x), ?_⟩
      have hdt : deriv (fun _ : ℝ ↦ poiseuilleVel R U x) t = 0 := deriv_const t _
      have hconv :
          TauCeti.PDE.directionalConvection (poiseuilleVel R U) (poiseuilleVel R U) x = 0 := by
        rw [TauCeti.PDE.directionalConvection_apply, fderiv_poiseuilleVel]
        change poiseuilleVelDeriv R U x (poiseuilleVel R U x) = 0
        simp only [poiseuilleVelDeriv, ContinuousLinearMap.smulRight_apply,
          smul_apply, add_apply, poiseuilleVel, smul_eq_mul]
        have he1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) e0 = 0 := by
          change (e0 : Euc3) 1 = 0; simp [e0]
        have he2 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) e0 = 0 := by
          change (e0 : Euc3) 2 = 0; simp [e0]
        simp [map_smul, he1, he2]
      have hgrad : ∇ (fun y : Euc3 ↦ ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0)) x =
          (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) • e0 := by
        let L : Euc3 →L[ℝ] ℝ :=
          (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
        have hf : (fun y : Euc3 ↦ ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0)) = ⇑L := by
          ext y
          change ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0) = (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) * y 0
          ring
        rw [hf, gradient, L.fderiv]
        apply (InnerProductSpace.toDual ℝ Euc3).symm_apply_eq.mpr
        ext y
        simp only [InnerProductSpace.toDual_apply_apply, L, smul_apply, smul_eq_mul, e0,
          PiLp.inner_apply, Fin.sum_univ_three]
        change (ϱ⁻¹ * -(4 * μ * U / R ^ 2)) * y 0 = _
        simp [mul_comm]
      change deriv (fun _ : ℝ ↦ poiseuilleVel R U x) t +
          TauCeti.PDE.directionalConvection (poiseuilleVel R U) (poiseuilleVel R U) x -
          (μ / ϱ) • Δ (poiseuilleVel R U) x +
          ∇ (fun y : Euc3 ↦ ϱ⁻¹ * (-(4 * μ * U / R ^ 2) * y 0)) x = 0
      rw [hdt, hconv, laplacian_poiseuilleVel, hgrad, zero_add, zero_sub, smul_smul, ← neg_smul,
        ← add_smul]
      have hcoeff : -((μ / ϱ) * -(4 * U / R ^ 2)) + ϱ⁻¹ * -(4 * μ * U / R ^ 2) = 0 := by
        field_simp
        ring
      rw [hcoeff, zero_smul]
  have hnoslip : ∀ t, ∀ x ∈ Γ_wall, u t x = 0 := by
    intro t x hx
    simp only [u, poiseuilleVel, hx.2.2, div_self (sq_pos_of_pos hR).ne', sub_self, mul_zero,
      zero_smul]
  have hnonzero : ∀ (t : ℝ) {x : Euc3}, (x 1) ^ 2 + (x 2) ^ 2 < R ^ 2 → u t x ≠ 0 := by
    intro t x hxr hzero
    have hcoeff : U * (1 - ((x 1) ^ 2 + (x 2) ^ 2) / R ^ 2) = 0 := by
      have h0 := congrArg (fun v : Euc3 ↦ v 0) hzero
      simpa [u, poiseuilleVel, e0] using h0
    have hpos : 1 - ((x 1) ^ 2 + (x 2) ^ 2) / R ^ 2 ≠ 0 := by
      have hlt : ((x 1) ^ 2 + (x 2) ^ 2) / R ^ 2 < 1 :=
        (div_lt_one (sq_pos_of_pos hR)).mpr hxr
      linarith
    rcases mul_eq_zero.mp hcoeff with hU0 | h10
    · exact hU hU0
    · exact hpos h10
  refine ⟨⟨hϱ, hμ, hwall, hns, hnoslip⟩, ?_, ?_, ?_⟩
  · intro t x hx; exact hnonzero t hx.2.2
  · intro t x hx; exact hnonzero t hx.2
  · intro t x hx; exact hnonzero t hx.2

end

end Papers.arxiv_2212_05023
