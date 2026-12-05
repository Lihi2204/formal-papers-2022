module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Song, "Splitting numerical
   integration for matrix completion", arXiv:2202.06482 (v1), https://arxiv.org/abs/2202.06482.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Low-Rank Matrix Manifold Geometry and Riemannian Gradient Projection

Formalizes Section 2 and Subsection 2.1 of Qianqian Song, *Splitting numerical integration for
matrix completion* (`arXiv:2202.06482v1`):

1. **Column-orthonormal matrices and rank-$r$ factorizations**: Stiefel condition `Uᵀ * U = 1`,
   orthogonal projectors `P_U = U * Uᵀ` and `P_U^⊥ = 1 - U * Uᵀ`, rank-$r$ representation
   `Y = U * S * Vᵀ` with invertible `S`, and orthogonal gauge invariance
   `(U * P, Pᵀ * S * Q, V * Q)`.
2. **Stiefel and rank-$r$ tangent spaces**: tangent space
   `T_U V_{m,r} = {δU | δUᵀ * U + Uᵀ * δU = 0}`, skew-symmetric matrices `so(r)`, the extended
   tangent map, and unique gauge-fixed decomposition `(δS, δU, δV)` under `Uᵀ * δU = 0` and
   `Vᵀ * δV = 0`.
3. **Koch–Lubich Riemannian gradient projection**: orthogonal projection of `∇A` onto the tangent
   space `T_Y M_r` in the Frobenius norm, proving Galerkin orthogonality and strict global
   optimality among all tangent vectors.

## Main declarations

- `IsColumnOrthonormal`, `colProj`, `colProjOrth`, `IsRankFactorization`,
  `IsRankFactorization.gauge_mul`, `IsRankFactorization.rank_le`,
  `IsRankFactorization.rank_eq`.
- `stiefelTangent`, `skewSymmetric`, `mem_stiefelTangent_iff_mul_mem_skewSymmetric`,
  `rankTangent`, `extendedTangentMap`.
- `tangentCoordS`, `tangentCoordU`, `tangentCoordV`, `tangentCoord_reconstruct`,
  `tangentCoord_unique`.
- `prop_koch_lubich_tangent_proj`, `prop_koch_lubich_optimality`.

## Source correspondence

- `main.tex`:
  - : `IsRankFactorization`, `IsRankFactorization.gauge_mul`.
  - , : `stiefelTangent`, `skewSymmetric`,
    `mem_stiefelTangent_iff_mul_mem_skewSymmetric`, `extendedTangentMap`.
  - , , ,
    : `rankTangent`, `colProj`, `colProjOrth`, `tangentCoordS`,
    `tangentCoordU`, `tangentCoordV`, `tangentCoord_reconstruct`, `tangentCoord_unique`.
  - Proposition: `prop_koch_lubich_tangent_proj`,
    `prop_koch_lubich_optimality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_06482

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section ProjectionsAndFactorization

/-- A real matrix `U` is column-orthonormal (lies on the Stiefel manifold) if `Uᵀ * U = 1`. -/
def IsColumnOrthonormal {m r : Type*} [Fintype m] [DecidableEq r] (U : Matrix m r ℝ) : Prop :=
  Uᵀ * U = 1

theorem isColumnOrthonormal_def {m r : Type*} [Fintype m] [DecidableEq r] (U : Matrix m r ℝ) :
    IsColumnOrthonormal U ↔ Uᵀ * U = 1 := Iff.rfl

@[simp]
theorem isColumnOrthonormal_iff {m r : Type*} [Fintype m] [DecidableEq r] (U : Matrix m r ℝ) :
    IsColumnOrthonormal U ↔ Uᵀ * U = 1 := Iff.rfl

/-- Orthogonal projector `P_U = U * Uᵀ` onto the column space of `U`. -/
def colProj {m r : Type*} [Fintype r] (U : Matrix m r ℝ) : Matrix m m ℝ :=
  U * Uᵀ

theorem colProj_def {m r : Type*} [Fintype r] (U : Matrix m r ℝ) : colProj U = U * Uᵀ := rfl

/-- Orthogonal complement projector `P_U^⊥ = 1 - U * Uᵀ`. -/
def colProjOrth {m r : Type*} [Fintype r] [DecidableEq m] (U : Matrix m r ℝ) : Matrix m m ℝ :=
  1 - U * Uᵀ

theorem colProjOrth_def {m r : Type*} [Fintype r] [DecidableEq m] (U : Matrix m r ℝ) :
    colProjOrth U = 1 - U * Uᵀ := rfl

@[simp]
theorem colProj_add_colProjOrth {m r : Type*} [Fintype r] [DecidableEq m] (U : Matrix m r ℝ) :
    colProj U + colProjOrth U = 1 := by
  simp [colProj, colProjOrth]

@[simp]
theorem colProjOrth_add_colProj {m r : Type*} [Fintype r] [DecidableEq m] (U : Matrix m r ℝ) :
    colProjOrth U + colProj U = 1 := by
  simp [colProj, colProjOrth]

@[simp]
theorem colProj_transpose {m r : Type*} [Fintype r] (U : Matrix m r ℝ) :
    (colProj U)ᵀ = colProj U := by
  simp [colProj, Matrix.transpose_mul]

@[simp]
theorem colProjOrth_transpose {m r : Type*} [Fintype r] [DecidableEq m] (U : Matrix m r ℝ) :
    (colProjOrth U)ᵀ = colProjOrth U := by
  simp [colProjOrth, Matrix.transpose_mul]

theorem colProj_mul_self {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    colProj U * colProj U = colProj U := by
  calc
    (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hU, Matrix.mul_one]

theorem colProjOrth_mul_self {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    colProjOrth U * colProjOrth U = colProjOrth U := by
  simp only [colProjOrth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  have h := colProj_mul_self hU
  simp only [colProj] at h
  rw [h]
  abel

theorem colProj_mul_colProjOrth {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    colProj U * colProjOrth U = 0 := by
  have h := colProj_mul_self hU
  calc
    colProj U * colProjOrth U = colProj U * (1 - colProj U) := rfl
    _ = colProj U - colProj U * colProj U := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = 0 := by rw [h, sub_self]

theorem colProjOrth_mul_colProj {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    colProjOrth U * colProj U = 0 := by
  have h := colProj_mul_self hU
  calc
    colProjOrth U * colProj U = (1 - colProj U) * colProj U := rfl
    _ = colProj U - colProj U * colProj U := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = 0 := by rw [h, sub_self]

theorem transpose_mul_colProjOrth {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    Uᵀ * colProjOrth U = 0 := by
  calc
    Uᵀ * (1 - U * Uᵀ) = Uᵀ - (Uᵀ * U) * Uᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    _ = 0 := by rw [hU, Matrix.one_mul, sub_self]

theorem colProjOrth_mul_self_right {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U) :
    colProjOrth U * U = 0 := by
  calc
    (1 - U * Uᵀ) * U = U - U * (Uᵀ * U) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hU, Matrix.mul_one, sub_self]

theorem isColumnOrthonormal_mul {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {P : Matrix r r ℝ}
    (hU : IsColumnOrthonormal U) (hP : IsColumnOrthonormal P) :
    IsColumnOrthonormal (U * P) := by
  calc
    (U * P)ᵀ * (U * P) = Pᵀ * (Uᵀ * U) * P := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, hP]

/-- Rank-`r` factorization `Y = U * S * Vᵀ` with column-orthonormal `U`, `V` and nonsingular `S`. -/
def IsRankFactorization {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) (Y : Matrix m n ℝ) : Prop :=
  IsColumnOrthonormal U ∧ IsColumnOrthonormal V ∧ IsUnit S.det ∧ Y = U * S * Vᵀ

theorem isRankFactorization_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) (Y : Matrix m n ℝ) :
    IsRankFactorization U S V Y ↔
      IsColumnOrthonormal U ∧ IsColumnOrthonormal V ∧ IsUnit S.det ∧ Y = U * S * Vᵀ :=
  Iff.rfl

/-- Orthogonal gauge transformation `(U, S, V) ↦ (U * P, Pᵀ * S * Q, V * Q)` preserves
`IsRankFactorization` and represents the same matrix `Y`. -/
theorem IsRankFactorization.gauge_mul {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {Y : Matrix m n ℝ} (hY : IsRankFactorization U S V Y)
    {P Q : Matrix r r ℝ} (hP : IsColumnOrthonormal P) (hQ : IsColumnOrthonormal Q) :
    IsRankFactorization (U * P) (Pᵀ * S * Q) (V * Q) Y := by
  rcases hY with ⟨hU, hV, hS, rfl⟩
  have hPdet : IsUnit P.det := by
    have h1 : P.det * P.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hP
    exact isUnit_iff_exists_inv.mpr ⟨P.det, h1⟩
  have hQdet : IsUnit Q.det := by
    have h1 : Q.det * Q.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQ
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, h1⟩
  have hPP : P * Pᵀ = 1 := by
    calc
      P * Pᵀ = P * Pᵀ * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
      _ = P * (Pᵀ * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, Matrix.mul_nonsing_inv P hPdet]
  have hQQ : Q * Qᵀ = 1 := by
    calc
      Q * Qᵀ = Q * Qᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.mul_one]
      _ = Q * (Qᵀ * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, Matrix.mul_nonsing_inv Q hQdet]
  refine ⟨isColumnOrthonormal_mul hU hP, isColumnOrthonormal_mul hV hQ, ?_, ?_⟩
  · simpa [Matrix.det_mul, Matrix.det_transpose] using (hPdet.mul hS).mul hQdet
  · calc
      U * S * Vᵀ = U * (P * Pᵀ) * S * (Q * Qᵀ) * Vᵀ := by
        rw [hPP, hQQ, Matrix.mul_one, Matrix.mul_one]
      _ = (U * P) * (Pᵀ * S * Q) * (V * Q)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Any factorized matrix `Y = U * S * Vᵀ` has rank at most `Fintype.card r`. -/
theorem IsRankFactorization.rank_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {Y : Matrix m n ℝ} (hY : IsRankFactorization U S V Y) :
    Y.rank ≤ Fintype.card r := by
  rcases hY with ⟨_, _, _, rfl⟩
  refine (Matrix.rank_mul_le_left (U * S) Vᵀ).trans ?_
  calc
    (U * S).rank = Module.finrank ℝ (LinearMap.range (U * S).mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (r → ℝ) := LinearMap.finrank_range_le (U * S).mulVecLin
    _ = Fintype.card r := Module.finrank_pi ℝ

/-- If `Y = U * S * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and nonsingular `S`, then `Y` has exact
rank `Fintype.card r`. -/
theorem IsRankFactorization.rank_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {Y : Matrix m n ℝ} (hY : IsRankFactorization U S V Y) :
    Y.rank = Fintype.card r := by
  apply le_antisymm hY.rank_le
  rcases hY with ⟨hU, hV, hS, rfl⟩
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have h_id : (1 : Matrix r r ℝ) = (S⁻¹ * Uᵀ) * (U * S * Vᵀ) * V := by
    calc
      (1 : Matrix r r ℝ) = S⁻¹ * S := hS_inv.symm
      _ = S⁻¹ * (Uᵀ * U) * S * (Vᵀ * V) := by rw [hU, hV, Matrix.mul_one, Matrix.mul_one]
      _ = (S⁻¹ * Uᵀ) * (U * S * Vᵀ) * V := by simp only [Matrix.mul_assoc]
  calc
    Fintype.card r = (1 : Matrix r r ℝ).rank := Matrix.rank_one.symm
    _ = ((S⁻¹ * Uᵀ) * (U * S * Vᵀ) * V).rank := congrArg Matrix.rank h_id
    _ ≤ ((S⁻¹ * Uᵀ) * (U * S * Vᵀ)).rank := Matrix.rank_mul_le_left _ V
    _ ≤ (U * S * Vᵀ).rank := Matrix.rank_mul_le_right _ _

end ProjectionsAndFactorization

section TangentSpaces

/-- The Lie algebra `so(r)` of real skew-symmetric `r × r` matrices `Wᵀ + W = 0`. -/
def skewSymmetric (r : Type*) : Submodule ℝ (Matrix r r ℝ) where
  carrier := {W | Wᵀ + W = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at hA hB ⊢
    calc
      Aᵀ + Bᵀ + (A + B) = (Aᵀ + A) + (Bᵀ + B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at hA ⊢
    calc
      c • Aᵀ + c • A = c • (Aᵀ + A) := (smul_add c Aᵀ A).symm
      _ = 0 := by rw [hA, smul_zero]

@[simp]
theorem mem_skewSymmetric_iff {r : Type*} {W : Matrix r r ℝ} :
    W ∈ skewSymmetric r ↔ Wᵀ + W = 0 := Iff.rfl

/-- Tangent space `T_U V_{m,r} = {δU | δUᵀ * U + Uᵀ * δU = 0}` to the Stiefel manifold at `U`. -/
def stiefelTangent {m r : Type*} [Fintype m] (U : Matrix m r ℝ) :
    Submodule ℝ (Matrix m r ℝ) where
  carrier := {δU | δUᵀ * U + Uᵀ * δU = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add] at hA hB ⊢
    calc
      (Aᵀ * U + Bᵀ * U) + (Uᵀ * A + Uᵀ * B) = (Aᵀ * U + Uᵀ * A) + (Bᵀ * U + Uᵀ * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] at hA ⊢
    calc
      c • (Aᵀ * U) + c • (Uᵀ * A) = c • (Aᵀ * U + Uᵀ * A) := (smul_add c _ _).symm
      _ = 0 := by rw [hA, smul_zero]

@[simp]
theorem mem_stiefelTangent_iff {m r : Type*} [Fintype m] {U δU : Matrix m r ℝ} :
    δU ∈ stiefelTangent U ↔ δUᵀ * U + Uᵀ * δU = 0 := Iff.rfl

/-- Characterization `δU ∈ T_U V_{m,r} ↔ Uᵀ * δU ∈ so(r)`. -/
theorem mem_stiefelTangent_iff_mul_mem_skewSymmetric {m r : Type*} [Fintype m]
    (U δU : Matrix m r ℝ) :
    δU ∈ stiefelTangent U ↔ Uᵀ * δU ∈ skewSymmetric r := by
  simp [Matrix.transpose_mul]

/-- Linear assembly map `(δS, δU, δV) ↦ δU * S * Vᵀ + U * δS * Vᵀ + U * S * δVᵀ`
on `ℝ^{r×r} × T_U V_{m,r} × T_V V_{n,r}`. -/
def tangentDifferentialMap {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) :
    Matrix r r ℝ × stiefelTangent U × stiefelTangent V →ₗ[ℝ] Matrix m n ℝ where
  toFun p := p.2.1.1 * S * Vᵀ + U * p.1 * Vᵀ + U * S * p.2.2.1ᵀ
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.transpose_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_add]

theorem tangentDifferentialMap_apply {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (δS : Matrix r r ℝ) (δU : stiefelTangent U) (δV : stiefelTangent V) :
    tangentDifferentialMap U S V (δS, δU, δV) =
      δU.1 * S * Vᵀ + U * δS * Vᵀ + U * S * δV.1ᵀ := rfl

/-- Tangent space `T_Y M_r` to the rank-`r` matrix manifold at `Y = U * S * Vᵀ`. -/
def rankTangent {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) :
    Submodule ℝ (Matrix m n ℝ) :=
  LinearMap.range (tangentDifferentialMap U S V)

/-- Extended tangent map `(δS, δU, δV) ↦ (δY, Uᵀ * δU, Vᵀ * δV)` into
`Matrix m n ℝ × so(r) × so(r)`. -/
def extendedTangentMap {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) :
    Matrix r r ℝ × stiefelTangent U × stiefelTangent V →ₗ[ℝ]
      Matrix m n ℝ × skewSymmetric r × skewSymmetric r where
  toFun p :=
    (tangentDifferentialMap U S V p,
      ⟨Uᵀ * p.2.1.1, (mem_stiefelTangent_iff_mul_mem_skewSymmetric U p.2.1.1).mp p.2.1.2⟩,
      ⟨Vᵀ * p.2.2.1, (mem_stiefelTangent_iff_mul_mem_skewSymmetric V p.2.2.1).mp p.2.2.2⟩)
  map_add' p q := by
    ext <;> simp [map_add, Matrix.mul_add]
  map_smul' c p := by
    ext <;> simp [map_smul, Matrix.mul_smul]

/-- Gauge-fixed `δS = Uᵀ * δY * V` coordinate of a tangent vector `δY`. -/
def tangentCoordS {m n r : Type*} [Fintype m] [Fintype n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (δY : Matrix m n ℝ) : Matrix r r ℝ :=
  Uᵀ * δY * V

theorem tangentCoordS_def {m n r : Type*} [Fintype m] [Fintype n]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (δY : Matrix m n ℝ) :
    tangentCoordS U V δY = Uᵀ * δY * V := rfl

/-- Gauge-fixed `δU = P_U^⊥ * δY * V * S⁻¹` coordinate of a tangent vector `δY`. -/
noncomputable def tangentCoordU {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (δY : Matrix m n ℝ) : Matrix m r ℝ :=
  colProjOrth U * δY * V * S⁻¹

theorem tangentCoordU_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (δY : Matrix m n ℝ) :
    tangentCoordU U S V δY = colProjOrth U * δY * V * S⁻¹ := rfl

/-- Gauge-fixed `δV = P_V^⊥ * δYᵀ * U * S⁻¹ᵀ` coordinate of a tangent vector `δY`. -/
noncomputable def tangentCoordV {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (δY : Matrix m n ℝ) : Matrix n r ℝ :=
  colProjOrth V * δYᵀ * U * S⁻¹ᵀ

theorem tangentCoordV_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (δY : Matrix m n ℝ) :
    tangentCoordV U S V δY = colProjOrth V * δYᵀ * U * S⁻¹ᵀ := rfl

theorem transpose_mul_tangentCoordU {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U)
    (S : Matrix r r ℝ) (V : Matrix n r ℝ) (δY : Matrix m n ℝ) :
    Uᵀ * tangentCoordU U S V δY = 0 := by
  calc
    Uᵀ * (colProjOrth U * δY * V * S⁻¹) = (Uᵀ * colProjOrth U) * (δY * V * S⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [transpose_mul_colProjOrth hU, Matrix.zero_mul]

theorem transpose_mul_tangentCoordV {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : IsColumnOrthonormal V)
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (δY : Matrix m n ℝ) :
    Vᵀ * tangentCoordV U S V δY = 0 := by
  calc
    Vᵀ * (colProjOrth V * δYᵀ * U * S⁻¹ᵀ) = (Vᵀ * colProjOrth V) * (δYᵀ * U * S⁻¹ᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [transpose_mul_colProjOrth hV, Matrix.zero_mul]

theorem tangentCoordU_mem_stiefelTangent {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U)
    (S : Matrix r r ℝ) (V : Matrix n r ℝ) (δY : Matrix m n ℝ) :
    tangentCoordU U S V δY ∈ stiefelTangent U := by
  rw [mem_stiefelTangent_iff_mul_mem_skewSymmetric, transpose_mul_tangentCoordU hU]
  exact zero_mem _

theorem tangentCoordV_mem_stiefelTangent {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : IsColumnOrthonormal V)
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (δY : Matrix m n ℝ) :
    tangentCoordV U S V δY ∈ stiefelTangent V := by
  rw [mem_stiefelTangent_iff_mul_mem_skewSymmetric, transpose_mul_tangentCoordV hV]
  exact zero_mem _

section TangentIdentities

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq m] [DecidableEq n] [DecidableEq r]

/-- Explicit expansion of `δU * S * Vᵀ + U * δS * Vᵀ + U * S * δVᵀ` for the gauge-fixed
coordinates of an arbitrary ambient matrix `B : Matrix m n ℝ`. -/
theorem tangentCoord_assemble_eq {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hS : IsUnit S.det) (B : Matrix m n ℝ) :
    tangentCoordU U S V B * S * Vᵀ + U * tangentCoordS U V B * Vᵀ +
      U * S * (tangentCoordV U S V B)ᵀ =
        colProj U * B - colProj U * B * colProj V + B * colProj V := by
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have h1 : tangentCoordU U S V B * S * Vᵀ = colProjOrth U * B * colProj V := by
    calc
      (colProjOrth U * B * V * S⁻¹) * S * Vᵀ =
          colProjOrth U * B * V * (S⁻¹ * S) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = colProjOrth U * B * (V * Vᵀ) := by
          rw [hSS, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = colProjOrth U * B * colProj V := rfl
  have h2 : U * tangentCoordS U V B * Vᵀ = colProj U * B * colProj V := by
    simp only [tangentCoordS, colProj, Matrix.mul_assoc]
  have h3 : U * S * (tangentCoordV U S V B)ᵀ = colProj U * B * colProjOrth V := by
    have hV_trans : (tangentCoordV U S V B)ᵀ = S⁻¹ * Uᵀ * B * colProjOrth V := by
      simp only [tangentCoordV, Matrix.transpose_mul, Matrix.transpose_transpose,
        colProjOrth_transpose, Matrix.mul_assoc]
    calc
      U * S * (tangentCoordV U S V B)ᵀ = U * (S * S⁻¹) * Uᵀ * B * colProjOrth V := by
        rw [hV_trans]
        simp only [Matrix.mul_assoc]
      _ = colProj U * B * colProjOrth V := by
        rw [Matrix.mul_nonsing_inv S hS, Matrix.mul_one]
        simp only [colProj, Matrix.mul_assoc]
  rw [h1, h2, h3]
  simp only [colProj, colProjOrth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  abel

/-- Every tangent vector `δY ∈ T_Y M_r` is reconstructed by its gauge-fixed coordinates
`(tangentCoordS, tangentCoordU, tangentCoordV)`. -/
theorem tangentCoord_reconstruct {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    {δY : Matrix m n ℝ} (hδY : δY ∈ rankTangent U S V) :
    tangentCoordU U S V δY * S * Vᵀ + U * tangentCoordS U V δY * Vᵀ +
      U * S * (tangentCoordV U S V δY)ᵀ = δY := by
  rw [tangentCoord_assemble_eq hS]
  rcases hδY with ⟨⟨δS, ⟨δU, _⟩, ⟨δV, _⟩⟩, rfl⟩
  have hUU : Uᵀ * U = 1 := hU
  have hVV : Vᵀ * V = 1 := hV
  have hL1 : colProj U * (δU * S * Vᵀ) = U * (Uᵀ * δU) * S * Vᵀ := by
    simp only [colProj, Matrix.mul_assoc]
  have hL2 : colProj U * (U * δS * Vᵀ) = U * δS * Vᵀ := by
    calc
      U * Uᵀ * (U * δS * Vᵀ) = U * (Uᵀ * U) * δS * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * δS * Vᵀ := by rw [hUU, Matrix.mul_one]
  have hL3 : colProj U * (U * S * δVᵀ) = U * S * δVᵀ := by
    calc
      U * Uᵀ * (U * S * δVᵀ) = U * (Uᵀ * U) * S * δVᵀ := by simp only [Matrix.mul_assoc]
      _ = U * S * δVᵀ := by rw [hUU, Matrix.mul_one]
  have hR1 : (δU * S * Vᵀ) * colProj V = δU * S * Vᵀ := by
    calc
      δU * S * Vᵀ * (V * Vᵀ) = δU * S * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = δU * S * Vᵀ := by rw [hVV, Matrix.mul_one]
  have hR2 : (U * δS * Vᵀ) * colProj V = U * δS * Vᵀ := by
    calc
      U * δS * Vᵀ * (V * Vᵀ) = U * δS * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * δS * Vᵀ := by rw [hVV, Matrix.mul_one]
  have hR3 : (U * S * δVᵀ) * colProj V = U * S * (δVᵀ * V) * Vᵀ := by
    simp only [colProj, Matrix.mul_assoc]
  have hM1 : colProj U * (δU * S * Vᵀ) * colProj V = U * (Uᵀ * δU) * S * Vᵀ := by
    rw [hL1]
    calc
      U * (Uᵀ * δU) * S * Vᵀ * (V * Vᵀ) = U * (Uᵀ * δU) * S * (Vᵀ * V) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * (Uᵀ * δU) * S * Vᵀ := by rw [hVV, Matrix.mul_one]
  have hM2 : colProj U * (U * δS * Vᵀ) * colProj V = U * δS * Vᵀ := by
    rw [hL2, hR2]
  have hM3 : colProj U * (U * S * δVᵀ) * colProj V = U * S * (δVᵀ * V) * Vᵀ := by
    rw [hL3, hR3]
  rw [tangentDifferentialMap_apply, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, hM1, hM2, hM3, hL1, hL2, hL3, hR1, hR2, hR3]
  abel

/-- Uniqueness of `(δS, δU, δV)` under the orthogonality constraints `Uᵀ * δU = 0` and
`Vᵀ * δV = 0`. -/
theorem tangentCoord_unique {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    {δS : Matrix r r ℝ} {δU : Matrix m r ℝ} {δV : Matrix n r ℝ} {δY : Matrix m n ℝ}
    (h_eq : δU * S * Vᵀ + U * δS * Vᵀ + U * S * δVᵀ = δY)
    (h_orthU : Uᵀ * δU = 0) (h_orthV : Vᵀ * δV = 0) :
    δS = tangentCoordS U V δY ∧
      δU = tangentCoordU U S V δY ∧
      δV = tangentCoordV U S V δY := by
  have hδVT_V : δVᵀ * V = 0 := by
    have := congrArg Matrix.transpose h_orthV
    simpa [Matrix.transpose_mul] using this
  have hUU : Uᵀ * U = 1 := hU
  have hVV : Vᵀ * V = 1 := hV
  have hS_mul : δS = tangentCoordS U V δY := by
    rw [tangentCoordS, ← h_eq]
    calc
      δS = (Uᵀ * U) * δS * (Vᵀ * V) := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
      _ = (Uᵀ * δU) * S * (Vᵀ * V) + (Uᵀ * U) * δS * (Vᵀ * V) +
            (Uᵀ * U) * S * (δVᵀ * V) := by
          rw [h_orthU, hδVT_V]
          simp
      _ = Uᵀ * (δU * S * Vᵀ + U * δS * Vᵀ + U * S * δVᵀ) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hU_mul : δU = tangentCoordU U S V δY := by
    rw [tangentCoordU, ← h_eq]
    have hP_δU : colProjOrth U * δU = δU := by
      calc
        (1 - U * Uᵀ) * δU = δU - U * (Uᵀ * δU) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = δU := by rw [h_orthU, Matrix.mul_zero, sub_zero]
    have h_zero1 : colProjOrth U * (U * δS * Vᵀ) * V * S⁻¹ = 0 := by
      calc
        colProjOrth U * (U * δS * Vᵀ) * V * S⁻¹ =
            (colProjOrth U * U) * (δS * Vᵀ * V * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hU, Matrix.zero_mul]
    have h_zero2 : colProjOrth U * (U * S * δVᵀ) * V * S⁻¹ = 0 := by
      calc
        colProjOrth U * (U * S * δVᵀ) * V * S⁻¹ =
            (colProjOrth U * U) * (S * δVᵀ * V * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hU, Matrix.zero_mul]
    have h_keep : colProjOrth U * (δU * S * Vᵀ) * V * S⁻¹ = δU := by
      calc
        colProjOrth U * (δU * S * Vᵀ) * V * S⁻¹ =
            (colProjOrth U * δU) * (S * (Vᵀ * V) * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = δU * (S * S⁻¹) := by rw [hP_δU, hVV, Matrix.mul_one]
        _ = δU := by rw [Matrix.mul_nonsing_inv S hS, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul, h_keep, h_zero1, h_zero2, add_zero, add_zero]
  have hV_mul : δV = tangentCoordV U S V δY := by
    rw [tangentCoordV, ← h_eq]
    have hP_δV : colProjOrth V * δV = δV := by
      calc
        (1 - V * Vᵀ) * δV = δV - V * (Vᵀ * δV) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = δV := by rw [h_orthV, Matrix.mul_zero, sub_zero]
    have hST_inv : Sᵀ * S⁻¹ᵀ = 1 := by
      have h1 := congrArg Matrix.transpose (Matrix.nonsing_inv_mul S hS)
      simpa [Matrix.transpose_mul] using h1
    have h_zero1 : colProjOrth V * (δU * S * Vᵀ)ᵀ * U * S⁻¹ᵀ = 0 := by
      calc
        colProjOrth V * (δU * S * Vᵀ)ᵀ * U * S⁻¹ᵀ =
            (colProjOrth V * V) * (Sᵀ * δUᵀ * U * S⁻¹ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hV, Matrix.zero_mul]
    have h_zero2 : colProjOrth V * (U * δS * Vᵀ)ᵀ * U * S⁻¹ᵀ = 0 := by
      calc
        colProjOrth V * (U * δS * Vᵀ)ᵀ * U * S⁻¹ᵀ =
            (colProjOrth V * V) * (δSᵀ * Uᵀ * U * S⁻¹ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [colProjOrth_mul_self_right hV, Matrix.zero_mul]
    have h_keep : colProjOrth V * (U * S * δVᵀ)ᵀ * U * S⁻¹ᵀ = δV := by
      calc
        colProjOrth V * (U * S * δVᵀ)ᵀ * U * S⁻¹ᵀ =
            (colProjOrth V * δV) * (Sᵀ * (Uᵀ * U) * S⁻¹ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = δV * (Sᵀ * S⁻¹ᵀ) := by rw [hP_δV, hUU, Matrix.mul_one]
        _ = δV := by rw [hST_inv, Matrix.mul_one]
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      h_zero1, h_zero2, h_keep, zero_add, zero_add]
  exact ⟨hS_mul, hU_mul, hV_mul⟩

end TangentIdentities

end TangentSpaces

section RiemannianGradient

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
  [DecidableEq m] [DecidableEq n] [DecidableEq r]

/-- Proposition 1 (Koch–Lubich 2007): the tangent-space projection
`∇Y = ∇U * S * Vᵀ + U * ∇S * Vᵀ + U * S * ∇Vᵀ` with
`∇S = Uᵀ * ∇A * V`, `∇U = P_U^⊥ * ∇A * V * S⁻¹`, `∇V = P_V^⊥ * ∇Aᵀ * U * S⁻¹ᵀ`
lies in `T_Y M_r` and satisfies the Galerkin orthogonality condition
`⟪∇Y - ∇A, δY⟫_ℝ = 0` for every `δY ∈ T_Y M_r`. -/
theorem prop_koch_lubich_tangent_proj {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    (gradA : Matrix m n ℝ) :
    let gradS := tangentCoordS U V gradA
    let gradU := tangentCoordU U S V gradA
    let gradV := tangentCoordV U S V gradA
    let gradY := gradU * S * Vᵀ + U * gradS * Vᵀ + U * S * gradVᵀ
    gradY ∈ rankTangent U S V ∧ ∀ δY ∈ rankTangent U S V, ⟪gradY - gradA, δY⟫_ℝ = 0 := by
  intro gradS gradU gradV gradY
  refine ⟨?_, ?_⟩
  · refine ⟨(gradS, ⟨gradU, tangentCoordU_mem_stiefelTangent hU S V gradA⟩,
      ⟨gradV, tangentCoordV_mem_stiefelTangent hV U S gradA⟩), rfl⟩
  · intro δY hδY
    have h_gradY : gradY = colProj U * gradA - colProj U * gradA * colProj V +
        gradA * colProj V := tangentCoord_assemble_eq hS gradA
    have h_diff : gradY - gradA = -(colProjOrth U * gradA * colProjOrth V) := by
      rw [h_gradY]
      simp only [colProj, colProjOrth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [h_diff, inner_neg_left, neg_eq_zero, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rcases hδY with ⟨⟨δS, ⟨δU, _⟩, ⟨δV, _⟩⟩, rfl⟩
    have h_orth1 : colProjOrth U * U = 0 := colProjOrth_mul_self_right hU
    have h_orth2 : Vᵀ * colProjOrth V = 0 := by
      simpa [colProjOrth_transpose] using congrArg Matrix.transpose (colProjOrth_mul_self_right hV)
    have h_t2 :
        (colProjOrth U * gradA * colProjOrth V)ᵀ * (U * δS * Vᵀ) = 0 := by
      calc
        (colProjOrth U * gradA * colProjOrth V)ᵀ * (U * δS * Vᵀ) =
            colProjOrth V * gradAᵀ * (colProjOrth U * U) * δS * Vᵀ := by
          simp only [Matrix.transpose_mul, colProjOrth_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [h_orth1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    have h_t3 :
        (colProjOrth U * gradA * colProjOrth V)ᵀ * (U * S * δVᵀ) = 0 := by
      calc
        (colProjOrth U * gradA * colProjOrth V)ᵀ * (U * S * δVᵀ) =
            colProjOrth V * gradAᵀ * (colProjOrth U * U) * S * δVᵀ := by
          simp only [Matrix.transpose_mul, colProjOrth_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [h_orth1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    have h_prod :
        (colProjOrth U * gradA * colProjOrth V)ᵀ *
          tangentDifferentialMap U S V (δS, ⟨δU, ‹_›⟩, ⟨δV, ‹_›⟩) =
        (colProjOrth V * gradAᵀ * colProjOrth U * δU * S) * Vᵀ := by
      rw [tangentDifferentialMap_apply, Matrix.mul_add, Matrix.mul_add, h_t2, h_t3,
        add_zero, add_zero]
      simp only [Matrix.transpose_mul, colProjOrth_transpose, Matrix.mul_assoc]
    rw [h_prod, Matrix.trace_mul_cycle]
    have h_zero : Vᵀ * (colProjOrth V * gradAᵀ * colProjOrth U * δU) * S = 0 := by
      calc
        Vᵀ * (colProjOrth V * gradAᵀ * colProjOrth U * δU) * S =
            (Vᵀ * colProjOrth V) * (gradAᵀ * colProjOrth U * δU * S) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h_orth2, Matrix.zero_mul]
    rw [h_zero, Matrix.trace_zero]

/-- Proposition 1 (Global optimality on `T_Y M_r`): `gradY` is the unique global minimizer of
`(1 / 2) * ‖δY - ∇A‖_F ^ 2` over `δY ∈ T_Y M_r`. -/
theorem prop_koch_lubich_optimality {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsColumnOrthonormal U) (hV : IsColumnOrthonormal V) (hS : IsUnit S.det)
    (gradA : Matrix m n ℝ) {δY : Matrix m n ℝ} (hδY : δY ∈ rankTangent U S V) :
    let gradY :=
      tangentCoordU U S V gradA * S * Vᵀ + U * tangentCoordS U V gradA * Vᵀ +
        U * S * (tangentCoordV U S V gradA)ᵀ
    (1 / 2 : ℝ) * ‖gradY - gradA‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖δY - gradA‖ ^ 2 ∧
      ((1 / 2 : ℝ) * ‖δY - gradA‖ ^ 2 = (1 / 2 : ℝ) * ‖gradY - gradA‖ ^ 2 ↔ δY = gradY) := by
  intro gradY
  obtain ⟨h_mem, h_gal⟩ := prop_koch_lubich_tangent_proj hU hV hS gradA
  have h_sub_mem : gradY - δY ∈ rankTangent U S V := Submodule.sub_mem _ h_mem hδY
  have h_orth : ⟪gradY - gradA, gradY - δY⟫_ℝ = 0 := h_gal (gradY - δY) h_sub_mem
  have h_decomp : δY - gradA = (gradY - gradA) - (gradY - δY) := by abel
  have h_pyth : ‖δY - gradA‖ ^ 2 = ‖gradY - gradA‖ ^ 2 + ‖gradY - δY‖ ^ 2 := by
    rw [h_decomp, norm_sub_sq_real, h_orth]
    ring
  refine ⟨?_, ?_⟩
  · have h_nonneg : 0 ≤ ‖gradY - δY‖ ^ 2 := sq_nonneg _
    linarith
  · constructor
    · intro h_eq
      have h_norm_sq : ‖gradY - δY‖ ^ 2 = 0 := by linarith
      have h_norm : ‖gradY - δY‖ = 0 := sq_eq_zero_iff.mp h_norm_sq
      exact (sub_eq_zero.mp (norm_eq_zero.mp h_norm)).symm
    · rintro rfl
      rfl

end RiemannianGradient

end Papers.arxiv_2202_06482
