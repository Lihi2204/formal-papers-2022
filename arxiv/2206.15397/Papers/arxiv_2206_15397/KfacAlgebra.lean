module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Randomized
   K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra", arXiv:2206.15397 (v1),
   https://arxiv.org/abs/2206.15397. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# K-FAC Kronecker-Product Algebra, Damped Eigendecomposition, and Woodbury Low-Rank Inversion

Formalization of the matrix-algebraic foundations of Kronecker-Factored Approximate Curvature
(K-FAC), Randomized SVD K-FAC (`RS-KFAC`), and Symmetric Randomized EVD K-FAC (`SRE-KFAC`) from
Sections 2.1, 4.1, and 4.2 of Constantin Octavian Puiu, *Randomized K-FACs: Speeding up K-FAC with
Randomized Numerical Linear Algebra* (`arXiv:2206.15397v1`).

## Main declarations

- `Papers.arxiv_2206_15397.kfacBlock`, `Papers.arxiv_2206_15397.kfacFisherMatrix`: single-layer
  K-FAC Kronecker factor `(A * Aᵀ) ⊗ₖ (G * Gᵀ)` and multi-layer block-diagonal K-FAC Fisher
  matrix, together with symmetry (`kfacBlock_isSymm`,
  `kfacFisherMatrix_isSymm`) and positive semidefiniteness (`kfacBlock_posSemidef`).
- `Papers.arxiv_2206_15397.kronecker_inv_mulVec_vec`: Kronecker-product inverse action
  `(𝒜 ⊗ₖ Γ)⁻¹ *ᵥ vec X = vec (Γ⁻¹ * X * (𝒜⁻¹)ᵀ)` (and `vec (Γ⁻¹ * X * 𝒜⁻¹)` when `𝒜` is
  symmetric).
- `Papers.arxiv_2206_15397.dampedEigInv`, `Papers.arxiv_2206_15397.dampedEigInv_eq_inv`:
  damped eigendecomposition inverse `U * (D + lam • 1)⁻¹ * Uᵀ = (A + lam • 1)⁻¹` for an orthogonal
  eigendecomposition `A = U * D * Uᵀ` (`Uᵀ * U = 1`).
- `Papers.arxiv_2206_15397.kfacStepMatrix`, `Papers.arxiv_2206_15397.kfacStepVec`,
  `Papers.arxiv_2206_15397.kfacStepVec_eq_kronecker_inv`: exact K-FAC preconditioned gradient
  step (Algorithm 1) and its equivalence to solving the damped Kronecker system.
- `Papers.arxiv_2206_15397.woodburyLowRankInv`,
  `Papers.arxiv_2206_15397.woodburyLowRankInv_mul_eq`,
  `Papers.arxiv_2206_15397.woodburyLowRankInv_isUnit_and_eq_inv`: Sherman–Morrison–Woodbury
  damped low-rank inverse identity `(Ũ * D̃ * Ũᵀ + lam • 1)⁻¹ * V = Ũ * ((D̃ + lam • 1)⁻¹ -
  lam⁻¹ • 1) * Ũᵀ * V + lam⁻¹ • V` for orthonormal columns `Ũᵀ * Ũ = 1`.
- `Papers.arxiv_2206_15397.rskfacStepMatrix`, `Papers.arxiv_2206_15397.rskfacStepVec`,
  `Papers.arxiv_2206_15397.srekfacStepMatrix`, `Papers.arxiv_2206_15397.srekfacStepVec`,
  `Papers.arxiv_2206_15397.rskfacStepVec_eq_kronecker_inv_of_exact_factors`: `RS-KFAC`
  (Algorithm 4) and `SRE-KFAC` (Algorithm 5) layer updates, their Woodbury damped-inverse
  representation, and exact agreement with K-FAC when the low-rank factors recover `𝒜̄` and `Γ̄`.

## Source correspondence

Compiled source `Randomized_KFACS_arxiv_v3.tex`
(`arXiv:2206.15397v1`):
- Section 2.1 (`\label{KFAC_matrix_defn}` and Kronecker inverse identity): `kfacBlock`,
  `kfacBlock_isSymm`, `kfacBlock_posSemidef`, `kfacFisherMatrix`, `kfacFisherMatrix_isSymm`,
  `kronecker_inv_mulVec_vec`, `kronecker_symm_inv_mulVec_vec`, `kronecker_damped_inv_mulVec_vec`.
- Section 2.1, Algorithm 1 (`\textsc{k-fac}`): `dampedEigInv`, `dampedEigInv_isUnit_and_eq_inv`,
  `dampedEigInv_eq_inv`, `kfacStepMatrix`, `kfacStepVec`, `kfacStepVec_eq_kronecker_inv`.
- Section 4.1 (`\label{inversion_from_RSVD}` and Algorithm 4 `\label{RS_KFAC_algorithm}`):
  `woodburyLowRankInv`, `woodburyLowRankInv_mul_eq`, `mul_woodburyLowRankInv_eq_one`,
  `woodburyLowRankInv_mul_eq_one`, `woodburyLowRankInv_isUnit_and_eq_inv`, `rskfacStepMatrix`,
  `rskfacStepVec`, `rskfacStepMatrix_eq_damped_inv`,
  `rskfacStepVec_eq_kronecker_inv_of_exact_factors`.
- Section 4.2 (Algorithm 5 `\textsc{sre-kfac}`): `srekfacStepMatrix`, `srekfacStepVec`,
  `srekfacStepMatrix_eq_rskfacStepMatrix`.

## Formalization Notes

None for the matrix-algebraic identities in Sections 2.1, 4.1, and 4.2.
-/

@[expose] public section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2206_15397

/-! ### 1. K-FAC Kronecker-Product Factors and Vectorized Inversion (Section 2.1) -/

section KroneckerFactors

/-- Single-layer K-FAC Kronecker-product approximation `(A * Aᵀ) ⊗ₖ (G * Gᵀ)` of the Fisher
information block for activation matrix `A` and pre-activation gradient matrix `G`. -/
def kfacBlock {dA nA dG nG R : Type*} [CommRing R] [Fintype nA] [Fintype nG]
    (A : Matrix dA nA R) (G : Matrix dG nG R) :
    Matrix (dA × dG) (dA × dG) R :=
  (A * Aᵀ) ⊗ₖ (G * Gᵀ)

/-- Definitional expansion of `kfacBlock`. -/
theorem kfacBlock_def {dA nA dG nG R : Type*} [CommRing R] [Fintype nA] [Fintype nG]
    (A : Matrix dA nA R) (G : Matrix dG nG R) :
    kfacBlock A G = (A * Aᵀ) ⊗ₖ (G * Gᵀ) :=
  rfl

/-- Every K-FAC Kronecker block `(A * Aᵀ) ⊗ₖ (G * Gᵀ)` is symmetric. -/
theorem kfacBlock_isSymm {dA nA dG nG R : Type*} [CommRing R] [Fintype nA] [Fintype nG]
    (A : Matrix dA nA R) (G : Matrix dG nG R) :
    (kfacBlock A G).IsSymm := by
  rw [kfacBlock_def, Matrix.IsSymm, Matrix.transpose_kronecker,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Over `ℝ`, every K-FAC Kronecker block `(A * Aᵀ) ⊗ₖ (G * Gᵀ)` is positive semidefinite. -/
theorem kfacBlock_posSemidef {dA nA dG nG : Type*} [Finite dA] [Fintype nA]
    [Finite dG] [Fintype nG]
    (A : Matrix dA nA ℝ) (G : Matrix dG nG ℝ) :
    (kfacBlock A G).PosSemidef := by
  let _ := Fintype.ofFinite dA
  let _ := Fintype.ofFinite dG
  rw [kfacBlock_def, Matrix.mul_kronecker_mul A Aᵀ G Gᵀ, ← Matrix.transpose_kronecker]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (A ⊗ₖ G)

private lemma kronecker_mulVec_vec {dA dG R : Type*} [CommRing R] [Fintype dA] [Fintype dG]
    (𝒜 : Matrix dA dA R) (Γ : Matrix dG dG R) (X : Matrix dG dA R) :
    (𝒜 ⊗ₖ Γ) *ᵥ X.vec = (Γ * X * 𝒜ᵀ).vec :=
  Matrix.kronecker_mulVec_vec_of_commute Γ X 𝒜 fun _ _ _ ↦ Commute.all _ _

private lemma nonsing_inv_unit_eq {d R : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    (u : (Matrix d d R)ˣ) : ((u : Matrix d d R))⁻¹ = (u⁻¹ : Units _) :=
  Matrix.inv_eq_right_inv u.mul_inv

/-- **Kronecker-product inverse action (Section 2.1)**: when `𝒜` and `Γ` are invertible matrices
over a commutative ring `R`, applying `(𝒜 ⊗ₖ Γ)⁻¹` to `vec X` yields `vec (Γ⁻¹ * X * (𝒜⁻¹)ᵀ)`. -/
theorem kronecker_inv_mulVec_vec {dA dG R : Type*} [CommRing R]
    [Fintype dA] [DecidableEq dA] [Fintype dG] [DecidableEq dG]
    {𝒜 : Matrix dA dA R} {Γ : Matrix dG dG R} (hA : IsUnit 𝒜) (hG : IsUnit Γ)
    (X : Matrix dG dA R) :
    (𝒜 ⊗ₖ Γ)⁻¹ *ᵥ X.vec = (Γ⁻¹ * X * (𝒜⁻¹)ᵀ).vec := by
  obtain ⟨uA, rfl⟩ := hA
  obtain ⟨uG, rfl⟩ := hG
  have hinv : ((uA : Matrix dA dA R) ⊗ₖ (uG : Matrix dG dG R)) *
      ((uA⁻¹ : Units _) ⊗ₖ (uG⁻¹ : Units _)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  have hinv' : ((uA : Matrix dA dA R) ⊗ₖ (uG : Matrix dG dG R))⁻¹ =
      (uA⁻¹ : Units _) ⊗ₖ (uG⁻¹ : Units _) :=
    Matrix.inv_eq_right_inv hinv
  rw [hinv', kronecker_mulVec_vec, nonsing_inv_unit_eq uG, nonsing_inv_unit_eq uA]

/-- Symmetric specialization of `kronecker_inv_mulVec_vec`: when `𝒜` is symmetric (`𝒜ᵀ = 𝒜`),
`(𝒜 ⊗ₖ Γ)⁻¹ *ᵥ vec X = vec (Γ⁻¹ * X * 𝒜⁻¹)`. -/
theorem kronecker_symm_inv_mulVec_vec {dA dG R : Type*} [CommRing R]
    [Fintype dA] [DecidableEq dA] [Fintype dG] [DecidableEq dG]
    {𝒜 : Matrix dA dA R} {Γ : Matrix dG dG R}
    (hA_symm : 𝒜.IsSymm) (hA : IsUnit 𝒜) (hG : IsUnit Γ)
    (X : Matrix dG dA R) :
    (𝒜 ⊗ₖ Γ)⁻¹ *ᵥ X.vec = (Γ⁻¹ * X * 𝒜⁻¹).vec := by
  rw [kronecker_inv_mulVec_vec hA hG, Matrix.transpose_nonsing_inv, hA_symm.eq]

/-- Over `ℝ`, for symmetric positive semidefinite factors `𝒜` and `Γ` and positive damping
`0 < lam`, the damped Kronecker factor `(𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1)` is positive
definite and satisfies
`((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ vec X =
  vec ((Γ + lam • 1)⁻¹ * X * (𝒜 + lam • 1)⁻¹)`. -/
theorem kronecker_damped_inv_mulVec_vec {dA dG : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dG] [DecidableEq dG] {𝒜 : Matrix dA dA ℝ} {Γ : Matrix dG dG ℝ}
    (hA : 𝒜.PosSemidef) (hG : Γ.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix dG dA ℝ) :
    ((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ X.vec =
      ((Γ + lam • 1)⁻¹ * X * (𝒜 + lam • 1)⁻¹).vec := by
  have hAd : (𝒜 + lam • 1).PosDef := by
    simpa [add_comm] using
      ((Matrix.PosDef.one (n := dA) (R := ℝ)).smul hlam).add_posSemidef hA
  have hGd : (Γ + lam • 1).PosDef := by
    simpa [add_comm] using
      ((Matrix.PosDef.one (n := dG) (R := ℝ)).smul hlam).add_posSemidef hG
  exact kronecker_symm_inv_mulVec_vec hAd.isHermitian.isSymm hAd.isUnit hGd.isUnit X

/-- Multi-layer block-diagonal K-FAC Fisher approximation
(Equation (4)): `F^(KFAC) = blockdiag { 𝒜^(l) ⊗ₖ Γ^(l) }_{l}`. -/
def kfacFisherMatrix {L : Type*} [DecidableEq L] {dA dG : L → Type*}
    {R : Type*} [CommRing R]
    (𝒜 : ∀ l : L, Matrix (dA l) (dA l) R) (Γ : ∀ l : L, Matrix (dG l) (dG l) R) :
    Matrix (Σ l : L, dA l × dG l) (Σ l : L, dA l × dG l) R :=
  Matrix.blockDiagonal' fun l ↦ 𝒜 l ⊗ₖ Γ l

/-- Definitional expansion of `kfacFisherMatrix`. -/
theorem kfacFisherMatrix_def {L : Type*} [DecidableEq L] {dA dG : L → Type*}
    {R : Type*} [CommRing R]
    (𝒜 : ∀ l : L, Matrix (dA l) (dA l) R) (Γ : ∀ l : L, Matrix (dG l) (dG l) R) :
    kfacFisherMatrix 𝒜 Γ = Matrix.blockDiagonal' fun l ↦ 𝒜 l ⊗ₖ Γ l :=
  rfl

/-- `kfacFisherMatrix 𝒜 Γ` is symmetric whenever every layer factor `𝒜 l` and `Γ l` is
symmetric. -/
theorem kfacFisherMatrix_isSymm {L : Type*} [DecidableEq L] {dA dG : L → Type*}
    {R : Type*} [CommRing R]
    {𝒜 : ∀ l : L, Matrix (dA l) (dA l) R} {Γ : ∀ l : L, Matrix (dG l) (dG l) R}
    (hA : ∀ l, (𝒜 l).IsSymm) (hG : ∀ l, (Γ l).IsSymm) :
    (kfacFisherMatrix 𝒜 Γ).IsSymm := by
  rw [kfacFisherMatrix_def, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1
  ext l
  rw [Matrix.transpose_kronecker, (hA l).eq, (hG l).eq]

end KroneckerFactors

/-! ### 2. Damped Eigendecomposition Inverse and Exact K-FAC Layer Step (Algorithm 1) -/

section ExactKfacStep

/-- Damped inverse `U * (D + lam • 1)⁻¹ * Uᵀ` computed from an orthogonal eigendecomposition
`A = U * D * Uᵀ` (Algorithm 1, lines 12–15). -/
noncomputable def dampedEigInv {d R : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    (U D : Matrix d d R) (lam : R) : Matrix d d R :=
  U * (D + lam • 1)⁻¹ * Uᵀ

/-- Definitional expansion of `dampedEigInv`. -/
theorem dampedEigInv_def {d R : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    (U D : Matrix d d R) (lam : R) :
    dampedEigInv U D lam = U * (D + lam • 1)⁻¹ * Uᵀ :=
  rfl

/-- If `A = U * D * Uᵀ` with `Uᵀ * U = 1` and `D + lam • 1` is invertible, then `A + lam • 1` is
invertible with inverse `dampedEigInv U D lam`. -/
theorem dampedEigInv_isUnit_and_eq_inv {d R : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    {A U D : Matrix d d R} {lam : R}
    (horth : Uᵀ * U = 1) (heig : A = U * D * Uᵀ) (hunit : IsUnit (D + lam • 1)) :
    IsUnit (A + lam • 1) ∧ dampedEigInv U D lam = (A + lam • 1)⁻¹ := by
  have horth' : U * Uᵀ = 1 := mul_eq_one_comm.mp horth
  obtain ⟨u, hu⟩ := hunit
  have hinv_u : (D + lam • 1)⁻¹ = (u⁻¹ : Units _) := by
    rw [← hu]
    exact nonsing_inv_unit_eq u
  have hmul_r : (A + lam • 1) * dampedEigInv U D lam = 1 := by
    calc (A + lam • 1) * (U * (D + lam • 1)⁻¹ * Uᵀ)
        = (U * D * Uᵀ + lam • (U * Uᵀ)) * (U * (D + lam • 1)⁻¹ * Uᵀ) := by
          rw [heig, horth']
      _ = U * ((D + lam • 1) * (Uᵀ * U) * (D + lam • 1)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_assoc]
      _ = U * ((D + lam • 1) * (D + lam • 1)⁻¹) * Uᵀ := by
          rw [horth, Matrix.mul_one]
      _ = 1 := by
          rw [hinv_u, ← hu, Units.mul_inv, Matrix.mul_one, horth']
  have hmul_l : dampedEigInv U D lam * (A + lam • 1) = 1 := by
    calc (U * (D + lam • 1)⁻¹ * Uᵀ) * (A + lam • 1)
        = (U * (D + lam • 1)⁻¹ * Uᵀ) * (U * D * Uᵀ + lam • (U * Uᵀ)) := by
          rw [heig, horth']
      _ = U * ((D + lam • 1)⁻¹ * (Uᵀ * U) * (D + lam • 1)) * Uᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = U * ((D + lam • 1)⁻¹ * (D + lam • 1)) * Uᵀ := by
          rw [horth, Matrix.mul_one]
      _ = 1 := by
          rw [hinv_u, ← hu, Units.inv_mul, Matrix.mul_one, horth']
  refine ⟨⟨⟨A + lam • 1, dampedEigInv U D lam, hmul_r, hmul_l⟩, rfl⟩, ?_⟩
  exact (Matrix.inv_eq_right_inv hmul_r).symm

/-- Orthogonal eigendecomposition damped inverse identity `dampedEigInv U D lam = (A + lam • 1)⁻¹`.
-/
theorem dampedEigInv_eq_inv {d R : Type*} [CommRing R] [Fintype d] [DecidableEq d]
    {A U D : Matrix d d R} {lam : R}
    (horth : Uᵀ * U = 1) (heig : A = U * D * Uᵀ) (hunit : IsUnit (D + lam • 1)) :
    dampedEigInv U D lam = (A + lam • 1)⁻¹ :=
  (dampedEigInv_isUnit_and_eq_inv horth heig hunit).2

/-- Matrix-shaped K-FAC layer update (Algorithm 1, lines 14–15):
`S = dampedEigInv U_G D_G lam * J * dampedEigInv U_A D_A lam` where `J = Mat(g)`. -/
noncomputable def kfacStepMatrix {dA dG R : Type*} [CommRing R]
    [Fintype dA] [DecidableEq dA] [Fintype dG] [DecidableEq dG]
    (U_A D_A : Matrix dA dA R) (U_G D_G : Matrix dG dG R)
    (J : Matrix dG dA R) (lam : R) : Matrix dG dA R :=
  dampedEigInv U_G D_G lam * J * dampedEigInv U_A D_A lam

/-- Vectorized K-FAC layer update `s = vec (kfacStepMatrix ...)` (Algorithm 1, line 15). -/
noncomputable def kfacStepVec {dA dG R : Type*} [CommRing R]
    [Fintype dA] [DecidableEq dA] [Fintype dG] [DecidableEq dG]
    (U_A D_A : Matrix dA dA R) (U_G D_G : Matrix dG dG R)
    (J : Matrix dG dA R) (lam : R) : dA × dG → R :=
  (kfacStepMatrix U_A D_A U_G D_G J lam).vec

/-- Exact K-FAC layer update agrees with applying the inverse of the damped Kronecker block
`((𝒜̄ + lam • 1) ⊗ₖ (Γ̄ + lam • 1))⁻¹` to `vec J` whenever `𝒜̄` is symmetric and `𝒜̄`, `Γ̄` are
diagonalized by orthogonal matrices `U_A`, `U_G`. -/
theorem kfacStepVec_eq_kronecker_inv {dA dG R : Type*} [CommRing R]
    [Fintype dA] [DecidableEq dA] [Fintype dG] [DecidableEq dG]
    {𝒜 U_A D_A : Matrix dA dA R} {Γ U_G D_G : Matrix dG dG R} {lam : R}
    (hA_symm : 𝒜.IsSymm)
    (hA_orth : U_Aᵀ * U_A = 1) (hA_eig : 𝒜 = U_A * D_A * U_Aᵀ)
    (hA_unit : IsUnit (D_A + lam • 1))
    (hG_orth : U_Gᵀ * U_G = 1) (hG_eig : Γ = U_G * D_G * U_Gᵀ)
    (hG_unit : IsUnit (D_G + lam • 1))
    (J : Matrix dG dA R) :
    kfacStepVec U_A D_A U_G D_G J lam =
      ((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ J.vec := by
  obtain ⟨hAd_unit, hA_inv⟩ := dampedEigInv_isUnit_and_eq_inv hA_orth hA_eig hA_unit
  obtain ⟨hGd_unit, hG_inv⟩ := dampedEigInv_isUnit_and_eq_inv hG_orth hG_eig hG_unit
  have hAd_symm : (𝒜 + lam • (1 : Matrix dA dA R)).IsSymm :=
    hA_symm.add (Matrix.isSymm_one.smul lam)
  rw [kfacStepVec, kfacStepMatrix, hA_inv, hG_inv,
    kronecker_symm_inv_mulVec_vec hAd_symm hAd_unit hGd_unit]

end ExactKfacStep

/-! ### 3. Woodbury Low-Rank Damped Inverse and RS-KFAC / SRE-KFAC Updates (Sections 4.1–4.2) -/

section WoodburyLowRank

/-- Sherman–Morrison–Woodbury damped inverse operator
(Equation (11)):
`Ũ * ((D̃ + lam • 1)⁻¹ - lam⁻¹ • 1) * Ũᵀ + lam⁻¹ • 1`. -/
noncomputable def woodburyLowRankInv {d r R : Type*} [Field R]
    [DecidableEq d] [Fintype r] [DecidableEq r]
    (U_tilde : Matrix d r R) (D_tilde : Matrix r r R) (lam : R) : Matrix d d R :=
  U_tilde * ((D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1) * U_tildeᵀ + lam⁻¹ • 1

/-- Definitional expansion of `woodburyLowRankInv`. -/
theorem woodburyLowRankInv_def {d r R : Type*} [Field R]
    [DecidableEq d] [Fintype r] [DecidableEq r]
    (U_tilde : Matrix d r R) (D_tilde : Matrix r r R) (lam : R) :
    woodburyLowRankInv U_tilde D_tilde lam =
      U_tilde * ((D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1) * U_tildeᵀ + lam⁻¹ • 1 :=
  rfl

/-- Right inverse identity for `woodburyLowRankInv`: when `Ũᵀ * Ũ = 1`, `lam ≠ 0`, and
`D̃ + lam • 1` is invertible, `(Ũ * D̃ * Ũᵀ + lam • 1) * woodburyLowRankInv Ũ D̃ lam = 1`. -/
theorem mul_woodburyLowRankInv_eq_one {d r R : Type*} [Field R]
    [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {U_tilde : Matrix d r R} {D_tilde : Matrix r r R} {lam : R}
    (horth : U_tildeᵀ * U_tilde = 1) (hlam : lam ≠ 0) (hunit : IsUnit (D_tilde + lam • 1)) :
    (U_tilde * D_tilde * U_tildeᵀ + lam • 1) * woodburyLowRankInv U_tilde D_tilde lam = 1 := by
  obtain ⟨u, hu⟩ := hunit
  have hinv_u : (D_tilde + lam • 1)⁻¹ = (u⁻¹ : Units _) := by
    rw [← hu]
    exact nonsing_inv_unit_eq u
  have hinner : (D_tilde + lam • 1) * ((D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1) =
      1 - lam⁻¹ • (D_tilde + lam • 1) := by
    rw [Matrix.mul_sub, hinv_u, ← hu, Units.mul_inv, Matrix.mul_smul, Matrix.mul_one]
  set M := (D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1
  have h1 : (U_tilde * D_tilde * U_tildeᵀ) * (U_tilde * M * U_tildeᵀ) =
      U_tilde * (D_tilde * M) * U_tildeᵀ := by
    calc (U_tilde * D_tilde * U_tildeᵀ) * (U_tilde * M * U_tildeᵀ)
        = U_tilde * (D_tilde * (U_tildeᵀ * U_tilde) * M) * U_tildeᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U_tilde * (D_tilde * M) * U_tildeᵀ := by
          rw [horth, Matrix.mul_one]
  have h2 : (lam • (1 : Matrix d d R)) * (U_tilde * M * U_tildeᵀ) =
      U_tilde * ((lam • 1) * M) * U_tildeᵀ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
  have h3 : (U_tilde * D_tilde * U_tildeᵀ) * (lam⁻¹ • (1 : Matrix d d R)) =
      U_tilde * (lam⁻¹ • D_tilde) * U_tildeᵀ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h4 : (lam • (1 : Matrix d d R)) * (lam⁻¹ • (1 : Matrix d d R)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam,
      one_smul, Matrix.mul_one]
  have hmat : (1 - lam⁻¹ • (D_tilde + lam • 1)) + lam⁻¹ • D_tilde = (0 : Matrix r r R) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    abel
  calc (U_tilde * D_tilde * U_tildeᵀ + lam • 1) * woodburyLowRankInv U_tilde D_tilde lam
      = ((U_tilde * D_tilde * U_tildeᵀ) * (U_tilde * M * U_tildeᵀ) +
          (lam • 1) * (U_tilde * M * U_tildeᵀ)) +
          ((U_tilde * D_tilde * U_tildeᵀ) * (lam⁻¹ • 1) +
            (lam • 1) * (lam⁻¹ • 1)) := by
        rw [woodburyLowRankInv_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    _ = U_tilde * ((D_tilde + lam • 1) * M) * U_tildeᵀ +
          U_tilde * (lam⁻¹ • D_tilde) * U_tildeᵀ + 1 := by
        rw [h1, h2, h3, h4, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, add_assoc]
    _ = U_tilde * ((1 - lam⁻¹ • (D_tilde + lam • 1)) + lam⁻¹ • D_tilde) * U_tildeᵀ + 1 := by
        rw [hinner, ← Matrix.add_mul, ← Matrix.mul_add]
    _ = 1 := by
        rw [hmat, Matrix.mul_zero, Matrix.zero_mul, zero_add]

/-- Left inverse identity for `woodburyLowRankInv`: when `Ũᵀ * Ũ = 1`, `lam ≠ 0`, and
`D̃ + lam • 1` is invertible, `woodburyLowRankInv Ũ D̃ lam * (Ũ * D̃ * Ũᵀ + lam • 1) = 1`. -/
theorem woodburyLowRankInv_mul_eq_one {d r R : Type*} [Field R]
    [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {U_tilde : Matrix d r R} {D_tilde : Matrix r r R} {lam : R}
    (horth : U_tildeᵀ * U_tilde = 1) (hlam : lam ≠ 0) (hunit : IsUnit (D_tilde + lam • 1)) :
    woodburyLowRankInv U_tilde D_tilde lam * (U_tilde * D_tilde * U_tildeᵀ + lam • 1) = 1 := by
  obtain ⟨u, hu⟩ := hunit
  have hinv_u : (D_tilde + lam • 1)⁻¹ = (u⁻¹ : Units _) := by
    rw [← hu]
    exact nonsing_inv_unit_eq u
  have hinner : ((D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1) * (D_tilde + lam • 1) =
      1 - lam⁻¹ • (D_tilde + lam • 1) := by
    rw [Matrix.sub_mul, hinv_u, ← hu, Units.inv_mul, Matrix.smul_mul, Matrix.one_mul]
  set M := (D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1
  have h1 : (U_tilde * M * U_tildeᵀ) * (U_tilde * D_tilde * U_tildeᵀ) =
      U_tilde * (M * D_tilde) * U_tildeᵀ := by
    calc (U_tilde * M * U_tildeᵀ) * (U_tilde * D_tilde * U_tildeᵀ)
        = U_tilde * (M * (U_tildeᵀ * U_tilde) * D_tilde) * U_tildeᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U_tilde * (M * D_tilde) * U_tildeᵀ := by
          rw [horth, Matrix.mul_one]
  have h2 : (U_tilde * M * U_tildeᵀ) * (lam • (1 : Matrix d d R)) =
      U_tilde * (M * (lam • 1)) * U_tildeᵀ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h3 : (lam⁻¹ • (1 : Matrix d d R)) * (U_tilde * D_tilde * U_tildeᵀ) =
      U_tilde * (lam⁻¹ • D_tilde) * U_tildeᵀ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
  have h4 : (lam⁻¹ • (1 : Matrix d d R)) * (lam • (1 : Matrix d d R)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam,
      one_smul, Matrix.mul_one]
  have hmat : (1 - lam⁻¹ • (D_tilde + lam • 1)) + lam⁻¹ • D_tilde = (0 : Matrix r r R) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    abel
  calc woodburyLowRankInv U_tilde D_tilde lam * (U_tilde * D_tilde * U_tildeᵀ + lam • 1)
      = ((U_tilde * M * U_tildeᵀ) * (U_tilde * D_tilde * U_tildeᵀ) +
          (U_tilde * M * U_tildeᵀ) * (lam • 1)) +
          ((lam⁻¹ • 1) * (U_tilde * D_tilde * U_tildeᵀ) +
            (lam⁻¹ • 1) * (lam • 1)) := by
        rw [woodburyLowRankInv_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = U_tilde * (M * (D_tilde + lam • 1)) * U_tildeᵀ +
          U_tilde * (lam⁻¹ • D_tilde) * U_tildeᵀ + 1 := by
        rw [h1, h2, h3, h4, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, add_assoc]
    _ = U_tilde * ((1 - lam⁻¹ • (D_tilde + lam • 1)) + lam⁻¹ • D_tilde) * U_tildeᵀ + 1 := by
        rw [hinner, ← Matrix.add_mul, ← Matrix.mul_add]
    _ = 1 := by
        rw [hmat, Matrix.mul_zero, Matrix.zero_mul, zero_add]

/-- Invertibility and exact equality `woodburyLowRankInv Ũ D̃ lam = (Ũ * D̃ * Ũᵀ + lam • 1)⁻¹`
for orthonormal columns `Ũᵀ * Ũ = 1`. -/
theorem woodburyLowRankInv_isUnit_and_eq_inv {d r R : Type*} [Field R]
    [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {U_tilde : Matrix d r R} {D_tilde : Matrix r r R} {lam : R}
    (horth : U_tildeᵀ * U_tilde = 1) (hlam : lam ≠ 0) (hunit : IsUnit (D_tilde + lam • 1)) :
    IsUnit (U_tilde * D_tilde * U_tildeᵀ + lam • 1) ∧
      woodburyLowRankInv U_tilde D_tilde lam = (U_tilde * D_tilde * U_tildeᵀ + lam • 1)⁻¹ := by
  have hr := mul_woodburyLowRankInv_eq_one horth hlam hunit
  have hl := woodburyLowRankInv_mul_eq_one horth hlam hunit
  refine ⟨⟨⟨U_tilde * D_tilde * U_tildeᵀ + lam • 1,
    woodburyLowRankInv U_tilde D_tilde lam, hr, hl⟩, rfl⟩, ?_⟩
  exact (Matrix.inv_eq_right_inv hr).symm

/-- **Sherman–Morrison–Woodbury Low-Rank Damped Inverse Formula (Equation (11))**: for `Ũ` with
orthonormal columns `Ũᵀ * Ũ = 1`, nonzero damping
`lam ≠ 0`, and invertible `D̃ + lam • 1`,
`(Ũ * D̃ * Ũᵀ + lam • 1)⁻¹ * V = Ũ * ((D̃ + lam • 1)⁻¹ - lam⁻¹ • 1) * Ũᵀ * V + lam⁻¹ • V`. -/
theorem woodburyLowRankInv_mul_eq {d r m R : Type*} [Field R]
    [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {U_tilde : Matrix d r R} {D_tilde : Matrix r r R} {lam : R}
    (horth : U_tildeᵀ * U_tilde = 1) (hlam : lam ≠ 0) (hunit : IsUnit (D_tilde + lam • 1))
    (V : Matrix d m R) :
    (U_tilde * D_tilde * U_tildeᵀ + lam • 1)⁻¹ * V =
      U_tilde * ((D_tilde + lam • 1)⁻¹ - lam⁻¹ • 1) * U_tildeᵀ * V + lam⁻¹ • V := by
  rw [← (woodburyLowRankInv_isUnit_and_eq_inv horth hlam hunit).2, woodburyLowRankInv_def,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Matrix-shaped `RS-KFAC` layer update (Algorithm 4, lines 6–8):
applies the right and left Woodbury low-rank damped inverses using the right singular-vector
factors `Ṽ_A`, `Ṽ_G` to `J = Mat(g)`. -/
noncomputable def rskfacStepMatrix {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    (V_A : Matrix dA rA R) (D_A : Matrix rA rA R)
    (V_G : Matrix dG rG R) (D_G : Matrix rG rG R)
    (J : Matrix dG dA R) (lam : R) : Matrix dG dA R :=
  woodburyLowRankInv V_G D_G lam * (J * woodburyLowRankInv V_A D_A lam)

/-- Vectorized `RS-KFAC` layer update `s = vec (rskfacStepMatrix ...)` (Algorithm 4, line 9). -/
noncomputable def rskfacStepVec {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    (V_A : Matrix dA rA R) (D_A : Matrix rA rA R)
    (V_G : Matrix dG rG R) (D_G : Matrix rG rG R)
    (J : Matrix dG dA R) (lam : R) : dA × dG → R :=
  (rskfacStepMatrix V_A D_A V_G D_G J lam).vec

/-- Matrix-shaped `SRE-KFAC` layer update (Algorithm 5, `\textsc{sre-kfac}`): applies the Woodbury
low-rank damped inverse using the symmetric eigenvector approximations `Ũ_A`, `Ũ_G`. -/
noncomputable def srekfacStepMatrix {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    (U_A : Matrix dA rA R) (D_A : Matrix rA rA R)
    (U_G : Matrix dG rG R) (D_G : Matrix rG rG R)
    (J : Matrix dG dA R) (lam : R) : Matrix dG dA R :=
  rskfacStepMatrix U_A D_A U_G D_G J lam

/-- Vectorized `SRE-KFAC` layer update `s = vec (srekfacStepMatrix ...)` (Algorithm 5). -/
noncomputable def srekfacStepVec {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    (U_A : Matrix dA rA R) (D_A : Matrix rA rA R)
    (U_G : Matrix dG rG R) (D_G : Matrix rG rG R)
    (J : Matrix dG dA R) (lam : R) : dA × dG → R :=
  (srekfacStepMatrix U_A D_A U_G D_G J lam).vec

/-- Definitional identification of `SRE-KFAC` (Algorithm 5, line 4) with `RS-KFAC` evaluated at
`Ṽ_A = Ũ_A` and `Ṽ_G = Ũ_G`. -/
theorem srekfacStepMatrix_eq_rskfacStepMatrix {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    (U_A : Matrix dA rA R) (D_A : Matrix rA rA R)
    (U_G : Matrix dG rG R) (D_G : Matrix rG rG R)
    (J : Matrix dG dA R) (lam : R) :
    srekfacStepMatrix U_A D_A U_G D_G J lam = rskfacStepMatrix U_A D_A U_G D_G J lam :=
  rfl

/-- `RS-KFAC` layer update equals applying the damped inverses of the rank-`r` approximations
`𝒜̃ = Ṽ_A * D̃_A * Ṽ_Aᵀ` and `Γ̃ = Ṽ_G * D̃_G * Ṽ_Gᵀ` to `J` whenever `Ṽ_A` and `Ṽ_G` have
orthonormal columns. -/
theorem rskfacStepMatrix_eq_damped_inv {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    {V_A : Matrix dA rA R} {D_A : Matrix rA rA R}
    {V_G : Matrix dG rG R} {D_G : Matrix rG rG R} {lam : R}
    (hVA_orth : V_Aᵀ * V_A = 1) (hVA_unit : IsUnit (D_A + lam • 1))
    (hVG_orth : V_Gᵀ * V_G = 1) (hVG_unit : IsUnit (D_G + lam • 1))
    (hlam : lam ≠ 0) (J : Matrix dG dA R) :
    rskfacStepMatrix V_A D_A V_G D_G J lam =
      (V_G * D_G * V_Gᵀ + lam • 1)⁻¹ * J * (V_A * D_A * V_Aᵀ + lam • 1)⁻¹ := by
  rw [rskfacStepMatrix,
    (woodburyLowRankInv_isUnit_and_eq_inv hVA_orth hlam hVA_unit).2,
    (woodburyLowRankInv_isUnit_and_eq_inv hVG_orth hlam hVG_unit).2]
  simp only [Matrix.mul_assoc]

/-- **Zero-error exactness of `RS-KFAC` / `SRE-KFAC` (Sections 2.2.1 & 4.1)**: if `𝒜` is symmetric
and the rank-`r` approximations recover `𝒜 = Ṽ_A * D̃_A * Ṽ_Aᵀ` and `Γ = Ṽ_G * D̃_G * Ṽ_Gᵀ` with
orthonormal columns `Ṽ_Aᵀ * Ṽ_A = 1`, `Ṽ_Gᵀ * Ṽ_G = 1` (zero truncation and projection error),
then the `RS-KFAC` update coincides identically with the exact damped K-FAC step
`((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ vec J`. -/
theorem rskfacStepVec_eq_kronecker_inv_of_exact_factors {dA rA dG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype rG] [DecidableEq rG]
    {𝒜 : Matrix dA dA R} {V_A : Matrix dA rA R} {D_A : Matrix rA rA R}
    {Γ : Matrix dG dG R} {V_G : Matrix dG rG R} {D_G : Matrix rG rG R} {lam : R}
    (hA_symm : 𝒜.IsSymm)
    (hVA_orth : V_Aᵀ * V_A = 1) (hA_exact : 𝒜 = V_A * D_A * V_Aᵀ)
    (hVA_unit : IsUnit (D_A + lam • 1))
    (hVG_orth : V_Gᵀ * V_G = 1) (hG_exact : Γ = V_G * D_G * V_Gᵀ)
    (hVG_unit : IsUnit (D_G + lam • 1))
    (hlam : lam ≠ 0) (J : Matrix dG dA R) :
    rskfacStepVec V_A D_A V_G D_G J lam =
      ((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ J.vec := by
  obtain ⟨hAd_unit, _⟩ := woodburyLowRankInv_isUnit_and_eq_inv hVA_orth hlam hVA_unit
  obtain ⟨hGd_unit, _⟩ := woodburyLowRankInv_isUnit_and_eq_inv hVG_orth hlam hVG_unit
  rw [← hA_exact] at hAd_unit
  rw [← hG_exact] at hGd_unit
  have hAd_symm : (𝒜 + lam • (1 : Matrix dA dA R)).IsSymm :=
    hA_symm.add (Matrix.isSymm_one.smul lam)
  rw [rskfacStepVec, rskfacStepMatrix_eq_damped_inv hVA_orth hVA_unit hVG_orth hVG_unit hlam J,
    ← hA_exact, ← hG_exact, kronecker_symm_inv_mulVec_vec hAd_symm hAd_unit hGd_unit]

end WoodburyLowRank

end Papers.arxiv_2206_15397
