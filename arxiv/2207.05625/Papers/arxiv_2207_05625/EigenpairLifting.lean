module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.SpectralReduction

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Characteristic Eigenpairs, Reduced Chemical Pencil, and Eigenvector Lifting

Formalization of the Buckley–Leverett saturation eigenpair, chemical characteristic speeds,
reduced `m × m` chemical generalized eigenvalue problem `(𝒜 + 𝒜₁) - Λ (ℬ + ℬ₁)`, stationary rock
adsorption decoupling, and bidirectional right/left eigenvector reconstruction from Sections 3 and
4.1 of A. C. Alvarez, J. Bruining, and
D. Marchesin, *Nonlinear wave interactions in geochemical modeling* (`arXiv:2207.05625v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.saturationSpeed`, `Papers.arxiv_2207_05625.saturationEigenvector`,
  `Papers.arxiv_2207_05625.pencilMatrix_mulVec_saturationEigenvector`,
  `Papers.arxiv_2207_05625.det_pencilMatrix_saturationSpeed`: Buckley–Leverett saturation wave
  speed `λ_s = (u / φ) ∂_s f(s, y)` and canonical saturation eigenvector `e_0`.
- `Papers.arxiv_2207_05625.chemicalSpeed`, `Papers.arxiv_2207_05625.xi2_chemicalSpeed`,
  `Papers.arxiv_2207_05625.xi3_chemicalSpeed`, `Papers.arxiv_2207_05625.chemMatA`,
  `Papers.arxiv_2207_05625.chemMatB`, `Papers.arxiv_2207_05625.chemMatA1`,
  `Papers.arxiv_2207_05625.chemMatB1`,
  `Papers.arxiv_2207_05625.reducedBlockMatrix_chemicalSpeed`,
  `Papers.arxiv_2207_05625.reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff`,
  `Papers.arxiv_2207_05625.det_pencilMatrix_chemicalSpeed_eq_zero_iff`: chemical characteristic
  speed `λ_Λ`, composition-only and rock-adsorption `m × m` matrices, scalar factorization of
  `G^{(2)}(λ_Λ)`, and bidirectional kernel/determinant equivalences.
- `Papers.arxiv_2207_05625.elimPi_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2207_05625.elimTau_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2207_05625.chemMatA1_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2207_05625.chemMatB1_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2207_05625.chemPencil_eq_of_fderiv_eq_zero`,
  `Papers.arxiv_2207_05625.chemPencil_const_rr`: vanishing of rock-adsorption perturbation
  matrices under stationary or constant rock adsorption, decoupling `(𝒜(y) - Λ ℬ(y))` from `s`.
- `Papers.arxiv_2207_05625.rightLiftCoeffA`, `Papers.arxiv_2207_05625.rightLiftCoeffB`,
  `Papers.arxiv_2207_05625.rightLiftMatrix`,
  `Papers.arxiv_2207_05625.pencilMatrix_mulVec_rightLiftMatrix_eq_zero`,
  `Papers.arxiv_2207_05625.pencilMatrix_mulVec_eq_zero_iff_eq_rightLiftMatrix`,
  `Papers.arxiv_2207_05625.leftLiftRow`,
  `Papers.arxiv_2207_05625.leftLiftRow_vecMul_pencilMatrix_eq_zero_iff`: right-eigenvector
  reconstruction matrix `P(λ)`, bidirectional kernel characterization when `ξ₁(λ) ≠ 0`, and
  pulled-back left-eigenvector row `(0, l, 0) E₂ E₁`.

## Source correspondence

- Proposition , `\eqref{lambdasa}`, `\eqref{eig2a}`, `\eqref{eigeqs2}`,
  `\eqref{eiget1}`, `\eqref{eigeqs2a}`, and `\eqref{ueq1}`–`\eqref{eiget1a2}`
  (`Surfacecomplexx1.tex`, lines 292–325, 443–565): `saturationSpeed`, `saturationEigenvector`,
  `pencilMatrix_mulVec_saturationEigenvector`, `chemicalSpeed`, `xi2_chemicalSpeed`,
  `xi3_chemicalSpeed`, `chemMatA`, `chemMatB`, `chemMatA1`, `chemMatB1`,
  `reducedBlockMatrix_chemicalSpeed`, `reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff`,
  `vecMul_reducedBlockMatrix_chemicalSpeed_eq_zero_iff`,
  `det_pencilMatrix_chemicalSpeed_eq_zero_iff`, `rightLiftCoeffA`, `rightLiftCoeffB`,
  `rightLiftMatrix`, `pencilMatrix_mulVec_rightLiftMatrix_eq_zero`,
  `pencilMatrix_chemicalSpeed_mulVec_rightLiftMatrix_eq_zero`,
  `pencilMatrix_mulVec_eq_zero_iff_eq_rightLiftMatrix`, `leftLiftRow`,
  `leftLiftRow_vecMul_pencilMatrix_eq_zero_iff`.
- Corollary  (`Surfacecomplexx1.tex`, lines 596–601):
  `elimPi_eq_zero_of_fderiv_eq_zero`, `elimTau_eq_zero_of_fderiv_eq_zero`,
  `chemMatA1_eq_zero_of_fderiv_eq_zero`, `chemMatB1_eq_zero_of_fderiv_eq_zero`,
  `chemPencil_eq_of_fderiv_eq_zero`,
  `reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff_of_fderiv_eq_zero`, `chemPencil_const_rr`.

## Formalization Notes

- `\eqref{ueq1n}` (`Surfacecomplexx1.tex`, line 460) drops `φ` from `φ λ_{Λ_i} (1 - s)` in the
  intermediate step; `\eqref{sd1}`–`\eqref{sd2}` (lines 480–493) omit the porosity factor `φ` and
  swap `ϑ` and `ς`, while `\eqref{sd4}` (lines 501–505) writes `-(-1 / (s - f)) τ_{i, j}` with a
  double minus sign; `chemMatA`, `chemMatB`, `chemMatA1`, and `chemMatB1` restore the exact signs
  and `φ` factor so `reducedBlockMatrix_chemicalSpeed` holds identically.
- `\eqref{eigeqs2a}` (lines 318–323) states the left eigenvectors of `A - λ B` as `(0, l_{v_i}, 0)`
  without pulling back across the row-elimination matrices `E₂ E₁`, and
  `\eqref{eiget1a}`–`\eqref{eiget1a2}` (lines 532–559) omit the Step-1 pivot `ν_{n+1}` in the last
  denominator and swap `a_j` and `b_j` between rows `1` and `n + 1`; `leftLiftRow` and
  `rightLiftMatrix` provide the exact left and right lifts, with counterexamples in
  `LinearDegeneracy.lean`.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

private lemma forall_fin_add_two {m : ℕ} {P : Fin (m + 2) → Prop} :
    (∀ j : Fin (m + 2), P j) ↔ P 0 ∧ (∀ k : Fin m, P k.succ.castSucc) ∧ P (Fin.last (m + 1)) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']; simp_rw [Fin.succ_castSucc, Fin.succ_last]

private lemma sum_fin_add_two {m : ℕ} (g : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), g j = g 0 + (∑ k : Fin m, g k.succ.castSucc) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

/-! ### Characteristic Speeds, Reduced Generalized Eigenproblem, and Lift Matrices -/

section Eigenpairs

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u lam Λ : ℝ)

/-- Buckley–Leverett saturation wave speed `λ_s = (u / φ) ∂_s f(s, y)`. -/
def saturationSpeed : ℝ := (u / φ) * deriv (fun t ↦ f t y) s

/-- Definitional unfolding of `saturationSpeed`. -/
lemma saturationSpeed_def :
    saturationSpeed φ f s y u = (u / φ) * deriv (fun t ↦ f t y) s := by rfl

/-- Standard saturation eigenvector `e_0 = (1, 0, …, 0)` in `Fin (m + 2) → ℝ`. -/
def saturationEigenvector (m : ℕ) : Fin (m + 2) → ℝ := Pi.single 0 (1 : ℝ)

/-- Definitional unfolding of `saturationEigenvector`. -/
lemma saturationEigenvector_def (m : ℕ) : saturationEigenvector m = Pi.single 0 (1 : ℝ) := by rfl

@[simp, grind =] lemma saturationEigenvector_apply (m : ℕ) (j : Fin (m + 2)) :
    saturationEigenvector m j = (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ) j := by rfl

/-- The saturation eigenvector `saturationEigenvector m` is nonzero. -/
theorem saturationEigenvector_ne_zero (m : ℕ) : saturationEigenvector m ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- At `λ = saturationSpeed φ f s y u`, `ξ₁` vanishes whenever `φ ≠ 0`. -/
@[simp, grind =] theorem xi1_saturationSpeed {φ : ℝ} (hφ : φ ≠ 0) :
    xi1 φ f s y u (saturationSpeed φ f s y u) = 0 := by
  simp only [xi1_def, saturationSpeed_def]; field_simp; ring

/-- `saturationEigenvector m` lies in the kernel of `pencilMatrix` at `saturationSpeed`
whenever `φ ≠ 0`. -/
@[simp, grind =] theorem pencilMatrix_mulVec_saturationEigenvector {φ : ℝ} (hφ : φ ≠ 0) :
    pencilMatrix φ rw ro rr f s y u (saturationSpeed φ f s y u) *ᵥ saturationEigenvector m = 0 := by
  ext i; rw [saturationEigenvector_def, mulVec_single_one]; simp [xi1_saturationSpeed f s y u hφ]

/-- `saturationSpeed` is a root of `det (pencilMatrix)` whenever `φ ≠ 0`. -/
@[simp, grind =] theorem det_pencilMatrix_saturationSpeed {φ : ℝ} (hφ : φ ≠ 0) :
    (pencilMatrix φ rw ro rr f s y u (saturationSpeed φ f s y u)).det = 0 :=
  det_eq_zero_of_column_eq_zero 0 fun _ ↦ by simp [xi1_saturationSpeed f s y u hφ]

/-- Chemical characteristic wave speed `λ_Λ = (u / φ) ((f(s, y) - Λ) / (s - Λ))`. -/
def chemicalSpeed : ℝ := (u / φ) * ((f s y - Λ) / (s - Λ))

/-- Definitional unfolding of `chemicalSpeed`. -/
lemma chemicalSpeed_def :
    chemicalSpeed φ f s y u Λ = (u / φ) * ((f s y - Λ) / (s - Λ)) := by rfl

/-- Evaluation of `ξ₂` at `chemicalSpeed φ f s y u Λ` under `φ ≠ 0` and `s ≠ Λ`. -/
theorem xi2_chemicalSpeed {φ s Λ : ℝ} (hφ : φ ≠ 0) (hsΛ : s ≠ Λ) :
    xi2 φ f s y u (chemicalSpeed φ f s y u Λ) = u * Λ * (s - f s y) / (s - Λ) := by
  have hsub : s - Λ ≠ 0 := sub_ne_zero.mpr hsΛ
  simp only [xi2_def, chemicalSpeed_def]; field_simp; ring

/-- Repaired evaluation of `ξ₃` at `chemicalSpeed φ f s y u Λ` under `φ ≠ 0` and `s ≠ Λ`. -/
theorem xi3_chemicalSpeed {φ s Λ : ℝ} (hφ : φ ≠ 0) (hsΛ : s ≠ Λ) :
    xi3 φ f s y u (chemicalSpeed φ f s y u Λ) = u * (1 - Λ) * (s - f s y) / (s - Λ) := by
  have hsub : s - Λ ≠ 0 := sub_ne_zero.mpr hsΛ
  simp only [xi3_def, chemicalSpeed_def]; field_simp; ring

/-- Repaired composition-only matrix `𝒜(y) = φ • ς(y)` on `Fin m × Fin m`. -/
def chemMatA : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun l r ↦ φ * elimVarsigma rw ro y l.succ.castSucc r

/-- Definitional unfolding of `chemMatA`. -/
lemma chemMatA_def :
    chemMatA φ rw ro y = Matrix.of fun l r ↦ φ * elimVarsigma rw ro y l.succ.castSucc r := by rfl

@[simp, grind =] lemma chemMatA_apply (l r : Fin m) :
    chemMatA φ rw ro y l r = φ * elimVarsigma rw ro y l.succ.castSucc r := by simp [chemMatA_def]

/-- Repaired composition-only matrix `ℬ(y) = φ • (ς(y) - ϑ(y))` on `Fin m × Fin m`. -/
def chemMatB : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun l r ↦
    φ * (elimVarsigma rw ro y l.succ.castSucc r - elimVartheta rw ro y l.succ.castSucc r)

/-- Definitional unfolding of `chemMatB`. -/
lemma chemMatB_def :
    chemMatB φ rw ro y = Matrix.of fun l r ↦
      φ * (elimVarsigma rw ro y l.succ.castSucc r - elimVartheta rw ro y l.succ.castSucc r) := by
  rfl

@[simp, grind =] lemma chemMatB_apply (l r : Fin m) :
    chemMatB φ rw ro y l r =
      φ * (elimVarsigma rw ro y l.succ.castSucc r - elimVartheta rw ro y l.succ.castSucc r) := by
  simp [chemMatB_def]

/-- Rock adsorption matrix `𝒜₁(s, y) = -(f(s, y) / (s - f(s, y))) • τ(y)` on `Fin m × Fin m`. -/
def chemMatA1 : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun l r ↦ -(f s y / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r

/-- Definitional unfolding of `chemMatA1`. -/
lemma chemMatA1_def :
    chemMatA1 φ rw ro rr f s y = Matrix.of fun l r ↦
      -(f s y / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r := by rfl

@[simp, grind =] lemma chemMatA1_apply (l r : Fin m) :
    chemMatA1 φ rw ro rr f s y l r =
      -(f s y / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r := by simp [chemMatA1_def]

/-- Repaired rock adsorption matrix `ℬ₁(s, y) = -(1 / (s - f(s, y))) • τ(y)` on `Fin m × Fin m`. -/
def chemMatB1 : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun l r ↦ -(1 / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r

/-- Definitional unfolding of `chemMatB1`. -/
lemma chemMatB1_def :
    chemMatB1 φ rw ro rr f s y = Matrix.of fun l r ↦
      -(1 / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r := by rfl

@[simp, grind =] lemma chemMatB1_apply (l r : Fin m) :
    chemMatB1 φ rw ro rr f s y l r =
      -(1 / (s - f s y)) * elimTau φ rw ro rr y l.succ.castSucc r := by simp [chemMatB1_def]

/-- Repaired scalar-factored decomposition of `reducedBlockMatrix` at `chemicalSpeed φ f s y u Λ`
into `(𝒜 + 𝒜₁) - Λ • (ℬ + ℬ₁)`. -/
theorem reducedBlockMatrix_chemicalSpeed {φ s Λ : ℝ}
    (hφ : φ ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y) :
    reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) =
      ((u / φ) * ((s - f s y) / (s - Λ))) •
        ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
          Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)) := by
  have hsubΛ : s - Λ ≠ 0 := sub_ne_zero.mpr hsΛ
  have hsubf : s - f s y ≠ 0 := sub_ne_zero.mpr hsf
  ext l r
  rw [reducedBlockMatrix_apply, xi2_chemicalSpeed f y u hφ hsΛ, xi3_chemicalSpeed f y u hφ hsΛ]
  simp only [chemicalSpeed_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    chemMatA_apply, chemMatA1_apply, chemMatB_apply, chemMatB1_apply, smul_eq_mul]
  field_simp; ring

/-- Equivalence between the right kernel of `reducedBlockMatrix` at `chemicalSpeed φ f s y u Λ` and
`((𝒜 + 𝒜₁) - Λ • (ℬ + ℬ₁)) *ᵥ v = 0` when `φ ≠ 0`, `u ≠ 0`, `s ≠ Λ`, and `s ≠ f s y`. -/
theorem reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff {φ s u Λ : ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y) (v : Fin m → ℝ) :
    reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v = 0 ↔
      ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)) *ᵥ v = 0 := by
  rw [reducedBlockMatrix_chemicalSpeed rw ro rr f y u hφ hsΛ hsf, smul_mulVec]
  exact smul_eq_zero_iff_right (mul_ne_zero (div_ne_zero hu hφ)
    (div_ne_zero (sub_ne_zero.mpr hsf) (sub_ne_zero.mpr hsΛ)))

/-- Equivalence between the left kernel of `reducedBlockMatrix` at `chemicalSpeed φ f s y u Λ` and
`l ᵥ* ((𝒜 + 𝒜₁) - Λ • (ℬ + ℬ₁)) = 0` when `φ ≠ 0`, `u ≠ 0`, `s ≠ Λ`, and `s ≠ f s y`. -/
theorem vecMul_reducedBlockMatrix_chemicalSpeed_eq_zero_iff {φ s u Λ : ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y) (l : Fin m → ℝ) :
    l ᵥ* reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) = 0 ↔
      l ᵥ* ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)) = 0 := by
  rw [reducedBlockMatrix_chemicalSpeed rw ro rr f y u hφ hsΛ hsf, vecMul_smul]
  exact smul_eq_zero_iff_right (mul_ne_zero (div_ne_zero hu hφ)
    (div_ne_zero (sub_ne_zero.mpr hsf) (sub_ne_zero.mpr hsΛ)))

/-- Determinant vanishing criterion for `reducedBlockMatrix` at `chemicalSpeed φ f s y u Λ` when
`φ ≠ 0`, `u ≠ 0`, `s ≠ Λ`, and `s ≠ f s y`. -/
theorem det_reducedBlockMatrix_chemicalSpeed_eq_zero_iff {φ s u Λ : ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y) :
    (reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ)).det = 0 ↔
      ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)).det = 0 := by
  rw [reducedBlockMatrix_chemicalSpeed rw ro rr f y u hφ hsΛ hsf, det_smul, Fintype.card_fin,
    mul_eq_zero]
  have hne : ((u / φ) * ((s - f s y) / (s - Λ))) ^ m ≠ 0 :=
    pow_ne_zero m (mul_ne_zero (div_ne_zero hu hφ)
      (div_ne_zero (sub_ne_zero.mpr hsf) (sub_ne_zero.mpr hsΛ)))
  exact or_iff_right hne

/-- Bidirectional characteristic determinant equivalence at `chemicalSpeed φ f s y u Λ`: under
nonvanishing pivots `[ρ_0] ≠ 0`, `ν_{last} ≠ 0` and `φ ≠ 0`, `u ≠ 0`, `s ≠ Λ`, `s ≠ f s y`,
`det (pencilMatrix)` vanishes iff `ξ₁(λ_Λ) = 0` or `det ((𝒜 + 𝒜₁) - Λ • (ℬ + ℬ₁)) = 0`. -/
theorem det_pencilMatrix_chemicalSpeed_eq_zero_iff {φ s u Λ : ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y)
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0) :
    (pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ)).det = 0 ↔
      xi1 φ f s y u (chemicalSpeed φ f s y u Λ) = 0 ∨
        ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
          Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)).det = 0 := by
  rw [det_pencilMatrix_eq_zero_iff hρ hν,
    det_reducedBlockMatrix_chemicalSpeed_eq_zero_iff rw ro rr f y hφ hu hsΛ hsf]

/-- Repaired last-coordinate lift vector `a_k(λ) = -G^{(1)}_{last, k+1}(λ) / ν_{last}(y)`. -/
def rightLiftCoeffA (k : Fin m) : ℝ :=
  -(elimGamma rw ro y (Fin.last (m + 1)) k * xi2 φ f s y u lam +
      elimVarrho rw ro y (Fin.last (m + 1)) k * xi3 φ f s y u lam -
      elimPi φ rw ro rr y (Fin.last (m + 1)) k * lam) /
    elimNu rw ro y (Fin.last (m + 1))

/-- Definitional unfolding of `rightLiftCoeffA`. -/
lemma rightLiftCoeffA_def (k : Fin m) :
    rightLiftCoeffA φ rw ro rr f s y u lam k =
      -(elimGamma rw ro y (Fin.last (m + 1)) k * xi2 φ f s y u lam +
          elimVarrho rw ro y (Fin.last (m + 1)) k * xi3 φ f s y u lam -
          elimPi φ rw ro rr y (Fin.last (m + 1)) k * lam) /
        elimNu rw ro y (Fin.last (m + 1)) := by rfl

/-- Repaired first-coordinate lift vector
`b_k(λ) = -(G_{0, k+1}(λ) + F_0(s, y) a_k(λ)) / ([ρ_0](y) ξ₁(λ))`. -/
def rightLiftCoeffB (k : Fin m) : ℝ :=
  -(pencilMatrix φ rw ro rr f s y u lam 0 k.succ.castSucc +
      fluxBaseMap rw ro f s y 0 * rightLiftCoeffA φ rw ro rr f s y u lam k) /
    (rhoJump rw ro y 0 * xi1 φ f s y u lam)

/-- Definitional unfolding of `rightLiftCoeffB`. -/
lemma rightLiftCoeffB_def (k : Fin m) :
    rightLiftCoeffB φ rw ro rr f s y u lam k =
      -(pencilMatrix φ rw ro rr f s y u lam 0 k.succ.castSucc +
          fluxBaseMap rw ro f s y 0 * rightLiftCoeffA φ rw ro rr f s y u lam k) /
        (rhoJump rw ro y 0 * xi1 φ f s y u lam) := by rfl

/-- Repaired `(m + 2) × m` right-eigenvector reconstruction matrix `P(λ)` with row `0` equal to
`rightLiftCoeffB`, middle `m × m` identity block, and last row `rightLiftCoeffA`. -/
def rightLiftMatrix : Matrix (Fin (m + 2)) (Fin m) ℝ :=
  Matrix.of fun i k ↦ stateVec (rightLiftCoeffB φ rw ro rr f s y u lam k)
    (fun l ↦ if k = l then 1 else 0) (rightLiftCoeffA φ rw ro rr f s y u lam k) i

/-- Definitional unfolding of `rightLiftMatrix`. -/
lemma rightLiftMatrix_def :
    rightLiftMatrix φ rw ro rr f s y u lam = Matrix.of fun i k ↦ stateVec
      (rightLiftCoeffB φ rw ro rr f s y u lam k)
      (fun l ↦ if k = l then 1 else 0) (rightLiftCoeffA φ rw ro rr f s y u lam k) i := by rfl

@[simp, grind =] lemma rightLiftMatrix_zero (k : Fin m) :
    rightLiftMatrix φ rw ro rr f s y u lam 0 k =
      rightLiftCoeffB φ rw ro rr f s y u lam k := by simp [rightLiftMatrix_def]

@[simp, grind =] lemma rightLiftMatrix_castSucc_succ (l k : Fin m) :
    rightLiftMatrix φ rw ro rr f s y u lam l.castSucc.succ k =
      if k = l then 1 else 0 := by simp [rightLiftMatrix_def]

/-- Middle-row entry of `rightLiftMatrix` at `l.succ.castSucc`. -/
lemma rightLiftMatrix_middle (l k : Fin m) :
    rightLiftMatrix φ rw ro rr f s y u lam l.succ.castSucc k = if k = l then 1 else 0 := by simp

@[simp, grind =] lemma rightLiftMatrix_last (k : Fin m) :
    rightLiftMatrix φ rw ro rr f s y u lam (Fin.last (m + 1)) k =
      rightLiftCoeffA φ rw ro rr f s y u lam k := by simp [rightLiftMatrix_def]

/-- Action of `rightLiftMatrix` on `v : Fin m → ℝ` in `stateVec` block form. -/
theorem rightLiftMatrix_mulVec (v : Fin m → ℝ) :
    rightLiftMatrix φ rw ro rr f s y u lam *ᵥ v =
      stateVec (∑ k : Fin m, rightLiftCoeffB φ rw ro rr f s y u lam k * v k)
        v (∑ k : Fin m, rightLiftCoeffA φ rw ro rr f s y u lam k * v k) := by
  ext j; revert j; rw [forall_fin_add_two]
  exact ⟨by simp [mulVec, dotProduct], fun _ ↦ by simp [mulVec, dotProduct],
    by simp [mulVec, dotProduct]⟩

/-- Injectivity of `rightLiftMatrix`: `v ≠ 0` implies `rightLiftMatrix *ᵥ v ≠ 0`. -/
theorem rightLiftMatrix_mulVec_ne_zero {v : Fin m → ℝ} (hv : v ≠ 0) :
    rightLiftMatrix φ rw ro rr f s y u lam *ᵥ v ≠ 0 := by
  rw [rightLiftMatrix_mulVec]; exact fun h ↦ hv (stateVec_eq_zero_iff.mp h).2.1

end Eigenpairs

/-! ### Stationary Rock Adsorption Decoupling -/

section ConstantRockAdsorption

variable {m : ℕ} (φ : ℝ) (rw ro : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m))

/-- When rock adsorption has vanishing composition Fréchet derivative at `y`, the Step-1 adsorption
elimination coefficient `elimPi` vanishes. -/
theorem elimPi_eq_zero_of_fderiv_eq_zero {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0)
    (i : Fin (m + 2)) (k : Fin m) :
    elimPi φ rw ro rr y i k = 0 := by
  rw [elimPi_def, hrr i, hrr 0]; simp

/-- When rock adsorption has vanishing composition Fréchet derivative at `y`, the Step-2 adsorption
elimination coefficient `elimTau` vanishes. -/
theorem elimTau_eq_zero_of_fderiv_eq_zero {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0)
    (i : Fin (m + 2)) (k : Fin m) :
    elimTau φ rw ro rr y i k = 0 := by
  rw [elimTau_def, elimPi_eq_zero_of_fderiv_eq_zero φ rw ro hrr,
    elimPi_eq_zero_of_fderiv_eq_zero φ rw ro hrr]; ring

/-- When rock adsorption has vanishing composition Fréchet derivative at `y`, the
saturation-coupled perturbation matrix `𝒜₁(s, y)` vanishes identically. -/
theorem chemMatA1_eq_zero_of_fderiv_eq_zero {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) :
    chemMatA1 φ rw ro rr f s y = 0 := by
  ext l r; rw [chemMatA1_apply, elimTau_eq_zero_of_fderiv_eq_zero φ rw ro hrr]; simp

/-- When rock adsorption has vanishing composition Fréchet derivative at `y`, the
saturation-coupled perturbation matrix `ℬ₁(s, y)` vanishes identically. -/
theorem chemMatB1_eq_zero_of_fderiv_eq_zero {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) :
    chemMatB1 φ rw ro rr f s y = 0 := by
  ext l r; rw [chemMatB1_apply, elimTau_eq_zero_of_fderiv_eq_zero φ rw ro hrr]; simp

/-- Under stationary rock adsorption at `y`, the reduced chemical matrix pencil
`(𝒜 + 𝒜₁) - Λ (ℬ + ℬ₁)` collapses to `𝒜(y) - Λ ℬ(y)`, independent of `s` and `f`. -/
theorem chemPencil_eq_of_fderiv_eq_zero {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) (Λ : ℝ) :
    (chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y) =
      chemMatA φ rw ro y - Λ • chemMatB φ rw ro y := by
  rw [chemMatA1_eq_zero_of_fderiv_eq_zero φ rw ro f s hrr,
    chemMatB1_eq_zero_of_fderiv_eq_zero φ rw ro f s hrr, add_zero, add_zero]

/-- Under stationary rock adsorption at `y`, generalized eigenpairs `(Λ, v)` of the reduced
chemical block satisfy `(𝒜(y) - Λ ℬ(y)) *ᵥ v = 0` independently of `s` and `f`. -/
theorem reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff_of_fderiv_eq_zero
    {φ s u Λ : ℝ} {rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y)
    (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) (v : Fin m → ℝ) :
    reducedBlockMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v = 0 ↔
      (chemMatA φ rw ro y - Λ • chemMatB φ rw ro y) *ᵥ v = 0 := by
  rw [reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff rw ro rr f y hφ hu hsΛ hsf v,
    chemPencil_eq_of_fderiv_eq_zero φ rw ro f s hrr Λ]

private lemma fderiv_const_adsorption (rr₀ : Fin (m + 2) → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (j : Fin (m + 2)) : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin m) ↦ rr₀ j) y = 0 := by simp

@[simp] theorem elimPi_const_rr (rr₀ : Fin (m + 2) → ℝ) (i : Fin (m + 2)) (k : Fin m) :
    elimPi φ rw ro (fun _ ↦ rr₀) y i k = 0 :=
  elimPi_eq_zero_of_fderiv_eq_zero φ rw ro (fderiv_const_adsorption rr₀ y) i k

@[simp] theorem elimTau_const_rr (rr₀ : Fin (m + 2) → ℝ) (i : Fin (m + 2)) (k : Fin m) :
    elimTau φ rw ro (fun _ ↦ rr₀) y i k = 0 :=
  elimTau_eq_zero_of_fderiv_eq_zero φ rw ro (fderiv_const_adsorption rr₀ y) i k

@[simp] theorem chemMatA1_const_rr (rr₀ : Fin (m + 2) → ℝ) :
    chemMatA1 φ rw ro (fun _ ↦ rr₀) f s y = 0 :=
  chemMatA1_eq_zero_of_fderiv_eq_zero φ rw ro f s (fderiv_const_adsorption rr₀ y)

@[simp] theorem chemMatB1_const_rr (rr₀ : Fin (m + 2) → ℝ) :
    chemMatB1 φ rw ro (fun _ ↦ rr₀) f s y = 0 :=
  chemMatB1_eq_zero_of_fderiv_eq_zero φ rw ro f s (fderiv_const_adsorption rr₀ y)

/-- For constant rock adsorption `ρ_r(y) = ρ_{r,0}`, the reduced chemical matrix pencil equals
`𝒜(y) - Λ ℬ(y)` and depends solely on composition `y`. -/
theorem chemPencil_const_rr (rr₀ : Fin (m + 2) → ℝ) (Λ : ℝ) :
    (chemMatA φ rw ro y + chemMatA1 φ rw ro (fun _ ↦ rr₀) f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro (fun _ ↦ rr₀) f s y) =
      chemMatA φ rw ro y - Λ • chemMatB φ rw ro y :=
  chemPencil_eq_of_fderiv_eq_zero φ rw ro f s (fderiv_const_adsorption rr₀ y) Λ

end ConstantRockAdsorption

/-! ### Bidirectional Right and Left Eigenvector Reconstruction -/

section EigenvectorReconstruction

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} {u lam Λ : ℝ}

private lemma eq_zero_of_step2_step1_mulVec_eq_zero
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    {w : Fin (m + 2) → ℝ} (hw : (step2Matrix rw ro y * step1Matrix rw ro y) *ᵥ w = 0) :
    w = 0 := by
  rw [← mulVec_mulVec] at hw; let z := step1Matrix rw ro y *ᵥ w
  have hz_def : z = step1Matrix rw ro y *ᵥ w := rfl
  have hz0 : z 0 = 0 := by
    have h0 := congrFun hw 0; rw [mulVec, dotProduct, sum_fin_add_two] at h0; simpa [z] using h0
  have hz_last : z (Fin.last (m + 1)) = 0 := by
    have hl := congrFun hw (Fin.last (m + 1))
    rw [mulVec, dotProduct, sum_fin_add_two] at hl; simpa [z] using hl
  have hz_mid (l : Fin m) : z l.succ.castSucc = 0 := by
    have hm := congrFun hw l.succ.castSucc
    rw [← hz_def, mulVec, dotProduct, sum_fin_add_two] at hm
    simp only [step2Matrix_middle, stateVec_zero, stateVec_middle, stateVec_last, zero_mul,
      zero_add, hz_last, mul_zero, add_zero, Pi.zero_apply] at hm
    rw [Fintype.sum_eq_single l (fun r hrl ↦ by simp [hrl])] at hm
    exact (mul_eq_zero.mp (by simpa using hm)).resolve_left hν
  have hz : z = 0 := by
    rw [eq_stateVec z, stateVec_eq_zero_iff]; exact ⟨hz0, funext hz_mid, hz_last⟩
  have hw0 : w 0 = 0 := by
    have h0 := congrFun hz 0; rw [hz_def, mulVec, dotProduct, Fin.sum_univ_succ] at h0
    simpa using h0
  ext i; refine Fin.cases hw0 (fun j ↦ ?_) i
  have hj := congrFun hz j.succ; rw [hz_def, mulVec, dotProduct, Fin.sum_univ_succ] at hj
  simp only [step1Matrix_succ_zero, step1Matrix_succ_succ, hw0, mul_zero, zero_add, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left hρ

/-- Repaired right eigenvector lift: whenever `reducedBlockMatrix *ᵥ v = 0` and `[ρ_0]`,
`ν_{last}`, and `ξ₁(λ)` are nonzero, `pencilMatrix *ᵥ (rightLiftMatrix *ᵥ v) = 0`. -/
theorem pencilMatrix_mulVec_rightLiftMatrix_eq_zero {v : Fin m → ℝ}
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    (hξ : xi1 φ f s y u lam ≠ 0) (hv : reducedBlockMatrix φ rw ro rr f s y u lam *ᵥ v = 0) :
    pencilMatrix φ rw ro rr f s y u lam *ᵥ (rightLiftMatrix φ rw ro rr f s y u lam *ᵥ v) = 0 := by
  refine eq_zero_of_step2_step1_mulVec_eq_zero hρ hν ?_
  rw [mulVec_mulVec, rightLiftMatrix_mulVec]; ext j; revert j; rw [forall_fin_add_two]
  refine ⟨?_, fun l ↦ ?_, ?_⟩
  · rw [mulVec, dotProduct, sum_fin_add_two]
    simp only [step2_step1_pencilMatrix_row_zero, stateVec_zero, stateVec_middle, stateVec_last,
      pencilMatrix_zero, pencilMatrix_last, Pi.zero_apply]
    have h00 : rhoJump rw ro y 0 * xi1 φ f s y u lam ≠ 0 := mul_ne_zero hρ hξ
    have hb : (rhoJump rw ro y 0 * xi1 φ f s y u lam) *
        ∑ k : Fin m, rightLiftCoeffB φ rw ro rr f s y u lam k * v k =
        -(∑ k : Fin m, pencilMatrix φ rw ro rr f s y u lam 0 k.succ.castSucc * v k +
          fluxBaseMap rw ro f s y 0 *
            ∑ k : Fin m, rightLiftCoeffA φ rw ro rr f s y u lam k * v k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [rightLiftCoeffB_def]; field_simp
    linarith [hb]
  · rw [mulVec, dotProduct, sum_fin_add_two, step2_step1_pencilMatrix_middle_zero,
      step2_step1_pencilMatrix_middle_last]
    simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, zero_add, add_zero,
      step2_step1_pencilMatrix_middle_middle]; exact congrFun hv l
  · rw [mulVec, dotProduct, sum_fin_add_two, step2_step1_pencilMatrix_last_zero,
      step2_step1_pencilMatrix_last_last]
    simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, zero_add,
      step2_step1_pencilMatrix_last_middle, Pi.zero_apply]
    have ha : elimNu rw ro y (Fin.last (m + 1)) *
        ∑ k : Fin m, rightLiftCoeffA φ rw ro rr f s y u lam k * v k =
        -∑ k : Fin m, (elimGamma rw ro y (Fin.last (m + 1)) k * xi2 φ f s y u lam +
          elimVarrho rw ro y (Fin.last (m + 1)) k * xi3 φ f s y u lam -
          elimPi φ rw ro rr y (Fin.last (m + 1)) k * lam) * v k := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [rightLiftCoeffA_def]; field_simp
    linarith [ha]

/-- Converse right-kernel reconstruction: away from `ξ₁(λ) = 0`, every right nullvector `r` of
`pencilMatrix` (under `[ρ_0] ≠ 0` and `ν_{last} ≠ 0`) has middle block `v k = r k.succ.castSucc`
annihilating `reducedBlockMatrix` and equals `rightLiftMatrix *ᵥ v`. -/
theorem eq_rightLiftMatrix_of_pencilMatrix_mulVec_eq_zero {r : Fin (m + 2) → ℝ}
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    (hξ : xi1 φ f s y u lam ≠ 0) (hr : pencilMatrix φ rw ro rr f s y u lam *ᵥ r = 0) :
    reducedBlockMatrix φ rw ro rr f s y u lam *ᵥ (fun k ↦ r k.succ.castSucc) = 0 ∧
      r = rightLiftMatrix φ rw ro rr f s y u lam *ᵥ (fun k ↦ r k.succ.castSucc) := by
  let v : Fin m → ℝ := fun k ↦ r k.succ.castSucc
  have hprod : (step2Matrix rw ro y * step1Matrix rw ro y *
      pencilMatrix φ rw ro rr f s y u lam) *ᵥ r = 0 := by
    rw [← mulVec_mulVec, hr, mulVec_zero]
  have hv : reducedBlockMatrix φ rw ro rr f s y u lam *ᵥ v = 0 := by
    ext l
    have hm := congrFun hprod l.succ.castSucc
    rw [mulVec, dotProduct, sum_fin_add_two, step2_step1_pencilMatrix_middle_zero,
      step2_step1_pencilMatrix_middle_last] at hm
    simp only [zero_mul, zero_add, add_zero, step2_step1_pencilMatrix_middle_middle,
      Pi.zero_apply] at hm
    simpa only [mulVec, dotProduct, Pi.zero_apply, v] using hm
  refine ⟨hv, ?_⟩
  have hlast_eq : r (Fin.last (m + 1)) =
      ∑ k : Fin m, rightLiftCoeffA φ rw ro rr f s y u lam k * v k := by
    have hl := congrFun hprod (Fin.last (m + 1))
    rw [mulVec, dotProduct, sum_fin_add_two, step2_step1_pencilMatrix_last_zero,
      step2_step1_pencilMatrix_last_last] at hl
    simp only [zero_mul, zero_add, step2_step1_pencilMatrix_last_middle, Pi.zero_apply] at hl
    apply mul_left_cancel₀ hν
    rw [Finset.mul_sum]
    have hsum : ∑ x : Fin m, elimNu rw ro y (Fin.last (m + 1)) *
          (rightLiftCoeffA φ rw ro rr f s y u lam x * v x) =
        -∑ x : Fin m, (elimGamma rw ro y (Fin.last (m + 1)) x * xi2 φ f s y u lam +
          elimVarrho rw ro y (Fin.last (m + 1)) x * xi3 φ f s y u lam -
          elimPi φ rw ro rr y (Fin.last (m + 1)) x * lam) * v x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [rightLiftCoeffA_def]; field_simp
    rw [hsum]; dsimp only [v]; linarith [hl]
  have hzero_eq : r 0 = ∑ k : Fin m, rightLiftCoeffB φ rw ro rr f s y u lam k * v k := by
    have h0 := congrFun hr 0
    rw [mulVec, dotProduct, sum_fin_add_two, pencilMatrix_zero, pencilMatrix_last, hlast_eq] at h0
    simp only [Pi.zero_apply] at h0
    apply mul_left_cancel₀ (mul_ne_zero hρ hξ)
    rw [Finset.mul_sum]
    have hsum : ∑ x : Fin m, (rhoJump rw ro y 0 * xi1 φ f s y u lam) *
          (rightLiftCoeffB φ rw ro rr f s y u lam x * v x) =
        -(∑ x : Fin m, pencilMatrix φ rw ro rr f s y u lam 0 x.succ.castSucc * v x +
          fluxBaseMap rw ro f s y 0 *
            ∑ x : Fin m, rightLiftCoeffA φ rw ro rr f s y u lam x * v x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [rightLiftCoeffB_def]; field_simp
    rw [hsum]; dsimp only [v]; linarith [h0]
  conv_lhs => rw [eq_stateVec r]
  rw [rightLiftMatrix_mulVec, hzero_eq, hlast_eq]

/-- Bidirectional right-kernel characterization away from `ξ₁(λ) = 0`: `pencilMatrix *ᵥ r = 0` holds
iff `r = rightLiftMatrix *ᵥ v` for some `v` with `reducedBlockMatrix *ᵥ v = 0`. -/
theorem pencilMatrix_mulVec_eq_zero_iff_eq_rightLiftMatrix {r : Fin (m + 2) → ℝ}
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    (hξ : xi1 φ f s y u lam ≠ 0) :
    pencilMatrix φ rw ro rr f s y u lam *ᵥ r = 0 ↔
      ∃ v : Fin m → ℝ, reducedBlockMatrix φ rw ro rr f s y u lam *ᵥ v = 0 ∧
        r = rightLiftMatrix φ rw ro rr f s y u lam *ᵥ v := by
  refine ⟨fun hr ↦ ⟨fun k ↦ r k.succ.castSucc,
      eq_rightLiftMatrix_of_pencilMatrix_mulVec_eq_zero hρ hν hξ hr⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ hv

/-- Repaired chemical right-eigenvector reconstruction at `chemicalSpeed φ f s y u Λ` directly from
a generalized eigenvector `v` of `(𝒜 + 𝒜₁) - Λ • (ℬ + ℬ₁)`. -/
theorem pencilMatrix_chemicalSpeed_mulVec_rightLiftMatrix_eq_zero {v : Fin m → ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y)
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    (hξ : xi1 φ f s y u (chemicalSpeed φ f s y u Λ) ≠ 0)
    (hv : ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
      Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)) *ᵥ v = 0) :
    pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ
      (rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) *ᵥ v) = 0 :=
  pencilMatrix_mulVec_rightLiftMatrix_eq_zero hρ hν hξ
    ((reducedBlockMatrix_chemicalSpeed_mulVec_eq_zero_iff rw ro rr f y hφ hu hsΛ hsf v).mpr hv)

/-- Repaired left-eigenvector pullback `(0, l, 0) ᵥ* (step2Matrix * step1Matrix)`. -/
def leftLiftRow (rw ro : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (l : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  stateVec 0 l 0 ᵥ* (step2Matrix rw ro y * step1Matrix rw ro y)

/-- Definitional unfolding of `leftLiftRow`. -/
lemma leftLiftRow_def (rw ro : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (l : Fin m → ℝ) :
    leftLiftRow rw ro y l = stateVec 0 l 0 ᵥ* (step2Matrix rw ro y * step1Matrix rw ro y) := by rfl

/-- Left-multiplying `pencilMatrix` by `leftLiftRow rw ro y l` produces
`stateVec 0 (l ᵥ* reducedBlockMatrix) 0`. -/
@[simp, grind =] theorem leftLiftRow_vecMul_pencilMatrix (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u lam : ℝ) (l : Fin m → ℝ) :
    leftLiftRow rw ro y l ᵥ* pencilMatrix φ rw ro rr f s y u lam =
      stateVec 0 (l ᵥ* reducedBlockMatrix φ rw ro rr f s y u lam) 0 := by
  rw [leftLiftRow_def, vecMul_vecMul]; ext j; revert j; rw [forall_fin_add_two]
  refine ⟨?_, fun r ↦ ?_, ?_⟩ <;> rw [vecMul, dotProduct, sum_fin_add_two]
  · simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, add_zero,
      step2_step1_pencilMatrix_middle_zero, mul_zero, Finset.sum_const_zero]
  · simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, zero_add, add_zero,
      step2_step1_pencilMatrix_middle_middle, vecMul, dotProduct]
  · simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, add_zero,
      step2_step1_pencilMatrix_middle_last, mul_zero, Finset.sum_const_zero]

/-- `leftLiftRow rw ro y l` is a left nullvector of `pencilMatrix` iff `l` is a left nullvector of
`reducedBlockMatrix`. -/
theorem leftLiftRow_vecMul_pencilMatrix_eq_zero_iff (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u lam : ℝ) (l : Fin m → ℝ) :
    leftLiftRow rw ro y l ᵥ* pencilMatrix φ rw ro rr f s y u lam = 0 ↔
      l ᵥ* reducedBlockMatrix φ rw ro rr f s y u lam = 0 := by simp

/-- Repaired left eigenvector lift from `reducedBlockMatrix` to `pencilMatrix`. -/
theorem leftLiftRow_vecMul_pencilMatrix_eq_zero {l : Fin m → ℝ}
    (hl : l ᵥ* reducedBlockMatrix φ rw ro rr f s y u lam = 0) :
    leftLiftRow rw ro y l ᵥ* pencilMatrix φ rw ro rr f s y u lam = 0 := by simp [hl]

/-- Bidirectional chemical left-eigenvector characterization at `chemicalSpeed φ f s y u Λ`. -/
theorem leftLiftRow_vecMul_pencilMatrix_chemicalSpeed_eq_zero_iff {l : Fin m → ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ) (hsf : s ≠ f s y) :
    leftLiftRow rw ro y l ᵥ* pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u Λ) = 0 ↔
      l ᵥ* ((chemMatA φ rw ro y + chemMatA1 φ rw ro rr f s y) -
        Λ • (chemMatB φ rw ro y + chemMatB1 φ rw ro rr f s y)) = 0 := by
  rw [leftLiftRow_vecMul_pencilMatrix_eq_zero_iff,
    vecMul_reducedBlockMatrix_chemicalSpeed_eq_zero_iff rw ro rr f y hφ hu hsΛ hsf l]

/-- Non-degeneracy of `leftLiftRow`: `[ρ_0] ≠ 0`, `ν_{last} ≠ 0`, and `l ≠ 0` imply
`leftLiftRow rw ro y l ≠ 0`. -/
theorem leftLiftRow_ne_zero {l : Fin m → ℝ}
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0) (hl : l ≠ 0) :
    leftLiftRow rw ro y l ≠ 0 := by
  intro hzero; apply hl; ext r
  have hr := congrFun hzero r.succ.castSucc
  rw [leftLiftRow_def, vecMul, dotProduct, sum_fin_add_two] at hr
  simp only [stateVec_zero, stateVec_middle, stateVec_last, zero_mul, zero_add, add_zero,
    Pi.zero_apply] at hr
  have hmid (k : Fin m) : (step2Matrix rw ro y * step1Matrix rw ro y) k.succ.castSucc
      r.succ.castSucc =
      if r = k then elimNu rw ro y (Fin.last (m + 1)) * rhoJump rw ro y 0 else 0 := by
    rw [step2Matrix_mul_middle, ← Fin.succ_castSucc k, ← Fin.succ_castSucc r,
      ← Fin.succ_last m, step1Matrix_succ_succ, step1Matrix_succ_succ]
    simp [Fin.castSucc_inj, (Fin.castSucc_lt_last r).ne, mul_ite]
  simp_rw [hmid] at hr
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hr
  exact (mul_eq_zero.mp hr).resolve_right (mul_ne_zero hν hρ)

end EigenvectorReconstruction

end Papers.arxiv_2207_05625
