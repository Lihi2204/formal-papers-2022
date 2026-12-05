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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2207_05625.ConservationSystem

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Characteristic Pencil, Gaussian Elimination, and Determinant Factorization

Formalization of the characteristic matrix pencil, elimination coefficients, two-step Gaussian
elimination, and determinant factorization from Section 3 of A. C. Alvarez,
J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*
(`arXiv:2207.05625v1`), proved under standard Lean axioms.

Starting from the accumulation and flux Jacobian matrices `B(s, y)` and `A(s, y, u)` on
`Fin (m + 2)` imported from `ConservationSystem`, this module defines the characteristic scalars
`ξ₁(λ)`, `ξ₂(λ)`, `ξ₃(λ)` and the block matrix pencil `G(λ) = A(s, y, u) - λ B(s, y)`, constructs
the composition-dependent Step-1 and Step-2 elimination coefficients and row-operation matrices,
proves that the composition derivative `∂_y f(s, y)` cancels identically in Step 1, reduces
`step2Matrix * step1Matrix * pencilMatrix` to upper-triangular/block form isolating the `m × m`
chemical block `G^{(2)}(λ)`, and establishes both the division-free determinant factorization and
the bidirectional characteristic root equivalence
`det(A - λ B) = 0 ↔ ξ₁(λ) = 0 ∨ det(G^{(2)}(λ)) = 0` under nonvanishing pivots
`[ρ_0](y) ≠ 0` and `ν_{last}(y) ≠ 0`.

## Main declarations

- `Papers.arxiv_2207_05625.xi1`, `Papers.arxiv_2207_05625.xi2`,
  `Papers.arxiv_2207_05625.xi3`: auxiliary characteristic scalars for saturation, aqueous, and
  oleic terms.
- `Papers.arxiv_2207_05625.pencilMatrix`,
  `Papers.arxiv_2207_05625.pencilMatrix_eq_sub_smul_jacobianB`,
  `Papers.arxiv_2207_05625.pencilMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2207_05625.pencilMatrix_eq_paper_of_fderiv_y_eq_zero`: characteristic block
  pencil `G(λ)`, exact identification with `A - λ • B`, equivalence with the generalized
  eigenproblem `A r = λ • (B r)`, and uncoupled-composition specialization.
- `Papers.arxiv_2207_05625.elimGamma`, `Papers.arxiv_2207_05625.elimVarrho`,
  `Papers.arxiv_2207_05625.elimPi`, `Papers.arxiv_2207_05625.elimNu`,
  `Papers.arxiv_2207_05625.rhoJump_zero_mul_fluxBaseMap_sub`,
  `Papers.arxiv_2207_05625.elimVartheta`, `Papers.arxiv_2207_05625.elimVarsigma`,
  `Papers.arxiv_2207_05625.elimTau`: Step-1 and Step-2 Gaussian elimination coefficients and
  saturation-independent flux cancellation `[ρ_0] F_i - [ρ_i] F_0 = ν_i`.
- `Papers.arxiv_2207_05625.step1Matrix`, `Papers.arxiv_2207_05625.det_step1Matrix`,
  `Papers.arxiv_2207_05625.step2Matrix`, `Papers.arxiv_2207_05625.det_step2Matrix`,
  `Papers.arxiv_2207_05625.reducedBlockMatrix`: lower- and upper-triangular Gaussian elimination
  matrices, their determinants, and the reduced `m × m` chemical pencil `G^{(2)}(λ)`.
- `Papers.arxiv_2207_05625.det_step2_step1_pencilMatrix`,
  `Papers.arxiv_2207_05625.det_pencilMatrix_factorization`,
  `Papers.arxiv_2207_05625.det_pencilMatrix_eq`,
  `Papers.arxiv_2207_05625.det_pencilMatrix_eq_zero_iff`: determinant of the reduced block
  product, division-free determinant factorization, exact quotient formula, and bidirectional
  characteristic determinant vanishing criterion.

## Source correspondence

- Equations `\eqref{ge1}`, `\eqref{matrixnew}`, `\eqref{xis}` (`Surfacecomplexx1.tex`,
  lines 191–193, 332–348): `xi1`, `xi2`, `xi3`, `pencilMatrix`,
  `pencilMatrix_eq_sub_smul_jacobianB`, `pencilMatrix_mulVec_eq_zero_iff`,
  `pencilMatrix_eq_paper_of_fderiv_y_eq_zero`.
- Equations `\eqref{coef1}`, `\eqref{coef2}`, `\eqref{gamma1}`, `\eqref{gamma}`
  (`Surfacecomplexx1.tex`, lines 349–375): `elimGamma`, `elimVarrho`, `elimPi`, `elimNu`,
  `rhoJump_zero_mul_fluxBaseMap_sub`, `elimVartheta`, `elimVarsigma`, `elimTau`.
- Equations `\eqref{matrix3}`, `\eqref{eq69}`, `\eqref{pms}`, `\eqref{g2k}`, `\eqref{gge}`
  (`Surfacecomplexx1.tex`, lines 379–438): `step1Matrix`, `det_step1Matrix`, `step2Matrix`,
  `det_step2Matrix`, `reducedBlockMatrix`, `step1_pencilMatrix_succ_zero`,
  `step1_pencilMatrix_succ_castSucc_succ`, `step1_pencilMatrix_succ_last`,
  `step2_step1_pencilMatrix_row_zero`, `step2_step1_pencilMatrix_middle_zero`,
  `step2_step1_pencilMatrix_middle_middle`, `step2_step1_pencilMatrix_middle_last`,
  `step2_step1_pencilMatrix_last_zero`, `step2_step1_pencilMatrix_last_middle`,
  `step2_step1_pencilMatrix_last_last`.
- Characteristic determinant reduction (`Surfacecomplexx1.tex`, lines 441–452):
  `det_step2_step1_pencilMatrix`, `det_pencilMatrix_factorization`, `det_pencilMatrix_eq`,
  `det_pencilMatrix_eq_zero_iff`.

## Formalization Notes

- `\eqref{matrixnew}` (`Surfacecomplexx1.tex`, lines 338–340) inherits from `\eqref{matrixA}` the
  omitted composition chain-rule term `u [\rho_i] \partial_{y_k} f(s, y)` in the middle columns
  `\mathcal{G}_{i, k + 1}(\lambda)`; `pencilMatrix` includes this exact term so
  `pencilMatrix_eq_sub_smul_jacobianB` holds for general `f(s, y)`, while
  `step1_pencilMatrix_succ_castSucc_succ` proves that this term cancels identically in Step 1,
  leaving `reducedBlockMatrix` unchanged.
- `\eqref{gamma1}`–`\eqref{gamma}` (`Surfacecomplexx1.tex`, lines 369–373) hardcode row index `4`
  in place of the general last index `n + 1`, generalized here to `Fin.last (m + 1)`; line 409
  writes `\nu_{n+1}(-\nu_i) - \nu_{n+1}\nu_i = 0` for the Step-2 last-column cancellation,
  repaired in `step2_step1_pencilMatrix_middle_last` to `\nu_{n+1}\nu_i - \nu_i\nu_{n+1} = 0`; and
  line 441 states `\det(A - \lambda B) = \mathcal{G}_{1,1}(\lambda)\det(G^{(2)}_{l,r})\nu_{n+1}`
  without the row-operation scaling factor `[\rho_0]^{m+1} \nu_{\mathrm{last}}^m`, tracked
  explicitly in `det_pencilMatrix_factorization` and `det_pencilMatrix_eq`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

/-! ### Finite Block Index Decompositions -/

section FinHelpers

variable {m : ℕ}

private lemma forall_fin_add_two {P : Fin (m + 2) → Prop} :
    (∀ j : Fin (m + 2), P j) ↔ P 0 ∧ (∀ k : Fin m, P k.succ.castSucc) ∧ P (Fin.last (m + 1)) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']; simp_rw [Fin.succ_castSucc, Fin.succ_last]

private lemma sum_fin_add_two (g : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), g j = g 0 + (∑ k : Fin m, g k.succ.castSucc) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

private lemma prod_fin_add_two (g : Fin (m + 2) → ℝ) :
    ∏ j : Fin (m + 2), g j = g 0 * (∏ k : Fin m, g k.succ.castSucc) * g (Fin.last (m + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, mul_assoc]

end FinHelpers

/-! ### Characteristic Pencil, Gaussian Elimination, and Determinant Factorization -/

section GaussianElimination

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u lam : ℝ)

/-- Auxiliary saturation characteristic scalar `ξ₁(λ) = u ∂_s f(s, y) - φ λ`. -/
def xi1 : ℝ := u * deriv (fun t ↦ f t y) s - φ * lam

/-- Definitional unfolding of `xi1`. -/
lemma xi1_def : xi1 φ f s y u lam = u * deriv (fun t ↦ f t y) s - φ * lam := rfl

/-- Auxiliary aqueous characteristic scalar `ξ₂(λ) = u f(s, y) - φ λ s`. -/
def xi2 : ℝ := u * f s y - φ * lam * s

/-- Definitional unfolding of `xi2`. -/
lemma xi2_def : xi2 φ f s y u lam = u * f s y - φ * lam * s := rfl

/-- Auxiliary oleic characteristic scalar `ξ₃(λ) = u (1 - f(s, y)) - φ λ (1 - s)`. -/
def xi3 : ℝ := u * (1 - f s y) - φ * lam * (1 - s)

/-- Definitional unfolding of `xi3`. -/
lemma xi3_def : xi3 φ f s y u lam = u * (1 - f s y) - φ * lam * (1 - s) := rfl

/-- Characteristic eigenvalue block pencil `G(λ)` on `Fin (m + 2)`, with column `0` equal to
`[ρ_i](y) ξ₁(λ)`, middle composition columns combining the aqueous, oleic, rock-adsorption, and
exact composition chain-rule terms, and last column `F_i(s, y)`. -/
def pencilMatrix : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i ↦ stateVec (rhoJump rw ro y i * xi1 φ f s y u lam)
    (fun k ↦ fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * xi2 φ f s y u lam +
      fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * xi3 φ f s y u lam -
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * lam +
      u * rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1))
    (fluxBaseMap rw ro f s y i)

/-- Definitional unfolding of `pencilMatrix`. -/
lemma pencilMatrix_def :
    pencilMatrix φ rw ro rr f s y u lam =
      Matrix.of fun i ↦ stateVec (rhoJump rw ro y i * xi1 φ f s y u lam)
        (fun k ↦ fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * xi2 φ f s y u lam +
          fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * xi3 φ f s y u lam -
          (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * lam +
          u * rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1))
        (fluxBaseMap rw ro f s y i) := rfl

@[simp, grind =] lemma pencilMatrix_zero (i : Fin (m + 2)) :
    pencilMatrix φ rw ro rr f s y u lam i 0 = rhoJump rw ro y i * xi1 φ f s y u lam := by
  simp [pencilMatrix]

@[simp, grind =] lemma pencilMatrix_castSucc_succ (i : Fin (m + 2)) (k : Fin m) :
    pencilMatrix φ rw ro rr f s y u lam i k.castSucc.succ =
      fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * xi2 φ f s y u lam +
      fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * xi3 φ f s y u lam -
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * lam +
      u * rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1) := by
  simp [pencilMatrix]

/-- Middle-column entry of `pencilMatrix` at `k.succ.castSucc`. -/
lemma pencilMatrix_middle (i : Fin (m + 2)) (k : Fin m) :
    pencilMatrix φ rw ro rr f s y u lam i k.succ.castSucc =
      fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * xi2 φ f s y u lam +
      fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * xi3 φ f s y u lam -
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * lam +
      u * rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1) := by simp

@[simp, grind =] lemma pencilMatrix_last (i : Fin (m + 2)) :
    pencilMatrix φ rw ro rr f s y u lam i (Fin.last (m + 1)) = fluxBaseMap rw ro f s y i := by
  simp [pencilMatrix]

/-- Algebraic identification of the characteristic block pencil `pencilMatrix` with
`jacobianA - lam • jacobianB`. -/
theorem pencilMatrix_eq_sub_smul_jacobianB :
    pencilMatrix φ rw ro rr f s y u lam =
      jacobianA rw ro f s y u - lam • jacobianB φ rw ro rr s y := by
  ext i j; revert j; rw [forall_fin_add_two]
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · simp [xi1]; ring
  · simp [xi2, xi3]; ring
  · simp

/-- Equivalence between the homogeneous characteristic equation `pencilMatrix *ᵥ r = 0` and the
generalized eigenvalue equation `jacobianA *ᵥ r = lam • (jacobianB *ᵥ r)`. -/
theorem pencilMatrix_mulVec_eq_zero_iff (r : Fin (m + 2) → ℝ) :
    pencilMatrix φ rw ro rr f s y u lam *ᵥ r = 0 ↔
      jacobianA rw ro f s y u *ᵥ r = lam • (jacobianB φ rw ro rr s y *ᵥ r) := by
  rw [pencilMatrix_eq_sub_smul_jacobianB, sub_mulVec, smul_mulVec, sub_eq_zero]

/-- When `f s` has zero Fréchet derivative with respect to composition `y`, `pencilMatrix` reduces
to the uncoupled composition formula without the `u * [ρ_i] * ∂_{y_k} f` term. -/
theorem pencilMatrix_eq_paper_of_fderiv_y_eq_zero (hf_y : fderiv ℝ (f s) y = 0) :
    pencilMatrix φ rw ro rr f s y u lam =
      Matrix.of fun i ↦ stateVec (rhoJump rw ro y i * xi1 φ f s y u lam)
        (fun k ↦ fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * xi2 φ f s y u lam +
          fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * xi3 φ f s y u lam -
          (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * lam)
        (fluxBaseMap rw ro f s y i) := by
  ext i j; revert j; rw [forall_fin_add_two]
  exact ⟨by simp, fun k ↦ by simp [hf_y], by simp⟩

/-- Step-1 aqueous elimination coefficient `γ_{i, k}(y)`. -/
def elimGamma (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
    fderiv ℝ (fun z ↦ rw z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i

/-- Definitional unfolding of `elimGamma`. -/
lemma elimGamma_def (i : Fin (m + 2)) (k : Fin m) :
    elimGamma rw ro y i k =
      fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
        fderiv ℝ (fun z ↦ rw z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i := rfl

/-- Step-1 oleic elimination coefficient `ϱ_{i, k}(y)`. -/
def elimVarrho (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
    fderiv ℝ (fun z ↦ ro z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i

/-- Definitional unfolding of `elimVarrho`. -/
lemma elimVarrho_def (i : Fin (m + 2)) (k : Fin m) :
    elimVarrho rw ro y i k =
      fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
        fderiv ℝ (fun z ↦ ro z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i := rfl

/-- Step-1 rock adsorption elimination coefficient `π_{i, k}(y)`. -/
def elimPi (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  (1 - φ) * (fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
    fderiv ℝ (fun z ↦ rr z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i)

/-- Definitional unfolding of `elimPi`. -/
lemma elimPi_def (i : Fin (m + 2)) (k : Fin m) :
    elimPi φ rw ro rr y i k =
      (1 - φ) * (fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) * rhoJump rw ro y 0 -
        fderiv ℝ (fun z ↦ rr z 0) y (EuclideanSpace.single k 1) * rhoJump rw ro y i) := rfl

/-- Step-1 flux elimination coefficient `ν_i(y) = ρ_{w0}(y) ρ_{oi}(y) - ρ_{wi}(y) ρ_{o0}(y)`. -/
def elimNu (i : Fin (m + 2)) : ℝ := rw y 0 * ro y i - rw y i * ro y 0

/-- Definitional unfolding of `elimNu`. -/
lemma elimNu_def (i : Fin (m + 2)) : elimNu rw ro y i = rw y 0 * ro y i - rw y i * ro y 0 := rfl

/-- Algebraic cancellation `[ρ_0] F_i - [ρ_i] F_0 = ν_i(y)` independent of `f` and `s`. -/
@[simp, grind =] lemma rhoJump_zero_mul_fluxBaseMap_sub (i : Fin (m + 2)) :
    rhoJump rw ro y 0 * fluxBaseMap rw ro f s y i -
      rhoJump rw ro y i * fluxBaseMap rw ro f s y 0 = elimNu rw ro y i := by
  simp only [rhoJump_def, fluxBaseMap_def, elimNu]; ring

/-- Step-2 aqueous elimination coefficient `ϑ_{i, k}(y) = γ_{i, k} ν_{last} - γ_{last, k} ν_i`. -/
def elimVartheta (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  elimGamma rw ro y i k * elimNu rw ro y (Fin.last (m + 1)) -
    elimGamma rw ro y (Fin.last (m + 1)) k * elimNu rw ro y i

/-- Definitional unfolding of `elimVartheta`. -/
lemma elimVartheta_def (i : Fin (m + 2)) (k : Fin m) :
    elimVartheta rw ro y i k =
      elimGamma rw ro y i k * elimNu rw ro y (Fin.last (m + 1)) -
        elimGamma rw ro y (Fin.last (m + 1)) k * elimNu rw ro y i := rfl

/-- Step-2 oleic elimination coefficient `ς_{i, k}(y) = ϱ_{i, k} ν_{last} - ϱ_{last, k} ν_i`. -/
def elimVarsigma (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  elimVarrho rw ro y i k * elimNu rw ro y (Fin.last (m + 1)) -
    elimVarrho rw ro y (Fin.last (m + 1)) k * elimNu rw ro y i

/-- Definitional unfolding of `elimVarsigma`. -/
lemma elimVarsigma_def (i : Fin (m + 2)) (k : Fin m) :
    elimVarsigma rw ro y i k =
      elimVarrho rw ro y i k * elimNu rw ro y (Fin.last (m + 1)) -
        elimVarrho rw ro y (Fin.last (m + 1)) k * elimNu rw ro y i := rfl

/-- Step-2 rock adsorption elimination coefficient
`τ_{i, k}(y) = π_{i, k} ν_{last} - π_{last, k} ν_i`. -/
def elimTau (i : Fin (m + 2)) (k : Fin m) : ℝ :=
  elimPi φ rw ro rr y i k * elimNu rw ro y (Fin.last (m + 1)) -
    elimPi φ rw ro rr y (Fin.last (m + 1)) k * elimNu rw ro y i

/-- Definitional unfolding of `elimTau`. -/
lemma elimTau_def (i : Fin (m + 2)) (k : Fin m) :
    elimTau φ rw ro rr y i k =
      elimPi φ rw ro rr y i k * elimNu rw ro y (Fin.last (m + 1)) -
        elimPi φ rw ro rr y (Fin.last (m + 1)) k * elimNu rw ro y i := rfl

/-- First Gaussian elimination matrix keeping row `0` fixed and replacing row `i.succ` with
`-[ρ_{i.succ}] • row 0 + [ρ_0] • row i.succ`. -/
def step1Matrix : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of (Fin.cons (fun j ↦ if j = 0 then 1 else 0) fun i ↦
    Fin.cons (-rhoJump rw ro y i.succ) fun j ↦ if j = i then rhoJump rw ro y 0 else 0)

/-- Definitional unfolding of `step1Matrix`. -/
lemma step1Matrix_def :
    step1Matrix rw ro y = Matrix.of (Fin.cons (fun j ↦ if j = 0 then 1 else 0) fun i ↦
      Fin.cons (-rhoJump rw ro y i.succ) fun j ↦ if j = i then rhoJump rw ro y 0 else 0) := rfl

@[simp, grind =] lemma step1Matrix_zero (j : Fin (m + 2)) :
    step1Matrix rw ro y 0 j = if j = 0 then 1 else 0 := by simp [step1Matrix]

@[simp, grind =] lemma step1Matrix_succ_zero (i : Fin (m + 1)) :
    step1Matrix rw ro y i.succ 0 = -rhoJump rw ro y i.succ := by simp [step1Matrix]

@[simp, grind =] lemma step1Matrix_succ_succ (i j : Fin (m + 1)) :
    step1Matrix rw ro y i.succ j.succ = if j = i then rhoJump rw ro y 0 else 0 := by
  simp [step1Matrix]

private lemma isLowerTriangular_step1Matrix : (step1Matrix rw ro y).IsLowerTriangular := by
  intro i j hij; change i < j at hij
  refine Fin.cases (fun h0 ↦ Fin.cases (fun h ↦ (lt_irrefl 0 h).elim) (fun _ _ ↦ by simp) j h0)
    (fun i' hi' ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun j' hj' ↦ by
      rw [Fin.succ_lt_succ_iff] at hj'; simp [hj'.ne']) j hi') i hij

/-- Determinant of `step1Matrix` equals `[ρ_0](y) ^ (m + 1)`. -/
@[simp, grind =] theorem det_step1Matrix :
    (step1Matrix rw ro y).det = rhoJump rw ro y 0 ^ (m + 1) := by
  rw [det_of_isLowerTriangular (step1Matrix rw ro y) (isLowerTriangular_step1Matrix rw ro y),
    Fin.prod_univ_succ]; simp

/-- Second Gaussian elimination matrix keeping rows `0` and `Fin.last (m + 1)` fixed and replacing
each middle row `l.succ.castSucc` with
`ν_{last} • row l.succ.castSucc - ν_{l.succ.castSucc} • row last`. -/
def step2Matrix : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦ stateVec (stateVec 1 0 0 j)
    (fun l ↦ stateVec 0 (fun r ↦ if r = l then elimNu rw ro y (Fin.last (m + 1)) else 0)
      (-elimNu rw ro y l.succ.castSucc) j)
    (stateVec 0 0 1 j) i

/-- Definitional unfolding of `step2Matrix`. -/
lemma step2Matrix_def :
    step2Matrix rw ro y = Matrix.of fun i j ↦ stateVec (stateVec 1 0 0 j)
      (fun l ↦ stateVec 0 (fun r ↦ if r = l then elimNu rw ro y (Fin.last (m + 1)) else 0)
        (-elimNu rw ro y l.succ.castSucc) j)
      (stateVec 0 0 1 j) i := rfl

@[simp, grind =] lemma step2Matrix_zero (j : Fin (m + 2)) :
    step2Matrix rw ro y 0 j = stateVec 1 0 0 j := by simp [step2Matrix]

@[simp, grind =] lemma step2Matrix_castSucc_succ (l : Fin m) (j : Fin (m + 2)) :
    step2Matrix rw ro y l.castSucc.succ j =
      stateVec 0 (fun r ↦ if r = l then elimNu rw ro y (Fin.last (m + 1)) else 0)
        (-elimNu rw ro y l.succ.castSucc) j := by simp [step2Matrix]

/-- Middle-row entry of `step2Matrix` at `l.succ.castSucc`. -/
lemma step2Matrix_middle (l : Fin m) (j : Fin (m + 2)) :
    step2Matrix rw ro y l.succ.castSucc j =
      stateVec 0 (fun r ↦ if r = l then elimNu rw ro y (Fin.last (m + 1)) else 0)
        (-elimNu rw ro y l.succ.castSucc) j := by simp

@[simp, grind =] lemma step2Matrix_last (j : Fin (m + 2)) :
    step2Matrix rw ro y (Fin.last (m + 1)) j = stateVec 0 0 1 j := by simp [step2Matrix]

private lemma isUpperTriangular_step2Matrix : (step2Matrix rw ro y).IsUpperTriangular := by
  change ∀ i j : Fin (m + 2), j < i → step2Matrix rw ro y i j = 0
  rw [forall_fin_add_two]
  refine ⟨fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun l ↦ ?_,
    forall_fin_add_two.mpr ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun h ↦ (lt_irrefl _ h).elim⟩⟩
  rw [forall_fin_add_two]
  refine ⟨fun _ ↦ by simp, fun r hrl ↦ ?_, fun hlast ↦ (not_lt_of_ge (Fin.le_last _) hlast).elim⟩
  simp only [← Fin.succ_castSucc, Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff] at hrl
  simp [hrl.ne]

/-- Determinant of `step2Matrix` equals `ν_{last}(y) ^ m`. -/
@[simp, grind =] theorem det_step2Matrix :
    (step2Matrix rw ro y).det = elimNu rw ro y (Fin.last (m + 1)) ^ m := by
  rw [det_of_isUpperTriangular (isUpperTriangular_step2Matrix rw ro y), prod_fin_add_two]; simp

/-- Reduced `m × m` chemical pencil block `G^{(2)}(λ)` after two-step Gaussian elimination. -/
def reducedBlockMatrix : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun l r ↦
    elimVartheta rw ro y l.succ.castSucc r * xi2 φ f s y u lam +
      elimVarsigma rw ro y l.succ.castSucc r * xi3 φ f s y u lam -
      elimTau φ rw ro rr y l.succ.castSucc r * lam

/-- Definitional unfolding of `reducedBlockMatrix`. -/
lemma reducedBlockMatrix_def :
    reducedBlockMatrix φ rw ro rr f s y u lam = Matrix.of fun l r ↦
      elimVartheta rw ro y l.succ.castSucc r * xi2 φ f s y u lam +
        elimVarsigma rw ro y l.succ.castSucc r * xi3 φ f s y u lam -
        elimTau φ rw ro rr y l.succ.castSucc r * lam := rfl

@[simp, grind =] lemma reducedBlockMatrix_apply (l r : Fin m) :
    reducedBlockMatrix φ rw ro rr f s y u lam l r =
      elimVartheta rw ro y l.succ.castSucc r * xi2 φ f s y u lam +
        elimVarsigma rw ro y l.succ.castSucc r * xi3 φ f s y u lam -
        elimTau φ rw ro rr y l.succ.castSucc r * lam := by simp [reducedBlockMatrix]

private lemma step1Matrix_mul_row_zero (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (j : Fin (m + 2)) : (step1Matrix rw ro y * M) 0 j = M 0 j := by rw [Matrix.mul_apply]; simp

private lemma step1Matrix_mul_row_succ (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (i : Fin (m + 1)) (j : Fin (m + 2)) :
    (step1Matrix rw ro y * M) i.succ j =
      -rhoJump rw ro y i.succ * M 0 j + rhoJump rw ro y 0 * M i.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp

/-- After Step 1 of Gaussian elimination, column `0` vanishes in every row `i.succ`. -/
@[simp, grind =] lemma step1_pencilMatrix_succ_zero (i : Fin (m + 1)) :
    (step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam) i.succ 0 = 0 := by
  rw [step1Matrix_mul_row_succ]; simp only [pencilMatrix_zero]; ring

/-- After Step 1 of Gaussian elimination, `∂_y f` cancels and middle columns take the form
`γ ξ₂ + ϱ ξ₃ - π λ`. -/
@[simp, grind =] lemma step1_pencilMatrix_succ_castSucc_succ (i : Fin (m + 1)) (k : Fin m) :
    (step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam) i.succ k.castSucc.succ =
      elimGamma rw ro y i.succ k * xi2 φ f s y u lam +
        elimVarrho rw ro y i.succ k * xi3 φ f s y u lam -
        elimPi φ rw ro rr y i.succ k * lam := by
  rw [step1Matrix_mul_row_succ]
  simp only [pencilMatrix_castSucc_succ, elimGamma, elimVarrho, elimPi]; ring

/-- After Step 1 of Gaussian elimination, the last column of row `i.succ` equals
`ν_{i.succ}(y)`. -/
@[simp, grind =] lemma step1_pencilMatrix_succ_last (i : Fin (m + 1)) :
    (step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam) i.succ (Fin.last (m + 1)) =
      elimNu rw ro y i.succ := by
  rw [step1Matrix_mul_row_succ]
  simp only [pencilMatrix_last, ← rhoJump_zero_mul_fluxBaseMap_sub rw ro f s y i.succ]; ring

private lemma step2Matrix_mul_row_zero (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (j : Fin (m + 2)) : (step2Matrix rw ro y * M) 0 j = M 0 j := by
  rw [Matrix.mul_apply, sum_fin_add_two]; simp

private lemma step2Matrix_mul_row_middle (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (l : Fin m) (j : Fin (m + 2)) :
    (step2Matrix rw ro y * M) l.succ.castSucc j =
      elimNu rw ro y (Fin.last (m + 1)) * M l.succ.castSucc j -
        elimNu rw ro y l.succ.castSucc * M (Fin.last (m + 1)) j := by
  rw [Matrix.mul_apply, sum_fin_add_two]; simp [sub_eq_add_neg]

/-- Action of `step2Matrix` on middle row `l.succ.castSucc` of an arbitrary `(m + 2) × (m + 2)`
matrix `M`. -/
theorem step2Matrix_mul_middle (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (l : Fin m) (j : Fin (m + 2)) :
    (step2Matrix rw ro y * M) l.succ.castSucc j =
      elimNu rw ro y (Fin.last (m + 1)) * M l.succ.castSucc j -
        elimNu rw ro y l.succ.castSucc * M (Fin.last (m + 1)) j :=
  step2Matrix_mul_row_middle rw ro y M l j

private lemma step2Matrix_mul_row_last (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (j : Fin (m + 2)) :
    (step2Matrix rw ro y * M) (Fin.last (m + 1)) j = M (Fin.last (m + 1)) j := by
  rw [Matrix.mul_apply, sum_fin_add_two]; simp

/-- Row `0` of `step2Matrix * step1Matrix * pencilMatrix` equals row `0` of `pencilMatrix`. -/
@[simp, grind =] theorem step2_step1_pencilMatrix_row_zero (j : Fin (m + 2)) :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam) 0 j =
      pencilMatrix φ rw ro rr f s y u lam 0 j := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_zero, step1Matrix_mul_row_zero]

/-- Column `0` of every middle row `l.succ.castSucc` in `step2Matrix * step1Matrix * pencilMatrix`
vanishes. -/
theorem step2_step1_pencilMatrix_middle_zero (l : Fin m) :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      l.succ.castSucc 0 = 0 := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_middle, ← Fin.succ_castSucc, ← Fin.succ_last m,
    step1_pencilMatrix_succ_zero, step1_pencilMatrix_succ_zero]; ring

/-- Middle `m × m` block of `step2Matrix * step1Matrix * pencilMatrix` equals
`reducedBlockMatrix`. -/
theorem step2_step1_pencilMatrix_middle_middle (l r : Fin m) :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      l.succ.castSucc r.succ.castSucc = reducedBlockMatrix φ rw ro rr f s y u lam l r := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_middle, ← Fin.succ_castSucc l, ← Fin.succ_castSucc r,
    ← Fin.succ_last m, step1_pencilMatrix_succ_castSucc_succ,
    step1_pencilMatrix_succ_castSucc_succ, reducedBlockMatrix_apply]
  simp only [Fin.succ_castSucc, Fin.succ_last, elimVartheta, elimVarsigma, elimTau]; ring

/-- Last column of every middle row `l.succ.castSucc` in
`step2Matrix * step1Matrix * pencilMatrix` vanishes via `ν_{last} ν_i - ν_i ν_{last} = 0`. -/
theorem step2_step1_pencilMatrix_middle_last (l : Fin m) :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      l.succ.castSucc (Fin.last (m + 1)) = 0 := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_middle]
  have h1 := step1_pencilMatrix_succ_last φ rw ro rr f s y u lam l.castSucc
  have h2 := step1_pencilMatrix_succ_last φ rw ro rr f s y u lam (Fin.last m)
  simp only [Fin.succ_castSucc, Fin.succ_last] at h1 h2; rw [h1, h2]; ring

/-- Column `0` of the last row in `step2Matrix * step1Matrix * pencilMatrix` vanishes. -/
theorem step2_step1_pencilMatrix_last_zero :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      (Fin.last (m + 1)) 0 = 0 := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_last, ← Fin.succ_last m, step1_pencilMatrix_succ_zero]

/-- Middle columns of the last row in `step2Matrix * step1Matrix * pencilMatrix` equal the Step-1
row `γ_{last, r} ξ₂ + ϱ_{last, r} ξ₃ - π_{last, r} λ`. -/
theorem step2_step1_pencilMatrix_last_middle (r : Fin m) :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      (Fin.last (m + 1)) r.succ.castSucc =
      elimGamma rw ro y (Fin.last (m + 1)) r * xi2 φ f s y u lam +
        elimVarrho rw ro y (Fin.last (m + 1)) r * xi3 φ f s y u lam -
        elimPi φ rw ro rr y (Fin.last (m + 1)) r * lam := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_last]
  simpa only [Fin.succ_last, Fin.succ_castSucc] using
    step1_pencilMatrix_succ_castSucc_succ φ rw ro rr f s y u lam (Fin.last m) r

/-- Bottom-right `(last, last)` entry of `step2Matrix * step1Matrix * pencilMatrix` equals
`ν_{last}(y)`. -/
theorem step2_step1_pencilMatrix_last_last :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
      (Fin.last (m + 1)) (Fin.last (m + 1)) = elimNu rw ro y (Fin.last (m + 1)) := by
  rw [Matrix.mul_assoc, step2Matrix_mul_row_last]
  simpa only [Fin.succ_last] using
    step1_pencilMatrix_succ_last φ rw ro rr f s y u lam (Fin.last m)

private def finAddTwoEquiv (m : ℕ) : Fin 1 ⊕ (Fin m ⊕ Fin 1) ≃ Fin (m + 2) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl k) => k.succ.castSucc
    | Sum.inr (Sum.inr _) => Fin.last (m + 1)
  invFun := Fin.cases (Sum.inl 0)
    (Fin.lastCases (Sum.inr (Sum.inr 0)) fun k ↦ Sum.inr (Sum.inl k))
  left_inv x := by
    rcases x with a | (k | b)
    · simp [Subsingleton.elim a 0]
    · simp
    · simp [← Fin.succ_last, Subsingleton.elim b 0]
  right_inv j := by
    revert j; rw [forall_fin_add_two]; exact ⟨by simp, fun _ ↦ by simp, by simp [← Fin.succ_last]⟩

/-- Determinant of the row-reduced pencil `step2Matrix * step1Matrix * pencilMatrix` equals the
block-diagonal product `[ρ_0](y) * ξ₁(λ) * det(G^{(2)}(λ)) * ν_{last}(y)`. -/
theorem det_step2_step1_pencilMatrix :
    (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam).det =
      rhoJump rw ro y 0 * xi1 φ f s y u lam *
        (reducedBlockMatrix φ rw ro rr f s y u lam).det *
        elimNu rw ro y (Fin.last (m + 1)) := by
  let G₂ := step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam
  change G₂.det = _
  rw [← det_submatrix_equiv_self (finAddTwoEquiv m) G₂]
  let B₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ G₂ 0 0
  let B₁₂ : Matrix (Fin 1) (Fin m ⊕ Fin 1) ℝ :=
    Matrix.of fun _ x ↦ G₂ 0 (finAddTwoEquiv m (Sum.inr x))
  let D₁₁ : Matrix (Fin m) (Fin m) ℝ := reducedBlockMatrix φ rw ro rr f s y u lam
  let D₂₁ : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ r ↦ G₂ (Fin.last (m + 1)) r.succ.castSucc
  let D₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ elimNu rw ro y (Fin.last (m + 1))
  have hblock : G₂.submatrix (finAddTwoEquiv m) (finAddTwoEquiv m) =
      fromBlocks B₁₁ B₁₂ 0 (fromBlocks D₁₁ 0 D₂₁ D₂₂) := by
    ext i j; rcases i with a | (l | b) <;> rcases j with c | (r | d) <;>
      dsimp only [submatrix_apply, finAddTwoEquiv, Equiv.coe_fn_mk, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, B₁₁, B₁₂,
        D₁₁, D₂₁, D₂₂, G₂]
    all_goals first
      | rfl
      | exact step2_step1_pencilMatrix_middle_zero φ rw ro rr f s y u lam l
      | exact step2_step1_pencilMatrix_middle_middle φ rw ro rr f s y u lam l r
      | exact step2_step1_pencilMatrix_middle_last φ rw ro rr f s y u lam l
      | exact step2_step1_pencilMatrix_last_zero φ rw ro rr f s y u lam
      | exact step2_step1_pencilMatrix_last_last φ rw ro rr f s y u lam
  rw [hblock, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fin_one, det_fin_one]
  have h00 : B₁₁ 0 0 = rhoJump rw ro y 0 * xi1 φ f s y u lam := by simp [B₁₁, G₂]
  rw [h00]; dsimp only [D₁₁, D₂₂]; simp; ring

/-- Division-free determinant factorization of `pencilMatrix` via two-step Gaussian elimination:
`[ρ_0]^(m + 1) * ν_{last}^m * det(A - λ B) = [ρ_0] * ξ₁(λ) * det(G^{(2)}(λ)) * ν_{last}`. -/
theorem det_pencilMatrix_factorization :
    rhoJump rw ro y 0 ^ (m + 1) * elimNu rw ro y (Fin.last (m + 1)) ^ m *
      (pencilMatrix φ rw ro rr f s y u lam).det =
      rhoJump rw ro y 0 * xi1 φ f s y u lam *
        (reducedBlockMatrix φ rw ro rr f s y u lam).det *
        elimNu rw ro y (Fin.last (m + 1)) := by
  rw [← det_step2_step1_pencilMatrix φ rw ro rr f s y u lam, det_mul, det_mul, det_step2Matrix,
    det_step1Matrix]
  ring

end GaussianElimination

section CharacteristicRoots

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} {u lam : ℝ}

/-- Exact quotient formula for `det (pencilMatrix)` when `[ρ_0](y) ≠ 0` and `ν_{last}(y) ≠ 0`,
accounting for the row-scaling factors `[ρ_0]^m` and `ν_{last}^m`. -/
theorem det_pencilMatrix_eq
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0) :
    (pencilMatrix φ rw ro rr f s y u lam).det =
      xi1 φ f s y u lam * (reducedBlockMatrix φ rw ro rr f s y u lam).det *
        elimNu rw ro y (Fin.last (m + 1)) /
        (rhoJump rw ro y 0 ^ m * elimNu rw ro y (Fin.last (m + 1)) ^ m) := by
  have hfac := det_pencilMatrix_factorization φ rw ro rr f s y u lam
  have hρm : rhoJump rw ro y 0 ^ m ≠ 0 := pow_ne_zero m hρ
  have hνm : elimNu rw ro y (Fin.last (m + 1)) ^ m ≠ 0 := pow_ne_zero m hν
  rw [eq_div_iff (mul_ne_zero hρm hνm)]
  apply mul_left_cancel₀ hρ
  calc
    rhoJump rw ro y 0 * ((pencilMatrix φ rw ro rr f s y u lam).det *
        (rhoJump rw ro y 0 ^ m * elimNu rw ro y (Fin.last (m + 1)) ^ m)) =
      rhoJump rw ro y 0 ^ (m + 1) * elimNu rw ro y (Fin.last (m + 1)) ^ m *
        (pencilMatrix φ rw ro rr f s y u lam).det := by rw [pow_succ']; ring
    _ = rhoJump rw ro y 0 * (xi1 φ f s y u lam *
        (reducedBlockMatrix φ rw ro rr f s y u lam).det *
        elimNu rw ro y (Fin.last (m + 1))) := by rw [hfac]; ring

/-- Bidirectional characteristic determinant equivalence: under nonvanishing Gaussian-elimination
pivots `[ρ_0](y) ≠ 0` and `ν_{last}(y) ≠ 0`, `det (pencilMatrix) = 0` holds if and only if either
the saturation scalar `ξ₁(λ)` vanishes or the reduced chemical determinant
`det (reducedBlockMatrix)` vanishes. -/
theorem det_pencilMatrix_eq_zero_iff
    (hρ : rhoJump rw ro y 0 ≠ 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0) :
    (pencilMatrix φ rw ro rr f s y u lam).det = 0 ↔
      xi1 φ f s y u lam = 0 ∨ (reducedBlockMatrix φ rw ro rr f s y u lam).det = 0 := by
  have hfac := det_pencilMatrix_factorization φ rw ro rr f s y u lam
  have hscale : rhoJump rw ro y 0 ^ (m + 1) * elimNu rw ro y (Fin.last (m + 1)) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero (m + 1) hρ) (pow_ne_zero m hν)
  have hlhs : rhoJump rw ro y 0 ^ (m + 1) * elimNu rw ro y (Fin.last (m + 1)) ^ m *
      (pencilMatrix φ rw ro rr f s y u lam).det = 0 ↔
      (pencilMatrix φ rw ro rr f s y u lam).det = 0 := by
    rw [mul_eq_zero, or_iff_right hscale]
  have hrhs : rhoJump rw ro y 0 * xi1 φ f s y u lam *
      (reducedBlockMatrix φ rw ro rr f s y u lam).det *
      elimNu rw ro y (Fin.last (m + 1)) = 0 ↔
      xi1 φ f s y u lam = 0 ∨ (reducedBlockMatrix φ rw ro rr f s y u lam).det = 0 := by
    rw [show rhoJump rw ro y 0 * xi1 φ f s y u lam *
        (reducedBlockMatrix φ rw ro rr f s y u lam).det *
        elimNu rw ro y (Fin.last (m + 1)) =
      (rhoJump rw ro y 0 * elimNu rw ro y (Fin.last (m + 1))) *
        (xi1 φ f s y u lam * (reducedBlockMatrix φ rw ro rr f s y u lam).det) by ring,
      mul_eq_zero, or_iff_right (mul_ne_zero hρ hν), mul_eq_zero]
  rw [← hlhs, hfac, hrhs]

end CharacteristicRoots

end Papers.arxiv_2207_05625
