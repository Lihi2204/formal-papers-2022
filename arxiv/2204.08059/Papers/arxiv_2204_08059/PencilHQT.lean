module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.QuasiToeplitzBoundary
public import Papers.arxiv_2204_08059.TrajectoryQuadratic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Matrix Pencil HQT Identification, Technical Lemma, and Effective-Domain CGF

This module connects the real matrix pencil `ξ Σ_N⁻¹ - λ M_N` of a centered Gauss–Markov chain
and quasi-Toeplitz quadratic functional to the general HQT framework under standard Lean axioms:
- exact identification of `(ξ • invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N)` with
  `hqtMatrix`, Hermiticity of the corner and bulk blocks, and `IsHQTSeq` membership;
- identification at `ξ = 1` of the HQT symbol, Rayleigh infimum, inverse-symbol Fourier
  coefficients, auxiliary matrices `H_λ` and `K_λ`, and limit boundary blocks `L_λ` and `R_λ`;
- the technical lemma proving invertibility of `H_λ` and `K_λ` and Hermiticity of `L_λ` and `R_λ`
  whenever `f_λ > 0`;
- convergence of the finite-horizon scaled cumulant generating function on the effective domain `Λ`.

## Main declarations

- `Papers.arxiv_2204_08059.pencil_eq_hqtMatrix`,
  `Papers.arxiv_2204_08059.pencil_one_eq_hqtMatrix`,
  `Papers.arxiv_2204_08059.isHermitian_pencilLeft`,
  `Papers.arxiv_2204_08059.isHermitian_pencilBulk`,
  `Papers.arxiv_2204_08059.isHermitian_pencilRight`,
  `Papers.arxiv_2204_08059.isHQTSeq_pencil`
- `Papers.arxiv_2204_08059.hqtSymbol_pencil_one`,
  `Papers.arxiv_2204_08059.hqtSymbolInf_pencil_one`,
  `Papers.arxiv_2204_08059.hqtInvFourier_pencil_one`,
  `Papers.arxiv_2204_08059.hqtH_pencil_one`,
  `Papers.arxiv_2204_08059.hqtK_pencil_one`,
  `Papers.arxiv_2204_08059.hqtLimitLeft_pencil_one`,
  `Papers.arxiv_2204_08059.hqtLimitRight_pencil_one`
- `Papers.arxiv_2204_08059.lem_tech`
- `Papers.arxiv_2204_08059.posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain`,
  `Papers.arxiv_2204_08059.integrable_exp_quadraticFunctional_of_mem_effectiveDomain`,
  `Papers.arxiv_2204_08059.tendsto_finiteCGF_of_mem_effectiveDomain`,
  `Papers.arxiv_2204_08059.tendsto_erealCGF_of_mem_effectiveDomain`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1.1 (, lines 374–392): `lem_tech`.
  - Section 2.2 (, lines 1132–1160): `pencil_eq_hqtMatrix`,
    `hqtSymbol_pencil_one`, `hqtSymbolInf_pencil_one`, `hqtInvFourier_pencil_one`,
    `hqtH_pencil_one`, `hqtK_pencil_one`, `hqtLimitLeft_pencil_one`, `hqtLimitRight_pencil_one`,
    `posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain`,
    `integrable_exp_quadraticFunctional_of_mem_effectiveDomain`,
    `tendsto_finiteCGF_of_mem_effectiveDomain`, `tendsto_erealCGF_of_mem_effectiveDomain`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Matrix Pencil HQT Identification and Block Hermiticity -/

section PencilIdentification

private lemma toComplexMatrix_one {d : ℕ} :
    toComplexMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma toComplexMatrix_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by
  ext i j; simp

private lemma toComplexMatrix_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A - B) = toComplexMatrix A - toComplexMatrix B := by
  ext i j; simp

private lemma toComplexMatrix_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (-A) = -toComplexMatrix A := by
  ext i j; simp

private lemma toComplexMatrix_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (c • A) = (c : ℂ) • toComplexMatrix A := by
  ext i j; simp

private lemma toComplexMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A * B) = toComplexMatrix A * toComplexMatrix B := by
  rw [toComplexMatrix_def, toComplexMatrix_def, toComplexMatrix_def, Matrix.map_mul]

private lemma toComplexMatrix_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (Aᵀ) = (toComplexMatrix A)ᴴ := by
  ext i j
  simp [conjTranspose_apply]

private lemma isSymm_transpose_mul_self {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (Sᵀ * S).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma isSymm_one_add_transpose_mul_self {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (1 + Sᵀ * S).IsSymm :=
  Matrix.isSymm_one.add (isSymm_transpose_mul_self S)

/-- Identification of the complexified matrix pencil `ξ Σ_N⁻¹ - λ M_N` with the HQT matrix
having corner blocks `ξ (Σ₀⁻¹ + Sᵀ S) - λ L`, `ξ I - λ R`, bulk diagonal block
`ξ (I + Sᵀ S) - λ U`, and subdiagonal block `-(ξ S + λ V)`. -/
theorem pencil_eq_hqtMatrix {d : ℕ} (ξ lam : ℝ)
    (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (ξ • invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).map Complex.ofRealHom =
      hqtMatrix
        (toComplexMatrix (ξ • (S₀⁻¹ + Sᵀ * S) - lam • L))
        (toComplexMatrix (ξ • (1 + Sᵀ * S) - lam • U))
        (toComplexMatrix (ξ • 1 - lam • R))
        (toComplexMatrix (-(ξ • S + lam • V)))
        N := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, invTrajectoryCov_apply, quadMatrix_apply, hqtMatrix_apply, toComplexMatrix_apply]
  by_cases h0 : i.1 = 0 ∧ j.1 = 0
  · simp only [h0.1, h0.2, and_self, ↓reduceIte, Matrix.add_apply, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_add]
  · simp only [h0, ↓reduceIte]
    by_cases hN : i.1 = N + 1 ∧ j.1 = N + 1
    · simp only [hN.1, hN.2, and_self, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul]
    · simp only [hN, ↓reduceIte]
      by_cases hij : i.1 = j.1
      · simp only [hij, ↓reduceIte, Matrix.add_apply, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_add]
      · simp only [hij, ↓reduceIte]
        by_cases h1 : i.1 + 1 = j.1
        · simp only [h1, ↓reduceIte, conjTranspose_apply, toComplexMatrix_apply,
            Matrix.transpose_apply, RCLike.star_def, Matrix.neg_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
            Complex.ofReal_neg, Complex.ofReal_add, map_neg, map_add, map_mul, Complex.conj_ofReal]
          ring
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j.1 + 1 = i.1
          · simp only [h2, ↓reduceIte, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
              Complex.ofReal_add]
            ring
          · simp only [h2, ↓reduceIte, mul_zero, sub_zero, Complex.ofReal_zero]

/-- Identification of the complexified unit-weight pencil `Σ_N⁻¹ - λ M_N` with an HQT matrix. -/
theorem pencil_one_eq_hqtMatrix {d : ℕ} (lam : ℝ)
    (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) :
    (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).map Complex.ofRealHom =
      hqtMatrix
        (toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L))
        (toComplexMatrix (1 + Sᵀ * S - lam • U))
        (toComplexMatrix (1 - lam • R))
        (toComplexMatrix (-(S + lam • V)))
        N := by
  simpa only [one_smul] using pencil_eq_hqtMatrix 1 lam S S₀ L U R V N

/-- Hermiticity of the upper-left corner block `toComplexMatrix (ξ • (S₀⁻¹ + Sᵀ * S) - λ L)` of
the matrix pencil when `S₀` and `L` are symmetric. -/
theorem isHermitian_pencilLeft {d : ℕ} {S₀ L : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.IsSymm) (hL : L.IsSymm) (S : Matrix (Fin d) (Fin d) ℝ) (ξ lam : ℝ) :
    (toComplexMatrix (ξ • (S₀⁻¹ + Sᵀ * S) - lam • L)).IsHermitian := by
  rw [toComplexMatrix_def, isHermitian_map_ofRealHom_iff_isSymm]
  exact ((hS₀.inv.add (isSymm_transpose_mul_self S)).smul ξ).sub (hL.smul lam)

/-- Hermiticity of the bulk diagonal block `toComplexMatrix (ξ • (1 + Sᵀ * S) - λ U)` of the
matrix pencil when `U` is symmetric. -/
theorem isHermitian_pencilBulk {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsSymm) (S : Matrix (Fin d) (Fin d) ℝ) (ξ lam : ℝ) :
    (toComplexMatrix (ξ • (1 + Sᵀ * S) - lam • U)).IsHermitian := by
  rw [toComplexMatrix_def, isHermitian_map_ofRealHom_iff_isSymm]
  exact ((isSymm_one_add_transpose_mul_self S).smul ξ).sub (hU.smul lam)

/-- Hermiticity of the lower-right corner block `toComplexMatrix (ξ • 1 - λ R)` of the matrix
pencil when `R` is symmetric. -/
theorem isHermitian_pencilRight {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsSymm) (ξ lam : ℝ) :
    (toComplexMatrix (ξ • 1 - lam • R)).IsHermitian := by
  rw [toComplexMatrix_def, isHermitian_map_ofRealHom_iff_isSymm]
  exact (Matrix.isSymm_one.smul ξ).sub (hR.smul lam)

/-- The complexified matrix pencil `N ↦ (ξ • Σ_N⁻¹ - λ M_N).map Complex.ofRealHom` forms an HQT
matrix sequence whenever `S₀`, `L`, `U`, and `R` are symmetric. -/
theorem isHQTSeq_pencil {d : ℕ} (ξ lam : ℝ) {S₀ L U R : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.IsSymm) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (S V : Matrix (Fin d) (Fin d) ℝ) :
    IsHQTSeq fun N ↦
      (ξ • invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).map Complex.ofRealHom :=
  (isHQTSeq_iff _).mpr ⟨_, _, _, _, isHermitian_pencilLeft hS₀ hL S ξ lam,
    isHermitian_pencilBulk hU S ξ lam, isHermitian_pencilRight hR ξ lam,
    fun N _ ↦ pencil_eq_hqtMatrix ξ lam S S₀ L U R V N⟩

end PencilIdentification

/-! ### 2. Unit-Weight Symbol, Fourier, and Boundary Identifications -/

section UnitWeightIdentifications

/-- Identification of the HQT symbol of the unit-weight matrix pencil with `symbolMatrix`. -/
theorem hqtSymbol_pencil_one {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    hqtSymbol (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) θ =
      symbolMatrix S U V lam θ := by
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [hqtSymbol_def, symbolMatrix_def]
  simp only [toComplexMatrix_neg, toComplexMatrix_add, toComplexMatrix_sub, toComplexMatrix_one,
    toComplexMatrix_mul, toComplexMatrix_transpose, toComplexMatrix_smul, conjTranspose_neg,
    conjTranspose_add, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_sub, smul_neg, smul_smul, hexp, one_smul]
  rw [mul_comm (lam : ℂ) (Complex.exp (-Complex.I * (θ : ℂ))),
    mul_comm (lam : ℂ) (Complex.exp (Complex.I * (θ : ℂ)))]
  abel

/-- Identification of the symbol Rayleigh infimum `hqtSymbolInf` of the unit-weight matrix pencil
with `symbolInf`. -/
theorem hqtSymbolInf_pencil_one {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    hqtSymbolInf (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) =
      symbolInf S U V lam := by
  rw [hqtSymbolInf_def, symbolInf_def]
  simp_rw [hqtSymbol_pencil_one]

/-- Identification of the inverse-symbol Fourier coefficients `hqtInvFourier` of the unit-weight
matrix pencil with `invSymbolFourier`. -/
theorem hqtInvFourier_pencil_one {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℤ) :
    hqtInvFourier (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) n =
      invSymbolFourier S U V lam n := by
  rw [hqtInvFourier_def, invSymbolFourier_def]
  simp_rw [hqtSymbol_pencil_one]

/-- Identification of the auxiliary boundary matrix `hqtH` of the unit-weight matrix pencil with
`techH`. -/
theorem hqtH_pencil_one {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    hqtH (toComplexMatrix (1 + Sᵀ * S - lam • U)) (toComplexMatrix (-(S + lam • V))) =
      techH S U V lam := by
  rw [hqtH_def, techH_def, hqtInvFourier_pencil_one, toComplexMatrix_neg, Matrix.neg_mul,
    sub_neg_eq_add]

/-- Identification of the auxiliary boundary matrix `hqtK` of the unit-weight matrix pencil with
`techK`. -/
theorem hqtK_pencil_one {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    hqtK (toComplexMatrix (1 + Sᵀ * S - lam • U)) (toComplexMatrix (-(S + lam • V))) =
      techK S U V lam := by
  rw [hqtK_def, techK_def, hqtInvFourier_pencil_one, toComplexMatrix_neg, Matrix.mul_neg,
    sub_neg_eq_add]

/-- Identification of the left limit boundary block `hqtLimitLeft` of the unit-weight matrix
pencil with `boundaryLeft`. -/
theorem hqtLimitLeft_pencil_one {d : ℕ} (S S₀ L U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    hqtLimitLeft (toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L))
      (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) =
      boundaryLeft S S₀ L U V lam := by
  rw [hqtLimitLeft_def, boundaryLeft_def, hqtInvFourier_pencil_one, hqtH_pencil_one,
    toComplexMatrix_neg, conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

/-- Identification of the right limit boundary block `hqtLimitRight` of the unit-weight matrix
pencil with `boundaryRight`. -/
theorem hqtLimitRight_pencil_one {d : ℕ} (S U R V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    hqtLimitRight (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (1 - lam • R))
      (toComplexMatrix (-(S + lam • V))) =
      boundaryRight S U R V lam := by
  rw [hqtLimitRight_def, boundaryRight_def, hqtInvFourier_pencil_one, hqtK_pencil_one,
    toComplexMatrix_neg, conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

end UnitWeightIdentifications

/-! ### 3. Technical Lemma for Spectral Boundary Matrices -/

section TechnicalLemma

/-- Invertibility of `techH` and `techK` and Hermiticity of the limit boundary blocks
`boundaryLeft` and `boundaryRight` whenever `S₀` is positive definite, `L`, `U`, `R` are
symmetric, and the symbol Rayleigh infimum `symbolInf S U V lam` is strictly positive. -/
theorem lem_tech {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hf : 0 < symbolInf S U V lam) :
    (IsUnit (techH S U V lam) ∧ IsUnit (techK S U V lam)) ∧
      (boundaryLeft S S₀ L U V lam).IsHermitian ∧
      (boundaryRight S U R V lam).IsHermitian := by
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hA := isHermitian_pencilLeft hS₀_symm hL S 1 lam
  have hD := isHermitian_pencilBulk hU S 1 lam
  have hB := isHermitian_pencilRight hR 1 lam
  simp only [one_smul] at hA hD hB
  have hf' : 0 < hqtSymbolInf (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) := by
    rwa [hqtSymbolInf_pencil_one]
  obtain ⟨⟨hH, hK⟩, _, hL_herm, hR_herm⟩ := lem_terzo hA hD hB hf'
  rw [hqtH_pencil_one] at hH
  rw [hqtK_pencil_one] at hK
  rw [hqtLimitLeft_pencil_one] at hL_herm
  rw [hqtLimitRight_pencil_one] at hR_herm
  exact ⟨⟨hH, hK⟩, hL_herm, hR_herm⟩

end TechnicalLemma

/-! ### 4. Effective-Domain Positivity, Exponential Integrability, and CGF Convergence -/

section EffectiveDomainCGF

private lemma prop_detQ_pencil_one {d : ℕ} [NeZero d] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ effectiveDomainSet S S₀ L U R V) :
    (∀ᶠ N in atTop, (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef) ∧
      Tendsto
        (fun N : ℕ ↦
          (N : ℝ)⁻¹ * Real.log (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).det)
        atTop
        (𝓝 ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (symbolMatrix S U V lam θ).det.re)) := by
  rw [mem_effectiveDomainSet_iff] at hmem
  obtain ⟨hf, hL_pd, hR_pd⟩ := hmem
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hA := isHermitian_pencilLeft hS₀_symm hL S 1 lam
  have hD := isHermitian_pencilBulk hU S 1 lam
  have hB := isHermitian_pencilRight hR 1 lam
  simp only [one_smul] at hA hD hB
  have hf' : 0 < hqtSymbolInf (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V))) := by
    rwa [hqtSymbolInf_pencil_one]
  have hL' : (hqtLimitLeft (toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L))
      (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (-(S + lam • V)))).PosDef := by
    rwa [hqtLimitLeft_pencil_one]
  have hR' : (hqtLimitRight (toComplexMatrix (1 + Sᵀ * S - lam • U))
      (toComplexMatrix (1 - lam • R))
      (toComplexMatrix (-(S + lam • V)))).PosDef := by
    rwa [hqtLimitRight_pencil_one]
  obtain ⟨hpd_ev, hdet_lim⟩ := prop_detQ hA hD hB hf' hL' hR'
  refine ⟨?_, ?_⟩
  · filter_upwards [hpd_ev] with N hN
    rw [← pencil_one_eq_hqtMatrix lam S S₀ L U R V N] at hN
    exact posDef_map_ofRealHom_iff.mp hN
  · have hdet_eq : ∀ N : ℕ,
        (hqtMatrix (toComplexMatrix (S₀⁻¹ + Sᵀ * S - lam • L))
          (toComplexMatrix (1 + Sᵀ * S - lam • U))
          (toComplexMatrix (1 - lam • R))
          (toComplexMatrix (-(S + lam • V))) N).det.re =
        (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).det := fun N ↦ by
      rw [← pencil_one_eq_hqtMatrix lam S S₀ L U R V N, det_map_ofRealHom, Complex.ofReal_re]
    simp_rw [hdet_eq, hqtSymbol_pencil_one] at hdet_lim
    exact hdet_lim

/-- Eventual positive definiteness of `Σ_N⁻¹ - λ M_N` for every `λ` in the effective domain `Λ`. -/
theorem posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ effectiveDomainSet S S₀ L U R V) :
    ∀ᶠ N in atTop, (invTrajectoryCov S S₀ N - lam • quadMatrix L U R V N).PosDef :=
  (prop_detQ_pencil_one hS₀ hL hU hR hmem).1

/-- Eventual exponential integrability of `exp(λ W_N)` for every `λ` in the effective domain `Λ`.
-/
theorem integrable_exp_quadraticFunctional_of_mem_effectiveDomain {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ effectiveDomainSet S S₀ L U R V) :
    ∀ᶠ N in atTop, Integrable (fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X N ω)) P := by
  have hev := (tendsto_sub_atTop_nat 2).eventually
    (posDef_invTrajectoryCov_sub_smul_of_mem_effectiveDomain hS₀ hL hU hR hmem)
  filter_upwards [eventually_ge_atTop 2, hev] with N hN2 hpos
  have hint := (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR (N - 2) lam).mpr hpos
  rwa [Nat.sub_add_cancel hN2] at hint

private lemma log_integral_exp_quadraticFunctional_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) (M : ℕ) (lam : ℝ)
    (hpos : (invTrajectoryCov S S₀ M - lam • quadMatrix L U R V M).PosDef) :
    Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X (M + 2) ω) ∂P) =
      -(1 / 2 : ℝ) * Real.log S₀.det -
        (1 / 2 : ℝ) * Real.log (invTrajectoryCov S S₀ M - lam • quadMatrix L U R V M).det := by
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X (M + 2) ω)
  have hint : Integrable f P :=
    (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR M lam).mpr hpos
  have hf_pos : ∀ ω, 0 < f ω := fun ω ↦ Real.exp_pos _
  have hint_pos : 0 < ∫ ω, f ω ∂P :=
    integral_pos_iff_support_of_nonneg (fun ω ↦ (hf_pos ω).le) hint |>.mpr (by
      have hsupp : Function.support f = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hf_pos ω).ne'
      rw [hsupp]
      simp)
  have hlog_ereal :
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = ((Real.log (∫ ω, f ω ∂P) : ℝ) : EReal) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ (hf_pos ω).le),
      ENNReal.log_ofReal, ite_eq_right (not_le.mpr hint_pos)]
  have hgauss := lem_gauss_int (V := V) hchain hS₀ hL hU hR M lam
  simp only [hpos, ↓reduceIte] at hgauss
  change ENNReal.log (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = _ at hgauss
  rw [hlog_ereal] at hgauss
  exact EReal.coe_injective hgauss

/-- Convergence of the finite-horizon scaled cumulant generating function
`(1 / N) ln E[exp(λ W_N)]` to `asymptoticCGF S U V λ` on the effective domain `Λ`. -/
theorem tendsto_finiteCGF_of_mem_effectiveDomain {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ effectiveDomainSet S S₀ L U R V) :
    Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X N ω) ∂P))
      atTop (𝓝 (asymptoticCGF S U V lam)) := by
  obtain ⟨hpos_ev, hdet_lim⟩ := prop_detQ_pencil_one hS₀ hL hU hR hmem
  have hinv_zero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun N : ℕ ↦ -(1 / 2 : ℝ) * ((N : ℝ)⁻¹ * Real.log S₀.det))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ -(1 / 2 : ℝ) * ((N : ℝ)⁻¹ * Real.log S₀.det))
        atTop (𝓝 (-(1 / 2 : ℝ) * (0 * Real.log S₀.det))) :=
      tendsto_const_nhds.mul (hinv_zero.mul tendsto_const_nhds)
    simpa only [zero_mul, mul_zero] using hmul
  have hratio : Tendsto (fun N : ℕ ↦ ((N - 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 2 * (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_zero)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hN2]
    push_cast
    field_simp [hN_ne]
  have hdet_shift :
      Tendsto
        (fun N : ℕ ↦
          ((N - 2 : ℕ) : ℝ)⁻¹ *
            Real.log (invTrajectoryCov S S₀ (N - 2) - lam • quadMatrix L U R V (N - 2)).det)
        atTop
        (𝓝 ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (symbolMatrix S U V lam θ).det.re)) :=
    hdet_lim.comp (tendsto_sub_atTop_nat 2)
  have hterm2 :
      Tendsto
        (fun N : ℕ ↦
          (1 / 2 : ℝ) * (((N - 2 : ℕ) : ℝ) / (N : ℝ)) *
            (((N - 2 : ℕ) : ℝ)⁻¹ *
              Real.log (invTrajectoryCov S S₀ (N - 2) - lam • quadMatrix L U R V (N - 2)).det))
        atTop
        (𝓝 (-asymptoticCGF S U V lam)) := by
    have hmul := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hratio).mul hdet_shift
    have hlim_eq : (1 / 2 : ℝ) * 1 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (symbolMatrix S U V lam θ).det.re) =
        -asymptoticCGF S U V lam := by
      rw [asymptoticCGF_def]
      ring
    rwa [hlim_eq] at hmul
  have hdiff :
      Tendsto
        (fun N : ℕ ↦
          -(1 / 2 : ℝ) * ((N : ℝ)⁻¹ * Real.log S₀.det) -
            (1 / 2 : ℝ) * (((N - 2 : ℕ) : ℝ) / (N : ℝ)) *
              (((N - 2 : ℕ) : ℝ)⁻¹ *
                Real.log (invTrajectoryCov S S₀ (N - 2) - lam • quadMatrix L U R V (N - 2)).det))
        atTop (𝓝 (asymptoticCGF S U V lam)) := by
    simpa using hterm1.sub hterm2
  refine hdiff.congr' ?_
  have hev := (tendsto_sub_atTop_nat 2).eventually hpos_ev
  filter_upwards [eventually_ge_atTop 3, hev] with N hN3 hpos
  have hN2 : 2 ≤ N := by omega
  have hNm2_ne : ((N - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog := log_integral_exp_quadraticFunctional_eq hchain hS₀ hL hU hR (N - 2) lam hpos
  have hW : ∀ ω, quadraticFunctional L U R V X (N - 2 + 2) ω =
      quadraticFunctional L U R V X N ω := fun ω ↦ by
    rw [Nat.sub_add_cancel hN2]
  simp_rw [hW] at hlog
  rw [hlog]
  field_simp [hNm2_ne, hN_ne]

/-- Convergence in `EReal` of the finite-horizon scaled cumulant generating function
`(1 / N) ln E[exp(λ W_N)]` to `(asymptoticCGF S U V λ : EReal)` on the effective domain `Λ`. -/
theorem tendsto_erealCGF_of_mem_effectiveDomain {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {lam : ℝ}
    (hmem : lam ∈ effectiveDomainSet S S₀ L U R V) :
    Tendsto
      (fun N : ℕ ↦
        (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * quadraticFunctional L U R V X N ω)) ∂P))
      atTop (𝓝 ((asymptoticCGF S U V lam : ℝ) : EReal)) := by
  have hfin :
      Tendsto
        (fun N : ℕ ↦
          (((N : ℝ)⁻¹ *
            Real.log (∫ ω, Real.exp (lam * quadraticFunctional L U R V X N ω) ∂P) : ℝ) : EReal))
        atTop (𝓝 ((asymptoticCGF S U V lam : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_finiteCGF_of_mem_effectiveDomain hchain hS₀ hL hU hR hmem)
  refine hfin.congr' ?_
  have hint_ev :=
    integrable_exp_quadraticFunctional_of_mem_effectiveDomain hchain hS₀ hL hU hR hmem
  filter_upwards [hint_ev] with N hint
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * quadraticFunctional L U R V X N ω)
  have hf_pos : ∀ ω, 0 < f ω := fun ω ↦ Real.exp_pos _
  have hint_pos : 0 < ∫ ω, f ω ∂P :=
    integral_pos_iff_support_of_nonneg (fun ω ↦ (hf_pos ω).le) hint |>.mpr (by
      have hsupp : Function.support f = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hf_pos ω).ne'
      rw [hsupp]
      simp)
  change (((N : ℝ)⁻¹ * Real.log (∫ ω, f ω ∂P) : ℝ) : EReal) =
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (f ω) ∂P)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ (hf_pos ω).le),
    ENNReal.log_ofReal, ite_eq_right (not_le.mpr hint_pos), EReal.coe_mul]

end EffectiveDomainCGF

end Papers.arxiv_2204_08059
