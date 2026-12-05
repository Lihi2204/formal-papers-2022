module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372v3, https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.SubsystemAlgebras

import Mathlib.Data.Matrix.Basis

/-!
# Explicit Relative Modular Operators, Partial-Trace Recovery, and Factor-Order Witness

This module completes the formalization of Section 3 (Eqs. (21)–(25)) of Lin, Kim, and Hsieh
(*Lett. Math. Phys.* 113, 68 (2023), `arXiv:2211.13372v3`), building on `RelativeModular` and
`SubsystemAlgebras`:

1. **Pure-state density matrices and fourth-subsystem partial trace**:
   We define `pureStateMatrix` ($|\psi\rangle\langle\psi|$) and `partialTraceFourth` (partial trace
   over the fourth subsystem $D$), establishing positive semidefiniteness and Loewner monotonicity.
2. **Explicit tensor-product formula for relative modular operators**:
   For `rightFactorVonNeumannAlgebra m n`, `subalgebraBCD` ($\mathcal{A}_1$), and `subalgebraCD`
   ($\mathcal{A}_2$), we prove strict positivity of the reduced states of a cyclic vector `Ψ` and
   evaluate $\Delta_{\Psi|\Phi;\mathcal{A}_1} = \rho_A^{-1} \otimes \sigma_{BCD}$ and
   $\Delta_{\Psi|\Phi;\mathcal{A}_2} = \rho_{AB}^{-1} \otimes \sigma_{CD}$.
3. **Conditional partial-trace recovery and factor-order witness**:
   Whenever a common cyclic and separating vector `Ψ` exists for both $\mathcal{A}_1$ and
   $\mathcal{A}_2$, applying `partialTraceFourth` to subalgebra monotonicity recovers
   $\rho_A^{-1} \otimes \sigma_{BC} \le \rho_{AB}^{-1} \otimes \sigma_C$. Finally, on
   $\mathbb{C}^2 \otimes \mathbb{C}^1 \otimes \mathbb{C}^1 \otimes \mathbb{C}^2$ we exhibit unit
   purifications `Ψ, Φ` of strictly positive definite density matrices for which $S^\dagger S =
   \rho_A^{-1} \otimes \sigma_{BCD}$ whereas $S S^\dagger \ne \rho_A^{-1} \otimes \sigma_{BCD}$.

## Main declarations

- `Papers.arxiv_2211_13372.pureStateMatrix`, `Papers.arxiv_2211_13372.partialTraceFourth`,
  `Papers.arxiv_2211_13372.partialTraceFourth_mono`
- `Papers.arxiv_2211_13372.posDef_partialTraceRight_vecMulVec_of_isCyclic`,
  `Papers.arxiv_2211_13372.posDef_marginalA_pureStateMatrix_of_isCyclic_subalgebraBCD`,
  `Papers.arxiv_2211_13372.posDef_marginalAB_pureStateMatrix_of_isCyclic_subalgebraCD`
- `Papers.arxiv_2211_13372.relativeModularOperator_rightFactorVonNeumannAlgebra_eq`,
  `Papers.arxiv_2211_13372.relativeModularOperator_subalgebraBCD_eq`,
  `Papers.arxiv_2211_13372.relativeModularOperator_subalgebraCD_eq`
- `Papers.arxiv_2211_13372.partialTraceFourth_le_of_isCyclic_isSeparating_both`,
  `Papers.arxiv_2211_13372.antilinearSelfCompAdjoint_ne_inv_kronecker_witness`

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`, Section 3):
  - Explicit relative modular operators Eq. (24):
    `relativeModularOperator_rightFactorVonNeumannAlgebra_eq`,
    `relativeModularOperator_subalgebraBCD_eq`, `relativeModularOperator_subalgebraCD_eq`.
  - Partial trace over $D$ Eq. (25):
    `partialTraceFourth`, `partialTraceFourth_mono`,
    `partialTraceFourth_le_of_isCyclic_isSeparating_both`.
  - Composition order $S^\dagger S$ vs $S S^\dagger$ (inline definition before Eq. (21)):
    `antilinearSelfCompAdjoint_ne_inv_kronecker_witness`.

## Formalization notes

- In `main_arxiv3.tex` (`arXiv:2211.13372v3`, Section 3, inline definition before Eq. (21)),
  the text writes $\Delta_{\Psi|\Phi;\mathcal{A}} = S_{\Psi|\Phi;\mathcal{A}}
  S_{\Psi|\Phi;\mathcal{A}}^\dagger$ rather than the standard Araki–Tomita–Takesaki convention
  $\Delta_{\Psi|\Phi;\mathcal{A}} = S_{\Psi|\Phi;\mathcal{A}}^\dagger S_{\Psi|\Phi;\mathcal{A}}$
  needed for $\Delta_{\Psi|\Phi;\mathcal{A}_2} = \rho_{AB}^{-1} \otimes \sigma_{CD}$ and
  $\Delta_{\Psi|\Phi;\mathcal{A}_1} = \rho_A^{-1} \otimes \sigma_{BCD}$ in Eq. (24).
  `relativeModularOperator` uses $S^\dagger S$, and
  `antilinearSelfCompAdjoint_ne_inv_kronecker_witness` exhibits a concrete witness on
  $\mathbb{C}^2 \otimes \mathbb{C}^1 \otimes \mathbb{C}^1 \otimes \mathbb{C}^2$ where
  $S S^\dagger \ne \rho_A^{-1} \otimes \sigma_{BCD}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

/-! ### Explicit Relative Modular Operators, Partial-Trace Recovery, and Factor-Order Witness -/

section ModularOperatorFormula

/-- Rank-one outer-product matrix $|\psi\rangle\langle\psi|$ associated with a Hilbert-space
vector `ψ : EuclideanSpace ℂ ι`. -/
def pureStateMatrix {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

/-- Definitional expansion of `pureStateMatrix`. -/
theorem pureStateMatrix_def {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    pureStateMatrix ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
  rfl

/-- Entrywise evaluation of `pureStateMatrix`. -/
@[simp, grind =]
theorem pureStateMatrix_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureStateMatrix ψ i j = ψ i * star (ψ j) := by
  rfl

/-- Every `pureStateMatrix ψ` is positive semidefinite. -/
theorem posSemidef_pureStateMatrix {ι : Type*} [Finite ι] (ψ : EuclideanSpace ℂ ι) :
    (pureStateMatrix ψ).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  exact Matrix.posSemidef_vecMulVec_self_star ψ.ofLp

/-- Partial trace over the fourth subsystem `D` of a four-party matrix on `(A × B) × (C × D)`,
yielding a tripartite matrix on `(A × B) × C`. -/
def partialTraceFourth {R A B C D : Type*} [AddCommMonoid R] [Fintype D]
    (τ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) R) :
    Matrix ((A × B) × C) ((A × B) × C) R :=
  Matrix.partialTraceRight
    (τ.submatrix (Equiv.prodAssoc (A × B) C D) (Equiv.prodAssoc (A × B) C D))

/-- Definitional expansion of `partialTraceFourth`. -/
theorem partialTraceFourth_def {R A B C D : Type*} [AddCommMonoid R] [Fintype D]
    (τ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) R) :
    partialTraceFourth τ = Matrix.partialTraceRight
      (τ.submatrix (Equiv.prodAssoc (A × B) C D) (Equiv.prodAssoc (A × B) C D)) := by
  rfl

/-- Entrywise evaluation of `partialTraceFourth`. -/
@[simp, grind =]
theorem partialTraceFourth_apply {R A B C D : Type*} [AddCommMonoid R] [Fintype D]
    (τ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) R) (p q : (A × B) × C) :
    partialTraceFourth τ p q = ∑ d : D, τ (p.1, (p.2, d)) (q.1, (q.2, d)) := by
  simp [partialTraceFourth_def, Matrix.partialTraceRight_apply]

/-- `partialTraceFourth` preserves the Loewner partial order on matrices. -/
theorem partialTraceFourth_mono {A B C D : Type*} [Finite A] [Finite B] [Finite C] [Fintype D]
    {Z₁ Z₂ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ} (h : Z₁ ≤ Z₂) :
    partialTraceFourth Z₁ ≤ partialTraceFourth Z₂ := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : Fintype C := Fintype.ofFinite C
  rw [Matrix.le_iff] at h ⊢
  have hsub : ((Z₂ - Z₁).submatrix (Equiv.prodAssoc (A × B) C D)
      (Equiv.prodAssoc (A × B) C D)).PosSemidef := h.submatrix (Equiv.prodAssoc (A × B) C D)
  have hdiff : partialTraceFourth Z₂ - partialTraceFourth Z₁ =
      Matrix.partialTraceRight ((Z₂ - Z₁).submatrix
        (Equiv.prodAssoc (A × B) C D) (Equiv.prodAssoc (A × B) C D)) := by
    ext p q; simp [partialTraceFourth_apply, Finset.sum_sub_distrib]
  rw [hdiff]
  exact hsub.partialTraceRight

private def foldBipartite {m n : Type*} (v : EuclideanSpace ℂ (m × n)) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ v (i, j)

@[simp]
private lemma foldBipartite_apply {m n : Type*} (v : EuclideanSpace ℂ (m × n)) (i : m) (j : n) :
    foldBipartite v i j = v (i, j) := rfl

private lemma inner_eq_trace_foldBipartite {m n : Type*} [Fintype m] [Fintype n]
    (u v : EuclideanSpace ℂ (m × n)) :
    ⟪u, v⟫_ℂ = ((foldBipartite u)ᴴ * foldBipartite v).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    foldBipartite_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, ← RCLike.star_def]
  exact mul_comm _ _

private lemma partialTraceRight_vecMulVec_eq_mul_conjTranspose {m n : Type*} [Fintype n]
    (Ψ : EuclideanSpace ℂ (m × n)) :
    (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight =
      foldBipartite Ψ * (foldBipartite Ψ)ᴴ := by
  ext i₁ i₂
  simp [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma transpose_partialTraceLeft_vecMulVec {m n : Type*} [Fintype m]
    (Φ : EuclideanSpace ℂ (m × n)) :
    ((Matrix.vecMulVec Φ.ofLp (star Φ.ofLp)).partialTraceLeft)ᵀ =
      (foldBipartite Φ)ᴴ * foldBipartite Φ := by
  ext j₁ j₂
  simp [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma foldBipartite_kronecker_toEuclideanCLM {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (v : EuclideanSpace ℂ (m × n)) :
    foldBipartite (Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) (P ⊗ₖ Q) v) =
      P * foldBipartite v * Qᵀ := by
  ext i j
  rw [foldBipartite_apply, Matrix.toEuclideanCLM_apply_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
    foldBipartite_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma foldBipartite_one_kronecker_toEuclideanCLM {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v : EuclideanSpace ℂ (m × n)) :
    foldBipartite
      (Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ M) v) =
      foldBipartite v * Mᵀ := by
  rw [foldBipartite_kronecker_toEuclideanCLM, Matrix.one_mul]

/-- If `Ψ : EuclideanSpace ℂ (m × n)` (with `n` nonempty) is cyclic for
`rightFactorVonNeumannAlgebra m n`, then its left reduced matrix
`(vecMulVec Ψ (star Ψ)).partialTraceRight` is strictly positive definite. -/
theorem posDef_partialTraceRight_vecMulVec_of_isCyclic {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : EuclideanSpace ℂ (m × n)}
    (hcyc : (rightFactorVonNeumannAlgebra m n).IsCyclicVector Ψ) :
    ((Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight).PosDef := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  rw [partialTraceRight_vecMulVec_eq_mul_conjTranspose]
  refine Matrix.PosDef.mul_conjTranspose_self (foldBipartite Ψ) fun x₁ x₂ hx ↦ ?_
  change x₁ ᵥ* foldBipartite Ψ = x₂ ᵥ* foldBipartite Ψ at hx
  ext i₀
  obtain ⟨T, hT, hTΨ⟩ :=
    exists_mem_apply_eq_of_isCyclicVector hcyc (PiLp.single 2 (i₀, j₀) (1 : ℂ))
  rw [mem_rightFactorVonNeumannAlgebra_iff] at hT; rcases hT with ⟨M, rfl⟩
  rw [← toEuclideanCLM_eq_toContinuousLinearMap] at hTΨ
  have hf : foldBipartite Ψ * Mᵀ = foldBipartite (PiLp.single 2 (i₀, j₀) (1 : ℂ)) := by
    rw [← foldBipartite_one_kronecker_toEuclideanCLM, hTΨ]
  have heval : ∀ x : m → ℂ,
      (x ᵥ* foldBipartite (PiLp.single 2 (i₀, j₀) (1 : ℂ))) j₀ = x i₀ := fun x ↦ by
    simp [Matrix.vecMul, dotProduct, PiLp.single_apply]
  calc x₁ i₀ = (x₁ ᵥ* (foldBipartite Ψ * Mᵀ)) j₀ := by rw [hf, heval]
    _ = ((x₁ ᵥ* foldBipartite Ψ) ᵥ* Mᵀ) j₀ := by rw [Matrix.vecMul_vecMul]
    _ = ((x₂ ᵥ* foldBipartite Ψ) ᵥ* Mᵀ) j₀ := by rw [hx]
    _ = (x₂ ᵥ* (foldBipartite Ψ * Mᵀ)) j₀ := by rw [← Matrix.vecMul_vecMul]
    _ = x₂ i₀ := by rw [hf, heval]

private lemma conjTranspose_foldBipartite_mul_inv_mul_self {m n : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : EuclideanSpace ℂ (m × n)}
    (hcyc : (rightFactorVonNeumannAlgebra m n).IsCyclicVector Ψ)
    (hsep : (rightFactorVonNeumannAlgebra m n).IsSeparatingVector Ψ) :
    (foldBipartite Ψ)ᴴ * ((Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight)⁻¹ *
      foldBipartite Ψ = 1 := by
  let ρ₁ := (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight
  have hρ₁ : ρ₁.PosDef := posDef_partialTraceRight_vecMulVec_of_isCyclic hcyc
  let e : n ≃ m :=
    Fintype.equivOfCardEq (card_eq_of_isCyclic_isSeparating_rightFactor hcyc hsep).symm
  let Q : Matrix n n ℂ := (foldBipartite Ψ).submatrix e id
  have hQQ : Q * Qᴴ = ρ₁.submatrix e e := by
    ext j₁ j₂; simp [ρ₁, partialTraceRight_vecMulVec_eq_mul_conjTranspose, Q, Matrix.mul_apply]
  have hunitQQ : IsUnit (Q * Qᴴ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, hQQ]; exact (hρ₁.submatrix e.injective).isUnit
  rw [Matrix.det_mul] at hunitQQ
  have hunitQ : IsUnit Q.det := isUnit_of_mul_isUnit_left hunitQQ
  have hunitQh : IsUnit Qᴴ.det := isUnit_of_mul_isUnit_right hunitQQ
  have hinvQQ : (Q * Qᴴ)⁻¹ = (Qᴴ)⁻¹ * Q⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (Q * Qᴴ) * ((Qᴴ)⁻¹ * Q⁻¹)
      _ = Q * (Qᴴ * (Qᴴ)⁻¹) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hunitQh, mul_one, Matrix.mul_nonsing_inv _ hunitQ]
  have hsub : (foldBipartite Ψ)ᴴ * ρ₁⁻¹ * foldBipartite Ψ = Qᴴ * (Q * Qᴴ)⁻¹ * Q := by
    have hρinv : ρ₁⁻¹.submatrix e e = (Q * Qᴴ)⁻¹ := by rw [hQQ, Matrix.inv_submatrix_equiv]
    rw [← hρinv]; ext j₁ j₂
    simp only [Matrix.mul_apply, Q, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    congr 1
    exact (Equiv.sum_comp e _).symm
  rw [hsub, hinvQQ]
  calc Qᴴ * ((Qᴴ)⁻¹ * Q⁻¹) * Q
    _ = (Qᴴ * (Qᴴ)⁻¹) * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hunitQh, Matrix.nonsing_inv_mul _ hunitQ, mul_one]

/-- **Bipartite relative modular operator formula**: for `Ψ, Φ : EuclideanSpace ℂ (m × n)` with
`m, n` nonempty and `Ψ` cyclic and separating for `rightFactorVonNeumannAlgebra m n`,
$\Delta_{\Psi|\Phi; \{I_m \otimes M_n\}} = \rho_1^{-1} \otimes \sigma_2$, where
$\rho_1 = \mathrm{Tr}_2(|\Psi\rangle\langle\Psi|)$ and
$\sigma_2 = \mathrm{Tr}_1(|\Phi\rangle\langle\Phi|)$. -/
theorem relativeModularOperator_rightFactorVonNeumannAlgebra_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    (Ψ Φ : EuclideanSpace ℂ (m × n))
    (hcyc : (rightFactorVonNeumannAlgebra m n).IsCyclicVector Ψ)
    (hsep : (rightFactorVonNeumannAlgebra m n).IsSeparatingVector Ψ) :
    relativeModularOperator (rightFactorVonNeumannAlgebra m n) Ψ Φ hcyc hsep =
      ((((Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight)⁻¹ ⊗ₖ
        (Matrix.vecMulVec Φ.ofLp (star Φ.ofLp)).partialTraceLeft).toEuclideanLin
          ).toContinuousLinearMap := by
  let ρ₁ := (Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp)).partialTraceRight
  let σ₂ := (Matrix.vecMulVec Φ.ofLp (star Φ.ofLp)).partialTraceLeft
  rw [← toEuclideanCLM_eq_toContinuousLinearMap]
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  obtain ⟨Tu, hTu, rfl⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc u
  obtain ⟨Tv, hTv, rfl⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc v
  rw [mem_rightFactorVonNeumannAlgebra_iff] at hTu hTv
  rcases hTu with ⟨A, rfl⟩; rcases hTv with ⟨B, rfl⟩
  have hAmem : Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ A) ∈
      rightFactorVonNeumannAlgebra m n :=
    mem_rightFactorVonNeumannAlgebra_iff.mpr ⟨A, (toEuclideanCLM_eq_toContinuousLinearMap _).symm⟩
  have hBmem : Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ B) ∈
      rightFactorVonNeumannAlgebra m n :=
    mem_rightFactorVonNeumannAlgebra_iff.mpr ⟨B, (toEuclideanCLM_eq_toContinuousLinearMap _).symm⟩
  simp only [← toEuclideanCLM_eq_toContinuousLinearMap]
  rw [inner_relativeModularOperator_right, relativeTomitaS_apply_mem hcyc hsep hAmem,
    relativeTomitaS_apply_mem hcyc hsep hBmem, ← map_star, ← map_star]
  have hstar : ∀ M : Matrix n n ℂ,
      star ((1 : Matrix m m ℂ) ⊗ₖ M) = (1 : Matrix m m ℂ) ⊗ₖ Mᴴ := fun M ↦ by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hstar A, hstar B, inner_eq_trace_foldBipartite, inner_eq_trace_foldBipartite,
    foldBipartite_one_kronecker_toEuclideanCLM, foldBipartite_one_kronecker_toEuclideanCLM,
    foldBipartite_one_kronecker_toEuclideanCLM, foldBipartite_kronecker_toEuclideanCLM,
    foldBipartite_one_kronecker_toEuclideanCLM]
  simp only [Matrix.conjTranspose_mul]
  have hBt : (Bᴴᵀ)ᴴ = Bᵀ := by ext i j; simp
  have hAt : (Aᵀ)ᴴ = Aᴴᵀ := by ext i j; simp
  rw [hBt, hAt]
  have hlhs :
      (Bᵀ * (foldBipartite Φ)ᴴ * (foldBipartite Φ * Aᴴᵀ)).trace = (Bᵀ * σ₂ᵀ * Aᴴᵀ).trace := by
    have hmul : Bᵀ * (foldBipartite Φ)ᴴ * (foldBipartite Φ * Aᴴᵀ) =
        Bᵀ * ((foldBipartite Φ)ᴴ * foldBipartite Φ) * Aᴴᵀ := by simp only [Matrix.mul_assoc]
    rw [hmul, ← transpose_partialTraceLeft_vecMulVec Φ]
  have hrhs :
      (Aᴴᵀ * (foldBipartite Ψ)ᴴ * (ρ₁⁻¹ * (foldBipartite Ψ * Bᵀ) * σ₂ᵀ)).trace =
        (Bᵀ * σ₂ᵀ * Aᴴᵀ).trace := by
    have hmul : Aᴴᵀ * (foldBipartite Ψ)ᴴ * (ρ₁⁻¹ * (foldBipartite Ψ * Bᵀ) * σ₂ᵀ) =
        Aᴴᵀ * ((foldBipartite Ψ)ᴴ * ρ₁⁻¹ * foldBipartite Ψ) * (Bᵀ * σ₂ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, conjTranspose_foldBipartite_mul_inv_mul_self hcyc hsep, Matrix.mul_one,
      Matrix.trace_mul_comm Aᴴᵀ (Bᵀ * σ₂ᵀ)]
  exact hlhs.trans hrhs.symm

private lemma partialTraceRight_vecMulVec_prodAssoc_symm {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Ψ : EuclideanSpace ℂ ((A × B) × (C × D))) :
    (Matrix.vecMulVec
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc A B (C × D)).symm).symm Ψ).ofLp
      (star ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodAssoc A B (C × D)).symm).symm Ψ).ofLp)).partialTraceRight =
      marginalA (pureStateMatrix Ψ) := by
  ext a₁ a₂
  simp only [Matrix.partialTraceRight_apply, Fintype.sum_prod_type, Matrix.vecMulVec_apply,
    Pi.star_apply, marginalA_apply, pureStateMatrix_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun cd _ ↦ ?_
  simp [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft']

section FourPartyModular

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Strict positivity of $\rho_A = \mathrm{Tr}_{BCD}(|\Psi\rangle\langle\Psi|)$ when `Ψ` is cyclic
for $\mathcal{A}_1$ (`subalgebraBCD A B C D`). -/
theorem posDef_marginalA_pureStateMatrix_of_isCyclic_subalgebraBCD [Nonempty B]
    {Ψ : EuclideanSpace ℂ ((A × B) × (C × D))}
    (hcyc : (subalgebraBCD A B C D).IsCyclicVector Ψ) :
    (marginalA (pureStateMatrix Ψ)).PosDef := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc A B (C × D)).symm
  rw [subalgebraBCD_def] at hcyc
  have hcyc' : (rightFactorVonNeumannAlgebra A (B × (C × D))).IsCyclicVector (U.symm Ψ) :=
    (isCyclicVector_mapVonNeumannAlgebra_iff U).mp hcyc
  rw [← partialTraceRight_vecMulVec_prodAssoc_symm Ψ]
  exact posDef_partialTraceRight_vecMulVec_of_isCyclic hcyc'

/-- Strict positivity of $\rho_{AB} = \mathrm{Tr}_{CD}(|\Psi\rangle\langle\Psi|)$ when `Ψ` is
cyclic for $\mathcal{A}_2$ (`subalgebraCD A B C D`). -/
theorem posDef_marginalAB_pureStateMatrix_of_isCyclic_subalgebraCD
    {Ψ : EuclideanSpace ℂ ((A × B) × (C × D))}
    (hcyc : (subalgebraCD A B C D).IsCyclicVector Ψ) :
    (marginalAB (pureStateMatrix Ψ)).PosDef := by
  rw [subalgebraCD_def] at hcyc
  rw [marginalAB_def, pureStateMatrix_def]
  exact posDef_partialTraceRight_vecMulVec_of_isCyclic hcyc

/-- Explicit relative modular operator for $\mathcal{A}_1$ (`subalgebraBCD A B C D`):
$\Delta_{\Psi|\Phi;\mathcal{A}_1} = \rho_A^{-1} \otimes \sigma_{BCD}$. -/
theorem relativeModularOperator_subalgebraBCD_eq [Nonempty A] [Nonempty B]
    (Ψ Φ : EuclideanSpace ℂ ((A × B) × (C × D)))
    (hcyc : (subalgebraBCD A B C D).IsCyclicVector Ψ)
    (hsep : (subalgebraBCD A B C D).IsSeparatingVector Ψ) :
    relativeModularOperator (subalgebraBCD A B C D) Ψ Φ hcyc hsep =
      ((kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
        (marginalBC (pureStateMatrix Φ))).toEuclideanLin).toContinuousLinearMap := by
  let e := Equiv.prodAssoc A B (C × D)
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  revert hcyc hsep
  rw [subalgebraBCD_def]
  intro hcyc hsep
  rw [relativeModularOperator_mapVonNeumannAlgebra,
    relativeModularOperator_rightFactorVonNeumannAlgebra_eq,
    partialTraceRight_vecMulVec_prodAssoc_symm Ψ]
  have hσ : (Matrix.vecMulVec (U.symm Φ).ofLp (star (U.symm Φ).ofLp)).partialTraceLeft =
      marginalBC (pureStateMatrix Φ) := by
    ext bcd₁ bcd₂
    simp only [Matrix.partialTraceLeft_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      marginalBC_apply, pureStateMatrix_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [U, e, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft']
  rw [hσ, ← toEuclideanCLM_eq_toContinuousLinearMap,
    conjStarAlgEquiv_piLpCongrLeft_toEuclideanCLM,
    toEuclideanCLM_eq_toContinuousLinearMap, ← kronAssocLeft_def]

/-- Explicit relative modular operator for $\mathcal{A}_2$ (`subalgebraCD A B C D`):
$\Delta_{\Psi|\Phi;\mathcal{A}_2} = \rho_{AB}^{-1} \otimes \sigma_{CD}$. -/
theorem relativeModularOperator_subalgebraCD_eq [Nonempty A] [Nonempty B]
    (Ψ Φ : EuclideanSpace ℂ ((A × B) × (C × D)))
    (hcyc : (subalgebraCD A B C D).IsCyclicVector Ψ)
    (hsep : (subalgebraCD A B C D).IsSeparatingVector Ψ) :
    relativeModularOperator (subalgebraCD A B C D) Ψ Φ hcyc hsep =
      (((marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ
        (pureStateMatrix Φ).partialTraceLeft).toEuclideanLin).toContinuousLinearMap := by
  revert hcyc hsep
  rw [subalgebraCD_def]
  intro hcyc hsep
  rw [marginalAB_def, pureStateMatrix_def, pureStateMatrix_def]
  exact relativeModularOperator_rightFactorVonNeumannAlgebra_eq Ψ Φ hcyc hsep

/-- Conditional partial-trace recovery: whenever `Ψ` is simultaneously cyclic and separating for
both $\mathcal{A}_1$ (`subalgebraBCD`) and $\mathcal{A}_2$ (`subalgebraCD`), combining subalgebra
monotonicity of `relativeModularOperator` with `partialTraceFourth` yields
$\rho_A^{-1} \otimes \sigma_{BC} \le \rho_{AB}^{-1} \otimes \sigma_C$. -/
theorem partialTraceFourth_le_of_isCyclic_isSeparating_both [Nonempty A] [Nonempty B]
    (Ψ Φ : EuclideanSpace ℂ ((A × B) × (C × D)))
    (hcyc₁ : (subalgebraBCD A B C D).IsCyclicVector Ψ)
    (hsep₁ : (subalgebraBCD A B C D).IsSeparatingVector Ψ)
    (hcyc₂ : (subalgebraCD A B C D).IsCyclicVector Ψ)
    (hsep₂ : (subalgebraCD A B C D).IsSeparatingVector Ψ) :
    kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
        (marginalBC (partialTraceFourth (pureStateMatrix Φ))) ≤
      (marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ
        marginalC (partialTraceFourth (pureStateMatrix Φ)) := by
  have hople := relativeModularOperator_le_of_le
    (subalgebraCD_le_subalgebraBCD (A := A) (B := B) (C := C) (D := D)) hcyc₁ hsep₁ hcyc₂ hsep₂
    (Φ := Φ)
  rw [relativeModularOperator_subalgebraBCD_eq, relativeModularOperator_subalgebraCD_eq,
    ContinuousLinearMap.le_def] at hople
  have hlinpos :
      (((marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ (pureStateMatrix Φ).partialTraceLeft -
        kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
          (marginalBC (pureStateMatrix Φ))).toEuclideanLin).IsPositive := by
    rw [map_sub]; exact hople
  have hmatle :
      kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹ (marginalBC (pureStateMatrix Φ)) ≤
        (marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ (pureStateMatrix Φ).partialTraceLeft :=
    Matrix.le_iff.mpr (Matrix.isPositive_toEuclideanLin_iff.mp hlinpos)
  have hpt := partialTraceFourth_mono hmatle
  have hlhs :
      partialTraceFourth
        (kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹ (marginalBC (pureStateMatrix Φ))) =
      kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
        (marginalBC (partialTraceFourth (pureStateMatrix Φ))) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp only [partialTraceFourth_apply, kronAssocLeft_apply, marginalBC_apply,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hrhs :
      partialTraceFourth
        ((marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ (pureStateMatrix Φ).partialTraceLeft) =
      (marginalAB (pureStateMatrix Ψ))⁻¹ ⊗ₖ
        marginalC (partialTraceFourth (pureStateMatrix Φ)) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp only [partialTraceFourth_apply, Matrix.kroneckerMap_apply, Matrix.partialTraceLeft_apply,
      marginalC_apply, Fintype.sum_prod_type, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rwa [hlhs, hrhs] at hpt

end FourPartyModular

private lemma isCyclic_and_isSeparating_rightFactor_of_mul_eq_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Ψ : EuclideanSpace ℂ (m × n)} {W_inv : Matrix n m ℂ}
    (hL : W_inv * foldBipartite Ψ = 1) (hR : foldBipartite Ψ * W_inv = 1) :
    (rightFactorVonNeumannAlgebra m n).IsCyclicVector Ψ ∧
      (rightFactorVonNeumannAlgebra m n).IsSeparatingVector Ψ := by
  refine ⟨isCyclicVector_iff_forall_exists_mem_apply_eq.mpr fun v ↦ ?_,
    VonNeumannAlgebra.isSeparatingVector_iff.mpr fun T hT hT0 ↦ ?_⟩
  · let M : Matrix n n ℂ := (W_inv * foldBipartite v)ᵀ
    refine ⟨(((1 : Matrix m m ℂ) ⊗ₖ M).toEuclideanLin).toContinuousLinearMap,
      (mem_rightFactorVonNeumannAlgebra_iff).mpr ⟨M, rfl⟩, ?_⟩
    rw [← toEuclideanCLM_eq_toContinuousLinearMap]
    ext ⟨i, j⟩
    have hf := congr_fun₂ (foldBipartite_one_kronecker_toEuclideanCLM (m := m) M Ψ) i j
    have hmul : foldBipartite Ψ * Mᵀ = foldBipartite v := by
      simp only [M, Matrix.transpose_transpose]
      rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
    rwa [hmul] at hf
  · rw [mem_rightFactorVonNeumannAlgebra_iff] at hT; rcases hT with ⟨M, rfl⟩
    rw [← toEuclideanCLM_eq_toContinuousLinearMap] at hT0 ⊢
    have hf : foldBipartite Ψ * Mᵀ = 0 := by
      rw [← foldBipartite_one_kronecker_toEuclideanCLM, hT0]; ext i j; rfl
    have hMt : Mᵀ = 0 := by
      calc Mᵀ = 1 * Mᵀ := (Matrix.one_mul Mᵀ).symm
        _ = (W_inv * foldBipartite Ψ) * Mᵀ := by rw [hL]
        _ = W_inv * (foldBipartite Ψ * Mᵀ) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hf, Matrix.mul_zero]
    have hM0 : M = 0 := by simpa using congrArg Matrix.transpose hMt
    simp [hM0]

private def witnessPsi : EuclideanSpace ℂ ((Fin 2 × Fin 1) × (Fin 1 × Fin 2)) :=
  WithLp.toLp 2 (fun p ↦
    if p.1.1 = p.2.2 then (if p.1.1 = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)) else 0)

private def witnessPhi : EuclideanSpace ℂ ((Fin 2 × Fin 1) × (Fin 1 × Fin 2)) :=
  WithLp.toLp 2 (fun p ↦
    if p.1.1 = p.2.2 then (if p.1.1 = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ)) else 0)

private def witnessCoeff (i₀ : Fin 2) : ℂ :=
  if i₀ = 0 then (5 / 3 : ℂ) else (5 / 4 : ℂ)

private lemma witness_single_apply (i₀ j₀ : Fin 2) :
    Matrix.toEuclideanCLM (n := (Fin 2 × Fin 1) × (Fin 1 × Fin 2)) (𝕜 := ℂ)
      ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ
        (witnessCoeff i₀ • Matrix.single (0, j₀) (0, i₀) (1 : ℂ))) witnessPsi =
      PiLp.single 2 ((i₀, 0), (0, j₀)) (1 : ℂ) := by
  ext ⟨⟨i, u⟩, ⟨v, j⟩⟩; fin_cases u; fin_cases v
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul, witnessCoeff, witnessPsi, PiLp.single_apply, Prod.mk.injEq]
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;> norm_num

private lemma witness_star_single_apply (i₀ j₀ : Fin 2) :
    (star (Matrix.toEuclideanCLM (n := (Fin 2 × Fin 1) × (Fin 1 × Fin 2)) (𝕜 := ℂ)
      ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ
        (witnessCoeff i₀ • Matrix.single (0, j₀) (0, i₀) (1 : ℂ))))) witnessPhi =
      (witnessCoeff i₀ * (if j₀ = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ))) •
        PiLp.single 2 ((j₀, 0), (0, i₀)) (1 : ℂ) := by
  have hstar : star (Matrix.toEuclideanCLM (n := (Fin 2 × Fin 1) × (Fin 1 × Fin 2)) (𝕜 := ℂ)
      ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ
        (witnessCoeff i₀ • Matrix.single (0, j₀) (0, i₀) (1 : ℂ)))) =
      Matrix.toEuclideanCLM (n := (Fin 2 × Fin 1) × (Fin 1 × Fin 2)) (𝕜 := ℂ)
        ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ
          (witnessCoeff i₀ • Matrix.single (0, j₀) (0, i₀) (1 : ℂ))ᴴ) := by
    simp only [← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hstar]
  ext ⟨⟨i, u⟩, ⟨v, j⟩⟩; fin_cases u; fin_cases v
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_smul,
    Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    witnessCoeff, witnessPhi, PiLp.smul_apply, PiLp.single_apply, Prod.mk.injEq]
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;> norm_num

/-- **Concrete factor-order witness**: on
$A = \mathrm{Fin}\, 2$, $B = \mathrm{Fin}\, 1$, $C = \mathrm{Fin}\, 1$, $D = \mathrm{Fin}\, 2$,
there exist unit vectors `Ψ, Φ` purifying strictly positive definite density matrices
$\rho_{AB} \in \mathcal{S}(\mathcal{H}_A \otimes \mathcal{H}_B)_{++}$ and
$\sigma_{BC} \in \mathcal{S}(\mathcal{H}_B \otimes \mathcal{H}_C)_{++}$ (with
$\sigma_{BCD} \in \mathcal{S}(\mathcal{H}_{BCD})_{++}$) such that `Ψ` is cyclic and separating for
both $\mathcal{A}_1$ (`subalgebraBCD`) and $\mathcal{A}_2$ (`subalgebraCD`),
`relativeModularOperator` ($S^\dagger S$) equals $\rho_A^{-1} \otimes \sigma_{BCD}$, whereas the
reversed composition $S S^\dagger$ does **not** equal $\rho_A^{-1} \otimes \sigma_{BCD}$. -/
theorem antilinearSelfCompAdjoint_ne_inv_kronecker_witness :
    ∃ (Ψ Φ : EuclideanSpace ℂ ((Fin 2 × Fin 1) × (Fin 1 × Fin 2)))
      (hcyc₁ : (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsCyclicVector Ψ)
      (hsep₁ : (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsSeparatingVector Ψ),
      ‖Ψ‖ = 1 ∧ ‖Φ‖ = 1 ∧
      IsStrictDensityMatrix (marginalAB (pureStateMatrix Ψ)) ∧
      IsStrictDensityMatrix (marginalBC (partialTraceFourth (pureStateMatrix Φ))) ∧
      IsStrictDensityMatrix (marginalBC (pureStateMatrix Φ)) ∧
      (subalgebraCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsCyclicVector Ψ ∧
      (subalgebraCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsSeparatingVector Ψ ∧
      relativeModularOperator (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)) Ψ Φ hcyc₁ hsep₁ =
        ((kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
          (marginalBC (pureStateMatrix Φ))).toEuclideanLin).toContinuousLinearMap ∧
      LinearMap.toContinuousLinearMap
        ((relativeTomitaS (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)) Ψ Φ hcyc₁ hsep₁).comp
          (antilinearAdjoint
            (relativeTomitaS (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)) Ψ Φ hcyc₁ hsep₁))) ≠
        ((kronAssocLeft (marginalA (pureStateMatrix Ψ))⁻¹
          (marginalBC (pureStateMatrix Φ))).toEuclideanLin).toContinuousLinearMap := by
  let W_inv : Matrix (Fin 1 × Fin 2) (Fin 2 × Fin 1) ℂ :=
    Matrix.of fun q p ↦
      if q.2 = p.1 then (if q.2 = 0 then (5 / 3 : ℂ) else (5 / 4 : ℂ)) else 0
  have hL : W_inv * foldBipartite witnessPsi = 1 := by
    ext ⟨u₁, j₁⟩ ⟨u₂, j₂⟩; fin_cases u₁; fin_cases u₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      W_inv, Matrix.of_apply, foldBipartite_apply, witnessPsi, Matrix.one_apply, Prod.mk.injEq,
      true_and]
    fin_cases j₁ <;> fin_cases j₂ <;> norm_num
  have hR : foldBipartite witnessPsi * W_inv = 1 := by
    ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩; fin_cases u₁; fin_cases u₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      W_inv, Matrix.of_apply, foldBipartite_apply, witnessPsi, Matrix.one_apply, Prod.mk.injEq,
      and_true]
    fin_cases i₁ <;> fin_cases i₂ <;> norm_num
  obtain ⟨hcyc₂, hsep₂⟩ := isCyclic_and_isSeparating_rightFactor_of_mul_eq_one hL hR
  rw [← subalgebraCD_def] at hcyc₂ hsep₂
  have hAlgEq := subalgebraCD_eq_subalgebraBCD_of_subsingleton
    (A := Fin 2) (B := Fin 1) (C := Fin 1) (D := Fin 2)
  have hcyc₁ : (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsCyclicVector witnessPsi :=
    hAlgEq ▸ hcyc₂
  have hsep₁ : (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)).IsSeparatingVector witnessPsi :=
    hAlgEq ▸ hsep₂
  have hnormΨ : ‖witnessPsi‖ = 1 := by
    have hsq : ‖witnessPsi‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, witnessPsi]; norm_num
    nlinarith [norm_nonneg witnessPsi]
  have hnormΦ : ‖witnessPhi‖ = 1 := by
    have hsq : ‖witnessPhi‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, witnessPhi]; norm_num
    nlinarith [norm_nonneg witnessPhi]
  have htrΨ : (pureStateMatrix witnessPsi).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureStateMatrix_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, witnessPsi]; norm_num
  have hstrict_ρAB : IsStrictDensityMatrix (marginalAB (pureStateMatrix witnessPsi)) := by
    rw [isStrictDensityMatrix_iff]
    refine ⟨posDef_marginalAB_pureStateMatrix_of_isCyclic_subalgebraCD hcyc₂, ?_⟩
    rw [marginalAB_def, Matrix.trace_partialTraceRight, htrΨ]
  have hpos_σBCD : (marginalBC (pureStateMatrix witnessPhi)).PosDef := by
    have hdiag : marginalBC (pureStateMatrix witnessPhi) =
        Matrix.diagonal (fun q : Fin 1 × (Fin 1 × Fin 2) ↦
          if q.2.2 = 0 then (144 / 169 : ℂ) else (25 / 169 : ℂ)) := by
      ext ⟨b₁, ⟨c₁, d₁⟩⟩ ⟨b₂, ⟨c₂, d₂⟩⟩
      fin_cases b₁; fin_cases b₂; fin_cases c₁; fin_cases c₂
      simp only [marginalBC_apply, pureStateMatrix_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Prod.mk.injEq, true_and, witnessPhi]
      fin_cases d₁ <;> fin_cases d₂ <;> norm_num
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun ⟨_, ⟨_, d⟩⟩ ↦ ?_
    fin_cases d <;> norm_num
  have htr_σBCD : (marginalBC (pureStateMatrix witnessPhi)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, marginalBC_apply, pureStateMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, witnessPhi]; norm_num
  have hstrict_σBCD : IsStrictDensityMatrix (marginalBC (pureStateMatrix witnessPhi)) :=
    isStrictDensityMatrix_iff.mpr ⟨hpos_σBCD, htr_σBCD⟩
  have hstrict_σBC :
      IsStrictDensityMatrix (marginalBC (partialTraceFourth (pureStateMatrix witnessPhi))) := by
    have hdiag : marginalBC (partialTraceFourth (pureStateMatrix witnessPhi)) = 1 := by
      ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
      fin_cases b₁; fin_cases b₂; fin_cases c₁; fin_cases c₂
      simp only [marginalBC_apply, partialTraceFourth_apply, pureStateMatrix_apply,
        Fin.sum_univ_two, Matrix.one_apply, witnessPhi]; norm_num
    rw [hdiag, isStrictDensityMatrix_iff]
    exact ⟨Matrix.PosDef.one, by simp [Matrix.trace]⟩
  have hΔeq := relativeModularOperator_subalgebraBCD_eq witnessPsi witnessPhi hcyc₁ hsep₁
  refine ⟨witnessPsi, witnessPhi, hcyc₁, hsep₁, hnormΨ, hnormΦ, hstrict_ρAB, hstrict_σBC,
    hstrict_σBCD, hcyc₂, hsep₂, hΔeq, ?_⟩
  rw [← hΔeq]; intro hrev
  let S := relativeTomitaS (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2))
    witnessPsi witnessPhi hcyc₁ hsep₁
  let e₀₁ : EuclideanSpace ℂ ((Fin 2 × Fin 1) × (Fin 1 × Fin 2)) :=
    PiLp.single 2 ((0, 0), (0, 1)) (1 : ℂ)
  let e₁₀ : EuclideanSpace ℂ ((Fin 2 × Fin 1) × (Fin 1 × Fin 2)) :=
    PiLp.single 2 ((1, 0), (0, 0)) (1 : ℂ)
  have hnorm_sq_eq : ‖antilinearAdjoint S e₀₁‖ ^ 2 = ‖S e₀₁‖ ^ 2 := by
    have hlhs :
        RCLike.re ⟪e₀₁, LinearMap.toContinuousLinearMap (S.comp (antilinearAdjoint S)) e₀₁⟫_ℂ =
          ‖antilinearAdjoint S e₀₁‖ ^ 2 := by
      change RCLike.re ⟪e₀₁, S (antilinearAdjoint S e₀₁)⟫_ℂ = ‖antilinearAdjoint S e₀₁‖ ^ 2
      rw [← inner_antilinearAdjoint_right S e₀₁ (antilinearAdjoint S e₀₁),
        inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hrhs : RCLike.re ⟪e₀₁, relativeModularOperator
        (subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2)) witnessPsi witnessPhi hcyc₁ hsep₁ e₀₁⟫_ℂ =
        ‖S e₀₁‖ ^ 2 := by
      rw [inner_relativeModularOperator_right, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [← hlhs, ← hrhs, hrev]
  have hS_single : ∀ i₀ j₀ : Fin 2,
      S (PiLp.single 2 ((i₀, 0), (0, j₀)) (1 : ℂ)) =
        (witnessCoeff i₀ * (if j₀ = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ))) •
          PiLp.single 2 ((j₀, 0), (0, i₀)) (1 : ℂ) := by
    intro i₀ j₀
    let M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
      witnessCoeff i₀ • Matrix.single (0, j₀) (0, i₀) 1
    let a := Matrix.toEuclideanCLM (n := (Fin 2 × Fin 1) × (Fin 1 × Fin 2)) (𝕜 := ℂ)
      ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ M)
    have ha_mem : a ∈ subalgebraBCD (Fin 2) (Fin 1) (Fin 1) (Fin 2) := by
      rw [← hAlgEq, mem_subalgebraCD_iff]
      exact ⟨M, (toEuclideanCLM_eq_toContinuousLinearMap _).symm⟩
    rw [← witness_single_apply i₀ j₀]
    change relativeTomitaS _ witnessPsi witnessPhi hcyc₁ hsep₁ (a witnessPsi) = _
    rw [relativeTomitaS_apply_mem hcyc₁ hsep₁ ha_mem]
    exact witness_star_single_apply i₀ j₀
  have hS_e01 : S e₀₁ = (25 / 39 : ℂ) • e₁₀ := by
    rw [show e₀₁ = PiLp.single 2 ((0, 0), (0, 1)) (1 : ℂ) from rfl, hS_single 0 1]
    congr 1; simp only [witnessCoeff]; norm_num
  have hS_e10 : S e₁₀ = (15 / 13 : ℂ) • e₀₁ := by
    rw [show e₁₀ = PiLp.single 2 ((1, 0), (0, 0)) (1 : ℂ) from rfl, hS_single 1 0]
    congr 1; simp only [witnessCoeff]; norm_num
  have hnorm_e01 : ‖e₀₁‖ = 1 := by simp [e₀₁]
  have hnorm_e10 : ‖e₁₀‖ = 1 := by simp [e₁₀]
  have hnorm_Se01 : ‖S e₀₁‖ = 25 / 39 := by
    rw [hS_e01, norm_smul, hnorm_e10]; norm_num
  have hpair : ⟪e₁₀, antilinearAdjoint S e₀₁⟫_ℂ = (15 / 13 : ℂ) := by
    rw [inner_antilinearAdjoint_right, hS_e10, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnorm_e01]; norm_num
  have hcs := norm_inner_le_norm (𝕜 := ℂ) e₁₀ (antilinearAdjoint S e₀₁)
  rw [hpair, hnorm_e10, one_mul] at hcs
  have h15 : (15 / 13 : ℝ) ≤ ‖antilinearAdjoint S e₀₁‖ := by
    have hn : ‖(15 / 13 : ℂ)‖ = (15 / 13 : ℝ) := by norm_num
    linarith
  rw [hnorm_Se01] at hnorm_sq_eq
  nlinarith

end ModularOperatorFormula

end Papers.arxiv_2211_13372
