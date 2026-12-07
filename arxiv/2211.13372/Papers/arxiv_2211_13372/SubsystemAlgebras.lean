module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v3), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.Basic
public import Papers.arxiv_2211_13372.RelativeModular
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Data.Matrix.Basis

/-!
# Subsystem von Neumann Algebras and Finite-Dimensional Dimension Obstructions

This module formalizes the concrete bipartite and four-party subsystem von Neumann algebras
$\mathcal{A}_1$ and $\mathcal{A}_2$, their unitary transport properties, and the finite-dimensional
dimension constraints and $\dim \mathcal{H}_B \ge 2$ no-go theorem in Section 3 (`\label{sec:qft}`,
lines 307–314 and 327) of Lin, Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023),
`arXiv:2211.13372v3`):

1. **Bipartite right-factor von Neumann algebras and unitary transport**:
   For finite index types `m` and `n`, we construct `rightFactorVonNeumannAlgebra m n`, representing
   $\{I_m \otimes M_n : M_n \in M_n(\mathbb{C})\}$ on `EuclideanSpace ℂ (m × n)` via double
   commutant closure, together with unitary conjugation `conjStarAlgEquiv`, `mapVonNeumannAlgebra`,
   and equivariance of cyclic vectors, separating vectors, `relativeTomitaS`, and
   `relativeModularOperator`.
2. **Four-party subsystem algebras $\mathcal{A}_1$ and $\mathcal{A}_2$**:
   We define `subalgebraBCD A B C D` ($\mathcal{A}_1 = \{I_A \otimes M_{BCD}\}$) and
   `subalgebraCD A B C D` ($\mathcal{A}_2 = \{I_{AB} \otimes M_{CD}\}$), proving the subalgebra
   inclusion `subalgebraCD_le_subalgebraBCD` ($\mathcal{A}_2 \le \mathcal{A}_1$) and equality when
   `Subsingleton B`.
3. **Dimension obstructions and finite-dimensional no-go theorem**:
   Existence of a cyclic and separating vector for $\mathcal{A}_1$ forces
   `|A| = |B| * |C| * |D|`, and for $\mathcal{A}_2$ forces `|A| * |B| = |C| * |D|`. Both hold
   simultaneously only when `|B| = 1`, ruling out any common cyclic and separating four-party
   vector whenever `2 ≤ Fintype.card B`.

## Main declarations

- `Papers.arxiv_2211_13372.rightFactorVonNeumannAlgebra`,
  `Papers.arxiv_2211_13372.mem_rightFactorVonNeumannAlgebra_iff`
- `Papers.arxiv_2211_13372.conjStarAlgEquiv`, `Papers.arxiv_2211_13372.mapVonNeumannAlgebra`,
  `Papers.arxiv_2211_13372.relativeModularOperator_mapVonNeumannAlgebra`
- `Papers.arxiv_2211_13372.subalgebraBCD`, `Papers.arxiv_2211_13372.subalgebraCD`,
  `Papers.arxiv_2211_13372.subalgebraCD_le_subalgebraBCD`,
  `Papers.arxiv_2211_13372.subalgebraCD_eq_subalgebraBCD_of_subsingleton`
- `Papers.arxiv_2211_13372.card_eq_of_isCyclic_isSeparating_rightFactor`,
  `Papers.arxiv_2211_13372.card_eq_of_isCyclic_isSeparating_subalgebraBCD`,
  `Papers.arxiv_2211_13372.card_eq_of_isCyclic_isSeparating_subalgebraCD`,
  `Papers.arxiv_2211_13372.card_B_eq_one_of_isCyclic_isSeparating_both`,
  `Papers.arxiv_2211_13372.not_exists_isCyclic_isSeparating_both_of_two_le_card_B`

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`,
  lines 307–314, 327):
  - Subsystem algebras $\mathcal{A}_1, \mathcal{A}_2$ (lines 308–314):
    `rightFactorVonNeumannAlgebra`, `subalgebraBCD`, `subalgebraCD`,
    `subalgebraCD_le_subalgebraBCD`, `subalgebraCD_eq_subalgebraBCD_of_subsingleton`.
  - Dimension obstructions and $\dim \mathcal{H}_B = 1$ condition (line 327):
    `card_eq_of_isCyclic_isSeparating_rightFactor`,
    `card_eq_of_isCyclic_isSeparating_subalgebraBCD`,
    `card_eq_of_isCyclic_isSeparating_subalgebraCD`,
    `card_B_eq_one_of_isCyclic_isSeparating_both`,
    `not_exists_isCyclic_isSeparating_both_of_two_le_card_B`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

/-! ### Bipartite Right-Factor and Four-Party Subsystem von Neumann Algebras -/

section SubsystemAlgebras

private lemma image_centralizer_mulEquiv {α β : Type*} [Mul α] [Mul β] (e : α ≃* β)
    (s : Set α) : Set.centralizer (e '' s) = e '' Set.centralizer s := by
  ext y
  refine ⟨fun hy ↦ ⟨e.symm y, fun x hx ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
  · apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hy (e x) ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [← map_mul, ← map_mul, hx z hz]

/-- Identification of `Matrix.toEuclideanCLM A` with the continuous linear map attached to
`A.toEuclideanLin` on `EuclideanSpace ℂ ι`. -/
theorem toEuclideanCLM_eq_toContinuousLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A = A.toEuclideanLin.toContinuousLinearMap := by
  ext x i
  exact Matrix.toEuclideanCLM_apply A x ▸ rfl

private def oneKroneckerStarAlgHom (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun M := (1 : Matrix m m ℂ) ⊗ₖ M
  map_one' := Matrix.one_kronecker_one
  map_mul' M₁ M₂ := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' M₁ M₂ := Matrix.kronecker_add _ M₁ M₂
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private def rightFactorStarAlgHom (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)) :=
  (Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ)).toStarAlgHom.comp (oneKroneckerStarAlgHom m n)

private lemma rightFactorStarAlgHom_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    rightFactorStarAlgHom m n M =
      (((1 : Matrix m m ℂ) ⊗ₖ M).toEuclideanLin).toContinuousLinearMap :=
  toEuclideanCLM_eq_toContinuousLinearMap ((1 : Matrix m m ℂ) ⊗ₖ M)

private lemma centralizer_range_oneKronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n] :
    Set.centralizer (Set.range fun M : Matrix n n ℂ ↦ (1 : Matrix m m ℂ) ⊗ₖ M) =
      Set.range fun X : Matrix m m ℂ ↦ X ⊗ₖ (1 : Matrix n n ℂ) := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine Set.Subset.antisymm (fun A hA ↦ ?_) ?_
  · refine ⟨Matrix.of fun i₁ i₂ ↦ A (i₁, j₀) (i₂, j₀), ?_⟩
    ext ⟨i₁, j₁⟩ ⟨i₂, k₂⟩
    have hcomm := fun a b : n ↦
      hA ((1 : Matrix m m ℂ) ⊗ₖ Matrix.single a b (1 : ℂ)) ⟨Matrix.single a b 1, rfl⟩
    by_cases hjk : j₁ = k₂
    · subst hjk
      have hc := congr_fun₂ (hcomm j₀ j₁) (i₁, j₀) (i₂, j₁)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single] at hc
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using hc.symm
    · have hc := congr_fun₂ (hcomm j₁ j₁) (i₁, j₁) (i₂, k₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single] at hc
      have hzero : A (i₁, j₁) (i₂, k₂) = 0 := by simpa [hjk, Ne.symm hjk] using hc
      simp [Matrix.kroneckerMap_apply, hjk, hzero]
  · rintro _ ⟨X, rfl⟩ _ ⟨M, rfl⟩
    calc ((1 : Matrix m m ℂ) ⊗ₖ M) * (X ⊗ₖ (1 : Matrix n n ℂ))
      _ = ((1 : Matrix m m ℂ) * X) ⊗ₖ (M * (1 : Matrix n n ℂ)) :=
        (Matrix.mul_kronecker_mul _ _ _ _).symm
      _ = (X * (1 : Matrix m m ℂ)) ⊗ₖ ((1 : Matrix n n ℂ) * M) := by
        rw [one_mul, mul_one, mul_one, one_mul]
      _ = (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ M) :=
        Matrix.mul_kronecker_mul _ _ _ _

private lemma centralizer_range_kroneckerOne {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] :
    Set.centralizer (Set.range fun X : Matrix m m ℂ ↦ X ⊗ₖ (1 : Matrix n n ℂ)) =
      Set.range fun M : Matrix n n ℂ ↦ (1 : Matrix m m ℂ) ⊗ₖ M := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  refine Set.Subset.antisymm (fun A hA ↦ ?_) ?_
  · refine ⟨Matrix.of fun j₁ j₂ ↦ A (i₀, j₁) (i₀, j₂), ?_⟩
    ext ⟨i₁, j₁⟩ ⟨k₁, j₂⟩
    have hcomm := fun a b : m ↦
      hA (Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) ⟨Matrix.single a b 1, rfl⟩
    by_cases hik : i₁ = k₁
    · subst hik
      have hc := congr_fun₂ (hcomm i₀ i₁) (i₀, j₁) (i₁, j₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single] at hc
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using hc.symm
    · have hc := congr_fun₂ (hcomm i₁ i₁) (i₁, j₁) (k₁, j₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single] at hc
      have hzero : A (i₁, j₁) (k₁, j₂) = 0 := by simpa [hik, Ne.symm hik] using hc
      simp [Matrix.kroneckerMap_apply, hik, hzero]
  · rintro _ ⟨M, rfl⟩ _ ⟨X, rfl⟩
    calc (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ M)
      _ = (X * (1 : Matrix m m ℂ)) ⊗ₖ ((1 : Matrix n n ℂ) * M) :=
        (Matrix.mul_kronecker_mul _ _ _ _).symm
      _ = ((1 : Matrix m m ℂ) * X) ⊗ₖ (M * (1 : Matrix n n ℂ)) := by
        rw [one_mul, mul_one, mul_one, one_mul]
      _ = ((1 : Matrix m m ℂ) ⊗ₖ M) * (X ⊗ₖ (1 : Matrix n n ℂ)) :=
        Matrix.mul_kronecker_mul _ _ _ _

private lemma centralizer_centralizer_range_rightFactorStarAlgHom
    (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Set.centralizer (Set.centralizer (Set.range (rightFactorStarAlgHom m n))) =
      Set.range (rightFactorStarAlgHom m n) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have : IsEmpty (m × n) := inferInstance
    ext T
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  rcases isEmpty_or_nonempty n with hn | hn
  · have : IsEmpty (m × n) := inferInstance
    ext T
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e := (Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ)).toMulEquiv
  have hrange : Set.range (rightFactorStarAlgHom m n) =
      e '' Set.range (fun M : Matrix n n ℂ ↦ (1 : Matrix m m ℂ) ⊗ₖ M) := by
    ext T; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl
  rw [hrange, image_centralizer_mulEquiv, image_centralizer_mulEquiv,
    centralizer_range_oneKronecker, centralizer_range_kroneckerOne]

/-- The concrete von Neumann algebra $\{I_m \otimes M : M \in M_n(\mathbb{C})\}$ acting on the
bipartite Hilbert space `EuclideanSpace ℂ (m × n)`. -/
def rightFactorVonNeumannAlgebra (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : VonNeumannAlgebra (EuclideanSpace ℂ (m × n)) where
  toStarSubalgebra := (rightFactorStarAlgHom m n).range
  centralizer_centralizer' := centralizer_centralizer_range_rightFactorStarAlgHom m n

/-- Membership characterization for `rightFactorVonNeumannAlgebra m n`. -/
@[simp, grind =]
theorem mem_rightFactorVonNeumannAlgebra_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {T : EuclideanSpace ℂ (m × n) →L[ℂ] EuclideanSpace ℂ (m × n)} :
    T ∈ rightFactorVonNeumannAlgebra m n ↔
      ∃ M : Matrix n n ℂ,
        (((1 : Matrix m m ℂ) ⊗ₖ M).toEuclideanLin).toContinuousLinearMap = T := by
  change T ∈ Set.range (rightFactorStarAlgHom m n) ↔ _
  simp only [Set.mem_range, rightFactorStarAlgHom_apply]

section UnitaryTransport

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary `⋆`-algebra equivalence `(H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)` induced by conjugation
with a linear isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def conjStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun S := U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
    U.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv T := by ext x; simp
  right_inv S := by ext x; simp
  map_mul' T₁ T₂ := by ext x; simp
  map_add' T₁ T₂ := by ext x; simp
  map_smul' c T := by ext x; simp
  map_star' T := by
    let uL : H₁ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
    let uR : H₂ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hUadj : uL.adjoint = uR := by
      symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
      simpa [uL, uR] using (U.inner_map_map (U.symm x) y).symm
    have hUsymmadj : uR.adjoint = uL := by rw [← hUadj, ContinuousLinearMap.adjoint_adjoint]
    change uL ∘L star T ∘L uR = star (uL ∘L T ∘L uR)
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      hUadj, hUsymmadj, ContinuousLinearMap.comp_assoc]

@[simp]
theorem conjStarAlgEquiv_apply_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (y : H₂) :
    conjStarAlgEquiv U T y = U (T (U.symm y)) := by rfl

@[simp]
theorem conjStarAlgEquiv_symm_apply_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : H₂ →L[ℂ] H₂) (x : H₁) :
    (conjStarAlgEquiv U).symm S x = U.symm (S (U x)) := by rfl

/-- Pushforward of a concrete von Neumann algebra `M : VonNeumannAlgebra H₁` along a linear
isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def mapVonNeumannAlgebra (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    VonNeumannAlgebra H₂ where
  toStarSubalgebra := M.toStarSubalgebra.map (conjStarAlgEquiv U).toStarAlgHom
  centralizer_centralizer' := by
    change Set.centralizer
      (Set.centralizer ((conjStarAlgEquiv U).toMulEquiv '' (M : Set (H₁ →L[ℂ] H₁)))) =
      (conjStarAlgEquiv U).toMulEquiv '' (M : Set (H₁ →L[ℂ] H₁))
    rw [image_centralizer_mulEquiv, image_centralizer_mulEquiv, M.centralizer_centralizer]

/-- Membership characterization for `mapVonNeumannAlgebra U M`. -/
@[simp, grind =]
theorem mem_mapVonNeumannAlgebra_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) {M : VonNeumannAlgebra H₁}
    {S : H₂ →L[ℂ] H₂} : S ∈ mapVonNeumannAlgebra U M ↔ (conjStarAlgEquiv U).symm S ∈ M := by
  change S ∈ (conjStarAlgEquiv U) '' (M : Set (H₁ →L[ℂ] H₁)) ↔ _
  refine ⟨fun ⟨T, hT, hTS⟩ ↦ by simpa [← hTS] using hT,
    fun hS ↦ ⟨(conjStarAlgEquiv U).symm S, hS, (conjStarAlgEquiv U).apply_symm_apply S⟩⟩

/-- Separating-vector invariance under unitary pushforward `mapVonNeumannAlgebra U M`. -/
theorem isSeparatingVector_mapVonNeumannAlgebra_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {M : VonNeumannAlgebra H₁} {Ψ : H₂} :
    (mapVonNeumannAlgebra U M).IsSeparatingVector Ψ ↔ M.IsSeparatingVector (U.symm Ψ) := by
  simp only [VonNeumannAlgebra.isSeparatingVector_iff, mem_mapVonNeumannAlgebra_iff]
  refine ⟨fun h T hT hT0 ↦ ?_, fun h S hS hS0 ↦ ?_⟩
  · have hTU : (conjStarAlgEquiv U).symm (conjStarAlgEquiv U T) ∈ M := by
      rwa [(conjStarAlgEquiv U).symm_apply_apply]
    have h0 : conjStarAlgEquiv U T Ψ = 0 := by rw [conjStarAlgEquiv_apply_apply, hT0, map_zero]
    exact (conjStarAlgEquiv U).injective ((h hTU h0).trans (map_zero _).symm)
  · have h0 : (conjStarAlgEquiv U).symm S (U.symm Ψ) = 0 := by
      rw [conjStarAlgEquiv_symm_apply_apply, U.apply_symm_apply, hS0, map_zero]
    exact (conjStarAlgEquiv U).symm.injective ((h hS h0).trans (map_zero _).symm)

/-- Cyclic-vector invariance under unitary pushforward `mapVonNeumannAlgebra U M` on
finite-dimensional complex Hilbert spaces. -/
theorem isCyclicVector_mapVonNeumannAlgebra_iff [FiniteDimensional ℂ H₁]
    [FiniteDimensional ℂ H₂] (U : H₁ ≃ₗᵢ[ℂ] H₂) {M : VonNeumannAlgebra H₁} {Ψ : H₂} :
    (mapVonNeumannAlgebra U M).IsCyclicVector Ψ ↔ M.IsCyclicVector (U.symm Ψ) := by
  simp only [isCyclicVector_iff_forall_exists_mem_apply_eq, mem_mapVonNeumannAlgebra_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨S, hS, hSΨ⟩ := h (U w)
    exact ⟨(conjStarAlgEquiv U).symm S, hS, by simp [hSΨ]⟩
  · obtain ⟨T, hT, hTΨ⟩ := h (U.symm v)
    exact ⟨conjStarAlgEquiv U T, by rwa [(conjStarAlgEquiv U).symm_apply_apply],
      by rw [conjStarAlgEquiv_apply_apply, hTΨ, U.apply_symm_apply]⟩

/-- Unitary equivariance of `relativeTomitaS` under `mapVonNeumannAlgebra U M` on
finite-dimensional complex Hilbert spaces. -/
theorem relativeTomitaS_mapVonNeumannAlgebra_apply [FiniteDimensional ℂ H₁]
    [FiniteDimensional ℂ H₂] (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) (Ψ Φ : H₂)
    (hcyc : (mapVonNeumannAlgebra U M).IsCyclicVector Ψ)
    (hsep : (mapVonNeumannAlgebra U M).IsSeparatingVector Ψ) (v : H₂) :
    relativeTomitaS (mapVonNeumannAlgebra U M) Ψ Φ hcyc hsep v =
      U (relativeTomitaS M (U.symm Ψ) (U.symm Φ)
        ((isCyclicVector_mapVonNeumannAlgebra_iff U).mp hcyc)
        ((isSeparatingVector_mapVonNeumannAlgebra_iff U).mp hsep) (U.symm v)) := by
  let hcyc' := (isCyclicVector_mapVonNeumannAlgebra_iff U).mp hcyc
  let hsep' := (isSeparatingVector_mapVonNeumannAlgebra_iff U).mp hsep
  let S_conj : H₂ →ₗ⋆[ℂ] H₂ :=
    U.toLinearEquiv.toLinearMap.comp
      ((relativeTomitaS M (U.symm Ψ) (U.symm Φ) hcyc' hsep').comp
        U.symm.toLinearEquiv.toLinearMap)
  have hEq : S_conj = relativeTomitaS (mapVonNeumannAlgebra U M) Ψ Φ hcyc hsep := by
    refine eq_relativeTomitaS_of_forall_mem hcyc hsep fun b hb ↦ ?_
    have ha : (conjStarAlgEquiv U).symm b ∈ M := (mem_mapVonNeumannAlgebra_iff U).mp hb
    have hb_eq : conjStarAlgEquiv U ((conjStarAlgEquiv U).symm b) = b :=
      (conjStarAlgEquiv U).apply_symm_apply b
    change U (relativeTomitaS M (U.symm Ψ) (U.symm Φ) hcyc' hsep' (U.symm (b Ψ))) = (star b) Φ
    have hbΨ : U.symm (b Ψ) = (conjStarAlgEquiv U).symm b (U.symm Ψ) := by simp
    rw [hbΨ, relativeTomitaS_apply_mem hcyc' hsep' ha]
    conv_rhs => rw [← hb_eq, ← map_star]
    rfl
  exact DFunLike.congr_fun hEq.symm v

/-- Unitary equivariance of `relativeModularOperator` under `mapVonNeumannAlgebra U M` on
finite-dimensional complex Hilbert spaces. -/
theorem relativeModularOperator_mapVonNeumannAlgebra [FiniteDimensional ℂ H₁]
    [FiniteDimensional ℂ H₂] (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) (Ψ Φ : H₂)
    (hcyc : (mapVonNeumannAlgebra U M).IsCyclicVector Ψ)
    (hsep : (mapVonNeumannAlgebra U M).IsSeparatingVector Ψ) :
    relativeModularOperator (mapVonNeumannAlgebra U M) Ψ Φ hcyc hsep =
      conjStarAlgEquiv U
        (relativeModularOperator M (U.symm Ψ) (U.symm Φ)
          ((isCyclicVector_mapVonNeumannAlgebra_iff U).mp hcyc)
          ((isSeparatingVector_mapVonNeumannAlgebra_iff U).mp hsep)) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [inner_relativeModularOperator_right, relativeTomitaS_mapVonNeumannAlgebra_apply,
    relativeTomitaS_mapVonNeumannAlgebra_apply, U.inner_map_map,
    conjStarAlgEquiv_apply_apply]
  conv_rhs => rw [← U.apply_symm_apply u]
  rw [U.inner_map_map, inner_relativeModularOperator_right]

end UnitaryTransport

/-- Conjugating `Matrix.toEuclideanCLM N` by coordinate reindexing `piLpCongrLeft 2 ℂ ℂ e.symm`
corresponds to `Matrix.submatrix N e e`. -/
theorem conjStarAlgEquiv_piLpCongrLeft_toEuclideanCLM {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (N : Matrix ι₂ ι₂ ℂ) :
    conjStarAlgEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm)
      (Matrix.toEuclideanCLM (n := ι₂) (𝕜 := ℂ) N) =
      Matrix.toEuclideanCLM (n := ι₁) (𝕜 := ℂ) (N.submatrix e e) := by
  ext x i₁
  rw [conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm]
  have h1 : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
      (Matrix.toEuclideanCLM (n := ι₂) (𝕜 := ℂ) N
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x))) i₁ =
      Matrix.toEuclideanCLM (n := ι₂) (𝕜 := ℂ) N
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x) (e i₁) := by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]; simp [Equiv.piCongrLeft']
  rw [h1, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Matrix.submatrix_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

section FourPartyAlgebras

variable (A B C D : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The four-party subsystem von Neumann algebra
$\mathcal{A}_1 = \{I_A \otimes M_{BCD} : M_{BCD} \in \mathcal{B}(\mathcal{H}_B \otimes
\mathcal{H}_C \otimes \mathcal{H}_D)\}$ acting on `EuclideanSpace ℂ ((A × B) × (C × D))`. -/
def subalgebraBCD : VonNeumannAlgebra (EuclideanSpace ℂ ((A × B) × (C × D))) :=
  mapVonNeumannAlgebra
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc A B (C × D)).symm)
    (rightFactorVonNeumannAlgebra A (B × (C × D)))

/-- Definitional expansion of `subalgebraBCD`. -/
theorem subalgebraBCD_def :
    subalgebraBCD A B C D =
      mapVonNeumannAlgebra
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc A B (C × D)).symm)
        (rightFactorVonNeumannAlgebra A (B × (C × D))) := by
  rfl

/-- The four-party subsystem von Neumann algebra
$\mathcal{A}_2 = \{I_{AB} \otimes M_{CD} : M_{CD} \in \mathcal{B}(\mathcal{H}_C \otimes
\mathcal{H}_D)\}$ acting on `EuclideanSpace ℂ ((A × B) × (C × D))`. -/
def subalgebraCD : VonNeumannAlgebra (EuclideanSpace ℂ ((A × B) × (C × D))) :=
  rightFactorVonNeumannAlgebra (A × B) (C × D)

/-- Definitional expansion of `subalgebraCD`. -/
theorem subalgebraCD_def :
    subalgebraCD A B C D = rightFactorVonNeumannAlgebra (A × B) (C × D) := by
  rfl

variable {A B C D}

/-- Membership characterization for `subalgebraBCD A B C D` ($\mathcal{A}_1$). -/
@[simp, grind =]
theorem mem_subalgebraBCD_iff
    {T : EuclideanSpace ℂ ((A × B) × (C × D)) →L[ℂ] EuclideanSpace ℂ ((A × B) × (C × D))} :
    T ∈ subalgebraBCD A B C D ↔
      ∃ M : Matrix (B × (C × D)) (B × (C × D)) ℂ,
        ((kronAssocLeft (1 : Matrix A A ℂ) M).toEuclideanLin).toContinuousLinearMap = T := by
  let e := Equiv.prodAssoc A B (C × D)
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  rw [subalgebraBCD_def, mem_mapVonNeumannAlgebra_iff, mem_rightFactorVonNeumannAlgebra_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · have hM' : conjStarAlgEquiv U
        ((((1 : Matrix A A ℂ) ⊗ₖ M).toEuclideanLin).toContinuousLinearMap) =
        conjStarAlgEquiv U ((conjStarAlgEquiv U).symm T) := congrArg (conjStarAlgEquiv U) hM
    rw [(conjStarAlgEquiv U).apply_symm_apply, ← toEuclideanCLM_eq_toContinuousLinearMap,
      conjStarAlgEquiv_piLpCongrLeft_toEuclideanCLM,
      toEuclideanCLM_eq_toContinuousLinearMap, ← kronAssocLeft_def] at hM'
    exact hM'
  · subst hM
    refine ((conjStarAlgEquiv U).eq_symm_apply).mpr ?_
    rw [← toEuclideanCLM_eq_toContinuousLinearMap,
      conjStarAlgEquiv_piLpCongrLeft_toEuclideanCLM,
      toEuclideanCLM_eq_toContinuousLinearMap, ← kronAssocLeft_def]

/-- Membership characterization for `subalgebraCD A B C D` ($\mathcal{A}_2$). -/
@[simp, grind =]
theorem mem_subalgebraCD_iff
    {T : EuclideanSpace ℂ ((A × B) × (C × D)) →L[ℂ] EuclideanSpace ℂ ((A × B) × (C × D))} :
    T ∈ subalgebraCD A B C D ↔
      ∃ M : Matrix (C × D) (C × D) ℂ,
        (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ M).toEuclideanLin).toContinuousLinearMap = T := by
  rw [subalgebraCD_def, mem_rightFactorVonNeumannAlgebra_iff]

/-- Inclusion $\mathcal{A}_2 \le \mathcal{A}_1$ (`subalgebraCD A B C D ≤ subalgebraBCD A B C D`)
between the four-party subsystem von Neumann algebras. -/
theorem subalgebraCD_le_subalgebraBCD : subalgebraCD A B C D ≤ subalgebraBCD A B C D := by
  intro T hT
  rw [mem_subalgebraCD_iff] at hT; rcases hT with ⟨M, rfl⟩
  rw [mem_subalgebraBCD_iff]
  refine ⟨(1 : Matrix B B ℂ) ⊗ₖ M, ?_⟩
  congr 2
  ext ⟨⟨a, b⟩, cd⟩ ⟨⟨a', b'⟩, cd'⟩
  simp only [kronAssocLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

/-- When `B` has at most one basis element (`Subsingleton B`, i.e., $\dim \mathcal{H}_B \le 1$),
the subsystem algebras $\mathcal{A}_2$ and $\mathcal{A}_1$ coincide. -/
theorem subalgebraCD_eq_subalgebraBCD_of_subsingleton [Subsingleton B] :
    subalgebraCD A B C D = subalgebraBCD A B C D := by
  refine le_antisymm subalgebraCD_le_subalgebraBCD fun T hT ↦ ?_
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty ((A × B) × (C × D)) := inferInstance
    rw [mem_subalgebraCD_iff]
    exact ⟨0, Subsingleton.elim _ _⟩
  rw [mem_subalgebraBCD_iff] at hT; rcases hT with ⟨M, rfl⟩
  rw [mem_subalgebraCD_iff]
  refine ⟨Matrix.of fun cd₁ cd₂ ↦ M (b₀, cd₁) (b₀, cd₂), ?_⟩
  congr 2
  ext ⟨⟨a, b⟩, cd⟩ ⟨⟨a', b'⟩, cd'⟩
  have hb : b = b₀ := Subsingleton.elim b b₀
  have hb' : b' = b₀ := Subsingleton.elim b' b₀
  subst hb hb'
  simp [kronAssocLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

end FourPartyAlgebras

end SubsystemAlgebras

/-! ### Dimension Constraints and Finite-Dimensional No-Go Theorem -/

section DimensionObstructions

/-- If a bipartite vector `Ψ : EuclideanSpace ℂ (m × n)` (with `m` and `n` nonempty) is both
cyclic and separating for `rightFactorVonNeumannAlgebra m n`, then
`Fintype.card m = Fintype.card n`. -/
theorem card_eq_of_isCyclic_isSeparating_rightFactor {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : EuclideanSpace ℂ (m × n)}
    (hcyc : (rightFactorVonNeumannAlgebra m n).IsCyclicVector Ψ)
    (hsep : (rightFactorVonNeumannAlgebra m n).IsSeparatingVector Ψ) :
    Fintype.card m = Fintype.card n := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let φ : Matrix n n ℂ →ₗ[ℂ] EuclideanSpace ℂ (m × n) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (m × n)) Ψ).toLinearMap.comp
      (rightFactorStarAlgHom m n).toLinearMap
  have hinj : Function.Injective φ := by
    intro M₁ M₂ hM
    have hsub : rightFactorStarAlgHom m n (M₁ - M₂) Ψ = 0 := by
      rw [map_sub, sub_apply, sub_eq_zero]; exact hM
    have hmem : rightFactorStarAlgHom m n (M₁ - M₂) ∈ rightFactorVonNeumannAlgebra m n :=
      ⟨M₁ - M₂, rightFactorStarAlgHom_apply (M₁ - M₂)⟩
    have hclm0 : Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ)
        ((1 : Matrix m m ℂ) ⊗ₖ (M₁ - M₂)) = 0 :=
      VonNeumannAlgebra.isSeparatingVector_iff.mp hsep hmem hsub
    have hmat0 : (1 : Matrix m m ℂ) ⊗ₖ (M₁ - M₂) = 0 :=
      (Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ)).injective (by simpa [map_zero] using hclm0)
    refine sub_eq_zero.mp ?_
    ext j₁ j₂
    simpa [Matrix.kroneckerMap_apply] using congr_fun₂ hmat0 (i₀, j₁) (i₀, j₂)
  have hsurj : Function.Surjective φ := fun v ↦ by
    obtain ⟨T, hT, rfl⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc v
    rw [mem_rightFactorVonNeumannAlgebra_iff] at hT; rcases hT with ⟨M, rfl⟩
    exact ⟨M, by simp [φ, rightFactorStarAlgHom_apply]⟩
  have hfin := (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_matrix, Module.finrank_self, mul_one,
    finrank_euclideanSpace, Fintype.card_prod] at hfin
  exact (Nat.mul_right_cancel Fintype.card_pos hfin).symm

section FourPartyDimensions

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype D] [DecidableEq D] [Nonempty D]

/-- Dimension constraint for $\mathcal{A}_1$: if `Ψ` is cyclic and separating for
`subalgebraBCD A B C D`, then
`Fintype.card A = Fintype.card B * Fintype.card C * Fintype.card D`. -/
theorem card_eq_of_isCyclic_isSeparating_subalgebraBCD [Nonempty B]
    {Ψ : EuclideanSpace ℂ ((A × B) × (C × D))}
    (hcyc : (subalgebraBCD A B C D).IsCyclicVector Ψ)
    (hsep : (subalgebraBCD A B C D).IsSeparatingVector Ψ) :
    Fintype.card A = Fintype.card B * Fintype.card C * Fintype.card D := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc A B (C × D)).symm
  rw [subalgebraBCD_def] at hcyc hsep
  have hcyc' : (rightFactorVonNeumannAlgebra A (B × (C × D))).IsCyclicVector (U.symm Ψ) :=
    (isCyclicVector_mapVonNeumannAlgebra_iff U).mp hcyc
  have hsep' : (rightFactorVonNeumannAlgebra A (B × (C × D))).IsSeparatingVector (U.symm Ψ) :=
    (isSeparatingVector_mapVonNeumannAlgebra_iff U).mp hsep
  simpa [Fintype.card_prod, Nat.mul_assoc] using
    card_eq_of_isCyclic_isSeparating_rightFactor hcyc' hsep'

/-- Dimension constraint for $\mathcal{A}_2$: if `Ψ` is cyclic and separating for
`subalgebraCD A B C D`, then
`Fintype.card A * Fintype.card B = Fintype.card C * Fintype.card D`. -/
theorem card_eq_of_isCyclic_isSeparating_subalgebraCD [Nonempty B]
    {Ψ : EuclideanSpace ℂ ((A × B) × (C × D))}
    (hcyc : (subalgebraCD A B C D).IsCyclicVector Ψ)
    (hsep : (subalgebraCD A B C D).IsSeparatingVector Ψ) :
    Fintype.card A * Fintype.card B = Fintype.card C * Fintype.card D := by
  rw [subalgebraCD_def] at hcyc hsep
  simpa [Fintype.card_prod] using card_eq_of_isCyclic_isSeparating_rightFactor hcyc hsep

/-- If a vector `Ψ` is simultaneously cyclic and separating for both $\mathcal{A}_1$
(`subalgebraBCD`) and $\mathcal{A}_2$ (`subalgebraCD`), then `Fintype.card B = 1`. -/
theorem card_B_eq_one_of_isCyclic_isSeparating_both [Nonempty B]
    {Ψ : EuclideanSpace ℂ ((A × B) × (C × D))}
    (hcyc₁ : (subalgebraBCD A B C D).IsCyclicVector Ψ)
    (hsep₁ : (subalgebraBCD A B C D).IsSeparatingVector Ψ)
    (hcyc₂ : (subalgebraCD A B C D).IsCyclicVector Ψ)
    (hsep₂ : (subalgebraCD A B C D).IsSeparatingVector Ψ) :
    Fintype.card B = 1 := by
  have h1 := card_eq_of_isCyclic_isSeparating_subalgebraBCD hcyc₁ hsep₁
  have h2 := card_eq_of_isCyclic_isSeparating_subalgebraCD hcyc₂ hsep₂
  have hmul : Fintype.card A * 1 = Fintype.card A * (Fintype.card B * Fintype.card B) := by
    calc Fintype.card A * 1
      _ = Fintype.card B * (Fintype.card C * Fintype.card D) := by rw [mul_one, h1, Nat.mul_assoc]
      _ = Fintype.card B * (Fintype.card A * Fintype.card B) := by rw [← h2]
      _ = Fintype.card A * (Fintype.card B * Fintype.card B) := by ring
  exact Nat.eq_one_of_mul_eq_one_right (Nat.mul_left_cancel Fintype.card_pos hmul).symm

/-- **Finite-dimensional no-go theorem**: whenever `2 ≤ Fintype.card B` and `A, C, D` are nonempty
finite index types, no four-party vector `Ψ` is simultaneously cyclic and separating for both
`subalgebraBCD A B C D` and `subalgebraCD A B C D`. -/
theorem not_exists_isCyclic_isSeparating_both_of_two_le_card_B (hB : 2 ≤ Fintype.card B) :
    ¬ ∃ Ψ : EuclideanSpace ℂ ((A × B) × (C × D)),
      (subalgebraBCD A B C D).IsCyclicVector Ψ ∧
      (subalgebraBCD A B C D).IsSeparatingVector Ψ ∧
      (subalgebraCD A B C D).IsCyclicVector Ψ ∧
      (subalgebraCD A B C D).IsSeparatingVector Ψ := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  rintro ⟨Ψ, hcyc₁, hsep₁, hcyc₂, hsep₂⟩
  have h1 := card_B_eq_one_of_isCyclic_isSeparating_both hcyc₁ hsep₁ hcyc₂ hsep₂
  omega

end FourPartyDimensions

end DimensionObstructions

end Papers.arxiv_2211_13372
