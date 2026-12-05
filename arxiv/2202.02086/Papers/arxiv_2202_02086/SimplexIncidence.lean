module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_02086.SimplexCode

/-!
# Projective Incidence Matrices $\mathcal{N}(A_k)$ and Collineation Group Isomorphism

Formalizes the incidence-matrix theory of Section 3.1 of Bouyukliev and Bouyuklieva, *"About Code
Equivalence -- a Geometric Approach"* (`arXiv:2202.02086v1`), establishing:

* The $\theta(k-1, q) \times \theta(k-1, q)$ Gram matrix $A_k = G_{q,k}^T G_{q,k}$, whose rows
  form a maximal set of pairwise nonproportional nonzero codewords in $\mathcal{S}_{q,k}$.
* Normalized binary incidence matrices $\mathcal{N}(M)$, matrix isomorphism, column automorphism
  groups `matrixColAutGroup`, binary complement invariance ($0 \leftrightarrow 1$), and
  point-hyperplane incidence in $\mathrm{PG}(k-1, q)$.
* The group isomorphism $\mathrm{P\Gamma L}_k(q) \simeq^* \mathrm{Aut}_k$ where
  $\mathrm{Aut}_k = \mathrm{Aut}(\mathcal{N}(A_k))$ for $k \ge 3$, together with
  $\mathrm{Aut}_2 = S_{q+1}$ and a counterexample for $k = 2$ over $\mathbb{F}_5$.

## Main declarations

* `simplexGramMatrix`, `row_simplexGramMatrix_eq_vecMul`, `row_simplexGramMatrix_mem`,
  `row_simplexGramMatrix_ne_zero`, `row_simplexGramMatrix_not_proportional`,
  `exists_unique_smul_row_simplexGramMatrix_eq`.
* `normalizeMatrix`, `MatrixIsomorphic`, `matrixColAutGroup`, `matrixColAutGroup_bitFlip`,
  `simplexIncidenceAut`, `normalizeMatrix_simplexGramMatrix_incidence_iff`,
  `injective_row_normalizeMatrix_simplexGramMatrix`.
* `pGammaLToSimplexIncidenceAut`, `pGammaLToSimplexIncidenceAut_injective`,
  `pGammaLToSimplexIncidenceAut_surjective`, `pGammaLMulEquivSimplexIncidenceAut`,
  `simplexIncidenceAut_dim_two_eq_top`, `erratum_autSimplexIncidence_ne_pGammaL_dim_two`.

## Source correspondence

* `main.tex` (Section 3.1, lines 320–324):
  * Lines 320–322: `simplexGramMatrix`, `row_simplexGramMatrix_not_proportional`,
    `exists_unique_smul_row_simplexGramMatrix_eq`, `normalizeMatrix`,
    `normalizeMatrix_simplexGramMatrix_incidence_iff`, `matrixColAutGroup_bitFlip`.
  * Lines 322–324: `matrixColAutGroup`, `simplexIncidenceAut`, `pGammaLToSimplexIncidenceAut`,
    `pGammaLMulEquivSimplexIncidenceAut`, `simplexIncidenceAut_dim_two_eq_top`,
    `erratum_autSimplexIncidence_ne_pGammaL_dim_two`.

## Formalization Notes

* Line 323 asserts $\mathrm{Aut}_k \cong \mathrm{P\Gamma L}_k(q)$ without the projective dimension
  assumption $k \ge 3$ ($\dim \mathrm{PG}(k-1, q) \ge 2$); for $k = 2$, $\mathrm{Aut}_2 = S_{q+1}$
  (`simplexIncidenceAut_dim_two_eq_top`, `erratum_autSimplexIncidence_ne_pGammaL_dim_two`).
-/

@[expose] public section

namespace Papers.arxiv_2202_02086

open Finset Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

section IncidenceMatrixSection

/-- The $\theta(k-1, q) \times \theta(k-1, q)$ matrix $A_k = G_{q,k}^T G_{q,k}$, whose $(i,j)$-entry
is the Euclidean inner product $u_i \cdot u_j$. -/
noncomputable def simplexGramMatrix (k : ℕ) (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    Matrix (Fin (qarySimplexLength (Fintype.card F) k))
      (Fin (qarySimplexLength (Fintype.card F) k)) F :=
  (simplexGenMatrix k F)ᵀ * simplexGenMatrix k F

variable {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]

theorem simplexGramMatrix_def :
    simplexGramMatrix k F = (simplexGenMatrix k F)ᵀ * simplexGenMatrix k F := rfl

@[simp, grind =] theorem simplexGramMatrix_apply
    (i j : Fin (qarySimplexLength (Fintype.card F) k)) :
    simplexGramMatrix k F i j =
      (simplexGenMatrix k F).col i ⬝ᵥ (simplexGenMatrix k F).col j := by
  rw [simplexGramMatrix_def, Matrix.mul_apply, dotProduct]; rfl

/-- Row $i$ of $A_k$ equals $u_i \cdot G_{q,k}$. -/
theorem row_simplexGramMatrix_eq_vecMul (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (simplexGramMatrix k F).row i =
      (simplexGenMatrix k F).col i ᵥ* simplexGenMatrix k F := by
  ext j
  simp only [Matrix.row_apply, simplexGramMatrix_apply, Matrix.vecMul_eq_sum, dotProduct,
    Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma vecMul_simplexGenMatrix_injective :
    Function.Injective (fun a : Fin k → F ↦ a ᵥ* simplexGenMatrix k F) := by
  intro a b hab
  have hmat : Matrix.of (fun _ : Fin 1 ↦ a) * simplexGenMatrix k F =
      Matrix.of (fun _ : Fin 1 ↦ b) * simplexGenMatrix k F := by
    ext _ j; simpa [Matrix.mul_apply, Matrix.vecMul_eq_sum] using congrFun hab j
  exact congrFun (eq_of_mul_eq_of_linearIndependent
    (linearIndependent_rows_simplexGenMatrix k F) hmat) 0

/-- Every row of $A_k$ is a codeword in $\mathcal{S}_{q,k}$. -/
theorem row_simplexGramMatrix_mem (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (simplexGramMatrix k F).row i ∈ simplexLinearCode k F := by
  rw [row_simplexGramMatrix_eq_vecMul, simplexLinearCode_def, Matrix.mem_generatedBy_iff]
  exact ⟨(simplexGenMatrix k F).col i, rfl⟩

/-- Every row of $A_k$ is a nonzero codeword in $\mathcal{S}_{q,k}$. -/
theorem row_simplexGramMatrix_ne_zero (i : Fin (qarySimplexLength (Fintype.card F) k)) :
    (simplexGramMatrix k F).row i ≠ 0 := by
  intro h; rw [row_simplexGramMatrix_eq_vecMul] at h
  exact simplexGenMatrix_col_ne_zero k F i
    (vecMul_simplexGenMatrix_injective (h.trans (Matrix.zero_vecMul _).symm))

/-- Distinct rows of $A_k$ are pairwise nonproportional over $F$. -/
theorem row_simplexGramMatrix_not_proportional
    {i j : Fin (qarySimplexLength (Fintype.card F) k)} (hij : i ≠ j) (c : F) :
    (simplexGramMatrix k F).row i ≠ c • (simplexGramMatrix k F).row j := by
  intro h
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_smul] at h; exact row_simplexGramMatrix_ne_zero i h
  have hcol : (simplexGenMatrix k F).col i = c • (simplexGenMatrix k F).col j := by
    refine vecMul_simplexGenMatrix_injective ?_; dsimp only
    rw [← row_simplexGramMatrix_eq_vecMul, h, row_simplexGramMatrix_eq_vecMul]
    ext l; simp [Matrix.vecMul_eq_sum, mul_assoc, Finset.mul_sum]
  have heq := eq_of_isNormalizedVec_of_units_smul (isNormalizedVec_simplexGenMatrix_col k F i)
    (isNormalizedVec_simplexGenMatrix_col k F j) (c := Units.mk0 c hc0) hcol.symm
  have hmk : Projectivization.mk F ((simplexGenMatrix k F).col i)
      (simplexGenMatrix_col_ne_zero k F i) =
      Projectivization.mk F ((simplexGenMatrix k F).col j)
      (simplexGenMatrix_col_ne_zero k F j) := by simp only [heq]
  rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk
  exact hij ((lexProjEquiv F k).injective hmk)

/-- **Maximality of the rows of $A_k$**: every nonzero codeword in $\mathcal{S}_{q,k}$ is a
unique unit scalar multiple of a unique row of $A_k$. -/
theorem exists_unique_smul_row_simplexGramMatrix_eq
    {w : Fin (qarySimplexLength (Fintype.card F) k) → F}
    (hw : w ∈ simplexLinearCode k F) (hw0 : w ≠ 0) :
    ∃! i : Fin (qarySimplexLength (Fintype.card F) k),
      ∃ c : Fˣ, w = (c : F) • (simplexGramMatrix k F).row i := by
  rw [simplexLinearCode_def, Matrix.mem_generatedBy_iff] at hw
  obtain ⟨a, rfl⟩ := hw
  have ha0 : a ≠ 0 := by rintro rfl; simp at hw0
  let i₀ := (lexProjEquiv F k).symm (Projectivization.mk F a ha0)
  have hmk : Projectivization.mk F a ha0 =
      Projectivization.mk F ((simplexGenMatrix k F).col i₀)
        (simplexGenMatrix_col_ne_zero k F i₀) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F a ((simplexGenMatrix k F).col i₀) ha0
    (simplexGenMatrix_col_ne_zero k F i₀)).mp hmk
  refine ⟨i₀, ⟨c, ?_⟩, fun j ⟨c', hj⟩ ↦ ?_⟩
  · rw [row_simplexGramMatrix_eq_vecMul, ← hc]
    ext l; simp [Matrix.vecMul_eq_sum, Units.smul_def, mul_assoc, Finset.mul_sum]
  · by_contra hne
    have h1 : (c : F) • (simplexGramMatrix k F).row i₀ =
        (c' : F) • (simplexGramMatrix k F).row j := by
      rw [← hj, row_simplexGramMatrix_eq_vecMul, ← hc]
      ext l; simp [Matrix.vecMul_eq_sum, Units.smul_def, mul_assoc, Finset.mul_sum]
    have h2 := congrArg (((c : F)⁻¹) • ·) h1
    rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul, smul_smul] at h2
    exact row_simplexGramMatrix_not_proportional (fun h : i₀ = j ↦ hne h.symm)
      ((c : F)⁻¹ * (c' : F)) h2

/-- Normalized binary matrix $\mathcal{N}(M)$ obtained by replacing all nonzero entries of $M$
with $1 \in \mathbb{F}_2$. -/
def normalizeMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : Matrix (Fin m) (Fin n) α) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if M i j = 0 then 0 else 1

theorem normalizeMatrix_def {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : Matrix (Fin m) (Fin n) α) :
    normalizeMatrix M = Matrix.of fun i j ↦ if M i j = 0 then 0 else 1 := rfl

@[grind =] theorem normalizeMatrix_apply {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) :
    normalizeMatrix M i j = if M i j = 0 then 0 else 1 := rfl

@[simp, grind =] theorem normalizeMatrix_eq_zero_iff {m n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) :
    normalizeMatrix M i j = 0 ↔ M i j = 0 := by
  rw [normalizeMatrix_apply]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem normalizeMatrix_eq_one_iff {m n : ℕ} {α : Type*}
    [Zero α] [DecidableEq α] (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) :
    normalizeMatrix M i j = 1 ↔ M i j ≠ 0 := by
  rw [normalizeMatrix_apply]; split_ifs with h <;> simp [h]

theorem normalizeMatrix_eq_iff_zero_iff {m n : ℕ} {α β : Type*}
    [Zero α] [DecidableEq α] [Zero β] [DecidableEq β]
    (M₁ : Matrix (Fin m) (Fin n) α) (M₂ : Matrix (Fin m) (Fin n) β)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    normalizeMatrix M₁ i₁ j₁ = normalizeMatrix M₂ i₂ j₂ ↔
      (M₁ i₁ j₁ = 0 ↔ M₂ i₂ j₂ = 0) := by
  rw [normalizeMatrix_apply, normalizeMatrix_apply]; split_ifs <;> simp_all

/-- **Point-hyperplane incidence interpretation of $\mathcal{N}(A_k)$**: for $k = n + 1 \ge 1$,
$\mathcal{N}(A_k)_{ij} = 0$ if and only if the point $[u_j]$ lies on the hyperplane $\pi(u_i)$ in
$\mathrm{PG}(n, q)$. -/
theorem normalizeMatrix_simplexGramMatrix_incidence_iff {n : ℕ}
    (i j : Fin (qarySimplexLength (Fintype.card F) (n + 1))) :
    normalizeMatrix (simplexGramMatrix (n + 1) F) i j = 0 ↔
      lexProjEquiv F (n + 1) j ∈
        projHyperplane ((simplexGenMatrix (n + 1) F).col i)
          (simplexGenMatrix_col_ne_zero (n + 1) F i) := by
  rw [normalizeMatrix_eq_zero_iff, simplexGramMatrix_apply,
    ← mk_simplexGenMatrix_col (n + 1) F j, mk_mem_projHyperplane_iff]

/-- Two $m \times n$ matrices $B_1$ and $B_2$ are isomorphic if one is obtained from the other
by permuting rows and permuting columns. -/
def MatrixIsomorphic {m n : ℕ} {α : Type*} (B₁ B₂ : Matrix (Fin m) (Fin n) α) : Prop :=
  ∃ (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), B₁.submatrix τ σ = B₂

theorem matrixIsomorphic_def {m n : ℕ} {α : Type*} (B₁ B₂ : Matrix (Fin m) (Fin n) α) :
    MatrixIsomorphic B₁ B₂ =
      ∃ (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), B₁.submatrix τ σ = B₂ := rfl

@[simp, grind =] theorem matrixIsomorphic_iff {m n : ℕ} {α : Type*}
    {B₁ B₂ : Matrix (Fin m) (Fin n) α} :
    MatrixIsomorphic B₁ B₂ ↔
      ∃ (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), B₁.submatrix τ σ = B₂ := Iff.rfl

theorem MatrixIsomorphic.refl {m n : ℕ} {α : Type*} (B : Matrix (Fin m) (Fin n) α) :
    MatrixIsomorphic B B := ⟨1, 1, by ext i j; rfl⟩

theorem MatrixIsomorphic.symm {m n : ℕ} {α : Type*} {B₁ B₂ : Matrix (Fin m) (Fin n) α}
    (h : MatrixIsomorphic B₁ B₂) : MatrixIsomorphic B₂ B₁ := by
  obtain ⟨τ, σ, rfl⟩ := h; exact ⟨τ⁻¹, σ⁻¹, by ext i j; simp⟩

theorem MatrixIsomorphic.trans {m n : ℕ} {α : Type*} {B₁ B₂ B₃ : Matrix (Fin m) (Fin n) α}
    (h₁ : MatrixIsomorphic B₁ B₂) (h₂ : MatrixIsomorphic B₂ B₃) :
    MatrixIsomorphic B₁ B₃ := by
  obtain ⟨τ₁, σ₁, rfl⟩ := h₁; obtain ⟨τ₂, σ₂, rfl⟩ := h₂
  exact ⟨τ₁ * τ₂, σ₁ * σ₂, by ext i j; rfl⟩

/-- Column automorphism group of an $m \times n$ matrix $B$: the subgroup of column permutations
$\sigma \in S_n$ for which some row permutation $\tau \in S_m$ satisfies
$B.\mathrm{submatrix}\;\tau\;\sigma = B$. -/
def matrixColAutGroup {m n : ℕ} {α : Type*} (B : Matrix (Fin m) (Fin n) α) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { σ : Equiv.Perm (Fin n) | ∃ τ : Equiv.Perm (Fin m), B.submatrix τ σ = B }
  one_mem' := ⟨1, by ext i j; rfl⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
    exact ⟨τ₁ * τ₂, Matrix.ext fun i j ↦
      (congrFun (congrFun h₁ (τ₂ i)) (σ₂ j)).trans (congrFun (congrFun h₂ i) j)⟩
  inv_mem' := by
    rintro σ ⟨τ, h⟩
    exact ⟨τ⁻¹, by ext i j; simpa using (congrFun (congrFun h (τ⁻¹ i)) (σ⁻¹ j)).symm⟩

theorem matrixColAutGroup_def {m n : ℕ} {α : Type*} (B : Matrix (Fin m) (Fin n) α) :
    matrixColAutGroup B =
      { carrier := { σ : Equiv.Perm (Fin n) | ∃ τ : Equiv.Perm (Fin m), B.submatrix τ σ = B },
        one_mem' := (matrixColAutGroup B).one_mem',
        mul_mem' := (matrixColAutGroup B).mul_mem',
        inv_mem' := (matrixColAutGroup B).inv_mem' } := rfl

@[simp, grind =] theorem mem_matrixColAutGroup {m n : ℕ} {α : Type*}
    {B : Matrix (Fin m) (Fin n) α} {σ : Equiv.Perm (Fin n)} :
    σ ∈ matrixColAutGroup B ↔ ∃ τ : Equiv.Perm (Fin m), B.submatrix τ σ = B := Iff.rfl

/-- Juxtaposing $0$'s and $1$'s in a binary matrix preserves its column automorphism group. -/
@[simp] theorem matrixColAutGroup_bitFlip {m n : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matrixColAutGroup (B.map (fun b : ZMod 2 ↦ 1 - b)) = matrixColAutGroup B := by
  ext σ; simp only [mem_matrixColAutGroup]
  refine exists_congr fun τ ↦ ?_
  have hinj : Function.Injective (fun b : ZMod 2 ↦ 1 - b) := sub_right_injective
  constructor
  · intro h; ext i j; exact hinj (congrFun (congrFun h i) j)
  · intro h; ext i j; exact congrArg (fun b : ZMod 2 ↦ 1 - b) (congrFun (congrFun h i) j)

/-- If $B$ has pairwise distinct rows, then $\sigma \in \mathrm{Aut}(B)$ if and only if permuting
columns by $\sigma$ maps every row of $B$ to a row of $B$ (preserves the set of rows of $B$). -/
theorem mem_matrixColAutGroup_iff_preserves_rows {m n : ℕ} {α : Type*}
    {B : Matrix (Fin m) (Fin n) α} (hrow : Function.Injective B.row)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ matrixColAutGroup B ↔ ∀ i : Fin m, ∃ i' : Fin m, (fun j ↦ B i (σ j)) = B.row i' := by
  constructor
  · rintro ⟨τ, hτ⟩ i; exact ⟨τ⁻¹ i, funext fun j ↦ by simpa using congrFun (congrFun hτ (τ⁻¹ i)) j⟩
  · intro hpres
    choose f hf using hpres
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ hrow (funext fun j ↦ by
      have h1 : B.row i₁ j = B.row (f i₁) (σ⁻¹ j) := by simpa using congrFun (hf i₁) (σ⁻¹ j)
      have h2 : B.row i₂ j = B.row (f i₂) (σ⁻¹ j) := by simpa using congrFun (hf i₂) (σ⁻¹ j)
      rw [h1, h2, heq])
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ.symm, ext fun i j ↦ ?_⟩
    change B (τ.symm i) (σ j) = B i j
    rw [congrFun (hf (τ.symm i)) j]; change B (τ (τ.symm i)) j = B i j; simp

omit [Fintype F] [LinearOrder F] in
private lemma exists_mul_eq_of_dotProduct_imp
    {u₁ u₂ : Fin k → F} (hu₁ : u₁ ≠ 0)
    (hker : ∀ v : Fin k → F, u₁ ⬝ᵥ v = 0 → u₂ ⬝ᵥ v = 0) :
    ∃ c : F, u₂ = c • u₁ := by
  obtain ⟨r, hr⟩ : ∃ r, u₁ r ≠ 0 := Function.ne_iff.mp hu₁
  refine ⟨u₂ r * (u₁ r)⁻¹, funext fun s ↦ ?_⟩
  let v : Fin k → F := Pi.single s 1 - (u₁ s * (u₁ r)⁻¹) • Pi.single r 1
  have hv2 := hker v (by
    simp [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hr])
  simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hv2
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination hv2

end IncidenceMatrixSection

/-- The rows of $\mathcal{N}(A_k)$ are pairwise distinct. -/
theorem injective_row_normalizeMatrix_simplexGramMatrix (k : ℕ)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    Function.Injective (normalizeMatrix (simplexGramMatrix k F)).row := by
  intro i₁ i₂ hrow
  have hzero : ∀ j : Fin (qarySimplexLength (Fintype.card F) k),
      (simplexGenMatrix k F).col i₁ ⬝ᵥ (simplexGenMatrix k F).col j = 0 ↔
      (simplexGenMatrix k F).col i₂ ⬝ᵥ (simplexGenMatrix k F).col j = 0 := fun j ↦ by
    have hj := congrFun hrow j
    simp only [Matrix.row_apply, normalizeMatrix_apply, simplexGramMatrix_apply] at hj
    split_ifs at hj <;> simp_all
  have hker : ∀ v : Fin k → F,
      (simplexGenMatrix k F).col i₁ ⬝ᵥ v = 0 →
      (simplexGenMatrix k F).col i₂ ⬝ᵥ v = 0 := fun v hv ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · let j := (lexProjEquiv F k).symm (Projectivization.mk F v hv0)
      have hmk : Projectivization.mk F v hv0 =
          Projectivization.mk F ((simplexGenMatrix k F).col j)
            (simplexGenMatrix_col_ne_zero k F j) := by
        rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F v ((simplexGenMatrix k F).col j) hv0
        (simplexGenMatrix_col_ne_zero k F j)).mp hmk
      rw [← hc, Units.smul_def, dotProduct_smul, smul_eq_mul,
        mul_eq_zero_iff_left c.ne_zero] at hv ⊢
      exact (hzero j).mp hv
  obtain ⟨c, hc⟩ := exists_mul_eq_of_dotProduct_imp (simplexGenMatrix_col_ne_zero k F i₁) hker
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc; exact simplexGenMatrix_col_ne_zero k F i₂ hc
  have heq := eq_of_isNormalizedVec_of_units_smul (isNormalizedVec_simplexGenMatrix_col k F i₂)
    (isNormalizedVec_simplexGenMatrix_col k F i₁) (c := Units.mk0 c hc0) hc.symm
  have hmk : Projectivization.mk F ((simplexGenMatrix k F).col i₁)
      (simplexGenMatrix_col_ne_zero k F i₁) =
      Projectivization.mk F ((simplexGenMatrix k F).col i₂)
      (simplexGenMatrix_col_ne_zero k F i₂) := by simp only [heq]
  rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk
  exact (lexProjEquiv F k).injective hmk

/-- Automorphism group $\mathrm{Aut}_k = \mathrm{Aut}(\mathcal{N}(A_k)) \le S_{\theta(k-1,q)}$. -/
noncomputable def simplexIncidenceAut
    (k : ℕ) (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    Subgroup (Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))) :=
  matrixColAutGroup (normalizeMatrix (simplexGramMatrix k F))

theorem simplexIncidenceAut_def {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F] :
    simplexIncidenceAut k F = matrixColAutGroup (normalizeMatrix (simplexGramMatrix k F)) := rfl

/-! ### Isomorphism Aut_k ≃* PΓL_k(q) for k ≥ 3 and low-dimensional counterexamples -/

section AutIsomorphismSection

private lemma isUnit_transpose_gl {k : ℕ} {F : Type*} [CommRing F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) : IsUnit A.1ᵀ :=
  isUnit_iff_exists_inv.mpr ⟨(A⁻¹.1)ᵀ, by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]⟩

private lemma invTransposeGLMulVec_dotProduct_glMulVec {k : ℕ} {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) (x y : Fin k → F) :
    ((A⁻¹.1)ᵀ *ᵥ (ρ ∘ x)) ⬝ᵥ (A.1 *ᵥ (ρ ∘ y)) = ρ (x ⬝ᵥ y) := by
  calc ((A⁻¹.1)ᵀ *ᵥ (ρ ∘ x)) ⬝ᵥ (A.1 *ᵥ (ρ ∘ y))
      = ((ρ ∘ x) ᵥ* A⁻¹.1) ⬝ᵥ (A.1 *ᵥ (ρ ∘ y)) := by rw [Matrix.mulVec_transpose]
    _ = (ρ ∘ x) ⬝ᵥ (A⁻¹.1 *ᵥ (A.1 *ᵥ (ρ ∘ y))) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = (ρ ∘ x) ⬝ᵥ (ρ ∘ y) := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
    _ = ρ (x ⬝ᵥ y) := by simp [dotProduct, map_sum, map_mul]

private lemma invTransposeGLMulVec_ne_zero {k : ℕ} {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    (A⁻¹.1)ᵀ *ᵥ (ρ ∘ x) ≠ 0 := fun h ↦ hx (funext fun r ↦ by
  have h0 : ρ ∘ x = 0 :=
    (Matrix.mulVec_injective_of_isUnit (isUnit_transpose_gl A⁻¹)) (by simpa using h)
  exact ρ.injective (by simpa using congrFun h0 r))

/-- Group homomorphism $\mathrm{P\Gamma L}_k(F) \to^* \mathrm{Aut}_k$ induced by the action of
$\mathrm{P\Gamma L}_k(F)$ on the lexicographically ordered points of $\mathrm{PG}(k-1, F)$. -/
noncomputable def pGammaLToSimplexIncidenceAut
    (k : ℕ) (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    PGammaL k F →* simplexIncidenceAut k F where
  toFun γ :=
    ⟨(lexProjEquiv F k).trans ((MulAction.toPerm γ).trans (lexProjEquiv F k).symm), by
      rw [simplexIncidenceAut_def, mem_matrixColAutGroup]
      rcases γ with ⟨g, ρ⟩
      induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
      let fRow : Fin (qarySimplexLength (Fintype.card F) k) →
          Fin (qarySimplexLength (Fintype.card F) k) := fun i ↦
        (lexProjEquiv F k).symm (Projectivization.mk F
          ((A⁻¹.1)ᵀ *ᵥ (ρ ∘ (simplexGenMatrix k F).col i))
          (invTransposeGLMulVec_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F i)))
      have hfRow_inj : Function.Injective fRow := fun i₁ i₂ heq ↦ by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _
          (invTransposeGLMulVec_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F i₁))
          (invTransposeGLMulVec_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F i₂))).mp
          ((lexProjEquiv F k).symm.injective heq)
        rw [← Matrix.mulVec_smul] at hc
        have hvec := Matrix.mulVec_injective_of_isUnit (isUnit_transpose_gl A⁻¹) hc
        have hcol : ((Units.map ρ.symm.toMonoidHom c : Fˣ) : F) •
            (simplexGenMatrix k F).col i₂ = (simplexGenMatrix k F).col i₁ := by
          ext r; have hr := congrArg ρ.symm (congrFun hvec r)
          simpa [Units.smul_def, smul_eq_mul, map_mul] using hr
        have heq_col := eq_of_isNormalizedVec_of_units_smul
          (isNormalizedVec_simplexGenMatrix_col k F i₁)
          (isNormalizedVec_simplexGenMatrix_col k F i₂) hcol
        have hmk' : Projectivization.mk F ((simplexGenMatrix k F).col i₁)
            (simplexGenMatrix_col_ne_zero k F i₁) =
            Projectivization.mk F ((simplexGenMatrix k F).col i₂)
            (simplexGenMatrix_col_ne_zero k F i₂) := by simp only [heq_col]
        rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk'
        exact (lexProjEquiv F k).injective hmk'
      let τ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k)) :=
        Equiv.ofBijective fRow (Finite.injective_iff_bijective.mp hfRow_inj)
      refine ⟨τ, ext fun i j ↦ ?_⟩
      rw [Matrix.submatrix_apply, normalizeMatrix_eq_iff_zero_iff,
        simplexGramMatrix_apply, simplexGramMatrix_apply]
      have hcol_tau : Projectivization.mk F ((simplexGenMatrix k F).col (τ i))
          (simplexGenMatrix_col_ne_zero k F (τ i)) =
          Projectivization.mk F ((A⁻¹.1)ᵀ *ᵥ (ρ ∘ (simplexGenMatrix k F).col i))
            (invTransposeGLMulVec_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F i)) :=
        (mk_simplexGenMatrix_col k F (τ i)).trans ((lexProjEquiv F k).apply_symm_apply _)
      obtain ⟨c₁, hc₁⟩ := (Projectivization.mk_eq_mk_iff F _ _
        (simplexGenMatrix_col_ne_zero k F (τ i))
        (invTransposeGLMulVec_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F i))).mp hcol_tau
      let σ := (lexProjEquiv F k).trans
        ((MulAction.toPerm (⟨Matrix.ProjGenLinGroup.mk A, ρ⟩ : PGammaL k F)).trans
          (lexProjEquiv F k).symm)
      have hcol_sigma : Projectivization.mk F ((simplexGenMatrix k F).col (σ j))
          (simplexGenMatrix_col_ne_zero k F (σ j)) =
          Projectivization.mk F (A.1 *ᵥ (ρ ∘ (simplexGenMatrix k F).col j))
            (mulVec_comp_ringEquiv_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F j)) := by
        rw [mk_simplexGenMatrix_col]
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, MulAction.toPerm_apply]
        rw [← mk_simplexGenMatrix_col k F j, pGammaL_mk_smul]
      obtain ⟨c₂, hc₂⟩ := (Projectivization.mk_eq_mk_iff F _ _
        (simplexGenMatrix_col_ne_zero k F (σ j))
        (mulVec_comp_ringEquiv_ne_zero A ρ (simplexGenMatrix_col_ne_zero k F j))).mp hcol_sigma
      rw [← hc₁, ← hc₂, Units.smul_def, Units.smul_def, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, invTransposeGLMulVec_dotProduct_glMulVec,
        mul_eq_zero_iff_left c₁.ne_zero, mul_eq_zero_iff_left c₂.ne_zero, map_eq_zero]⟩
  map_one' := Subtype.ext (Equiv.ext fun u ↦ by simp)
  map_mul' γ₁ γ₂ := Subtype.ext (Equiv.ext fun u ↦ by simp [mul_smul])

@[simp] theorem pGammaLToSimplexIncidenceAut_apply
    {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (γ : PGammaL k F) (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    (pGammaLToSimplexIncidenceAut k F γ :
      Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))) u =
      (lexProjEquiv F k).symm (γ • lexProjEquiv F k u) := rfl

@[simp] theorem pGammaLToSimplexIncidenceAut_symm_apply
    {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (γ : PGammaL k F) (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    ((pGammaLToSimplexIncidenceAut k F γ :
      Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))).symm) u =
      (lexProjEquiv F k).symm (γ⁻¹ • lexProjEquiv F k u) := by
  rw [Equiv.symm_apply_eq, pGammaLToSimplexIncidenceAut_apply, Equiv.apply_symm_apply,
    smul_inv_smul, Equiv.symm_apply_apply]

/-- For $2 \le k$, $\mathrm{P\Gamma L}_k(F) \to^* \mathrm{Aut}_k$ is injective. -/
theorem pGammaLToSimplexIncidenceAut_injective {k : ℕ} (hk : 2 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    Function.Injective (pGammaLToSimplexIncidenceAut k F) := fun _ _ h ↦
  eq_of_pGammaL_smul_eq hk fun P ↦ (lexProjEquiv F k).symm.injective
    (by simpa [pGammaLToSimplexIncidenceAut_apply] using
      congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) ((lexProjEquiv F k).symm P))

private lemma exists_hyperplane_sep_of_notMem_joinLine {k : ℕ} {F : Type*} [Field F]
    {p q r : ℙ F (Fin k → F)} (hr : r ∉ joinLine p q) :
    ∃ H : Projectivization.Subspace F (Fin k → F),
      IsProjHyperplane H ∧ p ∈ H ∧ q ∈ H ∧ r ∉ H := by
  let L : Submodule F (Fin k → F) := (joinLine p q).submodule
  have hmem_sub : ∀ x : ℙ F (Fin k → F), x ∈ joinLine p q ↔ x.rep ∈ L := fun x ↦ by
    conv_lhs => rw [← Projectivization.Subspace.submodule.symm_apply_apply (joinLine p q)]
    rw [Submodule.mem_projectivization_iff_submodule_le, ← rep_mem_iff_submodule_le]
  have hr_not : r.rep ∉ L := fun hmem ↦ hr ((hmem_sub r).mpr hmem)
  have hqbar : (Submodule.Quotient.mk r.rep : (Fin k → F) ⧸ L) ≠ 0 :=
    fun h ↦ hr_not ((Submodule.Quotient.mk_eq_zero L).mp h)
  let b := Module.Free.chooseBasis F ((Fin k → F) ⧸ L)
  obtain ⟨i, hi⟩ : ∃ i, b.repr (Submodule.Quotient.mk r.rep) i ≠ 0 := by
    by_contra h; push Not at h
    exact hqbar (b.repr.injective (Finsupp.ext fun j ↦ by simp [h j]))
  let ψ : Module.Dual F ((Fin k → F) ⧸ L) := (Finsupp.lapply i).comp b.repr.toLinearMap
  let φ : Module.Dual F (Fin k → F) := ψ.comp L.mkQ
  have hφ_r : φ r.rep ≠ 0 := hi
  have hker_dim : Module.finrank F (LinearMap.ker φ) + 1 = Module.finrank F (Fin k → F) := by
    have hrank := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (fun a ↦
      ⟨(a * (φ r.rep)⁻¹) • r.rep, by simp [mul_assoc, inv_mul_cancel₀ hφ_r]⟩),
      finrank_top, Module.finrank_self, add_comm] at hrank
    exact hrank
  refine ⟨(LinearMap.ker φ).projectivization, ?_, ?_, ?_, ?_⟩
  · rw [isProjHyperplane_iff, Projectivization.Subspace.submodule.apply_symm_apply]; exact hker_dim
  · rw [Submodule.mem_projectivization_iff_submodule_le, ← rep_mem_iff_submodule_le,
      LinearMap.mem_ker]
    change ψ (Submodule.Quotient.mk p.rep) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).mpr ((hmem_sub p).mp (joinLine_le_iff.mp le_rfl).1),
      map_zero]
  · rw [Submodule.mem_projectivization_iff_submodule_le, ← rep_mem_iff_submodule_le,
      LinearMap.mem_ker]
    change ψ (Submodule.Quotient.mk q.rep) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).mpr ((hmem_sub q).mp (joinLine_le_iff.mp le_rfl).2),
      map_zero]
  · intro hrH
    rw [Submodule.mem_projectivization_iff_submodule_le, ← rep_mem_iff_submodule_le,
      LinearMap.mem_ker] at hrH
    exact hφ_r hrH

private lemma isCollineation_of_preserves_hyperplanes {k : ℕ} {F : Type*} [Field F]
    (α : ℙ F (Fin k → F) ≃ ℙ F (Fin k → F))
    (hmap : ∀ H : Projectivization.Subspace F (Fin k → F), IsProjHyperplane H →
      ∃ H' : Projectivization.Subspace F (Fin k → F),
        IsProjHyperplane H' ∧ ∀ P, P ∈ H' ↔ α.symm P ∈ H)
    (hmap_inv : ∀ H : Projectivization.Subspace F (Fin k → F), IsProjHyperplane H →
      ∃ H' : Projectivization.Subspace F (Fin k → F),
        IsProjHyperplane H' ∧ ∀ P, P ∈ H' ↔ α P ∈ H) :
    IsCollineation α := by
  have half : ∀ (β : ℙ F (Fin k → F) ≃ ℙ F (Fin k → F)),
      (∀ H : Projectivization.Subspace F (Fin k → F), IsProjHyperplane H →
        ∃ H' : Projectivization.Subspace F (Fin k → F),
          IsProjHyperplane H' ∧ ∀ P, P ∈ H' ↔ β.symm P ∈ H) →
      ∀ p q r : ℙ F (Fin k → F), β r ∈ joinLine (β p) (β q) → r ∈ joinLine p q := by
    intro β hβ p q r hmem; by_contra hr
    obtain ⟨H, hH, hp, hq, hrH⟩ := exists_hyperplane_sep_of_notMem_joinLine hr
    obtain ⟨H', _, hH'⟩ := hβ H hH
    have hjoin : joinLine (β p) (β q) ≤ H' :=
      joinLine_le_iff.mpr ⟨(hH' (β p)).mpr (by simpa using hp), (hH' (β q)).mpr (by simpa using hq)⟩
    exact hrH (by simpa using (hH' (β r)).mp (hjoin hmem))
  intro p q r
  exact ⟨fun hr ↦ half α.symm (fun H hH ↦ by simpa using hmap_inv H hH)
    (α p) (α q) (α r) (by simpa using hr), half α hmap p q r⟩

private lemma map_hyperplane_of_mem_simplexIncidenceAut
    {k : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    {σ : Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))}
    (hσ : σ ∈ simplexIncidenceAut k F) :
    ∀ H : Projectivization.Subspace F (Fin k → F), IsProjHyperplane H →
      ∃ H' : Projectivization.Subspace F (Fin k → F),
        IsProjHyperplane H' ∧ ∀ P,
          P ∈ H' ↔ ((lexProjEquiv F k).symm.trans (σ.trans (lexProjEquiv F k))).symm P ∈ H := by
  intro H hH
  rw [simplexIncidenceAut_def, mem_matrixColAutGroup] at hσ
  obtain ⟨τ, hτ⟩ := hσ
  have hk_pos : 0 < k := by
    by_contra hk0; have hk' : k = 0 := by omega
    subst hk'; have hbot : H.submodule = ⊥ := Subsingleton.elim _ _
    rw [isProjHyperplane_iff, hbot, finrank_bot] at hH; simp at hH
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, hu, rfl⟩ := exists_projHyperplane_eq hH
  let i₀ := (lexProjEquiv F (n + 1)).symm (Projectivization.mk F u hu)
  have hmk_u : Projectivization.mk F u hu =
      Projectivization.mk F ((simplexGenMatrix (n + 1) F).col i₀)
        (simplexGenMatrix_col_ne_zero (n + 1) F i₀) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F u ((simplexGenMatrix (n + 1) F).col i₀) hu
    (simplexGenMatrix_col_ne_zero (n + 1) F i₀)).mp hmk_u
  let H' := projHyperplane ((simplexGenMatrix (n + 1) F).col (τ i₀))
    (simplexGenMatrix_col_ne_zero (n + 1) F (τ i₀))
  refine ⟨H', isProjHyperplane_projHyperplane _ _, fun P ↦ ?_⟩
  let j := (lexProjEquiv F (n + 1)).symm P
  have hP : P = Projectivization.mk F ((simplexGenMatrix (n + 1) F).col j)
      (simplexGenMatrix_col_ne_zero (n + 1) F j) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  have haP : ((lexProjEquiv F (n + 1)).symm.trans (σ.trans (lexProjEquiv F (n + 1)))).symm P =
      Projectivization.mk F ((simplexGenMatrix (n + 1) F).col (σ.symm j))
        (simplexGenMatrix_col_ne_zero (n + 1) F (σ.symm j)) := by
    rw [mk_simplexGenMatrix_col]; rfl
  have hτ_eq := congrFun (congrFun hτ i₀) (σ.symm j)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, normalizeMatrix_eq_iff_zero_iff,
    simplexGramMatrix_apply] at hτ_eq
  rw [haP]; conv_lhs => rw [hP]
  simp only [H', mk_mem_projHyperplane_iff, ← hc, Units.smul_def, smul_dotProduct, smul_eq_mul,
    mul_eq_zero_iff_left c.ne_zero]
  exact hτ_eq

/-- For $3 \le k$, $\mathrm{P\Gamma L}_k(F) \to^* \mathrm{Aut}_k$ is surjective. -/
theorem pGammaLToSimplexIncidenceAut_surjective {k : ℕ} (hk : 3 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    Function.Surjective (pGammaLToSimplexIncidenceAut k F) := by
  rintro ⟨σ, hσ⟩
  let α : ℙ F (Fin k → F) ≃ ℙ F (Fin k → F) :=
    (lexProjEquiv F k).symm.trans (σ.trans (lexProjEquiv F k))
  have hinv_map := map_hyperplane_of_mem_simplexIncidenceAut ((simplexIncidenceAut k F).inv_mem hσ)
  have hα : IsCollineation α := isCollineation_of_preserves_hyperplanes α
    (map_hyperplane_of_mem_simplexIncidenceAut hσ) (fun H hH ↦ by
      obtain ⟨H', hH', hmem⟩ := hinv_map H hH
      refine ⟨H', hH', fun P ↦ (hmem P).trans ?_⟩
      have hperm : (σ⁻¹ : Equiv.Perm _).symm = σ := Equiv.symm_symm σ
      simp [α, hperm])
  obtain ⟨γ, hγ⟩ := pGammaLToCollineation_surjective hk F ⟨α, hα⟩
  refine ⟨γ, Subtype.ext (Equiv.ext fun u ↦ ?_)⟩
  have hP := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hγ)) (lexProjEquiv F k u)
  simp only [pGammaLToCollineation_apply, α, Equiv.trans_apply, Equiv.symm_apply_apply] at hP
  rw [pGammaLToSimplexIncidenceAut_apply, hP, Equiv.symm_apply_apply]

/-- **Isomorphism $\mathrm{P\Gamma L}_k(q) \simeq^* \mathrm{Aut}_k$** (`main.tex` line 323): for
$3 \le k$ ($\dim \mathrm{PG}(k-1, q) \ge 2$), the collineation group $\mathrm{P\Gamma L}_k(F)$ is
isomorphic as a group to $\mathrm{Aut}_k = \mathrm{Aut}(\mathcal{N}(A_k))$. -/
noncomputable def pGammaLMulEquivSimplexIncidenceAut {k : ℕ} (hk : 3 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    PGammaL k F ≃* simplexIncidenceAut k F :=
  MulEquiv.ofBijective (pGammaLToSimplexIncidenceAut k F)
    ⟨pGammaLToSimplexIncidenceAut_injective (by omega) F,
      pGammaLToSimplexIncidenceAut_surjective hk F⟩

@[simp] theorem pGammaLMulEquivSimplexIncidenceAut_apply {k : ℕ} (hk : 3 ≤ k)
    (F : Type*) [Field F] [Fintype F] [LinearOrder F]
    (γ : PGammaL k F) (u : Fin (qarySimplexLength (Fintype.card F) k)) :
    (pGammaLMulEquivSimplexIncidenceAut hk F γ :
      Equiv.Perm (Fin (qarySimplexLength (Fintype.card F) k))) u =
      (lexProjEquiv F k).symm (γ • lexProjEquiv F k u) := rfl

private lemma exists_orth_index_dim_two {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (i : Fin (qarySimplexLength (Fintype.card F) 2)) :
    ∃ j₀ : Fin (qarySimplexLength (Fintype.card F) 2),
      normalizeMatrix (simplexGramMatrix 2 F) i j₀ = 0 := by
  let u := (simplexGenMatrix 2 F).col i
  have hu : u ≠ 0 := simplexGenMatrix_col_ne_zero 2 F i
  let v : Fin 2 → F := ![u 1, -u 0]
  have hv : v ≠ 0 := fun h0 ↦ hu (funext (Fin.forall_fin_two.mpr
    ⟨by simpa [v] using congrFun h0 1, by simpa [v] using congrFun h0 0⟩))
  let j₀ := (lexProjEquiv F 2).symm (Projectivization.mk F v hv)
  have hmk : Projectivization.mk F v hv =
      Projectivization.mk F ((simplexGenMatrix 2 F).col j₀)
        (simplexGenMatrix_col_ne_zero 2 F j₀) := by
    rw [mk_simplexGenMatrix_col, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F v ((simplexGenMatrix 2 F).col j₀) hv
    (simplexGenMatrix_col_ne_zero 2 F j₀)).mp hmk
  refine ⟨j₀, ?_⟩
  rw [normalizeMatrix_eq_zero_iff, simplexGramMatrix_apply]
  have hdot : u ⬝ᵥ v = 0 := by simp [u, v, dotProduct, Fin.sum_univ_two]; ring
  have hdot2 := congrArg (u ⬝ᵥ ·) hc
  rw [Units.smul_def, dotProduct_smul, smul_eq_mul, hdot, mul_eq_zero] at hdot2
  exact hdot2.resolve_left c.ne_zero

private lemma orth_dim_two_proportional {F : Type*} [Field F]
    {u w₀ w : Fin 2 → F} (hu : u ≠ 0) (hw₀ : w₀ ≠ 0) (hw : w ≠ 0)
    (h0 : u ⬝ᵥ w₀ = 0) (h1 : u ⬝ᵥ w = 0) :
    ∃ d : Fˣ, (d : F) • w₀ = w := by
  rw [dotProduct, Fin.sum_univ_two] at h0 h1
  have hdet : w₀ 0 * w 1 - w₀ 1 * w 0 = 0 := by
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := fun h ↦ hu (funext (Fin.forall_fin_two.mpr ⟨hu0, h⟩))
      have hw01 : w₀ 1 = 0 := mul_left_cancel₀ hu1 (by linear_combination h0 - hu0 * w₀ 0)
      have hw1 : w 1 = 0 := mul_left_cancel₀ hu1 (by linear_combination h1 - hu0 * w 0)
      simp [hw01, hw1]
    · exact mul_left_cancel₀ hu0 (by linear_combination w 1 * h0 - w₀ 1 * h1)
  by_cases hw00 : w₀ 0 = 0
  · have hw01 : w₀ 1 ≠ 0 := fun h ↦ hw₀ (funext (Fin.forall_fin_two.mpr ⟨hw00, h⟩))
    have hw0_eq : w 0 = 0 := mul_left_cancel₀ hw01 (by linear_combination -hdet + hw00 * w 1)
    have hw1 : w 1 ≠ 0 := fun h ↦ hw (funext (Fin.forall_fin_two.mpr ⟨hw0_eq, h⟩))
    refine ⟨Units.mk0 (w 1 * (w₀ 1)⁻¹) (mul_ne_zero hw1 (inv_ne_zero hw01)),
      funext (Fin.forall_fin_two.mpr ⟨by simp [hw00, hw0_eq],
        by simp [mul_assoc, inv_mul_cancel₀ hw01]⟩)⟩
  · have hw0_ne : w 0 ≠ 0 := fun h ↦ hw (funext (Fin.forall_fin_two.mpr
      ⟨h, by simp only [Pi.zero_apply]
             exact mul_left_cancel₀ hw00 (by linear_combination hdet + w₀ 1 * h)⟩))
    refine ⟨Units.mk0 (w 0 * (w₀ 0)⁻¹) (mul_ne_zero hw0_ne (inv_ne_zero hw00)),
      funext (Fin.forall_fin_two.mpr ⟨by simp [mul_assoc, inv_mul_cancel₀ hw00],
        by
          apply mul_left_cancel₀ hw00
          simp only [Pi.smul_apply, Units.val_mk0, smul_eq_mul]
          calc w₀ 0 * (w 0 * (w₀ 0)⁻¹ * w₀ 1)
              = w 0 * (w₀ 0 * (w₀ 0)⁻¹) * w₀ 1 := by ring
            _ = w 0 * 1 * w₀ 1 := by rw [mul_inv_cancel₀ hw00]
            _ = w₀ 0 * w 1 := by linear_combination -hdet⟩)⟩

private lemma unique_zero_col_of_dim_two {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (i : Fin (qarySimplexLength (Fintype.card F) 2)) :
    ∃! j : Fin (qarySimplexLength (Fintype.card F) 2),
      normalizeMatrix (simplexGramMatrix 2 F) i j = 0 := by
  obtain ⟨j₀, hj₀⟩ := exists_orth_index_dim_two (F := F) i
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  dsimp only at hj
  rw [normalizeMatrix_eq_zero_iff, simplexGramMatrix_apply] at hj hj₀
  obtain ⟨d, hd⟩ := orth_dim_two_proportional (simplexGenMatrix_col_ne_zero 2 F i)
    (simplexGenMatrix_col_ne_zero 2 F j₀) (simplexGenMatrix_col_ne_zero 2 F j) hj₀ hj
  have hmk_j : Projectivization.mk F ((simplexGenMatrix 2 F).col j)
      (simplexGenMatrix_col_ne_zero 2 F j) =
      Projectivization.mk F ((simplexGenMatrix 2 F).col j₀)
      (simplexGenMatrix_col_ne_zero 2 F j₀) :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨d, hd⟩
  rw [mk_simplexGenMatrix_col, mk_simplexGenMatrix_col] at hmk_j
  exact (lexProjEquiv F 2).injective hmk_j

/-- For $k = 2$ (the projective line $\mathrm{PG}(1, q)$), every column permutation preserves the
rows of $\mathcal{N}(A_2)$, so $\mathrm{Aut}_2 = S_{q+1}$. -/
theorem simplexIncidenceAut_dim_two_eq_top
    (F : Type*) [Field F] [Fintype F] [LinearOrder F] :
    simplexIncidenceAut 2 F = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rw [simplexIncidenceAut_def,
    mem_matrixColAutGroup_iff_preserves_rows (injective_row_normalizeMatrix_simplexGramMatrix 2 F)]
  intro i
  obtain ⟨j₀, hj₀, huniq⟩ := unique_zero_col_of_dim_two (F := F) i
  obtain ⟨i', hi'⟩ := exists_orth_index_dim_two (F := F) (σ.symm j₀)
  have hi'_symm : normalizeMatrix (simplexGramMatrix 2 F) i' (σ.symm j₀) = 0 := by
    rwa [normalizeMatrix_eq_zero_iff, simplexGramMatrix_apply, dotProduct_comm,
      ← simplexGramMatrix_apply, ← normalizeMatrix_eq_zero_iff]
  obtain ⟨j₁, hj₁, huniq'⟩ := unique_zero_col_of_dim_two (F := F) i'
  have hj_eq : σ.symm j₀ = j₁ := huniq' (σ.symm j₀) hi'_symm
  refine ⟨i', funext fun j ↦ ?_⟩
  by_cases hj : σ j = j₀
  · have h1 : σ.symm j₀ = j := (Equiv.symm_apply_eq σ).mpr hj.symm
    change normalizeMatrix (simplexGramMatrix 2 F) i (σ j) =
      normalizeMatrix (simplexGramMatrix 2 F) i' j
    rw [hj, hj₀, ← h1, hj_eq, hj₁]
  · have h1 : normalizeMatrix (simplexGramMatrix 2 F) i (σ j) = 1 :=
      (normalizeMatrix_eq_one_iff _ _ _).mpr fun h0 ↦
        hj (huniq (σ j) ((normalizeMatrix_eq_zero_iff _ _ _).mpr h0))
    have hj' : j ≠ j₁ := fun h ↦ hj (by rw [h, ← hj_eq, Equiv.apply_symm_apply])
    have h2 : normalizeMatrix (simplexGramMatrix 2 F) i' j = 1 :=
      (normalizeMatrix_eq_one_iff _ _ _).mpr fun h0 ↦
        hj' (huniq' j ((normalizeMatrix_eq_zero_iff _ _ _).mpr h0))
    exact h1.trans h2.symm

/-- **Dimension sharpness counterexample for $\mathrm{Aut}_k \simeq \mathrm{P\Gamma L}_k(q)$**:
for $k = 2$ and $F = \mathbb{F}_5$, $\mathrm{Aut}_2 \cong S_6$ has order $720$, whereas
$\mathrm{P\Gamma L}_2(\mathbb{F}_5)$ has order at most $625 < 720$, so the two groups are not
isomorphic. -/
theorem erratum_autSimplexIncidence_ne_pGammaL_dim_two :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := zmodLinearOrder 5
    Nat.card (simplexIncidenceAut 2 (ZMod 5)) = 720 ∧
      ¬ Nonempty (simplexIncidenceAut 2 (ZMod 5) ≃* PGammaL 2 (ZMod 5)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ := zmodLinearOrder 5
  have hcardA : Nat.card (simplexIncidenceAut 2 (ZMod 5)) = 720 := by
    rw [simplexIncidenceAut_dim_two_eq_top, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin,
      (by rw [ZMod.card, qarySimplexLength_def, Finset.sum_range_succ,
          Finset.sum_range_succ]; simp : qarySimplexLength (Fintype.card (ZMod 5)) 2 = 6)]
    decide
  refine ⟨hcardA, fun ⟨φ⟩ ↦ ?_⟩
  have hgl_le : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)) ≤ 625 := by
    refine (Fintype.card_le_of_injective
      (fun A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) ↦ A.1) Units.val_injective).trans ?_
    change Fintype.card (Fin 2 → Fin 2 → ZMod 5) ≤ 625
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide
  have haut_sub : Subsingleton (ZMod 5 ≃+* ZMod 5) :=
    ⟨fun f g ↦ RingEquiv.ext fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, ← RingEquiv.coe_toRingHom,
        ← RingEquiv.coe_toRingHom, map_natCast, map_natCast]⟩
  have hsurj : Function.Surjective (Matrix.ProjGenLinGroup.mk :
      Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) → Matrix.ProjGenLinGroup (Fin 2) (ZMod 5)) :=
    fun g ↦ by induction g using Matrix.ProjGenLinGroup.induction_on with | mk A => exact ⟨A, rfl⟩
  let _ : Fintype (Matrix.ProjGenLinGroup (Fin 2) (ZMod 5)) := Fintype.ofSurjective _ hsurj
  have hpgl_le : Fintype.card (Matrix.ProjGenLinGroup (Fin 2) (ZMod 5)) ≤ 625 :=
    (Fintype.card_le_of_surjective _ hsurj).trans hgl_le
  have hinj : Function.Injective (fun γ : PGammaL 2 (ZMod 5) ↦ (γ.1, γ.2)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl
  let _ : Fintype (ZMod 5 ≃+* ZMod 5) := Fintype.ofSubsingleton (RingEquiv.refl (ZMod 5))
  let _ : Unique (ZMod 5 ≃+* ZMod 5) :=
    ⟨⟨RingEquiv.refl _⟩, fun f ↦ Subsingleton.elim f _⟩
  let _ : Fintype (PGammaL 2 (ZMod 5)) := Fintype.ofInjective _ hinj
  have hpgammal_le : Fintype.card (PGammaL 2 (ZMod 5)) ≤ 625 :=
    (Fintype.card_le_of_injective _ hinj).trans
      (by simp [Fintype.card_prod, Fintype.card_unique, hpgl_le])
  let _ : Fintype (simplexIncidenceAut 2 (ZMod 5)) := Subtype.fintype _
  have heq : Fintype.card (simplexIncidenceAut 2 (ZMod 5)) =
      Fintype.card (PGammaL 2 (ZMod 5)) := Fintype.card_congr φ.toEquiv
  rw [Nat.card_eq_fintype_card] at hcardA
  omega

end AutIsomorphismSection

end Papers.arxiv_2202_02086
