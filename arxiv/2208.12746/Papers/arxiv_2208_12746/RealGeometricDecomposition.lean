module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristobal Arratia, "A geometric
   decomposition of real diagonalizable matrices with complex eigenvalues", arXiv:2208.12746
   (v1), https://arxiv.org/abs/2208.12746v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12746.ComplexEigenComponent

/-!
# Full Real Geometric Decomposition of Diagonalizable Matrices

This module formalizes the complete real, coordinate-free decomposition of a real
diagonalizable matrix $M \in \mathbb{R}^{n \times n}$ from Section "Real Decomposition with
Complex Eigenvalues" (as well as the real canonical block form from Section "Matrix
Diagonalization") of Cristobal Arratia, *A geometric decomposition of real diagonalizable
matrices with complex eigenvalues* (`arXiv:2208.12746v1`).

## Main declarations

- `Papers.arxiv_2208_12746.realGeometricDecomposition`: the real decomposition
  $M = \sum_{i=1}^j \alpha_i \frac{\mathbf{a}_i \mathbf{c}_i^T}{\mathbf{c}_i \cdot \mathbf{a}_i}
  + \sum_{r=1}^k M_{\lambda_r}$.
- `Papers.arxiv_2208_12746.realGeometricDecomposition_eq_of_biorthogonal`: exact recovery of
  $M$ from a complete biorthogonal system of $j$ real eigenpairs and $k$ complex conjugate
  eigenpairs ($j + 2k = n$).
- `Papers.arxiv_2208_12746.realCanonicalFormMatrix`,
  `Papers.arxiv_2208_12746.realEigenBasisMatrix`, and
  `Papers.arxiv_2208_12746.mul_realEigenBasisMatrix_eq_mul_realCanonicalFormMatrix`: real
  block-diagonal canonical form with $1 \times 1$ real blocks and $2 \times 2$ rotation-scaling
  blocks.
- `Papers.arxiv_2208_12746.example_nonnormal_fin2_decomposition`: explicit non-normal
  $2 \times 2$ real matrix witness recovering $M$ from its geometric eigenpair operator.

## Source correspondence

- `draftArXiv1.tex`:
  - Eq. (3) (lines 65–77): `realCanonicalFormMatrix`, `realEigenBasisMatrix`,
    `exists_inv_realEigenBasisMatrix`, `mul_realEigenBasisMatrix_eq_mul_realCanonicalFormMatrix`.
  - Eq. (15) (lines 238–243): `realGeometricDecomposition`, `realGeometricDecomposition_mulVec`,
    `realGeometricDecomposition_eq_of_biorthogonal`, `example_nonnormal_fin2_decomposition`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_12746

open scoped Matrix

public section

section FullDecomposition

variable {n : Type*} [Fintype n]

/-- The real geometric decomposition of a real matrix into `j` rank-one real-eigenvalue
components and `k` two-dimensional complex-conjugate eigenpair operators $M_{\lambda_r}$:
`∑ i : Fin j, (α i / (c i ⬝ᵥ a i)) • vecMulVec (a i) (c i) +
  ∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r)`. -/
noncomputable def realGeometricDecomposition {j k : ℕ}
    (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
    (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)) : Matrix n n ℝ :=
  (∑ i : Fin j, (α i / (c i ⬝ᵥ a i)) • Matrix.vecMulVec (a i) (c i)) +
    (∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r))

/-- Defining equation for `realGeometricDecomposition`. -/
theorem realGeometricDecomposition_def {j k : ℕ}
    (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
    (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)) :
    realGeometricDecomposition α a c σ ω b p d q =
      (∑ i : Fin j, (α i / (c i ⬝ᵥ a i)) • Matrix.vecMulVec (a i) (c i)) +
        (∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r)) := by
  unfold realGeometricDecomposition
  rfl

@[simp]
theorem realGeometricDecomposition_apply {j k : ℕ}
    (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
    (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)) (row col : n) :
    realGeometricDecomposition α a c σ ω b p d q row col =
      (∑ i : Fin j, (α i / (c i ⬝ᵥ a i)) * (a i row * c i col)) +
        (∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r) row col) := by
  simp [realGeometricDecomposition_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- Action of `realGeometricDecomposition` on a real column vector `x : n → ℝ`. -/
theorem realGeometricDecomposition_mulVec {j k : ℕ}
    (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
    (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)) (x : n → ℝ) :
    realGeometricDecomposition α a c σ ω b p d q *ᵥ x =
      (∑ i : Fin j, ((α i / (c i ⬝ᵥ a i)) * (c i ⬝ᵥ x)) • a i) +
        (∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r) *ᵥ x) := by
  ext row
  simp only [realGeometricDecomposition_def, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Exact recovery theorem: if `M : Matrix n n ℝ` has `j` real eigenpairs `(α_i, a_i, c_i)` and
`k` complex conjugate eigenpairs `(σ_r ± i ω_r, b_r ± i p_r, d_r ± i q_r)` with `j + 2k = |n|`
whose right vectors `{a_i} ∪ {b_r} ∪ {p_r}` are `ℝ`-linearly independent and satisfy the
biorthogonality relations, then `M = realGeometricDecomposition α a c σ ω b p d q`. -/
theorem realGeometricDecomposition_eq_of_biorthogonal {j k : ℕ}
    (M : Matrix n n ℝ)
    (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
    (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ))
    (hcard : j + 2 * k = Fintype.card n)
    (hli : LinearIndependent ℝ (Sum.elim a (Sum.elim b p)))
    (ha_right : ∀ i, M *ᵥ a i = α i • a i)
    (hbp_right : ∀ r, M *ᵥ b r = σ r • b r - ω r • p r ∧ M *ᵥ p r = σ r • p r + ω r • b r)
    (hca_ortho : ∀ i i', i ≠ i' → c i ⬝ᵥ a i' = 0)
    (hca_diag : ∀ i, c i ⬝ᵥ a i ≠ 0)
    (hcbp_ortho : ∀ i r, c i ⬝ᵥ b r = 0 ∧ c i ⬝ᵥ p r = 0)
    (hdqa_ortho : ∀ r i, d r ⬝ᵥ a i = 0 ∧ q r ⬝ᵥ a i = 0)
    (hdqbp_cross : ∀ r s, r ≠ s →
      d r ⬝ᵥ b s = 0 ∧ q r ⬝ᵥ p s = 0 ∧ q r ⬝ᵥ b s = 0 ∧ d r ⬝ᵥ p s = 0)
    (hdqbp_self : ∀ r, d r ⬝ᵥ b r = q r ⬝ᵥ p r ∧ q r ⬝ᵥ b r = -(d r ⬝ᵥ p r))
    (hν : ∀ r, complexPairNorm (b r) (d r) (q r) ≠ 0) :
    M = realGeometricDecomposition α a c σ ω b p d q := by
  classical
  by_cases hne : Nonempty n
  · set D : Matrix n n ℝ := realGeometricDecomposition α a c σ ω b p d q
    set v : Fin j ⊕ (Fin k ⊕ Fin k) → (n → ℝ) := Sum.elim a (Sum.elim b p)
    have hfinrank : Fintype.card (Fin j ⊕ (Fin k ⊕ Fin k)) = Module.finrank ℝ (n → ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_pi]
      omega
    have hpos : 0 < Fintype.card (Fin j ⊕ (Fin k ⊕ Fin k)) := by
      rw [hfinrank, Module.finrank_pi]
      exact Fintype.card_pos_iff.mpr hne
    have : Nonempty (Fin j ⊕ (Fin k ⊕ Fin k)) := Fintype.card_pos_iff.mp hpos
    have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank hfinrank
    have hv_basis : ∀ idx : Fin j ⊕ (Fin k ⊕ Fin k), M *ᵥ v idx = D *ᵥ v idx := by
      intro idx
      rcases idx with i | (r | r)
      · simp only [v, Sum.elim_inl, ha_right]
        rw [realGeometricDecomposition_mulVec]
        have hsum1 : (∑ i' : Fin j, ((α i' / (c i' ⬝ᵥ a i')) * (c i' ⬝ᵥ a i)) • a i') =
            α i • a i := by
          rw [Finset.sum_eq_single i]
          · rw [div_mul_cancel₀ _ (hca_diag i)]
          · intro i' _ hne'
            rw [hca_ortho i' i hne', mul_zero, zero_smul]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        have hsum2 : (∑ r : Fin k,
            complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r) *ᵥ a i) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          exact complexEigenComponent_mulVec_eq_zero_of_ortho (σ r) (ω r) (b r) (p r) (d r) (q r)
            (a i) (hdqa_ortho r i).1 (hdqa_ortho r i).2
        rw [hsum1, hsum2, add_zero]
      · simp only [v, Sum.elim_inr, Sum.elim_inl, (hbp_right r).1]
        rw [realGeometricDecomposition_mulVec]
        have hsum1 : (∑ i : Fin j, ((α i / (c i ⬝ᵥ a i)) * (c i ⬝ᵥ b r)) • a i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [(hcbp_ortho i r).1, mul_zero, zero_smul]
        have hsum2 : (∑ s : Fin k,
            complexEigenComponent (σ s) (ω s) (b s) (p s) (d s) (q s) *ᵥ b r) =
            σ r • b r - ω r • p r := by
          rw [Finset.sum_eq_single r]
          · exact complexEigenComponent_mulVec_real (σ r) (ω r)
              (hdqbp_self r).1 (hdqbp_self r).2 (hν r)
          · intro s _ hne'
            exact complexEigenComponent_mulVec_eq_zero_of_ortho (σ s) (ω s) (b s) (p s) (d s) (q s)
              (b r) (hdqbp_cross s r hne').1 (hdqbp_cross s r hne').2.2.1
          · intro hr
            exact absurd (Finset.mem_univ r) hr
        rw [hsum1, hsum2, zero_add]
      · simp only [v, Sum.elim_inr, Sum.elim_inr, (hbp_right r).2]
        rw [realGeometricDecomposition_mulVec]
        have hsum1 : (∑ i : Fin j, ((α i / (c i ⬝ᵥ a i)) * (c i ⬝ᵥ p r)) • a i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [(hcbp_ortho i r).2, mul_zero, zero_smul]
        have hsum2 : (∑ s : Fin k,
            complexEigenComponent (σ s) (ω s) (b s) (p s) (d s) (q s) *ᵥ p r) =
            σ r • p r + ω r • b r := by
          rw [Finset.sum_eq_single r]
          · exact complexEigenComponent_mulVec_imag (σ r) (ω r)
              (hdqbp_self r).1 (hdqbp_self r).2 (hν r)
          · intro s _ hne'
            exact complexEigenComponent_mulVec_eq_zero_of_ortho (σ s) (ω s) (b s) (p s) (d s) (q s)
              (p r) (hdqbp_cross s r hne').2.2.2 (hdqbp_cross s r hne').2.1
          · intro hr
            exact absurd (Finset.mem_univ r) hr
        rw [hsum1, hsum2, zero_add]
    have hall : ∀ x : n → ℝ, M *ᵥ x = D *ᵥ x := by
      intro x
      have hx : x ∈ Submodule.span ℝ (Set.range v) := by
        rw [hspan_top]
        trivial
      refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_)
        (fun c y _ hy => ?_) hx
      · rcases hy with ⟨idx, rfl⟩
        exact hv_basis idx
      · simp
      · rw [Matrix.mulVec_add, Matrix.mulVec_add, hy, hz]
      · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hy]
    ext row col
    have hcol := congr_fun (hall (Pi.single col 1)) row
    simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using hcol
  · ext row
    exact False.elim (hne ⟨row⟩)

/-- Real block-diagonal canonical matrix `Λ_ℝ` with `1 × 1` diagonal entries `α i` and
`2 × 2` blocks `[[σ r, ω r], [-ω r, σ r]]`. -/
def realCanonicalFormMatrix {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) :
    Matrix (Fin j ⊕ (Fin k × Fin 2)) (Fin j ⊕ (Fin k × Fin 2)) ℝ :=
  fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl i' => by
        classical
        exact if i = i' then α i else 0
    | Sum.inr (r₁, t₁), Sum.inr (r₂, t₂) => by
        classical
        exact if r₁ = r₂ then realCanonicalBlock (σ r₁) (ω r₁) t₁ t₂ else 0
    | _, _ => 0

/-- Defining equation for `realCanonicalFormMatrix`. -/
theorem realCanonicalFormMatrix_def {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) (r c : Fin j ⊕ (Fin k × Fin 2)) :
    realCanonicalFormMatrix α σ ω r c =
      match r, c with
      | Sum.inl i, Sum.inl i' => by
          classical
          exact if i = i' then α i else 0
      | Sum.inr (r₁, t₁), Sum.inr (r₂, t₂) => by
          classical
          exact if r₁ = r₂ then realCanonicalBlock (σ r₁) (ω r₁) t₁ t₂ else 0
      | _, _ => 0 := by
  unfold realCanonicalFormMatrix
  rfl

@[simp]
theorem realCanonicalFormMatrix_inl_inl {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) (i i' : Fin j) :
    realCanonicalFormMatrix α σ ω (Sum.inl i) (Sum.inl i') =
      if i = i' then α i else 0 := by
  classical
  simp [realCanonicalFormMatrix_def]

@[simp]
theorem realCanonicalFormMatrix_inr_inr {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) (r₁ r₂ : Fin k) (t₁ t₂ : Fin 2) :
    realCanonicalFormMatrix α σ ω (Sum.inr (r₁, t₁)) (Sum.inr (r₂, t₂)) =
      if r₁ = r₂ then realCanonicalBlock (σ r₁) (ω r₁) t₁ t₂ else 0 := by
  classical
  simp [realCanonicalFormMatrix_def]

@[simp]
theorem realCanonicalFormMatrix_inl_inr {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) (i : Fin j) (p : Fin k × Fin 2) :
    realCanonicalFormMatrix α σ ω (Sum.inl i) (Sum.inr p) = 0 := by
  simp [realCanonicalFormMatrix_def]

@[simp]
theorem realCanonicalFormMatrix_inr_inl {j k : ℕ}
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ) (p : Fin k × Fin 2) (i : Fin j) :
    realCanonicalFormMatrix α σ ω (Sum.inr p) (Sum.inl i) = 0 := by
  simp [realCanonicalFormMatrix_def]

/-- Real change-of-basis matrix `B_ℝ` whose columns are the real eigenvectors `a i` followed by
the real and imaginary parts `b r`, `p r` of the complex eigenvectors. -/
def realEigenBasisMatrix {j k : ℕ}
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ)) :
    Matrix n (Fin j ⊕ (Fin k × Fin 2)) ℝ :=
  fun row col =>
    match col with
    | Sum.inl i => a i row
    | Sum.inr (r, ⟨0, _⟩) => b r row
    | Sum.inr (r, ⟨1, _⟩) => p r row

omit [Fintype n] in
/-- Defining equation for `realEigenBasisMatrix`. -/
theorem realEigenBasisMatrix_def {j k : ℕ}
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ))
    (row : n) (col : Fin j ⊕ (Fin k × Fin 2)) :
    realEigenBasisMatrix a b p row col =
      match col with
      | Sum.inl i => a i row
      | Sum.inr (r, ⟨0, _⟩) => b r row
      | Sum.inr (r, ⟨1, _⟩) => p r row := by
  unfold realEigenBasisMatrix
  rfl

omit [Fintype n] in
@[simp]
theorem realEigenBasisMatrix_inl {j k : ℕ}
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ)) (row : n) (i : Fin j) :
    realEigenBasisMatrix a b p row (Sum.inl i) = a i row := by
  simp [realEigenBasisMatrix_def]

omit [Fintype n] in
@[simp]
theorem realEigenBasisMatrix_inr_zero {j k : ℕ}
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ)) (row : n) (r : Fin k) :
    realEigenBasisMatrix a b p row (Sum.inr (r, 0)) = b r row := by
  simp [realEigenBasisMatrix_def]

omit [Fintype n] in
@[simp]
theorem realEigenBasisMatrix_inr_one {j k : ℕ}
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ)) (row : n) (r : Fin k) :
    realEigenBasisMatrix a b p row (Sum.inr (r, 1)) = p r row := by
  simp [realEigenBasisMatrix_def]

/-- When `{a_i} ∪ {b_r} ∪ {p_r}` is `ℝ`-linearly independent with `j + 2 * k = Fintype.card n`,
the real change-of-basis matrix `realEigenBasisMatrix a b p` is two-sided invertible. -/
theorem exists_inv_realEigenBasisMatrix [DecidableEq n] {j k : ℕ}
    {a : Fin j → (n → ℝ)} {b p : Fin k → (n → ℝ)}
    (hcard : j + 2 * k = Fintype.card n)
    (hli : LinearIndependent ℝ (Sum.elim a (Sum.elim b p))) :
    ∃ B_inv : Matrix (Fin j ⊕ (Fin k × Fin 2)) n ℝ,
      B_inv * realEigenBasisMatrix a b p = 1 ∧
      realEigenBasisMatrix a b p * B_inv = 1 := by
  classical
  by_cases hne : Nonempty n
  · let e : (Fin j ⊕ (Fin k × Fin 2)) ≃ (Fin j ⊕ (Fin k ⊕ Fin k)) :=
      Equiv.sumCongr (Equiv.refl _)
        { toFun := fun ⟨r, t⟩ => if t = 0 then Sum.inl r else Sum.inr r
          invFun := Sum.elim (fun r => (r, 0)) (fun r => (r, 1))
          left_inv := by
            rintro ⟨r, t⟩
            fin_cases t <;> rfl
          right_inv := by
            rintro (r | r) <;> rfl }
    have hcols : LinearIndependent ℝ (realEigenBasisMatrix a b p).transpose := by
      have hcomp : (realEigenBasisMatrix a b p).transpose =
          (Sum.elim a (Sum.elim b p)) ∘ e := by
        ext col row
        rcases col with i | ⟨r, t⟩
        · rfl
        · fin_cases t <;> rfl
      rw [hcomp]
      exact hli.comp e e.injective
    have hfinrank : Fintype.card (Fin j ⊕ (Fin k × Fin 2)) = Module.finrank ℝ (n → ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Module.finrank_pi]
      omega
    have hpos : 0 < Fintype.card (Fin j ⊕ (Fin k × Fin 2)) := by
      rw [hfinrank, Module.finrank_pi]
      exact Fintype.card_pos_iff.mpr hne
    have : Nonempty (Fin j ⊕ (Fin k × Fin 2)) := Fintype.card_pos_iff.mp hpos
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (realEigenBasisMatrix a b p).transpose) := by
      rw [hcols.span_eq_top_of_card_eq_finrank hfinrank]
    let B_basis : Module.Basis (Fin j ⊕ (Fin k × Fin 2)) ℝ (n → ℝ) :=
      Module.Basis.mk hcols hspan
    have hB_apply : ∀ col row, B_basis col row = realEigenBasisMatrix a b p row col :=
      fun col row => congr_fun (congr_fun (Module.Basis.coe_mk hcols hspan) col) row
    let B_inv : Matrix (Fin j ⊕ (Fin k × Fin 2)) n ℝ :=
      LinearMap.toMatrix' B_basis.equivFun.toLinearMap
    refine ⟨B_inv, ?_, ?_⟩
    · ext col₁ col₂
      have h1 := congr_fun
        (LinearMap.toMatrix'_mulVec B_basis.equivFun.toLinearMap (B_basis col₂)) col₁
      simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_apply] at h1
      simpa [B_inv, hB_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, eq_comm] using h1
    · ext row₁ row₂
      have hsum := congr_fun (B_basis.sum_equivFun (Pi.single row₂ 1)) row₁
      have hmul : (realEigenBasisMatrix a b p * B_inv) row₁ row₂ =
          ∑ col, B_basis.equivFun (Pi.single row₂ 1) col * realEigenBasisMatrix a b p row₁ col := by
        simp only [Matrix.mul_apply, B_inv, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [mul_comm]
      rw [hmul]
      simpa [hB_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hsum
  · refine ⟨0, ?_, ?_⟩
    · ext col
      have hcard0 : Fintype.card (Fin j ⊕ (Fin k × Fin 2)) = 0 := by
        have h1 : Fintype.card n = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun r => hne ⟨r⟩⟩
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        omega
      exact False.elim (Fintype.card_eq_zero_iff.mp hcard0 |>.false col)
    · ext row
      exact False.elim (hne ⟨row⟩)

/-- Matrix equation `M * B_ℝ = B_ℝ * Λ_ℝ` for the real canonical form. -/
theorem mul_realEigenBasisMatrix_eq_mul_realCanonicalFormMatrix {j k : ℕ}
    (M : Matrix n n ℝ)
    (α : Fin j → ℝ) (σ ω : Fin k → ℝ)
    (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ))
    (ha : ∀ i, M *ᵥ a i = α i • a i)
    (hbp : ∀ r, M *ᵥ b r = σ r • b r - ω r • p r ∧ M *ᵥ p r = σ r • p r + ω r • b r) :
    M * realEigenBasisMatrix a b p =
      realEigenBasisMatrix a b p * realCanonicalFormMatrix α σ ω := by
  classical
  ext row col
  rcases col with i | ⟨r, t⟩
  · have hai := congr_fun (ha i) row
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, realEigenBasisMatrix,
      realCanonicalFormMatrix, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul] at hai ⊢
    linarith
  · fin_cases t
    · have hbi := congr_fun (hbp r).1 row
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, realEigenBasisMatrix,
        realCanonicalFormMatrix, mul_zero, Finset.sum_const_zero, zero_add,
        Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hbi ⊢
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [Fin.sum_univ_two, realCanonicalBlock_def]
        linarith
      · intro r' _ hne
        simp [hne]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    · have hpi := congr_fun (hbp r).2 row
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, realEigenBasisMatrix,
        realCanonicalFormMatrix, mul_zero, Finset.sum_const_zero, zero_add,
        Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hpi ⊢
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [Fin.sum_univ_two, realCanonicalBlock_def]
        linarith
      · intro r' _ hne
        simp [hne]
      · intro hr
        exact absurd (Finset.mem_univ r) hr

/-- Concrete non-normal $2 \times 2$ benchmark witness: the real matrix
$M = \begin{pmatrix} 2 & -5 \\ 1 & -2 \end{pmatrix}$ satisfies $M M^T \neq M^T M$, has complex
conjugate eigenvalues $\pm i$ ($\sigma = 0, \omega = 1$), right eigenvector
$b + i p = (2, 1)^T + i (1, 0)^T$, and left eigenvector $d + i q = (1, -2)^T + i (0, -1)^T$ with
$\nu = 1$, and equals its real geometric decomposition `realGeometricDecomposition`
(`j = 0, k = 1`). -/
theorem example_nonnormal_fin2_decomposition :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -5], ![1, -2]]
    let b : Fin 2 → ℝ := ![2, 1]
    let p : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![1, -2]
    let q : Fin 2 → ℝ := ![0, -1]
    M * Mᵀ ≠ Mᵀ * M ∧
      complexPairNorm b d q = 1 ∧
      M = realGeometricDecomposition (j := 0) (k := 1)
        Fin.elim0 Fin.elim0 Fin.elim0
        (fun _ => 0) (fun _ => 1) (fun _ => b) (fun _ => p) (fun _ => d) (fun _ => q) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    linarith
  · simp [complexPairNorm_def, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realGeometricDecomposition_apply, complexEigenComponent_def, complexPairNorm_def,
        outerWedge_apply, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two];
      norm_num

end FullDecomposition

end

end Papers.arxiv_2208_12746
