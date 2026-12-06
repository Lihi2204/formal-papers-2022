module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03893.ElementAssembly

/-!
# Matrix Assembly Extensions: Multi-Type Meshes, Isoparametric Elements, Anisotropy, and Symmetry

Formalization in Lean 4 under standard Lean axioms of the Section 7 matrix assembly extensions from
Yannis Voet, *On the fast assemblage of finite element matrices with application to nonlinear heat
transfer problems* (`arXiv:2204.03893v2`, Section 7):

1. **Multi-type element meshes**: splitting global assembly across heterogeneous element submeshes
   via `assembleGlobal_sum_elim` and block-diagonal padding via `assembleGlobal_sum_fromBlocks`.
2. **Isoparametric element mappings**: quadrature-dependent Jacobian determinants and metric tensors
   (`isoparametricMassCols`, `isoparametricCondCols`) with unchanged basis matrices `Q_m`, `Q_c`.
3. **Anisotropic conductivity tensors**: exact affine pullback
   (`exactAnisoLocalConductivityMatrix_affineElemMap`) and Kronecker decoupling
   (`vec_quadAnisoLocalConductivityMatrix`).
4. **Symmetric row elimination**: storing only the `n * (n + 1) / 2` upper-triangular rows of
   `massQuadBasisMatrix` and `condQuadBasisMatrix` and recovering every local element matrix
   (`unvecUpperTri_upperTriRows_alternativeMassCols`,
   `unvecUpperTri_upperTriRows_alternativeCondCols`).

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Section 7.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open Function MeasureTheory
open scoped Kronecker Matrix

/-- Assembling over a disjoint union `elem₁ ⊕ elem₂` of submeshes with shared local DOF type `loc`
splits additively into `assembleGlobal ι₁ L₁ + assembleGlobal ι₂ L₂`. -/
theorem assembleGlobal_sum_elim {I loc elem₁ elem₂ R : Type*} [DecidableEq I]
    [Fintype elem₁] [Fintype elem₂] [Fintype loc] [AddCommMonoid R]
    (ι₁ : elem₁ → loc → I) (ι₂ : elem₂ → loc → I)
    (L₁ : elem₁ → Matrix loc loc R) (L₂ : elem₂ → Matrix loc loc R) :
    assembleGlobal (Sum.elim ι₁ ι₂) (Sum.elim L₁ L₂) =
      assembleGlobal ι₁ L₁ + assembleGlobal ι₂ L₂ := by
  ext i j; simp [assembleGlobal_apply, Fintype.sum_sum_type]; rfl

/-- Multi-type mesh splitting with distinct local DOF types `loc₁` and `loc₂` embedded as
block-diagonal matrices over `loc₁ ⊕ loc₂`. -/
theorem assembleGlobal_sum_fromBlocks {I loc₁ loc₂ elem₁ elem₂ R : Type*} [DecidableEq I]
    [Fintype elem₁] [Fintype elem₂] [Fintype loc₁] [Fintype loc₂] [AddCommMonoid R]
    (ι₁ : elem₁ → loc₁ → I) (ι₂ : elem₂ → loc₂ → I) (g₁ : loc₂ → I) (g₂ : loc₁ → I)
    (L₁ : elem₁ → Matrix loc₁ loc₁ R) (L₂ : elem₂ → Matrix loc₂ loc₂ R) :
    assembleGlobal (Sum.elim (fun e₁ ↦ Sum.elim (ι₁ e₁) g₁) (fun e₂ ↦ Sum.elim g₂ (ι₂ e₂)))
        (Sum.elim (fun e₁ ↦ Matrix.fromBlocks (L₁ e₁) 0 0 0)
          (fun e₂ ↦ Matrix.fromBlocks 0 0 0 (L₂ e₂))) =
      assembleGlobal ι₁ L₁ + assembleGlobal ι₂ L₂ := by
  rw [assembleGlobal_sum_elim]
  have h1 : ∀ (e : elem₁) (i j : I),
      (∑ p ∈ Finset.univ.filter (fun p ↦ Sum.elim (ι₁ e) g₁ p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim (ι₁ e) g₁ q = j),
          (Matrix.fromBlocks (L₁ e) (0 : Matrix loc₁ loc₂ R) 0
            (0 : Matrix loc₂ loc₂ R)) p q) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ ι₁ e p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ ι₁ e q = j), L₁ e p q := fun e i j ↦ by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hZ : (∑ a : loc₂, if (ι₁ e ⊕ᵥ g₁) (Sum.inr a) = i then ∑ q ∈ Finset.univ.filter (fun q ↦
        Sum.elim (ι₁ e) g₁ q = j), Matrix.fromBlocks (L₁ e) (0 : Matrix loc₁ loc₂ R) 0
        (0 : Matrix loc₂ loc₂ R) (Sum.inr a) q else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        split_ifs
        · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp
        · rfl
    rw [hZ, add_zero, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hq_eq : (∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim (ι₁ e) g₁ q = j),
        Matrix.fromBlocks (L₁ e) (0 : Matrix loc₁ loc₂ R) 0 (0 : Matrix loc₂ loc₂ R)
          (Sum.inl a) q) = ∑ q ∈ Finset.univ.filter (fun q ↦ ι₁ e q = j), L₁ e a q := by
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
      have hR : (∑ b : loc₂, if (ι₁ e ⊕ᵥ g₁) (Sum.inr b) = j then Matrix.fromBlocks (L₁ e)
          (0 : Matrix loc₁ loc₂ R) 0 (0 : Matrix loc₂ loc₂ R) (Sum.inl a) (Sum.inr b) else 0) =
          0 := Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> simp
      rw [hR, add_zero]
      exact Finset.sum_congr rfl fun b _ ↦ by
        change (if ι₁ e b = j then L₁ e a b else 0) = if ι₁ e b = j then L₁ e a b else 0; rfl
    change (if ι₁ e a = i then ∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim (ι₁ e) g₁ q = j),
        Matrix.fromBlocks (L₁ e) (0 : Matrix loc₁ loc₂ R) 0 (0 : Matrix loc₂ loc₂ R)
          (Sum.inl a) q else 0) = _
    rw [hq_eq]
  have h2 : ∀ (e : elem₂) (i j : I),
      (∑ p ∈ Finset.univ.filter (fun p ↦ Sum.elim g₂ (ι₂ e) p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim g₂ (ι₂ e) q = j),
          (Matrix.fromBlocks (0 : Matrix loc₁ loc₁ R) (0 : Matrix loc₁ loc₂ R) 0
            (L₂ e)) p q) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ ι₂ e p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ ι₂ e q = j), L₂ e p q := fun e i j ↦ by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hZ : (∑ a : loc₁, if (g₂ ⊕ᵥ ι₂ e) (Sum.inl a) = i then ∑ q ∈ Finset.univ.filter (fun q ↦
        Sum.elim g₂ (ι₂ e) q = j), Matrix.fromBlocks (0 : Matrix loc₁ loc₁ R)
        (0 : Matrix loc₁ loc₂ R) 0 (L₂ e) (Sum.inl a) q else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        split_ifs
        · exact Finset.sum_eq_zero fun q _ ↦ by cases q <;> simp
        · rfl
    rw [hZ, zero_add, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hq_eq : (∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim g₂ (ι₂ e) q = j),
        Matrix.fromBlocks (0 : Matrix loc₁ loc₁ R) (0 : Matrix loc₁ loc₂ R) 0 (L₂ e)
          (Sum.inr a) q) = ∑ q ∈ Finset.univ.filter (fun q ↦ ι₂ e q = j), L₂ e a q := by
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
      have hL : (∑ b : loc₁, if (g₂ ⊕ᵥ ι₂ e) (Sum.inl b) = j then Matrix.fromBlocks
          (0 : Matrix loc₁ loc₁ R) (0 : Matrix loc₁ loc₂ R) 0 (L₂ e) (Sum.inr a) (Sum.inl b)
          else 0) = 0 := Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> simp
      rw [hL, zero_add]
      exact Finset.sum_congr rfl fun b _ ↦ by
        change (if ι₂ e b = j then L₂ e a b else 0) = if ι₂ e b = j then L₂ e a b else 0; rfl
    change (if ι₂ e a = i then ∑ q ∈ Finset.univ.filter (fun q ↦ Sum.elim g₂ (ι₂ e) q = j),
        Matrix.fromBlocks (0 : Matrix loc₁ loc₁ R) (0 : Matrix loc₁ loc₂ R) 0 (L₂ e)
          (Sum.inr a) q else 0) = _
    rw [hq_eq]
  refine congr_arg₂ (· + ·) ?_ ?_
  · ext i j; simp only [assembleGlobal_apply]; exact Finset.sum_congr rfl fun e _ ↦ h1 e i j
  · ext i j; simp only [assembleGlobal_apply]; exact Finset.sum_congr rfl fun e _ ↦ h2 e i j

/-- Isoparametric loop-free mass matrix columns `V_m = Q_m X_m` with quadrature-dependent Jacobian
determinants `|(B q e).det|`. -/
noncomputable def isoparametricMassCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (loc × loc) elem ℝ :=
  massQuadBasisMatrix φHat_q * (S_m ⊙ Matrix.of fun q e ↦ w q * |(B q e).det|)

/-- Definitional unfolding of `isoparametricMassCols`. -/
theorem isoparametricMassCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) : isoparametricMassCols w φHat_q S_m B =
      massQuadBasisMatrix φHat_q * (S_m ⊙ Matrix.of fun q e ↦ w q * |(B q e).det|) := by rfl

/-- `isoparametricMassCols` stacks the vectorized non-affine local quadrature mass matrices. -/
theorem isoparametricMassCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) :
    isoparametricMassCols w φHat_q S_m B =
      colStack fun e ↦ (∑ q : quad, (w q * S_m q e * |(B q e).det|) •
        Matrix.vecMulVec (φHat_q q) (φHat_q q)).vec := by
  rw [isoparametricMassCols_def, massQuadBasisMatrix_def,
    ← colStack_vec_sum_smul_vecMulVec, colStack_ext_iff]
  intro e; congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [col_refBasisEvalMatrix]; simp only [Matrix.hadamard_apply, Matrix.of_apply]; congr 1; ring

/-- Isoparametric loop-free conductivity matrix columns `V_c = Q_c X_c` with quadrature-dependent
Jacobian matrices `B q e`. -/
noncomputable def isoparametricCondCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (loc × loc) elem ℝ :=
  condQuadBasisMatrix J_q * Matrix.of fun qrs e ↦
    (w qrs.1 * S_c qrs.1 e * |(B qrs.1 e).det|) * (elemMetricMatrix (B qrs.1 e)).vec qrs.2

/-- Definitional unfolding of `isoparametricCondCols`. -/
theorem isoparametricCondCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) :
    isoparametricCondCols w J_q S_c B = condQuadBasisMatrix J_q * Matrix.of fun qrs e ↦
      (w qrs.1 * S_c qrs.1 e * |(B qrs.1 e).det|) * (elemMetricMatrix (B qrs.1 e)).vec qrs.2 := by
  rfl

/-- `isoparametricCondCols` stacks the vectorized non-affine local quadrature conductivity
matrices while keeping `condQuadBasisMatrix J_q` unchanged. -/
theorem isoparametricCondCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : quad → elem → Matrix (Fin d) (Fin d) ℝ) :
    isoparametricCondCols w J_q S_c B =
      colStack fun e ↦ (∑ q : quad, (w q * S_c q e * |(B q e).det|) •
        (J_q q * elemMetricMatrix (B q e) * (J_q q)ᵀ)).vec := by
  ext pq e
  rw [isoparametricCondCols_def, Matrix.mul_apply, Fintype.sum_prod_type, colStack_apply,
    vec_finset_sum]
  simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.vec_smul, vec_mul_mul_transpose]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, condQuadBasisMatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun rs _ ↦ by ring

/-- Exact local conductivity matrix for an anisotropic `d × d` conductivity tensor field `c_mat`. -/
noncomputable def exactAnisoLocalConductivityMatrix {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d)))
    (c_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) : Matrix loc loc ℝ :=
  Matrix.of fun p q ↦ ∫ x in T e,
    (basisJacobian (fun p' ↦ φ (ι e p')) x * c_mat x *
      (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q

/-- Definitional unfolding of `exactAnisoLocalConductivityMatrix`. -/
theorem exactAnisoLocalConductivityMatrix_def {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d)))
    (c_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) :
    exactAnisoLocalConductivityMatrix T c_mat φ ι e = Matrix.of fun p q ↦ ∫ x in T e,
      (basisJacobian (fun p' ↦ φ (ι e p')) x * c_mat x *
        (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q := by rfl

/-- Entrywise evaluation of `exactAnisoLocalConductivityMatrix`. -/
@[simp, grind =] theorem exactAnisoLocalConductivityMatrix_apply {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d)))
    (c_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) (p q : loc) :
    exactAnisoLocalConductivityMatrix T c_mat φ ι e p q = ∫ x in T e,
      (basisJacobian (fun p' ↦ φ (ι e p')) x * c_mat x *
        (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q := by rfl

/-- Reference-element affine pullback for `exactAnisoLocalConductivityMatrix`. -/
theorem exactAnisoLocalConductivityMatrix_affineElemMap {loc elem I : Type*} {d : ℕ}
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (c_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I)
    (a : elem → EuclideanSpace ℝ (Fin d)) (B : elem → Matrix (Fin d) (Fin d) ℝ) {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hdiff : ∀ p : loc, ∀ x ∈ T e, DifferentiableAt ℝ (φ (ι e p)) x) :
    exactAnisoLocalConductivityMatrix T c_mat φ ι e =
      Matrix.of fun p q ↦ ∫ xHat in THat,
        (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat * (B e)⁻¹ *
          c_mat (affineElemMap (a e) (B e) xHat) * ((B e)⁻¹)ᵀ *
          (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat)ᵀ) p q *
        |(B e).det| := by
  ext p q
  rw [exactAnisoLocalConductivityMatrix_apply, hTe,
    integral_image_affineElemMap (a e) hB hTHat, Matrix.of_apply]
  refine setIntegral_congr_fun hTHat fun xHat hxHat ↦ ?_
  have hJ := basisJacobian_affineElemMap_eq_mul_inv (ψ := fun p' ↦ φ (ι e p'))
    (a e) hB xHat (fun p' ↦ hdiff p' _ (hTe ▸ ⟨xHat, hxHat, rfl⟩))
  rw [hJ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc, smul_eq_mul]; ring

/-- Numerical quadrature local anisotropic conductivity matrix
`C_e = ∑_q (w_q |det(B_e)|) J_q B_e⁻¹ c_q B_e⁻ᵀ J_qᵀ`. -/
noncomputable def quadAnisoLocalConductivityMatrix {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (c_e : quad → Matrix (Fin d) (Fin d) ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) : Matrix loc loc ℝ :=
  ∑ q : quad, (w q * |B_e.det|) • (J_q q * B_e⁻¹ * c_e q * (B_e⁻¹)ᵀ * (J_q q)ᵀ)

/-- Definitional unfolding of `quadAnisoLocalConductivityMatrix`. -/
theorem quadAnisoLocalConductivityMatrix_def {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (c_e : quad → Matrix (Fin d) (Fin d) ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    quadAnisoLocalConductivityMatrix w c_e J_q B_e =
      ∑ q : quad, (w q * |B_e.det|) • (J_q q * B_e⁻¹ * c_e q * (B_e⁻¹)ᵀ * (J_q q)ᵀ) := by rfl

/-- Kronecker decoupling of the vectorized local anisotropic conductivity matrix into
`∑_q (w_q |det(B_e)|) ((J_q ⊗ J_q)(B_e⁻¹ ⊗ B_e⁻¹)) vec(c_q)`. -/
theorem vec_quadAnisoLocalConductivityMatrix {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (c_e : quad → Matrix (Fin d) (Fin d) ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    (quadAnisoLocalConductivityMatrix w c_e J_q B_e).vec = ∑ q : quad, (w q * |B_e.det|) •
      (((J_q q ⊗ₖ J_q q) * (B_e⁻¹ ⊗ₖ B_e⁻¹)) *ᵥ (c_e q).vec) := by
  rw [quadAnisoLocalConductivityMatrix_def, vec_finset_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hassoc : J_q q * B_e⁻¹ * c_e q * (B_e⁻¹)ᵀ * (J_q q)ᵀ =
      J_q q * (B_e⁻¹ * c_e q * (B_e⁻¹)ᵀ) * (J_q q)ᵀ := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.vec_smul, vec_mul_mul_transpose,
    kronecker_mulVec_vec_mul_mul_transpose]

/-- Symmetric upper-triangular row elimination on `massQuadBasisMatrix` recovers every
`quadLocalMassMatrix` from `n * (n + 1) / 2` rows. -/
theorem unvecUpperTri_upperTriRows_alternativeMassCols {n : ℕ} {quad elem : Type*}
    [Fintype quad] {d : ℕ} (w : quad → ℝ) (φHat_q : quad → Fin n → ℝ)
    (S_m : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    unvecUpperTri ((upperTriRows (massQuadBasisMatrix φHat_q) *
      quadWeightMatrix S_m w (elemAbsDetVec B)).col e) =
      quadLocalMassMatrix w (fun q ↦ S_m q e) φHat_q (B e).det := by
  exact unvecUpperTri_col_upperTriRows_mul_of_eq_colStack
    (fun e' ↦ quadLocalMassMatrix_isSymm w (fun q ↦ S_m q e') φHat_q (B e').det)
    ((alternativeMassCols_def w φHat_q S_m B).symm.trans
      (alternativeMassCols_eq_colStack w φHat_q S_m B)) e

/-- Symmetric upper-triangular row elimination on `condQuadBasisMatrix` recovers every
`quadLocalConductivityMatrix` from `n * (n + 1) / 2` rows. -/
theorem unvecUpperTri_upperTriRows_alternativeCondCols {n : ℕ} {quad elem : Type*}
    [Fintype quad] {d : ℕ} (w : quad → ℝ) (J_q : quad → Matrix (Fin n) (Fin d) ℝ)
    (S_c : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    unvecUpperTri ((upperTriRows (condQuadBasisMatrix J_q) *
      ((quadWeightMatrix S_c w (elemAbsDetVec B)).khatriRao (elemMetricStack B))).col e) =
      quadLocalConductivityMatrix w (fun q ↦ S_c q e) J_q (B e) := by
  exact unvecUpperTri_col_upperTriRows_mul_of_eq_colStack
    (fun e' ↦ quadLocalConductivityMatrix_isSymm w (fun q ↦ S_c q e') J_q (B e'))
    ((alternativeCondCols_def w J_q S_c B).symm.trans
      (alternativeCondCols_eq_colStack w J_q S_c B)) e

attribute [nolint defsWithUnderscore]
  isoparametricMassCols isoparametricCondCols exactAnisoLocalConductivityMatrix
  quadAnisoLocalConductivityMatrix

end Papers.arxiv_2204_03893
