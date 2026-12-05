module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v1), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2206_00339.JacobianSpectral
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Multirate Row-Masked Matrices and Eigenvalue Interlacing

Row-masked Jacobian matrices (`rowMaskMatrix`), their characteristic polynomial factorization into
zero modes and the principal submatrix `A_{KK}`, Cauchy eigenvalue interlacing for Hermitian
matrices (Proposition 2), multirate stability inequalities for slow (`K₁`, `Δτ₁`) and fast
(`K₀`, `Δτ₀ = Δτ₁ / m`) row-masked Jacobians, and a concrete non-symmetric `Fin 3` witness on
`cartesianBlock 3`.

## Main declarations

- `rowMaskMatrix`, `rowMaskMatrix_def`, `rowMaskMatrix_apply`, `charpoly_rowMaskMatrix`,
  `hasEigenvalue_rowMaskMatrix_iff`.
- `prop2_submatrix_extremal_interlacing`, `prop2_rowMask_eigenvalue_interlacing`,
  `multirate_rowMask_stability`.
- `witness_rowMask_interlacing_fin3`.

## Source correspondence

Formalizes Proposition 2 and multirate spectral stability from Per Lötstedt and Sonja Mathias,
`arXiv:2206.00339v1`:
- Proposition 2, : `rowMaskMatrix`, `charpoly_rowMaskMatrix`,
  `hasEigenvalue_rowMaskMatrix_iff`, `prop2_submatrix_extremal_interlacing`,
  `prop2_rowMask_eigenvalue_interlacing`.
- , : `multirate_rowMask_stability`,
  `witness_rowMask_interlacing_fin3`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2206_00339

/-! ### 1. Multirate Row-Masked Matrix and Eigenvalue Interlacing -/

section MultirateInterlacing

section RowMaskDef
variable {ι : Type*} [DecidableEq ι]
/-- Row-masked matrix `A_κ` retaining rows indexed by `K` and zeroing all remaining rows. -/
def rowMaskMatrix (A : Matrix ι ι ℝ) (K : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i ∈ K then A i j else 0
theorem rowMaskMatrix_def (A : Matrix ι ι ℝ) (K : Finset ι) :
    rowMaskMatrix A K = Matrix.of fun i j ↦ if i ∈ K then A i j else 0 := by rfl
@[simp, grind =]
theorem rowMaskMatrix_apply (A : Matrix ι ι ℝ) (K : Finset ι) (i j : ι) :
    rowMaskMatrix A K i j = if i ∈ K then A i j else 0 := by rfl
end RowMaskDef

section RowMaskSpectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- **Characteristic polynomial factorization**:
`charpoly(A_κ) = X^{|ι| - |K|} * charpoly(A_{KK})`. -/
theorem charpoly_rowMaskMatrix (A : Matrix ι ι ℝ) (K : Finset ι) :
    (rowMaskMatrix A K).charpoly = Polynomial.X ^ (Fintype.card ι - K.card) *
        (A.submatrix (Subtype.val : K → ι) Subtype.val).charpoly := by
  let e : {i : ι // i ∈ K} ⊕ {i : ι // i ∉ K} ≃ ι := Equiv.sumCompl (· ∈ K)
  have hreidx : Matrix.reindex e.symm e.symm (rowMaskMatrix A K) =
      Matrix.fromBlocks (A.submatrix (Subtype.val : K → ι) Subtype.val)
        (A.submatrix (Subtype.val : K → ι) (Subtype.val : {i : ι // i ∉ K} → ι)) 0 0 := by
    ext (a | a) (b | b) <;>
      simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, rowMaskMatrix_apply, a.2]
  rw [← Matrix.charpoly_reindex e.symm (rowMaskMatrix A K), hreidx,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, mul_comm]
  congr 2; rw [Fintype.card_subtype_compl, Fintype.card_coe]
theorem hasEigenvalue_rowMaskMatrix_iff (A : Matrix ι ι ℝ) (K : Finset ι) (μ : ℝ) :
    Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' μ ↔
      (rowMaskMatrix A K).charpoly.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
omit [DecidableEq ι] in
/-- Extremal Cauchy interlacing for principal submatrix `A_{KK}`. -/
theorem prop2_submatrix_extremal_interlacing [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {K : Finset ι} (hK : K.Nonempty) :
    let hAK : (A.submatrix (Subtype.val : K → ι) Subtype.val).IsHermitian :=
      hA.submatrix Subtype.val
    hA.isSymm.minEigenvalue ≤ hAK.isSymm.minEigenvalue ∧
      hAK.isSymm.minEigenvalue ≤ hAK.isSymm.maxEigenvalue ∧
      hAK.isSymm.maxEigenvalue ≤ hA.isSymm.maxEigenvalue := by
  classical
  intro hAK; have : Nonempty K := hK.to_subtype
  let f : K ↪ ι := Function.Embedding.subtype (· ∈ K)
  have hcard_le : Fintype.card K ≤ Fintype.card ι := Fintype.card_le_of_embedding f
  have hlow := hA.eigenvalues₀_le_eigenvalues₀_submatrix f
    ⟨Fintype.card K - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hhigh := hA.eigenvalues₀_submatrix_le f ⟨0, Fintype.card_pos⟩
  have hlow_idx : Fin.cast (Nat.add_sub_of_le hcard_le)
      ((⟨Fintype.card K - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ : Fin (Fintype.card K)).addNat
        (Fintype.card ι - Fintype.card K)) =
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    ext; simp only [Fin.val_cast, Fin.val_addNat]; have := Fintype.card_pos (α := K); omega
  have hhigh_idx : Fin.castLE hcard_le (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card K)) =
      ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
  have hlow' : hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      (hA.submatrix f).eigenvalues₀ ⟨Fintype.card K - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    rw [hlow_idx] at hlow; exact hlow
  have hhigh' : (hA.submatrix f).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rw [hhigh_idx] at hhigh; exact hhigh
  have heq : (hA.submatrix f).eigenvalues₀ = hAK.eigenvalues₀ := by congr 1
  rw [heq] at hlow' hhigh'; refine ⟨?_, hAK.isSymm.minEigenvalue_le_maxEigenvalue, ?_⟩
  · rwa [minEigenvalue_eq_eigenvalues₀_last hA, minEigenvalue_eq_eigenvalues₀_last hAK]
  · rwa [maxEigenvalue_eq_eigenvalues₀_zero hA, maxEigenvalue_eq_eigenvalues₀_zero hAK]
/-- **Row-masked eigenvalue interlacing**: every eigenvalue of `rowMaskMatrix A K` is `0` or lies
in `[λ_min(A), λ_max(A)]`, and for nonempty `K`,
`[λ_min(A_{KK}), λ_max(A_{KK})] ⊆ [λ_min(A), λ_max(A)]`. -/
theorem prop2_rowMask_eigenvalue_interlacing [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (K : Finset ι) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' μ →
      μ = 0 ∨ (hA.isSymm.minEigenvalue ≤ μ ∧ μ ≤ hA.isSymm.maxEigenvalue)) ∧
    (K.Nonempty →
      let hAK : (A.submatrix (Subtype.val : K → ι) Subtype.val).IsHermitian :=
        hA.submatrix Subtype.val
      hA.isSymm.minEigenvalue ≤ hAK.isSymm.minEigenvalue ∧
        hAK.isSymm.minEigenvalue ≤ hAK.isSymm.maxEigenvalue ∧
        hAK.isSymm.maxEigenvalue ≤ hA.isSymm.maxEigenvalue) := by
  refine ⟨fun μ hμ ↦ ?_, fun hK ↦ prop2_submatrix_extremal_interlacing hA hK⟩
  rw [hasEigenvalue_rowMaskMatrix_iff, Polynomial.IsRoot.def, charpoly_rowMaskMatrix,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hμ
  rcases mul_eq_zero.mp hμ with hpow | hsub
  · by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    · exact absurd hpow (pow_ne_zero _ hμ0)
  · right; by_cases hK : K.Nonempty
    · have hAK : (A.submatrix (Subtype.val : K → ι) Subtype.val).IsHermitian :=
        hA.submatrix Subtype.val
      have hroot : (A.submatrix (Subtype.val : K → ι) Subtype.val).charpoly.IsRoot μ := hsub
      rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
      obtain ⟨v, hv_mem, hv_ne⟩ := hroot.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
      have hmem := hAK.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hv_mem
      have hinter := prop2_submatrix_extremal_interlacing hA hK
      exact ⟨hinter.1.trans hmem.1, hmem.2.trans hinter.2.2⟩
    · have hEmpty : IsEmpty K := ⟨fun ⟨x, hx⟩ ↦ hK ⟨x, hx⟩⟩
      rw [Matrix.charpoly_isEmpty, Polynomial.eval_one] at hsub; exact absurd hsub one_ne_zero
/-- **Multirate eigenvalue stability** for slow (`K₁`, `Δτ₁`) and fast (`K₀`, `Δτ₀ = Δτ₁ / m`)
row-masked Jacobians. -/
theorem multirate_rowMask_stability [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (K₀ K₁ : Finset ι) {m : ℕ} (hm : 1 ≤ m) {Δτ₁ Δτ₀ : ℝ}
    (hmin : hA.isSymm.minEigenvalue < 0) (hdt1Nonneg : 0 ≤ Δτ₁)
    (hdt1Le : Δτ₁ ≤ 2 / |hA.isSymm.minEigenvalue|) (hdt0Eq : Δτ₀ = Δτ₁ / (m : ℝ)) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (rowMaskMatrix A K₁).toLin' μ → μ ≤ 0 →
      |Δτ₁ * μ| ≤ 2) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (rowMaskMatrix A K₀).toLin' μ → μ ≤ 0 →
      |Δτ₀ * μ| ≤ 2 / (m : ℝ) ∧ (1 < m → |Δτ₀ * μ| < 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ (K : Finset ι) (μ : ℝ),
      Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' μ → μ ≤ 0 → |Δτ₁ * μ| ≤ 2 := by
    intro K μ hμ hμ_le
    rcases (prop2_rowMask_eigenvalue_interlacing hA K).1 μ hμ with rfl | ⟨hlo, _⟩
    · simp
    · have habs_le : |μ| ≤ |hA.isSymm.minEigenvalue| := by
        rw [abs_of_nonpos hμ_le, abs_of_neg hmin]; linarith
      calc |Δτ₁ * μ| = Δτ₁ * |μ| := by rw [abs_mul, abs_of_nonneg hdt1Nonneg]
        _ ≤ (2 / |hA.isSymm.minEigenvalue|) * |hA.isSymm.minEigenvalue| :=
          mul_le_mul hdt1Le habs_le (abs_nonneg _) (by positivity)
        _ = 2 := div_mul_cancel₀ 2 (abs_pos.mpr hmin.ne).ne'
  refine ⟨hbound K₁, fun μ hμ hμ_le ↦ ?_⟩
  have h2 : |Δτ₀ * μ| ≤ 2 / (m : ℝ) := by
    rw [hdt0Eq, div_mul_eq_mul_div, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (hbound K₀ μ hμ hμ_le) hm_pos.le
  refine ⟨h2, fun hm1 ↦ ?_⟩
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  exact lt_of_le_of_lt h2 ((div_lt_iff₀ hm_pos).mpr (by linarith))
end RowMaskSpectral
end MultirateInterlacing

/-! ### 2. Concrete Non-Vacuity Witness -/

section Witnesses
/-- Concrete `Fin 3` multirate row-masked interlacing witness on `cartesianBlock 3`. -/
theorem witness_rowMask_interlacing_fin3 :
    let A := cartesianBlock 3; let K : Finset (Fin 3) := {0, 1}
    let hA := isHermitian_cartesianBlock 3
    ¬(rowMaskMatrix A K).IsSymm ∧ Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' 0 ∧
      Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' (-3) ∧
      Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' (-1) ∧
      (hA.isSymm.minEigenvalue ≤ -3 ∧ -3 ≤ hA.isSymm.maxEigenvalue) ∧
      (hA.isSymm.minEigenvalue ≤ -1 ∧ -1 ≤ hA.isSymm.maxEigenvalue) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' μ → μ ≤ 0 →
        |(1 / 2 : ℝ) * μ| ≤ 2 ∧ |(1 / 4 : ℝ) * μ| < 2) := by
  intro A K hA
  have hnonsymm : ¬(rowMaskMatrix A K).IsSymm := fun hsym ↦ by
    have h12 := hsym.apply (1 : Fin 3) (2 : Fin 3)
    simp [A, K, rowMaskMatrix_apply, cartesianBlock_apply] at h12
  have hchar : (rowMaskMatrix A K).charpoly =
      Polynomial.X * ((Polynomial.X + 3) * (Polynomial.X + 1)) := by
    rw [charpoly_rowMaskMatrix]
    have hcard : Fintype.card (Fin 3) - K.card = 1 := by decide
    rw [hcard, pow_one]; congr 1
    let e : K ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp [K]⟩ else ⟨1, by simp [K]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [← Matrix.charpoly_reindex e (A.submatrix (Subtype.val : K → Fin 3) Subtype.val)]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.reindex e e (A.submatrix (Subtype.val : K → Fin 3) Subtype.val)
    change M.charpoly = (Polynomial.X + 3) * (Polynomial.X + 1)
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne (M := M) (0 : Fin 2) (1 : Fin 2) (by decide),
      Matrix.charmatrix_apply_ne (M := M) (1 : Fin 2) (0 : Fin 2) (by decide)]
    have h00 : M 0 0 = -2 := by simp [M, e, A, cartesianBlock_apply]
    have h11 : M 1 1 = -2 := by simp [M, e, A, cartesianBlock_apply]
    have h01 : M 0 1 = 1 := by simp [M, e, A, cartesianBlock_apply]
    have h10 : M 1 0 = 1 := by simp [M, e, A, cartesianBlock_apply]
    rw [h00, h11, h01, h10]; simp only [map_neg, map_ofNat, map_one, sub_neg_eq_add]; ring
  have h0 : Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' 0 := by
    rw [hasEigenvalue_rowMaskMatrix_iff, Polynomial.IsRoot.def, hchar]; simp
  have hm3 : Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' (-3) := by
    rw [hasEigenvalue_rowMaskMatrix_iff, Polynomial.IsRoot.def, hchar]; simp
  have hm1 : Module.End.HasEigenvalue (rowMaskMatrix A K).toLin' (-1) := by
    rw [hasEigenvalue_rowMaskMatrix_iff, Polynomial.IsRoot.def, hchar]; simp
  have h3_bounds : hA.isSymm.minEigenvalue ≤ -3 ∧ -3 ≤ hA.isSymm.maxEigenvalue := by
    rcases (prop2_rowMask_eigenvalue_interlacing hA K).1 (-3) hm3 with h | h
    · norm_num at h
    · exact h
  have h1_bounds : hA.isSymm.minEigenvalue ≤ -1 ∧ -1 ≤ hA.isSymm.maxEigenvalue := by
    rcases (prop2_rowMask_eigenvalue_interlacing hA K).1 (-1) hm1 with h | h
    · norm_num at h
    · exact h
  have hmin_neg : hA.isSymm.minEigenvalue < 0 := by linarith [h3_bounds.1]
  have hstep_le : (1 / 2 : ℝ) ≤ 2 / |hA.isSymm.minEigenvalue| := by
    have hg : (-4 : ℝ) ≤ gershgorinMin A := by
      have hg1 := neg_four_mul_le_gershgorinMin_cartesianBlock 3 (gp := 1) zero_le_one
      have h1 : (1 : ℝ) • cartesianBlock 3 = cartesianBlock 3 := one_smul ℝ _
      simpa only [h1, mul_one] using hg1
    have hgt : (-4 : ℝ) ≤ hA.isSymm.minEigenvalue := hg.trans (gershgorinMin_le_minEigenvalue hA)
    rw [abs_of_neg hmin_neg, le_div_iff₀ (by linarith : 0 < -hA.isSymm.minEigenvalue)]; linarith
  have hmr := multirate_rowMask_stability hA K K (m := 2) (Δτ₁ := 1 / 2) (Δτ₀ := 1 / 4)
    (by decide) hmin_neg (by norm_num) hstep_le (by norm_num)
  refine ⟨hnonsymm, h0, hm3, hm1, h3_bounds, h1_bounds, fun μ hμ hμ_le ↦
    ⟨hmr.1 μ hμ hμ_le, (hmr.2 μ hμ hμ_le).2 (by decide)⟩⟩
end Witnesses
end Papers.arxiv_2206_00339
