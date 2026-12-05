module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\\lambda)$ over field extensions of $\\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.DrazinSimpleCase

import PaperLib.LinearAlgebra.Matrix.DividedDifference

/-!
# Kronecker Divided-Difference Operator and Recursive Block-Toeplitz Equations

This module formalizes the Kronecker divided-difference operator and recursive block
upper-triangular
Toeplitz solver in Section 7 (`\`) of Groenewald, Janse van Rensburg, Ran,
Theron, and van Straaten (`arXiv:2205.15682`):

- Kronecker divided-difference operator `kronDivDiffMat p X₁`
  (`∑ m ∈ Icc 1 p.natDegree, p_m • ∑ i ∈ range m, (X₁ᵀ)^i ⊗ₖ X₁^(m - 1 - i)`), its action on
  vectorized matrices `kronDivDiffMat_mulVec_vec`, and its invertibility criterion
  `isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero` (`\` ↔
  `\`, Remarks (1)–(4)).
- Inductive block upper-triangular Toeplitz equations (`\`, `\`,
  `\`): `aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff`, unique
  extension when `IsUnit (kronDivDiffMat p X₁)`, and infinitely many extensions over infinite fields
  when `¬ IsUnit (kronDivDiffMat p X₁)` and the linear equations remain solvable.

## Main declarations

- `kronDivDiffMat`, `kronDivDiffMat_mulVec_vec`, `isUnit_kronDivDiffMat_iff_bijective_deltaPoly`,
  `isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero`,
  `deriv_eval_ne_zero_of_isUnit_kronDivDiffMat`,
  `isUnit_kronDivDiffMat_finOne_iff`: Kronecker divided-difference invertibility and Remarks
  (1)–(4).
- `toeplitzStepRhs`, `aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff`,
  `existsUnique_upperToeplitz_sol_of_isUnit`, `infinite_upperToeplitz_sol_of_not_isUnit`:
  block-Toeplitz recursive equations (`\`, `\`, `\`).

## Source correspondence

- `main.tex`, Section 7 (`\`, `\`,
  `\`, `\`, `\`,
  `\`, Remarks (1)–(4), lines 678--944).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial
open scoped Kronecker

/-! ### Kronecker divided-difference operator and Remarks (1)–(4) -/

section KronDivDiff

/-- The `k² × k²` Kronecker divided-difference matrix
`∑ m=1^ℓ p_m ∑ i=0^{m-1} (X₁ᵀ)^i ⊗ₖ X₁^{m-1-i}` appearing on the left-hand side of
, , and . -/
noncomputable def kronDivDiffMat {k : ℕ} {R : Type*} [CommSemiring R]
    (p : R[X]) (X₁ : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) R :=
  ∑ m ∈ Finset.Icc 1 p.natDegree,
    p.coeff m • ∑ i ∈ Finset.range m, ((X₁ᵀ) ^ i) ⊗ₖ (X₁ ^ (m - 1 - i))

/-- Multiplication by `kronDivDiffMat p X₁` on `Z.vec` computes `(deltaPoly p X₁ X₁ Z).vec`
(Section 7, equations , , and Remark (2)). -/
theorem kronDivDiffMat_mulVec_vec {k : ℕ} {R : Type*} [CommSemiring R]
    (p : R[X]) (X₁ Z : Matrix (Fin k) (Fin k) R) :
    kronDivDiffMat p X₁ *ᵥ Z.vec = (deltaPoly p X₁ X₁ Z).vec := by
  rw [deltaPoly_eq_sum, kronDivDiffMat, Matrix.sum_mulVec]
  have hvec_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin k) (Fin k) R),
      (∑ a ∈ s, f a).vec = ∑ a ∈ s, (f a).vec := by
    intro s f
    ext ⟨c, r⟩
    simp [Matrix.vec, Matrix.sum_apply]
  rw [hvec_sum (Finset.Icc 1 p.natDegree)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hvec_smul : ∀ (a : R) (M : Matrix (Fin k) (Fin k) R), (a • M).vec = a • M.vec := by
    intro a M; ext ⟨c, r⟩; simp [Matrix.vec]
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, hvec_smul]
  congr 1
  rw [hvec_sum (Finset.range m)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.transpose_pow, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

private lemma deltaPoly_injective_iff_bijective {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (X₁ : Matrix (Fin k) (Fin k) F) :
    Function.Injective (deltaPoly p X₁ X₁) ↔ Function.Bijective (deltaPoly p X₁ X₁) := by
  let L : Matrix (Fin k) (Fin k) F →ₗ[F] Matrix (Fin k) (Fin k) F :=
    { toFun := deltaPoly p X₁ X₁
      map_add' := fun Z₁ Z₂ ↦ by simpa [one_smul] using deltaPoly_linear_Z p X₁ X₁ 1 1 Z₁ Z₂
      map_smul' := fun c Z ↦ by
        have h := deltaPoly_linear_Z p X₁ X₁ c 0 Z 0
        simpa using h }
  exact ⟨fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩, fun hbij ↦ hbij.1⟩

/-- `kronDivDiffMat p X₁` is invertible (`IsUnit`) over a field `F` if and only if
`deltaPoly p X₁ X₁` is bijective (Remarks (1)–(2), ). -/
theorem isUnit_kronDivDiffMat_iff_bijective_deltaPoly {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (X₁ : Matrix (Fin k) (Fin k) F) :
    IsUnit (kronDivDiffMat p X₁) ↔ Function.Bijective (deltaPoly p X₁ X₁) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hvec_inj : Function.Injective (Matrix.vec : Matrix (Fin k) (Fin k) F → Fin k × Fin k → F) :=
    fun Z₁ Z₂ h ↦ Matrix.ext fun r c ↦ congr_fun h (c, r)
  have hvec_surj :
      Function.Surjective (Matrix.vec : Matrix (Fin k) (Fin k) F → Fin k × Fin k → F) :=
    fun v ↦ ⟨Matrix.of fun r c ↦ v (c, r), by ext ⟨c, r⟩; simp [Matrix.vec]⟩
  have hL_inj_iff :
      Function.Injective (kronDivDiffMat p X₁).mulVecLin ↔
      Function.Injective (deltaPoly p X₁ X₁) := by
    constructor
    · intro hinj Z₁ Z₂ hZ
      apply hvec_inj
      apply hinj
      change kronDivDiffMat p X₁ *ᵥ Z₁.vec = kronDivDiffMat p X₁ *ᵥ Z₂.vec
      rw [kronDivDiffMat_mulVec_vec, kronDivDiffMat_mulVec_vec]
      exact congr_arg Matrix.vec hZ
    · intro hinj v₁ v₂ hv
      obtain ⟨Z₁, rfl⟩ := hvec_surj v₁
      obtain ⟨Z₂, rfl⟩ := hvec_surj v₂
      congr 1
      apply hinj
      apply hvec_inj
      rw [← kronDivDiffMat_mulVec_vec, ← kronDivDiffMat_mulVec_vec]
      exact hv
  exact hL_inj_iff.trans (deltaPoly_injective_iff_bijective p X₁)

/-- **Remark (4) ( ↔ , lines 913–917).**
Over a field `F`, `IsUnit (kronDivDiffMat p X₁)` holds if and only if for every pair of eigenvalues
`μ₁, μ₂` of `X₁` in `AlgebraicClosure F`, `Matrix.bivariateDivDiff (p.map (algebraMap F _)) μ₁
μ₂ ≠ 0`,
i.e. `∑ m=1^ℓ p_m ∑ i=0^{m-1} μ₁^i μ₂^{m-1-i} ≠ 0`. -/
theorem isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (X₁ : Matrix (Fin k) (Fin k) F) :
    IsUnit (kronDivDiffMat p X₁) ↔
      ∀ μ₁ ∈ (X₁.charpoly.map (algebraMap F (AlgebraicClosure F))).roots,
        ∀ μ₂ ∈ (X₁.charpoly.map (algebraMap F (AlgebraicClosure F))).roots,
          Matrix.bivariateDivDiff (p.map (algebraMap F (AlgebraicClosure F))) μ₁ μ₂ ≠ 0 := by
  let K := AlgebraicClosure F
  rw [isUnit_kronDivDiffMat_iff_bijective_deltaPoly]
  have h_ext : Function.Bijective (deltaPoly p X₁ X₁) ↔
      Function.Bijective (deltaPoly (p.map (algebraMap F K))
        (X₁.map (algebraMap F K)) (X₁.map (algebraMap F K))) := by
    let M_F := kronDivDiffMat p X₁
    let M_K := kronDivDiffMat (p.map (algebraMap F K)) (X₁.map (algebraMap F K))
    rw [← isUnit_kronDivDiffMat_iff_bijective_deltaPoly,
      ← isUnit_kronDivDiffMat_iff_bijective_deltaPoly]
    have hmap : M_F.map (algebraMap F K) = M_K := by
      dsimp [M_F, M_K, kronDivDiffMat]
      have hdeg : (p.map (algebraMap F K)).natDegree = p.natDegree := by
        by_cases hp : p = 0
        · simp [hp]
        · exact Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective p
      rw [hdeg]
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul, map_sum, map_mul, Polynomial.coeff_map]
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (algebraMap F K (p.coeff m) * ·) ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow1 : (((X₁ᵀ) ^ i).map (algebraMap F K)) r₁ c₁ =
          (((X₁.map (algebraMap F K))ᵀ) ^ i) r₁ c₁ := by
        have h1 : ∀ s : ℕ, ((X₁ᵀ) ^ s).map (algebraMap F K) = ((X₁.map (algebraMap F K))ᵀ) ^ s := by
          intro s; induction s with
          | zero => ext a b; simp [Matrix.one_apply]
          | succ s ihs => rw [pow_succ, Matrix.map_mul, ihs, pow_succ, Matrix.transpose_map]
        exact congr_fun₂ (h1 i) r₁ c₁
      have hpow2 : ((X₁ ^ (m - 1 - i)).map (algebraMap F K)) r₂ c₂ =
          ((X₁.map (algebraMap F K)) ^ (m - 1 - i)) r₂ c₂ := by
        have h2 : ∀ s : ℕ, (X₁ ^ s).map (algebraMap F K) = (X₁.map (algebraMap F K)) ^ s := by
          intro s; induction s with
          | zero => ext a b; simp [Matrix.one_apply]
          | succ s ihs => rw [pow_succ, Matrix.map_mul, ihs, pow_succ]
        exact congr_fun₂ (h2 (m - 1 - i)) r₂ c₂
      change (((X₁ᵀ) ^ i).map (algebraMap F K)) r₁ c₁ *
          ((X₁ ^ (m - 1 - i)).map (algebraMap F K)) r₂ c₂ = _
      rw [hpow1, hpow2]
    have hdet_map : algebraMap F K M_F.det = M_K.det := by
      rw [← hmap]
      exact RingHom.map_det (algebraMap F K) M_F
    have hdet_eq : M_F.det ≠ 0 ↔ M_K.det ≠ 0 := by
      rw [← hdet_map]
      exact ⟨fun h0 h ↦ h0 ((map_eq_zero _).mp h), fun h0 h ↦ h0 (by rw [h, map_zero])⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero]
    exact hdet_eq
  rw [h_ext]
  have hcp : (X₁.map (algebraMap F K)).charpoly = X₁.charpoly.map (algebraMap F K) :=
    Matrix.charpoly_map X₁ (algebraMap F K)
  have hsplits : (X₁.map (algebraMap F K)).charpoly.Splits := IsAlgClosed.splits _
  have h_bij_dd : Function.Bijective (deltaPoly (p.map (algebraMap F K))
        (X₁.map (algebraMap F K)) (X₁.map (algebraMap F K))) ↔
      Function.Bijective (Matrix.sylvesterDivDiff (p.map (algebraMap F K))
        (X₁.map (algebraMap F K)) (X₁.map (algebraMap F K))) := Iff.rfl
  rw [h_bij_dd, Matrix.bijective_sylvesterDivDiff_iff_of_splits (p.map (algebraMap F K))
    hsplits hsplits, hcp]

/-- **Remark (4) necessary condition (line 901):** If `IsUnit (kronDivDiffMat p X₁)`, then
`p'(μ) ≠ 0` for every eigenvalue `μ` of `X₁`. -/
theorem deriv_eval_ne_zero_of_isUnit_kronDivDiffMat {k : ℕ} {F : Type*} [Field F]
    {p : F[X]} {X₁ : Matrix (Fin k) (Fin k) F} (hu : IsUnit (kronDivDiffMat p X₁))
    {μ : AlgebraicClosure F}
    (hμ : μ ∈ (X₁.charpoly.map (algebraMap F (AlgebraicClosure F))).roots) :
    p.derivative.eval₂ (algebraMap F (AlgebraicClosure F)) μ ≠ 0 := by
  have h := (isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero p X₁).mp hu μ hμ μ hμ
  rw [Matrix.bivariateDivDiff_self, Polynomial.derivative_map, Polynomial.eval_map] at h
  exact h

/-- **Remark (3) scalar case (line 882):** For a `1 × 1` matrix `X₁ : Matrix (Fin 1) (Fin 1) F`,
`IsUnit (kronDivDiffMat p X₁)` holds if and only if `p.derivative.eval (X₁ 0 0) ≠ 0`. -/
theorem isUnit_kronDivDiffMat_finOne_iff {F : Type*} [Field F]
    (p : F[X]) (X₁ : Matrix (Fin 1) (Fin 1) F) :
    IsUnit (kronDivDiffMat p X₁) ↔ p.derivative.eval (X₁ 0 0) ≠ 0 := by
  rw [isUnit_kronDivDiffMat_iff_bivariateDivDiff_ne_zero]
  let K := AlgebraicClosure F
  have hcp : X₁.charpoly = X - C (X₁ 0 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply]
    simp [sub_eq_add_neg]
  have hroots : (X₁.charpoly.map (algebraMap F K)).roots = {algebraMap F K (X₁ 0 0)} := by
    rw [hcp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.roots_X_sub_C]
  rw [hroots]
  simp only [Multiset.mem_singleton, forall_eq, Matrix.bivariateDivDiff_self,
    Polynomial.derivative_map, Polynomial.eval_map, ne_eq]
  exact ⟨fun h h0 ↦ h (by rw [Polynomial.eval₂_at_apply, h0, map_zero]),
    fun h h0 ↦ h (by rw [Polynomial.eval₂_at_apply, map_eq_zero] at h0; exact h0)⟩

end KronDivDiff

/-! ### Recursive block-Toeplitz equations (Equations (2), (4), and (5)) -/

section BlockToeplitzSolver

/-- The leading `(s + 1) * k × (s + 1) * k` block upper-triangular Toeplitz matrix built from
`Xseq : ℕ → Matrix (Fin k) (Fin k) R`. -/
def toeplitzLeadingBlock {k : ℕ} {R : Type*} [Zero R]
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) :
    Matrix (Fin ((s + 1) * k)) (Fin ((s + 1) * k)) R :=
  upperToeplitzMatrixFin fun i : Fin (s + 1) ↦ Xseq i.val

/-- The `(s + 1) * k × k` right-hand column block `[X_{s+1}; X_s; ...; X_1]` (0-indexed:
block row `r : Fin (s + 1)` is `Xseq (s + 1 - r)`). -/
def toeplitzRightCol {k : ℕ} {R : Type*}
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) :
    Matrix (Fin ((s + 1) * k)) (Fin k) R :=
  Matrix.of fun idx c ↦
    let p := (finProdFinEquiv : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k)).symm idx
    Xseq (s + 1 - p.1.val) p.2 c

private lemma toeplitzRightCol_apply_finProd {k : ℕ} {R : Type*}
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) (i : Fin (s + 1)) (r c : Fin k) :
    toeplitzRightCol Xseq s (finProdFinEquiv (i, r)) c = Xseq (s + 1 - i.val) r c := by
  simp only [toeplitzRightCol, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The `(s + 1) * k × k` unit-bottom column `[0; ...; 0; I_k]` appearing on the right-hand side
of Equation (4). -/
def toeplitzUnitCol (s k : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin ((s + 1) * k)) (Fin k) R :=
  Matrix.of fun idx c ↦
    let p := (finProdFinEquiv : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k)).symm idx
    if p.1.val = s ∧ p.2 = c then 1 else 0

private lemma toeplitzUnitCol_apply_finProd (s k : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin (s + 1)) (r c : Fin k) :
    toeplitzUnitCol s k R (finProdFinEquiv (i, r)) c =
      if i.val = s ∧ r = c then 1 else 0 := by
  simp only [toeplitzUnitCol, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The `k × (s + 1) * k` top row block `[X_1, ..., X_{s+1}]` (0-indexed: block col `u : Fin (s
+ 1)`
is `Xseq (u + 1)`). -/
def toeplitzTopRow {k : ℕ} {R : Type*}
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) :
    Matrix (Fin k) (Fin ((s + 1) * k)) R :=
  Matrix.of fun r idx ↦
    let p := (finProdFinEquiv : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k)).symm idx
    Xseq (p.1.val + 1) r p.2

/-- The right-hand side matrix of the `s`-th superdiagonal linear equation (`1 ≤ s`) in Section 7
(Equations , , and ):
- For `s = 1` (`X_2` in 1-based indexing): `1 : Matrix (Fin k) (Fin k) R`.
- For `s = t + 2` (`X_{t+3}` in 1-based indexing):
  `-∑ m ∈ Icc 2 p.natDegree, p_m • ∑ i ∈ range (m - 1), ∑ ν ∈ range (m - 1 - i),
    (Xseq 0)^(m - 2 - i - ν) * toeplitzTopRow Xseq t * (toeplitzLeadingBlock Xseq t)^ν *
      toeplitzRightCol Xseq t * (Xseq 0)^i`. -/
def toeplitzStepRhs {k : ℕ} {R : Type*} [CommRing R]
    (p : R[X]) (Xseq : ℕ → Matrix (Fin k) (Fin k) R) : ℕ → Matrix (Fin k) (Fin k) R
  | 0 => 0
  | 1 => 1
  | t + 2 =>
    -∑ m ∈ Finset.Icc 2 p.natDegree,
      p.coeff m • ∑ i ∈ Finset.range (m - 1), ∑ ν ∈ Finset.range (m - 1 - i),
        (Xseq 0) ^ (m - 2 - i - ν) * toeplitzTopRow Xseq t *
          (toeplitzLeadingBlock Xseq t) ^ ν * toeplitzRightCol Xseq t * (Xseq 0) ^ i

private def finOneProdEquiv (k : ℕ) : Fin 1 × Fin k ≃ Fin k :=
  (Equiv.uniqueProd (Fin k) (Fin 1)).trans (finCongr (by ring))

private lemma finOneProdEquiv_apply (k : ℕ) (i : Fin 1) (r : Fin k) :
    finOneProdEquiv k (i, r) = r := by
  ext; simp [finOneProdEquiv]

private lemma finOneProdEquiv_symm_apply (k : ℕ) (r : Fin k) :
    (finOneProdEquiv k).symm r = (0, r) := by
  apply (finOneProdEquiv k).injective
  simp [finOneProdEquiv_apply]

private def splitLastProdEquiv (s k : ℕ) :
    Fin ((s + 2) * k) ≃ Fin ((s + 1) * k) ⊕ Fin k :=
  (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).symm.trans <|
    (Equiv.prodCongr (finSumFinEquiv (m := s + 1) (n := 1)).symm (Equiv.refl (Fin k))).trans <|
      (Equiv.sumProdDistrib (Fin (s + 1)) (Fin 1) (Fin k)).trans <|
        Equiv.sumCongr (finProdFinEquiv : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k))
          (finOneProdEquiv k)

private lemma splitLastProdEquiv_apply_castSucc (s k : ℕ) (i : Fin (s + 1)) (r : Fin k) :
    splitLastProdEquiv s k (finProdFinEquiv (i.castSucc, r)) =
      Sum.inl (finProdFinEquiv (i, r)) := by
  simp [splitLastProdEquiv, finSumFinEquiv_symm_apply_castSucc]

private lemma splitLastProdEquiv_apply_last (s k : ℕ) (r : Fin k) :
    splitLastProdEquiv s k (finProdFinEquiv (Fin.last (s + 1), r)) = Sum.inr r := by
  have hlast : (finSumFinEquiv (m := s + 1) (n := 1)).symm (Fin.last (s + 1)) = Sum.inr 0 := by
    apply (finSumFinEquiv (m := s + 1) (n := 1)).injective
    simp [finSumFinEquiv, Fin.natAdd, Fin.addCases]
  simp [splitLastProdEquiv, hlast, finOneProdEquiv_apply]

private def splitFirstProdEquiv (s k : ℕ) :
    Fin ((s + 2) * k) ≃ Fin k ⊕ Fin ((s + 1) * k) :=
  (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).symm.trans <|
    (Equiv.prodCongr ((finCongr (by ring : s + 2 = 1 + (s + 1))).trans
      (finSumFinEquiv (m := 1) (n := s + 1)).symm) (Equiv.refl (Fin k))).trans <|
      (Equiv.sumProdDistrib (Fin 1) (Fin (s + 1)) (Fin k)).trans <|
        Equiv.sumCongr (finOneProdEquiv k)
          (finProdFinEquiv : Fin (s + 1) × Fin k ≃ Fin ((s + 1) * k))

private lemma splitFirstProdEquiv_apply_zero (s k : ℕ) (r : Fin k) :
    splitFirstProdEquiv s k (finProdFinEquiv (0, r)) = Sum.inl r := by
  have h0 : (finSumFinEquiv (m := 1) (n := s + 1)).symm
      (finCongr (by ring : s + 2 = 1 + (s + 1)) 0) = Sum.inl 0 := by
    apply (finSumFinEquiv (m := 1) (n := s + 1)).injective
    ext; rfl
  simp only [splitFirstProdEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  rw [h0]
  rfl

private lemma splitFirstProdEquiv_apply_succ (s k : ℕ) (i : Fin (s + 1)) (r : Fin k) :
    splitFirstProdEquiv s k (finProdFinEquiv (i.succ, r)) =
      Sum.inr (finProdFinEquiv (i, r)) := by
  have hs : (finSumFinEquiv (m := 1) (n := s + 1)).symm
      (finCongr (by ring : s + 2 = 1 + (s + 1)) i.succ) = Sum.inr i := by
    apply (finSumFinEquiv (m := 1) (n := s + 1)).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finSumFinEquiv, Fin.natAdd]
    omega
  simp only [splitFirstProdEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  rw [hs]
  rfl

private lemma splitFirstProdEquiv_symm_inl (s k : ℕ) (r : Fin k) :
    (splitFirstProdEquiv s k).symm (Sum.inl r) = finProdFinEquiv (0, r) := by
  apply (splitFirstProdEquiv s k).injective
  simp [splitFirstProdEquiv_apply_zero]

private lemma splitFirstProdEquiv_symm_inr (s k : ℕ) (i : Fin (s + 1)) (r : Fin k) :
    (splitFirstProdEquiv s k).symm (Sum.inr (finProdFinEquiv (i, r))) =
      finProdFinEquiv (i.succ, r) := by
  apply (splitFirstProdEquiv s k).injective
  simp [splitFirstProdEquiv_apply_succ]

private lemma toeplitzLeadingBlock_reindex_splitLast {k : ℕ} {R : Type*} [Zero R]
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) :
    (toeplitzLeadingBlock Xseq (s + 1)).reindex (splitLastProdEquiv s k) (splitLastProdEquiv s k) =
      Matrix.fromBlocks (toeplitzLeadingBlock Xseq s) (toeplitzRightCol Xseq s) 0 (Xseq 0) := by
  ext a b
  obtain ⟨idx₁, rfl⟩ := (splitLastProdEquiv s k).surjective a
  obtain ⟨idx₂, rfl⟩ := (splitLastProdEquiv s k).surjective b
  obtain ⟨⟨i, r⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).surjective idx₁
  obtain ⟨⟨j, c⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).surjective idx₂
  simp only [toeplitzLeadingBlock, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [splitLastProdEquiv_apply_last]
  · have hnot : ¬ (Fin.last (s + 1)).val ≤ j'.castSucc.val := by simp; omega
    rw [dite_eq_right hnot]
    simp [splitLastProdEquiv_apply_last, splitLastProdEquiv_apply_castSucc]
  · have hle : i'.castSucc.val ≤ (Fin.last (s + 1)).val := by simp
    rw [dite_eq_left hle]
    simp [splitLastProdEquiv_apply_castSucc, splitLastProdEquiv_apply_last,
      toeplitzRightCol_apply_finProd]
  · simp only [splitLastProdEquiv_apply_castSucc, Matrix.fromBlocks_apply₁₁,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, upperToeplitzMatrix_apply,
      Fin.val_castSucc]

private lemma toeplitzLeadingBlock_reindex_splitFirst {k : ℕ} {R : Type*} [Zero R]
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ) :
    (toeplitzLeadingBlock Xseq (s + 1)).reindex
      (splitFirstProdEquiv s k) (splitFirstProdEquiv s k) =
      Matrix.fromBlocks (Xseq 0) (toeplitzTopRow Xseq s) 0 (toeplitzLeadingBlock Xseq s) := by
  ext a b
  obtain ⟨idx₁, rfl⟩ := (splitFirstProdEquiv s k).surjective a
  obtain ⟨idx₂, rfl⟩ := (splitFirstProdEquiv s k).surjective b
  obtain ⟨⟨i, r⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).surjective idx₁
  obtain ⟨⟨j, c⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin k ≃ Fin ((s + 2) * k)).surjective idx₂
  simp only [toeplitzLeadingBlock, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [splitFirstProdEquiv_apply_zero]
  · have hle : (0 : Fin (s + 2)).val ≤ j'.succ.val := by simp
    rw [dite_eq_left hle]
    simp only [splitFirstProdEquiv_apply_zero, splitFirstProdEquiv_apply_succ,
      Matrix.fromBlocks_apply₁₂, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
      toeplitzTopRow, Matrix.of_apply, Equiv.symm_apply_apply]
  · have hnot : ¬ i'.succ.val ≤ (0 : Fin (s + 2)).val := by simp
    rw [dite_eq_right hnot]
    simp [splitFirstProdEquiv_apply_zero, splitFirstProdEquiv_apply_succ]
  · simp only [splitFirstProdEquiv_apply_succ, Matrix.fromBlocks_apply₂₂,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, upperToeplitzMatrix_apply,
      Fin.val_succ, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma companionJordanBlockFin_reindex_splitLast {R : Type*} [CommRing R]
    (g : R[X]) (s : ℕ) :
    (companionJordanBlockFin g (s + 2)).reindex
        (splitLastProdEquiv s g.natDegree) (splitLastProdEquiv s g.natDegree) =
      Matrix.fromBlocks (companionJordanBlockFin g (s + 1))
        (toeplitzUnitCol s g.natDegree R) 0 (rowCompanion g.natDegree g) := by
  ext a b
  obtain ⟨idx₁, rfl⟩ := (splitLastProdEquiv s g.natDegree).surjective a
  obtain ⟨idx₂, rfl⟩ := (splitLastProdEquiv s g.natDegree).surjective b
  obtain ⟨⟨i, r⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin g.natDegree ≃ Fin ((s + 2) * g.natDegree)).surjective idx₁
  obtain ⟨⟨j, c⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (s + 2) × Fin g.natDegree ≃ Fin ((s + 2) * g.natDegree)).surjective idx₂
  simp only [companionJordanBlockFin_def, companionJordanBlock_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [splitLastProdEquiv_apply_last]
  · have h1 : Fin.last (s + 1) ≠ j'.castSucc := Fin.ne_of_val_ne (by simp; omega)
    have h2 : ¬ ((Fin.last (s + 1)).val + 1 = j'.castSucc.val) := by simp; omega
    rw [ite_eq_right h1, ite_eq_right (fun h ↦ h2 h.1)]
    simp [splitLastProdEquiv_apply_last, splitLastProdEquiv_apply_castSucc]
  · have h1 : i'.castSucc ≠ Fin.last (s + 1) := Fin.ne_of_val_ne (by simp; omega)
    rw [ite_eq_right h1]
    simp only [splitLastProdEquiv_apply_castSucc, splitLastProdEquiv_apply_last,
      Matrix.fromBlocks_apply₁₂, toeplitzUnitCol, Matrix.of_apply, Equiv.symm_apply_apply,
      Fin.val_castSucc, Fin.val_last]
    by_cases hrc : i'.val + 1 = s + 1 ∧ r = c
    · rw [ite_eq_left hrc, ite_eq_left ⟨by omega, hrc.2⟩]
    · rw [ite_eq_right hrc, ite_eq_right (fun h ↦ hrc ⟨by omega, h.2⟩)]
  · simp only [splitLastProdEquiv_apply_castSucc, Matrix.fromBlocks_apply₁₁,
      Matrix.submatrix_apply, Equiv.symm_apply_apply,
      companionJordanBlock_apply, Fin.castSucc_inj, Fin.val_castSucc]

private lemma aeval_reindex_eq {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m R) (e : m ≃ n) (p : R[X]) :
    aeval (M.reindex e e) p = (aeval M p).reindex e e := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, map_add]
    ext a b
    simp [Matrix.add_apply]
  | monomial k c =>
    have hpow : ∀ s : ℕ, (M.reindex e e) ^ s = (M ^ s).reindex e e := by
      intro s; induction s with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ s ihs =>
        rw [pow_succ, ihs, pow_succ]
        ext a b
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← e.symm.sum_comp]
    rw [aeval_monomial, aeval_monomial, hpow]
    ext a b
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]

private lemma toeplitzRightCol_splitFirst_inl {k : ℕ} {R : Type*}
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (t : ℕ) (r c : Fin k) :
    toeplitzRightCol Xseq (t + 1) ((splitFirstProdEquiv t k).symm (Sum.inl r)) c =
      Xseq (t + 2) r c := by
  rw [splitFirstProdEquiv_symm_inl, toeplitzRightCol_apply_finProd]
  simp

private lemma toeplitzRightCol_splitFirst_inr {k : ℕ} {R : Type*}
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (t : ℕ) (u : Fin ((t + 1) * k)) (c : Fin k) :
    toeplitzRightCol Xseq (t + 1) ((splitFirstProdEquiv t k).symm (Sum.inr u)) c =
      toeplitzRightCol Xseq t u c := by
  obtain ⟨⟨j', r'⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective u
  rw [splitFirstProdEquiv_symm_inr, toeplitzRightCol_apply_finProd,
    toeplitzRightCol_apply_finProd]
  simp

private lemma toeplitzUnitCol_splitFirst_inl (t k : ℕ) (R : Type*) [Zero R] [One R] (r c : Fin k) :
    toeplitzUnitCol (t + 1) k R ((splitFirstProdEquiv t k).symm (Sum.inl r)) c = 0 := by
  rw [splitFirstProdEquiv_symm_inl, toeplitzUnitCol_apply_finProd]
  simp

private lemma toeplitzUnitCol_splitFirst_inr (t k : ℕ) (R : Type*) [Zero R] [One R]
    (u : Fin ((t + 1) * k)) (c : Fin k) :
    toeplitzUnitCol (t + 1) k R ((splitFirstProdEquiv t k).symm (Sum.inr u)) c =
      toeplitzUnitCol t k R u c := by
  obtain ⟨⟨j', r'⟩, rfl⟩ :=
    (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective u
  rw [splitFirstProdEquiv_symm_inr, toeplitzUnitCol_apply_finProd, toeplitzUnitCol_apply_finProd]
  simp

private lemma toeplitzLeadingBlock_pow_splitFirst {k : ℕ} {R : Type*} [CommRing R]
    (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (t q : ℕ) :
    ((toeplitzLeadingBlock Xseq (t + 1)) ^ q).reindex
        (splitFirstProdEquiv t k) (splitFirstProdEquiv t k) =
      Matrix.fromBlocks ((Xseq 0) ^ q)
        (deltaPoly ((X : R[X]) ^ q) (Xseq 0) (toeplitzLeadingBlock Xseq t) (toeplitzTopRow Xseq t))
        0 ((toeplitzLeadingBlock Xseq t) ^ q) := by
  have h1 : (toeplitzLeadingBlock Xseq (t + 1)) ^ q =
      aeval (toeplitzLeadingBlock Xseq (t + 1)) ((X : R[X]) ^ q) := by simp
  rw [h1, ← aeval_reindex_eq, toeplitzLeadingBlock_reindex_splitFirst, aeval_blockUpperTriangular]
  simp

private lemma deltaPoly_toeplitz_top_block {k : ℕ} {R : Type*} [CommRing R]
    (p : R[X]) (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (t : ℕ) (r c : Fin k) :
    deltaPoly p (toeplitzLeadingBlock Xseq (t + 1)) (Xseq 0)
        (toeplitzRightCol Xseq (t + 1)) ((splitFirstProdEquiv t k).symm (Sum.inl r)) c =
      (deltaPoly p (Xseq 0) (Xseq 0) (Xseq (t + 2)) - toeplitzStepRhs p Xseq (t + 2)) r c := by
  rw [deltaPoly_eq_sum, deltaPoly_eq_sum, toeplitzStepRhs, Matrix.sub_apply, Matrix.neg_apply,
    sub_neg_eq_add]
  by_cases hdeg1 : 1 ≤ p.natDegree
  · have hsplit_m : Finset.Icc 1 p.natDegree = insert 1 (Finset.Icc 2 p.natDegree) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_m, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Matrix.add_apply]
    have hm1 : (p.coeff 1 • ∑ i ∈ Finset.range 1,
        (toeplitzLeadingBlock Xseq (t + 1)) ^ (1 - 1 - i) *
          toeplitzRightCol Xseq (t + 1) * (Xseq 0) ^ i)
        ((splitFirstProdEquiv t k).symm (Sum.inl r)) c =
        (p.coeff 1 • ∑ i ∈ Finset.range 1,
          (Xseq 0) ^ (1 - 1 - i) * Xseq (t + 2) * (Xseq 0) ^ i) r c := by
      simp [toeplitzRightCol_splitFirst_inl]
    rw [hm1]
    simp only [add_assoc]
    congr 1
    rw [Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_add]
    congr 1
    rw [Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hsplit_i : ∀ f : ℕ → R, ∑ i ∈ Finset.range m, f i =
        (∑ i ∈ Finset.range (m - 1), f i) + f (m - 1) := by
      intro f; conv_lhs => rw [hm_eq, Finset.sum_range_succ]
    rw [hsplit_i, hsplit_i]
    conv_rhs => rw [add_right_comm]
    have hlast_i :
        ((toeplitzLeadingBlock Xseq (t + 1)) ^ (m - 1 - (m - 1)) *
          toeplitzRightCol Xseq (t + 1) * (Xseq 0) ^ (m - 1))
          ((splitFirstProdEquiv t k).symm (Sum.inl r)) c =
        ((Xseq 0) ^ (m - 1 - (m - 1)) * Xseq (t + 2) * (Xseq 0) ^ (m - 1)) r c := by
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
      simp only [Matrix.mul_apply, toeplitzRightCol_splitFirst_inl]
    simp only [hlast_i]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m - 1 := Finset.mem_range.mp hi
    let q := m - 1 - i
    have hq_pos : 1 ≤ q := by omega
    have hpow_re := toeplitzLeadingBlock_pow_splitFirst Xseq t q
    have hprod_row : ∀ c' : Fin k, ((toeplitzLeadingBlock Xseq (t + 1)) ^ q *
        toeplitzRightCol Xseq (t + 1)) ((splitFirstProdEquiv t k).symm (Sum.inl r)) c' =
        ((Xseq 0) ^ q * Xseq (t + 2) +
          deltaPoly ((X : R[X]) ^ q) (Xseq 0)
            (toeplitzLeadingBlock Xseq t) (toeplitzTopRow Xseq t) *
            toeplitzRightCol Xseq t) r c' := by
      intro c'
      rw [Matrix.mul_apply, ← (splitFirstProdEquiv t k).symm.sum_comp, Fintype.sum_sum_type,
        Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      · refine Finset.sum_congr rfl fun r' _ ↦ ?_
        have h1 := congr_fun₂ hpow_re (Sum.inl r) (Sum.inl r')
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁] at h1
        rw [h1, toeplitzRightCol_splitFirst_inl]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h1 := congr_fun₂ hpow_re (Sum.inl r) (Sum.inr u)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂] at h1
        rw [h1, toeplitzRightCol_splitFirst_inr]
    have hleft_mul : ((toeplitzLeadingBlock Xseq (t + 1)) ^ (m - 1 - i) *
        toeplitzRightCol Xseq (t + 1) * (Xseq 0) ^ i)
        ((splitFirstProdEquiv t k).symm (Sum.inl r)) c =
        ((Xseq 0) ^ q * Xseq (t + 2) * (Xseq 0) ^ i +
          deltaPoly ((X : R[X]) ^ q) (Xseq 0)
            (toeplitzLeadingBlock Xseq t) (toeplitzTopRow Xseq t) *
            toeplitzRightCol Xseq t * (Xseq 0) ^ i) r c := by
      change ((toeplitzLeadingBlock Xseq (t + 1)) ^ q *
        toeplitzRightCol Xseq (t + 1) * (Xseq 0) ^ i)
        ((splitFirstProdEquiv t k).symm (Sum.inl r)) c = _
      rw [Matrix.mul_apply]
      simp only [hprod_row, Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
    simp only [hleft_mul]
    dsimp only [q]
    refine congr_arg ((Xseq 0 ^ (m - 1 - i) * Xseq (t + 2) * Xseq 0 ^ i) r c + ·) ?_
    simp only [deltaPoly_X_pow]
    have hq_sub : q - 1 = m - 2 - i := by omega
    rw [hq_sub, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply]
  · have hemp1 : Finset.Icc 1 p.natDegree = ∅ := Finset.Icc_eq_empty (by omega)
    have hemp2 : Finset.Icc 2 p.natDegree = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp1, hemp2]

private lemma deltaPoly_toeplitz_bot_block {k : ℕ} {R : Type*} [CommRing R]
    (p : R[X]) (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (t : ℕ)
    (u : Fin ((t + 1) * k)) (c : Fin k) :
    deltaPoly p (toeplitzLeadingBlock Xseq (t + 1)) (Xseq 0)
        (toeplitzRightCol Xseq (t + 1)) ((splitFirstProdEquiv t k).symm (Sum.inr u)) c =
      deltaPoly p (toeplitzLeadingBlock Xseq t) (Xseq 0) (toeplitzRightCol Xseq t) u c := by
  rw [deltaPoly_eq_sum, deltaPoly_eq_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let q := m - 1 - i
  have hpow_re := toeplitzLeadingBlock_pow_splitFirst Xseq t q
  have hprod_bot : ∀ c' : Fin k, ((toeplitzLeadingBlock Xseq (t + 1)) ^ q *
      toeplitzRightCol Xseq (t + 1)) ((splitFirstProdEquiv t k).symm (Sum.inr u)) c' =
      ((toeplitzLeadingBlock Xseq t) ^ q * toeplitzRightCol Xseq t) u c' := by
    intro c'
    rw [Matrix.mul_apply, ← (splitFirstProdEquiv t k).symm.sum_comp,
      Fintype.sum_sum_type, Matrix.mul_apply]
    have hzero_top : ∑ r' : Fin k,
        ((toeplitzLeadingBlock Xseq (t + 1)) ^ q)
          ((splitFirstProdEquiv t k).symm (Sum.inr u))
          ((splitFirstProdEquiv t k).symm (Sum.inl r')) *
          toeplitzRightCol Xseq (t + 1) ((splitFirstProdEquiv t k).symm (Sum.inl r')) c' = 0 := by
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      have h1 := congr_fun₂ hpow_re (Sum.inr u) (Sum.inl r')
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h1
      rw [h1, zero_mul]
    rw [hzero_top, zero_add]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have h1 := congr_fun₂ hpow_re (Sum.inr u) (Sum.inr u')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₂₂] at h1
    rw [h1, toeplitzRightCol_splitFirst_inr]
  simp only [q] at hprod_bot
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hprod_bot j]

private lemma deltaPoly_toeplitzLeadingBlock_eq_unitCol_iff {k : ℕ} {R : Type*} [CommRing R]
    (p : R[X]) (Xseq : ℕ → Matrix (Fin k) (Fin k) R) (s : ℕ)
    (hprev : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      deltaPoly p (Xseq 0) (Xseq 0) (Xseq t) = toeplitzStepRhs p Xseq t) :
    deltaPoly p (toeplitzLeadingBlock Xseq s) (Xseq 0) (toeplitzRightCol Xseq s) =
      toeplitzUnitCol s k R ↔
      deltaPoly p (Xseq 0) (Xseq 0) (Xseq (s + 1)) = toeplitzStepRhs p Xseq (s + 1) := by
  induction s with
  | zero =>
    let e0 : Fin (1 * k) ≃ Fin k :=
      (finProdFinEquiv : Fin 1 × Fin k ≃ Fin (1 * k)).symm.trans (finOneProdEquiv k)
    have he0_symm : ∀ r : Fin k, e0.symm r = finProdFinEquiv (0, r) := by
      intro r; simp [e0, finOneProdEquiv_symm_apply]
    have hL : (toeplitzLeadingBlock Xseq 0).reindex e0 e0 = Xseq 0 := by
      ext r c
      simp [toeplitzLeadingBlock, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
        he0_symm]
    have hZ : (toeplitzRightCol Xseq 0).submatrix e0.symm id = Xseq 1 := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, he0_symm, toeplitzRightCol_apply_finProd]
      simp
    have hU : (toeplitzUnitCol 0 k R).submatrix e0.symm id = 1 := by
      ext r c
      simp [Matrix.submatrix_apply, he0_symm, toeplitzUnitCol_apply_finProd, Matrix.one_apply]
    have hdd : (deltaPoly p (toeplitzLeadingBlock Xseq 0) (Xseq 0)
        (toeplitzRightCol Xseq 0)).submatrix e0.symm id =
        deltaPoly p (Xseq 0) (Xseq 0) (Xseq 1) := by
      ext r c
      rw [Matrix.submatrix_apply, id_eq, deltaPoly_eq_sum, deltaPoly_eq_sum,
        Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.sum_apply, Matrix.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : ∀ t : ℕ, (toeplitzLeadingBlock Xseq 0) ^ t =
          ((Xseq 0) ^ t).reindex e0.symm e0.symm := by
        intro t; induction t with
        | zero => ext a b; simp [Matrix.one_apply]
        | succ t iht =>
          ext idx₁ idx₂
          obtain ⟨r₁, rfl⟩ := e0.symm.surjective idx₁
          obtain ⟨r₂, rfl⟩ := e0.symm.surjective idx₂
          rw [pow_succ, iht, pow_succ]
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          rw [← e0.symm.sum_comp]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hL_rc := congr_fun₂ hL u r₂
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hL_rc
          simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
          rw [hL_rc]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [hpow, Matrix.mul_apply, ← e0.symm.sum_comp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      have hZ_uc := congr_fun₂ hZ u j
      simp only [Matrix.submatrix_apply, id_eq] at hZ_uc
      rw [hZ_uc]
    constructor
    · intro h
      have h1 := congr_arg (fun M ↦ M.submatrix e0.symm id) h
      rw [hdd, hU] at h1
      simpa [toeplitzStepRhs] using h1
    · intro h
      ext idx c
      obtain ⟨r, rfl⟩ := e0.symm.surjective idx
      have h1 : (deltaPoly p (toeplitzLeadingBlock Xseq 0) (Xseq 0)
          (toeplitzRightCol Xseq 0)).submatrix e0.symm id r c =
          (toeplitzUnitCol 0 k R).submatrix e0.symm id r c := by
        rw [hdd, hU, h]
        rfl
      exact h1
  | succ t ih =>
    have hprev_t : ∀ u : ℕ, 1 ≤ u → u ≤ t →
        deltaPoly p (Xseq 0) (Xseq 0) (Xseq u) = toeplitzStepRhs p Xseq u :=
      fun u hu1 hut ↦ hprev u hu1 (Nat.le_succ_of_le hut)
    have hbot_eq : deltaPoly p (toeplitzLeadingBlock Xseq t) (Xseq 0)
        (toeplitzRightCol Xseq t) = toeplitzUnitCol t k R :=
      (ih hprev_t).mpr (hprev (t + 1) (by omega) le_rfl)
    let eF := splitFirstProdEquiv t k
    constructor
    · intro h
      ext r c
      have h1 := congr_fun₂ h (eF.symm (Sum.inl r)) c
      rw [deltaPoly_toeplitz_top_block, toeplitzUnitCol_splitFirst_inl,
        Matrix.sub_apply, sub_eq_zero] at h1
      exact h1
    · intro h
      ext idx c
      obtain ⟨z, rfl⟩ := eF.symm.surjective idx
      rcases z with r | u
      · rw [deltaPoly_toeplitz_top_block, h, sub_self, Matrix.zero_apply,
          toeplitzUnitCol_splitFirst_inl]
      · rw [deltaPoly_toeplitz_bot_block, hbot_eq, toeplitzUnitCol_splitFirst_inr]

/-- **Section 7 inductive block-Toeplitz characterization (Equations ,
, and ).**
For `1 ≤ d`, `aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d` holds if and
only if:
1. `aeval (Xseq ⟨0, hd⟩) p = rowCompanion g.natDegree g`, and
2. for every `s : Fin d` with `1 ≤ s.val`,
   `deltaPoly p (Xseq ⟨0, hd⟩) (Xseq ⟨0, hd⟩) (Xseq s)` equals
   `toeplitzStepRhs p (fun m ↦ if hm : m < d then Xseq ⟨m, hm⟩ else 0) s.val`. -/
theorem aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff {R : Type*} [CommRing R]
    (g : R[X]) {d : ℕ} (hd : 1 ≤ d)
    (Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) R) (p : R[X]) :
    aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d ↔
      aeval (Xseq ⟨0, hd⟩) p = rowCompanion g.natDegree g ∧
      ∀ s : Fin d, 1 ≤ s.val →
        deltaPoly p (Xseq ⟨0, hd⟩) (Xseq ⟨0, hd⟩) (Xseq s) =
          toeplitzStepRhs p (fun m ↦ if hm : m < d then Xseq ⟨m, hm⟩ else 0) s.val := by
  let Xext : ℕ → Matrix (Fin g.natDegree) (Fin g.natDegree) R :=
    fun m ↦ if hm : m < d then Xseq ⟨m, hm⟩ else 0
  have hXseq_eq : ∀ s : Fin d, Xext s.val = Xseq s := fun s ↦ dite_eq_left s.isLt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hlead : upperToeplitzMatrixFin Xseq = toeplitzLeadingBlock Xext m := by
    ext idx₁ idx₂
    simp [upperToeplitzMatrixFin_def, toeplitzLeadingBlock, upperToeplitzMatrix_apply, hXseq_eq]
  rw [hlead, ← hXseq_eq ⟨0, hd⟩]
  suffices hrec : ∀ (s : ℕ) (hs : s ≤ m),
      aeval (toeplitzLeadingBlock Xext s) p = companionJordanBlockFin g (s + 1) ↔
        aeval (Xext 0) p = rowCompanion g.natDegree g ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ s →
          deltaPoly p (Xext 0) (Xext 0) (Xext t) = toeplitzStepRhs p Xext t by
    rw [hrec m le_rfl]
    refine ⟨fun ⟨h0, hsteps⟩ ↦ ⟨h0, fun s hs1 ↦ ?_⟩,
      fun ⟨h0, hsteps⟩ ↦ ⟨h0, fun t ht1 htm ↦ ?_⟩⟩
    · rw [← hXseq_eq s]
      exact hsteps s.val hs1 (Nat.lt_succ_iff.mp s.isLt)
    · have h1 := hsteps ⟨t, Nat.lt_succ_of_le htm⟩ ht1
      rw [← hXseq_eq ⟨t, Nat.lt_succ_of_le htm⟩] at h1
      exact h1
  intro s hs
  induction s with
  | zero =>
    let e0 : Fin (1 * g.natDegree) ≃ Fin g.natDegree :=
      (finProdFinEquiv : Fin 1 × Fin g.natDegree ≃ Fin (1 * g.natDegree)).symm.trans
        (finOneProdEquiv g.natDegree)
    have he0_symm : ∀ r : Fin g.natDegree, e0.symm r = finProdFinEquiv (0, r) := by
      intro r; simp [e0, finOneProdEquiv_symm_apply]
    have hL : (toeplitzLeadingBlock Xext 0).reindex e0 e0 = Xext 0 := by
      ext r c
      simp [toeplitzLeadingBlock, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
        he0_symm]
    have hR : (companionJordanBlockFin g 1).reindex e0 e0 = rowCompanion g.natDegree g := by
      ext r c; simp [companionJordanBlockFin_def, companionJordanBlock_apply, he0_symm]
    constructor
    · intro h
      refine ⟨?_, fun t ht1 ht0 ↦ by omega⟩
      have h2 := congr_arg (Matrix.reindex e0 e0) h
      rw [← aeval_reindex_eq, hL, hR] at h2
      exact h2
    · rintro ⟨h0, _⟩
      apply (Matrix.reindex e0 e0).injective
      rw [← aeval_reindex_eq, hL, hR, h0]
  | succ s ih =>
    have ih' := ih (Nat.le_of_succ_le hs)
    let eL := splitLastProdEquiv s g.natDegree
    have hre_lhs : (aeval (toeplitzLeadingBlock Xext (s + 1)) p).reindex eL eL =
        Matrix.fromBlocks (aeval (toeplitzLeadingBlock Xext s) p)
          (deltaPoly p (toeplitzLeadingBlock Xext s) (Xext 0) (toeplitzRightCol Xext s))
          0 (aeval (Xext 0) p) := by
      rw [← aeval_reindex_eq, toeplitzLeadingBlock_reindex_splitLast, aeval_blockUpperTriangular]
    have hre_rhs : (companionJordanBlockFin g (s + 2)).reindex eL eL =
        Matrix.fromBlocks (companionJordanBlockFin g (s + 1))
          (toeplitzUnitCol s g.natDegree R) 0 (rowCompanion g.natDegree g) :=
      companionJordanBlockFin_reindex_splitLast g s
    constructor
    · intro h
      have h1 := congr_arg (Matrix.reindex eL eL) h
      rw [hre_lhs, hre_rhs] at h1
      have h11 : aeval (toeplitzLeadingBlock Xext s) p = companionJordanBlockFin g (s + 1) := by
        ext a b; exact congr_fun₂ h1 (Sum.inl a) (Sum.inl b)
      have h12 : deltaPoly p (toeplitzLeadingBlock Xext s) (Xext 0) (toeplitzRightCol Xext s) =
          toeplitzUnitCol s g.natDegree R := by
        ext a b; exact congr_fun₂ h1 (Sum.inl a) (Sum.inr b)
      rcases ih'.mp h11 with ⟨h0, hprev⟩
      refine ⟨h0, fun t ht1 hts ↦ ?_⟩
      by_cases hle : t ≤ s
      · exact hprev t ht1 hle
      · have hteq : t = s + 1 := by omega
        subst hteq
        exact (deltaPoly_toeplitzLeadingBlock_eq_unitCol_iff p Xext s hprev).mp h12
    · rintro ⟨h0, hsteps⟩
      have hprev : ∀ t : ℕ, 1 ≤ t → t ≤ s →
          deltaPoly p (Xext 0) (Xext 0) (Xext t) = toeplitzStepRhs p Xext t :=
        fun t ht1 hts ↦ hsteps t ht1 (Nat.le_succ_of_le hts)
      have h11 := ih'.mpr ⟨h0, hprev⟩
      have h12 := (deltaPoly_toeplitzLeadingBlock_eq_unitCol_iff p Xext s hprev).mpr
        (hsteps (s + 1) (by omega) le_rfl)
      apply (Matrix.reindex eL eL).injective
      rw [hre_lhs, hre_rhs, h11, h12, h0]

private lemma toeplitzStepRhs_congr {k : ℕ} {R : Type*} [CommRing R] (p : R[X])
    (f₁ f₂ : ℕ → Matrix (Fin k) (Fin k) R) (m : ℕ)
    (hagree : ∀ r < m, f₁ r = f₂ r) :
    toeplitzStepRhs p f₁ m = toeplitzStepRhs p f₂ m := by
  rcases m with _ | _ | t
  · rfl
  · rfl
  · have hf0 : f₁ 0 = f₂ 0 := hagree 0 (by omega)
    have htop : toeplitzTopRow f₁ t = toeplitzTopRow f₂ t := by
      ext r c
      obtain ⟨⟨u, c'⟩, rfl⟩ :=
        (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective c
      simp only [toeplitzTopRow, Matrix.of_apply, Equiv.symm_apply_apply]
      exact congr_fun₂ (hagree (u.val + 1) (by omega)) r c'
    have hlead : toeplitzLeadingBlock f₁ t = toeplitzLeadingBlock f₂ t := by
      ext a b
      obtain ⟨⟨i, r⟩, rfl⟩ :=
        (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective a
      obtain ⟨⟨j, c⟩, rfl⟩ :=
        (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective b
      simp only [toeplitzLeadingBlock, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      split_ifs with hle
      · exact congr_fun₂ (hagree (j.val - i.val) (by omega)) r c
      · rfl
    have hcol : toeplitzRightCol f₁ t = toeplitzRightCol f₂ t := by
      ext a c
      obtain ⟨⟨i, r⟩, rfl⟩ :=
        (finProdFinEquiv : Fin (t + 1) × Fin k ≃ Fin ((t + 1) * k)).surjective a
      simp only [toeplitzRightCol, Matrix.of_apply, Equiv.symm_apply_apply]
      exact congr_fun₂ (hagree (t + 1 - i.val) (by omega)) r c
    simp only [toeplitzStepRhs, hf0, htop, hlead, hcol]

private noncomputable def toeplitzSeqPrefix {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (eΔ : Matrix (Fin k) (Fin k) F ≃ Matrix (Fin k) (Fin k) F)
    (X₁ : Matrix (Fin k) (Fin k) F) : ℕ → (ℕ → Matrix (Fin k) (Fin k) F)
  | 0 => fun _ ↦ X₁
  | N + 1 =>
    let prev := toeplitzSeqPrefix p eΔ X₁ N
    Function.update prev (N + 1) (eΔ.symm (toeplitzStepRhs p prev (N + 1)))

private lemma toeplitzSeqPrefix_agree {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (eΔ : Matrix (Fin k) (Fin k) F ≃ Matrix (Fin k) (Fin k) F)
    (X₁ : Matrix (Fin k) (Fin k) F) :
    ∀ (N M r : ℕ), r ≤ N → N ≤ M →
      toeplitzSeqPrefix p eΔ X₁ M r = toeplitzSeqPrefix p eΔ X₁ N r := by
  intro N M r hrN hNM
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M' hNM' ih =>
    have hne : r ≠ M' + 1 := by omega
    simp only [toeplitzSeqPrefix, Function.update_of_ne hne]
    exact ih

private noncomputable def toeplitzSeqFun {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (eΔ : Matrix (Fin k) (Fin k) F ≃ Matrix (Fin k) (Fin k) F)
    (X₁ : Matrix (Fin k) (Fin k) F) (m : ℕ) : Matrix (Fin k) (Fin k) F :=
  toeplitzSeqPrefix p eΔ X₁ m m

private lemma toeplitzSeqFun_zero {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (eΔ : Matrix (Fin k) (Fin k) F ≃ Matrix (Fin k) (Fin k) F)
    (X₁ : Matrix (Fin k) (Fin k) F) :
    toeplitzSeqFun p eΔ X₁ 0 = X₁ := rfl

private lemma toeplitzSeqFun_succ {k : ℕ} {F : Type*} [Field F]
    (p : F[X]) (eΔ : Matrix (Fin k) (Fin k) F ≃ Matrix (Fin k) (Fin k) F)
    (X₁ : Matrix (Fin k) (Fin k) F) (m : ℕ) (hm1 : 1 ≤ m) :
    toeplitzSeqFun p eΔ X₁ m =
      eΔ.symm (toeplitzStepRhs p (fun r ↦ if r < m then toeplitzSeqFun p eΔ X₁ r else 0) m) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
  have h1 : toeplitzSeqFun p eΔ X₁ (N + 1) =
      eΔ.symm (toeplitzStepRhs p (toeplitzSeqPrefix p eΔ X₁ N) (N + 1)) := by
    simp only [toeplitzSeqFun, toeplitzSeqPrefix, Function.update_self]
  have hrhs : toeplitzStepRhs p (toeplitzSeqPrefix p eΔ X₁ N) (N + 1) =
      toeplitzStepRhs p (fun r ↦ if r < N + 1 then toeplitzSeqFun p eΔ X₁ r else 0) (N + 1) := by
    refine toeplitzStepRhs_congr p _ _ (N + 1) fun r hr ↦ ?_
    rw [ite_eq_left hr]
    exact toeplitzSeqPrefix_agree p eΔ X₁ r N r le_rfl (Nat.lt_succ_iff.mp hr)
  rw [h1, hrhs]

private lemma existsUnique_upperToeplitz_sol_of_equiv {F : Type*} [Field F]
    (g : F[X]) {d : ℕ} (hd : 1 ≤ d) (p : F[X])
    {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F}
    (hX₁ : aeval X₁ p = rowCompanion g.natDegree g)
    (eΔ : Matrix (Fin g.natDegree) (Fin g.natDegree) F ≃
      Matrix (Fin g.natDegree) (Fin g.natDegree) F)
    (heΔ : ∀ Z, eΔ Z = deltaPoly p X₁ X₁ Z) :
    ∃! Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F,
      Xseq ⟨0, hd⟩ = X₁ ∧
      aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d := by
  let Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F :=
    fun s ↦ toeplitzSeqFun p eΔ X₁ s.val
  have hXseq0 : Xseq ⟨0, hd⟩ = X₁ := toeplitzSeqFun_zero p eΔ X₁
  refine ⟨Xseq, ⟨hXseq0, ?_⟩, ?_⟩
  · rw [aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff g hd Xseq p]
    refine ⟨by rw [hXseq0]; exact hX₁, fun s hs1 ↦ ?_⟩
    rw [hXseq0]
    have hval : Xseq s =
        eΔ.symm (toeplitzStepRhs p
          (fun r ↦ if r < s.val then toeplitzSeqFun p eΔ X₁ r else 0) s.val) :=
      toeplitzSeqFun_succ p eΔ X₁ s.val hs1
    have happ := congr_arg eΔ hval
    rw [eΔ.apply_symm_apply, heΔ] at happ
    rw [happ]
    refine toeplitzStepRhs_congr p _ _ s.val fun r hr ↦ ?_
    rw [ite_eq_left hr, dite_eq_left (Nat.lt_trans hr s.isLt)]
  · rintro Yseq ⟨hY0, hYsol⟩
    rw [aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff g hd Yseq p] at hYsol
    rcases hYsol with ⟨_, hYsteps⟩
    ext s r c
    suffices h_eq_m : ∀ (m : ℕ) (hm : m < d), Yseq ⟨m, hm⟩ = toeplitzSeqFun p eΔ X₁ m by
      exact congr_fun₂ (h_eq_m s.val s.isLt) r c
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm
      cases m with
      | zero =>
        rw [toeplitzSeqFun_zero]
        exact hY0
      | succ t =>
        have hstep := hYsteps ⟨t + 1, hm⟩ (Nat.succ_pos t)
        rw [hY0] at hstep
        have heq_rhs :
            toeplitzStepRhs p (fun m' ↦ if hm' : m' < d then Yseq ⟨m', hm'⟩ else 0) (t + 1) =
            toeplitzStepRhs p
              (fun r' ↦ if r' < t + 1 then toeplitzSeqFun p eΔ X₁ r' else 0) (t + 1) := by
          refine toeplitzStepRhs_congr p _ _ (t + 1) fun r' hr' ↦ ?_
          rw [dite_eq_left (Nat.lt_trans hr' hm), ite_eq_left hr']
          exact ihm r' hr' (Nat.lt_trans hr' hm)
        rw [heq_rhs, ← heΔ] at hstep
        rw [toeplitzSeqFun_succ p eΔ X₁ (t + 1) (Nat.succ_pos t), ← hstep, eΔ.symm_apply_apply]

/-- **Remark (1) unique extension when `IsUnit (kronDivDiffMat p X₁)`.**
Over a field `F`, given `X₁` with `aeval X₁ p = rowCompanion g.natDegree g` and
`IsUnit (kronDivDiffMat p X₁)`, there exists a unique sequence `Xseq : Fin d → Matrix _ _ F` with
`Xseq ⟨0, hd⟩ = X₁` and `aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d`. -/
theorem existsUnique_upperToeplitz_sol_of_isUnit {F : Type*} [Field F]
    (g : F[X]) {d : ℕ} (hd : 1 ≤ d) (p : F[X])
    {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F}
    (hX₁ : aeval X₁ p = rowCompanion g.natDegree g)
    (hu : IsUnit (kronDivDiffMat p X₁)) :
    ∃! Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F,
      Xseq ⟨0, hd⟩ = X₁ ∧
      aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d :=
  existsUnique_upperToeplitz_sol_of_equiv g hd p hX₁
    (Equiv.ofBijective (deltaPoly p X₁ X₁)
      ((isUnit_kronDivDiffMat_iff_bijective_deltaPoly p X₁).mp hu))
    (fun _ ↦ rfl)

/-- **Theorem 7.1(v) block-level infinity ((v), line 979):**
Over an infinite field `F` (such as `[CharZero F]`), if `2 ≤ d`, `Xseq` solves
`aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d`, and
`¬ IsUnit (kronDivDiffMat p (Xseq ⟨0, _⟩))`, then there are infinitely many solutions
`Y : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F` to
`aeval Y p = companionJordanBlockFin g d`. -/
theorem infinite_upperToeplitz_sol_of_not_isUnit {F : Type*} [Field F] [Infinite F]
    (g : F[X]) {d : ℕ} (hd : 2 ≤ d) (p : F[X])
    (Xseq : Fin d → Matrix (Fin g.natDegree) (Fin g.natDegree) F)
    (hsol : aeval (upperToeplitzMatrixFin Xseq) p = companionJordanBlockFin g d)
    (hnot_unit : ¬ IsUnit (kronDivDiffMat p (Xseq ⟨0, by omega⟩))) :
    Set.Infinite {Y : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F |
      aeval Y p = companionJordanBlockFin g d} := by
  let X₁ := Xseq ⟨0, by omega⟩
  have hnot_bij : ¬ Function.Bijective (deltaPoly p X₁ X₁) := by
    rwa [isUnit_kronDivDiffMat_iff_bijective_deltaPoly] at hnot_unit
  let L : Matrix (Fin g.natDegree) (Fin g.natDegree) F →ₗ[F]
      Matrix (Fin g.natDegree) (Fin g.natDegree) F :=
    { toFun := deltaPoly p X₁ X₁
      map_add' := fun Z₁ Z₂ ↦ by simpa [one_smul] using deltaPoly_linear_Z p X₁ X₁ 1 1 Z₁ Z₂
      map_smul' := fun c Z ↦ by
        have h := deltaPoly_linear_Z p X₁ X₁ c 0 Z 0
        simpa using h }
  have hnot_inj : ¬ Function.Injective ⇑L := fun hinj ↦
    hnot_bij ((deltaPoly_injective_iff_bijective p X₁).mp hinj)
  rw [← LinearMap.ker_eq_bot] at hnot_inj
  have hker_ne_bot : L.ker ≠ ⊥ := hnot_inj
  rw [Submodule.ne_bot_iff] at hker_ne_bot
  obtain ⟨Z₀, hZ₀_ker, hZ₀_ne⟩ := hker_ne_bot
  have hZ₀_delta : deltaPoly p X₁ X₁ Z₀ = 0 := LinearMap.mem_ker.mp hZ₀_ker
  let sLast : Fin d := ⟨d - 1, by omega⟩
  let fam : F → Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F := fun c ↦
    upperToeplitzMatrixFin (Function.update Xseq sLast (Xseq sLast + c • Z₀))
  have hfam_mem : ∀ c : F, fam c ∈
      {Y : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F |
        aeval Y p = companionJordanBlockFin g d} := by
    intro c
    change aeval (upperToeplitzMatrixFin _) p = _
    rw [aeval_upperToeplitzMatrixFin_eq_companionJordanBlockFin_iff g (by omega) _ p] at hsol ⊢
    rcases hsol with ⟨h0, hsteps⟩
    have hupd0 : Function.update Xseq sLast (Xseq sLast + c • Z₀) ⟨0, by omega⟩ =
        Xseq ⟨0, by omega⟩ := by
      rw [Function.update_of_ne]
      intro h; have hv := congr_arg Fin.val h; simp [sLast] at hv; omega
    refine ⟨by rwa [hupd0], fun s hs1 ↦ ?_⟩
    rw [hupd0]
    have hrhs_same :
        toeplitzStepRhs p (fun m ↦ if hm : m < d then
          Function.update Xseq sLast (Xseq sLast + c • Z₀) ⟨m, hm⟩ else 0) s.val =
        toeplitzStepRhs p (fun m ↦ if hm : m < d then Xseq ⟨m, hm⟩ else 0) s.val := by
      refine toeplitzStepRhs_congr p _ _ s.val fun r hr ↦ ?_
      rw [dite_eq_left (by omega), dite_eq_left (by omega), Function.update_of_ne]
      intro h; have hv := congr_arg Fin.val h; simp [sLast] at hv; omega
    rw [hrhs_same]
    by_cases hs_last : s = sLast
    · subst hs_last
      rw [Function.update_self]
      have hlin : deltaPoly p (Xseq ⟨0, by omega⟩) (Xseq ⟨0, by omega⟩) (Xseq sLast + c • Z₀) =
          1 • deltaPoly p (Xseq ⟨0, by omega⟩) (Xseq ⟨0, by omega⟩) (Xseq sLast) +
          c • deltaPoly p (Xseq ⟨0, by omega⟩) (Xseq ⟨0, by omega⟩) Z₀ := by
        simpa using deltaPoly_linear_Z p (Xseq ⟨0, by omega⟩) (Xseq ⟨0, by omega⟩) 1 c
          (Xseq sLast) Z₀
      rw [hlin, one_smul, show Xseq ⟨0, by omega⟩ = X₁ from rfl, hZ₀_delta, smul_zero, add_zero]
      exact hsteps sLast hs1
    · rw [Function.update_of_ne hs_last]
      exact hsteps s hs1
  have hfam_inj : Function.Injective fam := by
    intro c₁ c₂ heq
    have hne_ex : ∃ r₀ c₀, Z₀ r₀ c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hZ₀_ne (Matrix.ext hall)
    obtain ⟨r₀, c₀, hZ₀_rc⟩ := hne_ex
    have hsLast_eq : (⟨sLast.val, by omega⟩ : Fin d) = sLast := Fin.ext rfl
    have hrc := congr_fun₂ heq
      (finProdFinEquiv (⟨0, by omega⟩, r₀))
      (finProdFinEquiv (sLast, c₀))
    simp only [fam, upperToeplitzMatrixFin_def, upperToeplitzMatrix_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Nat.zero_le, ↓reduceDIte,
      Nat.sub_zero, hsLast_eq, Function.update_self, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hrc
    have hsub : (c₁ - c₂) * Z₀ r₀ c₀ = 0 := by linear_combination hrc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hZ₀_rc)
  exact Set.infinite_range_of_injective hfam_inj |>.mono (Set.range_subset_iff.mpr hfam_mem)

end BlockToeplitzSolver

end Papers.arxiv_2205_15682
