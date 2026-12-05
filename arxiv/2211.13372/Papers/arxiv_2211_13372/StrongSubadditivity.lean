module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v1), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.OperatorWeakMonotonicity

import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Strong Subadditivity of Quantum Entropy, Pure-State Mirror Identity, and Purification Duality

This module formalizes the bipartite pure-state functional-calculus mirror identity, Lieb–Ruskai
strong subadditivity of von Neumann entropy, and its purification equivalence with weak
monotonicity from Lin, Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023), `arXiv:2211.13372v1`,
Sections 1–2):

1. `one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec`: the bipartite pure-state
   functional-calculus mirror identity
   $$(I_m \otimes f(\tau_R))\,\psi = (f(\tau_L) \otimes I_n)\,\psi$$
   for any `f : ℝ → ℝ` and bipartite vector `ψ : m × n → 𝕜` with pure-state matrix
   `τ = vecMulVec ψ (star ψ)`, right marginal `τ_R = τ.partialTraceLeft`, and left marginal
   `τ_L = τ.partialTraceRight`.
2. `purificationMarginalDAB`, `purificationMarginalDAB_def`,
   `isDensityMatrix_purificationMarginalDAB`, `strong_subadditivity`,
   `purification_weak_monotonicity_strong_subadditivity_duality`, and
   `weak_monotonicity_of_strong_subadditivity`: Lieb–Ruskai strong subadditivity for all tripartite
   density matrices deduced from `weak_monotonicity` via canonical purification, together with the
   converse purification reduction establishing the equivalence between weak monotonicity and
   strong subadditivity (see `OperatorExtensionSSA` for Kim's operator extension of strong
   subadditivity).

## Main declarations

- `Papers.arxiv_2211_13372.cfc_transpose_of_isHermitian`: continuous functional calculus commutes
  with matrix transposition on Hermitian matrices.
- `Papers.arxiv_2211_13372.one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec`: bipartite
  pure-state continuous functional calculus mirror identity.
- `Papers.arxiv_2211_13372.purificationMarginalDAB`: canonical tripartite purification marginal
  on `(((A × B) × C) × A) × B`.
- `Papers.arxiv_2211_13372.purificationMarginalDAB_def`: definitional expansion of
  `purificationMarginalDAB`.
- `Papers.arxiv_2211_13372.isDensityMatrix_purificationMarginalDAB`: density-matrix preservation
  for `purificationMarginalDAB`.
- `Papers.arxiv_2211_13372.strong_subadditivity`: Lieb–Ruskai strong subadditivity of von Neumann
  entropy for general tripartite density matrices.
- `Papers.arxiv_2211_13372.purification_weak_monotonicity_strong_subadditivity_duality`: exact
  algebraic duality between the weak monotonicity combination and the strong subadditivity gap
  under canonical purification.
- `Papers.arxiv_2211_13372.weak_monotonicity_of_strong_subadditivity`: converse deduction of weak
  monotonicity from strong subadditivity via canonical purification.

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v1`,
  `\label{sec:introduction}` and `\label{sec:operator_inequality}`, lines 52, 70, 258–259, 277):
  - Purification equivalence between weak monotonicity and strong subadditivity of von Neumann
    entropy (lines 52, 70): `purificationMarginalDAB`, `purificationMarginalDAB_def`,
    `isDensityMatrix_purificationMarginalDAB`,
    `purification_weak_monotonicity_strong_subadditivity_duality`, and
    `weak_monotonicity_of_strong_subadditivity`.
  - Deduction of Lieb–Ruskai strong subadditivity from weak monotonicity via purification (lines
    52, 70, 258–259): `strong_subadditivity`.
  - Pure-state mirror identity underlying $\log \rho_{CD} |\rho\rangle =
    \log \rho_{AB} |\rho\rangle$ and $\log \rho_D |\rho\rangle = \log \rho_{ABC} |\rho\rangle$
    (line 277): `cfc_transpose_of_isHermitian` and
    `one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Transpose Functional Calculus and Bipartite Pure-State Mirror Identity -/

section MirrorIdentity

private def mapStarStarAlgEquiv (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] :
    Matrix m m 𝕜 ≃⋆ₐ[ℝ] Matrix m m 𝕜 where
  toFun M := M.map star
  invFun M := M.map star
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' M N := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, ← starRingEnd_apply, map_sum, map_mul]
  map_add' M N := by ext i j; simp
  map_smul' r M := by ext i j; simp [RCLike.real_smul_eq_coe_mul]
  map_star' M := by ext i j; simp [Matrix.star_eq_conjTranspose]

private lemma continuous_mapStarStarAlgEquiv (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] :
    Continuous (mapStarStarAlgEquiv 𝕜 m) := by
  change Continuous (fun M : Matrix m m 𝕜 ↦ M.map star)
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

/-- Continuous functional calculus commutes with matrix transposition: for any finite index type
`m`, scalar field `𝕜` satisfying `[RCLike 𝕜]`, Hermitian matrix `M : Matrix m m 𝕜`, and function
`f : ℝ → ℝ`, `cfc f Mᵀ = (cfc f M)ᵀ`. -/
theorem cfc_transpose_of_isHermitian {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f Mᵀ = (cfc f M)ᵀ := by
  have hM_map : Mᵀ = M.map star := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using
      congrArg star (congr_fun₂ hM i j)
  have hcf_herm : (cfc f M).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f M)
  have hcf_map : (cfc f M)ᵀ = (cfc f M).map star := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using
      congrArg star (congr_fun₂ hcf_herm i j)
  have hM_sa : IsSelfAdjoint M := isHermitian_iff_isSelfAdjoint.mp hM
  have hmap := StarAlgHom.map_cfc (mapStarStarAlgEquiv 𝕜 m).toStarAlgHom f M
    (M.finite_real_spectrum.continuousOn f) (continuous_mapStarStarAlgEquiv 𝕜 m)
    hM_sa (hM_sa.map (mapStarStarAlgEquiv 𝕜 m).toStarAlgHom)
  rw [hM_map, hcf_map]
  simpa [mapStarStarAlgEquiv] using hmap.symm

private lemma partialTraceRight_vecMulVec_self_star {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype n] (ψ : m × n → 𝕜) :
    (vecMulVec ψ (star ψ)).partialTraceRight =
      (Matrix.of fun i j ↦ ψ (i, j)) * (Matrix.of fun i j ↦ ψ (i, j))ᴴ := by
  ext i i'
  simp [Matrix.partialTraceRight_apply, Matrix.mul_apply, vecMulVec_apply]

private lemma partialTraceLeft_vecMulVec_self_star {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] (ψ : m × n → 𝕜) :
    (vecMulVec ψ (star ψ)).partialTraceLeft =
      ((Matrix.of fun i j ↦ ψ (i, j))ᴴ * Matrix.of fun i j ↦ ψ (i, j))ᵀ := by
  ext j j'
  simp only [Matrix.partialTraceLeft_apply, Matrix.transpose_apply, Matrix.mul_apply,
    vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_ite_const_zero {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (P : Prop)
    [Decidable P] (f : ι → R) :
    (∑ i ∈ s, if P then f i else 0) = if P then ∑ i ∈ s, f i else 0 := by
  split_ifs <;> simp

/-- Bipartite pure-state functional-calculus mirror identity: for any finite index types `m` and
`n`, scalar field `𝕜` satisfying `[RCLike 𝕜]`, real function `f : ℝ → ℝ`, and bipartite vector
`ψ : m × n → 𝕜` with pure-state matrix `τ = vecMulVec ψ (star ψ)`, applying `1 ⊗ₖ cfc f τ_R` to
`ψ` (where `τ_R = τ.partialTraceLeft` is the right marginal) equals applying `cfc f τ_L ⊗ₖ 1` to
`ψ` (where `τ_L = τ.partialTraceRight` is the left marginal). -/
theorem one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (ψ : m × n → 𝕜) :
    (((1 : Matrix m m 𝕜) ⊗ₖ cfc f (vecMulVec ψ (star ψ)).partialTraceLeft) *ᵥ ψ) =
      ((cfc f (vecMulVec ψ (star ψ)).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ ψ) := by
  rw [partialTraceRight_vecMulVec_self_star ψ, partialTraceLeft_vecMulVec_self_star ψ]
  set W : Matrix m n 𝕜 := Matrix.of fun i j ↦ ψ (i, j)
  have hP : (W * Wᴴ).IsHermitian := (posSemidef_self_mul_conjTranspose W).isHermitian
  have hQ : (Wᴴ * W).IsHermitian := (posSemidef_conjTranspose_mul_self W).isHermitian
  have hinter : cfc f (W * Wᴴ) * W = W * cfc f (Wᴴ * W) :=
    hP.cfc_mul_eq_mul_cfc hQ (Matrix.mul_assoc W Wᴴ W) f
  rw [cfc_transpose_of_isHermitian hQ f]
  ext ⟨i, j⟩
  have hentry := congr_fun₂ hinter.symm i j
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, sum_ite_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hlhs :
      (∑ j' : n, cfc f (Wᴴ * W) j' j * ψ (i, j')) = (W * cfc f (Wᴴ * W)) i j := by
    simp only [Matrix.mul_apply, W, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j' _ ↦ mul_comm _ _
  have hrhs :
      (∑ i' : m, cfc f (W * Wᴴ) i i' * ψ (i', j)) = (cfc f (W * Wᴴ) * W) i j := by
    simp [Matrix.mul_apply, W]
  rw [hlhs, hrhs]
  exact hentry

private lemma vonNeumannEntropy_transpose_of_isHermitian {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : Matrix m m 𝕜} (hM : M.IsHermitian) :
    Mᵀ.vonNeumannEntropy = M.vonNeumannEntropy := by
  rw [Matrix.vonNeumannEntropy_def, Matrix.vonNeumannEntropy_def,
    cfc_transpose_of_isHermitian hM Real.negMulLog, Matrix.trace_transpose]

private lemma vonNeumannEntropy_mul_conjTranspose_eq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (W : Matrix m n 𝕜) :
    (W * Wᴴ).vonNeumannEntropy = (Wᴴ * W).vonNeumannEntropy := by
  set P : Matrix m m 𝕜 := W * Wᴴ
  set Q : Matrix n n 𝕜 := Wᴴ * W
  have hP : P.IsHermitian := (posSemidef_self_mul_conjTranspose W).isHermitian
  have hQ : Q.IsHermitian := (posSemidef_conjTranspose_mul_self W).isHermitian
  have hinter : P * W = W * Q := Matrix.mul_assoc W Wᴴ W
  have hcfc : cfc Real.log P * W = W * cfc Real.log Q :=
    hP.cfc_mul_eq_mul_cfc hQ hinter Real.log
  have hPcomm : P * cfc Real.log P = cfc Real.log P * P := by
    rw [hP.mul_cfc Real.log, hP.cfc_mul Real.log]
    exact cfc_congr fun x _ ↦ mul_comm x (Real.log x)
  have htr : (P * cfc Real.log P).trace = (Q * cfc Real.log Q).trace := by
    calc (P * cfc Real.log P).trace
        = (cfc Real.log P * (W * Wᴴ)).trace := by rw [hPcomm]
      _ = ((cfc Real.log P * W) * Wᴴ).trace := by rw [Matrix.mul_assoc]
      _ = ((W * cfc Real.log Q) * Wᴴ).trace := by rw [hcfc]
      _ = (Wᴴ * (W * cfc Real.log Q)).trace := Matrix.trace_mul_comm _ Wᴴ
      _ = (Q * cfc Real.log Q).trace := by rw [← Matrix.mul_assoc]
  rw [hP.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hQ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, htr]

private lemma bipartite_pure_vonNeumannEntropy_eq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (ψ : m × n → 𝕜) :
    (vecMulVec ψ (star ψ)).partialTraceRight.vonNeumannEntropy =
      (vecMulVec ψ (star ψ)).partialTraceLeft.vonNeumannEntropy := by
  set W : Matrix m n 𝕜 := Matrix.of fun i j ↦ ψ (i, j)
  have hQ : (Wᴴ * W).IsHermitian := (posSemidef_conjTranspose_mul_self W).isHermitian
  rw [partialTraceRight_vecMulVec_self_star ψ, partialTraceLeft_vecMulVec_self_star ψ,
    vonNeumannEntropy_transpose_of_isHermitian hQ, vonNeumannEntropy_mul_conjTranspose_eq W]

private lemma sum_hermitian_mul_star_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {W P : Matrix m m 𝕜} (hW : W.IsHermitian) (hWW : W * W = P) (x y : m) :
    (∑ d : m, W x d * star (W y d)) = P x y := by
  calc ∑ d : m, W x d * star (W y d)
      = ∑ d : m, W x d * Wᴴ d y := rfl
    _ = (W * W) x y := by rw [hW.eq, Matrix.mul_apply]
    _ = P x y := by rw [hWW]

end MirrorIdentity

/-! ### Strong Subadditivity of von Neumann Entropy and Purification Duality -/

section StrongSubadditivity

variable {𝕜 A B C : Type*} [RCLike 𝕜]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Canonical tripartite purification marginal on `(((A × B) × C) × A) × B` over an `RCLike`
scalar field `𝕜`: given a tripartite matrix `ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜`, forms the
canonical purification vector $\psi(((d, a), b), c) = (\sqrt{\rho})_{((a, b), c), d}$ with
purifying index type `D = (A × B) × C` and traces out subsystem `C`. -/
def purificationMarginalDAB (ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜) :
    Matrix ((((A × B) × C) × A) × B) ((((A × B) × C) × A) × B) 𝕜 :=
  let ψ : ((((A × B) × C) × A) × B) × C → 𝕜 :=
    fun p ↦ CFC.sqrt ρ ((p.1.1.2, p.1.2), p.2) p.1.1.1
  Matrix.partialTraceRight (vecMulVec ψ (star ψ))

/-- Definitional expansion of `purificationMarginalDAB` over an `RCLike` scalar field `𝕜`. -/
theorem purificationMarginalDAB_def (ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜) :
    purificationMarginalDAB ρ =
      Matrix.partialTraceRight
        (vecMulVec (fun p : ((((A × B) × C) × A) × B) × C ↦
            CFC.sqrt ρ ((p.1.1.2, p.1.2), p.2) p.1.1.1)
          (star fun p : ((((A × B) × C) × A) × B) × C ↦
            CFC.sqrt ρ ((p.1.1.2, p.1.2), p.2) p.1.1.1)) := by rfl

/-- For every tripartite density matrix `ρ` over an `RCLike` scalar field `𝕜`, the canonical
purification marginal `purificationMarginalDAB ρ` is a density matrix. -/
theorem isDensityMatrix_purificationMarginalDAB
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (purificationMarginalDAB ρ).IsDensityMatrix := by
  let ψ : ((((A × B) × C) × A) × B) × C → 𝕜 :=
    fun p ↦ CFC.sqrt ρ ((p.1.1.2, p.1.2), p.2) p.1.1.1
  refine Matrix.isDensityMatrix_iff.mpr ⟨(posSemidef_vecMulVec_self_star ψ).partialTraceRight, ?_⟩
  rw [purificationMarginalDAB_def, Matrix.trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply]
  let e : ((((A × B) × C) × A) × B) × C ≃ ((A × B) × C) × ((A × B) × C) :=
    { toFun := fun p ↦ (((p.1.1.2, p.1.2), p.2), p.1.1.1)
      invFun := fun q ↦ (((q.2, q.1.1.1), q.1.1.2), q.1.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  have hsum_sqrt := sum_hermitian_mul_star_eq
    (isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)))
    (CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg)
  refine (Finset.sum_congr rfl fun x _ ↦ hsum_sqrt x x).trans ?_
  simpa [Matrix.trace, Matrix.diag_apply] using hρ.trace

private lemma purificationMarginalDAB_entropies
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (purificationMarginalDAB ρ).vonNeumannEntropy = (marginalC ρ).vonNeumannEntropy ∧
      marginalBC (purificationMarginalDAB ρ) = marginalAB ρ ∧
      marginalC (purificationMarginalDAB ρ) = marginalB ρ ∧
      marginalB (purificationMarginalDAB ρ) = marginalA ρ ∧
      (marginalA (purificationMarginalDAB ρ)).vonNeumannEntropy = ρ.vonNeumannEntropy ∧
      (marginalAB (purificationMarginalDAB ρ)).vonNeumannEntropy =
        (marginalBC ρ).vonNeumannEntropy := by
  have hsum_sqrt := sum_hermitian_mul_star_eq
    (isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)))
    (CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg)
  let ψ : ((((A × B) × C) × A) × B) × C → 𝕜 :=
    fun p ↦ CFC.sqrt ρ ((p.1.1.2, p.1.2), p.2) p.1.1.1
  have h1 : (purificationMarginalDAB ρ).vonNeumannEntropy = (marginalC ρ).vonNeumannEntropy := by
    have hL : (vecMulVec ψ (star ψ)).partialTraceLeft = marginalC ρ := by
      ext c c'
      simp only [Matrix.partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, marginalC_apply, ψ]
      let e₃ : (((A × B) × C) × A) × B ≃ A × (B × ((A × B) × C)) :=
        { toFun := fun p ↦ (p.1.2, (p.2, p.1.1))
          invFun := fun q ↦ ((q.2.2, q.1), q.2.1)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e₃.symm]
      simp only [e₃, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ ↦ hsum_sqrt ((a, b), c) ((a, b), c')
    rw [purificationMarginalDAB_def, bipartite_pure_vonNeumannEntropy_eq ψ, hL]
  have h2 : marginalBC (purificationMarginalDAB ρ) = marginalAB ρ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [marginalBC_apply, purificationMarginalDAB_def, Matrix.partialTraceRight_apply,
      vecMulVec_apply, Pi.star_apply, marginalAB_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ hsum_sqrt ((a, b), c) ((a', b'), c)
  have h3 : marginalC (purificationMarginalDAB ρ) = marginalB ρ := by
    rw [marginalC_def, h2, ← marginalB_def]
  have h4 : marginalB (purificationMarginalDAB ρ) = marginalA ρ := by
    ext a a'
    simp only [marginalB_apply, purificationMarginalDAB_def, Matrix.partialTraceRight_apply,
      vecMulVec_apply, Pi.star_apply, marginalA_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ hsum_sqrt ((a, b), c) ((a', b), c)
  have h5 : (marginalA (purificationMarginalDAB ρ)).vonNeumannEntropy = ρ.vonNeumannEntropy := by
    let ψ₁ : ((A × B) × C) × ((A × B) × C) → 𝕜 := fun q ↦ CFC.sqrt ρ q.1 q.2
    have hR₁ : (vecMulVec ψ₁ (star ψ₁)).partialTraceRight = ρ := by
      ext x y
      simp only [Matrix.partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, ψ₁]
      exact hsum_sqrt x y
    have hL₁ : (vecMulVec ψ₁ (star ψ₁)).partialTraceLeft =
        marginalA (purificationMarginalDAB ρ) := by
      ext d d'
      simp only [Matrix.partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, marginalA_apply,
        purificationMarginalDAB_def, Matrix.partialTraceRight_apply, ψ₁]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← hL₁, ← bipartite_pure_vonNeumannEntropy_eq ψ₁, hR₁]
  have h6 : (marginalAB (purificationMarginalDAB ρ)).vonNeumannEntropy =
      (marginalBC ρ).vonNeumannEntropy := by
    let ψ₂ : (((A × B) × C) × A) × (B × C) → 𝕜 :=
      fun q ↦ CFC.sqrt ρ ((q.1.2, q.2.1), q.2.2) q.1.1
    have hR₂ : (vecMulVec ψ₂ (star ψ₂)).partialTraceRight =
        marginalAB (purificationMarginalDAB ρ) := by
      ext ⟨d, a⟩ ⟨d', a'⟩
      simp only [Matrix.partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, marginalAB_apply,
        purificationMarginalDAB_def, ψ₂]
      rw [Fintype.sum_prod_type]
    have hL₂ : (vecMulVec ψ₂ (star ψ₂)).partialTraceLeft = marginalBC ρ := by
      ext ⟨b, c⟩ ⟨b', c'⟩
      simp only [Matrix.partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, marginalBC_apply,
        ψ₂]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ hsum_sqrt ((a, b), c) ((a, b'), c')
    rw [← hR₂, bipartite_pure_vonNeumannEntropy_eq ψ₂, hL₂]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Lieb–Ruskai strong subadditivity of von Neumann entropy: for every tripartite density matrix
`ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an `RCLike` scalar field `𝕜`,
$$S(\rho_{ABC}) + S(\rho_B) \leq S(\rho_{AB}) + S(\rho_{BC}).$$ -/
theorem strong_subadditivity
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy + (marginalB ρ).vonNeumannEntropy ≤
      (marginalAB ρ).vonNeumannEntropy + (marginalBC ρ).vonNeumannEntropy := by
  have hwm := weak_monotonicity (isDensityMatrix_purificationMarginalDAB hρ)
  obtain ⟨_, h2, h3, _, h5, h6⟩ := purificationMarginalDAB_entropies hρ
  rw [h2, h3, h5, h6] at hwm
  linarith

/-- Purification duality between weak monotonicity and strong subadditivity of von Neumann
entropy: for every tripartite density matrix `ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an
`RCLike` scalar field `𝕜`, the weak monotonicity combination of `purificationMarginalDAB ρ`
equals the strong subadditivity gap of `ρ`, and conversely the strong subadditivity gap of
`purificationMarginalDAB ρ` equals the weak monotonicity combination of `ρ`. -/
theorem purification_weak_monotonicity_strong_subadditivity_duality
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ((marginalAB (purificationMarginalDAB ρ)).vonNeumannEntropy -
        (marginalA (purificationMarginalDAB ρ)).vonNeumannEntropy +
        (marginalBC (purificationMarginalDAB ρ)).vonNeumannEntropy -
        (marginalC (purificationMarginalDAB ρ)).vonNeumannEntropy =
      ((marginalAB ρ).vonNeumannEntropy + (marginalBC ρ).vonNeumannEntropy) -
        (ρ.vonNeumannEntropy + (marginalB ρ).vonNeumannEntropy)) ∧
    (((marginalAB (purificationMarginalDAB ρ)).vonNeumannEntropy +
          (marginalBC (purificationMarginalDAB ρ)).vonNeumannEntropy) -
        ((purificationMarginalDAB ρ).vonNeumannEntropy +
          (marginalB (purificationMarginalDAB ρ)).vonNeumannEntropy) =
      (marginalAB ρ).vonNeumannEntropy - (marginalA ρ).vonNeumannEntropy +
        (marginalBC ρ).vonNeumannEntropy - (marginalC ρ).vonNeumannEntropy) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := purificationMarginalDAB_entropies hρ
  rw [h1, h2, h3, h4, h5, h6]
  constructor <;> ring

/-- Converse deduction of weak monotonicity from strong subadditivity: for any tripartite density
matrix `ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an `RCLike` scalar field `𝕜`, assuming
strong subadditivity for `purificationMarginalDAB ρ` yields weak monotonicity
$$0 \leq S(\rho_{AB}) - S(\rho_A) + S(\rho_{BC}) - S(\rho_C)$$
for `ρ`. -/
theorem weak_monotonicity_of_strong_subadditivity
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hSSA : (purificationMarginalDAB ρ).vonNeumannEntropy +
        (marginalB (purificationMarginalDAB ρ)).vonNeumannEntropy ≤
      (marginalAB (purificationMarginalDAB ρ)).vonNeumannEntropy +
        (marginalBC (purificationMarginalDAB ρ)).vonNeumannEntropy) :
    0 ≤ (marginalAB ρ).vonNeumannEntropy - (marginalA ρ).vonNeumannEntropy +
      (marginalBC ρ).vonNeumannEntropy - (marginalC ρ).vonNeumannEntropy := by
  have hdual := (purification_weak_monotonicity_strong_subadditivity_duality hρ).2
  linarith

end StrongSubadditivity

end Papers.arxiv_2211_13372
