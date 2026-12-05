module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2201_02355.MixedCommJacobian

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.arxiv_2201_02355.VectorDynamics

/-!
# Projective Embedding of Dynamical Systems: Kronecker Spectral Theory and Stability

Formalizes the Kronecker fixed-point Jacobian representation, rank-`k` projector characteristic
polynomial and eigenvalue multiplicity formulas, and multivariate stability / barrier-to-saddle
classification from Section 3.4.2 (`Draft_JNS.tex:1190-1241`) of Caravelli, Traversa, Bonnin, and
Bonani, *Projective Embedding of Dynamical Systems: uniform mean field equations*
(`arXiv:2201.02355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.targetJacobian`, `Papers.arxiv_2201_02355.replicatedDecayDiag`,
  `Papers.arxiv_2201_02355.jacobianMatrix_uncurriedMvPedsCommField_eq_kronecker`,
  `Papers.arxiv_2201_02355.jacobianMatrix_uncurriedMvPedsMixedCommField_eq_kronecker`,
  `Papers.arxiv_2201_02355.jacobianMatrix_uncurriedMvPedsNoncommField_eq_kronecker`.
- `Papers.arxiv_2201_02355.kroneckerPedsJacobian`,
  `Papers.arxiv_2201_02355.charpoly_kroneckerPedsJacobian`,
  `Papers.arxiv_2201_02355.rootMultiplicity_kroneckerPedsJacobian_neg_alpha`,
  `Papers.arxiv_2201_02355.spectrum_complex_kroneckerPedsJacobian`.
- `Papers.arxiv_2201_02355.kroneckerPedsJacobian_stable`,
  `Papers.arxiv_2201_02355.kroneckerPedsJacobian_saddle_of_unstable`,
  `Papers.arxiv_2201_02355.uncurriedMvPedsNoncommField_uniformMeanField_spectral_classification`,
  `Papers.arxiv_2201_02355.coupledQuad_peds_hurwitz_stable`,
  `Papers.arxiv_2201_02355.coupledQuad_neg_peds_barrier_to_saddle`.

## Source correspondence

- `Draft_JNS.tex:1190-1215`:
  `targetJacobian`, `replicatedDecayDiag`,
  `jacobianMatrix_uncurriedMvPedsCommField_eq_kronecker`,
  `jacobianMatrix_uncurriedMvPedsMixedCommField_eq_kronecker`,
  `jacobianMatrix_uncurriedMvPedsNoncommField_eq_kronecker`.
- `Draft_JNS.tex:1218-1229`: `kroneckerPedsJacobian`,
  `exists_similar_diagonal_of_isIdempotentElem`, `charpoly_kroneckerPedsJacobian`,
  `rootMultiplicity_kroneckerPedsJacobian_of_ne`,
  `rootMultiplicity_kroneckerPedsJacobian_neg_alpha`, `spectrum_complex_kroneckerPedsJacobian`.
- `Draft_JNS.tex:1230-1241`: `kroneckerPedsJacobian_stable`,
  `kroneckerPedsJacobian_saddle_of_saddle`, `kroneckerPedsJacobian_saddle_of_unstable`,
  `uncurriedMvPedsNoncommField_uniformMeanField_spectral_classification`,
  `coupledQuad_peds_hurwitz_stable`, `coupledQuad_neg_peds_barrier_to_saddle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Polynomial
open scoped BigOperators Kronecker

/-! ### Target Jacobian and Kronecker block representation -/

/-- The `m × m` Jacobian matrix `(∂f_i / ∂x_j)(x)` of a target vector field `f` at `x`. -/
noncomputable def targetJacobian {m : ℕ} (f : Fin m → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := jacobianMatrix (fun y i ↦ f i y) x
theorem targetJacobian_def {m : ℕ} (f : Fin m → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    targetJacobian f x = jacobianMatrix (fun y i ↦ f i y) x := by rfl

/-- When each component `f i` is differentiable at `x`, `(targetJacobian f x)_{ij} = ∂_j f_i(x)`. -/
theorem targetJacobian_apply {m : ℕ} {f : Fin m → (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) x) (i j : Fin m) :
    targetJacobian f x i j = partialDeriv j (f i) x := by
  have hpi : HasFDerivAt (fun y r ↦ f r y) (ContinuousLinearMap.pi fun r ↦ fderiv ℝ (f r) x) x :=
    hasFDerivAt_pi.mpr fun r ↦ (hf r).hasFDerivAt
  rw [targetJacobian_def, jacobianMatrix_apply, hpi.fderiv, ContinuousLinearMap.pi_apply,
    partialDeriv_def]

/-- Entrywise partial-derivative formula for `targetJacobian` of entire multivariate series. -/
theorem targetJacobian_apply_of_entire {m : ℕ} {φ : Fin m → MvPowerSeries (Fin m) ℝ}
    {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (x : Fin m → ℝ) (i j : Fin m) : targetJacobian f x i j = partialDeriv j (f i) x :=
  targetJacobian_apply (fun r ↦ differentiable_of_entire_mvSeries (hconv r) (hf r) x) i j

/-- Block-replicated `(m × N) × (m × N)` diagonal matrix placing `α_r` along block `r`. -/
noncomputable def replicatedDecayDiag {m : ℕ} (N : ℕ) (α : Fin m → ℝ) :
    Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ := Matrix.diagonal fun p ↦ α p.1
theorem replicatedDecayDiag_def {m : ℕ} (N : ℕ) (α : Fin m → ℝ) :
    replicatedDecayDiag N α = Matrix.diagonal fun p ↦ α p.1 := by rfl
@[simp] theorem replicatedDecayDiag_apply_same {m : ℕ} (N : ℕ) (α : Fin m → ℝ)
    (p : Fin m × Fin N) : replicatedDecayDiag N α p p = α p.1 := by simp [replicatedDecayDiag]

/-- Kronecker product factorization `replicatedDecayDiag N α = diagMat α ⊗ₖ 1`. -/
theorem replicatedDecayDiag_eq_kronecker_one {m : ℕ} (N : ℕ) (α : Fin m → ℝ) :
    replicatedDecayDiag N α = diagMat α ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [replicatedDecayDiag_def, diagMat_def, show (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal fun _ ↦ (1 : ℝ) from rfl, Matrix.diagonal_kronecker_diagonal]; simp

/-- Block `(i, j)` of `(J_m + diagMat α) ⊗ₖ Ω - replicatedDecayDiag N α` is
`J_m i j • Ω - δ_{ij} α_i • (1 - Ω)`. -/
theorem jacobianBlock_kronecker_sub_replicatedDecayDiag {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : Fin m → ℝ) (i j : Fin m) :
    jacobianBlock ((J_m + diagMat α) ⊗ₖ Ω - replicatedDecayDiag N α) i j =
      J_m i j • Ω - (if i = j then α i • (1 - Ω) else 0) := by
  ext k s; by_cases hij : i = j <;> by_cases hks : k = s <;>
    simp [jacobianBlock_apply, replicatedDecayDiag_def, diagMat_apply, hij, hks] <;> ring

private lemma standardDecay_family_eq_mulVec {m N : ℕ} (α : Fin m → ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) :
    (fun r : Fin m ↦ standardDecay (α r) Ω) = fun r X_r ↦ (-α r • (1 - Ω)) *ᵥ X_r := by
  ext r X_r s; rw [standardDecay_def, Matrix.smul_mulVec]
private lemma eq_kronecker_of_jacobianBlock_standardDecay {m N : ℕ}
    {J : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ} {J_m : Matrix (Fin m) (Fin m) ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℝ} {α : Fin m → ℝ}
    (hblk : ∀ i j : Fin m,
      jacobianBlock J i j = J_m i j • Ω + (if i = j then -α i • (1 - Ω) else 0)) :
    J = (J_m + diagMat α) ⊗ₖ Ω - replicatedDecayDiag N α := by
  ext ⟨i, k⟩ ⟨j, s⟩
  have h1 := congr_fun (congr_fun (hblk i j) k) s
  have h2 := congr_fun (congr_fun
    (jacobianBlock_kronecker_sub_replicatedDecayDiag J_m Ω α i j) k) s
  rw [jacobianBlock_apply] at h1 h2; rw [h1, h2]
  by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, neg_smul]; ring

/-- Kronecker fixed-point Jacobian for `uncurriedMvPedsCommField` with `Ω₁` and standard decay. -/
theorem jacobianMatrix_uncurriedMvPedsCommField_eq_kronecker {m N : ℕ}
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (α : Fin m → ℝ) (xStar : Fin m → ℝ) :
    jacobianMatrix (uncurriedMvPedsCommField φ (uniformMeanFieldProj N)
        (fun r ↦ standardDecay (α r) (uniformMeanFieldProj N)) (fun _ ↦ onesVec N))
      (uniformVecState N xStar) =
      (targetJacobian f xStar + diagMat α) ⊗ₖ uniformMeanFieldProj N - replicatedDecayDiag N α := by
  rw [standardDecay_family_eq_mulVec]; exact eq_kronecker_of_jacobianBlock_standardDecay fun i j ↦
    by rw [mvPedsComm_jacobianBlock_at_uniform hconv hf _ xStar i j,
         targetJacobian_apply_of_entire hconv hf xStar i j]

/-- Kronecker fixed-point Jacobian for `uncurriedMvPedsMixedCommField` on `∀ r, 0 < xStar r`. -/
theorem jacobianMatrix_uncurriedMvPedsMixedCommField_eq_kronecker {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (α : Fin m → ℝ) {xStar : Fin m → ℝ} (hx : ∀ r : Fin m, 0 < xStar r) :
    jacobianMatrix (uncurriedMvPedsMixedCommField φ (uniformMeanFieldProj N)
        (fun r ↦ standardDecay (α r) (uniformMeanFieldProj N)) (fun _ ↦ onesVec N))
      (uniformVecState N xStar) =
      (targetJacobian f xStar + diagMat α) ⊗ₖ uniformMeanFieldProj N - replicatedDecayDiag N α := by
  rw [standardDecay_family_eq_mulVec]; exact eq_kronecker_of_jacobianBlock_standardDecay fun i j ↦
    by rw [prop_generale hconv hf _ hx i j, targetJacobian_apply_of_entire hconv hf xStar i j]

/-- Kronecker fixed-point Jacobian for `uncurriedMvPedsNoncommField` for any ordering `S`. -/
theorem jacobianMatrix_uncurriedMvPedsNoncommField_eq_kronecker {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) (α : Fin m → ℝ) (xStar : Fin m → ℝ) :
    jacobianMatrix (uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N)
        (fun r ↦ standardDecay (α r) (uniformMeanFieldProj N)) (fun _ ↦ onesVec N))
      (uniformVecState N xStar) =
      (targetJacobian f xStar + diagMat α) ⊗ₖ uniformMeanFieldProj N - replicatedDecayDiag N α := by
  rw [standardDecay_family_eq_mulVec]; exact eq_kronecker_of_jacobianBlock_standardDecay fun i j ↦
    by rw [prop_noncomm_jacobian hconv hf S _ xStar i j,
         targetJacobian_apply_of_entire hconv hf xStar i j]

/-! ### Rank-`k` projector Kronecker matrix, characteristic polynomial, and spectrum -/

/-- General Kronecker PEDS Jacobian `(J_m + α • 1) ⊗ₖ Ω - α • 1`. -/
noncomputable def kroneckerPedsJacobian {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ :=
  (J_m + α • 1) ⊗ₖ Ω - α • 1
theorem kroneckerPedsJacobian_def {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    kroneckerPedsJacobian J_m Ω α = (J_m + α • 1) ⊗ₖ Ω - α • 1 := by rfl

/-- Constant decay specialization to `kroneckerPedsJacobian J_m Ω α`. -/
theorem kronecker_sub_replicatedDecayDiag_const {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    (J_m + diagMat (fun _ : Fin m ↦ α)) ⊗ₖ Ω - replicatedDecayDiag N (fun _ : Fin m ↦ α) =
      kroneckerPedsJacobian J_m Ω α := by
  rw [kroneckerPedsJacobian_def]; congr 2
  · ext i j; simp [diagMat_apply, Matrix.one_apply]
  · ext ⟨i, k⟩ ⟨j, s⟩; simp [replicatedDecayDiag_def, Matrix.diagonal_apply, Matrix.one_apply]

/-- For `N ≠ 0`, the uniform mean-field projector `uniformMeanFieldProj N` has rank `1`. -/
theorem rank_uniformMeanFieldProj (N : ℕ) [NeZero N] : (uniformMeanFieldProj N).rank = 1 := by
  have hrange : LinearMap.range (uniformMeanFieldProj N).mulVecLin =
      Submodule.span ℝ {onesVec N} := by
    ext v; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨meanVal X, hX ▸ (uniformMeanFieldProj_mulVec X).symm⟩,
      fun ⟨c, hc⟩ ↦ ⟨c • onesVec N, hc ▸ by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]⟩⟩
  rw [Matrix.rank, hrange, finrank_span_singleton (onesVec_ne_zero (N := N))]

private lemma matrix_eq_of_mulVec_single {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ j : Fin N, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B := by
  ext i j; simpa [Matrix.mulVec_single_one] using congr_fun (h j) i

/-- Every real idempotent `N × N` matrix `Ω` is similar to the diagonal projector with `Ω.rank`
ones followed by `N - Ω.rank` zeros. -/
theorem exists_similar_diagonal_of_isIdempotentElem {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) :
    ∃ P Q : Matrix (Fin N) (Fin N) ℝ, P * Q = 1 ∧ Q * P = 1 ∧
      Q * Ω * P = Matrix.diagonal (fun j : Fin N ↦ if j.val < Ω.rank then (1 : ℝ) else 0) := by
  let U := LinearMap.range Ω.mulVecLin; let W := LinearMap.ker Ω.mulVecLin
  have hU_fix : ∀ v ∈ U, Ω *ᵥ v = v := fun v ⟨u, hu⟩ ↦ by
    subst hu; change Ω *ᵥ (Ω *ᵥ u) = Ω *ᵥ u; rw [Matrix.mulVec_mulVec, hΩ.eq]
  have hCompl : IsCompl U W := ⟨Submodule.disjoint_def.mpr fun v hvU hvW ↦ hU_fix v hvU ▸ hvW,
    codisjoint_iff_le_sup.mpr fun v _ ↦ Submodule.mem_sup.mpr ⟨Ω *ᵥ v, ⟨v, rfl⟩, (1 - Ω) *ᵥ v, by
      change Ω *ᵥ ((1 - Ω) *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hΩ.eq, sub_self, Matrix.zero_mulVec],
      by rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]⟩⟩
  have hsum : Ω.rank + Module.finrank ℝ W = N := Module.finrank_prod.symm.trans
    ((Submodule.prodEquivOfIsCompl U W hCompl).finrank_eq.trans (Module.finrank_fin_fun ℝ))
  let bU : Module.Basis (Fin Ω.rank) ℝ U := Module.finBasisOfFinrankEq ℝ U rfl
  let bW : Module.Basis (Fin (N - Ω.rank)) ℝ W := Module.finBasisOfFinrankEq ℝ W (by omega)
  let idx : Fin Ω.rank ⊕ Fin (N - Ω.rank) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega)))
  let b : Module.Basis (Fin N) ℝ (Fin N → ℝ) :=
    ((bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hCompl)).reindex idx
  let d : Fin N → ℝ := fun j ↦ if j.val < Ω.rank then 1 else 0
  have hb_mul : ∀ j : Fin N, Ω *ᵥ b j = d j • b j := fun j ↦ by
    by_cases hj : j.val < Ω.rank
    · have hidx : idx.symm j = Sum.inl ⟨j.val, hj⟩ :=
        idx.symm_apply_eq.mpr (Fin.ext (by simp [idx]))
      rw [show b j = (bU ⟨j.val, hj⟩ : Fin N → ℝ) by simp [b, hidx, Module.Basis.prod_apply],
        hU_fix _ (bU ⟨j.val, hj⟩).2]; simp [d, hj]
    · have hidx : idx.symm j = Sum.inr ⟨j.val - Ω.rank, by omega⟩ :=
        idx.symm_apply_eq.mpr (Fin.ext (by simp [idx]; omega))
      have hw : Ω *ᵥ (bW ⟨j.val - Ω.rank, by omega⟩ : Fin N → ℝ) = 0 :=
        (bW ⟨j.val - Ω.rank, by omega⟩).2
      rw [show b j = (bW ⟨j.val - Ω.rank, by omega⟩ : Fin N → ℝ) by
        simp [b, hidx, Module.Basis.prod_apply], hw]; simp [d, hj]
  let P := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  let Q := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hP (v) : P *ᵥ v = b.equivFun.symm v :=
    congr_fun (congr_arg DFunLike.coe (Matrix.toLin'_toMatrix' _)) v
  have hQ (v) : Q *ᵥ v = b.equivFun v :=
    congr_fun (congr_arg DFunLike.coe (Matrix.toLin'_toMatrix' _)) v
  refine ⟨P, Q, matrix_eq_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hQ, hP, b.equivFun.symm_apply_apply, Matrix.one_mulVec],
    matrix_eq_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, hP, hQ, b.equivFun.apply_symm_apply, Matrix.one_mulVec],
    matrix_eq_of_mulVec_single fun j ↦ ?_⟩
  have hb_single : b.equivFun (b j) = Pi.single j 1 := by
    ext k; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, ← hb_single,
    b.equivFun.symm_apply_apply, hb_mul j, hQ, map_smul, hb_single]
  ext i; simp [d, Pi.single_apply]
private lemma charpoly_blockDiagonal_fin {m N : ℕ} (M : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ j : Fin N, (M j).charpoly := by
  have hcm : charmatrix (Matrix.blockDiagonal M) = Matrix.blockDiagonal fun j ↦ charmatrix (M j) :=
    by ext ⟨i, k⟩ ⟨i', k'⟩
       by_cases hk : k = k' <;> by_cases hi : i = i' <;> simp [Matrix.blockDiagonal_apply, hk, hi]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]; rfl
private lemma charpoly_neg_smul_one {m : ℕ} (α : ℝ) :
    (-(α • (1 : Matrix (Fin m) (Fin m) ℝ))).charpoly = (X + C α) ^ m := by
  have hdiag : -(α • (1 : Matrix (Fin m) (Fin m) ℝ)) = Matrix.diagonal fun _ : Fin m ↦ -α := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.charpoly, Matrix.charmatrix_diagonal, Matrix.det_diagonal]
  simp [sub_neg_eq_add]

/-- Characteristic polynomial of `kroneckerPedsJacobian J_m Ω α` for an idempotent `N × N` matrix
`Ω`: equals `J_m.charpoly ^ Ω.rank * (X + C α) ^ (m * (N - Ω.rank))`. -/
theorem charpoly_kroneckerPedsJacobian {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (α : ℝ) :
    (kroneckerPedsJacobian J_m Ω α).charpoly =
      J_m.charpoly ^ Ω.rank * (X + C α) ^ (m * (N - Ω.rank)) := by
  obtain ⟨P, Q, hPQ, hQP, hdiagΩ⟩ := exists_similar_diagonal_of_isIdempotentElem hΩ
  let d : Fin N → ℝ := fun j ↦ if j.val < Ω.rank then 1 else 0
  let P_K := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P; let Q_K := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q
  have hPK_QK : P_K * Q_K = 1 := by
    dsimp only [P_K, Q_K]; rw [← Matrix.mul_kronecker_mul, one_mul, hPQ, Matrix.one_kronecker_one]
  have hQK_PK : Q_K * P_K = 1 := by
    dsimp only [P_K, Q_K]; rw [← Matrix.mul_kronecker_mul, one_mul, hQP, Matrix.one_kronecker_one]
  have hconj : Q_K * kroneckerPedsJacobian J_m Ω α * P_K =
      (J_m + α • 1) ⊗ₖ Matrix.diagonal d - α • 1 := by
    rw [kroneckerPedsJacobian_def, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      hQK_PK]; dsimp only [P_K, Q_K]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hdiagΩ]
  have hsim_cp : (kroneckerPedsJacobian J_m Ω α).charpoly =
      ((J_m + α • 1) ⊗ₖ Matrix.diagonal d - α • 1).charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPK_QK, one_mul]
  have hblk_eq : (J_m + α • 1) ⊗ₖ Matrix.diagonal d - α • 1 =
      Matrix.blockDiagonal (fun j : Fin N ↦ d j • (J_m + α • 1) - α • 1) := by
    ext ⟨i, k⟩ ⟨i', k'⟩; by_cases hk : k = k' <;> by_cases hi : i = i' <;>
      simp [Matrix.blockDiagonal_apply, hk, hi, mul_comm]; ring
  rw [hsim_cp, hblk_eq, charpoly_blockDiagonal_fin]
  have hterm (j : Fin N) : (d j • (J_m + α • 1) - α • 1).charpoly =
      if j.val < Ω.rank then J_m.charpoly else (X + C α) ^ m := by
    by_cases hj : j.val < Ω.rank <;> simp [d, hj, charpoly_neg_smul_one]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
  have hle : Ω.rank ≤ N := Matrix.rank_le_height Ω
  have hcard1 : (Finset.univ.filter (fun j : Fin N ↦ j.val < Ω.rank)).card = Ω.rank :=
    (Finset.card_bij (t := Finset.range Ω.rank) (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range Ω.rank)
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun j : Fin N ↦ j.val < Ω.rank
  rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot
  rw [hcard1, show (Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < Ω.rank)).card = N - Ω.rank by
    omega, ← pow_mul]

/-- Characteristic polynomial for `uniformMeanFieldProj N` (`N ≠ 0`):
`J_m.charpoly * (X + C α) ^ (m * (N - 1))`. -/
theorem charpoly_kroneckerPedsJacobian_uniformMeanFieldProj {m N : ℕ} [NeZero N]
    (J_m : Matrix (Fin m) (Fin m) ℝ) (α : ℝ) :
    (kroneckerPedsJacobian J_m (uniformMeanFieldProj N) α).charpoly =
      J_m.charpoly * (X + C α) ^ (m * (N - 1)) := by
  rw [charpoly_kroneckerPedsJacobian J_m (isIdempotentElem_uniformMeanFieldProj N) α,
    rank_uniformMeanFieldProj N, pow_one]

private lemma rootMultiplicity_pow_of_ne_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (k : ℕ) (μ : K) : (p ^ k).rootMultiplicity μ = k * p.rootMultiplicity μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih, add_mul, one_mul]
private lemma rootMultiplicity_pow_mul_X_add_C_pow_of_ne {K : Type*} [Field K] {p : K[X]}
    (hp : p ≠ 0) (r d : ℕ) (a : K) {μ : K} (hμ : μ ≠ -a) :
    (p ^ r * (X + C a) ^ d).rootMultiplicity μ = r * p.rootMultiplicity μ := by
  have hnot : ¬ IsRoot ((X - C (-a)) ^ d) μ := by
    rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]; exact pow_ne_zero _ (sub_ne_zero.mpr hμ)
  rw [show (X + C a : K[X]) = X - C (-a) by rw [map_neg, sub_neg_eq_add],
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    rootMultiplicity_pow_of_ne_zero hp, rootMultiplicity_eq_zero hnot, add_zero]
private lemma rootMultiplicity_pow_mul_X_add_C_pow_neg {K : Type*} [Field K] {p : K[X]}
    (hp : p ≠ 0) (r d : ℕ) (a : K) :
    (p ^ r * (X + C a) ^ d).rootMultiplicity (-a) = r * p.rootMultiplicity (-a) + d := by
  rw [show (X + C a : K[X]) = X - C (-a) by rw [map_neg, sub_neg_eq_add],
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    rootMultiplicity_pow_of_ne_zero hp, rootMultiplicity_X_sub_C_pow]
private lemma isRoot_pow_mul_X_add_C_pow_iff {K : Type*} [Field K] (p : K[X])
    (r m N : ℕ) (a μ : K) : IsRoot (p ^ r * (X + C a) ^ (m * (N - r))) μ ↔
      (1 ≤ r ∧ IsRoot p μ) ∨ ((1 ≤ m ∧ r < N) ∧ μ = -a) := by
  rw [IsRoot.def, eval_mul, eval_pow, eval_pow, eval_add, eval_X, eval_C, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | h2
    · rcases Nat.eq_zero_or_pos r with rfl | hr; · simp at h1
      exact Or.inl ⟨hr, (pow_eq_zero_iff (by omega)).mp h1⟩
    · rcases Nat.eq_zero_or_pos (m * (N - r)) with hd0 | hd
      · rw [hd0, pow_zero] at h2; exact absurd h2 one_ne_zero
      · have hm : 1 ≤ m := by by_contra hm0; simp [Nat.eq_zero_of_not_pos hm0] at hd
        have hrN : r < N := by by_contra hle; simp [Nat.sub_eq_zero_of_le (not_lt.mp hle)] at hd
        exact Or.inr ⟨⟨hm, hrN⟩, eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff (by omega)).mp h2)⟩
  · rcases h with ⟨hr, hp0⟩ | ⟨⟨hm, hrN⟩, rfl⟩
    · exact Or.inl (by rw [IsRoot.def.mp hp0, zero_pow (by omega)])
    · exact Or.inr (by rw [neg_add_cancel, zero_pow (Nat.mul_ne_zero (by omega) (by omega))])
private lemma charpoly_map_complex_kroneckerPedsJacobian {m N : ℕ}
    (J_m : Matrix (Fin m) (Fin m) ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (α : ℝ) : ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal).charpoly =
      (J_m.map Complex.ofReal).charpoly ^ Ω.rank * (X + C (α : ℂ)) ^ (m * (N - Ω.rank)) := by
  rw [show (kroneckerPedsJacobian J_m Ω α).map Complex.ofReal =
      (kroneckerPedsJacobian J_m Ω α).map (algebraMap ℝ ℂ) from rfl,
    show J_m.map Complex.ofReal = J_m.map (algebraMap ℝ ℂ) from rfl,
    Matrix.charpoly_map, Matrix.charpoly_map, charpoly_kroneckerPedsJacobian J_m hΩ α]
  simp [Polynomial.map_mul, Polynomial.map_pow]

/-- Real root multiplicity of `μ ≠ -α` in `kroneckerPedsJacobian J_m Ω α`. -/
theorem rootMultiplicity_kroneckerPedsJacobian_of_ne {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (α : ℝ) {μ : ℝ} (hμ : μ ≠ -α) :
    (kroneckerPedsJacobian J_m Ω α).charpoly.rootMultiplicity μ =
      Ω.rank * J_m.charpoly.rootMultiplicity μ :=
  charpoly_kroneckerPedsJacobian J_m hΩ α ▸
    rootMultiplicity_pow_mul_X_add_C_pow_of_ne J_m.charpoly_monic.ne_zero _ _ α hμ
/-- Complex root multiplicity of `μ ≠ -α` in the complexified Kronecker Jacobian. -/
theorem rootMultiplicity_complex_kroneckerPedsJacobian_of_ne {m N : ℕ}
    (J_m : Matrix (Fin m) (Fin m) ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (α : ℝ) {μ : ℂ} (hμ : μ ≠ -(α : ℂ)) :
    ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal).charpoly.rootMultiplicity μ =
      Ω.rank * (J_m.map Complex.ofReal).charpoly.rootMultiplicity μ :=
  charpoly_map_complex_kroneckerPedsJacobian J_m hΩ α ▸
    rootMultiplicity_pow_mul_X_add_C_pow_of_ne
      (J_m.map Complex.ofReal).charpoly_monic.ne_zero _ _ (α : ℂ) hμ
/-- Exact algebraic multiplicity of `-α` in `(kroneckerPedsJacobian J_m Ω α).charpoly`. -/
theorem rootMultiplicity_kroneckerPedsJacobian_neg_alpha {m N : ℕ}
    (J_m : Matrix (Fin m) (Fin m) ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (α : ℝ) : (kroneckerPedsJacobian J_m Ω α).charpoly.rootMultiplicity (-α) =
      Ω.rank * J_m.charpoly.rootMultiplicity (-α) + m * (N - Ω.rank) :=
  charpoly_kroneckerPedsJacobian J_m hΩ α ▸
    rootMultiplicity_pow_mul_X_add_C_pow_neg J_m.charpoly_monic.ne_zero _ _ α
/-- Exact algebraic multiplicity of `-(α : ℂ)` in the complexified characteristic polynomial. -/
theorem rootMultiplicity_complex_kroneckerPedsJacobian_neg_alpha {m N : ℕ}
    (J_m : Matrix (Fin m) (Fin m) ℝ) {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (α : ℝ) :
    ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal).charpoly.rootMultiplicity (-(α : ℂ)) =
      Ω.rank * (J_m.map Complex.ofReal).charpoly.rootMultiplicity (-(α : ℂ)) + m * (N - Ω.rank) :=
  charpoly_map_complex_kroneckerPedsJacobian J_m hΩ α ▸
    rootMultiplicity_pow_mul_X_add_C_pow_neg
      (J_m.map Complex.ofReal).charpoly_monic.ne_zero _ _ (α : ℂ)
/-- Real spectrum of `kroneckerPedsJacobian J_m Ω α` for an idempotent `N × N` matrix `Ω`. -/
theorem spectrum_real_kroneckerPedsJacobian {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (α : ℝ) :
    spectrum ℝ (kroneckerPedsJacobian J_m Ω α) =
      (if 1 ≤ Ω.rank then spectrum ℝ J_m else ∅) ∪ (if 1 ≤ m ∧ Ω.rank < N then {-α} else ∅) := by
  ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_kroneckerPedsJacobian J_m hΩ α,
    isRoot_pow_mul_X_add_C_pow_iff, ← Matrix.mem_spectrum_iff_isRoot_charpoly, Set.mem_union]
  split_ifs <;> simp [*]
/-- Complex spectrum of `(kroneckerPedsJacobian J_m Ω α).map Complex.ofReal`. -/
theorem spectrum_complex_kroneckerPedsJacobian {m N : ℕ} (J_m : Matrix (Fin m) (Fin m) ℝ)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (α : ℝ) :
    spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal) =
      (if 1 ≤ Ω.rank then spectrum ℂ (J_m.map Complex.ofReal) else ∅) ∪
        (if 1 ≤ m ∧ Ω.rank < N then {-(α : ℂ)} else ∅) := by
  ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_map_complex_kroneckerPedsJacobian J_m hΩ α, isRoot_pow_mul_X_add_C_pow_iff,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, Set.mem_union]; split_ifs <;> simp [*]

/-! ### Multivariate stability and barrier-to-saddle classification -/

private lemma ofReal_mem_spectrum_complex_of_mem_spectrum_real {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def] at hμ ⊢
  rw [show A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map,
    Polynomial.eval_map, show (μ : ℂ) = algebraMap ℝ ℂ μ from rfl, Polynomial.eval₂_at_apply,
    hμ, map_zero]

/-- Hurwitz stability preservation for `kroneckerPedsJacobian J_m Ω α` when `0 < α`. -/
theorem kroneckerPedsJacobian_stable {m N : ℕ} {J_m : Matrix (Fin m) (Fin m) ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ μ ∈ spectrum ℂ (J_m.map Complex.ofReal), μ.re < 0) :
    (∀ μ ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal), μ.re < 0) ∧
      (∀ μ ∈ spectrum ℝ (kroneckerPedsJacobian J_m Ω α), μ < 0) := by
  have hc (μ) (hμ : μ ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal)) :
      μ.re < 0 := by
    rw [spectrum_complex_kroneckerPedsJacobian J_m hΩ α] at hμ; rcases hμ with h1 | h2
    · split_ifs at h1; · exact hstab μ h1
      exact False.elim h1
    · split_ifs at h2; · rw [Set.mem_singleton_iff.mp h2]; simpa using hα
      exact False.elim h2
  exact ⟨hc, fun μ hμ ↦ by
    simpa using hc (μ : ℂ) (ofReal_mem_spectrum_complex_of_mem_spectrum_real hμ)⟩
/-- Saddle preservation under positive-rank idempotent projectors when `0 < α`. -/
theorem kroneckerPedsJacobian_saddle_of_saddle {m N : ℕ} {J_m : Matrix (Fin m) (Fin m) ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (hrank : 1 ≤ Ω.rank) {α : ℝ}
    (hα : 0 < α) (hneg : ∃ μ₁ ∈ spectrum ℂ (J_m.map Complex.ofReal), μ₁.re < 0)
    (hnonneg : ∃ μ₂ ∈ spectrum ℂ (J_m.map Complex.ofReal), 0 ≤ μ₂.re) :
    (∃ μ₁ ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal), μ₁.re < 0) ∧
      (∃ μ₂ ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal), 0 ≤ μ₂.re) ∧
      (∀ ν ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal),
        0 ≤ ν.re → ν ∈ spectrum ℂ (J_m.map Complex.ofReal)) := by
  have hsub (μ) (hμ : μ ∈ spectrum ℂ (J_m.map Complex.ofReal)) :
      μ ∈ spectrum ℂ ((kroneckerPedsJacobian J_m Ω α).map Complex.ofReal) := by
    rw [spectrum_complex_kroneckerPedsJacobian J_m hΩ α]; simp [hrank, hμ]
  obtain ⟨μ₁, hμ₁, hre₁⟩ := hneg; obtain ⟨μ₂, hμ₂, hre₂⟩ := hnonneg
  refine ⟨⟨μ₁, hsub μ₁ hμ₁, hre₁⟩, ⟨μ₂, hsub μ₂ hμ₂, hre₂⟩, fun ν hν hν_re ↦ ?_⟩
  rw [spectrum_complex_kroneckerPedsJacobian J_m hΩ α] at hν
  rcases hν with hJ | htrans; · simpa [hrank] using hJ
  split_ifs at htrans; · rw [Set.mem_singleton_iff.mp htrans] at hν_re; simp at hν_re; linarith
  exact False.elim htrans
/-- Barrier-to-saddle mechanism: when `1 ≤ m`, `1 ≤ Ω.rank < N`, `0 < α`, and `J_m` has an
eigenvalue with `0 < μ.re`, `kroneckerPedsJacobian J_m Ω α` is a saddle with both `0 < μ.re` and
`-α < 0` of algebraic multiplicity at least `m * (N - Ω.rank) > 0`. -/
theorem kroneckerPedsJacobian_saddle_of_unstable {m N : ℕ} {J_m : Matrix (Fin m) (Fin m) ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (hm : 1 ≤ m)
    (hrank_pos : 1 ≤ Ω.rank) (hrank_lt : Ω.rank < N) {α : ℝ} (hα : 0 < α)
    (hunst : ∃ μ ∈ spectrum ℂ (J_m.map Complex.ofReal), 0 < μ.re) :
    let J := kroneckerPedsJacobian J_m Ω α
    (∃ μ ∈ spectrum ℂ (J.map Complex.ofReal), 0 < μ.re) ∧
      (-(α : ℂ) ∈ spectrum ℂ (J.map Complex.ofReal) ∧ (-(α : ℂ)).re < 0) ∧ -α ∈ spectrum ℝ J ∧
      m * (N - Ω.rank) ≤ J.charpoly.rootMultiplicity (-α) ∧ 0 < m * (N - Ω.rank) := by
  dsimp only; obtain ⟨μ, hμ, hμ_re⟩ := hunst
  refine ⟨⟨μ, ?_, hμ_re⟩, ⟨?_, by simpa using hα⟩, ?_, ?_, Nat.mul_pos hm (by omega)⟩
  · rw [spectrum_complex_kroneckerPedsJacobian J_m hΩ α]; simp [hrank_pos, hμ]
  · rw [spectrum_complex_kroneckerPedsJacobian J_m hΩ α]; simp [hm, hrank_lt]
  · rw [spectrum_real_kroneckerPedsJacobian J_m hΩ α]; simp [hm, hrank_lt]
  · rw [rootMultiplicity_kroneckerPedsJacobian_neg_alpha J_m hΩ α]; omega
/-- End-to-end uniform mean-field spectral and stability/saddle classification for
`uncurriedMvPedsNoncommField` under any ordering `S`, `1 ≤ m`, `2 ≤ N`, and `0 < α`. -/
theorem uncurriedMvPedsNoncommField_uniformMeanField_spectral_classification {m N : ℕ}
    (hm : 1 ≤ m) (hN : 2 ≤ N) {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) {α : ℝ} (hα : 0 < α) (xStar : Fin m → ℝ) :
    let Ω := uniformMeanFieldProj N
    let J_ext := jacobianMatrix (uncurriedMvPedsNoncommField φ S Ω
      (fun _ ↦ standardDecay α Ω) (fun _ ↦ onesVec N)) (uniformVecState N xStar)
    let J_m := targetJacobian f xStar
    J_ext = kroneckerPedsJacobian J_m Ω α ∧
      J_ext.charpoly = J_m.charpoly * (X + C α) ^ (m * (N - 1)) ∧
      spectrum ℂ (J_ext.map Complex.ofReal) =
        spectrum ℂ (J_m.map Complex.ofReal) ∪ {-(α : ℂ)} ∧
      ((∀ μ ∈ spectrum ℂ (J_m.map Complex.ofReal), μ.re < 0) →
        ∀ μ ∈ spectrum ℂ (J_ext.map Complex.ofReal), μ.re < 0) ∧
      ((∃ μ ∈ spectrum ℂ (J_m.map Complex.ofReal), 0 < μ.re) →
        (∃ μ ∈ spectrum ℂ (J_ext.map Complex.ofReal), 0 < μ.re) ∧
          (-(α : ℂ) ∈ spectrum ℂ (J_ext.map Complex.ofReal) ∧ (-(α : ℂ)).re < 0) ∧
          m * (N - 1) ≤ J_ext.charpoly.rootMultiplicity (-α)) := by
  let _ : NeZero N := ⟨by omega⟩; intro Ω J_ext J_m
  have hJ : J_ext = kroneckerPedsJacobian J_m Ω α := by
    dsimp only [J_ext, J_m, Ω]
    rw [jacobianMatrix_uncurriedMvPedsNoncommField_eq_kronecker hconv hf S (fun _ ↦ α) xStar,
      kronecker_sub_replicatedDecayDiag_const]
  have hΩ := isIdempotentElem_uniformMeanFieldProj N
  have hrank : Ω.rank = 1 := rank_uniformMeanFieldProj N
  have hlt : 1 < N := by omega
  refine ⟨hJ, by rw [hJ, charpoly_kroneckerPedsJacobian_uniformMeanFieldProj],
    by rw [hJ, spectrum_complex_kroneckerPedsJacobian _ hΩ α, hrank]; simp [hm, hlt],
    fun hstab ↦ by rw [hJ]; exact (kroneckerPedsJacobian_stable hΩ hα hstab).1, fun hunst ↦ ?_⟩
  rw [hJ]; have hsad := kroneckerPedsJacobian_saddle_of_unstable hΩ hm
    (by rw [hrank]) (by rw [hrank]; exact hlt) hα hunst
  rw [hrank] at hsad; exact ⟨hsad.1, hsad.2.1, hsad.2.2.2.1⟩

/-! ### Concrete coupled nonlinear `2`-variable, `3`-node instantiation -/

private lemma mvPolynomial_coeff_zero_of_gt_totalDegree {m k : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (hk : p.totalDegree < k) {β : Fin m →₀ ℕ} (hβ : β ∈ homogeneousFinsupps m k) :
    p.coeff β = 0 := by
  by_contra hne
  have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hsum : (β.sum fun _ e ↦ e) = k := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), mem_homogeneousFinsupps_iff.mp hβ]
  omega
private lemma mvPolynomial_summable_mvDegreeNorm {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (R : ℝ) :
    Summable (fun k : ℕ ↦ mvDegreeNorm (p : MvPowerSeries (Fin m) ℝ) k * R ^ k) := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.totalDegree + 1)) fun k hk ↦ ?_
  have hgt : p.totalDegree < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [mvDegreeNorm_def, Finset.sum_eq_zero fun β hβ ↦ by
    rw [MvPolynomial.coeff_coe, mvPolynomial_coeff_zero_of_gt_totalDegree p hgt hβ, abs_zero],
    zero_mul]
private lemma mvPolynomial_hasSum_mvHomogeneousEval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) : HasSum (fun k : ℕ ↦ mvHomogeneousEval (p : MvPowerSeries (Fin m) ℝ) k x)
      (MvPolynomial.eval x p) := by
  have hvanish : ∀ k ∉ Finset.range (p.totalDegree + 1),
      mvHomogeneousEval (p : MvPowerSeries (Fin m) ℝ) k x = 0 := fun k hk ↦ by
    have hgt : p.totalDegree < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [mvHomogeneousEval_def]; exact Finset.sum_eq_zero fun β hβ ↦ by
      rw [MvPolynomial.coeff_coe, mvPolynomial_coeff_zero_of_gt_totalDegree p hgt hβ, zero_mul]
  have hmaps : ∀ β ∈ p.support, ∑ r : Fin m, β r ∈ Finset.range (p.totalDegree + 1) := by
    intro β hβ; rw [Finset.mem_range]; have hdeg := MvPolynomial.le_totalDegree hβ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg; omega
  have htot : ∑ k ∈ Finset.range (p.totalDegree + 1),
      mvHomogeneousEval (p : MvPowerSeries (Fin m) ℝ) k x = MvPolynomial.eval x p := by
    rw [MvPolynomial.eval_eq', ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mvHomogeneousEval_def]; simp_rw [MvPolynomial.coeff_coe]
    refine (Finset.sum_subset
      (fun β hβ ↦ mem_homogeneousFinsupps_iff.mpr (Finset.mem_filter.mp hβ).2)
      (fun β hβ hnot ↦ ?_)).symm
    rw [Finset.mem_filter, not_and] at hnot
    rw [MvPolynomial.notMem_support_iff.mp (fun hs ↦ hnot hs (mem_homogeneousFinsupps_iff.mp hβ)),
      zero_mul]
  exact htot ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Coupled nonlinear polynomial target system `p₀ = 4 - 2 x₀² - x₀ x₁`, `p₁ = 6 - x₀ x₁ - x₁²`. -/
noncomputable def coupledQuadPoly : Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => MvPolynomial.C 4 - MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.X 0 * MvPolynomial.X 1
  | 1 => MvPolynomial.C 6 - MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2
/-- Coupled nonlinear target vector field `f₀(x) = 4 - 2 x₀² - x₀ x₁`, `f₁(x) = 6 - x₀ x₁ - x₁²`. -/
def coupledQuadField : Fin 2 → (Fin 2 → ℝ) → ℝ
  | 0, x => 4 - 2 * x 0 ^ 2 - x 0 * x 1
  | 1, x => 6 - x 0 * x 1 - x 1 ^ 2

private lemma eval_coupledQuadPoly (i : Fin 2) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (coupledQuadPoly i) = coupledQuadField i x := by
  fin_cases i <;> simp [coupledQuadPoly, coupledQuadField]
private lemma targetJacobian_coupledQuadField :
    targetJacobian coupledQuadField ![1, 2] = Matrix.of ![![-6, -1], ![-2, -5]] := by
  let xStar : Fin 2 → ℝ := ![1, 2]
  let e₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd0 : HasFDerivAt (coupledQuadField 0) ((-6 : ℝ) • e₀ + (-1 : ℝ) • e₁) xStar :=
    ((((hasFDerivAt_const (4 : ℝ) xStar).sub ((e₀.hasFDerivAt.pow 2).const_mul (2 : ℝ))).sub
      (e₀.hasFDerivAt.mul e₁.hasFDerivAt)).congr_fderiv (by ext v; simp [e₀, e₁, xStar]; ring))
  have hd1 : HasFDerivAt (coupledQuadField 1) ((-2 : ℝ) • e₀ + (-5 : ℝ) • e₁) xStar :=
    ((((hasFDerivAt_const (6 : ℝ) xStar).sub (e₀.hasFDerivAt.mul e₁.hasFDerivAt)).sub
      (e₁.hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp [e₀, e₁, xStar]; ring))
  have hdiff (i : Fin 2) : DifferentiableAt ℝ (coupledQuadField i) xStar := by
    fin_cases i; · exact hd0.differentiableAt
    exact hd1.differentiableAt
  ext i j; rw [targetJacobian_apply hdiff i j, partialDeriv_def]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    first | (rw [hd0.fderiv]; simp [e₀, e₁]) | (rw [hd1.fderiv]; simp [e₀, e₁])
private lemma charpoly_fin_two_of (a b c d : ℝ) :
    (Matrix.of ![![a, b], ![c, d]]).charpoly = (X - C a) * (X - C d) - C b * C c := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma spectrum_of_charpoly_quad {A : Matrix (Fin 2) (Fin 2) ℝ} {r₁ r₂ : ℝ}
    (hcp : A.charpoly = (X - C r₁) * (X - C r₂)) :
    spectrum ℝ A = {r₁, r₂} ∧ spectrum ℂ (A.map Complex.ofReal) = {(r₁ : ℂ), (r₂ : ℂ)} :=
  ⟨by ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, IsRoot.def]; simp [sub_eq_zero],
   by ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        show A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map, hcp,
        IsRoot.def]; simp [sub_eq_zero]⟩
private lemma poly_triple_peds_at_one_two (p : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (g : Fin 2 → (Fin 2 → ℝ) → ℝ) (hg : ∀ i x, MvPolynomial.eval x (p i) = g i x)
    (hg0 : ∀ i, g i ![1, 2] = 0) (S : VariableOrdering 2) :
    let φ : Fin 2 → MvPowerSeries (Fin 2) ℝ := fun i ↦ (p i : MvPowerSeries (Fin 2) ℝ)
    let Ω₁ := uniformMeanFieldProj 3; let dec := fun _ : Fin 2 ↦ standardDecay 1 Ω₁
    let ones3 : Fin 2 → Fin 3 → ℝ := fun _ ↦ onesVec 3
    let uStar := uniformVecState 3 (![1, 2] : Fin 2 → ℝ); let XStar := Function.curry uStar
    let J_kr := kroneckerPedsJacobian (targetJacobian g ![1, 2]) Ω₁ 1
    mvPedsCommField φ Ω₁ dec ones3 XStar = 0 ∧ mvPedsMixedCommField φ Ω₁ dec ones3 XStar = 0 ∧
      mvPedsNoncommField φ S Ω₁ dec ones3 XStar = 0 ∧
      jacobianMatrix (uncurriedMvPedsCommField φ Ω₁ dec ones3) uStar = J_kr ∧
      jacobianMatrix (uncurriedMvPedsMixedCommField φ Ω₁ dec ones3) uStar = J_kr ∧
      jacobianMatrix (uncurriedMvPedsNoncommField φ S Ω₁ dec ones3) uStar = J_kr := by
  intro φ Ω₁ dec ones3 uStar XStar J_kr
  have hconv : ∀ (i : Fin 2) (R : ℝ), 0 ≤ R →
      Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k) :=
    fun i R _ ↦ mvPolynomial_summable_mvDegreeNorm (p i) R
  have hf (i : Fin 2) (x : Fin 2 → ℝ) :
      HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (g i x) :=
    hg i x ▸ mvPolynomial_hasSum_mvHomogeneousEval (p i) x
  have hx_pos (r : Fin 2) : 0 < (![1, 2] : Fin 2 → ℝ) r := by fin_cases r <;> norm_num
  have hX : XStar = fun r ↦ (![1, 2] : Fin 2 → ℝ) r • onesVec 3 := curry_uniformVecState 3 ![1, 2]
  exact ⟨hX ▸ (coro_multibanality_comm_homogeneous_equilibrium_iff φ g 1 ![1, 2]
      (fun i ↦ hf i _)).mpr hg0,
    hX ▸ (coro_multibanality_mixedComm_homogeneous_equilibrium_iff φ g 1 ![1, 2]
      (fun r ↦ (hx_pos r).le) (fun i ↦ hf i _)).mpr hg0,
    hX ▸ (coro_multibanality_noncomm_homogeneous_equilibrium_iff φ g S 1 ![1, 2]
      (fun i ↦ hf i _)).mpr hg0,
    by rw [jacobianMatrix_uncurriedMvPedsCommField_eq_kronecker hconv hf (fun _ ↦ 1) ![1, 2],
         kronecker_sub_replicatedDecayDiag_const],
    by rw [jacobianMatrix_uncurriedMvPedsMixedCommField_eq_kronecker hconv hf (fun _ ↦ 1) hx_pos,
         kronecker_sub_replicatedDecayDiag_const],
    by rw [jacobianMatrix_uncurriedMvPedsNoncommField_eq_kronecker hconv hf S (fun _ ↦ 1) ![1, 2],
         kronecker_sub_replicatedDecayDiag_const]⟩

/-- Concrete Hurwitz-stable demonstration (`m = 2, N = 3, α = 1`) at `xStar = ![1, 2]`: all three
PEDS embeddings share equilibrium `uniformVecState 3 xStar`, characteristic polynomial
`(X + 4) * (X + 7) * (X + 1) ^ 4`, and strictly negative complex eigenvalue real parts. -/
theorem coupledQuad_peds_hurwitz_stable (S : VariableOrdering 2) :
    let φ : Fin 2 → MvPowerSeries (Fin 2) ℝ := fun i ↦ (coupledQuadPoly i : MvPowerSeries (Fin 2) ℝ)
    let xStar : Fin 2 → ℝ := ![1, 2]; let ones3 : Fin 2 → Fin 3 → ℝ := fun _ ↦ onesVec 3
    let Ω₁ := uniformMeanFieldProj 3; let dec := fun _ : Fin 2 ↦ standardDecay 1 Ω₁
    let uStar := uniformVecState 3 xStar; let XStar := Function.curry uStar
    let J_nc := jacobianMatrix (uncurriedMvPedsNoncommField φ S Ω₁ dec ones3) uStar
    (∀ (i : Fin 2) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k)) ∧
      (∀ (i : Fin 2) (x : Fin 2 → ℝ),
        HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (coupledQuadField i x)) ∧
      (∀ r : Fin 2, 0 < xStar r) ∧ (∀ i : Fin 2, coupledQuadField i xStar = 0) ∧
      mvPedsCommField φ Ω₁ dec ones3 XStar = 0 ∧ mvPedsMixedCommField φ Ω₁ dec ones3 XStar = 0 ∧
      mvPedsNoncommField φ S Ω₁ dec ones3 XStar = 0 ∧
      targetJacobian coupledQuadField xStar = Matrix.of ![![-6, -1], ![-2, -5]] ∧
      spectrum ℝ (targetJacobian coupledQuadField xStar) = {-4, -7} ∧
      jacobianMatrix (uncurriedMvPedsCommField φ Ω₁ dec ones3) uStar = J_nc ∧
      jacobianMatrix (uncurriedMvPedsMixedCommField φ Ω₁ dec ones3) uStar = J_nc ∧
      J_nc.charpoly = (X + C 4) * (X + C 7) * (X + C 1) ^ 4 ∧
      (∀ μ ∈ spectrum ℂ (J_nc.map Complex.ofReal), μ.re < 0) := by
  intro φ xStar ones3 Ω₁ dec uStar XStar J_nc
  have hf_zero (i : Fin 2) : coupledQuadField i xStar = 0 := by
    fin_cases i <;> norm_num [coupledQuadField, xStar]
  obtain ⟨heqC, heqM, heqN, hJc, hJm, hJnc⟩ := poly_triple_peds_at_one_two
    coupledQuadPoly coupledQuadField eval_coupledQuadPoly hf_zero S
  have hcp_t : (targetJacobian coupledQuadField xStar).charpoly = (X + C 4) * (X + C 7) := by
    rw [targetJacobian_coupledQuadField, charpoly_fin_two_of]
    simp only [map_neg, map_ofNat, map_one, sub_neg_eq_add]; ring
  obtain ⟨hspR, hspC⟩ := spectrum_of_charpoly_quad (show (targetJacobian coupledQuadField
    xStar).charpoly = (X - C (-4)) * (X - C (-7)) by rw [hcp_t]; simp [sub_neg_eq_add])
  refine ⟨fun i R _ ↦ mvPolynomial_summable_mvDegreeNorm (coupledQuadPoly i) R,
    fun i x ↦ eval_coupledQuadPoly i x ▸ mvPolynomial_hasSum_mvHomogeneousEval _ x,
    fun r ↦ by fin_cases r <;> norm_num [xStar], hf_zero, heqC, heqM, heqN,
    targetJacobian_coupledQuadField, hspR, hJc.trans hJnc.symm, hJm.trans hJnc.symm,
    by rw [show J_nc = _ from hJnc, charpoly_kroneckerPedsJacobian_uniformMeanFieldProj, hcp_t],
    by rw [show J_nc = _ from hJnc]; exact (kroneckerPedsJacobian_stable
         (isIdempotentElem_uniformMeanFieldProj 3) zero_lt_one
         fun μ hμ ↦ by rw [hspC] at hμ; rcases hμ with rfl | rfl <;> norm_num).1⟩

/-- Concrete barrier-to-saddle demonstration (`m = 2, N = 3, α = 1`) for `-coupledQuadField` at
`xStar = ![1, 2]`: the `2 × 2` target Jacobian has purely positive eigenvalues `4, 7 > 0`, whereas
all three `6 × 6` PEDS Jacobians have characteristic polynomial `(X - 4) * (X - 7) * (X + 1) ^ 4`
with unstable eigenvalues `4, 7` and transverse stable eigenvalue `-1` of multiplicity `4`. -/
theorem coupledQuad_neg_peds_barrier_to_saddle (S : VariableOrdering 2) :
    let φ_neg : Fin 2 → MvPowerSeries (Fin 2) ℝ :=
      fun i ↦ ((-coupledQuadPoly i : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ)
    let f_neg : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ -coupledQuadField i x
    let xStar : Fin 2 → ℝ := ![1, 2]; let ones3 : Fin 2 → Fin 3 → ℝ := fun _ ↦ onesVec 3
    let Ω₁ := uniformMeanFieldProj 3; let dec := fun _ : Fin 2 ↦ standardDecay 1 Ω₁
    let uStar := uniformVecState 3 xStar; let XStar := Function.curry uStar
    let J_nc := jacobianMatrix (uncurriedMvPedsNoncommField φ_neg S Ω₁ dec ones3) uStar
    mvPedsCommField φ_neg Ω₁ dec ones3 XStar = 0 ∧
      mvPedsMixedCommField φ_neg Ω₁ dec ones3 XStar = 0 ∧
      mvPedsNoncommField φ_neg S Ω₁ dec ones3 XStar = 0 ∧
      targetJacobian f_neg xStar = Matrix.of ![![6, 1], ![2, 5]] ∧
      spectrum ℝ (targetJacobian f_neg xStar) = {4, 7} ∧
      (∀ μ ∈ spectrum ℂ ((targetJacobian f_neg xStar).map Complex.ofReal), 0 < μ.re) ∧
      jacobianMatrix (uncurriedMvPedsCommField φ_neg Ω₁ dec ones3) uStar = J_nc ∧
      jacobianMatrix (uncurriedMvPedsMixedCommField φ_neg Ω₁ dec ones3) uStar = J_nc ∧
      J_nc.charpoly = (X - C 4) * (X - C 7) * (X + C 1) ^ 4 ∧ (4 : ℝ) ∈ spectrum ℝ J_nc ∧
      (7 : ℝ) ∈ spectrum ℝ J_nc ∧ (-1 : ℝ) ∈ spectrum ℝ J_nc ∧
      J_nc.charpoly.rootMultiplicity (-1) = 4 := by
  intro φ_neg f_neg xStar ones3 Ω₁ dec uStar XStar J_nc
  have hf_zero (i : Fin 2) : f_neg i xStar = 0 := by
    fin_cases i <;> norm_num [f_neg, coupledQuadField, xStar]
  obtain ⟨heqC, heqM, heqN, hJc, hJm, hJnc⟩ := poly_triple_peds_at_one_two
    (fun i ↦ -coupledQuadPoly i) f_neg (fun i x ↦ by rw [map_neg, eval_coupledQuadPoly]) hf_zero S
  have hJ_neg : targetJacobian f_neg xStar = Matrix.of ![![6, 1], ![2, 5]] := by
    have hneg_eq : targetJacobian f_neg xStar = -targetJacobian coupledQuadField xStar := by
      ext i j; rw [targetJacobian_def, targetJacobian_def, Matrix.neg_apply, jacobianMatrix_apply,
        jacobianMatrix_apply, show (fun y i ↦ f_neg i y) = -(fun y i ↦ coupledQuadField i y) from
          rfl, fderiv_neg, neg_apply, Pi.neg_apply]
    rw [hneg_eq, targetJacobian_coupledQuadField]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hcp_t : (targetJacobian f_neg xStar).charpoly = (X - C 4) * (X - C 7) := by
    rw [hJ_neg, charpoly_fin_two_of]; simp only [map_ofNat, map_one]; ring
  obtain ⟨hspR, hspC⟩ := spectrum_of_charpoly_quad hcp_t
  have hcp_nc : J_nc.charpoly = (X - C 4) * (X - C 7) * (X + C 1) ^ 4 := by
    rw [show J_nc = _ from hJnc, charpoly_kroneckerPedsJacobian_uniformMeanFieldProj, hcp_t]
  have hmult : J_nc.charpoly.rootMultiplicity (-1) = 4 := by
    rw [show J_nc = _ from hJnc, rootMultiplicity_kroneckerPedsJacobian_neg_alpha _
      (isIdempotentElem_uniformMeanFieldProj 3) 1, rank_uniformMeanFieldProj 3, hcp_t,
      rootMultiplicity_eq_zero (by rw [IsRoot.def]; norm_num)]
  have hmem (μ : ℝ) (h : J_nc.charpoly.eval μ = 0) : μ ∈ spectrum ℝ J_nc :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h
  exact ⟨heqC, heqM, heqN, hJ_neg, hspR,
    fun μ hμ ↦ by rw [hspC] at hμ; rcases hμ with rfl | rfl <;> norm_num,
    hJc.trans hJnc.symm, hJm.trans hJnc.symm, hcp_nc, hmem 4 (by rw [hcp_nc]; simp),
    hmem 7 (by rw [hcp_nc]; simp), hmem (-1) (by rw [hcp_nc]; simp), hmult⟩

end Papers.arxiv_2201_02355
