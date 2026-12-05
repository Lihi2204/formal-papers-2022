module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06051.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gradients of Quotients and Spectrum Folding for Hermitian Eigenvalue Problems

Formalization of Section 2 of Marko Huhtanen and Olavi Nevanlinna,
*"Gradients of Quotients and Eigenvalue Problems"* (`arXiv:2211.06051`,
BIT Numerical Mathematics, 2025), proved under standard Lean axioms:

* Simultaneous diagonalization of nonsingular Hermitian pencils.
* Conjugate co-gradient derivations for the Rayleigh quotient and squared optimal quotient.
* Theorem 2.1: folded spectrum characterization of Hermitian generalized eigenvalue problems.
* Corollary 2.2: existence of a Hermitian square root for a definite Hermitian pencil.
* Theorem 2.3: spectral distance bound intertwining Rayleigh and optimal quotients.
* Algorithm 1 monotonicity and Examples 1–3 (Lanczos subspace, FEM saddle-point problem,
  and quadratic matrix pencil linearization).
-/

namespace Papers.arxiv_2211_06051

open Complex Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

public section

variable {n : ℕ}

/-! ### Private matrix helpers -/

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma conjTranspose_mul_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma isUnit_unitaryGroup_coe (U : Matrix.unitaryGroup (Fin n) ℂ) :
    IsUnit (U : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨(U : Matrix (Fin n) (Fin n) ℂ), (U : Matrix (Fin n) (Fin n) ℂ)ᴴ,
    unitary_mul_conjTranspose U, conjTranspose_mul_unitary U⟩, rfl⟩

private lemma mul_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isUnit_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  ⟨⟨A⁻¹, A, inv_mul_of_isUnit hA, mul_inv_of_isUnit hA⟩, rfl⟩

private lemma matMul_injective_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    Function.Injective (matMul A) := by
  intro x y hxy
  have h := congrArg (matMul A⁻¹) hxy
  rw [← matMul_mul, ← matMul_mul, inv_mul_of_isUnit hA, one_matMul, one_matMul] at h
  exact h

private lemma smul_diagonal_eq (c : ℂ) (d : Fin n → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

private lemma exists_real_combination_isUnit_of_exists {M N : Matrix (Fin n) (Fin n) ℂ}
    (hns : ∃ α β : ℂ, IsUnit (α • M + β • N)) :
    IsUnit M ∨ ∃ c : ℝ, IsUnit ((c : ℂ) • M + N) := by
  by_cases hM : IsUnit M
  · exact Or.inl hM
  · right
    rcases hns with ⟨α, β, hU⟩
    have hβ : β ≠ 0 := by
      intro h0
      subst h0
      simp only [zero_smul, add_zero] at hU
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff] at hdet
      exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet.2))
    let P : Polynomial ℂ :=
      Matrix.det (Matrix.of fun i j ↦ Polynomial.C (N i j) + Polynomial.X * Polynomial.C (M i j))
    have hPeval : ∀ t : ℂ, P.eval t = Matrix.det (t • M + N) := by
      intro t
      change Polynomial.evalRingHom t P = Matrix.det (t • M + N)
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hPne : P ≠ 0 := by
      intro h0
      have h1 : P.eval (α / β) = 0 := by simp [h0]
      rw [hPeval] at h1
      have hunit : IsUnit ((α / β) • M + N) := by
        have heq : (α / β) • M + N = β⁻¹ • (α • M + β • N) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hβ]
        rw [heq]
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hβ)) (isUnit_iff_ne_zero.mp hdet)
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit) h1
    have hfin : {z : ℂ | P.eval z = 0}.Finite := by
      refine (P.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def]
      exact hz
    have hinf : (Set.range ((↑) : ℝ → ℂ)).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    rcases (hinf.sdiff hfin).nonempty with ⟨_, ⟨c, rfl⟩, hc⟩
    refine ⟨c, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    rw [← hPeval]
    exact hc

private lemma conjTranspose_eigenvectorUnitary_mul_self
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
  have h := hA.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma spectral_eq_mul_diagonal_mul_conjTranspose
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma exists_hermitian_sqrt_of_posDef {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    ∃ S Sinv : Matrix (Fin n) (Fin n) ℂ,
      S.IsHermitian ∧ Sinv.IsHermitian ∧
      S * S = H ∧ S * Sinv = 1 ∧ Sinv * S = 1 := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.1.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.1.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := conjTranspose_mul_unitary hH.1.eigenvectorUnitary
  let d := hH.1.eigenvalues
  have hd : ∀ i, 0 < d i := hH.eigenvalues_pos
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ))
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hDinv : Dinv.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  refine ⟨U * D * Uᴴ, U * Dinv * Uᴴ,
    Matrix.isHermitian_mul_mul_conjTranspose U hD,
    Matrix.isHermitian_mul_mul_conjTranspose U hDinv, ?_, ?_, ?_⟩
  · calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
      _ = H := (spectral_eq_mul_diagonal_mul_conjTranspose hH.1).symm
  · calc (U * D * Uᴴ) * (U * Dinv * Uᴴ)
        = U * D * (Uᴴ * U) * Dinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsq)
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  · calc (U * Dinv * Uᴴ) * (U * D * Uᴴ)
        = U * Dinv * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Dinv * D) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsq)
      _ = 1 := by rw [Matrix.mul_one, hUUh]

private lemma posDef_fromBlocks_one_right {m k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : B.PosDef) :
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 B).PosDef := by
  have hH : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 B).IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one Matrix.conjTranspose_zero hB.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef := Matrix.PosDef.one
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.one_mulVec]
  change 0 < star (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) +
      star (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr))
  by_cases hx1 : x ∘ Sum.inl = 0
  · have hx2 : x ∘ Sum.inr ≠ 0 := by
      intro h0
      apply hx
      ext i
      cases i with
      | inl i => exact congrFun hx1 i
      | inr j => exact congrFun h0 j
    have h2 := hB.dotProduct_mulVec_pos hx2
    rw [hx1]
    simpa using h2
  · have h1pos := h1.dotProduct_mulVec_pos hx1
    have h2nonneg := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa only [Matrix.one_mulVec] using add_pos_of_pos_of_nonneg h1pos h2nonneg

private lemma isHermitian_iff_forall_im_dotProduct_zero {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) :
    H.IsHermitian ↔ ∀ z : ι → ℂ, (star z ⬝ᵥ (H *ᵥ z)).im = 0 := by
  classical
  constructor
  · intro hH z
    exact hH.im_star_dotProduct_mulVec_self z
  · intro h
    have hbasis : ∀ a b : ι,
        star (Pi.single a (1 : ℂ)) ⬝ᵥ (H *ᵥ Pi.single b (1 : ℂ)) = H a b := by
      intro a b
      rw [Matrix.mulVec_single_one, dotProduct]
      simp [Pi.single_apply, Matrix.col_apply]
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    have hdiag : ∀ k : ι, (H k k).im = 0 := by
      intro k
      have hk := h (Pi.single k 1)
      rwa [hbasis k k] at hk
    have h1 := h (Pi.single i 1 + Pi.single j 1)
    have h2 := h (Pi.single i 1 + Complex.I • Pi.single j 1)
    have he1 : star (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ
        (H *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        H i i + H i j + H j i + H j j := by
      rw [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hbasis, hbasis, hbasis, hbasis]
      ring
    have he2 : star (Pi.single i (1 : ℂ) + Complex.I • Pi.single j 1) ⬝ᵥ
        (H *ᵥ (Pi.single i 1 + Complex.I • Pi.single j 1)) =
        H i i + Complex.I * H i j - Complex.I * H j i + H j j := by
      rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        hbasis, hbasis, hbasis, hbasis]
      simp only [smul_eq_mul, Complex.star_def, conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [he1] at h1
    rw [he2] at h2
    simp only [Complex.add_im, Complex.sub_im, Complex.I_mul_im, hdiag i, hdiag j,
      add_zero, zero_add] at h1 h2
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
      linarith
    · simp only [Complex.star_def, Complex.conj_im]
      linarith

/-! ### 1. Simultaneous diagonalization of nonsingular Hermitian pencils -/

/-- Simultaneous diagonalization of a nonsingular Hermitian linear matrix pencil `(M, N)`:
there exist a unitary matrix `U`, an invertible matrix `X`, and real diagonal entries `d₁, d₂`
(never simultaneously zero) such that `Uᴴ M X = diag(d₁)` and `Uᴴ N X = diag(d₂)`. -/
theorem exists_unitary_invertible_diag_of_isHermitianPencil
    {M N : Matrix (Fin n) (Fin n) ℂ}
    (hns : IsNonsingularPencil M N) (hH : IsHermitianPencil M N) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
      (d₁ d₂ : Fin n → ℝ),
      IsUnit X ∧
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * X = Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) ∧
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * N * X = Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) ∧
      ∀ i, d₁ i ≠ 0 ∨ d₂ i ≠ 0 := by
  have hH' : (Nᴴ * M).IsHermitian := (isHermitianPencil_iff M N).mp hH
  have hns' : ∃ α β : ℂ, IsUnit (α • M + β • N) := (isNonsingularPencil_iff M N).mp hns
  rcases exists_real_combination_isUnit_of_exists hns' with hM | ⟨c, hK⟩
  · have hB : (N * M⁻¹).IsHermitian := by
      have hMHN : Mᴴ * N = Nᴴ * M := by
        calc Mᴴ * N = (Nᴴ * M)ᴴ := by simp [Matrix.conjTranspose_mul]
          _ = Nᴴ * M := hH'.eq
      change (N * M⁻¹)ᴴ = N * M⁻¹
      calc (N * M⁻¹)ᴴ
          = (M⁻¹)ᴴ * Nᴴ := Matrix.conjTranspose_mul N M⁻¹
        _ = (M⁻¹)ᴴ * Nᴴ * (M * M⁻¹) := by rw [mul_inv_of_isUnit hM, Matrix.mul_one]
        _ = (M⁻¹)ᴴ * (Nᴴ * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (M⁻¹)ᴴ * (Mᴴ * N) * M⁻¹ := by rw [hMHN]
        _ = ((M⁻¹)ᴴ * Mᴴ) * (N * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (M * M⁻¹)ᴴ * (N * M⁻¹) := by rw [← Matrix.conjTranspose_mul]
        _ = N * M⁻¹ := by rw [mul_inv_of_isUnit hM, Matrix.conjTranspose_one, Matrix.one_mul]
    let U := hB.eigenvectorUnitary
    refine ⟨U, M⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ), fun _ ↦ 1, hB.eigenvalues,
      (isUnit_inv_of_isUnit hM).mul (isUnit_unitaryGroup_coe U), ?_, ?_, fun _ ↦ Or.inl one_ne_zero⟩
    · calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (M⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (M * M⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) := by
              rw [mul_inv_of_isUnit hM, Matrix.mul_one]
        _ = 1 := conjTranspose_mul_unitary U
        _ = Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) := by simp [Matrix.diagonal_one]
    · calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * N * (M⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (N * M⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) :=
              conjTranspose_eigenvectorUnitary_mul_self hB
  · set K : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • M + N
    set A : Matrix (Fin n) (Fin n) ℂ := M * K⁻¹
    have hNK : N * K⁻¹ = 1 - (c : ℂ) • A := by
      have hsub : N = K - (c : ℂ) • M := by simp [K]
      rw [hsub, Matrix.sub_mul, mul_inv_of_isUnit hK, Matrix.smul_mul]
    have hHconj : ((K⁻¹)ᴴ * (Nᴴ * M) * K⁻¹).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul K⁻¹ hH'
    have hHconj_eq : (K⁻¹)ᴴ * (Nᴴ * M) * K⁻¹ = A - (c : ℂ) • (Aᴴ * A) := by
      calc (K⁻¹)ᴴ * (Nᴴ * M) * K⁻¹
          = (N * K⁻¹)ᴴ * (M * K⁻¹) := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
        _ = (1 - (c : ℂ) • A)ᴴ * A := by rw [hNK]
        _ = (1 - (c : ℂ) • Aᴴ) * A := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
                Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        _ = A - (c : ℂ) • (Aᴴ * A) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have hA : A.IsHermitian := by
      have hAeq : A = (K⁻¹)ᴴ * (Nᴴ * M) * K⁻¹ + (c : ℂ) • (Aᴴ * A) := by
        rw [hHconj_eq, sub_add_cancel]
      rw [hAeq]
      exact hHconj.add
        ((Matrix.isHermitian_conjTranspose_mul_self A).smul
          (show IsSelfAdjoint (c : ℂ) by simp [IsSelfAdjoint]))
    let U := hA.eigenvectorUnitary
    refine ⟨U, K⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ), hA.eigenvalues,
      fun i ↦ 1 - c * hA.eigenvalues i,
      (isUnit_inv_of_isUnit hK).mul (isUnit_unitaryGroup_coe U), ?_, ?_, ?_⟩
    · calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * (K⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) := by
              simp only [A, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) :=
              conjTranspose_eigenvectorUnitary_mul_self hA
    · calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * N * (K⁻¹ * (U : Matrix (Fin n) (Fin n) ℂ))
          = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (N * K⁻¹) * (U : Matrix (Fin n) (Fin n) ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (1 - (c : ℂ) • A) *
              (U : Matrix (Fin n) (Fin n) ℂ) := by rw [hNK]
        _ = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) -
              (c : ℂ) • ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
                (U : Matrix (Fin n) (Fin n) ℂ)) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = 1 - (c : ℂ) • Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
              rw [conjTranspose_mul_unitary U, conjTranspose_eigenvectorUnitary_mul_self hA]
        _ = Matrix.diagonal (fun i ↦ ((1 - c * hA.eigenvalues i : ℝ) : ℂ)) := by
              ext i j
              by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    · intro i
      by_cases h0 : hA.eigenvalues i = 0
      · right
        simp [h0]
      · exact Or.inl h0

/-! ### 2. Conjugate co-gradient derivation of (4), (5), and (6) -/

/-- For a Hermitian pencil `(M, N)` and any `z` with `N z ≠ 0`, the inner product `(M z, N z)`
is real and critical points of the Rayleigh quotient correspond to `Nᴴ M z = rq(z) Nᴴ N z`. -/
theorem conjCoGrad_rayleighQuotient_hermitian
    {M N : Matrix (Fin n) (Fin n) ℂ} (hH : IsHermitianPencil M N)
    {z : EuclideanSpace ℂ (Fin n)} (hNz : matMul N z ≠ 0) :
    (cInner (matMul M z) (matMul N z)).im = 0 ∧
      (conjCoGrad (fun y ↦ (rayleighQuotient M N y).re) z = 0 ↔
        matMul (Nᴴ * M) z = rayleighQuotient M N z • matMul (Nᴴ * N) z) := by
  have hH' : (Nᴴ * M).IsHermitian := (isHermitianPencil_iff M N).mp hH
  have him : ∀ y : EuclideanSpace ℂ (Fin n), (cInner (matMul M y) (matMul N y)).im = 0 := by
    intro y
    rw [cInner_matMul_right, ← matMul_mul, cInner_eq_star_dotProduct, ofLp_matMul]
    exact hH'.im_star_dotProduct_mulVec_self (WithLp.ofLp y)
  refine ⟨him z, ?_⟩
  have hfun : (fun y : EuclideanSpace ℂ (Fin n) ↦ (rayleighQuotient M N y).re) =
      fun y ↦ (cInner (matMul (Nᴴ * M) y) y).re / ‖matMul N y‖ ^ 2 := by
    ext y
    rw [rayleighQuotient_def, Complex.div_ofReal_re, cInner_matMul_right, ← matMul_mul]
  have hg_eq : (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul N y‖ ^ 2) =
      fun y ↦ (cInner (matMul (Nᴴ * N) y) y).re := by
    ext y
    rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
      Complex.ofReal_re]
  have hf_diff : DifferentiableAt ℝ (fun y ↦ (cInner (matMul (Nᴴ * M) y) y).re) z :=
    differentiable_hermitian_quadForm (Nᴴ * M) z
  have hg_diff : DifferentiableAt ℝ (fun y ↦ ‖matMul N y‖ ^ 2) z := by
    rw [hg_eq]
    exact differentiable_hermitian_quadForm (Nᴴ * N) z
  have hg_ne : ‖matMul N z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hNz)
  have hcg : conjCoGrad (fun y ↦ (rayleighQuotient M N y).re) z =
      ((‖matMul N z‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        (matMul (Nᴴ * M) z - rayleighQuotient M N z • matMul (Nᴴ * N) z) := by
    rw [hfun, conjCoGrad_div hf_diff hg_diff hg_ne, conjCoGrad_hermitian_quadForm hH' z,
      conjCoGrad_norm_sq_matMul N z]
    congr 2
    rw [rayleighQuotient_def, cInner_matMul_right, ← matMul_mul]
    have hre : cInner (matMul (Nᴴ * M) z) z = ((cInner (matMul (Nᴴ * M) z) z).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp only [Complex.ofReal_im]
        have hz := him z
        rwa [cInner_matMul_right, ← matMul_mul] at hz
    rw [Complex.ofReal_div, ← hre]
  rw [hcg, smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero]
  simp [hg_ne, sub_eq_zero]

/-- For a Hermitian pencil `(M, N)` and `(M z, N z) ≠ 0`, squaring the optimal quotient gives
`oq_{M,N}(z)² = ‖M z‖² / ‖N z‖²`. -/
theorem optimalQuotient_sq_eq_optimalQuotientSq
    {M N : Matrix (Fin n) (Fin n) ℂ} (hH : IsHermitianPencil M N)
    {z : EuclideanSpace ℂ (Fin n)} (hMNz : cInner (matMul M z) (matMul N z) ≠ 0) :
    optimalQuotient M N z ^ 2 = (optimalQuotientSq M N z : ℂ) := by
  have hH' : (Nᴴ * M).IsHermitian := (isHermitianPencil_iff M N).mp hH
  have him : (cInner (matMul M z) (matMul N z)).im = 0 := by
    rw [cInner_matMul_right, ← matMul_mul, cInner_eq_star_dotProduct, ofLp_matMul]
    exact hH'.im_star_dotProduct_mulVec_self (WithLp.ofLp z)
  set c := cInner (matMul M z) (matMul N z)
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [him])
  have hcre_ne : c.re ≠ 0 := by
    intro h0
    apply hMNz
    rw [hc_eq, h0, Complex.ofReal_zero]
  have hphase : (c / (‖c‖ : ℂ)) ^ 2 = 1 := by
    rw [hc_eq, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      div_pow, sq_abs, div_self (pow_ne_zero 2 hcre_ne), Complex.ofReal_one]
  rw [optimalQuotient_def, optimalQuotientSq_def, mul_pow, hphase, one_mul,
    ← Complex.ofReal_pow, div_pow]

/-- Conjugate co-gradient of the squared optimal quotient `z ↦ ‖M z‖² / ‖N z‖²`. -/
theorem conjCoGrad_optimalQuotientSq (M N : Matrix (Fin n) (Fin n) ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hNz : matMul N z ≠ 0) :
    conjCoGrad (optimalQuotientSq M N) z =
      ((‖matMul N z‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        (matMul (Mᴴ * M) z - (optimalQuotientSq M N z : ℂ) • matMul (Nᴴ * N) z) := by
  have hf_eq : (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul M y‖ ^ 2) =
      fun y ↦ (cInner (matMul (Mᴴ * M) y) y).re := by
    ext y
    rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
      Complex.ofReal_re]
  have hg_eq : (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul N y‖ ^ 2) =
      fun y ↦ (cInner (matMul (Nᴴ * N) y) y).re := by
    ext y
    rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
      Complex.ofReal_re]
  have hf_diff : DifferentiableAt ℝ (fun y ↦ ‖matMul M y‖ ^ 2) z := by
    rw [hf_eq]
    exact differentiable_hermitian_quadForm (Mᴴ * M) z
  have hg_diff : DifferentiableAt ℝ (fun y ↦ ‖matMul N y‖ ^ 2) z := by
    rw [hg_eq]
    exact differentiable_hermitian_quadForm (Nᴴ * N) z
  have hg_ne : ‖matMul N z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hNz)
  have hfun : optimalQuotientSq M N = fun y ↦ ‖matMul M y‖ ^ 2 / ‖matMul N y‖ ^ 2 := by
    ext y
    exact optimalQuotientSq_def M N y
  rw [hfun, conjCoGrad_div hf_diff hg_diff hg_ne,
    conjCoGrad_norm_sq_matMul M z, conjCoGrad_norm_sq_matMul N z]

/-! ### 3. Folded spectrum theorem for Hermitian pencils -/

private lemma conj_sq_of_diag {M X : Matrix (Fin n) (Fin n) ℂ}
    {U : Matrix.unitaryGroup (Fin n) ℂ} {d : Fin n → ℝ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * X = Matrix.diagonal (fun i ↦ (d i : ℂ))) :
    Xᴴ * (Mᴴ * M) * X = Matrix.diagonal (fun i ↦ (d i : ℂ) ^ 2) := by
  calc Xᴴ * (Mᴴ * M) * X
      = Xᴴ * Mᴴ * (1 * M) * X := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = Xᴴ * Mᴴ * ((U : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M) * X := by
          rw [unitary_mul_conjTranspose U]
    _ = ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * X)ᴴ *
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * X) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i ↦ (d i : ℂ)))ᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
          rw [hdiag]
    _ = Matrix.diagonal (fun i ↦ (d i : ℂ) ^ 2) := by
          rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          simp [sq]

/-- Forward direction of the folded spectrum theorem: every eigenvalue `λ` of a nonsingular
Hermitian pencil `(M, N)` is real, and its eigenvector `z` satisfies `Mᴴ M z = λ² Nᴴ N z`. -/
theorem folded_spectrum_forward {M N : Matrix (Fin n) (Fin n) ℂ}
    (hns : IsNonsingularPencil M N) (hH : IsHermitianPencil M N)
    {lam : ℂ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (heig : matMul M z = lam • matMul N z) :
    lam.im = 0 ∧ matMul (Mᴴ * M) z = (lam ^ 2) • matMul (Nᴴ * N) z := by
  rcases exists_unitary_invertible_diag_of_isHermitianPencil hns hH with
    ⟨U, X, d₁, d₂, hX, hMdiag, hNdiag, hne⟩
  let w : EuclideanSpace ℂ (Fin n) := matMul X⁻¹ z
  have hXw : matMul X w = z := by
    rw [← matMul_mul, mul_inv_of_isUnit hX, one_matMul]
  have hw : w ≠ 0 := by
    intro h0
    apply hz
    rw [← hXw, h0, matMul_zero]
  have hcoord : ∀ i : Fin n, (d₁ i : ℂ) * w i = lam * ((d₂ i : ℂ) * w i) := by
    have hU : matMul ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M * X) w =
        lam • matMul ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * N * X) w := by
      rw [matMul_mul, matMul_mul, hXw, matMul_mul, matMul_mul, hXw, ← matMul_smul, heig]
    rw [hMdiag, hNdiag] at hU
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hU
    simpa [matMul_apply, Matrix.mulVec_diagonal] using hi
  have him : lam.im = 0 := by
    have ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw
      ext i
      exact hall i
    have hci : (d₁ i : ℂ) = lam * (d₂ i : ℂ) := by
      have hc := hcoord i
      rw [← mul_assoc] at hc
      exact mul_right_cancel₀ hi hc
    have hd2 : d₂ i ≠ 0 := by
      intro h0
      have hd1 : d₁ i = 0 := by
        rw [h0, Complex.ofReal_zero, mul_zero] at hci
        exact Complex.ofReal_eq_zero.mp hci
      exact (hne i).elim (fun h ↦ h hd1) (fun h ↦ h h0)
    have hlam : lam = ((d₁ i / d₂ i : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hd2)).mpr hci.symm
    rw [hlam, Complex.ofReal_im]
  have hMsq : Xᴴ * (Mᴴ * M) * X = Matrix.diagonal (fun i ↦ (d₁ i : ℂ) ^ 2) :=
    conj_sq_of_diag hMdiag
  have hNsq : Xᴴ * (Nᴴ * N) * X = Matrix.diagonal (fun i ↦ (d₂ i : ℂ) ^ 2) :=
    conj_sq_of_diag hNdiag
  have hXh : IsUnit Xᴴ := by
    refine ⟨⟨Xᴴ, (X⁻¹)ᴴ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.conjTranspose_mul, inv_mul_of_isUnit hX, Matrix.conjTranspose_one]
    · rw [← Matrix.conjTranspose_mul, mul_inv_of_isUnit hX, Matrix.conjTranspose_one]
  refine ⟨him, matMul_injective_of_isUnit hXh ?_⟩
  have hgoal : matMul (Xᴴ * (Mᴴ * M) * X) w = (lam ^ 2) • matMul (Xᴴ * (Nᴴ * N) * X) w := by
    rw [hMsq, hNsq]
    ext i
    simp only [matMul_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hc := hcoord i
      rw [← mul_assoc] at hc
      have hci : (d₁ i : ℂ) = lam * (d₂ i : ℂ) := mul_right_cancel₀ hwi hc
      rw [hci]
      ring
  simpa only [matMul_mul, hXw, matMul_smul] using hgoal

/-- Backward direction of the folded spectrum theorem: every eigenvalue `μ` of the folded pencil
`(Mᴴ M, Nᴴ N)` is real and nonnegative, and any eigenvector `z` decomposes as `z = zPos + zNeg`
into eigenvectors of `(M, N)` for `+√μ` and `-√μ`. -/
theorem folded_spectrum_backward {M N : Matrix (Fin n) (Fin n) ℂ}
    (hns : IsNonsingularPencil M N) (hH : IsHermitianPencil M N)
    {mu : ℂ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (heig : matMul (Mᴴ * M) z = mu • matMul (Nᴴ * N) z) :
    (mu.im = 0 ∧ 0 ≤ mu.re) ∧
      ∃ zPos zNeg : EuclideanSpace ℂ (Fin n),
        z = zPos + zNeg ∧
        matMul M zPos = (Real.sqrt mu.re : ℂ) • matMul N zPos ∧
        matMul M zNeg = -(Real.sqrt mu.re : ℂ) • matMul N zNeg := by
  rcases exists_unitary_invertible_diag_of_isHermitianPencil hns hH with
    ⟨U, X, d₁, d₂, hX, hMdiag, hNdiag, hne⟩
  let w : EuclideanSpace ℂ (Fin n) := matMul X⁻¹ z
  have hXw : matMul X w = z := by
    rw [← matMul_mul, mul_inv_of_isUnit hX, one_matMul]
  have hw : w ≠ 0 := by
    intro h0
    apply hz
    rw [← hXw, h0, matMul_zero]
  have hMsq : Xᴴ * (Mᴴ * M) * X = Matrix.diagonal (fun i ↦ (d₁ i : ℂ) ^ 2) :=
    conj_sq_of_diag hMdiag
  have hNsq : Xᴴ * (Nᴴ * N) * X = Matrix.diagonal (fun i ↦ (d₂ i : ℂ) ^ 2) :=
    conj_sq_of_diag hNdiag
  have hcoord : ∀ i : Fin n, (d₁ i : ℂ) ^ 2 * w i = mu * ((d₂ i : ℂ) ^ 2 * w i) := by
    have hXh : matMul (Xᴴ * (Mᴴ * M) * X) w = mu • matMul (Xᴴ * (Nᴴ * N) * X) w := by
      calc matMul (Xᴴ * (Mᴴ * M) * X) w
          = matMul Xᴴ (matMul (Mᴴ * M) (matMul X w)) := by rw [matMul_mul, matMul_mul]
        _ = matMul Xᴴ (mu • matMul (Nᴴ * N) z) := by rw [hXw, heig]
        _ = mu • matMul (Xᴴ * (Nᴴ * N) * X) w := by
            rw [matMul_smul, ← matMul_mul, ← hXw, ← matMul_mul]
    rw [hMsq, hNsq] at hXh
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) hXh
    simpa [matMul_apply, Matrix.mulVec_diagonal] using hi
  have hmu_real : mu.im = 0 ∧ 0 ≤ mu.re := by
    have ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw
      ext i
      exact hall i
    have hci : (d₁ i : ℂ) ^ 2 = mu * (d₂ i : ℂ) ^ 2 := by
      have hc := hcoord i
      rw [← mul_assoc] at hc
      exact mul_right_cancel₀ hi hc
    have hd2 : d₂ i ≠ 0 := by
      intro h0
      have hd1 : d₁ i = 0 := by
        rw [h0, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at hci
        exact Complex.ofReal_eq_zero.mp hci
      exact (hne i).elim (fun h ↦ h hd1) (fun h ↦ h h0)
    have hmu_eq : mu = ((d₁ i ^ 2 / d₂ i ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
      exact (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd2))).mpr hci.symm
    rw [hmu_eq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  set s : ℝ := Real.sqrt mu.re
  have hmu_eq_s : mu = ((s ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt hmu_real.2]
    exact Complex.ext (by simp) (by simp [hmu_real.1])
  classical
  let wPos : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if d₁ i = s * d₂ i then w i else 0
  let wNeg : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if d₁ i = s * d₂ i then 0 else w i
  have hw_split : w = wPos + wNeg := by
    ext i
    change w i = (if d₁ i = s * d₂ i then w i else 0) + (if d₁ i = s * d₂ i then 0 else w i)
    split_ifs <;> simp
  have hUh_unit : IsUnit (U : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    ⟨⟨(U : Matrix (Fin n) (Fin n) ℂ)ᴴ, (U : Matrix (Fin n) (Fin n) ℂ),
      conjTranspose_mul_unitary U, unitary_mul_conjTranspose U⟩, rfl⟩
  refine ⟨hmu_real, matMul X wPos, matMul X wNeg, ?_, ?_, ?_⟩
  · rw [← matMul_add, ← hw_split, hXw]
  · apply matMul_injective_of_isUnit hUh_unit
    rw [matMul_smul, ← matMul_mul, ← matMul_mul, ← matMul_mul, ← matMul_mul, hMdiag, hNdiag]
    ext i
    simp only [matMul_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    change (d₁ i : ℂ) * (if d₁ i = s * d₂ i then w i else 0) =
      (s : ℂ) * ((d₂ i : ℂ) * (if d₁ i = s * d₂ i then w i else 0))
    split_ifs with h
    · rw [h, Complex.ofReal_mul, mul_assoc]
    · simp
  · apply matMul_injective_of_isUnit hUh_unit
    rw [matMul_smul, ← matMul_mul, ← matMul_mul, ← matMul_mul, ← matMul_mul, hMdiag, hNdiag]
    ext i
    simp only [matMul_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    change (d₁ i : ℂ) * (if d₁ i = s * d₂ i then 0 else w i) =
      -(s : ℂ) * ((d₂ i : ℂ) * (if d₁ i = s * d₂ i then 0 else w i))
    split_ifs with h
    · simp
    · by_cases hwi : w i = 0
      · simp [hwi]
      · have hci : (d₁ i : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) * (d₂ i : ℂ) ^ 2 := by
          have hc := hcoord i
          rw [← mul_assoc, hmu_eq_s] at hc
          exact mul_right_cancel₀ hwi hc
        have hsq : d₁ i ^ 2 = (s * d₂ i) ^ 2 := by
          have h1 : ((d₁ i ^ 2 : ℝ) : ℂ) = (((s * d₂ i) ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, hci]
            push_cast
            ring
          exact Complex.ofReal_injective h1
        have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        have hneg : d₁ i = -(s * d₂ i) := hpm.resolve_left h
        rw [hneg]
        push_cast
        ring

/-- Spectrum folding equivalence for a nonsingular Hermitian pencil `(M, N)`:
`μ ∈ σ(Mᴴ M, Nᴴ N)` if and only if `μ = λ²` for some `λ ∈ σ(M, N)`. -/
theorem folded_spectrum_iff {M N : Matrix (Fin n) (Fin n) ℂ}
    (hns : IsNonsingularPencil M N) (hH : IsHermitianPencil M N) {mu : ℂ} :
    mu ∈ pencilSpectrum (Mᴴ * M) (Nᴴ * N) ↔
      ∃ lam ∈ pencilSpectrum M N, mu = lam ^ 2 := by
  constructor
  · intro hmem
    rw [mem_pencilSpectrum_iff] at hmem
    rcases hmem with ⟨z, hz, heig⟩
    rcases folded_spectrum_backward hns hH hz heig with
      ⟨⟨him, hre⟩, zPos, zNeg, hsplit, hPos, hNeg⟩
    have hsq : (Real.sqrt mu.re : ℂ) ^ 2 = mu := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hre]
      exact Complex.ext (by simp) (by simp [him])
    by_cases hP0 : zPos = 0
    · have hN0 : zNeg ≠ 0 := by
        intro h0
        apply hz
        rw [hsplit, hP0, h0, add_zero]
      refine ⟨-(Real.sqrt mu.re : ℂ), (mem_pencilSpectrum_iff).mpr ⟨zNeg, hN0, hNeg⟩, ?_⟩
      rw [neg_sq, hsq]
    · exact ⟨(Real.sqrt mu.re : ℂ), (mem_pencilSpectrum_iff).mpr ⟨zPos, hP0, hPos⟩, hsq.symm⟩
  · rintro ⟨lam, hmem, rfl⟩
    rw [mem_pencilSpectrum_iff] at hmem ⊢
    rcases hmem with ⟨z, hz, heig⟩
    exact ⟨z, hz, (folded_spectrum_forward hns hH hz heig).2⟩

/-! ### 4. Hermitian square root of a definite Hermitian pencil -/

private lemma exists_posDef_smul_add_of_posDef_isHermitian
    {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) (hQ : Q.IsHermitian) :
    ∃ c : ℝ, ((c : ℂ) • P + Q).PosDef := by
  rcases exists_hermitian_sqrt_of_posDef hP with ⟨S, Sinv, hS, hSinv, hSS, hSSinv, hSinvS⟩
  let T : Matrix (Fin n) (Fin n) ℂ := Sinv * Q * Sinv
  have hT : T.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul Sinv hQ
    simpa [T, hSinv.eq] using h
  let c : ℝ := 1 + ∑ i : Fin n, |hT.eigenvalues i|
  let U : Matrix (Fin n) (Fin n) ℂ := hT.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hT.eigenvectorUnitary
  have hDpos : (Matrix.diagonal (fun i : Fin n ↦ ((c + hT.eigenvalues i : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hle : |hT.eigenvalues i| ≤ ∑ j : Fin n, |hT.eigenvalues j| :=
      Finset.single_le_sum (f := fun j ↦ |hT.eigenvalues j|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    have hpos : 0 < c + hT.eigenvalues i := by
      have hneg := neg_abs_le (hT.eigenvalues i)
      dsimp only [c]
      linarith
    exact Complex.zero_lt_real.mpr hpos
  have hMpos : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + T).PosDef := by
    have heq : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + T =
        Uᴴᴴ * Matrix.diagonal (fun i ↦ ((c + hT.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + T
          = (c : ℂ) • (U * Uᴴ) +
              U * Matrix.diagonal (fun i ↦ (hT.eigenvalues i : ℂ)) * Uᴴ := by
              rw [hUUh, ← spectral_eq_mul_diagonal_mul_conjTranspose hT]
        _ = U * ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
              Matrix.diagonal (fun i ↦ (hT.eigenvalues i : ℂ))) * Uᴴ := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun i ↦ ((c + hT.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
              congr 2
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
                Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> simp
    rw [heq]
    refine hDpos.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
    have h := congrArg U.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec] using h
  refine ⟨c, ?_⟩
  have hcomb : (c : ℂ) • P + Q = Sᴴ * ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + T) * S := by
    rw [hS.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hSS]
    congr 1
    simp only [T, Matrix.mul_assoc]
    rw [hSinvS, Matrix.mul_one, ← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
  rw [hcomb]
  refine hMpos.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg Sinv.mulVec hxy
  simpa only [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec] using h

private lemma real_smul_matrix_eq_complex_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

/-- Existence of a Hermitian square root for a definite Hermitian pencil: if `A, B` are Hermitian
and `span_ℝ {A, B}` contains a positive definite matrix, then there exists a nonsingular Hermitian
pencil `(M, N)` with `span_ℝ {Mᴴ M, Nᴴ N} = span_ℝ {A, B}`. -/
theorem exists_hermitian_square_root {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpos : ∃ α β : ℝ, ((α : ℂ) • A + (β : ℂ) • B).PosDef) :
    ∃ M N : Matrix (Fin n) (Fin n) ℂ,
      IsNonsingularPencil M N ∧ IsHermitianPencil M N ∧
      Submodule.span ℝ ({Mᴴ * M, Nᴴ * N} : Set (Matrix (Fin n) (Fin n) ℂ)) =
        Submodule.span ℝ ({A, B} : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  rcases hpos with ⟨α, β, hP⟩
  let P : Matrix (Fin n) (Fin n) ℂ := (α : ℂ) • A + (β : ℂ) • B
  have hPeq_real : P = α • A + β • B := by
    dsimp only [P]
    rw [real_smul_matrix_eq_complex_smul, real_smul_matrix_eq_complex_smul]
  have hP_mem : P ∈ Submodule.span ℝ ({A, B} : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hPeq_real]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ β (Submodule.subset_span (by simp)))
  have hpair : ∃ P₁ P₂ : Matrix (Fin n) (Fin n) ℂ, P₁.PosDef ∧ P₂.PosDef ∧
      Submodule.span ℝ ({P₁, P₂} : Set (Matrix (Fin n) (Fin n) ℂ)) =
        Submodule.span ℝ ({A, B} : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    by_cases hAB : A ∈ Submodule.span ℝ ({P} : Set (Matrix (Fin n) (Fin n) ℂ)) ∧
        B ∈ Submodule.span ℝ ({P} : Set (Matrix (Fin n) (Fin n) ℂ))
    · refine ⟨P, P, hP, hP, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro X hX
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hX
        rw [hX]
        exact hP_mem
      · rw [Submodule.span_le]
        intro X hX
        have hsub : Submodule.span ℝ ({P} : Set (Matrix (Fin n) (Fin n) ℂ)) ≤
            Submodule.span ℝ ({P, P} : Set (Matrix (Fin n) (Fin n) ℂ)) :=
          Submodule.span_mono (by simp)
        rcases hX with hX | hX
        · rw [hX]; exact hsub hAB.1
        · rw [hX]; exact hsub hAB.2
    · have hQ : ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.IsHermitian ∧
          Submodule.span ℝ ({P, Q} : Set (Matrix (Fin n) (Fin n) ℂ)) =
            Submodule.span ℝ ({A, B} : Set (Matrix (Fin n) (Fin n) ℂ)) := by
        by_cases hA_mem : A ∈ Submodule.span ℝ ({P} : Set (Matrix (Fin n) (Fin n) ℂ))
        · have hB_not : B ∉ Submodule.span ℝ ({P} : Set (Matrix (Fin n) (Fin n) ℂ)) :=
            fun h ↦ hAB ⟨hA_mem, h⟩
          have hα : α ≠ 0 := by
            intro h0
            have hPeq : P = β • B := by rw [hPeq_real, h0, zero_smul, zero_add]
            by_cases hβ : β = 0
            · have hP0 : P = 0 := by rw [hPeq, hβ, zero_smul]
              have hB0 : B = 0 := by
                ext i j
                have hpos0 := hP.dotProduct_mulVec_pos
                  (x := Pi.single i (1 : ℂ))
                  (by
                    intro h1
                    have := congrFun h1 i
                    simp at this)
                change 0 < star (Pi.single i (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single i (1 : ℂ)) at hpos0
                rw [hP0] at hpos0
                simp at hpos0
              exact hB_not (by rw [hB0]; exact Submodule.zero_mem _)
            · apply hB_not
              have hBeq : B = β⁻¹ • P := by rw [hPeq, inv_smul_smul₀ hβ]
              rw [hBeq]
              exact Submodule.smul_mem _ β⁻¹ (Submodule.subset_span (by simp))
          refine ⟨B, hB, le_antisymm ?_ ?_⟩
          · rw [Submodule.span_le]
            rintro X (hX | hX)
            · rw [hX]; exact hP_mem
            · rw [hX]; exact Submodule.subset_span (by simp)
          · rw [Submodule.span_le]
            rintro X (hX | hX)
            · rw [hX]
              have hAeq : A = α⁻¹ • (P - β • B) := by
                rw [hPeq_real, add_sub_cancel_right, inv_smul_smul₀ hα]
              rw [hAeq]
              exact Submodule.smul_mem _ α⁻¹
                (Submodule.sub_mem _
                  (Submodule.subset_span (by simp))
                  (Submodule.smul_mem _ β (Submodule.subset_span (by simp))))
            · rw [hX]; exact Submodule.subset_span (by simp)
        · have hβ : β ≠ 0 := by
            intro h0
            have hPeq : P = α • A := by rw [hPeq_real, h0, zero_smul, add_zero]
            by_cases hα : α = 0
            · have hP0 : P = 0 := by rw [hPeq, hα, zero_smul]
              have hA0 : A = 0 := by
                ext i j
                have hpos0 := hP.dotProduct_mulVec_pos
                  (x := Pi.single i (1 : ℂ))
                  (by
                    intro h1
                    have := congrFun h1 i
                    simp at this)
                change 0 < star (Pi.single i (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single i (1 : ℂ)) at hpos0
                rw [hP0] at hpos0
                simp at hpos0
              exact hA_mem (by rw [hA0]; exact Submodule.zero_mem _)
            · apply hA_mem
              have hAeq : A = α⁻¹ • P := by rw [hPeq, inv_smul_smul₀ hα]
              rw [hAeq]
              exact Submodule.smul_mem _ α⁻¹ (Submodule.subset_span (by simp))
          refine ⟨A, hA, le_antisymm ?_ ?_⟩
          · rw [Submodule.span_le]
            rintro X (hX | hX)
            · rw [hX]; exact hP_mem
            · rw [hX]; exact Submodule.subset_span (by simp)
          · rw [Submodule.span_le]
            rintro X (hX | hX)
            · rw [hX]; exact Submodule.subset_span (by simp)
            · rw [hX]
              have hBeq : B = β⁻¹ • (P - α • A) := by
                rw [hPeq_real, add_sub_cancel_left, inv_smul_smul₀ hβ]
              rw [hBeq]
              exact Submodule.smul_mem _ β⁻¹
                (Submodule.sub_mem _
                  (Submodule.subset_span (by simp))
                  (Submodule.smul_mem _ α (Submodule.subset_span (by simp))))
      rcases hQ with ⟨Q, hQh, hspanQ⟩
      rcases exists_posDef_smul_add_of_posDef_isHermitian hP hQh with ⟨c, hP₂⟩
      refine ⟨P, (c : ℂ) • P + Q, hP, hP₂, ?_⟩
      rw [← hspanQ]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro X (hX | hX)
        · rw [hX]; exact Submodule.subset_span (by simp)
        · rw [hX, ← real_smul_matrix_eq_complex_smul]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro X (hX | hX)
        · rw [hX]; exact Submodule.subset_span (by simp)
        · rw [hX]
          have hQeq : Q = ((c : ℂ) • P + Q) - c • P := by
            rw [real_smul_matrix_eq_complex_smul, add_sub_cancel_left]
          rw [hQeq]
          exact Submodule.sub_mem _
            (Submodule.subset_span (by simp))
            (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
  rcases hpair with ⟨P₁, P₂, hP₁, hP₂, hspan⟩
  rcases exists_hermitian_sqrt_of_posDef hP₂ with ⟨S₂, S₂inv, hS₂, hS₂inv, hS₂sq, hS₂mul, hS₂mul'⟩
  let C : Matrix (Fin n) (Fin n) ℂ := S₂inv * P₁ * S₂inv
  have hC : C.PosDef := by
    have hCeq : C = S₂invᴴ * P₁ * S₂inv := by rw [hS₂inv.eq]
    rw [hCeq]
    refine hP₁.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
    have h := congrArg S₂.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hS₂mul, Matrix.one_mulVec] using h
  let U : Matrix (Fin n) (Fin n) ℂ := hC.1.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hC.1.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := conjTranspose_mul_unitary hC.1.eigenvectorUnitary
  let d := hC.1.eigenvalues
  have hd : ∀ i, 0 < d i := hC.eigenvalues_pos
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  let M : Matrix (Fin n) (Fin n) ℂ := D * Uᴴ * S₂
  let N : Matrix (Fin n) (Fin n) ℂ := Uᴴ * S₂
  have hN_unit : IsUnit N := by
    have hUh_unit : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hUhU, hUUh⟩, rfl⟩
    have hS₂_unit : IsUnit S₂ := ⟨⟨S₂, S₂inv, hS₂mul, hS₂mul'⟩, rfl⟩
    exact hUh_unit.mul hS₂_unit
  have hNHM : IsHermitianPencil M N := by
    rw [isHermitianPencil_iff]
    have heq : Nᴴ * M = S₂ᴴ * (U * D * Uᴴ) * S₂ := by
      simp only [M, N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [heq]
    exact Matrix.isHermitian_conjTranspose_mul_mul S₂
      (Matrix.isHermitian_mul_mul_conjTranspose U hD)
  have hMM : Mᴴ * M = P₁ := by
    calc Mᴴ * M
        = S₂ᴴ * U * (Dᴴ * D) * Uᴴ * S₂ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = S₂ * (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) * S₂ := by
            rw [hS₂.eq, hD.eq, Matrix.diagonal_mul_diagonal]
            have hDsq : Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ)) =
                Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
              congr 1
              ext i
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
            rw [hDsq]
            simp only [Matrix.mul_assoc]
      _ = S₂ * C * S₂ := by rw [← spectral_eq_mul_diagonal_mul_conjTranspose hC.1]
      _ = (S₂ * S₂inv) * P₁ * (S₂inv * S₂) := by simp only [C, Matrix.mul_assoc]
      _ = P₁ := by rw [hS₂mul, hS₂mul', Matrix.one_mul, Matrix.mul_one]
  have hNN : Nᴴ * N = P₂ := by
    calc Nᴴ * N
        = S₂ᴴ * (U * Uᴴ) * S₂ := by
            simp only [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = S₂ * S₂ := by rw [hS₂.eq, hUUh, Matrix.mul_one]
      _ = P₂ := hS₂sq
  have hns_MN : IsNonsingularPencil M N :=
    (isNonsingularPencil_iff M N).mpr ⟨0, 1, by simpa using hN_unit⟩
  refine ⟨M, N, hns_MN, hNHM, ?_⟩
  rw [hMM, hNN, hspan]

/-! ### 5. Spectral distance bound intertwining Rayleigh and optimal quotients -/

/-- If `(M, N)` is a Hermitian pencil with `N` invertible, then `M N⁻¹` is Hermitian. -/
theorem isHermitian_mul_inv_of_isHermitianPencil
    {M N : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsHermitianPencil M N) (hN : IsUnit N) :
    (M * N⁻¹).IsHermitian := by
  have hH' : (Nᴴ * M).IsHermitian := (isHermitianPencil_iff M N).mp hH
  have hMHN : Mᴴ * N = Nᴴ * M := by
    calc Mᴴ * N = (Nᴴ * M)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = Nᴴ * M := hH'.eq
  change (M * N⁻¹)ᴴ = M * N⁻¹
  calc (M * N⁻¹)ᴴ
      = (N⁻¹)ᴴ * Mᴴ := Matrix.conjTranspose_mul M N⁻¹
    _ = (N⁻¹)ᴴ * Mᴴ * (N * N⁻¹) := by rw [mul_inv_of_isUnit hN, Matrix.mul_one]
    _ = (N⁻¹)ᴴ * (Mᴴ * N) * N⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (N⁻¹)ᴴ * (Nᴴ * M) * N⁻¹ := by rw [hMHN]
    _ = ((N⁻¹)ᴴ * Nᴴ) * (M * N⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (N * N⁻¹)ᴴ * (M * N⁻¹) := by rw [← Matrix.conjTranspose_mul]
    _ = M * N⁻¹ := by rw [mul_inv_of_isUnit hN, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Spectral distance bound for a Hermitian pencil `(M, N)` with `N` invertible:
for every `μ ∈ ℂ` and `z ≠ 0`,
`dist(μ, σ(M, N))² ≤ |rq_{M,N}(z) - μ|² + oq_{M,N}(z)² - rq_{M,N}(z)²`. -/
theorem dist_pencilSpectrum_sq_le {M N : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsHermitianPencil M N) (hN : IsUnit N)
    (mu : ℂ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    Metric.infDist mu (pencilSpectrum M N) ^ 2 ≤
      ‖rayleighQuotient M N z - mu‖ ^ 2 + optimalQuotientSq M N z -
        (rayleighQuotient M N z).re ^ 2 := by
  let A : Matrix (Fin n) (Fin n) ℂ := M * N⁻¹
  have hA : A.IsHermitian := isHermitian_mul_inv_of_isHermitianPencil hH hN
  have hNz : matMul N z ≠ 0 := by
    intro h0
    apply hz
    exact matMul_injective_of_isUnit hN (by rw [h0, matMul_zero])
  have hNz_norm : ‖matMul N z‖ ≠ 0 := norm_ne_zero_iff.mpr hNz
  set q : EuclideanSpace ℂ (Fin n) := ((‖matMul N z‖ : ℂ)⁻¹) • matMul N z with hq_def
  have hq_norm : ‖q‖ = 1 := by
    rw [hq_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hNz_norm]
  have hAq : matMul A q = ((‖matMul N z‖ : ℂ)⁻¹) • matMul M z := by
    rw [hq_def, matMul_smul, ← matMul_mul]
    have hAN : A * N = M := by
      simp only [A, Matrix.mul_assoc, inv_mul_of_isUnit hN, Matrix.mul_one]
    rw [hAN]
  have hAq_norm_sq : ‖matMul A q‖ ^ 2 = optimalQuotientSq M N z := by
    rw [hAq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_pow, inv_pow, ← div_eq_inv_mul, optimalQuotientSq_def]
  have hAq_inner : cInner (matMul A q) q = rayleighQuotient M N z := by
    rw [hAq, hq_def, cInner_smul_left, cInner_smul_right, map_inv₀, Complex.conj_ofReal,
      rayleighQuotient_def, Complex.ofReal_pow, div_eq_mul_inv]
    ring
  have hr_im : (rayleighQuotient M N z).im = 0 := by
    rw [← hAq_inner, cInner_eq_star_dotProduct, ofLp_matMul]
    exact hA.im_star_dotProduct_mulVec_self (WithLp.ofLp q)
  have heig_mem : ∀ i : Fin n, (hA.eigenvalues i : ℂ) ∈ pencilSpectrum M N := by
    intro i
    rw [mem_pencilSpectrum_iff]
    let v : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨matMul N⁻¹ v, ?_, ?_⟩
    · intro h0
      apply hv_ne
      exact matMul_injective_of_isUnit (isUnit_inv_of_isUnit hN) (by rw [h0, matMul_zero])
    · rw [← matMul_mul, ← matMul_mul, mul_inv_of_isUnit hN, one_matMul]
      change matMul A v = (hA.eigenvalues i : ℂ) • v
      ext j
      have hv := hA.mulVec_eigenvectorBasis i
      have hvj := congrFun hv j
      simpa [matMul_apply, v, Complex.real_smul] using hvj
  let b := hA.eigenvectorBasis
  have hrepr_A : ∀ i : Fin n, b.repr (matMul A q - mu • q) i =
      ((hA.eigenvalues i : ℂ) - mu) * b.repr q i := by
    intro i
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : b.repr (matMul A q) i = (hA.eigenvalues i : ℂ) * b.repr q i := by
      rw [b.repr_apply_apply, b.repr_apply_apply, ← cInner_def, ← cInner_def,
        cInner_matMul_left, hA.eq]
      have hAb : matMul A (b i) = (hA.eigenvalues i : ℂ) • b i := by
        ext j
        have hv := congrFun (hA.mulVec_eigenvectorBasis i) j
        simpa [matMul_apply, b, Complex.real_smul] using hv
      rw [hAb, cInner_smul_right, Complex.conj_ofReal]
    rw [h1]
    ring
  have hlower : Metric.infDist mu (pencilSpectrum M N) ^ 2 ≤ ‖matMul A q - mu • q‖ ^ 2 := by
    have hparseval_q : ∑ i : Fin n, ‖b.repr q i‖ ^ 2 = 1 := by
      have h := b.repr.norm_map q
      rw [hq_norm] at h
      have hsq : ‖b.repr q‖ ^ 2 = 1 := by rw [h, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at hsq
    have hparseval_Aq : ‖matMul A q - mu • q‖ ^ 2 =
        ∑ i : Fin n, ‖(hA.eigenvalues i : ℂ) - mu‖ ^ 2 * ‖b.repr q i‖ ^ 2 := by
      rw [← b.repr.norm_map (matMul A q - mu • q), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr_A i, norm_mul, mul_pow]
    rw [hparseval_Aq]
    calc Metric.infDist mu (pencilSpectrum M N) ^ 2
        = Metric.infDist mu (pencilSpectrum M N) ^ 2 * ∑ i : Fin n, ‖b.repr q i‖ ^ 2 := by
            rw [hparseval_q, mul_one]
      _ = ∑ i : Fin n, Metric.infDist mu (pencilSpectrum M N) ^ 2 * ‖b.repr q i‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ‖(hA.eigenvalues i : ℂ) - mu‖ ^ 2 * ‖b.repr q i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hd : Metric.infDist mu (pencilSpectrum M N) ≤
                dist mu (hA.eigenvalues i : ℂ) :=
              Metric.infDist_le_dist_of_mem (heig_mem i)
            rw [dist_eq_norm, norm_sub_rev] at hd
            exact pow_le_pow_left₀ Metric.infDist_nonneg hd 2
  have hpyth : ‖matMul A q - mu • q‖ ^ 2 =
      ‖rayleighQuotient M N z - mu‖ ^ 2 + optimalQuotientSq M N z -
        (rayleighQuotient M N z).re ^ 2 := by
    set r := rayleighQuotient M N z
    have h1 : ((‖matMul A q - mu • q‖ ^ 2 : ℝ) : ℂ) =
        ((‖matMul A q‖ ^ 2 : ℝ) : ℂ) - conj mu * r - mu * conj r +
          ((‖mu‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : cInner (matMul A q - mu • q) (matMul A q - mu • q) =
          cInner (matMul A q) (matMul A q) - conj mu * cInner (matMul A q) q -
            mu * cInner q (matMul A q) + mu * conj mu * cInner q q := by
        rw [cInner_sub_left, cInner_sub_right, cInner_sub_right]
        rw [cInner_smul_right mu (matMul A q) q, cInner_smul_left mu q (matMul A q),
          cInner_smul_left mu q (mu • q), cInner_smul_right mu q q]
        ring
      rw [← cInner_self, hsub, cInner_self, cInner_self, hq_norm, one_pow, Complex.ofReal_one,
        mul_one, hAq_inner, ← cInner_conj (matMul A q) q, hAq_inner]
      have hmu : mu * conj mu = ((‖mu‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination hmu
    have h2 : ((‖r - mu‖ ^ 2 : ℝ) : ℂ) =
        ((r.re ^ 2 : ℝ) : ℂ) - conj mu * r - mu * conj r + ((‖mu‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : ((‖r - mu‖ ^ 2 : ℝ) : ℂ) = (r - mu) * conj (r - mu) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrr : r * conj r = ((r.re ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_apply, hr_im]
        push_cast
        ring
      have hmumu : mu * conj mu = ((‖mu‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, map_sub]
      linear_combination hrr + hmumu
    have heq : ((‖matMul A q - mu • q‖ ^ 2 : ℝ) : ℂ) =
        ((‖r - mu‖ ^ 2 + ‖matMul A q‖ ^ 2 - r.re ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_add]
      rw [h1, h2]
      ring
    have hreal := Complex.ofReal_injective heq
    rw [hreal, hAq_norm_sq]
  linarith

/-- Spectral distance bound expressed in terms of `oq_{M,N}(z)²` when `(M z, N z) ≠ 0`. -/
theorem dist_pencilSpectrum_sq_le_oq {M N : Matrix (Fin n) (Fin n) ℂ}
    (hH : IsHermitianPencil M N) (hN : IsUnit N)
    (mu : ℂ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (hMNz : cInner (matMul M z) (matMul N z) ≠ 0) :
    Metric.infDist mu (pencilSpectrum M N) ^ 2 ≤
      ‖rayleighQuotient M N z - mu‖ ^ 2 + (optimalQuotient M N z ^ 2).re -
        (rayleighQuotient M N z).re ^ 2 := by
  rw [optimalQuotient_sq_eq_optimalQuotientSq hH hMNz, Complex.ofReal_re]
  exact dist_pencilSpectrum_sq_le hH hN mu hz

/-! ### 6. Algorithm 1 and Examples 1–3 -/

/-- Shifted folded-spectrum conjugate co-gradient (Algorithm 1, line 5). -/
theorem folded_shift_conjCoGrad (M N : Matrix (Fin n) (Fin n) ℂ) (mu : ℝ)
    {z : EuclideanSpace ℂ (Fin n)} (hNz : matMul N z ≠ 0) :
    conjCoGrad (optimalQuotientSq (M - (mu : ℂ) • N) N) z =
      ((‖matMul N z‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        (matMul ((M - (mu : ℂ) • N)ᴴ * (M - (mu : ℂ) • N)) z -
          (cInner (matMul (M - (mu : ℂ) • N) z) (matMul (M - (mu : ℂ) • N) z) /
            cInner (matMul N z) (matMul N z)) • matMul (Nᴴ * N) z) := by
  rw [conjCoGrad_optimalQuotientSq (M - (mu : ℂ) • N) N hNz,
    cInner_self, cInner_self, ← Complex.ofReal_div, optimalQuotientSq_def]

/-- Monotonicity of subspace minimization in Algorithm 1: enlarging the search subspace `S₁ ≤ S₂`
cannot increase the infimum of the shifted squared optimal quotient. -/
theorem subspace_min_optimalQuotientSq_mono (M N : Matrix (Fin n) (Fin n) ℂ) (mu : ℝ)
    {S₁ S₂ : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (hS : S₁ ≤ S₂)
    (hne : ∃ z ∈ S₁, matMul N z ≠ 0) :
    sInf (optimalQuotientSq (M - (mu : ℂ) • N) N ''
        {z : EuclideanSpace ℂ (Fin n) | z ∈ S₂ ∧ matMul N z ≠ 0}) ≤
      sInf (optimalQuotientSq (M - (mu : ℂ) • N) N ''
        {z : EuclideanSpace ℂ (Fin n) | z ∈ S₁ ∧ matMul N z ≠ 0}) := by
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [optimalQuotientSq_def]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · rcases hne with ⟨z, hzS, hNz⟩
    exact ⟨_, ⟨z, ⟨hzS, hNz⟩, rfl⟩⟩
  · exact Set.image_mono fun z ⟨hzS, hNz⟩ ↦ ⟨hS hzS, hNz⟩

/-- Example 1: when `N = I`, `μ = 0`, and `M` is Hermitian, the conjugate co-gradient lies in
`span_ℂ {z, M² z}` and generates the same two-dimensional Krylov subspace as the Hermitian
Lanczos method for `M²`. -/
theorem example1_lanczos_subspace {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    conjCoGrad (optimalQuotientSq M 1) z ∈
        Submodule.span ℂ ({z, matMul (M * M) z} : Set (EuclideanSpace ℂ (Fin n))) ∧
      Submodule.span ℂ ({z, conjCoGrad (optimalQuotientSq M 1) z} :
          Set (EuclideanSpace ℂ (Fin n))) =
        Submodule.span ℂ ({z, matMul (M * M) z} : Set (EuclideanSpace ℂ (Fin n))) := by
  have h1z : matMul (1 : Matrix (Fin n) (Fin n) ℂ) z ≠ 0 := by simpa using hz
  have hcg := conjCoGrad_optimalQuotientSq M 1 h1z
  simp only [one_matMul, Matrix.conjTranspose_one, Matrix.mul_one, hM.eq] at hcg
  set c : ℂ := ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹
  set r : ℂ := (optimalQuotientSq M 1 z : ℂ)
  have hc : c ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))
  have hw_mem : conjCoGrad (optimalQuotientSq M 1) z ∈
      Submodule.span ℂ ({z, matMul (M * M) z} : Set (EuclideanSpace ℂ (Fin n))) := by
    rw [hcg]
    exact Submodule.smul_mem _ c
      (Submodule.sub_mem _
        (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ r (Submodule.subset_span (by simp))))
  refine ⟨hw_mem, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro v (hv | hv)
    · rw [hv]; exact Submodule.subset_span (by simp)
    · rw [hv]; exact hw_mem
  · rw [Submodule.span_le]
    rintro v (hv | hv)
    · rw [hv]; exact Submodule.subset_span (by simp)
    · rw [hv]
      have hM2 : matMul (M * M) z =
          c⁻¹ • conjCoGrad (optimalQuotientSq M 1) z + r • z := by
        rw [hcg, inv_smul_smul₀ hc, sub_add_cancel]
      rw [hM2]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ r (Submodule.subset_span (by simp)))

/-- Example 2 (FEM saddle-point problem): for Hermitian `M₁₁, M₂₂` with `M₁₁` invertible and
`N₂₂` positive definite, the block preconditioner `P = Zᴴ diag(I, N₂₂⁻¹) Z` is positive definite
and makes the saddle-point pencil `(M, N)` Hermitian in the `P`-inner product. -/
theorem example2_fem_saddle_point_hermitian {m k : ℕ}
    {M₁₁ : Matrix (Fin m) (Fin m) ℂ} {M₁₂ : Matrix (Fin m) (Fin k) ℂ}
    {M₂₂ N₂₂ : Matrix (Fin k) (Fin k) ℂ}
    (hM₁₁ : M₁₁.IsHermitian) (hM₁₁_unit : IsUnit M₁₁)
    (hM₂₂ : M₂₂.IsHermitian) (hN₂₂ : N₂₂.PosDef) :
    let M := Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂
    let N := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 N₂₂
    let Z := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 (-M₁₂ᴴ * M₁₁⁻¹) 1
    let P := Zᴴ * Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 N₂₂⁻¹ * Z
    P.PosDef ∧ (Nᴴ * P * M).IsHermitian ∧
      ∀ x : Fin m ⊕ Fin k → ℂ, (star (N *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x))).im = 0 := by
  intro M N Z P
  have hN₂₂_inv_pos : N₂₂⁻¹.PosDef := by
    rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
    refine ⟨hN₂₂.posSemidef.inv, fun x y hxy ↦ ?_⟩
    have h := congrArg N₂₂.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, mul_inv_of_isUnit hN₂₂.isUnit, Matrix.one_mulVec] using h
  have hD_pos : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 N₂₂⁻¹).PosDef :=
    posDef_fromBlocks_one_right hN₂₂_inv_pos
  have hZ_inj : Function.Injective Z.mulVec := by
    let Zinv := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0
      (M₁₂ᴴ * M₁₁⁻¹) (1 : Matrix (Fin k) (Fin k) ℂ)
    have hZZ : Zinv * Z = 1 := by
      simp only [Zinv, Z, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
        add_neg_cancel, Matrix.fromBlocks_one]
    intro x y hxy
    have h := congrArg Zinv.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hZZ, Matrix.one_mulVec] using h
  have hP_pos : P.PosDef := hD_pos.conjTranspose_mul_mul_same hZ_inj
  have hNPM_eq : Nᴴ * P * M =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 (M₂₂ - M₁₂ᴴ * M₁₁⁻¹ * M₁₂) := by
    have hN₂₂_mul : N₂₂ * N₂₂⁻¹ = 1 := mul_inv_of_isUnit hN₂₂.isUnit
    have hM₁₁_mul : M₁₁⁻¹ * M₁₁ = 1 := inv_mul_of_isUnit hM₁₁_unit
    simp only [M, N, Z, P, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, hN₂₂.1.eq, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      add_zero, zero_add, hN₂₂_mul]
    congr 1
    · simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hN₂₂_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, hM₁₁_mul, Matrix.mul_one, neg_add_cancel]
    · simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hN₂₂_mul, Matrix.one_mul,
        neg_add_eq_sub]
  have hNPM_H : (Nᴴ * P * M).IsHermitian := by
    rw [hNPM_eq]
    refine Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero Matrix.conjTranspose_zero ?_
    exact hM₂₂.sub (Matrix.isHermitian_conjTranspose_mul_mul M₁₂ hM₁₁.inv)
  refine ⟨hP_pos, hNPM_H, fun x ↦ ?_⟩
  have hdot : star (N *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) = star x ⬝ᵥ ((Nᴴ * P * M) *ᵥ x) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [hdot]
  exact hNPM_H.im_star_dotProduct_mulVec_self x

/-- Example 3 (linearization identity): for a quadratic matrix pencil
`p(λ) = λ² A₂ + λ A₁ + A₀`, the companion linearization satisfies `M - λ N = V(λ) A(λ) W(λ)`. -/
theorem example3_quadratic_pencil_linearization (A₀ A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    let p := lam ^ 2 • A₂ + lam • A₁ + A₀
    let M := Matrix.fromBlocks A₀ A₁ (0 : Matrix (Fin n) (Fin n) ℂ) 1
    let N := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-A₂) 1 0
    let V := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (lam • A₂ + A₁) 0 1
    let A := Matrix.fromBlocks p (0 : Matrix (Fin n) (Fin n) ℂ) 0 1
    let W := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 (-lam • 1) 1
    M - lam • N = V * A * W := by
  intro p M N V A W
  simp only [p, M, N, V, A, W, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    smul_zero, neg_zero, add_zero, zero_add, smul_neg, neg_neg, neg_smul,
    Matrix.mul_neg, Matrix.mul_smul]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [add_comm]

/-- Example 3 (Hermitianity criterion): with `P = diag(I, -A₀ᴴ A₂)` positive definite, the
linearized quadratic pencil `(M, N)` is Hermitian in the `P`-inner product (equivalently
`(M z, N z)_P ∈ ℝ` for all `z`) if and only if `A₂ᴴ A₁` is Hermitian. -/
theorem example3_quadratic_pencil_hermitian_iff {A₀ A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hP₂ : (-A₀ᴴ * A₂).PosDef) :
    let M := Matrix.fromBlocks A₀ A₁ (0 : Matrix (Fin n) (Fin n) ℂ) 1
    let N := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-A₂) 1 0
    let P := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-A₀ᴴ * A₂)
    P.PosDef ∧
      ((Nᴴ * P * M).IsHermitian ↔ (A₂ᴴ * A₁).IsHermitian) ∧
      ((∀ z : Fin n ⊕ Fin n → ℂ, (star (N *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z))).im = 0) ↔
        (A₂ᴴ * A₁).IsHermitian) := by
  intro M N P
  have hP_pos : P.PosDef := posDef_fromBlocks_one_right hP₂
  have hNPM_eq : Nᴴ * P * M =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-A₀ᴴ * A₂) (-A₂ᴴ * A₀) (-A₂ᴴ * A₁) := by
    simp only [M, N, P, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      add_zero, zero_add, Matrix.neg_mul]
  have hHerm_iff : (Nᴴ * P * M).IsHermitian ↔ (A₂ᴴ * A₁).IsHermitian := by
    rw [hNPM_eq, Matrix.isHermitian_fromBlocks_iff]
    simp [Matrix.isHermitian_zero, Matrix.isHermitian_neg_iff, Matrix.conjTranspose_mul]
  have hdot_iff : (∀ z : Fin n ⊕ Fin n → ℂ, (star (N *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z))).im = 0) ↔
      (Nᴴ * P * M).IsHermitian := by
    rw [isHermitian_iff_forall_im_dotProduct_zero]
    refine forall_congr' fun z ↦ ?_
    have hdot : star (N *ᵥ z) ⬝ᵥ (P *ᵥ (M *ᵥ z)) = star z ⬝ᵥ ((Nᴴ * P * M) *ᵥ z) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot]
  exact ⟨hP_pos, hHerm_iff, hdot_iff.trans hHerm_iff⟩

end

end Papers.arxiv_2211_06051
