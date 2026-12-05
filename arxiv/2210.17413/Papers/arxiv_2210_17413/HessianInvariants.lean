module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2210_17413.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Hessian Determinants and Eigenvalue Signatures

Formalizes Riesz-represented Hessian operators, determinants, and signatures
$\mathrm{sgn}(\partial^2 \Phi(x))$ on finite-dimensional real inner product spaces, together with
spectral, diagonal-basis, and block-diagonal product formulas used in Sections 4–6 of
M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`).

## Main declarations

- `hessianOp`, `hessianDet`, `hessianSignature`: Riesz Hessian operator, determinant, and
  eigenvalue signature on finite-dimensional real inner product spaces.
- `hessianOp_isSymmetric`, `hessianDet_eq_prod_eigenvalues`, `eigenvalues_ne_zero_of_isInvertible`,
  `hessianDet_ne_zero_of_isInvertible`, `hessianSignature_eq_charpoly_roots`: spectral formulas
  for symmetric Hessians.
- `hessianDet_of_diagonal_basis`, `hessianSignature_of_diagonal_basis`,
  `hessianDet_prod_of_mixed_zero`, `hessianSignature_prod_of_mixed_zero`: diagonal and
  block-diagonal Hessian formulas.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 589–595 and 862–878.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Filter Function Matrix Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

section HessianInvariants

/-- The Riesz-represented Hessian operator of `Φ : E → ℝ` at `x`. -/
noncomputable def hessianOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ : E → ℝ) (x : E) : E →L[ℝ] E :=
  TauCeti.hessianOperator Φ x

lemma hessianOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ : E → ℝ) (x : E) :
    hessianOp Φ x = TauCeti.hessianOperator Φ x := rfl

lemma inner_hessianOp_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ : E → ℝ) (x v w : E) :
    ⟪hessianOp Φ x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ Φ) x v w :=
  TauCeti.inner_hessianOperator_left Φ x v w

lemma hessianOp_congr_sndFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Φ₁ Φ₂ : E → ℝ} {x₁ x₂ : E}
    (h : fderiv ℝ (fderiv ℝ Φ₁) x₁ = fderiv ℝ (fderiv ℝ Φ₂) x₂) :
    hessianOp Φ₁ x₁ = hessianOp Φ₂ x₂ := by
  rw [hessianOp_def, hessianOp_def, TauCeti.hessianOperator_eq_continuousLinearMapOfBilin,
    TauCeti.hessianOperator_eq_continuousLinearMapOfBilin, h]

/-- Determinant of the Hessian operator of `Φ : E → ℝ` at `x`. -/
noncomputable def hessianDet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E → ℝ) (x : E) : ℝ :=
  (hessianOp Φ x).det

lemma hessianDet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E → ℝ) (x : E) :
    hessianDet Φ x = (hessianOp Φ x).det := rfl

lemma hessianDet_congr_sndFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ₁ Φ₂ : E → ℝ} {x₁ x₂ : E}
    (h : fderiv ℝ (fderiv ℝ Φ₁) x₁ = fderiv ℝ (fderiv ℝ Φ₂) x₂) :
    hessianDet Φ₁ x₁ = hessianDet Φ₂ x₂ := by
  rw [hessianDet_def, hessianDet_def, hessianOp_congr_sndFDeriv h]

/-- Signature $\mathrm{sgn}(\partial^2 \Phi(x))$ (number of positive eigenvalues minus number
of negative eigenvalues) of the symmetric Hessian operator of `Φ : E → ℝ` at `x`. -/
noncomputable def hessianSignature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : E → ℝ) (x : E) : ℤ := by
  classical
  exact if h : (hessianOp Φ x).toLinearMap.IsSymmetric then
    let ev := h.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
    ((Finset.univ.filter fun i ↦ 0 < ev i).card : ℤ) -
      ((Finset.univ.filter fun i ↦ ev i < 0).card : ℤ)
  else 0

lemma hessianSignature_eq_zero_of_not_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (h : ¬ (hessianOp Φ x).toLinearMap.IsSymmetric) :
    hessianSignature Φ x = 0 := by
  classical
  dsimp only [hessianSignature]
  split_ifs with h'
  · exact absurd h' h
  · rfl

lemma hessianSignature_eq_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (h : (hessianOp Φ x).toLinearMap.IsSymmetric) :
    hessianSignature Φ x =
      ((Finset.univ.filter fun i ↦
          0 < h.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i).card : ℤ) -
        ((Finset.univ.filter fun i ↦
          h.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i < 0).card : ℤ) := by
  classical
  dsimp only [hessianSignature]
  split_ifs with h'
  · rfl
  · exact absurd h h'

lemma hessianSignature_congr_sndFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ₁ Φ₂ : E → ℝ} {x₁ x₂ : E}
    (h : fderiv ℝ (fderiv ℝ Φ₁) x₁ = fderiv ℝ (fderiv ℝ Φ₂) x₂) :
    hessianSignature Φ₁ x₁ = hessianSignature Φ₂ x₂ := by
  classical
  dsimp only [hessianSignature]
  rw [hessianOp_congr_sndFDeriv h]

lemma hessianOp_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ 2 Φ x) :
    (hessianOp Φ x).toLinearMap.IsSymmetric := by
  intro v w
  calc ⟪(hessianOp Φ x).toLinearMap v, w⟫_ℝ
      = fderiv ℝ (fderiv ℝ Φ) x v w := TauCeti.inner_hessianOperator_left Φ x v w
    _ = fderiv ℝ (fderiv ℝ Φ) x w v := hΦ.isSymmSndFDerivAt (by norm_num) v w
    _ = ⟪(hessianOp Φ x).toLinearMap w, v⟫_ℝ := (TauCeti.inner_hessianOperator_left Φ x w v).symm
    _ = ⟪v, (hessianOp Φ x).toLinearMap w⟫_ℝ := real_inner_comm _ _

lemma hessianDet_eq_prod_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ 2 Φ x) :
    hessianDet Φ x =
      ∏ i : Fin (Module.finrank ℝ E),
        (hessianOp_isSymmetric hΦ).eigenvalues
          (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i := by
  let hT := hessianOp_isSymmetric hΦ
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  change (TauCeti.hessianOperator Φ x).det = _
  rw [b.det_hessianOperator Φ x]
  have hmat : (Matrix.of fun i j : Fin (Module.finrank ℝ E) ↦
      fderiv ℝ (fderiv ℝ Φ) x (b j) (b i)) =
      Matrix.diagonal (hT.eigenvalues rfl) := by
    ext i j
    rw [Matrix.of_apply, ← TauCeti.inner_hessianOperator_left,
      show TauCeti.hessianOperator Φ x (b j) = (hessianOp Φ x).toLinearMap (b j) from rfl,
      hT.apply_eigenvectorBasis rfl j, real_inner_smul_left, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      simp [b, hbi]
    · simp only [hij, ↓reduceIte]
      exact mul_eq_zero_of_right _ (b.orthonormal.2 (Ne.symm hij))
  rw [hmat, Matrix.det_diagonal]

lemma eigenvalues_ne_zero_of_isInvertible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hinv : (fderiv ℝ (fderiv ℝ Φ) x).IsInvertible)
    (i : Fin (Module.finrank ℝ E)) :
    (hessianOp_isSymmetric hΦ).eigenvalues rfl i ≠ 0 := by
  let hT := hessianOp_isSymmetric hΦ
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  intro hev
  obtain ⟨e, he⟩ := hinv
  have h0 : fderiv ℝ (fderiv ℝ Φ) x (b i) = 0 := by
    ext w
    rw [← TauCeti.inner_hessianOperator_left,
      show TauCeti.hessianOperator Φ x (b i) = (hessianOp Φ x).toLinearMap (b i) from rfl,
      hT.apply_eigenvectorBasis rfl i, hev]
    simp
  have hbi0 : b i = 0 := by
    apply e.injective
    rw [map_zero]
    exact congrFun (congrArg DFunLike.coe he) (b i) |>.trans h0
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  rw [hbi0, norm_zero] at hnorm
  norm_num at hnorm

lemma hessianDet_ne_zero_of_isInvertible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hinv : (fderiv ℝ (fderiv ℝ Φ) x).IsInvertible) :
    hessianDet Φ x ≠ 0 := by
  rw [hessianDet_eq_prod_eigenvalues hΦ]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ eigenvalues_ne_zero_of_isInvertible hΦ hinv i

lemma hessianSignature_eq_charpoly_roots {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    hessianSignature Φ x =
      (((hessianOp Φ x).toLinearMap.charpoly.roots.countP (fun r : ℝ ↦ 0 < r)) : ℤ) -
        (((hessianOp Φ x).toLinearMap.charpoly.roots.countP (fun r : ℝ ↦ r < 0)) : ℤ) := by
  classical
  let hT := hessianOp_isSymmetric hΦ
  have hdef : hessianSignature Φ x =
      ((Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i).card : ℤ) -
        ((Finset.univ.filter fun i ↦ hT.eigenvalues rfl i < 0).card : ℤ) := by
    unfold hessianSignature
    split_ifs with h_sym
    · rfl
    · exact absurd hT h_sym
  rw [hdef, hT.charpoly_eq rfl,
    Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.countP_map]
  rfl

lemma hessianDet_of_diagonal_basis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {Φ : E → ℝ} {x : E}
    (c : ι → ℝ)
    (hdiag : ∀ i j : ι, fderiv ℝ (fderiv ℝ Φ) x (b j) (b i) = if i = j then c i else 0) :
    hessianDet Φ x = ∏ i : ι, c i := by
  change (TauCeti.hessianOperator Φ x).det = _
  rw [b.det_hessianOperator Φ x]
  have hmat : (Matrix.of fun i j : ι ↦ fderiv ℝ (fderiv ℝ Φ) x (b j) (b i)) =
      Matrix.diagonal c := by
    ext i j
    rw [Matrix.of_apply, hdiag i j, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]

lemma hessianSignature_of_diagonal_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ 2 Φ x)
    (c : ι → ℝ)
    (hdiag : ∀ i j : ι, fderiv ℝ (fderiv ℝ Φ) x (b j) (b i) = if i = j then c i else 0) :
    hessianSignature Φ x =
      ((Finset.univ.filter fun i : ι ↦ 0 < c i).card : ℤ) -
        ((Finset.univ.filter fun i : ι ↦ c i < 0).card : ℤ) := by
  rw [hessianSignature_eq_charpoly_roots hΦ]
  have hcp : (hessianOp Φ x).toLinearMap.charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (c i)) := by
    rw [← LinearMap.charpoly_toMatrix _ b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (hessianOp Φ x).toLinearMap =
        Matrix.diagonal c := by
      ext i j
      dsimp only [hessianOp]
      rw [b.toMatrix_hessianOperator_apply Φ x i j, hdiag i j, Matrix.diagonal_apply]
    rw [hmat, Matrix.charpoly_diagonal]
  rw [hcp, Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.countP_map]
  rfl

private noncomputable def toLpInl {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] :
    E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E₁ E₂)

private noncomputable def toLpInr {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] :
    E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E₁ E₂)

private lemma hasFDerivAt_toLp_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (x₁ : E₁) (x₂ : E₂) :
    HasFDerivAt (fun u : E₁ ↦ WithLp.toLp 2 (u, x₂)) (toLpInl (E₁ := E₁) (E₂ := E₂)) x₁ := by
  have heq : (fun u : E₁ ↦ WithLp.toLp 2 (u, x₂)) =
      fun u : E₁ ↦ toLpInl (E₁ := E₁) (E₂ := E₂) u + WithLp.toLp 2 ((0 : E₁), x₂) := by
    ext u
    apply WithLp.ofLp_injective
    ext <;> simp [toLpInl]
  rw [heq]
  exact (toLpInl (E₁ := E₁) (E₂ := E₂)).hasFDerivAt.add_const _

private lemma hasFDerivAt_toLp_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (x₁ : E₁) (x₂ : E₂) :
    HasFDerivAt (fun v : E₂ ↦ WithLp.toLp 2 (x₁, v)) (toLpInr (E₁ := E₁) (E₂ := E₂)) x₂ := by
  have heq : (fun v : E₂ ↦ WithLp.toLp 2 (x₁, v)) =
      fun v : E₂ ↦ WithLp.toLp 2 (x₁, (0 : E₂)) + toLpInr (E₁ := E₁) (E₂ := E₂) v := by
    ext v
    apply WithLp.ofLp_injective
    ext <;> simp [toLpInr]
  rw [heq]
  exact ((toLpInr (E₁ := E₁) (E₂ := E₂)).hasFDerivAt).const_add _

private lemma contDiffAt_slice_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂))) :
    ContDiffAt ℝ 2 (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁ := by
  have heq : (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂))) =
      Φ ∘ (fun u : E₁ ↦ toLpInl (E₁ := E₁) (E₂ := E₂) u + WithLp.toLp 2 ((0 : E₁), x₂)) := by
    ext u; congr 1; apply WithLp.ofLp_injective; ext <;> simp [toLpInl]
  have hpt : toLpInl (E₁ := E₁) (E₂ := E₂) x₁ + WithLp.toLp 2 ((0 : E₁), x₂) =
      WithLp.toLp 2 (x₁, x₂) := by
    apply WithLp.ofLp_injective; ext <;> simp [toLpInl]
  rw [heq]
  exact (hpt ▸ hΦ).comp x₁
    ((toLpInl (E₁ := E₁) (E₂ := E₂)).contDiff.contDiffAt.add contDiffAt_const)

private lemma contDiffAt_slice_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂))) :
    ContDiffAt ℝ 2 (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂ := by
  have heq : (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v))) =
      Φ ∘ (fun v : E₂ ↦ WithLp.toLp 2 (x₁, (0 : E₂)) + toLpInr (E₁ := E₁) (E₂ := E₂) v) := by
    ext v; congr 1; apply WithLp.ofLp_injective; ext <;> simp [toLpInr]
  have hpt : WithLp.toLp 2 (x₁, (0 : E₂)) + toLpInr (E₁ := E₁) (E₂ := E₂) x₂ =
      WithLp.toLp 2 (x₁, x₂) := by
    apply WithLp.ofLp_injective; ext <;> simp [toLpInr]
  rw [heq]
  exact (hpt ▸ hΦ).comp x₂
    (contDiffAt_const.add (toLpInr (E₁ := E₁) (E₂ := E₂)).contDiff.contDiffAt)

private lemma fderiv2_slice_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂))) (u₁ u₂ : E₁) :
    fderiv ℝ (fderiv ℝ (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂)))) x₁ u₁ u₂ =
      fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (u₁, 0)) (WithLp.toLp 2 (u₂, 0)) := by
  have hdiff : ∀ᶠ u in 𝓝 x₁, DifferentiableAt ℝ Φ (WithLp.toLp 2 (u, x₂)) :=
    (hasFDerivAt_toLp_fst x₁ x₂).continuousAt.eventually
      ((hΦ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide))
  have hcomp : fderiv ℝ (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂))) =ᶠ[𝓝 x₁]
      fun u : E₁ ↦ (fderiv ℝ Φ (WithLp.toLp 2 (u, x₂))).comp
        (toLpInl (E₁ := E₁) (E₂ := E₂)) := by
    filter_upwards [hdiff] with u hu
    exact (hu.hasFDerivAt.comp u (hasFDerivAt_toLp_fst u x₂)).fderiv
  rw [hcomp.fderiv_eq]
  have hd1 : HasFDerivAt (fun u : E₁ ↦ fderiv ℝ Φ (WithLp.toLp 2 (u, x₂)))
      ((fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))).comp
        (toLpInl (E₁ := E₁) (E₂ := E₂))) x₁ :=
    ((hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x₁
      (hasFDerivAt_toLp_fst x₁ x₂)
  let postL : (WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E₁ (WithLp 2 (E₁ × E₂)) ℝ).flip
      (toLpInl (E₁ := E₁) (E₂ := E₂))
  have hcomp2 := postL.hasFDerivAt.comp x₁ hd1
  change ((fderiv ℝ (⇑postL ∘ fun u : E₁ ↦ fderiv ℝ Φ (WithLp.toLp 2 (u, x₂))) x₁) u₁) u₂ = _
  rw [hcomp2.fderiv]
  simp [postL, toLpInl]

private lemma fderiv2_slice_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂))) (v₁ v₂ : E₂) :
    fderiv ℝ (fderiv ℝ (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v)))) x₂ v₁ v₂ =
      fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (0, v₁)) (WithLp.toLp 2 (0, v₂)) := by
  have hdiff : ∀ᶠ v in 𝓝 x₂, DifferentiableAt ℝ Φ (WithLp.toLp 2 (x₁, v)) :=
    (hasFDerivAt_toLp_snd x₁ x₂).continuousAt.eventually
      ((hΦ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide))
  have hcomp : fderiv ℝ (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v))) =ᶠ[𝓝 x₂]
      fun v : E₂ ↦ (fderiv ℝ Φ (WithLp.toLp 2 (x₁, v))).comp
        (toLpInr (E₁ := E₁) (E₂ := E₂)) := by
    filter_upwards [hdiff] with v hv
    exact (hv.hasFDerivAt.comp v (hasFDerivAt_toLp_snd x₁ v)).fderiv
  rw [hcomp.fderiv_eq]
  have hd1 : HasFDerivAt (fun v : E₂ ↦ fderiv ℝ Φ (WithLp.toLp 2 (x₁, v)))
      ((fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))).comp
        (toLpInr (E₁ := E₁) (E₂ := E₂))) x₂ :=
    ((hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x₂
      (hasFDerivAt_toLp_snd x₁ x₂)
  let postL : (WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) →L[ℝ] (E₂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E₂ (WithLp 2 (E₁ × E₂)) ℝ).flip
      (toLpInr (E₁ := E₁) (E₂ := E₂))
  have hcomp2 := postL.hasFDerivAt.comp x₂ hd1
  change ((fderiv ℝ (⇑postL ∘ fun v : E₂ ↦ fderiv ℝ Φ (WithLp.toLp 2 (x₁, v))) x₂) v₁) v₂ = _
  rw [hcomp2.fderiv]
  simp [postL, toLpInr]

lemma hessianDet_prod_of_mixed_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂)))
    (hmix : ∀ (u : E₁) (v : E₂),
      fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (u, (0 : E₂))) (WithLp.toLp 2 ((0 : E₁), v)) = 0) :
    hessianDet Φ (WithLp.toLp 2 (x₁, x₂)) =
      hessianDet (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁ *
        hessianDet (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂ := by
  let b₁ := stdOrthonormalBasis ℝ E₁
  let b₂ := stdOrthonormalBasis ℝ E₂
  let b := b₁.prod b₂
  change (TauCeti.hessianOperator Φ (WithLp.toLp 2 (x₁, x₂))).det =
    (TauCeti.hessianOperator (fun u ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁).det *
      (TauCeti.hessianOperator (fun v ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂).det
  rw [b.det_hessianOperator Φ (WithLp.toLp 2 (x₁, x₂)),
    b₁.det_hessianOperator (fun u ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁,
    b₂.det_hessianOperator (fun v ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂]
  have hblock : (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂)) (b j) (b i)) =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (fun u ↦ Φ (WithLp.toLp 2 (u, x₂)))) x₁ (b₁ j) (b₁ i))
        0 0
        (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (fun v ↦ Φ (WithLp.toLp 2 (x₁, v)))) x₂ (b₂ j) (b₂ i)) := by
    ext (i | i) (j | j)
    · simp [b, fderiv2_slice_fst hΦ]
    · simp only [Matrix.of_apply, b, OrthonormalBasis.prod_apply, Sum.elim_inr, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hΦ.isSymmSndFDerivAt (by norm_num)]
      exact hmix (b₁ i) (b₂ j)
    · simp only [Matrix.of_apply, b, OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hmix (b₁ j) (b₂ i)
    · simp [b, fderiv2_slice_snd hΦ]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂]

lemma hessianSignature_prod_of_mixed_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {Φ : WithLp 2 (E₁ × E₂) → ℝ} {x₁ : E₁} {x₂ : E₂}
    (hΦ : ContDiffAt ℝ 2 Φ (WithLp.toLp 2 (x₁, x₂)))
    (hmix : ∀ (u : E₁) (v : E₂),
      fderiv ℝ (fderiv ℝ Φ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (u, (0 : E₂))) (WithLp.toLp 2 ((0 : E₁), v)) = 0) :
    hessianSignature Φ (WithLp.toLp 2 (x₁, x₂)) =
      hessianSignature (fun u : E₁ ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁ +
        hessianSignature (fun v : E₂ ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂ := by
  let b₁ := stdOrthonormalBasis ℝ E₁
  let b₂ := stdOrthonormalBasis ℝ E₂
  let b := b₁.prod b₂
  rw [hessianSignature_eq_charpoly_roots hΦ,
    hessianSignature_eq_charpoly_roots (contDiffAt_slice_fst hΦ),
    hessianSignature_eq_charpoly_roots (contDiffAt_slice_snd hΦ)]
  have hcp : (hessianOp Φ (WithLp.toLp 2 (x₁, x₂))).toLinearMap.charpoly =
      (hessianOp (fun u ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁).toLinearMap.charpoly *
        (hessianOp (fun v ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂).toLinearMap.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ b.toBasis,
      ← LinearMap.charpoly_toMatrix _ b₁.toBasis,
      ← LinearMap.charpoly_toMatrix _ b₂.toBasis]
    have hblock : LinearMap.toMatrix b.toBasis b.toBasis
        (hessianOp Φ (WithLp.toLp 2 (x₁, x₂))).toLinearMap =
        Matrix.fromBlocks
          (LinearMap.toMatrix b₁.toBasis b₁.toBasis
            (hessianOp (fun u ↦ Φ (WithLp.toLp 2 (u, x₂))) x₁).toLinearMap)
          0 0
          (LinearMap.toMatrix b₂.toBasis b₂.toBasis
            (hessianOp (fun v ↦ Φ (WithLp.toLp 2 (x₁, v))) x₂).toLinearMap) := by
      ext (i | i) (j | j)
      · dsimp only [hessianOp]
        simp only [Matrix.fromBlocks_apply₁₁]
        rw [b.toMatrix_hessianOperator_apply Φ (WithLp.toLp 2 (x₁, x₂)),
          b₁.toMatrix_hessianOperator_apply]
        simp [b, fderiv2_slice_fst hΦ]
      · dsimp only [hessianOp]
        rw [b.toMatrix_hessianOperator_apply Φ (WithLp.toLp 2 (x₁, x₂))]
        simp only [b, OrthonormalBasis.prod_apply, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [hΦ.isSymmSndFDerivAt (by norm_num)]
        exact hmix (b₁ i) (b₂ j)
      · dsimp only [hessianOp]
        rw [b.toMatrix_hessianOperator_apply Φ (WithLp.toLp 2 (x₁, x₂))]
        simp only [b, OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hmix (b₁ j) (b₂ i)
      · dsimp only [hessianOp]
        simp only [Matrix.fromBlocks_apply₂₂]
        rw [b.toMatrix_hessianOperator_apply Φ (WithLp.toLp 2 (x₁, x₂)),
          b₂.toMatrix_hessianOperator_apply]
        simp [b, fderiv2_slice_snd hΦ]
    rw [hblock, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hcp, Polynomial.roots_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero),
    Multiset.countP_add, Multiset.countP_add]
  push_cast
  ring

end HessianInvariants

end Papers.arxiv_2210_17413
