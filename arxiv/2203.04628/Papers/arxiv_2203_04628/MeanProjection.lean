module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04628.CramerMinor
public import Papers.arxiv_2203_04628.DeterminantalConfig

import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-! # Continuous Mean Projection Theorem (First Moment and Minor Identities)

Formalization of the first moment of the continuous mean projection theorem and the supporting
minor expectation and combinatorial resummation identities:

1. **Orthonormal basis expansion (`\eqref{eq:ph-basis}`)**: linear independence and dimension
   count for an $L^2(S, \lambda)$-orthonormal system $(\varphi_0, \dots, \varphi_{n-1})$ of
   continuous functions, evaluation matrices $M$, $F$, $A = M^{-1} F$, $G$, and exterior
   expansions of $\mathsf{P}_X f_0 \wedge \dots \wedge \mathsf{P}_X f_{m-1}$ and
   $\mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1}$ (including vanishing for
   $m > n$).
2. **Minor expectation and second-moment identities (`\eqref{eq:expectation}`)**: Cramer-minor
   integration against the determinantal density giving $\mathbb{E}[\det A^I] = \det G^I$ and
   the Schur-complement inner-product formula for $\mathbb{E}[|\det A^I|^2]$.
3. **First moment and orthogonal-component resummation (,
   `\eqref{eq:first-moment}`, `\eqref{eq:varproof2}`)**:
   $\mathbb{E}[\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}] =
   \mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1}$ and the combinatorial identity
   summing second-moment inner products over $m$-subsets into orthogonal components
   $\mathsf{\Pi}_k(f_0 \wedge \dots \wedge f_{m-1})$.

## Main declarations

- `linearIndependent_of_orthonormal_integral`, `finrank_span_orthonormal_eq`,
  `basisEvalMat`, `funcEvalMat`, `coeffMat`, `gramMat`, `basisEvalMat_mul_coeffMat`,
  `obliqueProjCont_eq_sum_coeffMat`, `slaterWedge_obliqueProj_eq_sum`,
  `slaterWedge_projH_eq_sum`, `slaterWedge_obliqueProj_eq_zero_of_gt`,
  `slaterWedge_projH_eq_zero_of_gt`.
- `integral_det_coeffMat_mul_normSq`, `integral_normSq_det_coeffMat_mul_normSq`.
- `slaterL2NormSq`, `piKL2NormSq`, `mean_exterior_projection`,
  `sum_emb_inner_slaterWedge_eq_sum_piK`.

## Source correspondence

- `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628`),
  Section 2, , `\eqref{eq:first-moment}`,
  `\eqref{eq:ph-basis}`, `\eqref{eq:expectation}`, `\eqref{eq:varproof2}` (lines 175–294).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2203_04628

/-! ### Section 1: Orthonormal Basis Expansion & Evaluation Matrices (`\eqref{eq:ph-basis}`) -/

private lemma memLp_conj_fn {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f : S → ℂ} (hf : MemLp f 2 lam) :
    MemLp (fun s : S ↦ starRingEnd ℂ (f s)) 2 lam := by
  have haesm : AEStronglyMeasurable (fun s : S ↦ starRingEnd ℂ (f s)) lam :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_conj_mul_fn {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f g : S → ℂ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    Integrable (fun s : S ↦ starRingEnd ℂ (f s) * g s) lam :=
  (memLp_conj_fn hf).integrable_mul hg

/-- An $L^2(S, \lambda)$-orthonormal family `φ : Fin n → C(S, ℂ)` is linearly independent over
`ℂ` (paper Section 2, line 221). -/
theorem linearIndependent_of_orthonormal_integral {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0) :
    LinearIndependent ℂ φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hint (j : Fin n) : Integrable (fun s : S ↦ starRingEnd ℂ (φ a s) * φ j s) lam :=
    integrable_conj_mul_fn (hφ_mem a) (hφ_mem j)
  have hzero : ∫ s : S, starRingEnd ℂ (φ a s) * (∑ j : Fin n, c j • φ j) s ∂lam = 0 := by
    rw [hc]
    simp
  have hsum : (fun s : S ↦ starRingEnd ℂ (φ a s) * (∑ j : Fin n, c j • φ j) s) =
      fun s : S ↦ ∑ j : Fin n, c j * (starRingEnd ℂ (φ a s) * φ j s) := by
    ext s
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, integral_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul _] at hzero
  simp only [integral_const_mul, hφ_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hzero
  exact hzero

/-- The span of an $L^2(S, \lambda)$-orthonormal family `φ : Fin n → C(S, ℂ)` has complex
dimension `n`. -/
theorem finrank_span_orthonormal_eq {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range φ)) = n := by
  rw [finrank_span_eq_card (linearIndependent_of_orthonormal_integral hφ_mem hφ_orth),
    Fintype.card_fin]

/-- The $n \times n$ basis evaluation matrix $M_{ij} = \varphi_j(x_i)$ (paper line 224). -/
def basisEvalMat {S : Type*} [TopologicalSpace S] {n : ℕ}
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ φ j (x i)

/-- Unfolding of `basisEvalMat`. -/
theorem basisEvalMat_def {S : Type*} [TopologicalSpace S] {n : ℕ}
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) :
    basisEvalMat φ x = Matrix.of fun i j : Fin n ↦ φ j (x i) :=
  rfl

/-- Entrywise evaluation of `basisEvalMat`. -/
@[simp]
theorem basisEvalMat_apply {S : Type*} [TopologicalSpace S] {n : ℕ}
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) (i j : Fin n) :
    basisEvalMat φ x i j = φ j (x i) :=
  rfl

/-- The $n \times m$ function evaluation matrix $F_{ij} = f_j(x_i)$ (paper line 225). -/
def funcEvalMat {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (f : Fin m → C(S, ℂ)) (x : Fin n → S) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun (i : Fin n) (j : Fin m) ↦ f j (x i)

/-- Unfolding of `funcEvalMat`. -/
theorem funcEvalMat_def {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (f : Fin m → C(S, ℂ)) (x : Fin n → S) :
    funcEvalMat f x = Matrix.of fun (i : Fin n) (j : Fin m) ↦ f j (x i) :=
  rfl

/-- Entrywise evaluation of `funcEvalMat`. -/
@[simp]
theorem funcEvalMat_apply {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (f : Fin m → C(S, ℂ)) (x : Fin n → S) (i : Fin n) (j : Fin m) :
    funcEvalMat f x i j = f j (x i) :=
  rfl

/-- The $n \times m$ interpolation coefficient matrix $A = M^{-1} F$ solving $MA = F$
(paper line 226). -/
noncomputable def coeffMat {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (x : Fin n → S) :
    Matrix (Fin n) (Fin m) ℂ :=
  (basisEvalMat φ x)⁻¹ * funcEvalMat f x

/-- Unfolding of `coeffMat`. -/
theorem coeffMat_def {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (x : Fin n → S) :
    coeffMat φ f x = (basisEvalMat φ x)⁻¹ * funcEvalMat f x :=
  rfl

/-- The $n \times m$ Gram inner-product matrix $G_{aj} = \langle \varphi_a, f_j \rangle$
(paper line 227). -/
noncomputable def gramMat {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n m : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) :
    Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun (a : Fin n) (j : Fin m) ↦ ∫ s : S, starRingEnd ℂ (φ a s) * f j s ∂lam

/-- Unfolding of `gramMat`. -/
theorem gramMat_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n m : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) :
    gramMat lam φ f =
      Matrix.of fun (a : Fin n) (j : Fin m) ↦ ∫ s : S, starRingEnd ℂ (φ a s) * f j s ∂lam :=
  rfl

/-- Entrywise evaluation of `gramMat`. -/
@[simp]
theorem gramMat_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n m : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ))
    (a : Fin n) (j : Fin m) :
    gramMat lam φ f a j = ∫ s : S, starRingEnd ℂ (φ a s) * f j s ∂lam :=
  rfl

/-- When $\det M \neq 0$, `coeffMat φ f x` satisfies the linear system $M A = F$
(paper line 226). -/
theorem basisEvalMat_mul_coeffMat {S : Type*} [TopologicalSpace S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (x : Fin n → S)
    (hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0) :
    basisEvalMat φ x * coeffMat φ f x = funcEvalMat f x := by
  have hMdet : (basisEvalMat φ x).det ≠ 0 := by
    simpa [slaterWedge_apply, basisEvalMat_def] using hdet
  rw [coeffMat_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mul]

private lemma injective_of_slaterWedge_ne_zero {S : Type*} {n : ℕ}
    {g : Fin n → S → ℂ} {x : Fin n → S} (hdet : slaterWedge g x ≠ 0) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  exact hdet (slaterWedge_eq_zero_of_eq g x hne hij)

/-- Basis expansion of the oblique projection $\mathsf{P}_X f_i = \sum_{k=0}^{n-1} A_{ki}\varphi_k$
whenever $\det(\varphi_j(x_i)) \neq 0$ (paper line 232). -/
theorem obliqueProjCont_eq_sum_coeffMat {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (f : Fin m → C(S, ℂ)) (x : Fin n → S) (hx : Function.Injective x)
    (hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0) (i : Fin m) :
    obliqueProjCont (Submodule.span ℂ (Set.range φ)) (tupleToConfig x hx).1 (f i) =
      ∑ k : Fin n, coeffMat φ f x k i • φ k := by
  let H := Submodule.span ℂ (Set.range φ)
  have hfin : FiniteDimensional ℂ H := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hdim : Module.finrank ℂ H = n := finrank_span_orthonormal_eq hφ_mem hφ_orth
  have hcompl : IsCompl H (vanishingSubmodule S (tupleToConfig x hx).1) := by
    rw [isCompl_vanishingSubmodule_iff H hdim φ rfl (tupleToConfig x hx).1 (tupleToConfig x hx).2]
    intro y hy
    obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq hx hy
    rw [← hσ, slaterWedge_comp_perm] at hdet
    exact right_ne_zero_of_mul hdet
  refine obliqueProjCont_eq_of_isCompl hcompl (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) rfl (f i) ?_
  ext r
  have hmul := congrFun (congrFun (basisEvalMat_mul_coeffMat φ f x hdet) r) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, basisEvalMat_apply, funcEvalMat_apply]
    using hmul

private lemma slaterWedge_linearComb {S : Type*} {n m : ℕ}
    (C : Matrix (Fin n) (Fin m) ℂ) (u : Fin n → S → ℂ) (y : Fin m → S) :
    slaterWedge (fun i : Fin m ↦ fun s : S ↦ ∑ k : Fin n, C k i * u k s) y =
      ∑ I : Fin m ↪o Fin n,
        (rowSubmatrix C I.toEmbedding).det * slaterWedge (fun l : Fin m ↦ u (I l)) y := by
  let U : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun (r : Fin m) (k : Fin n) ↦ u k (y r)
  have hmat : (Matrix.of fun (r : Fin m) (i : Fin m) ↦ ∑ k : Fin n, C k i * u k (y r)) =
      Matrix.of U.row * (Matrix.of Cᵀ.row)ᵀ := by
    ext r i
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.row_apply, Matrix.transpose_apply, U]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [slaterWedge_apply, hmat, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_bij
    (fun (s : Set.powersetCard (Fin n) m) _ ↦ s.1.orderEmbOfFin (Set.powersetCard.card_eq s))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ _ s₂ _ h ↦ by
      apply Subtype.ext
      have h1 : Finset.univ.image (s₁.1.orderEmbOfFin (Set.powersetCard.card_eq s₁)) =
          Finset.univ.image (s₂.1.orderEmbOfFin (Set.powersetCard.card_eq s₂)) := by
        rw [h]
      simpa [Finset.range_orderEmbOfFin] using h1)
    (fun I _ ↦ ⟨Set.powersetCard.ofCard (by
      rw [Finset.card_image_of_injective _ I.injective, Finset.card_fin]), Finset.mem_univ _, by
      apply OrderEmbedding.eq_of_range_eq
      ext k
      simp [Finset.range_orderEmbOfFin]⟩)
    (fun s _ ↦ ?_)
  let I : Fin m ↪o Fin n := s.1.orderEmbOfFin (Set.powersetCard.card_eq s)
  have h1 : TauCeti.plucker U.row s = slaterWedge (fun l : Fin m ↦ u (I l)) y := by
    rw [TauCeti.plucker_apply, slaterWedge_apply]
    rfl
  have h2 : TauCeti.plucker Cᵀ.row s = (rowSubmatrix C I.toEmbedding).det := by
    rw [TauCeti.plucker_apply, ← Matrix.det_transpose]
    rfl
  rw [h1, h2, mul_comm]

/-- Exterior basis expansion of the oblique projection wedge product
$\mathsf{P}_X f_0 \wedge \dots \wedge \mathsf{P}_X f_{m-1} = \sum_{|I|=m} \det(A^I)\,\varphi_I$
(paper `\eqref{eq:ph-basis}`, line 235). -/
theorem slaterWedge_obliqueProj_eq_sum {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (f : Fin m → C(S, ℂ)) (x : Fin n → S) (hx : Function.Injective x)
    (hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0) (y : Fin m → S) :
    slaterWedge (fun i ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) (tupleToConfig x hx).1 (f i) : S → ℂ)) y =
      ∑ I : Fin m ↪o Fin n,
        (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
          slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y := by
  have hfun : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) (tupleToConfig x hx).1 (f i) : S → ℂ)) =
      fun i : Fin m ↦ fun s : S ↦ ∑ k : Fin n, coeffMat φ f x k i * (φ k : S → ℂ) s := by
    ext i s
    rw [obliqueProjCont_eq_sum_coeffMat hφ_mem hφ_orth f x hx hdet i]
    simp [smul_eq_mul]
  rw [hfun]
  exact slaterWedge_linearComb (coeffMat φ f x) (fun k ↦ (φ k : S → ℂ)) y

/-- Exterior basis expansion of the orthogonal projection wedge product
$\mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1} = \sum_{|I|=m} \det(G^I)\,\varphi_I$
(paper `\eqref{eq:ph-basis}`, line 235). -/
theorem slaterWedge_projH_eq_sum {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (lam : Measure S) {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (y : Fin m → S) :
    slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) y =
      ∑ I : Fin m ↪o Fin n,
        (rowSubmatrix (gramMat lam φ f) I.toEmbedding).det *
          slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y := by
  have hfun : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) =
      fun i : Fin m ↦ fun s : S ↦ ∑ k : Fin n, gramMat lam φ f k i * (φ k : S → ℂ) s := by
    ext i s
    simp [projHOfOrthonormal_def, gramMat_apply]
  rw [hfun]
  exact slaterWedge_linearComb (gramMat lam φ f) (fun k ↦ (φ k : S → ℂ)) y

/-- Vanishing of $\mathsf{P}_X f_0 \wedge \dots \wedge \mathsf{P}_X f_{m-1}$ when $m > n$. -/
theorem slaterWedge_obliqueProj_eq_zero_of_gt {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (hmn : n < m) (φ : Fin n → C(S, ℂ)) (X : Finset S) (f : Fin m → C(S, ℂ)) :
    slaterWedge (fun i ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X (f i) : S → ℂ)) = 0 := by
  classical
  let s : Set (S → ℂ) := Set.range fun j : Fin n ↦ (φ j : S → ℂ)
  let H' : Submodule ℂ (S → ℂ) := Submodule.span ℂ s
  have hfin : FiniteDimensional ℂ H' := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hdim : Module.finrank ℂ H' < m :=
    lt_of_le_of_lt ((finrank_span_le_card s).trans
      (by simpa [s] using Finset.card_image_le.trans (by simp))) hmn
  refine slaterWedge_eq_zero_of_span_finrank_lt _ H' hdim fun i ↦ ?_
  have hmem := obliqueProjCont_mem_H (Submodule.span ℂ (Set.range φ)) X (f i)
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, ?_⟩
  ext r
  have hcs := congrFun (congrArg DFunLike.coe hc) r
  simpa using hcs

/-- Vanishing of $\mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1}$ when $m > n$. -/
theorem slaterWedge_projH_eq_zero_of_gt {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (lam : Measure S) {n m : ℕ} (hmn : n < m) (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) :
    slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) = 0 := by
  classical
  let s : Set (S → ℂ) := Set.range fun j : Fin n ↦ (φ j : S → ℂ)
  let H' : Submodule ℂ (S → ℂ) := Submodule.span ℂ s
  have hfin : FiniteDimensional ℂ H' := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hdim : Module.finrank ℂ H' < m :=
    lt_of_le_of_lt ((finrank_span_le_card s).trans
      (by simpa [s] using Finset.card_image_le.trans (by simp))) hmn
  refine slaterWedge_eq_zero_of_span_finrank_lt _ H' hdim fun i ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j : Fin n ↦ ∫ r : S, starRingEnd ℂ (φ j r) * f i r ∂lam, ?_⟩
  ext r
  simp [projHOfOrthonormal_def]

/-! ### Section 2: Minor Expectation and Second-Moment Identities (`\eqref{eq:expectation}`) -/

private lemma det_replaceCols_basis_func_eq_slaterWedge {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) (x : Fin n → S) :
    (replaceCols (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x)).det =
      slaterWedge (fun b : Fin n ↦
        (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x := by
  rw [slaterWedge_apply]
  congr 1
  ext a b
  by_cases hb : b ∈ Set.range I.toEmbedding
  · rcases hb with ⟨k, rfl⟩
    have h1 := replaceCols_apply_range (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x) a k
    have h2 := replaceVectorFamily_apply_range (E := C(S, ℂ)) φ I.toEmbedding f k
    simp only [Matrix.of_apply, h1, h2, funcEvalMat_apply]
  · have h1 :=
      replaceCols_apply_not_mem_range (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x) a b hb
    have h2 := replaceVectorFamily_apply_not_mem_range (E := C(S, ℂ)) φ I.toEmbedding f b hb
    simp only [Matrix.of_apply, h1, h2, basisEvalMat_apply]

private lemma replaceVectorFamily_memLp {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (I : Fin m ↪o Fin n) {f : Fin m → C(S, ℂ)}
    (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) (b : Fin n) :
    MemLp (fun s : S ↦
      (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b s : ℂ)) 2 lam := by
  by_cases hb : b ∈ Set.range I.toEmbedding
  · rcases hb with ⟨k, rfl⟩
    rw [replaceVectorFamily_apply_range]
    exact hf k
  · rw [replaceVectorFamily_apply_not_mem_range _ _ _ _ hb]
    exact hφ_mem b

/-- Minor expectation identity $\mathbb{E}[\det A^I] = \det G^I$
(paper `\eqref{eq:expectation}`, lines 239–252). -/
theorem integral_det_coeffMat_mul_normSq {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    {f : Fin m → C(S, ℂ)} (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam)
    (I : Fin m ↪o Fin n) :
    ((n.factorial : ℂ))⁻¹ *
        ∫ x : Fin n → S,
          (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
            (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam) =
      (rowSubmatrix (gramMat lam φ f) I.toEmbedding).det := by
  let ψI : Fin n → C(S, ℂ) := replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f
  have hpointwise : (fun x : Fin n → S ↦
      (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
        (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) =
      fun x : Fin n → S ↦
        starRingEnd ℂ (slaterWedge (fun a ↦ (φ a : S → ℂ)) x) *
          slaterWedge (fun b ↦ (ψI b : S → ℂ)) x := by
    ext x
    have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
    have hcm : (Complex.normSq (basisEvalMat φ x).det : ℂ) =
        (basisEvalMat φ x).det * starRingEnd ℂ (basisEvalMat φ x).det := by
      rw [Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    by_cases hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0
    · simp [hdet]
    · have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
      have hcramer := cramer_minor_det_mul_normSq (basisEvalMat φ x) hMdet I.toEmbedding
        (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
      simp only [Complex.star_def] at hcramer
      rw [← hMdet_eq, hcm, hcramer, ← det_replaceCols_basis_func_eq_slaterWedge φ f I x]
      change (replaceCols (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x)).det *
          starRingEnd ℂ (basisEvalMat φ x).det = _
      ring
  rw [hpointwise, andreief_heine_integral (fun j ↦ hφ_mem j)
    (replaceVectorFamily_memLp hφ_mem I hf)]
  have hmat : (Matrix.of fun a b : Fin n ↦
      ∫ s : S, starRingEnd ℂ (φ a s) * ψI b s ∂lam) =
      Matrix.of fun a b : Fin n ↦
        if h : b ∈ Set.range I.toEmbedding then gramMat lam φ f a (Classical.choose h)
        else if a = b then (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.of_apply, ψI]
    by_cases hb : b ∈ Set.range I.toEmbedding
    · rcases hb with ⟨k, rfl⟩
      have hk : I.toEmbedding k ∈ Set.range I.toEmbedding := ⟨k, rfl⟩
      simp only [hk, ↓reduceDIte, replaceVectorFamily_apply_range, gramMat_apply]
      exact congrArg (gramMat lam φ f a) (I.injective (Classical.choose_spec hk)).symm
    · simp only [hb, ↓reduceDIte]
      rw [replaceVectorFamily_apply_not_mem_range _ _ _ _ hb, hφ_orth]
  rw [hmat, det_gram_replaceCols_one I.toEmbedding (gramMat lam φ f)]

/-- Second-moment minor identity $\mathbb{E}[|\det A^I|^2]$ expressed as an inner product of
Slater wedges under $\lambda^{\otimes n}$-almost-everywhere non-degeneracy of $\det(\varphi_j(x_i))$
(paper lines 260–275). -/
theorem integral_normSq_det_coeffMat_mul_normSq {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    {f : Fin m → C(S, ℂ)} (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam)
    (I : Fin m ↪o Fin n) :
    ((n.factorial : ℂ))⁻¹ *
        ∫ x : Fin n → S,
          (Complex.normSq (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det : ℂ) *
            (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam) =
      ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          starRingEnd ℂ (slaterWedge (fun i ↦ (f i : S → ℂ)) y) *
            slaterWedge
              (fun i s ↦ projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i) s +
                ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y
          ∂(piMeas m lam) := by
  let ψI : Fin n → C(S, ℂ) := replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f
  have hIk (k : Fin m) : ψI (I k) = f k :=
    replaceVectorFamily_apply_range (E := C(S, ℂ)) φ I.toEmbedding f k
  have hnot (a : Fin n) (ha : a ∉ Set.range I.toEmbedding) : ψI a = φ a :=
    replaceVectorFamily_apply_not_mem_range (E := C(S, ℂ)) φ I.toEmbedding f a ha
  have hae : (fun x : Fin n → S ↦
      (Complex.normSq (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det : ℂ) *
        (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) =ᵐ[piMeas n lam]
      fun x : Fin n → S ↦
        starRingEnd ℂ (slaterWedge (fun b ↦ (ψI b : S → ℂ)) x) *
          slaterWedge (fun b ↦ (ψI b : S → ℂ)) x := by
    filter_upwards [hdet_ae] with x hdet
    have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
    have hcm_ψ : starRingEnd ℂ (slaterWedge (fun b ↦ (ψI b : S → ℂ)) x) *
        slaterWedge (fun b ↦ (ψI b : S → ℂ)) x =
        (Complex.normSq (slaterWedge (fun b ↦ (ψI b : S → ℂ)) x) : ℂ) := by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hcm_ψ]
    have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
    have hcramer := cramer_minor_det (basisEvalMat φ x) hMdet I.toEmbedding
      (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
    rw [← hMdet_eq, hcramer, map_mul, Complex.normSq_inv,
      ← det_replaceCols_basis_func_eq_slaterWedge φ f I x]
    have hnz : Complex.normSq (basisEvalMat φ x).det ≠ 0 :=
      mt Complex.normSq_eq_zero.mp hMdet
    push_cast
    rw [mul_comm _ (Complex.normSq (basisEvalMat φ x).det : ℂ)]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hnz) _
  rw [integral_congr_ae hae, andreief_heine_integral (replaceVectorFamily_memLp hφ_mem I hf)
    (replaceVectorFamily_memLp hφ_mem I hf)]
  let ΨGram : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a b : Fin n ↦ ∫ s : S, starRingEnd ℂ (ψI a s) * ψI b s ∂lam
  let innerFF : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun k l : Fin m ↦ ∫ s : S, starRingEnd ℂ (f k s) * f l s ∂lam
  let innerFPhi : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun (k : Fin m) (b : Fin n) ↦ ∫ s : S, starRingEnd ℂ (f k s) * φ b s ∂lam
  let innerPhiF : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun (a : Fin n) (l : Fin m) ↦ ∫ s : S, starRingEnd ℂ (φ a s) * f l s ∂lam
  have hschur :=
    det_gramReplace_eq_det_schurComplement I.toEmbedding ΨGram innerFF innerFPhi innerPhiF
    (fun k l ↦ by dsimp [ΨGram, innerFF]; rw [hIk k, hIk l])
    (fun k b hb ↦ by dsimp [ΨGram, innerFPhi]; rw [hIk k, hnot b hb])
    (fun a l ha ↦ by dsimp [ΨGram, innerPhiF]; rw [hnot a ha, hIk l])
    (fun a b ha hb ↦ by dsimp [ΨGram]; rw [hnot a ha, hnot b hb, hφ_orth])
  let g : Fin m → S → ℂ := fun l y ↦
    projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f l) y +
      ∑ k : Fin m, (∫ s, starRingEnd ℂ (φ (I k) s) * f l s ∂lam) * φ (I k) y
  have hg_eq (l : Fin m) : g l = fun y : S ↦
      f l y - ∑ b : {j : Fin n // j ∉ Set.range I.toEmbedding},
        (∫ s, starRingEnd ℂ (φ b.1 s) * f l s ∂lam) * φ b.1 y := by
    ext y
    simp only [g, projHPerpOfOrthonormal_def, projHOfOrthonormal_def]
    have hsplit : ∑ j : Fin n, (∫ s, starRingEnd ℂ (φ j s) * f l s ∂lam) * φ j y =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ Set.range I.toEmbedding),
          (∫ s, starRingEnd ℂ (φ j s) * f l s ∂lam) * φ j y) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ Set.range I.toEmbedding),
          (∫ s, starRingEnd ℂ (φ j s) * f l s ∂lam) * φ j y) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ j ∈ Set.range I.toEmbedding) _).symm
    have hrange_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ Set.range I.toEmbedding),
          (∫ s, starRingEnd ℂ (φ j s) * f l s ∂lam) * φ j y) =
        ∑ k : Fin m, (∫ s, starRingEnd ℂ (φ (I k) s) * f l s ∂lam) * φ (I k) y := by
      refine (Finset.sum_bij (fun (k : Fin m) _ ↦ I k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, rfl⟩⟩)
        (fun k₁ _ k₂ _ h ↦ I.injective h)
        (fun j hj ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      rcases (Finset.mem_filter.mp hj).2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    have hcompl_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ Set.range I.toEmbedding),
          (∫ s, starRingEnd ℂ (φ j s) * f l s ∂lam) * φ j y) =
        ∑ b : {j : Fin n // j ∉ Set.range I.toEmbedding},
          (∫ s, starRingEnd ℂ (φ b.1 s) * f l s ∂lam) * φ b.1 y := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, hrange_sum, hcompl_sum]
    ring
  have hg_mem (l : Fin m) : MemLp (g l) 2 lam := by
    refine (projHPerpOfOrthonormal_memLp (fun j ↦ hφ_mem j) (hf l)).add ?_
    have hsum : (fun y : S ↦ ∑ k : Fin m,
        (∫ s, starRingEnd ℂ (φ (I k) s) * f l s ∂lam) * φ (I k) y) =
        ∑ k : Fin m, (∫ s, starRingEnd ℂ (φ (I k) s) * f l s ∂lam) • fun y ↦ (φ (I k) y : ℂ) := by
      ext y
      simp [smul_eq_mul]
    rw [hsum]
    have hmem_finset : ∀ s : Finset (Fin m),
        MemLp (∑ k ∈ s, (∫ t, starRingEnd ℂ (φ (I k) t) * f l t ∂lam) •
          fun y ↦ (φ (I k) y : ℂ)) 2 lam := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hφ_mem (I a)).const_smul _).add ih
    exact hmem_finset Finset.univ
  have hg_arg : (fun i : Fin m ↦ fun y : S ↦
      projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i) y +
        ∑ k : Fin m, (∫ s, starRingEnd ℂ (φ (I k) s) * f i s ∂lam) * φ (I k) y) = g := rfl
  rw [hg_arg, andreief_heine_integral (fun i ↦ hf i) hg_mem, hschur]
  congr 1
  ext k l
  simp only [Matrix.sub_apply, innerFF, innerFPhi, innerPhiF, Matrix.of_apply]
  have hprod_eq : (fun y : S ↦ starRingEnd ℂ (f k y) * g l y) =
      fun y : S ↦ starRingEnd ℂ (f k y) * f l y -
        ∑ b : {j : Fin n // j ∉ Set.range I.toEmbedding},
          (∫ s, starRingEnd ℂ (φ b.1 s) * f l s ∂lam) * (starRingEnd ℂ (f k y) * φ b.1 y) := by
    ext y
    rw [hg_eq l, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hint_sub : Integrable (fun y : S ↦ ∑ b : {j : Fin n // j ∉ Set.range I.toEmbedding},
      (∫ s, starRingEnd ℂ (φ b.1 s) * f l s ∂lam) * (starRingEnd ℂ (f k y) * φ b.1 y)) lam := by
    have hfin : ∀ s : Finset {j : Fin n // j ∉ Set.range I.toEmbedding},
        Integrable (fun y : S ↦ ∑ b ∈ s,
          (∫ t, starRingEnd ℂ (φ b.1 t) * f l t ∂lam) * (starRingEnd ℂ (f k y) * φ b.1 y)) lam := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hadd : (fun y : S ↦ ∑ b ∈ insert a s,
            (∫ t, starRingEnd ℂ (φ b.1 t) * f l t ∂lam) * (starRingEnd ℂ (f k y) * φ b.1 y)) =
            (fun y : S ↦ (∫ t, starRingEnd ℂ (φ a.1 t) * f l t ∂lam) *
              (starRingEnd ℂ (f k y) * φ a.1 y)) +
            fun y : S ↦ ∑ b ∈ s,
              (∫ t, starRingEnd ℂ (φ b.1 t) * f l t ∂lam) * (starRingEnd ℂ (f k y) * φ b.1 y) := by
          ext y
          simp [Finset.sum_insert ha]
        rw [hadd]
        exact ((integrable_conj_mul_fn (hf k) (hφ_mem a.1)).const_mul _).add ih
    exact hfin Finset.univ
  rw [hprod_eq, integral_sub (integrable_conj_mul_fn (hf k) (hf l)) hint_sub,
    integral_finsetSum Finset.univ fun b _ ↦
      (integrable_conj_mul_fn (hf k) (hφ_mem b.1)).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-! ### Section 3: Continuous Mean Projection and Variance -/

/-- The normalized $L^2(S^m, \frac{1}{m!}\lambda^{\otimes m})$ squared norm
`(m!)⁻¹ ∫ ‖slaterWedge g y‖² dλ^{⊗ m}` (paper `\eqref{eq:AH}`, line 163). -/
noncomputable def slaterL2NormSq {S : Type*} [MeasurableSpace S] (m : ℕ) (lam : Measure S)
    (g : Fin m → S → ℂ) : ℝ :=
  ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖slaterWedge g y‖ ^ 2 ∂(piMeas m lam)

/-- Unfolding of `slaterL2NormSq`. -/
theorem slaterL2NormSq_def {S : Type*} [MeasurableSpace S] (m : ℕ) (lam : Measure S)
    (g : Fin m → S → ℂ) :
    slaterL2NormSq m lam g =
      ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖slaterWedge g y‖ ^ 2 ∂(piMeas m lam) :=
  rfl

/-- The normalized $L^2(S^m, \frac{1}{m!}\lambda^{\otimes m})$ squared norm
`‖Π_k(g_0 ∧ ... ∧ g_{m-1})‖²` of the `k`-th orthogonal component (paper `\eqref{eq:second-moment}`,
line 180). -/
noncomputable def piKL2NormSq {S : Type*} [MeasurableSpace S] {n : ℕ} (m : ℕ) (lam : Measure S)
    (φ : Fin n → S → ℂ) (k : ℕ) (g : Fin m → S → ℂ) : ℝ :=
  ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖piKOfOrthonormal lam φ k g y‖ ^ 2 ∂(piMeas m lam)

/-- Unfolding of `piKL2NormSq`. -/
theorem piKL2NormSq_def {S : Type*} [MeasurableSpace S] {n : ℕ} (m : ℕ) (lam : Measure S)
    (φ : Fin n → S → ℂ) (k : ℕ) (g : Fin m → S → ℂ) :
    piKL2NormSq m lam φ k g =
      ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖piKOfOrthonormal lam φ k g y‖ ^ 2 ∂(piMeas m lam) :=
  rfl

private lemma measurable_coeffMat_entry {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (i : Fin n) (j : Fin m) :
    Measurable (fun x : Fin n → S ↦ coeffMat φ f x i j) := by
  have hM_cont : Continuous (fun x : Fin n → S ↦ (basisEvalMat φ x : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ (φ b).continuous.comp (continuous_apply a)
  have hdet_meas : Measurable (fun x : Fin n → S ↦ ((basisEvalMat φ x).det)⁻¹) :=
    (Continuous.matrix_det hM_cont).measurable.inv
  have hadj_meas (a b : Fin n) :
      Measurable (fun x : Fin n → S ↦ (basisEvalMat φ x).adjugate a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp
      (Continuous.matrix_adjugate hM_cont))).measurable
  simp only [coeffMat_def, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul, funcEvalMat_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((hdet_meas.mul (hadj_meas i k)).mul
    ((f j).continuous.comp (continuous_apply k)).measurable)

private lemma measurable_det_rowSubmatrix_coeffMat {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) :
    Measurable (fun x : Fin n → S ↦ (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact measurable_coeffMat_entry φ f (I (σ i)) i

private lemma measurable_obliqueProj_wedge {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {lam : Measure S} {n m : ℕ}
    {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hm : 1 ≤ m) (f : Fin m → C(S, ℂ)) (y : Fin m → S) :
    Measurable (fun X : ConfigSpace n S ↦
      slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y) := by
  classical
  rw [measurable_configSpace_iff]
  by_cases hmn : m ≤ n
  · let H := Submodule.span ℂ (Set.range φ)
    have hfin : FiniteDimensional ℂ H := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hdim : Module.finrank ℂ H = n := finrank_span_orthonormal_eq hφ_mem hφ_orth
    have heq : (fun x : {x : Fin n → S // Function.Injective x} ↦
        slaterWedge (fun i ↦
          (obliqueProjCont H (tupleToConfig x.1 x.2).1 (f i) : S → ℂ)) y) =
        fun x : {x : Fin n → S // Function.Injective x} ↦
          if slaterWedge (fun j ↦ (φ j : S → ℂ)) x.1 = 0 then 0
          else ∑ I : Fin m ↪o Fin n,
            (rowSubmatrix (coeffMat φ f x.1) I.toEmbedding).det *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y := by
      ext x
      by_cases hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x.1 = 0
      · simp only [hdet, ↓reduceIte]
        have hnot_compl : ¬ IsCompl H (vanishingSubmodule S (tupleToConfig x.1 x.2).1) := by
          rw [isCompl_vanishingSubmodule_iff H hdim φ rfl
            (tupleToConfig x.1 x.2).1 (tupleToConfig x.1 x.2).2]
          intro hall
          exact (hall x.1 rfl) hdet
        have hob0 : obliqueProjCont H (tupleToConfig x.1 x.2).1 = 0 :=
          obliqueProjCont_eq_zero_of_not_isCompl hnot_compl
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
        rw [slaterWedge_apply]
        exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [hob0]
      · simp only [hdet, ↓reduceIte]
        exact slaterWedge_obliqueProj_eq_sum hφ_mem hφ_orth f x.1 x.2 hdet y
    rw [heq]
    refine Measurable.ite
      (((slaterWedgeCont φ).continuous.comp continuous_subtype_val).measurable
        (measurableSet_singleton 0)) measurable_const ?_
    refine Finset.measurable_sum Finset.univ fun I _ ↦ ?_
    exact ((measurable_det_rowSubmatrix_coeffMat φ f I).comp measurable_subtype_coe).mul
      measurable_const
  · have hgt : n < m := Nat.lt_of_not_ge hmn
    have heq : (fun x : {x : Fin n → S // Function.Injective x} ↦
        slaterWedge (fun i ↦
          (obliqueProjCont (Submodule.span ℂ (Set.range φ)) (tupleToConfig x.1 x.2).1
            (f i) : S → ℂ)) y) = fun _ ↦ 0 := by
      ext x
      exact congrFun (slaterWedge_obliqueProj_eq_zero_of_gt hgt φ _ f) y
    rw [heq]
    exact measurable_const

private lemma det_coeffMat_mul_normSq_eq {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) (x : Fin n → S) :
    (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
        (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) =
      starRingEnd ℂ (slaterWedge (fun a ↦ (φ a : S → ℂ)) x) *
        slaterWedge (fun b : Fin n ↦
          (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x := by
  have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
  have hcm : (Complex.normSq (basisEvalMat φ x).det : ℂ) =
      (basisEvalMat φ x).det * starRingEnd ℂ (basisEvalMat φ x).det := by
    rw [Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  by_cases hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0
  · simp [hdet]
  · have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
    have hcramer := cramer_minor_det_mul_normSq (basisEvalMat φ x) hMdet I.toEmbedding
      (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
    simp only [Complex.star_def] at hcramer
    rw [← hMdet_eq, hcm, hcramer, ← det_replaceCols_basis_func_eq_slaterWedge φ f I x]
    change (replaceCols (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x)).det *
        starRingEnd ℂ (basisEvalMat φ x).det = _
    ring

private lemma normSq_det_coeffMat_mul_normSq_of_ne_zero {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n)
    {x : Fin n → S} (hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0) :
    Complex.normSq (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
        Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) =
      ‖slaterWedge (fun b : Fin n ↦
        (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x‖ ^ 2 := by
  have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
  have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
  have hcramer := cramer_minor_det (basisEvalMat φ x) hMdet I.toEmbedding
    (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
  have hnz : Complex.normSq (basisEvalMat φ x).det ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hMdet
  rw [← hMdet_eq, hcramer, map_mul, Complex.normSq_inv,
    ← det_replaceCols_basis_func_eq_slaterWedge φ f I x,
    mul_comm _ (Complex.normSq (basisEvalMat φ x).det),
    mul_inv_cancel_left₀ hnz, Complex.normSq_eq_norm_sq]

/-- **Continuous mean projection theorem** (first moment): for every $m \ge 1$ and
$f_0, \dots, f_{m-1} \in L^2(S, \lambda) \cap \mathcal{C}(S)$,
$\mathbb{E}[\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}] =
\mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1}$
(paper , `\eqref{eq:first-moment}`, lines 175–178). -/
theorem mean_exterior_projection {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hm : 1 ≤ m) (f : Fin m → C(S, ℂ))
    (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) (y : Fin m → S) :
    ∫ X : ConfigSpace n S,
      slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y
      ∂(configDppMeasure lam φ) =
    slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) y := by
  classical
  by_cases hmn : m ≤ n
  · rw [configDppMeasure_integral_eq lam φ
      (measurable_obliqueProj_wedge hφ_mem hφ_orth hm f y).aestronglyMeasurable]
    have hintegrand : (fun x : Fin n → S ↦
        (if hx : Function.Injective x then
          slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) (tupleToConfig x hx).1 (f i) :
              S → ℂ)) y
        else 0) * (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) =
        fun x : Fin n → S ↦
          ∑ I : Fin m ↪o Fin n,
            ((rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
              (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y := by
      ext x
      by_cases hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0
      · simp [hdet]
      · have hx : Function.Injective x := injective_of_slaterWedge_ne_zero hdet
        simp only [hx, ↓reduceDIte, slaterWedge_obliqueProj_eq_sum hφ_mem hφ_orth f x hx hdet y,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ by ring
    have hint_term (I : Fin m ↪o Fin n) : Integrable (fun x : Fin n → S ↦
        ((rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
          (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) *
          slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) (piMeas n lam) := by
      simp_rw [det_coeffMat_mul_normSq_eq φ f I]
      exact (integrable_conj_mul_fn (slaterWedge_memLp fun j ↦ hφ_mem j)
        (slaterWedge_memLp (replaceVectorFamily_memLp hφ_mem I hf))).mul_const _
    rw [hintegrand, integral_finsetSum Finset.univ fun I _ ↦ hint_term I, Finset.mul_sum,
      slaterWedge_projH_eq_sum lam φ f y]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_mul_const, ← mul_assoc,
      integral_det_coeffMat_mul_normSq hφ_mem hφ_orth hf I]
  · have hgt : n < m := Nat.lt_of_not_ge hmn
    have hzero : (fun X : ConfigSpace n S ↦
        slaterWedge (fun i ↦
          (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y) = fun _ ↦ 0 := by
      ext X
      exact congrFun (slaterWedge_obliqueProj_eq_zero_of_gt hgt φ X.1 f) y
    rw [hzero, integral_zero, slaterWedge_projH_eq_zero_of_gt lam hgt φ f, Pi.zero_apply]

private lemma normSq_sum_orthonormal_slaterWedge {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} [SigmaFinite lam] {n m : ℕ}
    {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (α : (Fin m ↪o Fin n) → ℂ) :
    ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2
        ∂(piMeas m lam) =
      ∑ I : Fin m ↪o Fin n, Complex.normSq (α I) := by
  classical
  have hmem (I : Fin m ↪o Fin n) :
      MemLp (slaterWedge (fun k ↦ (φ (I k) : S → ℂ))) 2 (piMeas m lam) :=
    slaterWedge_memLp fun k ↦ hφ_mem (I k)
  have hnorm_re : (fun y : Fin m → S ↦
      ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2) =
      fun y : Fin m → S ↦
        RCLike.re (∑ I : Fin m ↪o Fin n, ∑ J : Fin m ↪o Fin n,
          (starRingEnd ℂ (α I) * α J) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) := by
    ext y
    have hcm := Complex.conj_mul'
      (∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y)
    have hre : ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2 =
        RCLike.re (starRingEnd ℂ
            (∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
          (∑ J : Fin m ↪o Fin n, α J * slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) := by
      exact_mod_cast (congrArg RCLike.re hcm).symm
    rw [hre]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [map_mul]
    ring
  have hint_double : Integrable (fun y : Fin m → S ↦
      ∑ I : Fin m ↪o Fin n, ∑ J : Fin m ↪o Fin n,
        (starRingEnd ℂ (α I) * α J) *
          (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
            slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) (piMeas m lam) :=
    integrable_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_conj_mul_fn (hmem I) (hmem J)).const_mul _
  rw [hnorm_re, integral_re hint_double,
    integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_conj_mul_fn (hmem I) (hmem J)).const_mul _]
  simp only [RCLike.re_to_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun J _ ↦
    (integrable_conj_mul_fn (hmem I) (hmem J)).const_mul _]
  simp only [Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single I]
  · have horth := orthonormal_slaterWedge_emb (fun j ↦ hφ_mem j) hφ_orth I I
    simp only [↓reduceIte] at horth
    have hmul : ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α I) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) ∂(piMeas m lam) =
        (starRingEnd ℂ (α I) * α I) * 1 := by
      rw [integral_const_mul, ← mul_assoc, mul_comm ((m.factorial : ℂ))⁻¹, mul_assoc]
      exact congrArg ((starRingEnd ℂ (α I) * α I) * ·) horth
    have hcm := Complex.conj_mul' (α I)
    have hre_term : (((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α I) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) ∂(piMeas m lam)).re =
        Complex.normSq (α I) := by
      rw [hmul, mul_one, hcm]
      norm_cast
      simp [Complex.normSq_eq_norm_sq]
    simpa [Complex.mul_re] using hre_term
  · intro J _ hJI
    have horth := orthonormal_slaterWedge_emb (fun j ↦ hφ_mem j) hφ_orth I J
    simp only [hJI.symm, ↓reduceIte] at horth
    have hmul : ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α J) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y) ∂(piMeas m lam) = 0 := by
      rw [integral_const_mul, ← mul_assoc, mul_comm ((m.factorial : ℂ))⁻¹, mul_assoc]
      exact (congrArg ((starRingEnd ℂ (α I) * α J) * ·) horth).trans (mul_zero _)
    simpa [Complex.mul_re] using congrArg Complex.re hmul
  · intro hnot
    exact absurd (Finset.mem_univ I) hnot

private lemma slaterWedge_sum_cols {S : Type*} {m : ℕ} {ι : Type*} [Fintype ι]
    (g : Fin m → ι → S → ℂ) (y : Fin m → S) :
    slaterWedge (fun i : Fin m ↦ fun s : S ↦ ∑ q : ι, g i q s) y =
      ∑ q : Fin m → ι, slaterWedge (fun i : Fin m ↦ g i (q i)) y := by
  classical
  rw [slaterWedge_apply, Matrix.det_apply]
  have hperm (σ : Equiv.Perm (Fin m)) :
      (Equiv.Perm.sign σ • ∏ i : Fin m, (Matrix.of fun r c : Fin m ↦
        ∑ q : ι, g c q (y r)) (σ i) i) =
      ∑ q : Fin m → ι,
        (Equiv.Perm.sign σ • ∏ i : Fin m, (Matrix.of fun r c : Fin m ↦
          g c (q c) (y r)) (σ i) i) := by
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Fintype.prod_sum, Finset.mul_sum]
  simp_rw [hperm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [slaterWedge_apply, Matrix.det_apply]

private lemma card_orderEmb_superset {n m : ℕ}
    (L : Finset (Fin n)) (hL : L.card ≤ m) :
    (Finset.univ.filter fun I : Fin m ↪o Fin n ↦ L ⊆ Finset.univ.image I).card =
      Nat.choose (n - L.card) (m - L.card) := by
  classical
  have hbij : (Finset.univ.filter fun I : Fin m ↪o Fin n ↦ L ⊆ Finset.univ.image I).card =
      ((Finset.univ \ L).powersetCard (m - L.card)).card := by
    refine Finset.card_bij
      (fun I _ ↦ (Finset.univ.image I) \ L)
      (fun I hI ↦ ?_)
      (fun I₁ hI₁ I₂ hI₂ h ↦ ?_)
      (fun T hT ↦ ?_)
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl L), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hI).2,
        Finset.card_image_of_injective _ I.injective, Finset.card_fin]
    · have hsub₁ := (Finset.mem_filter.mp hI₁).2
      have hsub₂ := (Finset.mem_filter.mp hI₂).2
      have himg : Finset.univ.image I₁ = Finset.univ.image I₂ := by
        rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, h]
      apply OrderEmbedding.eq_of_range_eq
      ext x
      simpa using Finset.ext_iff.mp himg x
    · rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint L T := by
        rw [Finset.disjoint_left]
        intro x hxL hxT
        exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxL
      have hcard : (L ∪ T).card = m := by
        rw [Finset.card_union_of_disjoint hdisj, hT.2]
        omega
      let I : Fin m ↪o Fin n := (L ∪ T).orderEmbOfFin hcard
      have himg : Finset.univ.image I = L ∪ T := by
        ext x
        simp [I]
      refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [himg]
        exact Finset.subset_union_left
      · rw [himg, Finset.union_sdiff_cancel_left hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ L), Finset.card_fin]

/-- Combinatorial resummation identity expressing the sum over $m$-element index subsets of
second-moment Slater inner products in terms of the orthogonal components
`piKL2NormSq` (paper `\eqref{eq:varproof2}`, lines 278–293). -/
theorem sum_emb_inner_slaterWedge_eq_sum_piK {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} [SigmaFinite lam] {n m : ℕ}
    (hmn : m ≤ n) {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    {f : Fin m → C(S, ℂ)} (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) :
    ∑ I : Fin m ↪o Fin n,
      ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          starRingEnd ℂ (slaterWedge (fun i ↦ (f i : S → ℂ)) y) *
            slaterWedge
              (fun i s ↦ projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i) s +
                ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y
          ∂(piMeas m lam) =
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose (n + k - m) k : ℂ) *
        (piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k (fun i ↦ (f i : S → ℂ)) : ℂ) := by
  classical
  let φ₀ : Fin n → S → ℂ := fun j s ↦ φ j s
  let f₀ : Fin m → S → ℂ := fun i s ↦ f i s
  let piece : Fin m → Fin (n + 1) → S → ℂ := fun i ↦
    Fin.cases (projHPerpOfOrthonormal lam φ₀ (f₀ i))
      (fun j s ↦ (∫ t, starRingEnd ℂ (φ j t) * f i t ∂lam) * φ j s)
  let inSlice (I : Fin m ↪o Fin n) (i : Fin m) : Fin (n + 1) → S → ℂ :=
    Fin.cases (piece i 0) (fun j ↦ if j ∈ Set.range I then piece i j.succ else 0)
  have hsum_I (I : Fin m ↪o Fin n) (y : Fin m → S) :
      slaterWedge
        (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
          ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y =
      ∑ q : Fin m → Fin (n + 1),
        if ∀ i : Fin m, ∀ j : Fin n, q i = j.succ → j ∈ Set.range I then
          slaterWedge (fun i : Fin m ↦ piece i (q i)) y
        else 0 := by
    have hcol : (fun i : Fin m ↦ fun s : S ↦
        projHPerpOfOrthonormal lam φ₀ (f i) s +
          ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) =
        fun i : Fin m ↦ fun s : S ↦ ∑ r : Fin (n + 1), inSlice I i r s := by
      ext i s
      rw [Fin.sum_univ_succ]
      simp only [inSlice, piece, Fin.cases_zero, Fin.cases_succ, ite_apply, Pi.zero_apply]
      congr 1
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun j : Fin n ↦ j ∈ Set.range I)]
      refine Finset.sum_bij (fun (k : Fin m) _ ↦ I k)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
        (fun k₁ _ k₂ _ h ↦ I.injective h)
        (fun j hj ↦ ?_)
        (fun k _ ↦ rfl)
      rcases (Finset.mem_filter.mp hj).2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    rw [hcol, slaterWedge_sum_cols]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : ∀ i : Fin m, ∀ j : Fin n, q i = j.succ → j ∈ Set.range I
    · split_ifs
      congr 1
      ext i s
      cases hqi : q i using Fin.cases with
      | zero => simp [inSlice]
      | succ j =>
        have hj : j ∈ Set.range I := hq i j hqi
        simp only [inSlice, Fin.cases_succ, hj, ↓reduceIte]
    · split_ifs
      push Not at hq
      obtain ⟨i₀, j₀, hqi₀, hj₀⟩ := hq
      rw [slaterWedge_apply]
      refine Matrix.det_eq_zero_of_column_eq_zero i₀ fun r ↦ ?_
      simp only [Matrix.of_apply, inSlice, hqi₀, Fin.cases_succ, hj₀, ↓reduceIte, Pi.zero_apply]
  have hpointwise_sum (y : Fin m → S) :
      ∑ I : Fin m ↪o Fin n,
        slaterWedge
          (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
            ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (n + k - m) k : ℂ) * piKOfOrthonormal lam φ₀ k f₀ y := by
    simp_rw [hsum_I]
    rw [Finset.sum_comm]
    have hq_term (q : Fin m → Fin (n + 1)) :
        (∑ I : Fin m ↪o Fin n,
          if ∀ i : Fin m, ∀ j : Fin n, q i = j.succ → j ∈ Set.range I then
            slaterWedge (fun i : Fin m ↦ piece i (q i)) y
          else 0) =
        (Nat.choose (n + (Finset.univ.filter fun i : Fin m ↦ q i = 0).card - m)
          (Finset.univ.filter fun i : Fin m ↦ q i = 0).card : ℂ) *
          slaterWedge (fun i : Fin m ↦ piece i (q i)) y := by
      by_cases hdup : ∃ (i₁ i₂ : Fin m) (j : Fin n), i₁ ≠ i₂ ∧ q i₁ = j.succ ∧ q i₂ = j.succ
      · obtain ⟨i₁, i₂, j, hne, h1, h2⟩ := hdup
        have hzero : slaterWedge (fun i : Fin m ↦ piece i (q i)) y = 0 := by
          let c₁ : ℂ := ∫ t, starRingEnd ℂ (φ j t) * f i₁ t ∂lam
          let c₂ : ℂ := ∫ t, starRingEnd ℂ (φ j t) * f i₂ t ∂lam
          rw [slaterWedge_apply]
          by_cases hc₁ : c₁ = 0
          · refine Matrix.det_eq_zero_of_column_eq_zero i₁ fun r ↦ ?_
            simp only [Matrix.of_apply, piece, h1, Fin.cases_succ]
            change c₁ * φ j (y r) = 0
            rw [hc₁, zero_mul]
          · rw [← Matrix.exists_mulVec_eq_zero_iff]
            refine ⟨Pi.single i₁ c₂ - Pi.single i₂ c₁, ?_, ?_⟩
            · intro hv
              have hval := congrFun hv i₁
              simp [hne] at hval
              have hval2 := congrFun hv i₂
              simp [hne.symm, hc₁] at hval2
            · ext r
              simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply,
                Pi.single_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
              rw [Finset.sum_eq_single i₁ (fun x _ hx ↦ by simp [hx])
                  (fun h ↦ absurd (Finset.mem_univ _) h),
                Finset.sum_eq_single i₂ (fun x _ hx ↦ by simp [hx])
                  (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp only [↓reduceIte, piece, h1, h2, Fin.cases_succ]
              change c₁ * φ j (y r) * c₂ - c₂ * φ j (y r) * c₁ = 0
              ring
        simp [hzero]
      · push Not at hdup
        let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ q i = 0
        let L : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin m, q i = j.succ
        have hL_card : L.card = m - B.card := by
          have hbijL : L.card = (Finset.univ \ B).card := by
            refine (Finset.card_bij
              (fun (i : Fin m) (hi : i ∈ Finset.univ \ B) ↦
                Fin.pred (q i) (fun h0 ↦ (Finset.mem_sdiff.mp hi).2
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
              (fun i hi ↦ ?_)
              (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
              (fun j hj ↦ ?_)).symm
            · have hne0 : q i ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hi).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, (Fin.succ_pred (q i) hne0).symm⟩⟩
            · have hne1 : q i₁ ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hi₁).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
              have hne2 : q i₂ ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hi₂).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
              have hsucc : q i₁ = q i₂ := by
                rw [← Fin.succ_pred (q i₁) hne1, ← Fin.succ_pred (q i₂) hne2, h]
              by_contra hne_i
              exact hdup i₁ i₂ (Fin.pred (q i₁) hne1) hne_i
                (Fin.succ_pred (q i₁) hne1).symm
                (hsucc.symm.trans (Fin.succ_pred (q i₁) hne1).symm)
            · rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
              have hne0 : q i ≠ 0 := by simp [hi]
              refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hB ↦ hne0 (Finset.mem_filter.mp hB).2⟩, ?_⟩
              apply Fin.succ_injective
              rw [Fin.succ_pred, hi]
          rw [hbijL, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B),
            Finset.card_fin]
        have hB_le : B.card ≤ m := (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
        have hL_le : L.card ≤ m := by omega
        have hiff (I : Fin m ↪o Fin n) :
            (∀ i : Fin m, ∀ j : Fin n, q i = j.succ → j ∈ Set.range I) ↔
              L ⊆ Finset.univ.image I := by
          constructor
          · intro h j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
            simpa using h i j hi
          · intro h i j hij
            have hj : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hij⟩⟩
            simpa using h hj
        have hcount : (∑ I : Fin m ↪o Fin n,
            if ∀ i : Fin m, ∀ j : Fin n, q i = j.succ → j ∈ Set.range I then
              slaterWedge (fun i : Fin m ↦ piece i (q i)) y
            else 0) =
            (Nat.choose (n + B.card - m) B.card : ℂ) *
              slaterWedge (fun i : Fin m ↦ piece i (q i)) y := by
          simp_rw [hiff]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_orderEmb_superset L hL_le, hL_card,
            show n - (m - B.card) = n + B.card - m by omega,
            show m - (m - B.card) = B.card by omega]
        exact hcount
    simp_rw [hq_term]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun q : Fin m → Fin (n + 1) ↦ (Finset.univ.filter fun i : Fin m ↦ q i = 0).card)
      (t := Finset.range (m + 1))
      (fun q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hinner : (∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin (n + 1) ↦
        (Finset.univ.filter fun i : Fin m ↦ q i = 0).card = k),
        (Nat.choose (n + (Finset.univ.filter fun i : Fin m ↦ q i = 0).card - m)
          (Finset.univ.filter fun i : Fin m ↦ q i = 0).card : ℂ) *
          slaterWedge (fun i : Fin m ↦ piece i (q i)) y) =
        (Nat.choose (n + k - m) k : ℂ) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin m → Fin (n + 1) ↦
            (Finset.univ.filter fun i : Fin m ↦ q i = 0).card = k),
            slaterWedge (fun i : Fin m ↦ piece i (q i)) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2]
    rw [hinner]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun q : Fin m → Fin (n + 1) ↦ Finset.univ.filter fun i : Fin m ↦ q i = 0)
      (t := Finset.univ.powersetCard k)
      (fun q hq ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hq).2⟩), piKOfOrthonormal_def]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    let gB : Fin m → Fin (n + 1) → S → ℂ := fun i r ↦
      if i ∈ B then (if r = 0 then piece i 0 else 0)
      else (if r = 0 then 0 else piece i r)
    have hcolB : (fun i : Fin m ↦ fun s : S ↦ ∑ r : Fin (n + 1), gB i r s) =
        fun i : Fin m ↦
          if i ∈ B then projHPerpOfOrthonormal lam φ₀ (f₀ i)
          else projHOfOrthonormal lam φ₀ (f₀ i) := by
      ext i s
      rw [Fin.sum_univ_succ]
      by_cases hi : i ∈ B
      · simp [gB, hi, piece]
      · simp [gB, hi, piece, projHOfOrthonormal_def, φ₀, f₀]
    symm
    rw [← hcolB, slaterWedge_sum_cols, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqB : (Finset.univ.filter fun i : Fin m ↦ q i = 0) = B
    · have hBcard : B.card = k := (Finset.mem_powersetCard.mp hB).2
      simp only [hqB, hBcard, ↓reduceIte]
      refine congrArg (slaterWedge · y) (funext fun i ↦ funext fun s ↦ ?_)
      have hi_iff : i ∈ B ↔ q i = 0 := by
        rw [← hqB]
        simp
      by_cases hi : i ∈ B
      · simp [gB, hi, hi_iff.mp hi]
      · have hne0 : q i ≠ 0 := fun h0 ↦ hi (hi_iff.mpr h0)
        simp [gB, hi, hne0]
    · simp only [hqB, ↓reduceIte, ite_self]
      have hex : ∃ i₀ : Fin m, ¬(i₀ ∈ B ↔ q i₀ = 0) := by
        by_contra hall
        push Not at hall
        apply hqB
        ext i
        simp [hall i]
      obtain ⟨i₀, hi₀⟩ := hex
      rw [slaterWedge_apply]
      refine Matrix.det_eq_zero_of_column_eq_zero i₀ fun r ↦ ?_
      by_cases hiB : i₀ ∈ B
      · have hne0 : q i₀ ≠ 0 := fun h0 ↦ hi₀ ⟨fun _ ↦ h0, fun _ ↦ hiB⟩
        simp [gB, hiB, hne0]
      · have h0 : q i₀ = 0 :=
          Classical.byContradiction fun hne0 ↦ hi₀ ⟨fun h ↦ absurd h hiB, fun h0 ↦ absurd h0 hne0⟩
        simp [gB, hiB, h0]
  have hf_exp : slaterWedge f₀ = fun y : Fin m → S ↦
      ∑ k' ∈ Finset.range (m + 1), piKOfOrthonormal lam φ₀ k' f₀ y := by
    ext y
    have h1 := slaterWedge_dilation_eq_sum_piK lam φ₀ 1 f₀ y
    simpa using h1
  have hint_prod (I : Fin m ↪o Fin n) : Integrable (fun y : Fin m → S ↦
      starRingEnd ℂ (slaterWedge f₀ y) *
        slaterWedge
          (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
            ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y)
      (piMeas m lam) := by
    refine integrable_conj_mul_fn (slaterWedge_memLp fun i ↦ hf i) (slaterWedge_memLp fun i ↦ ?_)
    refine (projHPerpOfOrthonormal_memLp (fun j ↦ hφ_mem j) (hf i)).add ?_
    have hsum : (fun s : S ↦ ∑ k : Fin m,
        (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) =
        ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) • fun s ↦ (φ (I k) s : ℂ) := by
      ext s
      simp [smul_eq_mul]
    rw [hsum]
    have hfin : ∀ s : Finset (Fin m),
        MemLp (∑ k ∈ s, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) •
          fun r ↦ (φ (I k) r : ℂ)) 2 lam := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hφ_mem (I a)).const_smul _).add ih
    exact hfin Finset.univ
  have hpiK_mem (k : ℕ) : MemLp (piKOfOrthonormal lam φ₀ k f₀) 2 (piMeas m lam) :=
    piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) (fun i ↦ hf i) k
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun I _ ↦ hint_prod I]
  have hswap : (fun y : Fin m → S ↦ ∑ I : Fin m ↪o Fin n,
      starRingEnd ℂ (slaterWedge f₀ y) *
        slaterWedge
          (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
            ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y) =
      fun y : Fin m → S ↦ ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (n + k - m) k : ℂ) *
          (starRingEnd ℂ (slaterWedge f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y) := by
    ext y
    rw [← Finset.mul_sum, hpointwise_sum y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap, integral_finsetSum _ fun k _ ↦
    (integrable_conj_mul_fn (slaterWedge_memLp fun i ↦ hf i) (hpiK_mem k)).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm ((m.factorial : ℂ))⁻¹, mul_assoc]
  congr 1
  have horth_k : ∫ y : Fin m → S,
      starRingEnd ℂ (slaterWedge f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y ∂(piMeas m lam) =
      ∫ y : Fin m → S,
        starRingEnd ℂ (piKOfOrthonormal lam φ₀ k f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y
        ∂(piMeas m lam) := by
    have hexp : (fun y : Fin m → S ↦
        starRingEnd ℂ (slaterWedge f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y) =
        fun y : Fin m → S ↦ ∑ k' ∈ Finset.range (m + 1),
          starRingEnd ℂ (piKOfOrthonormal lam φ₀ k' f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y := by
      ext y
      rw [hf_exp, map_sum, Finset.sum_mul]
    rw [hexp, integral_finsetSum _ fun k' _ ↦
      integrable_conj_mul_fn (hpiK_mem k') (hpiK_mem k), Finset.sum_eq_single k]
    · intro k' _ hne
      exact piKOfOrthonormal_orthogonal (fun j ↦ hφ_mem j) hφ_orth
        (fun i ↦ hf i) (fun i ↦ hf i) hne
    · intro hnot
      exact absurd hk hnot
  rw [horth_k, piKL2NormSq_def]
  have hre_norm : ∫ y : Fin m → S,
      starRingEnd ℂ (piKOfOrthonormal lam φ₀ k f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y
      ∂(piMeas m lam) =
      ((∫ y : Fin m → S, ‖piKOfOrthonormal lam φ₀ k f₀ y‖ ^ 2 ∂(piMeas m lam) : ℝ) : ℂ) := by
    have hcm (y : Fin m → S) :
        starRingEnd ℂ (piKOfOrthonormal lam φ₀ k f₀ y) * piKOfOrthonormal lam φ₀ k f₀ y =
          ((‖piKOfOrthonormal lam φ₀ k f₀ y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hcm]
    exact integral_ofReal
  rw [hre_norm]
  push_cast
  rfl

end Papers.arxiv_2203_04628
