module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, Kaijie Xu, Jun Wang, Jingxuan
   Bai, "Grassmann Tensors and their applications in geometry", arXiv:2208.11023v1,
   https://arxiv.org/abs/2208.11023v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11023.Defs
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Basic

/-!
# Grassmann Tensors: Determinant Entries, Support Bounds, and Levi-Civita Forms

This module formalizes Section 2 of Changqing Xu, Kaijie Xu, Jun Wang, and Jingxuan Bai,
*Grassmann Tensors and their Applications in Multiview Geometry* (`arXiv:2208.11023`), proving the
vanishing of homogeneous polynomials associated with Grassmann and anti-symmetric tensors, the
row-minor characterization of Grassmann tensor entries, subtensors and linear independence,
support cardinality bounds, the Levi-Civita tensor factorization for square matrices, and the
`2 × 2` elementary anti-symmetric matrix formula.

## Main declarations

* `Papers.«arxiv-2208.11023».sum_perm_sign_eq_zero`,
  `Papers.«arxiv-2208.11023».homogPoly_grassmannTensor_factor`,
  `Papers.«arxiv-2208.11023».homogPoly_grassmannTensor_eq_zero`,
  `Papers.«arxiv-2208.11023».homogPoly_eq_zero_of_isAntisymmetricTensor`: vanishing of the
  homogeneous polynomial `𝒫 xᵐ` for Grassmann and general anti-symmetric tensors (`2 ≤ m`).
* `Papers.«arxiv-2208.11023».grassmannTensor_col_apply_eq_det_submatrix`,
  `Papers.«arxiv-2208.11023».grassmannTensor_apply_ofFinEmbEquiv_symm`: determinant formula
  `A_{i₁…iₘ} = det A[i₁, …, iₘ | :]` and exact identification with `TauCeti.plucker`.
* `Papers.«arxiv-2208.11023».subtensor`, `Papers.«arxiv-2208.11023».principalSubtensor`,
  `Papers.«arxiv-2208.11023».leadingPrincipalSubtensor`,
  `Papers.«arxiv-2208.11023».tupleSubtensor`,
  `Papers.«arxiv-2208.11023».grassmannTensor_ne_zero_iff_linearIndependent`: subtensors and the
  linear independence criterion for nonvanishing Grassmann tensors.
* `Papers.«arxiv-2208.11023».grassmannTensor_col_ne_zero_iff_card_and_det`,
  `Papers.«arxiv-2208.11023».tupleSubtensor_grassmannTensor_col_ne_zero_iff`,
  `Papers.«arxiv-2208.11023».exists_and_grassmannTensor_col_ne_zero_iff_of_rank_eq`: entry and
  subtensor nonvanishing criteria.
* `Papers.«arxiv-2208.11023».card_support_grassmannTensor_le`,
  `Papers.«arxiv-2208.11023».card_support_grassmannTensor_le_factorial_div`,
  `Papers.«arxiv-2208.11023».support_grassmannTensor_bounds_of_linearIndependent`: support
  cardinality bounds `m! ≤ #supp(𝒜) ≤ n! / (n - m)!`.
* `Papers.«arxiv-2208.11023».generalizedSign`, `Papers.«arxiv-2208.11023».leviCivitaTensor`,
  `Papers.«arxiv-2208.11023».grassmannTensor_col_self_eq_det_smul_leviCivita`: generalized sign
  function, Levi-Civita tensor `ℋ`, and `a¹ ∧ ⋯ ∧ aⁿ = det(A) • ℋ`.
* `Papers.«arxiv-2208.11023».matrixTensorEquiv_grassmannTensor_fin_two`,
  `Papers.«arxiv-2208.11023».pluckerMatrix_fin_two_eq_det_smul_elementaryAntisym2`: the `2 × 2`
  specialization `𝒫[α, β] = det[α, β] • E₂`.

## Source correspondence

* Section 2 (`main.tex`, lines 362–440):
  - Lemma `\label{le2-1}`: `homogPoly_grassmannTensor_factor`,
    `homogPoly_grassmannTensor_eq_zero`, `homogPoly_grassmannTensor_col_eq_zero`,
    `homogPoly_eq_zero_of_isAntisymmetricTensor`.
  - Theorem `\label{th2-2}` and Equation `\label{eq2-1}`:
    `grassmannTensor_col_apply_eq_det_submatrix`, `grassmannTensor_apply_ofFinEmbEquiv_symm`.
  - Subtensors and linear independence (lines 400–404): `subtensor`, `principalSubtensor`,
    `leadingPrincipalSubtensor`, `tupleSubtensor`,
    `grassmannTensor_ne_zero_iff_linearIndependent`,
    `grassmannTensor_eq_zero_iff_not_linearIndependent`.
  - Corollary `\label{co2-3}`: `grassmannTensor_col_ne_zero_iff_card_and_det`,
    `tupleSubtensor_grassmannTensor_col_ne_zero_iff`,
    `exists_and_grassmannTensor_col_ne_zero_iff_of_rank_eq`.
  - Corollary `\label{co2-4}`: `card_support_tupleSubtensor_grassmannTensor`,
    `card_support_grassmannTensor_le`, `card_support_grassmannTensor_le_factorial_div`,
    `support_grassmannTensor_bounds_of_linearIndependent`.
  - Corollary `\label{co2-5}` and Equation `\label{eq2-2}`: `generalizedSign`,
    `generalizedSign_eq_one_iff`, `generalizedSign_eq_neg_one_iff`, `generalizedSign_eq_zero_iff`,
    `leviCivitaTensor`, `grassmannTensor_col_self_eq_det_smul_leviCivita`.
  - Corollary `\label{co2-6}` and Equation `\label{eq2-3}`:
    `matrixTensorEquiv_leviCivitaTensor_two`, `matrixTensorEquiv_grassmannTensor_fin_two`,
    `pluckerMatrix_fin_two_eq_det_smul_elementaryAntisym2`.
-/

public section

namespace Papers.arxiv_2208_11023

open Matrix

/-! ### 1. Vanishing of homogeneous polynomials of Grassmann and anti-symmetric tensors -/

private lemma sum_perm_sign_int_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ)) = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i₀, i₁] at hv
  let τ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hne]
  have hsum : (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ)) =
      -(∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ)) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, hsign, neg_one_mul,
      Finset.sum_neg_distrib]
  omega

/-- For `2 ≤ m`, the sum of permutation signs over `Equiv.Perm (Fin m)` vanishes in any ring. -/
theorem sum_perm_sign_eq_zero {R : Type*} [Ring R] {m : ℕ} (hm : 2 ≤ m) :
    (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R)) = 0 := by
  have hZ := sum_perm_sign_int_eq_zero hm
  have hcast : ((∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) : ℤ) : R) = 0 := by
    rw [hZ, Int.cast_zero]
  simpa [Int.cast_sum] using hcast

/-- Factorization of the homogeneous polynomial `𝒫 xᵐ` of a Grassmann tensor (Section 2, proof of
Lemma `\label{le2-1}`):
`(v₁ ∧ ⋯ ∧ vₘ) xᵐ = (∏ k, vₖ ⬝ᵥ x) * ∑ σ ∈ 𝒫ₘ, sgn(σ)`. -/
theorem homogPoly_grassmannTensor_factor {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (x : Fin n → R) :
    homogPoly (grassmannTensor v) x =
      (∏ k : Fin m, (v k ⬝ᵥ x)) * ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [homogPoly_def]
  simp_rw [grassmannTensor_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hterm :
      (∑ η : Fin m → Fin n,
          ((Equiv.Perm.sign σ : ℤ) • ∏ k : Fin m, v (σ k) (η k)) * ∏ k : Fin m, x (η k)) =
        ((Equiv.Perm.sign σ : ℤ) : R) * homogPoly (Matrix.outerProd (v ∘ σ)) x := by
    rw [homogPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [Matrix.outerProd_apply, Function.comp_apply, zsmul_eq_mul, mul_assoc]
  rw [hterm, homogPoly_outerProd, mul_comm]
  congr 1
  simpa [Function.comp_apply] using Equiv.prod_comp σ (fun k : Fin m ↦ v k ⬝ᵥ x)

/-- Lemma 2.1 (`\label{le2-1}`): for `2 ≤ m`, the homogeneous polynomial of any Grassmann tensor
`v₁ ∧ ⋯ ∧ vₘ` vanishes identically. -/
theorem homogPoly_grassmannTensor_eq_zero {R : Type*} [CommRing R] {m n : ℕ} (hm : 2 ≤ m)
    (v : Fin m → Fin n → R) (x : Fin n → R) :
    homogPoly (grassmannTensor v) x = 0 := by
  rw [homogPoly_grassmannTensor_factor, sum_perm_sign_eq_zero hm, mul_zero]

/-- Matrix-column form of Lemma 2.1 (`\label{le2-1}`): for `2 ≤ m` and `A ∈ R^{n × m}`, the
Grassmann tensor `𝒫 = a¹ ∧ ⋯ ∧ aᵐ` formed by the columns of `A` satisfies `𝒫 xᵐ = 0`. -/
theorem homogPoly_grassmannTensor_col_eq_zero {R : Type*} [CommRing R] {m n : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin n) (Fin m) R) (x : Fin n → R) :
    homogPoly (grassmannTensor A.col) x = 0 :=
  homogPoly_grassmannTensor_eq_zero hm A.col x

/-- Twice the homogeneous polynomial of any anti-symmetric tensor of order `m ≥ 2` vanishes over
any commutative ring. -/
theorem two_smul_homogPoly_eq_zero_of_isAntisymmetricTensor {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 2 ≤ m) {T : UniformTensor R m n} (hT : IsAntisymmetricTensor T) (x : Fin n → R) :
    (2 : ℕ) • homogPoly T x = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [i₀, i₁] at hv
  let τ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hne]
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) := Equiv.arrowCongr τ (Equiv.refl (Fin n))
  have hneg : homogPoly T x = -homogPoly T x := by
    rw [homogPoly_def]
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have he : e σ = σ ∘ τ.symm := rfl
    rw [he, isAntisymmetricTensor_iff.mp hT τ.symm σ, Equiv.Perm.sign_symm, hsign,
      neg_one_zsmul, neg_mul]
    congr 2
    simpa [Function.comp_apply] using Equiv.prod_comp τ.symm (fun k : Fin m ↦ x (σ k))
  rw [two_nsmul]
  calc
    homogPoly T x + homogPoly T x = -homogPoly T x + homogPoly T x := by
      conv_lhs => arg 1; rw [hneg]
    _ = 0 := neg_add_cancel _

/-- Remark after Lemma 2.1 (line 381): every anti-symmetric tensor of order `m ≥ 2` over a ring
without `ℕ`-torsion (in particular over `ℝ`) determines the identically zero polynomial. -/
theorem homogPoly_eq_zero_of_isAntisymmetricTensor {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {m n : ℕ} (hm : 2 ≤ m) {T : UniformTensor R m n}
    (hT : IsAntisymmetricTensor T) (x : Fin n → R) :
    homogPoly T x = 0 := by
  have h2 := two_smul_homogPoly_eq_zero_of_isAntisymmetricTensor hm hT x
  exact (smul_eq_zero.mp h2).resolve_left (by decide)

/-! ### 2. Determinant entry formula and bridge to `TauCeti.plucker` -/

/-- Determinant expression for entries of `grassmannTensor v`:
`(v₁ ∧ ⋯ ∧ vₘ)_{i₁…iₘ} = det [v_j(i_k)]_{k,j}`. -/
theorem grassmannTensor_apply_eq_det {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (η : Fin m → Fin n) :
    grassmannTensor v η = (Matrix.of fun k j : Fin m ↦ v j (η k)).det := by
  rw [grassmannTensor_apply, ← Matrix.det_transpose, Matrix.det_apply']
  simp

/-- Theorem 2.2 (`\label{th2-2}`, `\label{eq2-1}`): for `A ∈ R^{n × m}`, the `η`-entry of
`a¹ ∧ ⋯ ∧ aᵐ` equals the `m × m` row-submatrix determinant `det A[η | :]`. -/
theorem grassmannTensor_col_apply_eq_det_submatrix {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (η : Fin m → Fin n) :
    grassmannTensor A.col η = (A.submatrix η id).det := by
  rw [grassmannTensor_apply_eq_det]
  congr 1

/-- Bridge to `TauCeti.plucker`: evaluating `grassmannTensor v` at the increasing enumeration of
an `m`-element subset `s` of `Fin n` recovers the Plücker coordinate `TauCeti.plucker v s`. -/
theorem grassmannTensor_apply_ofFinEmbEquiv_symm {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (s : Set.powersetCard (Fin n) m) :
    grassmannTensor v (Set.powersetCard.ofFinEmbEquiv.symm s) = TauCeti.plucker v s := by
  rw [grassmannTensor_apply_eq_det, TauCeti.plucker_apply, ← Matrix.det_transpose]
  congr 1

/-- Matrix-column specialization of the Plücker coordinate bridge. -/
theorem grassmannTensor_col_apply_ofFinEmbEquiv_symm {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (s : Set.powersetCard (Fin n) m) :
    grassmannTensor A.col (Set.powersetCard.ofFinEmbEquiv.symm s) = TauCeti.plucker A.col s :=
  grassmannTensor_apply_ofFinEmbEquiv_symm A.col s

/-! ### 3. Subtensors and linear independence characterization -/

/-- General subtensor `𝒜[κ]` determined by mode index subsets `P : Fin m → Finset (Fin n)`
(Section 2, lines 400–401). -/
def subtensor {R : Type*} {m n : ℕ} (T : UniformTensor R m n)
    (P : Fin m → Finset (Fin n)) : SizedTensor R m (fun k ↦ P k) :=
  fun idx ↦ T (fun k ↦ (idx k).1)

theorem subtensor_def {R : Type*} {m n : ℕ} (T : UniformTensor R m n)
    (P : Fin m → Finset (Fin n)) :
    subtensor T P = fun idx ↦ T (fun k ↦ (idx k).1) := by rfl

@[simp, grind =] theorem subtensor_apply {R : Type*} {m n : ℕ} (T : UniformTensor R m n)
    (P : Fin m → Finset (Fin n)) (idx : (k : Fin m) → P k) :
    subtensor T P idx = T (fun k ↦ (idx k).1) := by rfl

/-- The `r`-dimensional principal subtensor `𝒜[S] ∈ 𝒯_{m; r}` determined by a subset
`S ⊆ Fin n` of cardinality `r`, ordered increasingly (Section 2, lines 401–402). -/
def principalSubtensor {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (S : Finset (Fin n)) (hS : S.card = r) : UniformTensor R m r :=
  fun τ ↦ T (fun k ↦ S.orderEmbOfFin hS (τ k))

theorem principalSubtensor_def {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (S : Finset (Fin n)) (hS : S.card = r) :
    principalSubtensor T S hS = fun τ ↦ T (fun k ↦ S.orderEmbOfFin hS (τ k)) := by rfl

@[simp, grind =] theorem principalSubtensor_apply {R : Type*} {m n r : ℕ}
    (T : UniformTensor R m n) (S : Finset (Fin n)) (hS : S.card = r) (τ : Fin m → Fin r) :
    principalSubtensor T S hS τ = T (fun k ↦ S.orderEmbOfFin hS (τ k)) := by rfl

/-- The `r`-dimensional leading principal subtensor (LPS) `𝒜[[r]] ∈ 𝒯_{m; r}` for `r ≤ n`
(Section 2, line 402). -/
def leadingPrincipalSubtensor {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (hr : r ≤ n) : UniformTensor R m r :=
  fun τ ↦ T (fun k ↦ Fin.castLE hr (τ k))

theorem leadingPrincipalSubtensor_def {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (hr : r ≤ n) :
    leadingPrincipalSubtensor T hr = fun τ ↦ T (fun k ↦ Fin.castLE hr (τ k)) := by rfl

@[simp, grind =] theorem leadingPrincipalSubtensor_apply {R : Type*} {m n r : ℕ}
    (T : UniformTensor R m n) (hr : r ≤ n) (τ : Fin m → Fin r) :
    leadingPrincipalSubtensor T hr τ = T (fun k ↦ Fin.castLE hr (τ k)) := by rfl

/-- Tuple-indexed subtensor `𝒜[σ] ∈ 𝒯_{m; r}` induced by pulling back all `m` modes along a tuple
`σ : Fin r → Fin n` (used in Corollaries `\label{co2-3}` and `\label{co2-4}`). -/
def tupleSubtensor {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (σ : Fin r → Fin n) : UniformTensor R m r :=
  fun τ ↦ T (σ ∘ τ)

theorem tupleSubtensor_def {R : Type*} {m n r : ℕ} (T : UniformTensor R m n)
    (σ : Fin r → Fin n) :
    tupleSubtensor T σ = fun τ ↦ T (σ ∘ τ) := by rfl

@[simp, grind =] theorem tupleSubtensor_apply {R : Type*} {m n r : ℕ}
    (T : UniformTensor R m n) (σ : Fin r → Fin n) (τ : Fin m → Fin r) :
    tupleSubtensor T σ τ = T (σ ∘ τ) := by rfl

/-- Every entry of `grassmannTensor v` at a non-injective index tuple `η` is zero. -/
theorem grassmannTensor_apply_eq_zero_of_not_injective {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) {η : Fin m → Fin n} (hη : ¬ Function.Injective η) :
    grassmannTensor v η = 0 := by
  rw [grassmannTensor_apply_eq_det]
  rw [Function.Injective] at hη
  push Not at hη
  rcases hη with ⟨i, j, hηij, hij⟩
  refine Matrix.det_zero_of_row_eq hij ?_
  ext k
  simp [hηij]

/-- A tuple `σ : Fin m → Fin n` has `m` distinct values if and only if it is injective. -/
theorem card_image_univ_eq_iff_injective {m n : ℕ} (σ : Fin m → Fin n) :
    (Finset.univ.image σ).card = m ↔ Function.Injective σ := by
  have h := Finset.card_image_iff (s := (Finset.univ : Finset (Fin m))) (f := σ)
  simpa [Set.InjOn, Function.Injective] using h

/-- Linear independence characterization (Section 2, line 403): over an integral domain `R`,
`v₁ ∧ ⋯ ∧ vₘ ≠ 0` if and only if `v₁, …, vₘ` are linearly independent. -/
theorem grassmannTensor_ne_zero_iff_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} (v : Fin m → Fin n → R) :
    grassmannTensor v ≠ 0 ↔ LinearIndependent R v := by
  constructor
  · intro hne
    have hex : ∃ η : Fin m → Fin n, grassmannTensor v η ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨η, hη⟩
    have hinj : Function.Injective η := by
      by_contra hni
      exact hη (grassmannTensor_apply_eq_zero_of_not_injective v hni)
    let e : Fin m ↪ Fin n := ⟨η, hinj⟩
    have hdet : ((Matrix.of v).submatrix id e).det ≠ 0 := by
      rw [← Matrix.det_transpose]
      rw [grassmannTensor_apply_eq_det] at hη
      exact hη
    exact (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := Matrix.of v)).mpr
      ⟨e, hdet⟩
  · intro hli
    have hpl : TauCeti.plucker v ≠ 0 := (TauCeti.plucker_ne_zero_iff v).mpr hli
    have hex : ∃ s : Set.powersetCard (Fin n) m, TauCeti.plucker v s ≠ 0 := by
      by_contra h
      push Not at h
      exact hpl (funext h)
    rcases hex with ⟨s, hs⟩
    intro hzero
    have hval := congr_fun hzero (Set.powersetCard.ofFinEmbEquiv.symm s)
    rw [grassmannTensor_apply_ofFinEmbEquiv_symm] at hval
    exact hs hval

/-- Zero Grassmann tensor characterization (Section 2, line 403): over an integral domain `R`,
`v₁ ∧ ⋯ ∧ vₘ = 0` if and only if `v₁, …, vₘ` are linearly dependent. -/
theorem grassmannTensor_eq_zero_iff_not_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} (v : Fin m → Fin n → R) :
    grassmannTensor v = 0 ↔ ¬ LinearIndependent R v := by
  rw [← not_iff_not, not_not]
  exact grassmannTensor_ne_zero_iff_linearIndependent v

/-! ### 4. Entry and subtensor nonvanishing (Corollary 2.3) -/

/-- A tuple-indexed subtensor `(v₁ ∧ ⋯ ∧ vₘ)[σ]` is nonzero if and only if the entry
`(v₁ ∧ ⋯ ∧ vₘ)_σ` is nonzero. -/
theorem tupleSubtensor_grassmannTensor_ne_zero_iff_apply_ne_zero {R : Type*} [CommRing R]
    {m n : ℕ} (v : Fin m → Fin n → R) (σ : Fin m → Fin n) :
    tupleSubtensor (grassmannTensor v) σ ≠ 0 ↔ grassmannTensor v σ ≠ 0 := by
  constructor
  · intro hne hzero
    apply hne
    ext τ
    rw [tupleSubtensor_apply, Pi.zero_apply]
    by_cases hτ : Function.Injective τ
    · let π : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ)
      have hπ : τ = ⇑π := rfl
      rw [hπ, isAntisymmetricTensor_iff.mp (isAntisymmetricTensor_grassmannTensor v) π σ, hzero,
        smul_zero]
    · refine grassmannTensor_apply_eq_zero_of_not_injective v fun hcomp ↦ hτ ?_
      exact Function.Injective.of_comp hcomp
  · intro hne hzero
    have hval := congr_fun hzero id
    simpa [tupleSubtensor_apply] using hne hval

/-- Entry-level Corollary 2.3 (`\label{co2-3}`), generalized to any matrix `A ∈ R^{n × m}` over
any commutative ring: `(a¹ ∧ ⋯ ∧ aᵐ)_σ ≠ 0` iff `|σ| = m` and `det A[σ | :] ≠ 0`. -/
theorem grassmannTensor_col_ne_zero_iff_card_and_det {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (σ : Fin m → Fin n) :
    grassmannTensor A.col σ ≠ 0 ↔
      (Finset.univ.image σ).card = m ∧ (A.submatrix σ id).det ≠ 0 := by
  rw [grassmannTensor_col_apply_eq_det_submatrix, card_image_univ_eq_iff_injective]
  constructor
  · intro hdet
    refine ⟨?_, hdet⟩
    by_contra hni
    rw [← grassmannTensor_col_apply_eq_det_submatrix] at hdet
    exact hdet (grassmannTensor_apply_eq_zero_of_not_injective A.col hni)
  · exact And.right

/-- Subtensor-level Corollary 2.3 (`\label{co2-3}`): the `m`-dimensional subtensor
`(a¹ ∧ ⋯ ∧ aᵐ)[σ]` is nonzero iff `|σ| = m` and `det A[σ | :] ≠ 0`. -/
theorem tupleSubtensor_grassmannTensor_col_ne_zero_iff {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (σ : Fin m → Fin n) :
    tupleSubtensor (grassmannTensor A.col) σ ≠ 0 ↔
      (Finset.univ.image σ).card = m ∧ (A.submatrix σ id).det ≠ 0 := by
  rw [tupleSubtensor_grassmannTensor_ne_zero_iff_apply_ne_zero,
    grassmannTensor_col_ne_zero_iff_card_and_det]

/-- Corollary 2.3 (`\label{co2-3}`) under full column rank `rank(A) = m`: there exists at least
one nonzero entry (and `m ≤ n`), and for every `σ : Fin m → Fin n`, `(a¹ ∧ ⋯ ∧ aᵐ)_σ ≠ 0` iff
`|σ| = m` and `det A[σ | :] ≠ 0`. -/
theorem exists_and_grassmannTensor_col_ne_zero_iff_of_rank_eq {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) K) (hrank : A.rank = m) :
    (∃ σ : Fin m → Fin n, grassmannTensor A.col σ ≠ 0) ∧
      ∀ σ : Fin m → Fin n, grassmannTensor A.col σ ≠ 0 ↔
        (Finset.univ.image σ).card = m ∧ (A.submatrix σ id).det ≠ 0 := by
  refine ⟨?_, grassmannTensor_col_ne_zero_iff_card_and_det A⟩
  have hle : m ≤ A.rank := hrank.ge
  rcases (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := A) (p := m)).mp hle with
    ⟨r, c, hdet⟩
  let π : Equiv.Perm (Fin m) :=
    Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
  have hsub : A.submatrix r c = (A.submatrix r id).submatrix id π := by
    ext i j; rfl
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose] at hdet
  refine ⟨r, ?_⟩
  rw [grassmannTensor_col_apply_eq_det_submatrix]
  intro hzero
  rw [hzero, mul_zero] at hdet
  exact hdet rfl

/-! ### 5. Support cardinality bounds (Corollary 2.4) -/

/-- If `grassmannTensor v α ≠ 0`, then the `m`-dimensional subtensor `(v₁ ∧ ⋯ ∧ vₘ)[α]` has
exactly `m!` nonzero entries (Section 2, proof of Corollary `\label{co2-4}`). -/
theorem card_support_tupleSubtensor_grassmannTensor {R : Type*} [CommRing R] [DecidableEq R]
    {m n : ℕ} {v : Fin m → Fin n → R} {α : Fin m → Fin n} (hα : grassmannTensor v α ≠ 0) :
    (Finset.univ.filter fun τ : Fin m → Fin m ↦
        tupleSubtensor (grassmannTensor v) α τ ≠ 0).card = m.factorial := by
  have hset :
      (Finset.univ.filter fun τ : Fin m → Fin m ↦
          tupleSubtensor (grassmannTensor v) α τ ≠ 0) =
        Finset.univ.image (fun π : Equiv.Perm (Fin m) ↦ (π : Fin m → Fin m)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      tupleSubtensor_apply]
    constructor
    · intro hne
      have hcomp_inj : Function.Injective (α ∘ τ) := by
        by_contra hni
        exact hne (grassmannTensor_apply_eq_zero_of_not_injective v hni)
      have hτ_inj : Function.Injective τ := Function.Injective.of_comp hcomp_inj
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), rfl⟩
    · rintro ⟨π, rfl⟩
      rw [isAntisymmetricTensor_iff.mp (isAntisymmetricTensor_grassmannTensor v) π α]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
      · simpa [h1] using hα
      · simpa [hm1] using hα
  rw [hset, Finset.card_image_of_injective _ DFunLike.coe_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Unconditional support upper bound for Corollary 2.4 (`\label{co2-4}`): every Grassmann tensor
`v₁ ∧ ⋯ ∧ vₘ ∈ 𝒯_{m; n}` has at most `n.descFactorial m` nonzero entries. -/
theorem card_support_grassmannTensor_le {R : Type*} [CommRing R] [DecidableEq R] {m n : ℕ}
    (v : Fin m → Fin n → R) :
    (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card ≤
      Nat.descFactorial n m := by
  have hsub :
      (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0) ⊆
        Finset.univ.image (fun e : Fin m ↪ Fin n ↦ (e : Fin m → Fin n)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hinj : Function.Injective σ := by
      by_contra hni
      exact hσ (grassmannTensor_apply_eq_zero_of_not_injective v hni)
    exact Finset.mem_image.mpr ⟨⟨σ, hinj⟩, Finset.mem_univ _, rfl⟩
  calc
    (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card
        ≤ (Finset.univ.image (fun e : Fin m ↪ Fin n ↦ (e : Fin m → Fin n))).card :=
          Finset.card_le_card hsub
    _ = (Finset.univ : Finset (Fin m ↪ Fin n)).card :=
          Finset.card_image_of_injective _ DFunLike.coe_injective
    _ = Nat.descFactorial n m := by
          rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Factorial-quotient upper bound for Corollary 2.4 (`\label{co2-4}`): when `m ≤ n`, a Grassmann
tensor `v₁ ∧ ⋯ ∧ vₘ ∈ 𝒯_{m; n}` has at most `n! / (n - m)! = C(n, m) * m!` nonzero entries. -/
theorem card_support_grassmannTensor_le_factorial_div {R : Type*} [CommRing R] [DecidableEq R]
    {m n : ℕ} (hm : m ≤ n) (v : Fin m → Fin n → R) :
    (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card ≤
      n.factorial / (n - m).factorial :=
  (card_support_grassmannTensor_le v).trans_eq (Nat.descFactorial_eq_div hm)

/-- Corollary 2.4 (`\label{co2-4}`): for linearly independent `v₁, …, vₘ ∈ Rⁿ` over an integral
domain `R` (in particular over `ℝ`), the number of nonzero entries of `v₁ ∧ ⋯ ∧ vₘ` lies between
`m!` and `n! / (n - m)!`. -/
theorem support_grassmannTensor_bounds_of_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {m n : ℕ} {v : Fin m → Fin n → R} (hv : LinearIndependent R v) :
    m.factorial ≤ (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card ∧
      (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card ≤
        n.factorial / (n - m).factorial := by
  have hne : grassmannTensor v ≠ 0 :=
    (grassmannTensor_ne_zero_iff_linearIndependent v).mpr hv
  have hex : ∃ σ₀ : Fin m → Fin n, grassmannTensor v σ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨σ₀, hσ₀⟩
  have hσ₀_inj : Function.Injective σ₀ := by
    by_contra hni
    exact hσ₀ (grassmannTensor_apply_eq_zero_of_not_injective v hni)
  have hm : m ≤ n := by
    have hcard := Fintype.card_le_of_injective σ₀ hσ₀_inj
    simpa only [Fintype.card_fin] using hcard
  refine ⟨?_, card_support_grassmannTensor_le_factorial_div hm v⟩
  have hsub :
      Finset.univ.image (fun π : Equiv.Perm (Fin m) ↦ σ₀ ∘ (π : Fin m → Fin m)) ⊆
        Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0 := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isAntisymmetricTensor_iff.mp (isAntisymmetricTensor_grassmannTensor v) π σ₀]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
    · simpa [h1] using hσ₀
    · simpa [hm1] using hσ₀
  have hmap_inj : Function.Injective
      (fun π : Equiv.Perm (Fin m) ↦ σ₀ ∘ (π : Fin m → Fin m)) := by
    intro π₁ π₂ h
    exact Equiv.ext fun k ↦ hσ₀_inj (congr_fun h k)
  calc
    m.factorial = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ.image (fun π : Equiv.Perm (Fin m) ↦ σ₀ ∘ (π : Fin m → Fin m))).card :=
      (Finset.card_image_of_injective _ hmap_inj).symm
    _ ≤ (Finset.univ.filter fun σ : Fin m → Fin n ↦ grassmannTensor v σ ≠ 0).card :=
      Finset.card_le_card hsub

/-! ### 6. Generalized sign, Levi-Civita tensor, and `2 × 2` case (Corollaries 2.5–2.6) -/

/-- The generalized sign function `sgn(σ) ∈ {1, -1, 0}` on tuples `σ : Fin n → Fin n`
(Section 2, Corollary `\label{co2-5}`): `Equiv.Perm.sign π` when `σ = π` is a permutation, and `0`
otherwise. -/
noncomputable def generalizedSign {n : ℕ} (σ : Fin n → Fin n) : ℤ :=
  if h : Function.Injective σ then
    (Equiv.Perm.sign (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp h)) : ℤ)
  else 0

theorem generalizedSign_def {n : ℕ} (σ : Fin n → Fin n) :
    generalizedSign σ =
      if h : Function.Injective σ then
        (Equiv.Perm.sign (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp h)) : ℤ)
      else 0 := by rfl

@[simp, grind =] theorem generalizedSign_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    generalizedSign (π : Fin n → Fin n) = (Equiv.Perm.sign π : ℤ) := by
  rw [generalizedSign_def]
  split_ifs with h
  · have heq : Equiv.ofBijective (π : Fin n → Fin n) (Finite.injective_iff_bijective.mp h) = π :=
      Equiv.ext fun _ ↦ rfl
    rw [heq]
  · exact absurd π.injective h

@[simp] theorem generalizedSign_of_not_injective {n : ℕ} {σ : Fin n → Fin n}
    (h : ¬ Function.Injective σ) :
    generalizedSign σ = 0 := by
  rw [generalizedSign_def]
  split_ifs
  rfl

/-- First branch of the generalized sign definition (Section 2, Corollary `\label{co2-5}`):
`sgn(σ) = 1` iff `σ` is an even permutation (`σ ∈ Eₙ`). -/
theorem generalizedSign_eq_one_iff {n : ℕ} (σ : Fin n → Fin n) :
    generalizedSign σ = 1 ↔ ∃ π : Equiv.Perm (Fin n), σ = ⇑π ∧ Equiv.Perm.sign π = 1 := by
  constructor
  · intro h
    by_cases hinj : Function.Injective σ
    · let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
      have hσ : σ = ⇑π := rfl
      refine ⟨π, hσ, ?_⟩
      rw [hσ, generalizedSign_perm] at h
      exact Units.ext h
    · rw [generalizedSign_of_not_injective hinj] at h
      omega
  · rintro ⟨π, rfl, hπ⟩
    rw [generalizedSign_perm, hπ, Units.val_one]

/-- Second branch of the generalized sign definition (Section 2, Corollary `\label{co2-5}`):
`sgn(σ) = -1` iff `σ` is an odd permutation (`σ ∈ Oₙ`). -/
theorem generalizedSign_eq_neg_one_iff {n : ℕ} (σ : Fin n → Fin n) :
    generalizedSign σ = -1 ↔ ∃ π : Equiv.Perm (Fin n), σ = ⇑π ∧ Equiv.Perm.sign π = -1 := by
  constructor
  · intro h
    by_cases hinj : Function.Injective σ
    · let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
      have hσ : σ = ⇑π := rfl
      refine ⟨π, hσ, ?_⟩
      rw [hσ, generalizedSign_perm] at h
      exact Units.ext h
    · rw [generalizedSign_of_not_injective hinj] at h
      omega
  · rintro ⟨π, rfl, hπ⟩
    rw [generalizedSign_perm, hπ, Units.val_neg, Units.val_one]

/-- Third branch of the generalized sign definition (Section 2, Corollary `\label{co2-5}`):
`sgn(σ) = 0` iff `σ` is not a permutation of `Fin n`. -/
theorem generalizedSign_eq_zero_iff {n : ℕ} (σ : Fin n → Fin n) :
    generalizedSign σ = 0 ↔ ¬ Function.Bijective σ := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h hinj
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
    have hσ : σ = ⇑π := rfl
    rw [hσ, generalizedSign_perm] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hm1
    · rw [h1, Units.val_one] at h; omega
    · rw [hm1, Units.val_neg, Units.val_one] at h; omega
  · exact generalizedSign_of_not_injective

/-- The Levi-Civita tensor `ℋ = (H_σ) ∈ 𝒯_{n; n}` with entries `H_σ = sgn(σ)`
(Section 2, Corollary `\label{co2-5}`). -/
noncomputable def leviCivitaTensor (R : Type*) [Ring R] (n : ℕ) : UniformTensor R n n :=
  fun σ ↦ (generalizedSign σ : R)

theorem leviCivitaTensor_def (R : Type*) [Ring R] (n : ℕ) :
    leviCivitaTensor R n = fun σ ↦ (generalizedSign σ : R) := by rfl

@[simp, grind =] theorem leviCivitaTensor_apply {R : Type*} [Ring R] {n : ℕ}
    (σ : Fin n → Fin n) :
    leviCivitaTensor R n σ = (generalizedSign σ : R) := by rfl

/-- The Levi-Civita tensor `ℋ ∈ 𝒯_{n; n}` is anti-symmetric. -/
theorem isAntisymmetricTensor_leviCivitaTensor (R : Type*) [Ring R] (n : ℕ) :
    IsAntisymmetricTensor (leviCivitaTensor R n) := by
  rw [isAntisymmetricTensor_iff]
  intro τ σ
  simp only [leviCivitaTensor_apply]
  by_cases hσ : Function.Injective σ
  · let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have hπ : σ = ⇑π := rfl
    have hcomp : σ ∘ ⇑τ = ⇑(τ.trans π) := rfl
    rw [hcomp, hπ, generalizedSign_perm, generalizedSign_perm]
    have hmul : Equiv.Perm.sign (τ.trans π) = Equiv.Perm.sign τ * Equiv.Perm.sign π := by
      change Equiv.Perm.sign (π * τ) = _
      rw [map_mul, mul_comm]
    rw [hmul, Units.val_mul, Int.cast_mul, zsmul_eq_mul]
  · have hni : ¬ Function.Injective (σ ∘ τ) := fun h ↦ hσ <| by
      intro i j hij
      have h' : (σ ∘ τ) (τ.symm i) = (σ ∘ τ) (τ.symm j) := by
        simpa [Function.comp_apply] using hij
      exact τ.symm.injective (h h')
    rw [generalizedSign_of_not_injective hni, generalizedSign_of_not_injective hσ,
      Int.cast_zero, smul_zero]

/-- Corollary 2.5 (`\label{co2-5}`, `\label{eq2-2}`): for any square matrix `A ∈ R^{n × n}`,
the Grassmann tensor of its columns factors as `a¹ ∧ ⋯ ∧ aⁿ = det(A) • ℋ`. -/
theorem grassmannTensor_col_self_eq_det_smul_leviCivita {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    grassmannTensor A.col = A.det • leviCivitaTensor R n := by
  ext σ
  rw [grassmannTensor_col_apply_eq_det_submatrix, Pi.smul_apply, smul_eq_mul,
    leviCivitaTensor_apply]
  by_cases hσ : Function.Injective σ
  · let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have hπ : σ = ⇑π := rfl
    rw [hπ, generalizedSign_perm, Matrix.det_permute, mul_comm]
  · rw [generalizedSign_of_not_injective hσ, Int.cast_zero, mul_zero,
      ← grassmannTensor_col_apply_eq_det_submatrix]
    exact grassmannTensor_apply_eq_zero_of_not_injective A.col hσ

/-- In order `2` and dimension `2`, the Levi-Civita tensor corresponds to the elementary
anti-symmetric matrix `E₂ = [[0, 1], [-1, 0]]`. -/
theorem matrixTensorEquiv_leviCivitaTensor_two (R : Type*) [Ring R] :
    matrixTensorEquiv R 2 (leviCivitaTensor R 2) = elementaryAntisym2 R := by
  ext i j
  rw [matrixTensorEquiv_apply, leviCivitaTensor_apply]
  fin_cases i <;> fin_cases j
  · have hni : ¬ Function.Injective (![(0 : Fin 2), 0]) := fun h ↦ by
      have := h (by rfl : ![(0 : Fin 2), 0] 0 = ![(0 : Fin 2), 0] 1)
      exact absurd this (by decide)
    simp [hni]
  · have h1 : (![(0 : Fin 2), 1] : Fin 2 → Fin 2) = ⇑(1 : Equiv.Perm (Fin 2)) := by
      ext k; fin_cases k <;> rfl
    have hg : generalizedSign ![(0 : Fin 2), 1] = 1 := by
      rw [h1, generalizedSign_perm, map_one, Units.val_one]
    simpa [elementaryAntisym2_zero_one] using congr_arg (Int.cast (R := R)) hg
  · have hs : (![(1 : Fin 2), 0] : Fin 2 → Fin 2) = ⇑(Equiv.swap (0 : Fin 2) 1) := by
      ext k; fin_cases k <;> rfl
    have hg : generalizedSign ![(1 : Fin 2), 0] = -1 := by
      rw [hs, generalizedSign_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
        Units.val_neg, Units.val_one]
    simpa [elementaryAntisym2_one_zero] using congr_arg (Int.cast (R := R)) hg
  · have hni : ¬ Function.Injective (![(1 : Fin 2), 1]) := fun h ↦ by
      have := h (by rfl : ![(1 : Fin 2), 1] 0 = ![(1 : Fin 2), 1] 1)
      exact absurd this (by decide)
    simp [hni]

/-- Corollary 2.6 (`\label{co2-6}`, `\label{eq2-3}`): for `α, β ∈ R²`, the matrix form of
`α ∧ β` equals `det[α, β] • E₂`. -/
theorem matrixTensorEquiv_grassmannTensor_fin_two {R : Type*} [CommRing R] (α β : Fin 2 → R) :
    matrixTensorEquiv R 2 (grassmannTensor ![α, β]) =
      (Matrix.of fun i j : Fin 2 ↦ ![α, β] j i).det • elementaryAntisym2 R := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ ![α, β] j i
  have hcol : A.col = ![α, β] := by
    ext j i; rfl
  change matrixTensorEquiv R 2 (grassmannTensor ![α, β]) = A.det • elementaryAntisym2 R
  rw [← hcol, grassmannTensor_col_self_eq_det_smul_leviCivita A, map_smul,
    matrixTensorEquiv_leviCivitaTensor_two R]

/-- Plücker-matrix form of Corollary 2.6 (`\label{co2-6}`, `\label{eq2-3}`): for `α, β ∈ R²`,
`𝒫[α, β] = det[α, β] • E₂`. -/
theorem pluckerMatrix_fin_two_eq_det_smul_elementaryAntisym2 {R : Type*} [CommRing R]
    (α β : Fin 2 → R) :
    pluckerMatrix α β =
      (Matrix.of fun i j : Fin 2 ↦ ![α, β] j i).det • elementaryAntisym2 R := by
  rw [← matrixTensorEquiv_grassmannTensor_two, matrixTensorEquiv_grassmannTensor_fin_two]

end Papers.arxiv_2208_11023
