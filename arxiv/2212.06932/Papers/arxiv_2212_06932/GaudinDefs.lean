module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaiotto Matrix and Gaudin Differential Operators

This module defines the Gaiotto matrix `A`, its bilinear decomposition matrices `D_{km}`,
coordinate partial derivatives on `Fin n → ℝ` and Wirtinger coordinate derivatives on `Fin n → ℂ`,
and the untwisted and `λ`-twisted Gaudin differential operators from Daniil Klyuev and Sanjay
Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*
(`arXiv:2212.06932`).

It also establishes:
- Symmetry and bilinear decomposition identities for `A` and `D_{km}`;
- Pairwise commutativity `[G_i^μ, G_j^μ] = 0` of the twisted and untwisted real, holomorphic, and
  antiholomorphic Gaudin operators via the `sl₂` quadratic Casimir decomposition;
- An explicit `n = 3` counterexample showing that the index-swapped first-order term written in
  the paper's initial twisted formula does not commute, whereas the index order used in the
  subsequent computation does.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_06932

open scoped ComplexConjugate Matrix

public section

/-! ## Section 1: Gaiotto Matrix -/

/-- The Gaiotto matrix `A_{ij} = (x_i - x_j)(y_i - y_j)(z_i - z_j) / (t_i - t_j)` for `i ≠ j`
and `A_{ii} = 0`. -/
def gaiottoMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if i = j then 0 else (x i - x j) * (y i - y j) * (z i - z j) / (t i - t j)

/-- Unapplied definitional equation for `gaiottoMatrix`. -/
theorem gaiottoMatrix_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    gaiottoMatrix x y z t = Matrix.of fun i j ↦
      if i = j then 0 else (x i - x j) * (y i - y j) * (z i - z j) / (t i - t j) := by rfl

/-- Entrywise evaluation of `gaiottoMatrix`. -/
theorem gaiottoMatrix_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) (i j : Fin n) :
    gaiottoMatrix x y z t i j =
      if i = j then 0 else (x i - x j) * (y i - y j) * (z i - z j) / (t i - t j) := by rfl

/-- Diagonal entries of `gaiottoMatrix` vanish. -/
@[simp]
theorem gaiottoMatrix_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) (i : Fin n) :
    gaiottoMatrix x y z t i i = 0 := by simp [gaiottoMatrix_apply]

/-- Off-diagonal entries of `gaiottoMatrix`. -/
@[simp]
theorem gaiottoMatrix_apply_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {i j : Fin n} (hij : i ≠ j) :
    gaiottoMatrix x y z t i j = (x i - x j) * (y i - y j) * (z i - z j) / (t i - t j) := by
  simp [gaiottoMatrix_apply, hij]

/-- The Gaiotto matrix is equal to its transpose. -/
@[simp]
theorem gaiottoMatrix_transpose {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    (gaiottoMatrix x y z t)ᵀ = gaiottoMatrix x y z t := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.transpose_apply, gaiottoMatrix_apply_of_ne hij,
      gaiottoMatrix_apply_of_ne (Ne.symm hij)]
    rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- The Gaiotto matrix is symmetric. -/
theorem gaiottoMatrix_isSymm {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    (gaiottoMatrix x y z t).IsSymm := gaiottoMatrix_transpose x y z t

/-- Swapping `x` and `y` leaves `gaiottoMatrix` invariant. -/
theorem gaiottoMatrix_swap_xy {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    gaiottoMatrix y x z t = gaiottoMatrix x y z t := by
  ext i j; by_cases hij : i = j <;> simp [hij]; ring

/-- Swapping `y` and `z` leaves `gaiottoMatrix` invariant. -/
theorem gaiottoMatrix_swap_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    gaiottoMatrix x z y t = gaiottoMatrix x y z t := by
  ext i j; by_cases hij : i = j <;> simp [hij]; ring

/-- Swapping `x` and `z` leaves `gaiottoMatrix` invariant. -/
theorem gaiottoMatrix_swap_xz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    gaiottoMatrix z y x t = gaiottoMatrix x y z t := by
  ext i j; by_cases hij : i = j <;> simp [hij]; ring

/-- Applying a field homomorphism entrywise commutes with `gaiottoMatrix`. -/
theorem gaiottoMatrix_map {𝕜 𝕜' : Type*} [Field 𝕜] [Field 𝕜'] {n : ℕ} (φ : 𝕜 →+* 𝕜')
    (x y z t : Fin n → 𝕜) :
    (gaiottoMatrix x y z t).map φ = gaiottoMatrix (φ ∘ x) (φ ∘ y) (φ ∘ z) (φ ∘ t) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [gaiottoMatrix_apply_of_ne hij]

/-! ## Section 2: Bilinear Decomposition Matrices `D_{km}` -/

/-- The elementary symmetric decomposition matrices `D_{km}` such that
`A = ∑ k, ∑ m, (y k * z m) • D_{km}`. -/
def gaiottoD {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k m : Fin n) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  if k = m then
    ∑ p ∈ Finset.univ.erase k,
      ((x k - x p) / (t k - t p)) • (Matrix.single k p 1 + Matrix.single p k 1)
  else -((x k - x m) / (t k - t m)) • (Matrix.single k m 1 + Matrix.single m k 1)

/-- Definitional equation for `gaiottoD`. -/
theorem gaiottoD_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k m : Fin n) :
    gaiottoD x t k m = if k = m then
        ∑ p ∈ Finset.univ.erase k,
          ((x k - x p) / (t k - t p)) • (Matrix.single k p 1 + Matrix.single p k 1)
      else -((x k - x m) / (t k - t m)) • (Matrix.single k m 1 + Matrix.single m k 1) := by rfl

/-- Off-diagonal index formula for `gaiottoD`. -/
@[simp]
theorem gaiottoD_of_ne {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) {k m : Fin n}
    (hkm : k ≠ m) :
    gaiottoD x t k m =
      -((x k - x m) / (t k - t m)) • (Matrix.single k m 1 + Matrix.single m k 1) := by
  simp [gaiottoD_def, hkm]

/-- Diagonal index formula for `gaiottoD`. -/
@[simp]
theorem gaiottoD_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k : Fin n) :
    gaiottoD x t k k = ∑ p ∈ Finset.univ.erase k,
      ((x k - x p) / (t k - t p)) • (Matrix.single k p 1 + Matrix.single p k 1) := by
  simp [gaiottoD_def]

/-- `gaiottoD x t k m` is symmetric in the indices `k` and `m`. -/
theorem gaiottoD_comm {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k m : Fin n) :
    gaiottoD x t k m = gaiottoD x t m k := by
  by_cases hkm : k = m
  · subst hkm; rfl
  · rw [gaiottoD_of_ne x t hkm, gaiottoD_of_ne x t (Ne.symm hkm), add_comm (Matrix.single k m _)]
    congr 2; rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- Each decomposition matrix `D_{km}` equals its transpose. -/
@[simp]
theorem gaiottoD_transpose {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k m : Fin n) :
    (gaiottoD x t k m)ᵀ = gaiottoD x t k m := by
  by_cases hkm : k = m
  · subst hkm
    simp only [gaiottoD_diag, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_single]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [add_comm]
  · simp only [gaiottoD_of_ne x t hkm, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_single, add_comm]

/-- Each decomposition matrix `D_{km}` is symmetric. -/
theorem gaiottoD_isSymm {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k m : Fin n) :
    (gaiottoD x t k m).IsSymm := gaiottoD_transpose x t k m

/-- Diagonal `D_{kk}` is the negative sum of the off-diagonal `D_{km}` for `m ≠ k`. -/
theorem gaiottoD_diag_eq_neg_sum {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k : Fin n) :
    gaiottoD x t k k = -∑ m ∈ Finset.univ.erase k, gaiottoD x t k m := by
  rw [gaiottoD_diag, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [gaiottoD_of_ne x t (Finset.ne_of_mem_erase hm).symm, neg_smul, neg_neg]

/-- The row sum `∑ m, D_{km}` vanishes for every `k`. -/
theorem gaiottoD_sum_right {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x t : Fin n → 𝕜) (k : Fin n) :
    ∑ m : Fin n, gaiottoD x t k m = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), gaiottoD_diag_eq_neg_sum, neg_add_cancel]

/-- Bilinear decomposition of the Gaiotto matrix: `∑ k, ∑ m, (y k * z m) • D_{km} = A`. -/
theorem gaiottoD_sum_eq_gaiottoMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    ∑ k : Fin n, ∑ m : Fin n, (y k * z m) • gaiottoD x t k m = gaiottoMatrix x y z t := by
  have hrow : ∀ k : Fin n, ∑ m : Fin n, (y k * z m) • gaiottoD x t k m =
      ∑ m ∈ Finset.univ.erase k, (y k * (z k - z m) * ((x k - x m) / (t k - t m))) •
        (Matrix.single k m (1 : 𝕜) + Matrix.single m k 1) := by
    intro k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), gaiottoD_diag, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [gaiottoD_of_ne x t (Finset.ne_of_mem_erase hm).symm, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  simp_rw [hrow]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [gaiottoMatrix_diag]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    have hkm : k ≠ m := (Finset.ne_of_mem_erase hm).symm
    have h1 : ¬(k = i ∧ m = i) := fun h ↦ hkm (h.1.trans h.2.symm)
    have h2 : ¬(m = i ∧ k = i) := fun h ↦ hkm (h.2.trans h.1.symm)
    simp [h1, h2]
  · rw [gaiottoMatrix_apply_of_ne hij]
    let c : Fin n → Fin n → 𝕜 := fun k m ↦ y k * (z k - z m) * ((x k - x m) / (t k - t m))
    have hsplit : ∀ k : Fin n, ∑ m ∈ Finset.univ.erase k,
          c k m * ((if k = i ∧ m = j then (1 : 𝕜) else 0) +
            (if m = i ∧ k = j then 1 else 0)) =
          (if k = i then c i j else 0) + (if k = j then c j i else 0) := by
      intro k; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · by_cases hki : k = i
        · subst hki; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single j]
          · simp
          · intro m _ hmj; simp [hmj]
          · intro hj; exact (hj (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hki h).elim)]
          exact Finset.sum_eq_zero fun m _ ↦ by simp [hki]
      · by_cases hkj : k = j
        · subst hkj; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single i]
          · simp
          · intro m _ hmi; simp [hmi]
          · intro hi; exact (hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hkj h).elim)]
          exact Finset.sum_eq_zero fun m _ ↦ by simp [hkj]
    change ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k,
      c k m * ((if k = i ∧ m = j then (1 : 𝕜) else 0) + (if m = i ∧ k = j then 1 else 0)) = _
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hratio : (x j - x i) / (t j - t i) = (x i - x j) / (t i - t j) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    dsimp only [c]; rw [hratio]; ring

/-- The Gaiotto matrix expressed as a linear combination in `y`. -/
theorem gaiottoMatrix_eq_linear_in_y {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) :
    gaiottoMatrix x y z t = ∑ k : Fin n, y k • ∑ m : Fin n, z m • gaiottoD x t k m := by
  rw [← gaiottoD_sum_eq_gaiottoMatrix]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]

/-! ## Section 3: Coordinate Partial Derivatives and Gaudin Operators -/

/-- The `r`-th real coordinate partial derivative `∂_r f(y)` on `Fin n → ℝ`. -/
noncomputable def realPartial {n : ℕ} (r : Fin n) (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  fderiv ℝ f y (Pi.single r 1)

/-- Definitional equation for `realPartial`. -/
theorem realPartial_def {n : ℕ} (r : Fin n) (f : (Fin n → ℝ) → ℝ) :
    realPartial r f = fun y ↦ fderiv ℝ f y (Pi.single r 1) := by rfl

/-- Pointwise evaluation of `realPartial`. -/
theorem realPartial_apply {n : ℕ} (r : Fin n) (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    realPartial r f y = fderiv ℝ f y (Pi.single r 1) := by rfl

/-- Locality of `realPartial`. -/
theorem realPartial_congr_of_eventuallyEq {n : ℕ} (r : Fin n) {f g : (Fin n → ℝ) → ℝ}
    {y : Fin n → ℝ} (h : f =ᶠ[nhds y] g) : realPartial r f y = realPartial r g y := by
  simp only [realPartial_apply, h.fderiv_eq]

/-- `realPartial` of a constant function vanishes. -/
@[simp]
theorem realPartial_const {n : ℕ} (r : Fin n) (c : ℝ) (y : Fin n → ℝ) :
    realPartial r (fun _ ↦ c) y = 0 := by simp [realPartial_apply]

/-- `realPartial` of a coordinate function is the Kronecker delta. -/
@[simp]
theorem realPartial_coord {n : ℕ} (r i : Fin n) (y : Fin n → ℝ) :
    realPartial r (fun z ↦ z i) y = if i = r then 1 else 0 := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hd : HasFDerivAt (fun z : Fin n → ℝ ↦ z i) p y := p.hasFDerivAt
  rw [realPartial_apply, hd.fderiv]; simp [p, Pi.single_apply]

/-- Additivity of `realPartial`. -/
theorem realPartial_add {n : ℕ} (r : Fin n) {f g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    realPartial r (fun z ↦ f z + g z) y = realPartial r f y + realPartial r g y := by
  simp only [realPartial_apply, fderiv_fun_add hf hg, add_apply]

/-- Subtractivity of `realPartial`. -/
theorem realPartial_sub {n : ℕ} (r : Fin n) {f g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    realPartial r (fun z ↦ f z - g z) y = realPartial r f y - realPartial r g y := by
  simp only [realPartial_apply, fderiv_fun_sub hf hg, sub_apply]

/-- Scalar homogeneity of `realPartial`. -/
theorem realPartial_smul {n : ℕ} (r : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) :
    realPartial r (fun z ↦ c * f z) y = c * realPartial r f y := by
  simp only [realPartial_apply]
  have h : fderiv ℝ (fun z ↦ c • f z) y = c • fderiv ℝ f y := fderiv_fun_const_smul hf c
  simpa [smul_eq_mul] using congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single r 1)) h

/-- Product rule for `realPartial`. -/
theorem realPartial_mul {n : ℕ} (r : Fin n) {f g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    realPartial r (fun z ↦ f z * g z) y = realPartial r f y * g y + f y * realPartial r g y := by
  simp only [realPartial_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

/-- Regularity drop of `realPartial` for `ContDiffAt`. -/
theorem contDiffAt_realPartial {n : ℕ} (r : Fin n) {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    {m k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f y) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (realPartial r f) y :=
  (hf.fderiv_right hmk).clm_apply contDiffAt_const

/-- Symmetry of mixed second real partial derivatives (Schwarz's theorem). -/
theorem realPartial_comm {n : ℕ} (r s : Fin n) {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f y) :
    realPartial r (realPartial s f) y = realPartial s (realPartial r f) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hhas (u : Fin n → ℝ) :
      HasFDerivAt (fun z ↦ fderiv ℝ f z u) ((fderiv ℝ (fderiv ℝ f) y).flip u) y :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).congr_fderiv (by ext; simp)
  rw [realPartial_apply, realPartial_apply, realPartial_def, realPartial_def,
    (hhas (Pi.single s 1)).fderiv, (hhas (Pi.single r 1)).fderiv]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single r 1) (Pi.single s 1)

/-- Real untwisted Gaudin operator without constant term, with denominator `(t r - t s)⁻¹`. -/
noncomputable def realGaudinOpNoConst {n : ℕ} (t : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y
    + (y r - y s) * (realPartial r f y - realPartial s f y))

/-- Definitional equation for `realGaudinOpNoConst`. -/
theorem realGaudinOpNoConst_def {n : ℕ} (t : Fin n → ℝ) (r : Fin n) (f : (Fin n → ℝ) → ℝ) :
    realGaudinOpNoConst t r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (realPartial r f y - realPartial s f y)) := by rfl

/-- Pointwise evaluation of `realGaudinOpNoConst`. -/
theorem realGaudinOpNoConst_apply {n : ℕ} (t : Fin n → ℝ) (r : Fin n) (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) :
    realGaudinOpNoConst t r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (realPartial r f y - realPartial s f y)) := by rfl

/-- Real untwisted Gaudin operator with constant term `+ 1/2` and denominator `(t s - t r)⁻¹`,
matching the preliminary definition in the paper verbatim. -/
noncomputable def realGaudinOp {n : ℕ} (t : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.erase r, (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y
    + (y r - y s) * (realPartial r f y - realPartial s f y) + (1 / 2 : ℝ) * f y)

/-- Definitional equation for `realGaudinOp`. -/
theorem realGaudinOp_def {n : ℕ} (t : Fin n → ℝ) (r : Fin n) (f : (Fin n → ℝ) → ℝ) :
    realGaudinOp t r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (realPartial r f y - realPartial s f y) + (1 / 2 : ℝ) * f y) := by rfl

/-- Pointwise evaluation of `realGaudinOp`. -/
theorem realGaudinOp_apply {n : ℕ} (t : Fin n → ℝ) (r : Fin n) (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) :
    realGaudinOp t r f y = ∑ s ∈ Finset.univ.erase r,
      (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (realPartial r f y - realPartial s f y) + (1 / 2 : ℝ) * f y) := by rfl

/-- Relation between `realGaudinOp` and `realGaudinOpNoConst`. -/
theorem realGaudinOp_eq_noConst_add_const {n : ℕ} (t : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    realGaudinOp t r f y = -realGaudinOpNoConst t r f y +
      (∑ s ∈ Finset.univ.erase r, (t s - t r)⁻¹ * (1 / 2 : ℝ)) * f y := by
  simp only [realGaudinOp_apply, realGaudinOpNoConst_apply, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : (t s - t r)⁻¹ = -((t r - t s)⁻¹) := by rw [← inv_neg]; congr 1; ring
  rw [hneg]; ring

/-- Real twisted Gaudin operator without constant term, with first-order term
`(y r - y s) * (μ s * ∂_r - μ r * ∂_s)`. -/
noncomputable def realTwistedGaudinOpNoConst {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y
    + (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y))

/-- Definitional equation for `realTwistedGaudinOpNoConst`. -/
theorem realTwistedGaudinOpNoConst_def {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) :
    realTwistedGaudinOpNoConst t μ r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y)) := by rfl

/-- Pointwise evaluation of `realTwistedGaudinOpNoConst`. -/
theorem realTwistedGaudinOpNoConst_apply {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    realTwistedGaudinOpNoConst t μ r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y)) := by rfl

/-- Real twisted Gaudin operator with constant term `+ (μ r * μ s / 2) * f y`. -/
noncomputable def realTwistedGaudinOp {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y
    + (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y) + (μ r * μ s / 2) * f y)

/-- Definitional equation for `realTwistedGaudinOp`. -/
theorem realTwistedGaudinOp_def {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n) (f : (Fin n → ℝ) → ℝ) :
    realTwistedGaudinOp t μ r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y) +
        (μ r * μ s / 2) * f y) := by rfl

/-- Pointwise evaluation of `realTwistedGaudinOp`. -/
theorem realTwistedGaudinOp_apply {n : ℕ} (t μ : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    realTwistedGaudinOp t μ r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * realPartial r (realPartial s f) y +
        (y r - y s) * (μ s * realPartial r f y - μ r * realPartial s f y) +
        (μ r * μ s / 2) * f y) := by rfl

/-- Specialization of `realTwistedGaudinOp` at `μ = 1` recovers `-realGaudinOp`. -/
theorem realGaudinOp_eq_neg_realTwistedGaudinOp {n : ℕ} (t : Fin n → ℝ) (r : Fin n)
    (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    realGaudinOp t r f y = -realTwistedGaudinOp t (fun _ ↦ 1) r f y := by
  simp only [realGaudinOp_apply, realTwistedGaudinOp_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : (t s - t r)⁻¹ = -((t r - t s)⁻¹) := by rw [← inv_neg]; congr 1; ring
  rw [hneg]; ring

/-! ### Complex Wirtinger Partial Derivatives and Gaudin Operators -/

/-- The `r`-th holomorphic Wirtinger coordinate derivative `∂_r f(y)` on `Fin n → ℂ`. -/
noncomputable def holoPartial {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f y (Pi.single r 1)

/-- The `r`-th antiholomorphic Wirtinger coordinate derivative `\bar∂_r f(y)` on `Fin n → ℂ`. -/
noncomputable def antiHoloPartial {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f y (Pi.single r 1)

/-- Definitional equation for `holoPartial`. -/
theorem holoPartial_def {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    holoPartial r f = fun y ↦ TauCeti.wirtingerDeriv f y (Pi.single r 1) := by rfl

/-- Pointwise evaluation of `holoPartial`. -/
theorem holoPartial_apply {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    holoPartial r f y = TauCeti.wirtingerDeriv f y (Pi.single r 1) := by rfl

/-- Definitional equation for `antiHoloPartial`. -/
theorem antiHoloPartial_def {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    antiHoloPartial r f = fun y ↦ TauCeti.conjWirtingerDeriv f y (Pi.single r 1) := by rfl

/-- Pointwise evaluation of `antiHoloPartial`. -/
theorem antiHoloPartial_apply {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    antiHoloPartial r f y = TauCeti.conjWirtingerDeriv f y (Pi.single r 1) := by rfl

/-- Locality of `holoPartial`. -/
theorem holoPartial_congr_of_eventuallyEq {n : ℕ} (r : Fin n) {f g : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (h : f =ᶠ[nhds y] g) : holoPartial r f y = holoPartial r g y := by
  simp only [holoPartial_apply, h.wirtingerDeriv_eq]

/-- Locality of `antiHoloPartial`. -/
theorem antiHoloPartial_congr_of_eventuallyEq {n : ℕ} (r : Fin n) {f g : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (h : f =ᶠ[nhds y] g) : antiHoloPartial r f y = antiHoloPartial r g y := by
  simp only [antiHoloPartial_apply, h.conjWirtingerDeriv_eq]

/-- `holoPartial` of a constant function vanishes. -/
@[simp]
theorem holoPartial_const {n : ℕ} (r : Fin n) (c : ℂ) (y : Fin n → ℂ) :
    holoPartial r (fun _ ↦ c) y = 0 := by simp [holoPartial_apply]

/-- `antiHoloPartial` of a constant function vanishes. -/
@[simp]
theorem antiHoloPartial_const {n : ℕ} (r : Fin n) (c : ℂ) (y : Fin n → ℂ) :
    antiHoloPartial r (fun _ ↦ c) y = 0 := by simp [antiHoloPartial_apply]

/-- `holoPartial` of a complex coordinate function is the Kronecker delta. -/
@[simp]
theorem holoPartial_coord {n : ℕ} (r i : Fin n) (y : Fin n → ℂ) :
    holoPartial r (fun z ↦ z i) y = if i = r then 1 else 0 := by
  let p : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
  have hf : HasFDerivAt (fun z : Fin n → ℂ ↦ z i) p y := p.hasFDerivAt
  rw [holoPartial_apply, hf.differentiableAt.wirtingerDeriv_eq_fderiv, hf.fderiv]
  simp [p, Pi.single_apply]

/-- `antiHoloPartial` of a holomorphic coordinate function vanishes. -/
@[simp]
theorem antiHoloPartial_coord {n : ℕ} (r i : Fin n) (y : Fin n → ℂ) :
    antiHoloPartial r (fun z ↦ z i) y = 0 := by
  let p : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
  have hd : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ z i) y := p.differentiableAt
  rw [antiHoloPartial_apply, hd.conjWirtingerDeriv_eq_zero]; rfl

/-- Additivity of `holoPartial`. -/
theorem holoPartial_add {n : ℕ} (r : Fin n) {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    holoPartial r (fun z ↦ f z + g z) y = holoPartial r f y + holoPartial r g y := by
  change TauCeti.wirtingerDeriv (f + g) y (Pi.single r 1) = _
  rw [TauCeti.wirtingerDeriv_add hf hg, add_apply]; rfl

/-- Subtractivity of `holoPartial`. -/
theorem holoPartial_sub {n : ℕ} (r : Fin n) {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    holoPartial r (fun z ↦ f z - g z) y = holoPartial r f y - holoPartial r g y := by
  change TauCeti.wirtingerDeriv (f - g) y (Pi.single r 1) = _
  rw [TauCeti.wirtingerDeriv_sub hf hg, sub_apply]; rfl

/-- Complex scalar homogeneity of `holoPartial`. -/
theorem holoPartial_const_mul {n : ℕ} (r : Fin n) (c : ℂ) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f y) :
    holoPartial r (fun z ↦ c * f z) y = c * holoPartial r f y := by
  have h := TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c) hf (Pi.single r 1)
  have h0 : TauCeti.wirtingerDeriv (fun _ : Fin n → ℂ ↦ c) y (Pi.single r 1) = 0 :=
    holoPartial_const r c y
  simpa [holoPartial_apply, smul_eq_mul, h0] using h

/-- Product rule for `holoPartial`. -/
theorem holoPartial_mul {n : ℕ} (r : Fin n) {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    holoPartial r (fun z ↦ f z * g z) y = holoPartial r f y * g y + f y * holoPartial r g y := by
  simpa [holoPartial_apply, smul_eq_mul, add_comm] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (Pi.single r 1)

/-- For complex-differentiable maps, `holoPartial` agrees with the complex Fréchet derivative. -/
theorem holoPartial_eq_fderiv {n : ℕ} (r : Fin n) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f y) :
    holoPartial r f y = fderiv ℂ f y (Pi.single r 1) := by
  rw [holoPartial_apply, hf.wirtingerDeriv_eq_fderiv]

/-- Regularity drop of `holoPartial` for `ContDiffAt`. -/
theorem contDiffAt_holoPartial {n : ℕ} (r : Fin n) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    {m k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f y) (hmk : m + 1 ≤ k) :
    ContDiffAt ℝ m (holoPartial r f) y := by
  have h (w : Fin n → ℂ) : ContDiffAt ℝ m (fun z ↦ fderiv ℝ f z w) y :=
    (hf.fderiv_right hmk).clm_apply contDiffAt_const
  simp only [holoPartial_def, TauCeti.wirtingerDeriv_apply]
  exact ((h (Pi.single r 1)).sub
    ((h (Complex.I • Pi.single r 1)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

private theorem hasFDerivAt_holoPartial {n : ℕ} (r : Fin n) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) :
    HasFDerivAt (holoPartial r f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) y).flip (Pi.single r 1) -
        Complex.I • (fderiv ℝ (fderiv ℝ f) y).flip (Complex.I • Pi.single r 1))) y := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single r 1) y)).sub
    ((hD.hasFDerivAt.clm_apply
      (hasFDerivAt_const (Complex.I • Pi.single r 1) y)).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [holoPartial_apply, TauCeti.wirtingerDeriv_apply]) |>.congr_fderiv
    (by ext; simp)

/-- Symmetry of mixed second holomorphic Wirtinger partial derivatives. -/
theorem holoPartial_comm {n : ℕ} (r s : Fin n) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f y) :
    holoPartial r (holoPartial s f) y = holoPartial s (holoPartial r f) y := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [holoPartial_apply, holoPartial_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, (hasFDerivAt_holoPartial s hf).fderiv,
    (hasFDerivAt_holoPartial r hf).fderiv]
  set v : Fin n → ℂ := Pi.single r 1
  set w : Fin n → ℂ := Pi.single s 1
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, hsymm.eq v w,
    hsymm.eq (Complex.I • v) w, hsymm.eq v (Complex.I • w),
    hsymm.eq (Complex.I • v) (Complex.I • w)]
  module

/-- Antiholomorphic Wirtinger partial of `conj ∘ f` equals `conj` of `holoPartial f`. -/
theorem antiHoloPartial_conj {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    antiHoloPartial r (fun z ↦ conj (f z)) y = conj (holoPartial r f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have hcomp : fderiv ℝ (fun z ↦ conj (f z)) y =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f y) :=
      (Complex.conjCLE.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
    rw [antiHoloPartial_apply, holoPartial_apply, TauCeti.conjWirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_apply, hcomp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I]
    ring
  · have hnot : ¬DifferentiableAt ℝ (fun z ↦ conj (f z)) y := by
      intro hc
      have hback : DifferentiableAt ℝ (fun z ↦ conj (conj (f z))) y :=
        Complex.conjCLE.differentiableAt.comp y hc
      exact hf (by simpa using hback)
    rw [antiHoloPartial_apply, holoPartial_apply, TauCeti.conjWirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hf]
    simp

/-- For a real-valued function, `antiHoloPartial` is the complex conjugate of `holoPartial`. -/
theorem antiHoloPartial_ofReal_eq_conj_holoPartial {n : ℕ} (r : Fin n) (f : (Fin n → ℂ) → ℝ)
    (y : Fin n → ℂ) :
    antiHoloPartial r (fun z ↦ (f z : ℂ)) y = conj (holoPartial r (fun z ↦ (f z : ℂ)) y) :=
  TauCeti.conjWirtingerDeriv_ofReal_comp_apply f y (Pi.single r 1)

/-- Holomorphic untwisted Gaudin operator without constant term, with denominator
`(t r - t s)⁻¹`. -/
noncomputable def holoGaudinOpNoConst {n : ℕ} (t : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y
    + (y r - y s) * (holoPartial r f y - holoPartial s f y))

/-- Definitional equation for `holoGaudinOpNoConst`. -/
theorem holoGaudinOpNoConst_def {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    holoGaudinOpNoConst t r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (holoPartial r f y - holoPartial s f y)) := by rfl

/-- Pointwise evaluation of `holoGaudinOpNoConst`. -/
theorem holoGaudinOpNoConst_apply {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) :
    holoGaudinOpNoConst t r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (holoPartial r f y - holoPartial s f y)) := by rfl

/-- Holomorphic untwisted Gaudin operator with constant term `+ 1/2` and denominator
`(t s - t r)⁻¹`, matching the paper's preliminary formula verbatim. -/
noncomputable def holoGaudinOp {n : ℕ} (t : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y
    + (y r - y s) * (holoPartial r f y - holoPartial s f y) + (1 / 2 : ℂ) * f y)

/-- Definitional equation for `holoGaudinOp`. -/
theorem holoGaudinOp_def {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    holoGaudinOp t r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (holoPartial r f y - holoPartial s f y) + (1 / 2 : ℂ) * f y) := by rfl

/-- Pointwise evaluation of `holoGaudinOp`. -/
theorem holoGaudinOp_apply {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) :
    holoGaudinOp t r f y = ∑ s ∈ Finset.univ.erase r,
      (t s - t r)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (holoPartial r f y - holoPartial s f y) + (1 / 2 : ℂ) * f y) := by rfl

/-- Antiholomorphic untwisted Gaudin operator `\bar{G}_r`. -/
noncomputable def antiHoloGaudinOp {n : ℕ} (t : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    (conj (t s - t r))⁻¹ * (-(conj (y r - y s)) ^ 2 * antiHoloPartial r (antiHoloPartial s f) y +
      conj (y r - y s) * (antiHoloPartial r f y - antiHoloPartial s f y) + (1 / 2 : ℂ) * f y)

/-- Definitional equation for `antiHoloGaudinOp`. -/
theorem antiHoloGaudinOp_def {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    antiHoloGaudinOp t r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (conj (t s - t r))⁻¹ * (-(conj (y r - y s)) ^ 2 * antiHoloPartial r (antiHoloPartial s f) y
        + conj (y r - y s) * (antiHoloPartial r f y - antiHoloPartial s f y) +
          (1 / 2 : ℂ) * f y) := by rfl

/-- Pointwise evaluation of `antiHoloGaudinOp`. -/
theorem antiHoloGaudinOp_apply {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) :
    antiHoloGaudinOp t r f y = ∑ s ∈ Finset.univ.erase r,
      (conj (t s - t r))⁻¹ * (-(conj (y r - y s)) ^ 2 * antiHoloPartial r (antiHoloPartial s f) y
        + conj (y r - y s) * (antiHoloPartial r f y - antiHoloPartial s f y) +
          (1 / 2 : ℂ) * f y) := by rfl

/-- `antiHoloGaudinOp` intertwines complex conjugation with `holoGaudinOp`. -/
theorem antiHoloGaudinOp_conj {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) :
    antiHoloGaudinOp t r (fun z ↦ conj (f z)) y = conj (holoGaudinOp t r f y) := by
  simp only [antiHoloGaudinOp_apply, holoGaudinOp_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : antiHoloPartial s (fun z ↦ conj (f z)) = fun z ↦ conj (holoPartial s f z) :=
    funext fun z ↦ antiHoloPartial_conj s f z
  rw [h1, antiHoloPartial_conj r (holoPartial s f) y, antiHoloPartial_conj r f y]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_inv₀, map_div₀, map_one, map_ofNat]

/-- For a real-valued function, `antiHoloGaudinOp` is the conjugate of `holoGaudinOp`. -/
theorem antiHoloGaudinOp_ofReal {n : ℕ} (t : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℝ)
    (y : Fin n → ℂ) :
    antiHoloGaudinOp t r (fun z ↦ (f z : ℂ)) y =
      conj (holoGaudinOp t r (fun z ↦ (f z : ℂ)) y) := by
  simpa using antiHoloGaudinOp_conj t r (fun z ↦ (f z : ℂ)) y

/-- Holomorphic twisted Gaudin operator without constant term, matching the paper's computation
with first-order term `(y r - y s) * (μ s * ∂_r - μ r * ∂_s)` (where `μ_i = n_i + 1 = -λ_i`). -/
noncomputable def twistedGaudinOpNoConst {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y
    + (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y))

/-- Definitional equation for `twistedGaudinOpNoConst`. -/
theorem twistedGaudinOpNoConst_def {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) :
    twistedGaudinOpNoConst t μ r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y)) := by rfl

/-- Pointwise evaluation of `twistedGaudinOpNoConst`. -/
theorem twistedGaudinOpNoConst_apply {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    twistedGaudinOpNoConst t μ r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y)) := by rfl

/-- Holomorphic twisted Gaudin operator with constant term `+ (μ r * μ s / 2) * f y`. -/
noncomputable def twistedGaudinOp {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y
    + (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y) + (μ r * μ s / 2) * f y)

/-- Definitional equation for `twistedGaudinOp`. -/
theorem twistedGaudinOp_def {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n) (f : (Fin n → ℂ) → ℂ) :
    twistedGaudinOp t μ r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y) +
        (μ r * μ s / 2) * f y) := by rfl

/-- Pointwise evaluation of `twistedGaudinOp`. -/
theorem twistedGaudinOp_apply {n : ℕ} (t μ : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    twistedGaudinOp t μ r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (μ s * holoPartial r f y - μ r * holoPartial s f y) +
        (μ r * μ s / 2) * f y) := by rfl

/-- Relation between `holoGaudinOp` and `holoGaudinOpNoConst`. -/
theorem holoGaudinOp_eq_noConst_add_const {n : ℕ} (t : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    holoGaudinOp t r f y = -holoGaudinOpNoConst t r f y +
      (∑ s ∈ Finset.univ.erase r, (t s - t r)⁻¹ * (1 / 2 : ℂ)) * f y := by
  simp only [holoGaudinOp_apply, holoGaudinOpNoConst_apply, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : (t s - t r)⁻¹ = -((t r - t s)⁻¹) := by rw [← inv_neg]; congr 1; ring
  rw [hneg]; ring

/-- Specialization of `twistedGaudinOp` at `μ = 1` recovers `-holoGaudinOp`. -/
theorem holoGaudinOp_eq_neg_twistedGaudinOp {n : ℕ} (t : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    holoGaudinOp t r f y = -twistedGaudinOp t (fun _ ↦ 1) r f y := by
  simp only [holoGaudinOp_apply, twistedGaudinOp_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : (t s - t r)⁻¹ = -((t r - t s)⁻¹) := by rw [← inv_neg]; congr 1; ring
  rw [hneg]; ring

/-- Literal twisted Gaudin formula written at the start of the paper's twisted-generalization
subsection, with first-order term `(y r - y s) * (lam r * ∂_r - lam s * ∂_s)`. -/
noncomputable def paperL547TwistedGaudinOp {n : ℕ} (t lam : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y
    + (y r - y s) * (lam r * holoPartial r f y - lam s * holoPartial s f y) +
      (lam r * lam s / 2) * f y)

/-- Definitional equation for `paperL547TwistedGaudinOp`. -/
theorem paperL547TwistedGaudinOp_def {n : ℕ} (t lam : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) :
    paperL547TwistedGaudinOp t lam r f = fun y ↦ ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (lam r * holoPartial r f y - lam s * holoPartial s f y) +
        (lam r * lam s / 2) * f y) := by rfl

/-- Pointwise evaluation of `paperL547TwistedGaudinOp`. -/
theorem paperL547TwistedGaudinOp_apply {n : ℕ} (t lam : Fin n → ℂ) (r : Fin n)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    paperL547TwistedGaudinOp t lam r f y = ∑ s ∈ Finset.univ.erase r,
      (t r - t s)⁻¹ * (-(y r - y s) ^ 2 * holoPartial r (holoPartial s f) y +
        (y r - y s) * (lam r * holoPartial r f y - lam s * holoPartial s f y) +
        (lam r * lam s / 2) * f y) := by rfl

end

/-! ## Section 4: Commutativity of Gaudin Operators and L547 Counterexample -/

section CommutativityHelpers

/-- Abstract local differential calculus on `Fin n → 𝕜` supporting coordinate partials `D r`
and regularity predicate `Reg k`. -/
private structure PartialCalc (𝕜 : Type*) [Field 𝕜] (n : ℕ)
    [TopologicalSpace (Fin n → 𝕜)] where
  D : Fin n → ((Fin n → 𝕜) → 𝕜) → (Fin n → 𝕜) → 𝕜
  Reg : ℕ → ((Fin n → 𝕜) → 𝕜) → (Fin n → 𝕜) → Prop
  reg_mono : ∀ {k m f y}, k ≤ m → Reg m f y → Reg k f y
  reg_eventually : ∀ {k f y}, Reg k f y → ∀ᶠ z in nhds y, Reg k f z
  reg_const : ∀ k c y, Reg k (fun _ ↦ c) y
  reg_coord : ∀ k i y, Reg k (fun z ↦ z i) y
  reg_add : ∀ {k f g y}, Reg k f y → Reg k g y → Reg k (fun z ↦ f z + g z) y
  reg_sub : ∀ {k f g y}, Reg k f y → Reg k g y → Reg k (fun z ↦ f z - g z) y
  reg_neg : ∀ {k f y}, Reg k f y → Reg k (fun z ↦ -f z) y
  reg_mul : ∀ {k f g y}, Reg k f y → Reg k g y → Reg k (fun z ↦ f z * g z) y
  reg_D : ∀ {k r f y}, Reg (k + 1) f y → Reg k (D r f) y
  D_congr : ∀ {r f g y}, f =ᶠ[nhds y] g → D r f y = D r g y
  D_const : ∀ r c y, D r (fun _ ↦ c) y = 0
  D_coord : ∀ r i y, D r (fun z ↦ z i) y = if i = r then 1 else 0
  D_add : ∀ {r f g y}, Reg 1 f y → Reg 1 g y →
    D r (fun z ↦ f z + g z) y = D r f y + D r g y
  D_sub : ∀ {r f g y}, Reg 1 f y → Reg 1 g y →
    D r (fun z ↦ f z - g z) y = D r f y - D r g y
  D_mul : ∀ {r f g y}, Reg 1 f y → Reg 1 g y →
    D r (fun z ↦ f z * g z) y = D r f y * g y + f y * D r g y
  D_comm : ∀ {r s f y}, Reg 2 f y → D r (D s f) y = D s (D r f) y

section AbstractGaudin

variable {𝕜 : Type*} [Field 𝕜] {n : ℕ} [TopologicalSpace (Fin n → 𝕜)]
variable (C : PartialCalc 𝕜 n)

private lemma reg_const_mul {k : ℕ} (c : 𝕜) {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜}
    (hf : C.Reg k f y) : C.Reg k (fun z ↦ c * f z) y :=
  C.reg_mul (C.reg_const k c y) hf

private lemma D_const_mul (r : Fin n) (c : 𝕜) {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜}
    (hf : C.Reg 1 f y) : C.D r (fun z ↦ c * f z) y = c * C.D r f y := by
  rw [C.D_mul (C.reg_const 1 c y) hf, C.D_const]; ring

private lemma reg_sum {ι : Type*} (s : Finset ι) {k : ℕ} {F : ι → (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hF : ∀ a ∈ s, C.Reg k (F a) y) :
    C.Reg k (fun z ↦ ∑ a ∈ s, F a z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.reg_const k 0 y
  | insert a s ha ih =>
    have hEq : (fun z ↦ ∑ b ∈ insert a s, F b z) = fun z ↦ F a z + ∑ b ∈ s, F b z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hEq]
    exact C.reg_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma reg_diff {m : ℕ} (a b : Fin n) (y : Fin n → 𝕜) :
    C.Reg m (fun z ↦ z a - z b) y :=
  C.reg_sub (C.reg_coord m a y) (C.reg_coord m b y)

private lemma reg_neg_sq_diff {m : ℕ} (a b : Fin n) (y : Fin n → 𝕜) :
    C.Reg m (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) y := by
  have hEq : (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) =
      fun z ↦ -((z a - z b) * (z a - z b)) := funext fun z ↦ by ring
  rw [hEq]
  exact C.reg_neg (C.reg_mul (reg_diff C a b y) (reg_diff C a b y))

private lemma D_diff (r a b : Fin n) (y : Fin n → 𝕜) :
    C.D r (fun z ↦ z a - z b) y = (if a = r then 1 else 0) - (if b = r then 1 else 0) := by
  rw [C.D_sub (C.reg_coord 1 a y) (C.reg_coord 1 b y), C.D_coord, C.D_coord]

private lemma D_neg_sq_diff (r a b : Fin n) (y : Fin n → 𝕜) :
    C.D r (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) y =
      -2 * (y a - y b) * ((if a = r then 1 else 0) - (if b = r then 1 else 0)) := by
  have hEq : (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) =
      fun z ↦ (-1 : 𝕜) * ((z a - z b) * (z a - z b)) := funext fun z ↦ by ring
  rw [hEq, D_const_mul C r (-1) (C.reg_mul (reg_diff C a b y) (reg_diff C a b y)),
    C.D_mul (reg_diff C a b y) (reg_diff C a b y), D_diff]
  ring

private lemma D2_neg_sq_diff (q r a b : Fin n) (y : Fin n → 𝕜) :
    C.D q (fun z ↦ C.D r (fun w : Fin n → 𝕜 ↦ -((w a - w b) ^ 2)) z) y =
      -2 * ((if a = q then 1 else 0) - (if b = q then 1 else 0)) *
        ((if a = r then 1 else 0) - (if b = r then 1 else 0)) := by
  have hEq : (fun z ↦ C.D r (fun w : Fin n → 𝕜 ↦ -((w a - w b) ^ 2)) z) =ᶠ[nhds y]
      fun z ↦ (-2 * ((if a = r then (1 : 𝕜) else 0) - (if b = r then 1 else 0))) * (z a - z b) :=
    Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [D_neg_sq_diff]; ring
  rw [C.D_congr hEq, D_const_mul C q _ (reg_diff C a b y), D_diff]
  ring

/-- The site-`(i, k)` Gaudin numerator `Ω_{ik}`. -/
private def casimirOp (μ : Fin n → 𝕜) (i k : Fin n) (f : (Fin n → 𝕜) → 𝕜) (y : Fin n → 𝕜) : 𝕜 :=
  -(y i - y k) ^ 2 * C.D i (C.D k f) y +
    (y i - y k) * (μ k * C.D i f y - μ i * C.D k f y) + (μ i * μ k / 2) * f y

private lemma reg_casimirOp (μ : Fin n → 𝕜) (i k : Fin n) {m : ℕ} {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg (m + 2) f y) :
    C.Reg m (casimirOp C μ i k f) y :=
  C.reg_add (C.reg_add (C.reg_mul (reg_neg_sq_diff C i k y) (C.reg_D (C.reg_D hf)))
    (C.reg_mul (reg_diff C i k y) (C.reg_sub
      (reg_const_mul C (μ k) (C.reg_mono (Nat.le_succ m) (C.reg_D hf)))
      (reg_const_mul C (μ i) (C.reg_mono (Nat.le_succ m) (C.reg_D hf))))))
    (reg_const_mul C (μ i * μ k / 2) (C.reg_mono (Nat.le_add_right m 2) hf))

private lemma casimirOp_congr (μ : Fin n → 𝕜) (i k : Fin n) {f g : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (h : f =ᶠ[nhds y] g) :
    casimirOp C μ i k f y = casimirOp C μ i k g y := by
  have hDk : C.D k f =ᶠ[nhds y] C.D k g :=
    (eventually_eventuallyEq_nhds.mpr h).mono fun z hz ↦ C.D_congr hz
  simp only [casimirOp, C.D_congr h, C.D_congr hDk, h.self_of_nhds]

private lemma casimirOp_add (μ : Fin n → 𝕜) (i k : Fin n) {f g : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 2 f y) (hg : C.Reg 2 g y) :
    casimirOp C μ i k (fun z ↦ f z + g z) y = casimirOp C μ i k f y + casimirOp C μ i k g y := by
  have hf1 : C.Reg 1 f y := C.reg_mono (by decide) hf
  have hg1 : C.Reg 1 g y := C.reg_mono (by decide) hg
  have hDkeq : C.D k (fun z ↦ f z + g z) =ᶠ[nhds y] fun z ↦ C.D k f z + C.D k g z :=
    ((C.reg_eventually hf1).and (C.reg_eventually hg1)).mono fun z ⟨h1, h2⟩ ↦ C.D_add h1 h2
  simp only [casimirOp, C.D_add hf1 hg1, C.D_congr hDkeq, C.D_add (C.reg_D hf) (C.reg_D hg)]
  ring

private lemma casimirOp_const_mul (μ : Fin n → 𝕜) (i k : Fin n) (c : 𝕜) {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 2 f y) :
    casimirOp C μ i k (fun z ↦ c * f z) y = c * casimirOp C μ i k f y := by
  have hf1 : C.Reg 1 f y := C.reg_mono (by decide) hf
  have hDkeq : C.D k (fun z ↦ c * f z) =ᶠ[nhds y] fun z ↦ c * C.D k f z :=
    (C.reg_eventually hf1).mono fun z hz ↦ D_const_mul C k c hz
  simp only [casimirOp, D_const_mul C _ c hf1, C.D_congr hDkeq, D_const_mul C i c (C.reg_D hf)]
  ring

private lemma casimirOp_sum {ι : Type*} (s : Finset ι) (μ : Fin n → 𝕜) (i k : Fin n)
    {F : ι → (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hF : ∀ a ∈ s, C.Reg 2 (F a) y) :
    casimirOp C μ i k (fun z ↦ ∑ a ∈ s, F a z) y = ∑ a ∈ s, casimirOp C μ i k (F a) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Fin n → 𝕜 ↦ (0 : 𝕜)) = fun z ↦ ∑ a ∈ (∅ : Finset ι), F a z := by
      ext; simp
    rw [← h0, Finset.sum_empty]
    have hD0 : C.D k (fun _ : Fin n → 𝕜 ↦ (0 : 𝕜)) = fun _ ↦ 0 := funext fun z ↦ C.D_const k 0 z
    simp [casimirOp, hD0, C.D_const]
  | insert a s ha ih =>
    have hEq : (fun z ↦ ∑ b ∈ insert a s, F b z) = fun z ↦ F a z + ∑ b ∈ s, F b z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha, casimirOp_add C μ i k (hF a (Finset.mem_insert_self a s))
      (reg_sum C s fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]

private lemma casimirOp_symm (μ : Fin n → 𝕜) (i k : Fin n) {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜}
    (hf : C.Reg 2 f y) : casimirOp C μ i k f y = casimirOp C μ k i f y := by
  simp only [casimirOp, C.D_comm hf]; ring

private lemma D_casimirOp (μ : Fin n → 𝕜) (r a b : Fin n) {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 3 f y) :
    C.D r (casimirOp C μ a b f) y =
      C.D r (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) y * C.D a (C.D b f) y +
      -(y a - y b) ^ 2 * C.D r (C.D a (C.D b f)) y +
      C.D r (fun z ↦ z a - z b) y * (μ b * C.D a f y - μ a * C.D b f y) +
      (y a - y b) * (μ b * C.D r (C.D a f) y - μ a * C.D r (C.D b f) y) +
      (μ a * μ b / 2) * C.D r f y := by
  have hf1 : C.Reg 1 f y := C.reg_mono (by decide) hf
  have hDa : C.Reg 1 (C.D a f) y := C.reg_mono (by decide) (C.reg_D hf)
  have hDb : C.Reg 1 (C.D b f) y := C.reg_mono (by decide) (C.reg_D hf)
  have hDab : C.Reg 1 (C.D a (C.D b f)) y := C.reg_D (C.reg_D hf)
  have hlin : C.Reg 1 (fun z ↦ μ b * C.D a f z - μ a * C.D b f z) y :=
    C.reg_sub (reg_const_mul C (μ b) hDa) (reg_const_mul C (μ a) hDb)
  change C.D r (fun z ↦ -(z a - z b) ^ 2 * C.D a (C.D b f) z +
    (z a - z b) * (μ b * C.D a f z - μ a * C.D b f z) + (μ a * μ b / 2) * f z) y = _
  rw [C.D_add (C.reg_add (C.reg_mul (reg_neg_sq_diff C a b y) hDab)
      (C.reg_mul (reg_diff C a b y) hlin)) (reg_const_mul C _ hf1),
    C.D_add (C.reg_mul (reg_neg_sq_diff C a b y) hDab) (C.reg_mul (reg_diff C a b y) hlin),
    C.D_mul (reg_neg_sq_diff C a b y) hDab, C.D_mul (reg_diff C a b y) hlin,
    C.D_sub (reg_const_mul C (μ b) hDa) (reg_const_mul C (μ a) hDb),
    D_const_mul C r (μ b) hDa, D_const_mul C r (μ a) hDb, D_const_mul C r (μ a * μ b / 2) hf1]
  ring

private lemma D2_casimirOp (μ : Fin n → 𝕜) (q r a b : Fin n) {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    C.D q (C.D r (casimirOp C μ a b f)) y =
      C.D q (fun z ↦ C.D r (fun w : Fin n → 𝕜 ↦ -((w a - w b) ^ 2)) z) y * C.D a (C.D b f) y +
      C.D r (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) y * C.D q (C.D a (C.D b f)) y +
      C.D q (fun z : Fin n → 𝕜 ↦ -((z a - z b) ^ 2)) y * C.D r (C.D a (C.D b f)) y +
      -(y a - y b) ^ 2 * C.D q (C.D r (C.D a (C.D b f))) y +
      C.D r (fun z ↦ z a - z b) y * (μ b * C.D q (C.D a f) y - μ a * C.D q (C.D b f) y) +
      C.D q (fun z ↦ z a - z b) y * (μ b * C.D r (C.D a f) y - μ a * C.D r (C.D b f) y) +
      (y a - y b) * (μ b * C.D q (C.D r (C.D a f)) y - μ a * C.D q (C.D r (C.D b f)) y) +
      (μ a * μ b / 2) * C.D q (C.D r f) y := by
  have hEq : C.D r (casimirOp C μ a b f) =ᶠ[nhds y] fun z ↦
      C.D r (fun w : Fin n → 𝕜 ↦ -((w a - w b) ^ 2)) z * C.D a (C.D b f) z +
      -(z a - z b) ^ 2 * C.D r (C.D a (C.D b f)) z +
      C.D r (fun w ↦ w a - w b) z * (μ b * C.D a f z - μ a * C.D b f z) +
      (z a - z b) * (μ b * C.D r (C.D a f) z - μ a * C.D r (C.D b f) z) +
      (μ a * μ b / 2) * C.D r f z :=
    (C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ D_casimirOp C μ r a b hz
  rw [C.D_congr hEq]
  have hDa2 : C.Reg 2 (C.D a f) y := C.reg_mono (by decide) (C.reg_D hf)
  have hDb2 : C.Reg 2 (C.D b f) y := C.reg_mono (by decide) (C.reg_D hf)
  have hDr1 : C.Reg 1 (C.D r f) y := C.reg_mono (by decide) (C.reg_D hf)
  have hDab2 : C.Reg 2 (C.D a (C.D b f)) y := C.reg_D (C.reg_D hf)
  have hDab1 : C.Reg 1 (C.D a (C.D b f)) y := C.reg_mono (by decide) hDab2
  have hDrab1 : C.Reg 1 (C.D r (C.D a (C.D b f))) y := C.reg_D hDab2
  have hDra1 : C.Reg 1 (C.D r (C.D a f)) y := C.reg_D hDa2
  have hDrb1 : C.Reg 1 (C.D r (C.D b f)) y := C.reg_D hDb2
  have hDrsq : C.Reg 1 (fun z ↦ C.D r (fun w : Fin n → 𝕜 ↦ -((w a - w b) ^ 2)) z) y :=
    C.reg_D (reg_neg_sq_diff C a b y)
  have hDrd : C.Reg 1 (fun z ↦ C.D r (fun w ↦ w a - w b) z) y := C.reg_D (reg_diff C a b y)
  have hDrd0 : C.D q (fun z ↦ C.D r (fun w ↦ w a - w b) z) y = 0 := by
    have hC : (fun z ↦ C.D r (fun w ↦ w a - w b) z) =
        fun _ ↦ ((if a = r then (1 : 𝕜) else 0) - (if b = r then 1 else 0)) :=
      funext fun z ↦ D_diff C r a b z
    rw [hC, C.D_const]
  have hlin1 : C.Reg 1 (fun z ↦ μ b * C.D a f z - μ a * C.D b f z) y :=
    C.reg_sub (reg_const_mul C (μ b) (C.reg_mono (by decide) hDa2))
      (reg_const_mul C (μ a) (C.reg_mono (by decide) hDb2))
  have hlin2 : C.Reg 1 (fun z ↦ μ b * C.D r (C.D a f) z - μ a * C.D r (C.D b f) z) y :=
    C.reg_sub (reg_const_mul C (μ b) hDra1) (reg_const_mul C (μ a) hDrb1)
  have rT1 := C.reg_mul hDrsq hDab1
  have rT2 := C.reg_mul (reg_neg_sq_diff C a b y) hDrab1
  have rT3 := C.reg_mul hDrd hlin1
  have rT4 := C.reg_mul (reg_diff C a b y) hlin2
  have rT5 := reg_const_mul C (μ a * μ b / 2) hDr1
  rw [C.D_add (C.reg_add (C.reg_add (C.reg_add rT1 rT2) rT3) rT4) rT5,
    C.D_add (C.reg_add (C.reg_add rT1 rT2) rT3) rT4, C.D_add (C.reg_add rT1 rT2) rT3,
    C.D_add rT1 rT2, C.D_mul hDrsq hDab1, C.D_mul (reg_neg_sq_diff C a b y) hDrab1,
    C.D_mul hDrd hlin1, hDrd0,
    C.D_sub (reg_const_mul C (μ b) (C.reg_mono (by decide) hDa2))
      (reg_const_mul C (μ a) (C.reg_mono (by decide) hDb2)),
    D_const_mul C q (μ b) (C.reg_mono (by decide) hDa2),
    D_const_mul C q (μ a) (C.reg_mono (by decide) hDb2), C.D_mul (reg_diff C a b y) hlin2,
    C.D_sub (reg_const_mul C (μ b) hDra1) (reg_const_mul C (μ a) hDrb1),
    D_const_mul C q (μ b) hDra1, D_const_mul C q (μ a) hDrb1,
    D_const_mul C q (μ a * μ b / 2) hDr1]
  ring

private lemma casimirOp_comp (μ : Fin n → 𝕜) (p q a b : Fin n) {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    casimirOp C μ p q (casimirOp C μ a b f) y =
      -(y p - y q) ^ 2 * (
        -2 * ((if a = p then 1 else 0) - (if b = p then 1 else 0)) *
          ((if a = q then 1 else 0) - (if b = q then 1 else 0)) * C.D a (C.D b f) y +
        -2 * (y a - y b) * ((if a = q then 1 else 0) - (if b = q then 1 else 0)) *
          C.D p (C.D a (C.D b f)) y +
        -2 * (y a - y b) * ((if a = p then 1 else 0) - (if b = p then 1 else 0)) *
          C.D q (C.D a (C.D b f)) y +
        -(y a - y b) ^ 2 * C.D p (C.D q (C.D a (C.D b f))) y +
        ((if a = q then 1 else 0) - (if b = q then 1 else 0)) *
          (μ b * C.D p (C.D a f) y - μ a * C.D p (C.D b f) y) +
        ((if a = p then 1 else 0) - (if b = p then 1 else 0)) *
          (μ b * C.D q (C.D a f) y - μ a * C.D q (C.D b f) y) +
        (y a - y b) * (μ b * C.D p (C.D q (C.D a f)) y - μ a * C.D p (C.D q (C.D b f)) y) +
        (μ a * μ b / 2) * C.D p (C.D q f) y) +
      (y p - y q) * (μ q * (
        -2 * (y a - y b) * ((if a = p then 1 else 0) - (if b = p then 1 else 0)) *
          C.D a (C.D b f) y +
        -(y a - y b) ^ 2 * C.D p (C.D a (C.D b f)) y +
        ((if a = p then 1 else 0) - (if b = p then 1 else 0)) *
          (μ b * C.D a f y - μ a * C.D b f y) +
        (y a - y b) * (μ b * C.D p (C.D a f) y - μ a * C.D p (C.D b f) y) +
        (μ a * μ b / 2) * C.D p f y) -
        μ p * (
        -2 * (y a - y b) * ((if a = q then 1 else 0) - (if b = q then 1 else 0)) *
          C.D a (C.D b f) y +
        -(y a - y b) ^ 2 * C.D q (C.D a (C.D b f)) y +
        ((if a = q then 1 else 0) - (if b = q then 1 else 0)) *
          (μ b * C.D a f y - μ a * C.D b f y) +
        (y a - y b) * (μ b * C.D q (C.D a f) y - μ a * C.D q (C.D b f) y) +
        (μ a * μ b / 2) * C.D q f y)) +
      (μ p * μ q / 2) * casimirOp C μ a b f y := by
  have hf3 : C.Reg 3 f y := C.reg_mono (by decide) hf
  conv_lhs => rw [casimirOp]
  rw [D2_casimirOp C μ p q a b hf, D_casimirOp C μ p a b hf3, D_casimirOp C μ q a b hf3,
    D2_neg_sq_diff, D_neg_sq_diff, D_neg_sq_diff, D_diff, D_diff]

private lemma D3_swap12 {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 3 f y) (a b c : Fin n) :
    C.D a (C.D b (C.D c f)) y = C.D b (C.D a (C.D c f)) y := C.D_comm (C.reg_D hf)

private lemma D3_swap23 {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 3 f y) (a b c : Fin n) :
    C.D a (C.D b (C.D c f)) y = C.D a (C.D c (C.D b f)) y :=
  C.D_congr ((C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ C.D_comm hz)

private lemma D4_swap12 {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y)
    (a b c d : Fin n) :
    C.D a (C.D b (C.D c (C.D d f))) y = C.D b (C.D a (C.D c (C.D d f))) y :=
  C.D_comm (C.reg_D (C.reg_D hf))

private lemma D4_swap23 {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y)
    (a b c d : Fin n) :
    C.D a (C.D b (C.D c (C.D d f))) y = C.D a (C.D c (C.D b (C.D d f))) y :=
  C.D_congr ((C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ C.D_comm (C.reg_D hz))

private lemma D4_swap34 {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y)
    (a b c d : Fin n) :
    C.D a (C.D b (C.D c (C.D d f))) y = C.D a (C.D b (C.D d (C.D c f))) y :=
  C.D_congr ((C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ D3_swap23 C hz b c d)

private lemma casimirOp_comm_disjoint (μ : Fin n → 𝕜) {i j k l : Fin n}
    (hij : i ≠ j) (hil : i ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) {f : (Fin n → 𝕜) → 𝕜}
    {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    casimirOp C μ i k (casimirOp C μ j l f) y = casimirOp C μ j l (casimirOp C μ i k f) y := by
  have hf3 : C.Reg 3 f y := C.reg_mono (by decide) hf
  have hf2 : C.Reg 2 f y := C.reg_mono (by decide) hf
  rw [casimirOp_comp C μ i k j l hf, casimirOp_comp C μ j l i k hf]
  simp only [Ne.symm hij, Ne.symm hil, Ne.symm hkj, Ne.symm hkl, hij, hil, hkj, hkl,
    ite_false, sub_self, mul_zero, zero_mul, add_zero, zero_add]
  have h4 : C.D i (C.D k (C.D j (C.D l f))) y = C.D j (C.D l (C.D i (C.D k f))) y := by
    rw [D4_swap12 C hf i k j l, D4_swap23 C hf k i j l, D4_swap12 C hf k j i l,
      D4_swap34 C hf j k i l, D4_swap23 C hf j k l i, D4_swap34 C hf j l k i]
  have h1 : C.D i (C.D k (C.D j f)) y = C.D j (C.D i (C.D k f)) y := by
    rw [D3_swap23 C hf3 i k j, D3_swap12 C hf3 i j k, D3_swap23 C hf3 j i k]
  have h2 : C.D i (C.D k (C.D l f)) y = C.D l (C.D i (C.D k f)) y := by
    rw [D3_swap23 C hf3 i k l, D3_swap12 C hf3 i l k, D3_swap23 C hf3 l i k]
  have h3 : C.D j (C.D l (C.D i f)) y = C.D i (C.D j (C.D l f)) y := by
    rw [D3_swap23 C hf3 j l i, D3_swap12 C hf3 j i l, D3_swap23 C hf3 i j l]
  have h5 : C.D j (C.D l (C.D k f)) y = C.D k (C.D j (C.D l f)) y := by
    rw [D3_swap23 C hf3 j l k, D3_swap12 C hf3 j k l, D3_swap23 C hf3 k j l]
  have cji : C.D j (C.D i f) y = C.D i (C.D j f) y := C.D_comm hf2
  have cli : C.D l (C.D i f) y = C.D i (C.D l f) y := C.D_comm hf2
  have cjk : C.D j (C.D k f) y = C.D k (C.D j f) y := C.D_comm hf2
  have clk : C.D l (C.D k f) y = C.D k (C.D l f) y := C.D_comm hf2
  rw [h4, h1, h2, h3, h5, cji, cli, cjk, clk]
  simp only [casimirOp]; ring

private lemma casimirOp_ibr (μ : Fin n → 𝕜) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    casimirOp C μ i j (fun z ↦ casimirOp C μ i k f z + casimirOp C μ j k f z) y =
      casimirOp C μ i k (casimirOp C μ i j f) y + casimirOp C μ j k (casimirOp C μ i j f) y := by
  have hf3 : C.Reg 3 f y := C.reg_mono (by decide) hf
  have hf2 : C.Reg 2 f y := C.reg_mono (by decide) hf
  rw [casimirOp_add C μ i j (reg_casimirOp C μ i k hf) (reg_casimirOp C μ j k hf),
    casimirOp_comp C μ i j i k hf, casimirOp_comp C μ i j j k hf,
    casimirOp_comp C μ i k i j hf, casimirOp_comp C μ j k i j hf]
  simp only [ite_true, hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk, ite_false]
  have c2ji : C.D j (C.D i f) y = C.D i (C.D j f) y := C.D_comm hf2
  have c2ki : C.D k (C.D i f) y = C.D i (C.D k f) y := C.D_comm hf2
  have c2kj : C.D k (C.D j f) y = C.D j (C.D k f) y := C.D_comm hf2
  have c3ikj : C.D i (C.D k (C.D j f)) y = C.D i (C.D j (C.D k f)) y := D3_swap23 C hf3 i k j
  have c3kij : C.D k (C.D i (C.D j f)) y = C.D i (C.D j (C.D k f)) y := by
    rw [D3_swap12 C hf3 k i j, c3ikj]
  have c3jki : C.D j (C.D k (C.D i f)) y = C.D i (C.D j (C.D k f)) y := by
    rw [D3_swap23 C hf3 j k i, D3_swap12 C hf3 j i k]
  have c3jik : C.D j (C.D i (C.D k f)) y = C.D i (C.D j (C.D k f)) y := D3_swap12 C hf3 j i k
  have c3iik : C.D i (C.D k (C.D i f)) y = C.D i (C.D i (C.D k f)) y :=
    (D3_swap23 C hf3 i i k).symm
  have c3jjk : C.D j (C.D k (C.D j f)) y = C.D j (C.D j (C.D k f)) y :=
    (D3_swap23 C hf3 j j k).symm
  have c3iij : C.D i (C.D j (C.D i f)) y = C.D i (C.D i (C.D j f)) y :=
    (D3_swap23 C hf3 i i j).symm
  have c3jji : C.D j (C.D i (C.D j f)) y = C.D i (C.D j (C.D j f)) y := D3_swap12 C hf3 j i j
  have c4a : C.D i (C.D j (C.D i (C.D k f))) y = C.D i (C.D i (C.D j (C.D k f))) y :=
    (D4_swap23 C hf i i j k).symm
  have c4b : C.D i (C.D k (C.D i (C.D j f))) y = C.D i (C.D i (C.D j (C.D k f))) y := by
    rw [D4_swap23 C hf i k i j, D4_swap34 C hf i i k j]
  have c4c : C.D j (C.D k (C.D i (C.D j f))) y = C.D i (C.D j (C.D j (C.D k f))) y := by
    rw [D4_swap23 C hf j k i j, D4_swap12 C hf j i k j, D4_swap34 C hf i j k j,
      D4_swap23 C hf i j j k]
  rw [c4a, c4b, c4c, c3ikj, c3kij, c3jki, c3jik, c3iik, c3jjk, c3iij, c3jji, c2ji, c2ki, c2kj]
  simp only [casimirOp]; ring

private def abstractGaudin (t μ : Fin n → 𝕜) (i : Fin n) (f : (Fin n → 𝕜) → 𝕜)
    (y : Fin n → 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.univ.erase i, (t i - t k)⁻¹ * casimirOp C μ i k f y

private theorem abstractGaudin_comm {t : Fin n → 𝕜} (ht : Function.Injective t) (μ : Fin n → 𝕜)
    (i j : Fin n) {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    abstractGaudin C t μ i (abstractGaudin C t μ j f) y =
      abstractGaudin C t μ j (abstractGaudin C t μ i f) y := by
  by_cases hij : i = j
  · subst hij; rfl
  have hji : j ≠ i := Ne.symm hij
  have hL : abstractGaudin C t μ i (abstractGaudin C t μ j f) y =
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j,
        (t i - t k)⁻¹ * (t j - t l)⁻¹ * casimirOp C μ i k (casimirOp C μ j l f) y := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : (fun z ↦ ∑ l ∈ Finset.univ.erase j, (t j - t l)⁻¹ * casimirOp C μ j l f z) =
        abstractGaudin C t μ j f := rfl
    rw [← hsum, casimirOp_sum C (Finset.univ.erase j) μ i k
      (fun l _ ↦ reg_const_mul C _ (reg_casimirOp C μ j l hf)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [casimirOp_const_mul C μ i k _ (reg_casimirOp C μ j l hf)]; ring
  have hR : abstractGaudin C t μ j (abstractGaudin C t μ i f) y =
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j,
        (t i - t k)⁻¹ * (t j - t l)⁻¹ * casimirOp C μ j l (casimirOp C μ i k f) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsum : (fun z ↦ ∑ k ∈ Finset.univ.erase i, (t i - t k)⁻¹ * casimirOp C μ i k f z) =
        abstractGaudin C t μ i f := rfl
    rw [← hsum, casimirOp_sum C (Finset.univ.erase i) μ j l
      (fun k _ ↦ reg_const_mul C _ (reg_casimirOp C μ i k hf)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [casimirOp_const_mul C μ j l _ (reg_casimirOp C μ i k hf)]; ring
  apply sub_eq_zero.mp
  rw [hL, hR, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  set S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hS_eq : (Finset.univ.erase j).erase i = S := Finset.erase_right_comm
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hkj_split : ∑ l ∈ Finset.univ.erase j,
      (t i - t j)⁻¹ * (t j - t l)⁻¹ *
        (casimirOp C μ i j (casimirOp C μ j l f) y - casimirOp C μ j l (casimirOp C μ i j f) y) =
      ∑ l ∈ S, (t i - t j)⁻¹ * (t j - t l)⁻¹ *
        (casimirOp C μ i j (casimirOp C μ j l f) y -
          casimirOp C μ j l (casimirOp C μ i j f) y) := by
    rw [← Finset.add_sum_erase _ _ hi_mem, hS_eq]
    have hsym : casimirOp C μ j i f =ᶠ[nhds y] casimirOp C μ i j f :=
      (C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ casimirOp_symm C μ j i hz
    rw [casimirOp_congr C μ i j hsym, casimirOp_symm C μ j i (reg_casimirOp C μ i j hf),
      sub_self, mul_zero, zero_add]
  have hrest_split : ∀ k ∈ S, ∑ l ∈ Finset.univ.erase j,
      (t i - t k)⁻¹ * (t j - t l)⁻¹ *
        (casimirOp C μ i k (casimirOp C μ j l f) y - casimirOp C μ j l (casimirOp C μ i k f) y) =
      (t i - t k)⁻¹ * (t j - t i)⁻¹ *
        (casimirOp C μ i k (casimirOp C μ j i f) y - casimirOp C μ j i (casimirOp C μ i k f) y) +
      (t i - t k)⁻¹ * (t j - t k)⁻¹ *
        (casimirOp C μ i k (casimirOp C μ j k f) y -
          casimirOp C μ j k (casimirOp C μ i k f) y) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    rw [← Finset.add_sum_erase _ _ hi_mem, hS_eq]
    congr 1
    rw [Finset.sum_eq_single k]
    · intro l hl hlk
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      rw [casimirOp_comm_disjoint C μ hij (Ne.symm hli) hkj (Ne.symm hlk) hf, sub_self, mul_zero]
    · intro hnot; exact (hnot hk).elim
  rw [hkj_split, Finset.sum_congr rfl hrest_split, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hik : i ≠ k := Ne.symm hki
  have hjk : j ≠ k := Ne.symm hkj
  have hji_eq : casimirOp C μ i k (casimirOp C μ j i f) y -
      casimirOp C μ j i (casimirOp C μ i k f) y =
      -(casimirOp C μ i j (casimirOp C μ i k f) y -
        casimirOp C μ i k (casimirOp C μ i j f) y) := by
    have hsym : casimirOp C μ j i f =ᶠ[nhds y] casimirOp C μ i j f :=
      (C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ casimirOp_symm C μ j i hz
    rw [casimirOp_congr C μ i k hsym, casimirOp_symm C μ j i (reg_casimirOp C μ i k hf)]; ring
  have hibr1 := casimirOp_ibr C μ hij hik hjk hf
  rw [casimirOp_add C μ i j (reg_casimirOp C μ i k hf) (reg_casimirOp C μ j k hf)] at hibr1
  have hibr2 := casimirOp_ibr C μ hik hij hkj hf
  rw [casimirOp_add C μ i k (reg_casimirOp C μ i j hf) (reg_casimirOp C μ k j hf)] at hibr2
  have hkj_sym : casimirOp C μ k j f =ᶠ[nhds y] casimirOp C μ j k f :=
    (C.reg_eventually (C.reg_mono (by decide) hf)).mono fun z hz ↦ casimirOp_symm C μ k j hz
  rw [casimirOp_congr C μ i k hkj_sym,
    casimirOp_symm C μ k j (reg_casimirOp C μ i k hf)] at hibr2
  set A : 𝕜 := casimirOp C μ i j (casimirOp C μ i k f) y -
    casimirOp C μ i k (casimirOp C μ i j f) y
  have hB : casimirOp C μ i j (casimirOp C μ j k f) y -
      casimirOp C μ j k (casimirOp C μ i j f) y = -A := by
    dsimp only [A]; linear_combination hibr1
  have hC : casimirOp C μ i k (casimirOp C μ j k f) y -
      casimirOp C μ j k (casimirOp C μ i k f) y = A := by dsimp only [A]; linear_combination hibr2
  rw [hji_eq, hB, hC]
  have htij : t i - t j ≠ 0 := sub_ne_zero.mpr (ht.ne hij)
  have htji : t j - t i ≠ 0 := sub_ne_zero.mpr (ht.ne hji)
  have htik : t i - t k ≠ 0 := sub_ne_zero.mpr (ht.ne hik)
  have htjk : t j - t k ≠ 0 := sub_ne_zero.mpr (ht.ne hjk)
  field_simp [htij, htji, htik, htjk]; ring

private theorem abstractGaudin_neg_comm {t : Fin n → 𝕜} (ht : Function.Injective t) (i j : Fin n)
    {f : (Fin n → 𝕜) → 𝕜} {y : Fin n → 𝕜} (hf : C.Reg 4 f y) :
    abstractGaudin C t (fun _ ↦ 1) i (fun z ↦ -abstractGaudin C t (fun _ ↦ 1) j f z) y =
      abstractGaudin C t (fun _ ↦ 1) j (fun z ↦ -abstractGaudin C t (fun _ ↦ 1) i f z) y := by
  have hneg : ∀ (r : Fin n) {g : (Fin n → 𝕜) → 𝕜} {z : Fin n → 𝕜},
      C.Reg 1 g z → C.D r (fun w ↦ -g w) z = -C.D r g z := fun r g z hg ↦ by
    have hEq : (fun w ↦ -g w) = fun w ↦ (-1 : 𝕜) * g w := funext fun w ↦ by ring
    rw [hEq, D_const_mul C r (-1) hg]; ring
  have hG : ∀ (r k : Fin n),
      abstractGaudin C t (fun _ ↦ 1) r (fun z ↦ -abstractGaudin C t (fun _ ↦ 1) k f z) y =
        -abstractGaudin C t (fun _ ↦ 1) r (abstractGaudin C t (fun _ ↦ 1) k f) y := fun r k ↦ by
    have hreg : C.Reg 2 (abstractGaudin C t (fun _ ↦ 1) k f) y :=
      reg_sum C _ fun l _ ↦ reg_const_mul C _ (reg_casimirOp C (fun _ ↦ 1) k l hf)
    have hreg1 : C.Reg 1 (abstractGaudin C t (fun _ ↦ 1) k f) y := C.reg_mono (by decide) hreg
    change ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        casimirOp C (fun _ ↦ 1) r s (fun z ↦ -abstractGaudin C t (fun _ ↦ 1) k f z) y =
      -∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        casimirOp C (fun _ ↦ 1) r s (abstractGaudin C t (fun _ ↦ 1) k f) y
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hDs : C.D s (fun z ↦ -abstractGaudin C t (fun _ ↦ 1) k f z) =ᶠ[nhds y]
        fun z ↦ -C.D s (abstractGaudin C t (fun _ ↦ 1) k f) z :=
      (C.reg_eventually hreg1).mono fun z hz ↦ hneg s hz
    dsimp only [casimirOp]
    rw [C.D_congr hDs, hneg r (C.reg_D hreg), hneg r hreg1, hneg s hreg1]; ring
  rw [hG i j, hG j i, abstractGaudin_comm C ht (fun _ ↦ 1) i j hf]

private noncomputable def realPartialCalc (n : ℕ) : PartialCalc ℝ n where
  D := realPartial
  Reg k f y := ContDiffAt ℝ (k : ℕ∞) f y
  reg_mono hkm hf := hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hkm))
  reg_eventually hf := hf.eventually (by simp)
  reg_const _ _ _ := contDiffAt_const
  reg_coord k i y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt
  reg_add hf hg := hf.add hg
  reg_sub hf hg := hf.sub hg
  reg_neg hf := hf.neg
  reg_mul hf hg := hf.mul hg
  reg_D hf := contDiffAt_realPartial _ hf (by simp [Nat.cast_add])
  D_congr h := realPartial_congr_of_eventuallyEq _ h
  D_const := realPartial_const
  D_coord := realPartial_coord
  D_add hf hg := realPartial_add _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_sub hf hg := realPartial_sub _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_mul hf hg := realPartial_mul _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_comm hf := realPartial_comm _ _ (by simpa using hf)

private noncomputable def holoPartialCalc (n : ℕ) : PartialCalc ℂ n where
  D := holoPartial
  Reg k f y := ContDiffAt ℝ (k : ℕ∞) f y
  reg_mono hkm hf := hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hkm))
  reg_eventually hf := hf.eventually (by simp)
  reg_const _ _ _ := contDiffAt_const
  reg_coord k i y :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).restrictScalars
      ℝ).contDiff.contDiffAt
  reg_add hf hg := hf.add hg
  reg_sub hf hg := hf.sub hg
  reg_neg hf := hf.neg
  reg_mul hf hg := hf.mul hg
  reg_D hf := contDiffAt_holoPartial _ hf (by simp [Nat.cast_add])
  D_congr h := holoPartial_congr_of_eventuallyEq _ h
  D_const := holoPartial_const
  D_coord := holoPartial_coord
  D_add hf hg := holoPartial_add _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_sub hf hg := holoPartial_sub _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_mul hf hg := holoPartial_mul _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
  D_comm hf := holoPartial_comm _ _ (by simpa using hf)

end AbstractGaudin

end CommutativityHelpers

public section

/-- Pairwise commutativity of the real `μ`-twisted Gaudin operators `[G_i^μ, G_j^μ] f(y) = 0`
for any `C^4` function `f : (Fin n → ℝ) → ℝ` and pairwise distinct points `t`. -/
theorem realTwistedGaudinOp_comm {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (μ : Fin n → ℝ) (i j : Fin n) {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hf : ContDiffAt ℝ 4 f y) :
    realTwistedGaudinOp t μ i (realTwistedGaudinOp t μ j f) y =
      realTwistedGaudinOp t μ j (realTwistedGaudinOp t μ i f) y :=
  abstractGaudin_comm (realPartialCalc n) ht μ i j hf

/-- Pairwise commutativity of the real untwisted Gaudin operators `[G_i, G_j] f(y) = 0`. -/
theorem realGaudinOp_comm {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (i j : Fin n)
    {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (hf : ContDiffAt ℝ 4 f y) :
    realGaudinOp t i (realGaudinOp t j f) y = realGaudinOp t j (realGaudinOp t i f) y := by
  have hEq : ∀ (k : Fin n) (g : (Fin n → ℝ) → ℝ),
      realGaudinOp t k g = fun z ↦ -abstractGaudin (realPartialCalc n) t (fun _ ↦ 1) k g z :=
    fun k g ↦ funext (realGaudinOp_eq_neg_realTwistedGaudinOp t k g)
  rw [hEq i, hEq j, hEq i, hEq j, neg_inj]
  exact abstractGaudin_neg_comm (realPartialCalc n) ht i j hf

/-- Pairwise commutativity of the holomorphic `μ`-twisted Gaudin operators
`[G_i^μ, G_j^μ] f(y) = 0` for any real `C^4` function `f : (Fin n → ℂ) → ℂ` and pairwise
distinct points `t`. -/
theorem twistedGaudinOp_comm {n : ℕ} {t : Fin n → ℂ} (ht : Function.Injective t)
    (μ : Fin n → ℂ) (i j : Fin n) {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : ContDiffAt ℝ 4 f y) :
    twistedGaudinOp t μ i (twistedGaudinOp t μ j f) y =
      twistedGaudinOp t μ j (twistedGaudinOp t μ i f) y :=
  abstractGaudin_comm (holoPartialCalc n) ht μ i j hf

/-- Pairwise commutativity of the holomorphic untwisted Gaudin operators `[G_i, G_j] f(y) = 0`. -/
theorem holoGaudinOp_comm {n : ℕ} {t : Fin n → ℂ} (ht : Function.Injective t) (i j : Fin n)
    {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f y) :
    holoGaudinOp t i (holoGaudinOp t j f) y = holoGaudinOp t j (holoGaudinOp t i f) y := by
  have hEq : ∀ (k : Fin n) (g : (Fin n → ℂ) → ℂ),
      holoGaudinOp t k g = fun z ↦ -abstractGaudin (holoPartialCalc n) t (fun _ ↦ 1) k g z :=
    fun k g ↦ funext (holoGaudinOp_eq_neg_twistedGaudinOp t k g)
  rw [hEq i, hEq j, hEq i, hEq j, neg_inj]
  exact abstractGaudin_neg_comm (holoPartialCalc n) ht i j hf

/-- Pairwise commutativity of the antiholomorphic untwisted Gaudin operators
`[\bar G_i, \bar G_j] f(y) = 0`. -/
theorem antiHoloGaudinOp_comm {n : ℕ} {t : Fin n → ℂ} (ht : Function.Injective t) (i j : Fin n)
    {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f y) :
    antiHoloGaudinOp t i (antiHoloGaudinOp t j f) y =
      antiHoloGaudinOp t j (antiHoloGaudinOp t i f) y := by
  have hconj : ContDiffAt ℝ 4 (fun z ↦ conj (f z)) y :=
    Complex.conjCLE.contDiff.contDiffAt.comp y hf
  have hEq : ∀ (k : Fin n) (g : (Fin n → ℂ) → ℂ),
      antiHoloGaudinOp t k g = fun z ↦ conj (holoGaudinOp t k (fun w ↦ conj (g w)) z) :=
    fun k g ↦ funext fun z ↦ by simpa using antiHoloGaudinOp_conj t k (fun w ↦ conj (g w)) z
  rw [hEq i, hEq j, hEq i, hEq j]
  simp only [Complex.conj_conj, holoGaudinOp_comm ht i j hconj]

/-- Explicit `n = 3` counterexample showing that `paperL547TwistedGaudinOp` (with
`lam r * ∂_r - lam s * ∂_s` instead of `lam s * ∂_r - lam r * ∂_s`) does not commute in general:
at `t = ![0, 1, 3]`, `lam = ![1, 2, 5]`, `f y = y 0 ^ 2 * y 1`, and `y = ![1, 0, 0]`,
we have `(G_0^lam (G_1^lam f))(y) - (G_1^lam (G_0^lam f))(y) = -1/3 ≠ 0`. -/
theorem paperL547TwistedGaudinOp_not_comm :
    let t : Fin 3 → ℂ := ![0, 1, 3]
    let lam : Fin 3 → ℂ := ![1, 2, 5]
    let f : (Fin 3 → ℂ) → ℂ := fun y ↦ y 0 ^ 2 * y 1
    let y : Fin 3 → ℂ := ![1, 0, 0]
    paperL547TwistedGaudinOp t lam 0 (paperL547TwistedGaudinOp t lam 1 f) y ≠
      paperL547TwistedGaudinOp t lam 1 (paperL547TwistedGaudinOp t lam 0 f) y := by
  intro t lam f y
  let C := holoPartialCalc 3
  have hy1 : ∀ (i : Fin 3) (z : Fin 3 → ℂ), C.Reg 1 (fun w : Fin 3 → ℂ ↦ w i) z :=
    fun i z ↦ C.reg_coord 1 i z
  have hcubic : ∀ (i j k r : Fin 3) (z : Fin 3 → ℂ),
      holoPartial r (fun w : Fin 3 → ℂ ↦ w i * w j * w k) z =
        (if i = r then 1 else 0) * z j * z k + z i * (if j = r then 1 else 0) * z k +
          z i * z j * (if k = r then 1 else 0) := fun i j k r z ↦ by
    have h1 := C.D_mul (C.reg_mul (hy1 i z) (hy1 j z)) (hy1 k z) (r := r)
    have h2 := C.D_mul (hy1 i z) (hy1 j z) (r := r)
    change C.D r _ z = _ at h1 h2 ⊢
    rw [h1, h2, C.D_coord, C.D_coord, C.D_coord]; ring
  have hcubic2 : ∀ (i j k r s : Fin 3) (z : Fin 3 → ℂ),
      holoPartial r (holoPartial s (fun w : Fin 3 → ℂ ↦ w i * w j * w k)) z =
        (if i = s then 1 else 0) * ((if j = r then 1 else 0) * z k +
          z j * (if k = r then 1 else 0)) +
        (if j = s then 1 else 0) * ((if i = r then 1 else 0) * z k +
          z i * (if k = r then 1 else 0)) +
        (if k = s then 1 else 0) * ((if i = r then 1 else 0) * z j +
          z i * (if j = r then 1 else 0)) := fun i j k r s z ↦ by
    have hEq : holoPartial s (fun w : Fin 3 → ℂ ↦ w i * w j * w k) =ᶠ[nhds z]
        fun w ↦ ((if i = s then (1 : ℂ) else 0) * (w j * w k) +
          (if j = s then 1 else 0) * (w i * w k)) +
          (if k = s then 1 else 0) * (w i * w j) :=
      Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [hcubic i j k s w]; ring
    have hd : ∀ a b : Fin 3, C.Reg 1 (fun w : Fin 3 → ℂ ↦ w a * w b) z := fun a b ↦
      C.reg_mul (hy1 a z) (hy1 b z)
    rw [holoPartial_congr_of_eventuallyEq r hEq]
    change C.D r _ z = _
    rw [C.D_add (C.reg_add (reg_const_mul C _ (hd j k)) (reg_const_mul C _ (hd i k)))
        (reg_const_mul C _ (hd i j)),
      C.D_add (reg_const_mul C _ (hd j k)) (reg_const_mul C _ (hd i k)),
      D_const_mul C r _ (hd j k), D_const_mul C r _ (hd i k), D_const_mul C r _ (hd i j),
      C.D_mul (hy1 j z) (hy1 k z), C.D_mul (hy1 i z) (hy1 k z),
      C.D_mul (hy1 i z) (hy1 j z), C.D_coord, C.D_coord, C.D_coord]
  have hf_eq : f = fun w ↦ w 0 * w 0 * w 1 := funext fun w ↦ by dsimp [f]; ring
  have hp : ∀ (r : Fin 3) (z : Fin 3 → ℂ), holoPartial r f z =
      (if 0 = r then (1 : ℂ) else 0) * z 0 * z 1 + z 0 * (if 0 = r then 1 else 0) * z 1 +
        z 0 * z 0 * (if 1 = r then 1 else 0) := fun r z ↦ by rw [hf_eq, hcubic 0 0 1 r z]
  have hpp : ∀ (r s : Fin 3) (z : Fin 3 → ℂ), holoPartial r (holoPartial s f) z =
      holoPartial r (holoPartial s (fun w : Fin 3 → ℂ ↦ w 0 * w 0 * w 1)) z :=
    fun r s z ↦ by rw [hf_eq]
  have her1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have her0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hG1 : ∀ z : Fin 3 → ℂ, paperL547TwistedGaudinOp t lam 1 f z =
      (-4) * (z 0 * z 0 * z 0) + (11 / 2 : ℂ) * (z 0 * z 0 * z 1) +
        (-4) * (z 0 * z 1 * z 1) + 1 * (z 0 * z 0 * z 2) := fun z ↦ by
    rw [paperL547TwistedGaudinOp_apply, her1, Finset.sum_pair (by decide),
      hpp, hpp, hcubic2, hcubic2, hp, hp, hp]
    simp only [t, lam, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    norm_num; ring
  have hG0 : ∀ z : Fin 3 → ℂ, paperL547TwistedGaudinOp t lam 0 f z =
      4 * (z 0 * z 0 * z 0) + (-21 / 2 : ℂ) * (z 0 * z 0 * z 1) +
        4 * (z 0 * z 1 * z 1) + (2 / 3 : ℂ) * (z 0 * z 1 * z 2) := fun z ↦ by
    rw [paperL547TwistedGaudinOp_apply, her0, Finset.sum_pair (by decide),
      hpp, hpp, hcubic2, hcubic2, hp, hp, hp]
    simp only [t, lam, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    norm_num; ring
  have hDiffCombo : ∀ (c : Fin 4 → ℂ) (a b d : Fin 4 → Fin 3) (g : (Fin 3 → ℂ) → ℂ),
      (∀ z : Fin 3 → ℂ, g z = ∑ m : Fin 4, c m * (z (a m) * z (b m) * z (d m))) →
      (∀ r z, holoPartial r g z =
        ∑ m : Fin 4, c m * holoPartial r (fun w ↦ w (a m) * w (b m) * w (d m)) z) ∧
      (∀ r s z, holoPartial r (holoPartial s g) z =
        ∑ m : Fin 4, c m *
          holoPartial r (holoPartial s (fun w ↦ w (a m) * w (b m) * w (d m))) z) := by
    intro c a b d g hg
    have hr3 : ∀ (m : Fin 4) (z : Fin 3 → ℂ),
        C.Reg 2 (fun w : Fin 3 → ℂ ↦ w (a m) * w (b m) * w (d m)) z := fun m z ↦
      C.reg_mul (C.reg_mul (C.reg_coord 2 (a m) z) (C.reg_coord 2 (b m) z))
        (C.reg_coord 2 (d m) z)
    have hlin : ∀ (r : Fin 3) (F : Fin 4 → (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ),
        (∀ m, C.Reg 1 (F m) z) →
        C.D r (fun w ↦ ∑ m : Fin 4, c m * F m w) z = ∑ m : Fin 4, c m * C.D r (F m) z := by
      intro r F z hF
      have hs : ∀ s : Finset (Fin 4),
          C.D r (fun w ↦ ∑ m ∈ s, c m * F m w) z = ∑ m ∈ s, c m * C.D r (F m) z := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [C.D_const]
        | insert m s hm ih =>
          have hEq : (fun w ↦ ∑ k ∈ insert m s, c k * F k w) =
              fun w ↦ c m * F m w + ∑ k ∈ s, c k * F k w := funext fun w ↦ Finset.sum_insert hm
          rw [hEq, Finset.sum_insert hm, C.D_add (reg_const_mul C (c m) (hF m))
              (reg_sum C s fun k _ ↦ reg_const_mul C (c k) (hF k)),
            D_const_mul C r (c m) (hF m), ih]
      exact hs Finset.univ
    have hp1 : ∀ r z, holoPartial r g z =
        ∑ m : Fin 4, c m * holoPartial r (fun w ↦ w (a m) * w (b m) * w (d m)) z := fun r z ↦ by
      rw [holoPartial_congr_of_eventuallyEq r (Filter.Eventually.of_forall hg)]
      exact hlin r _ z fun m ↦ C.reg_mono (by decide) (hr3 m z)
    refine ⟨hp1, fun r s z ↦ ?_⟩
    rw [holoPartial_congr_of_eventuallyEq r (Filter.Eventually.of_forall (hp1 s))]
    exact hlin r _ z fun m ↦ C.reg_D (hr3 m z)
  obtain ⟨hG1_1, hG1_2⟩ := hDiffCombo ![-4, 11 / 2, -4, 1] ![0, 0, 0, 0] ![0, 0, 1, 0]
    ![0, 1, 1, 2] (paperL547TwistedGaudinOp t lam 1 f)
    (fun z ↦ by rw [hG1 z, Fin.sum_univ_four]; rfl)
  obtain ⟨hG0_1, hG0_2⟩ := hDiffCombo ![4, -21 / 2, 4, 2 / 3] ![0, 0, 0, 0] ![0, 0, 1, 1]
    ![0, 1, 1, 2] (paperL547TwistedGaudinOp t lam 0 f)
    (fun z ↦ by rw [hG0 z, Fin.sum_univ_four]; rfl)
  conv_lhs => rw [paperL547TwistedGaudinOp_apply, her0, Finset.sum_pair (by decide)]
  conv_rhs => rw [paperL547TwistedGaudinOp_apply, her1, Finset.sum_pair (by decide)]
  rw [hG1_2, hG1_2, hG1_1, hG1_1, hG1_1, hG1, hG0_2, hG0_2, hG0_1, hG0_1, hG0_1, hG0]
  simp only [Fin.sum_univ_four, hcubic, hcubic2, t, lam, y, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue, Fin.reduceEq,
    ite_true, ite_false]
  norm_num

end

end Papers.arxiv_2212_06932
