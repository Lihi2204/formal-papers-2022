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

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Grassmann Tensors: Multi-Way Tensor Operations and Alternation

This module formalizes Section 1 of Changqing Xu, Kaijie Xu, Jun Wang, and Jingxuan Bai,
*Grassmann Tensors and their Applications in Multiview Geometry* (`arXiv:2208.11023`), defining
multi-way tensors on canonical coordinate arrays, symmetric and anti-symmetric tensors,
homogeneous polynomials, subset-indexed and concatenated outer products, paired-symmetric matrix
tensor powers, block and single-mode contractive products, the alternation operator `ℒ`, and
Grassmann (Plücker) tensors.

## Main declarations

* `Papers.«arxiv-2208.11023».SizedTensor`, `Papers.«arxiv-2208.11023».UniformTensor`,
  `Papers.«arxiv-2208.11023».matrixTensorEquiv`: general multi-way arrays `((k : Fin m) → I k) → R`
  and `m`-th order `n`-dimensional tensors `(Fin m → Fin n) → R`, with the linear equivalence to
  `Matrix (Fin n) (Fin n) R` in order `2`.
* `Papers.«arxiv-2208.11023».IsSymmetricTensor`, `Papers.«arxiv-2208.11023».IsAntisymmetricTensor`,
  `Papers.«arxiv-2208.11023».homogPoly`, `Papers.«arxiv-2208.11023».IsPositiveSemidefinite`,
  `Papers.«arxiv-2208.11023».IsPositiveDefinite`: symmetry, antisymmetry, associated homogeneous
  polynomials, and positive (semi)definiteness.
* `Papers.«arxiv-2208.11023».subsetOuterProd`, `Papers.«arxiv-2208.11023».tensorOuterProd`,
  `Papers.«arxiv-2208.11023».vecPow`, `Papers.«arxiv-2208.11023».matrixSubsetOuterProd`:
  outer products along ordered index subsets `(θ, θᶜ)` and Example 1.1 (`exm2-1`).
* `Papers.«arxiv-2208.11023».matrixPairedPower`, `Papers.«arxiv-2208.11023».IsPairedSymmetric`,
  `Papers.«arxiv-2208.11023».blockContract`, `Papers.«arxiv-2208.11023».modeMatrixProd`,
  `Papers.«arxiv-2208.11023».lastModeVecContract`: paired-symmetric `2k`-order matrix powers,
  `2k`-against-`k` block contractions, single-mode matrix products, and last-mode vector
  contraction.
* `Papers.«arxiv-2208.11023».alternatingOp`, `Papers.«arxiv-2208.11023».grassmannTensor`,
  `Papers.«arxiv-2208.11023».pluckerMatrix`, `Papers.«arxiv-2208.11023».elementaryAntisym2`:
  the alternation linear endomorphism `ℒ = ∑ σ, sgn(σ) σ`, Grassmann tensor
  `v₁ ∧ ⋯ ∧ vₘ = ℒ(v₁ × ⋯ × vₘ)`, Plücker matrix `P[X, Y] = X Yᵀ - Y Xᵀ`, and `E₂`.

## Source correspondence

* Section 1 (`main.tex`, lines 278–358):
  - Equation `\label{eq1-1}`: `homogPoly`, `homogPoly_outerProd`.
  - Equation `\label{eq1-2}`: `subsetOuterProd`, `matrixSubsetOuterProd`.
  - Equation `\label{eq1-3}`: `tensorOuterProd_assoc`.
  - Equation `\label{eq:rk1t}`: `Matrix.outerProd`, `vecPow`, `exists_sum_outerProd`.
  - Example `\label{exm2-1}` and `\label{eq1-5}`: `matrixSubsetOuterProd_apply`,
    `card_powersetCard_four_two`, `subsetOuterProd_self_compl`.
  - Equation `\label{eq1-6}`: `matrixPairedPower`, `isPairedSymmetric_matrixPairedPower`.
  - Equation `\label{eq1-7}`: `blockContract`.
  - Equation `\label{eq1-8}`: `modeMatrixProd`, `modeMatrixProd_two_one`,
    `modeMatrixProd_two_zero`.
  - Equations `\label{eq1-9}` and `\label{eq1-10}`: `alternatingOp`, `grassmannTensor`,
    `alternatingOp_comp_alternatingOp` (repaired `m! • ℒ`), `not_alternatingOp_idem_fin_two`.
  - Equation `\label{eq2-4}` and `\label{eq:Pluckline1}`: `elementaryAntisym2`, `pluckerMatrix`.

## Formalization notes

1. In Section 1 (`main.tex`, line 353), the prose states `ℒ² = ℒ` for
   `ℒ = ∑_{σ ∈ 𝒫ₘ} (-1)^{τ(σ)} σ`. Because `𝒫ₘ` has `m!` permutations and each signed permutation
   maps an antisymmetric tensor to itself, the exact identity is `ℒ(ℒ(𝒜)) = m! • ℒ(𝒜)`
   (`alternatingOp_comp_alternatingOp`); for `m ≥ 2` and `n ≥ m`, `ℒ² ≠ ℒ`
   (`not_alternatingOp_idem_fin_two`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11023

open Matrix

/-! ### 1. Multi-way tensor carriers, symmetry, and homogeneous polynomials -/

/-- An `m`-order tensor of mode sizes `I : Fin m → Type*` over `R`, represented as a canonical
coordinate array `((k : Fin m) → I k) → R`. -/
abbrev SizedTensor (R : Type*) (m : ℕ) (I : Fin m → Type*) : Type _ :=
  ((k : Fin m) → I k) → R

/-- An `m`-th order `n`-dimensional tensor `𝒯_{m;n}` over `R`, indexed by `S(m, n) = Fin m → Fin n`.
-/
abbrev UniformTensor (R : Type*) (m n : ℕ) : Type _ :=
  (Fin m → Fin n) → R

/-- Canonical `R`-linear equivalence identifying a 2nd-order `n`-dimensional tensor
`UniformTensor R 2 n` with `Matrix (Fin n) (Fin n) R`. -/
def matrixTensorEquiv (R : Type*) [Semiring R] (n : ℕ) :
    UniformTensor R 2 n ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.of fun i j ↦ A ![i, j]
  invFun M σ := M (σ 0) (σ 1)
  left_inv A := by
    funext σ
    have hσ : (![σ 0, σ 1] : Fin 2 → Fin n) = σ := by
      ext k; fin_cases k <;> rfl
    simp [hσ]
  right_inv M := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

theorem matrixTensorEquiv_def (R : Type*) [Semiring R] (n : ℕ) (A : UniformTensor R 2 n) :
    matrixTensorEquiv R n A = Matrix.of fun i j ↦ A ![i, j] := by rfl

@[simp, grind =] theorem matrixTensorEquiv_apply {R : Type*} [Semiring R] {n : ℕ}
    (A : UniformTensor R 2 n) (i j : Fin n) :
    matrixTensorEquiv R n A i j = A ![i, j] := by rfl

@[simp, grind =] theorem matrixTensorEquiv_symm_apply {R : Type*} [Semiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (σ : Fin 2 → Fin n) :
    (matrixTensorEquiv R n).symm M σ = M (σ 0) (σ 1) := by rfl

/-- A tensor `A ∈ 𝒯_{m;n}` is symmetric if its entries are invariant under every permutation of its
`m` mode indices (`A_{σ ∘ τ} = A_σ`). -/
def IsSymmetricTensor {R : Type*} {m n : ℕ} (A : UniformTensor R m n) : Prop :=
  ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n), A (σ ∘ τ) = A σ

theorem isSymmetricTensor_def {R : Type*} {m n : ℕ} (A : UniformTensor R m n) :
    IsSymmetricTensor A = ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n), A (σ ∘ τ) = A σ := by
  rfl

@[simp, grind =] theorem isSymmetricTensor_iff {R : Type*} {m n : ℕ} {A : UniformTensor R m n} :
    IsSymmetricTensor A ↔ ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n), A (σ ∘ τ) = A σ := by
  rfl

/-- A tensor `A ∈ 𝒯_{m;n}` is anti-symmetric (alternating) if permuting its indices by `τ`
multiplies entries by `Equiv.Perm.sign τ`. -/
def IsAntisymmetricTensor {R : Type*} [Ring R] {m n : ℕ} (A : UniformTensor R m n) : Prop :=
  ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n),
    A (σ ∘ τ) = (Equiv.Perm.sign τ : ℤ) • A σ

theorem isAntisymmetricTensor_def {R : Type*} [Ring R] {m n : ℕ} (A : UniformTensor R m n) :
    IsAntisymmetricTensor A = ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n),
      A (σ ∘ τ) = (Equiv.Perm.sign τ : ℤ) • A σ := by rfl

@[simp, grind =] theorem isAntisymmetricTensor_iff {R : Type*} [Ring R] {m n : ℕ}
    {A : UniformTensor R m n} :
    IsAntisymmetricTensor A ↔ ∀ (τ : Equiv.Perm (Fin m)) (σ : Fin m → Fin n),
      A (σ ∘ τ) = (Equiv.Perm.sign τ : ℤ) • A σ := by rfl

/-- The `m`-th rank-one outer power `x^m = x × ⋯ × x ∈ 𝒯_{m;n}` of a vector `x : Fin n → R`
(Section 1, `\label{eq:rk1t}`). -/
def vecPow {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ} (x : Fin n → R) :
    UniformTensor R m n :=
  Matrix.outerProd (fun _ : Fin m ↦ x)

theorem vecPow_def {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ} (x : Fin n → R) :
    vecPow m x = Matrix.outerProd (fun _ : Fin m ↦ x) := by rfl

@[simp, grind =] theorem vecPow_apply {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ}
    (x : Fin n → R) (σ : Fin m → Fin n) :
    vecPow m x σ = ∏ k : Fin m, x (σ k) := by
  simp [vecPow]

/-- Every rank-one vector outer power `x^m` is a symmetric tensor. -/
theorem isSymmetricTensor_vecPow {R : Type*} [CommSemiring R] (m : ℕ) {n : ℕ} (x : Fin n → R) :
    IsSymmetricTensor (vecPow m x) := by
  intro τ σ
  simp only [vecPow_apply, Function.comp_apply]
  exact Equiv.prod_comp τ (fun k ↦ x (σ k))

/-- Homogeneous degree-`m` polynomial evaluation `f_𝒜(x) = 𝒜 x^m = ∑_σ A_σ ∏_k x_{σ(k)}`
associated with a tensor `A ∈ 𝒯_{m;n}` (Section 1, `\label{eq1-1}`). -/
def homogPoly {R : Type*} [CommSemiring R] {m n : ℕ} (A : UniformTensor R m n)
    (x : Fin n → R) : R :=
  ∑ σ : Fin m → Fin n, A σ * ∏ k : Fin m, x (σ k)

theorem homogPoly_def {R : Type*} [CommSemiring R] {m n : ℕ} (A : UniformTensor R m n)
    (x : Fin n → R) :
    homogPoly A x = ∑ σ : Fin m → Fin n, A σ * ∏ k : Fin m, x (σ k) := by rfl

@[simp, grind =] theorem homogPoly_zero_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (x : Fin n → R) : homogPoly (0 : UniformTensor R m n) x = 0 := by
  simp [homogPoly]

@[simp, grind =] theorem homogPoly_add_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (A B : UniformTensor R m n) (x : Fin n → R) :
    homogPoly (A + B) x = homogPoly A x + homogPoly B x := by
  simp [homogPoly, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem homogPoly_smul_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (c : R) (A : UniformTensor R m n) (x : Fin n → R) :
    homogPoly (c • A) x = c * homogPoly A x := by
  simp [homogPoly, mul_assoc, Finset.mul_sum]

@[simp, grind =] theorem homogPoly_outerProd {R : Type*} [CommSemiring R] {m n : ℕ}
    (u : Fin m → Fin n → R) (x : Fin n → R) :
    homogPoly (Matrix.outerProd u) x = ∏ k : Fin m, (u k ⬝ᵥ x) := by
  simp only [homogPoly, Matrix.outerProd_apply, ← Finset.prod_mul_distrib, dotProduct]
  exact (Fintype.prod_sum fun k i ↦ u k i * x i).symm

/-- A real tensor `A ∈ 𝒯_{m;n}` is positive semidefinite if `𝒜 x^m ≥ 0` for all `x ∈ ℝ^n`. -/
def IsPositiveSemidefinite {m n : ℕ} (A : UniformTensor ℝ m n) : Prop :=
  ∀ x : Fin n → ℝ, 0 ≤ homogPoly A x

theorem isPositiveSemidefinite_def {m n : ℕ} (A : UniformTensor ℝ m n) :
    IsPositiveSemidefinite A = ∀ x : Fin n → ℝ, 0 ≤ homogPoly A x := by rfl

@[simp, grind =] theorem isPositiveSemidefinite_iff {m n : ℕ} {A : UniformTensor ℝ m n} :
    IsPositiveSemidefinite A ↔ ∀ x : Fin n → ℝ, 0 ≤ homogPoly A x := by rfl

/-- A real tensor `A ∈ 𝒯_{m;n}` is positive definite if `𝒜 x^m > 0` for all nonzero `x ∈ ℝ^n`. -/
def IsPositiveDefinite {m n : ℕ} (A : UniformTensor ℝ m n) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < homogPoly A x

theorem isPositiveDefinite_def {m n : ℕ} (A : UniformTensor ℝ m n) :
    IsPositiveDefinite A = ∀ x : Fin n → ℝ, x ≠ 0 → 0 < homogPoly A x := by rfl

@[simp, grind =] theorem isPositiveDefinite_iff {m n : ℕ} {A : UniformTensor ℝ m n} :
    IsPositiveDefinite A ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < homogPoly A x := by rfl

/-- Every `m`-th order `n`-dimensional tensor decomposes as a finite sum of rank-one outer products
(Section 1, line 308). -/
theorem exists_sum_outerProd {R : Type*} [CommSemiring R] {m n : ℕ} (A : UniformTensor R m n) :
    ∃ (N : ℕ) (c : Fin N → R) (u : Fin N → Fin m → Fin n → R),
      A = ∑ r : Fin N, c r • Matrix.outerProd (u r) := by
  let e := Fintype.equivFin (Fin m → Fin n)
  refine ⟨Fintype.card (Fin m → Fin n), fun r ↦ A (e.symm r),
    fun r d ↦ Pi.single (e.symm r d) 1, ?_⟩
  ext σ
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.outerProd_single_one, smul_eq_mul]
  rw [← e.sum_comp]
  simp [Pi.single_apply]

/-! ### 2. Outer products along ordered index subsets and Example 1.1 (`exm2-1`) -/

/-- Auxiliary cardinality of the complement `θᶜ` in `Fin (p + q)` when `#θ = p`. -/
theorem card_compl_of_card_eq {p q : ℕ} {θ : Finset (Fin (p + q))} (hθ : θ.card = p) :
    θᶜ.card = q := by
  have h := Finset.card_compl θ
  rw [Fintype.card_fin, hθ] at h
  omega

/-- Outer product `𝒜 ×_{(θ, θᶜ)} ℬ ∈ 𝒯_{p+q; n}` of `A ∈ 𝒯_{p; n}` and `B ∈ 𝒯_{q; n}` along a
subset `θ ⊆ Fin (p + q)` of cardinality `p` and its complement `θᶜ`, ordered increasingly
(Section 1, `\label{eq1-2}`). -/
def subsetOuterProd {R : Type*} [CommSemiring R] {p q n : ℕ}
    (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (A : UniformTensor R p n) (B : UniformTensor R q n) : UniformTensor R (p + q) n :=
  fun σ ↦ A (fun r ↦ σ (θ.orderEmbOfFin hθ r)) *
    B (fun s ↦ σ (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) s))

theorem subsetOuterProd_def {R : Type*} [CommSemiring R] {p q n : ℕ}
    (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (A : UniformTensor R p n) (B : UniformTensor R q n) :
    subsetOuterProd θ hθ A B = fun σ ↦ A (fun r ↦ σ (θ.orderEmbOfFin hθ r)) *
      B (fun s ↦ σ (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) s)) := by rfl

@[simp, grind =] theorem subsetOuterProd_apply {R : Type*} [CommSemiring R] {p q n : ℕ}
    (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (A : UniformTensor R p n) (B : UniformTensor R q n) (σ : Fin (p + q) → Fin n) :
    subsetOuterProd θ hθ A B σ = A (fun r ↦ σ (θ.orderEmbOfFin hθ r)) *
      B (fun s ↦ σ (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) s)) := by rfl

/-- Standard concatenated outer product `𝒜 × ℬ ∈ 𝒯_{p+q; n}` corresponding to `θ = [p]`
(Section 1, lines 299–303). -/
def tensorOuterProd {R : Type*} [CommSemiring R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) : UniformTensor R (p + q) n :=
  fun σ ↦ A (fun r ↦ σ (Fin.castAdd q r)) * B (fun s ↦ σ (Fin.natAdd p s))

theorem tensorOuterProd_def {R : Type*} [CommSemiring R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) :
    tensorOuterProd A B =
      fun σ ↦ A (fun r ↦ σ (Fin.castAdd q r)) * B (fun s ↦ σ (Fin.natAdd p s)) := by rfl

@[simp, grind =] theorem tensorOuterProd_apply {R : Type*} [CommSemiring R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) (σ : Fin (p + q) → Fin n) :
    tensorOuterProd A B σ =
      A (fun r ↦ σ (Fin.castAdd q r)) * B (fun s ↦ σ (Fin.natAdd p s)) := by rfl

/-- The initial segment `{0, …, p - 1}` inside `Fin (p + q)` has cardinality `p`. -/
def initialFinset (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.map (Fin.castAddEmb q)

@[simp] theorem card_initialFinset (p q : ℕ) : (initialFinset p q).card = p := by
  simp [initialFinset]

private lemma orderEmbOfFin_eq_of_strictMono_mem {α : Type*} [LinearOrder α] {s : Finset α}
    {k : ℕ} (hs : s.card = k) (f : Fin k → α) (hf : StrictMono f) (hmem : ∀ i, f i ∈ s) :
    ⇑(s.orderEmbOfFin hs) = f := by
  have hsub : Finset.image f Finset.univ = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hmem i
    · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin, hs]
  have hrange : Set.range (s.orderEmbOfFin hs) = Set.range f := by
    rw [Finset.range_orderEmbOfFin, ← hsub, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact (StrictMono.range_inj_of_wellFoundedLT (s.orderEmbOfFin hs).strictMono hf).mp hrange

/-- `subsetOuterProd` along the initial `p`-subset `[p]` agrees with `tensorOuterProd`. -/
theorem subsetOuterProd_initialFinset {R : Type*} [CommSemiring R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) :
    subsetOuterProd (initialFinset p q) (card_initialFinset p q) A B = tensorOuterProd A B := by
  ext σ
  simp only [subsetOuterProd_apply, tensorOuterProd_apply]
  have h1 : ⇑((initialFinset p q).orderEmbOfFin (card_initialFinset p q)) =
      Fin.castAdd q := by
    refine orderEmbOfFin_eq_of_strictMono_mem (card_initialFinset p q) (Fin.castAdd q)
      (fun a b hab ↦ hab) fun i ↦ ?_
    simp [initialFinset]
  have h2 : ⇑((initialFinset p q)ᶜ.orderEmbOfFin
      (card_compl_of_card_eq (card_initialFinset p q))) = Fin.natAdd p := by
    refine orderEmbOfFin_eq_of_strictMono_mem
      (card_compl_of_card_eq (card_initialFinset p q)) (Fin.natAdd p)
      (fun a b hab ↦ Nat.add_lt_add_left hab p) fun j ↦ ?_
    simp only [Finset.mem_compl, initialFinset, Finset.mem_map, Finset.mem_univ,
      Fin.castAddEmb_apply, true_and, not_exists]
    rintro i hi
    have hval := congr_arg Fin.val hi
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  rw [h1, h2]

/-- Associativity of the tensor outer product `(𝒜 × ℬ) × 𝒞 = 𝒜 × (ℬ × 𝒞)` under canonical index
associativity `Fin.cast (add_assoc p q r)` (Section 1, `\label{eq1-3}`). -/
theorem tensorOuterProd_assoc {R : Type*} [CommSemiring R] {p q r n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) (C : UniformTensor R r n)
    (σ : Fin (p + (q + r)) → Fin n) :
    tensorOuterProd (tensorOuterProd A B) C (σ ∘ Fin.cast (add_assoc p q r)) =
      tensorOuterProd A (tensorOuterProd B C) σ := by
  simp only [tensorOuterProd_apply, Function.comp_apply, mul_assoc]
  have hA : (fun i : Fin p ↦ σ (Fin.cast (add_assoc p q r)
      (Fin.castAdd r (Fin.castAdd q i)))) = fun i ↦ σ (Fin.castAdd (q + r) i) := by
    funext i; congr 1
  have hB : (fun j : Fin q ↦ σ (Fin.cast (add_assoc p q r)
      (Fin.castAdd r (Fin.natAdd p j)))) = fun j ↦ σ (Fin.natAdd p (Fin.castAdd r j)) := by
    funext j; congr 1
  have hC : (fun k : Fin r ↦ σ (Fin.cast (add_assoc p q r) (Fin.natAdd (p + q) k))) =
      fun k ↦ σ (Fin.natAdd p (Fin.natAdd q k)) := by
    funext k; congr 1; apply Fin.ext; simp [add_assoc]
  rw [hA, hB, hC]

/-- General matrix outer product `A ×_θ B` of `A ∈ R^{m₁ × n₁}` and `B ∈ R^{m₂ × n₂}` for a 2-subset
`θ = {s, t} ⊂ Fin 4` (`s < t`) and `{p, q} = θᶜ` (`p < q`), producing a 4-order tensor with mode
dimensions determined by `(θ, θᶜ)` (Example 1.1, `\label{exm2-1}`, `\label{eq1-5}`). -/
def matrixSubsetOuterProd {R : Type*} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (s t p q : Fin 4) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (I : Fin 4 → ℕ)
    (hs : m₁ = I s) (ht : n₁ = I t) (hp : m₂ = I p) (hq : n₂ = I q) :
    ((k : Fin 4) → Fin (I k)) → R :=
  fun idx ↦ A (Fin.cast hs.symm (idx s)) (Fin.cast ht.symm (idx t)) *
    B (Fin.cast hp.symm (idx p)) (Fin.cast hq.symm (idx q))

@[simp, grind =] theorem matrixSubsetOuterProd_apply {R : Type*} [CommSemiring R]
    {m₁ n₁ m₂ n₂ : ℕ} (s t p q : Fin 4)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (I : Fin 4 → ℕ) (hs : m₁ = I s) (ht : n₁ = I t) (hp : m₂ = I p) (hq : n₂ = I q)
    (idx : (k : Fin 4) → Fin (I k)) :
    matrixSubsetOuterProd s t p q A B I hs ht hp hq idx =
      A (Fin.cast hs.symm (idx s)) (Fin.cast ht.symm (idx t)) *
        B (Fin.cast hp.symm (idx p)) (Fin.cast hq.symm (idx q)) := by rfl

/-- Example 1.1 (`\label{exm2-1}`): there are `6` two-element subsets `[4]^{[2]}` of `Fin 4`. -/
theorem card_powersetCard_four_two :
    ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 := by decide

/-- Example 1.1 (`\label{exm2-1}`): for equal square matrices `A = B ∈ R^{n × n}` (as `2`-order
tensors), the subset outer product is invariant under complementing `θ`:
`A ×_θ A = A ×_{θᶜ} A`. -/
theorem subsetOuterProd_self_compl {R : Type*} [CommSemiring R] {n : ℕ}
    (θ : Finset (Fin 4)) (hθ : θ.card = 2) (A : UniformTensor R 2 n) :
    subsetOuterProd θ hθ A A =
      subsetOuterProd θᶜ (card_compl_of_card_eq hθ) A A := by
  ext σ
  simp only [subsetOuterProd_apply, compl_compl]
  rw [mul_comm]

/-! ### 3. Paired-symmetric powers and contractive products (`eq1-6`–`eq1-8`) -/

/-- Paired `2k`-order tensor `A^{[k]}` generated by a matrix `A ∈ R^{p × q}`, indexed by
`(Fin k → Fin p) × (Fin k → Fin q)` with entry `∏_{s=1}^k A_{i_s, j_s}`
(Section 1, `\label{eq1-6}`). -/
def matrixPairedPower {R : Type*} [CommSemiring R] {p q : ℕ} (k : ℕ)
    (A : Matrix (Fin p) (Fin q) R) : (Fin k → Fin p) → (Fin k → Fin q) → R :=
  fun i j ↦ ∏ s : Fin k, A (i s) (j s)

theorem matrixPairedPower_def {R : Type*} [CommSemiring R] {p q : ℕ} (k : ℕ)
    (A : Matrix (Fin p) (Fin q) R) :
    matrixPairedPower k A = fun i j ↦ ∏ s : Fin k, A (i s) (j s) := by rfl

@[simp, grind =] theorem matrixPairedPower_apply {R : Type*} [CommSemiring R] {p q : ℕ} (k : ℕ)
    (A : Matrix (Fin p) (Fin q) R) (i : Fin k → Fin p) (j : Fin k → Fin q) :
    matrixPairedPower k A i j = ∏ s : Fin k, A (i s) (j s) := by rfl

/-- A `(Fin k → Fin p) × (Fin k → Fin q)` tensor is paired symmetric if simultaneous permutation
of its row and column `k`-tuples leaves entries invariant (Section 1, line 329). -/
def IsPairedSymmetric {R : Type*} {k p q : ℕ}
    (T : (Fin k → Fin p) → (Fin k → Fin q) → R) : Prop :=
  ∀ (α : Equiv.Perm (Fin k)) (i : Fin k → Fin p) (j : Fin k → Fin q),
    T (i ∘ α) (j ∘ α) = T i j

theorem isPairedSymmetric_def {R : Type*} {k p q : ℕ}
    (T : (Fin k → Fin p) → (Fin k → Fin q) → R) :
    IsPairedSymmetric T = ∀ (α : Equiv.Perm (Fin k)) (i : Fin k → Fin p) (j : Fin k → Fin q),
      T (i ∘ α) (j ∘ α) = T i j := by rfl

@[simp, grind =] theorem isPairedSymmetric_iff {R : Type*} {k p q : ℕ}
    {T : (Fin k → Fin p) → (Fin k → Fin q) → R} :
    IsPairedSymmetric T ↔ ∀ (α : Equiv.Perm (Fin k)) (i : Fin k → Fin p) (j : Fin k → Fin q),
      T (i ∘ α) (j ∘ α) = T i j := by rfl

/-- Every matrix paired power `A^{[k]}` is paired symmetric (Section 1, lines 329–332). -/
theorem isPairedSymmetric_matrixPairedPower {R : Type*} [CommSemiring R] {p q : ℕ} (k : ℕ)
    (A : Matrix (Fin p) (Fin q) R) :
    IsPairedSymmetric (matrixPairedPower k A) := by
  intro α i j
  simp only [matrixPairedPower_apply, Function.comp_apply]
  exact Equiv.prod_comp α (fun s ↦ A (i s) (j s))

/-- Block contractive product `(𝒜 ℬ)_{i₁…iₖ} = ∑_{j₁,…,jₖ} A_{i₁…iₖ; j₁…jₖ} B_{j₁…jₖ}` of a
`2k`-order tensor `A : UniformTensor R (k + k) n` with a `k`-order tensor `B : UniformTensor R k n`
(Section 1, `\label{eq1-7}`). -/
def blockContract {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : UniformTensor R (k + k) n) (B : UniformTensor R k n) : UniformTensor R k n :=
  fun i ↦ ∑ j : Fin k → Fin n, A (Fin.append i j) * B j

theorem blockContract_def {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : UniformTensor R (k + k) n) (B : UniformTensor R k n) :
    blockContract A B = fun i ↦ ∑ j : Fin k → Fin n, A (Fin.append i j) * B j := by rfl

@[simp, grind =] theorem blockContract_apply {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : UniformTensor R (k + k) n) (B : UniformTensor R k n) (i : Fin k → Fin n) :
    blockContract A B i = ∑ j : Fin k → Fin n, A (Fin.append i j) * B j := by rfl

/-- Mode-`k` contractive product `𝒜 ×_{(k)} B` of `A ∈ 𝒯_{m; n}` with a matrix `B ∈ R^{n × p}`,
producing a mixed-mode tensor with mode `k` of size `p` and entries
`∑_{j=1}^n A_{i₁…i_{k-1} j i_{k+1}…i_m} B_{j, i_k}` (Section 1, `\label{eq1-8}`).
Defined via `Matrix.modeProd k Bᵀ A`. -/
def modeMatrixProd {R : Type*} [CommSemiring R] {m n p : ℕ} (k : Fin m)
    (A : UniformTensor R m n) (B : Matrix (Fin n) (Fin p) R) :
    ((d : Fin m) → Fin (Function.update (fun _ : Fin m ↦ n) k p d)) → R :=
  Matrix.modeProd k Bᵀ A

theorem modeMatrixProd_def {R : Type*} [CommSemiring R] {m n p : ℕ} (k : Fin m)
    (A : UniformTensor R m n) (B : Matrix (Fin n) (Fin p) R) :
    modeMatrixProd k A B = Matrix.modeProd k Bᵀ A := by rfl

@[simp, grind =] theorem modeMatrixProd_apply {R : Type*} [CommSemiring R] {m n p : ℕ} (k : Fin m)
    (A : UniformTensor R m n) (B : Matrix (Fin n) (Fin p) R)
    (i : (d : Fin m) → Fin (Function.update (fun _ : Fin m ↦ n) k p d)) :
    modeMatrixProd k A B i =
      ∑ j : Fin n, A (Matrix.updateModeIndex k i j) *
        B j (Fin.cast (Function.update_self k p (fun _ : Fin m ↦ n)) (i k)) := by
  rw [modeMatrixProd, Matrix.modeProd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- For `m = 2`, mode-`2` (index `1 : Fin 2`) contractive product with `B ∈ R^{n × p}` reduces to
ordinary matrix multiplication `A * B` (Section 1, line 341). -/
theorem modeMatrixProd_two_one {R : Type*} [CommSemiring R] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (idx : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ n) 1 p d)) :
    modeMatrixProd (1 : Fin 2) ((matrixTensorEquiv R n).symm A) B idx =
      (A * B)
        (Fin.cast (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) p (fun _ : Fin 2 ↦ n))
          (idx 0))
        (Fin.cast (Function.update_self (1 : Fin 2) p (fun _ : Fin 2 ↦ n)) (idx 1)) := by
  rw [modeMatrixProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [matrixTensorEquiv_symm_apply, Matrix.updateModeIndex_same,
    Matrix.updateModeIndex_ne (by decide)]

/-- For `m = 2`, mode-`1` (index `0 : Fin 2`) contractive product with `B ∈ R^{n × p}` evaluates
to `(Bᵀ * A)_{i₁, i₂} = (Aᵀ * B)_{i₂, i₁}` (Section 1, line 341). -/
theorem modeMatrixProd_two_zero {R : Type*} [CommSemiring R] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (idx : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ n) 0 p d)) :
    modeMatrixProd (0 : Fin 2) ((matrixTensorEquiv R n).symm A) B idx =
      (Aᵀ * B)
        (Fin.cast (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) p (fun _ : Fin 2 ↦ n))
          (idx 1))
        (Fin.cast (Function.update_self (0 : Fin 2) p (fun _ : Fin 2 ↦ n)) (idx 0)) := by
  rw [modeMatrixProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [matrixTensorEquiv_symm_apply, Matrix.updateModeIndex_same,
    Matrix.updateModeIndex_ne (by decide), Matrix.transpose_apply]

/-- Equivalent `p × n` matrix form of `modeMatrixProd_two_zero`: `(A ×_{(1)} B)_{i₁, i₂} =
(Bᵀ * A)_{i₁, i₂}` (repairing the transpose claim `A ×_{(1)} B = Aᵀ B` on line 341). -/
theorem modeMatrixProd_two_zero_eq_transpose_mul {R : Type*} [CommSemiring R] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (idx : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ n) 0 p d)) :
    modeMatrixProd (0 : Fin 2) ((matrixTensorEquiv R n).symm A) B idx =
      (Bᵀ * A)
        (Fin.cast (Function.update_self (0 : Fin 2) p (fun _ : Fin 2 ↦ n)) (idx 0))
        (Fin.cast (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) p (fun _ : Fin 2 ↦ n))
          (idx 1)) := by
  rw [modeMatrixProd_two_zero, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.transpose_apply, mul_comm]

/-- Counterexample witnessing that for `m = 2`, mode-`1` contractive product `A ×_{(1)} B`
(`\label{eq1-8}`) does not in general equal `Aᵀ B` (Section 1, line 341), even for square
`2 × 2` real matrices: for `A = [[1, 0], [0, 0]]` and `B = [[0, 1], [0, 0]]`,
`(A ×_{(1)} B)_{0, 1} = (Bᵀ A)_{0, 1} = 0 ≠ 1 = (Aᵀ B)_{0, 1}`. -/
theorem not_modeMatrixProd_two_zero_eq_transpose_mul :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ)
      (idx : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ 2) 0 2 d)),
      modeMatrixProd (0 : Fin 2) ((matrixTensorEquiv ℝ 2).symm A) B idx ≠
        (Aᵀ * B)
          (Fin.cast (Function.update_self (0 : Fin 2) 2 (fun _ : Fin 2 ↦ 2)) (idx 0))
          (Fin.cast (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) 2
            (fun _ : Fin 2 ↦ 2)) (idx 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let idx : (d : Fin 2) → Fin (Function.update (fun _ : Fin 2 ↦ 2) 0 2 d) :=
    fun d ↦ Fin.cast (by fin_cases d <;> rfl) d
  refine ⟨A, B, idx, ?_⟩
  rw [modeMatrixProd_two_zero]
  have h0 : Fin.cast (Function.update_self (0 : Fin 2) 2 (fun _ : Fin 2 ↦ 2)) (idx 0) = 0 := by
    rfl
  have h1 : Fin.cast (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) 2
      (fun _ : Fin 2 ↦ 2)) (idx 1) = 1 := by
    rfl
  rw [h0, h1]
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- Last-mode contractive product `𝒜 x ∈ 𝒯_{m; n}` of an `(m + 1)`-th order tensor
`A ∈ 𝒯_{m+1; n}` with a vector `x ∈ R^n`: `(𝒜 x)_{i₁…iₘ} = ∑_{j=1}^n A_{i₁…iₘ j} x_j`
(used in Section 1 line 342 and Section 3 Theorems 3.2, 3.9). -/
def lastModeVecContract {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : UniformTensor R (m + 1) n) (x : Fin n → R) : UniformTensor R m n :=
  fun σ ↦ ∑ j : Fin n, A (Fin.snoc σ j) * x j

theorem lastModeVecContract_def {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : UniformTensor R (m + 1) n) (x : Fin n → R) :
    lastModeVecContract A x = fun σ ↦ ∑ j : Fin n, A (Fin.snoc σ j) * x j := by rfl

@[simp, grind =] theorem lastModeVecContract_apply {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : UniformTensor R (m + 1) n) (x : Fin n → R) (σ : Fin m → Fin n) :
    lastModeVecContract A x σ = ∑ j : Fin n, A (Fin.snoc σ j) * x j := by rfl

@[simp, grind =] theorem lastModeVecContract_zero_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (x : Fin n → R) :
    lastModeVecContract (0 : UniformTensor R (m + 1) n) x = 0 := by
  ext σ; simp [lastModeVecContract]

@[simp, grind =] theorem lastModeVecContract_zero_right {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : UniformTensor R (m + 1) n) :
    lastModeVecContract A 0 = 0 := by
  ext σ; simp [lastModeVecContract]

@[simp, grind =] theorem lastModeVecContract_add_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (A B : UniformTensor R (m + 1) n) (x : Fin n → R) :
    lastModeVecContract (A + B) x = lastModeVecContract A x + lastModeVecContract B x := by
  ext σ; simp [lastModeVecContract, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem lastModeVecContract_sub_left {R : Type*} [CommRing R] {m n : ℕ}
    (A B : UniformTensor R (m + 1) n) (x : Fin n → R) :
    lastModeVecContract (A - B) x = lastModeVecContract A x - lastModeVecContract B x := by
  ext σ; simp [lastModeVecContract, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem lastModeVecContract_smul_left {R : Type*} [CommSemiring R] {m n : ℕ}
    (c : R) (A : UniformTensor R (m + 1) n) (x : Fin n → R) :
    lastModeVecContract (c • A) x = c • lastModeVecContract A x := by
  ext σ; simp [lastModeVecContract, mul_assoc, Finset.mul_sum]

@[simp, grind =] theorem lastModeVecContract_outerProd {R : Type*} [CommSemiring R] {m n : ℕ}
    (u : Fin (m + 1) → Fin n → R) (x : Fin n → R) :
    lastModeVecContract (Matrix.outerProd u) x =
      (u (Fin.last m) ⬝ᵥ x) • Matrix.outerProd (Fin.init u) := by
  ext σ
  simp only [lastModeVecContract_apply, Matrix.outerProd_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Fin.init]
  have hprod : ∀ j : Fin n,
      (∏ k : Fin (m + 1), u k (@Fin.snoc m (fun _ ↦ Fin n) σ j k)) =
        (∏ k : Fin m, u k.castSucc (σ k)) * u (Fin.last m) j := by
    intro j
    rw [Fin.prod_univ_castSucc]
    simp
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum, mul_comm]

/-! ### 4. The alternation operator `ℒ` and Grassmann (Plücker) tensors (`eq1-9`–`eq1-10`) -/

/-- The alternation linear operator `ℒ = ∑_{σ ∈ 𝒫ₘ} (-1)^{τ(σ)} σ` on `𝒯_{m; n}`
(Section 1, `\label{eq1-9}`), defined so that `[ℒ(v₁ × ⋯ × vₘ)]_η = ∑_σ sgn(σ) ∏_k v_{σ(k), η(k)}`.
-/
def alternatingOp (R : Type*) [CommRing R] (m n : ℕ) :
    UniformTensor R m n →ₗ[R] UniformTensor R m n :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • (Matrix.permuteModes R σ).toLinearMap

theorem alternatingOp_def (R : Type*) [CommRing R] (m n : ℕ) :
    alternatingOp R m n =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) • (Matrix.permuteModes R σ).toLinearMap := by rfl

@[simp, grind =] theorem alternatingOp_apply {R : Type*} [CommRing R] {m n : ℕ}
    (A : UniformTensor R m n) (η : Fin m → Fin n) :
    alternatingOp R m n A η =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • A (η ∘ σ.symm) := by
  rw [alternatingOp, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, LinearEquiv.coe_coe, Matrix.permuteModes_apply]
  have hpi : Equiv.piCongrLeft (fun _ : Fin m ↦ Fin n) σ η = η ∘ σ.symm := by
    ext k; simp [Equiv.piCongrLeft_apply]
  rw [hpi]

/-- Applying `alternatingOp` produces an anti-symmetric tensor. -/
theorem isAntisymmetricTensor_alternatingOp {R : Type*} [CommRing R] {m n : ℕ}
    (A : UniformTensor R m n) :
    IsAntisymmetricTensor (alternatingOp R m n A) := by
  intro τ η
  simp only [alternatingOp_apply, Finset.smul_sum]
  refine (Equiv.sum_comp (Equiv.mulRight τ) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change (Equiv.Perm.sign (σ * τ) : ℤ) • A ((η ∘ τ) ∘ (σ * τ).symm) =
    (Equiv.Perm.sign τ : ℤ) • (Equiv.Perm.sign σ : ℤ) • A (η ∘ σ.symm)
  have hcomp : (η ∘ τ) ∘ (σ * τ).symm = η ∘ σ.symm := by
    funext k
    change η (τ ((σ * τ)⁻¹ k)) = η (σ⁻¹ k)
    simp [_root_.mul_inv_rev]
  rw [hcomp, map_mul, mul_comm (Equiv.Perm.sign σ) (Equiv.Perm.sign τ), Units.val_mul, mul_smul]

/-- On any anti-symmetric tensor `A`, `ℒ(A) = m! • A`. -/
theorem alternatingOp_of_isAntisymmetricTensor {R : Type*} [CommRing R] {m n : ℕ}
    {A : UniformTensor R m n} (hA : IsAntisymmetricTensor A) :
    alternatingOp R m n A = m.factorial • A := by
  ext η
  simp only [alternatingOp_apply, Pi.smul_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℤ) • A (η ∘ σ.symm) = A η := by
    intro σ
    rw [hA σ.symm η, Equiv.Perm.sign_symm, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Repaired operator composition identity for `\label{eq1-9}` (Section 1, line 353):
`ℒ ∘ ℒ = m! • ℒ` on `𝒯_{m; n}` (whereas the prose writes `ℒ² = ℒ`, which omits `m!`). -/
theorem alternatingOp_comp_alternatingOp (R : Type*) [CommRing R] (m n : ℕ) :
    (alternatingOp R m n).comp (alternatingOp R m n) = m.factorial • alternatingOp R m n := by
  apply LinearMap.ext
  intro A
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  exact alternatingOp_of_isAntisymmetricTensor (isAntisymmetricTensor_alternatingOp A)

/-- The Grassmann (or Plücker) tensor `𝒫[v₁, …, vₘ] = v₁ ∧ ⋯ ∧ vₘ = ℒ(v₁ × ⋯ × vₘ) ∈ 𝒯_{m; n}`
associated with `m` vectors `v : Fin m → Fin n → R` (Section 1, `\label{eq1-10}`). -/
def grassmannTensor {R : Type*} [CommRing R] {m n : ℕ} (v : Fin m → Fin n → R) :
    UniformTensor R m n :=
  alternatingOp R m n (Matrix.outerProd v)

theorem grassmannTensor_def {R : Type*} [CommRing R] {m n : ℕ} (v : Fin m → Fin n → R) :
    grassmannTensor v = alternatingOp R m n (Matrix.outerProd v) := by rfl

@[simp, grind =] theorem grassmannTensor_apply {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (η : Fin m → Fin n) :
    grassmannTensor v η =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin m, v (σ k) (η k) := by
  rw [grassmannTensor, alternatingOp, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, LinearEquiv.coe_coe,
    Matrix.permuteModes_outerProd, Matrix.outerProd_apply]

/-- Every Grassmann tensor is anti-symmetric (Section 1, line 356). -/
theorem isAntisymmetricTensor_grassmannTensor {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) :
    IsAntisymmetricTensor (grassmannTensor v) :=
  isAntisymmetricTensor_alternatingOp (Matrix.outerProd v)

/-- The elementary `2 × 2` anti-symmetric matrix `E₂ = [[0, 1], [-1, 0]]`
(Section 2, `\label{eq2-4}`). -/
def elementaryAntisym2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

theorem elementaryAntisym2_def (R : Type*) [Ring R] :
    elementaryAntisym2 R = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

@[simp] theorem elementaryAntisym2_zero_zero (R : Type*) [Ring R] :
    elementaryAntisym2 R 0 0 = 0 := by rfl

@[simp] theorem elementaryAntisym2_zero_one (R : Type*) [Ring R] :
    elementaryAntisym2 R 0 1 = 1 := by rfl

@[simp] theorem elementaryAntisym2_one_zero (R : Type*) [Ring R] :
    elementaryAntisym2 R 1 0 = -1 := by rfl

@[simp] theorem elementaryAntisym2_one_one (R : Type*) [Ring R] :
    elementaryAntisym2 R 1 1 = 0 := by rfl

/-- The Plücker matrix `P[X, Y] = X Yᵀ - Y Xᵀ ∈ R^{n × n}` associated with two vectors
`X, Y : Fin n → R` (Section 3, `\label{eq:Pluckline1}`). -/
def pluckerMatrix {R : Type*} [CommRing R] {n : ℕ} (X Y : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.vecMulVec X Y - Matrix.vecMulVec Y X

theorem pluckerMatrix_def {R : Type*} [CommRing R] {n : ℕ} (X Y : Fin n → R) :
    pluckerMatrix X Y = Matrix.vecMulVec X Y - Matrix.vecMulVec Y X := by rfl

@[simp, grind =] theorem pluckerMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Fin n → R) (i j : Fin n) :
    pluckerMatrix X Y i j = X i * Y j - Y i * X j := by
  simp [pluckerMatrix, Matrix.vecMulVec_apply]

/-- For `m = 2`, `matrixTensorEquiv` identifies `grassmannTensor ![X, Y]` with `pluckerMatrix X Y`
(`\label{eq:Pluckline1}`). -/
theorem matrixTensorEquiv_grassmannTensor_two {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Fin n → R) :
    matrixTensorEquiv R n (grassmannTensor ![X, Y]) = pluckerMatrix X Y := by
  ext i j
  rw [matrixTensorEquiv_apply, grassmannTensor_apply, pluckerMatrix_apply]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, sub_eq_add_neg]

/-- Skew-symmetry `(P[X, Y])ᵀ = -P[X, Y]` of the Plücker matrix. -/
theorem transpose_pluckerMatrix {R : Type*} [CommRing R] {n : ℕ} (X Y : Fin n → R) :
    (pluckerMatrix X Y)ᵀ = -pluckerMatrix X Y := by
  ext i j
  simp [pluckerMatrix_apply, mul_comm]

/-- Counterexample witnessing that the unscaled operator `ℒ` of `\label{eq1-9}` is not idempotent
for `m = n = 2` over `ℝ` (`ℒ(ℒ(e₀ × e₁)) = 2 • ℒ(e₀ × e₁) ≠ ℒ(e₀ × e₁)`). -/
theorem not_alternatingOp_idem_fin_two :
    (alternatingOp ℝ 2 2).comp (alternatingOp ℝ 2 2) ≠ alternatingOp ℝ 2 2 := by
  intro h
  let T : UniformTensor ℝ 2 2 := Matrix.outerProd ![![1, 0], ![0, 1]]
  have hval : alternatingOp ℝ 2 2 T ![0, 1] = 1 := by
    have hmat := congr_fun (congr_fun
      (matrixTensorEquiv_grassmannTensor_two (![(1 : ℝ), 0]) (![0, 1])) 0) 1
    rw [matrixTensorEquiv_apply, pluckerMatrix_apply, grassmannTensor_def] at hmat
    simpa [T] using hmat
  have h2 := congr_fun (LinearMap.congr_fun h T) ![0, 1]
  rw [alternatingOp_comp_alternatingOp] at h2
  change (2 : ℕ) • alternatingOp ℝ 2 2 T ![0, 1] = alternatingOp ℝ 2 2 T ![0, 1] at h2
  rw [hval] at h2
  norm_num at h2

end Papers.arxiv_2208_11023
