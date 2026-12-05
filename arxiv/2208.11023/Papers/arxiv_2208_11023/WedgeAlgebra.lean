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
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Grassmann Tensors: Wedge Product Algebra and Triple Wedge Identity

This module formalizes the tensor-vector and general tensor wedge products of Section 2
(`main.tex`, lines 441–495) of Changqing Xu, Kaijie Xu, Jun Wang, and Jingxuan Bai, *Grassmann
Tensors and their Applications in Multiview Geometry* (`arXiv:2208.11023`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2208.11023».vecToTensor1`, `Papers.«arxiv-2208.11023».tensorVecModeProd`,
  `Papers.«arxiv-2208.11023».tensorVecWedge`, `Papers.«arxiv-2208.11023».vecTensorWedge`:
  embedding of vectors as order-1 tensors, mode-`k` tensor-vector outer products
  `𝒜 ×_{\hat{k}} b`, and tensor-vector wedge products (`\label{eq2-5}`).
* `Papers.«arxiv-2208.11023».idMatTensor`,
  `Papers.«arxiv-2208.11023».homogPoly_tensorVecWedge_idMatTensor`,
  `Papers.«arxiv-2208.11023».not_exm2_5_homogPoly_eq_sum_cube`: Example 2.5 (`\label{exm2-5}`)
  entry formulas, `(I_n ∧ a) x^3 = ⟨x, x⟩ ⟨a, x⟩`, and the `n = 2` counterexample to the second
  equality `⟨x, x⟩ ⟨a, x⟩ = ∑_i a_i x_i^3`.
* `Papers.«arxiv-2208.11023».shufflePerm`, `Papers.«arxiv-2208.11023».tensorWedge`,
  `Papers.«arxiv-2208.11023».tensorWedge_one_right`,
  `Papers.«arxiv-2208.11023».tensorWedge_one_left`,
  `Papers.«arxiv-2208.11023».tensorWedge_grassmannTensor`: general tensor wedge product
  (`\label{eq2-8}`), its comparison with `tensorVecWedge` / `vecTensorWedge`, and Grassmann
  multiplication.
* `Papers.«arxiv-2208.11023».prop2_6_right`, `Papers.«arxiv-2208.11023».prop2_6_left`:
  Proposition 2.6 (`\label{pro2-6}`, `\label{eq2-6}`) for `(a ∧ b) ∧ c = a ∧ (b ∧ c) = a ∧ b ∧ c`.

## Source correspondence

* Section 2 (`main.tex`, lines 441–488):
  - Equation `\label{eq2-5}`: `tensorVecModeProd`, `tensorVecWedge`, `vecTensorWedge`,
    `tensorWedge_one_right`, `tensorWedge_one_left`.
  - Example `\label{exm2-5}`: `idMatTensor`, `tensorVecWedge_idMatTensor_diag`,
    `tensorVecWedge_idMatTensor_two_eq`, `tensorVecWedge_idMatTensor_distinct`,
    `homogPoly_tensorVecWedge_idMatTensor`, `not_exm2_5_homogPoly_eq_sum_cube`.
  - Proposition `\label{pro2-6}` (`\label{eq2-6}`): `prop2_6_right`, `prop2_6_left`.
  - Equation `\label{eq2-8}`: `shufflePerm`, `tensorWedge`, `tensorWedge_grassmannTensor`.

## Formalization notes

1. Example 2.5 (`main.tex`, line 457): `(I_n ∧ a) x^3 = ⟨x, x⟩ ⟨a, x⟩` holds identically, but
   the second equality `⟨x, x⟩ ⟨a, x⟩ = ∑_{i=1}^n a_i x_i^3` fails for `n ≥ 2`
   (`not_exm2_5_homogPoly_eq_sum_cube`).
-/

public section

namespace Papers.arxiv_2208_11023

open Matrix

/-! ### 1. Tensor-vector wedge product (`eq2-5`) and Example 2.5 (`exm2-5`) -/

/-- Canonical embedding of a vector `b : Fin n → R` as a `1`-st order tensor
`UniformTensor R 1 n`. -/
def vecToTensor1 {R : Type*} {n : ℕ} (b : Fin n → R) : UniformTensor R 1 n :=
  fun σ ↦ b (σ 0)

theorem vecToTensor1_def {R : Type*} {n : ℕ} (b : Fin n → R) :
    vecToTensor1 b = fun σ ↦ b (σ 0) := by rfl

@[simp, grind =] theorem vecToTensor1_apply {R : Type*} {n : ℕ} (b : Fin n → R)
    (σ : Fin 1 → Fin n) : vecToTensor1 b σ = b (σ 0) := by rfl

/-- The Grassmann tensor of a single vector `![b]` equals `vecToTensor1 b`. -/
@[simp] theorem grassmannTensor_one {R : Type*} [CommRing R] {n : ℕ} (b : Fin n → R) :
    grassmannTensor ![b] = vecToTensor1 b := by
  ext σ
  simp [grassmannTensor_apply, vecToTensor1_apply]

/-- Mode-`k` tensor-vector outer product `𝒜 ×_{\hat{k}} b ∈ 𝒯_{m+1; n}` assigning mode `k` to
`b` and the remaining `m` modes in increasing order to `A` (`\label{eq2-5}`). -/
def tensorVecModeProd {R : Type*} [CommSemiring R] {m n : ℕ} (k : Fin (m + 1))
    (A : UniformTensor R m n) (b : Fin n → R) : UniformTensor R (m + 1) n :=
  fun σ ↦ A (σ ∘ k.succAbove) * b (σ k)

theorem tensorVecModeProd_def {R : Type*} [CommSemiring R] {m n : ℕ} (k : Fin (m + 1))
    (A : UniformTensor R m n) (b : Fin n → R) :
    tensorVecModeProd k A b = fun σ ↦ A (σ ∘ k.succAbove) * b (σ k) := by rfl

@[simp, grind =] theorem tensorVecModeProd_apply {R : Type*} [CommSemiring R] {m n : ℕ}
    (k : Fin (m + 1)) (A : UniformTensor R m n) (b : Fin n → R) (σ : Fin (m + 1) → Fin n) :
    tensorVecModeProd k A b σ = A (σ ∘ k.succAbove) * b (σ k) := by rfl

/-- Cardinality of the complement of a singleton `{k}ᶜ` in `Fin (m + 1)`. -/
theorem card_compl_singleton {m : ℕ} (k : Fin (m + 1)) :
    ({k}ᶜ : Finset (Fin (m + 1))).card = m := by
  have h := Finset.card_compl ({k} : Finset (Fin (m + 1)))
  rw [Finset.card_singleton, Fintype.card_fin] at h
  omega

/-- The order embedding of `{k}ᶜ ⊆ Fin (m + 1)` coincides with `k.succAbove`. -/
theorem orderEmbOfFin_compl_singleton {m : ℕ} (k : Fin (m + 1)) :
    ⇑(({k}ᶜ : Finset (Fin (m + 1))).orderEmbOfFin (card_compl_singleton k)) = k.succAbove :=
  (Finset.orderEmbOfFin_unique (card_compl_singleton k)
    (fun i ↦ Finset.mem_compl.mpr (fun h ↦ Fin.succAbove_ne k i (Finset.mem_singleton.mp h)))
    (Fin.strictMono_succAbove k)).symm

/-- The unique element of `({k}ᶜ)ᶜ` in `Fin (m + 1)` is `k`. -/
theorem orderEmbOfFin_compl_compl_singleton {m : ℕ} (k : Fin (m + 1)) :
    (({k}ᶜ : Finset (Fin (m + 1)))ᶜ.orderEmbOfFin
      (card_compl_of_card_eq (card_compl_singleton k))) 0 = k := by
  have hmem := Finset.orderEmbOfFin_mem ({k}ᶜ : Finset (Fin (m + 1)))ᶜ
    (card_compl_of_card_eq (card_compl_singleton k)) 0
  have hmem' : (({k}ᶜ : Finset (Fin (m + 1)))ᶜ.orderEmbOfFin
      (card_compl_of_card_eq (card_compl_singleton k))) 0 ∈ ({k} : Finset (Fin (m + 1))) := by
    simpa only [compl_compl] using hmem
  exact Finset.mem_singleton.mp hmem'

/-- `tensorVecModeProd k A b` coincides with `subsetOuterProd ({k}ᶜ)` applied to `A` and
`vecToTensor1 b`. -/
theorem tensorVecModeProd_eq_subsetOuterProd {R : Type*} [CommSemiring R] {m n : ℕ}
    (k : Fin (m + 1)) (A : UniformTensor R m n) (b : Fin n → R) :
    tensorVecModeProd k A b =
      subsetOuterProd ({k}ᶜ : Finset (Fin (m + 1))) (card_compl_singleton k)
        A (vecToTensor1 b) := by
  ext σ
  simp only [tensorVecModeProd_apply, subsetOuterProd_apply, vecToTensor1_apply,
    orderEmbOfFin_compl_singleton, orderEmbOfFin_compl_compl_singleton]
  rfl

/-- Tensor-vector wedge product `𝒜 ∧ b = ∑_{k=1}^{m+1} (-1)^{k-1} 𝒜 ×_{\hat{k}} b`
(Section 2, `\label{eq2-5}`). -/
def tensorVecWedge {R : Type*} [CommRing R] {m n : ℕ}
    (A : UniformTensor R m n) (b : Fin n → R) : UniformTensor R (m + 1) n :=
  ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • tensorVecModeProd k A b

theorem tensorVecWedge_def {R : Type*} [CommRing R] {m n : ℕ}
    (A : UniformTensor R m n) (b : Fin n → R) :
    tensorVecWedge A b =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • tensorVecModeProd k A b := by rfl

@[simp, grind =] theorem tensorVecWedge_apply {R : Type*} [CommRing R] {m n : ℕ}
    (A : UniformTensor R m n) (b : Fin n → R) (σ : Fin (m + 1) → Fin n) :
    tensorVecWedge A b σ =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • (A (σ ∘ k.succAbove) * b (σ k)) := by
  simp [tensorVecWedge]

/-- Left vector-tensor wedge product `a ∧ ℬ = ∑_{k=1}^{m+1} (-1)^{k-1} ℬ ×_{\hat{k}} a`
(Section 2, Proposition 2.6). -/
def vecTensorWedge {R : Type*} [CommRing R] {m n : ℕ}
    (a : Fin n → R) (B : UniformTensor R m n) : UniformTensor R (m + 1) n :=
  ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • tensorVecModeProd k B a

theorem vecTensorWedge_def {R : Type*} [CommRing R] {m n : ℕ}
    (a : Fin n → R) (B : UniformTensor R m n) :
    vecTensorWedge a B =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • tensorVecModeProd k B a := by rfl

@[simp, grind =] theorem vecTensorWedge_apply {R : Type*} [CommRing R] {m n : ℕ}
    (a : Fin n → R) (B : UniformTensor R m n) (σ : Fin (m + 1) → Fin n) :
    vecTensorWedge a B σ =
      ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • (B (σ ∘ k.succAbove) * a (σ k)) := by
  simp [vecTensorWedge]

/-- The `n × n` identity matrix viewed as a `2`-nd order tensor `I_n ∈ 𝒯_{2; n}`. -/
def idMatTensor (R : Type*) [Semiring R] (n : ℕ) : UniformTensor R 2 n :=
  (matrixTensorEquiv R n).symm 1

theorem idMatTensor_def (R : Type*) [Semiring R] (n : ℕ) :
    idMatTensor R n = (matrixTensorEquiv R n).symm 1 := by rfl

@[simp, grind =] theorem idMatTensor_apply {R : Type*} [Semiring R] {n : ℕ}
    (σ : Fin 2 → Fin n) :
    idMatTensor R n σ = (1 : Matrix (Fin n) (Fin n) R) (σ 0) (σ 1) := by
  rw [idMatTensor_def, matrixTensorEquiv_symm_apply]

/-- Explicit entry formula for `I_n ∧ a` in Example 2.5 (`\label{exm2-5}`). -/
theorem tensorVecWedge_idMatTensor_apply {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (i j k : Fin n) :
    tensorVecWedge (idMatTensor R n) a ![i, j, k] =
      (1 : Matrix (Fin n) (Fin n) R) j k * a i -
        (1 : Matrix (Fin n) (Fin n) R) i k * a j +
          (1 : Matrix (Fin n) (Fin n) R) i j * a k := by
  rw [tensorVecWedge_apply, Fin.sum_univ_three]
  have h0 : (![i, j, k] ∘ (0 : Fin 3).succAbove) = ![j, k] := by ext r; fin_cases r <;> rfl
  have h1 : (![i, j, k] ∘ (1 : Fin 3).succAbove) = ![i, k] := by ext r; fin_cases r <;> rfl
  have h2 : (![i, j, k] ∘ (2 : Fin 3).succAbove) = ![i, j] := by ext r; fin_cases r <;> rfl
  rw [h0, h1, h2]
  simp only [idMatTensor_apply]
  have hr0 : (![j, k] : Fin 2 → Fin n) 0 = j := rfl
  have hr1 : (![j, k] : Fin 2 → Fin n) 1 = k := rfl
  have hs0 : (![i, k] : Fin 2 → Fin n) 0 = i := rfl
  have hs1 : (![i, k] : Fin 2 → Fin n) 1 = k := rfl
  have ht0 : (![i, j] : Fin 2 → Fin n) 0 = i := rfl
  have ht1 : (![i, j] : Fin 2 → Fin n) 1 = j := rfl
  have hw0 : (![i, j, k] : Fin 3 → Fin n) 0 = i := rfl
  have hw1 : (![i, j, k] : Fin 3 → Fin n) 1 = j := rfl
  have hw2 : (![i, j, k] : Fin 3 → Fin n) 2 = k := rfl
  rw [hr0, hr1, hs0, hs1, ht0, ht1, hw0, hw1, hw2]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul, Fin.val_two,
    neg_one_sq]
  ring

/-- Example 2.5 (`\label{exm2-5}`, line 452): diagonal entries `(I_n ∧ a)_{iii} = a_i`. -/
theorem tensorVecWedge_idMatTensor_diag {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (i : Fin n) :
    tensorVecWedge (idMatTensor R n) a ![i, i, i] = a i := by
  rw [tensorVecWedge_idMatTensor_apply]
  simp

/-- Example 2.5 (`\label{exm2-5}`, line 453): for `i ≠ j`,
`(I_n ∧ a)_{iij} = (I_n ∧ a)_{jii} = -(I_n ∧ a)_{iji} = a_j`. -/
theorem tensorVecWedge_idMatTensor_two_eq {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    tensorVecWedge (idMatTensor R n) a ![i, i, j] = a j ∧
      tensorVecWedge (idMatTensor R n) a ![j, i, i] = a j ∧
      tensorVecWedge (idMatTensor R n) a ![i, j, i] = -a j := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [tensorVecWedge_idMatTensor_apply] <;>
    simp [hij, hij.symm]

/-- Example 2.5 (`\label{exm2-5}`, line 454): `(I_n ∧ a)_{ijk} = 0` for pairwise distinct
indices `i, j, k`. -/
theorem tensorVecWedge_idMatTensor_distinct {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tensorVecWedge (idMatTensor R n) a ![i, j, k] = 0 := by
  rw [tensorVecWedge_idMatTensor_apply]
  simp [hij, hjk, hik]

/-- Example 2.5 (`\label{exm2-5}`, line 457, first equality):
`(I_n ∧ a) x^3 = ⟨x, x⟩ ⟨a, x⟩` for every `a, x : Fin n → R`. -/
theorem homogPoly_tensorVecWedge_idMatTensor {R : Type*} [CommRing R] {n : ℕ}
    (a x : Fin n → R) :
    homogPoly (tensorVecWedge (idMatTensor R n) a) x = (x ⬝ᵥ x) * (a ⬝ᵥ x) := by
  rw [homogPoly_def]
  let e : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n :=
    { toFun := fun σ ↦ (σ 0, σ 1, σ 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun σ ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ i j k : Fin n,
      tensorVecWedge (idMatTensor R n) a (e.symm (i, j, k)) *
        ∏ r : Fin 3, x (e.symm (i, j, k) r) =
      (if j = k then a i * (x i * x j * x k) else 0) -
        (if i = k then a j * (x i * x j * x k) else 0) +
        (if i = j then a k * (x i * x j * x k) else 0) := by
    intro i j k
    change tensorVecWedge (idMatTensor R n) a ![i, j, k] * ∏ r : Fin 3, x (![i, j, k] r) = _
    rw [tensorVecWedge_idMatTensor_apply, Fin.prod_univ_three]
    have h0 : (![i, j, k] : Fin 3 → Fin n) 0 = i := rfl
    have h1 : (![i, j, k] : Fin 3 → Fin n) 1 = j := rfl
    have h2 : (![i, j, k] : Fin 3 → Fin n) 2 = k := rfl
    rw [h0, h1, h2]
    simp only [Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if j = k then a i * (x i * x j * x k) else 0) = (x ⬝ᵥ x) * (a ⬝ᵥ x) := by
    have hstep : ∀ i j : Fin n,
        (∑ k : Fin n, if j = k then a i * (x i * x j * x k) else 0) =
          a i * (x i * x j * x j) := fun i j ↦ by
      simp [Finset.sum_ite_eq]
    simp_rw [hstep]
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i = k then a j * (x i * x j * x k) else 0) = (x ⬝ᵥ x) * (a ⬝ᵥ x) := by
    have hstep : ∀ i j : Fin n,
        (∑ k : Fin n, if i = k then a j * (x i * x j * x k) else 0) =
          a j * (x i * x j * x i) := fun i j ↦ by
      simp [Finset.sum_ite_eq]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i = j then a k * (x i * x j * x k) else 0) = (x ⬝ᵥ x) * (a ⬝ᵥ x) := by
    have hstep : ∀ i j : Fin n,
        (∑ k : Fin n, if i = j then a k * (x i * x j * x k) else 0) =
          if i = j then ∑ k : Fin n, a k * (x i * x j * x k) else 0 := fun i j ↦ by
      split_ifs <;> simp
    simp_rw [hstep]
    have hstep2 : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then ∑ k : Fin n, a k * (x i * x j * x k) else 0) =
          ∑ k : Fin n, a k * (x i * x i * x k) := fun i ↦ by
      simp [Finset.sum_ite_eq]
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs1, hs2, hs3]
  ring

/-- Erratum counterexample for Example 2.5 (`\label{exm2-5}`, line 457): for `n = 2`,
nonzero `a = ![1, 0]`, and `x = ![1, 1]`, `(I_2 ∧ a) x^3 = ⟨x, x⟩ ⟨a, x⟩ = 2 ≠ 1 = ∑_i a_i x_i^3`.
-/
theorem not_exm2_5_homogPoly_eq_sum_cube :
    ∃ (a x : Fin 2 → ℝ), a ≠ 0 ∧
      homogPoly (tensorVecWedge (idMatTensor ℝ 2) a) x ≠ ∑ i : Fin 2, a i * x i ^ 3 := by
  refine ⟨![1, 0], ![1, 1], ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · rw [homogPoly_tensorVecWedge_idMatTensor]
    simp [dotProduct, Fin.sum_univ_two]

/-! ### 2. Shuffle permutations, general tensor wedge (`eq2-8`), and Proposition 2.6 -/

/-- Order-preserving bijection `Fin p ⊕ Fin q ≃ Fin (p + q)` sending `Sum.inl` onto `θ` and
`Sum.inr` onto `θᶜ`. -/
noncomputable def shuffleEquiv {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p) :
    Fin p ⊕ Fin q ≃ Fin (p + q) :=
  Equiv.ofBijective
    (Sum.elim (θ.orderEmbOfFin hθ) (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ)))
    (by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        cases x with
        | inl i =>
          cases y with
          | inl j => exact congr_arg Sum.inl ((θ.orderEmbOfFin hθ).injective hxy)
          | inr j =>
            have hi : θ.orderEmbOfFin hθ i ∈ θ := Finset.orderEmbOfFin_mem θ hθ i
            have hj : θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) j ∈ θᶜ :=
              Finset.orderEmbOfFin_mem θᶜ (card_compl_of_card_eq hθ) j
            have heq : θ.orderEmbOfFin hθ i =
                θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) j := hxy
            rw [← heq, Finset.mem_compl] at hj
            exact (hj hi).elim
        | inr i =>
          cases y with
          | inl j =>
            have hi : θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) i ∈ θᶜ :=
              Finset.orderEmbOfFin_mem θᶜ (card_compl_of_card_eq hθ) i
            have hj : θ.orderEmbOfFin hθ j ∈ θ := Finset.orderEmbOfFin_mem θ hθ j
            have heq : θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) i =
                θ.orderEmbOfFin hθ j := hxy
            rw [heq, Finset.mem_compl] at hi
            exact (hi hj).elim
          | inr j =>
            exact congr_arg Sum.inr
              ((θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ)).injective hxy)
      · intro k
        by_cases hk : k ∈ θ
        · have hk' : k ∈ Set.range (θ.orderEmbOfFin hθ) := by
            rw [Finset.range_orderEmbOfFin]; exact hk
          rcases hk' with ⟨i, rfl⟩
          exact ⟨Sum.inl i, rfl⟩
        · have hk' : k ∈ Set.range (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ)) := by
            rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_compl]; exact hk
          rcases hk' with ⟨j, rfl⟩
          exact ⟨Sum.inr j, rfl⟩)

@[simp] theorem shuffleEquiv_inl {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (r : Fin p) : shuffleEquiv θ hθ (.inl r) = θ.orderEmbOfFin hθ r := by rfl

@[simp] theorem shuffleEquiv_inr {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (s : Fin q) :
    shuffleEquiv θ hθ (.inr s) = θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) s := by rfl

/-- The `(p, q)`-shuffle permutation `shufflePerm θ hθ : Equiv.Perm (Fin (p + q))` placing the
increasing elements of `θ` in the first `p` positions and those of `θᶜ` in the last `q` positions
(`\label{eq2-8}`). -/
noncomputable def shufflePerm {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans (shuffleEquiv θ hθ)

theorem shufflePerm_def {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p) :
    shufflePerm θ hθ = finSumFinEquiv.symm.trans (shuffleEquiv θ hθ) := by rfl

@[simp, grind =] theorem shufflePerm_castAdd {p q : ℕ} (θ : Finset (Fin (p + q)))
    (hθ : θ.card = p) (r : Fin p) :
    shufflePerm θ hθ (Fin.castAdd q r) = θ.orderEmbOfFin hθ r := by
  change shuffleEquiv θ hθ (finSumFinEquiv.symm (finSumFinEquiv (.inl r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp, grind =] theorem shufflePerm_natAdd {p q : ℕ} (θ : Finset (Fin (p + q)))
    (hθ : θ.card = p) (s : Fin q) :
    shufflePerm θ hθ (Fin.natAdd p s) = θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ) s := by
  change shuffleEquiv θ hθ (finSumFinEquiv.symm (finSumFinEquiv (.inr s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- `subsetOuterProd θ hθ A B` is `tensorOuterProd A B` precomposed with `shufflePerm θ hθ`. -/
theorem subsetOuterProd_eq_tensorOuterProd_comp_shufflePerm {R : Type*} [CommSemiring R]
    {p q n : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p)
    (A : UniformTensor R p n) (B : UniformTensor R q n) (σ : Fin (p + q) → Fin n) :
    subsetOuterProd θ hθ A B σ = tensorOuterProd A B (σ ∘ shufflePerm θ hθ) := by
  simp [subsetOuterProd_apply, tensorOuterProd_apply]

/-- Sign of a `(p, q)`-shuffle permutation `shufflePerm θ hθ`. -/
theorem sign_shufflePerm {p q : ℕ} (θ : Finset (Fin (p + q))) (hθ : θ.card = p) :
    Equiv.Perm.sign (shufflePerm θ hθ) =
      (-1 : ℤˣ) ^ (∑ a : Fin p, (θ.orderEmbOfFin hθ a : ℕ) + ∑ a : Fin p, (a : ℕ)) := by
  have h := TauCeti.sign_shuffle (rfl : p + q = p + q) (shuffleEquiv θ hθ)
    (θ.orderEmbOfFin hθ).strictMono (θᶜ.orderEmbOfFin (card_compl_of_card_eq hθ)).strictMono
  have heq : shufflePerm θ hθ =
      (finSumFinEquiv.trans (Fin.castOrderIso (rfl : p + q = p + q)).toEquiv).symm.trans
        (shuffleEquiv θ hθ) := by
    ext k
    rfl
  rw [heq]
  exact h

/-- Sign of the shuffle permutation associated with `{k}ᶜ ⊆ Fin (p + 1)`. -/
theorem sign_shufflePerm_compl_singleton {p : ℕ} (k : Fin (p + 1)) :
    (Equiv.Perm.sign (shufflePerm ({k}ᶜ : Finset (Fin (p + 1))) (card_compl_singleton k)) : ℤ) =
      (-1 : ℤ) ^ (p - (k : ℕ)) := by
  rw [sign_shufflePerm]
  have hord : ∀ a : Fin p,
      (({k}ᶜ : Finset (Fin (p + 1))).orderEmbOfFin (card_compl_singleton k) a : ℕ) =
        (k.succAbove a : ℕ) := fun a ↦ by rw [orderEmbOfFin_compl_singleton]
  simp_rw [hord]
  have htot1 : (∑ x : Fin (p + 1), (x : ℕ)) = (k : ℕ) + ∑ a : Fin p, (k.succAbove a : ℕ) := by
    rw [Fin.sum_univ_succAbove _ k]
  have htot2 : (∑ x : Fin (p + 1), (x : ℕ)) = p + ∑ a : Fin p, (a : ℕ) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_comm]
    rfl
  have hexp : ∑ a : Fin p, (k.succAbove a : ℕ) + ∑ a : Fin p, (a : ℕ) =
      (p - (k : ℕ)) + 2 * ∑ a : Fin p, (a : ℕ) := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_cast
  simp

/-- Sign of the shuffle permutation associated with `{k} ⊆ Fin (1 + m)` (`k : Fin (1 + m)`). -/
theorem sign_shufflePerm_singleton {m : ℕ} (k : Fin (1 + m)) :
    (Equiv.Perm.sign (shufflePerm ({k} : Finset (Fin (1 + m))) (Finset.card_singleton k)) : ℤ) =
      (-1 : ℤ) ^ (k : ℕ) := by
  rw [sign_shufflePerm]
  simp [Finset.orderEmbOfFin_singleton]

/-- General tensor wedge product `𝒜 ∧ ℬ = ∑_{θ ∈ Q_{p, p+q}} sgn(θ) 𝒜 ×_θ ℬ`
(Section 2, `\label{eq2-8}`). -/
noncomputable def tensorWedge {R : Type*} [CommRing R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) : UniformTensor R (p + q) n :=
  ∑ θ ∈ ((Finset.univ : Finset (Fin (p + q))).powersetCard p).attach,
    (Equiv.Perm.sign (shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2) : ℤ) •
      subsetOuterProd θ.1 (Finset.mem_powersetCard.mp θ.2).2 A B

theorem tensorWedge_def {R : Type*} [CommRing R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) :
    tensorWedge A B =
      ∑ θ ∈ ((Finset.univ : Finset (Fin (p + q))).powersetCard p).attach,
        (Equiv.Perm.sign (shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2) : ℤ) •
          subsetOuterProd θ.1 (Finset.mem_powersetCard.mp θ.2).2 A B := by rfl

@[simp, grind =] theorem tensorWedge_apply {R : Type*} [CommRing R] {p q n : ℕ}
    (A : UniformTensor R p n) (B : UniformTensor R q n) (σ : Fin (p + q) → Fin n) :
    tensorWedge A B σ =
      ∑ θ ∈ ((Finset.univ : Finset (Fin (p + q))).powersetCard p).attach,
        (Equiv.Perm.sign (shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2) : ℤ) •
          subsetOuterProd θ.1 (Finset.mem_powersetCard.mp θ.2).2 A B σ := by
  simp [tensorWedge]

@[simp] theorem tensorWedge_zero_left {R : Type*} [CommRing R] {p q n : ℕ}
    (B : UniformTensor R q n) : tensorWedge (0 : UniformTensor R p n) B = 0 := by
  ext σ; simp [tensorWedge_apply, subsetOuterProd_apply]

@[simp] theorem tensorWedge_zero_right {R : Type*} [CommRing R] {p q n : ℕ}
    (A : UniformTensor R p n) : tensorWedge A (0 : UniformTensor R q n) = 0 := by
  ext σ; simp [tensorWedge_apply, subsetOuterProd_apply]

@[simp] theorem tensorWedge_add_left {R : Type*} [CommRing R] {p q n : ℕ}
    (A₁ A₂ : UniformTensor R p n) (B : UniformTensor R q n) :
    tensorWedge (A₁ + A₂) B = tensorWedge A₁ B + tensorWedge A₂ B := by
  ext σ
  simp [tensorWedge_apply, subsetOuterProd_apply, add_mul, smul_add, Finset.sum_add_distrib]

@[simp] theorem tensorWedge_add_right {R : Type*} [CommRing R] {p q n : ℕ}
    (A : UniformTensor R p n) (B₁ B₂ : UniformTensor R q n) :
    tensorWedge A (B₁ + B₂) = tensorWedge A B₁ + tensorWedge A B₂ := by
  ext σ
  simp [tensorWedge_apply, subsetOuterProd_apply, mul_add, smul_add, Finset.sum_add_distrib]

@[simp] theorem tensorWedge_smul_left {R : Type*} [CommRing R] {p q n : ℕ}
    (c : R) (A : UniformTensor R p n) (B : UniformTensor R q n) :
    tensorWedge (c • A) B = c • tensorWedge A B := by
  ext σ
  simp only [tensorWedge_apply, subsetOuterProd_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem tensorWedge_smul_right {R : Type*} [CommRing R] {p q n : ℕ}
    (c : R) (A : UniformTensor R p n) (B : UniformTensor R q n) :
    tensorWedge A (c • B) = c • tensorWedge A B := by
  ext σ
  simp only [tensorWedge_apply, subsetOuterProd_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `tensorWedge` over finite sums in the left factor. -/
theorem tensorWedge_sum_left {R ι : Type*} [CommRing R] {p q n : ℕ}
    (s : Finset ι) (f : ι → UniformTensor R p n) (B : UniformTensor R q n) :
    tensorWedge (∑ i ∈ s, f i) B = ∑ i ∈ s, tensorWedge (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Exact comparison between `\label{eq2-8}` (`tensorWedge`) and `\label{eq2-5}` (`tensorVecWedge`):
`tensorWedge A (vecToTensor1 b) = (-1)^p • tensorVecWedge A b`. In particular, for even `p`
(such as `p = 2` in Example 2.5 and Proposition 2.6), the two definitions coincide identically. -/
theorem tensorWedge_one_right {R : Type*} [CommRing R] {p n : ℕ}
    (A : UniformTensor R p n) (b : Fin n → R) :
    tensorWedge A (vecToTensor1 b) = (-1 : ℤ) ^ p • tensorVecWedge A b := by
  ext σ
  rw [tensorWedge_apply, Pi.smul_apply, tensorVecWedge_apply, Finset.smul_sum]
  let f : Fin (p + 1) → {θ // θ ∈ (Finset.univ : Finset (Fin (p + 1))).powersetCard p} :=
    fun k ↦ ⟨{k}ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_compl_singleton k⟩⟩
  refine (Finset.sum_bij (fun k _ ↦ f k) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_).symm
  · intro k₁ _ k₂ _ h
    have h1 : ({k₁}ᶜ : Finset (Fin (p + 1))) = {k₂}ᶜ := congr_arg Subtype.val h
    have h2 : ({k₁} : Finset (Fin (p + 1))) = {k₂} := by
      simpa using congr_arg Compl.compl h1
    exact Finset.singleton_injective h2
  · intro ⟨θ, hθ⟩ _
    have hc : θᶜ.card = 1 := card_compl_of_card_eq (Finset.mem_powersetCard.mp hθ).2
    rcases Finset.card_eq_one.mp hc with ⟨k, hk⟩
    refine ⟨k, Finset.mem_univ k, ?_⟩
    apply Subtype.ext
    simpa [f] using (congr_arg Compl.compl hk).symm
  · intro k _
    change (-1 : ℤ) ^ p • (-1 : ℤ) ^ (k : ℕ) • (A (σ ∘ k.succAbove) * b (σ k)) =
      (Equiv.Perm.sign (shufflePerm ({k}ᶜ : Finset (Fin (p + 1))) (card_compl_singleton k)) : ℤ) •
        subsetOuterProd ({k}ᶜ : Finset (Fin (p + 1))) (card_compl_singleton k)
          A (vecToTensor1 b) σ
    rw [← tensorVecModeProd_eq_subsetOuterProd, tensorVecModeProd_apply,
      sign_shufflePerm_compl_singleton, smul_smul, ← pow_add]
    have hp : p + (k : ℕ) = (p - (k : ℕ)) + 2 * (k : ℕ) := by omega
    rw [hp, pow_add, pow_mul]
    simp

/-- Exact agreement between `tensorWedge (vecToTensor1 a) B` and `vecTensorWedge a B`,
up to the canonical index cast `Fin.cast (add_comm 1 m)`. -/
theorem tensorWedge_one_left {R : Type*} [CommRing R] {m n : ℕ}
    (a : Fin n → R) (B : UniformTensor R m n) (σ : Fin (m + 1) → Fin n) :
    tensorWedge (vecToTensor1 a) B (σ ∘ Fin.cast (add_comm 1 m)) = vecTensorWedge a B σ := by
  rw [tensorWedge_apply, vecTensorWedge_apply]
  let c : Fin (m + 1) ≃ Fin (1 + m) := Fin.castOrderIso (add_comm m 1)
  let f : Fin (m + 1) → {θ // θ ∈ (Finset.univ : Finset (Fin (1 + m))).powersetCard 1} :=
    fun k ↦ ⟨{c k}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton _⟩⟩
  refine (Finset.sum_bij (fun k _ ↦ f k) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_).symm
  · intro k₁ _ k₂ _ h
    exact c.injective (Finset.singleton_injective (congr_arg Subtype.val h))
  · intro ⟨θ, hθ⟩ _
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hθ).2 with ⟨j, rfl⟩
    exact ⟨c.symm j, Finset.mem_univ _, Subtype.ext (by simp [f])⟩
  · intro k _
    change (-1 : ℤ) ^ (k : ℕ) • (B (σ ∘ k.succAbove) * a (σ k)) =
      (Equiv.Perm.sign (shufflePerm ({c k} : Finset (Fin (1 + m)))
        (Finset.card_singleton (c k))) : ℤ) •
        subsetOuterProd ({c k} : Finset (Fin (1 + m))) (Finset.card_singleton (c k))
          (vecToTensor1 a) B (σ ∘ Fin.cast (add_comm 1 m))
    rw [sign_shufflePerm_singleton, subsetOuterProd_apply, vecToTensor1_apply]
    have hck : (c k : ℕ) = (k : ℕ) := rfl
    have h0 : Fin.cast (add_comm 1 m)
        ((({c k} : Finset (Fin (1 + m))).orderEmbOfFin (Finset.card_singleton (c k))) 0) = k := by
      simp only [Finset.orderEmbOfFin_singleton]
      exact Fin.ext (by simp [c])
    have hcompl : (fun s : Fin m ↦ Fin.cast (add_comm 1 m)
        (({c k} : Finset (Fin (1 + m)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_singleton (c k))) s)) = k.succAbove := by
      have hc_strict : StrictMono c := fun a b hab ↦ hab
      have hcemb : ⇑(({c k} : Finset (Fin (1 + m)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_singleton (c k)))) =
          fun s : Fin m ↦ c (k.succAbove s) := by
        refine (Finset.orderEmbOfFin_unique
          (card_compl_of_card_eq (Finset.card_singleton (c k)))
          (fun s ↦ ?_) (hc_strict.comp (Fin.strictMono_succAbove k))).symm
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact fun h ↦ Fin.succAbove_ne k s (c.injective h)
      ext s
      have hs := congr_arg Fin.val (congr_fun hcemb s)
      simpa [c] using hs
    have hcomp2 : (fun s : Fin m ↦ σ (Fin.cast (add_comm 1 m)
        (({c k} : Finset (Fin (1 + m)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_singleton (c k))) s))) = σ ∘ k.succAbove := by
      funext s
      exact congr_arg σ (congr_fun hcompl s)
    simp only [Function.comp_apply] at hcomp2 ⊢
    rw [hck, h0, mul_comm (a (σ k))]
    have hb : B (fun s ↦ σ (Fin.cast (add_comm 1 m)
        (({c k} : Finset (Fin (1 + m)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_singleton (c k))) s))) = B (σ ∘ k.succAbove) :=
      congr_arg B hcomp2
    rw [hb]

/-- Block permutation on `Fin (p + q)` induced by `σ₁ : Perm (Fin p)` and
`σ₂ : Perm (Fin q)`. -/
def blockPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

@[simp] theorem blockPerm_castAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (r : Fin p) : blockPerm σ₁ σ₂ (Fin.castAdd q r) = Fin.castAdd q (σ₁ r) := by
  change finSumFinEquiv (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl r)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem blockPerm_natAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (s : Fin q) : blockPerm σ₁ σ₂ (Fin.natAdd p s) = Fin.natAdd p (σ₂ s) := by
  change finSumFinEquiv (Equiv.sumCongr σ₁ σ₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr s)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem sign_blockPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (blockPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  have hconj : blockPerm σ₁ σ₂ = Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ₁ σ₂) := rfl
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private noncomputable def shuffleFactorEquiv (p q : ℕ) :
    {θ : Finset (Fin (p + q)) // θ ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p} ×
      Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin (p + q)) :=
  Equiv.ofBijective
    (fun x ↦ shufflePerm x.1.1 (Finset.mem_powersetCard.mp x.1.2).2 * blockPerm x.2.1 x.2.2)
    (by
      have hcard :
          Fintype.card
            ({θ : Finset (Fin (p + q)) //
                θ ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p} ×
              Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) =
            Fintype.card (Equiv.Perm (Fin (p + q))) := by
        simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, Fintype.card_perm]
        rw [← mul_assoc]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
        rw [Nat.add_sub_cancel_left] at hch
        exact hch
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
      intro ⟨⟨θ₁, hθ₁⟩, σ₁, τ₁⟩ ⟨⟨θ₂, hθ₂⟩, σ₂, τ₂⟩ heq
      have heq' :
          shufflePerm θ₁ (Finset.mem_powersetCard.mp hθ₁).2 * blockPerm σ₁ τ₁ =
            shufflePerm θ₂ (Finset.mem_powersetCard.mp hθ₂).2 * blockPerm σ₂ τ₂ := heq
      have hθ : θ₁ = θ₂ := by
        ext k
        have hmem : ∀ (θ : Finset (Fin (p + q)))
            (hθ : θ ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p)
            (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
            k ∈ θ ↔ ∃ r : Fin p,
              (shufflePerm θ (Finset.mem_powersetCard.mp hθ).2 * blockPerm σ τ)
                (Fin.castAdd q r) = k := by
          intro θ hθ σ τ
          constructor
          · intro hk
            have hr : k ∈ Set.range (θ.orderEmbOfFin (Finset.mem_powersetCard.mp hθ).2) := by
              rw [Finset.range_orderEmbOfFin]; exact hk
            rcases hr with ⟨r, rfl⟩
            refine ⟨σ.symm r, ?_⟩
            simp
          · rintro ⟨r, rfl⟩
            simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, shufflePerm_castAdd]
            exact Finset.orderEmbOfFin_mem _ _ _
        rw [hmem θ₁ hθ₁ σ₁ τ₁, hmem θ₂ hθ₂ σ₂ τ₂, heq']
      subst hθ
      have hblock : blockPerm σ₁ τ₁ = blockPerm σ₂ τ₂ := mul_left_cancel heq'
      have hσ : σ₁ = σ₂ := by
        ext r
        have hr := Equiv.congr_fun hblock (Fin.castAdd q r)
        simp only [blockPerm_castAdd] at hr
        exact congr_arg Fin.val (Fin.castAdd_injective p q hr)
      have hτ : τ₁ = τ₂ := by
        ext s
        have hs := Equiv.congr_fun hblock (Fin.natAdd p s)
        simp only [blockPerm_natAdd] at hs
        exact congr_arg Fin.val (Fin.natAdd_injective q p hs)
      subst hσ; subst hτ; rfl)

/-- Grassmann tensor entry as the determinant of the matrix `M_{ij} = v_i(η_j)`. -/
theorem grassmannTensor_eq_det {R : Type*} [CommRing R] {m n : ℕ}
    (v : Fin m → Fin n → R) (η : Fin m → Fin n) :
    grassmannTensor v η = (Matrix.of fun i j ↦ v i (η j)).det := by
  rw [grassmannTensor_apply, Matrix.det_apply]
  rfl

/-- Grassmann tensor multiplication: the wedge product of two Grassmann tensors is the Grassmann
tensor of the concatenated tuple (`\label{eq2-8}`). -/
theorem tensorWedge_grassmannTensor {R : Type*} [CommRing R] {p q n : ℕ}
    (u : Fin p → Fin n → R) (w : Fin q → Fin n → R) :
    tensorWedge (grassmannTensor u) (grassmannTensor w) = grassmannTensor (Fin.append u w) := by
  ext η
  have hrewrite : ∀ {m : ℕ} (v : Fin m → Fin n → R) (ξ : Fin m → Fin n),
      grassmannTensor v ξ =
        ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) • ∏ k : Fin m, v k (ξ (π k)) := by
    intro m v ξ
    rw [grassmannTensor_apply]
    refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) _).symm.trans ?_
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    change (Equiv.Perm.sign π⁻¹ : ℤ) • ∏ k : Fin m, v (π⁻¹ k) (ξ k) = _
    rw [Equiv.Perm.sign_inv]
    congr 1
    exact (Equiv.prod_comp π (fun k ↦ v (π⁻¹ k) (ξ k))).symm.trans
      (Finset.prod_congr rfl fun k _ ↦ by simp)
  rw [tensorWedge_apply, hrewrite (Fin.append u w) η]
  rw [← (shuffleFactorEquiv p q).sum_comp]
  simp_rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.univ_eq_attach ((Finset.univ : Finset (Fin (p + q))).powersetCard p)]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [subsetOuterProd_eq_tensorOuterProd_comp_shufflePerm, tensorOuterProd_apply,
    hrewrite u, hrewrite w]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  change (Equiv.Perm.sign (shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2) : ℤ) •
      (((Equiv.Perm.sign σ₁ : ℤ) • _) * ((Equiv.Perm.sign σ₂ : ℤ) • _)) =
    (Equiv.Perm.sign (shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2 * blockPerm σ₁ σ₂) : ℤ) •
      ∏ k : Fin (p + q),
        Fin.append u w k (η ((shufflePerm θ.1 (Finset.mem_powersetCard.mp θ.2).2 *
          blockPerm σ₁ σ₂) k))
  rw [map_mul, sign_blockPerm, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Equiv.Perm.mul_apply, blockPerm_castAdd,
    blockPerm_natAdd, Function.comp_apply, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  ring

/-- Proposition 2.6 (`\label{pro2-6}`, `\label{eq2-6}`, right wedge):
`(a ∧ b) ∧ c = a ∧ b ∧ c` for all vectors `a, b, c : Fin n → R`. -/
theorem prop2_6_right {R : Type*} [CommRing R] {n : ℕ} (a b c : Fin n → R) :
    tensorVecWedge (grassmannTensor ![a, b]) c = grassmannTensor ![a, b, c] := by
  have h := tensorWedge_one_right (grassmannTensor ![a, b]) c
  simp only [neg_one_sq, one_smul] at h
  rw [← h, ← grassmannTensor_one c, tensorWedge_grassmannTensor]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- Proposition 2.6 (`\label{pro2-6}`, `\label{eq2-6}`, left wedge):
`a ∧ (b ∧ c) = a ∧ b ∧ c` for all vectors `a, b, c : Fin n → R`. -/
theorem prop2_6_left {R : Type*} [CommRing R] {n : ℕ} (a b c : Fin n → R) :
    vecTensorWedge a (grassmannTensor ![b, c]) = grassmannTensor ![a, b, c] := by
  have h1 : vecTensorWedge a (grassmannTensor ![b, c]) =
      tensorVecWedge (grassmannTensor ![b, c]) a := rfl
  rw [h1, prop2_6_right]
  ext η
  rw [grassmannTensor_eq_det, grassmannTensor_eq_det]
  let τ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  have hmat : (Matrix.of fun i j ↦ (![b, c, a] : Fin 3 → Fin n → R) i (η j)) =
      (Matrix.of fun i j ↦ (![a, b, c] : Fin 3 → Fin n → R) i (η j)).submatrix τ id := by
    ext i j
    fin_cases i <;> rfl
  rw [hmat, Matrix.det_permute]
  have hsign : Equiv.Perm.sign τ = 1 := by decide
  rw [hsign]
  simp

end Papers.arxiv_2208_11023
