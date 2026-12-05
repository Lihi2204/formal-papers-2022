module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Tactic.Positivity

/-!
# Tensor Mode Contractions and Difference-Vandermonde Invertibility

Formalization of tensor contractions, Hadamard products, weight tensors, and the
difference-Vandermonde determinant identity from Kyung Soo Rim's *Analytic Implicit Functions*
(`arXiv:2207.04605v1`).

## Main declarations

* `contractFirstMode`, `contractSecondMode`,
  `contractFirstMode_contractSecondMode_comm`: general rectangular mode-$k$ tensor
  contractions along matrix index $1$ or $2$ and their mixed commutativity law across distinct
  modes.
* `contractMode2`, `contractSecondMode_eq_contractMode2`,
  `contractMode2_one`, `contractMode2_mul`,
  `contractMode2_comm`: shape-preserving mode-$k$ contraction by a square matrix,
  its bridge to `contractSecondMode`, identity, multiplicativity, linearity, and commutativity.
* `contractAllModes`, `contractAllModes_eq_sum_prod`,
  `contractAllModes_one`, `contractAllModes_mul`,
  `contractAllModes_inv_left`, `contractAllModes_inv_right`:
  simultaneous contraction over all $n$ tensor modes, its closed-form multilinear expansion, and
  inversion under nonsingular mode matrices.
* `hadamardTensor`, `weightTensor`,
  `weightTensor_pos`, `weightTensor_ne_zero`: componentwise
  tensor product and the polynomial-integration weight tensor $\beta \mapsto \prod_k (\beta_k + 1)$.
* `diffVandermonde`, `det_diffVandermonde_eq_vandermonde`,
  `det_diffVandermonde_eq`, `det_diffVandermonde_indep_of_center`,
  `det_diffVandermonde_pos`, `isUnit_det_diffVandermonde`,
  `isUnit_diffVandermonde`: the difference-Vandermonde matrix on an $M$-partition
  of $[\xi, \eta]$ centered at $a$, its reduction to a classical $(M+1) \times (M+1)$ Vandermonde
  determinant, its closed-form formula `\Delta^{M(M+1)/2} \mathrm{sf}(M)`, positivity, center
  independence, and invertibility.
* `det_diffVandermonde_ne_linear_delta_formula`: explicit witness showing why the
  missing exponent $M(M+1)/2$ on $\Delta$ in the final unnumbered proof display of
  `\label{invertibility}` does not hold when $M = 2$.

## Source correspondence

* `Implicit_function_theorem2022-v12_final.tex`, Section 2 (lines 491–510):
  `contractFirstMode` ($A \stackrel{1 \to k}{\cdot} C$), `contractSecondMode`
  ($A \stackrel{2 \to k}{\cdot} C$), and `contractFirstMode_contractSecondMode_comm`.
* `Implicit_function_theorem2022-v12_final.tex`, Section 3 (lines 534–658):
  `diffVandermonde` (`\eqref{vander}`), `\label{invertibility}` (`det_diffVandermonde_pos`,
  `det_diffVandermonde_indep_of_center`, `isUnit_diffVandermonde`), `weightTensor` (lines 637–639),
  `hadamardTensor`, and `contractAllModes` (`\eqref{1st coefficients in poly}`,
  `\eqref{evaluation poly in matrix}`).

## Formalization notes

In the proof of `\label{invertibility}` (`Implicit_function_theorem2022-v12_final.tex`, line 617),
the unnumbered final display writes $\Delta_k \prod_{0 \le i < j \le N_k} (j - i) > 0$, omitting the
exponent $N_k (N_k + 1) / 2$ on $\Delta_k$ arising when factoring $\Delta_k$ out of each of the
$N_k (N_k + 1) / 2$ pairwise difference factors of the $(N_k + 1) \times (N_k + 1)$ Vandermonde
determinant. The lemma statement of `\label{invertibility}` itself remains completely valid. See
`det_diffVandermonde_eq` for the exact formula and
`det_diffVandermonde_ne_linear_delta_formula` for a concrete counterexample to the
linear-in-$\Delta$ display at $\xi = 0$, $\eta = 1$, $a = 0$, $M = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2207_04605

/-! ### Mode-`k` tensor contractions and commutativity -/

/-- First-mode tensor contraction `A \stackrel{1 \to k}{\cdot} C` of an `m k × n₂` matrix `A`
with an `N`-tensor `C` of shape `m`, summing over the first index of `A` and mode `k` of `C`. -/
def contractFirstMode {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₂ : ℕ} (A : Matrix (Fin (m k)) (Fin n₂) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    (∀ r : Fin N, Fin (Function.update m k n₂ r)) → R :=
  fun idx ↦ ∑ i : Fin (m k),
    A i (Fin.cast (Function.update_self k n₂ m) (idx k)) *
      C (fun r ↦
        if h : r = k then Fin.cast (congrArg m h.symm) i
        else Fin.cast (Function.update_of_ne h n₂ m) (idx r))

theorem contractFirstMode_def {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₂ : ℕ} (A : Matrix (Fin (m k)) (Fin n₂) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractFirstMode k A C = fun idx ↦ ∑ i : Fin (m k),
      A i (Fin.cast (Function.update_self k n₂ m) (idx k)) *
        C (fun r ↦
          if h : r = k then Fin.cast (congrArg m h.symm) i
          else Fin.cast (Function.update_of_ne h n₂ m) (idx r)) :=
  rfl

@[simp, grind =]
theorem contractFirstMode_apply {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₂ : ℕ} (A : Matrix (Fin (m k)) (Fin n₂) R)
    (C : (∀ r : Fin N, Fin (m r)) → R)
    (idx : ∀ r : Fin N, Fin (Function.update m k n₂ r)) :
    contractFirstMode k A C idx = ∑ i : Fin (m k),
      A i (Fin.cast (Function.update_self k n₂ m) (idx k)) *
        C (fun r ↦
          if h : r = k then Fin.cast (congrArg m h.symm) i
          else Fin.cast (Function.update_of_ne h n₂ m) (idx r)) :=
  rfl

/-- Second-mode tensor contraction `A \stackrel{2 \to k}{\cdot} C` of an `n₁ × m k` matrix `A`
with an `N`-tensor `C` of shape `m`, summing over the second index of `A` and mode `k` of `C`. -/
def contractSecondMode {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₁ : ℕ} (A : Matrix (Fin n₁) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    (∀ r : Fin N, Fin (Function.update m k n₁ r)) → R :=
  fun idx ↦ ∑ i : Fin (m k),
    A (Fin.cast (Function.update_self k n₁ m) (idx k)) i *
      C (fun r ↦
        if h : r = k then Fin.cast (congrArg m h.symm) i
        else Fin.cast (Function.update_of_ne h n₁ m) (idx r))

theorem contractSecondMode_def {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₁ : ℕ} (A : Matrix (Fin n₁) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractSecondMode k A C = fun idx ↦ ∑ i : Fin (m k),
      A (Fin.cast (Function.update_self k n₁ m) (idx k)) i *
        C (fun r ↦
          if h : r = k then Fin.cast (congrArg m h.symm) i
          else Fin.cast (Function.update_of_ne h n₁ m) (idx r)) :=
  rfl

@[simp, grind =]
theorem contractSecondMode_apply {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) {n₁ : ℕ} (A : Matrix (Fin n₁) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R)
    (idx : ∀ r : Fin N, Fin (Function.update m k n₁ r)) :
    contractSecondMode k A C idx = ∑ i : Fin (m k),
      A (Fin.cast (Function.update_self k n₁ m) (idx k)) i *
        C (fun r ↦
          if h : r = k then Fin.cast (congrArg m h.symm) i
          else Fin.cast (Function.update_of_ne h n₁ m) (idx r)) :=
  rfl

/-- Commutativity of rectangular first-mode and second-mode tensor contractions along distinct
modes `i ≠ j`, up to `Function.update_comm` on the resulting tensor shape. -/
theorem contractFirstMode_contractSecondMode_comm
    {R : Type*} [CommSemiring R] {N : ℕ} {m : Fin N → ℕ}
    {i j : Fin N} (hij : i ≠ j) {n₂ n₁' : ℕ}
    (A : Matrix (Fin (m i)) (Fin n₂) R) (B : Matrix (Fin n₁') (Fin (m j)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R)
    (idx : ∀ r : Fin N, Fin (Function.update (Function.update m j n₁') i n₂ r)) :
    contractFirstMode i (A.submatrix (Fin.cast (Function.update_of_ne hij n₁' m)) id)
      (contractSecondMode j B C) idx =
    contractSecondMode j (B.submatrix id (Fin.cast (Function.update_of_ne hij.symm n₂ m)))
      (contractFirstMode i A C)
      (fun r ↦ Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) r) (idx r)) := by
  simp only [contractFirstMode_apply, contractSecondMode_apply, Matrix.submatrix_apply, id_eq]
  rw [Fintype.sum_equiv (finCongr (Function.update_of_ne hij n₁' m)) _
    (fun a ↦ A a (Fin.cast (Function.update_self i n₂ (Function.update m j n₁')) (idx i)) *
      ∑ b : Fin (m j),
        B (Fin.cast (Function.update_self j n₁' m)
          (if h : j = i then Fin.cast (congrArg (Function.update m j n₁') h.symm)
            (Fin.cast (Function.update_of_ne hij n₁' m).symm a)
          else Fin.cast (Function.update_of_ne h n₂ (Function.update m j n₁')) (idx j))) b *
        C (fun r ↦ if h : r = j then Fin.cast (congrArg m h.symm) b else
          Fin.cast (Function.update_of_ne h n₁' m)
            (if h' : r = i then Fin.cast (congrArg (Function.update m j n₁') h'.symm)
              (Fin.cast (Function.update_of_ne hij n₁' m).symm a)
            else Fin.cast (Function.update_of_ne h' n₂ (Function.update m j n₁')) (idx r))))
    (fun a ↦ by simp [finCongr])]
  rw [Fintype.sum_equiv (finCongr (Function.update_of_ne hij.symm n₂ m)) _
    (fun b ↦ B (Fin.cast (Function.update_self j n₁' (Function.update m i n₂))
      (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) j) (idx j))) b *
      ∑ a : Fin (m i),
        A a (Fin.cast (Function.update_self i n₂ m)
          (if h : i = j then Fin.cast (congrArg (Function.update m i n₂) h.symm)
            (Fin.cast (Function.update_of_ne hij.symm n₂ m).symm b)
          else Fin.cast (Function.update_of_ne h n₁' (Function.update m i n₂))
            (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) i) (idx i)))) *
        C (fun r ↦ if h : r = i then Fin.cast (congrArg m h.symm) a else
          Fin.cast (Function.update_of_ne h n₂ m)
            (if h' : r = j then Fin.cast (congrArg (Function.update m i n₂) h'.symm)
              (Fin.cast (Function.update_of_ne hij.symm n₂ m).symm b)
            else Fin.cast (Function.update_of_ne h' n₁' (Function.update m i n₂))
              (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) r) (idx r)))))
    (fun b ↦ by simp [finCongr])]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hA :
      Fin.cast (Function.update_self i n₂ (Function.update m j n₁')) (idx i) =
      Fin.cast (Function.update_self i n₂ m)
        (if h : i = j then Fin.cast (congrArg (Function.update m i n₂) h.symm)
          (Fin.cast (Function.update_of_ne hij.symm n₂ m).symm b)
        else Fin.cast (Function.update_of_ne h n₁' (Function.update m i n₂))
          (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) i) (idx i))) := by
    apply Fin.ext
    simp [hij]
  have hB :
      Fin.cast (Function.update_self j n₁' m)
        (if h : j = i then Fin.cast (congrArg (Function.update m j n₁') h.symm)
          (Fin.cast (Function.update_of_ne hij n₁' m).symm a)
        else Fin.cast (Function.update_of_ne h n₂ (Function.update m j n₁')) (idx j)) =
      Fin.cast (Function.update_self j n₁' (Function.update m i n₂))
        (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) j) (idx j)) := by
    apply Fin.ext
    simp [hij.symm]
  have hC :
      (fun r ↦ if h : r = j then Fin.cast (congrArg m h.symm) b else
        Fin.cast (Function.update_of_ne h n₁' m)
          (if h' : r = i then Fin.cast (congrArg (Function.update m j n₁') h'.symm)
            (Fin.cast (Function.update_of_ne hij n₁' m).symm a)
          else Fin.cast (Function.update_of_ne h' n₂ (Function.update m j n₁')) (idx r))) =
      (fun r ↦ if h : r = i then Fin.cast (congrArg m h.symm) a else
        Fin.cast (Function.update_of_ne h n₂ m)
          (if h' : r = j then Fin.cast (congrArg (Function.update m i n₂) h'.symm)
            (Fin.cast (Function.update_of_ne hij.symm n₂ m).symm b)
          else Fin.cast (Function.update_of_ne h' n₁' (Function.update m i n₂))
            (Fin.cast (congrFun (Function.update_comm hij.symm n₁' n₂ m) r) (idx r)))) := by
    funext r
    apply Fin.ext
    by_cases hrj : r = j
    · subst hrj
      simp [hij.symm]
    · by_cases hri : r = i
      · subst hri
        simp [hij]
      · simp [hrj, hri]
  rw [hA, hB, hC, mul_left_comm]

/-- Shape-preserving second-mode contraction of a square `m k × m k` matrix `A` with a tensor
`C` along mode `k`. -/
def contractMode2 {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    (∀ r : Fin N, Fin (m r)) → R :=
  fun idx ↦ ∑ j : Fin (m k), A (idx k) j * C (Function.update idx k j)

theorem contractMode2_def {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k A C =
      fun idx ↦ ∑ j : Fin (m k), A (idx k) j * C (Function.update idx k j) :=
  rfl

@[simp, grind =]
theorem contractMode2_apply {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) (idx : ∀ r : Fin N, Fin (m r)) :
    contractMode2 k A C idx = ∑ j : Fin (m k), A (idx k) j * C (Function.update idx k j) :=
  rfl

/-- Bridge showing that `contractSecondMode` with a square `m k × m k` matrix `A` agrees with
`contractMode2` via `Function.update_eq_self`. -/
theorem contractSecondMode_eq_contractMode2 {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R)
    (idx : ∀ r : Fin N, Fin (Function.update m k (m k) r)) :
    contractSecondMode k A C idx =
      contractMode2 k A C
        (fun r ↦ Fin.cast (congrFun (Function.update_eq_self k m) r) (idx r)) := by
  simp only [contractSecondMode_apply, contractMode2_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 :
      Fin.cast (Function.update_self k (m k) m) (idx k) =
      Fin.cast (congrFun (Function.update_eq_self k m) k) (idx k) := by
    apply Fin.ext
    rfl
  have h2 :
      (fun r ↦ if h : r = k then Fin.cast (congrArg m h.symm) j
        else Fin.cast (Function.update_of_ne h (m k) m) (idx r)) =
      Function.update
        (fun r ↦ Fin.cast (congrFun (Function.update_eq_self k m) r) (idx r)) k j := by
    funext r
    apply Fin.ext
    by_cases hr : r = k
    · subst hr
      simp
    · simp [hr]
  rw [h1, h2]

/-- Contracting along mode `k` by the identity matrix leaves a tensor unchanged. -/
@[simp]
theorem contractMode2_one {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k (1 : Matrix (Fin (m k)) (Fin (m k)) R) C = C := by
  ext idx
  simp [Matrix.one_apply]

/-- Mode-`k` contraction is compatible with matrix multiplication. -/
theorem contractMode2_mul {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A B : Matrix (Fin (m k)) (Fin (m k)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k (A * B) C = contractMode2 k A (contractMode2 k B C) := by
  ext idx
  simp only [contractMode2_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_assoc]

/-- Square second-mode contractions along distinct modes `k₁ ≠ k₂` commute over a commutative
semiring. -/
theorem contractMode2_comm {R : Type*} [CommSemiring R] {N : ℕ} {m : Fin N → ℕ}
    {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂)
    (A₁ : Matrix (Fin (m k₁)) (Fin (m k₁)) R) (A₂ : Matrix (Fin (m k₂)) (Fin (m k₂)) R)
    (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k₁ A₁ (contractMode2 k₂ A₂ C) =
      contractMode2 k₂ A₂ (contractMode2 k₁ A₁ C) := by
  ext idx
  simp only [contractMode2_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Function.update_of_ne hk, Function.update_of_ne hk.symm, Function.update_comm hk]
  ring

/-- Mode-`k` contraction distributes over tensor addition. -/
theorem contractMode2_add {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (C₁ C₂ : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k A (C₁ + C₂) = contractMode2 k A C₁ + contractMode2 k A C₂ := by
  ext idx
  simp [mul_add, Finset.sum_add_distrib]

/-- Mode-`k` contraction commutes with scalar multiplication over a commutative semiring. -/
theorem contractMode2_smul {R : Type*} [CommSemiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R)
    (c : R) (C : (∀ r : Fin N, Fin (m r)) → R) :
    contractMode2 k A (c • C) = c • contractMode2 k A C := by
  ext idx
  simp [Finset.mul_sum, mul_left_comm]

/-- Contracting the zero tensor along mode `k` yields the zero tensor. -/
@[simp]
theorem contractMode2_zero {R : Type*} [Semiring R] {N : ℕ} {m : Fin N → ℕ}
    (k : Fin N) (A : Matrix (Fin (m k)) (Fin (m k)) R) :
    contractMode2 k A (0 : (∀ r : Fin N, Fin (m r)) → R) = 0 := by
  ext idx
  simp

/-- Multi-mode product contraction applying `contractMode2 k (M k)` sequentially across all modes
`k : Fin n`. -/
def contractAllModes {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C : (∀ k : Fin n, Fin (N k)) → R) :
    (∀ k : Fin n, Fin (N k)) → R :=
  Fin.foldl n (fun T k ↦ contractMode2 k (M k) T) C

theorem contractAllModes_def {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes M C = Fin.foldl n (fun T k ↦ contractMode2 k (M k) T) C :=
  rfl

private theorem foldl_contractMode2_eq {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C : (∀ k : Fin n, Fin (N k)) → R) (j : ℕ) (hj : j ≤ n)
    (idx : ∀ k : Fin n, Fin (N k)) :
    Fin.foldl j (fun T (k : Fin j) ↦ contractMode2 (k.castLE hj) (M (k.castLE hj)) T) C idx =
      ∑ β : (∀ k : Fin j, Fin (N (k.castLE hj))),
        (∏ k : Fin j, M (k.castLE hj) (idx (k.castLE hj)) (β k)) *
          C (fun r ↦ if hr : r.1 < j then β ⟨r.1, hr⟩ else idx r) := by
  induction j generalizing idx with
  | zero =>
    simp only [Fin.foldl_zero]
    rw [Finset.sum_eq_single (fun k : Fin 0 ↦ Fin.elim0 k)]
    · simp
    · intro β _ hβ
      exfalso
      apply hβ
      ext k
      exact Fin.elim0 k
    · intro h
      exfalso
      exact h (Finset.mem_univ _)
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_lt hj
    rw [Fin.foldl_succ_last, contractMode2_apply]
    let e :
        (∀ k : Fin (j + 1), Fin (N (k.castLE hj))) ≃
          Fin (N ⟨j, hj⟩) × (∀ k : Fin j, Fin (N (k.castLE hj'))) :=
      { toFun := fun β ↦ (β (Fin.last j), fun k ↦ β k.castSucc)
        invFun := fun p k ↦
          if hk : k.1 < j then p.2 ⟨k.1, hk⟩
          else Fin.cast (by
            have hkj : k = Fin.last j := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hkj]
            rfl) p.1
        left_inv := fun β ↦ by
          funext k
          by_cases hk : k.1 < j
          · simp [hk]
          · have hkj : k = Fin.last j := Fin.ext (by simp only [Fin.val_last]; omega)
            subst hkj
            simp
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun k ↦ by simp [k.isLt]) }
    rw [← Fintype.sum_equiv e.symm
      (fun p ↦
        (∏ k : Fin (j + 1), M (k.castLE hj) (idx (k.castLE hj)) (e.symm p k)) *
          C (fun r ↦ if hr : r.1 < j + 1 then e.symm p ⟨r.1, hr⟩ else idx r))
      (fun β ↦
        (∏ k : Fin (j + 1), M (k.castLE hj) (idx (k.castLE hj)) (β k)) *
          C (fun r ↦ if hr : r.1 < j + 1 then β ⟨r.1, hr⟩ else idx r))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change M ⟨j, hj⟩ (idx ⟨j, hj⟩) v *
        Fin.foldl j (fun T (k : Fin j) ↦ contractMode2 (k.castLE hj') (M (k.castLE hj')) T) C
          (Function.update idx ⟨j, hj⟩ v) = _
    rw [ih hj' (Function.update idx ⟨j, hj⟩ v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have he_last : e.symm (v, β) (Fin.last j) = v := by
      simp [e]
    have he_castSucc : ∀ k : Fin j, e.symm (v, β) k.castSucc = β k := fun k ↦ by
      simp [e, k.isLt]
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_castSucc, mul_comm (M ⟨j, hj⟩ (idx ⟨j, hj⟩) v)]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hkne : k.castLE hj' ≠ ⟨j, hj⟩ := by
          intro h
          have hval := congrArg Fin.val h
          simp only [Fin.val_castLE] at hval
          omega
        rw [he_castSucc k, Function.update_of_ne hkne]
        rfl
      · rw [he_last]
        rfl
    · congr 1
      funext r
      by_cases hr : r.1 < j
      · have hr1 : r.1 < j + 1 := Nat.lt_succ_of_lt hr
        simp [e, hr, hr1]
      · by_cases hrj : r.1 = j
        · have hr_eq : r = ⟨j, hj⟩ := Fin.ext hrj
          subst hr_eq
          simp [e]
        · have hr1 : ¬ r.1 < j + 1 := by omega
          have hr_ne : r ≠ ⟨j, hj⟩ := fun h ↦ hrj (congrArg Fin.val h)
          simp [hr, hr1, Function.update_of_ne hr_ne]

/-- Closed-form multilinear expansion of `contractAllModes`: entry `idx` equals the sum over all
multi-indices `β` of `(∏ k, M k (idx k) (β k)) * C β`. -/
theorem contractAllModes_eq_sum_prod {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C : (∀ k : Fin n, Fin (N k)) → R) (idx : ∀ k : Fin n, Fin (N k)) :
    contractAllModes M C idx =
      ∑ β : (∀ k : Fin n, Fin (N k)), (∏ k : Fin n, M k (idx k) (β k)) * C β := by
  simpa [contractAllModes] using foldl_contractMode2_eq M C n (le_refl n) idx

/-- Contracting all modes by identity matrices leaves a tensor unchanged. -/
@[simp]
theorem contractAllModes_one {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes (fun k ↦ (1 : Matrix (Fin (N k)) (Fin (N k)) R)) C = C := by
  ext idx
  rw [contractAllModes_eq_sum_prod, Finset.sum_eq_single idx]
  · simp
  · intro β _ hβ
    have hne : ∃ k : Fin n, idx k ≠ β k := by
      by_contra h
      push Not at h
      exact hβ (funext h).symm
    obtain ⟨k, hk⟩ := hne
    have hprod : (∏ r : Fin n, (1 : Matrix (Fin (N r)) (Fin (N r)) R) (idx r) (β r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp [hprod]
  · intro h
    exfalso
    exact h (Finset.mem_univ idx)

/-- Multi-mode contraction composes with modewise matrix multiplication. -/
theorem contractAllModes_mul {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (A B : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes (fun k ↦ A k * B k) C = contractAllModes A (contractAllModes B C) := by
  ext idx
  simp only [contractAllModes_eq_sum_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  calc
    (∏ k : Fin n, (A k * B k) (idx k) (γ k)) * C γ
        = (∏ k : Fin n, ∑ b : Fin (N k), A k (idx k) b * B k b (γ k)) * C γ := by
          simp [Matrix.mul_apply]
    _ = (∑ β : (∀ k : Fin n, Fin (N k)), ∏ k : Fin n, A k (idx k) (β k) * B k (β k) (γ k)) *
          C γ := by
          rw [Fintype.prod_sum]
    _ = ∑ β : (∀ k : Fin n, Fin (N k)),
          (∏ k : Fin n, A k (idx k) (β k)) * ((∏ k : Fin n, B k (β k) (γ k)) * C γ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.prod_mul_distrib, mul_assoc]

/-- Multi-mode contraction distributes over tensor addition. -/
theorem contractAllModes_add {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (C₁ C₂ : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes M (C₁ + C₂) = contractAllModes M C₁ + contractAllModes M C₂ := by
  ext idx
  simp [contractAllModes_eq_sum_prod, mul_add, Finset.sum_add_distrib]

/-- Multi-mode contraction commutes with scalar multiplication. -/
theorem contractAllModes_smul {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (c : R) (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes M (c • C) = c • contractAllModes M C := by
  ext idx
  simp [contractAllModes_eq_sum_prod, Finset.mul_sum, mul_left_comm]

/-- Multi-mode contraction maps the zero tensor to zero. -/
@[simp]
theorem contractAllModes_zero {R : Type*} [CommSemiring R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R) :
    contractAllModes M (0 : (∀ k : Fin n, Fin (N k)) → R) = 0 := by
  ext idx
  simp [contractAllModes_eq_sum_prod]

/-- Left-inverse cancellation for `contractAllModes`: when every mode matrix `M k` has unit
determinant, contracting by `(M k)⁻¹` cancels `contractAllModes M`. -/
theorem contractAllModes_inv_left {R : Type*} [CommRing R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (hM : ∀ k : Fin n, IsUnit (M k).det) (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes (fun k ↦ (M k)⁻¹) (contractAllModes M C) = C := by
  rw [← contractAllModes_mul]
  have h1 : (fun k ↦ (M k)⁻¹ * M k) = fun k ↦ (1 : Matrix (Fin (N k)) (Fin (N k)) R) :=
    funext fun k ↦ Matrix.nonsing_inv_mul _ (hM k)
  rw [h1, contractAllModes_one]

/-- Right-inverse cancellation for `contractAllModes`: when every mode matrix `M k` has unit
determinant, `contractAllModes M` cancels contracting by `(M k)⁻¹`. -/
theorem contractAllModes_inv_right {R : Type*} [CommRing R] {n : ℕ} {N : Fin n → ℕ}
    (M : ∀ k : Fin n, Matrix (Fin (N k)) (Fin (N k)) R)
    (hM : ∀ k : Fin n, IsUnit (M k).det) (C : (∀ k : Fin n, Fin (N k)) → R) :
    contractAllModes M (contractAllModes (fun k ↦ (M k)⁻¹) C) = C := by
  rw [← contractAllModes_mul]
  have h1 : (fun k ↦ M k * (M k)⁻¹) = fun k ↦ (1 : Matrix (Fin (N k)) (Fin (N k)) R) :=
    funext fun k ↦ Matrix.mul_nonsing_inv _ (hM k)
  rw [h1, contractAllModes_one]

/-! ### Hadamard product and weight tensor -/

/-- Entrywise Hadamard product `A ∘ B` of two tensors indexed by `ι`. -/
def hadamardTensor {ι R : Type*} [Mul R] (A B : ι → R) : ι → R :=
  fun α ↦ A α * B α

theorem hadamardTensor_def {ι R : Type*} [Mul R] (A B : ι → R) :
    hadamardTensor A B = fun α ↦ A α * B α :=
  rfl

@[simp, grind =]
theorem hadamardTensor_apply {ι R : Type*} [Mul R] (A B : ι → R) (α : ι) :
    hadamardTensor A B α = A α * B α :=
  rfl

/-- Integration weight tensor `β ↦ ∏ k, (β k + 1)` on multi-indices `∀ k : Fin n, Fin (N k)`. -/
def weightTensor {n : ℕ} (N : Fin n → ℕ) : (∀ k : Fin n, Fin (N k)) → ℝ :=
  fun β ↦ ∏ k : Fin n, ((β k : ℝ) + 1)

theorem weightTensor_def {n : ℕ} (N : Fin n → ℕ) :
    weightTensor N = fun β ↦ ∏ k : Fin n, ((β k : ℝ) + 1) :=
  rfl

@[simp, grind =]
theorem weightTensor_apply {n : ℕ} (N : Fin n → ℕ) (β : ∀ k : Fin n, Fin (N k)) :
    weightTensor N β = ∏ k : Fin n, ((β k : ℝ) + 1) :=
  rfl

/-- Every entry of `weightTensor N` is strictly positive. -/
theorem weightTensor_pos {n : ℕ} (N : Fin n → ℕ) (β : ∀ k : Fin n, Fin (N k)) :
    0 < weightTensor N β :=
  Finset.prod_pos fun k _ ↦ by positivity

/-- Every entry of `weightTensor N` is nonzero. -/
theorem weightTensor_ne_zero {n : ℕ} (N : Fin n → ℕ) (β : ∀ k : Fin n, Fin (N k)) :
    weightTensor N β ≠ 0 :=
  (weightTensor_pos N β).ne'

/-! ### Difference-Vandermonde matrix and invertibility -/

/-- The `M × M` difference-Vandermonde matrix associated to an `M`-subdivision of `[ξ, η]`
centered at `a`, with `(i, j)`-entry
`(ξ + (i + 1) * Δ - a)^(j + 1) - (ξ + i * Δ - a)^(j + 1)` where `Δ = (η - ξ) / M`. -/
noncomputable def diffVandermonde (ξ η a : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦
    (ξ + ((i : ℝ) + 1) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1) -
      (ξ + (i : ℝ) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1)

theorem diffVandermonde_def (ξ η a : ℝ) (M : ℕ) :
    diffVandermonde ξ η a M = Matrix.of fun i j : Fin M ↦
      (ξ + ((i : ℝ) + 1) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1) -
        (ξ + (i : ℝ) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1) :=
  rfl

@[simp, grind =]
theorem diffVandermonde_apply (ξ η a : ℝ) (M : ℕ) (i j : Fin M) :
    diffVandermonde ξ η a M i j =
      (ξ + ((i : ℝ) + 1) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1) -
        (ξ + (i : ℝ) * ((η - ξ) / (M : ℝ)) - a) ^ ((j : ℕ) + 1) :=
  rfl

/-- Reduction of `(diffVandermonde ξ η a M).det` to the determinant of the `(M + 1) × (M + 1)`
Vandermonde matrix at the grid nodes `(ξ - a) + i * ((η - ξ) / M)`. -/
theorem det_diffVandermonde_eq_vandermonde (ξ η a : ℝ) (M : ℕ) :
    (diffVandermonde ξ η a M).det =
      (Matrix.vandermonde fun i : Fin (M + 1) ↦ (ξ - a) + (i : ℝ) * ((η - ξ) / (M : ℝ))).det := by
  let γ : ℝ := ξ - a
  let Δ : ℝ := (η - ξ) / (M : ℝ)
  let T : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j : Fin M ↦
    (γ + ((i : ℝ) + 1) * Δ) ^ ((j : ℕ) + 1) - γ ^ ((j : ℕ) + 1)
  let L : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i k : Fin M ↦ if k ≤ i then 1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    have hik' : i < k := OrderDual.toDual_lt_toDual.mp hik
    simp [L, not_le.mpr hik']
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hLT : L * diffVandermonde ξ η a M = T := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum :
        (∑ k : Fin M, L i k * diffVandermonde ξ η a M k j) =
          ∑ k : Fin M, if k.1 < i.1 + 1 then
            ((γ + ((k.1 + 1 : ℕ) : ℝ) * Δ) ^ ((j : ℕ) + 1) -
              (γ + (k.1 : ℝ) * Δ) ^ ((j : ℕ) + 1)) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k ≤ i
      · have hki' : k.1 < i.1 + 1 := Nat.lt_succ_of_le hki
        simp only [L, Matrix.of_apply, hki, ↓reduceIte, one_mul, hki', diffVandermonde_apply,
          Nat.cast_add, Nat.cast_one]
        ring
      · have hki' : ¬ k.1 < i.1 + 1 := by omega
        simp [L, hki, hki']
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ if k < i.1 + 1 then
      (γ + ((k + 1 : ℕ) : ℝ) * Δ) ^ ((j : ℕ) + 1) - (γ + (k : ℝ) * Δ) ^ ((j : ℕ) + 1) else 0) M,
      ← Finset.sum_filter]
    have hfilt : (Finset.range M).filter (fun k ↦ k < i.1 + 1) = Finset.range (i.1 + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_range_sub (fun k ↦ (γ + (k : ℝ) * Δ) ^ ((j : ℕ) + 1)) (i.1 + 1)]
    simp [T, γ, Δ]
  have hdet_T : (diffVandermonde ξ η a M).det = T.det := by
    rw [← hLT, Matrix.det_mul, hL_det, one_mul]
  let v : Fin (M + 1) → ℝ := fun i ↦ γ + (i : ℝ) * Δ
  let E : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 0)
    else if k = i then 1 else if k = 0 then -1 else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i k hik
    have hik' : i < k := OrderDual.toDual_lt_toDual.mp hik
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk] at hik'
      exact Nat.not_lt_zero _ hik'
    have hki : k ≠ i := hik'.ne'
    by_cases hi0 : i = 0
    · simp [E, hi0, hk0]
    · simp [E, hi0, hk0, hki]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi0 : i = 0 <;> simp [E, hi0]
  let W : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := E * Matrix.vandermonde v
  have hW_col0 : ∀ i : Fin (M + 1), W i 0 = if i = 0 then 1 else 0 := by
    intro i
    dsimp only [W]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [E]
    · have hi0 : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      rw [Finset.sum_eq_single i']
      · simp [E, hi0, hi0.symm]
      · intro k _ hki
        have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
        have hks : k.succ ≠ i'.succ := fun h ↦ hki (Fin.succ_injective _ h)
        simp [E, hi0, hk0, hks]
      · intro h
        exfalso
        exact h (Finset.mem_univ i')
  have hW_sub : W.submatrix Fin.succ Fin.succ = T := by
    ext i j
    dsimp only [W]
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    rw [Finset.sum_eq_single i]
    · simp [E, hi0, hi0.symm, T, v]
      ring
    · intro k _ hki
      have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hks : k.succ ≠ i.succ := fun h ↦ hki (Fin.succ_injective _ h)
      simp [E, hi0, hk0, hks]
    · intro h
      exfalso
      exact h (Finset.mem_univ i)
  have hdet_W : W.det = T.det := by
    rw [Matrix.det_succ_column_zero W, Finset.sum_eq_single 0]
    · simp [hW_col0, hW_sub]
    · intro i _ hi0
      simp [hW_col0 i, hi0]
    · intro h
      exfalso
      exact h (Finset.mem_univ 0)
  rw [hdet_T, ← hdet_W]
  change (E * Matrix.vandermonde v).det = (Matrix.vandermonde v).det
  rw [Matrix.det_mul, hE_det, one_mul]

private theorem superFactorial_pos (n : ℕ) : 0 < n.superFactorial := by
  induction n with
  | zero => simp
  | succ n ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

/-- Exact closed-form determinant of `diffVandermonde`:
`(diffVandermonde ξ η a M).det = ((η - ξ) / M) ^ (M * (M + 1) / 2) * sf M`. -/
theorem det_diffVandermonde_eq (ξ η a : ℝ) (M : ℕ) :
    (diffVandermonde ξ η a M).det =
      ((η - ξ) / (M : ℝ)) ^ (M * (M + 1) / 2) * (M.superFactorial : ℝ) := by
  rw [det_diffVandermonde_eq_vandermonde, Matrix.det_vandermonde]
  let Δ : ℝ := (η - ξ) / (M : ℝ)
  have hfactor :
      (∏ i : Fin (M + 1), ∏ j ∈ Finset.Ioi i,
        (((ξ - a) + (j : ℝ) * Δ) - ((ξ - a) + (i : ℝ) * Δ))) =
      (∏ i : Fin (M + 1), ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ))) *
        (∏ i : Fin (M + 1), ∏ _j ∈ Finset.Ioi i, Δ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hfactor]
  have hsf :
      (∏ i : Fin (M + 1), ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ))) = (M.superFactorial : ℝ) := by
    rw [← Matrix.det_vandermonde (fun i : Fin (M + 1) ↦ (i : ℝ)),
      Matrix.det_vandermonde_id_eq_superFactorial]
  have hpow :
      (∏ i : Fin (M + 1), ∏ _j ∈ Finset.Ioi i, Δ) = Δ ^ (M * (M + 1) / 2) := by
    simp only [Finset.prod_const, Fin.card_Ioi, Nat.add_sub_cancel]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ M - k) (M + 1)]
    have href : ∑ k ∈ Finset.range (M + 1), (M - k) = ∑ k ∈ Finset.range (M + 1), k := by
      simpa using Finset.sum_range_reflect (fun k ↦ k) (M + 1)
    rw [href, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [hsf, hpow, mul_comm]

/-- Determinant of `diffVandermonde ξ η a M` is independent of the center `a`. -/
theorem det_diffVandermonde_indep_of_center (ξ η a₁ a₂ : ℝ) (M : ℕ) :
    (diffVandermonde ξ η a₁ M).det = (diffVandermonde ξ η a₂ M).det := by
  rw [det_diffVandermonde_eq, det_diffVandermonde_eq]

/-- Positivity of the difference-Vandermonde determinant whenever `ξ < η` and `0 < M`. -/
theorem det_diffVandermonde_pos {ξ η : ℝ} (hξη : ξ < η) (a : ℝ) {M : ℕ} (hM : 0 < M) :
    0 < (diffVandermonde ξ η a M).det := by
  rw [det_diffVandermonde_eq]
  have hΔ : 0 < (η - ξ) / (M : ℝ) := div_pos (sub_pos.mpr hξη) (Nat.cast_pos.mpr hM)
  have hsf : (0 : ℝ) < (M.superFactorial : ℝ) := Nat.cast_pos.mpr (superFactorial_pos M)
  positivity

/-- The determinant of `diffVandermonde ξ η a M` is a unit whenever `ξ < η` and `0 < M`. -/
theorem isUnit_det_diffVandermonde {ξ η : ℝ} (hξη : ξ < η) (a : ℝ) {M : ℕ} (hM : 0 < M) :
    IsUnit (diffVandermonde ξ η a M).det :=
  (det_diffVandermonde_pos hξη a hM).ne'.isUnit

/-- Invertibility of `diffVandermonde ξ η a M` whenever `ξ < η` and `0 < M`. -/
theorem isUnit_diffVandermonde {ξ η : ℝ} (hξη : ξ < η) (a : ℝ) {M : ℕ} (hM : 0 < M) :
    IsUnit (diffVandermonde ξ η a M) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_diffVandermonde hξη a hM)

/-- Explicit counterexample showing that the unnumbered final proof display of
`\label{invertibility}` (`Δ_k ∏_{0 ≤ i < j ≤ N_k} (j - i)`) requires the exponent
`N_k (N_k + 1) / 2` on `Δ_k`: at `ξ = 0`, `η = 1`, `a = 0`, `M = 2`, the true determinant is
`1 / 4`, whereas `((1 - 0) / 2) * sf 2 = 1`. -/
theorem det_diffVandermonde_ne_linear_delta_formula :
    (diffVandermonde 0 1 0 2).det = 1 / 4 ∧
      (diffVandermonde 0 1 0 2).det ≠ ((1 - 0) / (2 : ℝ)) * ((2 : ℕ).superFactorial : ℝ) := by
  rw [det_diffVandermonde_eq]
  norm_num [Nat.superFactorial_two]

end Papers.arxiv_2207_04605
