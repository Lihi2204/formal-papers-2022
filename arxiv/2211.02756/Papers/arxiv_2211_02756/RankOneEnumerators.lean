module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs

import Mathlib.Tactic.Ring

/-!
# Rank-One Projectors, Pure-State Equality, and Qubit Witness Enumerators

Formalizes rank-one outer products `ketBra`, the pure-state equality `A = B` (Lemma 3.3, lines
252–260), and the explicit single-qubit `|0⟩` and Bell-state `|β⟩` enumerator evaluations
(equations (306)–(307), lines 305–309) from Section 3 (`\label{section:scalar}`) of ChunJun Cao
and Brad Lackey, *Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.02756».ketBra`, `Papers.«arxiv-2211.02756».isHermitian_ketBra`.
* `Papers.«arxiv-2211.02756».scalarWeightA_ketBra_eq_scalarWeightB`,
  `Papers.«arxiv-2211.02756».scalarEnumA_ketBra_eq_scalarEnumB`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_ketBra_eq_homScalarEnumB`.
* `Papers.«arxiv-2211.02756».ketZero`, `Papers.«arxiv-2211.02756».ketBell`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_qubitPauliMat_ketZero`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_qubitPauliMat_ketBell`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 3 (`\label{section:scalar}`), Lemma 3.3 (lines 252–260) and equations (306)–(307)
  (lines 305–309).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Rank-one outer products and pure-state equality (Lemma 3.3) -/

section RankOneStates

/-- Rank-one outer product `|ψ⟩⟨ψ|` on `X` associated with `ψ : X → ℂ`. -/
def ketBra {X : Type*} (ψ : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y ↦ ψ x * star (ψ y)

/-- Definitional expansion of `ketBra`. -/
theorem ketBra_def {X : Type*} (ψ : X → ℂ) :
    ketBra ψ = Matrix.of fun x y ↦ ψ x * star (ψ y) := by rfl

@[simp, grind =]
theorem ketBra_apply {X : Type*} (ψ : X → ℂ) (x y : X) :
    ketBra ψ x y = ψ x * star (ψ y) := by rfl

/-- `ketBra ψ` is Hermitian for every vector `ψ : X → ℂ`. -/
theorem isHermitian_ketBra {X : Type*} (ψ : X → ℂ) : (ketBra ψ).IsHermitian := by
  ext x y; simp [mul_comm]

private lemma trace_mul_ketBra {X : Type*} [Fintype X] (A : Matrix X X ℂ) (ψ : X → ℂ) :
    (A * ketBra ψ).trace = ∑ x : X, ∑ y : X, star (ψ x) * A x y * ψ y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

private lemma trace_ketBra_mul_ketBra {X : Type*} [Fintype X] (A B : Matrix X X ℂ) (ψ : X → ℂ) :
    (A * ketBra ψ * B * ketBra ψ).trace = (A * ketBra ψ).trace * (B * ketBra ψ).trace := by
  rw [trace_mul_ketBra, trace_mul_ketBra, trace_mul_ketBra]
  simp only [Matrix.mul_apply, ketBra_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hL (w : X) :
      star (ψ x) * (∑ z : X, (∑ y : X, A x y * (ψ y * star (ψ z))) * B z w) * ψ w =
        ∑ z : X, ∑ y : X, (star (ψ x) * A x y * ψ y) * (star (ψ z) * B z w * ψ w) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul_sum]

/-- For any state vector `ψ` (normalized or not), the scalar `A`-weight and `B`-weight of
`ketBra ψ` agree at every weight `d` (Lemma 3.3). -/
theorem scalarWeightA_ketBra_eq_scalarWeightB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    (ψ : (σ → α) → ℂ) :
    scalarWeightA op idIdx d (ketBra ψ) (ketBra ψ) =
      scalarWeightB op idIdx d (ketBra ψ) (ketBra ψ) := by
  rw [scalarWeightA_def, scalarWeightB_def]
  exact Finset.sum_congr rfl fun v _ ↦ (trace_ketBra_mul_ketBra _ _ ψ).symm

/-- Pure-state equality for univariate scalar enumerators (Lemma 3.3):
`A(z; |ψ⟩⟨ψ|) = B(z; |ψ⟩⟨ψ|)`. -/
theorem scalarEnumA_ketBra_eq_scalarEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (ψ : (σ → α) → ℂ) :
    scalarEnumA op idIdx (ketBra ψ) (ketBra ψ) =
      scalarEnumB op idIdx (ketBra ψ) (ketBra ψ) := by
  rw [scalarEnumA_def, scalarEnumB_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [trace_ketBra_mul_ketBra]

/-- Pure-state equality for homogeneous scalar enumerators (Lemma 3.3):
`A(w, z; |ψ⟩⟨ψ|) = B(w, z; |ψ⟩⟨ψ|)`. -/
theorem homScalarEnumA_ketBra_eq_homScalarEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (ψ : (σ → α) → ℂ) :
    homScalarEnumA op idIdx (ketBra ψ) (ketBra ψ) =
      homScalarEnumB op idIdx (ketBra ψ) (ketBra ψ) := by
  rw [homScalarEnumA_def, homScalarEnumB_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [trace_ketBra_mul_ketBra]

/-! ### 2. Explicit single-qubit `|0⟩` and Bell-state `|β⟩` evaluations -/

/-- Single-qubit state `|0⟩ : (Fin 1 → Fin 2) → ℂ`. -/
def ketZero : (Fin 1 → Fin 2) → ℂ :=
  fun x ↦ if x 0 = 0 then 1 else 0

/-- Definitional expansion of `ketZero`. -/
theorem ketZero_def : ketZero = fun x : Fin 1 → Fin 2 ↦ if x 0 = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem ketZero_apply (x : Fin 1 → Fin 2) :
    ketZero x = if x 0 = 0 then 1 else 0 := by rfl

/-- Two-qubit normalized Bell state `|β⟩ = (|00⟩ + |11⟩) / √2`. -/
def ketBell : (Fin 2 → Fin 2) → ℂ :=
  fun x ↦ if x 0 = x 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0

/-- Definitional expansion of `ketBell`. -/
theorem ketBell_def :
    ketBell = fun x : Fin 2 → Fin 2 ↦ if x 0 = x 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by rfl

@[simp, grind =]
theorem ketBell_apply (x : Fin 2 → Fin 2) :
    ketBell x = if x 0 = x 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by rfl

private lemma finOne_eq_const {α : Type*} (f : Fin 1 → α) : f = fun _ ↦ f 0 :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private lemma sum_finOne_finTwo {R : Type*} [AddCommMonoid R] (f : (Fin 1 → Fin 2) → R) :
    ∑ x : Fin 1 → Fin 2, f x = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm, Fin.sum_univ_two]
  rfl

private lemma sum_finTwo_finTwo {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Fin 2) → R) :
    ∑ x : Fin 2 → Fin 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun g ↦ (g 0, g 1),
      fun _ ↦ by ext <;> rfl,
      fun g ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk]
  abel

private lemma trace_qubitPauliMat_mul_ketZero (p : Fin 2 × Fin 2) :
    (multiOp qubitPauliMat (fun _ : Fin 1 ↦ p) * ketBra ketZero).trace =
      if p = (0, 0) ∨ p = (0, 1) then 1 else 0 := by
  rw [trace_mul_ketBra]
  simp_rw [sum_finOne_finTwo, multiOp_apply, Fin.prod_univ_one, ketZero_apply]
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [qubitPauliMat_zero_zero, qubitPauliMat_one_zero, qubitPauliMat_zero_one,
      qubitPauliMat_one_one]

/-- Homogeneous scalar `A`-enumerator of the single-qubit state `|0⟩⟨0|` equals `w + z`
(equation (306)). -/
theorem homScalarEnumA_qubitPauliMat_ketZero :
    homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (ketBra ketZero) (ketBra ketZero) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [homScalarEnumA_def]
  let e : Fin 2 × Fin 2 ≃ (Fin 1 → Fin 2 × Fin 2) :=
    ⟨fun p _ ↦ p, fun v ↦ v 0, fun _ ↦ rfl, fun v ↦ (finOne_eq_const v).symm⟩
  rw [← Equiv.sum_comp e]
  have hterm (p : Fin 2 × Fin 2) :
      MvPolynomial.C
          (((multiOp qubitPauliMat (e p))ᴴ * ketBra ketZero).trace *
            (multiOp qubitPauliMat (e p) * ketBra ketZero).trace) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^
          (Fintype.card (Fin 1) - opWeight ((0 : Fin 2), (0 : Fin 2)) (e p)) *
        MvPolynomial.X (1 : Fin 2) ^ opWeight ((0 : Fin 2), (0 : Fin 2)) (e p) =
      if p = (0, 0) then MvPolynomial.X (0 : Fin 2)
      else if p = (0, 1) then MvPolynomial.X (1 : Fin 2) else 0 := by
    have hconj : (multiOp qubitPauliMat (e p))ᴴ = multiOp qubitPauliMat (e p) := by
      rw [multiOp_conjTranspose]
      simp_rw [qubitPauliMat_conjTranspose]
      rfl
    have hw : opWeight ((0 : Fin 2), (0 : Fin 2)) (e p) = if p = (0, 0) then 0 else 1 := by
      rw [opWeight_def, opSupport_def]
      by_cases hp : p = (0, 0) <;> simp [e, hp]
    rw [hconj]
    change MvPolynomial.C
          ((multiOp qubitPauliMat (fun _ : Fin 1 ↦ p) * ketBra ketZero).trace *
            (multiOp qubitPauliMat (fun _ : Fin 1 ↦ p) * ketBra ketZero).trace) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^
          (Fintype.card (Fin 1) - opWeight ((0 : Fin 2), (0 : Fin 2)) (e p)) *
        MvPolynomial.X (1 : Fin 2) ^ opWeight ((0 : Fin 2), (0 : Fin 2)) (e p) = _
    rw [trace_qubitPauliMat_mul_ketZero, hw, Fintype.card_fin]
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  trans ∑ p : Fin 2 × Fin 2,
      (if p = (0, 0) then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        else if p = (0, 1) then MvPolynomial.X (1 : Fin 2) else 0)
  · exact Finset.sum_congr rfl fun p _ ↦ hterm p
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma trace_qubitPauliMat_mul_ketBell (p q : Fin 2 × Fin 2) :
    (multiOp qubitPauliMat ![p, q] * ketBra ketBell).trace =
      if p = (0, 0) ∧ q = (0, 0) then 1
      else if p = (1, 0) ∧ q = (1, 0) then 1
      else if p = (1, 1) ∧ q = (1, 1) then -1
      else if p = (0, 1) ∧ q = (0, 1) then 1
      else 0 := by
  rw [trace_mul_ketBra]
  have hsq : (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_inv, h2]
  simp_rw [sum_finTwo_finTwo, multiOp_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ketBell_apply]
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [qubitPauliMat_zero_zero, qubitPauliMat_one_zero, qubitPauliMat_zero_one,
      qubitPauliMat_one_one, hsq] <;> norm_num

/-- Homogeneous scalar `A`-enumerator of the two-qubit Bell state `|β⟩⟨β|` equals `w^2 + 3 z^2`
(equation (307)). -/
theorem homScalarEnumA_qubitPauliMat_ketBell :
    homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (ketBra ketBell) (ketBra ketBell) =
      MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 1 ^ 2 := by
  rw [homScalarEnumA_def]
  let e : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2 × Fin 2) :=
    ⟨fun pq ↦ ![pq.1, pq.2], fun v ↦ (v 0, v 1),
      fun _ ↦ rfl, fun v ↦ by funext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e]
  have hterm (pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
      MvPolynomial.C
          (((multiOp qubitPauliMat (e pq))ᴴ * ketBra ketBell).trace *
            (multiOp qubitPauliMat (e pq) * ketBra ketBell).trace) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^
          (Fintype.card (Fin 2) - opWeight ((0 : Fin 2), (0 : Fin 2)) (e pq)) *
        MvPolynomial.X (1 : Fin 2) ^ opWeight ((0 : Fin 2), (0 : Fin 2)) (e pq) =
      if pq.1 = (0, 0) ∧ pq.2 = (0, 0) then MvPolynomial.X (0 : Fin 2) ^ 2
      else if pq.1 = pq.2 then MvPolynomial.X (1 : Fin 2) ^ 2 else 0 := by
    have hconj : (multiOp qubitPauliMat (e pq))ᴴ = multiOp qubitPauliMat (e pq) := by
      rw [multiOp_conjTranspose]
      simp_rw [qubitPauliMat_conjTranspose]
      rfl
    have hw : opWeight ((0 : Fin 2), (0 : Fin 2)) (e pq) =
        (if pq.1 = (0, 0) then 0 else 1) + (if pq.2 = (0, 0) then 0 else 1) := by
      rw [opWeight_def, opSupport_def]
      rcases pq with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        decide
    rw [hconj]
    change MvPolynomial.C
          ((multiOp qubitPauliMat ![pq.1, pq.2] * ketBra ketBell).trace *
            (multiOp qubitPauliMat ![pq.1, pq.2] * ketBra ketBell).trace) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^
          (Fintype.card (Fin 2) - opWeight ((0 : Fin 2), (0 : Fin 2)) (e pq)) *
        MvPolynomial.X (1 : Fin 2) ^ opWeight ((0 : Fin 2), (0 : Fin 2)) (e pq) = _
    rw [trace_qubitPauliMat_mul_ketBell, hw, Fintype.card_fin]
    rcases pq with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
  trans ∑ pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (if pq.1 = (0, 0) ∧ pq.2 = (0, 0)
        then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2
        else if pq.1 = pq.2 then MvPolynomial.X (1 : Fin 2) ^ 2 else 0)
  · exact Finset.sum_congr rfl fun pq _ ↦ hterm pq
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]
    simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, and_self,
      add_zero, zero_add]
    ring

end RankOneStates

end Papers.arxiv_2211_02756
