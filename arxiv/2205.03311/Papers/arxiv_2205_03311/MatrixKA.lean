module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2205_03311.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Matrix Kleene Algebras and Regular Expression Evaluation

This file develops the matrix Kleene star over any `KleeneAlgebra` and regular expression
evaluation `kaEval`, supplying the Kleene algebra matrix machinery used in `KozenCompleteness.lean`
and `KATCompleteness.lean` for Section 6 of `arXiv:2205.03311`.

## Main definitions

- `MatLE` (with `matLE_iff`): pointwise order on matrices over an ordered carrier.
- `matStar`: recursive Kleene star on `Matrix (Fin m) (Fin m) K` over any `KleeneAlgebra K`.
- `matStarFintype`: Kleene star on `Matrix ι ι K` for any `[Fintype ι]`.
- `kaEval`: evaluation of a `RegularExpression α` in any `KleeneAlgebra K`.

## Main results

- `one_le_matStar`, `mul_matStar_le`, `matStar_mul_le`, `matStar_mul_le_of`,
  `mul_matStar_le_of`, `matStar_bisim`: Kleene algebra axioms and bisimulation for `matStar`.
- `kaEval_language`: evaluation in `Language α` coincides with `RegularExpression.matches'`.
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability Matrix

universe u

/-! ### Finite sums in idempotent semirings -/

section IdemSum

variable {K : Type u} [IdemSemiring K] {ι : Type*}

/-- In an idempotent semiring, a finite sum is `≤ c` iff every summand is `≤ c`. -/
theorem finset_sum_le_iff {s : Finset ι} {f : ι → K} {c : K} :
    (∑ i ∈ s, f i) ≤ c ↔ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_le_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- Monotonicity of finite sums in an idempotent semiring. -/
theorem finset_sum_mono {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, f i ≤ g i) :
    (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i :=
  finset_sum_le_iff.2 fun i hi ↦ (h i hi).trans (finset_sum_le_iff.1 le_rfl i hi)

/-- Each summand lies below the finite sum in an idempotent semiring. -/
theorem le_finset_sum {s : Finset ι} {f : ι → K} {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  finset_sum_le_iff.1 le_rfl i hi

/-- In an idempotent semiring, summing a constant `x` over a predicate collapses to `x` or `0`. -/
theorem finset_sum_ite_idem {s : Finset ι} (p : ι → Prop) [DecidablePred p] (x : K) :
    (∑ i ∈ s, if p i then x else 0) = if ∃ i ∈ s, p i then x else 0 := by
  classical
  apply le_antisymm
  · rw [finset_sum_le_iff]
    intro i hi
    split_ifs with hp hex
    · exact le_rfl
    · exact (hex ⟨i, hi, hp⟩).elim
    · exact zero_le_idem _
    · exact le_rfl
  · split_ifs with hex
    · rcases hex with ⟨i, hi, hp⟩
      calc x = if p i then x else 0 := by simp [hp]
        _ ≤ ∑ j ∈ s, if p j then x else 0 := le_finset_sum (f := fun j ↦ if p j then x else 0) hi
    · exact zero_le_idem _

/-- Pointwise order on matrices over an ordered carrier `K` (avoiding orphan `LE Matrix`). -/
def MatLE {m n : Type*} {L : Type u} [LE L] (A B : Matrix m n L) : Prop :=
  ∀ i j, A i j ≤ B i j

local infix:50 " ≤ₘ " => MatLE

/-- Pointwise characterization of `MatLE`. -/
theorem matLE_iff {m n : Type*} {A B : Matrix m n K} : A ≤ₘ B ↔ ∀ i j, A i j ≤ B i j := by rfl

/-- Construct `MatLE` entrywise. -/
theorem MatLE.mk {m n : Type*} {A B : Matrix m n K} (h : ∀ i j, A i j ≤ B i j) : A ≤ₘ B := h

/-- Entrywise elimination of `MatLE`. -/
theorem MatLE.elim {m n : Type*} {A B : Matrix m n K} (h : A ≤ₘ B) (i : m) (j : n) :
    A i j ≤ B i j := h i j

/-- Reflexivity of `MatLE`. -/
theorem MatLE.rfl {m n : Type*} {A : Matrix m n K} : A ≤ₘ A :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `MatLE`. -/
theorem MatLE.trans {m n : Type*} {A B C : Matrix m n K} (h1 : A ≤ₘ B) (h2 : B ≤ₘ C) :
    A ≤ₘ C :=
  fun i j ↦ (h1 i j).trans (h2 i j)

/-- Antisymmetry of `MatLE`. -/
theorem MatLE.antisymm {m n : Type*} {A B : Matrix m n K} (h1 : A ≤ₘ B) (h2 : B ≤ₘ A) :
    A = B := by
  ext i j; exact le_antisymm (h1 i j) (h2 i j)

/-- Equality implies `MatLE`. -/
theorem MatLE.of_eq {m n : Type*} {A B : Matrix m n K} (h : A = B) : A ≤ₘ B :=
  h ▸ MatLE.rfl

/-- Dot product is monotone in both arguments over an idempotent semiring. -/
theorem dotProduct_mono {n : Type*} [Fintype n] {u₁ u₂ v₁ v₂ : n → K}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : u₁ ⬝ᵥ v₁ ≤ u₂ ⬝ᵥ v₂ :=
  finset_sum_mono fun i _ ↦ mul_le_mul' (hu i) (hv i)

/-- Matrix-vector multiplication is monotone in both arguments over an idempotent semiring. -/
theorem mulVec_mono {m n : Type*} [Fintype n] {A₁ A₂ : Matrix m n K} {v₁ v₂ : n → K}
    (hA : A₁ ≤ₘ A₂) (hv : v₁ ≤ v₂) : A₁ *ᵥ v₁ ≤ A₂ *ᵥ v₂ :=
  fun i ↦ dotProduct_mono (fun j ↦ hA i j) hv

/-- Vector-matrix multiplication is monotone in both arguments over an idempotent semiring. -/
theorem vecMul_mono {m n : Type*} [Fintype m] {v₁ v₂ : m → K} {A₁ A₂ : Matrix m n K}
    (hv : v₁ ≤ v₂) (hA : A₁ ≤ₘ A₂) : v₁ ᵥ* A₁ ≤ v₂ ᵥ* A₂ :=
  fun j ↦ dotProduct_mono hv (fun i ↦ hA i j)

/-- Matrix multiplication is monotone in both arguments over an idempotent semiring. -/
theorem matMul_mono {l m n : Type*} [Fintype m] {A₁ A₂ : Matrix l m K} {B₁ B₂ : Matrix m n K}
    (hA : A₁ ≤ₘ A₂) (hB : B₁ ≤ₘ B₂) : A₁ * B₁ ≤ₘ A₂ * B₂ :=
  fun i j ↦ dotProduct_mono (fun k ↦ hA i k) (fun k ↦ hB k j)

/-- Matrix addition is idempotent over an idempotent semiring. -/
theorem matAdd_idem {m n : Type*} (A : Matrix m n K) : A + A = A := by
  ext i j; exact add_idem (A i j)

/-- Matrix addition satisfies `A + B ≤ₘ C ↔ A ≤ₘ C ∧ B ≤ₘ C`. -/
theorem matAdd_le_iff {m n : Type*} {A B C : Matrix m n K} : A + B ≤ₘ C ↔ A ≤ₘ C ∧ B ≤ₘ C := by
  constructor
  · intro h
    exact ⟨fun i j ↦ (add_le_iff.1 (h i j)).1, fun i j ↦ (add_le_iff.1 (h i j)).2⟩
  · rintro ⟨h1, h2⟩ i j
    exact add_le (h1 i j) (h2 i j)

/-- Vector addition satisfies `u + v ≤ w ↔ u ≤ w ∧ v ≤ w`. -/
theorem vecAdd_le_iff {m : Type*} {u v w : m → K} : u + v ≤ w ↔ u ≤ w ∧ v ≤ w := by
  constructor
  · intro h
    exact ⟨fun i ↦ (add_le_iff.1 (h i)).1, fun i ↦ (add_le_iff.1 (h i)).2⟩
  · rintro ⟨h1, h2⟩ i
    exact add_le (h1 i) (h2 i)

/-- Every matrix dominates `0`. -/
theorem zero_le_mat {m n : Type*} (A : Matrix m n K) : (0 : Matrix m n K) ≤ₘ A :=
  fun _ _ ↦ zero_le_idem _

/-- Every vector dominates `0`. -/
theorem zero_le_vec {m : Type*} (v : m → K) : (0 : m → K) ≤ v :=
  fun _ ↦ zero_le_idem _

end IdemSum

local infix:50 " ≤ₘ " => MatLE

/-! ### Recursive Matrix Kleene Star on `Fin m` -/

section MatStar

variable {K : Type u} [KleeneAlgebra K]

/-- Recursive Kleene star on `Matrix (Fin m) (Fin m) K` using block elimination on index `0`. -/
def matStar : {m : ℕ} → Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | m + 1, M =>
    let a : K := M 0 0
    let b : Fin m → K := fun j ↦ M 0 j.succ
    let c : Fin m → K := fun i ↦ M i.succ 0
    let D : Matrix (Fin m) (Fin m) K := fun i j ↦ M i.succ j.succ
    let Ds : Matrix (Fin m) (Fin m) K := matStar D
    let Ds_c : Fin m → K := Ds *ᵥ c
    let b_Ds : Fin m → K := b ᵥ* Ds
    let f : K := (a + b ⬝ᵥ Ds_c)∗
    fun i j ↦
      Fin.cases
        (Fin.cases f (fun j' ↦ f * b_Ds j') j)
        (fun i' ↦ Fin.cases (Ds_c i' * f) (fun j' ↦ Ds i' j' + Ds_c i' * f * b_Ds j') j)
        i

/-- Top-left entry of `matStar M` on `Fin (m + 1)`. -/
theorem matStar_succ_zero_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    matStar M 0 0 =
      (M 0 0 + (fun j : Fin m ↦ M 0 j.succ) ⬝ᵥ
        (matStar (fun i j : Fin m ↦ M i.succ j.succ) *ᵥ (fun i : Fin m ↦ M i.succ 0)))∗ := by
  rfl

/-- Top-right entry of `matStar M` on `Fin (m + 1)`. -/
theorem matStar_succ_zero_succ {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (j : Fin m) :
    matStar M 0 j.succ =
      matStar M 0 0 *
        ((fun r : Fin m ↦ M 0 r.succ) ᵥ* matStar (fun i r : Fin m ↦ M i.succ r.succ)) j := by
  rfl

/-- Bottom-left entry of `matStar M` on `Fin (m + 1)`. -/
theorem matStar_succ_succ_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin m) :
    matStar M i.succ 0 =
      (matStar (fun r s : Fin m ↦ M r.succ s.succ) *ᵥ (fun r : Fin m ↦ M r.succ 0)) i *
        matStar M 0 0 := by
  rfl

/-- Bottom-right entry of `matStar M` on `Fin (m + 1)`. -/
theorem matStar_succ_succ_succ {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : Fin m) :
    matStar M i.succ j.succ =
      matStar (fun r s : Fin m ↦ M r.succ s.succ) i j +
        (matStar (fun r s : Fin m ↦ M r.succ s.succ) *ᵥ (fun r : Fin m ↦ M r.succ 0)) i *
          matStar M 0 0 *
          ((fun r : Fin m ↦ M 0 r.succ) ᵥ* matStar (fun r s : Fin m ↦ M r.succ s.succ)) j := by
  rfl

private theorem dotProduct_mul_right {m : ℕ} (u v : Fin m → K) (x : K) :
    (u ⬝ᵥ v) * x = u ⬝ᵥ (fun i ↦ v i * x) := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

private theorem mul_dotProduct_left {m : ℕ} (x : K) (u v : Fin m → K) :
    x * (u ⬝ᵥ v) = (fun i ↦ x * u i) ⬝ᵥ v := by
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

private theorem mulVec_mul_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K) (x : K) :
    A *ᵥ (fun j ↦ v j * x) = fun i ↦ (A *ᵥ v) i * x := by
  funext i
  exact (dotProduct_mul_right (A i) v x).symm

private theorem mul_vecMul_left {m n : ℕ} (x : K) (u : Fin m → K) (A : Matrix (Fin m) (Fin n) K) :
    (fun i ↦ x * u i) ᵥ* A = fun j ↦ x * (u ᵥ* A) j := by
  funext j
  exact (mul_dotProduct_left x u (fun i ↦ A i j)).symm

private theorem dotProduct_mulVec_eq {m n : ℕ} (u : Fin m → K) (A : Matrix (Fin m) (Fin n) K)
    (v : Fin n → K) : u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v := by
  simpa only [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc] using Finset.sum_comm

private theorem dotProduct_add_right {m : ℕ} (u v w : Fin m → K) :
    u ⬝ᵥ (v + w) = u ⬝ᵥ v + u ⬝ᵥ w := by
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dotProduct_add_left {m : ℕ} (u v w : Fin m → K) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `1 ≤ₘ matStar M` for every square matrix `M`. -/
theorem one_le_matStar : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K), 1 ≤ₘ matStar M
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | m + 1, M => by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Matrix.one_apply_eq, matStar, Fin.cases_zero]
      exact one_le_kstar
    · simp only [Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, matStar, Fin.cases_zero,
        Fin.cases_succ]
      exact zero_le_idem _
    · simp only [Matrix.one_apply_ne (Fin.succ_ne_zero i'), matStar, Fin.cases_zero,
        Fin.cases_succ]
      exact zero_le_idem _
    · simp only [matStar, Fin.cases_succ]
      have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i'.succ j'.succ =
          (1 : Matrix (Fin m) (Fin m) K) i' j' := by
        by_cases h : i' = j'
        · subst h; simp
        · have h' : i'.succ ≠ j'.succ := fun hs ↦ h (Fin.succ_inj.1 hs)
          simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h']
      rw [h1]
      exact (one_le_matStar (fun r s ↦ M r.succ s.succ) i' j').trans
        (by rw [add_eq_sup]; exact le_sup_left)

private abbrev blkRow {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Fin m → K :=
  fun j ↦ M 0 j.succ

private abbrev blkCol {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Fin m → K :=
  fun i ↦ M i.succ 0

private abbrev blkSub {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin m) (Fin m) K :=
  fun i j ↦ M i.succ j.succ

private abbrev blkDsC {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Fin m → K :=
  matStar (blkSub M) *ᵥ blkCol M

private abbrev blkBDs {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : Fin m → K :=
  blkRow M ᵥ* matStar (blkSub M)

private abbrev blkF {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : K :=
  (M 0 0 + blkRow M ⬝ᵥ blkDsC M)∗

/-- `M * matStar M ≤ₘ matStar M` for every square matrix `M`. -/
theorem mul_matStar_le : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K), M * matStar M ≤ₘ matStar M
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | m + 1, M => by
    let a : K := M 0 0
    let b := blkRow M
    let c := blkCol M
    let D := blkSub M
    let Ds := matStar D
    let Ds_c := blkDsC M
    let b_Ds := blkBDs M
    let g : K := b ⬝ᵥ Ds_c
    let f := blkF M
    have ihD : D * Ds ≤ₘ Ds := mul_matStar_le D
    have h1D : (1 : Matrix (Fin m) (Fin m) K) ≤ₘ Ds := one_le_matStar D
    have hD_c : D *ᵥ Ds_c ≤ Ds_c := by
      rw [Matrix.mulVec_mulVec]
      exact mulVec_mono ihD le_rfl
    have hc_le : c ≤ Ds_c := by
      simpa only [Matrix.one_mulVec] using mulVec_mono h1D (le_refl c)
    have haf : a * f ≤ f :=
      (mul_left_mono (by rw [add_eq_sup]; exact le_sup_left : a ≤ a + g)).trans
        mul_kstar_le_kstar
    have hgf : g * f ≤ f :=
      (mul_left_mono (by rw [add_eq_sup]; exact le_sup_right : g ≤ a + g)).trans
        mul_kstar_le_kstar
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · change (M * matStar M) 0 0 ≤ f
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change a * f + b ⬝ᵥ (fun r ↦ Ds_c r * f) ≤ f
      rw [← dotProduct_mul_right]
      exact add_le haf hgf
    · change (M * matStar M) 0 j'.succ ≤ f * b_Ds j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change a * (f * b_Ds j') + b ⬝ᵥ (fun r ↦ Ds r j' + Ds_c r * f * b_Ds j') ≤ f * b_Ds j'
      rw [show (fun r ↦ Ds r j' + Ds_c r * f * b_Ds j') =
          (fun r ↦ Ds r j') + (fun r ↦ Ds_c r * (f * b_Ds j')) by
            funext r; simp only [Pi.add_apply, mul_assoc],
          dotProduct_add_right, ← dotProduct_mul_right, ← mul_assoc]
      have hb1 : b ⬝ᵥ (fun r ↦ Ds r j') = b_Ds j' := rfl
      rw [hb1]
      refine add_le ?_ (add_le ?_ ?_)
      · exact mul_left_mono haf
      · calc b_Ds j' = 1 * b_Ds j' := (one_mul _).symm
          _ ≤ f * b_Ds j' := mul_left_mono one_le_kstar
      · rw [← mul_assoc]
        exact mul_left_mono hgf
    · change (M * matStar M) i'.succ 0 ≤ Ds_c i' * f
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change c i' * f + (D i') ⬝ᵥ (fun r ↦ Ds_c r * f) ≤ Ds_c i' * f
      rw [← dotProduct_mul_right]
      exact add_le (mul_left_mono (hc_le i')) (mul_left_mono (hD_c i'))
    · change (M * matStar M) i'.succ j'.succ ≤ Ds i' j' + Ds_c i' * f * b_Ds j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change c i' * (f * b_Ds j') +
          (D i') ⬝ᵥ (fun r ↦ Ds r j' + Ds_c r * f * b_Ds j') ≤ Ds i' j' + Ds_c i' * f * b_Ds j'
      rw [show (fun r ↦ Ds r j' + Ds_c r * f * b_Ds j') =
          (fun r ↦ Ds r j') + (fun r ↦ Ds_c r * (f * b_Ds j')) by
            funext r; simp only [Pi.add_apply, mul_assoc],
          dotProduct_add_right, ← dotProduct_mul_right]
      have hDD : (D i') ⬝ᵥ (fun r ↦ Ds r j') = (D * Ds) i' j' := rfl
      rw [hDD]
      refine add_le ?_ (add_le ?_ ?_)
      · rw [← mul_assoc]
        exact (mul_left_mono (mul_left_mono (hc_le i'))).trans
          (by rw [add_eq_sup]; exact le_sup_right)
      · exact (ihD i' j').trans (by rw [add_eq_sup]; exact le_sup_left)
      · rw [← mul_assoc]
        exact (mul_left_mono (mul_left_mono (hD_c i'))).trans
          (by rw [add_eq_sup]; exact le_sup_right)

/-- `matStar M * M ≤ₘ matStar M` for every square matrix `M`. -/
theorem matStar_mul_le : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K), matStar M * M ≤ₘ matStar M
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | m + 1, M => by
    have ihD : matStar (blkSub M) * blkSub M ≤ₘ matStar (blkSub M) := matStar_mul_le (blkSub M)
    have h1D : (1 : Matrix (Fin m) (Fin m) K) ≤ₘ matStar (blkSub M) := one_le_matStar (blkSub M)
    have hb_D : blkBDs M ᵥ* blkSub M ≤ blkBDs M := by
      rw [Matrix.vecMul_vecMul]
      exact vecMul_mono le_rfl ihD
    have hb_le : blkRow M ≤ blkBDs M := by
      simpa only [Matrix.vecMul_one] using vecMul_mono (le_refl (blkRow M)) h1D
    have hg_eq : blkBDs M ⬝ᵥ blkCol M = blkRow M ⬝ᵥ blkDsC M :=
      (dotProduct_mulVec_eq (blkRow M) (matStar (blkSub M)) (blkCol M)).symm
    have hfa : blkF M * M 0 0 ≤ blkF M :=
      (mul_right_mono (by rw [add_eq_sup]; exact le_sup_left :
        M 0 0 ≤ M 0 0 + blkRow M ⬝ᵥ blkDsC M)).trans kstar_mul_le_kstar
    have hfg : blkF M * (blkRow M ⬝ᵥ blkDsC M) ≤ blkF M :=
      (mul_right_mono (by rw [add_eq_sup]; exact le_sup_right :
        blkRow M ⬝ᵥ blkDsC M ≤ M 0 0 + blkRow M ⬝ᵥ blkDsC M)).trans kstar_mul_le_kstar
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · change (matStar M * M) 0 0 ≤ blkF M
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change blkF M * M 0 0 + (fun r ↦ blkF M * blkBDs M r) ⬝ᵥ blkCol M ≤ blkF M
      rw [← mul_dotProduct_left, hg_eq]
      exact add_le hfa hfg
    · change (matStar M * M) 0 j'.succ ≤ blkF M * blkBDs M j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change blkF M * blkRow M j' +
          (fun r ↦ blkF M * blkBDs M r) ⬝ᵥ (fun r ↦ blkSub M r j') ≤ blkF M * blkBDs M j'
      rw [← mul_dotProduct_left]
      exact add_le (mul_right_mono (hb_le j')) (mul_right_mono (hb_D j'))
    · change (matStar M * M) i'.succ 0 ≤ blkDsC M i' * blkF M
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change blkDsC M i' * blkF M * M 0 0 +
          (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) ⬝ᵥ blkCol M ≤
          blkDsC M i' * blkF M
      rw [show (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) =
          (fun r ↦ matStar (blkSub M) i' r) + (fun r ↦ (blkDsC M i' * blkF M) * blkBDs M r) by rfl,
          dotProduct_add_left, ← mul_dotProduct_left, hg_eq, mul_assoc, mul_assoc]
      have hDc : (fun r ↦ matStar (blkSub M) i' r) ⬝ᵥ blkCol M = blkDsC M i' := rfl
      rw [hDc]
      refine add_le ?_ (add_le ?_ ?_)
      · exact mul_right_mono hfa
      · calc blkDsC M i' = blkDsC M i' * 1 := (mul_one _).symm
          _ ≤ blkDsC M i' * blkF M := mul_right_mono one_le_kstar
      · exact mul_right_mono hfg
    · change (matStar M * M) i'.succ j'.succ ≤
          matStar (blkSub M) i' j' + blkDsC M i' * blkF M * blkBDs M j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change blkDsC M i' * blkF M * blkRow M j' +
          (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) ⬝ᵥ
            (fun r ↦ blkSub M r j') ≤
          matStar (blkSub M) i' j' + blkDsC M i' * blkF M * blkBDs M j'
      rw [show (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) =
          (fun r ↦ matStar (blkSub M) i' r) + (fun r ↦ (blkDsC M i' * blkF M) * blkBDs M r) by rfl,
          dotProduct_add_left, ← mul_dotProduct_left]
      have hDD : (fun r ↦ matStar (blkSub M) i' r) ⬝ᵥ (fun r ↦ blkSub M r j') =
          (matStar (blkSub M) * blkSub M) i' j' := rfl
      rw [hDD]
      refine add_le ?_ (add_le ?_ ?_)
      · exact (mul_right_mono (hb_le j')).trans (by rw [add_eq_sup]; exact le_sup_right)
      · exact (ihD i' j').trans (by rw [add_eq_sup]; exact le_sup_left)
      · exact (mul_right_mono (hb_D j')).trans (by rw [add_eq_sup]; exact le_sup_right)

/-- Left induction law for `matStar` on column vectors: `M *ᵥ v ≤ v → matStar M *ᵥ v ≤ v`. -/
theorem matStar_mulVec_le_self :
    ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K},
      M *ᵥ v ≤ v → matStar M *ᵥ v ≤ v
  | 0, _, _, _ => fun i ↦ Fin.elim0 i
  | m + 1, M, v, hv => by
    let v₀ : K := v 0
    let w : Fin m → K := fun i ↦ v i.succ
    have hv0 : M 0 0 * v₀ + blkRow M ⬝ᵥ w ≤ v₀ := by
      have h := hv 0
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h
    have hvw : (fun i ↦ blkCol M i * v₀) + blkSub M *ᵥ w ≤ w := by
      intro i'
      have h := hv i'.succ
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply] using h
    have hav0 : M 0 0 * v₀ ≤ v₀ := (add_le_iff.1 hv0).1
    have hbw : blkRow M ⬝ᵥ w ≤ v₀ := (add_le_iff.1 hv0).2
    have hcv0 : (fun i ↦ blkCol M i * v₀) ≤ w := (vecAdd_le_iff.1 hvw).1
    have hDw : blkSub M *ᵥ w ≤ w := (vecAdd_le_iff.1 hvw).2
    have hDsw : matStar (blkSub M) *ᵥ w ≤ w := matStar_mulVec_le_self hDw
    have hDscv0 : (fun i ↦ blkDsC M i * v₀) ≤ w := by
      rw [← mulVec_mul_right]
      exact (mulVec_mono MatLE.rfl hcv0).trans hDsw
    have hgv0 : (blkRow M ⬝ᵥ blkDsC M) * v₀ ≤ v₀ := by
      rw [dotProduct_mul_right]
      exact (dotProduct_mono le_rfl hDscv0).trans hbw
    have hfv0 : blkF M * v₀ ≤ v₀ := kstar_mul_le_self (by rw [add_mul]; exact add_le hav0 hgv0)
    have hbDsw : blkBDs M ⬝ᵥ w ≤ v₀ := by
      rw [← dotProduct_mulVec_eq]
      exact (dotProduct_mono le_rfl hDsw).trans hbw
    have hfbDsw : blkF M * (blkBDs M ⬝ᵥ w) ≤ v₀ := (mul_right_mono hbDsw).trans hfv0
    intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · change (matStar M *ᵥ v) 0 ≤ v₀
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      change blkF M * v₀ + (fun r ↦ blkF M * blkBDs M r) ⬝ᵥ w ≤ v₀
      rw [← mul_dotProduct_left]
      exact add_le hfv0 hfbDsw
    · change (matStar M *ᵥ v) i'.succ ≤ w i'
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      change blkDsC M i' * blkF M * v₀ +
          (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) ⬝ᵥ w ≤ w i'
      rw [show (fun r ↦ matStar (blkSub M) i' r + blkDsC M i' * blkF M * blkBDs M r) =
          (fun r ↦ matStar (blkSub M) i' r) + (fun r ↦ (blkDsC M i' * blkF M) * blkBDs M r) by rfl,
          dotProduct_add_left, ← mul_dotProduct_left, mul_assoc, mul_assoc]
      refine add_le ?_ (add_le ?_ ?_)
      · exact (mul_right_mono hfv0).trans (hDscv0 i')
      · exact hDsw i'
      · exact (mul_right_mono hfbDsw).trans (hDscv0 i')

/-- Right induction law for `matStar` on row vectors: `v ᵥ* M ≤ v → v ᵥ* matStar M ≤ v`. -/
theorem vecMul_matStar_le_self :
    ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {v : Fin m → K},
      v ᵥ* M ≤ v → v ᵥ* matStar M ≤ v
  | 0, _, _, _ => fun i ↦ Fin.elim0 i
  | m + 1, M, v, hv => by
    let v₀ : K := v 0
    let w : Fin m → K := fun i ↦ v i.succ
    have hv0 : v₀ * M 0 0 + w ⬝ᵥ blkCol M ≤ v₀ := by
      have h := hv 0
      simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using h
    have hvw : (fun j ↦ v₀ * blkRow M j) + w ᵥ* blkSub M ≤ w := by
      intro j'
      have h := hv j'.succ
      simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Pi.add_apply] using h
    have hv0a : v₀ * M 0 0 ≤ v₀ := (add_le_iff.1 hv0).1
    have hwc : w ⬝ᵥ blkCol M ≤ v₀ := (add_le_iff.1 hv0).2
    have hv0b : (fun j ↦ v₀ * blkRow M j) ≤ w := (vecAdd_le_iff.1 hvw).1
    have hwD : w ᵥ* blkSub M ≤ w := (vecAdd_le_iff.1 hvw).2
    have hwDs : w ᵥ* matStar (blkSub M) ≤ w := vecMul_matStar_le_self hwD
    have hv0bDs : (fun j ↦ v₀ * blkBDs M j) ≤ w := by
      rw [← mul_vecMul_left]
      exact (vecMul_mono hv0b MatLE.rfl).trans hwDs
    have hv0g : v₀ * (blkRow M ⬝ᵥ blkDsC M) ≤ v₀ := by
      rw [dotProduct_mulVec_eq, mul_dotProduct_left]
      exact (dotProduct_mono hv0bDs le_rfl).trans hwc
    have hv0f : v₀ * blkF M ≤ v₀ := mul_kstar_le_self (by rw [mul_add]; exact add_le hv0a hv0g)
    have hwDsc : w ⬝ᵥ blkDsC M ≤ v₀ := by
      rw [dotProduct_mulVec_eq]
      exact (dotProduct_mono hwDs le_rfl).trans hwc
    have hwDscf : (w ⬝ᵥ blkDsC M) * blkF M ≤ v₀ := (mul_left_mono hwDsc).trans hv0f
    intro j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · change (v ᵥ* matStar M) 0 ≤ v₀
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      change v₀ * blkF M + w ⬝ᵥ (fun r ↦ blkDsC M r * blkF M) ≤ v₀
      rw [← dotProduct_mul_right]
      exact add_le hv0f hwDscf
    · change (v ᵥ* matStar M) j'.succ ≤ w j'
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      change v₀ * (blkF M * blkBDs M j') +
          w ⬝ᵥ (fun r ↦ matStar (blkSub M) r j' + blkDsC M r * blkF M * blkBDs M j') ≤ w j'
      rw [show (fun r ↦ matStar (blkSub M) r j' + blkDsC M r * blkF M * blkBDs M j') =
          (fun r ↦ matStar (blkSub M) r j') + (fun r ↦ blkDsC M r * (blkF M * blkBDs M j')) by
            funext r; simp only [Pi.add_apply, mul_assoc],
          dotProduct_add_right, ← dotProduct_mul_right, ← mul_assoc, ← mul_assoc]
      refine add_le ?_ (add_le ?_ ?_)
      · exact (mul_left_mono hv0f).trans (hv0bDs j')
      · exact hwDs j'
      · exact (mul_left_mono hwDscf).trans (hv0bDs j')

/-- General left induction law for `matStar`: `B ≤ₘ C → M * C ≤ₘ C → matStar M * B ≤ₘ C`. -/
theorem matStar_mul_le_of {m n : ℕ} {M : Matrix (Fin m) (Fin m) K}
    {B C : Matrix (Fin m) (Fin n) K} (hB : B ≤ₘ C) (hMC : M * C ≤ₘ C) :
    matStar M * B ≤ₘ C := by
  refine (matMul_mono MatLE.rfl hB).trans ?_
  intro i j
  exact matStar_mulVec_le_self (M := M) (v := fun r ↦ C r j) (fun r ↦ hMC r j) i

/-- General right induction law for `matStar`: `B ≤ₘ C → C * M ≤ₘ C → B * matStar M ≤ₘ C`. -/
theorem mul_matStar_le_of {m n : ℕ} {M : Matrix (Fin m) (Fin m) K}
    {B C : Matrix (Fin n) (Fin m) K} (hB : B ≤ₘ C) (hCM : C * M ≤ₘ C) :
    B * matStar M ≤ₘ C := by
  refine (matMul_mono hB MatLE.rfl).trans ?_
  intro i j
  exact vecMul_matStar_le_self (M := M) (v := fun r ↦ C i r) (fun r ↦ hCM i r) j

/-- Monotonicity of `matStar`. -/
theorem matStar_mono {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) K} (h : M₁ ≤ₘ M₂) :
    matStar M₁ ≤ₘ matStar M₂ := by
  have h1 : matStar M₁ * 1 ≤ₘ matStar M₂ :=
    matStar_mul_le_of (one_le_matStar M₂) ((matMul_mono h MatLE.rfl).trans (mul_matStar_le M₂))
  simpa only [Matrix.mul_one] using h1

/-- Left unfolding equation `1 + M * matStar M = matStar M`. -/
theorem one_add_mul_matStar {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    1 + M * matStar M = matStar M := by
  apply MatLE.antisymm (matAdd_le_iff.2 ⟨one_le_matStar M, mul_matStar_le M⟩)
  have hle : M * (1 + M * matStar M) ≤ₘ 1 + M * matStar M := by
    refine (matMul_mono MatLE.rfl (matAdd_le_iff.2 ⟨one_le_matStar M, mul_matStar_le M⟩)).trans ?_
    exact fun i j ↦ by rw [Matrix.add_apply, add_eq_sup]; exact le_sup_right
  have h1 : (1 : Matrix (Fin m) (Fin m) K) ≤ₘ 1 + M * matStar M :=
    fun i j ↦ by rw [Matrix.add_apply, add_eq_sup]; exact le_sup_left
  simpa only [Matrix.mul_one] using matStar_mul_le_of h1 hle

/-- Right unfolding equation `1 + matStar M * M = matStar M`. -/
theorem one_add_matStar_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    1 + matStar M * M = matStar M := by
  apply MatLE.antisymm (matAdd_le_iff.2 ⟨one_le_matStar M, matStar_mul_le M⟩)
  have hle : (1 + matStar M * M) * M ≤ₘ 1 + matStar M * M := by
    refine (matMul_mono (matAdd_le_iff.2 ⟨one_le_matStar M, matStar_mul_le M⟩) MatLE.rfl).trans ?_
    exact fun i j ↦ by rw [Matrix.add_apply, add_eq_sup]; exact le_sup_right
  have h1 : (1 : Matrix (Fin m) (Fin m) K) ≤ₘ 1 + matStar M * M :=
    fun i j ↦ by rw [Matrix.add_apply, add_eq_sup]; exact le_sup_left
  simpa only [Matrix.one_mul] using mul_matStar_le_of h1 hle

/-- `matStar M * matStar M = matStar M`. -/
theorem matStar_mul_matStar {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    matStar M * matStar M = matStar M := by
  apply MatLE.antisymm
  · exact matStar_mul_le_of MatLE.rfl (mul_matStar_le M)
  · simpa only [Matrix.mul_one] using matMul_mono (MatLE.rfl (A := matStar M)) (one_le_matStar M)

/-- Left matrix bisimulation: `M₁ * X ≤ₘ X * M₂ → matStar M₁ * X ≤ₘ X * matStar M₂`. -/
theorem matStar_bisim_le {m₁ m₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) K}
    {M₂ : Matrix (Fin m₂) (Fin m₂) K} {X : Matrix (Fin m₁) (Fin m₂) K}
    (h : M₁ * X ≤ₘ X * M₂) : matStar M₁ * X ≤ₘ X * matStar M₂ := by
  refine matStar_mul_le_of ?_ ?_
  · simpa only [Matrix.mul_one] using matMul_mono (MatLE.rfl (A := X)) (one_le_matStar M₂)
  · exact (MatLE.of_eq (Matrix.mul_assoc _ _ _).symm).trans
      ((matMul_mono h MatLE.rfl).trans
        ((MatLE.of_eq (Matrix.mul_assoc _ _ _)).trans
          (matMul_mono MatLE.rfl (mul_matStar_le M₂))))

/-- Right matrix bisimulation: `X * M₂ ≤ₘ M₁ * X → X * matStar M₂ ≤ₘ matStar M₁ * X`. -/
theorem matStar_bisim_ge {m₁ m₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) K}
    {M₂ : Matrix (Fin m₂) (Fin m₂) K} {X : Matrix (Fin m₁) (Fin m₂) K}
    (h : X * M₂ ≤ₘ M₁ * X) : X * matStar M₂ ≤ₘ matStar M₁ * X := by
  refine mul_matStar_le_of ?_ ?_
  · simpa only [Matrix.one_mul] using matMul_mono (one_le_matStar M₁) (MatLE.rfl (A := X))
  · exact (MatLE.of_eq (Matrix.mul_assoc _ _ _)).trans
      ((matMul_mono MatLE.rfl h).trans
        ((MatLE.of_eq (Matrix.mul_assoc _ _ _).symm).trans
          (matMul_mono (matStar_mul_le M₁) MatLE.rfl)))

/-- Matrix bisimulation equality: `M₁ * X = X * M₂ → matStar M₁ * X = X * matStar M₂`. -/
theorem matStar_bisim {m₁ m₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) K}
    {M₂ : Matrix (Fin m₂) (Fin m₂) K} {X : Matrix (Fin m₁) (Fin m₂) K}
    (h : M₁ * X = X * M₂) : matStar M₁ * X = X * matStar M₂ :=
  MatLE.antisymm (matStar_bisim_le (MatLE.of_eq h)) (matStar_bisim_ge (MatLE.of_eq h.symm))

/-- Kleene star on `Matrix ι ι K` for any finite index type `ι`, transferred from `Fin (card ι)`. -/
noncomputable def matStarFintype {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) : Matrix ι ι K :=
  let e := Fintype.equivFin ι
  Matrix.submatrix (matStar (Matrix.submatrix M e.symm e.symm)) e e

/-- Entrywise characterization of `matStarFintype`. -/
theorem matStarFintype_apply {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (i j : ι) :
    matStarFintype M i j =
      matStar (Matrix.submatrix M (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm)
        (Fintype.equivFin ι i) (Fintype.equivFin ι j) := by
  rfl

private theorem submatrix_mul_equiv {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (A B : Matrix ι ι K) :
    Matrix.submatrix (A * B) e.symm e.symm =
      Matrix.submatrix A e.symm e.symm * Matrix.submatrix B e.symm e.symm := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private theorem submatrix_mul_equiv_fwd {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (A B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K) :
    Matrix.submatrix (A * B) e e = Matrix.submatrix A e e * Matrix.submatrix B e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e fun k ↦ A (e i) k * B k (e j)).symm

/-- `1 ≤ₘ matStarFintype M`. -/
theorem one_le_matStarFintype {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    1 ≤ₘ matStarFintype M := by
  intro i j
  let e := Fintype.equivFin ι
  have h1 : (1 : Matrix ι ι K) i j = (1 : Matrix (Fin (Fintype.card ι)) _ K) (e i) (e j) := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' ↦ h (e.injective h'))]
  rw [h1]
  exact one_le_matStar _ (e i) (e j)

/-- `M * matStarFintype M ≤ₘ matStarFintype M`. -/
theorem mul_matStarFintype_le {ι : Type*} [Fintype ι] (M : Matrix ι ι K) :
    M * matStarFintype M ≤ₘ matStarFintype M := by
  let e := Fintype.equivFin ι
  have hM : Matrix.submatrix (Matrix.submatrix M e.symm e.symm) e e = M := by
    ext i j; simp
  have hlhs : M * matStarFintype M =
      Matrix.submatrix (Matrix.submatrix M e.symm e.symm *
        matStar (Matrix.submatrix M e.symm e.symm)) e e := by
    rw [submatrix_mul_equiv_fwd e, hM]
    rfl
  rw [hlhs]
  intro i j
  exact mul_matStar_le (K := K) (Matrix.submatrix M e.symm e.symm) (e i) (e j)

/-- `matStarFintype M * M ≤ₘ matStarFintype M`. -/
theorem matStarFintype_mul_le {ι : Type*} [Fintype ι] (M : Matrix ι ι K) :
    matStarFintype M * M ≤ₘ matStarFintype M := by
  let e := Fintype.equivFin ι
  have hM : Matrix.submatrix (Matrix.submatrix M e.symm e.symm) e e = M := by
    ext i j; simp
  have hlhs : matStarFintype M * M =
      Matrix.submatrix (matStar (Matrix.submatrix M e.symm e.symm) *
        Matrix.submatrix M e.symm e.symm) e e := by
    rw [submatrix_mul_equiv_fwd e, hM]
    rfl
  rw [hlhs]
  intro i j
  exact matStar_mul_le (K := K) (Matrix.submatrix M e.symm e.symm) (e i) (e j)

/-- Left induction law for `matStarFintype`. -/
theorem matStarFintype_mul_le_of {ι : Type*} [Fintype ι]
    {M B C : Matrix ι ι K} (hB : B ≤ₘ C) (hMC : M * C ≤ₘ C) :
    matStarFintype M * B ≤ₘ C := by
  let e := Fintype.equivFin ι
  have hB' : Matrix.submatrix B e.symm e.symm ≤ₘ Matrix.submatrix C e.symm e.symm :=
    fun i j ↦ hB (e.symm i) (e.symm j)
  have hMC' : Matrix.submatrix M e.symm e.symm * Matrix.submatrix C e.symm e.symm ≤ₘ
      Matrix.submatrix C e.symm e.symm := by
    rw [← submatrix_mul_equiv e]
    exact fun i j ↦ hMC (e.symm i) (e.symm j)
  have hres := matStar_mul_le_of hB' hMC'
  intro i j
  have hstep := hres (e i) (e j)
  have hlhs : (matStarFintype M * B) i j =
      (matStar (Matrix.submatrix M e.symm e.symm) *
        Matrix.submatrix B e.symm e.symm) (e i) (e j) := by
    simp only [matStarFintype, Matrix.mul_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun k ↦
      matStar (Matrix.submatrix M e.symm e.symm) (e i) (e k) * B k j).symm.trans
      (by simp)
  rw [hlhs]
  simpa using hstep

/-- Right induction law for `matStarFintype`. -/
theorem mul_matStarFintype_le_of {ι : Type*} [Fintype ι]
    {M B C : Matrix ι ι K} (hB : B ≤ₘ C) (hCM : C * M ≤ₘ C) :
    B * matStarFintype M ≤ₘ C := by
  let e := Fintype.equivFin ι
  have hB' : Matrix.submatrix B e.symm e.symm ≤ₘ Matrix.submatrix C e.symm e.symm :=
    fun i j ↦ hB (e.symm i) (e.symm j)
  have hCM' : Matrix.submatrix C e.symm e.symm * Matrix.submatrix M e.symm e.symm ≤ₘ
      Matrix.submatrix C e.symm e.symm := by
    rw [← submatrix_mul_equiv e]
    exact fun i j ↦ hCM (e.symm i) (e.symm j)
  have hres := mul_matStar_le_of hB' hCM'
  intro i j
  have hstep := hres (e i) (e j)
  have hlhs : (B * matStarFintype M) i j =
      (Matrix.submatrix B e.symm e.symm *
        matStar (Matrix.submatrix M e.symm e.symm)) (e i) (e j) := by
    simp only [matStarFintype, Matrix.mul_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun k ↦
      B i k * matStar (Matrix.submatrix M e.symm e.symm) (e k) (e j)).symm.trans
      (by simp)
  rw [hlhs]
  simpa using hstep

end MatStar

/-! ### Regular expression evaluation in Kleene algebras -/

/-- Evaluation of a `RegularExpression α` in any `KleeneAlgebra K`. -/
def kaEval {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) : RegularExpression α → K
  | .zero => 0
  | .epsilon => 1
  | .char a => f a
  | .plus r₁ r₂ => kaEval f r₁ + kaEval f r₂
  | .comp r₁ r₂ => kaEval f r₁ * kaEval f r₂
  | .star r => (kaEval f r)∗

@[simp] theorem kaEval_zero {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) :
    kaEval f (0 : RegularExpression α) = 0 := by rfl

@[simp] theorem kaEval_one {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) :
    kaEval f (1 : RegularExpression α) = 1 := by rfl

@[simp] theorem kaEval_char {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) (a : α) :
    kaEval f (.char a) = f a := by rfl

@[simp] theorem kaEval_add {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K)
    (r₁ r₂ : RegularExpression α) : kaEval f (r₁ + r₂) = kaEval f r₁ + kaEval f r₂ := by rfl

@[simp] theorem kaEval_mul {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K)
    (r₁ r₂ : RegularExpression α) : kaEval f (r₁ * r₂) = kaEval f r₁ * kaEval f r₂ := by rfl

@[simp] theorem kaEval_star {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K)
    (r : RegularExpression α) : kaEval f r.star = (kaEval f r)∗ := by rfl

theorem kaEval_zero_ctor {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) :
    kaEval f (.zero : RegularExpression α) = 0 := by rfl

theorem kaEval_epsilon {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K) :
    kaEval f (.epsilon : RegularExpression α) = 1 := by rfl

theorem kaEval_plus {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K)
    (r₁ r₂ : RegularExpression α) : kaEval f (r₁.plus r₂) = kaEval f r₁ + kaEval f r₂ := by rfl

theorem kaEval_comp {α : Type*} {K : Type u} [KleeneAlgebra K] (f : α → K)
    (r₁ r₂ : RegularExpression α) : kaEval f (r₁.comp r₂) = kaEval f r₁ * kaEval f r₂ := by rfl

/-- Evaluation of a `RegularExpression α` in `Language α` via singletons equals `matches'`. -/
theorem kaEval_language {α : Type*} (r : RegularExpression α) :
    kaEval (fun a : α ↦ ({[a]} : Language α)) r = r.matches' := by
  induction r with
  | zero => exact RegularExpression.matches'_zero.symm
  | epsilon => exact RegularExpression.matches'_epsilon.symm
  | char a => exact (RegularExpression.matches'_char a).symm
  | plus r₁ r₂ ih₁ ih₂ =>
    rw [RegularExpression.plus_def, kaEval_add, ih₁, ih₂, RegularExpression.matches'_add]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [RegularExpression.comp_def, kaEval_mul, ih₁, ih₂, RegularExpression.matches'_mul]
  | star r ih =>
    rw [kaEval_star, ih, RegularExpression.matches'_star]

/-- Exported dot-product helpers used by `KozenCompleteness` and `KATCompleteness`. -/
theorem dotProduct_mul_right' {m : ℕ} {K : Type u} [KleeneAlgebra K] (u v : Fin m → K) (x : K) :
    (u ⬝ᵥ v) * x = u ⬝ᵥ (fun i ↦ v i * x) :=
  dotProduct_mul_right u v x

/-- Left scalar distributivity into dot products over `Fin m`. -/
theorem mul_dotProduct_left' {m : ℕ} {K : Type u} [KleeneAlgebra K] (x : K) (u v : Fin m → K) :
    x * (u ⬝ᵥ v) = (fun i ↦ x * u i) ⬝ᵥ v :=
  mul_dotProduct_left x u v

/-- Right scalar distributivity into `mulVec` over `Fin m × Fin n`. -/
theorem mulVec_mul_right' {m n : ℕ} {K : Type u} [KleeneAlgebra K] (A : Matrix (Fin m) (Fin n) K)
    (v : Fin n → K) (x : K) : A *ᵥ (fun j ↦ v j * x) = fun i ↦ (A *ᵥ v) i * x :=
  mulVec_mul_right A v x

/-- Associativity between dot product and matrix-vector multiplication. -/
theorem dotProduct_mulVec_eq' {m n : ℕ} {K : Type u} [KleeneAlgebra K] (u : Fin m → K)
    (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K) : u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v :=
  dotProduct_mulVec_eq u A v

/-- Right additivity of dot products. -/
theorem dotProduct_add_right' {m : ℕ} {K : Type u} [KleeneAlgebra K] (u v w : Fin m → K) :
    u ⬝ᵥ (v + w) = u ⬝ᵥ v + u ⬝ᵥ w :=
  dotProduct_add_right u v w

/-- Left additivity of dot products. -/
theorem dotProduct_add_left' {m : ℕ} {K : Type u} [KleeneAlgebra K] (u v w : Fin m → K) :
    (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w :=
  dotProduct_add_left u v w

end Papers.arxiv_2205_03311
