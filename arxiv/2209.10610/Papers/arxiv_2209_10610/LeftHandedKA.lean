module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr

/-!
# Left-Handed Kleene Algebras, Matrices, and Finite Semigroup Star-Splitting

This module develops the pure algebraic theory of left-handed Kleene algebras needed to prove
Kozen and Tiuryn's completeness theorem (Theorem 1, `thm:KT-completeness`, `main.tex:183-185`)
unconditionally under standard Lean axioms:

- `LeftHandedKA`: an `IdemSemiring` with a `KStar` operator satisfying `1 ≤ a∗`, `a * a∗ ≤ a∗`,
  and left induction `a * b ≤ b → a∗ * b ≤ b`.
- Derived identities in any `LeftHandedKA`: `1 + a * a∗ = a∗`, `a∗ * a ≤ a∗`, both sliding rules
  `x * (y * x)∗ = (x * y)∗ * x`, both denesting rules `(x + y)∗ ≤ y∗ * (x * y∗)∗` and
  `(x + y)∗ ≤ (y∗ * x)∗ * y∗`, and even/odd splitting `x∗ ≤ (1 + x) * (x * x)∗`.
- `FinMat n K`: `n × n` matrices over `K` forming a `LeftHandedKA` by block induction on `n`.
- Column-sum scalar left induction and group-Cayley `P(A * A∗)` preservation.
- `semigroup_star_splitting`: for any finite subsemigroup `T` of a finite semigroup `M` and any
  compatible predicate `P : M → K → Prop`, `(∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m` with
  `∀ m ∈ T, P m (b m)`.

## Main definitions

- `Papers.arxiv_2209_10610.LeftHandedKA`
- `Papers.arxiv_2209_10610.FinMat`

## Main results

- `Papers.arxiv_2209_10610.LeftHandedKA.sliding`
- `Papers.arxiv_2209_10610.LeftHandedKA.denest_right`
- `Papers.arxiv_2209_10610.LeftHandedKA.denest_left`
- `Papers.arxiv_2209_10610.semigroup_star_splitting`
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

universe u v

/-! ### Left-handed Kleene algebras and core identities -/

/-- A left-handed Kleene algebra: an idempotent semiring equipped with a unary star operation `∗`
satisfying `1 ≤ a∗`, `a * a∗ ≤ a∗`, and left induction `a * b ≤ b → a∗ * b ≤ b`. -/
class LeftHandedKA (K : Type u) extends IdemSemiring K, KStar K where
  /-- `1 ≤ a∗`. -/
  lh_one_le_kstar (a : K) : 1 ≤ a∗
  /-- `a * a∗ ≤ a∗`. -/
  lh_mul_kstar_le_kstar (a : K) : a * a∗ ≤ a∗
  /-- Left induction: `a * b ≤ b → a∗ * b ≤ b`. -/
  lh_kstar_mul_le_self (a b : K) : a * b ≤ b → a∗ * b ≤ b

namespace LeftHandedKA

variable {K : Type u} [LeftHandedKA K]

/-- Generalized left induction: `b ≤ c → a * c ≤ c → a∗ * b ≤ c`. -/
theorem kstar_mul_le {a b c : K} (hb : b ≤ c) (ha : a * c ≤ c) : a∗ * b ≤ c :=
  (mul_le_mul_right hb a∗).trans (lh_kstar_mul_le_self a c ha)

/-- `a ≤ a∗` in any left-handed Kleene algebra. -/
theorem le_kstar (a : K) : a ≤ a∗ := by
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * a∗ := by gcongr; exact lh_one_le_kstar a
    _ ≤ a∗ := lh_mul_kstar_le_kstar a

/-- Left induction with `b = 1`: `1 ≤ c → a * c ≤ c → a∗ ≤ c`. -/
theorem kstar_le {a c : K} (h1 : 1 ≤ c) (ha : a * c ≤ c) : a∗ ≤ c := by
  simpa only [mul_one] using kstar_mul_le h1 ha

/-- Left unfolding equality: `1 + a * a∗ = a∗`. -/
theorem one_add_mul_kstar (a : K) : 1 + a * a∗ = a∗ := by
  apply le_antisymm (add_le (lh_one_le_kstar a) (lh_mul_kstar_le_kstar a))
  apply kstar_le
  · exact (add_le_iff.mp le_rfl).1
  · calc a * (1 + a * a∗) = a * 1 + a * (a * a∗) := mul_add a 1 (a * a∗)
      _ ≤ a * a∗ + a * a∗ := by
        gcongr
        · exact lh_one_le_kstar a
        · exact lh_mul_kstar_le_kstar a
      _ = a * a∗ := add_idem _
      _ ≤ 1 + a * a∗ := (add_le_iff.mp le_rfl).2

/-- Monotonicity of Kleene star in any left-handed Kleene algebra. -/
@[gcongr]
theorem kstar_mono {a b : K} (h : a ≤ b) : a∗ ≤ b∗ := by
  apply kstar_le (lh_one_le_kstar b)
  calc a * b∗ ≤ b * b∗ := by gcongr
    _ ≤ b∗ := lh_mul_kstar_le_kstar b

/-- `a∗ * a∗ = a∗`. -/
theorem kstar_mul_kstar (a : K) : a∗ * a∗ = a∗ := by
  apply le_antisymm
  · exact lh_kstar_mul_le_self a a∗ (lh_mul_kstar_le_kstar a)
  · calc a∗ = 1 * a∗ := (one_mul a∗).symm
      _ ≤ a∗ * a∗ := by gcongr; exact lh_one_le_kstar a

/-- `a∗ * a ≤ a∗` follows from left induction alone. -/
theorem kstar_mul_le_kstar (a : K) : a∗ * a ≤ a∗ :=
  kstar_mul_le (le_kstar a) (lh_mul_kstar_le_kstar a)

/-- `0∗ = 1`. -/
theorem kstar_zero : (0 : K)∗ = 1 :=
  le_antisymm (kstar_le le_rfl (by simp)) (lh_one_le_kstar 0)

/-- `1∗ = 1`. -/
theorem kstar_one : (1 : K)∗ = 1 :=
  le_antisymm (kstar_le le_rfl (by simp)) (lh_one_le_kstar 1)

/-- Sliding inequality (forward): `x * (y * x)∗ ≤ (x * y)∗ * x`. -/
theorem sliding_le (x y : K) : x * (y * x)∗ ≤ (x * y)∗ * x := by
  have haux : (y * x)∗ ≤ 1 + y * ((x * y)∗ * x) := by
    apply kstar_le (add_le_iff.mp le_rfl).1
    have hstep1 : y * ((x * y) * (x * y)∗) * x ≤ y * ((x * y)∗ * x) := by
      rw [mul_assoc y]
      gcongr
      exact lh_mul_kstar_le_kstar (x * y)
    have hstep2 : y * x + y * ((x * y)∗ * x) = y * ((1 + (x * y)∗) * x) := by
      rw [add_mul, one_mul, mul_add]
    calc (y * x) * (1 + y * ((x * y)∗ * x))
        = y * x + y * ((x * y) * (x * y)∗) * x := by
          rw [mul_add, mul_one]; simp only [mul_assoc]
      _ ≤ y * x + y * ((x * y)∗ * x) := add_le_add le_rfl hstep1
      _ = y * ((1 + (x * y)∗) * x) := hstep2
      _ = y * ((x * y)∗ * x) := by
          rw [add_eq_right_iff_le.mpr (lh_one_le_kstar (x * y))]
      _ ≤ 1 + y * ((x * y)∗ * x) := (add_le_iff.mp le_rfl).2
  calc x * (y * x)∗ ≤ x * (1 + y * ((x * y)∗ * x)) := by gcongr
    _ = (1 + (x * y) * (x * y)∗) * x := by
      rw [mul_add, mul_one, add_mul, one_mul]; simp only [mul_assoc]
    _ = (x * y)∗ * x := by rw [one_add_mul_kstar]

/-- Sliding inequality (reverse): `(x * y)∗ * x ≤ x * (y * x)∗`. -/
theorem sliding_ge (x y : K) : (x * y)∗ * x ≤ x * (y * x)∗ := by
  apply kstar_mul_le
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (y * x)∗ := by gcongr; exact lh_one_le_kstar (y * x)
  · calc (x * y) * (x * (y * x)∗) = x * ((y * x) * (y * x)∗) := by simp only [mul_assoc]
      _ ≤ x * (y * x)∗ := by gcongr; exact lh_mul_kstar_le_kstar (y * x)

/-- Sliding identity: `x * (y * x)∗ = (x * y)∗ * x`. -/
theorem sliding (x y : K) : x * (y * x)∗ = (x * y)∗ * x :=
  le_antisymm (sliding_le x y) (sliding_ge x y)

/-- `x * x∗ = x∗ * x` in any left-handed Kleene algebra. -/
theorem mul_kstar_eq_kstar_mul (x : K) : x * x∗ = x∗ * x := by
  simpa only [one_mul, mul_one] using sliding x 1

/-- Right denesting inequality: `(x + y)∗ ≤ y∗ * (x * y∗)∗`. -/
theorem denest_right (x y : K) : (x + y)∗ ≤ y∗ * (x * y∗)∗ := by
  apply kstar_le
  · calc (1 : K) = 1 * 1 := (one_mul 1).symm
      _ ≤ y∗ * (x * y∗)∗ := mul_le_mul' (lh_one_le_kstar y) (lh_one_le_kstar (x * y∗))
  · rw [add_mul]
    apply add_le
    · calc x * (y∗ * (x * y∗)∗) = (x * y∗) * (x * y∗)∗ := (mul_assoc _ _ _).symm
        _ ≤ (x * y∗)∗ := lh_mul_kstar_le_kstar _
        _ = 1 * (x * y∗)∗ := (one_mul _).symm
        _ ≤ y∗ * (x * y∗)∗ := by gcongr; exact lh_one_le_kstar y
    · calc y * (y∗ * (x * y∗)∗) = (y * y∗) * (x * y∗)∗ := (mul_assoc _ _ _).symm
        _ ≤ y∗ * (x * y∗)∗ := by gcongr; exact lh_mul_kstar_le_kstar y

/-- Left denesting inequality: `(x + y)∗ ≤ (y∗ * x)∗ * y∗`. -/
theorem denest_left (x y : K) : (x + y)∗ ≤ (y∗ * x)∗ * y∗ :=
  (denest_right x y).trans (sliding_le y∗ x)

/-- Even/odd splitting: `x∗ ≤ (1 + x) * (x * x)∗`. -/
theorem even_odd (x : K) : x∗ ≤ (1 + x) * (x * x)∗ := by
  apply kstar_le
  · calc (1 : K) = 1 * 1 := (one_mul 1).symm
      _ ≤ (1 + x) * (x * x)∗ :=
        mul_le_mul' (add_le_iff.mp le_rfl).1 (lh_one_le_kstar (x * x))
  · calc
      x * ((1 + x) * (x * x)∗) = x * (x * x)∗ + (x * x) * (x * x)∗ := by
        rw [add_mul, one_mul, mul_add, ← mul_assoc]
      _ ≤ x * (x * x)∗ + (x * x)∗ := add_le_add le_rfl (lh_mul_kstar_le_kstar (x * x))
      _ = (1 + x) * (x * x)∗ := by rw [add_comm, add_mul, one_mul]

/-- Finite sum upper bound in any idempotent semiring. -/
theorem sum_le {ι : Type*} {s : Finset ι} {f : ι → K} {c : K}
    (h : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Single term lower bound for a finite sum in any idempotent semiring. -/
theorem le_sum {ι : Type*} {s : Finset ι} {f : ι → K} {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact (add_le_iff.mp le_rfl).1

/-- Monotonicity of finite sums in any idempotent semiring. -/
theorem sum_le_sum {ι : Type*} {s : Finset ι} {f g : ι → K}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
  sum_le fun i hi ↦ (h i hi).trans (le_sum hi)

end LeftHandedKA

/-! ### Finite `n × n` matrices over a left-handed Kleene algebra -/

/-- `n × n` matrices over `K`, wrapped as a structure to define `LeftHandedKA (FinMat n K)`
cleanly without orphan instances on Mathlib's `Matrix`. -/
@[ext]
structure FinMat (n : ℕ) (K : Type u) where
  /-- Matrix entry `(i, j)`. -/
  entry : Fin n → Fin n → K

namespace FinMat

section Semiring

variable {n : ℕ} {K : Type u} [IdemSemiring K]

instance : Zero (FinMat n K) where
  zero := ⟨fun _ _ ↦ 0⟩

instance : One (FinMat n K) where
  one := ⟨fun i j ↦ if i = j then 1 else 0⟩

instance : Add (FinMat n K) where
  add A B := ⟨fun i j ↦ A.entry i j + B.entry i j⟩

instance : Mul (FinMat n K) where
  mul A B := ⟨fun i j ↦ ∑ k : Fin n, A.entry i k * B.entry k j⟩

@[simp] theorem entry_zero (i j : Fin n) : (0 : FinMat n K).entry i j = 0 := rfl
@[simp] theorem entry_one (i j : Fin n) :
    (1 : FinMat n K).entry i j = if i = j then 1 else 0 := rfl
@[simp] theorem entry_add (A B : FinMat n K) (i j : Fin n) :
    (A + B).entry i j = A.entry i j + B.entry i j := rfl
@[simp] theorem entry_mul (A B : FinMat n K) (i j : Fin n) :
    (A * B).entry i j = ∑ k : Fin n, A.entry i k * B.entry k j := rfl

instance : Semiring (FinMat n K) where
  add_assoc A B C := by ext i j; exact add_assoc _ _ _
  zero_add A := by ext i j; exact zero_add _
  add_zero A := by ext i j; exact add_zero _
  add_comm A B := by ext i j; exact add_comm _ _
  nsmul := nsmulRec
  left_distrib A B C := by
    ext i j
    simp only [entry_mul, entry_add, mul_add, Finset.sum_add_distrib]
  right_distrib A B C := by
    ext i j
    simp only [entry_mul, entry_add, add_mul, Finset.sum_add_distrib]
  zero_mul A := by ext i j; simp
  mul_zero A := by ext i j; simp
  mul_assoc A B C := by
    ext i j
    simp only [entry_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  one_mul A := by ext i j; simp
  mul_one A := by ext i j; simp

instance : IdemSemiring (FinMat n K) where
  le A B := ∀ i j, A.entry i j ≤ B.entry i j
  lt A B := (∀ i j, A.entry i j ≤ B.entry i j) ∧ ¬ ∀ i j, B.entry i j ≤ A.entry i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 i j := (h1 i j).trans (h2 i j)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := FinMat.ext (funext fun i ↦ funext fun j ↦ le_antisymm (h1 i j) (h2 i j))
  sup A B := A + B
  le_sup_left _ _ _ _ := (add_le_iff.mp le_rfl).1
  le_sup_right _ _ _ _ := (add_le_iff.mp le_rfl).2
  sup_le _ _ _ h1 h2 i j := add_le (h1 i j) (h2 i j)
  bot := 0
  bot_le _ _ _ := zero_le
  add_eq_sup _ _ := rfl

/-- Entrywise characterization of `A ≤ B` in `FinMat n K`. -/
theorem le_iff (A B : FinMat n K) : A ≤ B ↔ ∀ i j, A.entry i j ≤ B.entry i j := Iff.rfl

end Semiring

section MatKStar

variable {K : Type u} [LeftHandedKA K]

/-- Recursive block Kleene star on `FinMat n K`. -/
def matKStar : ∀ {n : ℕ}, FinMat n K → FinMat n K
  | 0, _ => ⟨fun i _ ↦ Fin.elim0 i⟩
  | n + 1, M =>
    let a : K := M.entry 0 0
    let b : Fin n → K := fun j ↦ M.entry 0 j.succ
    let c : Fin n → K := fun i ↦ M.entry i.succ 0
    let D : FinMat n K := ⟨fun i j ↦ M.entry i.succ j.succ⟩
    let Ds : FinMat n K := matKStar D
    let f : K := a + ∑ u : Fin n, ∑ v : Fin n, b u * Ds.entry u v * c v
    let fs : K := f∗
    ⟨fun i j ↦
      Fin.cases
        (Fin.cases fs (fun j' ↦ ∑ u : Fin n, fs * b u * Ds.entry u j') j)
        (fun i' ↦ Fin.cases
          (∑ u : Fin n, Ds.entry i' u * c u * fs)
          (fun j' ↦ Ds.entry i' j' +
            ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j')
          j)
        i⟩

private theorem matKStar_spec : ∀ {n : ℕ} (M : FinMat n K),
    (1 ≤ matKStar M) ∧
    (M * matKStar M ≤ matKStar M) ∧
    (∀ z : Fin n → K, (∀ i, ∑ k, M.entry i k * z k ≤ z i) →
      ∀ i, ∑ k, (matKStar M).entry i k * z k ≤ z i)
  | 0, _ =>
    ⟨fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i⟩
  | n + 1, M => by
    let a : K := M.entry 0 0
    let b : Fin n → K := fun j ↦ M.entry 0 j.succ
    let c : Fin n → K := fun i ↦ M.entry i.succ 0
    let D : FinMat n K := ⟨fun i j ↦ M.entry i.succ j.succ⟩
    let Ds : FinMat n K := matKStar D
    let f : K := a + ∑ u : Fin n, ∑ v : Fin n, b u * Ds.entry u v * c v
    let fs : K := f∗
    obtain ⟨hD1, hDmul, hDind⟩ := matKStar_spec D
    have hD1' : ∀ i j : Fin n, (if i = j then (1 : K) else 0) ≤ Ds.entry i j := hD1
    have hDmul' : ∀ i j : Fin n, ∑ k : Fin n, D.entry i k * Ds.entry k j ≤ Ds.entry i j := hDmul
    have h1_le : 1 ≤ matKStar M := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa [matKStar, f, fs, a, b, c, D, Ds] using LeftHandedKA.lh_one_le_kstar f
      · simp [entry_one, (Fin.succ_ne_zero j').symm]
      · simp [entry_one, Fin.succ_ne_zero i']
      · simp only [entry_one, Fin.succ_inj, matKStar, Fin.cases_succ]
        exact (hD1' i' j').trans (add_le_iff.mp le_rfl).1
    have hmul_le : M * matKStar M ≤ matKStar M := by
      intro i j
      rw [entry_mul, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · -- (0, 0)
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        have hstep : a * fs + ∑ k : Fin n, b k * (∑ u : Fin n, Ds.entry k u * c u * fs)
            = f * fs := by
          simp only [f, add_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact hstep.le.trans (LeftHandedKA.lh_mul_kstar_le_kstar f)
      · -- (0, j'.succ)
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        have hstep : a * (∑ u : Fin n, fs * b u * Ds.entry u j') +
            ∑ k : Fin n, b k * (Ds.entry k j' +
              ∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j')
            = ∑ v : Fin n, (1 + f * fs) * b v * Ds.entry v j' := by
          simp only [mul_add, add_mul, one_mul, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.sum_mul, mul_assoc, f]
          have hswap :
              ∑ k : Fin n, ∑ u : Fin n, ∑ v : Fin n,
                b k * (Ds.entry k u * (c u * (fs * (b v * Ds.entry v j'))))
              = ∑ v : Fin n, ∑ k : Fin n, ∑ u : Fin n,
                b k * (Ds.entry k u * (c u * (fs * (b v * Ds.entry v j')))) := by
            trans (∑ k : Fin n, ∑ v : Fin n, ∑ u : Fin n,
              b k * (Ds.entry k u * (c u * (fs * (b v * Ds.entry v j')))))
            · congr 1; ext k; exact Finset.sum_comm
            · exact Finset.sum_comm
          rw [hswap]
          simp only [← Finset.sum_add_distrib]
          congr 1; ext v
          rw [add_left_comm, add_comm (b v * Ds.entry v j'), add_assoc]
        rw [hstep, LeftHandedKA.one_add_mul_kstar]
      · -- (i'.succ, 0)
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        apply add_le
        · have h1i : (1 : K) ≤ Ds.entry i' i' := by simpa using hD1' i' i'
          calc c i' * fs = 1 * c i' * fs := by rw [one_mul]
            _ ≤ Ds.entry i' i' * c i' * fs := by gcongr
            _ ≤ ∑ u : Fin n, Ds.entry i' u * c u * fs :=
                LeftHandedKA.le_sum (f := fun u ↦ Ds.entry i' u * c u * fs) (Finset.mem_univ i')
        · calc ∑ k : Fin n, D.entry i' k * (∑ u : Fin n, Ds.entry k u * c u * fs)
              = ∑ u : Fin n, (∑ k : Fin n, D.entry i' k * Ds.entry k u) * (c u * fs) := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                exact Finset.sum_comm
            _ ≤ ∑ u : Fin n, Ds.entry i' u * (c u * fs) :=
                LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr; exact hDmul' i' u
            _ = ∑ u : Fin n, Ds.entry i' u * c u * fs := by simp only [mul_assoc]
      · -- (i'.succ, j'.succ)
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        rw [Finset.sum_congr rfl fun k _ ↦ mul_add (D.entry i' k) _ _, Finset.sum_add_distrib]
        have ht1 : c i' * (∑ u : Fin n, fs * b u * Ds.entry u j') ≤
            ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j' := by
          have h1i : (1 : K) ≤ Ds.entry i' i' := by simpa using hD1' i' i'
          calc c i' * (∑ v : Fin n, fs * b v * Ds.entry v j')
              = ∑ v : Fin n, 1 * c i' * fs * b v * Ds.entry v j' := by
                simp only [Finset.mul_sum, one_mul, mul_assoc]
            _ ≤ ∑ v : Fin n, Ds.entry i' i' * c i' * fs * b v * Ds.entry v j' :=
                LeftHandedKA.sum_le_sum fun v _ ↦ by gcongr
            _ ≤ ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j' :=
                LeftHandedKA.le_sum
                  (f := fun u ↦ ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j')
                  (Finset.mem_univ i')
        have ht2 : ∑ k : Fin n, D.entry i' k * Ds.entry k j' ≤ Ds.entry i' j' := hDmul' i' j'
        have ht3 : ∑ k : Fin n, D.entry i' k *
            (∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j') ≤
            ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j' := by
          calc ∑ k : Fin n, D.entry i' k *
              (∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j')
              = ∑ u : Fin n, ∑ v : Fin n,
                  (∑ k : Fin n, D.entry i' k * Ds.entry k u) *
                    (c u * fs * b v * Ds.entry v j') := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                congr 1; ext u
                exact Finset.sum_comm
            _ ≤ ∑ u : Fin n, ∑ v : Fin n,
                  Ds.entry i' u * (c u * fs * b v * Ds.entry v j') :=
                LeftHandedKA.sum_le_sum fun u _ ↦ LeftHandedKA.sum_le_sum fun v _ ↦ by
                  gcongr; exact hDmul' i' u
            _ = ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j' := by
                simp only [mul_assoc]
        exact add_le (ht1.trans (add_le_iff.mp le_rfl).2)
          (add_le (ht2.trans (add_le_iff.mp le_rfl).1) (ht3.trans (add_le_iff.mp le_rfl).2))
    have hind : ∀ z : Fin (n + 1) → K, (∀ i, ∑ k, M.entry i k * z k ≤ z i) →
        ∀ i, ∑ k, (matKStar M).entry i k * z k ≤ z i := by
      intro z hz
      have hz0 : a * z 0 + ∑ u : Fin n, b u * z u.succ ≤ z 0 := by
        simpa only [Fin.sum_univ_succ] using hz 0
      have hzs : ∀ i : Fin n, c i * z 0 + ∑ j : Fin n, D.entry i j * z j.succ ≤ z i.succ :=
        fun i ↦ by simpa only [Fin.sum_univ_succ] using hz i.succ
      have hDz : ∀ i : Fin n, ∑ j : Fin n, Ds.entry i j * z j.succ ≤ z i.succ :=
        hDind (fun j ↦ z j.succ) fun i ↦ (add_le_iff.mp (hzs i)).2
      have hDcz : ∀ i : Fin n, ∑ u : Fin n, Ds.entry i u * (c u * z 0) ≤ z i.succ := fun i ↦ by
        calc ∑ u : Fin n, Ds.entry i u * (c u * z 0)
            ≤ ∑ u : Fin n, Ds.entry i u * z u.succ :=
              LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr; exact (add_le_iff.mp (hzs u)).1
          _ ≤ z i.succ := hDz i
      have hfz : f * z 0 ≤ z 0 := by
        rw [add_mul]
        apply add_le (add_le_iff.mp hz0).1
        calc (∑ u : Fin n, ∑ v : Fin n, b u * Ds.entry u v * c v) * z 0
            = ∑ u : Fin n, b u * (∑ v : Fin n, Ds.entry u v * (c v * z 0)) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          _ ≤ ∑ u : Fin n, b u * z u.succ :=
              LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr; exact hDcz u
          _ ≤ z 0 := (add_le_iff.mp hz0).2
      have hfsz : fs * z 0 ≤ z 0 := LeftHandedKA.lh_kstar_mul_le_self f (z 0) hfz
      have hbDz : ∑ v : Fin n, b v * (∑ j : Fin n, Ds.entry v j * z j.succ) ≤ z 0 := by
        calc ∑ v : Fin n, b v * (∑ j : Fin n, Ds.entry v j * z j.succ)
            ≤ ∑ v : Fin n, b v * z v.succ :=
              LeftHandedKA.sum_le_sum fun v _ ↦ by gcongr; exact hDz v
          _ ≤ z 0 := (add_le_iff.mp hz0).2
      intro i
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · -- Row 0
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        apply add_le hfsz
        calc ∑ j : Fin n, (∑ u : Fin n, fs * b u * Ds.entry u j) * z j.succ
            = fs * (∑ u : Fin n, b u * (∑ j : Fin n, Ds.entry u j * z j.succ)) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ ≤ fs * z 0 := by gcongr
          _ ≤ z 0 := hfsz
      · -- Row i'.succ
        simp only [matKStar, Fin.cases_zero, Fin.cases_succ]
        have hsplit : ∑ j : Fin n, (Ds.entry i' j +
            ∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j) * z j.succ =
            (∑ j : Fin n, Ds.entry i' j * z j.succ) +
            ∑ j : Fin n, (∑ u : Fin n, ∑ v : Fin n,
              Ds.entry i' u * c u * fs * b v * Ds.entry v j) * z j.succ := by
          simp only [add_mul, Finset.sum_add_distrib]
        rw [hsplit]
        have ht1 : (∑ u : Fin n, Ds.entry i' u * c u * fs) * z 0 ≤ z i'.succ := by
          calc (∑ u : Fin n, Ds.entry i' u * c u * fs) * z 0
              = ∑ u : Fin n, Ds.entry i' u * (c u * (fs * z 0)) := by
                simp only [Finset.sum_mul, mul_assoc]
            _ ≤ ∑ u : Fin n, Ds.entry i' u * (c u * z 0) :=
                LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr
            _ ≤ z i'.succ := hDcz i'
        have ht3 : ∑ j : Fin n,
            (∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j) * z j.succ ≤
            z i'.succ := by
          calc ∑ j : Fin n,
              (∑ u : Fin n, ∑ v : Fin n, Ds.entry i' u * c u * fs * b v * Ds.entry v j) * z j.succ
              = ∑ u : Fin n, Ds.entry i' u * (c u * (fs *
                  (∑ v : Fin n, b v * (∑ j : Fin n, Ds.entry v j * z j.succ)))) := by
                simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                rw [Finset.sum_comm]
                congr 1; ext u
                exact Finset.sum_comm
            _ ≤ ∑ u : Fin n, Ds.entry i' u * (c u * (fs * z 0)) :=
                LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr
            _ ≤ ∑ u : Fin n, Ds.entry i' u * (c u * z 0) :=
                LeftHandedKA.sum_le_sum fun u _ ↦ by gcongr
            _ ≤ z i'.succ := hDcz i'
        exact add_le ht1 (add_le (hDz i') ht3)
    exact ⟨h1_le, hmul_le, hind⟩

instance {n : ℕ} : KStar (FinMat n K) where
  kstar := matKStar

instance {n : ℕ} : LeftHandedKA (FinMat n K) where
  lh_one_le_kstar M := by exact (matKStar_spec M).1
  lh_mul_kstar_le_kstar M := by exact (matKStar_spec M).2.1
  lh_kstar_mul_le_self M Z hMZ i j := by
    exact (matKStar_spec M).2.2 (fun k ↦ Z.entry k j) (fun k ↦ hMZ k j) i

/-- Column-sum scalar left induction: if every column sum of `A : FinMat n K` bounds `a : K`,
then every column sum of `A∗` bounds `a∗`. -/
theorem kstar_le_col_sum {n : ℕ} (A : FinMat n K) (a : K)
    (hcol : ∀ j : Fin n, a ≤ ∑ i : Fin n, A.entry i j) (j : Fin n) :
    a∗ ≤ ∑ i : Fin n, (A∗).entry i j := by
  apply LeftHandedKA.kstar_le
  · have h1 : (1 : K) ≤ (A∗).entry j j := by
      simpa using LeftHandedKA.lh_one_le_kstar A j j
    exact h1.trans (LeftHandedKA.le_sum (f := fun i ↦ (A∗).entry i j) (Finset.mem_univ j))
  · calc a * ∑ k : Fin n, (A∗).entry k j
        = ∑ k : Fin n, a * (A∗).entry k j := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin n, (∑ i : Fin n, A.entry i k) * (A∗).entry k j :=
          LeftHandedKA.sum_le_sum fun k _ ↦ by gcongr; exact hcol k
      _ = ∑ i : Fin n, (A * A∗).entry i j := by
          simp only [entry_mul, Finset.sum_mul]
          exact Finset.sum_comm
      _ ≤ ∑ i : Fin n, (A∗).entry i j :=
          LeftHandedKA.sum_le_sum fun i _ ↦ LeftHandedKA.lh_mul_kstar_le_kstar A i j

/-- Group-Cayley `P(A * A∗)` preservation under block Kleene star: if `g, inv : Fin n → M`
satisfy group identities with idempotent `e` and every entry `A_{i,j}` satisfies
`P (inv i * g j)`, then every entry of `A * A∗` also satisfies `P (inv i * g j)`. -/
theorem matPlus_group_pres {M : Type v} [Semigroup M] (P : M → K → Prop)
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    (hidem : ∀ e, e * e = e → ∀ x, P e x → P e (x * x∗))
    (e : M) (he : e * e = e) :
    ∀ {n : ℕ} (g inv : Fin n → M)
      (_hinv_g : ∀ i, inv i * g i = e)
      (_hg_inv : ∀ i, g i * inv i = e)
      (_he_g : ∀ i, e * g i = g i)
      (_hinv_e : ∀ i, inv i * e = inv i)
      (A : FinMat n K),
      (∀ i j, P (inv i * g j) (A.entry i j)) →
      ∀ i j, P (inv i * g j) ((A * A∗).entry i j)
  | 0, _, _, _, _, _, _, _, _ => fun i _ ↦ Fin.elim0 i
  | n + 1, g, inv, hinv_g, hg_inv, he_g, hinv_e, A, hA => by
    let a : K := A.entry 0 0
    let b : Fin n → K := fun j ↦ A.entry 0 j.succ
    let c : Fin n → K := fun i ↦ A.entry i.succ 0
    let D : FinMat n K := ⟨fun i j ↦ A.entry i.succ j.succ⟩
    let Ds : FinMat n K := D∗
    let f : K := a + ∑ u : Fin n, ∑ v : Fin n, b u * Ds.entry u v * c v
    let fs : K := f∗
    have hPsum : ∀ (s : Finset (Fin n)) (m : M) (h : Fin n → K),
        (∀ x ∈ s, P m (h x)) → P m (∑ x ∈ s, h x) := by
      intro s m h hh
      induction s using Finset.induction_on with
      | empty => simpa using h0 m
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        exact hadd m _ _ (hh x (Finset.mem_insert_self x s))
          (ih fun y hy ↦ hh y (Finset.mem_insert_of_mem hy))
    have hDplus : ∀ u v : Fin n, P (inv u.succ * g v.succ) ((D * Ds).entry u v) :=
      matPlus_group_pres P h0 hadd hmul hidem e he
        (fun i ↦ g i.succ) (fun i ↦ inv i.succ)
        (fun i ↦ hinv_g i.succ) (fun i ↦ hg_inv i.succ)
        (fun i ↦ he_g i.succ) (fun i ↦ hinv_e i.succ)
        D (fun i j ↦ hA i.succ j.succ)
    have hDs_eq : ∀ u v : Fin n, Ds.entry u v = (if u = v then 1 else 0) + (D * Ds).entry u v := by
      intro u v
      have h := congrFun (congrFun (congrArg FinMat.entry (LeftHandedKA.one_add_mul_kstar D)) u) v
      exact h.symm
    have htrip : ∀ (p q r : Fin (n + 1)), (inv p * g q) * (inv q * g r) = inv p * g r := by
      intro p q r
      calc (inv p * g q) * (inv q * g r) = inv p * ((g q * inv q) * g r) := by
            simp only [mul_assoc]
        _ = inv p * (e * g r) := by rw [hg_inv q]
        _ = inv p * g r := by rw [he_g r]
    have hPf : P e f := by
      apply hadd e
      · simpa only [hinv_g 0] using hA 0 0
      · apply hPsum Finset.univ e _ fun u _ ↦ hPsum Finset.univ e _ fun v _ ↦ ?_
        rw [hDs_eq u v, mul_add, add_mul]
        apply hadd e
        · by_cases huv : u = v
          · subst huv
            simp only [ite_true, mul_one]
            have hmul0 := hmul _ _ _ _ (hA 0 u.succ) (hA u.succ 0)
            rwa [htrip 0 u.succ 0, hinv_g 0] at hmul0
          · simp only [huv, ite_false, mul_zero, zero_mul]
            exact h0 e
        · have h1 := hmul _ _ _ _ (hA 0 u.succ) (hDplus u v)
          rw [htrip 0 u.succ v.succ] at h1
          have h2 := hmul _ _ _ _ h1 (hA v.succ 0)
          rwa [htrip 0 v.succ 0, hinv_g 0] at h2
    have hPfplus : P e (f * fs) := hidem e he f hPf
    have hfs_eq : fs = 1 + f * fs := (LeftHandedKA.one_add_mul_kstar f).symm
    have hP_fs_mul : ∀ {m : M} {x : K}, e * m = m → P m x → P m (fs * x) := by
      intro m x hem hx
      rw [hfs_eq, add_mul, one_mul]
      refine hadd m _ _ hx ?_
      have h1 := hmul e m (f * fs) x hPfplus hx
      rwa [hem] at h1
    have hP_mul_fs : ∀ {m : M} {x : K}, m * e = m → P m x → P m (x * fs) := by
      intro m x hme hx
      rw [hfs_eq, mul_add, mul_one]
      refine hadd m _ _ hx ?_
      have h1 := hmul m e x (f * fs) hx hPfplus
      rwa [hme] at h1
    have hP_Ds_mul : ∀ (i' : Fin n) (m : M) (w : Fin n → K),
        (∀ u, P (inv u.succ * m) (w u)) →
        (e * m = m) →
        P (inv i'.succ * m) (∑ u : Fin n, Ds.entry i' u * w u) := by
      intro i' m w hw hem
      apply hPsum Finset.univ _ _ fun u _ ↦ ?_
      rw [hDs_eq i' u, add_mul]
      apply hadd
      · by_cases hiu : i' = u
        · subst hiu; simp only [ite_true, one_mul]; exact hw i'
        · simp only [hiu, ite_false, zero_mul]; exact h0 _
      · have h1 := hmul _ _ _ _ (hDplus i' u) (hw u)
        have hkey : (inv i'.succ * g u.succ) * (inv u.succ * m) = inv i'.succ * m := by
          calc (inv i'.succ * g u.succ) * (inv u.succ * m)
              = inv i'.succ * ((g u.succ * inv u.succ) * m) := by simp only [mul_assoc]
            _ = inv i'.succ * (e * m) := by rw [hg_inv u.succ]
            _ = inv i'.succ * m := by rw [hem]
        rwa [hkey] at h1
    have hP_mul_Ds : ∀ (j' : Fin n) (m : M) (w : Fin n → K),
        (∀ v, P (m * g v.succ) (w v)) →
        (m * e = m) →
        P (m * g j'.succ) (∑ v : Fin n, w v * Ds.entry v j') := by
      intro j' m w hw hme
      apply hPsum Finset.univ _ _ fun v _ ↦ ?_
      rw [hDs_eq v j', mul_add]
      apply hadd
      · by_cases hvj : v = j'
        · rw [hvj]; simp only [ite_true, mul_one]; exact hw j'
        · simp only [hvj, ite_false, mul_zero]; exact h0 _
      · have h1 := hmul _ _ _ _ (hw v) (hDplus v j')
        have hkey : (m * g v.succ) * (inv v.succ * g j'.succ) = m * g j'.succ := by
          calc (m * g v.succ) * (inv v.succ * g j'.succ)
              = m * ((g v.succ * inv v.succ) * g j'.succ) := by simp only [mul_assoc]
            _ = m * (e * g j'.succ) := by rw [hg_inv v.succ]
            _ = m * g j'.succ := by rw [he_g j'.succ]
        rwa [hkey] at h1
    have hP_bDs : ∀ j' : Fin n,
        P (inv 0 * g j'.succ) (∑ v : Fin n, fs * b v * Ds.entry v j') := fun j' ↦ by
      apply hP_mul_Ds j' (inv 0) (fun v ↦ fs * b v) _ (hinv_e 0)
      intro v
      apply hP_fs_mul _ (hA 0 v.succ)
      calc e * (inv 0 * g v.succ) = (e * inv 0) * g v.succ := (mul_assoc _ _ _).symm
        _ = inv 0 * g v.succ := by
          have he_inv0 : e * inv 0 = inv 0 := by
            calc e * inv 0 = (inv 0 * g 0) * inv 0 := by rw [hinv_g 0]
              _ = inv 0 * (g 0 * inv 0) := mul_assoc _ _ _
              _ = inv 0 * e := by rw [hg_inv 0]
              _ = inv 0 := hinv_e 0
          rw [he_inv0]
    have hP_Dsc : ∀ i' : Fin n,
        P (inv i'.succ * g 0) (∑ u : Fin n, Ds.entry i' u * c u * fs) := fun i' ↦ by
      have heq : ∑ u : Fin n, Ds.entry i' u * c u * fs
          = ∑ u : Fin n, Ds.entry i' u * (c u * fs) := by simp only [mul_assoc]
      rw [heq]
      apply hP_Ds_mul i' (g 0) (fun u ↦ c u * fs) _ (he_g 0)
      intro u
      apply hP_mul_fs _ (hA u.succ 0)
      calc (inv u.succ * g 0) * e = inv u.succ * (g 0 * e) := mul_assoc _ _ _
        _ = inv u.succ * g 0 := by
          have hg0_e : g 0 * e = g 0 := by
            calc g 0 * e = g 0 * (inv 0 * g 0) := by rw [hinv_g 0]
              _ = (g 0 * inv 0) * g 0 := (mul_assoc _ _ _).symm
              _ = e * g 0 := by rw [hg_inv 0]
              _ = g 0 := he_g 0
          rw [hg0_e]
    have hdouble_fact : ∀ (k j' : Fin n),
        ∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j' =
          (∑ u : Fin n, Ds.entry k u * c u * fs) * (∑ v : Fin n, fs * b v * Ds.entry v j') := by
      intro k j'
      rw [Finset.sum_mul]
      congr 1; ext u
      rw [Finset.mul_sum]
      congr 1; ext v
      calc Ds.entry k u * c u * fs * b v * Ds.entry v j'
          = Ds.entry k u * c u * (fs * fs) * b v * Ds.entry v j' := by
            rw [LeftHandedKA.kstar_mul_kstar]
        _ = Ds.entry k u * c u * fs * (fs * b v * Ds.entry v j') := by simp only [mul_assoc]
    intro i j
    rw [entry_mul, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · -- (0, 0)
      change P (inv 0 * g 0) (a * fs + ∑ k : Fin n, b k * (∑ u : Fin n, Ds.entry k u * c u * fs))
      have hstep : a * fs + ∑ k : Fin n, b k * (∑ u : Fin n, Ds.entry k u * c u * fs) = f * fs := by
        simp only [f, add_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [hstep, hinv_g 0]
      exact hPfplus
    · -- (0, j'.succ)
      change P (inv 0 * g j'.succ) (a * (∑ u : Fin n, fs * b u * Ds.entry u j') +
        ∑ k : Fin n, b k * (Ds.entry k j' +
          ∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j'))
      apply hadd
      · have h1 := hmul _ _ _ _ (hA 0 0) (hP_bDs j')
        rwa [htrip 0 0 j'.succ] at h1
      · rw [Finset.sum_congr rfl fun k _ ↦ mul_add (b k) _ _, Finset.sum_add_distrib]
        apply hadd
        · exact hP_mul_Ds j' (inv 0) b (fun v ↦ hA 0 v.succ) (hinv_e 0)
        · apply hPsum Finset.univ _ _ fun k _ ↦ ?_
          rw [hdouble_fact k j']
          have h2 := hmul _ _ _ _ (hP_Dsc k) (hP_bDs j')
          rw [htrip k.succ 0 j'.succ] at h2
          have h3 := hmul _ _ _ _ (hA 0 k.succ) h2
          rwa [htrip 0 k.succ j'.succ] at h3
    · -- (i'.succ, 0)
      change P (inv i'.succ * g 0)
        (c i' * fs + ∑ k : Fin n, D.entry i' k * (∑ u : Fin n, Ds.entry k u * c u * fs))
      apply hadd
      · apply hP_mul_fs _ (hA i'.succ 0)
        calc (inv i'.succ * g 0) * e = inv i'.succ * (g 0 * e) := mul_assoc _ _ _
          _ = inv i'.succ * g 0 := by
            have hg0_e : g 0 * e = g 0 := by
              calc g 0 * e = g 0 * (inv 0 * g 0) := by rw [hinv_g 0]
                _ = (g 0 * inv 0) * g 0 := (mul_assoc _ _ _).symm
                _ = e * g 0 := by rw [hg_inv 0]
                _ = g 0 := he_g 0
            rw [hg0_e]
      · apply hPsum Finset.univ _ _ fun k _ ↦ ?_
        have h1 := hmul _ _ _ _ (hA i'.succ k.succ) (hP_Dsc k)
        rwa [htrip i'.succ k.succ 0] at h1
    · -- (i'.succ, j'.succ)
      change P (inv i'.succ * g j'.succ) (c i' * (∑ u : Fin n, fs * b u * Ds.entry u j') +
        ∑ k : Fin n, D.entry i' k * (Ds.entry k j' +
          ∑ u : Fin n, ∑ v : Fin n, Ds.entry k u * c u * fs * b v * Ds.entry v j'))
      apply hadd
      · have h1 := hmul _ _ _ _ (hA i'.succ 0) (hP_bDs j')
        rwa [htrip i'.succ 0 j'.succ] at h1
      · rw [Finset.sum_congr rfl fun k _ ↦ mul_add (D.entry i' k) _ _, Finset.sum_add_distrib]
        refine hadd _ _ _ (hDplus i' j') ?_
        apply hPsum Finset.univ _ _ fun k _ ↦ ?_
        rw [hdouble_fact k j']
        have h2 := hmul _ _ _ _ (hP_Dsc k) (hP_bDs j')
        rw [htrip k.succ 0 j'.succ] at h2
        have h3 := hmul _ _ _ _ (hA i'.succ k.succ) h2
        rwa [htrip i'.succ k.succ j'.succ] at h3

end MatKStar

end FinMat

/-! ### Finite Semigroup Star-Splitting Theorem in Left-Handed KA -/

section SemigroupStarSplitting

variable {K : Type u} [LeftHandedKA K] {M : Type v} [Semigroup M]

/-- Helper: regroup a sum of products of `P`-bounded elements over a subsemigroup `T`. -/
private theorem mul_sum_regroup {P : M → K → Prop}
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    {S₁ S₂ T : Finset M} (hclosed : ∀ x ∈ S₁, ∀ y ∈ S₂, x * y ∈ T)
    {a b : M → K} (ha : ∀ x ∈ S₁, P x (a x)) (hb : ∀ y ∈ S₂, P y (b y)) :
    ∃ c : M → K, (∀ m ∈ T, P m (c m)) ∧
      (∑ x ∈ S₁, a x) * (∑ y ∈ S₂, b y) ≤ ∑ m ∈ T, c m := by
  classical
  refine ⟨fun m ↦ ∑ x ∈ S₁, ∑ y ∈ S₂, if x * y = m then a x * b y else 0, ?_, ?_⟩
  · intro m _
    dsimp only
    have hPsum : ∀ (s : Finset M) (f : M → K),
        (∀ i ∈ s, P m (f i)) → P m (∑ i ∈ s, f i) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using h0 m
      | insert z s hz ih =>
        rw [Finset.sum_insert hz]
        exact hadd m _ _ (hf z (Finset.mem_insert_self z s))
          (ih fun w hw ↦ hf w (Finset.mem_insert_of_mem hw))
    refine hPsum S₁ _ fun x hx ↦ hPsum S₂ _ fun y hy ↦ ?_
    by_cases hxy : x * y = m
    · simp only [hxy, ite_true]
      rw [← hxy]
      exact hmul x y _ _ (ha x hx) (hb y hy)
    · simp only [hxy, ite_false]
      exact h0 m
  · rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply LeftHandedKA.sum_le fun x hx ↦ LeftHandedKA.sum_le fun y hy ↦ ?_
    have hmem : x * y ∈ T := hclosed x hx y hy
    calc a x * b y
        = (if x * y = x * y then a x * b y else 0) := by simp
      _ ≤ ∑ y' ∈ S₂, if x * y' = x * y then a x * b y' else 0 :=
          LeftHandedKA.le_sum (f := fun y' ↦ if x * y' = x * y then a x * b y' else 0) hy
      _ ≤ ∑ x' ∈ S₁, ∑ y' ∈ S₂, if x' * y' = x * y then a x' * b y' else 0 :=
          LeftHandedKA.le_sum
            (f := fun x' ↦ ∑ y' ∈ S₂, if x' * y' = x * y then a x' * b y' else 0) hx
      _ ≤ ∑ m ∈ T, ∑ x' ∈ S₁, ∑ y' ∈ S₂, if x' * y' = m then a x' * b y' else 0 :=
          LeftHandedKA.le_sum
            (f := fun m ↦ ∑ x' ∈ S₁, ∑ y' ∈ S₂, if x' * y' = m then a x' * b y' else 0) hmem

/-- Helper: multiply two `1 + ∑` expressions over a subsemigroup `T`. -/
private theorem one_add_mul_one_add {P : M → K → Prop}
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    {T₁ T₂ T : Finset M} (h1T : T₁ ⊆ T) (h2T : T₂ ⊆ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    {b₁ b₂ : M → K} (hb₁ : ∀ m ∈ T₁, P m (b₁ m)) (hb₂ : ∀ m ∈ T₂, P m (b₂ m)) :
    ∃ c : M → K, (∀ m ∈ T, P m (c m)) ∧
      (1 + ∑ m ∈ T₁, b₁ m) * (1 + ∑ m ∈ T₂, b₂ m) ≤ 1 + ∑ m ∈ T, c m := by
  classical
  obtain ⟨d, hdP, hdle⟩ := mul_sum_regroup h0 hadd hmul
    (fun x hx y hy ↦ hT x (h1T hx) y (h2T hy)) hb₁ hb₂
  let c : M → K := fun m ↦ (if m ∈ T₁ then b₁ m else 0) + (if m ∈ T₂ then b₂ m else 0) + d m
  refine ⟨c, ?_, ?_⟩
  · intro m hm
    apply hadd m
    · apply hadd m
      · by_cases h1 : m ∈ T₁
        · simp only [h1, ite_true]; exact hb₁ m h1
        · simp only [h1, ite_false]; exact h0 m
      · by_cases h2 : m ∈ T₂
        · simp only [h2, ite_true]; exact hb₂ m h2
        · simp only [h2, ite_false]; exact h0 m
    · exact hdP m hm
  · rw [add_mul, one_mul, mul_add, mul_one]
    have hS1 : ∑ m ∈ T₁, b₁ m ≤ ∑ m ∈ T, c m :=
      LeftHandedKA.sum_le fun m hm ↦ by
        have hc : b₁ m ≤ c m := by
          simp only [c, hm, ite_true]
          exact (add_le_iff.mp le_rfl).1.trans (add_le_iff.mp le_rfl).1
        exact hc.trans (LeftHandedKA.le_sum (f := c) (h1T hm))
    have hS2 : ∑ m ∈ T₂, b₂ m ≤ ∑ m ∈ T, c m :=
      LeftHandedKA.sum_le fun m hm ↦ by
        have hc : b₂ m ≤ c m := by
          simp only [c, hm, ite_true]
          exact (add_le_iff.mp le_rfl).2.trans (add_le_iff.mp le_rfl).1
        exact hc.trans (LeftHandedKA.le_sum (f := c) (h2T hm))
    have hSd : ∑ m ∈ T, d m ≤ ∑ m ∈ T, c m :=
      LeftHandedKA.sum_le_sum fun m _ ↦ (add_le_iff.mp le_rfl).2
    have h1 : (1 : K) ≤ 1 + ∑ m ∈ T, c m := (add_le_iff.mp le_rfl).1
    have h2 : ∑ m ∈ T, c m ≤ 1 + ∑ m ∈ T, c m := (add_le_iff.mp le_rfl).2
    exact add_le (add_le h1 (hS2.trans h2)) (add_le (hS1.trans h2) ((hdle.trans hSd).trans h2))

/-- Helper: right-ideal splitting step using `(A_R + A_S)∗ ≤ A_S∗ * (A_R * A_S∗)∗`. -/
private theorem split_by_right_ideal {P : M → K → Prop}
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    {T T₁ T₂ : Finset M} (h1T : T₁ ⊆ T) (h2T : T₂ ⊆ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    (hcov : ∀ m ∈ T, m ∈ T₁ ∨ m ∈ T₂)
    (hrideal : ∀ x ∈ T₁, ∀ y ∈ T₂, x * y ∈ T₁)
    {a : M → K} (ha : ∀ m ∈ T, P m (a m))
    (ih2 : ∃ c₂ : M → K, (∀ m ∈ T₂, P m (c₂ m)) ∧
      (∑ m ∈ T₂, a m)∗ ≤ 1 + ∑ m ∈ T₂, c₂ m)
    (ih1 : ∀ d : M → K, (∀ m ∈ T₁, P m (d m)) →
      ∃ c₁ : M → K, (∀ m ∈ T₁, P m (c₁ m)) ∧ (∑ m ∈ T₁, d m)∗ ≤ 1 + ∑ m ∈ T₁, c₁ m) :
    ∃ b : M → K, (∀ m ∈ T, P m (b m)) ∧ (∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m := by
  classical
  obtain ⟨c₂, hc₂P, hc₂le⟩ := ih2
  have hsum_le : ∑ m ∈ T, a m ≤ (∑ m ∈ T₁, a m) + (∑ m ∈ T₂, a m) :=
    LeftHandedKA.sum_le fun m hm ↦ match hcov m hm with
      | Or.inl h1 => (LeftHandedKA.le_sum (f := a) h1).trans (add_le_iff.mp le_rfl).1
      | Or.inr h2 => (LeftHandedKA.le_sum (f := a) h2).trans (add_le_iff.mp le_rfl).2
  obtain ⟨d0, hd0P, hd0le⟩ := mul_sum_regroup h0 hadd hmul hrideal
    (fun m hm ↦ ha m (h1T hm)) hc₂P
  let d : M → K := fun m ↦ a m + d0 m
  have hdP : ∀ m ∈ T₁, P m (d m) := fun m hm ↦ hadd m _ _ (ha m (h1T hm)) (hd0P m hm)
  have hprod : (∑ m ∈ T₁, a m) * (∑ m ∈ T₂, a m)∗ ≤ ∑ m ∈ T₁, d m := by
    calc (∑ m ∈ T₁, a m) * (∑ m ∈ T₂, a m)∗
        ≤ (∑ m ∈ T₁, a m) * (1 + ∑ m ∈ T₂, c₂ m) := by gcongr
      _ = (∑ m ∈ T₁, a m) + (∑ m ∈ T₁, a m) * (∑ m ∈ T₂, c₂ m) := by rw [mul_add, mul_one]
      _ ≤ (∑ m ∈ T₁, a m) + (∑ m ∈ T₁, d0 m) := add_le (add_le_iff.mp le_rfl).1
            (hd0le.trans (add_le_iff.mp le_rfl).2)
      _ = ∑ m ∈ T₁, d m := (Finset.sum_add_distrib).symm
  obtain ⟨c₁, hc₁P, hc₁le⟩ := ih1 d hdP
  obtain ⟨b, hbP, hble⟩ := one_add_mul_one_add h0 hadd hmul h2T h1T hT hc₂P hc₁P
  refine ⟨b, hbP, ?_⟩
  calc (∑ m ∈ T, a m)∗
      ≤ ((∑ m ∈ T₁, a m) + (∑ m ∈ T₂, a m))∗ := LeftHandedKA.kstar_mono hsum_le
    _ ≤ (∑ m ∈ T₂, a m)∗ * ((∑ m ∈ T₁, a m) * (∑ m ∈ T₂, a m)∗)∗ :=
        LeftHandedKA.denest_right _ _
    _ ≤ (1 + ∑ m ∈ T₂, c₂ m) * (∑ m ∈ T₁, d m)∗ :=
        mul_le_mul' hc₂le (LeftHandedKA.kstar_mono hprod)
    _ ≤ (1 + ∑ m ∈ T₂, c₂ m) * (1 + ∑ m ∈ T₁, c₁ m) := by gcongr
    _ ≤ 1 + ∑ m ∈ T, b m := hble

/-- Helper: left-ideal splitting step using `(A_L + A_S)∗ ≤ (A_S∗ * A_L)∗ * A_S∗`. -/
private theorem split_by_left_ideal {P : M → K → Prop}
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    {T T₁ T₂ : Finset M} (h1T : T₁ ⊆ T) (h2T : T₂ ⊆ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    (hcov : ∀ m ∈ T, m ∈ T₁ ∨ m ∈ T₂)
    (hlideal : ∀ x ∈ T₂, ∀ y ∈ T₁, x * y ∈ T₁)
    {a : M → K} (ha : ∀ m ∈ T, P m (a m))
    (ih2 : ∃ c₂ : M → K, (∀ m ∈ T₂, P m (c₂ m)) ∧
      (∑ m ∈ T₂, a m)∗ ≤ 1 + ∑ m ∈ T₂, c₂ m)
    (ih1 : ∀ d : M → K, (∀ m ∈ T₁, P m (d m)) →
      ∃ c₁ : M → K, (∀ m ∈ T₁, P m (c₁ m)) ∧ (∑ m ∈ T₁, d m)∗ ≤ 1 + ∑ m ∈ T₁, c₁ m) :
    ∃ b : M → K, (∀ m ∈ T, P m (b m)) ∧ (∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m := by
  classical
  obtain ⟨c₂, hc₂P, hc₂le⟩ := ih2
  have hsum_le : ∑ m ∈ T, a m ≤ (∑ m ∈ T₁, a m) + (∑ m ∈ T₂, a m) :=
    LeftHandedKA.sum_le fun m hm ↦ match hcov m hm with
      | Or.inl h1 => (LeftHandedKA.le_sum (f := a) h1).trans (add_le_iff.mp le_rfl).1
      | Or.inr h2 => (LeftHandedKA.le_sum (f := a) h2).trans (add_le_iff.mp le_rfl).2
  obtain ⟨d0, hd0P, hd0le⟩ := mul_sum_regroup h0 hadd hmul hlideal hc₂P
    (fun m hm ↦ ha m (h1T hm))
  let d : M → K := fun m ↦ a m + d0 m
  have hdP : ∀ m ∈ T₁, P m (d m) := fun m hm ↦ hadd m _ _ (ha m (h1T hm)) (hd0P m hm)
  have hprod : (∑ m ∈ T₂, a m)∗ * (∑ m ∈ T₁, a m) ≤ ∑ m ∈ T₁, d m := by
    calc (∑ m ∈ T₂, a m)∗ * (∑ m ∈ T₁, a m)
        ≤ (1 + ∑ m ∈ T₂, c₂ m) * (∑ m ∈ T₁, a m) := by gcongr
      _ = (∑ m ∈ T₁, a m) + (∑ m ∈ T₂, c₂ m) * (∑ m ∈ T₁, a m) := by rw [add_mul, one_mul]
      _ ≤ (∑ m ∈ T₁, a m) + (∑ m ∈ T₁, d0 m) := add_le (add_le_iff.mp le_rfl).1
            (hd0le.trans (add_le_iff.mp le_rfl).2)
      _ = ∑ m ∈ T₁, d m := (Finset.sum_add_distrib).symm
  obtain ⟨c₁, hc₁P, hc₁le⟩ := ih1 d hdP
  obtain ⟨b, hbP, hble⟩ := one_add_mul_one_add h0 hadd hmul h1T h2T hT hc₁P hc₂P
  refine ⟨b, hbP, ?_⟩
  calc (∑ m ∈ T, a m)∗
      ≤ ((∑ m ∈ T₁, a m) + (∑ m ∈ T₂, a m))∗ := LeftHandedKA.kstar_mono hsum_le
    _ ≤ ((∑ m ∈ T₂, a m)∗ * (∑ m ∈ T₁, a m))∗ * (∑ m ∈ T₂, a m)∗ :=
        LeftHandedKA.denest_left _ _
    _ ≤ (∑ m ∈ T₁, d m)∗ * (1 + ∑ m ∈ T₂, c₂ m) :=
        mul_le_mul' (LeftHandedKA.kstar_mono hprod) hc₂le
    _ ≤ (1 + ∑ m ∈ T₁, c₁ m) * (1 + ∑ m ∈ T₂, c₂ m) := by gcongr
    _ ≤ 1 + ∑ m ∈ T, b m := hble

/-- **Finite Semigroup Star-Splitting Theorem**: in any left-handed Kleene algebra `K`, given a
finite subsemigroup `T` of a semigroup `M`, a predicate `P : M → K → Prop` compatible with `0`,
`+`, `*`, and idempotent `+`-closure (`e * e = e → P e x → P e (x * x∗)`), and elements
`a : M → K` with `∀ m ∈ T, P m (a m)`, there exist elements `b : M → K` with `∀ m ∈ T, P m (b m)`
and `(∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m`. -/
theorem semigroup_star_splitting (P : M → K → Prop)
    (h0 : ∀ m, P m 0)
    (hadd : ∀ m x y, P m x → P m y → P m (x + y))
    (hmul : ∀ m₁ m₂ x y, P m₁ x → P m₂ y → P (m₁ * m₂) (x * y))
    (hidem : ∀ e, e * e = e → ∀ x, P e x → P e (x * x∗))
    (T : Finset M) (hT : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    (a : M → K) (ha : ∀ m ∈ T, P m (a m)) :
    ∃ b : M → K, (∀ m ∈ T, P m (b m)) ∧
      (∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m := by
  classical
  -- Strong induction on T.card
  suffices hmain : ∀ N : ℕ, ∀ (T : Finset M), T.card = N →
      (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) →
      ∀ (a : M → K), (∀ m ∈ T, P m (a m)) →
      ∃ b : M → K, (∀ m ∈ T, P m (b m)) ∧ (∑ m ∈ T, a m)∗ ≤ 1 + ∑ m ∈ T, b m from
    hmain T.card T rfl hT a ha
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T hcard hT a ha
    by_cases hTne : T.Nonempty
    · -- Define U = {x ∈ T | x * T = T} and V = {x ∈ T | T * x = T}
      let U : Finset M := T.filter fun x ↦ ∀ y ∈ T, ∃ z ∈ T, x * z = y
      let V : Finset M := T.filter fun x ↦ ∀ y ∈ T, ∃ z ∈ T, z * x = y
      have hUT : U ⊆ T := Finset.filter_subset _ T
      have hVT : V ⊆ T := Finset.filter_subset _ T
      have hUclosed : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U := by
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy ⊢
        refine ⟨hT x hx.1 y hy.1, fun t ht ↦ ?_⟩
        obtain ⟨z, hzT, hxz⟩ := hx.2 t ht
        obtain ⟨w, hwT, hyw⟩ := hy.2 z hzT
        exact ⟨w, hwT, by rw [mul_assoc, hyw, hxz]⟩
      have hVclosed : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy ⊢
        refine ⟨hT x hx.1 y hy.1, fun t ht ↦ ?_⟩
        obtain ⟨z, hzT, hzy⟩ := hy.2 t ht
        obtain ⟨w, hwT, hwx⟩ := hx.2 z hzT
        exact ⟨w, hwT, by rw [← mul_assoc, hwx, hzy]⟩
      -- Check if U is a proper nonempty subset of T
      by_cases hUprop : U.Nonempty ∧ U ≠ T
      · let I : Finset M := T \ U
        have hIT : I ⊆ T := Finset.sdiff_subset
        have hUcard : U.card < N := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUT, hUprop.2⟩)
        have hIcard : I.card < N := by
          rw [← hcard]
          obtain ⟨u0, hu0⟩ := hUprop.1
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hIT, fun heq ↦ ?_⟩
          have : u0 ∈ I := heq ▸ hUT hu0
          exact (Finset.mem_sdiff.mp this).2 hu0
        have hIrideal : ∀ x ∈ I, ∀ y ∈ T, x * y ∈ I := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hT x hx.1 y hy, fun hxyU ↦ hx.2 ?_⟩
          rw [Finset.mem_filter] at hxyU ⊢
          refine ⟨hx.1, fun t ht ↦ ?_⟩
          obtain ⟨z, hzT, hxyz⟩ := hxyU.2 t ht
          exact ⟨y * z, hT y hy z hzT, by rw [← mul_assoc]; exact hxyz⟩
        have hIclosed : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy ↦ hIrideal x hx y (hIT hy)
        exact split_by_right_ideal h0 hadd hmul hIT hUT hT
          (fun m hm ↦ if h : m ∈ U then Or.inr h else Or.inl (Finset.mem_sdiff.mpr ⟨hm, h⟩))
          (fun x hx y hy ↦ hIrideal x hx y (hUT hy)) ha
          (ih U.card hUcard U rfl hUclosed a (fun m hm ↦ ha m (hUT hm)))
          (fun d hd ↦ ih I.card hIcard I rfl hIclosed d hd)
      -- Check if V is a proper nonempty subset of T
      by_cases hVprop : V.Nonempty ∧ V ≠ T
      · let J : Finset M := T \ V
        have hJT : J ⊆ T := Finset.sdiff_subset
        have hVcard : V.card < N := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVT, hVprop.2⟩)
        have hJcard : J.card < N := by
          rw [← hcard]
          obtain ⟨v0, hv0⟩ := hVprop.1
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hJT, fun heq ↦ ?_⟩
          have : v0 ∈ J := heq ▸ hVT hv0
          exact (Finset.mem_sdiff.mp this).2 hv0
        have hJlideal : ∀ x ∈ T, ∀ y ∈ J, x * y ∈ J := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hT x hx y hy.1, fun hxyV ↦ hy.2 ?_⟩
          rw [Finset.mem_filter] at hxyV ⊢
          refine ⟨hy.1, fun t ht ↦ ?_⟩
          obtain ⟨z, hzT, hzxy⟩ := hxyV.2 t ht
          exact ⟨z * x, hT z hzT x hx, by rw [mul_assoc]; exact hzxy⟩
        have hJclosed : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J := fun x hx y hy ↦ hJlideal x (hJT hx) y hy
        exact split_by_left_ideal h0 hadd hmul hJT hVT hT
          (fun m hm ↦ if h : m ∈ V then Or.inr h else Or.inl (Finset.mem_sdiff.mpr ⟨hm, h⟩))
          (fun x hx y hy ↦ hJlideal x (hVT hx) y hy) ha
          (ih V.card hVcard V rfl hVclosed a (fun m hm ↦ ha m (hVT hm)))
          (fun d hd ↦ ih J.card hJcard J rfl hJclosed d hd)
      -- Remaining 4 extreme cases: U ∈ {∅, T} and V ∈ {∅, T}
      have hUcases : U = T ∨ U = ∅ := by
        by_cases hU : U.Nonempty
        · exact Or.inl (by_contra fun hne ↦ hUprop ⟨hU, hne⟩)
        · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hU)
      have hVcases : V = T ∨ V = ∅ := by
        by_cases hV : V.Nonempty
        · exact Or.inl (by_contra fun hne ↦ hVprop ⟨hV, hne⟩)
        · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hV)
      rcases hUcases with hUT_eq | hU_emp <;> rcases hVcases with hVT_eq | hV_emp
      · -- Case 1: U = T ∧ V = T ⇒ T is a finite group!
        have hright : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, x * z = y := fun x hx ↦
          (Finset.mem_filter.mp (hUT_eq.symm ▸ hx)).2
        have hleft : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, z * x = y := fun x hx ↦
          (Finset.mem_filter.mp (hVT_eq.symm ▸ hx)).2
        obtain ⟨x0, hx0⟩ := hTne
        obtain ⟨e, heT, hex0⟩ := hleft x0 hx0 x0 hx0
        have he_mul : ∀ y ∈ T, e * y = y := fun y hy ↦ by
          obtain ⟨z, _, hxz⟩ := hright x0 hx0 y hy
          rw [← hxz, ← mul_assoc, hex0]
        obtain ⟨e', he'T, hx0e'⟩ := hright x0 hx0 x0 hx0
        have hmul_e' : ∀ y ∈ T, y * e' = y := fun y hy ↦ by
          obtain ⟨z, _, hzx⟩ := hleft x0 hx0 y hy
          rw [← hzx, mul_assoc, hx0e']
        have hee' : e = e' := by rw [← hmul_e' e heT, he_mul e' he'T]
        have hmul_e : ∀ y ∈ T, y * e = y := fun y hy ↦ hee' ▸ hmul_e' y hy
        have hee : e * e = e := he_mul e heT
        have hinv_ex : ∀ x ∈ T, ∃ y ∈ T, x * y = e ∧ y * x = e := fun x hx ↦ by
          obtain ⟨y, hyT, hxy⟩ := hright x hx e heT
          obtain ⟨z, hzT, hzx⟩ := hleft x hx e heT
          have hzy : z = y := by
            calc z = z * e := (hmul_e z hzT).symm
              _ = z * (x * y) := by rw [hxy]
              _ = (z * x) * y := (mul_assoc _ _ _).symm
              _ = e * y := by rw [hzx]
              _ = y := he_mul y hyT
          exact ⟨y, hyT, hxy, hzy ▸ hzx⟩
        let eqv : Fin T.card ≃ { x // x ∈ T } :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
        let g : Fin T.card → M := fun i ↦ (eqv i).1
        have hgT : ∀ i, g i ∈ T := fun i ↦ (eqv i).2
        let inv : Fin T.card → M := fun i ↦ (hinv_ex (g i) (hgT i)).choose
        have hinvT : ∀ i, inv i ∈ T := fun i ↦ (hinv_ex (g i) (hgT i)).choose_spec.1
        have hg_inv : ∀ i, g i * inv i = e := fun i ↦ (hinv_ex (g i) (hgT i)).choose_spec.2.1
        have hinv_g : ∀ i, inv i * g i = e := fun i ↦ (hinv_ex (g i) (hgT i)).choose_spec.2.2
        let A : FinMat T.card K := ⟨fun i j ↦ a (inv i * g j)⟩
        have hA_col : ∀ j : Fin T.card, ∑ m ∈ T, a m ≤ ∑ i : Fin T.card, A.entry i j := by
          intro j
          apply LeftHandedKA.sum_le fun m hm ↦ ?_
          obtain ⟨y, hyT, hmy⟩ := hleft (g j) (hgT j) m hm
          -- We need i such that inv i * g j = m, i.e., inv i = y, i.e., g i = y⁻¹
          obtain ⟨yinv, hyinvT, hy_yinv, hyinv_y⟩ := hinv_ex y hyT
          let i : Fin T.card := eqv.symm ⟨yinv, hyinvT⟩
          have hgi : g i = yinv := by simp [g, i]
          have hinvi : inv i = y := by
            calc inv i = inv i * e := (hmul_e (inv i) (hinvT i)).symm
              _ = inv i * (g i * y) := by rw [hgi, hyinv_y]
              _ = (inv i * g i) * y := (mul_assoc _ _ _).symm
              _ = e * y := by rw [hinv_g i]
              _ = y := he_mul y hyT
          have hent : A.entry i j = a m := by simp only [A, hinvi, hmy]
          rw [← hent]
          exact LeftHandedKA.le_sum (f := fun k ↦ A.entry k j) (Finset.mem_univ i)
        let j0 : Fin T.card := eqv.symm ⟨e, heT⟩
        have hgj0 : g j0 = e := by simp [g, j0]
        have hAplus : ∀ i j, P (inv i * g j) ((A * A∗).entry i j) :=
          FinMat.matPlus_group_pres P h0 hadd hmul hidem e hee g inv
            hinv_g hg_inv (fun i ↦ he_mul (g i) (hgT i)) (fun i ↦ hmul_e (inv i) (hinvT i))
            A (fun i j ↦ ha _ (hT _ (hinvT i) _ (hgT j)))
        let b : M → K := fun m ↦ ∑ i : Fin T.card, if inv i = m then (A * A∗).entry i j0 else 0
        refine ⟨b, ?_, ?_⟩
        · intro m _
          have hPsum : ∀ (s : Finset (Fin T.card)) (f : Fin T.card → K),
              (∀ i ∈ s, P m (f i)) → P m (∑ i ∈ s, f i) := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => simpa using h0 m
            | insert z s hz ih =>
              rw [Finset.sum_insert hz]
              exact hadd m _ _ (hf z (Finset.mem_insert_self z s))
                (ih fun w hw ↦ hf w (Finset.mem_insert_of_mem hw))
          apply hPsum Finset.univ _ fun i _ ↦ ?_
          by_cases him : inv i = m
          · simp only [him, ite_true]
            rw [← him]
            have h1 := hAplus i j0
            rwa [hgj0, hmul_e (inv i) (hinvT i)] at h1
          · simp only [him, ite_false]
            exact h0 m
        · have hle1 : (∑ m ∈ T, a m)∗ ≤ ∑ i : Fin T.card, (A∗).entry i j0 :=
            FinMat.kstar_le_col_sum A (∑ m ∈ T, a m) hA_col j0
          have hAeq : ∀ i, (A∗).entry i j0 = (if i = j0 then 1 else 0) + (A * A∗).entry i j0 := by
            intro i
            have h := congrFun
              (congrFun (congrArg FinMat.entry (LeftHandedKA.one_add_mul_kstar A)) i) j0
            exact h.symm
          refine hle1.trans (LeftHandedKA.sum_le fun i _ ↦ ?_)
          rw [hAeq i]
          apply add_le
          · by_cases hij : i = j0
            · simp only [hij, ite_true]; exact (add_le_iff.mp le_rfl).1
            · simp only [hij, ite_false]; exact zero_le
          · have h1 : (A * A∗).entry i j0 ≤ b (inv i) := by
              have hstep : (A * A∗).entry i j0 =
                  (if inv i = inv i then (A * A∗).entry i j0 else 0) := by simp
              rw [hstep]
              exact LeftHandedKA.le_sum
                (f := fun k ↦ if inv k = inv i then (A * A∗).entry k j0 else 0)
                (Finset.mem_univ i)
            exact (h1.trans (LeftHandedKA.le_sum (f := b) (hinvT i))).trans
              (add_le_iff.mp le_rfl).2
      · -- Case 2: U = T ∧ V = ∅ ⇒ pick x0 ∈ T; T₁ = T * x0 and T₂ = T \ T₁ are proper left ideals!
        obtain ⟨x0, hx0⟩ := hTne
        have hright : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, x * z = y := fun x hx ↦
          (Finset.mem_filter.mp (hUT_eq.symm ▸ hx)).2
        let T₁ : Finset M := T.image (· * x0)
        let T₂ : Finset M := T \ T₁
        have h1T : T₁ ⊆ T := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          exact hT z hz x0 hx0
        have h2T : T₂ ⊆ T := Finset.sdiff_subset
        have h1card : T₁.card < N := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨h1T, fun heq ↦ ?_⟩
          have hx0V : x0 ∈ V := by
            rw [Finset.mem_filter]
            refine ⟨hx0, fun y hy ↦ ?_⟩
            have hy1 : y ∈ T₁ := heq.symm ▸ hy
            exact Finset.mem_image.mp hy1
          rw [hV_emp] at hx0V
          exact Finset.notMem_empty x0 hx0V
        have h2card : T₂.card < N := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨h2T, fun heq ↦ ?_⟩
          have hx02 : x0 * x0 ∈ T₁ := Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
          have : x0 * x0 ∈ T₂ := heq ▸ h1T hx02
          exact (Finset.mem_sdiff.mp this).2 hx02
        have h1lideal : ∀ x ∈ T, ∀ y ∈ T₁, x * y ∈ T₁ := by
          intro x hx y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          exact Finset.mem_image.mpr ⟨x * z, hT x hx z hz, mul_assoc x z x0⟩
        have h1closed : ∀ x ∈ T₁, ∀ y ∈ T₁, x * y ∈ T₁ := fun x hx y hy ↦ h1lideal x (h1T hx) y hy
        -- For every x ∈ T, left multiplication (x * ·) is a bijection on T mapping T₁ into T₁,
        -- hence onto T₁, hence T₂ is also a left ideal!
        have h2lideal : ∀ x ∈ T, ∀ y ∈ T₂, x * y ∈ T₂ := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hT x hx y hy.1, fun hxy1 ↦ hy.2 ?_⟩
          have hsurj : T.image (x * ·) = T := by
            ext t
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hT x hx z hz
            · intro ht; exact hright x hx t ht
          have hinj : Set.InjOn (x * ·) (T : Set M) := by
            have hcard_eq : (T.image (x * ·)).card = T.card := by rw [hsurj]
            exact Finset.injOn_of_card_image_eq hcard_eq
          have himg_sub : T₁.image (x * ·) ⊆ T₁ := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
            exact h1lideal x hx z hz
          have himg_card : (T₁.image (x * ·)).card = T₁.card :=
            Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr h1T))
          have himg_eq : T₁.image (x * ·) = T₁ :=
            Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
          have hxy_in : x * y ∈ T₁.image (x * ·) := himg_eq.symm ▸ hxy1
          rcases Finset.mem_image.mp hxy_in with ⟨z, hz1, hxz⟩
          have hyz : y = z := hinj hy.1 (h1T hz1) hxz.symm
          exact hyz ▸ hz1
        have h2closed : ∀ x ∈ T₂, ∀ y ∈ T₂, x * y ∈ T₂ := fun x hx y hy ↦ h2lideal x (h2T hx) y hy
        exact split_by_left_ideal h0 hadd hmul h1T h2T hT
          (fun m hm ↦ if h : m ∈ T₁ then Or.inl h else Or.inr (Finset.mem_sdiff.mpr ⟨hm, h⟩))
          (fun x hx y hy ↦ h1lideal x (h2T hx) y hy) ha
          (ih T₂.card h2card T₂ rfl h2closed a (fun m hm ↦ ha m (h2T hm)))
          (fun d hd ↦ ih T₁.card h1card T₁ rfl h1closed d hd)
      · -- Case 3: U = ∅ ∧ V = T ⇒ T₁ = x0 * T and T₂ = T \ T₁ are proper right ideals
        obtain ⟨x0, hx0⟩ := hTne
        have hleft : ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ T, z * x = y := fun x hx ↦
          (Finset.mem_filter.mp (hVT_eq.symm ▸ hx)).2
        let T₁ : Finset M := T.image (x0 * ·)
        let T₂ : Finset M := T \ T₁
        have h1T : T₁ ⊆ T := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          exact hT x0 hx0 z hz
        have h2T : T₂ ⊆ T := Finset.sdiff_subset
        have h1card : T₁.card < N := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨h1T, fun heq ↦ ?_⟩
          have hx0U : x0 ∈ U := by
            rw [Finset.mem_filter]
            refine ⟨hx0, fun y hy ↦ ?_⟩
            have hy1 : y ∈ T₁ := heq.symm ▸ hy
            exact Finset.mem_image.mp hy1
          rw [hU_emp] at hx0U
          exact Finset.notMem_empty x0 hx0U
        have h2card : T₂.card < N := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨h2T, fun heq ↦ ?_⟩
          have hx02 : x0 * x0 ∈ T₁ := Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
          have : x0 * x0 ∈ T₂ := heq ▸ h1T hx02
          exact (Finset.mem_sdiff.mp this).2 hx02
        have h1rideal : ∀ x ∈ T₁, ∀ y ∈ T, x * y ∈ T₁ := by
          intro x hx y hy
          rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
          exact Finset.mem_image.mpr ⟨z * y, hT z hz y hy, (mul_assoc x0 z y).symm⟩
        have h1closed : ∀ x ∈ T₁, ∀ y ∈ T₁, x * y ∈ T₁ := fun x hx y hy ↦ h1rideal x hx y (h1T hy)
        have h2rideal : ∀ x ∈ T₂, ∀ y ∈ T, x * y ∈ T₂ := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hT x hx.1 y hy, fun hxy1 ↦ hx.2 ?_⟩
          have hsurj : T.image (· * y) = T := by
            ext t
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hT z hz y hy
            · intro ht; exact hleft y hy t ht
          have hinj : Set.InjOn (· * y) (T : Set M) :=
            Finset.injOn_of_card_image_eq (by rw [hsurj])
          have himg_sub : T₁.image (· * y) ⊆ T₁ := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
            exact h1rideal z hz y hy
          have himg_card : (T₁.image (· * y)).card = T₁.card :=
            Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr h1T))
          have himg_eq : T₁.image (· * y) = T₁ :=
            Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
          have hxy_in : x * y ∈ T₁.image (· * y) := himg_eq.symm ▸ hxy1
          rcases Finset.mem_image.mp hxy_in with ⟨z, hz1, hzy⟩
          have hxz : x = z := hinj hx.1 (h1T hz1) hzy.symm
          exact hxz ▸ hz1
        have h2closed : ∀ x ∈ T₂, ∀ y ∈ T₂, x * y ∈ T₂ := fun x hx y hy ↦ h2rideal x hx y (h2T hy)
        exact split_by_right_ideal h0 hadd hmul h1T h2T hT
          (fun m hm ↦ if h : m ∈ T₁ then Or.inl h else Or.inr (Finset.mem_sdiff.mpr ⟨hm, h⟩))
          (fun x hx y hy ↦ h1rideal x hx y (h2T hy)) ha
          (ih T₂.card h2card T₂ rfl h2closed a (fun m hm ↦ ha m (h2T hm)))
          (fun d hd ↦ ih T₁.card h1card T₁ rfl h1closed d hd)
      · -- Case 4: U = ∅ ∧ V = ∅ ⇒ pick m0 ∈ T maximizing |(m0 * T¹)|!
        let rIdeal : M → Finset M := fun x ↦ insert x (T.image (x * ·))
        have hrIdeal_sub : ∀ x ∈ T, rIdeal x ⊆ T := fun x hx y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hx
          · rcases Finset.mem_image.mp hy' with ⟨z, hz, rfl⟩
            exact hT x hx z hz
        have hrIdeal_mul : ∀ x ∈ T, ∀ y ∈ T, rIdeal (x * y) ⊆ rIdeal x := fun x _ y hy t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          · rcases Finset.mem_image.mp ht' with ⟨z, hz, rfl⟩
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨y * z, hT y hy z hz, by rw [mul_assoc]⟩)
        obtain ⟨m0, hm0T, hm0max⟩ := Finset.exists_max_image T (fun x ↦ (rIdeal x).card) hTne
        let R0 : Finset M := T.filter fun x ↦ rIdeal x = rIdeal m0
        have hm0R0 : m0 ∈ R0 := Finset.mem_filter.mpr ⟨hm0T, rfl⟩
        let T₂ : Finset M := T \ R0
        have h2T : T₂ ⊆ T := Finset.sdiff_subset
        have h2card : T₂.card < N := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨h2T, fun heq ↦ ?_⟩
          have : m0 ∈ T₂ := heq ▸ hm0T
          exact (Finset.mem_sdiff.mp this).2 hm0R0
        have h2rideal : ∀ x ∈ T₂, ∀ y ∈ T, x * y ∈ T₂ := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hT x hx.1 y hy, fun hxyR0 ↦ hx.2 ?_⟩
          have hxy_eq : rIdeal (x * y) = rIdeal m0 := (Finset.mem_filter.mp hxyR0).2
          have hsub : rIdeal m0 ⊆ rIdeal x := hxy_eq ▸ hrIdeal_mul x hx.1 y hy
          have hcard_le : (rIdeal x).card ≤ (rIdeal m0).card := hm0max x hx.1
          exact Finset.mem_filter.mpr ⟨hx.1, (Finset.eq_of_subset_of_card_le hsub hcard_le).symm⟩
        have h2closed : ∀ x ∈ T₂, ∀ y ∈ T₂, x * y ∈ T₂ := fun x hx y hy ↦ h2rideal x hx y (h2T hy)
        let T₁ : Finset M := rIdeal m0
        have h1T : T₁ ⊆ T := hrIdeal_sub m0 hm0T
        have h1rideal : ∀ x ∈ T₁, ∀ y ∈ T, x * y ∈ T₁ := by
          intro x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          · rcases Finset.mem_image.mp hx' with ⟨z, hz, rfl⟩
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨z * y, hT z hz y hy, (mul_assoc m0 z y).symm⟩)
        have h1closed : ∀ x ∈ T₁, ∀ y ∈ T₁, x * y ∈ T₁ := fun x hx y hy ↦ h1rideal x hx y (h1T hy)
        by_cases h1lt : T₁.card < N
        · -- Subcase 4(i): rIdeal m0 ⊊ T
          have hR0sub : R0 ⊆ T₁ := fun x hx ↦ by
            have hxeq : rIdeal x = rIdeal m0 := (Finset.mem_filter.mp hx).2
            change x ∈ rIdeal m0
            rw [← hxeq]
            exact Finset.mem_insert_self x _
          exact split_by_right_ideal h0 hadd hmul h1T h2T hT
            (fun m hm ↦ by
              by_cases h : m ∈ R0
              · exact Or.inl (hR0sub h)
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hm, h⟩))
            (fun x hx y hy ↦ h1rideal x hx y (h2T hy)) ha
            (ih T₂.card h2card T₂ rfl h2closed a (fun m hm ↦ ha m (h2T hm)))
            (fun d hd ↦ ih T₁.card h1lt T₁ rfl h1closed d hd)
        · -- Subcase 4(ii): rIdeal m0 = T, so m0 * T = T \ {m0} and R0 = {m0}
          have hT1_eq : rIdeal m0 = T :=
            Finset.eq_of_subset_of_card_le h1T (hcard.symm ▸ Nat.le_of_not_lt h1lt)
          have hm0_not_in : m0 ∉ T.image (m0 * ·) := by
            intro hmem
            have himg_eq : T.image (m0 * ·) = T := by
              have hsub : T.image (m0 * ·) ⊆ T := fun y hy ↦ by
                rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact hT m0 hm0T z hz
              have hsup : T ⊆ T.image (m0 * ·) := by
                intro y hy
                have hy1 : y ∈ rIdeal m0 := hT1_eq.symm ▸ hy
                rcases Finset.mem_insert.mp hy1 with rfl | hy'
                · exact hmem
                · exact hy'
              exact Finset.Subset.antisymm hsub hsup
            have hm0U : m0 ∈ U := by
              rw [Finset.mem_filter]
              refine ⟨hm0T, fun y hy ↦ ?_⟩
              exact Finset.mem_image.mp (himg_eq.symm ▸ hy)
            rw [hU_emp] at hm0U
            exact Finset.notMem_empty m0 hm0U
          have hR0_sing : ∀ x ∈ R0, x = m0 := by
            intro x hx
            by_contra hne
            have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
            have hxeq : rIdeal x = T := ((Finset.mem_filter.mp hx).2).trans hT1_eq
            have hx_img : x ∈ T.image (m0 * ·) := by
              have hx1 : x ∈ rIdeal m0 := hT1_eq.symm ▸ hxT
              rcases Finset.mem_insert.mp hx1 with hxm | hx'
              · exact (hne hxm).elim
              · exact hx'
            rcases Finset.mem_image.mp hx_img with ⟨y, hyT, rfl⟩
            have hm0_in_x : m0 ∈ T.image ((m0 * y) * ·) := by
              have hm0_1 : m0 ∈ rIdeal (m0 * y) := hxeq.symm ▸ hm0T
              rcases Finset.mem_insert.mp hm0_1 with hm0eq | hm0'
              · exact (hne hm0eq.symm).elim
              · exact hm0'
            rcases Finset.mem_image.mp hm0_in_x with ⟨z, hzT, hm0yz⟩
            exact hm0_not_in
              (Finset.mem_image.mpr ⟨y * z, hT y hyT z hzT, by rw [← mul_assoc]; exact hm0yz⟩)
          have hT2_eq_img : T.image (m0 * ·) = T₂ := by
            ext y
            simp only [T₂, Finset.mem_sdiff]
            constructor
            · intro hy
              rcases Finset.mem_image.mp hy with ⟨z, hzT, rfl⟩
              refine ⟨hT m0 hm0T z hzT, fun hR ↦ ?_⟩
              have hzm : m0 * z = m0 := hR0_sing _ hR
              exact hm0_not_in (Finset.mem_image.mpr ⟨z, hzT, hzm⟩)
            · rintro ⟨hyT, hyNotR⟩
              have hy1 : y ∈ rIdeal m0 := hT1_eq.symm ▸ hyT
              rcases Finset.mem_insert.mp hy1 with rfl | hy'
              · exact (hyNotR hm0R0).elim
              · exact hy'
          -- Now T = {m0} ⊔ T₂ where T₂ = m0 * T is a proper subsemigroup!
          have hsum_le : ∑ m ∈ T, a m ≤ a m0 + ∑ m ∈ T₂, a m :=
            LeftHandedKA.sum_le fun m hm ↦ by
              by_cases hR : m ∈ R0
              · rw [hR0_sing m hR]; exact (add_le_iff.mp le_rfl).1
              · exact (LeftHandedKA.le_sum (f := a) (Finset.mem_sdiff.mpr ⟨hm, hR⟩)).trans
                  (add_le_iff.mp le_rfl).2
          obtain ⟨c₂, hc₂P, hc₂le⟩ := ih T₂.card h2card T₂ rfl h2closed a (fun m hm ↦ ha m (h2T hm))
          -- Bound X := a m0 * (∑ T₂ a)∗ by a m0 + ∑_{u ∈ T₂} d1 u (in T₂!)
          let X : K := a m0 * (∑ m ∈ T₂, a m)∗
          obtain ⟨d1, hd1P, hd1le⟩ := mul_sum_regroup h0 hadd hmul
            (S₁ := {m0}) (S₂ := T₂) (T := T₂)
            (fun x hx y hy ↦ by
              rw [Finset.mem_singleton.mp hx]
              rw [← hT2_eq_img]
              exact Finset.mem_image.mpr ⟨y, h2T hy, rfl⟩)
            (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ha m0 hm0T) hc₂P
          have hXle : X ≤ a m0 + ∑ m ∈ T₂, d1 m := by
            calc X = a m0 * (∑ m ∈ T₂, a m)∗ := rfl
              _ ≤ a m0 * (1 + ∑ m ∈ T₂, c₂ m) := by gcongr
              _ = a m0 + (∑ x ∈ ({m0} : Finset M), a x) * (∑ m ∈ T₂, c₂ m) := by
                  rw [mul_add, mul_one, Finset.sum_singleton]
              _ ≤ a m0 + ∑ m ∈ T₂, d1 m := add_le (add_le_iff.mp le_rfl).1
                    (hd1le.trans (add_le_iff.mp le_rfl).2)
          -- Now every term in X * X lies in m0 * T = T₂!
          let Sx : Finset M := insert m0 T₂
          let ax : M → K := fun m ↦ if m = m0 then a m0 else d1 m
          have haxP : ∀ m ∈ Sx, P m (ax m) := fun m hm ↦ by
            by_cases h : m = m0
            · rw [h]; simp only [ax, ite_true]; exact ha m0 hm0T
            · simp only [ax, h, ite_false]
              exact hd1P m ((Finset.mem_insert.mp hm).resolve_left h)
          have hX_le_Sx : X ≤ ∑ m ∈ Sx, ax m := by
            refine hXle.trans (add_le ?_ ?_)
            · have hm0_eq : a m0 = ax m0 := by simp [ax]
              rw [hm0_eq]
              exact LeftHandedKA.le_sum (f := ax) (Finset.mem_insert_self m0 T₂)
            · apply LeftHandedKA.sum_le fun m hm ↦ ?_
              have hne : m ≠ m0 := fun heq ↦ (Finset.mem_sdiff.mp hm).2 (heq ▸ hm0R0)
              have hmeq : d1 m = ax m := by simp [ax, hne]
              rw [hmeq]
              exact LeftHandedKA.le_sum (f := ax) (Finset.mem_insert_of_mem hm)
          have hSx_mul_T2 : ∀ x ∈ Sx, ∀ y ∈ Sx, x * y ∈ T₂ := by
            intro x hx y hy
            have hyT : y ∈ T := by
              rcases Finset.mem_insert.mp hy with rfl | hy2
              · exact hm0T
              · exact h2T hy2
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · rw [← hT2_eq_img]
              exact Finset.mem_image.mpr ⟨y, hyT, rfl⟩
            · exact h2rideal x hx2 y hyT
          obtain ⟨d2, hd2P, hd2le⟩ := mul_sum_regroup h0 hadd hmul hSx_mul_T2 haxP haxP
          have hXX_le : X * X ≤ ∑ m ∈ T₂, d2 m :=
            (mul_le_mul' hX_le_Sx hX_le_Sx).trans hd2le
          obtain ⟨c3, hc3P, hc3le⟩ := ih T₂.card h2card T₂ rfl h2closed d2 hd2P
          -- Combine: (∑ T a)∗ ≤ (∑ T₂ a)∗ * X∗ ≤ (1 + ∑ T₂ c₂) * (1 + ∑ Sx ax) * (1 + ∑ T₂ c3)
          have hSxT : Sx ⊆ T := by
            intro m hm
            rcases Finset.mem_insert.mp hm with rfl | hm2
            · exact hm0T
            · exact h2T hm2
          obtain ⟨b1, hb1P, hb1le⟩ := one_add_mul_one_add h0 hadd hmul h2T hSxT hT hc₂P haxP
          obtain ⟨b, hbP, hble⟩ :=
            one_add_mul_one_add h0 hadd hmul Finset.Subset.rfl h2T hT hb1P hc3P
          refine ⟨b, hbP, ?_⟩
          calc (∑ m ∈ T, a m)∗
              ≤ (a m0 + ∑ m ∈ T₂, a m)∗ := LeftHandedKA.kstar_mono hsum_le
            _ ≤ (∑ m ∈ T₂, a m)∗ * X∗ := LeftHandedKA.denest_right _ _
            _ ≤ (1 + ∑ m ∈ T₂, c₂ m) * ((1 + X) * (X * X)∗) :=
                mul_le_mul' hc₂le (LeftHandedKA.even_odd X)
            _ ≤ (1 + ∑ m ∈ T₂, c₂ m) * ((1 + ∑ m ∈ Sx, ax m) * (∑ m ∈ T₂, d2 m)∗) := by
                gcongr
            _ ≤ ((1 + ∑ m ∈ T₂, c₂ m) * (1 + ∑ m ∈ Sx, ax m)) * (1 + ∑ m ∈ T₂, c3 m) := by
                rw [mul_assoc]; gcongr
            _ ≤ (1 + ∑ m ∈ T, b1 m) * (1 + ∑ m ∈ T₂, c3 m) := by gcongr
            _ ≤ 1 + ∑ m ∈ T, b m := hble
    · -- Base case: T = ∅
      have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      subst hTe
      refine ⟨fun _ ↦ 0, fun _ hm ↦ (Finset.notMem_empty _ hm).elim, ?_⟩
      simp [LeftHandedKA.kstar_zero]

end SemigroupStarSplitting

end Papers.arxiv_2209_10610
