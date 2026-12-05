module

public import PaperLib.Algebra.NonAssociative.Leibniz.LeviDecomposition
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.Character
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Papers.arxiv_2202_00305.Witnesses
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Erratum 4 Counterexample: `sl₃(ℂ)` and its 15-Dimensional Module `V(2ω₁ + ω₂)`

This module constructs the compiling counterexample to the unit-weight-multiplicity claim in
Case 2 of Lemma 2.3 of Ivan Kaygorodov, Karimbergen Kudaybergenov, and Inomjon
Yuldashev, *Local derivations of semisimple Leibniz algebras* (`arXiv:2202.00305v1`, lines
445–448), which asserts that if `β₁` is the highest weight of a nontrivial non-adjoint
irreducible `S`-module `V` and `β₁ - βᵢ` is a root, then `dim V_{βᵢ} = dim V_{β₁} = 1`.

We realize the 15-dimensional irreducible highest-weight `sl₃(ℂ)`-module `Sl3V21` (`V(2ω₁ + ω₂)`)
as symmetric trace-zero rank-`(2, 1)` tensors `T : Fin 3 → Fin 3 → Fin 3 → ℂ` (`T i j k = T j i k`
and `∑ i, T i j i = 0`), equip `sl₃(ℂ)` with the explicit diagonal Cartan subalgebra
`TauCeti.specialLinearDiagonalCartan 2 ℂ` and simple root base `slThreePosBase`, and prove
(`erratum4_sl3V21_weight_multiplicity`):

- `SemiDirect ℂ (sl (Fin 3) ℂ) Sl3V21` is a semisimple right Leibniz algebra with simple Levi
  factor `sl (Fin 3) ℂ` and nontrivial irreducible non-adjoint module `Sl3V21` (`8 ≠ 15`).
- With highest weight `β₁ = 2 • ε₀ - ε₂ = 2ω₀ + ω₁` and weight `βᵢ = ε₀ = ω₀`:
  `β₁ - βᵢ = ε₀ - ε₂` is a positive root of `sl₃(ℂ)`, `dim V_{β₁} = 1`, yet `2 ≤ dim V_{βᵢ}`
  (hence `dim V_{βᵢ} ≠ dim V_{β₁}` and `dim V_{βᵢ} ≠ 1`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule TauCeti

/-! ### The 15-dimensional `sl₃(ℂ)`-module `Sl3V21` -/

section Sl3V21Module

/-- Symmetric trace-zero rank-`(2, 1)` tensors over `ℂ³`, realizing `V(2ω₁ + ω₂)` for `sl₃(ℂ)`. -/
@[ext]
structure Sl3V21 where
  /-- Underlying `3 × 3 × 3` tensor entries `T i j k`. -/
  val : Fin 3 → Fin 3 → Fin 3 → ℂ
  symm : ∀ i j k : Fin 3, val i j k = val j i k
  trace_zero : ∀ j : Fin 3, ∑ i : Fin 3, val i j i = 0

instance Sl3V21.instZero : Zero Sl3V21 where
  zero := ⟨0, fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩

instance Sl3V21.instAdd : Add Sl3V21 where
  add a b :=
    { val := a.val + b.val
      symm := fun i j k ↦ by simp [a.symm i j k, b.symm i j k]
      trace_zero := fun j ↦ by simp [Finset.sum_add_distrib, a.trace_zero j, b.trace_zero j] }

instance Sl3V21.instNeg : Neg Sl3V21 where
  neg a :=
    { val := -a.val
      symm := fun i j k ↦ by simp [a.symm i j k]
      trace_zero := fun j ↦ by simp [a.trace_zero j] }

instance Sl3V21.instSub : Sub Sl3V21 where
  sub a b :=
    { val := a.val - b.val
      symm := fun i j k ↦ by simp [a.symm i j k, b.symm i j k]
      trace_zero := fun j ↦ by simp [Finset.sum_sub_distrib, a.trace_zero j, b.trace_zero j] }

instance Sl3V21.instSMul : SMul ℂ Sl3V21 where
  smul r a :=
    { val := r • a.val
      symm := fun i j k ↦ by simp [a.symm i j k]
      trace_zero := fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, a.trace_zero j, mul_zero] }

@[simp] theorem Sl3V21.val_zero : (0 : Sl3V21).val = 0 := rfl
@[simp] theorem Sl3V21.val_add (a b : Sl3V21) : (a + b).val = a.val + b.val := rfl
@[simp] theorem Sl3V21.val_neg (a : Sl3V21) : (-a).val = -a.val := rfl
@[simp] theorem Sl3V21.val_sub (a b : Sl3V21) : (a - b).val = a.val - b.val := rfl
@[simp] theorem Sl3V21.val_smul (r : ℂ) (a : Sl3V21) : (r • a).val = r • a.val := rfl

instance Sl3V21.instAddCommGroup : AddCommGroup Sl3V21 where
  add_assoc a b c := Sl3V21.ext (add_assoc a.val b.val c.val)
  zero_add a := Sl3V21.ext (zero_add a.val)
  add_zero a := Sl3V21.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Sl3V21.ext (neg_add_cancel a.val)
  add_comm a b := Sl3V21.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := Sl3V21.ext (sub_eq_add_neg a.val b.val)

instance Sl3V21.instModule : Module ℂ Sl3V21 where
  one_smul a := Sl3V21.ext (one_smul ℂ a.val)
  mul_smul r s a := Sl3V21.ext (mul_smul r s a.val)
  smul_zero r := Sl3V21.ext (smul_zero r)
  smul_add r a b := Sl3V21.ext (smul_add r a.val b.val)
  add_smul r s a := Sl3V21.ext (add_smul r s a.val)
  zero_smul a := Sl3V21.ext (zero_smul ℂ a.val)

private def act₁ (M : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k ↦ ∑ a : Fin 3, M i a * F a j k

private def act₂ (M : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k ↦ ∑ a : Fin 3, M j a * F i a k

private def act₃ (M : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k ↦ ∑ a : Fin 3, F i j a * M a k

private lemma act₁_act₁ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ X (act₁ Y F) = act₁ (X * Y) F := by
  funext i j k
  simp only [act₁, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act₂_act₂ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₂ X (act₂ Y F) = act₂ (X * Y) F := by
  funext i j k
  simp only [act₂, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act₃_act₃ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₃ X (act₃ Y F) = act₃ (Y * X) F := by
  funext i j k
  simp only [act₃, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act₁_act₂ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ X (act₂ Y F) = act₂ Y (act₁ X F) := by
  funext i j k
  simp only [act₁, act₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act₁_act₃ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ X (act₃ Y F) = act₃ Y (act₁ X F) := by
  funext i j k
  simp only [act₁, act₃, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act₂_act₃ (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₂ X (act₃ Y F) = act₃ Y (act₂ X F) := by
  funext i j k
  simp only [act₂, act₃, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma act_add_right (X : Matrix (Fin 3) (Fin 3) ℂ) (F G : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ X (F + G) = act₁ X F + act₁ X G ∧
    act₂ X (F + G) = act₂ X F + act₂ X G ∧
    act₃ X (F + G) = act₃ X F + act₃ X G := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i j k
    simp [act₁, act₂, act₃, mul_add, add_mul, Finset.sum_add_distrib]

private lemma act_sub_right (X : Matrix (Fin 3) (Fin 3) ℂ) (F G : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ X (F - G) = act₁ X F - act₁ X G ∧
    act₂ X (F - G) = act₂ X F - act₂ X G ∧
    act₃ X (F - G) = act₃ X F - act₃ X G := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i j k
    simp [act₁, act₂, act₃, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma act_sub_left (X Y : Matrix (Fin 3) (Fin 3) ℂ) (F : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    act₁ (X - Y) F = act₁ X F - act₁ Y F ∧
    act₂ (X - Y) F = act₂ X F - act₂ Y F ∧
    act₃ (X - Y) F = act₃ X F - act₃ Y F := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i j k
    simp [act₁, act₂, act₃, sub_mul, mul_sub, Finset.sum_sub_distrib]

instance Sl3V21.instBracket : Bracket (SpecialLinear.sl (Fin 3) ℂ) Sl3V21 where
  bracket X T :=
    { val := fun i j k ↦
        (∑ a : Fin 3, X.val i a * T.val a j k) +
        (∑ a : Fin 3, X.val j a * T.val i a k) -
        (∑ a : Fin 3, T.val i j a * X.val a k)
      symm := fun i j k ↦ by
        have h12 : (∑ a : Fin 3, X.val i a * T.val a j k) =
            ∑ a : Fin 3, X.val i a * T.val j a k := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [T.symm a j k]
        have h21 : (∑ a : Fin 3, X.val j a * T.val i a k) =
            ∑ a : Fin 3, X.val j a * T.val a i k := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [T.symm i a k]
        have h3 : (∑ a : Fin 3, T.val i j a * X.val a k) =
            ∑ a : Fin 3, T.val j i a * X.val a k := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [T.symm i j a]
        rw [h12, h21, h3]
        ring
      trace_zero := fun j ↦ by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h13 : (∑ i : Fin 3, ∑ a : Fin 3, X.val i a * T.val a j i) =
            ∑ i : Fin 3, ∑ a : Fin 3, T.val i j a * X.val a i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have h2 : (∑ i : Fin 3, ∑ a : Fin 3, X.val j a * T.val i a i) = 0 := by
          rw [Finset.sum_comm]
          simp [← Finset.mul_sum, T.trace_zero]
        rw [h13, h2]
        ring }

private theorem Sl3V21.bracket_val (X : SpecialLinear.sl (Fin 3) ℂ) (T : Sl3V21) :
    (⁅X, T⁆ : Sl3V21).val = act₁ X.val T.val + act₂ X.val T.val - act₃ X.val T.val :=
  rfl

instance Sl3V21.instLieRingModule : LieRingModule (SpecialLinear.sl (Fin 3) ℂ) Sl3V21 where
  add_lie X Y T := Sl3V21.ext <| by
    funext i j k
    have hadd : (X + Y).val = X.val + Y.val := rfl
    simp only [Sl3V21.bracket_val, Sl3V21.val_add, Pi.add_apply, Pi.sub_apply,
      hadd, Matrix.add_apply, act₁, act₂, act₃, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  lie_add X T U := Sl3V21.ext <| by
    funext i j k
    simp only [Sl3V21.bracket_val, Sl3V21.val_add, Pi.add_apply, Pi.sub_apply,
      act₁, act₂, act₃, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  leibniz_lie X Y T := Sl3V21.ext <| by
    have hXY : (⁅X, Y⁆ : SpecialLinear.sl (Fin 3) ℂ).val =
        X.val * Y.val - Y.val * X.val :=
      SpecialLinear.sl_bracket (Fin 3) ℂ X Y
    simp only [Sl3V21.bracket_val, Sl3V21.val_add, hXY]
    have hx := act_add_right X.val (act₁ Y.val T.val) (act₂ Y.val T.val)
    have hxs := act_sub_right X.val (act₁ Y.val T.val + act₂ Y.val T.val) (act₃ Y.val T.val)
    have hy := act_add_right Y.val (act₁ X.val T.val) (act₂ X.val T.val)
    have hys := act_sub_right Y.val (act₁ X.val T.val + act₂ X.val T.val) (act₃ X.val T.val)
    have hl := act_sub_left (X.val * Y.val) (Y.val * X.val) T.val
    rw [hxs.1, hxs.2.1, hxs.2.2, hx.1, hx.2.1, hx.2.2,
      hys.1, hys.2.1, hys.2.2, hy.1, hy.2.1, hy.2.2,
      hl.1, hl.2.1, hl.2.2,
      act₁_act₁, act₁_act₁, act₂_act₂, act₂_act₂, act₃_act₃, act₃_act₃,
      act₁_act₂, act₁_act₂, act₁_act₃, act₁_act₃, act₂_act₃, act₂_act₃]
    funext i j k
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

instance Sl3V21.instLieModule : LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) Sl3V21 where
  smul_lie r X T := Sl3V21.ext <| by
    funext i j k
    have hsm : (r • X).val = r • X.val := rfl
    simp only [Sl3V21.bracket_val, Sl3V21.val_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      hsm, Matrix.smul_apply, smul_eq_mul, act₁, act₂, act₃]
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_smul r X T := Sl3V21.ext <| by
    funext i j k
    simp only [Sl3V21.bracket_val, Sl3V21.val_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, act₁, act₂, act₃]
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Sl3V21Module

/-! ### Dimension 15 and coordinate basis of `Sl3V21` -/

section Sl3V21Dimension

/-- The 15 independent tensor coordinates `(i ≤ j, k) \ {(0,0,0), (1,1,1), (2,2,2)}`. -/
abbrev IdxV21 : Type :=
  { t : Fin 3 × Fin 3 × Fin 3 // t.1 ≤ t.2.1 ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) }

private def lookupV21 (f : IdxV21 → ℂ) (i j k : Fin 3) : ℂ :=
  if hle : i ≤ j then
    if hdiag : i = j ∧ j = k then 0 else f ⟨(i, j, k), hle, hdiag⟩
  else
    if hdiag : j = i ∧ i = k then 0 else f ⟨(j, i, k), le_of_not_ge hle, hdiag⟩

private lemma lookupV21_symm (f : IdxV21 → ℂ) (i j k : Fin 3) :
    lookupV21 f i j k = lookupV21 f j i k := by
  fin_cases i <;> fin_cases j <;> simp [lookupV21]

private lemma lookupV21_diag (f : IdxV21 → ℂ) (j : Fin 3) :
    lookupV21 f j j j = 0 := by
  simp [lookupV21]

private def buildValV21 (f : IdxV21 → ℂ) (i j k : Fin 3) : ℂ :=
  if i = j ∧ j = k then - ∑ p : Fin 3, lookupV21 f p j p
  else lookupV21 f i j k

private lemma buildValV21_symm (f : IdxV21 → ℂ) (i j k : Fin 3) :
    buildValV21 f i j k = buildValV21 f j i k := by
  by_cases h : i = j ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    rfl
  · have h' : ¬ (j = i ∧ i = k) := fun ⟨hji, hik⟩ ↦ h ⟨hji.symm, hji.trans hik⟩
    simp [buildValV21, h, h', lookupV21_symm]

private lemma buildValV21_trace_zero (f : IdxV21 → ℂ) (j : Fin 3) :
    ∑ i : Fin 3, buildValV21 f i j i = 0 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ buildValV21 f i j i) (Finset.mem_univ j)
  have hp := Finset.add_sum_erase Finset.univ (fun i ↦ lookupV21 f i j i) (Finset.mem_univ j)
  have hbjj : buildValV21 f j j j = - ∑ p : Fin 3, lookupV21 f p j p := by
    simp only [buildValV21, and_self, ↓reduceIte]
  rw [← hsplit, hbjj, ← hp, lookupV21_diag, zero_add]
  have heq : ∑ x ∈ Finset.univ.erase j, buildValV21 f x j x =
      ∑ x ∈ Finset.univ.erase j, lookupV21 f x j x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : ¬ (x = j ∧ j = x) := fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp hx).1 h
    simp only [buildValV21, hne, ↓reduceIte]
  rw [heq, neg_add_cancel]

private def sl3V21Equiv : Sl3V21 ≃ₗ[ℂ] (IdxV21 → ℂ) where
  toFun T t := T.val t.1.1 t.1.2.1 t.1.2.2
  invFun f :=
    { val := buildValV21 f
      symm := buildValV21_symm f
      trace_zero := buildValV21_trace_zero f }
  left_inv T := Sl3V21.ext <| by
    funext i j k
    by_cases hdiag : i = j ∧ j = k
    · rcases hdiag with ⟨rfl, rfl⟩
      dsimp only [buildValV21]
      simp only [and_self, ↓reduceIte]
      have hp := Finset.add_sum_erase Finset.univ
        (fun p ↦ lookupV21 (fun t : IdxV21 ↦ T.val t.1.1 t.1.2.1 t.1.2.2) p i p)
        (Finset.mem_univ i)
      have htz := T.trace_zero i
      have htz' := Finset.add_sum_erase Finset.univ (fun p ↦ T.val p i p) (Finset.mem_univ i)
      have heq : ∑ p ∈ Finset.univ.erase i,
            lookupV21 (fun t : IdxV21 ↦ T.val t.1.1 t.1.2.1 t.1.2.2) p i p =
          ∑ p ∈ Finset.univ.erase i, T.val p i p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
        by_cases hle : p ≤ i
        · have hnd : ¬ (p = i ∧ i = p) := fun ⟨h, _⟩ ↦ hpi h
          simp [lookupV21, hle, hnd]
        · have hnd : i ≠ p := hpi.symm
          simp [lookupV21, hle, hnd, T.symm i p p]
      rw [← hp, lookupV21_diag, zero_add, heq]
      have htz'' : T.val i i i + ∑ p ∈ Finset.univ.erase i, T.val p i p = 0 :=
        htz'.trans htz
      linear_combination -htz''
    · by_cases hle : i ≤ j
      · simp [buildValV21, lookupV21, hdiag, hle]
      · have h' : ¬ (j = i ∧ i = k) := fun ⟨hji, hik⟩ ↦ hdiag ⟨hji.symm, hji.trans hik⟩
        simp [buildValV21, lookupV21, hdiag, hle, h', T.symm i j k]
  right_inv f := funext fun t ↦ by
    rcases t with ⟨⟨i, j, k⟩, hle, hdiag⟩
    simp [buildValV21, lookupV21, hle, hdiag]
  map_add' a b := funext fun t ↦ rfl
  map_smul' r a := funext fun t ↦ rfl

instance Sl3V21.instFiniteDimensional : FiniteDimensional ℂ Sl3V21 :=
  sl3V21Equiv.symm.finiteDimensional

theorem Sl3V21.finrank_eq : Module.finrank ℂ Sl3V21 = 15 := by
  rw [sl3V21Equiv.finrank_eq, Module.finrank_pi]
  decide

/-- `Sl3V21` (`15`-dimensional) is not isomorphic to `sl₃(ℂ)` (`8`-dimensional). -/
theorem isEmpty_slThree_equiv_v21 :
    IsEmpty (SpecialLinear.sl (Fin 3) ℂ ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ Sl3V21) :=
  ⟨fun e ↦ by
    have hdim := e.toLinearEquiv.finrank_eq
    rw [TauCeti.finrank_sl, Fintype.card_fin, Sl3V21.finrank_eq] at hdim
    norm_num at hdim⟩

/-- The canonical 15-element basis of `Sl3V21`. -/
private def sl3V21Basis (t : IdxV21) : Sl3V21 :=
  sl3V21Equiv.symm (Pi.single t 1)

private lemma sl3V21_eq_sum_basis (Y : Sl3V21) :
    Y = ∑ t : IdxV21, sl3V21Equiv Y t • sl3V21Basis t := by
  apply sl3V21Equiv.injective
  rw [map_sum]
  ext t
  rw [Finset.sum_apply, Finset.sum_eq_single t]
  · simp [sl3V21Basis]
  · intro x _ hx; simp [sl3V21Basis, hx]
  · intro hm; exact absurd (Finset.mem_univ t) hm

private lemma bracket_single_val (a b : Fin 3) (hab : a ≠ b) (T : Sl3V21) (i j k : Fin 3) :
    (⁅SpecialLinear.single a b hab (1 : ℂ), T⁆ : Sl3V21).val i j k =
      (if i = a then T.val b j k else 0) + (if j = a then T.val i b k else 0) -
        (if k = b then T.val i j a else 0) := by
  rw [Sl3V21.bracket_val]
  simp only [Pi.sub_apply, Pi.add_apply, act₁, act₂, act₃, SpecialLinear.val_single]
  have hs₁ : ∀ r : Fin 3, ∀ F : Fin 3 → ℂ,
      (∑ x : Fin 3, Matrix.single a b (1 : ℂ) r x * F x) = if r = a then F b else 0 := by
    intro r F
    by_cases hr : r = a
    · subst hr; simp [Matrix.single_apply]
    · simp [hr, Ne.symm hr]
  have hs₂ : ∀ s : Fin 3, ∀ F : Fin 3 → ℂ,
      (∑ x : Fin 3, F x * Matrix.single a b (1 : ℂ) x s) = if s = b then F a else 0 := by
    intro s F
    by_cases hs : s = b
    · subst hs; simp [Matrix.single_apply]
    · simp [hs, Ne.symm hs]
  rw [hs₁ i (fun x ↦ T.val x j k), hs₁ j (fun x ↦ T.val i x k),
    hs₂ k (fun x ↦ T.val i j x)]

private lemma lookupV21_single (t : IdxV21) (i j k : Fin 3) :
    lookupV21 (Pi.single t (1 : ℂ)) i j k =
      if (i = t.1.1 ∧ j = t.1.2.1 ∧ k = t.1.2.2) ∨
          (j = t.1.1 ∧ i = t.1.2.1 ∧ k = t.1.2.2) then 1 else 0 := by
  rcases t with ⟨⟨a, b, c⟩, hle, hdiag⟩
  by_cases hij : i ≤ j
  · by_cases hijk : i = j ∧ j = k
    · rcases hijk with ⟨rfl, rfl⟩
      have hfalse : ¬ ((i = a ∧ i = b ∧ i = c) ∨ (i = a ∧ i = b ∧ i = c)) := by
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact hdiag ⟨rfl, rfl⟩
      simp only [lookupV21, hij, and_self, ↓reduceDIte, hfalse, ↓reduceIte]
    · simp only [lookupV21, hij, hijk, ↓reduceDIte, Pi.single_apply, Subtype.mk.injEq,
        Prod.mk.injEq]
      congr 1; apply propext; constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨hja, hib, rfl⟩)
        · exact ⟨rfl, rfl, rfl⟩
        · have heq : i = j := le_antisymm hij (hib ▸ hja ▸ hle)
          subst heq; exact ⟨hja, hib, rfl⟩
  · have hji : ¬ (j = i ∧ i = k) := fun ⟨h, _⟩ ↦ hij (le_of_eq h.symm)
    simp only [lookupV21, hij, hji, ↓reduceDIte, Pi.single_apply, Subtype.mk.injEq,
      Prod.mk.injEq]
    congr 1; apply propext; constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact absurd hle hij
      · exact ⟨rfl, rfl, rfl⟩

private def basisEntryZ (a b c i j k : Fin 3) : ℤ :=
  if i = j ∧ j = k then
    -((if (0 = a ∧ i = b ∧ 0 = c) ∨ (i = a ∧ 0 = b ∧ 0 = c) then 1 else 0) +
      (if (1 = a ∧ i = b ∧ 1 = c) ∨ (i = a ∧ 1 = b ∧ 1 = c) then 1 else 0) +
      (if (2 = a ∧ i = b ∧ 2 = c) ∨ (i = a ∧ 2 = b ∧ 2 = c) then 1 else 0))
  else if (i = a ∧ j = b ∧ k = c) ∨ (j = a ∧ i = b ∧ k = c) then 1 else 0

private lemma sl3V21Basis_val (t : IdxV21) (i j k : Fin 3) :
    (sl3V21Basis t).val i j k = (basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k : ℂ) := by
  change buildValV21 (Pi.single t 1) i j k = _
  dsimp only [buildValV21]
  by_cases hijk : i = j ∧ j = k
  · rcases hijk with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, basisEntryZ, Fin.sum_univ_three,
      lookupV21_single t, Int.cast_neg, Int.cast_add,
      apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  · simp only [hijk, ↓reduceIte, basisEntryZ, lookupV21_single t,
      apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]

private def singleActZ (x y : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → ℤ) (i j k : Fin 3) : ℤ :=
  (if i = x then f y j k else 0) + (if j = x then f i y k else 0) -
    (if k = y then f i j x else 0)

private lemma sl3V21_bracket_single_val (x y : Fin 3) (hxy : x ≠ y) (T : Sl3V21)
    (f : Fin 3 → Fin 3 → Fin 3 → ℤ) (hT : ∀ i j k, T.val i j k = (f i j k : ℂ))
    (i j k : Fin 3) :
    (⁅SpecialLinear.single x y hxy (1 : ℂ), T⁆ : Sl3V21).val i j k =
      (singleActZ x y f i j k : ℂ) := by
  rw [bracket_single_val, hT, hT, hT]
  simp only [singleActZ, Int.cast_sub, Int.cast_add, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero]

end Sl3V21Dimension

/-! ### Diagonal Cartan root system base `slThreePosBase` for `sl₃(ℂ)` -/

section SlThreeRootBase

/-- The diagonal Cartan subalgebra of `sl₃(ℂ)`. -/
abbrev H3 : LieSubalgebra ℂ (SpecialLinear.sl (Fin 3) ℂ) :=
  TauCeti.specialLinearDiagonalCartan 2 ℂ

private lemma bracket_diag_val (h : H3) (T : Sl3V21) (i j k : Fin 3) :
    (⁅(h : SpecialLinear.sl (Fin 3) ℂ), T⁆ : Sl3V21).val i j k =
      (TauCeti.specialLinearEpsilon 2 ℂ i h + TauCeti.specialLinearEpsilon 2 ℂ j h -
        TauCeti.specialLinearEpsilon 2 ℂ k h) * T.val i j k := by
  have hd : ((h : SpecialLinear.sl (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ).IsDiag :=
    (TauCeti.mem_specialLinearDiagonalCartan_iff 2 ℂ _).mp h.2
  rw [Sl3V21.bracket_val]
  simp only [Pi.sub_apply, Pi.add_apply, act₁, act₂, act₃, TauCeti.specialLinearEpsilon_apply]
  have h1 : (∑ a : Fin 3, (h : Matrix (Fin 3) (Fin 3) ℂ) i a * T.val a j k) =
      (h : Matrix (Fin 3) (Fin 3) ℂ) i i * T.val i j k :=
    Finset.sum_eq_single i (fun a _ ha ↦ by simp [hd ha.symm]) (by simp)
  have h2 : (∑ a : Fin 3, (h : Matrix (Fin 3) (Fin 3) ℂ) j a * T.val i a k) =
      (h : Matrix (Fin 3) (Fin 3) ℂ) j j * T.val i j k :=
    Finset.sum_eq_single j (fun a _ ha ↦ by simp [hd ha.symm]) (by simp)
  have h3 : (∑ a : Fin 3, T.val i j a * (h : Matrix (Fin 3) (Fin 3) ℂ) a k) =
      T.val i j k * (h : Matrix (Fin 3) (Fin 3) ℂ) k k :=
    Finset.sum_eq_single k (fun a _ ha ↦ by simp [hd ha]) (by simp)
  rw [h1, h2, h3]
  ring

private lemma diag_mul_basisEntryZ_eq (t : IdxV21) (h : H3) (w : ℂ)
    (hw : ∀ i j k : Fin 3, basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k ≠ 0 →
      TauCeti.specialLinearEpsilon 2 ℂ i h + TauCeti.specialLinearEpsilon 2 ℂ j h -
        TauCeti.specialLinearEpsilon 2 ℂ k h = w) :
    ⁅(h : SpecialLinear.sl (Fin 3) ℂ), sl3V21Basis t⁆ = w • sl3V21Basis t := by
  apply Sl3V21.ext; funext i j k
  simp only [bracket_diag_val, Sl3V21.val_smul, Pi.smul_apply, smul_eq_mul, sl3V21Basis_val]
  by_cases hz : basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k = 0
  · rw [hz, Int.cast_zero, mul_zero, mul_zero]
  · rw [hw i j k hz]

private lemma mem_H3_singleSubSingle (i j : Fin 3) (c : ℂ) :
    SpecialLinear.singleSubSingle i j c ∈ H3 :=
  (TauCeti.mem_specialLinearDiagonalCartan_iff 2 ℂ _).mpr
    ((TauCeti.mem_specialLinearDiagonal_iff 2 ℂ _).mp
      (TauCeti.singleSubSingle_mem_specialLinearDiagonal 2 ℂ i j c))

private lemma signedRoot_mem_rootSpace (i j : Fin 3) (hij : i ≠ j) :
    TauCeti.specialLinearSignedRoot 2 ℂ i j hij ∈
      rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ i -
        TauCeti.specialLinearEpsilon 2 ℂ j : Module.Dual ℂ H3) : H3 → ℂ) := by
  rw [rootSpace, TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
  intro h
  have hlie := TauCeti.lie_specialLinearDiagonalCartan_specialLinearRootBasis h (.inr ⟨(i, j), hij⟩)
  rw [LieSubalgebra.coe_bracket_of_module, TauCeti.specialLinearRootBasis_inr,
    TauCeti.specialLinearRootBasisWeight_inr] at hlie
  exact hlie

private lemma signedRoot_eq_single_of_lt (a b : Fin 3) (hab : a ≠ b) (hlt : a < b) :
    TauCeti.specialLinearSignedRoot 2 ℂ a b hab = SpecialLinear.single a b hab (1 : ℂ) := by
  apply Subtype.ext
  rw [TauCeti.specialLinearSignedRoot_val, TauCeti.specialLinearRootSign_of_lt 2 ℂ a b hlt,
    ← SpecialLinear.val_single]

private noncomputable def rootOfPair (i j : Fin 3) (hij : i ≠ j) : H3.root where
  val :=
    { toFun := TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j
      genWeightSpace_ne_bot' := by
        intro hbot
        have hmem : TauCeti.specialLinearSignedRoot 2 ℂ i j hij ∈
            genWeightSpace (SpecialLinear.sl (Fin 3) ℂ)
              (⇑(TauCeti.specialLinearEpsilon 2 ℂ i) -
                ⇑(TauCeti.specialLinearEpsilon 2 ℂ j)) := by
          change _ ∈ rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ i -
            TauCeti.specialLinearEpsilon 2 ℂ j : Module.Dual ℂ H3) : H3 → ℂ)
          exact signedRoot_mem_rootSpace i j hij
        rw [hbot, LieSubmodule.mem_bot] at hmem
        have h0 := congrArg (fun X : SpecialLinear.sl (Fin 3) ℂ ↦ X.val i j) hmem
        simp only [TauCeti.specialLinearSignedRoot_val, Matrix.single_apply, and_self,
          ↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_apply] at h0
        by_cases hlt : i < j
        · rw [TauCeti.specialLinearRootSign_of_lt 2 ℂ i j hlt] at h0
          exact one_ne_zero h0
        · rw [TauCeti.specialLinearRootSign_of_gt 2 ℂ i j
            (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)] at h0
          exact pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0) h0 }
  property := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hzero ↦ by
    have h0 := congrFun hzero ⟨SpecialLinear.singleSubSingle i j 1, mem_H3_singleSubSingle i j 1⟩
    change TauCeti.specialLinearEpsilon 2 ℂ i
        ⟨SpecialLinear.singleSubSingle i j 1, mem_H3_singleSubSingle i j 1⟩ -
      TauCeti.specialLinearEpsilon 2 ℂ j
        ⟨SpecialLinear.singleSubSingle i j 1, mem_H3_singleSubSingle i j 1⟩ = 0 at h0
    simp only [TauCeti.specialLinearEpsilon_apply, SpecialLinear.val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte, hij, hij.symm] at h0
    norm_num at h0⟩

private lemma coe_rootOfPair (i j : Fin 3) (hij : i ≠ j) :
    ((IsKilling.rootSystem H3).root (rootOfPair i j hij) : H3 → ℂ) =
      TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j :=
  rfl

private lemma dual_rootOfPair (i j : Fin 3) (hij : i ≠ j) :
    (IsKilling.rootSystem H3).root (rootOfPair i j hij) =
      TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j := by
  ext h
  rfl

private lemma exists_pair_root_eq (α : H3.root) :
    ∃ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2},
      (IsKilling.rootSystem H3).root α =
        TauCeti.specialLinearEpsilon 2 ℂ p.1.1 - TauCeti.specialLinearEpsilon 2 ℂ p.1.2 := by
  obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
  let b := TauCeti.specialLinearRootBasis 2 ℂ
  have hex : ∃ q, b.repr x q ≠ 0 := by
    by_contra! hall
    apply hx0
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [hall q, zero_smul]
  obtain ⟨q, hq⟩ := hex
  have heq : ∀ h : H3, (α.1 : H3 → ℂ) h = TauCeti.specialLinearRootBasisWeight q h := by
    intro h
    have hlie : ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ = (α.1 : H3 → ℂ) h • x :=
      TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hx h
    have hrepr1 : b.repr ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ q =
        (α.1 : H3 → ℂ) h * b.repr x q := by
      rw [hlie, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hx_sum : x = ∑ r, b.repr x r • b r := (b.sum_repr x).symm
    have hlie_sum : ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ =
        ∑ r, (b.repr x r * TauCeti.specialLinearRootBasisWeight r h) • b r := by
      conv_lhs => rw [hx_sum, lie_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module]
      change b.repr x r • ⁅h, TauCeti.specialLinearRootBasis 2 ℂ r⁆ = _
      rw [TauCeti.lie_specialLinearDiagonalCartan_specialLinearRootBasis h r, smul_smul]
    have hrepr2 : b.repr ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ q =
        b.repr x q * TauCeti.specialLinearRootBasisWeight q h := by
      rw [hlie_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single q]
      · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one]
      · intro r _ hr
        simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          hr, ↓reduceIte, smul_eq_mul, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ q) hm
    have hmul : (α.1 : H3 → ℂ) h * b.repr x q =
        TauCeti.specialLinearRootBasisWeight q h * b.repr x q := by
      rw [← hrepr1, hrepr2, mul_comm]
    exact mul_right_cancel₀ hq hmul
  rcases q with i | p
  · exfalso
    refine LieSubalgebra.isNonZero_coe_root α ?_
    ext h
    rw [heq h, TauCeti.specialLinearRootBasisWeight_inl]
    rfl
  · refine ⟨p, ?_⟩
    ext h
    change (α.1 : H3 → ℂ) h = _
    rw [heq h, TauCeti.specialLinearRootBasisWeight_inr]

private def rootCoords3 (p : Fin 3 × Fin 3) : ℤ × ℤ :=
  ((if (0 = p.1 ∧ 0 = p.1) then 1 else 0) - (if (1 = p.1 ∧ 1 = p.1) then 1 else 0) -
      ((if (0 = p.2 ∧ 0 = p.2) then 1 else 0) - (if (1 = p.2 ∧ 1 = p.2) then 1 else 0)),
    (if (1 = p.1 ∧ 1 = p.1) then 1 else 0) - (if (2 = p.1 ∧ 2 = p.1) then 1 else 0) -
      ((if (1 = p.2 ∧ 1 = p.2) then 1 else 0) - (if (2 = p.2 ∧ 2 = p.2) then 1 else 0)))

private lemma rootSpace_pair_subset_span {i j : Fin 3} (hij : i ≠ j)
    {x : SpecialLinear.sl (Fin 3) ℂ}
    (hx : x ∈ rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ i -
      TauCeti.specialLinearEpsilon 2 ℂ j : Module.Dual ℂ H3) : H3 → ℂ)) :
    ∃ c : ℂ, x = c • TauCeti.specialLinearSignedRoot 2 ℂ i j hij := by
  let b := TauCeti.specialLinearRootBasis 2 ℂ
  refine ⟨b.repr x (.inr ⟨(i, j), hij⟩), ?_⟩
  have hcomp : ∀ r, r ≠ .inr ⟨(i, j), hij⟩ → b.repr x r = 0 := by
    intro r hr
    have hne : TauCeti.specialLinearRootBasisWeight (r := 2) (A := ℂ) r ≠
        TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j := by
      rcases r with a | ⟨⟨a, b'⟩, hab'⟩
      · intro h
        have h0 := congrArg (fun f : Module.Dual ℂ H3 ↦
          f ⟨SpecialLinear.singleSubSingle i j 1, mem_H3_singleSubSingle i j 1⟩) h
        simp only [TauCeti.specialLinearRootBasisWeight_inl, LinearMap.zero_apply,
          LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply,
          SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
          and_self, ↓reduceIte, hij, hij.symm] at h0
        norm_num at h0
      · intro h
        apply hr
        have h0 := congrArg (fun f : Module.Dual ℂ H3 ↦
          f ⟨SpecialLinear.singleSubSingle 0 1 1, mem_H3_singleSubSingle 0 1 1⟩) h
        have h1 := congrArg (fun f : Module.Dual ℂ H3 ↦
          f ⟨SpecialLinear.singleSubSingle 1 2 1, mem_H3_singleSubSingle 1 2 1⟩) h
        simp only [TauCeti.specialLinearRootBasisWeight_inr, LinearMap.sub_apply,
          TauCeti.specialLinearEpsilon_apply, SpecialLinear.val_singleSubSingle,
          Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at h0 h1
        have h0z : ((rootCoords3 (a, b')).1 : ℂ) = ((rootCoords3 (i, j)).1 : ℂ) := by
          simpa only [rootCoords3, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] using h0
        have h1z : ((rootCoords3 (a, b')).2 : ℂ) = ((rootCoords3 (i, j)).2 : ℂ) := by
          simpa only [rootCoords3, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] using h1
        have hd : ∀ x y u v : Fin 3, x ≠ y → u ≠ v →
            rootCoords3 (x, y) = rootCoords3 (u, v) → (x, y) = (u, v) := by
          decide
        have hp := hd a b' i j hab' hij
          (Prod.ext (Int.cast_injective h0z) (Int.cast_injective h1z))
        exact congrArg Sum.inr (Subtype.ext hp)
    obtain ⟨h, hh⟩ : ∃ h : H3,
        TauCeti.specialLinearRootBasisWeight (r := 2) (A := ℂ) r h ≠
          (TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j) h := by
      by_contra! hall
      exact hne (LinearMap.ext hall)
    have hlie : ∀ h' : H3, ⁅(h' : SpecialLinear.sl (Fin 3) ℂ), x⁆ =
        (TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j) h' • x :=
      TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hx
    have hrepr1 : b.repr ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ r =
        (TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j) h *
          b.repr x r := by
      rw [hlie h, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hlie_sum : ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ =
        ∑ q, (b.repr x q * TauCeti.specialLinearRootBasisWeight q h) • b q := by
      conv_lhs => rw [← b.sum_repr x, lie_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [lie_smul, ← LieSubalgebra.coe_bracket_of_module]
      change b.repr x q • ⁅h, TauCeti.specialLinearRootBasis 2 ℂ q⁆ = _
      rw [TauCeti.lie_specialLinearDiagonalCartan_specialLinearRootBasis h q, smul_smul]
    have hrepr2 : b.repr ⁅(h : SpecialLinear.sl (Fin 3) ℂ), x⁆ r =
        b.repr x r * TauCeti.specialLinearRootBasisWeight r h := by
      rw [hlie_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single r]
      · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ↓reduceIte, smul_eq_mul, mul_one]
      · intro q _ hqr
        simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          hqr, ↓reduceIte, smul_eq_mul, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ r) hm
    have hdiff : (TauCeti.specialLinearRootBasisWeight r h -
        (TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j) h) *
        b.repr x r = 0 := by
      linear_combination hrepr1 - hrepr2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hh)
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_eq_single (.inr ⟨(i, j), hij⟩)]
  · rw [TauCeti.specialLinearRootBasis_inr]
  · intro r _ hr
    rw [hcomp r hr, zero_smul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private noncomputable def r₀₁ : H3.root := rootOfPair 0 1 (by decide)
private noncomputable def r₁₂ : H3.root := rootOfPair 1 2 (by decide)
private noncomputable def r₀₂ : H3.root := rootOfPair 0 2 (by decide)

private lemma root_r₀₁ :
    (IsKilling.rootSystem H3).root r₀₁ =
      TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 1 :=
  dual_rootOfPair 0 1 (by decide)

private lemma root_r₁₂ :
    (IsKilling.rootSystem H3).root r₁₂ =
      TauCeti.specialLinearEpsilon 2 ℂ 1 - TauCeti.specialLinearEpsilon 2 ℂ 2 :=
  dual_rootOfPair 1 2 (by decide)

private lemma root_r₀₂ :
    (IsKilling.rootSystem H3).root r₀₂ =
      TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 2 :=
  dual_rootOfPair 0 2 (by decide)

private lemma r01_ne_r12 : r₀₁ ≠ r₁₂ := by
  intro heq
  have h0 := congrArg (fun r : H3.root ↦
    (IsKilling.rootSystem H3).root r
      ⟨SpecialLinear.singleSubSingle 0 1 1, mem_H3_singleSubSingle 0 1 1⟩) heq
  rw [root_r₀₁, root_r₁₂] at h0
  simp only [LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply,
    SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at h0
  norm_num at h0

private lemma slThreePosBase_linearIndep :
    LinearIndepOn ℂ (IsKilling.rootSystem H3).root ({r₀₁, r₁₂} : Set H3.root) := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hsum
  have hl0 : ∀ x : H3.root, x ∉ ({r₀₁, r₁₂} : Set H3.root) → l x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (hl (Finsupp.mem_support_iff.mpr hne))
  have hcomb : Finsupp.linearCombination ℂ (IsKilling.rootSystem H3).root l =
      l r₀₁ • (IsKilling.rootSystem H3).root r₀₁ +
      l r₁₂ • (IsKilling.rootSystem H3).root r₁₂ := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_subset (s₂ := ({r₀₁, r₁₂} : Finset H3.root))]
    · rw [Finset.sum_pair r01_ne_r12]
    · intro x hx
      simpa using hl (Finset.mem_coe.mpr hx)
    · intro x _ hx
      rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
  rw [hcomb, root_r₀₁, root_r₁₂] at hsum
  have hev1 := congrArg (fun f : Module.Dual ℂ H3 ↦
    f ⟨SpecialLinear.singleSubSingle 0 1 1, mem_H3_singleSubSingle 0 1 1⟩) hsum
  have hev2 := congrArg (fun f : Module.Dual ℂ H3 ↦
    f ⟨SpecialLinear.singleSubSingle 0 2 1, mem_H3_singleSubSingle 0 2 1⟩) hsum
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply,
    TauCeti.specialLinearEpsilon_apply, SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
    Matrix.single_apply, Fin.isValue, LinearMap.zero_apply] at hev1 hev2
  norm_num at hev1 hev2
  have hc1 : l r₀₁ = 0 := by linear_combination (hev1 + hev2) / 3
  have hc2 : l r₁₂ = 0 := by linear_combination (2 * hev2 - hev1) / 3
  ext x
  by_cases hx1 : x = r₀₁
  · subst hx1; exact hc1
  · by_cases hx2 : x = r₁₂
    · subst hx2; exact hc2
    · exact hl0 x (by simp [hx1, hx2])

private lemma slThreePosBase_mem_aux {C : AddSubmonoid (Module.Dual ℂ H3)}
    (h01 : TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 1 ∈ C)
    (h12 : TauCeti.specialLinearEpsilon 2 ℂ 1 - TauCeti.specialLinearEpsilon 2 ℂ 2 ∈ C)
    {i j : Fin 3} (hij : i ≠ j) :
    TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j ∈ C ∨
      -(TauCeti.specialLinearEpsilon 2 ℂ i - TauCeti.specialLinearEpsilon 2 ℂ j) ∈ C := by
  have h02 : TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 2 ∈ C :=
    sub_add_sub_cancel (TauCeti.specialLinearEpsilon 2 ℂ 0)
      (TauCeti.specialLinearEpsilon 2 ℂ 1) (TauCeti.specialLinearEpsilon 2 ℂ 2) ▸
      AddSubmonoid.add_mem C h01 h12
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl h01
  · exact Or.inl h02
  · exact Or.inr (by rw [neg_sub]; exact h01)
  · exact absurd rfl hij
  · exact Or.inl h12
  · exact Or.inr (by rw [neg_sub]; exact h02)
  · exact Or.inr (by rw [neg_sub]; exact h12)
  · exact absurd rfl hij

private lemma slThreePosBase_mem (α : H3.root) :
    (IsKilling.rootSystem H3).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem H3).root '' ({r₀₁, r₁₂} : Set H3.root)) ∨
    -(IsKilling.rootSystem H3).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem H3).root '' ({r₀₁, r₁₂} : Set H3.root)) := by
  have hr01 : (IsKilling.rootSystem H3).root r₀₁ ∈
      AddSubmonoid.closure ((IsKilling.rootSystem H3).root '' ({r₀₁, r₁₂} : Set H3.root)) :=
    AddSubmonoid.subset_closure ⟨r₀₁, by simp, rfl⟩
  have hr12 : (IsKilling.rootSystem H3).root r₁₂ ∈
      AddSubmonoid.closure ((IsKilling.rootSystem H3).root '' ({r₀₁, r₁₂} : Set H3.root)) :=
    AddSubmonoid.subset_closure ⟨r₁₂, by simp, rfl⟩
  rw [root_r₀₁] at hr01
  rw [root_r₁₂] at hr12
  obtain ⟨p, hα⟩ := exists_pair_root_eq α
  rw [hα]
  exact slThreePosBase_mem_aux hr01 hr12 p.2

/-- The canonical simple root base `{ε₀ - ε₁, ε₁ - ε₂}` for `sl (Fin 3) ℂ` with respect to
`TauCeti.specialLinearDiagonalCartan 2 ℂ`. -/
noncomputable def slThreePosBase : (IsKilling.rootSystem H3).Base :=
  RootPairing.Base.mk' (IsKilling.rootSystem H3) {r₀₁, r₁₂}
    slThreePosBase_linearIndep slThreePosBase_mem

private lemma mem_posRoots_slThreePosBase_cases {α : H3.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H3) slThreePosBase) :
    (IsKilling.rootSystem H3).root α =
      TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 1 ∨
    (IsKilling.rootSystem H3).root α =
      TauCeti.specialLinearEpsilon 2 ℂ 1 - TauCeti.specialLinearEpsilon 2 ℂ 2 ∨
    (IsKilling.rootSystem H3).root α =
      TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 2 := by
  classical
  obtain ⟨f, _, hf⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots (IsKilling.rootSystem H3) slThreePosBase hα
  have hf_sub : slThreePosBase.support ⊆ {r₀₁, r₁₂} := by
    intro x hx
    change x ∈ ((Set.toFinite {r₀₁, r₁₂}).toFinset : Finset H3.root) at hx
    simpa using hx
  let a : ℕ := if r₀₁ ∈ slThreePosBase.support then f r₀₁ else 0
  let b : ℕ := if r₁₂ ∈ slThreePosBase.support then f r₁₂ else 0
  have hsum : (IsKilling.rootSystem H3).root α =
      a • (TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 1) +
      b • (TauCeti.specialLinearEpsilon 2 ℂ 1 - TauCeti.specialLinearEpsilon 2 ℂ 2) := by
    rw [hf]
    have hle_sum : ∑ j ∈ slThreePosBase.support, f j • (IsKilling.rootSystem H3).root j =
        ∑ j ∈ {r₀₁, r₁₂}, (if j ∈ slThreePosBase.support then f j else 0) •
          (IsKilling.rootSystem H3).root j := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr
        (by ext x; exact ⟨fun hx ↦ Finset.mem_filter.mpr ⟨hf_sub hx, hx⟩,
          fun hx ↦ (Finset.mem_filter.mp hx).2⟩)
        fun _ _ ↦ rfl
    rw [hle_sum, Finset.sum_pair r01_ne_r12, root_r₀₁, root_r₁₂]
  have hev02 := congrArg (fun g : Module.Dual ℂ H3 ↦
    g ⟨SpecialLinear.singleSubSingle 0 2 1, mem_H3_singleSubSingle 0 2 1⟩) hsum
  simp only [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul, LinearMap.sub_apply,
    TauCeti.specialLinearEpsilon_apply, SpecialLinear.val_singleSubSingle,
    Matrix.sub_apply, Matrix.single_apply, Fin.isValue] at hev02
  norm_num at hev02
  obtain ⟨p, hαp⟩ := exists_pair_root_eq α
  rcases p with ⟨⟨i, j⟩, hij⟩
  dsimp only at hαp
  have hevq := congrArg (fun g : Module.Dual ℂ H3 ↦
    g ⟨SpecialLinear.singleSubSingle 0 2 1, mem_H3_singleSubSingle 0 2 1⟩) hαp
  have hre : 0 ≤ ((a : ℂ) + (b : ℂ)).re := by
    have h1 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have h2 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    simp; linarith
  have hneg : ∀ m : ℂ, m.re < 0 → (a : ℂ) + (b : ℂ) = m → False := fun m hm heq ↦ by
    rw [heq] at hre
    linarith
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact Or.inl hαp
  · exact Or.inr (Or.inr hαp)
  · simp only [LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply,
      SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
      Fin.isValue] at hevq
    norm_num at hevq
    exact absurd (hev02.symm.trans hevq) (hneg (-1) (by simp))
  · exact absurd rfl hij
  · exact Or.inr (Or.inl hαp)
  · simp only [LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply,
      SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
      Fin.isValue] at hevq
    norm_num at hevq
    exact absurd (hev02.symm.trans hevq) (hneg (-2) (by simp))
  · simp only [LinearMap.sub_apply, TauCeti.specialLinearEpsilon_apply,
      SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
      Fin.isValue] at hevq
    norm_num at hevq
    exact absurd (hev02.symm.trans hevq) (hneg (-1) (by simp))
  · exact absurd rfl hij

private lemma r₀₁_mem_posRoots : r₀₁ ∈ posRoots (IsKilling.rootSystem H3) slThreePosBase :=
  TauCeti.support_subset_posRoots (P := IsKilling.rootSystem H3) (b := slThreePosBase)
    (Finset.mem_coe.mpr (by change r₀₁ ∈ (Set.toFinite {r₀₁, r₁₂}).toFinset; simp))

private lemma r₁₂_mem_posRoots : r₁₂ ∈ posRoots (IsKilling.rootSystem H3) slThreePosBase :=
  TauCeti.support_subset_posRoots (P := IsKilling.rootSystem H3) (b := slThreePosBase)
    (Finset.mem_coe.mpr (by change r₁₂ ∈ (Set.toFinite {r₀₁, r₁₂}).toFinset; simp))

private lemma r₀₂_mem_posRoots : r₀₂ ∈ posRoots (IsKilling.rootSystem H3) slThreePosBase :=
  TauCeti.add_mem_posRoots (IsKilling.rootSystem H3) slThreePosBase
    r₀₁_mem_posRoots r₁₂_mem_posRoots <| by
      rw [root_r₀₂, root_r₀₁, root_r₁₂]
      abel

end SlThreeRootBase

/-! ### Highest weight vector, irreducibility, and Erratum 4 counterexample -/

section IrreducibilityAndErratum4

/-- The highest weight vector `E_{00}^2` of `Sl3V21` (weight `2ε₀ - ε₂ = 2ω₀ + ω₁`). -/
def sl3V21HW : Sl3V21 :=
  sl3V21Basis ⟨(0, 0, 2), by decide⟩

private lemma sl3V21HW_valZ (i j k : Fin 3) :
    sl3V21HW.val i j k = (basisEntryZ 0 0 2 i j k : ℂ) :=
  sl3V21Basis_val ⟨(0, 0, 2), by decide⟩ i j k

private lemma sl3V21HW_val (i j k : Fin 3) :
    sl3V21HW.val i j k = if i = 0 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  rw [sl3V21HW_valZ]
  have h : ∀ a b c : Fin 3,
      basisEntryZ 0 0 2 a b c = if a = 0 ∧ b = 0 ∧ c = 2 then 1 else 0 := by
    decide
  rw [h i j k]
  simp only [apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]

private lemma sl3V21HW_ne_zero : sl3V21HW ≠ 0 := by
  intro h0
  have h := congrArg (fun T : Sl3V21 ↦ T.val 0 0 2) h0
  simp only [sl3V21HW_val, Sl3V21.val_zero, Pi.zero_apply, and_self, ↓reduceIte,
    one_ne_zero] at h

private lemma basis_eq_single_act (t s : IdxV21) (x y : Fin 3) (hxy : x ≠ y)
    (h : ∀ i j k : Fin 3,
      basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k =
        singleActZ x y (basisEntryZ s.1.1 s.1.2.1 s.1.2.2) i j k) :
    sl3V21Basis t = ⁅SpecialLinear.single x y hxy (1 : ℂ), sl3V21Basis s⁆ := by
  apply Sl3V21.ext; funext i j k
  rw [sl3V21Basis_val, sl3V21_bracket_single_val _ _ _ _ _ (sl3V21Basis_val s)]
  exact congrArg (Int.cast : ℤ → ℂ) (h i j k)

private lemma basis_eq_neg_single_act (t s : IdxV21) (x y : Fin 3) (hxy : x ≠ y)
    (h : ∀ i j k : Fin 3,
      basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k =
        -singleActZ x y (basisEntryZ s.1.1 s.1.2.1 s.1.2.2) i j k) :
    sl3V21Basis t = -⁅SpecialLinear.single x y hxy (1 : ℂ), sl3V21Basis s⁆ := by
  apply Sl3V21.ext; funext i j k
  simp only [Sl3V21.val_neg, Pi.neg_apply, sl3V21Basis_val,
    sl3V21_bracket_single_val _ _ _ _ _ (sl3V21Basis_val s), ← Int.cast_neg]
  exact congrArg (Int.cast : ℤ → ℂ) (h i j k)

private lemma basis_eq_half_single_act (t s : IdxV21) (x y : Fin 3) (hxy : x ≠ y)
    (h : ∀ i j k : Fin 3,
      2 * basisEntryZ t.1.1 t.1.2.1 t.1.2.2 i j k =
        singleActZ x y (basisEntryZ s.1.1 s.1.2.1 s.1.2.2) i j k) :
    sl3V21Basis t = (2⁻¹ : ℂ) • ⁅SpecialLinear.single x y hxy (1 : ℂ), sl3V21Basis s⁆ := by
  rw [eq_inv_smul_iff₀ (by norm_num : (2 : ℂ) ≠ 0)]
  apply Sl3V21.ext; funext i j k
  simp only [Sl3V21.val_smul, Pi.smul_apply, smul_eq_mul, sl3V21Basis_val,
    sl3V21_bracket_single_val _ _ _ _ _ (sl3V21Basis_val s)]
  exact_mod_cast h i j k

private lemma sl3V21_basis_011 :
    sl3V21Basis ⟨(0, 1, 1), by decide⟩ =
      sl3V21Basis ⟨(0, 2, 2), by decide⟩ -
        ⁅SpecialLinear.single (2 : Fin 3) 1 (by decide) (1 : ℂ),
          sl3V21Basis ⟨(0, 1, 2), by decide⟩⁆ := by
  apply Sl3V21.ext; funext i j k
  simp only [Sl3V21.val_sub, Pi.sub_apply, sl3V21Basis_val,
    sl3V21_bracket_single_val _ _ _ _ _ (sl3V21Basis_val ⟨(0, 1, 2), by decide⟩), ← Int.cast_sub]
  have h : ∀ a b c : Fin 3,
      basisEntryZ 0 1 1 a b c =
        basisEntryZ 0 2 2 a b c - singleActZ 2 1 (basisEntryZ 0 1 2) a b c := by
    decide
  exact congrArg (Int.cast : ℤ → ℂ) (h i j k)

private lemma sl3V21HW_mem_of_highest {v : Sl3V21}
    (h01 : ⁅SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℂ), v⁆ = 0)
    (h12 : ⁅SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℂ), v⁆ = 0)
    (h02 : ⁅SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℂ), v⁆ = 0) :
    v = v.val 0 0 2 • sl3V21HW := by
  have he : ∀ i j k : Fin 3,
      (⁅SpecialLinear.single (0 : Fin 3) 1 (by decide) (1 : ℂ), v⁆ : Sl3V21).val i j k = 0 :=
    fun i j k ↦ congrArg (fun T : Sl3V21 ↦ T.val i j k) h01
  have hf : ∀ i j k : Fin 3,
      (⁅SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℂ), v⁆ : Sl3V21).val i j k = 0 :=
    fun i j k ↦ congrArg (fun T : Sl3V21 ↦ T.val i j k) h12
  have hg : ∀ i j k : Fin 3,
      (⁅SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℂ), v⁆ : Sl3V21).val i j k = 0 :=
    fun i j k ↦ congrArg (fun T : Sl3V21 ↦ T.val i j k) h02
  simp only [bracket_single_val] at he hf hg
  have h100 : v.val 1 0 0 = 0 := by
    have h := he 0 0 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rw [v.symm 0 1 0] at h
    linear_combination h / 2
  have h010 : v.val 0 1 0 = 0 := (v.symm 0 1 0).trans h100
  have h102 : v.val 1 0 2 = 0 := by
    have h := he 0 0 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rw [v.symm 0 1 2] at h
    linear_combination h / 2
  have h012 : v.val 0 1 2 = 0 := (v.symm 0 1 2).trans h102
  have h120 : v.val 1 2 0 = 0 := by
    have h := he 0 2 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination h
  have h210 : v.val 2 1 0 = 0 := (v.symm 2 1 0).trans h120
  have h122 : v.val 1 2 2 = 0 := by
    have h := he 0 2 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination h
  have h212 : v.val 2 1 2 = 0 := (v.symm 2 1 2).trans h122
  have h110 : v.val 1 1 0 = 0 := by
    have h := he 1 1 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination -h
  have h220 : v.val 2 2 0 = 0 := by
    have h := he 2 2 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination -h
  have h112 : v.val 1 1 2 = 0 := by
    have h := he 0 1 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination h
  have h111 : v.val 1 1 1 = 0 := by
    have h := he 0 1 1
    simp only [Fin.reduceEq, ↓reduceIte, h010] at h
    linear_combination h
  have h211 : v.val 2 1 1 = 0 := by
    have h := hf 1 1 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    rw [v.symm 1 2 1] at h
    linear_combination h / 2
  have h121 : v.val 1 2 1 = 0 := (v.symm 1 2 1).trans h211
  have h201 : v.val 2 0 1 = 0 := by
    have h := hf 1 0 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination h
  have h021 : v.val 0 2 1 = 0 := (v.symm 0 2 1).trans h201
  have h200 : v.val 2 0 0 = 0 := by
    have h := hf 1 0 0
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination h
  have h020 : v.val 0 2 0 = 0 := (v.symm 0 2 0).trans h200
  have h221 : v.val 2 2 1 = 0 := by
    have h := hf 2 2 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination -h
  have h001 : v.val 0 0 1 = 0 := by
    have h := hf 0 0 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    linear_combination -h
  have h222 : v.val 2 2 2 = 0 := by
    have h := hg 0 2 2
    simp only [Fin.reduceEq, ↓reduceIte, h020] at h
    linear_combination h
  have h101 : v.val 1 0 1 = 0 := by
    have ha := he 0 0 1
    have hb := hf 1 0 2
    have htz := v.trace_zero 0
    rw [Fin.sum_univ_three] at htz
    simp only [↓reduceIte] at ha
    simp only [Fin.reduceEq, ↓reduceIte] at hb
    rw [v.symm 0 1 1] at ha
    linear_combination (htz + ha - hb) / 4
  have h011 : v.val 0 1 1 = 0 := (v.symm 0 1 1).trans h101
  have h000 : v.val 0 0 0 = 0 := by
    have ha := he 0 0 1
    simp only [↓reduceIte, h101, v.symm 0 1 1] at ha
    linear_combination -ha
  have h202 : v.val 2 0 2 = 0 := by
    have hb := hf 1 0 2
    simp only [Fin.reduceEq, ↓reduceIte, h101] at hb
    linear_combination hb
  have h022 : v.val 0 2 2 = 0 := (v.symm 0 2 2).trans h202
  apply Sl3V21.ext; funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Sl3V21.val_smul, sl3V21HW_val, h000, h001, h010, h011, h012, h020, h021, h022,
      h100, h101, h102, h110, h111, h112, h120, h121, h122,
      h200, h201, h202, h210, h211, h212, h220, h221, h222]

theorem Sl3V21.isIrreducible :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) Sl3V21 := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun N ↦ ?_ }
  · have hmem : sl3V21HW ∈ (⊥ : LieSubmodule ℂ (SpecialLinear.sl (Fin 3) ℂ) Sl3V21) :=
      h ▸ trivial
    rw [LieSubmodule.mem_bot] at hmem
    exact sl3V21HW_ne_zero hmem
  · by_cases hN : N = ⊥
    · exact Or.inl hN
    · refine Or.inr (eq_top_iff.mpr fun Y _ ↦ ?_)
      have hNontriv : Nontrivial ↥N := by
        rw [nontrivial_iff]
        obtain ⟨x, hxN, hx0⟩ : ∃ x : Sl3V21, x ∈ N ∧ x ≠ 0 := by
          by_contra! hall
          exact hN (eq_bot_iff.mpr fun z hz ↦ by rw [LieSubmodule.mem_bot]; exact hall z hz)
        exact ⟨⟨x, hxN⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩
      obtain ⟨lam, w, hw⟩ :=
        TauCeti.exists_isHighestWeightVector (H := H3) slThreePosBase (M := ↥N)
      have hv_hw : TauCeti.IsHighestWeightVector slThreePosBase lam (w : Sl3V21) :=
        TauCeti.isHighestWeightVector_coe_iff.mpr hw
      have hkill : ∀ (a b : Fin 3) (hab : a ≠ b) (hlt : a < b) (r : H3.root),
          r ∈ posRoots (IsKilling.rootSystem H3) slThreePosBase →
          ((r.1 : Weight ℂ H3 (SpecialLinear.sl (Fin 3) ℂ)) : H3 → ℂ) =
            ((TauCeti.specialLinearEpsilon 2 ℂ a - TauCeti.specialLinearEpsilon 2 ℂ b :
              Module.Dual ℂ H3) : H3 → ℂ) →
          ⁅SpecialLinear.single a b hab (1 : ℂ), (w : Sl3V21)⁆ = 0 := by
        intro a b hab hlt r hr heqr
        have hsr := signedRoot_mem_rootSpace a b hab
        rw [← heqr] at hsr
        have h0 := hv_hw.lie_eq_zero_of_mem_rootSpace hr hsr
        rwa [signedRoot_eq_single_of_lt a b hab hlt] at h0
      have h01 := hkill 0 1 (by decide) (by decide) r₀₁ r₀₁_mem_posRoots
        (coe_rootOfPair 0 1 (by decide))
      have h12 := hkill 1 2 (by decide) (by decide) r₁₂ r₁₂_mem_posRoots
        (coe_rootOfPair 1 2 (by decide))
      have h02 := hkill 0 2 (by decide) (by decide) r₀₂ r₀₂_mem_posRoots
        (coe_rootOfPair 0 2 (by decide))
      have hvw := sl3V21HW_mem_of_highest h01 h12 h02
      have hc0 : (w : Sl3V21).val 0 0 2 ≠ 0 := by
        intro hzero
        apply hv_hw.ne_zero
        rw [hvw, hzero, zero_smul]
      have hw_mem : sl3V21Basis ⟨(0, 0, 2), by decide⟩ ∈ N := by
        have hsmul : ((w : Sl3V21).val 0 0 2)⁻¹ • (w : Sl3V21) =
            sl3V21Basis ⟨(0, 0, 2), by decide⟩ := by
          change ((w : Sl3V21).val 0 0 2)⁻¹ • (w : Sl3V21) = sl3V21HW
          calc
            ((w : Sl3V21).val 0 0 2)⁻¹ • (w : Sl3V21)
                = ((w : Sl3V21).val 0 0 2)⁻¹ • ((w : Sl3V21).val 0 0 2 • sl3V21HW) := by
                  congr 1
            _ = (((w : Sl3V21).val 0 0 2)⁻¹ * (w : Sl3V21).val 0 0 2) • sl3V21HW := by
                  rw [smul_smul]
            _ = sl3V21HW := by rw [inv_mul_cancel₀ hc0, one_smul]
        exact hsmul ▸ N.smul_mem ((w : Sl3V21).val 0 0 2)⁻¹ w.2
      have h001 : sl3V21Basis ⟨(0, 0, 1), by decide⟩ ∈ N := by
        rw [basis_eq_neg_single_act _ ⟨(0, 0, 2), by decide⟩ 2 1 (by decide) (by decide)]
        exact N.neg_mem (N.lie_mem hw_mem)
      have h012 : sl3V21Basis ⟨(0, 1, 2), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(0, 0, 2), by decide⟩ 1 0 (by decide) (by decide)]
        exact N.lie_mem hw_mem
      have h112 : sl3V21Basis ⟨(1, 1, 2), by decide⟩ ∈ N := by
        rw [basis_eq_half_single_act _ ⟨(0, 1, 2), by decide⟩ 1 0 (by decide) (by decide)]
        exact N.smul_mem _ (N.lie_mem h012)
      have h110 : sl3V21Basis ⟨(1, 1, 0), by decide⟩ ∈ N := by
        rw [basis_eq_neg_single_act _ ⟨(1, 1, 2), by decide⟩ 2 0 (by decide) (by decide)]
        exact N.neg_mem (N.lie_mem h112)
      have h022 : sl3V21Basis ⟨(0, 2, 2), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(0, 0, 2), by decide⟩ 2 0 (by decide) (by decide)]
        exact N.lie_mem hw_mem
      have h011 : sl3V21Basis ⟨(0, 1, 1), by decide⟩ ∈ N := by
        rw [sl3V21_basis_011]; exact N.sub_mem h022 (N.lie_mem h012)
      have h021 : sl3V21Basis ⟨(0, 2, 1), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(0, 0, 1), by decide⟩ 2 0 (by decide) (by decide)]
        exact N.lie_mem h001
      have h122 : sl3V21Basis ⟨(1, 2, 2), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(1, 1, 2), by decide⟩ 2 1 (by decide) (by decide)]
        exact N.lie_mem h112
      have h120 : sl3V21Basis ⟨(1, 2, 0), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(1, 1, 0), by decide⟩ 2 1 (by decide) (by decide)]
        exact N.lie_mem h110
      have h220 : sl3V21Basis ⟨(2, 2, 0), by decide⟩ ∈ N := by
        rw [basis_eq_half_single_act _ ⟨(1, 2, 0), by decide⟩ 2 1 (by decide) (by decide)]
        exact N.smul_mem _ (N.lie_mem h120)
      have h221 : sl3V21Basis ⟨(2, 2, 1), by decide⟩ ∈ N := by
        rw [basis_eq_half_single_act _ ⟨(0, 2, 1), by decide⟩ 2 0 (by decide) (by decide)]
        exact N.smul_mem _ (N.lie_mem h021)
      have h010 : sl3V21Basis ⟨(0, 1, 0), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(1, 1, 0), by decide⟩ 0 1 (by decide) (by decide)]
        exact N.lie_mem h110
      have h020 : sl3V21Basis ⟨(0, 2, 0), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(2, 2, 0), by decide⟩ 0 2 (by decide) (by decide)]
        exact N.lie_mem h220
      have h121 : sl3V21Basis ⟨(1, 2, 1), by decide⟩ ∈ N := by
        rw [basis_eq_single_act _ ⟨(2, 2, 1), by decide⟩ 1 2 (by decide) (by decide)]
        exact N.lie_mem h221
      have hbasis_mem : ∀ t : IdxV21, sl3V21Basis t ∈ N := by
        rintro ⟨⟨i, j, k⟩, hle, hdiag⟩
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl
        · exact absurd hdiag (by decide)
        · exact h001
        · exact hw_mem
        · exact h010
        · exact h011
        · exact h012
        · exact h020
        · exact h021
        · exact h022
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact h110
        · exact absurd hdiag (by decide)
        · exact h112
        · exact h120
        · exact h121
        · exact h122
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact absurd hle (by decide)
        · exact h220
        · exact h221
        · exact absurd hdiag (by decide)
      rw [sl3V21_eq_sum_basis Y]
      exact N.toSubmodule.sum_mem fun t _ ↦ N.smul_mem _ (hbasis_mem t)

theorem Sl3V21.not_isTrivial :
    ¬ LieModule.IsTrivial (SpecialLinear.sl (Fin 3) ℂ) Sl3V21 := by
  intro htriv
  have h0 : ⁅SpecialLinear.singleSubSingle (0 : Fin 3) 2 (1 : ℂ), sl3V21HW⁆ = 0 :=
    htriv.trivial _ _
  have hval := congrArg (fun T : Sl3V21 ↦ T.val 0 0 2) h0
  rw [bracket_diag_val ⟨SpecialLinear.singleSubSingle 0 2 1, mem_H3_singleSubSingle 0 2 1⟩] at hval
  simp only [TauCeti.specialLinearEpsilon_apply, SpecialLinear.val_singleSubSingle,
    Matrix.sub_apply, Matrix.single_apply, sl3V21HW_val, Sl3V21.val_zero,
    Pi.zero_apply] at hval
  norm_num at hval

/-- Erratum 4 counterexample (`arXiv:2202.00305v1`, Section 2, Lemma 2.3 Case 2, lines 445–448):
on the semisimple algebra `SemiDirect ℂ (sl (Fin 3) ℂ) Sl3V21`, `Sl3V21` is an irreducible
non-adjoint `sl₃(ℂ)`-module (`V(2ω₁ + ω₂)`), `β₁ = 2ε₀ - ε₂` is its highest weight and
`βᵢ = ε₀` is a weight such that `β₁ - βᵢ = ε₀ - ε₂` is a root, yet
`dim V_{βᵢ} ≥ 2 ≠ 1 = dim V_{β₁}`. -/
theorem erratum4_sl3V21_weight_multiplicity :
    let S := SpecialLinear.sl (Fin 3) ℂ
    let β₁ : Module.Dual ℂ H3 :=
      2 • TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 2
    let βᵢ : Module.Dual ℂ H3 := TauCeti.specialLinearEpsilon 2 ℂ 0
    IsSemisimple ℂ (SemiDirect ℂ S Sl3V21) ∧
    LieAlgebra.IsSimple ℂ S ∧
    LieModule.IsIrreducible ℂ S Sl3V21 ∧
    ¬ LieModule.IsTrivial S Sl3V21 ∧
    IsEmpty (S ≃ₗ⁅ℂ, S⁆ Sl3V21) ∧
    β₁ = 2 • TauCeti.specialLinearFundamentalWeight 2 ℂ 0 +
      TauCeti.specialLinearFundamentalWeight 2 ℂ 1 ∧
    TauCeti.IsHighestWeightVector slThreePosBase β₁ sl3V21HW ∧
    rootSpace H3 ((β₁ : H3 → ℂ) - (βᵢ : H3 → ℂ)) ≠ ⊥ ∧
    LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ) ≠ ⊥ ∧
    Module.finrank ℂ (LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ)) = 1 ∧
    2 ≤ Module.finrank ℂ (LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) ∧
    Module.finrank ℂ (LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) ≠
      Module.finrank ℂ (LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ)) ∧
    Module.finrank ℂ (LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) ≠ 1 := by
  intro S β₁ βᵢ
  let _ : LieAlgebra.IsSimple ℂ S := isSimple_specialLinear 1
  let _ : LieModule.IsIrreducible ℂ S Sl3V21 := Sl3V21.isIrreducible
  have htriv : LieModule.maxTrivSubmodule ℂ S Sl3V21 = ⊥ :=
    maxTrivSubmodule_eq_bot_of_isIrreducible Sl3V21.not_isTrivial
  have hss : IsSemisimple ℂ (SemiDirect ℂ S Sl3V21) :=
    isSemisimple_semiDirect_iff.mpr ⟨inferInstance, htriv⟩
  have hfund : β₁ = 2 • TauCeti.specialLinearFundamentalWeight 2 ℂ 0 +
      TauCeti.specialLinearFundamentalWeight 2 ℂ 1 := by
    dsimp only [β₁]
    rw [TauCeti.specialLinearEpsilon_two_zero, TauCeti.specialLinearEpsilon_two_two, sub_neg_eq_add]
  have hcartan_hw : ∀ h : H3, ⁅(h : S), sl3V21HW⁆ = β₁ h • sl3V21HW := by
    intro h
    refine diag_mul_basisEntryZ_eq ⟨(0, 0, 2), by decide⟩ h (β₁ h) ?_
    intro i j k hne
    have h002 : i = 0 ∧ j = 0 ∧ k = 2 := by
      revert i j k hne
      decide
    rcases h002 with ⟨rfl, rfl, rfl⟩
    simp only [β₁, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hroot_kill : ∀ (a b : Fin 3) (hab : a ≠ b) (hlt : a < b),
      ⁅SpecialLinear.single a b hab (1 : ℂ), sl3V21HW⁆ = 0 := by
    intro a b hab hlt
    apply Sl3V21.ext; funext i j k
    rw [sl3V21_bracket_single_val a b hab sl3V21HW _ sl3V21HW_valZ]
    simp only [Sl3V21.val_zero, Pi.zero_apply]
    have hz : singleActZ a b (basisEntryZ 0 0 2) i j k = 0 := by
      revert a b hlt i j k
      decide
    rw [hz, Int.cast_zero]
  have hhw : TauCeti.IsHighestWeightVector slThreePosBase β₁ sl3V21HW := by
    refine TauCeti.isHighestWeightVector_of_forall_rootSpace sl3V21HW_ne_zero hcartan_hw ?_
    intro α hα x hx
    change x ∈ rootSpace H3 (((IsKilling.rootSystem H3).root α : Module.Dual ℂ H3) : H3 → ℂ) at hx
    rcases mem_posRoots_slThreePosBase_cases hα with heq | heq | heq
    · have hx' : x ∈ rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ 0 -
          TauCeti.specialLinearEpsilon 2 ℂ 1 : Module.Dual ℂ H3) : H3 → ℂ) := by
        rwa [heq] at hx
      obtain ⟨c, rfl⟩ := rootSpace_pair_subset_span (by decide) hx'
      rw [signedRoot_eq_single_of_lt 0 1 (by decide) (by decide), smul_lie,
        hroot_kill 0 1 (by decide) (by decide), smul_zero]
    · have hx' : x ∈ rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ 1 -
          TauCeti.specialLinearEpsilon 2 ℂ 2 : Module.Dual ℂ H3) : H3 → ℂ) := by
        rwa [heq] at hx
      obtain ⟨c, rfl⟩ := rootSpace_pair_subset_span (by decide) hx'
      rw [signedRoot_eq_single_of_lt 1 2 (by decide) (by decide), smul_lie,
        hroot_kill 1 2 (by decide) (by decide), smul_zero]
    · have hx' : x ∈ rootSpace H3 ((TauCeti.specialLinearEpsilon 2 ℂ 0 -
          TauCeti.specialLinearEpsilon 2 ℂ 2 : Module.Dual ℂ H3) : H3 → ℂ) := by
        rwa [heq] at hx
      obtain ⟨c, rfl⟩ := rootSpace_pair_subset_span (by decide) hx'
      rw [signedRoot_eq_single_of_lt 0 2 (by decide) (by decide), smul_lie,
        hroot_kill 0 2 (by decide) (by decide), smul_zero]
  have hroot_diff : rootSpace H3 ((β₁ : H3 → ℂ) - (βᵢ : H3 → ℂ)) ≠ ⊥ := by
    have hdiff : ((β₁ : H3 → ℂ) - (βᵢ : H3 → ℂ)) =
        ((TauCeti.specialLinearEpsilon 2 ℂ 0 - TauCeti.specialLinearEpsilon 2 ℂ 2 :
          Module.Dual ℂ H3) : H3 → ℂ) := by
      funext h
      simp only [β₁, βᵢ, Pi.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hdiff]
    intro hbot
    have hmem := signedRoot_mem_rootSpace 0 2 (by decide)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun X : S ↦ X.val 0 2) hmem
    simp only [TauCeti.specialLinearSignedRoot_val, TauCeti.specialLinearRootSign_of_lt 2 ℂ 0 2
      (by decide), Matrix.single_apply, and_self, ↓reduceIte, ZeroMemClass.coe_zero,
      Matrix.zero_apply] at h0
    exact one_ne_zero h0
  have hws_β₁ : (LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ) : Submodule ℂ Sl3V21) =
      Submodule.span ℂ {sl3V21HW} := by
    refine le_antisymm ?_ ?_
    · intro T hT
      have hlie := (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp
        (TauCeti.genWeightSpace_eq_weightSpace (M := Sl3V21) (β₁ : H3 → ℂ) ▸ hT))
        ⟨SpecialLinear.singleSubSingle 0 2 1, mem_H3_singleSubSingle 0 2 1⟩
      have hzero : ∀ i j k : Fin 3, ¬ (i = 0 ∧ j = 0 ∧ k = 2) → T.val i j k = 0 := by
        intro i j k hne
        have hval := congrArg (fun U : Sl3V21 ↦ U.val i j k) hlie
        rw [bracket_diag_val _ T i j k, Sl3V21.val_smul] at hval
        simp only [β₁, Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply,
          nsmul_eq_mul, Nat.cast_ofNat, TauCeti.specialLinearEpsilon_apply,
          SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
          Fin.isValue, and_self] at hval
        norm_num at hval
        rcases hval with h3 | hz
        · exfalso
          fin_cases i <;> fin_cases j <;> fin_cases k
          all_goals first | exact absurd ⟨rfl, rfl, rfl⟩ hne | norm_num at h3
        · exact hz
      have hTeq : T = T.val 0 0 2 • sl3V21HW := by
        apply Sl3V21.ext; funext i j k
        by_cases h002 : i = 0 ∧ j = 0 ∧ k = 2
        · rcases h002 with ⟨rfl, rfl, rfl⟩
          simp only [Sl3V21.val_smul, Pi.smul_apply, smul_eq_mul, sl3V21HW_val, and_self,
            ↓reduceIte, mul_one]
        · simp only [Sl3V21.val_smul, Pi.smul_apply, smul_eq_mul, sl3V21HW_val, h002,
            ↓reduceIte, mul_zero, hzero i j k h002]
      rw [Submodule.mem_span_singleton]
      exact ⟨T.val 0 0 2, hTeq.symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change sl3V21HW ∈ LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ)
      rw [← TauCeti.genWeightSpace_eq_weightSpace,
        TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
      exact hcartan_hw
  have hdim_β₁ : Module.finrank ℂ (LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ)) = 1 := by
    change Module.finrank ℂ (LieModule.weightSpace Sl3V21 (β₁ : H3 → ℂ) : Submodule ℂ Sl3V21) = 1
    rw [hws_β₁, finrank_span_singleton sl3V21HW_ne_zero]
  let u₁ : Sl3V21 := sl3V21Basis ⟨(0, 1, 1), by decide⟩
  let u₂ : Sl3V21 := sl3V21Basis ⟨(0, 2, 2), by decide⟩
  have hu₁_mem : u₁ ∈ LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ) := by
    rw [← TauCeti.genWeightSpace_eq_weightSpace, TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
    intro h
    refine diag_mul_basisEntryZ_eq ⟨(0, 1, 1), by decide⟩ h (βᵢ h) ?_
    intro i j k hne
    have hcases : (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨
        (i = 0 ∧ j = 0 ∧ k = 0) := by
      revert i j k hne
      decide
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      dsimp only [βᵢ] <;> ring
  have hu₂_mem : u₂ ∈ LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ) := by
    rw [← TauCeti.genWeightSpace_eq_weightSpace, TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
    intro h
    refine diag_mul_basisEntryZ_eq ⟨(0, 2, 2), by decide⟩ h (βᵢ h) ?_
    intro i j k hne
    have hcases : (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 0 ∧ k = 2) ∨
        (i = 0 ∧ j = 0 ∧ k = 0) := by
      revert i j k hne
      decide
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      dsimp only [βᵢ] <;> ring
  have hli_u : LinearIndependent ℂ
      (![⟨u₁, hu₁_mem⟩, ⟨u₂, hu₂_mem⟩] : Fin 2 → LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have h0 : c 0 • u₁ + c 1 • u₂ = 0 := by
      have hsum :
          c 0 • (⟨u₁, hu₁_mem⟩ : LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) +
            c 1 • ⟨u₂, hu₂_mem⟩ = 0 := by
        simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
      exact congrArg Subtype.val hsum
    have h11 := congrArg (fun T : Sl3V21 ↦ T.val 0 1 1) h0
    have h22 := congrArg (fun T : Sl3V21 ↦ T.val 0 2 2) h0
    simp only [u₁, u₂, Sl3V21.val_add, Sl3V21.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Sl3V21.val_zero, Pi.zero_apply, sl3V21Basis_val] at h11 h22
    have hv111 : basisEntryZ 0 1 1 0 1 1 = 1 := by decide
    have hv211 : basisEntryZ 0 2 2 0 1 1 = 0 := by decide
    have hv122 : basisEntryZ 0 1 1 0 2 2 = 0 := by decide
    have hv222 : basisEntryZ 0 2 2 0 2 2 = 1 := by decide
    rw [hv111, hv211, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at h11
    rw [hv122, hv222, Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add] at h22
    fin_cases m
    · exact h11
    · exact h22
  have hdim_βᵢ : 2 ≤ Module.finrank ℂ (LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ)) := by
    simpa using hli_u.fintype_card_le_finrank
  have hws_βᵢ_ne : LieModule.weightSpace Sl3V21 (βᵢ : H3 → ℂ) ≠ ⊥ := by
    intro hbot
    rw [hbot, LieSubmodule.mem_bot] at hu₁_mem
    have h11 := congrArg (fun T : Sl3V21 ↦ T.val 0 1 1) hu₁_mem
    have hv111 : basisEntryZ 0 1 1 0 1 1 = 1 := by decide
    simp only [u₁, sl3V21Basis_val, hv111, Int.cast_one, Sl3V21.val_zero, Pi.zero_apply,
      one_ne_zero] at h11
  refine ⟨hss, inferInstance, Sl3V21.isIrreducible, Sl3V21.not_isTrivial,
    isEmpty_slThree_equiv_v21, hfund, hhw, hroot_diff, hws_βᵢ_ne, hdim_β₁, hdim_βᵢ,
    by omega, by omega⟩

end IrreducibilityAndErratum4

end Papers.arxiv_2202_00305
