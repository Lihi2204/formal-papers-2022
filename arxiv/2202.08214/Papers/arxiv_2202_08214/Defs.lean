module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Core definitions for modular linear equation systems and ECC hardness parameters

This module defines the linear-algebraic and coding-theoretic objects from Sections 2 and 4 of
Fedor Part, *Lower Bounds for Subset Sum in Resolution with Modular Counting* (`arXiv:2202.08214`,
compiled source `gacr.tex`):

* affine linear equations `LinEq p n` over `ZMod p` as a `ZMod p`-module, together with Boolean
  (`{0, 1}^n`) and field (`(ZMod p)^n`) satisfaction and entailment;
* Hamming weight (`LinEq.weight`), low-weight subspaces (`shortSubspace`), and partial Boolean
  restrictions (`PartialAssign`, `LinEq.restrictLin`);
* error-correcting code linear systems (`ECCInstance`, backed by `TauCeti.LinearCode` and
  `Matrix.generatedBy`), `(s, r)`-robustness (`IsRobust`), optimal code rate matrices
  (`IsOptimalCodeRate`), and the robustness conjectures `RobustnessConjecture` (`\ref{robuConj}`)
  and `SimplerRobustnessConjecture` (`\ref{robuConjSimpler}`).
-/

public section

namespace Papers.arxiv_2202_08214

open Finset Matrix TauCeti

/-- Convert a Boolean value `false`/`true` to `0`/`1` in `ZMod p`. -/
@[expose] def boolToZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else 0

/-- Embed a Boolean vector `x : Fin n → Bool` into `{0, 1}^n ⊆ (ZMod p)^n`. -/
@[expose] def boolVec (p : ℕ) {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i ↦ boolToZMod p (x i)

/-- Coordinate evaluation of `boolVec`: `(boolVec p x) i = boolToZMod p (x i)`. -/
theorem boolVec_apply (p : ℕ) {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolVec p x i = boolToZMod p (x i) := by rfl

@[simp]
theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl

@[simp]
theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

theorem boolVec_injective {p n : ℕ} [Fact p.Prime] : Function.Injective (boolVec p (n := n)) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy i
  cases hx : x i <;> cases hy : y i <;> simp [boolVec, hx, hy] at hi ⊢

/-- A linear equation `∑ i, coeff i * x i = rhs` over `ZMod p` in `n` variables. -/
@[ext]
structure LinEq (p n : ℕ) where
  /-- The coefficient vector of the linear form. -/
  coeff : Fin n → ZMod p
  /-- The constant right-hand side. -/
  rhs : ZMod p
  deriving DecidableEq

namespace LinEq

variable {p n : ℕ}

instance : Zero (LinEq p n) := ⟨⟨0, 0⟩⟩
instance : Add (LinEq p n) := ⟨fun e₁ e₂ ↦ ⟨e₁.coeff + e₂.coeff, e₁.rhs + e₂.rhs⟩⟩
instance : Neg (LinEq p n) := ⟨fun e ↦ ⟨-e.coeff, -e.rhs⟩⟩
instance : Sub (LinEq p n) := ⟨fun e₁ e₂ ↦ ⟨e₁.coeff - e₂.coeff, e₁.rhs - e₂.rhs⟩⟩
instance : SMul ℕ (LinEq p n) := ⟨fun c e ↦ ⟨c • e.coeff, c • e.rhs⟩⟩
instance : SMul ℤ (LinEq p n) := ⟨fun c e ↦ ⟨c • e.coeff, c • e.rhs⟩⟩
instance : SMul (ZMod p) (LinEq p n) := ⟨fun c e ↦ ⟨c • e.coeff, c * e.rhs⟩⟩

@[simp] theorem zero_coeff : (0 : LinEq p n).coeff = 0 := by rfl
@[simp] theorem zero_rhs : (0 : LinEq p n).rhs = 0 := by rfl
@[simp] theorem add_coeff (e₁ e₂ : LinEq p n) : (e₁ + e₂).coeff = e₁.coeff + e₂.coeff := by rfl
@[simp] theorem add_rhs (e₁ e₂ : LinEq p n) : (e₁ + e₂).rhs = e₁.rhs + e₂.rhs := by rfl
@[simp] theorem neg_coeff (e : LinEq p n) : (-e).coeff = -e.coeff := by rfl
@[simp] theorem neg_rhs (e : LinEq p n) : (-e).rhs = -e.rhs := by rfl
@[simp] theorem sub_coeff (e₁ e₂ : LinEq p n) : (e₁ - e₂).coeff = e₁.coeff - e₂.coeff := by rfl
@[simp] theorem sub_rhs (e₁ e₂ : LinEq p n) : (e₁ - e₂).rhs = e₁.rhs - e₂.rhs := by rfl
@[simp] theorem smul_coeff (c : ZMod p) (e : LinEq p n) : (c • e).coeff = c • e.coeff := by rfl
@[simp] theorem smul_rhs (c : ZMod p) (e : LinEq p n) : (c • e).rhs = c * e.rhs := by rfl

instance : AddCommGroup (LinEq p n) where
  add_assoc a b c := by ext i <;> simp [add_assoc]
  zero_add a := by ext i <;> simp
  add_zero a := by ext i <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by
    ext i
    · change ((0 : ℕ) • a.coeff) i = 0; simp
    · change (0 : ℕ) • a.rhs = 0; simp
  nsmul_succ k a := by
    ext i
    · change ((k + 1) • a.coeff) i = (k • a.coeff) i + a.coeff i
      rw [succ_nsmul, Pi.add_apply]
    · change (k + 1) • a.rhs = k • a.rhs + a.rhs
      rw [succ_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by
    ext i
    · change ((0 : ℤ) • a.coeff) i = 0; simp
    · change (0 : ℤ) • a.rhs = 0; simp
  zsmul_succ' k a := by
    ext i
    · change (((k.succ : ℕ) : ℤ) • a.coeff) i = ((k : ℤ) • a.coeff) i + a.coeff i
      rw [Nat.cast_succ, add_zsmul, one_zsmul, Pi.add_apply]
    · change ((k.succ : ℕ) : ℤ) • a.rhs = (k : ℤ) • a.rhs + a.rhs
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k a := by
    ext i
    · change (Int.negSucc k • a.coeff) i = -(((k + 1 : ℕ) : ℤ) • a.coeff) i
      rw [negSucc_zsmul, natCast_zsmul, Pi.neg_apply]
    · change Int.negSucc k • a.rhs = -(((k + 1 : ℕ) : ℤ) • a.rhs)
      rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext i <;> simp
  add_comm a b := by ext i <;> simp [add_comm]
  sub_eq_add_neg a b := by ext i <;> simp [sub_eq_add_neg]

instance : Module (ZMod p) (LinEq p n) where
  one_smul a := by ext i <;> simp
  mul_smul c₁ c₂ a := by ext i <;> simp [mul_assoc]
  smul_zero c := by ext i <;> simp
  smul_add c a b := by ext i <;> simp [mul_add]
  add_smul c₁ c₂ a := by ext i <;> simp [add_mul]
  zero_smul a := by ext i <;> simp

/-- Linear equivalence identifying `LinEq p n` with `(Fin n → ZMod p) × ZMod p`. -/
def toProdEquiv (p n : ℕ) : LinEq p n ≃ₗ[ZMod p] (Fin n → ZMod p) × ZMod p where
  toFun e := (e.coeff, e.rhs)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [NeZero p] : Fintype (LinEq p n) :=
  Fintype.ofEquiv ((Fin n → ZMod p) × ZMod p) (toProdEquiv p n).symm.toEquiv

instance [Fact p.Prime] : FiniteDimensional (ZMod p) (LinEq p n) :=
  (toProdEquiv p n).symm.finiteDimensional

/-- The contradictory equation `0 = 1`. -/
def contradiction (p n : ℕ) : LinEq p n := ⟨0, 1⟩

@[simp] theorem contradiction_coeff : (contradiction p n).coeff = 0 := by rfl
@[simp] theorem contradiction_rhs : (contradiction p n).rhs = 1 := by rfl

/-- The unit variable equation `x i = b`. -/
def varEq (i : Fin n) (b : ZMod p) : LinEq p n :=
  ⟨Pi.single i 1, b⟩

@[simp] theorem varEq_coeff (i : Fin n) (b : ZMod p) :
    (varEq (p := p) i b).coeff = Pi.single i 1 := by rfl

@[simp] theorem varEq_rhs (i : Fin n) (b : ZMod p) : (varEq (p := p) i b).rhs = b := by rfl

theorem varEq_eq_mk (i : Fin n) (b : ZMod p) :
    varEq (p := p) i b = LinEq.mk (Pi.single i 1) b := by rfl

/-- The constant equation `0 = c`. -/
def constEq (c : ZMod p) : LinEq p n := ⟨0, c⟩

@[simp] theorem constEq_coeff (c : ZMod p) : (constEq (n := n) c).coeff = 0 := by rfl
@[simp] theorem constEq_rhs (c : ZMod p) : (constEq (n := n) c).rhs = c := by rfl

theorem constEq_eq_mk (c : ZMod p) : constEq (n := n) c = LinEq.mk 0 c := by rfl

theorem constEq_one_eq_contradiction (p n : ℕ) :
    constEq (n := n) (1 : ZMod p) = contradiction p n := by rfl

/-- The linear-form projection `e ↦ e.coeff` (denoted `F_{[1]}` in Section 2.2). -/
def linearPart (p n : ℕ) : LinEq p n →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun e := e.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearPart_apply (e : LinEq p n) : linearPart p n e = e.coeff := by rfl

/-- The right-hand-side projection `e ↦ e.rhs`. -/
def rhsPart (p n : ℕ) : LinEq p n →ₗ[ZMod p] ZMod p where
  toFun e := e.rhs
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rhsPart_apply (e : LinEq p n) : rhsPart p n e = e.rhs := by rfl

@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → LinEq p n) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff := by
  exact map_sum (linearPart p n) f s

@[simp] theorem sum_rhs {ι : Type*} (s : Finset ι) (f : ι → LinEq p n) :
    (∑ i ∈ s, f i).rhs = ∑ i ∈ s, (f i).rhs := by
  exact map_sum (rhsPart p n) f s

/-- Evaluation of the linear form `e.coeff` at `x : Fin n → ZMod p`. -/
def evalForm (e : LinEq p n) (x : Fin n → ZMod p) : ZMod p :=
  ∑ i : Fin n, e.coeff i * x i

theorem evalForm_eq_sum (e : LinEq p n) (x : Fin n → ZMod p) :
    e.evalForm x = ∑ i : Fin n, e.coeff i * x i := by rfl

/-- Field satisfaction: `x ∈ (ZMod p)^n` satisfies `e`. -/
def Eval (e : LinEq p n) (x : Fin n → ZMod p) : Prop :=
  e.evalForm x = e.rhs

theorem eval_iff (e : LinEq p n) (x : Fin n → ZMod p) :
    e.Eval x ↔ e.evalForm x = e.rhs := Iff.rfl

/-- Boolean satisfaction: `x ∈ {0, 1}^n` satisfies `e`. -/
def BoolSat (e : LinEq p n) (x : Fin n → Bool) : Prop :=
  e.Eval (boolVec p x)

theorem boolSat_iff (e : LinEq p n) (x : Fin n → Bool) :
    e.BoolSat x ↔ e.evalForm (boolVec p x) = e.rhs := Iff.rfl

/-- Hamming weight `ω(e) = |{i | e.coeff i ≠ 0}|` of the linear form of `e`. -/
def weight (e : LinEq p n) : ℕ :=
  hammingNorm e.coeff

theorem weight_eq_hammingNorm (e : LinEq p n) : e.weight = hammingNorm e.coeff := by rfl

@[simp] theorem evalForm_zero (x : Fin n → ZMod p) : (0 : LinEq p n).evalForm x = 0 := by
  simp [evalForm]

@[simp] theorem evalForm_add (e₁ e₂ : LinEq p n) (x : Fin n → ZMod p) :
    (e₁ + e₂).evalForm x = e₁.evalForm x + e₂.evalForm x := by
  simp [evalForm, add_mul, Finset.sum_add_distrib]

@[simp] theorem evalForm_neg (e : LinEq p n) (x : Fin n → ZMod p) :
    (-e).evalForm x = -e.evalForm x := by
  simp [evalForm]

@[simp] theorem evalForm_sub (e₁ e₂ : LinEq p n) (x : Fin n → ZMod p) :
    (e₁ - e₂).evalForm x = e₁.evalForm x - e₂.evalForm x := by
  simp [evalForm, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem evalForm_smul (c : ZMod p) (e : LinEq p n) (x : Fin n → ZMod p) :
    (c • e).evalForm x = c * e.evalForm x := by
  simp [evalForm, Finset.mul_sum, mul_assoc]

@[simp] theorem evalForm_varEq (i : Fin n) (b : ZMod p) (x : Fin n → ZMod p) :
    (varEq i b).evalForm x = x i := by
  simp [evalForm, varEq, Pi.single_apply]

@[simp] theorem evalForm_constEq (c : ZMod p) (x : Fin n → ZMod p) :
    (constEq c).evalForm x = 0 := by
  simp [evalForm, constEq]

theorem eval_zero (x : Fin n → ZMod p) : (0 : LinEq p n).Eval x := by
  simp [Eval]

theorem eval_add {e₁ e₂ : LinEq p n} {x : Fin n → ZMod p}
    (h₁ : e₁.Eval x) (h₂ : e₂.Eval x) : (e₁ + e₂).Eval x := by
  simp only [Eval] at h₁ h₂ ⊢
  simp [h₁, h₂]

theorem eval_smul (c : ZMod p) {e : LinEq p n} {x : Fin n → ZMod p}
    (h : e.Eval x) : (c • e).Eval x := by
  simp only [Eval] at h ⊢
  simp [h]

theorem eval_sub {e₁ e₂ : LinEq p n} {x : Fin n → ZMod p}
    (h₁ : e₁.Eval x) (h₂ : e₂.Eval x) : (e₁ - e₂).Eval x := by
  simp only [Eval] at h₁ h₂ ⊢
  simp [h₁, h₂]

theorem not_eval_contradiction [Fact p.Prime] (x : Fin n → ZMod p) :
    ¬ (contradiction p n).Eval x := by
  simp [Eval, evalForm, contradiction]

theorem eval_mem_span {S : Set (LinEq p n)} {x : Fin n → ZMod p}
    (hS : ∀ e ∈ S, e.Eval x) {e : LinEq p n} (he : e ∈ Submodule.span (ZMod p) S) :
    e.Eval x := by
  induction he using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact eval_zero x
  | add _ _ _ _ h₁ h₂ => exact eval_add h₁ h₂
  | smul c _ _ h => exact eval_smul c h

theorem boolSat_mem_span {S : Set (LinEq p n)} {x : Fin n → Bool}
    (hS : ∀ e ∈ S, e.BoolSat x) {e : LinEq p n} (he : e ∈ Submodule.span (ZMod p) S) :
    e.BoolSat x :=
  eval_mem_span hS he

@[simp] theorem weight_zero : (0 : LinEq p n).weight = 0 := by
  simp [weight]

theorem weight_add_le (e₁ e₂ : LinEq p n) : (e₁ + e₂).weight ≤ e₁.weight + e₂.weight :=
  TauCeti.hammingNorm_add_le e₁.coeff e₂.coeff

theorem weight_neg (e : LinEq p n) : (-e).weight = e.weight := by
  simp [weight]

theorem weight_sub_le (e₁ e₂ : LinEq p n) : (e₁ - e₂).weight ≤ e₁.weight + e₂.weight := by
  rw [sub_eq_add_neg, ← weight_neg e₂]
  exact weight_add_le e₁ (-e₂)

theorem weight_smul_of_ne_zero [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (e : LinEq p n) :
    (c • e).weight = e.weight := by
  simp only [weight, smul_coeff]
  exact hammingNorm_smul (fun _ _ _ h ↦ mul_left_cancel₀ hc h) e.coeff

theorem weight_smul_le (c : ZMod p) (e : LinEq p n) : (c • e).weight ≤ e.weight := by
  simp only [weight, smul_coeff, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hi ⊢
  intro h0
  exact hi (by simp [h0])

theorem weight_eq_zero_iff (e : LinEq p n) : e.weight = 0 ↔ e.coeff = 0 :=
  hammingNorm_eq_zero

theorem weight_le_n (e : LinEq p n) : e.weight ≤ n := by
  simpa [weight] using hammingNorm_le_card_fintype (x := e.coeff)

end LinEq

/-- A partial Boolean assignment on `Fin n` (`none` means unset). -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

namespace PartialAssign

variable {n : ℕ}

/-- The empty partial assignment. -/
def empty (n : ℕ) : PartialAssign n := fun _ ↦ none

/-- The support `supp(ρ) = {i | ρ i ≠ none}`. -/
def supp (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (ρ i).isSome

/-- A total Boolean assignment `x` agrees with `ρ`. -/
def Agrees (ρ : PartialAssign n) (x : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

/-- `ρ₁` is a sub-assignment of `ρ₂`. -/
def SubAssign (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ i b, ρ₁ i = some b → ρ₂ i = some b

/-- Restrict a total Boolean assignment `x` to a subset of coordinates `S`. -/
def ofFunOn (S : Finset (Fin n)) (x : Fin n → Bool) : PartialAssign n :=
  fun i ↦ if i ∈ S then some (x i) else none

/-- Extend a partial assignment `ρ` by setting coordinate `i` to `b`. -/
def setCoord (ρ : PartialAssign n) (i : Fin n) (b : Bool) : PartialAssign n :=
  Function.update ρ i (some b)

/-- Remove coordinate `i` from the domain of `ρ`. -/
def eraseCoord (ρ : PartialAssign n) (i : Fin n) : PartialAssign n :=
  Function.update ρ i none

@[simp]
theorem empty_apply (n : ℕ) (i : Fin n) : empty n i = none := by rfl

theorem setCoord_apply (ρ : PartialAssign n) (i : Fin n) (b : Bool) (j : Fin n) :
    ρ.setCoord i b j = Function.update ρ i (some b) j := by rfl

theorem eraseCoord_apply (ρ : PartialAssign n) (i : Fin n) (j : Fin n) :
    ρ.eraseCoord i j = Function.update ρ i none j := by rfl

@[simp]
theorem supp_empty : (empty n).supp = ∅ := by
  ext i; simp [supp, empty]

@[simp]
theorem mem_supp_iff (ρ : PartialAssign n) (i : Fin n) :
    i ∈ ρ.supp ↔ (ρ i).isSome = true := by
  simp [supp]

theorem mem_supp_iff_exists (ρ : PartialAssign n) (i : Fin n) :
    i ∈ ρ.supp ↔ ∃ b, ρ i = some b := by
  rw [mem_supp_iff, Option.isSome_iff_exists]

@[simp]
theorem supp_ofFunOn (S : Finset (Fin n)) (x : Fin n → Bool) :
    (ofFunOn S x).supp = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [supp, ofFunOn, hi]

theorem agrees_ofFunOn (S : Finset (Fin n)) (x : Fin n → Bool) :
    (ofFunOn S x).Agrees x := by
  intro i b h
  by_cases hi : i ∈ S
  · simp only [ofFunOn, hi, ↓reduceIte, Option.some.injEq] at h
    exact h
  · simp only [ofFunOn, hi, ↓reduceIte, reduceCtorEq] at h

theorem agrees_empty (x : Fin n → Bool) : (empty n).Agrees x := by
  intro _ _ h; simp [empty] at h

theorem agrees_of_subAssign {ρ₁ ρ₂ : PartialAssign n} {x : Fin n → Bool}
    (hsub : ρ₁.SubAssign ρ₂) (hag : ρ₂.Agrees x) : ρ₁.Agrees x :=
  fun i b h ↦ hag i b (hsub i b h)

theorem supp_subset_of_subAssign {ρ₁ ρ₂ : PartialAssign n} (hsub : ρ₁.SubAssign ρ₂) :
    ρ₁.supp ⊆ ρ₂.supp := by
  intro i hi
  obtain ⟨b, hb⟩ := (mem_supp_iff_exists ρ₁ i).mp hi
  exact (mem_supp_iff_exists ρ₂ i).mpr ⟨b, hsub i b hb⟩

@[simp]
theorem supp_setCoord (ρ : PartialAssign n) (i : Fin n) (b : Bool) :
    (ρ.setCoord i b).supp = insert i ρ.supp := by
  ext j
  rw [mem_supp_iff, Finset.mem_insert, mem_supp_iff]
  by_cases hji : j = i
  · subst hji; simp [setCoord]
  · simp [setCoord, hji]

@[simp]
theorem supp_eraseCoord (ρ : PartialAssign n) (i : Fin n) :
    (ρ.eraseCoord i).supp = ρ.supp.erase i := by
  ext j
  rw [mem_supp_iff, Finset.mem_erase, mem_supp_iff]
  by_cases hji : j = i
  · subst hji; simp [eraseCoord]
  · simp [eraseCoord, hji]

theorem subAssign_eraseCoord (ρ : PartialAssign n) (i : Fin n) :
    (ρ.eraseCoord i).SubAssign ρ := by
  intro j b hj
  by_cases hji : j = i
  · subst hji; simp [eraseCoord] at hj
  · simpa [eraseCoord, hji] using hj

theorem agrees_setCoord {ρ : PartialAssign n} {x : Fin n → Bool} {i : Fin n}
    (hag : ρ.Agrees x) : (ρ.setCoord i (x i)).Agrees x := by
  intro j b hj
  by_cases hji : j = i
  · subst hji
    simp only [setCoord, Function.update_self, Option.some.injEq] at hj
    exact hj
  · exact hag j b (by simpa [setCoord, hji] using hj)

/-- Extend any partial assignment `ρ` with a fallback total assignment `x` off `supp(ρ)`. -/
def extend (ρ : PartialAssign n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ (ρ i).getD (x i)

theorem agrees_iff (ρ : PartialAssign n) (x : Fin n → Bool) :
    ρ.Agrees x ↔ ∀ i b, ρ i = some b → x i = b := Iff.rfl

theorem subAssign_iff (ρ₁ ρ₂ : PartialAssign n) :
    ρ₁.SubAssign ρ₂ ↔ ∀ i b, ρ₁ i = some b → ρ₂ i = some b := Iff.rfl

theorem extend_apply (ρ : PartialAssign n) (x : Fin n → Bool) (i : Fin n) :
    ρ.extend x i = (ρ i).getD (x i) := by rfl

theorem agrees_extend (ρ : PartialAssign n) (x : Fin n → Bool) :
    ρ.Agrees (ρ.extend x) := by
  intro i b hb
  simp [extend, hb]

theorem extend_eq_self_of_agrees {ρ : PartialAssign n} {x : Fin n → Bool} (h : ρ.Agrees x) :
    ρ.extend x = x := by
  funext i
  cases hi : ρ i with
  | none => simp [extend, hi]
  | some b => simp [extend, hi, h i b hi]

end PartialAssign

/-- Linear-form restriction zeroing out coordinates in `ρ.supp`. -/
def formRestrictLin (p : ℕ) {n : ℕ} (ρ : PartialAssign n) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) where
  toFun f i := if (ρ i).isSome then 0 else f i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp]
theorem formRestrictLin_apply {p n : ℕ} (ρ : PartialAssign n) (f : Fin n → ZMod p) (i : Fin n) :
    formRestrictLin p ρ f i = if (ρ i).isSome then 0 else f i := by rfl

/-- Contribution `c * b` (or `0` when unset) of a single coordinate under a partial Boolean
assignment. -/
def evalAssignTerm (p : ℕ) (c : ZMod p) : Option Bool → ZMod p
  | some b => c * boolToZMod p b
  | none => 0

@[simp]
theorem evalAssignTerm_none (p : ℕ) (c : ZMod p) : evalAssignTerm p c none = 0 := by rfl

@[simp]
theorem evalAssignTerm_some (p : ℕ) (c : ZMod p) (b : Bool) :
    evalAssignTerm p c (some b) = c * boolToZMod p b := by rfl

@[simp]
theorem evalAssignTerm_zero (p : ℕ) (o : Option Bool) : evalAssignTerm p 0 o = 0 := by
  cases o <;> simp

namespace LinEq

variable {p n : ℕ}

/-- Restriction `e|_{ρ}` of a linear equation `e` by a partial Boolean assignment `ρ`, as a
`ZMod p`-linear map. -/
def restrictLin (ρ : PartialAssign n) : LinEq p n →ₗ[ZMod p] LinEq p n where
  toFun e :=
    ⟨formRestrictLin p ρ e.coeff,
      e.rhs - ∑ i : Fin n, evalAssignTerm p (e.coeff i) (ρ i)⟩
  map_add' e₁ e₂ := by
    ext i
    · simp only [add_coeff, formRestrictLin_apply, Pi.add_apply]
      split_ifs <;> simp
    · simp only [add_coeff, add_rhs, Pi.add_apply]
      have hsum : (∑ j : Fin n, evalAssignTerm p (e₁.coeff j + e₂.coeff j) (ρ j)) =
          (∑ j : Fin n, evalAssignTerm p (e₁.coeff j) (ρ j)) +
          (∑ j : Fin n, evalAssignTerm p (e₂.coeff j) (ρ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases ρ j <;> simp [add_mul]
      rw [hsum]
      ring
  map_smul' c e := by
    ext i
    · simp only [smul_coeff, formRestrictLin_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · simp only [smul_coeff, smul_rhs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : (∑ j : Fin n, evalAssignTerm p (c * e.coeff j) (ρ j)) =
          c * ∑ j : Fin n, evalAssignTerm p (e.coeff j) (ρ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases ρ j <;> simp [mul_assoc]
      rw [hsum]
      ring

@[simp]
theorem restrictLin_coeff (ρ : PartialAssign n) (e : LinEq p n) (i : Fin n) :
    (restrictLin ρ e).coeff i = if (ρ i).isSome then 0 else e.coeff i := by rfl

theorem restrictLin_rhs (ρ : PartialAssign n) (e : LinEq p n) :
    (restrictLin ρ e).rhs =
      e.rhs - ∑ i : Fin n, evalAssignTerm p (e.coeff i) (ρ i) := by rfl

@[simp]
theorem linearPart_comp_restrictLin (ρ : PartialAssign n) :
    (linearPart p n).comp (restrictLin (p := p) ρ) =
      (formRestrictLin p ρ).comp (linearPart p n) := by rfl

@[simp]
theorem restrictLin_empty (e : LinEq p n) :
    restrictLin (PartialAssign.empty n) e = e := by
  ext i <;> simp [restrictLin_rhs, PartialAssign.empty]

theorem restrictLin_comp_setCoord {ρ : PartialAssign n} {i : Fin n} {b : Bool}
    (h : ρ i = none ∨ ρ i = some b) (e : LinEq p n) :
    restrictLin (PartialAssign.setCoord (PartialAssign.empty n) i b) (restrictLin ρ e) =
      restrictLin (ρ.setCoord i b) e := by
  ext j
  · by_cases hji : j = i
    · subst hji; simp [PartialAssign.setCoord]
    · simp [PartialAssign.setCoord, PartialAssign.empty, hji]
  · simp only [restrictLin_rhs, restrictLin_coeff]
    have h1 : (∑ x : Fin n,
        evalAssignTerm p (if (ρ x).isSome = true then 0 else e.coeff x)
          (PartialAssign.setCoord (PartialAssign.empty n) i b x)) =
        (if (ρ i).isSome = true then 0 else e.coeff i) * boolToZMod p b := by
      rw [Finset.sum_eq_single i]
      · simp [PartialAssign.setCoord]
      · intro j _ hji; simp [PartialAssign.setCoord, PartialAssign.empty, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ x : Fin n, evalAssignTerm p (e.coeff x) (ρ.setCoord i b x)) -
        (∑ x : Fin n, evalAssignTerm p (e.coeff x) (ρ x)) =
        (if (ρ i).isSome = true then 0 else e.coeff i) * boolToZMod p b := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rcases h with hnone | hsome
        · simp [PartialAssign.setCoord, hnone]
        · simp [PartialAssign.setCoord, hsome]
      · intro j _ hji; simp [PartialAssign.setCoord, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1]
    linear_combination h2

theorem restrictLin_eq_self_of_disjoint {ρ : PartialAssign n} {e : LinEq p n}
    (h : ∀ i ∈ ρ.supp, e.coeff i = 0) :
    restrictLin ρ e = e := by
  ext i
  · simp only [restrictLin_coeff]
    split_ifs with hi
    · exact (h i ((PartialAssign.mem_supp_iff ρ i).mpr hi)).symm
    · rfl
  · rw [restrictLin_rhs]
    have hsum : (∑ i : Fin n, evalAssignTerm p (e.coeff i) (ρ i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases hi : ρ i with
      | none => simp
      | some b =>
        have hmem : i ∈ ρ.supp := (PartialAssign.mem_supp_iff_exists ρ i).mpr ⟨b, hi⟩
        simp [h i hmem]
    rw [hsum, sub_zero]

theorem boolSat_restrictLin_iff {ρ : PartialAssign n} {x : Fin n → Bool}
    (h : ρ.Agrees x) (e : LinEq p n) :
    (restrictLin ρ e).BoolSat x ↔ e.BoolSat x := by
  simp only [BoolSat, Eval, evalForm, restrictLin_coeff, restrictLin_rhs]
  have hsplit : ∑ i : Fin n, e.coeff i * boolVec p x i =
      (∑ i : Fin n, (if (ρ i).isSome = true then 0 else e.coeff i) * boolVec p x i) +
      ∑ i : Fin n, evalAssignTerm p (e.coeff i) (ρ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : ρ i with
    | none => simp
    | some b =>
      have hxb : x i = b := h i b hi
      simp [boolVec, hxb]
  rw [hsplit]
  exact eq_sub_iff_add_eq

theorem boolSat_restrictLin_extend_iff (ρ : PartialAssign n) (x : Fin n → Bool) (e : LinEq p n) :
    (restrictLin ρ e).BoolSat x ↔ e.BoolSat (ρ.extend x) := by
  have h1 : (restrictLin ρ e).BoolSat x ↔ (restrictLin ρ e).BoolSat (ρ.extend x) := by
    simp only [BoolSat, Eval, evalForm, restrictLin_coeff]
    have hsum : (∑ i : Fin n, (if (ρ i).isSome = true then 0 else e.coeff i) * boolVec p x i) =
        ∑ i : Fin n, (if (ρ i).isSome = true then 0 else e.coeff i) * boolVec p (ρ.extend x) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hi : ρ i with
      | none => simp [boolVec, PartialAssign.extend, hi]
      | some b => simp
    rw [hsum]
  exact h1.trans (boolSat_restrictLin_iff (ρ.agrees_extend x) e)

theorem weight_restrictLin_le (ρ : PartialAssign n) (e : LinEq p n) :
    (restrictLin ρ e).weight ≤ e.weight := by
  simp only [weight, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictLin_coeff] at hi ⊢
  split_ifs at hi with h
  · exact absurd rfl hi
  · exact hi

theorem weight_le_weight_restrictLin_add_card_supp (ρ : PartialAssign n) (e : LinEq p n) :
    e.weight ≤ (restrictLin ρ e).weight + ρ.supp.card := by
  simp only [weight, hammingNorm, PartialAssign.supp]
  calc (Finset.univ.filter fun i ↦ e.coeff i ≠ 0).card
      ≤ ((Finset.univ.filter fun i ↦ (restrictLin ρ e).coeff i ≠ 0) ∪
          (Finset.univ.filter fun i ↦ (ρ i).isSome = true)).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          restrictLin_coeff]
        by_cases hρ : (ρ i).isSome = true
        · exact Or.inr hρ
        · exact Or.inl (by simp [hρ, hi])
    _ ≤ _ := Finset.card_union_le _ _

theorem restrictLin_eq_zero_iff_coeff_zero_of_boolSat {ρ : PartialAssign n} {x : Fin n → Bool}
    (hag : ρ.Agrees x) {e : LinEq p n} (hsat : e.BoolSat x)
    (hcoeff : (restrictLin ρ e).coeff = 0) :
    restrictLin ρ e = 0 := by
  have hr : (restrictLin ρ e).BoolSat x := (boolSat_restrictLin_iff hag e).mpr hsat
  simp only [BoolSat, Eval, evalForm, hcoeff, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hr
  ext i
  · exact congrFun hcoeff i
  · exact hr.symm

end LinEq

/-- A set of linear equations is satisfiable over `ZMod p`. -/
def FieldSat {p n : ℕ} (S : Set (LinEq p n)) : Prop :=
  ∃ x : Fin n → ZMod p, ∀ e ∈ S, e.Eval x

theorem fieldSat_iff {p n : ℕ} (S : Set (LinEq p n)) :
    FieldSat S ↔ ∃ x : Fin n → ZMod p, ∀ e ∈ S, e.Eval x := Iff.rfl

/-- A set of linear equations is satisfiable over `{0, 1}^n`. -/
def BoolSatSet {p n : ℕ} (S : Set (LinEq p n)) : Prop :=
  ∃ x : Fin n → Bool, ∀ e ∈ S, e.BoolSat x

theorem boolSatSet_iff {p n : ℕ} (S : Set (LinEq p n)) :
    BoolSatSet S ↔ ∃ x : Fin n → Bool, ∀ e ∈ S, e.BoolSat x := Iff.rfl

/-- Semantic entailment `S ⊨ e` over `{0, 1}^n`. -/
def BoolEntails {p n : ℕ} (S : Set (LinEq p n)) (e : LinEq p n) : Prop :=
  ∀ x : Fin n → Bool, (∀ d ∈ S, d.BoolSat x) → e.BoolSat x

theorem boolEntails_iff {p n : ℕ} (S : Set (LinEq p n)) (e : LinEq p n) :
    BoolEntails S e ↔ ∀ x : Fin n → Bool, (∀ d ∈ S, d.BoolSat x) → e.BoolSat x := Iff.rfl

theorem fieldSat_span_iff {p n : ℕ} (S : Set (LinEq p n)) :
    FieldSat (Submodule.span (ZMod p) S : Set (LinEq p n)) ↔ FieldSat S := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e he ↦ hx e (Submodule.subset_span he)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e he ↦ LinEq.eval_mem_span hx he⟩

theorem boolSatSet_span_iff {p n : ℕ} (S : Set (LinEq p n)) :
    BoolSatSet (Submodule.span (ZMod p) S : Set (LinEq p n)) ↔ BoolSatSet S := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e he ↦ hx e (Submodule.subset_span he)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun e he ↦ LinEq.boolSat_mem_span hx he⟩

theorem boolSatSet_map_restrictLin_of_agrees {p n : ℕ}
    {P : Submodule (ZMod p) (LinEq p n)} {ρ : PartialAssign n} {x : Fin n → Bool}
    (hag : ρ.Agrees x) (hsat : ∀ e ∈ P, e.BoolSat x) :
    BoolSatSet ((P.map (LinEq.restrictLin ρ) : Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) :=
  ⟨x, by
    rintro _ ⟨e, he, rfl⟩
    exact (LinEq.boolSat_restrictLin_iff hag e).mpr (hsat e he)⟩

theorem boolSatSet_of_map_restrictLin {p n : ℕ}
    {P : Submodule (ZMod p) (LinEq p n)} {ρ : PartialAssign n}
    (hsat : BoolSatSet ((P.map (LinEq.restrictLin ρ) :
      Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n))) :
    BoolSatSet (P : Set (LinEq p n)) := by
  obtain ⟨x, hx⟩ := hsat
  refine ⟨ρ.extend x, fun e he ↦ ?_⟩
  exact (LinEq.boolSat_restrictLin_extend_iff ρ x e).mp (hx _ ⟨e, he, rfl⟩)

theorem boolEntails_restrictLin {p n : ℕ}
    {P : Submodule (ZMod p) (LinEq p n)} {e : LinEq p n}
    (hent : BoolEntails (P : Set (LinEq p n)) e) (ρ : PartialAssign n) :
    BoolEntails ((P.map (LinEq.restrictLin ρ) :
      Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) (LinEq.restrictLin ρ e) := by
  intro x hx
  rw [LinEq.boolSat_restrictLin_extend_iff]
  refine hent (ρ.extend x) fun d hd ↦ ?_
  exact (LinEq.boolSat_restrictLin_extend_iff ρ x d).mp (hx _ ⟨d, hd, rfl⟩)

/-- A subspace of linear equations over a prime field `ZMod p` has no solution in `(ZMod p)^n` if
and only if it contains the contradictory equation `0 = 1`. -/
theorem not_fieldSat_submodule_iff {p n : ℕ} [Fact p.Prime]
    (P : Submodule (ZMod p) (LinEq p n)) :
    ¬ FieldSat (P : Set (LinEq p n)) ↔ LinEq.contradiction p n ∈ P := by
  constructor
  · intro hunsat
    by_contra hnot
    have hinj : Function.Injective ((LinEq.linearPart p n).domRestrict P) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨e, he⟩ he0
      ext1
      change e = 0
      have hcoeff : e.coeff = 0 := he0
      by_cases hrhs : e.rhs = 0
      · exact LinEq.ext hcoeff hrhs
      · exfalso
        have hmem : e.rhs⁻¹ • e ∈ P := P.smul_mem e.rhs⁻¹ he
        have heq : e.rhs⁻¹ • e = LinEq.contradiction p n := by
          ext i
          · simp [hcoeff]
          · simp [inv_mul_cancel₀ hrhs]
        exact hnot (heq ▸ hmem)
    let Q := P.map (LinEq.linearPart p n)
    let iso : P ≃ₗ[ZMod p] Q :=
      LinearEquiv.ofInjective ((LinEq.linearPart p n).domRestrict P) hinj ≪≫ₗ
        LinearEquiv.ofEq _ _ (by ext v; simp [Q])
    let φ : Q →ₗ[ZMod p] ZMod p := ((LinEq.rhsPart p n).domRestrict P).comp iso.symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := φ.exists_extend
    refine hunsat ⟨fun i ↦ ψ (Pi.single i 1), fun e he ↦ ?_⟩
    have hvec : e.coeff = ∑ i : Fin n, e.coeff i • Pi.single i (1 : ZMod p) := by
      funext j
      simp [Pi.single_apply]
    have heval : e.evalForm (fun i ↦ ψ (Pi.single i 1)) = ψ e.coeff := by
      conv_rhs => rw [hvec, map_sum]
      simp [LinEq.evalForm, map_smul, smul_eq_mul]
    have hq : e.coeff ∈ Q := ⟨e, he, rfl⟩
    have hψq : ψ e.coeff = φ ⟨e.coeff, hq⟩ := by
      simpa using LinearMap.congr_fun hψ ⟨e.coeff, hq⟩
    have hiso : iso ⟨e, he⟩ = ⟨e.coeff, hq⟩ := by
      ext i; rfl
    have hiso_symm : iso.symm ⟨e.coeff, hq⟩ = ⟨e, he⟩ := by
      rw [← hiso, iso.symm_apply_apply]
    change e.evalForm (fun i ↦ ψ (Pi.single i 1)) = e.rhs
    rw [heval, hψq]
    simp [φ, hiso_symm]
  · rintro hmem ⟨x, hx⟩
    exact LinEq.not_eval_contradiction x (hx _ hmem)

/-- The low-weight subspace `[P]_{ω ≤ τ}` generated by equations in `P` of weight at most `τ`. -/
def shortSubspace {p n : ℕ} (P : Submodule (ZMod p) (LinEq p n)) (τ : ℕ) :
    Submodule (ZMod p) (LinEq p n) :=
  Submodule.span (ZMod p) {e ∈ P | e.weight ≤ τ}

theorem shortSubspace_eq_span {p n : ℕ} (P : Submodule (ZMod p) (LinEq p n)) (τ : ℕ) :
    shortSubspace P τ = Submodule.span (ZMod p) {e ∈ P | e.weight ≤ τ} := by rfl

theorem shortSubspace_le {p n : ℕ} (P : Submodule (ZMod p) (LinEq p n)) (τ : ℕ) :
    shortSubspace P τ ≤ P :=
  Submodule.span_le.mpr fun _ he ↦ he.1

theorem mem_shortSubspace_of_weight_le {p n : ℕ} {P : Submodule (ZMod p) (LinEq p n)} {τ : ℕ}
    {e : LinEq p n} (he : e ∈ P) (hw : e.weight ≤ τ) : e ∈ shortSubspace P τ :=
  Submodule.subset_span ⟨he, hw⟩

@[gcongr]
theorem shortSubspace_mono {p n : ℕ} {P Q : Submodule (ZMod p) (LinEq p n)} {τ₁ τ₂ : ℕ}
    (hPQ : P ≤ Q) (hτ : τ₁ ≤ τ₂) : shortSubspace P τ₁ ≤ shortSubspace Q τ₂ :=
  Submodule.span_mono fun _ ⟨he, hw⟩ ↦ ⟨hPQ he, hw.trans hτ⟩

/-- Every nonzero equation in `P` has weight at least `d` (`ω(P) ≥ d`). -/
def HasMinWeight {p n : ℕ} (P : Submodule (ZMod p) (LinEq p n)) (d : ℕ) : Prop :=
  ∀ e ∈ P, e ≠ 0 → d ≤ e.weight

theorem hasMinWeight_iff {p n : ℕ} (P : Submodule (ZMod p) (LinEq p n)) (d : ℕ) :
    HasMinWeight P d ↔ ∀ e ∈ P, e ≠ 0 → d ≤ e.weight := Iff.rfl

theorem HasMinWeight.le_weight {p n : ℕ} {P : Submodule (ZMod p) (LinEq p n)} {d : ℕ}
    (hP : HasMinWeight P d) {e : LinEq p n} (he : e ∈ P) (hne : e ≠ 0) : d ≤ e.weight :=
  hP e he hne

theorem HasMinWeight.mono {p n : ℕ} {P Q : Submodule (ZMod p) (LinEq p n)} {d₁ d₂ : ℕ}
    (hQ : HasMinWeight Q d₂) (hPQ : P ≤ Q) (hd : d₁ ≤ d₂) : HasMinWeight P d₁ :=
  fun e he hne ↦ hd.trans (hQ e (hPQ he) hne)

theorem HasMinWeight.fieldSat {p n : ℕ} [Fact p.Prime]
    {P : Submodule (ZMod p) (LinEq p n)} {d : ℕ} (hP : HasMinWeight P d) (hd : 1 ≤ d) :
    FieldSat (P : Set (LinEq p n)) := by
  by_contra hunsat
  have hmem := (not_fieldSat_submodule_iff P).mp hunsat
  have hne : LinEq.contradiction p n ≠ 0 := by
    intro h0
    have := congrArg LinEq.rhs h0
    simp [LinEq.contradiction] at this
  have hw := hP _ hmem hne
  simp [LinEq.weight, LinEq.contradiction] at hw
  omega

theorem HasMinWeight.linearPart_injOn {p n : ℕ}
    {P : Submodule (ZMod p) (LinEq p n)} {d : ℕ} (hP : HasMinWeight P d) (hd : 1 ≤ d) :
    Function.Injective ((LinEq.linearPart p n).domRestrict P) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨e, he⟩ h0
  ext1
  change e = 0
  by_contra hne
  have hw := hP e he hne
  have hz : e.weight = 0 := (LinEq.weight_eq_zero_iff e).mpr h0
  omega

/-- The subspace of linear equations spanned by the rows of `A * x = b`. -/
def systemSpace {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p) :
    Submodule (ZMod p) (LinEq p n) :=
  Submodule.span (ZMod p) (Set.range fun i : Fin k ↦ LinEq.mk (A i) (b i))

theorem systemSpace_eq_span {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p) :
    systemSpace A b = Submodule.span (ZMod p) (Set.range fun i : Fin k ↦ LinEq.mk (A i) (b i)) :=
  by rfl

theorem mem_systemSpace_iff {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p))
    (b : Fin k → ZMod p) (e : LinEq p n) :
    e ∈ systemSpace A b ↔ ∃ y : Fin k → ZMod p, y ᵥ* A = e.coeff ∧ y ⬝ᵥ b = e.rhs := by
  let L : (Fin k → ZMod p) →ₗ[ZMod p] LinEq p n :=
    { toFun y := ⟨y ᵥ* A, y ⬝ᵥ b⟩
      map_add' y₁ y₂ := by ext i <;> simp [Matrix.add_vecMul, add_dotProduct]
      map_smul' c y := by ext i <;> simp [Matrix.smul_vecMul, smul_dotProduct] }
  have hrange : LinearMap.range L = systemSpace A b := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : L y = ∑ i : Fin k, y i • LinEq.mk (A i) (b i) := by
        ext j
        · simp [L, Matrix.vecMul, dotProduct, Finset.sum_apply]
        · simp [L, dotProduct]
      rw [hy]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [systemSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      · simp [L, dotProduct, Pi.single_apply]
      · simp [L, dotProduct, Pi.single_apply]
  rw [← hrange, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, congrArg LinEq.coeff hy, congrArg LinEq.rhs hy⟩
  · rintro ⟨y, h1, h2⟩; exact ⟨y, LinEq.ext h1 h2⟩

theorem map_linearPart_systemSpace {p k n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p) :
    (systemSpace A b).map (LinEq.linearPart p n) = A.generatedBy := by
  ext v
  rw [Matrix.generatedBy_def]
  simp only [Submodule.mem_map, mem_systemSpace_iff, LinearMap.mem_range,
    Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨e, ⟨y, hy1, _⟩, rfl⟩
    exact ⟨y, hy1⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y ᵥ* A, y ⬝ᵥ b⟩, ⟨y, rfl, rfl⟩, rfl⟩

theorem boolSatSet_systemSpace_iff {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p))
    (b : Fin k → ZMod p) :
    BoolSatSet (systemSpace A b : Set (LinEq p n)) ↔
      ∃ x : Fin n → Bool, A *ᵥ boolVec p x = b := by
  rw [systemSpace, boolSatSet_span_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun i ↦ ?_⟩
    simpa [LinEq.BoolSat, LinEq.Eval, LinEq.evalForm, Matrix.mulVec, dotProduct] using
      hx ⟨A i, b i⟩ ⟨i, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa [LinEq.BoolSat, LinEq.Eval, LinEq.evalForm, Matrix.mulVec, dotProduct] using
      congrFun hx i

/-- Minimum code distance lower bound `d_A = min_{y ≠ 0} ω(y · A) ≥ d`. -/
def HasMatrixMinDist {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (d : ℕ) : Prop :=
  ∀ y : Fin k → ZMod p, y ≠ 0 → d ≤ hammingNorm (y ᵥ* A)

theorem hasMatrixMinDist_iff {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (d : ℕ) :
    HasMatrixMinDist A d ↔ ∀ y : Fin k → ZMod p, y ≠ 0 → d ≤ hammingNorm (y ᵥ* A) := Iff.rfl

theorem HasMatrixMinDist.le_hammingNorm {p k n : ℕ} {A : Matrix (Fin k) (Fin n) (ZMod p)} {d : ℕ}
    (hA : HasMatrixMinDist A d) {y : Fin k → ZMod p} (hy : y ≠ 0) :
    d ≤ hammingNorm (y ᵥ* A) :=
  hA y hy

theorem HasMatrixMinDist.linearIndependent_rows {p k n : ℕ}
    {A : Matrix (Fin k) (Fin n) (ZMod p)} {d : ℕ} (hA : HasMatrixMinDist A d) (hd : 1 ≤ d) :
    LinearIndependent (ZMod p) A.row := by
  rw [Fintype.linearIndependent_iff]
  intro y hy
  by_contra hne
  have hy_ne : y ≠ 0 := fun h0 ↦ hne (fun i ↦ congrFun h0 i)
  have h0 : y ᵥ* A = 0 := by
    funext j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using congrFun hy j
  have hge := hA y hy_ne
  rw [h0, hammingNorm_zero] at hge
  omega

theorem HasMatrixMinDist.hasMinWeight_systemSpace {p k n : ℕ}
    {A : Matrix (Fin k) (Fin n) (ZMod p)} (b : Fin k → ZMod p) {d : ℕ}
    (hA : HasMatrixMinDist A d) :
    HasMinWeight (systemSpace A b) d := by
  intro e he hne
  obtain ⟨y, hy1, hy2⟩ := (mem_systemSpace_iff A b e).mp he
  have hyne : y ≠ 0 := by
    intro h0
    apply hne
    ext j
    · simp [← hy1, h0]
    · simp [← hy2, h0]
  rw [LinEq.weight, ← hy1]
  exact hA y hyne

theorem HasMatrixMinDist.le_hammingMinDist {p k n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin k) (Fin n) (ZMod p)} {d : ℕ} (hA : HasMatrixMinDist A d)
    (hk : 1 ≤ k) (hd : 1 ≤ d) :
    d ≤ (A.generatedBy : Set (Fin n → ZMod p)).hammingMinDist := by
  have hli := hA.linearIndependent_rows hd
  have hne_bot : A.generatedBy.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have h0 : A.generatedBy = ⊥ := by
      ext x
      change x ∈ A.generatedBy.toAddSubgroup ↔ x ∈ (⊥ : LinearCode (ZMod p) (Fin n))
      rw [hbot, AddSubgroup.mem_bot, Submodule.mem_bot]
    have hdim : Module.finrank (ZMod p) A.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]
    rw [h0, finrank_bot] at hdim
    omega
  refine (Set.le_hammingMinDist_iff_hammingNorm (E := A.generatedBy.toAddSubgroup) hne_bot).mpr ?_
  rintro x hx hx0
  rw [Matrix.generatedBy_def] at hx
  obtain ⟨y, rfl⟩ := hx
  have hy0 : y ≠ 0 := fun h ↦ hx0 (by simp [h])
  exact hA y hy0

/-- An error-correcting code instance `(A, b) ∈ ECC_{n, k, d}` over `ZMod p` (Section 4):
`A` is a `k × n` generator matrix of a code of minimum distance at least `d`, and `A x = b` has
no solution in `{0, 1}^n`. -/
@[ext]
structure ECCInstance (p n k d : ℕ) where
  /-- The `k × n` generator matrix `A`. -/
  mat : Matrix (Fin k) (Fin n) (ZMod p)
  /-- The target vector `b ∈ (ZMod p)^k`. -/
  rhs : Fin k → ZMod p
  /-- Minimum code distance `d_A ≥ d`. -/
  minDist : HasMatrixMinDist mat d
  /-- The system `A x = b` is 0-1 unsatisfiable. -/
  boolUnsat : ¬ BoolSatSet (systemSpace mat rhs : Set (LinEq p n))

/-- Projection of a linear form onto a subset of coordinates `I ⊆ Fin n`. -/
def coordRestrictLin (p : ℕ) {n : ℕ} (I : Finset (Fin n)) :
    (Fin n → ZMod p) →ₗ[ZMod p] (I → ZMod p) where
  toFun f i := f i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordRestrictLin_apply {p n : ℕ} (I : Finset (Fin n)) (f : Fin n → ZMod p) (i : I) :
    coordRestrictLin p I f i = f i.1 := by rfl

/-- A linear system `G` depends on every variable in `I`: for each `i ∈ I`, some equation in `G`
has nonzero `i`-th coefficient. -/
def DependsOn {p n : ℕ} (G : Submodule (ZMod p) (LinEq p n)) (I : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∃ e ∈ G, e.coeff i ≠ 0

theorem dependsOn_iff {p n : ℕ} (G : Submodule (ZMod p) (LinEq p n)) (I : Finset (Fin n)) :
    DependsOn G I ↔ ∀ i ∈ I, ∃ e ∈ G, e.coeff i ≠ 0 := Iff.rfl

/-- `(s, r)`-robustness of an instance `(A, b)` (Section 4, Definition `\ref{sub}`): for every
partial Boolean assignment `ρ` with `|supp(ρ)| = s` and every subsystem `G ≤ ⟨A x = b⟩` such that
`G|_{ρ}` is 0-1 unsatisfiable and `G` depends on all variables in `supp(ρ)`, the restriction of
`G`'s linear forms to `supp(ρ)` has dimension at least `r`. -/
def IsRobust (p : ℕ) {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p)
    (s r : ℕ) : Prop :=
  ∀ (ρ : PartialAssign n) (G : Submodule (ZMod p) (LinEq p n)),
    ρ.supp.card = s →
    G ≤ systemSpace A b →
    ¬ BoolSatSet ((G.map (LinEq.restrictLin ρ) :
      Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) →
    DependsOn G ρ.supp →
    r ≤ Module.finrank (ZMod p)
      ((G.map (LinEq.linearPart p n)).map (coordRestrictLin p ρ.supp))

theorem isRobust_iff (p : ℕ) {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p)
    (s r : ℕ) :
    IsRobust p A b s r ↔
      ∀ (ρ : PartialAssign n) (G : Submodule (ZMod p) (LinEq p n)),
        ρ.supp.card = s →
        G ≤ systemSpace A b →
        ¬ BoolSatSet ((G.map (LinEq.restrictLin ρ) :
          Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) →
        DependsOn G ρ.supp →
        r ≤ Module.finrank (ZMod p)
          ((G.map (LinEq.linearPart p n)).map (coordRestrictLin p ρ.supp)) := Iff.rfl

/-- Optimal code rate property (Section 4, `gacr.tex:647`): for every subset `I ⊆ Fin n`, the
column submatrix `A_I` has rank at least `(log_2 p)⁻¹ * |I|`. -/
def IsOptimalCodeRate (p : ℕ) [Fact p.Prime] {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) :
    Prop :=
  ∀ I : Finset (Fin n),
    (Real.log 2 / Real.log p) * (I.card : ℝ) ≤
      (Module.finrank (ZMod p) (A.generatedBy.map (coordRestrictLin p I)) : ℝ)

theorem isOptimalCodeRate_iff (p : ℕ) [Fact p.Prime] {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) (ZMod p)) :
    IsOptimalCodeRate p A ↔
      ∀ I : Finset (Fin n),
        (Real.log 2 / Real.log p) * (I.card : ℝ) ≤
          (Module.finrank (ZMod p) (A.generatedBy.map (coordRestrictLin p I)) : ℝ) := Iff.rfl

/-- Conjecture `\ref{robuConj}` (`gacr.tex:642-644`): for every constant `C > 0` and every `N`,
there exist `n ≥ N` and an instance `(A, b) ∈ ECC_{n, k, d}` that is `(s, r)`-robust with
`s < d / 2` and `r ≥ C * log n` (formalizing `r = ω(log n)` for infinitely many `n`). -/
def RobustnessConjecture (p : ℕ) : Prop :=
  ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, ∃ k d s r : ℕ, ∃ inst : ECCInstance p n k d,
    2 * s < d ∧ C * Real.log (n : ℝ) ≤ (r : ℝ) ∧ IsRobust p inst.mat inst.rhs s r

theorem robustnessConjecture_iff (p : ℕ) :
    RobustnessConjecture p ↔
      ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, ∃ k d s r : ℕ, ∃ inst : ECCInstance p n k d,
        2 * s < d ∧ C * Real.log (n : ℝ) ≤ (r : ℝ) ∧ IsRobust p inst.mat inst.rhs s r := Iff.rfl

/-- Conjecture `\ref{robuConjSimpler}` (`gacr.tex:667-671`): for some `ε < (log_2 p)⁻¹` and
every `C > 0` and `N`, there exist `n ≥ N`, `s ≥ C * log n`, and an optimal code rate instance
`(A, b) ∈ ECC_{n, k, d}` with `s < d / 2` such that every 0-1 unsatisfiable subsystem of
`(A x = b)|_{ρ}` (for `|supp(ρ)| = s`) has dimension at least `k - ε * s`. -/
def SimplerRobustnessConjecture (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ ε : ℝ, ε < Real.log 2 / Real.log p ∧
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, ∃ k d s : ℕ, ∃ inst : ECCInstance p n k d,
      IsOptimalCodeRate p inst.mat ∧
      2 * s < d ∧
      C * Real.log (n : ℝ) ≤ (s : ℝ) ∧
      ∀ (ρ : PartialAssign n) (B : Submodule (ZMod p) (LinEq p n)),
        ρ.supp.card = s →
        B ≤ (systemSpace inst.mat inst.rhs).map (LinEq.restrictLin ρ) →
        ¬ BoolSatSet (B : Set (LinEq p n)) →
        (k : ℝ) - ε * (s : ℝ) ≤ (Module.finrank (ZMod p) B : ℝ)

theorem simplerRobustnessConjecture_iff (p : ℕ) [Fact p.Prime] :
    SimplerRobustnessConjecture p ↔
      ∃ ε : ℝ, ε < Real.log 2 / Real.log p ∧
        ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, ∃ k d s : ℕ, ∃ inst : ECCInstance p n k d,
          IsOptimalCodeRate p inst.mat ∧
          2 * s < d ∧
          C * Real.log (n : ℝ) ≤ (s : ℝ) ∧
          ∀ (ρ : PartialAssign n) (B : Submodule (ZMod p) (LinEq p n)),
            ρ.supp.card = s →
            B ≤ (systemSpace inst.mat inst.rhs).map (LinEq.restrictLin ρ) →
            ¬ BoolSatSet (B : Set (LinEq p n)) →
            (k : ℝ) - ε * (s : ℝ) ≤ (Module.finrank (ZMod p) B : ℝ) := Iff.rfl

end Papers.arxiv_2202_08214
