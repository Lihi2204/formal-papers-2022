module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Mode Systems, Tensors, and Socketed Multilinear Maps (§2.1–§2.2)

This module formalizes Sections 2.1 and 2.2 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Indexed mode systems, tensors, flattenings, and Kronecker powers** (`Position`, `ModeTensor`,
  `modeVolume`, `basisTensor`, `flatten`, `kroneckerTensor`, `tensorPow`).
* **Socketed multilinear maps** (`SocketedMap`), their fine-grained and coarse tensors (`hatTensor`,
  `coarseTensor`), socket accessors and equivalences (`Socket`, `socketIn`, `socketOut`,
  `socketPos`, `socketPosInEquiv`, `socketPosOutEquiv`), multilinear form conversion (`toForm`), and
  Kronecker powers (`kronPow`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators

/-! ### Section 2.1: Indexed modes, positions, and tensors -/

/-- A position with respect to a set of indexed modes `E` with index sets `J`. -/
abbrev Position (E : Type u) (J : E → Type u) : Type u :=
  ∀ e : E, J e

/-- A tensor with respect to indexed modes `(E, J)` over `F`. -/
abbrev ModeTensor (F : Type*) (E : Type u) (J : E → Type u) : Type _ :=
  Position E J → F

/-- The volume `|J(E)| = ∏_{e ∈ E} |J(e)|` of a set of indexed modes. -/
def modeVolume (E : Type u) (J : E → Type u) [Fintype E] [∀ e, Fintype (J e)] : ℕ :=
  ∏ e : E, Fintype.card (J e)

/-- The cardinality of the set of positions equals the mode volume. -/
theorem card_position_eq_modeVolume (E : Type u) (J : E → Type u) [Fintype E] [DecidableEq E]
    [∀ e, Fintype (J e)] :
    Fintype.card (Position E J) = modeVolume E J :=
  Fintype.card_pi

/-- The mode volume is positive when every mode has a nonempty index set. -/
theorem modeVolume_pos (E : Type u) (J : E → Type u) [Fintype E] [∀ e, Fintype (J e)]
    [∀ e, Nonempty (J e)] :
    0 < modeVolume E J :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Fintype.card_ne_zero)

/-- The mode volume of an empty set of modes is `1`. -/
@[simp]
theorem modeVolume_of_isEmpty (E : Type u) (J : E → Type u) [Fintype E] [IsEmpty E]
    [∀ e, Fintype (J e)] :
    modeVolume E J = 1 := by
  simp [modeVolume]

/-- Standard basis tensor `e^{(j)}` with `1` at position `j` and `0` elsewhere. -/
def basisTensor {F : Type*} [Zero F] [One F] {E : Type u} {J : E → Type u}
    [DecidableEq (Position E J)] (j : Position E J) : ModeTensor F E J :=
  fun x => if x = j then 1 else 0

/-- Evaluating a standard basis tensor at its own position yields `1`. -/
@[simp]
theorem basisTensor_self {F : Type*} [Zero F] [One F] {E : Type u} {J : E → Type u}
    [DecidableEq (Position E J)] (j : Position E J) :
    (basisTensor j : ModeTensor F E J) j = 1 := by
  simp [basisTensor]

/-- Evaluating a standard basis tensor at a distinct position yields `0`. -/
theorem basisTensor_ne {F : Type*} [Zero F] [One F] {E : Type u} {J : E → Type u}
    [DecidableEq (Position E J)] {j x : Position E J} (h : x ≠ j) :
    (basisTensor j : ModeTensor F E J) x = 0 := by
  simp [basisTensor, h]

/-- Expanding any tensor in the standard basis. -/
theorem modeTensor_eq_sum_basis {F : Type*} [Semiring F] {E : Type u} {J : E → Type u}
    [Fintype E] [DecidableEq E] [∀ e, Fintype (J e)] [DecidableEq (Position E J)]
    (T : ModeTensor F E J) :
    T = ∑ j : Position E J, T j • basisTensor j := by
  funext x
  simp [basisTensor, Finset.sum_apply]

/-- Flattening of a tensor `T : ModeTensor F E J` along a bipartition `E₁ ⊕ E₂ ≃ E`. -/
def flatten {F : Type*} {E E₁ E₂ : Type u} {J : E → Type u} (e : E₁ ⊕ E₂ ≃ E)
    (T : ModeTensor F E J) :
    Matrix (Position E₁ (fun a => J (e (.inl a))))
      (Position E₂ (fun b => J (e (.inr b)))) F :=
  Matrix.of fun j₁ j₂ =>
    T fun x => match h : e.symm x with
      | .inl a => cast (congrArg J (by simpa using (congrArg e h).symm)) (j₁ a)
      | .inr b => cast (congrArg J (by simpa using (congrArg e h).symm)) (j₂ b)

/-- Kronecker product `S ⊗ T` of two tensors sharing mode type `E` (indices `J₁ e × J₂ e`). -/
def kroneckerTensor {F : Type*} [Mul F] {E : Type u} {J₁ J₂ : E → Type u}
    (S : ModeTensor F E J₁) (T : ModeTensor F E J₂) :
    ModeTensor F E (fun e => J₁ e × J₂ e) :=
  fun x => S (fun e => (x e).1) * T (fun e => (x e).2)

/-- `k`-fold Kronecker power `T^{\otimes k}` of a tensor over modes `E` (indices `Fin k → J e`). -/
def tensorPow {F : Type*} [CommMonoid F] {E : Type u} {J : E → Type u}
    (T : ModeTensor F E J) (k : ℕ) :
    ModeTensor F E (fun e => Fin k → J e) :=
  fun x => ∏ r : Fin k, T (fun e => x e r)

/-! ### Section 2.2: Multilinear maps with fine-grained sockets -/

/-- A multilinear map `A : ∏_{k : Fin arity} F^{J(E_k)} → F^{J(E')}` equipped with its
fine-grained input sockets `E_k` (`inModes k`, nonempty) and output socket `E'` (`outModes`, empty
iff `A` is a multilinear form). -/
structure SocketedMap (F : Type*) [CommSemiring F] where
  /-- Number `ℓ` of input sockets. -/
  arity : ℕ
  /-- At least one input socket (`ℓ ≥ 1`). -/
  arity_pos : 0 < arity
  /-- Fine-grained mode sets for the `ℓ` input sockets. -/
  inModes : Fin arity → Type u
  /-- Finiteness of each input socket's mode set. -/
  fintypeInModes : ∀ k, Fintype (inModes k)
  /-- Decidable equality on each input socket's mode set. -/
  decEqInModes : ∀ k, DecidableEq (inModes k)
  /-- Every input socket is nonempty. -/
  nonemptyInModes : ∀ k, Nonempty (inModes k)
  /-- Fine-grained mode set for the output socket (empty iff `A` is a form). -/
  outModes : Type u
  /-- Finiteness of the output socket's mode set. -/
  fintypeOutModes : Fintype outModes
  /-- Decidable equality on the output socket's mode set. -/
  decEqOutModes : DecidableEq outModes
  /-- Index set `J(e)` for each input mode `e`. -/
  inIdx : ∀ k, inModes k → Type u
  /-- Finiteness of each input index set. -/
  fintypeInIdx : ∀ k e, Fintype (inIdx k e)
  /-- Decidable equality on each input index set. -/
  decEqInIdx : ∀ k e, DecidableEq (inIdx k e)
  /-- Nonemptiness of each input index set. -/
  nonemptyInIdx : ∀ k e, Nonempty (inIdx k e)
  /-- Index set `J(e)` for each output mode `e`. -/
  outIdx : outModes → Type u
  /-- Finiteness of each output index set. -/
  fintypeOutIdx : ∀ e, Fintype (outIdx e)
  /-- Decidable equality on each output index set. -/
  decEqOutIdx : ∀ e, DecidableEq (outIdx e)
  /-- Nonemptiness of each output index set. -/
  nonemptyOutIdx : ∀ e, Nonempty (outIdx e)
  /-- The underlying `ℓ`-linear map. -/
  map : MultilinearMap (RingHom.id F) (fun k : Fin arity => ModeTensor F (inModes k) (inIdx k))
    (ModeTensor F outModes outIdx)

namespace SocketedMap

variable {F : Type*} [CommSemiring F]

/-- Finiteness of input modes for socket `k`. -/
scoped instance instFintypeInModes (A : SocketedMap.{u} F) (k : Fin A.arity) :
    Fintype (A.inModes k) := A.fintypeInModes k

/-- Decidable equality on input modes for socket `k`. -/
scoped instance instDecEqInModes (A : SocketedMap.{u} F) (k : Fin A.arity) :
    DecidableEq (A.inModes k) := A.decEqInModes k

/-- Nonemptiness of input modes for socket `k`. -/
scoped instance instNonemptyInModes (A : SocketedMap.{u} F) (k : Fin A.arity) :
    Nonempty (A.inModes k) := A.nonemptyInModes k

/-- Finiteness of output modes of `A`. -/
scoped instance instFintypeOutModes (A : SocketedMap.{u} F) :
    Fintype A.outModes := A.fintypeOutModes

/-- Decidable equality on output modes of `A`. -/
scoped instance instDecEqOutModes (A : SocketedMap.{u} F) :
    DecidableEq A.outModes := A.decEqOutModes

/-- Finiteness of the index set of an input mode. -/
scoped instance instFintypeInIdx (A : SocketedMap.{u} F) (k : Fin A.arity) (e : A.inModes k) :
    Fintype (A.inIdx k e) := A.fintypeInIdx k e

/-- Decidable equality on the index set of an input mode. -/
scoped instance instDecEqInIdx (A : SocketedMap.{u} F) (k : Fin A.arity) (e : A.inModes k) :
    DecidableEq (A.inIdx k e) := A.decEqInIdx k e

/-- Nonemptiness of the index set of an input mode. -/
scoped instance instNonemptyInIdx (A : SocketedMap.{u} F) (k : Fin A.arity) (e : A.inModes k) :
    Nonempty (A.inIdx k e) := A.nonemptyInIdx k e

/-- Finiteness of the index set of an output mode. -/
scoped instance instFintypeOutIdx (A : SocketedMap.{u} F) (e : A.outModes) :
    Fintype (A.outIdx e) := A.fintypeOutIdx e

/-- Decidable equality on the index set of an output mode. -/
scoped instance instDecEqOutIdx (A : SocketedMap.{u} F) (e : A.outModes) :
    DecidableEq (A.outIdx e) := A.decEqOutIdx e

/-- Nonemptiness of the index set of an output mode. -/
scoped instance instNonemptyOutIdx (A : SocketedMap.{u} F) (e : A.outModes) :
    Nonempty (A.outIdx e) := A.nonemptyOutIdx e

/-- A socketed multilinear map is a multilinear form iff its output socket is empty. -/
@[expose] def IsForm (A : SocketedMap.{u} F) : Prop :=
  IsEmpty A.outModes

/-- Characterization of `SocketedMap.IsForm`. -/
theorem isForm_iff (A : SocketedMap.{u} F) : A.IsForm ↔ IsEmpty A.outModes := Iff.rfl

/-- Disjoint union of all fine-grained input and output modes of `A`. -/
abbrev AllModes (A : SocketedMap.{u} F) : Type u :=
  (Σ k : Fin A.arity, A.inModes k) ⊕ A.outModes

/-- Index sets on all fine-grained modes of `A`. -/
abbrev allIdx (A : SocketedMap.{u} F) : A.AllModes → Type u
  | .inl ⟨k, e⟩ => A.inIdx k e
  | .inr e => A.outIdx e

/-- Index set of an input mode under `allIdx`. -/
theorem allIdx_inl (A : SocketedMap.{u} F) (k : Fin A.arity) (e : A.inModes k) :
    A.allIdx (.inl ⟨k, e⟩) = A.inIdx k e := rfl

/-- Index set of an output mode under `allIdx`. -/
theorem allIdx_inr (A : SocketedMap.{u} F) (e : A.outModes) :
    A.allIdx (.inr e) = A.outIdx e := rfl

/-- Finiteness of index sets across all fine-grained modes of `A`. -/
scoped instance instFintypeAllIdx (A : SocketedMap.{u} F) (e : A.AllModes) :
    Fintype (A.allIdx e) :=
  match e with
  | .inl ⟨k, e⟩ => A.fintypeInIdx k e
  | .inr e => A.fintypeOutIdx e

/-- Decidable equality on index sets across all fine-grained modes of `A`. -/
scoped instance instDecEqAllIdx (A : SocketedMap.{u} F) (e : A.AllModes) :
    DecidableEq (A.allIdx e) :=
  match e with
  | .inl ⟨k, e⟩ => A.decEqInIdx k e
  | .inr e => A.decEqOutIdx e

/-- Nonemptiness of index sets across all fine-grained modes of `A`. -/
scoped instance instNonemptyAllIdx (A : SocketedMap.{u} F) (e : A.AllModes) :
    Nonempty (A.allIdx e) :=
  match e with
  | .inl ⟨k, e⟩ => A.nonemptyInIdx k e
  | .inr e => A.nonemptyOutIdx e

/-- Combine positions for every input socket and the output socket into a position on `A.AllModes`.
-/
@[expose] def combinePos (A : SocketedMap.{u} F)
    (j : ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k))
    (j' : Position A.outModes A.outIdx) : Position A.AllModes A.allIdx
  | .inl ⟨k, e⟩ => j k e
  | .inr e => j' e

/-- Value of `SocketedMap.combinePos` on an input mode. -/
@[simp]
theorem combinePos_inl (A : SocketedMap.{u} F)
    (j : ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k))
    (j' : Position A.outModes A.outIdx) (k : Fin A.arity) (e : A.inModes k) :
    A.combinePos j j' (.inl ⟨k, e⟩) = j k e := rfl

/-- Value of `SocketedMap.combinePos` on an output mode. -/
@[simp]
theorem combinePos_inr (A : SocketedMap.{u} F)
    (j : ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k))
    (j' : Position A.outModes A.outIdx) (e : A.outModes) :
    A.combinePos j j' (.inr e) = j' e := rfl

/-- The fine-grained tensor `\hat{T}(A)` indexed by `J(E₁ ∪ ... ∪ E_ℓ ∪ E')`. -/
def hatTensor (A : SocketedMap.{u} F) : ModeTensor F A.AllModes A.allIdx :=
  fun x =>
    A.map (fun k => basisTensor (fun e => x (.inl ⟨k, e⟩))) (fun e => x (.inr e))

/-- Evaluation formula for `hatTensor`. -/
theorem hatTensor_eq_map_basis (A : SocketedMap.{u} F) (x : Position A.AllModes A.allIdx) :
    A.hatTensor x =
      A.map (fun k => basisTensor (fun e => x (.inl ⟨k, e⟩))) (fun e => x (.inr e)) := by
  rw [hatTensor]

/-- The index set of sockets of `A`: input sockets `some k` (`k : Fin A.arity`) together with the
output socket `none` precisely when `A.outModes` is nonempty. -/
@[expose] def Socket (A : SocketedMap.{u} F) : Type :=
  { o : Option (Fin A.arity) // o.isSome ∨ Nonempty A.outModes }

/-- Finiteness of `A.Socket`. -/
noncomputable scoped instance instFintypeSocket (A : SocketedMap.{u} F) : Fintype A.Socket := by
  classical
  exact Subtype.fintype _

/-- Decidable equality on `A.Socket`. -/
scoped instance instDecEqSocket (A : SocketedMap.{u} F) : DecidableEq A.Socket :=
  inferInstanceAs (DecidableEq { o : Option (Fin A.arity) // o.isSome ∨ Nonempty A.outModes })

/-- The position type for a single socket `s : A.Socket`. -/
@[expose] def socketPos (A : SocketedMap.{u} F) (s : A.Socket) : Type u :=
  match s.1 with
  | some k => Position (A.inModes k) (A.inIdx k)
  | none => Position A.outModes A.outIdx

/-- Finiteness of `A.socketPos s`. -/
scoped instance instFintypeSocketPos (A : SocketedMap.{u} F) (s : A.Socket) :
    Fintype (A.socketPos s) := by
  rcases s with ⟨o, ho⟩
  cases o with
  | some k => exact inferInstanceAs (Fintype (Position (A.inModes k) (A.inIdx k)))
  | none => exact inferInstanceAs (Fintype (Position A.outModes A.outIdx))

/-- Decidable equality on `A.socketPos s`. -/
scoped instance instDecEqSocketPos (A : SocketedMap.{u} F) (s : A.Socket) :
    DecidableEq (A.socketPos s) := by
  rcases s with ⟨o, ho⟩
  cases o with
  | some k => exact inferInstanceAs (DecidableEq (Position (A.inModes k) (A.inIdx k)))
  | none => exact inferInstanceAs (DecidableEq (Position A.outModes A.outIdx))

/-- Nonemptiness of `A.socketPos s`. -/
scoped instance instNonemptySocketPos (A : SocketedMap.{u} F) (s : A.Socket) :
    Nonempty (A.socketPos s) := by
  rcases s with ⟨o, ho⟩
  cases o with
  | some k => exact inferInstanceAs (Nonempty (Position (A.inModes k) (A.inIdx k)))
  | none => exact inferInstanceAs (Nonempty (Position A.outModes A.outIdx))

/-- The `k`-th input socket in `A.Socket`. -/
@[expose] def socketIn (A : SocketedMap.{u} F) (k : Fin A.arity) : A.Socket :=
  ⟨some k, Or.inl rfl⟩

/-- Injectivity of `socketIn`. -/
theorem socketIn_injective (A : SocketedMap.{u} F) : Function.Injective A.socketIn := by
  intro k₁ k₂ h
  exact Option.some.inj (congrArg Subtype.val h)

/-- The output socket in `A.Socket` when `¬ IsEmpty A.outModes`. -/
@[expose] def socketOut (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) : A.Socket :=
  ⟨none, Or.inr (not_isEmpty_iff.mp h)⟩

/-- Input sockets are distinct from the output socket. -/
theorem socketIn_ne_socketOut (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) (k : Fin A.arity) :
    A.socketIn k ≠ A.socketOut h := by
  intro heq
  have hval : (some k : Option (Fin A.arity)) = none :=
    congrArg (Subtype.val : A.Socket → Option (Fin A.arity)) heq
  cases hval

/-- Equivalence `A.Socket ≃ Fin A.arity` when `A` is a form. -/
@[expose] def socketEquivOfIsForm (A : SocketedMap.{u} F) (h : IsEmpty A.outModes) :
    A.Socket ≃ Fin A.arity where
  toFun s := match s with
    | ⟨some k, _⟩ => k
    | ⟨none, ho⟩ => False.elim <| by
        rcases ho with hs | hne
        · cases hs
        · exact h.false (Classical.choice hne)
  invFun k := A.socketIn k
  left_inv s := by
    rcases s with ⟨o, ho⟩
    cases o with
    | some k => rfl
    | none =>
      rcases ho with hs | hne
      · cases hs
      · exact False.elim (h.false (Classical.choice hne))
  right_inv _ := rfl

/-- `socketEquivOfIsForm` sends `socketIn k` to `k`. -/
theorem socketEquivOfIsForm_socketIn (A : SocketedMap.{u} F) (h : IsEmpty A.outModes)
    (k : Fin A.arity) :
    A.socketEquivOfIsForm h (A.socketIn k) = k := rfl

/-- `socketIn (socketEquivOfIsForm h s) = s`. -/
theorem socketIn_socketEquivOfIsForm (A : SocketedMap.{u} F) (h : IsEmpty A.outModes)
    (s : A.Socket) :
    A.socketIn (A.socketEquivOfIsForm h s) = s :=
  (A.socketEquivOfIsForm h).symm_apply_apply s

/-- `socketIn k = (socketEquivOfIsForm h).symm k`. -/
theorem socketIn_eq_symm_of_isForm (A : SocketedMap.{u} F) (h : IsEmpty A.outModes)
    (k : Fin A.arity) :
    A.socketIn k = (A.socketEquivOfIsForm h).symm k := rfl

/-- Equivalence `A.Socket ≃ Option (Fin A.arity)` when `¬ IsEmpty A.outModes`. -/
@[expose] def socketEquivOfNotIsForm (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.Socket ≃ Option (Fin A.arity) where
  toFun s := s.1
  invFun o := ⟨o, Or.inr (not_isEmpty_iff.mp h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- `socketEquivOfNotIsForm` sends `socketIn k` to `some k`. -/
theorem socketEquivOfNotIsForm_socketIn (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    (k : Fin A.arity) :
    A.socketEquivOfNotIsForm h (A.socketIn k) = some k := rfl

/-- `socketEquivOfNotIsForm` sends `socketOut h` to `none`. -/
theorem socketEquivOfNotIsForm_socketOut (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.socketEquivOfNotIsForm h (A.socketOut h) = none := rfl

/-- Recover `socketIn k` from `socketEquivOfNotIsForm h s = some k`. -/
theorem socketIn_of_socketEquivOfNotIsForm (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    {s : A.Socket} {k : Fin A.arity} (hs : A.socketEquivOfNotIsForm h s = some k) :
    A.socketIn k = s := by
  apply (A.socketEquivOfNotIsForm h).injective
  rw [A.socketEquivOfNotIsForm_socketIn, hs]

/-- Recover `socketOut h` from `socketEquivOfNotIsForm h s = none`. -/
theorem socketOut_of_socketEquivOfNotIsForm (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    {s : A.Socket} (hs : A.socketEquivOfNotIsForm h s = none) :
    A.socketOut h = s := by
  apply (A.socketEquivOfNotIsForm h).injective
  rw [A.socketEquivOfNotIsForm_socketOut, hs]

/-- Position equivalence for input socket `k`. -/
@[expose] def socketPosInEquiv (A : SocketedMap.{u} F) (k : Fin A.arity) :
    A.socketPos (A.socketIn k) ≃ Position (A.inModes k) (A.inIdx k) :=
  Equiv.refl _

/-- Position equivalence for the output socket when `¬ IsEmpty A.outModes`. -/
@[expose] def socketPosOutEquiv (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.socketPos (A.socketOut h) ≃ Position A.outModes A.outIdx :=
  Equiv.refl _

/-- Equivalence between `Position A.AllModes A.allIdx` and `∀ s : A.Socket, A.socketPos s`. -/
@[expose] def allPosEquivSocketPos (A : SocketedMap.{u} F) :
    Position A.AllModes A.allIdx ≃ (∀ s : A.Socket, A.socketPos s) where
  toFun x s :=
    match s with
    | ⟨some k, _⟩ => fun e => x (.inl ⟨k, e⟩)
    | ⟨none, _⟩ => fun e => x (.inr e)
  invFun y e :=
    match e with
    | .inl ⟨k, m⟩ => y (A.socketIn k) m
    | .inr m => y ⟨none, Or.inr ⟨m⟩⟩ m
  left_inv x := by
    funext e
    cases e with
    | inl p => rfl
    | inr m => rfl
  right_inv y := by
    funext s
    rcases s with ⟨o, ho⟩
    cases o with
    | some k => rfl
    | none => rfl

/-- Action of `allPosEquivSocketPos` at an input socket `socketIn k`. -/
theorem socketPosInEquiv_allPosEquivSocketPos (A : SocketedMap.{u} F)
    (x : Position A.AllModes A.allIdx) (k : Fin A.arity) (m : A.inModes k) :
    A.socketPosInEquiv k (A.allPosEquivSocketPos x (A.socketIn k)) m = x (.inl ⟨k, m⟩) := rfl

/-- Action of `allPosEquivSocketPos` at the output socket `socketOut h`. -/
theorem socketPosOutEquiv_allPosEquivSocketPos (A : SocketedMap.{u} F)
    (h : ¬ IsEmpty A.outModes) (x : Position A.AllModes A.allIdx) (m : A.outModes) :
    A.socketPosOutEquiv h (A.allPosEquivSocketPos x (A.socketOut h)) m = x (.inr m) := rfl

/-- Action of `allPosEquivSocketPos.symm` on an input mode when `A` is a form. -/
theorem allPosEquivSocketPos_symm_inl_of_isForm (A : SocketedMap.{u} F) (_h : IsEmpty A.outModes)
    (y : ∀ s : A.Socket, A.socketPos s) (k : Fin A.arity) (m : A.inModes k) :
    A.allPosEquivSocketPos.symm y (.inl ⟨k, m⟩) = A.socketPosInEquiv k (y (A.socketIn k)) m := rfl

/-- The coarse tensor `T(A)` indexed by `∀ s : A.Socket, A.socketPos s`. -/
def coarseTensor (A : SocketedMap.{u} F) :
    (∀ s : A.Socket, A.socketPos s) → F :=
  fun y => A.hatTensor (A.allPosEquivSocketPos.symm y)

/-- Expansion of `coarseTensor` via `hatTensor`. -/
theorem coarseTensor_eq_hatTensor (A : SocketedMap.{u} F)
    (y : ∀ s : A.Socket, A.socketPos s) :
    A.coarseTensor y = A.hatTensor (A.allPosEquivSocketPos.symm y) := by
  rw [coarseTensor]

/-- Evaluating `coarseTensor` on `allPosEquivSocketPos x` recovers `hatTensor x`. -/
theorem coarseTensor_allPosEquivSocketPos (A : SocketedMap.{u} F)
    (x : Position A.AllModes A.allIdx) :
    A.coarseTensor (A.allPosEquivSocketPos x) = A.hatTensor x := by
  simp [coarseTensor]

/-- Evaluating `coarseTensor y` as `hatTensor (combinePos ...)` when `A` is a form. -/
theorem coarseTensor_eq_hatTensor_combinePos_of_isForm (A : SocketedMap.{u} F)
    (h : IsEmpty A.outModes) (y : ∀ s : A.Socket, A.socketPos s) :
    A.coarseTensor y =
      A.hatTensor (A.combinePos (fun k => A.socketPosInEquiv k (y (A.socketIn k)))
        (fun m => h.elim m)) := by
  rw [coarseTensor_eq_hatTensor]
  congr 1
  funext e
  cases e with
  | inl p => rfl
  | inr m => exact h.elim m

/-- Evaluating `coarseTensor y` as `hatTensor (combinePos ...)` when `¬ IsEmpty A.outModes`. -/
theorem coarseTensor_eq_hatTensor_combinePos_of_not_isForm (A : SocketedMap.{u} F)
    (_h : ¬ IsEmpty A.outModes) (y : ∀ s : A.Socket, A.socketPos s) :
    A.coarseTensor y =
      A.hatTensor (A.combinePos (fun k => A.socketPosInEquiv k (y (A.socketIn k)))
        (A.socketPosOutEquiv _h (y (A.socketOut _h)))) := by
  rw [coarseTensor_eq_hatTensor]
  congr 1

/-- Evaluation of `A.map` expands as a sum-product against `A.hatTensor`. -/
theorem map_apply_eq_sum_hatTensor (A : SocketedMap.{u} F)
    (X : ∀ k : Fin A.arity, ModeTensor F (A.inModes k) (A.inIdx k))
    (j' : Position A.outModes A.outIdx) :
    A.map X j' =
      ∑ j : (∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k)),
        A.hatTensor (A.combinePos j j') * ∏ k : Fin A.arity, X k (j k) := by
  have hX : X = fun k => ∑ p : Position (A.inModes k) (A.inIdx k),
      X k p • basisTensor p := by
    funext k
    exact modeTensor_eq_sum_basis (X k)
  conv_lhs => rw [hX]
  rw [MultilinearMap.map_sum_finset]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_comm, hatTensor, combinePos]

private def toFormInModes (A : SocketedMap.{u} F) (k : Fin (A.arity + 1)) : Type u :=
  if hk : k.1 < A.arity then A.inModes ⟨k.1, hk⟩ else A.outModes

private def toFormInModesEquivIn (A : SocketedMap.{u} F) (k : Fin A.arity) :
    toFormInModes A k.castSucc ≃ A.inModes k :=
  Equiv.cast (by simp [toFormInModes, k.2])

private def toFormInModesEquivOut (A : SocketedMap.{u} F) :
    toFormInModes A (Fin.last A.arity) ≃ A.outModes :=
  Equiv.cast (by simp [toFormInModes])

private def toFormInIdx (A : SocketedMap.{u} F) (k : Fin (A.arity + 1)) :
    toFormInModes A k → Type u :=
  if hk : k.1 < A.arity then
    fun e => A.inIdx ⟨k.1, hk⟩ (cast (by simp [toFormInModes, hk]) e)
  else
    fun e => A.outIdx (cast (by simp [toFormInModes, hk]) e)

private def toFormInIdxEquivIn (A : SocketedMap.{u} F) (k : Fin A.arity)
    (e : toFormInModes A k.castSucc) :
    toFormInIdx A k.castSucc e ≃ A.inIdx k (toFormInModesEquivIn A k e) :=
  Equiv.cast (by simp [toFormInIdx, toFormInModesEquivIn, k.2])

private def toFormInIdxEquivOut (A : SocketedMap.{u} F)
    (e : toFormInModes A (Fin.last A.arity)) :
    toFormInIdx A (Fin.last A.arity) e ≃ A.outIdx (toFormInModesEquivOut A e) :=
  Equiv.cast (by simp [toFormInIdx, toFormInModesEquivOut])

private def toFormPosInEquiv (A : SocketedMap.{u} F) (k : Fin A.arity) :
    Position (toFormInModes A k.castSucc) (toFormInIdx A k.castSucc) ≃
      Position (A.inModes k) (A.inIdx k) :=
  Equiv.piCongr (toFormInModesEquivIn A k) fun e => toFormInIdxEquivIn A k e

private def toFormPosOutEquiv (A : SocketedMap.{u} F) :
    Position (toFormInModes A (Fin.last A.arity)) (toFormInIdx A (Fin.last A.arity)) ≃
      Position A.outModes A.outIdx :=
  Equiv.piCongr (toFormInModesEquivOut A) fun e => toFormInIdxEquivOut A e

private def toFormNonEmpty (A : SocketedMap.{u} F) (hne : Nonempty A.outModes) :
    SocketedMap.{u} F where
  arity := A.arity + 1
  arity_pos := Nat.succ_pos _
  inModes := toFormInModes A
  fintypeInModes k := by
    unfold toFormInModes
    split_ifs with hk
    · exact A.fintypeInModes ⟨k.1, hk⟩
    · exact A.fintypeOutModes
  decEqInModes k := by
    unfold toFormInModes
    split_ifs with hk
    · exact A.decEqInModes ⟨k.1, hk⟩
    · exact A.decEqOutModes
  nonemptyInModes k := by
    unfold toFormInModes
    split_ifs with hk
    · exact A.nonemptyInModes ⟨k.1, hk⟩
    · exact hne
  outModes := PEmpty
  fintypeOutModes := inferInstance
  decEqOutModes := inferInstance
  inIdx := toFormInIdx A
  fintypeInIdx k e := by
    unfold toFormInIdx
    split_ifs with hk
    · exact A.fintypeInIdx ⟨k.1, hk⟩ _
    · exact A.fintypeOutIdx _
  decEqInIdx k e := by
    unfold toFormInIdx
    split_ifs with hk
    · exact A.decEqInIdx ⟨k.1, hk⟩ _
    · exact A.decEqOutIdx _
  nonemptyInIdx k e := by
    unfold toFormInIdx
    split_ifs with hk
    · exact A.nonemptyInIdx ⟨k.1, hk⟩ _
    · exact A.nonemptyOutIdx _
  outIdx e := e.elim
  fintypeOutIdx e := e.elim
  decEqOutIdx e := e.elim
  nonemptyOutIdx e := e.elim
  map :=
    { toFun := fun X _ =>
        ∑ j' : Position A.outModes A.outIdx,
          A.map (fun k p => X k.castSucc ((toFormPosInEquiv A k).symm p)) j' *
            X (Fin.last A.arity) ((toFormPosOutEquiv A).symm j')
      map_update_add' := fun X k x y => by
        funext u
        by_cases hk : k = Fin.last A.arity
        · subst hk
          simp only [Pi.add_apply, Function.update_self]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hcast : ∀ j : Fin A.arity, j.castSucc ≠ Fin.last A.arity :=
            fun j => Fin.castSucc_ne_last j
          simp only [Function.update_of_ne (hcast _), mul_add]
        · have hlt : k.1 < A.arity := by
            have hne' : k.1 ≠ A.arity := fun heq => hk (Fin.ext heq)
            have := k.2
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin A.arity, k = i.castSucc := ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
          have hne_last : Fin.last A.arity ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
          simp only [Pi.add_apply, Function.update_of_ne hne_last]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hupd : ∀ z : ModeTensor F (toFormInModes A i.castSucc) (toFormInIdx A i.castSucc),
              (fun k' : Fin A.arity => fun p =>
                Function.update X i.castSucc z k'.castSucc ((toFormPosInEquiv A k').symm p)) =
              Function.update
                (fun k' : Fin A.arity => fun p =>
                  X k'.castSucc ((toFormPosInEquiv A k').symm p))
                i (fun p => z ((toFormPosInEquiv A i).symm p)) := by
            intro z
            funext k' p
            by_cases hk' : k' = i
            · subst hk'; simp
            · have hne' : k'.castSucc ≠ i.castSucc := fun h => hk' (Fin.castSucc_inj.mp h)
              simp [Function.update_of_ne hk', Function.update_of_ne hne']
          rw [hupd (x + y), hupd x, hupd y]
          have hadd : (fun p => (x + y) ((toFormPosInEquiv A i).symm p)) =
              (fun p => x ((toFormPosInEquiv A i).symm p)) +
              (fun p => y ((toFormPosInEquiv A i).symm p)) := rfl
          rw [hadd, A.map.map_update_add, Pi.add_apply, add_mul]
      map_update_smul' := fun X k c x => by
        funext u
        by_cases hk : k = Fin.last A.arity
        · subst hk
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.update_self]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hcast : ∀ j : Fin A.arity, j.castSucc ≠ Fin.last A.arity :=
            fun j => Fin.castSucc_ne_last j
          simp only [Function.update_of_ne (hcast _)]
          ring
        · have hlt : k.1 < A.arity := by
            have hne' : k.1 ≠ A.arity := fun heq => hk (Fin.ext heq)
            have := k.2
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin A.arity, k = i.castSucc := ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
          have hne_last : Fin.last A.arity ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.update_of_ne hne_last]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hupd : ∀ z : ModeTensor F (toFormInModes A i.castSucc) (toFormInIdx A i.castSucc),
              (fun k' : Fin A.arity => fun p =>
                Function.update X i.castSucc z k'.castSucc ((toFormPosInEquiv A k').symm p)) =
              Function.update
                (fun k' : Fin A.arity => fun p =>
                  X k'.castSucc ((toFormPosInEquiv A k').symm p))
                i (fun p => z ((toFormPosInEquiv A i).symm p)) := by
            intro z
            funext k' p
            by_cases hk' : k' = i
            · subst hk'; simp
            · have hne' : k'.castSucc ≠ i.castSucc := fun h => hk' (Fin.castSucc_inj.mp h)
              simp [Function.update_of_ne hk', Function.update_of_ne hne']
          rw [hupd (c • x), hupd x]
          have hsmul : (fun p => (c • x) ((toFormPosInEquiv A i).symm p)) =
              c • (fun p => x ((toFormPosInEquiv A i).symm p)) := rfl
          rw [hsmul, A.map.map_update_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }

/-- The multilinear form `F(A)` associated to `A`: returns `A` if `A` is already a form,
and otherwise turns the output socket `E'` into an additional `(ℓ + 1)`-st input socket. -/
noncomputable def toForm (A : SocketedMap.{u} F) : SocketedMap.{u} F := by
  classical
  exact if h : IsEmpty A.outModes then A else toFormNonEmpty A (not_isEmpty_iff.mp h)

/-- `A.toForm` is always a multilinear form. -/
theorem isForm_toForm (A : SocketedMap.{u} F) : A.toForm.IsForm := by
  classical
  unfold toForm IsForm
  split_ifs with h
  · exact h
  · exact inferInstanceAs (IsEmpty PEmpty)

/-- If `A` is already a form, `A.toForm = A`. -/
theorem toForm_of_isEmpty (A : SocketedMap.{u} F) (h : IsEmpty A.outModes) :
    A.toForm = A := by
  classical
  simp [toForm, h]

private theorem toForm_of_not_isEmpty (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := by
  classical
  simp [toForm, h]

/-- When `¬ IsEmpty A.outModes`, `A.toForm.arity = A.arity + 1`. -/
theorem toForm_arity (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.toForm.arity = A.arity + 1 := by
  rw [A.toForm_of_not_isEmpty h]
  rfl

private theorem toFormNonEmpty_map_apply (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (X : ∀ k : Fin (toFormNonEmpty A hne).arity,
      ModeTensor F ((toFormNonEmpty A hne).inModes k) ((toFormNonEmpty A hne).inIdx k))
    (u : Position (toFormNonEmpty A hne).outModes (toFormNonEmpty A hne).outIdx) :
    (toFormNonEmpty A hne).map X u =
      ∑ j' : Position A.outModes A.outIdx,
        A.map (fun k p => X k.castSucc ((toFormPosInEquiv A k).symm p)) j' *
          X (Fin.last A.arity) ((toFormPosOutEquiv A).symm j') := rfl

private def toFormNonEmptyAllModesEquiv (A : SocketedMap.{u} F) (hne : Nonempty A.outModes) :
    A.AllModes ≃ (toFormNonEmpty A hne).AllModes where
  toFun
    | .inl ⟨k, m⟩ => .inl ⟨k.castSucc, (toFormInModesEquivIn A k).symm m⟩
    | .inr m => .inl ⟨Fin.last A.arity, (toFormInModesEquivOut A).symm m⟩
  invFun
    | .inr mo => mo.elim
    | .inl ⟨j, m⟩ =>
      if hlt : j.1 < A.arity then
        .inl ⟨⟨j.1, hlt⟩, toFormInModesEquivIn A ⟨j.1, hlt⟩ m⟩
      else
        have hj2 : j.1 < A.arity + 1 := j.2
        have hj : j = Fin.last A.arity := Fin.ext (by change j.1 = A.arity; omega)
        .inr (toFormInModesEquivOut A (cast (congrArg (toFormInModes A) hj) m))
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨k, m⟩
      simp [k.2]
    | inr m =>
      simp
  right_inv y := by
    cases y with
    | inr mo => exact mo.elim
    | inl p =>
      rcases p with ⟨⟨jv, hjv⟩, m⟩
      by_cases hlt : jv < A.arity
      · simp only [hlt, ↓reduceDIte]
        apply congrArg Sum.inl
        refine Sigma.ext rfl ?_
        exact heq_of_eq ((toFormInModesEquivIn A ⟨jv, hlt⟩).symm_apply_apply m)
      · simp only [hlt, ↓reduceDIte]
        have hjv' : jv < A.arity + 1 := hjv
        have hjv_eq : jv = A.arity := by omega
        subst hjv_eq
        apply congrArg Sum.inl
        refine Sigma.ext rfl ?_
        dsimp only
        rw [(toFormInModesEquivOut A).symm_apply_apply]
        exact cast_heq _ m

private def toFormNonEmptyAllIdxEquiv (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (x : A.AllModes) :
    A.allIdx x ≃ (toFormNonEmpty A hne).allIdx (toFormNonEmptyAllModesEquiv A hne x) :=
  match x with
  | .inl ⟨k, m⟩ =>
    (Equiv.cast (congrArg (A.inIdx k) ((toFormInModesEquivIn A k).apply_symm_apply m).symm)).trans
      (toFormInIdxEquivIn A k ((toFormInModesEquivIn A k).symm m)).symm
  | .inr m =>
    (Equiv.cast (congrArg A.outIdx ((toFormInModesEquivOut A).apply_symm_apply m).symm)).trans
      (toFormInIdxEquivOut A ((toFormInModesEquivOut A).symm m)).symm

private theorem piCongr_apply_eq_cast {α β : Type u} {P : α → Type u} {Q : β → Type u}
    (e : α ≃ β) (f : ∀ a, P a ≃ Q (e a)) (g : ∀ a, P a) (b : β) :
    Equiv.piCongr e f g b =
      (Equiv.cast (congrArg Q (e.apply_symm_apply b))) (f (e.symm b) (g (e.symm b))) := by
  dsimp only [Equiv.piCongr, Equiv.piCongrLeft', Equiv.piCongrRight, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.cast_apply]
  have h : ∀ (b₁ b₂ : β) (hb : b₁ = b₂) (x : Q b₁),
      @Eq.ndrec β b₁ Q x b₂ hb = cast (congrArg Q hb) x := by
    rintro _ _ rfl _; rfl
  exact h _ _ _ _

private theorem toFormPosInEquiv_eq (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (k : Fin A.arity)
    (g : Position (toFormInModes A k.castSucc) (toFormInIdx A k.castSucc)) (m : A.inModes k) :
    toFormPosInEquiv A k g m =
      (toFormNonEmptyAllIdxEquiv A hne (.inl ⟨k, m⟩)).symm
        (g ((toFormInModesEquivIn A k).symm m)) := by
  exact piCongr_apply_eq_cast (toFormInModesEquivIn A k) (toFormInIdxEquivIn A k) g m

private theorem toFormPosOutEquiv_eq (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (g : Position (toFormInModes A (Fin.last A.arity)) (toFormInIdx A (Fin.last A.arity)))
    (m : A.outModes) :
    toFormPosOutEquiv A g m =
      (toFormNonEmptyAllIdxEquiv A hne (.inr m)).symm
        (g ((toFormInModesEquivOut A).symm m)) := by
  exact piCongr_apply_eq_cast (toFormInModesEquivOut A) (toFormInIdxEquivOut A) g m

private theorem mul_eq_of_right_eq_one {F : Type*} [MonoidWithZero F] {a b c : F}
    (hb : b = 1) (hac : a = c) : a * b = c := by
  rw [hb, mul_one, hac]

private theorem mul_eq_zero_of_right_eq_zero {F : Type*} [MonoidWithZero F] {a b : F}
    (hb : b = 0) : a * b = 0 := by
  rw [hb, mul_zero]

private theorem basisTensor_self_of_dec {F : Type*} [Zero F] [One F] {E : Type u} {J : E → Type u}
    {d : DecidableEq (Position E J)} (j : Position E J) :
    @basisTensor F _ _ E J d j j = 1 :=
  @basisTensor_self F _ _ E J d j

private theorem basisTensor_ne_of_dec {F : Type*} [Zero F] [One F] {E : Type u} {J : E → Type u}
    {d : DecidableEq (Position E J)} {j x : Position E J} (h : x ≠ j) :
    @basisTensor F _ _ E J d j x = 0 :=
  @basisTensor_ne F _ _ E J d j x h

private theorem toFormNonEmpty_hatTensor_eq (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (x : Position (toFormNonEmpty A hne).AllModes (toFormNonEmpty A hne).allIdx) :
    (toFormNonEmpty A hne).hatTensor x =
      A.hatTensor fun m =>
        (toFormNonEmptyAllIdxEquiv A hne m).symm (x (toFormNonEmptyAllModesEquiv A hne m)) := by
  rw [hatTensor_eq_map_basis, hatTensor_eq_map_basis, toFormNonEmpty_map_apply]
  let j₀' : Position A.outModes A.outIdx :=
    toFormPosOutEquiv A (fun e => x (.inl ⟨Fin.last A.arity, e⟩))
  have hj₀'_eq : j₀' = fun m =>
      (toFormNonEmptyAllIdxEquiv A hne (.inr m)).symm
        (x (toFormNonEmptyAllModesEquiv A hne (.inr m))) :=
    funext fun m => toFormPosOutEquiv_eq A hne _ m
  rw [Finset.sum_eq_single j₀']
  · refine mul_eq_of_right_eq_one ?_ ?_
    · have hself : (toFormPosOutEquiv A).symm j₀' = fun e => x (.inl ⟨Fin.last A.arity, e⟩) :=
        (toFormPosOutEquiv A).symm_apply_apply _
      rw [hself]
      exact basisTensor_self_of_dec _
    · rw [← hj₀'_eq]
      refine congrArg (fun f => A.map f j₀') ?_
      funext k p
      have hbasis : ∀ (d : DecidableEq (Position (toFormInModes A k.castSucc)
          (toFormInIdx A k.castSucc))) (q : Position (A.inModes k) (A.inIdx k)),
          @basisTensor F _ _ (toFormInModes A k.castSucc) (toFormInIdx A k.castSucc) d
            (fun e => x (.inl ⟨k.castSucc, e⟩)) ((toFormPosInEquiv A k).symm q) =
          @basisTensor F _ _ (A.inModes k) (A.inIdx k) Fintype.decidablePiFintype
            (toFormPosInEquiv A k (fun e => x (.inl ⟨k.castSucc, e⟩))) q := by
        intro d q
        simp only [basisTensor]
        congr 1
        exact propext (Equiv.symm_apply_eq (toFormPosInEquiv A k))
      have hpos_in : toFormPosInEquiv A k (fun e => x (.inl ⟨k.castSucc, e⟩)) =
          fun m => (toFormNonEmptyAllIdxEquiv A hne (.inl ⟨k, m⟩)).symm
            (x (toFormNonEmptyAllModesEquiv A hne (.inl ⟨k, m⟩))) :=
        funext fun m => toFormPosInEquiv_eq A hne k _ m
      exact (hbasis _ p).trans (by rw [hpos_in])
  · intro j' _ hj'
    have hne_pos : (toFormPosOutEquiv A).symm j' ≠ fun e => x (.inl ⟨Fin.last A.arity, e⟩) :=
      fun heq => hj' ((Equiv.symm_apply_eq (toFormPosOutEquiv A)).mp heq)
    exact mul_eq_zero_of_right_eq_zero (basisTensor_ne_of_dec hne_pos)
  · intro hm; exact absurd (Finset.mem_univ j₀') hm

/-- Bijection between `A.AllModes` and `A.toForm.AllModes` when `¬ IsEmpty A.outModes`. -/
noncomputable def toFormAllModesEquiv (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes) :
    A.AllModes ≃ A.toForm.AllModes :=
  (toFormNonEmptyAllModesEquiv A (not_isEmpty_iff.mp h)).trans
    (Equiv.cast (congrArg AllModes (A.toForm_of_not_isEmpty h).symm))

/-- Characterization of when `toFormAllModesEquiv` hits input socket `k.castSucc`. -/
theorem toFormAllModesEquiv_eq_inl_castSucc_iff (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    (x : A.AllModes) (k : Fin A.arity) :
    (∃ m, A.toFormAllModesEquiv h x =
      .inl ⟨cast (by rw [A.toForm_arity h]) k.castSucc, m⟩) ↔ ∃ m, x = .inl ⟨k, m⟩ := by
  have hEq : A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := A.toForm_of_not_isEmpty h
  unfold toFormAllModesEquiv
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  rw [hEq]
  intro h1 h2 h3
  simp only [Equiv.trans_apply, Equiv.cast_refl, Equiv.refl_apply]
  constructor
  · rintro ⟨m, hm⟩
    cases x with
    | inl p =>
      rcases p with ⟨k', m'⟩
      have hkk : k'.castSucc = k.castSucc := (Sigma.ext_iff.mp (Sum.inl.inj hm)).1
      have hkk' : k' = k := Fin.castSucc_inj.mp hkk
      subst hkk'
      exact ⟨m', rfl⟩
    | inr m' =>
      have hlast : Fin.last A.arity = k.castSucc := (Sigma.ext_iff.mp (Sum.inl.inj hm)).1
      exact False.elim (Fin.castSucc_ne_last k hlast.symm)
  · rintro ⟨m, rfl⟩
    exact ⟨_, rfl⟩

/-- Characterization of when `toFormAllModesEquiv` hits the last input socket `Fin.last A.arity`. -/
theorem toFormAllModesEquiv_eq_inl_last_iff (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    (x : A.AllModes) :
    (∃ m, A.toFormAllModesEquiv h x =
      .inl ⟨cast (by rw [A.toForm_arity h]) (Fin.last A.arity), m⟩) ↔ ∃ m, x = .inr m := by
  have hEq : A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := A.toForm_of_not_isEmpty h
  unfold toFormAllModesEquiv
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  rw [hEq]
  intro h1 h2 h3
  simp only [Equiv.trans_apply, Equiv.cast_refl, Equiv.refl_apply]
  constructor
  · rintro ⟨m, hm⟩
    cases x with
    | inr m' => exact ⟨m', rfl⟩
    | inl p =>
      rcases p with ⟨k', m'⟩
      have hlast : k'.castSucc = Fin.last A.arity := (Sigma.ext_iff.mp (Sum.inl.inj hm)).1
      exact False.elim (Fin.castSucc_ne_last k' hlast)
  · rintro ⟨m, rfl⟩
    exact ⟨_, rfl⟩

/-- Index-set equivalence corresponding to `toFormAllModesEquiv` when `¬ IsEmpty A.outModes`. -/
noncomputable def toFormAllIdxEquiv (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    (x : A.AllModes) :
    A.allIdx x ≃ A.toForm.allIdx (A.toFormAllModesEquiv h x) := by
  have hEq : A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := A.toForm_of_not_isEmpty h
  refine (toFormNonEmptyAllIdxEquiv A (not_isEmpty_iff.mp h) x).trans (Equiv.cast ?_)
  unfold toFormAllModesEquiv
  generalize_proofs h1 h2
  revert h1 h2
  rw [hEq]
  intro h1 h2
  rfl

/-- `A.toForm.hatTensor` agrees with `A.hatTensor` under `toFormAllModesEquiv` and
`toFormAllIdxEquiv`. -/
theorem toForm_hatTensor_eq (A : SocketedMap.{u} F) (h : ¬ IsEmpty A.outModes)
    (x : Position A.toForm.AllModes A.toForm.allIdx) :
    A.toForm.hatTensor x =
      A.hatTensor fun m => (A.toFormAllIdxEquiv h m).symm (x (A.toFormAllModesEquiv h m)) := by
  have hEq : A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := A.toForm_of_not_isEmpty h
  unfold toFormAllIdxEquiv toFormAllModesEquiv
  generalize_proofs h1 h2 h3 h4
  revert x h1 h2 h3 h4
  rw [hEq]
  intro x h1 h2 h3 h4
  have hh : h1 = not_isEmpty_iff.mp h := Subsingleton.elim _ _
  subst hh
  exact (toFormNonEmpty_hatTensor_eq A (not_isEmpty_iff.mp h) x).trans (by congr 1)

private def toFormNonEmptySocketEquiv (A : SocketedMap.{u} F) (hne : Nonempty A.outModes) :
    A.Socket ≃ (toFormNonEmpty A hne).Socket :=
  (A.socketEquivOfNotIsForm (not_isEmpty_iff.mpr hne)).trans
    ({ toFun := fun o => match o with | some k => k.castSucc | none => Fin.last A.arity
       invFun := Fin.lastCases none some
       left_inv := fun o => by cases o <;> simp
       right_inv := fun j => Fin.lastCases (by simp) (fun k => by simp) j } :
      Option (Fin A.arity) ≃ Fin (A.arity + 1)) |>.trans
    ((toFormNonEmpty A hne).socketEquivOfIsForm (inferInstanceAs (IsEmpty PEmpty))).symm

private def toFormNonEmptySocketPosEquiv (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (s : A.Socket) :
    A.socketPos s ≃ (toFormNonEmpty A hne).socketPos (toFormNonEmptySocketEquiv A hne s) :=
  match s with
  | ⟨some k, _⟩ => (toFormPosInEquiv A k).symm
  | ⟨none, _⟩ => (toFormPosOutEquiv A).symm

private theorem toFormNonEmpty_coarseTensor_eq (A : SocketedMap.{u} F) (hne : Nonempty A.outModes)
    (y : ∀ s : (toFormNonEmpty A hne).Socket, (toFormNonEmpty A hne).socketPos s) :
    (toFormNonEmpty A hne).coarseTensor y =
      A.coarseTensor fun s =>
        (toFormNonEmptySocketPosEquiv A hne s).symm (y (toFormNonEmptySocketEquiv A hne s)) := by
  have h : ¬ IsEmpty A.outModes := not_isEmpty_iff.mpr hne
  rw [coarseTensor_eq_hatTensor, toFormNonEmpty_hatTensor_eq A hne,
    A.coarseTensor_eq_hatTensor_combinePos_of_not_isForm h]
  congr 1
  funext m
  cases m with
  | inl p =>
    rcases p with ⟨k, mk⟩
    rw [combinePos_inl]
    exact (toFormPosInEquiv_eq A hne k _ mk).symm
  | inr mo =>
    rw [combinePos_inr]
    exact (toFormPosOutEquiv_eq A hne _ mo).symm

/-- Bijection between `A.Socket` and `A.toForm.Socket`. -/
noncomputable def toFormSocketEquiv (A : SocketedMap.{u} F) : A.Socket ≃ A.toForm.Socket := by
  classical
  by_cases h : IsEmpty A.outModes
  · exact Equiv.cast (congrArg Socket (A.toForm_of_isEmpty h).symm)
  · exact (toFormNonEmptySocketEquiv A (not_isEmpty_iff.mp h)).trans
      (Equiv.cast (congrArg Socket (A.toForm_of_not_isEmpty h).symm))

/-- Position equivalence between `A.socketPos s` and
`A.toForm.socketPos (A.toFormSocketEquiv s)`. -/
noncomputable def toFormSocketPosEquiv (A : SocketedMap.{u} F) (s : A.Socket) :
    A.socketPos s ≃ A.toForm.socketPos (A.toFormSocketEquiv s) := by
  classical
  by_cases h : IsEmpty A.outModes
  · have hEq : A.toForm = A := A.toForm_of_isEmpty h
    refine Equiv.cast ?_
    unfold toFormSocketEquiv
    simp only [h, ↓reduceDIte]
    generalize_proofs h1
    revert h1
    rw [hEq]
    intro h1
    rfl
  · have hEq : A.toForm = toFormNonEmpty A (not_isEmpty_iff.mp h) := A.toForm_of_not_isEmpty h
    refine (toFormNonEmptySocketPosEquiv A (not_isEmpty_iff.mp h) s).trans (Equiv.cast ?_)
    unfold toFormSocketEquiv
    simp only [h, ↓reduceDIte]
    generalize_proofs h1 h2
    revert h1 h2
    rw [hEq]
    intro h1 h2
    rfl

private theorem toForm_coarseTensor_eq_of_isEmpty_aux (A : SocketedMap.{u} F)
    (B : SocketedMap.{u} F) (hEq : B = A)
    (eS : A.Socket ≃ B.Socket) (heS : eS = Equiv.cast (congrArg Socket hEq.symm))
    (eP : ∀ s : A.Socket, A.socketPos s ≃ B.socketPos (eS s))
    (heP : ∀ s, eP s = Equiv.cast (by subst heS; cases hEq; rfl))
    (y : ∀ s : B.Socket, B.socketPos s) :
    B.coarseTensor y = A.coarseTensor fun s => (eP s).symm (y (eS s)) := by
  subst hEq
  subst heS
  have heP' : eP = fun s => Equiv.refl _ := funext fun s => by rw [heP s]; rfl
  subst heP'
  rfl

private theorem toForm_coarseTensor_eq_of_not_isEmpty_aux (A : SocketedMap.{u} F)
    (hne : Nonempty A.outModes) (B : SocketedMap.{u} F) (hEq : B = toFormNonEmpty A hne)
    (eS : A.Socket ≃ B.Socket)
    (heS : eS = (toFormNonEmptySocketEquiv A hne).trans (Equiv.cast (congrArg Socket hEq.symm)))
    (eP : ∀ s : A.Socket, A.socketPos s ≃ B.socketPos (eS s))
    (heP : ∀ s, eP s = (toFormNonEmptySocketPosEquiv A hne s).trans
      (Equiv.cast (by subst heS; cases hEq; rfl)))
    (y : ∀ s : B.Socket, B.socketPos s) :
    B.coarseTensor y = A.coarseTensor fun s => (eP s).symm (y (eS s)) := by
  subst hEq
  subst heS
  have heP' : eP = fun s => (toFormNonEmptySocketPosEquiv A hne s).trans (Equiv.refl _) :=
    funext fun s => by rw [heP s]; rfl
  subst heP'
  exact toFormNonEmpty_coarseTensor_eq A hne y

/-- `A.toForm.coarseTensor` agrees with `A.coarseTensor` under `toFormSocketEquiv` /
`toFormSocketPosEquiv`. -/
theorem toForm_coarseTensor_eq (A : SocketedMap.{u} F)
    (y : ∀ s : A.toForm.Socket, A.toForm.socketPos s) :
    A.toForm.coarseTensor y =
      A.coarseTensor fun s => (A.toFormSocketPosEquiv s).symm (y (A.toFormSocketEquiv s)) := by
  classical
  by_cases h : IsEmpty A.outModes
  · exact toForm_coarseTensor_eq_of_isEmpty_aux A A.toForm (A.toForm_of_isEmpty h)
      A.toFormSocketEquiv (by simp [toFormSocketEquiv, h])
      A.toFormSocketPosEquiv (fun s => by simp [toFormSocketPosEquiv, h]) y
  · exact toForm_coarseTensor_eq_of_not_isEmpty_aux A (not_isEmpty_iff.mp h) A.toForm
      (A.toForm_of_not_isEmpty h)
      A.toFormSocketEquiv (by simp [toFormSocketEquiv, h])
      A.toFormSocketPosEquiv (fun s => by simp [toFormSocketPosEquiv, h]) y

/-- The `k`-fold Kronecker power `A^{\otimes k}` of a socketed multilinear map (`k ≥ 1`), with
fine-grained modes `inModes r × ULift (Fin k)` and `outModes × ULift (Fin k)`. -/
@[expose] def kronPow (A : SocketedMap.{u} F) (k : ℕ) (hk : 0 < k) : SocketedMap.{u} F where
  arity := A.arity
  arity_pos := A.arity_pos
  inModes r := A.inModes r × ULift.{u} (Fin k)
  fintypeInModes _ := inferInstance
  decEqInModes _ := inferInstance
  nonemptyInModes r := ⟨(Classical.arbitrary (A.inModes r), ⟨⟨0, hk⟩⟩)⟩
  outModes := A.outModes × ULift.{u} (Fin k)
  fintypeOutModes := inferInstance
  decEqOutModes := inferInstance
  inIdx r p := A.inIdx r p.1
  fintypeInIdx r p := A.fintypeInIdx r p.1
  decEqInIdx r p := A.decEqInIdx r p.1
  nonemptyInIdx r p := A.nonemptyInIdx r p.1
  outIdx p := A.outIdx p.1
  fintypeOutIdx p := A.fintypeOutIdx p.1
  decEqOutIdx p := A.decEqOutIdx p.1
  nonemptyOutIdx p := A.nonemptyOutIdx p.1
  map :=
    { toFun := fun X j' =>
        ∑ j : (∀ r : Fin A.arity, Position (A.inModes r × ULift.{u} (Fin k))
            (fun p => A.inIdx r p.1)),
          (∏ t : Fin k, A.hatTensor (A.combinePos (fun r e => j r (e, ⟨t⟩))
            (fun e => j' (e, ⟨t⟩)))) * ∏ r : Fin A.arity, X r (j r)
      map_update_add' := fun X r x y => by
        classical
        funext j'
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∀ z : ModeTensor F (A.inModes r × ULift.{u} (Fin k)) (fun p => A.inIdx r p.1),
            (∏ r' : Fin A.arity, Function.update X r z r' (j r')) =
              z (j r) * ∏ r' ∈ Finset.univ.erase r, X r' (j r') := fun z => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun r' hr' => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
        rw [hprod (x + y), hprod x, hprod y, Pi.add_apply]
        ring
      map_update_smul' := fun X r c x => by
        classical
        funext j'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∀ z : ModeTensor F (A.inModes r × ULift.{u} (Fin k)) (fun p => A.inIdx r p.1),
            (∏ r' : Fin A.arity, Function.update X r z r' (j r')) =
              z (j r) * ∏ r' ∈ Finset.univ.erase r, X r' (j r') := fun z => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun r' hr' => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
        rw [hprod (c • x), hprod x, Pi.smul_apply, smul_eq_mul]
        ring }

/-- Evaluation formula for `(A.kronPow k hk).map`. -/
theorem kronPow_map_apply (A : SocketedMap.{u} F) (k : ℕ) (hk : 0 < k)
    (X : ∀ r : Fin (A.kronPow k hk).arity,
      ModeTensor F ((A.kronPow k hk).inModes r) ((A.kronPow k hk).inIdx r))
    (j' : Position (A.kronPow k hk).outModes (A.kronPow k hk).outIdx) :
    (A.kronPow k hk).map X j' =
      ∑ j : (∀ r : Fin A.arity, Position (A.inModes r × ULift.{u} (Fin k))
          (fun p => A.inIdx r p.1)),
        (∏ t : Fin k, A.hatTensor (A.combinePos (fun r e => j r (e, ⟨t⟩))
          (fun e => j' (e, ⟨t⟩)))) * ∏ r : Fin A.arity, X r (j r) := rfl

/-- The fine-grained tensor `\hat{T}(A^{\otimes k})` is the `k`-fold outer product of
`\hat{T}(A)`. -/
theorem hatTensor_kronPow (A : SocketedMap.{u} F) (k : ℕ) (hk : 0 < k)
    (x : Position (A.kronPow k hk).AllModes (A.kronPow k hk).allIdx) :
    (A.kronPow k hk).hatTensor x =
      ∏ t : Fin k, A.hatTensor (fun e =>
        match e with
        | .inl ⟨r, m⟩ => x (.inl ⟨r, (m, ⟨t⟩)⟩)
        | .inr m => x (.inr (m, ⟨t⟩))) := by
  rw [hatTensor_eq_map_basis, kronPow_map_apply]
  let j₀ : ∀ r : Fin A.arity,
      Position (A.inModes r × ULift.{u} (Fin k)) (fun p => A.inIdx r p.1) :=
    fun r p => x (.inl ⟨r, p⟩)
  rw [Finset.sum_eq_single j₀]
  · exact mul_eq_of_right_eq_one
      (Finset.prod_eq_one fun r _ => basisTensor_self_of_dec (j₀ r))
      (Finset.prod_congr rfl fun t _ => congrArg A.hatTensor (funext fun e => by cases e <;> rfl))
  · intro j _ hj
    have hex : ∃ r, j r ≠ j₀ r := by
      by_contra h
      push Not at h
      exact hj (funext h)
    rcases hex with ⟨r, hr⟩
    exact mul_eq_zero_of_right_eq_zero
      (Finset.prod_eq_zero (Finset.mem_univ r) (basisTensor_ne_of_dec hr))
  · intro h; exact absurd (Finset.mem_univ j₀) h

end SocketedMap

end Papers.toc_v018a016
