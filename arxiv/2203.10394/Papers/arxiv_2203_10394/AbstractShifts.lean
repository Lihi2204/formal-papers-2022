module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10394.Constructions
public import Papers.arxiv_2203_10394.AbstractExpansiveness

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Abstract Shifts and Binary Product Expansiveness

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 3.2, together with the concrete binary product and coproduct
specializations of Section 3.1 Proposition (3). All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Binary product and coproduct expansiveness: `isPosGenerator_binProdCover_map_iff`,
  `isPosExpansive_binProdCover_map_iff`, `isGenerator_binProdCover_mapEquiv_iff`,
  `isExpansive_binProdCover_mapEquiv_iff`, `isPosGenerator_coprodCover_bool_iff`,
  `isPosExpansive_coprodCover_bool_iff`, `isGenerator_coprodCover_bool_iff`,
  `isExpansive_coprodCover_bool_iff`, `isPosGenerator_coprodCover_fin2_iff`,
  `isPosExpansive_coprodCover_fin2_iff`, `isGenerator_coprodCover_fin2_iff`,
  `isExpansive_coprodCover_fin2_iff`.
- Forward and twisted shifts on `ℕ`- and `ℤ`-indexed coproducts: `natForwardShift`,
  `intForwardShift`, `natTwistedShift`, `intTwistedShift`, `intTwistedShiftPerm`,
  `shiftSingleNat`, `shiftSingleInt`, `natShiftGenSet`, `intShiftGenSet`, and their morphism
  preservation theorems.
- Generator systems for shifts: `isPosGeneratorSystem_natTwistedShift`,
  `isGeneratorSystem_intTwistedShift`, `isPosGeneratorSystem_natForwardShift`,
  `isGeneratorSystem_intForwardShift`.
- Space entropy and shift entropy: `spaceEntropy`,
  `exists_isMeetCoverSpace_spaceEntropy_ne_abstractEntropy_id`,
  `abstractEntropy_natTwistedShift_le`, `abstractEntropy_natTwistedShift_eq_of_isEntropyHom`,
  `abstractEntropy_intTwistedShift_eq`, `abstractEntropy_natForwardShift_eq`,
  `abstractEntropy_intForwardShift_eq`.

## Formalization Notes

1. Section 3.2 (inline definition of $h(\mathscr{C})$): the identity
   $h(\mathscr{C}) = \sup_{\alpha \in \mathscr{C}} h(\alpha) = h(\mathrm{id}_{\mathscr{C}})$
   fails in general on finite unital meet entropy spaces, where $h(\mathrm{id}_{\mathscr{C}}) = 0$
   whereas $\sup_{\alpha \in \mathscr{C}} h(\alpha)$ can be strictly positive
   (`exists_isMeetCoverSpace_spaceEntropy_ne_abstractEntropy_id`). Using
   `spaceEntropy h := ⨆ α, h α`, all conclusions of  hold.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Binary Product and Coproduct Expansiveness -/

section BinaryProductExpansiveness

section BinProd

variable {C₁ C₂ : Type*} [Preorder C₁] [CoverMeet C₁] [IsCoverSpace C₁]
  [Preorder C₂] [CoverMeet C₂] [IsCoverSpace C₂]

private def binProdEquivProd : BinProdCover C₁ C₂ ≃ C₁ × C₂ where
  toFun p := (p.fst, p.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A cover in `BinProdCover C₁ C₂` is a positive generator for `BinProdCover.map lam₁ lam₂` iff
both coordinates are positive generators (Section 3.1, Proposition (3)). -/
theorem isPosGenerator_binProdCover_map_iff {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (p : BinProdCover C₁ C₂) :
    IsPosGenerator (BinProdCover.map lam₁ lam₂) p ↔
      IsPosGenerator lam₁ p.fst ∧ IsPosGenerator lam₂ p.snd :=
  isPosGenerator_of_prod_iff (binProdEquivProd (C₁ := C₁) (C₂ := C₂))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp [binProdEquivProd]) p

/-- `BinProdCover.map lam₁ lam₂` is positively expansive iff both `lam₁` and `lam₂` are
(Section 3.1, Proposition (3)). -/
theorem isPosExpansive_binProdCover_map_iff {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} :
    IsPosExpansive (BinProdCover.map lam₁ lam₂) ↔
      IsPosExpansive lam₁ ∧ IsPosExpansive lam₂ :=
  isPosExpansive_of_prod_iff (binProdEquivProd (C₁ := C₁) (C₂ := C₂))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp [binProdEquivProd])

/-- A cover in `BinProdCover C₁ C₂` is a two-sided generator for `BinProdCover.mapEquiv e₁ e₂` iff
both coordinates are two-sided generators (Section 3.1, Proposition (3)). -/
theorem isGenerator_binProdCover_mapEquiv_iff {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂}
    (p : BinProdCover C₁ C₂) :
    IsGenerator (BinProdCover.mapEquiv e₁ e₂) p ↔
      IsGenerator e₁ p.fst ∧ IsGenerator e₂ p.snd :=
  isGenerator_of_prod_iff (binProdEquivProd (C₁ := C₁) (C₂ := C₂))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp [binProdEquivProd]) p

/-- `BinProdCover.mapEquiv e₁ e₂` is expansive iff both `e₁` and `e₂` are
(Section 3.1, Proposition (3)). -/
theorem isExpansive_binProdCover_mapEquiv_iff {e₁ : Equiv.Perm C₁} {e₂ : Equiv.Perm C₂} :
    IsExpansive (BinProdCover.mapEquiv e₁ e₂) ↔ IsExpansive e₁ ∧ IsExpansive e₂ :=
  isExpansive_of_prod_iff (binProdEquivProd (C₁ := C₁) (C₂ := C₂))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp [binProdEquivProd])

end BinProd

section BinaryCoprodBool

variable {C : Bool → Type*} [∀ b, Preorder (C b)] [∀ b, CoverMeet (C b)] [∀ b, CoverOne (C b)]
  [∀ b, HasIdemCoverOne (C b)] [∀ b, IsCoverSpace (C b)]

private def coprodBoolEquivProd : CoprodCover C ≃ C true × C false where
  toFun α := (α.val true, α.val false)
  invFun x := ⟨fun b ↦ match b with | true => x.1 | false => x.2, Set.toFinite _⟩
  left_inv α := CoprodCover.ext (funext fun b ↦ by cases b <;> rfl)
  right_inv _ := rfl

omit [∀ b, CoverMeet (C b)] [∀ b, HasIdemCoverOne (C b)] [∀ b, IsCoverSpace (C b)] in
private lemma coprodBool_le_iff (p q : CoprodCover C) :
    p ≤ q ↔ p.val true ≤ q.val true ∧ p.val false ≤ q.val false :=
  ⟨fun h ↦ ⟨h true, h false⟩, fun h b ↦ by cases b <;> [exact h.2; exact h.1]⟩

/-- A cover in a `Bool`-indexed binary coproduct is a positive generator iff both coordinates are
positive generators (Section 3.1, Proposition (3)). -/
theorem isPosGenerator_coprodCover_bool_iff {lam : ∀ b : Bool, C b → C b}
    (hu : ∀ b, IsUnitalCoverMap (lam b)) (α : CoprodCover C) :
    IsPosGenerator (CoprodCover.map lam hu) α ↔
      IsPosGenerator (lam true) (α.val true) ∧ IsPosGenerator (lam false) (α.val false) :=
  isPosGenerator_of_prod_iff (coprodBoolEquivProd (C := C))
    coprodBool_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodBoolEquivProd]) α

/-- A `Bool`-indexed binary coproduct map is positively expansive iff both factors are
(Section 3.1, Proposition (3)). -/
theorem isPosExpansive_coprodCover_bool_iff {lam : ∀ b : Bool, C b → C b}
    (hu : ∀ b, IsUnitalCoverMap (lam b)) :
    IsPosExpansive (CoprodCover.map lam hu) ↔
      IsPosExpansive (lam true) ∧ IsPosExpansive (lam false) :=
  isPosExpansive_of_prod_iff (coprodBoolEquivProd (C := C))
    coprodBool_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodBoolEquivProd])

/-- A cover in a `Bool`-indexed binary coproduct is a two-sided generator iff both coordinates are
two-sided generators (Section 3.1, Proposition (3)). -/
theorem isGenerator_coprodCover_bool_iff {e : ∀ b : Bool, Equiv.Perm (C b)}
    (he : ∀ b, IsUnitalCoverMap (e b)) (α : CoprodCover C) :
    IsGenerator (CoprodCover.mapEquiv e he) α ↔
      IsGenerator (e true) (α.val true) ∧ IsGenerator (e false) (α.val false) :=
  isGenerator_of_prod_iff (coprodBoolEquivProd (C := C))
    coprodBool_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodBoolEquivProd]) α

/-- A `Bool`-indexed binary coproduct permutation is expansive iff both factors are
(Section 3.1, Proposition (3)). -/
theorem isExpansive_coprodCover_bool_iff {e : ∀ b : Bool, Equiv.Perm (C b)}
    (he : ∀ b, IsUnitalCoverMap (e b)) :
    IsExpansive (CoprodCover.mapEquiv e he) ↔ IsExpansive (e true) ∧ IsExpansive (e false) :=
  isExpansive_of_prod_iff (coprodBoolEquivProd (C := C))
    coprodBool_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodBoolEquivProd])

end BinaryCoprodBool

section BinaryCoprodFin2

variable {C : Fin 2 → Type*} [∀ i, Preorder (C i)] [∀ i, CoverMeet (C i)] [∀ i, CoverOne (C i)]
  [∀ i, HasIdemCoverOne (C i)] [∀ i, IsCoverSpace (C i)]

private def coprodFin2EquivProd : CoprodCover C ≃ C 0 × C 1 where
  toFun α := (α.val 0, α.val 1)
  invFun x := ⟨fun i ↦ match i with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2, Set.toFinite _⟩
  left_inv α := CoprodCover.ext (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv _ := rfl

omit [∀ i, CoverMeet (C i)] [∀ i, HasIdemCoverOne (C i)] [∀ i, IsCoverSpace (C i)] in
private lemma coprodFin2_le_iff (p q : CoprodCover C) :
    p ≤ q ↔ p.val 0 ≤ q.val 0 ∧ p.val 1 ≤ q.val 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩

/-- A cover in a `Fin 2`-indexed binary coproduct is a positive generator iff both coordinates are
positive generators (Section 3.1, Proposition (3)). -/
theorem isPosGenerator_coprodCover_fin2_iff {lam : ∀ i : Fin 2, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) (α : CoprodCover C) :
    IsPosGenerator (CoprodCover.map lam hu) α ↔
      IsPosGenerator (lam 0) (α.val 0) ∧ IsPosGenerator (lam 1) (α.val 1) :=
  isPosGenerator_of_prod_iff (coprodFin2EquivProd (C := C))
    coprodFin2_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodFin2EquivProd]) α

/-- A `Fin 2`-indexed binary coproduct map is positively expansive iff both factors are
(Section 3.1, Proposition (3)). -/
theorem isPosExpansive_coprodCover_fin2_iff {lam : ∀ i : Fin 2, C i → C i}
    (hu : ∀ i, IsUnitalCoverMap (lam i)) :
    IsPosExpansive (CoprodCover.map lam hu) ↔ IsPosExpansive (lam 0) ∧ IsPosExpansive (lam 1) :=
  isPosExpansive_of_prod_iff (coprodFin2EquivProd (C := C))
    coprodFin2_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodFin2EquivProd])

/-- A cover in a `Fin 2`-indexed binary coproduct is a two-sided generator iff both coordinates are
two-sided generators (Section 3.1, Proposition (3)). -/
theorem isGenerator_coprodCover_fin2_iff {e : ∀ i : Fin 2, Equiv.Perm (C i)}
    (he : ∀ i, IsUnitalCoverMap (e i)) (α : CoprodCover C) :
    IsGenerator (CoprodCover.mapEquiv e he) α ↔
      IsGenerator (e 0) (α.val 0) ∧ IsGenerator (e 1) (α.val 1) :=
  isGenerator_of_prod_iff (coprodFin2EquivProd (C := C))
    coprodFin2_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodFin2EquivProd]) α

/-- A `Fin 2`-indexed binary coproduct permutation is expansive iff both factors are
(Section 3.1, Proposition (3)). -/
theorem isExpansive_coprodCover_fin2_iff {e : ∀ i : Fin 2, Equiv.Perm (C i)}
    (he : ∀ i, IsUnitalCoverMap (e i)) :
    IsExpansive (CoprodCover.mapEquiv e he) ↔ IsExpansive (e 0) ∧ IsExpansive (e 1) :=
  isExpansive_of_prod_iff (coprodFin2EquivProd (C := C))
    coprodFin2_le_iff (fun _ _ ↦ rfl) (fun _ ↦ by simp [coprodFin2EquivProd])

end BinaryCoprodFin2

end BinaryProductExpansiveness

/-! ### Forward Shifts and Twisted Shifts -/

section ShiftDefinitions

variable {C : Type*} [CoverOne C]

/-- One-sided forward shift $s^{\mathbb{N}}$ on $\bigoplus_{n \in \mathbb{N}} \mathscr{C}$,
sending $(\alpha_n)$ to $(\mathbf{1}, \alpha_0, \alpha_1, \dots)$ (Section 3.2). -/
def natForwardShift (α : CoprodCover (fun _ : ℕ ↦ C)) : CoprodCover (fun _ : ℕ ↦ C) where
  val
    | 0 => 𝟙ᶜ
    | n + 1 => α.val n
  finite_support := (α.finite_support.image Nat.succ).subset fun n hn ↦ by
    cases n with
    | zero => exact absurd rfl hn
    | succ k => exact ⟨k, hn, rfl⟩

/-- Value of `natForwardShift α` at coordinate `0`. -/
@[simp, grind =] theorem natForwardShift_val_zero (α : CoprodCover (fun _ : ℕ ↦ C)) :
    (natForwardShift α).val 0 = 𝟙ᶜ := by rfl

/-- Value of `natForwardShift α` at coordinate `n + 1`. -/
@[simp, grind =] theorem natForwardShift_val_succ (α : CoprodCover (fun _ : ℕ ↦ C)) (n : ℕ) :
    (natForwardShift α).val (n + 1) = α.val n := by rfl

/-- Two-sided forward shift $s^{\mathbb{Z}}$ on $\bigoplus_{i \in \mathbb{Z}} \mathscr{C}$,
sending $(\alpha_i)$ to $(\alpha_{i - 1})$ (Section 3.2). -/
def intForwardShift : Equiv.Perm (CoprodCover (fun _ : ℤ ↦ C)) where
  toFun α := ⟨fun i ↦ α.val (i - 1), (α.finite_support.image (· + 1)).subset fun i hi ↦
    ⟨i - 1, hi, sub_add_cancel i 1⟩⟩
  invFun α := ⟨fun i ↦ α.val (i + 1), (α.finite_support.image (· - 1)).subset fun i hi ↦
    ⟨i + 1, hi, add_sub_cancel_right i 1⟩⟩
  left_inv α := CoprodCover.ext (funext fun i ↦ by dsimp; rw [add_sub_cancel_right])
  right_inv α := CoprodCover.ext (funext fun i ↦ by dsimp; rw [sub_add_cancel])

/-- Value of `intForwardShift α` at coordinate `i`. -/
@[simp, grind =] theorem intForwardShift_val (α : CoprodCover (fun _ : ℤ ↦ C)) (i : ℤ) :
    (intForwardShift α).val i = α.val (i - 1) := by rfl

/-- Value of `intForwardShift.symm α` at coordinate `i`. -/
@[simp, grind =] theorem intForwardShift_symm_val (α : CoprodCover (fun _ : ℤ ↦ C)) (i : ℤ) :
    (intForwardShift.symm α).val i = α.val (i + 1) := by rfl

/-- One-sided twisted shift $s_\lambda^{\mathbb{N}} = s^{\mathbb{N}} \circ \lambda^{\mathbb{N}}$
on $\bigoplus_{n \in \mathbb{N}} \mathscr{C}$ (Section 3.2). -/
def natTwistedShift (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℕ ↦ C)) : CoprodCover (fun _ : ℕ ↦ C) :=
  natForwardShift (CoprodCover.map (fun _ ↦ lam) (fun _ ↦ hlam) α)

/-- Definitional unfolding of `natTwistedShift`. -/
theorem natTwistedShift_def (lam : C → C) (hlam : IsUnitalCoverMap lam) :
    natTwistedShift lam hlam =
      natForwardShift ∘ CoprodCover.map (fun _ : ℕ ↦ lam) (fun _ ↦ hlam) := by rfl

/-- Value of `natTwistedShift lam hlam α` at coordinate `0`. -/
@[simp, grind =] theorem natTwistedShift_val_zero (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℕ ↦ C)) : (natTwistedShift lam hlam α).val 0 = 𝟙ᶜ := by rfl

/-- Value of `natTwistedShift lam hlam α` at coordinate `n + 1`. -/
@[simp, grind =] theorem natTwistedShift_val_succ (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℕ ↦ C)) (n : ℕ) :
    (natTwistedShift lam hlam α).val (n + 1) = lam (α.val n) := by
  simp [natTwistedShift]

/-- Commutation $s_\lambda^{\mathbb{N}} = \lambda^{\mathbb{N}} \circ s^{\mathbb{N}}$. -/
theorem natTwistedShift_eq_map_comp (lam : C → C) (hlam : IsUnitalCoverMap lam) :
    natTwistedShift lam hlam =
      CoprodCover.map (fun _ : ℕ ↦ lam) (fun _ ↦ hlam) ∘ natForwardShift := by
  funext α; ext n; cases n with
  | zero => simp [show lam 𝟙ᶜ = 𝟙ᶜ from hlam]
  | succ k => simp

/-- The identity-twisted one-sided shift coincides with `natForwardShift`. -/
@[simp] theorem natTwistedShift_id (h : IsUnitalCoverMap (id : C → C)) :
    natTwistedShift id h = natForwardShift := by
  funext α; ext n; cases n <;> simp

/-- Two-sided twisted shift $s_\lambda^{\mathbb{Z}} = s^{\mathbb{Z}} \circ \lambda^{\mathbb{Z}}$
on $\bigoplus_{i \in \mathbb{Z}} \mathscr{C}$ (Section 3.2). -/
def intTwistedShift (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℤ ↦ C)) : CoprodCover (fun _ : ℤ ↦ C) :=
  intForwardShift (CoprodCover.map (fun _ ↦ lam) (fun _ ↦ hlam) α)

/-- Definitional unfolding of `intTwistedShift`. -/
theorem intTwistedShift_def (lam : C → C) (hlam : IsUnitalCoverMap lam) :
    intTwistedShift lam hlam =
      intForwardShift ∘ CoprodCover.map (fun _ : ℤ ↦ lam) (fun _ ↦ hlam) := by rfl

/-- Value of `intTwistedShift lam hlam α` at coordinate `i`. -/
@[simp, grind =] theorem intTwistedShift_val (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℤ ↦ C)) (i : ℤ) :
    (intTwistedShift lam hlam α).val i = lam (α.val (i - 1)) := by
  simp [intTwistedShift]

/-- Commutation $s_\lambda^{\mathbb{Z}} = \lambda^{\mathbb{Z}} \circ s^{\mathbb{Z}}$. -/
theorem intTwistedShift_eq_map_comp (lam : C → C) (hlam : IsUnitalCoverMap lam) :
    intTwistedShift lam hlam =
      CoprodCover.map (fun _ : ℤ ↦ lam) (fun _ ↦ hlam) ∘ intForwardShift := by
  funext α; ext i; simp

/-- The identity-twisted two-sided shift coincides with `intForwardShift`. -/
@[simp] theorem intTwistedShift_id (h : IsUnitalCoverMap (id : C → C)) :
    intTwistedShift id h = ⇑(intForwardShift (C := C)) := by
  funext α; ext i; simp

/-- Two-sided twisted shift permutation $s_e^{\mathbb{Z}}$ induced by a unital permutation `e`. -/
def intTwistedShiftPerm (e : Equiv.Perm C) (he : IsUnitalCoverMap e) :
    Equiv.Perm (CoprodCover (fun _ : ℤ ↦ C)) :=
  (CoprodCover.mapEquiv (fun _ : ℤ ↦ e) (fun _ ↦ he)).trans intForwardShift

/-- Underlying map of `intTwistedShiftPerm e he` is `intTwistedShift e he`. -/
@[simp] theorem intTwistedShiftPerm_apply (e : Equiv.Perm C) (he : IsUnitalCoverMap e)
    (α : CoprodCover (fun _ : ℤ ↦ C)) :
    intTwistedShiftPerm e he α = intTwistedShift e he α := by
  simp [intTwistedShiftPerm, intTwistedShift]

/-- Value of `intTwistedShiftPerm e he` at coordinate `i`. -/
theorem intTwistedShiftPerm_val (e : Equiv.Perm C) (he : IsUnitalCoverMap e)
    (α : CoprodCover (fun _ : ℤ ↦ C)) (i : ℤ) :
    (intTwistedShiftPerm e he α).val i = e (α.val (i - 1)) := by
  simp

/-- Value of `(intTwistedShiftPerm e he).symm` at coordinate `i`. -/
@[simp, grind =] theorem intTwistedShiftPerm_symm_val (e : Equiv.Perm C) (he : IsUnitalCoverMap e)
    (α : CoprodCover (fun _ : ℤ ↦ C)) (i : ℤ) :
    ((intTwistedShiftPerm e he).symm α).val i = e.symm (α.val (i + 1)) := by
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have h := congrArg (fun γ : CoprodCover (fun _ : ℤ ↦ C) ↦ γ.val (i + 1))
    ((intTwistedShiftPerm e he).apply_symm_apply α)
  rw [intTwistedShiftPerm_val, add_sub_cancel_right] at h
  exact h

/-- The identity-twisted shift permutation equals `intForwardShift`. -/
@[simp] theorem intTwistedShiftPerm_refl (h : IsUnitalCoverMap (Equiv.refl C)) :
    intTwistedShiftPerm (Equiv.refl C) h = intForwardShift := by
  ext α i; simp

/-- Coordinate-`0` embedding $\bar{\alpha} \in \bigoplus_{n \in \mathbb{N}} \mathscr{C}$. -/
noncomputable def shiftSingleNat (α : C) : CoprodCover (fun _ : ℕ ↦ C) :=
  CoprodCover.single (0 : ℕ) α

/-- Definitional unfolding of `shiftSingleNat`. -/
theorem shiftSingleNat_def :
    shiftSingleNat (C := C) = CoprodCover.single (C := fun _ : ℕ ↦ C) (0 : ℕ) := by rfl

/-- Coordinate `0` of `shiftSingleNat α`. -/
@[simp] theorem shiftSingleNat_val_zero (α : C) : (shiftSingleNat α).val 0 = α :=
  CoprodCover.single_val_self (C := fun _ : ℕ ↦ C) 0 α

/-- Positive coordinates of `shiftSingleNat α` equal `𝟙ᶜ`. -/
@[simp] theorem shiftSingleNat_val_succ (α : C) (n : ℕ) : (shiftSingleNat α).val (n + 1) = 𝟙ᶜ :=
  CoprodCover.single_val_ne (C := fun _ : ℕ ↦ C) (Nat.succ_ne_zero n) α

/-- Coordinate-`0` embedding $\bar{\alpha} \in \bigoplus_{i \in \mathbb{Z}} \mathscr{C}$. -/
noncomputable def shiftSingleInt (α : C) : CoprodCover (fun _ : ℤ ↦ C) :=
  CoprodCover.single (0 : ℤ) α

/-- Definitional unfolding of `shiftSingleInt`. -/
theorem shiftSingleInt_def :
    shiftSingleInt (C := C) = CoprodCover.single (C := fun _ : ℤ ↦ C) (0 : ℤ) := by rfl

/-- Coordinate `0` of `shiftSingleInt α`. -/
@[simp] theorem shiftSingleInt_val_zero (α : C) : (shiftSingleInt α).val 0 = α :=
  CoprodCover.single_val_self (C := fun _ : ℤ ↦ C) 0 α

/-- Nonzero coordinates of `shiftSingleInt α` equal `𝟙ᶜ`. -/
theorem shiftSingleInt_val_ne {i : ℤ} (hi : i ≠ 0) (α : C) : (shiftSingleInt α).val i = 𝟙ᶜ :=
  CoprodCover.single_val_ne (C := fun _ : ℤ ↦ C) hi α

end ShiftDefinitions

/-- Generator family $\mathscr{A}_{\mathbb{N}} = \{\bar{\alpha} : \alpha \in \mathscr{C}\}$. -/
noncomputable def natShiftGenSet (C : Type*) [CoverOne C] : Set (CoprodCover (fun _ : ℕ ↦ C)) :=
  Set.range (shiftSingleNat (C := C))

/-- Generator family $\mathscr{A}_{\mathbb{Z}} = \{\bar{\alpha} : \alpha \in \mathscr{C}\}$. -/
noncomputable def intShiftGenSet (C : Type*) [CoverOne C] : Set (CoprodCover (fun _ : ℤ ↦ C)) :=
  Set.range (shiftSingleInt (C := C))

section ShiftIterates

variable {C : Type*} [CoverOne C]

/-- Definitional unfolding of `natShiftGenSet`. -/
theorem natShiftGenSet_def : natShiftGenSet C = Set.range (shiftSingleNat (C := C)) := by rfl

/-- Definitional unfolding of `intShiftGenSet`. -/
theorem intShiftGenSet_def : intShiftGenSet C = Set.range (shiftSingleInt (C := C)) := by rfl

/-- Membership characterization for `natShiftGenSet`. -/
@[simp, grind =] theorem mem_natShiftGenSet {γ : CoprodCover (fun _ : ℕ ↦ C)} :
    γ ∈ natShiftGenSet C ↔ ∃ α : C, shiftSingleNat α = γ := Iff.rfl

/-- Membership characterization for `intShiftGenSet`. -/
@[simp, grind =] theorem mem_intShiftGenSet {γ : CoprodCover (fun _ : ℤ ↦ C)} :
    γ ∈ intShiftGenSet C ↔ ∃ α : C, shiftSingleInt α = γ := Iff.rfl

/-- Coordinate formula for iterates of `natTwistedShift`. -/
theorem natTwistedShift_iterate_val (lam : C → C) (hlam : IsUnitalCoverMap lam)
    (α : CoprodCover (fun _ : ℕ ↦ C)) (k n : ℕ) :
    ((natTwistedShift lam hlam)^[k] α).val n = if k ≤ n then lam^[k] (α.val (n - k)) else 𝟙ᶜ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp
    | succ m =>
      rw [natTwistedShift_val_succ, ih m]
      by_cases hkm : k ≤ m
      · have hsucc : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
        simp [hkm, hsucc, Function.iterate_succ_apply']
      · have hnsucc : ¬ k + 1 ≤ m + 1 := fun h ↦ hkm (Nat.le_of_succ_le_succ h)
        simp [hkm, hnsucc, show lam 𝟙ᶜ = 𝟙ᶜ from hlam]

/-- Coordinate formula for iterates of `natForwardShift`. -/
theorem natForwardShift_iterate_val (α : CoprodCover (fun _ : ℕ ↦ C)) (k n : ℕ) :
    (natForwardShift^[k] α).val n = if k ≤ n then α.val (n - k) else 𝟙ᶜ := by
  simpa only [natTwistedShift_id (rfl : IsUnitalCoverMap (id : C → C)), Function.iterate_id,
    id_eq] using natTwistedShift_iterate_val id rfl α k n

/-- Coordinate formula for integer powers of `intTwistedShiftPerm`. -/
theorem intTwistedShiftPerm_zpow_val (e : Equiv.Perm C) (he : IsUnitalCoverMap e)
    (α : CoprodCover (fun _ : ℤ ↦ C)) (k i : ℤ) :
    ((intTwistedShiftPerm e he ^ k) α).val i = (e ^ k) (α.val (i - k)) := by
  have hpos : ∀ (n : ℕ) (i : ℤ),
      ((⇑(intTwistedShiftPerm e he))^[n] α).val i = (⇑e)^[n] (α.val (i - n)) := fun n ↦ by
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', intTwistedShiftPerm_val, ih (i - 1),
        Function.iterate_succ_apply', sub_sub, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
  have hneg : ∀ (n : ℕ) (i : ℤ),
      ((⇑(intTwistedShiftPerm e he).symm)^[n] α).val i = (⇑e.symm)^[n] (α.val (i + n)) := fun n ↦ by
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', intTwistedShiftPerm_symm_val, ih (i + 1),
        Function.iterate_succ_apply', add_assoc, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
  cases k with
  | ofNat n =>
    change ((intTwistedShiftPerm e he ^ n) α).val i = (e ^ n) (α.val (i - (n : ℤ)))
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]; exact hpos n i
  | negSucc n =>
    have hc₁ : (⇑(intTwistedShiftPerm e he ^ Int.negSucc n) : _ → _) =
        (⇑(intTwistedShiftPerm e he).symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have hc₂ : (⇑(e ^ Int.negSucc n) : C → C) = (⇑e.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    have hidx : i - Int.negSucc n = i + ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hc₁, hc₂, hidx]; exact hneg (n + 1) i

/-- Coordinate formula for integer powers of `intForwardShift`. -/
theorem intForwardShift_zpow_val (α : CoprodCover (fun _ : ℤ ↦ C)) (k i : ℤ) :
    ((intForwardShift ^ k) α).val i = α.val (i - k) := by
  have h := intTwistedShiftPerm_zpow_val (Equiv.refl C) rfl α k i
  rw [intTwistedShiftPerm_refl (rfl : IsUnitalCoverMap (Equiv.refl C))] at h
  have h1 : (Equiv.refl C : Equiv.Perm C) ^ k = 1 := one_zpow k
  simpa only [h1, Equiv.Perm.coe_one, id_eq] using h

/-- `natForwardShift` is unital. -/
theorem isUnitalCoverMap_natForwardShift : IsUnitalCoverMap (natForwardShift (C := C)) := by
  ext n; cases n <;> rfl

/-- `intForwardShift` is unital. -/
theorem isUnitalCoverMap_intForwardShift : IsUnitalCoverMap (⇑(intForwardShift (C := C))) := by
  ext i; rfl

/-- `natTwistedShift lam hlam` is unital. -/
theorem isUnitalCoverMap_natTwistedShift {lam : C → C} (hlam : IsUnitalCoverMap lam) :
    IsUnitalCoverMap (natTwistedShift lam hlam) := by
  ext n; cases n with
  | zero => simp
  | succ k => simp [show lam 𝟙ᶜ = 𝟙ᶜ from hlam]

/-- `intTwistedShift lam hlam` is unital. -/
theorem isUnitalCoverMap_intTwistedShift {lam : C → C} (hlam : IsUnitalCoverMap lam) :
    IsUnitalCoverMap (intTwistedShift lam hlam) := by
  ext i; simp [show lam 𝟙ᶜ = 𝟙ᶜ from hlam]

end ShiftIterates

/-! ### Morphism Preservation for Shifts -/

section ShiftMorphisms

variable {C : Type*} [Preorder C] [CoverOne C]

/-- `natForwardShift` is monotone. -/
theorem monotone_natForwardShift : Monotone (natForwardShift (C := C)) := fun _ _ hab n ↦ by
  cases n with
  | zero => exact le_rfl
  | succ k => exact hab k

/-- `intForwardShift` is bi-monotone. -/
theorem isBiMonotone_intForwardShift : IsBiMonotone (intForwardShift (C := C)) :=
  ⟨fun _ _ hab i ↦ hab (i - 1), fun _ _ hab i ↦ hab (i + 1)⟩

/-- `natTwistedShift lam hlam` is monotone when `lam` is monotone. -/
theorem monotone_natTwistedShift {lam : C → C} (hlam : IsUnitalCoverMap lam)
    (hmono : Monotone lam) : Monotone (natTwistedShift lam hlam) :=
  monotone_natForwardShift.comp (CoprodCover.monotone_map (fun _ ↦ hlam) (fun _ ↦ hmono))

/-- `intTwistedShift lam hlam` is monotone when `lam` is monotone. -/
theorem monotone_intTwistedShift {lam : C → C} (hlam : IsUnitalCoverMap lam)
    (hmono : Monotone lam) : Monotone (intTwistedShift lam hlam) :=
  isBiMonotone_intForwardShift.1.comp (CoprodCover.monotone_map (fun _ ↦ hlam) (fun _ ↦ hmono))

/-- `intTwistedShiftPerm e he` is bi-monotone when `e` is bi-monotone. -/
theorem isBiMonotone_intTwistedShiftPerm {e : Equiv.Perm C} (he : IsUnitalCoverMap e)
    (hbi : IsBiMonotone e) : IsBiMonotone (intTwistedShiftPerm e he) :=
  ⟨fun _ _ hab i ↦ by simpa [intTwistedShiftPerm_val] using hbi.1 (hab (i - 1)),
   fun _ _ hab i ↦ by simpa [intTwistedShiftPerm_symm_val] using hbi.2 (hab (i + 1))⟩

section MeetMorphisms

variable [CoverMeet C] [HasIdemCoverOne C]

/-- `natForwardShift` is a cover morphism. -/
theorem isCoverMorphism_natForwardShift : IsCoverMorphism (natForwardShift (C := C)) :=
  ⟨monotone_natForwardShift, fun _ _ ↦ CoprodCover.coverEquiv_iff.mpr fun n ↦ by
    cases n with
    | zero =>
      change (𝟙ᶜ : C) ≈ᶜ 𝟙ᶜ ⊓ᶜ 𝟙ᶜ
      rw [HasIdemCoverOne.one_meet_one]
    | succ k => exact coverEquiv_rfl⟩

/-- `natForwardShift` is an entropy homomorphism when `h 𝟙ᶜ = 0`. -/
theorem isEntropyHom_natForwardShift {h : C → ℝ≥0∞} (h0 : h 𝟙ᶜ = 0) :
    IsEntropyHom (coprodEntropy fun _ : ℕ ↦ h) (coprodEntropy fun _ : ℕ ↦ h)
      (natForwardShift (C := C)) :=
  ⟨isCoverMorphism_natForwardShift.1, isCoverMorphism_natForwardShift.2, fun α ↦ by
    rw [coprodEntropy_apply, coprodEntropy_apply,
      tsum_eq_zero_add' (f := fun n : ℕ ↦ h ((natForwardShift α).val n)) CompleteLattice.summable]
    simp [h0]⟩

/-- `intForwardShift` is an entropy isomorphism for any entropy function `h`. -/
theorem isEntropyIso_intForwardShift (h : C → ℝ≥0∞) :
    IsEntropyIso (coprodEntropy fun _ : ℤ ↦ h) (coprodEntropy fun _ : ℤ ↦ h)
      (intForwardShift (C := C)) :=
  ⟨⟨isBiMonotone_intForwardShift.1, fun _ _ ↦ coverEquiv_rfl, fun α ↦ by
      rw [coprodEntropy_apply, coprodEntropy_apply]
      exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) fun i : ℤ ↦ h (α.val i)⟩,
   ⟨isBiMonotone_intForwardShift.2, fun _ _ ↦ coverEquiv_rfl, fun α ↦ by
      rw [coprodEntropy_apply, coprodEntropy_apply]
      exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) fun i : ℤ ↦ h (α.val i)⟩⟩

/-- `natTwistedShift` preserves cover morphisms. -/
theorem isCoverMorphism_natTwistedShift {lam : C → C} (hu : IsUnitalCoverMap lam)
    (hlam : IsCoverMorphism lam) : IsCoverMorphism (natTwistedShift lam hu) :=
  isCoverMorphism_comp isCoverMorphism_natForwardShift
    (CoprodCover.isCoverMorphism_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `natTwistedShift` preserves lower maps when `h 𝟙ᶜ = 0`. -/
theorem isLowerMap_natTwistedShift {h : C → ℝ≥0∞} (h0 : h 𝟙ᶜ = 0) {lam : C → C}
    (hu : IsUnitalCoverMap lam) (hlam : IsLowerMap h h lam) :
    IsLowerMap (coprodEntropy fun _ : ℕ ↦ h) (coprodEntropy fun _ : ℕ ↦ h)
      (natTwistedShift lam hu) :=
  isLowerMap_comp (isEntropyHom_natForwardShift h0).toIsLowerMorphism.toIsLowerMap
    (CoprodCover.isLowerMap_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `natTwistedShift` preserves lower morphisms when `h 𝟙ᶜ = 0`. -/
theorem isLowerMorphism_natTwistedShift {h : C → ℝ≥0∞} (h0 : h 𝟙ᶜ = 0) {lam : C → C}
    (hu : IsUnitalCoverMap lam) (hlam : IsLowerMorphism h h lam) :
    IsLowerMorphism (coprodEntropy fun _ : ℕ ↦ h) (coprodEntropy fun _ : ℕ ↦ h)
      (natTwistedShift lam hu) :=
  isLowerMorphism_comp (isEntropyHom_natForwardShift h0).toIsLowerMorphism
    (CoprodCover.isLowerMorphism_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `natTwistedShift` preserves entropy homomorphisms when `h 𝟙ᶜ = 0`. -/
theorem isEntropyHom_natTwistedShift {h : C → ℝ≥0∞} (h0 : h 𝟙ᶜ = 0) {lam : C → C}
    (hu : IsUnitalCoverMap lam) (hlam : IsEntropyHom h h lam) :
    IsEntropyHom (coprodEntropy fun _ : ℕ ↦ h) (coprodEntropy fun _ : ℕ ↦ h)
      (natTwistedShift lam hu) :=
  isEntropyHom_comp (isEntropyHom_natForwardShift h0)
    (CoprodCover.isEntropyHom_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `intTwistedShift` preserves cover morphisms. -/
theorem isCoverMorphism_intTwistedShift {lam : C → C} (hu : IsUnitalCoverMap lam)
    (hlam : IsCoverMorphism lam) : IsCoverMorphism (intTwistedShift lam hu) :=
  isCoverMorphism_comp (isEntropyIso_intForwardShift (fun _ ↦ 0)).1.toIsCoverMorphism
    (CoprodCover.isCoverMorphism_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `intTwistedShift` preserves lower morphisms. -/
theorem isLowerMorphism_intTwistedShift {h : C → ℝ≥0∞} {lam : C → C}
    (hu : IsUnitalCoverMap lam) (hlam : IsLowerMorphism h h lam) :
    IsLowerMorphism (coprodEntropy fun _ : ℤ ↦ h) (coprodEntropy fun _ : ℤ ↦ h)
      (intTwistedShift lam hu) :=
  isLowerMorphism_comp (isEntropyIso_intForwardShift h).1.toIsLowerMorphism
    (CoprodCover.isLowerMorphism_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `intTwistedShift` preserves entropy homomorphisms. -/
theorem isEntropyHom_intTwistedShift {h : C → ℝ≥0∞} {lam : C → C}
    (hu : IsUnitalCoverMap lam) (hlam : IsEntropyHom h h lam) :
    IsEntropyHom (coprodEntropy fun _ : ℤ ↦ h) (coprodEntropy fun _ : ℤ ↦ h)
      (intTwistedShift lam hu) :=
  isEntropyHom_comp (isEntropyIso_intForwardShift h).1
    (CoprodCover.isEntropyHom_map (fun _ ↦ hu) (fun _ ↦ hlam))

/-- `intTwistedShiftPerm` preserves entropy isomorphisms. -/
theorem isEntropyIso_intTwistedShiftPerm {h : C → ℝ≥0∞} {e : Equiv.Perm C}
    (hu : IsUnitalCoverMap e) (he : IsEntropyIso h h e) :
    IsEntropyIso (coprodEntropy fun _ : ℤ ↦ h) (coprodEntropy fun _ : ℤ ↦ h)
      (intTwistedShiftPerm e hu) :=
  (CoprodCover.isEntropyIso_mapEquiv (fun _ ↦ hu) (fun _ ↦ he)).trans
    (isEntropyIso_intForwardShift h)

end MeetMorphisms

end ShiftMorphisms

/-! ### Generator Systems for Shifts -/

section ShiftGenerators

private lemma coprodCover_iterMeet_val {I : Type*} {D : I → Type*} [∀ i, CoverMeet (D i)]
    [∀ i, CoverOne (D i)] [∀ i, HasIdemCoverOne (D i)] (f : ℕ → CoprodCover D) (n m : ℕ) (i : I) :
    (iterMeet f n m).val i = iterMeet (fun k ↦ (f k).val i) n m := by
  by_cases hnm : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
        iterMeet_succ_right _ (by omega), CoprodCover.meet_val, ih (Nat.le_add_right n d)]
  · rw [iterMeet_of_le f (le_of_not_ge hnm), iterMeet_of_le _ (le_of_not_ge hnm)]

private lemma iterMeet_eq_one {C : Type*} [CoverMeet C] [CoverOne C] [HasIdemCoverOne C]
    (f : ℕ → C) {n m : ℕ} (hnm : n ≤ m)
    (h1 : ∀ k, n ≤ k → k ≤ m → f k = 𝟙ᶜ) : iterMeet f n m = 𝟙ᶜ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using h1 n le_rfl le_rfl
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
      ih (Nat.le_add_right n d) fun k hk1 hk2 ↦ h1 k hk1 (by omega),
      h1 (n + d + 1) (by omega) le_rfl, HasIdemCoverOne.one_meet_one]

private lemma unital_iterate {C : Type*} [CoverOne C] {lam : C → C} (hlam : IsUnitalCoverMap lam) :
    ∀ k : ℕ, lam^[k] 𝟙ᶜ = 𝟙ᶜ
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', unital_iterate hlam k]; exact hlam

private lemma unital_zpow {C : Type*} [CoverOne C] {e : Equiv.Perm C} (he : IsUnitalCoverMap e)
    (k : ℤ) : (e ^ k) 𝟙ᶜ = 𝟙ᶜ := by
  have hsymm : IsUnitalCoverMap e.symm := e.injective (by simp [show e 𝟙ᶜ = 𝟙ᶜ from he])
  cases k with
  | ofNat n =>
    change (e ^ n) 𝟙ᶜ = 𝟙ᶜ; rw [Equiv.Perm.coe_pow]; exact unital_iterate he n
  | negSucc n =>
    have hc : (⇑(e ^ Int.negSucc n) : C → C) = (⇑e.symm)^[n + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hc]; exact unital_iterate hsymm (n + 1)

private lemma isCofinalMap_iterate {C : Type*} [Preorder C] {lam : C → C}
    (hcof : IsCofinalMap lam) (hmono : Monotone lam) : ∀ k : ℕ, IsCofinalMap (lam^[k])
  | 0 => isCofinalMap_id
  | k + 1 => by
    rw [Function.iterate_succ']
    exact isCofinalMap_comp hcof (isCofinalMap_iterate hcof hmono k) hmono

variable {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C] [HasIdemCoverOne C]

private lemma iterMeet_eq_one_except [IsCoverSpace C] [IsUnitalCoverSpace C]
    (f : ℕ → C) {n m j : ℕ} (hnj : n ≤ j) (hjm : j ≤ m)
    (h1 : ∀ k, n ≤ k → k ≤ m → k ≠ j → f k = 𝟙ᶜ) : iterMeet f n m ≈ᶜ f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hnj.trans hjm)
  induction d with
  | zero =>
    have hj : j = n := le_antisymm (by simpa using hjm) hnj
    subst hj; simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega)]
    by_cases hje : j = n + d + 1
    · subst hje
      rw [iterMeet_eq_one f (Nat.le_add_right n d) fun k hk1 hk2 ↦ h1 k hk1 (by omega) (by omega)]
      exact IsUnitalCoverSpace.one_meet (f (n + d + 1))
    · have hjle : j ≤ n + d := by omega
      rw [h1 (n + d + 1) (by omega) le_rfl (Ne.symm hje)]
      exact (IsCoverSpace.coverEquiv_meet
        (ih hjle fun k hk1 hk2 hne ↦ h1 k hk1 (by omega) hne)
        coverEquiv_rfl).trans (IsUnitalCoverSpace.meet_one (f j))

private lemma dynCover_natTwistedShift_single_val_le [IsCoverSpace C] [IsUnitalCoverSpace C]
    {lam : C → C} (hlam : IsUnitalCoverMap lam) (α : C) {m i : ℕ} (hi : i ≤ m) :
    (dynCover (natTwistedShift lam hlam) (shiftSingleNat α) 0 m).val i ≈ᶜ lam^[i] α := by
  rw [dynCover_def, coprodCover_iterMeet_val]
  have hcoord : ∀ k : ℕ, ((natTwistedShift lam hlam)^[k] (shiftSingleNat α)).val i =
      if i = k then lam^[k] α else 𝟙ᶜ := fun k ↦ by
    rw [natTwistedShift_iterate_val]
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hki : k ≤ i
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i - k ≠ 0 by omega)
        simp [hik, hki, hr, unital_iterate hlam k]
      · simp [hik, hki]
  have hrec := iterMeet_eq_one_except
    (fun k ↦ ((natTwistedShift lam hlam)^[k] (shiftSingleNat α)).val i)
    (Nat.zero_le i) hi fun k _ _ hne ↦ by
      rw [hcoord k]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
  simpa [hcoord i] using hrec

omit [Preorder C] in
private lemma dynCover_natTwistedShift_single_val_gt {lam : C → C} (hlam : IsUnitalCoverMap lam)
    (α : C) {m i : ℕ} (hi : m < i) :
    (dynCover (natTwistedShift lam hlam) (shiftSingleNat α) 0 m).val i = 𝟙ᶜ := by
  rw [dynCover_def, coprodCover_iterMeet_val]
  refine iterMeet_eq_one _ (Nat.zero_le m) fun k _ hkm ↦ ?_
  rw [natTwistedShift_iterate_val]
  have hki : k ≤ i := hkm.trans hi.le
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show i - k ≠ 0 by omega)
  simp [hki, hr, unital_iterate hlam k]

private lemma zDynCover_intTwistedShiftPerm_single_val_mem [IsCoverSpace C] [IsUnitalCoverSpace C]
    {e : Equiv.Perm C} (he : IsUnitalCoverMap e) (α : C) {n m i : ℤ} (hni : n ≤ i) (him : i ≤ m) :
    (zDynCover (intTwistedShiftPerm e he) (shiftSingleInt α) n m).val i ≈ᶜ (e ^ i) α := by
  rw [zDynCover_def, coprodCover_iterMeet_val]
  let j : ℕ := (i - n).toNat
  have hj_le : j ≤ (m - n).toNat := by omega
  have hnj : n + (j : ℤ) = i := by omega
  have hcoord : ∀ k : ℕ, ((intTwistedShiftPerm e he ^ (n + (k : ℤ))) (shiftSingleInt α)).val i =
      if k = j then (e ^ i) α else 𝟙ᶜ := fun k ↦ by
    rw [intTwistedShiftPerm_zpow_val]
    by_cases hkj : k = j
    · subst hkj; simp [hnj]
    · have hne : i - (n + (k : ℤ)) ≠ 0 := by omega
      simp [shiftSingleInt_val_ne hne, unital_zpow he, hkj]
  have hrec := iterMeet_eq_one_except
    (fun k ↦ ((intTwistedShiftPerm e he ^ (n + (k : ℤ))) (shiftSingleInt α)).val i)
    (Nat.zero_le j) hj_le fun k _ _ hne ↦ by
      rw [hcoord k]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  simpa [hcoord j] using hrec

omit [Preorder C] in
private lemma zDynCover_intTwistedShiftPerm_single_val_not_mem {e : Equiv.Perm C}
    (he : IsUnitalCoverMap e) (α : C) {n m i : ℤ} (hnm : n ≤ m) (hi : ¬ (n ≤ i ∧ i ≤ m)) :
    (zDynCover (intTwistedShiftPerm e he) (shiftSingleInt α) n m).val i = 𝟙ᶜ := by
  rw [zDynCover_def, coprodCover_iterMeet_val]
  refine iterMeet_eq_one _ (Nat.zero_le _) fun k _ hkm ↦ ?_
  rw [intTwistedShiftPerm_zpow_val]
  have hne : i - (n + (k : ℤ)) ≠ 0 := by omega
  rw [shiftSingleInt_val_ne hne, unital_zpow he]

/-- For a unital cofinal monotone map `lam`, `natShiftGenSet C` is a positive generator system
for `natTwistedShift lam hlam`. -/
theorem isPosGeneratorSystem_natTwistedShift [IsCoverSpace C] [IsUnitalCoverSpace C]
    {lam : C → C} (hlam : IsUnitalCoverMap lam) (hcof : IsCofinalMap lam) (hmono : Monotone lam) :
    IsPosGeneratorSystem (natTwistedShift lam hlam) (natShiftGenSet C) := by
  classical
  rw [isPosGeneratorSystem_iff]
  intro α
  let S : Finset ℕ := α.finite_support.toFinset
  let m : ℕ := S.sup id
  have hβ : ∀ k : ℕ, ∃ β : C, lam^[k] β ≤ α.val k :=
    fun k ↦ isCofinalMap_iterate hcof hmono k (α.val k)
  let β : ℕ → C := fun k ↦ Classical.choose (hβ k)
  have hβ_spec : ∀ k : ℕ, lam^[k] (β k) ≤ α.val k := fun k ↦ Classical.choose_spec (hβ k)
  let γ : C := iterMeet β 0 m
  refine ⟨shiftSingleNat γ, ⟨γ, rfl⟩, m, fun i ↦ ?_⟩
  by_cases hi : i ≤ m
  · exact (dynCover_natTwistedShift_single_val_le hlam γ hi).1.trans
      (((hmono.iterate i) (iterMeet_le_of_mem β (Nat.zero_le i) hi)).trans (hβ_spec i))
  · have hni : i ∉ S := fun hin ↦ hi (Finset.le_sup (f := id) hin)
    have hαi : α.val i = 𝟙ᶜ := by_contra fun hne ↦ hni (α.finite_support.mem_toFinset.mpr hne)
    rw [dynCover_natTwistedShift_single_val_gt hlam γ (Nat.lt_of_not_ge hi), hαi]

/-- For a unital bi-monotone bijection `e`, `intShiftGenSet C` is a two-sided generator system
for `intTwistedShiftPerm e he`. -/
theorem isGeneratorSystem_intTwistedShift [IsCoverSpace C] [IsUnitalCoverSpace C]
    {e : Equiv.Perm C} (he : IsUnitalCoverMap e) (hbi : IsBiMonotone e) :
    IsGeneratorSystem (intTwistedShiftPerm e he) (intShiftGenSet C) := by
  classical
  rw [isGeneratorSystem_iff]
  intro α
  let S : Finset ℤ := α.finite_support.toFinset
  let m : ℕ := S.sup Int.natAbs
  let β : ℕ → C := fun k ↦ (e ^ (-( -(m : ℤ) + (k : ℤ)))) (α.val (-(m : ℤ) + (k : ℤ)))
  let γ : C := iterMeet β 0 (2 * m)
  refine ⟨shiftSingleInt γ, ⟨γ, rfl⟩, m, fun i ↦ ?_⟩
  by_cases hi : -(m : ℤ) ≤ i ∧ i ≤ (m : ℤ)
  · let k : ℕ := (i - -(m : ℤ)).toNat
    have hk : k ≤ 2 * m := by omega
    have hki : -(m : ℤ) + (k : ℤ) = i := by omega
    refine (zDynCover_intTwistedShiftPerm_single_val_mem he γ hi.1 hi.2).1.trans ?_
    have hle : (e ^ i) γ ≤ (e ^ i) (β k) :=
      hbi.zpow_monotone i (iterMeet_le_of_mem β (Nat.zero_le k) hk)
    refine hle.trans_eq ?_
    change (e ^ i) ((e ^ (-( -(m : ℤ) + (k : ℤ)))) (α.val (-(m : ℤ) + (k : ℤ)))) = α.val i
    rw [hki]; change (e ^ i * e ^ (-i)) (α.val i) = α.val i; simp
  · have hni : i ∉ S := fun hin ↦ by
      have hle : i.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) hin
      exact hi (by omega)
    have hαi : α.val i = 𝟙ᶜ := by_contra fun hne ↦ hni (α.finite_support.mem_toFinset.mpr hne)
    rw [zDynCover_intTwistedShiftPerm_single_val_not_mem he γ (by omega) hi, hαi]

/-- `natShiftGenSet C` is a positive generator system for `natForwardShift`. -/
theorem isPosGeneratorSystem_natForwardShift [IsCoverSpace C] [IsUnitalCoverSpace C] :
    IsPosGeneratorSystem (natForwardShift (C := C)) (natShiftGenSet C) := by
  simpa only [natTwistedShift_id (rfl : IsUnitalCoverMap (id : C → C))] using
    isPosGeneratorSystem_natTwistedShift (C := C) (lam := id) rfl isCofinalMap_id monotone_id

/-- `intShiftGenSet C` is a two-sided generator system for `intForwardShift`. -/
theorem isGeneratorSystem_intForwardShift [IsCoverSpace C] [IsUnitalCoverSpace C] :
    IsGeneratorSystem (intForwardShift (C := C)) (intShiftGenSet C) := by
  simpa only [intTwistedShiftPerm_refl (rfl : IsUnitalCoverMap (Equiv.refl C))] using
    isGeneratorSystem_intTwistedShift (C := C) (e := Equiv.refl C) rfl ⟨monotone_id, monotone_id⟩

end ShiftGenerators

/-! ### Space Entropy and Entropy of Shifts -/

section ShiftEntropy

/-- Entropy of a cover space $h(\mathscr{C}) = \sup_{\alpha \in \mathscr{C}} h(\alpha)$
(Section 3.2). -/
noncomputable def spaceEntropy {C : Type*} (h : C → ℝ≥0∞) : ℝ≥0∞ := ⨆ α : C, h α

/-- Definitional unfolding of `spaceEntropy`. -/
theorem spaceEntropy_def {C : Type*} (h : C → ℝ≥0∞) : spaceEntropy h = ⨆ α : C, h α := by rfl

/-- Every cover's entropy is bounded above by `spaceEntropy h`. -/
theorem le_spaceEntropy {C : Type*} (h : C → ℝ≥0∞) (α : C) : h α ≤ spaceEntropy h :=
  le_iSup h α

/-- Characterization of upper bounds on `spaceEntropy h`. -/
theorem spaceEntropy_le_iff {C : Type*} {h : C → ℝ≥0∞} {c : ℝ≥0∞} :
    spaceEntropy h ≤ c ↔ ∀ α : C, h α ≤ c := iSup_le_iff

/-- Erratum witness for Section 3.2 (`h(\mathscr{C}) = h(\mathrm{id}_{\mathscr{C}})`): on the
two-element unital meet entropy space `Bool` with `h true = 0` and `h false = 1`, we have
`spaceEntropy h = 1` whereas `abstractEntropy h id = 0`. -/
theorem exists_isMeetCoverSpace_spaceEntropy_ne_abstractEntropy_id :
    ∃ (C : Type) (_ : PartialOrder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsMeetCoverSpace C) (_ : IsUnitalCoverSpace C)
      (_ : HasIdemCoverOne C) (h : C → ℝ≥0∞),
      Nontrivial C ∧ IsUnitalEntropyFn h ∧ IsFiniteEntropy h ∧
      spaceEntropy h = 1 ∧ abstractEntropy h id = 0 ∧ spaceEntropy h ≠ abstractEntropy h id := by
  let _instP : PartialOrder Bool := inferInstance
  let _instM : CoverMeet Bool := ⟨fun a b ↦ a && b⟩
  let _instO : CoverOne Bool := ⟨true⟩
  have _instCS : IsCoverSpace Bool :=
    ⟨⟨true⟩, fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl,
     fun a b ↦ by cases a <;> cases b <;> decide,
     fun a b ↦ by cases a <;> cases b <;> decide,
     fun {a a' b b'} ha hb ↦ by
       change (a && b) ≤ (a' && b')
       cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all⟩
  have _instMeet : IsMeetCoverSpace Bool :=
    ⟨fun {c a b} hca hcb ↦ by
      change c ≤ (a && b); cases c <;> cases a <;> cases b <;> simp_all⟩
  have _instU : IsUnitalCoverSpace Bool :=
    ⟨fun a ↦ by cases a <;> exact coverEquiv_rfl, fun a ↦ by cases a <;> exact coverEquiv_rfl⟩
  have _instIdem : HasIdemCoverOne Bool := ⟨rfl⟩
  let h : Bool → ℝ≥0∞ := fun b ↦ if b then 0 else 1
  have _instH : IsEntropyFn h :=
    ⟨fun {a b} hab ↦ by cases a <;> cases b <;> first | exact absurd hab (by decide) | simp [h],
     fun a b ↦ by change h (a && b) ≤ h a + h b; cases a <;> cases b <;> simp [h]⟩
  have hfin : IsFiniteEntropy h := fun b ↦ by cases b <;> simp [h]
  have hsp : spaceEntropy h = 1 :=
    le_antisymm (spaceEntropy_le_iff.mpr fun b ↦ by cases b <;> simp [h])
      (by simpa [h] using le_spaceEntropy h false)
  have hid : abstractEntropy h id = 0 := abstractEntropy_id_eq_zero_of_isMeet hfin
  exact ⟨Bool, _instP, _instM, _instO, _instCS, _instMeet, _instU, _instIdem, h,
    inferInstance, ⟨_instH, by simp [h]⟩, hfin, hsp, hid, by rw [hsp, hid]; exact one_ne_zero⟩

section ShiftEntropyProps

variable {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C] [IsCoverSpace C]
  [IsUnitalCoverSpace C] [HasIdemCoverOne C]

private lemma coprodEntropy_dynCover_natTwistedShift {h : C → ℝ≥0∞} (hh : IsUnitalEntropyFn h)
    {lam : C → C} (hlam : IsUnitalCoverMap lam) (α : C) {n : ℕ} (hn : 1 ≤ n) :
    coprodEntropy (fun _ : ℕ ↦ h)
        (dynCover (natTwistedShift lam hlam) (shiftSingleNat α) 0 (n - 1)) =
      ∑ k ∈ Finset.range n, h (lam^[k] α) := by
  have _ : IsEntropyFn h := hh.1
  rw [coprodEntropy_eq_finset_sum (fun _ ↦ hh.2) _ (F := Finset.range n) fun i hi ↦ by
    rw [Finset.mem_range]
    by_contra hge
    exact hi (dynCover_natTwistedShift_single_val_gt hlam α (by omega))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact IsEntropyFn.eq_of_coverEquiv (h := h)
    (dynCover_natTwistedShift_single_val_le hlam α (by rw [Finset.mem_range] at hk; omega))

private lemma relEntropy_natTwistedShift_single_le {h : C → ℝ≥0∞} (hh : IsUnitalEntropyFn h)
    {lam : C → C} (hlam : IsUnitalCoverMap lam) (hle : ∀ β : C, h (lam β) ≤ h β) (α : C) :
    relEntropy (coprodEntropy fun _ : ℕ ↦ h) (natTwistedShift lam hlam) (shiftSingleNat α) ≤
      h α := by
  have hiter : ∀ k : ℕ, h (lam^[k] α) ≤ h α := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hle _).trans ih
  rw [relEntropy_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [coprodEntropy_dynCover_natTwistedShift hh hlam α hn]
  have hsum : ∑ k ∈ Finset.range n, h (lam^[k] α) ≤ h α * (n : ℝ≥0∞) := by
    calc ∑ k ∈ Finset.range n, h (lam^[k] α)
        ≤ ∑ _ ∈ Finset.range n, h α := Finset.sum_le_sum fun k _ ↦ hiter k
      _ = h α * (n : ℝ≥0∞) := by simp [mul_comm]
  calc (∑ k ∈ Finset.range n, h (lam^[k] α)) / (n : ℝ≥0∞)
      ≤ (h α * (n : ℝ≥0∞)) / (n : ℝ≥0∞) := ENNReal.div_le_div_right hsum _
    _ = h α := ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top n)

private lemma relEntropy_natTwistedShift_single_eq {h : C → ℝ≥0∞} (hh : IsUnitalEntropyFn h)
    {lam : C → C} (hlam : IsUnitalCoverMap lam) (heq : ∀ β : C, h (lam β) = h β) (α : C) :
    relEntropy (coprodEntropy fun _ : ℕ ↦ h) (natTwistedShift lam hlam) (shiftSingleNat α) =
      h α := by
  have hiter : ∀ k : ℕ, h (lam^[k] α) = h α := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', heq, ih]
  rw [relEntropy_def]
  have hcon : (fun n : ℕ ↦ coprodEntropy (fun _ : ℕ ↦ h)
        (dynCover (natTwistedShift lam hlam) (shiftSingleNat α) 0 (n - 1)) / (n : ℝ≥0∞))
      =ᶠ[Filter.atTop] fun _ : ℕ ↦ h α :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      rw [coprodEntropy_dynCover_natTwistedShift hh hlam α hn]
      have hsum : ∑ k ∈ Finset.range n, h (lam^[k] α) = h α * (n : ℝ≥0∞) := by
        simp [hiter, mul_comm]
      rw [hsum, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top n)]⟩
  rw [Filter.limsup_congr hcon, Filter.limsup_const]

private lemma relEntropy_intTwistedShiftPerm_single_eq {h : C → ℝ≥0∞} (hh : IsUnitalEntropyFn h)
    {e : Equiv.Perm C} (he_u : IsUnitalCoverMap e) (heq : ∀ β : C, h (e β) = h β) (α : C) :
    relEntropy (coprodEntropy fun _ : ℤ ↦ h) (intTwistedShiftPerm e he_u) (shiftSingleInt α) =
      h α := by
  have _ : IsEntropyFn h := hh.1
  have hiter : ∀ k : ℕ, h ((e ^ (k : ℤ)) α) = h α := fun k ↦ by
    change h ((e ^ k) α) = h α; rw [Equiv.Perm.coe_pow]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', heq, ih]
  rw [relEntropy_def]
  have hcon : (fun n : ℕ ↦ coprodEntropy (fun _ : ℤ ↦ h)
        (dynCover (intTwistedShiftPerm e he_u) (shiftSingleInt α) 0 (n - 1)) / (n : ℝ≥0∞))
      =ᶠ[Filter.atTop] fun _ : ℕ ↦ h α :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      have hzd : dynCover (intTwistedShiftPerm e he_u) (shiftSingleInt α) 0 (n - 1) =
          zDynCover (intTwistedShiftPerm e he_u) (shiftSingleInt α) 0 ((n - 1 : ℕ) : ℤ) := by
        simpa only [Nat.cast_zero] using
          (zDynCover_natCast (intTwistedShiftPerm e he_u) (shiftSingleInt α)
            (Nat.zero_le (n - 1))).symm
      rw [hzd]
      let F : Finset ℤ := (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩
      rw [coprodEntropy_eq_finset_sum (fun _ ↦ hh.2) _ (F := F) fun i hi ↦ by
        rw [Finset.mem_map]
        by_contra hni
        have hout : ¬ ((0 : ℤ) ≤ i ∧ i ≤ ((n - 1 : ℕ) : ℤ)) := fun h ↦ by
          refine hni ⟨i.toNat, Finset.mem_range.mpr (by omega), ?_⟩
          change (i.toNat : ℤ) = i; omega
        exact hi (zDynCover_intTwistedShiftPerm_single_val_not_mem he_u α (by omega) hout)]
      have hsum : ∑ i ∈ F, h ((zDynCover (intTwistedShiftPerm e he_u) (shiftSingleInt α)
          0 ((n - 1 : ℕ) : ℤ)).val i) = h α * (n : ℝ≥0∞) := by
        rw [Finset.sum_map]
        have hcongr : ∀ k ∈ Finset.range n,
            h ((zDynCover (intTwistedShiftPerm e he_u) (shiftSingleInt α)
              0 ((n - 1 : ℕ) : ℤ)).val (k : ℤ)) = h α := fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [IsEntropyFn.eq_of_coverEquiv (h := h)
            (zDynCover_intTwistedShiftPerm_single_val_mem he_u α (Nat.cast_nonneg k) (by omega)),
            hiter k]
        simp [Finset.sum_congr rfl hcongr, mul_comm]
      rw [hsum, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top n)]⟩
  rw [Filter.limsup_congr hcon, Filter.limsup_const]

/-- Entropy upper bound for a one-sided twisted shift of a unital cofinal lower morphism. -/
theorem abstractEntropy_natTwistedShift_le [IsMeetCoverSpace C] {h : C → ℝ≥0∞}
    (hh : IsUnitalEntropyFn h) {lam : C → C} (hlam_u : IsUnitalCoverMap lam)
    (hcof : IsCofinalMap lam) (hlam : IsLowerMorphism h h lam) :
    abstractEntropy (coprodEntropy fun _ : ℕ ↦ h) (natTwistedShift lam hlam_u) ≤
      spaceEntropy h := by
  have _ : IsEntropyFn h := hh.1
  rw [abstractEntropy_eq_iSup_of_isPosGeneratorSystem
    (isCoverMorphism_natTwistedShift hlam_u hlam.toIsCoverMorphism)
    (isPosGeneratorSystem_natTwistedShift hlam_u hcof hlam.1)]
  refine iSup₂_le fun γ hγ ↦ ?_
  obtain ⟨α, rfl⟩ := mem_natShiftGenSet.mp hγ
  exact (relEntropy_natTwistedShift_single_le hh hlam_u hlam.2.2 α).trans (le_spaceEntropy h α)

/-- Entropy equality for a one-sided twisted shift of a unital cofinal entropy homomorphism. -/
theorem abstractEntropy_natTwistedShift_eq_of_isEntropyHom [IsMeetCoverSpace C] {h : C → ℝ≥0∞}
    (hh : IsUnitalEntropyFn h) {lam : C → C} (hlam_u : IsUnitalCoverMap lam)
    (hcof : IsCofinalMap lam) (hlam : IsEntropyHom h h lam) :
    abstractEntropy (coprodEntropy fun _ : ℕ ↦ h) (natTwistedShift lam hlam_u) =
      spaceEntropy h := by
  have _ : IsEntropyFn h := hh.1
  rw [abstractEntropy_eq_iSup_of_isPosGeneratorSystem
    (isCoverMorphism_natTwistedShift hlam_u hlam.toIsCoverMorphism)
    (isPosGeneratorSystem_natTwistedShift hlam_u hcof hlam.1),
    natShiftGenSet_def, iSup_range, spaceEntropy_def]
  exact iSup_congr fun α ↦ relEntropy_natTwistedShift_single_eq hh hlam_u hlam.2.2 α

/-- Entropy equality for a two-sided twisted shift of a unital entropy isomorphism. -/
theorem abstractEntropy_intTwistedShift_eq [IsMeetCoverSpace C] {h : C → ℝ≥0∞}
    (hh : IsUnitalEntropyFn h) {e : Equiv.Perm C} (he_u : IsUnitalCoverMap e)
    (he : IsEntropyIso h h e) :
    abstractEntropy (coprodEntropy fun _ : ℤ ↦ h) (intTwistedShiftPerm e he_u) =
      spaceEntropy h := by
  have _ : IsEntropyFn h := hh.1
  rw [abstractEntropy_eq_iSup_of_isGeneratorSystem
    (isEntropyIso_intTwistedShiftPerm he_u he)
    (isGeneratorSystem_intTwistedShift he_u he.toIsBiMonotone),
    intShiftGenSet_def, iSup_range, spaceEntropy_def]
  exact iSup_congr fun α ↦ relEntropy_intTwistedShiftPerm_single_eq hh he_u he.1.2.2 α

/-- Entropy of the one-sided forward shift equals `spaceEntropy h`. -/
theorem abstractEntropy_natForwardShift_eq [IsMeetCoverSpace C] {h : C → ℝ≥0∞}
    (hh : IsUnitalEntropyFn h) :
    abstractEntropy (coprodEntropy fun _ : ℕ ↦ h) (natForwardShift (C := C)) =
      spaceEntropy h := by
  simpa only [natTwistedShift_id (rfl : IsUnitalCoverMap (id : C → C))] using
    abstractEntropy_natTwistedShift_eq_of_isEntropyHom hh (lam := id) rfl isCofinalMap_id
      (isEntropyHom_id h)

/-- Entropy of the two-sided forward shift equals `spaceEntropy h`. -/
theorem abstractEntropy_intForwardShift_eq [IsMeetCoverSpace C] {h : C → ℝ≥0∞}
    (hh : IsUnitalEntropyFn h) :
    abstractEntropy (coprodEntropy fun _ : ℤ ↦ h) (intForwardShift (C := C)) =
      spaceEntropy h := by
  simpa only [intTwistedShiftPerm_refl (rfl : IsUnitalCoverMap (Equiv.refl C))] using
    abstractEntropy_intTwistedShift_eq hh (e := Equiv.refl C) rfl (IsEntropyIso.refl h)

end ShiftEntropyProps

end ShiftEntropy

end Papers.arxiv_2203_10394
