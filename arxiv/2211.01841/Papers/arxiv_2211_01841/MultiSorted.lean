module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01841.IdealStrategies

/-!
# Multi-Sorted Effect Signatures and Non-Vacuity Witnesses

This module formalizes Section 4.3 (`main.tex:1636-1685`) of Jérémie Koenig, *"Grounding Game
Semantics in Categorical Algebra"* (`arXiv:2211.01841`), together with concrete non-degenerate
joint-hypothesis non-vacuity witnesses on the paper's own signatures `greetingSig` (Example 2)
and `readnatSig` (Section 2.2).

## Main definitions

* `Papers.arxiv_2211_01841.MultiSortedSignature`: multi-sorted effect signature
  $E = \langle \bar{Q}, \bar{M}, \bar{\delta}, Q, M, \delta \rangle$ (`main.tex:1636-1658`).
* `Papers.arxiv_2211_01841.EffectSignature.toMultiSorted`: canonical single-sort embedding of
  an `EffectSignature` into `MultiSortedSignature`.
* `Papers.arxiv_2211_01841.MultiSortedSignature.polyObj`: the associated polynomial action on
  $\bar{Q}$-indexed families of sets (`main.tex:1667-1672`).

## Main results

* `Papers.arxiv_2211_01841.EffectSignature.toMultiSorted_polyObj_equiv`: the single-sort
  polynomial action recovers `E.Obj X`.
* `Papers.arxiv_2211_01841.greetingSig_finitary`: every operation of `greetingSig α` has finite
  arity.
* `Papers.arxiv_2211_01841.greeting_nonvacuity`: joint non-degenerate instantiation of Theorem
  `\ref{thm:stratspec}`, repaired Theorem `\ref{thm:idealstrat}`, and the coterm equivalences on
  `greetingSig Char` and `ULift Bool`.
* `Papers.arxiv_2211_01841.readnat_stratspec_holds_while_idealstrat_fails`: simultaneous witness
  on `readnatSig` that Theorem `\ref{thm:stratspec}` and `costrategyEquivCoterm` hold while
  literal Theorem `\ref{thm:idealstrat}` fails.
-/

public section

universe u

open CategoryTheory

namespace Papers.arxiv_2211_01841

/-! ### Multi-Sorted Effect Signatures (Section 4.3) -/

/-- A multi-sorted effect signature
$E = \langle \bar{Q}, \bar{M}, \bar{\delta}, Q, M, \delta \rangle$ (`main.tex:1636-1658`),
representing alternating two-player games between proponent states ($\bar{Q}$, sorts) and
opponent states ($Q$, arities). -/
structure MultiSortedSignature : Type (u + 1) where
  /-- Set $\bar{Q}$ of sorts (proponent states). -/
  sorts : Type u
  /-- Set $Q$ of arities (opponent states). -/
  arities : Type u
  /-- For each sort $q \in \bar{Q}$, the set $\bar{M}_q$ of function symbols. -/
  op : sorts → Type u
  /-- For each sort $q \in \bar{Q}$ and symbol $m \in \bar{M}_q$, its arity
  $\bar{\delta}_q(m) \in Q$. -/
  opArity : ∀ q : sorts, op q → arities
  /-- For each arity $r \in Q$, the set $M_r$ of argument positions. -/
  argPos : arities → Type u
  /-- For each arity $r \in Q$ and position $n \in M_r$, its sort $\delta_r(n) \in \bar{Q}$. -/
  argSort : ∀ r : arities, argPos r → sorts

namespace MultiSortedSignature

/-- Polynomial action of a multi-sorted signature on a $\bar{Q}$-indexed family of sets:
$(\bar{E} X)_q := \sum_{m \in \bar{M}_q} \prod_{n \in M_{\bar{\delta}_q(m)}}
X_{\delta_{\bar{\delta}_q(m)}(n)}$ (`main.tex:1667-1672`). -/
@[expose]
def polyObj (E : MultiSortedSignature.{u}) (X : E.sorts → Type u) (q : E.sorts) : Type u :=
  Σ m : E.op q, ∀ n : E.argPos (E.opArity q m), X (E.argSort (E.opArity q m) n)

/-- Functorial action of `polyObj` on $\bar{Q}$-indexed families of functions. -/
@[expose]
def polyMap (E : MultiSortedSignature.{u}) {X Y : E.sorts → Type u}
    (f : ∀ q, X q → Y q) (q : E.sorts) : E.polyObj X q → E.polyObj Y q
  | ⟨m, k⟩ => ⟨m, fun n ↦ f _ (k n)⟩

lemma polyMap_id (E : MultiSortedSignature.{u}) (X : E.sorts → Type u) (q : E.sorts)
    (x : E.polyObj X q) : E.polyMap (fun _ ↦ id) q x = x := by
  cases x
  rfl

lemma polyMap_comp (E : MultiSortedSignature.{u}) {X Y Z : E.sorts → Type u}
    (f : ∀ q, X q → Y q) (g : ∀ q, Y q → Z q) (q : E.sorts) (x : E.polyObj X q) :
    E.polyMap (fun s a ↦ g s (f s a)) q x = E.polyMap g q (E.polyMap f q x) := by
  cases x
  rfl

end MultiSortedSignature

/-- Canonical embedding of a single-sorted effect signature $E$ as a multi-sorted effect signature
with a single sort $\bar{Q} = \mathbf{1}$ (`main.tex:1620-1635`). -/
@[expose]
def EffectSignature.toMultiSorted (E : EffectSignature.{u}) : MultiSortedSignature.{u} where
  sorts := PUnit.{u + 1}
  arities := E.A
  op _ := E.A
  opArity _ m := m
  argPos m := E.B m
  argSort _ _ := PUnit.unit

/-- The polynomial action of `E.toMultiSorted` on a constant family recovers `E.Obj X`. -/
@[expose]
def EffectSignature.toMultiSorted_polyObj_equiv (E : EffectSignature.{u}) (X : Type u) :
    E.toMultiSorted.polyObj (fun _ ↦ X) PUnit.unit ≃ E.Obj X where
  toFun p := ⟨p.fst, p.snd⟩
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Every operation in Example 2's `greetingSig α` has finite arity (`2`, `1`, or `0`). -/
theorem greetingSig_finitary (α : Type u) :
    ∀ m : (greetingSig α).A, Finite ((greetingSig α).B m) := by
  intro m
  cases m with
  | readbit => exact inferInstanceAs (Finite (ULift Bool))
  | print _ => exact inferInstanceAs (Finite PUnit)
  | stop => exact inferInstanceAs (Finite PEmpty)

/-- Joint non-degenerate non-vacuity witness on Example 2's `greetingSig Char` with non-trivial
two-element outcome set `ULift Bool`: establishes that all hypotheses of Theorem
`\ref{thm:stratspec}`, repaired Theorem `\ref{thm:idealstrat}`, and `idealTermEquivCoterm` are
simultaneously satisfied, with distinct non-bottom costrategies and ideals. -/
theorem greeting_nonvacuity :
    (∀ m : (greetingSig Char).A, Finite ((greetingSig Char).B m)) ∧
    Nonempty (Limits.IsInitial (costrategyAlg (greetingSig Char) (ULift Bool))) ∧
    Nonempty (Limits.IsTerminal (costrategyCoalg (greetingSig Char) (ULift Bool))) ∧
    Nonempty (Costrategy (greetingSig Char) (ULift Bool) ≃o
      Order.Ideal (PartialTerm (greetingSig Char) (Flat (ULift Bool)))) ∧
    Nonempty (Order.Ideal (PartialTerm (greetingSig Char) (Flat (ULift Bool))) ≃
      Coterm (greetingSig Char) (Flat (ULift Bool))) ∧
    ∃ σ₁ σ₂ : Costrategy (greetingSig Char) (ULift Bool),
      σ₁ ≠ ⊥ ∧ σ₂ ≠ ⊥ ∧ σ₁ ≠ σ₂ := by
  have hfin := greetingSig_finitary Char
  refine ⟨hfin, ⟨costrategyAlg_isInitial _ _⟩, ⟨costrategyCoalg_isTerminal _ _⟩,
    ⟨@costrategyOrderIsoIdealTerm (greetingSig Char) (ULift Bool) hfin⟩,
    ⟨@idealTermEquivCoterm (greetingSig Char) (ULift Bool) hfin⟩,
    Costrategy.singleRet (ULift.up true), Costrategy.singleRet (ULift.up false), ?_, ?_, ?_⟩
  · intro h
    have hmem : Coplay.ret (E := greetingSig Char) (ULift.up true) ∈
        (⊥ : Costrategy (greetingSig Char) (ULift Bool)) := h ▸ rfl
    exact hmem
  · intro h
    have hmem : Coplay.ret (E := greetingSig Char) (ULift.up false) ∈
        (⊥ : Costrategy (greetingSig Char) (ULift Bool)) := h ▸ rfl
    exact hmem
  · intro h
    have hmem : Coplay.ret (E := greetingSig Char) (ULift.up true) ∈
        Costrategy.singleRet (E := greetingSig Char) (ULift.up false) := h ▸ rfl
    have hEq := Coplay.ret.inj hmem
    cases hEq

/-- Simultaneous non-vacuity and separation witness on Section 2.2's `readnatSig` with
`ULift Bool`: Theorem `\ref{thm:stratspec}` and the partial-coterm bijection $\bar{S}_E(X)
\simeq E^\infty(X_\bot)$ hold unconditionally, whereas literal Theorem `\ref{thm:idealstrat}`
fails. -/
theorem readnat_stratspec_holds_while_idealstrat_fails :
    Nonempty (Limits.IsInitial (costrategyAlg readnatSig.{0} (ULift Bool))) ∧
    Nonempty (Limits.IsTerminal (costrategyCoalg readnatSig.{0} (ULift Bool))) ∧
    Nonempty (Costrategy readnatSig.{0} (ULift Bool) ≃ Coterm readnatSig.{0} (Flat (ULift Bool))) ∧
    IsEmpty (Costrategy readnatSig.{0} (ULift Bool) ≃o
      Order.Ideal (PartialTerm readnatSig.{0} (Flat (ULift Bool)))) :=
  ⟨⟨costrategyAlg_isInitial _ _⟩, ⟨costrategyCoalg_isTerminal _ _⟩,
    ⟨costrategyEquivCoterm _ _⟩,
    @isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity
      readnatSig.{0} (ULift Bool) PUnit.unit (inferInstanceAs (Infinite (ULift ℕ)))⟩

/-- Non-trivial genuinely two-sorted `MultiSortedSignature` witness showing that `sorts` and
`arities` need not be subsingletons. -/
theorem multiSorted_nonvacuity :
    ∃ E : MultiSortedSignature.{0},
      (∃ q₁ q₂ : E.sorts, q₁ ≠ q₂) ∧
      (∃ r₁ r₂ : E.arities, r₁ ≠ r₂) :=
  ⟨{ sorts := Bool
     arities := Bool
     op _ := Bool
     opArity q b := xor q b
     argPos _ := Bool
     argSort r b := xor r b },
    ⟨true, false, by decide⟩, ⟨true, false, by decide⟩⟩

end Papers.arxiv_2211_01841
