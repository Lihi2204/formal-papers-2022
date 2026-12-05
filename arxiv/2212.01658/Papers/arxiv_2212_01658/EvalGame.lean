module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "The Strategic Balance of
   Games in Logic", arXiv:2212.01658 (2022-12-03; no local arxiv_metadata.json version suffix),
   https://arxiv.org/abs/2212.01658. Original paper copyright (c) 2022 Jouko Väänänen, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import Papers.arxiv_2212_01658.Syntax

import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic

/-!
# The Evaluation Game, the Cub Game, and the Game-Theoretic Löwenheim–Skolem Theorem

This module formalizes Section 2 of Jouko Väänänen's *The Strategic Balance of Games in Logic*
(`arXiv:2212.01658`):

1. **The Evaluation Game $G(M, \phi)$**: strategies for Eloise (`EvalEloiseStrategy`) and
   Abelard (`EvalAbelardStrategy`) on infinitary NNF formulas `InfNNF L κ Empty n`, winning
   predicates (`EvalEloiseStrategy.IsWinning`, `EvalAbelardStrategy.IsWinning`), equivalence with
   Tarskian satisfaction (`nonempty_evalEloiseStrategy_isWinning_iff_realize`,
   `nonempty_evalAbelardStrategy_isWinning_iff_not_realize`), determinacy (`evalGame_determined`),
   compositionality across conjunction, disjunction, universal, and existential quantifiers,
   syntactic fragments (propositional, existential, universal), and transfer along structure
   isomorphisms.
2. **Submodel Closure and Restriction**: closure of a subset under a strategy
   (`EvalEloiseStrategy.ClosedUnder`), restriction of strategies to closed substructures
   (`EvalEloiseStrategy.restrict`), and preservation of winningness (`isWinning_restrict`).
3. **The Cub Game $G_T$ and Kueker's Club Lemma**: alternating $\omega$-length plays on
   `Set.CountableSubset X` (`CubEloiseStrategy`, `CubAbelardStrategy`, `cubPlaySubset`),
   and Kueker's club theorem (`CubEloiseStrategy.IsWinning.exists_isClub_subset`).
4. **Theorem 1 (Game-Theoretic Löwenheim–Skolem Theorem for $L_{\omega_1\omega}$)**: the explicit
   strategy translation `lsUpsilon` converting any strategy $\tau$ of Eloise in $G(M, \phi)$ into
   a strategy $\Upsilon(\tau)$ of Eloise in $G_{T(M, \tau)}$ and $G_{T(M, \phi)}$
   (`lowenheim_skolem_cub_game`), together with the nonemptiness corollary for $T(M, \phi)$.
-/

@[expose] public section

universe u v uκ w w'

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### Evaluation Game strategies, Tarski equivalence, and determinacy -/

/-- A strategy for Eloise in the Evaluation Game $G(M, \psi, s)$ starting at an infinitary NNF
formula `ψ : InfNNF L κ Empty n` and assignment `s : Fin n → M`. At every branching position
where Abelard moves (`inf`, `iInf`, `all`), the strategy records a continuation for every legal
move of Abelard; at positions where Eloise moves (`sup`, `iSup`, `ex`), it records her choice and
the corresponding continuation. -/
inductive EvalEloiseStrategy {L : Language.{u, v}} {κ : Type uκ} (M : Type w) :
    {n : ℕ} → InfNNF L κ Empty n → (Fin n → M) → Type (max u v uκ w) where
  | falsum {n : ℕ} {s : Fin n → M} : EvalEloiseStrategy M (.falsum : InfNNF L κ Empty n) s
  | verum {n : ℕ} {s : Fin n → M} : EvalEloiseStrategy M (.verum : InfNNF L κ Empty n) s
  | equal {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalEloiseStrategy M (.equal t₁ t₂ : InfNNF L κ Empty n) s
  | notEqual {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalEloiseStrategy M (.notEqual t₁ t₂ : InfNNF L κ Empty n) s
  | rel {n l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalEloiseStrategy M (.rel R ts : InfNNF L κ Empty n) s
  | notRel {n l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalEloiseStrategy M (.notRel R ts : InfNNF L κ Empty n) s
  | inf {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
      (left : EvalEloiseStrategy M ψ₀ s) (right : EvalEloiseStrategy M ψ₁ s) :
      EvalEloiseStrategy M (ψ₀.inf ψ₁) s
  | sup {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M} (choice : Bool)
      (cont : EvalEloiseStrategy M (if choice then ψ₁ else ψ₀) s) :
      EvalEloiseStrategy M (ψ₀.sup ψ₁) s
  | iInf {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
      (cont : ∀ i : κ, EvalEloiseStrategy M (ψs i) s) :
      EvalEloiseStrategy M (.iInf ψs) s
  | iSup {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M} (choice : κ)
      (cont : EvalEloiseStrategy M (ψs choice) s) :
      EvalEloiseStrategy M (.iSup ψs) s
  | all {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
      (cont : ∀ a : M, EvalEloiseStrategy M θ (Fin.snoc s a)) :
      EvalEloiseStrategy M θ.all s
  | ex {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M} (witness : M)
      (cont : EvalEloiseStrategy M θ (Fin.snoc s witness)) :
      EvalEloiseStrategy M θ.ex s

/-- A strategy for Abelard in the Evaluation Game $G(M, \psi, s)$, dual to
`EvalEloiseStrategy`: Abelard chooses at `inf`, `iInf`, and `all`, while providing a continuation
for every move of Eloise at `sup`, `iSup`, and `ex`. -/
inductive EvalAbelardStrategy {L : Language.{u, v}} {κ : Type uκ} (M : Type w) :
    {n : ℕ} → InfNNF L κ Empty n → (Fin n → M) → Type (max u v uκ w) where
  | falsum {n : ℕ} {s : Fin n → M} : EvalAbelardStrategy M (.falsum : InfNNF L κ Empty n) s
  | verum {n : ℕ} {s : Fin n → M} : EvalAbelardStrategy M (.verum : InfNNF L κ Empty n) s
  | equal {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalAbelardStrategy M (.equal t₁ t₂ : InfNNF L κ Empty n) s
  | notEqual {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalAbelardStrategy M (.notEqual t₁ t₂ : InfNNF L κ Empty n) s
  | rel {n l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalAbelardStrategy M (.rel R ts : InfNNF L κ Empty n) s
  | notRel {n l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
      EvalAbelardStrategy M (.notRel R ts : InfNNF L κ Empty n) s
  | inf {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M} (choice : Bool)
      (cont : EvalAbelardStrategy M (if choice then ψ₁ else ψ₀) s) :
      EvalAbelardStrategy M (ψ₀.inf ψ₁) s
  | sup {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
      (left : EvalAbelardStrategy M ψ₀ s) (right : EvalAbelardStrategy M ψ₁ s) :
      EvalAbelardStrategy M (ψ₀.sup ψ₁) s
  | iInf {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M} (choice : κ)
      (cont : EvalAbelardStrategy M (ψs choice) s) :
      EvalAbelardStrategy M (.iInf ψs) s
  | iSup {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
      (cont : ∀ i : κ, EvalAbelardStrategy M (ψs i) s) :
      EvalAbelardStrategy M (.iSup ψs) s
  | all {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M} (witness : M)
      (cont : EvalAbelardStrategy M θ (Fin.snoc s witness)) :
      EvalAbelardStrategy M θ.all s
  | ex {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
      (cont : ∀ a : M, EvalAbelardStrategy M θ (Fin.snoc s a)) :
      EvalAbelardStrategy M θ.ex s

namespace EvalEloiseStrategy

variable {L : Language.{u, v}} {κ : Type uκ} {M : Type w} [L.Structure M]

/-- Predicate asserting that Eloise's strategy `τ` wins against every play of Abelard. -/
def IsWinning : ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
    EvalEloiseStrategy M ψ s → Prop
  | _, _, _, .falsum => False
  | _, _, _, .verum => True
  | _, _, s, .equal (t₁ := t₁) (t₂ := t₂) =>
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s)
  | _, _, s, .notEqual (t₁ := t₁) (t₂ := t₂) =>
      t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s)
  | _, _, s, .rel (R := R) (ts := ts) =>
      RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)
  | _, _, s, .notRel (R := R) (ts := ts) =>
      ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)
  | _, _, _, .inf l r => IsWinning l ∧ IsWinning r
  | _, _, _, .sup _ c => IsWinning c
  | _, _, _, .iInf c => ∀ i : κ, IsWinning (c i)
  | _, _, _, .iSup _ c => IsWinning c
  | _, _, _, .all c => ∀ a : M, IsWinning (c a)
  | _, _, _, .ex _ c => IsWinning c

section WinningSimp

@[simp, grind =] theorem isWinning_falsum {n : ℕ} {s : Fin n → M} :
    (.falsum : EvalEloiseStrategy M (.falsum : InfNNF L κ Empty n) s).IsWinning ↔ False :=
  Iff.rfl

@[simp, grind =] theorem isWinning_verum {n : ℕ} {s : Fin n → M} :
    (.verum : EvalEloiseStrategy M (.verum : InfNNF L κ Empty n) s).IsWinning ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isWinning_equal {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    {s : Fin n → M} :
    (.equal : EvalEloiseStrategy M (.equal t₁ t₂ : InfNNF L κ Empty n) s).IsWinning ↔
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_notEqual {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    {s : Fin n → M} :
    (.notEqual : EvalEloiseStrategy M (.notEqual t₁ t₂ : InfNNF L κ Empty n) s).IsWinning ↔
      t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_rel {n l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
    (.rel : EvalEloiseStrategy M (.rel R ts : InfNNF L κ Empty n) s).IsWinning ↔
      RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_notRel {n l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
    (.notRel : EvalEloiseStrategy M (.notRel R ts : InfNNF L κ Empty n) s).IsWinning ↔
      ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_inf {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
    (left : EvalEloiseStrategy M ψ₀ s) (right : EvalEloiseStrategy M ψ₁ s) :
    (EvalEloiseStrategy.inf left right).IsWinning ↔ left.IsWinning ∧ right.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_sup {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
    (c : Bool) (cont : EvalEloiseStrategy M (if c then ψ₁ else ψ₀) s) :
    (EvalEloiseStrategy.sup c cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_iInf {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
    (cont : ∀ i : κ, EvalEloiseStrategy M (ψs i) s) :
    (EvalEloiseStrategy.iInf cont).IsWinning ↔ ∀ i : κ, (cont i).IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_iSup {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
    (c : κ) (cont : EvalEloiseStrategy M (ψs c) s) :
    (EvalEloiseStrategy.iSup c cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_all {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
    (cont : ∀ a : M, EvalEloiseStrategy M θ (Fin.snoc s a)) :
    (EvalEloiseStrategy.all cont).IsWinning ↔ ∀ a : M, (cont a).IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_ex {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
    (a : M) (cont : EvalEloiseStrategy M θ (Fin.snoc s a)) :
    (EvalEloiseStrategy.ex a cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

end WinningSimp

/-- Soundness of Eloise's winning strategy in the Evaluation Game: if `τ` is winning at `(ψ, s)`,
then `ψ` holds at `s` in `M`. -/
theorem isWinning_realize : ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M}
    {τ : EvalEloiseStrategy M ψ s}, τ.IsWinning → ψ.Realize Empty.elim s
  | _, .falsum, _, .falsum, h => False.elim h
  | _, .verum, _, .verum, _ => trivial
  | _, .equal _ _, _, .equal, h => h
  | _, .notEqual _ _, _, .notEqual, h => h
  | _, .rel _ _, _, .rel, h => h
  | _, .notRel _ _, _, .notRel, h => h
  | _, .inf _ _, _, .inf _ _, h => ⟨isWinning_realize h.1, isWinning_realize h.2⟩
  | _, .sup _ _, _, .sup false _, h => Or.inl (isWinning_realize h)
  | _, .sup _ _, _, .sup true _, h => Or.inr (isWinning_realize h)
  | _, .iInf _, _, .iInf _, h => fun i ↦ isWinning_realize (h i)
  | _, .iSup _, _, .iSup c _, h => ⟨c, isWinning_realize h⟩
  | _, .all _, _, .all _, h => fun a ↦ isWinning_realize (h a)
  | _, .ex _, _, .ex a _, h => ⟨a, isWinning_realize h⟩

end EvalEloiseStrategy

namespace EvalAbelardStrategy

variable {L : Language.{u, v}} {κ : Type uκ} {M : Type w} [L.Structure M]

/-- Predicate asserting that Abelard's strategy `σ` wins against every play of Eloise. -/
def IsWinning : ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
    EvalAbelardStrategy M ψ s → Prop
  | _, _, _, .falsum => True
  | _, _, _, .verum => False
  | _, _, s, .equal (t₁ := t₁) (t₂ := t₂) =>
      t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s)
  | _, _, s, .notEqual (t₁ := t₁) (t₂ := t₂) =>
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s)
  | _, _, s, .rel (R := R) (ts := ts) =>
      ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)
  | _, _, s, .notRel (R := R) (ts := ts) =>
      RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)
  | _, _, _, .inf _ c => IsWinning c
  | _, _, _, .sup l r => IsWinning l ∧ IsWinning r
  | _, _, _, .iInf _ c => IsWinning c
  | _, _, _, .iSup c => ∀ i : κ, IsWinning (c i)
  | _, _, _, .all _ c => IsWinning c
  | _, _, _, .ex c => ∀ a : M, IsWinning (c a)

section WinningSimp

@[simp, grind =] theorem isWinning_falsum {n : ℕ} {s : Fin n → M} :
    (.falsum : EvalAbelardStrategy M (.falsum : InfNNF L κ Empty n) s).IsWinning ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isWinning_verum {n : ℕ} {s : Fin n → M} :
    (.verum : EvalAbelardStrategy M (.verum : InfNNF L κ Empty n) s).IsWinning ↔ False :=
  Iff.rfl

@[simp, grind =] theorem isWinning_equal {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    {s : Fin n → M} :
    (.equal : EvalAbelardStrategy M (.equal t₁ t₂ : InfNNF L κ Empty n) s).IsWinning ↔
      t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_notEqual {n : ℕ} {t₁ t₂ : L.Term (Empty ⊕ Fin n)}
    {s : Fin n → M} :
    (.notEqual : EvalAbelardStrategy M (.notEqual t₁ t₂ : InfNNF L κ Empty n) s).IsWinning ↔
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_rel {n l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
    (.rel : EvalAbelardStrategy M (.rel R ts : InfNNF L κ Empty n) s).IsWinning ↔
      ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_notRel {n l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (Empty ⊕ Fin n)} {s : Fin n → M} :
    (.notRel : EvalAbelardStrategy M (.notRel R ts : InfNNF L κ Empty n) s).IsWinning ↔
      RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) :=
  Iff.rfl

@[simp, grind =] theorem isWinning_inf {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
    (c : Bool) (cont : EvalAbelardStrategy M (if c then ψ₁ else ψ₀) s) :
    (EvalAbelardStrategy.inf c cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_sup {n : ℕ} {ψ₀ ψ₁ : InfNNF L κ Empty n} {s : Fin n → M}
    (left : EvalAbelardStrategy M ψ₀ s) (right : EvalAbelardStrategy M ψ₁ s) :
    (EvalAbelardStrategy.sup left right).IsWinning ↔ left.IsWinning ∧ right.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_iInf {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
    (c : κ) (cont : EvalAbelardStrategy M (ψs c) s) :
    (EvalAbelardStrategy.iInf c cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_iSup {n : ℕ} {ψs : κ → InfNNF L κ Empty n} {s : Fin n → M}
    (cont : ∀ i : κ, EvalAbelardStrategy M (ψs i) s) :
    (EvalAbelardStrategy.iSup cont).IsWinning ↔ ∀ i : κ, (cont i).IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_all {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
    (a : M) (cont : EvalAbelardStrategy M θ (Fin.snoc s a)) :
    (EvalAbelardStrategy.all a cont).IsWinning ↔ cont.IsWinning :=
  Iff.rfl

@[simp, grind =] theorem isWinning_ex {n : ℕ} {θ : InfNNF L κ Empty (n + 1)} {s : Fin n → M}
    (cont : ∀ a : M, EvalAbelardStrategy M θ (Fin.snoc s a)) :
    (EvalAbelardStrategy.ex cont).IsWinning ↔ ∀ a : M, (cont a).IsWinning :=
  Iff.rfl

end WinningSimp

/-- Soundness of Abelard's winning strategy in the Evaluation Game: if `σ` is winning at `(ψ, s)`,
then `ψ` fails at `s` in `M`. -/
theorem isWinning_not_realize : ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M}
    {σ : EvalAbelardStrategy M ψ s}, σ.IsWinning → ¬ψ.Realize Empty.elim s
  | _, .falsum, _, .falsum, _, h => h
  | _, .verum, _, .verum, h, _ => False.elim h
  | _, .equal _ _, _, .equal, h, hr => h hr
  | _, .notEqual _ _, _, .notEqual, h, hr => hr h
  | _, .rel _ _, _, .rel, h, hr => h hr
  | _, .notRel _ _, _, .notRel, h, hr => hr h
  | _, .inf _ _, _, .inf false cont, h, hr => by
      rw [isWinning_inf] at h
      have hr' : _ ∧ _ := (InfNNF.realize_inf _ _).mp hr
      exact isWinning_not_realize (σ := cont) h hr'.1
  | _, .inf _ _, _, .inf true cont, h, hr => by
      rw [isWinning_inf] at h
      have hr' : _ ∧ _ := (InfNNF.realize_inf _ _).mp hr
      exact isWinning_not_realize (σ := cont) h hr'.2
  | _, .sup _ _, _, .sup _ _, h, hr => by
      have hr' : _ ∨ _ := (InfNNF.realize_sup _ _).mp hr
      exact hr'.elim (isWinning_not_realize h.1) (isWinning_not_realize h.2)
  | _, .iInf _, _, .iInf c cont, h, hr => by
      rw [isWinning_iInf] at h
      have hr' : ∀ i, _ := (InfNNF.realize_iInf _).mp hr
      exact isWinning_not_realize (σ := cont) h (hr' c)
  | _, .iSup _, _, .iSup _, h, hr => by
      have hr' : ∃ i, _ := (InfNNF.realize_iSup _).mp hr
      obtain ⟨i, hi⟩ := hr'
      exact isWinning_not_realize (h i) hi
  | _, .all _, _, .all a cont, h, hr => by
      rw [isWinning_all] at h
      have hr' : ∀ a, _ := (InfNNF.realize_all _).mp hr
      exact isWinning_not_realize (σ := cont) h (hr' a)
  | _, .ex _, _, .ex _, h, hr => by
      have hr' : ∃ a, _ := (InfNNF.realize_ex _).mp hr
      obtain ⟨a, ha⟩ := hr'
      exact isWinning_not_realize (h a) ha

end EvalAbelardStrategy

section TarskiAndDeterminacy

variable {L : Language.{u, v}} {κ : Type uκ} {M : Type w} [L.Structure M]

/-- Completeness of Eloise's winning strategies in the Evaluation Game: if `ψ` holds at `s` in
`M`, then Eloise has a winning strategy in $G(M, \psi, s)$. -/
theorem evalEloiseStrategy_isWinning_of_realize :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
      ψ.Realize Empty.elim s → ∃ τ : EvalEloiseStrategy M ψ s, τ.IsWinning
  | _, .falsum, _, h => False.elim h
  | _, .verum, _, _ => ⟨.verum, trivial⟩
  | _, .equal _ _, _, h => ⟨.equal, h⟩
  | _, .notEqual _ _, _, h => ⟨.notEqual, h⟩
  | _, .rel _ _, _, h => ⟨.rel, h⟩
  | _, .notRel _ _, _, h => ⟨.notRel, h⟩
  | _, .inf _ _, _, h => by
      have h' := (InfNNF.realize_inf _ _).mp h
      obtain ⟨τ₀, hτ₀⟩ := evalEloiseStrategy_isWinning_of_realize h'.1
      obtain ⟨τ₁, hτ₁⟩ := evalEloiseStrategy_isWinning_of_realize h'.2
      exact ⟨.inf τ₀ τ₁, hτ₀, hτ₁⟩
  | _, .sup _ _, _, h => by
      rcases (InfNNF.realize_sup _ _).mp h with h₀ | h₁
      · obtain ⟨τ₀, hτ₀⟩ := evalEloiseStrategy_isWinning_of_realize h₀
        exact ⟨.sup false τ₀, hτ₀⟩
      · obtain ⟨τ₁, hτ₁⟩ := evalEloiseStrategy_isWinning_of_realize h₁
        exact ⟨.sup true τ₁, hτ₁⟩
  | _, .iInf _, _, h => by
      choose cont hcont using fun i ↦ evalEloiseStrategy_isWinning_of_realize (h i)
      exact ⟨.iInf cont, hcont⟩
  | _, .iSup _, _, h => by
      obtain ⟨c, hc⟩ := (InfNNF.realize_iSup _).mp h
      obtain ⟨τc, hτc⟩ := evalEloiseStrategy_isWinning_of_realize hc
      exact ⟨.iSup c τc, hτc⟩
  | _, .all _, _, h => by
      choose cont hcont using fun a ↦ evalEloiseStrategy_isWinning_of_realize (h a)
      exact ⟨.all cont, hcont⟩
  | _, .ex _, _, h => by
      obtain ⟨a, ha⟩ := (InfNNF.realize_ex _).mp h
      obtain ⟨τa, hτa⟩ := evalEloiseStrategy_isWinning_of_realize ha
      exact ⟨.ex a τa, hτa⟩

/-- Completeness of Abelard's winning strategies in the Evaluation Game: if `ψ` fails at `s` in
`M`, then Abelard has a winning strategy in $G(M, \psi, s)$. -/
theorem evalAbelardStrategy_isWinning_of_not_realize :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
      ¬ψ.Realize Empty.elim s → ∃ σ : EvalAbelardStrategy M ψ s, σ.IsWinning
  | _, .falsum, _, _ => ⟨.falsum, trivial⟩
  | _, .verum, _, h => False.elim (h trivial)
  | _, .equal _ _, _, h => ⟨.equal, h⟩
  | _, .notEqual _ _, _, h => ⟨.notEqual, by simpa using h⟩
  | _, .rel _ _, _, h => ⟨.rel, h⟩
  | _, .notRel _ _, _, h => ⟨.notRel, by simpa using h⟩
  | _, .inf ψ₀ ψ₁, s, h => by
      classical
      by_cases h₀ : ψ₀.Realize Empty.elim s
      · have h₁ : ¬ψ₁.Realize Empty.elim s := fun h₁ ↦ h ⟨h₀, h₁⟩
        obtain ⟨σ₁, hσ₁⟩ := evalAbelardStrategy_isWinning_of_not_realize h₁
        exact ⟨.inf true σ₁, hσ₁⟩
      · obtain ⟨σ₀, hσ₀⟩ := evalAbelardStrategy_isWinning_of_not_realize h₀
        exact ⟨.inf false σ₀, hσ₀⟩
  | _, .sup _ _, _, h =>
      let ⟨σ₀, hσ₀⟩ := evalAbelardStrategy_isWinning_of_not_realize fun h₀ ↦ h (Or.inl h₀)
      let ⟨σ₁, hσ₁⟩ := evalAbelardStrategy_isWinning_of_not_realize fun h₁ ↦ h (Or.inr h₁)
      ⟨.sup σ₀ σ₁, hσ₀, hσ₁⟩
  | _, .iInf _, _, h => by
      classical
      simp only [InfNNF.realize_iInf, not_forall] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨σc, hσc⟩ := evalAbelardStrategy_isWinning_of_not_realize hc
      exact ⟨.iInf c σc, hσc⟩
  | _, .iSup _, _, h => by
      choose cont hcont using fun i ↦
        evalAbelardStrategy_isWinning_of_not_realize fun hi ↦ h ⟨i, hi⟩
      exact ⟨.iSup cont, hcont⟩
  | _, .all _, _, h => by
      classical
      simp only [InfNNF.realize_all, not_forall] at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨σa, hσa⟩ := evalAbelardStrategy_isWinning_of_not_realize ha
      exact ⟨.all a σa, hσa⟩
  | _, .ex _, _, h => by
      choose cont hcont using fun a ↦
        evalAbelardStrategy_isWinning_of_not_realize fun ha ↦ h ⟨a, ha⟩
      exact ⟨.ex cont, hcont⟩

/-- **Game-theoretic definition of truth**: Eloise has a winning strategy in $G(M, \psi, s)$ if
and only if `ψ` holds at `s` in `M`. -/
theorem nonempty_evalEloiseStrategy_isWinning_iff_realize {n : ℕ}
    (ψ : InfNNF L κ Empty n) (s : Fin n → M) :
    (∃ τ : EvalEloiseStrategy M ψ s, τ.IsWinning) ↔ ψ.Realize Empty.elim s :=
  ⟨fun ⟨_, hτ⟩ ↦ EvalEloiseStrategy.isWinning_realize hτ, evalEloiseStrategy_isWinning_of_realize⟩

/-- **Game-theoretic falsity**: Abelard has a winning strategy in $G(M, \psi, s)$ if and only if
`ψ` fails at `s` in `M`. -/
theorem nonempty_evalAbelardStrategy_isWinning_iff_not_realize {n : ℕ}
    (ψ : InfNNF L κ Empty n) (s : Fin n → M) :
    (∃ σ : EvalAbelardStrategy M ψ s, σ.IsWinning) ↔ ¬ψ.Realize Empty.elim s :=
  ⟨fun ⟨_, hσ⟩ ↦ EvalAbelardStrategy.isWinning_not_realize hσ,
    evalAbelardStrategy_isWinning_of_not_realize⟩

/-- **Determinacy of the Evaluation Game**: at every position `(ψ, s)`, either Eloise or Abelard
has a winning strategy. -/
theorem evalGame_determined {n : ℕ} (ψ : InfNNF L κ Empty n) (s : Fin n → M) :
    (∃ τ : EvalEloiseStrategy M ψ s, τ.IsWinning) ∨
      (∃ σ : EvalAbelardStrategy M ψ s, σ.IsWinning) := by
  classical
  by_cases h : ψ.Realize Empty.elim s
  · exact Or.inl (evalEloiseStrategy_isWinning_of_realize h)
  · exact Or.inr (evalAbelardStrategy_isWinning_of_not_realize h)

/-- Mutual exclusivity of winning strategies for Eloise and Abelard in $G(M, \psi, s)$. -/
theorem not_evalEloise_and_evalAbelard_isWinning {n : ℕ} {ψ : InfNNF L κ Empty n}
    {s : Fin n → M} {τ : EvalEloiseStrategy M ψ s} {σ : EvalAbelardStrategy M ψ s}
    (hτ : τ.IsWinning) (hσ : σ.IsWinning) : False :=
  EvalAbelardStrategy.isWinning_not_realize hσ (EvalEloiseStrategy.isWinning_realize hτ)

end TarskiAndDeterminacy

section SentenceTarski

variable {L : Language.{u, v}} {κ : Type uκ}

/-- Sentence-level game-theoretic truth: Eloise has a winning strategy in $G(M, \phi)$ if and
only if $\phi$ holds in $M$. -/
theorem InfNNFSentence.nonempty_evalEloiseStrategy_isWinning_iff_realize
    (φ : InfNNFSentence L κ) (M : Type w) [L.Structure M] :
    (∃ τ : EvalEloiseStrategy M φ Fin.elim0, τ.IsWinning) ↔ φ.Realize M :=
  Papers.arxiv_2212_01658.nonempty_evalEloiseStrategy_isWinning_iff_realize (M := M) φ Fin.elim0

/-- Sentence-level dual game-theoretic truth: Eloise has a winning strategy in $G(M, \neg\phi)$
if and only if Abelard has a winning strategy in $G(M, \phi)$. -/
theorem InfNNFSentence.nonempty_evalEloise_neg_iff_evalAbelard
    (φ : InfNNFSentence L κ) (M : Type w) [L.Structure M] :
    (∃ τ : EvalEloiseStrategy M φ.neg Fin.elim0, τ.IsWinning) ↔
      (∃ σ : EvalAbelardStrategy M φ Fin.elim0, σ.IsWinning) := by
  rw [InfNNFSentence.nonempty_evalEloiseStrategy_isWinning_iff_realize,
    nonempty_evalAbelardStrategy_isWinning_iff_not_realize,
    InfNNFSentence.realize_def, InfNNF.realize_neg]

end SentenceTarski

/-! ### Compositionality, fragments, and isomorphism transfer -/

section CompositionalityAndFragments

variable {L : Language.{u, v}} {κ : Type uκ}

/-- **Compositionality for conjunction**: a strategy for Eloise in $G(M, \phi \wedge \psi, s)$
is equivalent to a pair of strategies in $G(M, \phi, s)$ and $G(M, \psi, s)$. -/
def evalEloiseInfEquiv (M : Type w) {n : ℕ} (φ ψ : InfNNF L κ Empty n) (s : Fin n → M) :
    EvalEloiseStrategy M (φ.inf ψ) s ≃
      EvalEloiseStrategy M φ s × EvalEloiseStrategy M ψ s where
  toFun | .inf l r => (l, r)
  invFun | (l, r) => .inf l r
  left_inv | .inf _ _ => rfl
  right_inv | (_, _) => rfl

/-- **Compositionality for disjunction**: a strategy for Eloise in $G(M, \phi \vee \psi, s)$
is equivalent to a sum of strategies in $G(M, \phi, s)$ and $G(M, \psi, s)$. -/
def evalEloiseSupEquiv (M : Type w) {n : ℕ} (φ ψ : InfNNF L κ Empty n) (s : Fin n → M) :
    EvalEloiseStrategy M (φ.sup ψ) s ≃
      EvalEloiseStrategy M φ s ⊕ EvalEloiseStrategy M ψ s where
  toFun
    | .sup false l => .inl l
    | .sup true r => .inr r
  invFun
    | .inl l => .sup false l
    | .inr r => .sup true r
  left_inv
    | .sup false _ => rfl
    | .sup true _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- **Compositionality for universal quantification**: a strategy for Eloise in
$G(M, \forall x \theta, s)$ is equivalent to a family of strategies in $G(M, \theta, s(a/x))$
indexed by $a \in M$. -/
def evalEloiseAllEquiv (M : Type w) {n : ℕ} (θ : InfNNF L κ Empty (n + 1)) (s : Fin n → M) :
    EvalEloiseStrategy M θ.all s ≃ (∀ a : M, EvalEloiseStrategy M θ (Fin.snoc s a)) where
  toFun | .all cont => cont
  invFun cont := .all cont
  left_inv | .all _ => rfl
  right_inv _ := rfl

/-- **Compositionality for existential quantification**: a strategy for Eloise in
$G(M, \exists x \theta, s)$ is equivalent to a witness $a \in M$ paired with a strategy in
$G(M, \theta, s(a/x))$. -/
def evalEloiseExEquiv (M : Type w) {n : ℕ} (θ : InfNNF L κ Empty (n + 1)) (s : Fin n → M) :
    EvalEloiseStrategy M θ.ex s ≃ (Σ a : M, EvalEloiseStrategy M θ (Fin.snoc s a)) where
  toFun | .ex a cont => ⟨a, cont⟩
  invFun p := .ex p.1 p.2
  left_inv | .ex _ _ => rfl
  right_inv _ := rfl

/-- Predicate asserting that Eloise's strategy makes no existential (`ex`) quantifier moves. -/
def EvalEloiseStrategy.NoExMoves {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M}, EvalEloiseStrategy M ψ s → Prop
  | _, _, _, .falsum => True
  | _, _, _, .verum => True
  | _, _, _, .equal => True
  | _, _, _, .notEqual => True
  | _, _, _, .rel => True
  | _, _, _, .notRel => True
  | _, _, _, .inf l r => l.NoExMoves ∧ r.NoExMoves
  | _, _, _, .sup _ c => c.NoExMoves
  | _, _, _, .iInf c => ∀ i : κ, (c i).NoExMoves
  | _, _, _, .iSup _ c => c.NoExMoves
  | _, _, _, .all c => ∀ a : M, (c a).NoExMoves
  | _, _, _, .ex _ _ => False

/-- Predicate asserting that Eloise's strategy makes no universal (`all`) quantifier moves. -/
def EvalEloiseStrategy.NoAllMoves {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M}, EvalEloiseStrategy M ψ s → Prop
  | _, _, _, .falsum => True
  | _, _, _, .verum => True
  | _, _, _, .equal => True
  | _, _, _, .notEqual => True
  | _, _, _, .rel => True
  | _, _, _, .notRel => True
  | _, _, _, .inf l r => l.NoAllMoves ∧ r.NoAllMoves
  | _, _, _, .sup _ c => c.NoAllMoves
  | _, _, _, .iInf c => ∀ i : κ, (c i).NoAllMoves
  | _, _, _, .iSup _ c => c.NoAllMoves
  | _, _, _, .all _ => False
  | _, _, _, .ex _ c => c.NoAllMoves

/-- A universal formula admits only Evaluation Game strategies without existential (`ex`) moves. -/
theorem EvalEloiseStrategy.noExMoves_of_isUniversal {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
      ψ.IsUniversal → ∀ τ : EvalEloiseStrategy M ψ s, τ.NoExMoves
  | _, .falsum, _, _, .falsum => trivial
  | _, .verum, _, _, .verum => trivial
  | _, .equal _ _, _, _, .equal => trivial
  | _, .notEqual _ _, _, _, .notEqual => trivial
  | _, .rel _ _, _, _, .rel => trivial
  | _, .notRel _ _, _, _, .notRel => trivial
  | _, .inf _ _, _, hψ, .inf left right =>
      ⟨noExMoves_of_isUniversal hψ.1 left, noExMoves_of_isUniversal hψ.2 right⟩
  | _, .sup _ _, _, hψ, .sup false cont => noExMoves_of_isUniversal hψ.1 cont
  | _, .sup _ _, _, hψ, .sup true cont => noExMoves_of_isUniversal hψ.2 cont
  | _, .iInf _, _, hψ, .iInf cont => fun i ↦ noExMoves_of_isUniversal (hψ i) (cont i)
  | _, .iSup _, _, hψ, .iSup c cont => noExMoves_of_isUniversal (hψ c) cont
  | _, .all θ, _, hψ, .all cont => fun a ↦ noExMoves_of_isUniversal (ψ := θ) hψ (cont a)
  | _, .ex _, _, hψ, .ex _ _ => False.elim hψ

/-- An existential formula admits only Evaluation Game strategies without universal (`all`)
moves. -/
theorem EvalEloiseStrategy.noAllMoves_of_isExistential {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
      ψ.IsExistential → ∀ τ : EvalEloiseStrategy M ψ s, τ.NoAllMoves
  | _, .falsum, _, _, .falsum => trivial
  | _, .verum, _, _, .verum => trivial
  | _, .equal _ _, _, _, .equal => trivial
  | _, .notEqual _ _, _, _, .notEqual => trivial
  | _, .rel _ _, _, _, .rel => trivial
  | _, .notRel _ _, _, _, .notRel => trivial
  | _, .inf _ _, _, hψ, .inf left right =>
      ⟨noAllMoves_of_isExistential hψ.1 left, noAllMoves_of_isExistential hψ.2 right⟩
  | _, .sup _ _, _, hψ, .sup false cont => noAllMoves_of_isExistential hψ.1 cont
  | _, .sup _ _, _, hψ, .sup true cont => noAllMoves_of_isExistential hψ.2 cont
  | _, .iInf _, _, hψ, .iInf cont => fun i ↦ noAllMoves_of_isExistential (hψ i) (cont i)
  | _, .iSup _, _, hψ, .iSup c cont => noAllMoves_of_isExistential (hψ c) cont
  | _, .all _, _, hψ, .all _ => False.elim hψ
  | _, .ex θ, _, hψ, .ex _ cont => noAllMoves_of_isExistential (ψ := θ) hψ cont

/-- Cast a strategy of Eloise along an equality of assignments. -/
def EvalEloiseStrategy.castAssign {M : Type w} {n : ℕ} {ψ : InfNNF L κ Empty n}
    {s s' : Fin n → M} (h : s = s') (τ : EvalEloiseStrategy M ψ s) :
    EvalEloiseStrategy M ψ s' :=
  h ▸ τ

theorem EvalEloiseStrategy.isWinning_castAssign {M : Type w} [L.Structure M] {n : ℕ}
    {ψ : InfNNF L κ Empty n} {s s' : Fin n → M} (h : s = s')
    {τ : EvalEloiseStrategy M ψ s} (hτ : τ.IsWinning) :
    (τ.castAssign h).IsWinning := by
  cases h
  exact hτ

/-- Transport a strategy of Eloise in $G(M, \psi, s)$ along a structure isomorphism
`e : M ≃[L] N` to a strategy in $G(N, \psi, e \circ s)$. -/
def EvalEloiseStrategy.mapEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M},
      EvalEloiseStrategy M ψ s → EvalEloiseStrategy N ψ (e ∘ s)
  | _, _, _, .falsum => .falsum
  | _, _, _, .verum => .verum
  | _, _, _, .equal => .equal
  | _, _, _, .notEqual => .notEqual
  | _, _, _, .rel => .rel
  | _, _, _, .notRel => .notRel
  | _, _, _, .inf left right => .inf (mapEquiv e left) (mapEquiv e right)
  | _, _, _, .sup c cont => .sup c (mapEquiv e cont)
  | _, _, _, .iInf cont => .iInf fun i ↦ mapEquiv e (cont i)
  | _, _, _, .iSup c cont => .iSup c (mapEquiv e cont)
  | _, _, s, .all cont => .all fun b ↦
      EvalEloiseStrategy.castAssign (by rw [Fin.comp_snoc, e.apply_symm_apply])
        (mapEquiv e (cont (e.symm b)))
  | _, _, s, .ex a cont =>
      .ex (e a) (EvalEloiseStrategy.castAssign (Fin.comp_snoc e s a) (mapEquiv e cont))

private theorem relMap_mapEquiv_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n))
    (s : Fin n → M) :
    (RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim (e ∘ s))) ↔
      (RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)) := by
  have he : Sum.elim Empty.elim (e ∘ s) = e ∘ Sum.elim Empty.elim s := by
    funext x
    rcases x with x | x
    · exact x.elim
    · rfl
  simp only [he, HomClass.realize_term]
  exact e.map_rel R _

private theorem eq_mapEquiv_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (s : Fin n → M) :
    t₁.realize (Sum.elim Empty.elim (e ∘ s)) = t₂.realize (Sum.elim Empty.elim (e ∘ s)) ↔
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s) := by
  have he : Sum.elim Empty.elim (e ∘ s) = e ∘ Sum.elim Empty.elim s := by
    funext x
    rcases x with x | x
    · exact x.elim
    · rfl
  simp only [he, HomClass.realize_term, e.injective.eq_iff]

/-- Structure isomorphism transport preserves winningness of Eloise's Evaluation Game
strategies. -/
theorem EvalEloiseStrategy.isWinning_mapEquiv {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M} {τ : EvalEloiseStrategy M ψ s},
      τ.IsWinning → (τ.mapEquiv e).IsWinning
  | _, .falsum, _, .falsum, h => h
  | _, .verum, _, .verum, h => h
  | _, .equal t₁ t₂, s, .equal, h => (eq_mapEquiv_iff e t₁ t₂ s).mpr h
  | _, .notEqual t₁ t₂, s, .notEqual, h => mt (eq_mapEquiv_iff e t₁ t₂ s).mp h
  | _, .rel R ts, s, .rel, h => (relMap_mapEquiv_iff e R ts s).mpr h
  | _, .notRel R ts, s, .notRel, h => mt (relMap_mapEquiv_iff e R ts s).mp h
  | _, .inf _ _, _, .inf left right, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_inf]
      exact ⟨isWinning_mapEquiv e h.1, isWinning_mapEquiv e h.2⟩
  | _, .sup _ _, _, .sup false cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_sup]
      exact isWinning_mapEquiv e h
  | _, .sup _ _, _, .sup true cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_sup]
      exact isWinning_mapEquiv e h
  | _, .iInf _, _, .iInf cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_iInf]
      exact fun i ↦ isWinning_mapEquiv e (h i)
  | _, .iSup _, _, .iSup c cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_iSup]
      exact isWinning_mapEquiv e h
  | _, .all _, _, .all cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_all]
      exact fun b ↦ EvalEloiseStrategy.isWinning_castAssign _ (isWinning_mapEquiv e (h (e.symm b)))
  | _, .ex _, _, .ex a cont, h => by
      dsimp only [EvalEloiseStrategy.mapEquiv]
      rw [EvalEloiseStrategy.isWinning_ex]
      exact EvalEloiseStrategy.isWinning_castAssign _ (isWinning_mapEquiv e h)

end CompositionalityAndFragments

/-! ### Submodel closure and restriction -/

section SubmodelClosure

variable {L : Language.{u, v}} {κ : Type uκ} {M : Type w}

/-- A subset `S ⊆ M` is closed under Eloise's strategy `τ` when every existential witness chosen
by `τ` lies in `S` whenever Abelard's universal choices stay in `S`. -/
def EvalEloiseStrategy.ClosedUnder (S : Set M) :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M}, EvalEloiseStrategy M ψ s → Prop
  | _, _, _, .falsum => True
  | _, _, _, .verum => True
  | _, _, _, .equal => True
  | _, _, _, .notEqual => True
  | _, _, _, .rel => True
  | _, _, _, .notRel => True
  | _, _, _, .inf l r => l.ClosedUnder S ∧ r.ClosedUnder S
  | _, _, _, .sup _ c => c.ClosedUnder S
  | _, _, _, .iInf c => ∀ i : κ, (c i).ClosedUnder S
  | _, _, _, .iSup _ c => c.ClosedUnder S
  | _, _, _, .all c => ∀ a ∈ S, (c a).ClosedUnder S
  | _, _, _, .ex a c => a ∈ S ∧ c.ClosedUnder S

/-- Restrict a strategy `τ : EvalEloiseStrategy M ψ s` to a substructure `N : L.Substructure M`
closed under `τ`, for an assignment `s` taking values in `N`. -/
def EvalEloiseStrategy.restrict [L.Structure M] (N : L.Substructure M) :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M} (τ : EvalEloiseStrategy M ψ s),
      τ.ClosedUnder (N : Set M) → (hs : ∀ i, s i ∈ N) →
      EvalEloiseStrategy N ψ (fun i ↦ ⟨s i, hs i⟩)
  | _, _, _, .falsum, _, _ => .falsum
  | _, _, _, .verum, _, _ => .verum
  | _, _, _, .equal, _, _ => .equal
  | _, _, _, .notEqual, _, _ => .notEqual
  | _, _, _, .rel, _, _ => .rel
  | _, _, _, .notRel, _, _ => .notRel
  | _, _, _, .inf left right, hN, hs =>
      .inf (restrict N left hN.1 hs) (restrict N right hN.2 hs)
  | _, _, _, .sup c cont, hN, hs => .sup c (restrict N cont hN hs)
  | _, _, _, .iInf cont, hN, hs => .iInf fun i ↦ restrict N (cont i) (hN i) hs
  | _, _, _, .iSup c cont, hN, hs => .iSup c (restrict N cont hN hs)
  | _, _, s, .all cont, hN, hs => .all fun a ↦
      EvalEloiseStrategy.castAssign (by
        funext i
        induction i using Fin.lastCases
        · apply Subtype.ext
          simp
        · apply Subtype.ext
          simp)
        (restrict N (cont a.1) (hN a.1 a.2) (fun i ↦ by
          induction i using Fin.lastCases
          · simp [a.2]
          · simpa using hs _))
  | _, _, s, .ex a cont, hN, hs => .ex ⟨a, hN.1⟩
      (EvalEloiseStrategy.castAssign (by
        funext i
        induction i using Fin.lastCases
        · apply Subtype.ext
          simp
        · apply Subtype.ext
          simp)
        (restrict N cont hN.2 (fun i ↦ by
          induction i using Fin.lastCases
          · simpa using hN.1
          · simpa using hs _)))

private theorem coe_realize_term_substructure [L.Structure M] (N : L.Substructure M)
    {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (s : Fin n → M) (hs : ∀ i, s i ∈ N) :
    ((t.realize (Sum.elim Empty.elim fun i ↦ (⟨s i, hs i⟩ : N)) : N) : M) =
      t.realize (Sum.elim Empty.elim s) := by
  have he : (N.subtype ∘ Sum.elim Empty.elim fun i ↦ (⟨s i, hs i⟩ : N)) =
      Sum.elim Empty.elim s := by
    funext x
    rcases x with x | x
    · exact x.elim
    · rfl
  change N.subtype (t.realize (Sum.elim Empty.elim fun i ↦ (⟨s i, hs i⟩ : N))) =
    t.realize (Sum.elim Empty.elim s)
  rw [← he]
  exact (HomClass.realize_term N.subtype).symm

private theorem relMap_substructure_iff [L.Structure M] (N : L.Substructure M)
    {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n))
    (s : Fin n → M) (hs : ∀ i, s i ∈ N) :
    RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim fun j ↦ (⟨s j, hs j⟩ : N))) ↔
      RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim s)) := by
  have hts : (fun i ↦ N.subtype ((ts i).realize (Sum.elim Empty.elim fun j ↦ (⟨s j, hs j⟩ : N)))) =
      fun i ↦ (ts i).realize (Sum.elim Empty.elim s) :=
    funext fun i ↦ coe_realize_term_substructure N (ts i) s hs
  rw [← hts]
  exact (N.subtype.map_rel R _).symm

/-- If `τ` is a winning strategy for Eloise in $G(M, \psi, s)$ and `N` is a submodel of `M`
closed under `τ`, then the restricted strategy `τ.restrict N` is winning in $G(N, \psi, s)$. -/
theorem EvalEloiseStrategy.isWinning_restrict [L.Structure M] (N : L.Substructure M) :
    ∀ {n : ℕ} {ψ : InfNNF L κ Empty n} {s : Fin n → M} {τ : EvalEloiseStrategy M ψ s}
      (hN : τ.ClosedUnder (N : Set M)) (hs : ∀ i, s i ∈ N),
      τ.IsWinning → (τ.restrict N hN hs).IsWinning
  | _, .falsum, _, .falsum, _, _, h => h
  | _, .verum, _, .verum, _, _, h => h
  | _, .equal t₁ t₂, s, .equal, _, hs, h => by
      rw [EvalEloiseStrategy.isWinning_equal] at h
      simp only [EvalEloiseStrategy.restrict, EvalEloiseStrategy.isWinning_equal]
      rw [← Subtype.coe_inj, coe_realize_term_substructure, coe_realize_term_substructure]
      exact h
  | _, .notEqual t₁ t₂, s, .notEqual, _, hs, h => by
      rw [EvalEloiseStrategy.isWinning_notEqual] at h
      simp only [EvalEloiseStrategy.restrict, EvalEloiseStrategy.isWinning_notEqual]
      intro heq
      apply h
      have heq' := congrArg Subtype.val heq
      rwa [coe_realize_term_substructure, coe_realize_term_substructure] at heq'
  | _, .rel R ts, s, .rel, _, hs, h => (relMap_substructure_iff N R ts s hs).mpr h
  | _, .notRel R ts, s, .notRel, _, hs, h => mt (relMap_substructure_iff N R ts s hs).mp h
  | _, .inf _ _, _, .inf left right, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_inf]
      exact ⟨isWinning_restrict N (τ := left) hN.1 hs h.1,
        isWinning_restrict N (τ := right) hN.2 hs h.2⟩
  | _, .sup _ _, _, .sup false cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_sup] at h ⊢
      exact isWinning_restrict N (τ := cont) hN hs h
  | _, .sup _ _, _, .sup true cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_sup] at h ⊢
      exact isWinning_restrict N (τ := cont) hN hs h
  | _, .iInf _, _, .iInf cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_iInf] at h ⊢
      exact fun i ↦ isWinning_restrict N (τ := cont i) (hN i) hs (h i)
  | _, .iSup _, _, .iSup c cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_iSup] at h ⊢
      exact isWinning_restrict N (τ := cont) hN hs h
  | _, .all _, _, .all cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_all] at h ⊢
      exact fun a ↦ EvalEloiseStrategy.isWinning_castAssign _
        (isWinning_restrict N (τ := cont a.1) (hN a.1 a.2) _ (h a.1))
  | _, .ex _, _, .ex a cont, hN, hs, h => by
      dsimp only [EvalEloiseStrategy.restrict]
      rw [EvalEloiseStrategy.isWinning_ex] at h ⊢
      exact EvalEloiseStrategy.isWinning_castAssign _
        (isWinning_restrict N (τ := cont) hN.2 _ h)

/-- The set $T(M, \tau)$ of countable submodels of $M$ closed under Eloise's strategy $\tau$. -/
def EvalEloiseStrategy.tauClosedSubmodels [L.Structure M] {φ : InfNNFSentence L κ}
    (τ : EvalEloiseStrategy M φ Fin.elim0) : Set (Set.CountableSubset M) :=
  {S | ∃ N : L.Substructure M, (N : Set M) = S ∧ τ.ClosedUnder (N : Set M)}

/-- The set $T(M, \phi)$ of countable submodels of $M$ agreeing with $M$ on the truth of $\phi$. -/
def InfNNFSentence.formulaSubmodels (M : Type w) [L.Structure M] (φ : InfNNFSentence L κ) :
    Set (Set.CountableSubset M) :=
  {S | ∃ N : L.Substructure M, (N : Set M) = S ∧ (φ.Realize N ↔ φ.Realize M)}

/-- If $\tau$ is a winning strategy for Eloise in $G(M, \phi)$, then every countable submodel in
$T(M, \tau)$ belongs to $T(M, \phi)$. -/
theorem EvalEloiseStrategy.IsWinning.tauClosedSubmodels_subset_formulaSubmodels
    [L.Structure M] {φ : InfNNFSentence L κ} {τ : EvalEloiseStrategy M φ Fin.elim0}
    (hτ : τ.IsWinning) :
    τ.tauClosedSubmodels ⊆ φ.formulaSubmodels M := by
  rintro S ⟨N, hNS, hNcl⟩
  refine ⟨N, hNS, iff_of_true ?_ (EvalEloiseStrategy.isWinning_realize hτ)⟩
  have hres : (τ.restrict N hNcl fun i ↦ i.elim0).IsWinning :=
    EvalEloiseStrategy.isWinning_restrict N hNcl (fun i ↦ i.elim0) hτ
  have heq : (fun i : Fin 0 ↦ (⟨(Fin.elim0 : Fin 0 → M) i, i.elim0⟩ : N)) = Fin.elim0 :=
    Subsingleton.elim _ _
  rw [InfNNFSentence.realize_def]
  exact EvalEloiseStrategy.isWinning_realize (EvalEloiseStrategy.isWinning_castAssign heq hres)

end SubmodelClosure

/-! ### The Cub Game $G_T$ and Kueker's Club Lemma -/

section CubGame

/-- A strategy for Eloise in the Cub Game $G_T$ on `X`: at her `n`-th move (`a_{2n+1}`), she
chooses an element of `X` depending on the `2n + 1` elements played so far. -/
def CubEloiseStrategy (X : Type w) : Type w :=
  ∀ n : ℕ, (Fin (2 * n + 1) → X) → X

/-- A strategy for Abelard in the Cub Game $G_T$ on `X`: at his `n`-th move (`a_{2n}`), he
chooses an element of `X` depending on the `2n` elements played so far. -/
def CubAbelardStrategy (X : Type w) : Type w :=
  ∀ n : ℕ, (Fin (2 * n) → X) → X

/-- Prefix of length `k` produced by playing Eloise's Cub Game strategy `E` against Abelard's
strategy `A`. -/
def cubPlayPrefix {X : Type w} (E : CubEloiseStrategy X) (A : CubAbelardStrategy X) :
    ∀ k : ℕ, Fin k → X
  | 0 => Fin.elim0
  | k + 1 =>
      let prev := cubPlayPrefix E A k
      let next : X :=
        if hk : k % 2 = 0 then
          A (k / 2) (prev ∘ Fin.cast (by omega))
        else
          E (k / 2) (prev ∘ Fin.cast (by omega))
      Fin.snoc prev next

/-- The `k`-th move in the Cub Game play of `E` against `A`. -/
def cubPlaySeq {X : Type w} (E : CubEloiseStrategy X) (A : CubAbelardStrategy X) (k : ℕ) : X :=
  cubPlayPrefix E A (k + 1) (Fin.last k)

theorem cubPlayPrefix_castLE {X : Type w} (E : CubEloiseStrategy X) (A : CubAbelardStrategy X) :
    ∀ {m k : ℕ} (hmk : m ≤ k) (i : Fin m),
      cubPlayPrefix E A k (Fin.castLE hmk i) = cubPlayPrefix E A m i
  | _, 0, hmk, i => by
      obtain rfl := Nat.eq_zero_of_le_zero hmk
      exact i.elim0
  | m, k + 1, hmk, i => by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hm : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hc : Fin.castLE hmk i = (Fin.castLE hm i).castSucc := rfl
        rw [hc, cubPlayPrefix, Fin.snoc_castSucc]
        exact cubPlayPrefix_castLE E A hm i

@[simp]
theorem cubPlayPrefix_eq_cubPlaySeq {X : Type w} (E : CubEloiseStrategy X)
    (A : CubAbelardStrategy X) {k : ℕ} (i : Fin k) :
    cubPlayPrefix E A k i = cubPlaySeq E A i.1 := by
  have hle : i.1 + 1 ≤ k := i.2
  have hcast : Fin.castLE hle (Fin.last i.1) = i := by
    ext
    simp
  rw [cubPlaySeq, ← cubPlayPrefix_castLE E A hle (Fin.last i.1), hcast]

private theorem cubPlayPrefix_step_even {X : Type w} (E : CubEloiseStrategy X)
    (A : CubAbelardStrategy X) (n : ℕ) (hk : (2 * n) % 2 = 0) :
    cubPlayPrefix E A (2 * n + 1) (Fin.last (2 * n)) =
      A (2 * n / 2) (cubPlayPrefix E A (2 * n) ∘ Fin.cast (by omega)) := by
  dsimp only [cubPlayPrefix]
  rw [Fin.snoc_last, dite_eq_left hk]

private theorem cubPlayPrefix_step_odd {X : Type w} (E : CubEloiseStrategy X)
    (A : CubAbelardStrategy X) (n : ℕ) (hk : (2 * n + 1) % 2 ≠ 0) :
    cubPlayPrefix E A (2 * n + 2) (Fin.last (2 * n + 1)) =
      E ((2 * n + 1) / 2) (cubPlayPrefix E A (2 * n + 1) ∘ Fin.cast (by omega)) := by
  dsimp only [cubPlayPrefix]
  rw [Fin.snoc_last, dite_eq_right hk]

private theorem app_finCast_congr {X : Type w} {m₁ : ℕ → ℕ} {k : ℕ}
    (F : ∀ n, (Fin (m₁ n) → X) → X) (f : Fin k → X) {a b : ℕ} (hab : a = b)
    (ha : m₁ a = k) (hb : m₁ b = k) :
    F a (f ∘ Fin.cast ha) = F b (f ∘ Fin.cast hb) := by
  subst hab
  rfl

theorem cubPlaySeq_two_mul {X : Type w} (E : CubEloiseStrategy X) (A : CubAbelardStrategy X)
    (n : ℕ) :
    cubPlaySeq E A (2 * n) =
      A n (cubPlayPrefix E A (2 * n) ∘ Fin.cast (by omega)) := by
  rw [cubPlaySeq, cubPlayPrefix_step_even E A n (by omega)]
  exact app_finCast_congr (m₁ := fun n ↦ 2 * n) A (cubPlayPrefix E A (2 * n))
    (by omega) (by omega) (by omega)

theorem cubPlaySeq_two_mul_add_one {X : Type w} (E : CubEloiseStrategy X)
    (A : CubAbelardStrategy X) (n : ℕ) :
    cubPlaySeq E A (2 * n + 1) =
      E n (cubPlayPrefix E A (2 * n + 1) ∘ Fin.cast (by omega)) := by
  rw [cubPlaySeq, cubPlayPrefix_step_odd E A n (by omega)]
  exact app_finCast_congr (m₁ := fun n ↦ 2 * n + 1) E (cubPlayPrefix E A (2 * n + 1))
    (by omega) (by omega) (by omega)

/-- The countable subset `{a₀, a₁, …} ∈ [X]^{≤ω}` produced by playing `E` against `A` in
the Cub Game. -/
def cubPlaySubset {X : Type w} (E : CubEloiseStrategy X) (A : CubAbelardStrategy X) :
    Set.CountableSubset X :=
  ⟨Set.range (cubPlaySeq E A), Set.countable_range _⟩

@[simp, grind =]
theorem mem_cubPlaySubset_iff {X : Type w} (E : CubEloiseStrategy X)
    (A : CubAbelardStrategy X) {x : X} :
    x ∈ cubPlaySubset E A ↔ ∃ k : ℕ, cubPlaySeq E A k = x := Iff.rfl

/-- `E` is a winning strategy for Eloise in the Cub Game $G_T$ if `{a₀, a₁, …} ∈ T` against
every strategy `A` of Abelard. -/
def CubEloiseStrategy.IsWinning {X : Type w} (E : CubEloiseStrategy X)
    (T : Set (Set.CountableSubset X)) : Prop :=
  ∀ A : CubAbelardStrategy X, cubPlaySubset E A ∈ T

/-- **Kueker's Club Theorem**: if Eloise has a winning strategy in the Cub Game $G_T$ on a
nonempty set `X`, then `T` contains a club subset of `[X]^{≤ω}`. -/
theorem CubEloiseStrategy.IsWinning.exists_isClub_subset {X : Type w} [Nonempty X]
    {T : Set (Set.CountableSubset X)} {E : CubEloiseStrategy X} (hE : E.IsWinning T) :
    ∃ 𝒞 : Set (Set.CountableSubset X), Set.CountableSubset.IsClub 𝒞 ∧ 𝒞 ⊆ T := by
  classical
  -- Map each finite list `u` to the countable set of `E`-responses to odd-length tuples from `u`.
  let h : List X → Set.CountableSubset X := fun u ↦
    ⟨Set.range fun p : Σ n : ℕ, (Fin (2 * n + 1) → {x : X // x ∈ u}) ↦
        E p.1 (fun i ↦ (p.2 i).1),
      Set.countable_range _⟩
  let x₀ : X := Classical.arbitrary X
  refine ⟨Set.Ici (Set.CountableSubset.singleton x₀) ∩ Set.CountableSubset.skolemClosedSet h,
    (Set.CountableSubset.isClub_Ici _).inter (Set.CountableSubset.isClub_skolemClosedSet h), ?_⟩
  rintro a ⟨ha_ne, ha_closed⟩
  have hane : (a : Set X).Nonempty := ⟨x₀, ha_ne (Set.CountableSubset.mem_singleton_iff.mpr rfl)⟩
  obtain ⟨e, he⟩ := (Set.CountableSubset.countable_coe a).exists_eq_range hane
  let A : CubAbelardStrategy X := fun n _ ↦ e n
  have hmem : ∀ k : ℕ, cubPlaySeq E A k ∈ a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have heq : n + n = 2 * n := by omega
        rw [heq, cubPlaySeq_two_mul]
        change e n ∈ a
        exact (he ▸ Set.mem_range_self n : e n ∈ (a : Set X))
      · rw [cubPlaySeq_two_mul_add_one]
        let prev : Fin (2 * n + 1) → a := fun i ↦
          ⟨(cubPlayPrefix E A (2 * n + 1) ∘ Fin.cast (by omega)) i, by
            rw [Function.comp_apply, cubPlayPrefix_eq_cubPlaySeq]
            exact ih i.1 (by omega)⟩
        let u : List X := List.ofFn fun i ↦ (prev i).1
        have hu_mem : ∀ x ∈ u, x ∈ a := by
          intro x hx
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          exact (prev i).2
        have hle : h u ≤ a := ha_closed u hu_mem
        refine hle ?_
        let g : Fin (2 * n + 1) → {x : X // x ∈ u} := fun i ↦
          ⟨(prev i).1, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
        exact ⟨⟨n, g⟩, rfl⟩
  have heq_a : cubPlaySubset E A = a := by
    ext x
    rw [mem_cubPlaySubset_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact hmem k
    · intro hx
      have hx' : x ∈ Set.range e := he.symm ▸ hx
      obtain ⟨n, rfl⟩ := hx'
      exact ⟨2 * n, cubPlaySeq_two_mul E A n⟩
  exact heq_a ▸ hE A

end CubGame

/-! ### Theorem 1: Game-Theoretic Löwenheim–Skolem Theorem for $L_{\omega_1\omega}$ -/

section LowenheimSkolem

variable {L : Language.{u, v}}

/-- Evaluate Eloise's strategy `τ` along an encoded sequence of Abelard moves `path : List ℕ`
(selecting branch parity at `inf`, index at `iInf`, and element index `xs ⟨c, hc⟩` at `all`),
returning the `ex` witness if `path` reaches an `ex` node before running out of bounds. -/
def EvalEloiseStrategy.evalWitness {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L ℕ Empty n} {s : Fin n → M},
      EvalEloiseStrategy M ψ s → {m : ℕ} → (Fin m → M) → List ℕ → Option M
  | _, _, _, .ex witness _, _, _, [] => some witness
  | _, _, _, .ex _ cont, _, xs, _ :: rest => EvalEloiseStrategy.evalWitness cont xs rest
  | _, _, _, .inf left right, _, xs, c :: rest =>
      if c % 2 = 0 then EvalEloiseStrategy.evalWitness left xs rest
      else EvalEloiseStrategy.evalWitness right xs rest
  | _, _, _, .sup _ cont, _, xs, rest => EvalEloiseStrategy.evalWitness cont xs rest
  | _, _, _, .iInf cont, _, xs, c :: rest => EvalEloiseStrategy.evalWitness (cont c) xs rest
  | _, _, _, .iSup _ cont, _, xs, rest => EvalEloiseStrategy.evalWitness cont xs rest
  | _, _, _, .all cont, m, xs, c :: rest =>
      if h : c < m then EvalEloiseStrategy.evalWitness (cont (xs ⟨c, h⟩)) xs rest else none
  | _, _, _, _, _, _, _ => none

/-- Unbounded sequence-indexed version of `EvalEloiseStrategy.evalWitness` using an infinite play
`f : ℕ → M` to resolve universal moves. -/
private def evalStrategyWitnessSeq {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L ℕ Empty n} {s : Fin n → M},
      EvalEloiseStrategy M ψ s → (ℕ → M) → List ℕ → Option M
  | _, _, _, .ex witness _, _, [] => some witness
  | _, _, _, .ex _ cont, f, _ :: rest => evalStrategyWitnessSeq cont f rest
  | _, _, _, .inf left right, f, c :: rest =>
      if c % 2 = 0 then evalStrategyWitnessSeq left f rest
      else evalStrategyWitnessSeq right f rest
  | _, _, _, .sup _ cont, f, rest => evalStrategyWitnessSeq cont f rest
  | _, _, _, .iInf cont, f, c :: rest => evalStrategyWitnessSeq (cont c) f rest
  | _, _, _, .iSup _ cont, f, rest => evalStrategyWitnessSeq cont f rest
  | _, _, _, .all cont, f, c :: rest => evalStrategyWitnessSeq (cont (f c)) f rest
  | _, _, _, _, _, _ => none

private theorem evalStrategyWitness_eq_seq {M : Type w} :
    ∀ {n : ℕ} {ψ : InfNNF L ℕ Empty n} {s : Fin n → M}
      (τ : EvalEloiseStrategy M ψ s) {m : ℕ} (xs : Fin m → M) (f : ℕ → M),
      (∀ i : Fin m, xs i = f i.1) → ∀ (path : List ℕ), (∀ c ∈ path, c < m) →
      τ.evalWitness xs path = evalStrategyWitnessSeq τ f path
  | _, _, _, .falsum, _, _, _, _, [], _ => rfl
  | _, _, _, .falsum, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .verum, _, _, _, _, [], _ => rfl
  | _, _, _, .verum, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .equal, _, _, _, _, [], _ => rfl
  | _, _, _, .equal, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .notEqual, _, _, _, _, [], _ => rfl
  | _, _, _, .notEqual, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .rel, _, _, _, _, [], _ => rfl
  | _, _, _, .rel, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .notRel, _, _, _, _, [], _ => rfl
  | _, _, _, .notRel, _, _, _, _, _ :: _, _ => rfl
  | _, _, _, .inf _ _, _, _, _, _, [], _ => rfl
  | _, _, _, .inf left right, _, xs, f, hxf, c :: rest, hbound => by
      have hrest : ∀ d ∈ rest, d < _ := fun d hd ↦ hbound d (List.mem_cons_of_mem c hd)
      dsimp only [EvalEloiseStrategy.evalWitness, evalStrategyWitnessSeq]
      split_ifs
      · exact evalStrategyWitness_eq_seq left xs f hxf rest hrest
      · exact evalStrategyWitness_eq_seq right xs f hxf rest hrest
  | _, _, _, .sup _ cont, _, xs, f, hxf, path, hbound =>
      evalStrategyWitness_eq_seq cont xs f hxf path hbound
  | _, _, _, .iInf _, _, _, _, _, [], _ => rfl
  | _, _, _, .iInf cont, _, xs, f, hxf, c :: rest, hbound =>
      evalStrategyWitness_eq_seq (cont c) xs f hxf rest
        fun d hd ↦ hbound d (List.mem_cons_of_mem c hd)
  | _, _, _, .iSup _ cont, _, xs, f, hxf, path, hbound =>
      evalStrategyWitness_eq_seq cont xs f hxf path hbound
  | _, _, _, .all _, _, _, _, _, [], _ => rfl
  | _, _, _, .all cont, m, xs, f, hxf, c :: rest, hbound => by
      have hc : c < m := hbound c List.mem_cons_self
      have hrest : ∀ d ∈ rest, d < m := fun d hd ↦ hbound d (List.mem_cons_of_mem c hd)
      dsimp only [EvalEloiseStrategy.evalWitness, evalStrategyWitnessSeq]
      rw [dite_eq_left hc, hxf ⟨c, hc⟩]
      exact evalStrategyWitness_eq_seq (cont (f c)) xs f hxf rest hrest
  | _, _, _, .ex _ _, _, _, _, _, [], _ => rfl
  | _, _, _, .ex _ cont, _, xs, f, hxf, c :: rest, hbound =>
      evalStrategyWitness_eq_seq cont xs f hxf rest
        fun d hd ↦ hbound d (List.mem_cons_of_mem c hd)

private theorem closedUnder_range_of_evalStrategyWitnessSeq {M : Type w} (f : ℕ → M) :
    ∀ {n : ℕ} {ψ : InfNNF L ℕ Empty n} {s : Fin n → M} (τ : EvalEloiseStrategy M ψ s),
      (∀ (path : List ℕ) (w : M), evalStrategyWitnessSeq τ f path = some w → w ∈ Set.range f) →
      τ.ClosedUnder (Set.range f)
  | _, _, _, .falsum, _ => trivial
  | _, _, _, .verum, _ => trivial
  | _, _, _, .equal, _ => trivial
  | _, _, _, .notEqual, _ => trivial
  | _, _, _, .rel, _ => trivial
  | _, _, _, .notRel, _ => trivial
  | _, _, _, .inf left right, h =>
      ⟨closedUnder_range_of_evalStrategyWitnessSeq f left fun path w hw ↦
          h (0 :: path) w (by simpa [evalStrategyWitnessSeq] using hw),
        closedUnder_range_of_evalStrategyWitnessSeq f right fun path w hw ↦
          h (1 :: path) w (by simpa [evalStrategyWitnessSeq] using hw)⟩
  | _, _, _, .sup _ cont, h =>
      closedUnder_range_of_evalStrategyWitnessSeq f cont fun path w hw ↦ h path w hw
  | _, _, _, .iInf cont, h => fun i ↦
      closedUnder_range_of_evalStrategyWitnessSeq f (cont i) fun path w hw ↦
        h (i :: path) w (by simpa [evalStrategyWitnessSeq] using hw)
  | _, _, _, .iSup _ cont, h =>
      closedUnder_range_of_evalStrategyWitnessSeq f cont fun path w hw ↦ h path w hw
  | _, _, _, .all cont, h => by
      rintro a ⟨c, rfl⟩
      exact closedUnder_range_of_evalStrategyWitnessSeq f (cont (f c)) fun path w hw ↦
        h (c :: path) w (by simpa [evalStrategyWitnessSeq] using hw)
  | _, _, _, .ex witness cont, h =>
      ⟨h [] witness rfl,
        closedUnder_range_of_evalStrategyWitnessSeq f cont fun path w hw ↦
          h (0 :: path) w (by simpa [evalStrategyWitnessSeq] using hw)⟩

/-- Bookkeeping task for Theorem 1 (`ls`): either a function symbol together with a tuple of
indices, or a coded sequence of Abelard moves in $G(M, \phi)$. -/
abbrev LsBookkeepingTask (L : Language.{u, v}) : Type u :=
  (Σ p : Σ l : ℕ, L.Functions l, (Fin p.1 → ℕ)) ⊕ List ℕ

/-- Evaluate a single bookkeeping task in the Cub Game strategy `lsUpsilon`. -/
def evalLsBookkeepingTask {M : Type w} [L.Structure M]
    {φ : InfNNFSentence L ℕ} (τ : EvalEloiseStrategy M φ Fin.elim0)
    (task : LsBookkeepingTask L) (n : ℕ) (xs : Fin (2 * n + 1) → M) : M :=
  match task with
  | .inl ⟨⟨l, f⟩, idx⟩ =>
      if h : ∀ i : Fin l, idx i < 2 * n + 1 then
        funMap f fun i ↦ xs ⟨idx i, h i⟩
      else
        xs ⟨0, Nat.succ_pos (2 * n)⟩
  | .inr path =>
      (τ.evalWitness xs path).getD (xs ⟨0, Nat.succ_pos (2 * n)⟩)

/-- Fixed enumeration of all bookkeeping tasks for Theorem 1 (`ls`). -/
noncomputable def lsTaskEnum (L : Language.{u, v})
    [Countable (Σ l, L.Functions l)] :
    {e : ℕ → LsBookkeepingTask L // Function.Surjective e} := by
  classical
  have : Nonempty (LsBookkeepingTask L) := ⟨.inr []⟩
  have hcnt : Countable (LsBookkeepingTask L) := inferInstance
  exact ⟨Classical.choose (exists_surjective_nat (LsBookkeepingTask L)),
    Classical.choose_spec (exists_surjective_nat (LsBookkeepingTask L))⟩

/-- The explicit strategy translation $\Upsilon$ of Theorem 1: given a model `M` in a language
with countably many function symbols, an $L_{\omega_1\omega}$-sentence `φ`, and a strategy `τ` of
Eloise in $G(M, \phi)$, `lsUpsilon τ` is a strategy of Eloise in the Cub Game $G_T$ on `M`
whose plays always produce countable submodels closed under `τ`. -/
noncomputable def lsUpsilon [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] {φ : InfNNFSentence L ℕ}
    (τ : EvalEloiseStrategy M φ Fin.elim0) : CubEloiseStrategy M :=
  fun n xs ↦ evalLsBookkeepingTask τ ((lsTaskEnum L).1 n.unpair.1) n xs

/-- Against every strategy of Abelard, `lsUpsilon τ` produces a countable submodel of `M` that is
closed under `τ` (so `lsUpsilon τ` is unconditionally a winning strategy in $G_{T(M, \tau)}$). -/
theorem isWinning_tauClosedSubmodels_lsUpsilon [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] {φ : InfNNFSentence L ℕ}
    (τ : EvalEloiseStrategy M φ Fin.elim0) :
    (lsUpsilon τ).IsWinning τ.tauClosedSubmodels := by
  classical
  intro A
  let f := cubPlaySeq (lsUpsilon τ) A
  have hsurj := (lsTaskEnum L).2
  have hfun : ∀ {l : ℕ} (fn : L.Functions l) (args : Fin l → M),
      (∀ i, args i ∈ Set.range f) → funMap fn args ∈ Set.range f := by
    intro l fn args hargs
    choose idx hidx using hargs
    let K : ℕ := Finset.univ.sup idx + 1
    obtain ⟨m, hm⟩ := hsurj (.inl ⟨⟨l, fn⟩, idx⟩)
    let n := Nat.pair m K
    have hlt : ∀ i : Fin l, idx i < 2 * n + 1 := fun i ↦ by
      have hle : idx i ≤ Finset.univ.sup idx := Finset.le_sup (Finset.mem_univ i)
      have hKn : K ≤ n := Nat.right_le_pair m K
      omega
    refine ⟨2 * n + 1, ?_⟩
    change cubPlaySeq (lsUpsilon τ) A (2 * n + 1) = funMap fn args
    rw [cubPlaySeq_two_mul_add_one]
    dsimp only [lsUpsilon]
    rw [Nat.unpair_pair, hm, evalLsBookkeepingTask, dite_eq_left hlt]
    congr 1
    funext i
    rw [Function.comp_apply, cubPlayPrefix_eq_cubPlaySeq]
    exact hidx i
  let N : L.Substructure M :=
    { carrier := Set.range f
      fun_mem := fun fn args hargs ↦ hfun fn args hargs }
  have hcl : τ.ClosedUnder (N : Set M) := by
    refine closedUnder_range_of_evalStrategyWitnessSeq f τ fun path w hw ↦ ?_
    let K : ℕ := path.foldr max 0 + 1
    have hpath_lt : ∀ c ∈ path, c < K := by
      intro c hc
      suffices ∀ l : List ℕ, c ∈ l → c ≤ l.foldr max 0 from Nat.lt_of_le_of_lt (this path hc)
        (Nat.lt_succ_self _)
      intro l hl
      induction l with
      | nil => simp at hl
      | cons d ds ih =>
        rcases List.mem_cons.mp hl with rfl | hds
        · exact le_max_left _ _
        · exact (ih hds).trans (le_max_right _ _)
    obtain ⟨m, hm⟩ := hsurj (.inr path)
    let n := Nat.pair m K
    have hbound : ∀ c ∈ path, c < 2 * n + 1 := fun c hc ↦ by
      have hKn : K ≤ n := Nat.right_le_pair m K
      exact Nat.lt_of_lt_of_le (hpath_lt c hc) (by omega)
    refine ⟨2 * n + 1, ?_⟩
    change cubPlaySeq (lsUpsilon τ) A (2 * n + 1) = w
    rw [cubPlaySeq_two_mul_add_one]
    dsimp only [lsUpsilon]
    rw [Nat.unpair_pair, hm, evalLsBookkeepingTask]
    have hxs_eq : τ.evalWitness
        (cubPlayPrefix (lsUpsilon τ) A (2 * n + 1) ∘
          Fin.cast (rfl : 2 * n + 1 = 2 * n + 1)) path =
        evalStrategyWitnessSeq τ f path :=
      evalStrategyWitness_eq_seq τ _ f
        (fun i ↦ by rw [Function.comp_apply, cubPlayPrefix_eq_cubPlaySeq]; rfl) path hbound
    rw [hxs_eq, hw]
    rfl
  exact ⟨N, rfl, hcl⟩

/-- If `τ` is a winning strategy for Eloise in $G(M, \phi)$, then `lsUpsilon τ` is a winning
strategy for Eloise in $G_{T(M, \phi)}$. -/
theorem isWinning_formulaSubmodels_lsUpsilon [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] {φ : InfNNFSentence L ℕ}
    {τ : EvalEloiseStrategy M φ Fin.elim0} (hτ : τ.IsWinning) :
    (lsUpsilon τ).IsWinning (φ.formulaSubmodels M) := fun A ↦
  hτ.tauClosedSubmodels_subset_formulaSubmodels (isWinning_tauClosedSubmodels_lsUpsilon τ A)

/-- **Theorem 1**: For any $L$-structure `M` in a language with countably many
function symbols and any $L_{\omega_1\omega}$-sentence `φ`, there is a mapping `Υ` sending every
strategy `τ` of Eloise in $G(M, \phi)$ to a strategy `Υ τ` of Eloise in $G_{T(M, \phi)}$ such
that if `τ` is a winning strategy, then `Υ τ` is also a winning strategy. -/
theorem lowenheim_skolem_cub_game [Countable (Σ l, L.Functions l)]
    (M : Type w) [L.Structure M] (φ : InfNNFSentence L ℕ) :
    ∃ Υ : EvalEloiseStrategy M φ Fin.elim0 → CubEloiseStrategy M,
      (∀ τ, (Υ τ).IsWinning τ.tauClosedSubmodels) ∧
      (∀ τ, τ.IsWinning → (Υ τ).IsWinning (φ.formulaSubmodels M)) :=
  ⟨lsUpsilon, isWinning_tauClosedSubmodels_lsUpsilon, fun _ hτ ↦
    isWinning_formulaSubmodels_lsUpsilon hτ⟩

/-- **Downward Löwenheim–Skolem for $L_{\omega_1\omega}$ via the Evaluation Game**: for any
nonempty $L$-structure `M` in a language with countably many function symbols and any
$L_{\omega_1\omega}$-sentence `φ`, the family $T(M, \phi)$ of countable submodels agreeing with
`M` on `φ` is nonempty (and in fact contains a club). -/
theorem nonempty_formulaSubmodels_of_nonempty [Countable (Σ l, L.Functions l)]
    (M : Type w) [L.Structure M] [Nonempty M] (φ : InfNNFSentence L ℕ) :
    (φ.formulaSubmodels M).Nonempty := by
  classical
  let A₀ : CubAbelardStrategy M := fun _ _ ↦ Classical.arbitrary M
  by_cases hφ : φ.Realize M
  · obtain ⟨τ, hτ⟩ := evalEloiseStrategy_isWinning_of_realize
      ((InfNNFSentence.realize_def φ M).mp hφ)
    exact ⟨cubPlaySubset (lsUpsilon τ) A₀, isWinning_formulaSubmodels_lsUpsilon hτ A₀⟩
  · have hneg : InfNNFSentence.Realize φ.neg M := by
      rw [InfNNFSentence.realize_def, InfNNF.realize_neg]
      exact hφ
    obtain ⟨τ, hτ⟩ := evalEloiseStrategy_isWinning_of_realize
      ((InfNNFSentence.realize_def φ.neg M).mp hneg)
    obtain ⟨N, hNS, hNneg⟩ := isWinning_formulaSubmodels_lsUpsilon hτ A₀
    refine ⟨cubPlaySubset (lsUpsilon τ) A₀, N, hNS, ?_⟩
    simpa only [InfNNFSentence.realize_def, InfNNF.realize_neg, not_iff_not] using hNneg

/-- **Club Löwenheim–Skolem for $L_{\omega_1\omega}$**: for any nonempty $L$-structure `M` in a
language with countably many function symbols and any $L_{\omega_1\omega}$-sentence `φ`, the family
$T(M, \phi)$ of countable submodels agreeing with `M` on `φ` contains a club subset of
`[M]^{≤ω}`. -/
theorem exists_isClub_subset_formulaSubmodels [Countable (Σ l, L.Functions l)]
    (M : Type w) [L.Structure M] [Nonempty M] (φ : InfNNFSentence L ℕ) :
    ∃ 𝒞 : Set (Set.CountableSubset M),
      Set.CountableSubset.IsClub 𝒞 ∧ 𝒞 ⊆ φ.formulaSubmodels M := by
  classical
  by_cases hφ : φ.Realize M
  · obtain ⟨τ, hτ⟩ := evalEloiseStrategy_isWinning_of_realize
      ((InfNNFSentence.realize_def φ M).mp hφ)
    exact (isWinning_formulaSubmodels_lsUpsilon hτ).exists_isClub_subset
  · have hneg : InfNNFSentence.Realize φ.neg M := by
      rw [InfNNFSentence.realize_def, InfNNF.realize_neg]
      exact hφ
    obtain ⟨τ, hτ⟩ := evalEloiseStrategy_isWinning_of_realize
      ((InfNNFSentence.realize_def φ.neg M).mp hneg)
    obtain ⟨𝒞, hclub, hsub⟩ := (isWinning_formulaSubmodels_lsUpsilon hτ).exists_isClub_subset
    refine ⟨𝒞, hclub, fun S hS ↦ ?_⟩
    obtain ⟨N, hNS, hNneg⟩ := hsub hS
    refine ⟨N, hNS, ?_⟩
    simpa only [InfNNFSentence.realize_def, InfNNF.realize_neg, not_iff_not] using hNneg

end LowenheimSkolem

end Papers.arxiv_2212_01658
