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

public import Papers.arxiv_2212_01658.EvalGame
public import TauCeti.ModelTheory.BackAndForth.Game.Finite

public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# The Ehrenfeucht–Fraïssé Game and Translation to the Evaluation Game

This module formalizes the first half of Section 4 of Jouko Väänänen's *The Strategic Balance of
Games in Logic* (`arXiv:2212.01658`):

1. **Literal Agreement (`SameLiterals`)**: agreement of paired `n`-tuples `a : Fin n → M` and
   `b : Fin n → N` on all term equalities `t₁ = t₂` and relation applications `R(ts)` over
   `L.Term (Empty ⊕ Fin n)`, equivalence with `TauCeti.SameAtomicType` for relational languages,
   and preservation under structure isomorphisms and tuple restriction.
2. **The Ehrenfeucht–Fraïssé Game $\mathrm{EF}_k(M, N)$**: inductive strategies for Eloise
   (`EFEloiseStrategy`) and Abelard (`EFAbelardStrategy`), their winning predicates
   (`EFEloiseStrategy.IsWinning`, `EFAbelardStrategy.IsWinning`), equivalence between winning
   Eloise strategies and `TauCeti.EFStrategy` for relational languages, mutual exclusivity
   (`not_efEloise_and_efAbelard_isWinning`), and determinacy (`efGame_determined`).
3. **Standard Examples**: winning Eloise strategies induced by structure isomorphisms
   (`EFEloiseStrategy.ofEquiv`, `EFEloiseStrategy.isWinning_ofEquiv`), for pairs of structures
   of size at least `m` in the empty vocabulary (`exists_efEloiseStrategy_isWinning_emptyLang`),
   and for pairs of finite linear orders of size at least `2 ^ m`
   (`exists_efEloiseStrategy_isWinning_linearOrder`).
4. **Strategy Translation $\Theta(\sigma, \tau)$**: constructive translation `efEvalTheta` mapping
   any Eloise strategy `τ` in $\mathrm{EF}_m(M, N)$ and any Eloise strategy `σ` in $G(M, \psi)$
   (for an $L_{\infty\omega}$-formula `ψ` of quantifier rank at most `m`) to an Eloise strategy in
   $G(N, \psi)$, preserving winning strategies (`isWinning_efEvalTheta`,
   `ef_and_eval_to_eval_translation`).
-/

public section

universe u v uκ w w' w''

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### Literal agreement of finite tuples -/

/-- Agreement of `n`-tuples `a : Fin n → M` and `b : Fin n → N` on all atomic `L`-formulas
(and hence all `L`-literals): term equalities `t₁ = t₂` and relation applications `R(ts)` over
`L.Term (Empty ⊕ Fin n)`. -/
structure SameLiterals (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop where
  /-- The two tuples satisfy the same term equalities `t₁ = t₂`. -/
  equal_iff : ∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
    (t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a)) ↔
      (t₁.realize (Sum.elim Empty.elim b) = t₂.realize (Sum.elim Empty.elim b))
  /-- The two tuples satisfy the same relation applications `R(ts)`. -/
  rel_iff : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)),
    RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) ↔
      RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim b))

/-- Definitional characterization of `SameLiterals` as agreement on all term equalities and
relation applications. -/
theorem sameLiterals_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameLiterals L a b ↔
      (∀ t₁ t₂ : L.Term (Empty ⊕ Fin n),
        (t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a)) ↔
          (t₁.realize (Sum.elim Empty.elim b) = t₂.realize (Sum.elim Empty.elim b))) ∧
      (∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)),
        RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) ↔
          RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim b))) :=
  ⟨fun h ↦ ⟨h.equal_iff, h.rel_iff⟩, fun ⟨he, hr⟩ ↦ ⟨he, hr⟩⟩

namespace SameLiterals

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]
variable {n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}

/-- Tuples with `SameLiterals` agree on all negated term equalities `t₁ ≠ t₂`. -/
theorem notEqual_iff (h : SameLiterals L a b) (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (t₁.realize (Sum.elim Empty.elim a) ≠ t₂.realize (Sum.elim Empty.elim a)) ↔
      (t₁.realize (Sum.elim Empty.elim b) ≠ t₂.realize (Sum.elim Empty.elim b)) :=
  (h.equal_iff t₁ t₂).not

/-- Tuples with `SameLiterals` agree on all negated relation applications `¬R(ts)`. -/
theorem notRel_iff (h : SameLiterals L a b) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    ¬RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim a)) ↔
      ¬RelMap R (fun i ↦ (ts i).realize (Sum.elim Empty.elim b)) :=
  (h.rel_iff R ts).not

/-- Every tuple has `SameLiterals` with itself. -/
@[refl, simp] theorem refl (a : Fin n → M) : SameLiterals L a a :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- `SameLiterals` is symmetric across structures. -/
@[symm] theorem symm (h : SameLiterals L a b) : SameLiterals L b a :=
  ⟨fun t₁ t₂ ↦ (h.equal_iff t₁ t₂).symm, fun R ts ↦ (h.rel_iff R ts).symm⟩

/-- `SameLiterals` is transitive across three structures. -/
@[trans] theorem trans (hab : SameLiterals L a b) (hbc : SameLiterals L b c) :
    SameLiterals L a c :=
  ⟨fun t₁ t₂ ↦ (hab.equal_iff t₁ t₂).trans (hbc.equal_iff t₁ t₂),
   fun R ts ↦ (hab.rel_iff R ts).trans (hbc.rel_iff R ts)⟩

private theorem term_realize_comp {k : ℕ} (g : Fin k → Fin n) (a : Fin n → M) :
    ∀ t : L.Term (Empty ⊕ Fin k),
      (t.relabel (Sum.map id g)).realize (Sum.elim Empty.elim a) =
        t.realize (Sum.elim Empty.elim (a ∘ g))
  | .var (.inl e) => e.elim
  | .var (.inr i) => rfl
  | .func _ ts => by
      simp only [Term.relabel, Term.realize_func]
      exact congrArg _ (funext fun i ↦ term_realize_comp g a (ts i))

/-- `SameLiterals` is preserved by reindexing both tuples along a common map `g : Fin k → Fin n`. -/
theorem comp (h : SameLiterals L a b) {k : ℕ} (g : Fin k → Fin n) :
    SameLiterals L (a ∘ g) (b ∘ g) where
  equal_iff t₁ t₂ := by
    rw [← term_realize_comp g a t₁, ← term_realize_comp g a t₂,
      ← term_realize_comp g b t₁, ← term_realize_comp g b t₂]
    exact h.equal_iff _ _
  rel_iff R ts := by
    simp_rw [← term_realize_comp g a, ← term_realize_comp g b]
    exact h.rel_iff R _

/-- Restricting extended tuples `Fin.snoc a x` and `Fin.snoc b y` preserves `SameLiterals`. -/
theorem restrict_snoc {x : M} {y : N}
    (h : SameLiterals L (Fin.snoc a x) (Fin.snoc b y)) : SameLiterals L a b := by
  simpa only [show Fin.snoc a x ∘ Fin.castSucc = a from funext fun i ↦ by simp,
    show Fin.snoc b y ∘ Fin.castSucc = b from funext fun i ↦ by simp] using
    h.comp Fin.castSucc

private theorem term_isEmpty_of_isEmpty {ι : Type*} [IsEmpty ι] [IsEmpty (L.Functions 0)] :
    IsEmpty (L.Term ι) :=
  ⟨fun t ↦ by
    induction t with
    | var v => exact isEmptyElim v
    | @func l f _ ih =>
        cases l with
        | zero => exact isEmptyElim f
        | succ _ => exact ih 0⟩

/-- Empty tuples over a signature without constants or nullary relations trivially agree on all
literals. -/
theorem of_isEmpty_fin [IsEmpty (Fin n)] [IsEmpty (L.Functions 0)] [IsEmpty (L.Relations 0)]
    (a : Fin n → M) (b : Fin n → N) : SameLiterals L a b := by
  have : IsEmpty (L.Term (Empty ⊕ Fin n)) := term_isEmpty_of_isEmpty
  refine ⟨fun t₁ _ ↦ isEmptyElim t₁, fun {l} R ts ↦ ?_⟩
  cases l with
  | zero => exact isEmptyElim R
  | succ _ => exact isEmptyElim (ts 0)

private theorem equiv_realize_term (e : M ≃[L] N) (a : Fin n → M) :
    ∀ t : L.Term (Empty ⊕ Fin n),
      t.realize (Sum.elim Empty.elim (e ∘ a)) = e (t.realize (Sum.elim Empty.elim a))
  | .var (.inl x) => x.elim
  | .var (.inr _) => rfl
  | .func _ ts => by
      simp only [Term.realize_func, Equiv.map_fun]
      exact congrArg _ (funext fun i ↦ equiv_realize_term e a (ts i))

/-- A structure isomorphism `e : M ≃[L] N` preserves all literals on `a` and `e ∘ a`. -/
theorem of_equiv (e : M ≃[L] N) (a : Fin n → M) : SameLiterals L a (e ∘ a) where
  equal_iff t₁ t₂ := by
    rw [equiv_realize_term e a t₁, equiv_realize_term e a t₂, e.injective.eq_iff]
  rel_iff R ts := by
    have hts : (fun i ↦ (ts i).realize (Sum.elim Empty.elim (e ∘ a))) =
        e ∘ fun i ↦ (ts i).realize (Sum.elim Empty.elim a) :=
      funext fun i ↦ equiv_realize_term e a (ts i)
    rw [hts, e.map_rel]

end SameLiterals

private theorem term_isRelational_eq_var {L : Language.{u, v}} [L.IsRelational] {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) : ∃ i : Fin n, t = .var (.inr i) := by
  cases t with
  | func f _ => exact isEmptyElim f
  | var v =>
    cases v with
    | inl e => exact e.elim
    | inr i => exact ⟨i, rfl⟩

/-- In a relational language, `SameLiterals` coincides with `TauCeti.SameAtomicType`. -/
theorem sameLiterals_iff_sameAtomicType {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameLiterals L a b ↔ TauCeti.SameAtomicType (L := L) a b := by
  rw [sameLiterals_iff, TauCeti.sameAtomicType_iff]
  refine ⟨fun ⟨he, hr⟩ ↦ ⟨fun i j ↦ ?_, fun R f ↦ ?_⟩,
    fun ⟨he, hr⟩ ↦ ⟨fun t₁ t₂ ↦ ?_, fun R ts ↦ ?_⟩⟩
  · simpa using he (.var (.inr i)) (.var (.inr j))
  · simpa only [Function.comp_def, Term.realize_var, Sum.elim_inr] using
      hr R fun k ↦ .var (.inr (f k))
  · obtain ⟨i, rfl⟩ := term_isRelational_eq_var t₁
    obtain ⟨j, rfl⟩ := term_isRelational_eq_var t₂
    simpa using he i j
  · choose f hf using fun k ↦ term_isRelational_eq_var (ts k)
    have hta : (fun k ↦ (ts k).realize (Sum.elim Empty.elim a)) = a ∘ f :=
      funext fun k ↦ by simp [hf k]
    have htb : (fun k ↦ (ts k).realize (Sum.elim Empty.elim b)) = b ∘ f :=
      funext fun k ↦ by simp [hf k]
    rw [hta, htb]
    exact hr R f

/-! ### Ehrenfeucht–Fraïssé strategies, equivalence with `TauCeti`, and determinacy -/

/-- A strategy for Eloise in the $k$-round Ehrenfeucht–Fraïssé game $\mathrm{EF}_k(M, N)$ starting
from paired `n`-tuples `a : Fin n → M` and `b : Fin n → N`. At each round, `forth` specifies
Eloise's response in `N` to Abelard's move `x : M`, and `back` specifies Eloise's response in `M`
to Abelard's move `y : N`, paired with continuation strategies for the remaining `k` rounds. -/
inductive EFEloiseStrategy (M : Type w) (N : Type w') :
    ℕ → {n : ℕ} → (Fin n → M) → (Fin n → N) → Type (max w w') where
  /-- Zero moves remaining: the play ends at `(a, b)`. -/
  | zero {n : ℕ} {a : Fin n → M} {b : Fin n → N} : EFEloiseStrategy M N 0 a b
  /-- Respond to `x : M` via `forth x` and to `y : N` via `back y`, with continuations for `k`
  remaining moves. -/
  | succ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
      (forth : M → N) (back : N → M)
      (forth_cont : ∀ x : M, EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b (forth x)))
      (back_cont : ∀ y : N, EFEloiseStrategy M N k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      EFEloiseStrategy M N (k + 1) a b

/-- A strategy for Abelard in the $k$-round Ehrenfeucht–Fraïssé game $\mathrm{EF}_k(M, N)$ starting
from paired `n`-tuples `a : Fin n → M` and `b : Fin n → N`. At each round, Abelard chooses either
`x : M` (`left`) or `y : N` (`right`) and supplies a continuation strategy for every possible
response of Eloise. -/
inductive EFAbelardStrategy (M : Type w) (N : Type w') :
    ℕ → {n : ℕ} → (Fin n → M) → (Fin n → N) → Type (max w w') where
  /-- Zero moves remaining: the play ends at `(a, b)`. -/
  | zero {n : ℕ} {a : Fin n → M} {b : Fin n → N} : EFAbelardStrategy M N 0 a b
  /-- Abelard plays `x : M` and supplies a continuation for every response `y : N` of Eloise. -/
  | left {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (x : M)
      (cont : ∀ y : N, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
      EFAbelardStrategy M N (k + 1) a b
  /-- Abelard plays `y : N` and supplies a continuation for every response `x : M` of Eloise. -/
  | right {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (y : N)
      (cont : ∀ x : M, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
      EFAbelardStrategy M N (k + 1) a b

namespace EFEloiseStrategy

/-- Predicate asserting that Eloise's strategy `τ` wins in $\mathrm{EF}_k(M, N)$ from `(a, b)`:
`SameLiterals L` holds at `(a, b)` and at every position reachable under `τ`. -/
@[expose] def IsWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFEloiseStrategy M N k a b → Prop
  | _, _, a, b, .zero => SameLiterals L a b
  | _, _, a, b, .succ _ _ forth_cont back_cont =>
      SameLiterals L a b ∧
        (∀ x : M, IsWinning (L := L) (forth_cont x)) ∧
        (∀ y : N, IsWinning (L := L) (back_cont y))

@[simp, grind =] theorem isWinning_zero {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFEloiseStrategy M N 0 a b).IsWinning (L := L) ↔ SameLiterals L a b := Iff.rfl

@[simp, grind =] theorem isWinning_succ {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (forth : M → N) (back : N → M)
    (forth_cont : ∀ x : M, EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b (forth x)))
    (back_cont : ∀ y : N, EFEloiseStrategy M N k (Fin.snoc a (back y)) (Fin.snoc b y)) :
    (EFEloiseStrategy.succ forth back forth_cont back_cont).IsWinning (L := L) ↔
      SameLiterals L a b ∧ (∀ x : M, (forth_cont x).IsWinning (L := L)) ∧
        (∀ y : N, (back_cont y).IsWinning (L := L)) := Iff.rfl

/-- Any winning strategy for Eloise witnesses `SameLiterals L a b` at the current position. -/
theorem IsWinning.sameLiterals {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    {τ : EFEloiseStrategy M N k a b} (hτ : τ.IsWinning (L := L)) : SameLiterals L a b := by
  cases τ with | zero => exact hτ | succ _ _ _ _ => exact hτ.1

/-- Swap the roles of `M` and `N` in an Eloise strategy. -/
def symm {M : Type w} {N : Type w'} :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFEloiseStrategy M N k a b → EFEloiseStrategy N M k b a
  | 0, _, _, _, .zero => .zero
  | _ + 1, _, _, _, .succ forth back forth_cont back_cont =>
      .succ back forth (fun y ↦ symm (back_cont y)) (fun x ↦ symm (forth_cont x))

/-- Swapping `M` and `N` preserves winning strategies for Eloise. -/
theorem isWinning_symm {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {τ : EFEloiseStrategy M N k a b},
      τ.IsWinning (L := L) → τ.symm.IsWinning (L := L)
  | 0, _, _, _, .zero, h => h.symm
  | _ + 1, _, _, _, .succ _ _ _ _, h =>
      ⟨h.1.symm, fun y ↦ isWinning_symm (h.2.2 y), fun x ↦ isWinning_symm (h.2.1 x)⟩

end EFEloiseStrategy

namespace EFAbelardStrategy

/-- Predicate asserting that Abelard's strategy `σ` wins in $\mathrm{EF}_k(M, N)$ from `(a, b)`:
either `(a, b)` already violates `SameLiterals L a b`, or for every response of Eloise the
continuation strategy is winning. -/
@[expose] def IsWinning {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b → Prop
  | _, _, a, b, .zero => ¬SameLiterals L a b
  | _, _, a, b, .left _ cont => ¬SameLiterals L a b ∨ ∀ y : N, IsWinning (L := L) (cont y)
  | _, _, a, b, .right _ cont => ¬SameLiterals L a b ∨ ∀ x : M, IsWinning (L := L) (cont x)

@[simp, grind =] theorem isWinning_zero {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    (.zero : EFAbelardStrategy M N 0 a b).IsWinning (L := L) ↔ ¬SameLiterals L a b := Iff.rfl

@[simp, grind =] theorem isWinning_left {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (x : M) (cont : ∀ y : N, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
    (EFAbelardStrategy.left x cont).IsWinning (L := L) ↔
      ¬SameLiterals L a b ∨ ∀ y : N, (cont y).IsWinning (L := L) := Iff.rfl

@[simp, grind =] theorem isWinning_right {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (y : N) (cont : ∀ x : M, EFAbelardStrategy M N k (Fin.snoc a x) (Fin.snoc b y)) :
    (EFAbelardStrategy.right y cont).IsWinning (L := L) ↔
      ¬SameLiterals L a b ∨ ∀ x : M, (cont x).IsWinning (L := L) := Iff.rfl

end EFAbelardStrategy

section TauCetiEquiv

variable (L : Language.{u, v}) [L.IsRelational]
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private def toTauCetiEFStrategyAux : ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (τ : EFEloiseStrategy M N k a b), τ.IsWinning (L := L) → TauCeti.EFStrategy L k a b
  | 0, _, a, b, .zero, h => .zero ((sameLiterals_iff_sameAtomicType a b).mp h)
  | _ + 1, _, a, b, .succ forth back fc bc, h =>
      .succ ((sameLiterals_iff_sameAtomicType a b).mp h.1) forth back
        (fun x ↦ toTauCetiEFStrategyAux (fc x) (h.2.1 x))
        (fun y ↦ toTauCetiEFStrategyAux (bc y) (h.2.2 y))

private def ofTauCetiEFStrategy : ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
    TauCeti.EFStrategy L k a b → {τ : EFEloiseStrategy M N k a b // τ.IsWinning (L := L)}
  | 0, _, a, b, .zero hat => ⟨.zero, (sameLiterals_iff_sameAtomicType a b).mpr hat⟩
  | _ + 1, _, a, b, .succ hat forth back fc bc =>
      ⟨.succ forth back (fun x ↦ (ofTauCetiEFStrategy (fc x)).1)
          (fun y ↦ (ofTauCetiEFStrategy (bc y)).1),
       (sameLiterals_iff_sameAtomicType a b).mpr hat,
       fun x ↦ (ofTauCetiEFStrategy (fc x)).2, fun y ↦ (ofTauCetiEFStrategy (bc y)).2⟩

private theorem ofTauCeti_toTauCeti : ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (s : {τ : EFEloiseStrategy M N k a b // τ.IsWinning (L := L)}),
    ofTauCetiEFStrategy L (toTauCetiEFStrategyAux L s.1 s.2) = s
  | 0, _, _, _, ⟨.zero, _⟩ => Subtype.ext rfl
  | _ + 1, _, _, _, ⟨.succ _ _ fc bc, h⟩ => Subtype.ext <| by
      simp only [toTauCetiEFStrategyAux, ofTauCetiEFStrategy, EFEloiseStrategy.succ.injEq,
        heq_eq_eq, true_and]
      exact ⟨funext fun x ↦ congrArg Subtype.val (ofTauCeti_toTauCeti ⟨fc x, h.2.1 x⟩),
        funext fun y ↦ congrArg Subtype.val (ofTauCeti_toTauCeti ⟨bc y, h.2.2 y⟩)⟩

private theorem toTauCeti_ofTauCeti : ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (s : TauCeti.EFStrategy L k a b),
    toTauCetiEFStrategyAux L (ofTauCetiEFStrategy L s).1 (ofTauCetiEFStrategy L s).2 = s
  | 0, _, _, _, .zero _ => rfl
  | _ + 1, _, _, _, .succ h f g fc bc => by
      simp only [ofTauCetiEFStrategy, toTauCetiEFStrategyAux]
      exact congrArg₂ (TauCeti.EFStrategy.succ h f g)
        (funext fun x ↦ toTauCeti_ofTauCeti (fc x))
        (funext fun y ↦ toTauCeti_ofTauCeti (bc y))

/-- For a relational language `L`, winning strategies for Eloise in `EFEloiseStrategy` are in
canonical bijection with `TauCeti.EFStrategy`. -/
def efEloiseStrategyWinningEquivTauCeti {k n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    {τ : EFEloiseStrategy M N k a b // τ.IsWinning (L := L)} ≃ TauCeti.EFStrategy L k a b where
  toFun s := toTauCetiEFStrategyAux L s.1 s.2
  invFun := ofTauCetiEFStrategy L
  left_inv := ofTauCeti_toTauCeti L
  right_inv := toTauCeti_ofTauCeti L

end TauCetiEquiv

/-- Mutual exclusivity of winning strategies for Eloise and Abelard in $\mathrm{EF}_k(M, N)$. -/
theorem not_efEloise_and_efAbelard_isWinning {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
      {τ : EFEloiseStrategy M N k a b} {σ : EFAbelardStrategy M N k a b},
      τ.IsWinning (L := L) → σ.IsWinning (L := L) → False
  | 0, _, _, _, .zero, .zero, hτ, hσ => hσ hτ
  | _ + 1, _, _, _, .succ f _ _fc _, .left x _cont, hτ, hσ =>
      hσ.elim (fun h ↦ h hτ.1) fun h ↦ not_efEloise_and_efAbelard_isWinning (hτ.2.1 x) (h (f x))
  | _ + 1, _, _, _, .succ _ g _ _bc, .right y _cont, hτ, hσ =>
      hσ.elim (fun h ↦ h hτ.1) fun h ↦ not_efEloise_and_efAbelard_isWinning (hτ.2.2 y) (h (g y))

private def efAbelardLeftConst {M : Type w} {N : Type w'} (x : M) :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b
  | 0, _, _, _ => .zero
  | _ + 1, _, _, _ => .left x fun _ ↦ efAbelardLeftConst x

private def efAbelardRightConst {M : Type w} {N : Type w'} (y : N) :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N}, EFAbelardStrategy M N k a b
  | 0, _, _, _ => .zero
  | _ + 1, _, _, _ => .right y fun _ ↦ efAbelardRightConst y

/-- **Determinacy of the finite Ehrenfeucht–Fraïssé game**: whenever at least one of the two
structures is nonempty, either Eloise or Abelard has a winning strategy in $\mathrm{EF}_k(M, N)$. -/
theorem efGame_determined {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hMN : Nonempty M ∨ Nonempty N) :
    ∀ {k n : ℕ} (a : Fin n → M) (b : Fin n → N),
      (∃ τ : EFEloiseStrategy M N k a b, τ.IsWinning (L := L)) ∨
        (∃ σ : EFAbelardStrategy M N k a b, σ.IsWinning (L := L))
  | 0, _, a, b => by
      classical
      by_cases hsame : SameLiterals L a b
      · exact Or.inl ⟨.zero, hsame⟩
      · exact Or.inr ⟨.zero, hsame⟩
  | k + 1, _, a, b => by
      classical
      by_cases hsame : SameLiterals L a b
      · by_cases hforth :
            ∀ x : M, ∃ y : N, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
              τ.IsWinning (L := L)
        · by_cases hback :
              ∀ y : N, ∃ x : M, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
                τ.IsWinning (L := L)
          · choose f hf using hforth
            choose g hg using hback
            exact Or.inl ⟨.succ f g (fun x ↦ (hf x).choose) (fun y ↦ (hg y).choose),
              hsame, fun x ↦ (hf x).choose_spec, fun y ↦ (hg y).choose_spec⟩
          · push Not at hback
            obtain ⟨y, hy⟩ := hback
            choose cont hcont using fun x ↦
              (efGame_determined (.inr ⟨y⟩) (Fin.snoc a x) (Fin.snoc b y)).resolve_left
                fun ⟨τ, hτ⟩ ↦ hy x τ hτ
            exact Or.inr ⟨.right y cont, Or.inr hcont⟩
        · push Not at hforth
          obtain ⟨x, hx⟩ := hforth
          choose cont hcont using fun y ↦
            (efGame_determined (.inl ⟨x⟩) (Fin.snoc a x) (Fin.snoc b y)).resolve_left
              fun ⟨τ, hτ⟩ ↦ hx y τ hτ
          exact Or.inr ⟨.left x cont, Or.inr hcont⟩
      · rcases hMN with hM | hN
        · obtain ⟨x⟩ := hM
          exact Or.inr ⟨.left x fun _ ↦ efAbelardLeftConst x, Or.inl hsame⟩
        · obtain ⟨y⟩ := hN
          exact Or.inr ⟨.right y fun _ ↦ efAbelardRightConst y, Or.inl hsame⟩

/-! ### Standard examples: structure isomorphisms and pure sets -/

namespace EFEloiseStrategy

/-- Strategy for Eloise induced by a structure isomorphism `e : M ≃[L] N`: she responds to
`x : M` with `e x` and to `y : N` with `e.symm y`. -/
def ofEquiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N), EFEloiseStrategy M N k a b
  | 0, _, _, _ => .zero
  | k + 1, _, a, b =>
      .succ (fun x ↦ e x) (fun y ↦ e.symm y)
        (fun x ↦ ofEquiv e k (Fin.snoc a x) (Fin.snoc b (e x)))
        (fun y ↦ ofEquiv e k (Fin.snoc a (e.symm y)) (Fin.snoc b y))

/-- Whenever `b = e ∘ a`, the isomorphism strategy `EFEloiseStrategy.ofEquiv e k a b` is winning
for Eloise. -/
theorem isWinning_ofEquiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      b = e ∘ a → (ofEquiv e k a b).IsWinning (L := L)
  | 0, _, a, b, h => h ▸ SameLiterals.of_equiv e a
  | k + 1, _, a, b, h => by
      refine ⟨h ▸ SameLiterals.of_equiv e a, fun x ↦ ?_, fun y ↦ ?_⟩
      · exact isWinning_ofEquiv e k
          (funext (Fin.lastCases (by simp) fun j ↦ by simp [h]))
      · exact isWinning_ofEquiv e k
          (funext (Fin.lastCases (by simp) fun j ↦ by simp [h]))

/-- Starting from empty tuples, any structure isomorphism `e : M ≃[L] N` yields a winning strategy
for Eloise in $\mathrm{EF}_k(M, N)$. -/
theorem isWinning_ofEquiv_elim0 {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (k : ℕ) :
    (ofEquiv e k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)).IsWinning (L := L) :=
  isWinning_ofEquiv e k (Subsingleton.elim _ _)

end EFEloiseStrategy

private theorem sameLiterals_emptyLang_iff {M : Type w} {N : Type w'}
    [Language.empty.Structure M] [Language.empty.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameLiterals Language.empty a b ↔ ∀ i j : Fin n, a i = a j ↔ b i = b j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun t₁ t₂ ↦ ?_, fun R _ ↦ isEmptyElim R⟩⟩
  · simpa using h.equal_iff (.var (.inr i)) (.var (.inr j))
  · obtain ⟨i, rfl⟩ := term_isRelational_eq_var t₁
    obtain ⟨j, rfl⟩ := term_isRelational_eq_var t₂
    simpa using h i j

private lemma exists_fresh_of_lt_enatCard {N : Type w'} {n : ℕ} (b : Fin n → N)
    (hN : ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card N) : ∃ y : N, ∀ i : Fin n, b i ≠ y := by
  classical
  by_contra! hall
  have : Finite N := Finite.of_surjective b hall
  have : Fintype N := Fintype.ofFinite N
  have hcard : Fintype.card N ≤ n := by simpa using Fintype.card_le_of_surjective b hall
  rw [ENat.card_eq_coe_fintype_card] at hN
  exact not_le_of_gt (Nat.lt_succ_of_le hcard) (Nat.cast_le.mp hN)

private lemma extend_partial_bijection {M : Type w} {N : Type w'} {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (hN : ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card N)
    (h : ∀ i j : Fin n, a i = a j ↔ b i = b j) (x : M) :
    ∃ y : N, ∀ i j : Fin (n + 1),
      (Fin.snoc a x : Fin (n + 1) → M) i = (Fin.snoc a x : Fin (n + 1) → M) j ↔
        (Fin.snoc b y : Fin (n + 1) → N) i = (Fin.snoc b y : Fin (n + 1) → N) j := by
  classical
  by_cases hx : ∃ i : Fin n, a i = x
  · obtain ⟨i₀, rfl⟩ := hx
    refine ⟨b i₀, fun i j ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j' => simpa [eq_comm] using h i₀ j'
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simpa using h i' i₀
      | cast j' => simpa using h i' j'
  · obtain ⟨y, hy⟩ := exists_fresh_of_lt_enatCard b hN
    refine ⟨y, fun i j ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h1 ↦ False.elim (hx ⟨j', h1.symm⟩), fun h2 ↦ False.elim (hy j' h2.symm)⟩
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h1 ↦ False.elim (hx ⟨i', h1⟩), fun h2 ↦ False.elim (hy i' h2)⟩
      | cast j' => simpa using h i' j'

private theorem exists_efEloiseStrategy_emptyLang_aux {M : Type w} {N : Type w'}
    [Language.empty.Structure M] [Language.empty.Structure N] :
    ∀ (k n : ℕ) {a : Fin n → M} {b : Fin n → N},
      ((n + k : ℕ) : ℕ∞) ≤ ENat.card M → ((n + k : ℕ) : ℕ∞) ≤ ENat.card N →
      (∀ i j : Fin n, a i = a j ↔ b i = b j) →
      ∃ τ : EFEloiseStrategy M N k a b, τ.IsWinning (L := Language.empty)
  | 0, _, a, b, _, _, h => ⟨.zero, (sameLiterals_emptyLang_iff a b).mpr h⟩
  | k + 1, n, a, b, hM, hN, h => by
      classical
      have hM' : (((n + 1) + k : ℕ) : ℕ∞) ≤ ENat.card M := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hM
      have hN' : (((n + 1) + k : ℕ) : ℕ∞) ≤ ENat.card N := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hN
      have hforth : ∀ x : M, ∃ y : N, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
          τ.IsWinning (L := Language.empty) := by
        intro x
        obtain ⟨y, hy⟩ := extend_partial_bijection
          (le_trans (Nat.cast_le.mpr (by omega)) hN) h x
        obtain ⟨τ, hτ⟩ := exists_efEloiseStrategy_emptyLang_aux k (n + 1) hM' hN' hy
        exact ⟨y, τ, hτ⟩
      have hback : ∀ y : N, ∃ x : M, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
          τ.IsWinning (L := Language.empty) := by
        intro y
        obtain ⟨x, hx⟩ := extend_partial_bijection
          (le_trans (Nat.cast_le.mpr (by omega)) hM) (fun i j ↦ (h i j).symm) y
        obtain ⟨τ, hτ⟩ := exists_efEloiseStrategy_emptyLang_aux k (n + 1) hM' hN'
          fun i j ↦ (hx i j).symm
        exact ⟨x, τ, hτ⟩
      choose f hf using hforth
      choose g hg using hback
      exact ⟨.succ f g (fun x ↦ (hf x).choose) (fun y ↦ (hg y).choose),
        (sameLiterals_emptyLang_iff a b).mpr h,
        fun x ↦ (hf x).choose_spec, fun y ↦ (hg y).choose_spec⟩

/-- **Pure-set example**: in the empty vocabulary `Language.empty`, if both structures `M` and `N`
have cardinality at least `m` (finite or infinite), Eloise has a winning strategy in
$\mathrm{EF}_m(M, N)$. -/
theorem exists_efEloiseStrategy_isWinning_emptyLang
    {M : Type w} {N : Type w'} [Language.empty.Structure M] [Language.empty.Structure N]
    {m : ℕ} (hM : (m : ℕ∞) ≤ ENat.card M) (hN : (m : ℕ∞) ≤ ENat.card N) :
    ∃ τ : EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
      τ.IsWinning (L := Language.empty) :=
  exists_efEloiseStrategy_emptyLang_aux m 0 (by simpa using hM) (by simpa using hN)
    fun i ↦ i.elim0

private theorem sameLiterals_order_iff {M : Type w} {N : Type w'}
    [LinearOrder M] [LinearOrder N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    @SameLiterals Language.order M N (Language.orderStructure M) (Language.orderStructure N)
      n a b ↔ ∀ i j : Fin n, a i ≤ a j ↔ b i ≤ b j := by
  let instM := Language.orderStructure M
  let instN := Language.orderStructure N
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun t₁ t₂ ↦ ?_, fun {l} R ts ↦ ?_⟩⟩
  · have hrel := h.rel_iff (L := Language.order) (l := 2) .le ![.var (.inr i), .var (.inr j)]
    simpa [instM, instN, Structure.RelMap, Language.orderStructure] using hrel
  · have : Language.order.IsRelational := fun n ↦ by infer_instance
    obtain ⟨i, rfl⟩ := term_isRelational_eq_var (L := Language.order) t₁
    obtain ⟨j, rfl⟩ := term_isRelational_eq_var (L := Language.order) t₂
    simpa only [Term.realize_var, Sum.elim_inr, le_antisymm_iff] using
      and_congr (h i j) (h j i)
  · cases R with
    | le =>
      have : Language.order.IsRelational := fun n ↦ by infer_instance
      obtain ⟨i, hi⟩ := term_isRelational_eq_var (L := Language.order) (ts 0)
      obtain ⟨j, hj⟩ := term_isRelational_eq_var (L := Language.order) (ts 1)
      simpa [instM, instN, Structure.RelMap, Language.orderStructure, hi, hj] using h i j

private noncomputable def finOrderVal (M : Type w) [LinearOrder M] [Fintype M] (x : M) : ℕ :=
  ((Fintype.orderIsoFinOfCardEq M rfl).symm x : ℕ) + 1

private theorem finOrderVal_pos {M : Type w} [LinearOrder M] [Fintype M] (x : M) :
    0 < finOrderVal M x :=
  Nat.succ_pos _

private theorem finOrderVal_lt {M : Type w} [LinearOrder M] [Fintype M] (x : M) :
    finOrderVal M x < Fintype.card M + 1 :=
  Nat.succ_lt_succ ((Fintype.orderIsoFinOfCardEq M rfl).symm x).isLt

private theorem finOrderVal_le_iff {M : Type w} [LinearOrder M] [Fintype M] (x y : M) :
    finOrderVal M x ≤ finOrderVal M y ↔ x ≤ y := by
  simp only [finOrderVal, Nat.add_le_add_iff_right]
  exact (Fintype.orderIsoFinOfCardEq M rfl).symm.le_iff_le

private theorem exists_finOrderVal_eq {M : Type w} [LinearOrder M] [Fintype M]
    {z : ℕ} (hz₀ : 0 < z) (hz₁ : z < Fintype.card M + 1) :
    ∃ x : M, finOrderVal M x = z := by
  refine ⟨Fintype.orderIsoFinOfCardEq M rfl ⟨z - 1, by omega⟩, ?_⟩
  simp only [finOrderVal]
  rw [OrderIso.symm_apply_apply]
  dsimp
  omega

private noncomputable def orderExtVal (M : Type w) [LinearOrder M] [Fintype M]
    {n : ℕ} (a : Fin n → M) : Option (Option (Fin n)) → ℕ
  | none => 0
  | some none => Fintype.card M + 1
  | some (some i) => finOrderVal M (a i)

private theorem orderExtVal_le_card_succ {M : Type w} [LinearOrder M] [Fintype M]
    {n : ℕ} (a : Fin n → M) (w : Option (Option (Fin n))) :
    orderExtVal M a w ≤ Fintype.card M + 1 := by
  rcases w with _ | ⟨_ | i⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · exact le_of_lt (finOrderVal_lt (a i))

private def OrderMatch (M : Type w) (N : Type w') [LinearOrder M] [LinearOrder N]
    [Fintype M] [Fintype N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ u v : Option (Option (Fin n)),
    (orderExtVal M a u ≤ orderExtVal M a v ↔ orderExtVal N b u ≤ orderExtVal N b v) ∧
    min (orderExtVal M a v - orderExtVal M a u) (2 ^ k) =
      min (orderExtVal N b v - orderExtVal N b u) (2 ^ k)

private theorem OrderMatch.symm {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    [Fintype M] [Fintype N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : OrderMatch M N k a b) : OrderMatch N M k b a := fun u v ↦
  ⟨(h u v).1.symm, (h u v).2.symm⟩

private theorem OrderMatch.le_iff {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    [Fintype M] [Fintype N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : OrderMatch M N k a b) (i j : Fin n) : a i ≤ a j ↔ b i ≤ b j := by
  rw [← finOrderVal_le_iff (a i) (a j), ← finOrderVal_le_iff (b i) (b j)]
  exact (h (some (some i)) (some (some j))).1

private theorem nat_gap_pick {x₁ y₁ x₂ y₂ z₁ k : ℕ}
    (hx₁ : x₁ < z₁) (hz₁ : z₁ < y₁)
    (hm : min (y₁ - x₁) (2 ^ (k + 1)) = min (y₂ - x₂) (2 ^ (k + 1))) :
    ∃ z₂ : ℕ, x₂ < z₂ ∧ z₂ < y₂ ∧
      min (z₁ - x₁) (2 ^ k) = min (z₂ - x₂) (2 ^ k) ∧
      min (y₁ - z₁) (2 ^ k) = min (y₂ - z₂) (2 ^ k) := by
  let p := 2 ^ k
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have hm' : min (y₁ - x₁) (2 * p) = min (y₂ - x₂) (2 * p) := by
    simpa [p, pow_succ', Nat.mul_comm] using hm
  change ∃ z₂ : ℕ, x₂ < z₂ ∧ z₂ < y₂ ∧
    min (z₁ - x₁) p = min (z₂ - x₂) p ∧ min (y₁ - z₁) p = min (y₂ - z₂) p
  by_cases hsmall : y₁ - x₁ < 2 * p
  · exact ⟨x₂ + (z₁ - x₁), by omega, by omega, by omega, by omega⟩
  · by_cases hL : z₁ - x₁ < p
    · exact ⟨x₂ + (z₁ - x₁), by omega, by omega, by omega, by omega⟩
    · by_cases hR : y₁ - z₁ < p
      · exact ⟨y₂ - (y₁ - z₁), by omega, by omega, by omega, by omega⟩
      · exact ⟨x₂ + p, by omega, by omega, by omega, by omega⟩

private theorem orderMatch_min_down {a b k : ℕ}
    (h : min a (2 ^ (k + 1)) = min b (2 ^ (k + 1))) :
    min a (2 ^ k) = min b (2 ^ k) := by
  let p := 2 ^ k
  have hp : min a (2 * p) = min b (2 * p) := by
    simpa [p, pow_succ', Nat.mul_comm] using h
  change min a p = min b p
  omega

private theorem orderMatch_extend {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]
    [Fintype M] [Fintype N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : OrderMatch M N (k + 1) a b) (x : M) :
    ∃ y : N, OrderMatch M N k (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  by_cases hx : ∃ i : Fin n, a i = x
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨b i, fun u v ↦ ?_⟩
    let proj : Option (Option (Fin (n + 1))) → Option (Option (Fin n))
      | none => none
      | some none => some none
      | some (some j) => Fin.lastCases (some (some i)) (fun j' ↦ some (some j')) j
    have huM : ∀ w, orderExtVal M (Fin.snoc a (a i)) w = orderExtVal M a (proj w) := by
      intro w
      rcases w with _ | ⟨_ | j⟩
      · rfl
      · rfl
      · induction j using Fin.lastCases <;> simp [orderExtVal, proj]
    have huN : ∀ w, orderExtVal N (Fin.snoc b (b i)) w = orderExtVal N b (proj w) := by
      intro w
      rcases w with _ | ⟨_ | j⟩
      · rfl
      · rfl
      · induction j using Fin.lastCases <;> simp [orderExtVal, proj]
    rw [huM u, huM v, huN u, huN v]
    exact ⟨(h (proj u) (proj v)).1, orderMatch_min_down (h (proj u) (proj v)).2⟩
  · push Not at hx
    let z := finOrderVal M x
    have hz_pos : 0 < z := finOrderVal_pos x
    have hz_lt : z < Fintype.card M + 1 := finOrderVal_lt x
    have hne : ∀ w : Option (Option (Fin n)), orderExtVal M a w ≠ z := by
      intro w hw
      rcases w with _ | ⟨_ | i⟩
      · exact absurd hw (by simp [orderExtVal]; omega)
      · exact absurd hw (by simp [orderExtVal]; omega)
      · simp only [orderExtVal, z] at hw
        exact hx i (le_antisymm
          ((finOrderVal_le_iff (a i) x).mp (le_of_eq hw))
          ((finOrderVal_le_iff x (a i)).mp (le_of_eq hw.symm)))
    let Lset : Finset (Option (Option (Fin n))) :=
      Finset.univ.filter (fun w ↦ orderExtVal M a w < z)
    let Rset : Finset (Option (Option (Fin n))) :=
      Finset.univ.filter (fun w ↦ z < orderExtVal M a w)
    have hLne : Lset.Nonempty := ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_pos⟩⟩
    have hRne : Rset.Nonempty := ⟨some none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lt⟩⟩
    obtain ⟨u₀, hu₀mem, hu₀max⟩ := Finset.exists_max_image Lset (orderExtVal M a) hLne
    obtain ⟨v₀, hv₀mem, hv₀min⟩ := Finset.exists_min_image Rset (orderExtVal M a) hRne
    have hu₀lt : orderExtVal M a u₀ < z := (Finset.mem_filter.mp hu₀mem).2
    have hv₀gt : z < orderExtVal M a v₀ := (Finset.mem_filter.mp hv₀mem).2
    obtain ⟨z', hz'L, hz'R, hgapL, hgapR⟩ :=
      nat_gap_pick hu₀lt hv₀gt (h u₀ v₀).2
    have hz'_lt : z' < Fintype.card N + 1 :=
      lt_of_lt_of_le hz'R (orderExtVal_le_card_succ b v₀)
    obtain ⟨y, hy⟩ := exists_finOrderVal_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) hz'L) hz'_lt
    have hw_side : ∀ w : Option (Option (Fin n)),
        (orderExtVal M a w < z ∧ orderExtVal N b w < z' ∧
          min (z - orderExtVal M a w) (2 ^ k) = min (z' - orderExtVal N b w) (2 ^ k)) ∨
        (z < orderExtVal M a w ∧ z' < orderExtVal N b w ∧
          min (orderExtVal M a w - z) (2 ^ k) = min (orderExtVal N b w - z') (2 ^ k)) := by
      intro w
      rcases lt_or_gt_of_ne (hne w) with hwlt | hwgt
      · have hwleM : orderExtVal M a w ≤ orderExtVal M a u₀ :=
          hu₀max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwlt⟩)
        have hwleN : orderExtVal N b w ≤ orderExtVal N b u₀ := (h w u₀).1.mp hwleM
        have hwu : min (orderExtVal M a u₀ - orderExtVal M a w) (2 ^ k) =
            min (orderExtVal N b u₀ - orderExtVal N b w) (2 ^ k) :=
          orderMatch_min_down (h w u₀).2
        refine Or.inl ⟨hwlt, lt_of_le_of_lt hwleN hz'L, ?_⟩
        rw [show z - orderExtVal M a w =
            (z - orderExtVal M a u₀) + (orderExtVal M a u₀ - orderExtVal M a w) by omega,
          show z' - orderExtVal N b w =
            (z' - orderExtVal N b u₀) + (orderExtVal N b u₀ - orderExtVal N b w) by omega]
        omega
      · have hvleM : orderExtVal M a v₀ ≤ orderExtVal M a w :=
          hv₀min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwgt⟩)
        have hvleN : orderExtVal N b v₀ ≤ orderExtVal N b w := (h v₀ w).1.mp hvleM
        have hvw : min (orderExtVal M a w - orderExtVal M a v₀) (2 ^ k) =
            min (orderExtVal N b w - orderExtVal N b v₀) (2 ^ k) :=
          orderMatch_min_down (h v₀ w).2
        refine Or.inr ⟨hwgt, lt_of_lt_of_le hz'R hvleN, ?_⟩
        rw [show orderExtVal M a w - z =
            (orderExtVal M a w - orderExtVal M a v₀) + (orderExtVal M a v₀ - z) by omega,
          show orderExtVal N b w - z' =
            (orderExtVal N b w - orderExtVal N b v₀) + (orderExtVal N b v₀ - z') by omega]
        omega
    refine ⟨y, fun u v ↦ ?_⟩
    have hvalM : ∀ q : Option (Option (Fin (n + 1))),
        (q = some (some (Fin.last n)) ∧ orderExtVal M (Fin.snoc a x) q = z) ∨
        (∃ w : Option (Option (Fin n)), orderExtVal M (Fin.snoc a x) q = orderExtVal M a w ∧
          orderExtVal N (Fin.snoc b y) q = orderExtVal N b w) := by
      intro q
      rcases q with _ | ⟨_ | j⟩
      · exact Or.inr ⟨none, rfl, rfl⟩
      · exact Or.inr ⟨some none, rfl, rfl⟩
      · induction j using Fin.lastCases with
        | last => exact Or.inl ⟨rfl, by simp [orderExtVal, z]⟩
        | cast j' => exact Or.inr ⟨some (some j'), by simp [orderExtVal], by simp [orderExtVal]⟩
    have hvalN_z : orderExtVal N (Fin.snoc b y) (some (some (Fin.last n))) = z' := by
      simp [orderExtVal, hy]
    rcases hvalM u with ⟨rfl, huM⟩ | ⟨wu, huM, huN⟩ <;>
      rcases hvalM v with ⟨rfl, hvM⟩ | ⟨wv, hvM, hvN⟩
    · rw [huM, hvalN_z]; exact ⟨by simp, by simp⟩
    · rw [huM, hvalN_z, hvM, hvN]
      rcases hw_side wv with ⟨hM, hN, hmin⟩ | ⟨hM, hN, hmin⟩
      · exact ⟨by omega, by rw [show orderExtVal M a wv - z = 0 by omega,
          show orderExtVal N b wv - z' = 0 by omega]⟩
      · exact ⟨by omega, hmin⟩
    · rw [huM, huN, hvM, hvalN_z]
      rcases hw_side wu with ⟨hM, hN, hmin⟩ | ⟨hM, hN, hmin⟩
      · exact ⟨by omega, hmin⟩
      · exact ⟨by omega, by rw [show z - orderExtVal M a wu = 0 by omega,
          show z' - orderExtVal N b wu = 0 by omega]⟩
    · rw [huM, huN, hvM, hvN]
      exact ⟨(h wu wv).1, orderMatch_min_down (h wu wv).2⟩

private theorem exists_efEloiseStrategy_linearOrder_aux {M : Type w} {N : Type w'}
    [LinearOrder M] [LinearOrder N] [Fintype M] [Fintype N] :
    ∀ (k n : ℕ) {a : Fin n → M} {b : Fin n → N},
      OrderMatch M N k a b →
      let _ := Language.orderStructure M
      let _ := Language.orderStructure N
      ∃ τ : EFEloiseStrategy M N k a b, τ.IsWinning (L := Language.order)
  | 0, _, a, b, h => by
      let _ := Language.orderStructure M
      let _ := Language.orderStructure N
      exact ⟨.zero, (sameLiterals_order_iff a b).mpr fun i j ↦ h.le_iff i j⟩
  | k + 1, n, a, b, h => by
      classical
      let _ := Language.orderStructure M
      let _ := Language.orderStructure N
      have hforth : ∀ x : M, ∃ y : N, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
          τ.IsWinning (L := Language.order) := by
        intro x
        obtain ⟨y, hy⟩ := orderMatch_extend h x
        obtain ⟨τ, hτ⟩ := exists_efEloiseStrategy_linearOrder_aux k (n + 1) hy
        exact ⟨y, τ, hτ⟩
      have hback : ∀ y : N, ∃ x : M, ∃ τ : EFEloiseStrategy M N k (Fin.snoc a x) (Fin.snoc b y),
          τ.IsWinning (L := Language.order) := by
        intro y
        obtain ⟨x, hx⟩ := orderMatch_extend h.symm y
        obtain ⟨τ, hτ⟩ := exists_efEloiseStrategy_linearOrder_aux k (n + 1) hx.symm
        exact ⟨x, τ, hτ⟩
      choose f hf using hforth
      choose g hg using hback
      exact ⟨.succ f g (fun x ↦ (hf x).choose) (fun y ↦ (hg y).choose),
        (sameLiterals_order_iff a b).mpr fun i j ↦ h.le_iff i j,
        fun x ↦ (hf x).choose_spec, fun y ↦ (hg y).choose_spec⟩

/-- **Finite linear-order example**: if `M` and `N` are two finite linear orders of cardinality
at least `2 ^ m` (in fact `2 ^ m - 1`), Eloise has a winning strategy in
$\mathrm{EF}_m(M, N)$ over `Language.order`. -/
theorem exists_efEloiseStrategy_isWinning_linearOrder
    {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N] [Fintype M] [Fintype N]
    {m : ℕ} (hM : 2 ^ m ≤ Fintype.card M) (hN : 2 ^ m ≤ Fintype.card N) :
    let _ := Language.orderStructure M
    let _ := Language.orderStructure N
    ∃ τ : EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
      τ.IsWinning (L := Language.order) := by
  refine exists_efEloiseStrategy_linearOrder_aux m 0 fun u v ↦ ?_
  rcases u with _ | ⟨_ | i⟩
  · rcases v with _ | ⟨_ | j⟩
    · simp [orderExtVal]
    · simp only [orderExtVal, tsub_zero]
      exact ⟨⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩,
        by rw [min_eq_right (by omega), min_eq_right (by omega)]⟩
    · exact j.elim0
  · rcases v with _ | ⟨_ | j⟩
    · refine ⟨by simp [orderExtVal], by simp [orderExtVal]⟩
    · simp [orderExtVal]
    · exact j.elim0
  · exact i.elim0

/-! ### Strategy translation between the EF game and the Evaluation Game -/

/-- A successor quantifier rank cannot be `≤ 0`. -/
theorem not_succ_qrank_le_zero {L : Language.{u, v}} {κ : Type uκ} {n : ℕ}
    (θ : InfNNF L κ Empty (n + 1)) (hqr : Order.succ θ.qrank ≤ ((0 : ℕ) : Ordinal.{uκ})) :
    False := by
  simp only [Nat.cast_zero] at hqr
  have h0 : (0 : Ordinal.{uκ}) ≤ θ.qrank := bot_le
  exact not_le_of_gt (lt_of_le_of_lt h0 (Order.lt_succ θ.qrank)) hqr

/-- Constructive translation `Θ(σ, τ)` mapping any Eloise strategy `τ` in $\mathrm{EF}_m(M, N)$
and any Eloise strategy `σ` in the Evaluation Game $G(M, \psi, a)$ (for an
$L_{\infty\omega}$-formula `ψ` of quantifier rank at most `m`) to an Eloise strategy in
$G(N, \psi, b)$. -/
@[expose] def efEvalTheta {L : Language.{u, v}} {κ : Type uκ} {M : Type w} {N : Type w'} :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N},
      EFEloiseStrategy M N m a b → {ψ : InfNNF L κ Empty n} →
      ψ.qrank ≤ (m : Ordinal.{uκ}) → EvalEloiseStrategy M ψ a → EvalEloiseStrategy N ψ b
  | _, _, _, _, _, .falsum, _, .falsum => .falsum
  | _, _, _, _, _, .verum, _, .verum => .verum
  | _, _, _, _, _, .equal _ _, _, .equal => .equal
  | _, _, _, _, _, .notEqual _ _, _, .notEqual => .notEqual
  | _, _, _, _, _, .rel _ _, _, .rel => .rel
  | _, _, _, _, _, .notRel _ _, _, .notRel => .notRel
  | _, _, _, _, τ, .inf _ _, hqr, .inf σ₀ σ₁ =>
      .inf (efEvalTheta τ (max_le_iff.mp hqr).1 σ₀) (efEvalTheta τ (max_le_iff.mp hqr).2 σ₁)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, hqr, .sup false cont =>
      .sup false (efEvalTheta τ (le_trans (le_max_left ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .sup ψ₀ ψ₁, hqr, .sup true cont =>
      .sup true (efEvalTheta τ (le_trans (le_max_right ψ₀.qrank ψ₁.qrank) hqr) cont)
  | _, _, _, _, τ, .iInf ψs, hqr, .iInf σs =>
      .iInf fun i ↦ efEvalTheta τ (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) i) hqr) (σs i)
  | _, _, _, _, τ, .iSup ψs, hqr, .iSup c σc =>
      .iSup c (efEvalTheta τ (le_trans (Ordinal.le_iSup (fun j ↦ (ψs j).qrank) c) hqr) σc)
  | 0, _, _, _, _, .all θ, hqr, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _ back _ back_cont, .all θ, hqr, .all σ_all =>
      .all fun y : N ↦ efEvalTheta (back_cont y)
        (Order.succ_le_succ_iff.mp (by simpa using hqr)) (σ_all (back y))
  | 0, _, _, _, _, .ex θ, hqr, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ forth _ forth_cont _, .ex θ, hqr, .ex x σ_ex =>
      .ex (forth x) (efEvalTheta (forth_cont x)
        (Order.succ_le_succ_iff.mp (by simpa using hqr)) σ_ex)

/-- `efEvalTheta` preserves winning strategies: if `τ` is winning for Eloise in
$\mathrm{EF}_m(M, N)$ and `σ` is winning for Eloise in $G(M, \psi, a)$, then
`efEvalTheta τ hqr σ` is winning for Eloise in $G(N, \psi, b)$. -/
theorem isWinning_efEvalTheta {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
      {τ : EFEloiseStrategy M N m a b} {ψ : InfNNF L κ Empty n}
      {hqr : ψ.qrank ≤ (m : Ordinal.{uκ})} {σ : EvalEloiseStrategy M ψ a},
      τ.IsWinning (L := L) → σ.IsWinning → (efEvalTheta τ hqr σ).IsWinning
  | _, _, _, _, _, .falsum, _, .falsum, _, hσ => False.elim hσ
  | _, _, _, _, _, .verum, _, .verum, _, _ => trivial
  | _, _, _, _, _, .equal t₁ t₂, _, .equal, hτ, hσ => (hτ.sameLiterals.equal_iff t₁ t₂).mp hσ
  | _, _, _, _, _, .notEqual t₁ t₂, _, .notEqual, hτ, hσ =>
      (hτ.sameLiterals.notEqual_iff t₁ t₂).mp hσ
  | _, _, _, _, _, .rel R ts, _, .rel, hτ, hσ => (hτ.sameLiterals.rel_iff R ts).mp hσ
  | _, _, _, _, _, .notRel R ts, _, .notRel, hτ, hσ => (hτ.sameLiterals.notRel_iff R ts).mp hσ
  | _, _, _, _, _τ, .inf _ _, _hqr, .inf _σ₀ _σ₁, hτ, hσ =>
      ⟨isWinning_efEvalTheta hτ hσ.1, isWinning_efEvalTheta hτ hσ.2⟩
  | _, _, _, _, _τ, .sup _ _, _hqr, .sup false cont, hτ, hσ =>
      isWinning_efEvalTheta (σ := cont) hτ hσ
  | _, _, _, _, _τ, .sup _ _, _hqr, .sup true cont, hτ, hσ =>
      isWinning_efEvalTheta (σ := cont) hτ hσ
  | _, _, _, _, _τ, .iInf _, _hqr, .iInf _σs, hτ, hσ =>
      fun i ↦ isWinning_efEvalTheta hτ (hσ i)
  | _, _, _, _, _τ, .iSup _, _hqr, .iSup _ σc, hτ, hσ =>
      isWinning_efEvalTheta (σ := σc) hτ hσ
  | 0, _, _, _, _, .all θ, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _ back _ bc, .all _θ, _hqr, .all _σ_all, hτ, hσ =>
      fun y : N ↦ isWinning_efEvalTheta (τ := bc y) (hτ.2.2 y) (hσ (back y))
  | 0, _, _, _, _, .ex θ, hqr, _, _, _ => False.elim (not_succ_qrank_le_zero θ hqr)
  | _ + 1, _, _, _, .succ _forth _ fc _, .ex _θ, _hqr, .ex x σ_ex, hτ, hσ =>
      isWinning_efEvalTheta (τ := fc x) (σ := σ_ex) (hτ.2.1 x) hσ

/-- **Strategy translation from $\mathrm{EF}_m(M, N)$ and $G(M, \phi)$ to $G(N, \phi)$**:
for any $L$-structures `M`, `N` and `m : ℕ`, there exists a map `Θ` taking any
$L_{\infty\omega}$-sentence `φ : InfNNFSentence L κ` of quantifier rank at most `m`, any Eloise
strategy `σ` in $G(M, \phi)$, and any Eloise strategy `τ` in $\mathrm{EF}_m(M, N)$ to an Eloise
strategy `Θ φ hqr σ τ` in $G(N, \phi)$, preserving winning strategies. -/
theorem ef_and_eval_to_eval_translation {L : Language.{u, v}} {κ : Type uκ}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (m : ℕ) :
    ∃ Θ : ∀ (φ : InfNNFSentence L κ), φ.qrank ≤ (m : Ordinal.{uκ}) →
        EvalEloiseStrategy M φ Fin.elim0 →
        EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalEloiseStrategy N φ Fin.elim0,
      ∀ (φ : InfNNFSentence L κ) (hqr : φ.qrank ≤ (m : Ordinal.{uκ}))
        (σ : EvalEloiseStrategy M φ Fin.elim0)
        (τ : EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)),
        σ.IsWinning → τ.IsWinning (L := L) → (Θ φ hqr σ τ).IsWinning :=
  ⟨fun _ hqr σ τ ↦ efEvalTheta τ hqr σ,
   fun _ _ _ _ hσ hτ ↦ isWinning_efEvalTheta hτ hσ⟩

/-- **Back-and-forth preservation of $L_{\infty\omega}$-sentences**: if Eloise has a winning
strategy in $\mathrm{EF}_m(M, N)$, then `M` and `N` satisfy the same $L_{\infty\omega}$-sentences
of quantifier rank at most `m`. -/
theorem infNNFSentence_realize_iff_of_efEloiseStrategy {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m : ℕ}
    {τ : EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)}
    (hτ : τ.IsWinning (L := L)) (φ : InfNNFSentence L κ)
    (hqr : φ.qrank ≤ (m : Ordinal.{uκ})) :
    φ.Realize M ↔ φ.Realize N := by
  refine ⟨fun hM ↦ ?_, fun hN ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := evalEloiseStrategy_isWinning_of_realize hM
    exact EvalEloiseStrategy.isWinning_realize (isWinning_efEvalTheta (hqr := hqr) hτ hσ)
  · obtain ⟨σ, hσ⟩ := evalEloiseStrategy_isWinning_of_realize hN
    exact EvalEloiseStrategy.isWinning_realize
      (isWinning_efEvalTheta (hqr := hqr) (τ.isWinning_symm hτ) hσ)

end Papers.arxiv_2212_01658
