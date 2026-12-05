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

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import Papers.arxiv_2212_01658.EhrenfeuchtFraisseGame

/-!
# Distinguishing Formulas and Abelard Strategy Translations (Theorem 5)

This module formalizes Theorem 5 from Section 4 of Jouko Väänänen's *The Strategic
Balance of Games in Logic* (`arXiv:2212.01658`):

1. **Hintikka-style Separating Formulas $\psi^{m, n}_{M, s}$**: literal templates (`LitTemplate`),
   the fixed branching index type `DistKappa L M`, the infinitary NNF distinguishing formula
   `distFormula L M m n s` and sentence `distSentence L M m`, quantifier-rank bounds
   (`qrank_distFormula_le`, `qrank_distFormula_eq`), and exact semantic characterization in terms
   of `SameLiterals` and Ehrenfeucht–Fraïssé strategies (`realize_distFormula_iff_not_efAbelard`,
   `realize_distFormula_iff_efEloise`).
2. **Strategy Translations $\Xi_E$ and $\Xi_A$**:
   - `distinguishingEloiseStrategy` ($\Xi_E$): maps any strategy of Abelard in $\mathrm{EF}_m(M, N)$
     to a winning strategy for Eloise in $G(M, \psi^{m, 0}_{M, \emptyset})$
     (`isWinning_distinguishingEloiseStrategy`).
   - `distinguishingAbelardStrategy` ($\Xi_A$): maps any winning strategy $\tau$ of Abelard in
     $\mathrm{EF}_m(M, N)$ to a winning strategy for Abelard in $G(N, \psi^{m, 0}_{M, \emptyset})$
     (`isWinning_distinguishingAbelardStrategy`).
3. **Finite-Relational First-Order Equivalence & Canonical Bridges**: when `L` is finite and
   relational, `distSentence L M m` is logically equivalent across all `L`-structures `N` to a
   finitary first-order NNF sentence (and Mathlib `L.Sentence`) of quantifier rank at most `m` via
   `FirstOrder.Language.hintikkaFormula`, together with bridges to `TauCeti.EFStrategy` and
   `FirstOrder.Language.BoundedRankEquiv`.
-/

public section

universe u v uκ w w' w''

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### Literal templates and distinguishing formula $\psi^{m,n}_{M,s}$ -/

/-- Closed-variable literal templates in `n` bound variables for a language `L`: term equalities,
negated equalities, relation applications, and negated relation applications over
`Empty ⊕ Fin n`. -/
inductive LitTemplate (L : Language.{u, v}) : ℕ → Type (max u v) where
  /-- Positive equality literal `t₁ = t₂`. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) : LitTemplate L n
  /-- Negative equality literal `t₁ ≠ t₂`. -/
  | notEqual {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) : LitTemplate L n
  /-- Positive relational literal `R(ts)`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) : LitTemplate L n
  /-- Negative relational literal `¬R(ts)`. -/
  | notRel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) : LitTemplate L n

namespace LitTemplate

variable {L : Language.{u, v}}

/-- Truth predicate for a literal template `lit : LitTemplate L n` at tuple `s : Fin n → M`. -/
def Holds {M : Type w} [L.Structure M] {n : ℕ} (s : Fin n → M) : LitTemplate L n → Prop
  | .equal t₁ t₂ => t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s)
  | .notEqual t₁ t₂ => t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s)
  | .rel R ts => RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)
  | .notRel R ts => ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s)

@[simp, grind =] theorem holds_equal {M : Type w} [L.Structure M] {n : ℕ} (s : Fin n → M)
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.equal t₁ t₂).Holds s ↔
      t₁.realize (Sum.elim Empty.elim s) = t₂.realize (Sum.elim Empty.elim s) := by
  dsimp only [Holds]
  rfl

@[simp, grind =] theorem holds_notEqual {M : Type w} [L.Structure M] {n : ℕ} (s : Fin n → M)
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.notEqual t₁ t₂).Holds s ↔
      t₁.realize (Sum.elim Empty.elim s) ≠ t₂.realize (Sum.elim Empty.elim s) := by
  dsimp only [Holds]
  rfl

@[simp, grind =] theorem holds_rel {M : Type w} [L.Structure M] {n l : ℕ} (s : Fin n → M)
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.rel R ts).Holds s ↔
      RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) := by
  dsimp only [Holds]
  rfl

@[simp, grind =] theorem holds_notRel {M : Type w} [L.Structure M] {n l : ℕ} (s : Fin n → M)
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.notRel R ts).Holds s ↔
      ¬RelMap R fun i ↦ (ts i).realize (Sum.elim Empty.elim s) := by
  dsimp only [Holds]
  rfl

/-- Convert a literal template into an infinitary NNF formula over any branching type `κ`. -/
def toInfNNF {κ : Type uκ} : ∀ {n : ℕ}, LitTemplate L n → InfNNF L κ Empty n
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .notEqual t₁ t₂ => .notEqual t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .notRel R ts => .notRel R ts

@[simp, grind =] theorem toInfNNF_equal {κ : Type uκ} {n : ℕ}
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.equal t₁ t₂).toInfNNF (κ := κ) = .equal t₁ t₂ := by
  dsimp only [toInfNNF]

@[simp, grind =] theorem toInfNNF_notEqual {κ : Type uκ} {n : ℕ}
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.notEqual t₁ t₂).toInfNNF (κ := κ) = .notEqual t₁ t₂ := by
  dsimp only [toInfNNF]

@[simp, grind =] theorem toInfNNF_rel {κ : Type uκ} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.rel R ts).toInfNNF (κ := κ) = .rel R ts := by
  dsimp only [toInfNNF]

@[simp, grind =] theorem toInfNNF_notRel {κ : Type uκ} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    (LitTemplate.notRel R ts).toInfNNF (κ := κ) = .notRel R ts := by
  dsimp only [toInfNNF]

@[simp, grind =] theorem realize_toInfNNF {κ : Type uκ} {M : Type w} [L.Structure M] {n : ℕ}
    (lit : LitTemplate L n) (s : Fin n → M) :
    (lit.toInfNNF (κ := κ)).Realize Empty.elim s ↔ lit.Holds s := by
  cases lit <;> dsimp only [toInfNNF, Holds] <;> rfl

@[simp, grind =] theorem qrank_toInfNNF {κ : Type uκ} {n : ℕ} (lit : LitTemplate L n) :
    (lit.toInfNNF (κ := κ)).qrank = 0 := by
  cases lit <;> dsimp only [toInfNNF] <;> rfl

theorem holds_iff_of_sameLiterals {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : SameLiterals L a b) (lit : LitTemplate L n) :
    lit.Holds a ↔ lit.Holds b := by
  cases lit with
  | equal t₁ t₂ => exact h.equal_iff t₁ t₂
  | notEqual t₁ t₂ => exact h.notEqual_iff t₁ t₂
  | rel R ts => exact h.rel_iff R ts
  | notRel R ts => exact h.notRel_iff R ts

/-- Canonical Evaluation Game strategy for Eloise at a literal template. -/
def evalEloiseStrategy {κ : Type uκ} {M : Type w} {n : ℕ} {s : Fin n → M} :
    ∀ lit : LitTemplate L n, EvalEloiseStrategy M (lit.toInfNNF (κ := κ)) s
  | .equal _ _ => .equal
  | .notEqual _ _ => .notEqual
  | .rel _ _ => .rel
  | .notRel _ _ => .notRel

theorem isWinning_evalEloiseStrategy {κ : Type uκ} {M : Type w} [L.Structure M] {n : ℕ}
    {s : Fin n → M} : ∀ {lit : LitTemplate L n}, lit.Holds s →
      (lit.evalEloiseStrategy (κ := κ) (s := s)).IsWinning
  | .equal _ _, h => by dsimp only [evalEloiseStrategy]; exact h
  | .notEqual _ _, h => by dsimp only [evalEloiseStrategy]; exact h
  | .rel _ _, h => by dsimp only [evalEloiseStrategy]; exact h
  | .notRel _ _, h => by dsimp only [evalEloiseStrategy]; exact h

/-- Canonical Evaluation Game strategy for Abelard at a literal template. -/
def evalAbelardStrategy {κ : Type uκ} {N : Type w'} {n : ℕ} {s' : Fin n → N} :
    ∀ lit : LitTemplate L n, EvalAbelardStrategy N (lit.toInfNNF (κ := κ)) s'
  | .equal _ _ => .equal
  | .notEqual _ _ => .notEqual
  | .rel _ _ => .rel
  | .notRel _ _ => .notRel

end LitTemplate

/-- Branching index type for the distinguishing formulas `ψ^{m,n}_{M,s}`: covers both elements of
`M` (for `⋁_{a ∈ M}` and `⋀_{a ∈ M}`) and all arity-indexed literal templates of `L`. -/
abbrev DistKappa (L : Language.{u, v}) (M : Type w) : Type (max u v w) :=
  M ⊕ Σ n : ℕ, LitTemplate L n

/-- Embed an element of `M` into the branching index type `DistKappa L M`. -/
abbrev distInl {L : Language.{u, v}} {M : Type w} (a : M) : DistKappa L M := .inl a

/-- Canonical dummy index in `DistKappa L M` (populated even when `M` is empty, and whose base
branch is always `.verum`). -/
def defaultDistKappa (L : Language.{u, v}) (M : Type w) : DistKappa L M :=
  .inr ⟨1, .notEqual (.var (.inr 0)) (.var (.inr 0))⟩

theorem defaultDistKappa_def (L : Language.{u, v}) (M : Type w) :
    defaultDistKappa L M = .inr ⟨1, .notEqual (.var (.inr 0)) (.var (.inr 0))⟩ := by
  dsimp only [defaultDistKappa]

theorem nonempty_distKappa (L : Language.{u, v}) (M : Type w) : Nonempty (DistKappa L M) :=
  ⟨defaultDistKappa L M⟩

/-- Cast an Eloise Evaluation Game strategy along an equality of formulas. -/
def EvalEloiseStrategy.castFormula {L : Language.{u, v}} {κ : Type uκ} {M : Type w} {n : ℕ}
    {φ ψ : InfNNF L κ Empty n} {s : Fin n → M} (h : φ = ψ)
    (τ : EvalEloiseStrategy M φ s) : EvalEloiseStrategy M ψ s :=
  h ▸ τ

theorem EvalEloiseStrategy.isWinning_castFormula {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} [L.Structure M] {n : ℕ} {φ ψ : InfNNF L κ Empty n} {s : Fin n → M}
    (h : φ = ψ) {τ : EvalEloiseStrategy M φ s} (hτ : τ.IsWinning) :
    (τ.castFormula h).IsWinning := by
  cases h
  exact hτ

/-- Cast an Abelard Evaluation Game strategy along an equality of formulas. -/
def EvalAbelardStrategy.castFormula {L : Language.{u, v}} {κ : Type uκ} {M : Type w} {n : ℕ}
    {φ ψ : InfNNF L κ Empty n} {s : Fin n → M} (h : φ = ψ)
    (σ : EvalAbelardStrategy M φ s) : EvalAbelardStrategy M ψ s :=
  h ▸ σ

theorem EvalAbelardStrategy.isWinning_castFormula {L : Language.{u, v}} {κ : Type uκ}
    {M : Type w} [L.Structure M] {n : ℕ} {φ ψ : InfNNF L κ Empty n} {s : Fin n → M}
    (h : φ = ψ) {σ : EvalAbelardStrategy M φ s} (hσ : σ.IsWinning) :
    (σ.castFormula h).IsWinning := by
  cases h
  exact hσ

/-- Base literal conjunction branch in $\psi^{0,n}_{M,s}$: emits each literal satisfied by `s` in
`M` and `.verum` for all remaining indices in `DistKappa L M`. -/
noncomputable def distBaseBranch (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) : InfNNF L (DistKappa L M) Empty n := by
  classical
  exact match i with
  | .inl _ => .verum
  | .inr ⟨n', lit⟩ =>
      if h : n' = n then
        if (h ▸ lit).Holds s then (h ▸ lit).toInfNNF else .verum
      else .verum

@[simp] theorem distBaseBranch_inl {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (a : M) :
    distBaseBranch L M s (.inl a) = .verum := by
  dsimp only [distBaseBranch]

theorem distBaseBranch_inr_eq_if {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (lit : LitTemplate L n) [Decidable (lit.Holds s)] :
    distBaseBranch L M s (.inr ⟨n, lit⟩) =
      if lit.Holds s then lit.toInfNNF else .verum := by
  classical
  dsimp only [distBaseBranch]
  rw [dite_eq_left (rfl : n = n)]
  congr 1

theorem distBaseBranch_inr_of_ne {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n n' : ℕ} (s : Fin n → M) (lit : LitTemplate L n') (h : n' ≠ n) :
    distBaseBranch L M s (.inr ⟨n', lit⟩) = .verum := by
  classical
  dsimp only [distBaseBranch]
  exact dite_eq_right h

theorem distBaseBranch_inr_of_holds {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) {lit : LitTemplate L n} (h : lit.Holds s) :
    distBaseBranch L M s (.inr ⟨n, lit⟩) = lit.toInfNNF := by
  classical
  dsimp only [distBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_left h

theorem distBaseBranch_inr_of_not_holds {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) {lit : LitTemplate L n} (h : ¬lit.Holds s) :
    distBaseBranch L M s (.inr ⟨n, lit⟩) = .verum := by
  classical
  dsimp only [distBaseBranch]
  rw [dite_eq_left rfl]
  exact ite_eq_right h

@[simp] theorem distBaseBranch_defaultDistKappa {L : Language.{u, v}} (M : Type w)
    [L.Structure M] {n : ℕ} (s : Fin n → M) :
    distBaseBranch L M s (defaultDistKappa L M) = .verum := by
  classical
  dsimp only [defaultDistKappa, distBaseBranch]
  split_ifs with hn hh
  · cases hn
    exfalso
    exact hh rfl
  · rfl
  · rfl

@[simp] theorem qrank_distBaseBranch {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {n : ℕ} (s : Fin n → M) (i : DistKappa L M) :
    (distBaseBranch L M s i).qrank = 0 := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · dsimp only [distBaseBranch]; rfl
  · dsimp only [distBaseBranch]
    split_ifs
    · exact LitTemplate.qrank_toInfNNF _
    · rfl
    · rfl

/-- The Hintikka-style distinguishing formula $\psi^{m, n}_{M, s}$ from the proof of Theorem 5:
- at $m = 0$, the conjunction of all $n$-variable literals satisfied by `s` in `M`;
- at $m + 1$, $(\forall x_n \bigvee_{a \in M} \psi^{m, n+1}_{M, s(a/x_n)}) \wedge
  (\bigwedge_{a \in M} \exists x_n \psi^{m, n+1}_{M, s(a/x_n)})$. -/
noncomputable def distFormula (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ℕ → ∀ (n : ℕ), (Fin n → M) → InfNNF L (DistKappa L M) Empty n
  | 0, _, s => .iInf (distBaseBranch L M s)
  | m + 1, n, s =>
      InfNNF.inf
        (InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
          match i with
          | .inl a => distFormula L M m (n + 1) (Fin.snoc s a)
          | .inr _ => .falsum))
        (InfNNF.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => (distFormula L M m (n + 1) (Fin.snoc s a)).ex
          | .inr _ => .verum)

/-- The distinguishing sentence $\phi = \psi^{m, 0}_{M, \emptyset}$ of Theorem 5. -/
noncomputable def distSentence (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m : ℕ) : InfNNFSentence L (DistKappa L M) :=
  distFormula L M m 0 Fin.elim0

@[simp] theorem distFormula_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (n : ℕ) (s : Fin n → M) :
    distFormula L M 0 n s = .iInf (distBaseBranch L M s) := by
  dsimp only [distFormula]

@[simp] theorem distFormula_succ (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (m n : ℕ) (s : Fin n → M) :
    distFormula L M (m + 1) n s =
      InfNNF.inf
        (InfNNF.all (InfNNF.iSup fun i : DistKappa L M ↦
          match i with
          | .inl a => distFormula L M m (n + 1) (Fin.snoc s a)
          | .inr _ => .falsum))
        (InfNNF.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => (distFormula L M m (n + 1) (Fin.snoc s a)).ex
          | .inr _ => .verum) := by
  dsimp only [distFormula]
  rfl

theorem distSentence_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (m : ℕ) :
    distSentence L M m = distFormula L M m 0 Fin.elim0 := by
  dsimp only [distSentence]

/-! ### Quantifier rank of $\psi^{m,n}_{M,s}$ -/

/-- `distFormula L M m n s` always has quantifier rank at most `m`. -/
theorem qrank_distFormula_le {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distFormula L M m n s).qrank ≤ (m : Ordinal.{max u v w})
  | 0, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distFormula_zero, InfNNF.qrank_iInf, Nat.cast_zero]
      exact ciSup_le fun i ↦ by rw [qrank_distBaseBranch]
  | m + 1, n, s => by
      have : Nonempty (DistKappa L M) := nonempty_distKappa L M
      rw [distFormula_succ, InfNNF.qrank_inf, max_le_iff]
      have hsup : (⨆ i : DistKappa L M, (match i with
          | .inl a => distFormula L M m (n + 1) (Fin.snoc s a)
          | .inr _ => .falsum).qrank) ≤ (m : Ordinal.{max u v w}) := by
        refine ciSup_le fun i ↦ ?_
        rcases i with a | _
        · exact qrank_distFormula_le M m (n + 1) (Fin.snoc s a)
        · simp
      have hinf : (⨆ i : DistKappa L M, (match i with
          | .inl a => (distFormula L M m (n + 1) (Fin.snoc s a)).ex
          | .inr _ => .verum).qrank) ≤ ((m + 1 : ℕ) : Ordinal.{max u v w}) := by
        refine ciSup_le fun i ↦ ?_
        rcases i with a | _
        · simp only [InfNNF.qrank_ex, ← Order.succ_eq_add_one]
          exact Order.succ_le_succ (qrank_distFormula_le M m (n + 1) (Fin.snoc s a))
        · simp
      refine ⟨?_, hinf⟩
      simp only [InfNNF.qrank_all, InfNNF.qrank_iSup, ← Order.succ_eq_add_one]
      exact Order.succ_le_succ hsup

/-- When `M` is nonempty, `distFormula L M m n s` has quantifier rank exactly `m`. -/
theorem qrank_distFormula_eq {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distFormula L M m n s).qrank = (m : Ordinal.{max u v w})
  | 0, n, s => le_antisymm (qrank_distFormula_le M 0 n s) bot_le
  | m + 1, n, s => by
      refine le_antisymm (qrank_distFormula_le M (m + 1) n s) ?_
      let a₀ : M := Classical.arbitrary M
      rw [distFormula_succ, InfNNF.qrank_inf]
      refine le_max_of_le_left ?_
      simp only [InfNNF.qrank_all, InfNNF.qrank_iSup, ← Order.succ_eq_add_one]
      refine Order.succ_le_succ ?_
      exact (qrank_distFormula_eq M m (n + 1) (Fin.snoc s a₀)).ge.trans
        (le_ciSup Ordinal.bddAbove_of_small (distInl a₀))

theorem qrank_distSentence_le {L : Language.{u, v}} (M : Type w) [L.Structure M] (m : ℕ) :
    (distSentence L M m).qrank ≤ (m : Ordinal.{max u v w}) :=
  qrank_distFormula_le M m 0 Fin.elim0

theorem qrank_distSentence_eq {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M]
    (m : ℕ) :
    (distSentence L M m).qrank = (m : Ordinal.{max u v w}) :=
  qrank_distFormula_eq M m 0 Fin.elim0

/-! ### Semantic characterizations of $\psi^{m,n}_{M,s}$ -/

/-- At `m = 0`, `distFormula L M 0 n s` is satisfied by `s'` in `N` if and only if
`SameLiterals L s s'`. -/
theorem realize_distFormula_zero_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (s : Fin n → M) (s' : Fin n → N) :
    (distFormula L M 0 n s).Realize Empty.elim s' ↔ SameLiterals L s s' := by
  classical
  rw [distFormula_zero, InfNNF.realize_iInf]
  constructor
  · intro h
    refine ⟨fun t₁ t₂ ↦ ⟨fun hM ↦ ?_, fun hN ↦ ?_⟩, fun R ts ↦ ⟨fun hM ↦ ?_, fun hN ↦ ?_⟩⟩
    · have hi := h (.inr ⟨n, .equal t₁ t₂⟩)
      dsimp only [distBaseBranch] at hi
      rw [dite_eq_left (rfl : n = n)] at hi
      change (if LitTemplate.Holds s (.equal t₁ t₂) then
          (LitTemplate.equal t₁ t₂).toInfNNF else .verum).Realize Empty.elim s' at hi
      have hholds : LitTemplate.Holds s (.equal t₁ t₂) :=
        (LitTemplate.holds_equal s t₁ t₂).mpr hM
      rw [ite_eq_left hholds] at hi
      exact (LitTemplate.realize_toInfNNF (.equal t₁ t₂) s').mp hi
    · by_contra hM
      have hi := h (.inr ⟨n, .notEqual t₁ t₂⟩)
      dsimp only [distBaseBranch] at hi
      rw [dite_eq_left (rfl : n = n)] at hi
      change (if LitTemplate.Holds s (.notEqual t₁ t₂) then
          (LitTemplate.notEqual t₁ t₂).toInfNNF else .verum).Realize Empty.elim s' at hi
      have hholds : LitTemplate.Holds s (.notEqual t₁ t₂) :=
        (LitTemplate.holds_notEqual s t₁ t₂).mpr hM
      rw [ite_eq_left hholds] at hi
      exact (LitTemplate.realize_toInfNNF (.notEqual t₁ t₂) s').mp hi hN
    · have hi := h (.inr ⟨n, .rel R ts⟩)
      dsimp only [distBaseBranch] at hi
      rw [dite_eq_left (rfl : n = n)] at hi
      change (if LitTemplate.Holds s (.rel R ts) then
          (LitTemplate.rel R ts).toInfNNF else .verum).Realize Empty.elim s' at hi
      have hholds : LitTemplate.Holds s (.rel R ts) :=
        (LitTemplate.holds_rel s R ts).mpr hM
      rw [ite_eq_left hholds] at hi
      exact (LitTemplate.realize_toInfNNF (.rel R ts) s').mp hi
    · by_contra hM
      have hi := h (.inr ⟨n, .notRel R ts⟩)
      dsimp only [distBaseBranch] at hi
      rw [dite_eq_left (rfl : n = n)] at hi
      change (if LitTemplate.Holds s (.notRel R ts) then
          (LitTemplate.notRel R ts).toInfNNF else .verum).Realize Empty.elim s' at hi
      have hholds : LitTemplate.Holds s (.notRel R ts) :=
        (LitTemplate.holds_notRel s R ts).mpr hM
      rw [ite_eq_left hholds] at hi
      exact (LitTemplate.realize_toInfNNF (.notRel R ts) s').mp hi hN
  · intro hsame i
    rcases i with _ | ⟨n', lit⟩
    · trivial
    · dsimp only [distBaseBranch]
      split_ifs with hn hh
      · rw [LitTemplate.realize_toInfNNF]
        exact (LitTemplate.holds_iff_of_sameLiterals hsame (hn ▸ lit)).mp hh
      · trivial
      · trivial

private theorem not_realize_distFormula_of_not_sameLiterals {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N},
      ¬SameLiterals L s s' → (M ⊕ N) → ¬(distFormula L M m n s).Realize Empty.elim s'
  | 0, _, s, s', hnot, _ => by
      rwa [realize_distFormula_zero_iff]
  | m + 1, _, s, s', hnot, .inl x₀ => by
      intro hreal
      rw [distFormula_succ, InfNNF.realize_inf, InfNNF.realize_iInf] at hreal
      have hx := hreal.2 (.inl x₀)
      rw [InfNNF.realize_ex] at hx
      obtain ⟨y₀, hy₀⟩ := hx
      exact not_realize_distFormula_of_not_sameLiterals
        (fun h ↦ hnot h.restrict_snoc) (.inl x₀) hy₀
  | m + 1, _, s, s', hnot, .inr y₀ => by
      intro hreal
      rw [distFormula_succ, InfNNF.realize_inf, InfNNF.realize_all] at hreal
      have hy := hreal.1 y₀
      rw [InfNNF.realize_iSup] at hy
      rcases hy with ⟨i, hi⟩
      rcases i with x₀ | _
      · exact not_realize_distFormula_of_not_sameLiterals
          (fun h ↦ hnot h.restrict_snoc) (.inr y₀) hi
      · exact hi

/-- For every `m`, `n`, `s`, and `s'`, `distFormula L M m n s` holds at `s'` in `N` if and only if
Abelard has no winning strategy in $\mathrm{EF}_m(M, N)$ from `(s, s')`. -/
theorem realize_distFormula_iff_not_efAbelard {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ (m n : ℕ) (s : Fin n → M) (s' : Fin n → N),
      (distFormula L M m n s).Realize Empty.elim s' ↔
        ¬∃ σ : EFAbelardStrategy M N m s s', σ.IsWinning (L := L)
  | 0, _, s, s' => by
      rw [realize_distFormula_zero_iff]
      constructor
      · rintro h ⟨σ, hσ⟩
        cases σ
        exact hσ h
      · intro hnot
        by_contra hbad
        exact hnot ⟨.zero, hbad⟩
  | m + 1, _, s, s' => by
      classical
      rw [distFormula_succ, InfNNF.realize_inf, InfNNF.realize_all, InfNNF.realize_iInf]
      constructor
      · rintro ⟨hall, hinf⟩ ⟨σ, hσ⟩
        cases σ with
        | left x cont =>
          rcases hσ with hbad | hcont
          · exact not_realize_distFormula_of_not_sameLiterals (m := m + 1) hbad (.inl x)
              (by simpa [distFormula_succ] using And.intro hall hinf)
          · have hx := hinf (.inl x)
            rw [InfNNF.realize_ex] at hx
            obtain ⟨y, hy⟩ := hx
            exact (realize_distFormula_iff_not_efAbelard m _ (Fin.snoc s x)
              (Fin.snoc s' y)).mp hy ⟨cont y, hcont y⟩
        | right y cont =>
          rcases hσ with hbad | hcont
          · exact not_realize_distFormula_of_not_sameLiterals (m := m + 1) hbad (.inr y)
              (by simpa [distFormula_succ] using And.intro hall hinf)
          · have hy := hall y
            rw [InfNNF.realize_iSup] at hy
            rcases hy with ⟨i, hi⟩
            rcases i with x | _
            · exact (realize_distFormula_iff_not_efAbelard m _ (Fin.snoc s x)
                (Fin.snoc s' y)).mp hi ⟨cont x, hcont x⟩
            · exact hi
      · intro hno
        refine ⟨fun y ↦ ?_, fun i ↦ ?_⟩
        · rw [InfNNF.realize_iSup]
          by_contra! hall
          choose cont hcont using fun x : M ↦
            (not_not.mp fun hn ↦ hall (.inl x)
              ((realize_distFormula_iff_not_efAbelard m _ (Fin.snoc s x)
                (Fin.snoc s' y)).mpr hn))
          exact hno ⟨.right y cont, Or.inr hcont⟩
        · rcases i with x | _
          · rw [InfNNF.realize_ex]
            by_contra! hall
            choose cont hcont using fun y : N ↦
              (not_not.mp fun hn ↦ hall y
                ((realize_distFormula_iff_not_efAbelard m _ (Fin.snoc s x)
                  (Fin.snoc s' y)).mpr hn))
            exact hno ⟨.left x cont, Or.inr hcont⟩
          · trivial

/-- Sentence-level equivalence with nonexistence of a winning Abelard EF strategy. -/
theorem realize_distSentence_iff_not_efAbelard {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (m : ℕ) :
    (distSentence L M m).Realize N ↔
      ¬∃ σ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        σ.IsWinning (L := L) :=
  realize_distFormula_iff_not_efAbelard m 0 Fin.elim0 Fin.elim0

/-- Whenever `Nonempty M ∨ Nonempty N`, `distFormula L M m n s` holds at `s'` in `N` if and only
if Eloise has a winning strategy in $\mathrm{EF}_m(M, N)$ from `(s, s')`. -/
theorem realize_distFormula_iff_efEloise {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hMN : Nonempty M ∨ Nonempty N)
    {m n : ℕ} (s : Fin n → M) (s' : Fin n → N) :
    (distFormula L M m n s).Realize Empty.elim s' ↔
      ∃ τ : EFEloiseStrategy M N m s s', τ.IsWinning (L := L) := by
  rw [realize_distFormula_iff_not_efAbelard]
  constructor
  · intro hno
    exact (efGame_determined (L := L) hMN s s').resolve_right hno
  · rintro ⟨τ, hτ⟩ ⟨σ, hσ⟩
    exact not_efEloise_and_efAbelard_isWinning hτ hσ

/-- Sentence-level equivalence with existence of a winning Eloise EF strategy whenever `M` or `N`
is nonempty. -/
theorem realize_distSentence_iff_efEloise {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hMN : Nonempty M ∨ Nonempty N) (m : ℕ) :
    (distSentence L M m).Realize N ↔
      ∃ τ : EFEloiseStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
        τ.IsWinning (L := L) :=
  realize_distFormula_iff_efEloise hMN Fin.elim0 Fin.elim0

/-! ### Eloise's trivial strategy $\Xi_E$ in $G(M, \phi)$ -/

/-- Auxiliary strategy $\Xi_E$ for Eloise in $G(M, \psi^{m, n}_{M, s}, s)$. -/
noncomputable def distinguishingEloiseStrategyAux (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M), EvalEloiseStrategy M (distFormula L M m n s) s
  | 0, n, s => .iInf fun i ↦ by
      classical
      rcases i with _ | ⟨n', lit⟩
      · exact EvalEloiseStrategy.castFormula (by simp [distBaseBranch]) .verum
      · exact if h : n' = n then
          if hh : (h ▸ lit).Holds s then
            EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h, hh])
              ((h ▸ lit).evalEloiseStrategy)
          else EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h, hh]) .verum
        else EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h]) .verum
  | m + 1, n, s =>
      .inf
        (.all fun a : M ↦
          .iSup (distInl a)
            (distinguishingEloiseStrategyAux L M m (n + 1) (Fin.snoc s a)))
        (.iInf fun i : DistKappa L M ↦
          match i with
          | .inl a => .ex a (distinguishingEloiseStrategyAux L M m (n + 1) (Fin.snoc s a))
          | .inr _ => .verum)

/-- `distinguishingEloiseStrategyAux L M m n s` is unconditionally a winning strategy for Eloise in
$G(M, \psi^{m,n}_{M,s}, s)$. -/
theorem isWinning_distinguishingEloiseStrategyAux {L : Language.{u, v}}
    (M : Type w) [L.Structure M] :
    ∀ (m n : ℕ) (s : Fin n → M),
      (distinguishingEloiseStrategyAux L M m n s).IsWinning
  | 0, n, s => by
      classical
      dsimp only [distinguishingEloiseStrategyAux, distFormula]
      rw [EvalEloiseStrategy.isWinning_iInf]
      intro i
      rcases i with _ | ⟨n', lit⟩
      · exact EvalEloiseStrategy.isWinning_castFormula _ trivial
      · dsimp only
        split_ifs with h hh
        · exact EvalEloiseStrategy.isWinning_castFormula _
            (LitTemplate.isWinning_evalEloiseStrategy hh)
        · exact EvalEloiseStrategy.isWinning_castFormula _ trivial
        · exact EvalEloiseStrategy.isWinning_castFormula _ trivial
  | m + 1, n, s => by
      dsimp only [distinguishingEloiseStrategyAux, distFormula]
      rw [EvalEloiseStrategy.isWinning_inf]
      refine ⟨?_, ?_⟩
      · rw [EvalEloiseStrategy.isWinning_all]
        intro a
        rw [EvalEloiseStrategy.isWinning_iSup]
        exact isWinning_distinguishingEloiseStrategyAux M m (n + 1) (Fin.snoc s a)
      · rw [EvalEloiseStrategy.isWinning_iInf]
        intro i
        rcases i with a | _
        · rw [EvalEloiseStrategy.isWinning_ex]
          exact isWinning_distinguishingEloiseStrategyAux M m (n + 1) (Fin.snoc s a)
        · exact trivial

/-- Explicit mapping $\Xi_E$ from Theorem 5: assigns to any Abelard strategy $\tau$ in
$\mathrm{EF}_m(M, N)$ a (winning) strategy of Eloise in $G(M, \psi^{m, 0}_{M, \emptyset})$. -/
noncomputable def distinguishingEloiseStrategy (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] (m : ℕ)
    (_τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    EvalEloiseStrategy M (distSentence L M m) Fin.elim0 :=
  distinguishingEloiseStrategyAux L M m 0 Fin.elim0

/-- `distinguishingEloiseStrategy L M N m τ` is always winning for Eloise in
$G(M, \psi^{m, 0}_{M, \emptyset})$. -/
theorem isWinning_distinguishingEloiseStrategy {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] (m : ℕ)
    (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    (distinguishingEloiseStrategy L M N m τ).IsWinning :=
  isWinning_distinguishingEloiseStrategyAux M m 0 Fin.elim0

/-! ### Abelard's strategy $\Xi_A(\tau)$ in $G(N, \phi)$ -/

/-- Canonical winning Eloise strategy for the base conjunction `.iInf (distBaseBranch L M s)`. -/
noncomputable def evalEloiseDistBaseBranch (L : Language.{u, v})
    (M : Type w) [L.Structure M] {n : ℕ} (s : Fin n → M) :
    EvalEloiseStrategy M (.iInf (distBaseBranch L M s)) s :=
  .iInf fun i ↦ by
    classical
    rcases i with _ | ⟨n', lit⟩
    · exact EvalEloiseStrategy.castFormula (distBaseBranch_inl M s _).symm .verum
    · exact if h : n' = n then
        if hh : (h ▸ lit).Holds s then
          EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h, hh])
            ((h ▸ lit).evalEloiseStrategy)
        else EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h, hh]) .verum
      else EvalEloiseStrategy.castFormula (by simp [distBaseBranch, h]) .verum

theorem isWinning_evalEloiseDistBaseBranch {L : Language.{u, v}}
    (M : Type w) [L.Structure M] {n : ℕ} (s : Fin n → M) :
    (evalEloiseDistBaseBranch L M s).IsWinning := by
  classical
  dsimp only [evalEloiseDistBaseBranch]
  rw [EvalEloiseStrategy.isWinning_iInf]
  intro i
  rcases i with _ | ⟨n', lit⟩
  · exact EvalEloiseStrategy.isWinning_castFormula _ trivial
  · dsimp only
    split_ifs with h hh
    · exact EvalEloiseStrategy.isWinning_castFormula _
        (LitTemplate.isWinning_evalEloiseStrategy hh)
    · exact EvalEloiseStrategy.isWinning_castFormula _ trivial
    · exact EvalEloiseStrategy.isWinning_castFormula _ trivial

/-- Canonical Abelard base-branch strategy for `.iInf (distBaseBranch L M s)`. -/
noncomputable def evalAbelardDistBaseBranch (L : Language.{u, v})
    (M : Type w) {N : Type w'} [L.Structure M] {n : ℕ}
    (s : Fin n → M) (s' : Fin n → N) (i : DistKappa L M) :
    EvalAbelardStrategy N (distBaseBranch L M s i) s' := by
  classical
  rcases i with _ | ⟨n', lit⟩
  · exact EvalAbelardStrategy.castFormula (by simp [distBaseBranch]) .verum
  · exact if h : n' = n then
      if hh : (h ▸ lit).Holds s then
        EvalAbelardStrategy.castFormula (by simp [distBaseBranch, h, hh])
          ((h ▸ lit).evalAbelardStrategy)
      else EvalAbelardStrategy.castFormula (by simp [distBaseBranch, h, hh]) .verum
    else EvalAbelardStrategy.castFormula (by simp [distBaseBranch, h]) .verum

private noncomputable def distinguishingAbelardZero (L : Language.{u, v})
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (s : Fin n → M) (s' : Fin n → N) :
    EvalAbelardStrategy N (distFormula L M 0 n s) s' := by
  classical
  exact if h : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' then
    let i₀ := Classical.choose h
    EvalAbelardStrategy.castFormula (distFormula_zero L M n s).symm
      (.iInf i₀ (Classical.choose (evalAbelardStrategy_isWinning_of_not_realize
        (Classical.choose_spec h))))
  else
    EvalAbelardStrategy.castFormula (distFormula_zero L M n s).symm
      (.iInf (defaultDistKappa L M) (evalAbelardDistBaseBranch L M s s' (defaultDistKappa L M)))

private theorem isWinning_distinguishingAbelardZero {L : Language.{u, v}}
    (M : Type w) {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    {s : Fin n → M} {s' : Fin n → N} (hnot : ¬SameLiterals L s s') :
    (distinguishingAbelardZero L M s s').IsWinning := by
  classical
  have hex : ∃ i : DistKappa L M, ¬(distBaseBranch L M s i).Realize Empty.elim s' := by
    have hnr := mt (realize_distFormula_zero_iff s s').mp hnot
    rw [distFormula_zero, InfNNF.realize_iInf, not_forall] at hnr
    exact hnr
  dsimp only [distinguishingAbelardZero]
  rw [dite_eq_left hex]
  refine EvalAbelardStrategy.isWinning_castFormula _ ?_
  rw [EvalAbelardStrategy.isWinning_iInf]
  exact Classical.choose_spec (evalAbelardStrategy_isWinning_of_not_realize
    (Classical.choose_spec hex))

private noncomputable def distinguishingAbelardOfMismatch (L : Language.{u, v})
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} (s : Fin n → M) (s' : Fin n → N),
      (M ⊕ N) → EvalAbelardStrategy N (distFormula L M m n s) s'
  | 0, _, s, s', _ => distinguishingAbelardZero L M s s'
  | m + 1, _, s, s', .inl x₀ =>
      EvalAbelardStrategy.castFormula (distFormula_succ L M m _ s).symm
        (.inf true (.iInf (distInl x₀) (.ex fun y ↦
          distinguishingAbelardOfMismatch L M N m (Fin.snoc s x₀) (Fin.snoc s' y) (.inl x₀))))
  | m + 1, _, s, s', .inr y₀ =>
      EvalAbelardStrategy.castFormula (distFormula_succ L M m _ s).symm
        (.inf false (.all y₀ (.iSup fun i : DistKappa L M ↦
          match i with
          | .inl x =>
              distinguishingAbelardOfMismatch L M N m (Fin.snoc s x) (Fin.snoc s' y₀) (.inr y₀)
          | .inr _ => .falsum)))

private theorem isWinning_distinguishingAbelardOfMismatch {L : Language.{u, v}}
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    ∀ (m : ℕ) {n : ℕ} {s : Fin n → M} {s' : Fin n → N} (w : M ⊕ N),
      ¬SameLiterals L s s' → (distinguishingAbelardOfMismatch L M N m s s' w).IsWinning
  | 0, _, _, _, _, hnot => isWinning_distinguishingAbelardZero M hnot
  | m + 1, _, _, _, .inl x₀, hnot => by
      rw [distinguishingAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_iInf,
        EvalAbelardStrategy.isWinning_ex]
      intro y
      exact isWinning_distinguishingAbelardOfMismatch M N m (.inl x₀)
        fun h ↦ hnot h.restrict_snoc
  | m + 1, _, _, _, .inr y₀, hnot => by
      rw [distinguishingAbelardOfMismatch]
      refine EvalAbelardStrategy.isWinning_castFormula _ ?_
      rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_all,
        EvalAbelardStrategy.isWinning_iSup]
      intro i
      rcases i with x | _
      · exact isWinning_distinguishingAbelardOfMismatch M N m (.inr y₀)
          fun h ↦ hnot h.restrict_snoc
      · exact trivial

/-- Auxiliary recursive strategy translation $\Xi_A$ mapping any strategy of Abelard in
$\mathrm{EF}_m(M, N)$ from `(s, s')` to a strategy of Abelard in $G(N, \psi^{m, n}_{M, s}, s')$. -/
noncomputable def distinguishingAbelardStrategyAux (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N},
      EFAbelardStrategy M N m s s' → EvalAbelardStrategy N (distFormula L M m n s) s'
  | 0, _, s, s', .zero => distinguishingAbelardZero L M s s'
  | m + 1, _, s, s', .left x cont => by
      classical
      exact if _ : SameLiterals L s s' then
        EvalAbelardStrategy.castFormula (distFormula_succ L M m _ s).symm
          (.inf true (.iInf (distInl x)
            (.ex fun y ↦ distinguishingAbelardStrategyAux L (cont y))))
      else
        distinguishingAbelardOfMismatch L M N (m + 1) s s' (.inl x)
  | m + 1, _, s, s', .right y cont => by
      classical
      exact if _ : SameLiterals L s s' then
        EvalAbelardStrategy.castFormula (distFormula_succ L M m _ s).symm
          (.inf false (.all y (.iSup fun i : DistKappa L M ↦
            match i with
            | .inl x => distinguishingAbelardStrategyAux L (cont x)
            | .inr _ => .falsum)))
      else
        distinguishingAbelardOfMismatch L M N (m + 1) s s' (.inr y)

/-- `distinguishingAbelardStrategyAux` preserves winningness of Abelard's EF strategies. -/
theorem isWinning_distinguishingAbelardStrategyAux {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N} {τ : EFAbelardStrategy M N m s s'},
      τ.IsWinning (L := L) → (distinguishingAbelardStrategyAux L τ).IsWinning
  | 0, _, _, _, .zero, hτ => isWinning_distinguishingAbelardZero M hτ
  | m + 1, _, s, s', .left x cont, hτ => by
      classical
      rw [distinguishingAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_iInf,
          EvalAbelardStrategy.isWinning_ex]
        intro y
        exact isWinning_distinguishingAbelardStrategyAux (hτ.resolve_left (not_not.mpr h) y)
      · exact isWinning_distinguishingAbelardOfMismatch M N (m + 1) (.inl x) h
  | m + 1, _, s, s', .right y cont, hτ => by
      classical
      rw [distinguishingAbelardStrategyAux]
      split_ifs with h
      · refine EvalAbelardStrategy.isWinning_castFormula _ ?_
        rw [EvalAbelardStrategy.isWinning_inf, EvalAbelardStrategy.isWinning_all,
          EvalAbelardStrategy.isWinning_iSup]
        intro i
        rcases i with x | _
        · exact isWinning_distinguishingAbelardStrategyAux (hτ.resolve_left (not_not.mpr h) x)
        · exact trivial
      · exact isWinning_distinguishingAbelardOfMismatch M N (m + 1) (.inr y) h

/-- Explicit mapping $\Xi_A$ from Theorem 5: maps any Abelard strategy $\tau$ in
$\mathrm{EF}_m(M, N)$ to an Abelard strategy in $G(N, \psi^{m, 0}_{M, \emptyset})$. -/
noncomputable def distinguishingAbelardStrategy (L : Language.{u, v})
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m : ℕ}
    (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    EvalAbelardStrategy N (distSentence L M m) Fin.elim0 :=
  distinguishingAbelardStrategyAux L τ

/-- If $\tau$ is a winning strategy for Abelard in $\mathrm{EF}_m(M, N)$, then
`distinguishingAbelardStrategy L τ` is a winning strategy for Abelard in
$G(N, \psi^{m, 0}_{M, \emptyset})$. -/
theorem isWinning_distinguishingAbelardStrategy {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m : ℕ}
    {τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)}
    (hτ : τ.IsWinning (L := L)) :
    (distinguishingAbelardStrategy L τ).IsWinning :=
  isWinning_distinguishingAbelardStrategyAux hτ

/-! ### Finite-relational first-order equivalence and canonical bridges -/

/-- When `L` is relational and `M` is nonempty, `distFormula L M m n s` is satisfied by `s'` in
`N` if and only if `(s, s')` are depth-`m` back-and-forth equivalent (`TauCeti.BFEquiv`). -/
theorem realize_distFormula_iff_bfEquiv {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] :
    ∀ {m n : ℕ} {s : Fin n → M} {s' : Fin n → N},
      (distFormula L M m n s).Realize Empty.elim s' ↔
        TauCeti.BFEquiv (L := L) (m : Ordinal.{0}) n s s'
  | 0, _, s, s' => by
      rw [realize_distFormula_zero_iff, sameLiterals_iff_sameAtomicType,
        Nat.cast_zero, TauCeti.BFEquiv.zero]
  | m + 1, _, s, s' => by
      rw [distFormula_succ, InfNNF.realize_inf, InfNNF.realize_all, InfNNF.realize_iInf,
        Nat.cast_succ, TauCeti.BFEquiv.add_one]
      constructor
      · rintro ⟨hall, hinf⟩
        have hforth : ∀ x : M, ∃ y : N,
            TauCeti.BFEquiv (L := L) (m : Ordinal.{0}) (_ + 1)
              (Fin.snoc s x) (Fin.snoc s' y) := by
          intro x
          have hx := hinf (.inl x)
          rw [InfNNF.realize_ex] at hx
          obtain ⟨y, hy⟩ := hx
          exact ⟨y, realize_distFormula_iff_bfEquiv.mp hy⟩
        have hback : ∀ y : N, ∃ x : M,
            TauCeti.BFEquiv (L := L) (m : Ordinal.{0}) (_ + 1)
              (Fin.snoc s x) (Fin.snoc s' y) := by
          intro y
          have hy := hall y
          rw [InfNNF.realize_iSup] at hy
          rcases hy with ⟨i, hi⟩
          rcases i with x | _
          · exact ⟨x, realize_distFormula_iff_bfEquiv.mp hi⟩
          · exact False.elim hi
        obtain ⟨x₀⟩ := ‹Nonempty M›
        obtain ⟨y₀, hy₀⟩ := hforth x₀
        have hcomp := hy₀.comp Fin.castSucc
        have hbf : TauCeti.BFEquiv (L := L) (m : Ordinal.{0}) _ s s' := by
          simpa only [show Fin.snoc s x₀ ∘ Fin.castSucc = s from funext fun i ↦ by simp,
            show Fin.snoc s' y₀ ∘ Fin.castSucc = s' from funext fun i ↦ by simp] using hcomp
        exact ⟨hbf, hforth, hback⟩
      · rintro ⟨_, hforth, hback⟩
        refine ⟨fun y ↦ ?_, fun i ↦ ?_⟩
        · rw [InfNNF.realize_iSup]
          obtain ⟨x, hx⟩ := hback y
          exact ⟨.inl x, realize_distFormula_iff_bfEquiv.mpr hx⟩
        · rcases i with x | _
          · rw [InfNNF.realize_ex]
            obtain ⟨y, hy⟩ := hforth x
            exact ⟨y, realize_distFormula_iff_bfEquiv.mpr hy⟩
          · trivial

/-- Over a finite relational language, `distSentence L M m` is logically equivalent across all
structures `N` in every universe to a canonical finitary first-order NNF sentence of quantifier
rank at most `m`. -/
theorem exists_nnfSentence_equiv_distSentence (L : Language.{u, v})
    [L.IsRelational] [Finite (Σ l, L.Relations l)]
    (M : Type w) [L.Structure M] (m : ℕ) :
    ∃ ψ : NNFSentence L, ψ.quantifierRank ≤ m ∧
      ∀ (N : Type w') [L.Structure N],
        (distSentence L M m).Realize N ↔ nnfSentenceRealize ψ N := by
  classical
  cases m with
  | zero =>
      let θ : L.Sentence := L.hintikkaFormula 0 (Fin.elim0 : Fin 0 → M)
      refine ⟨θ.toNNF, ?_, fun N _ ↦ ?_⟩
      · rw [boundedFormula_quantifierRank_toNNF]
        exact L.quantifierRank_hintikkaFormula_le 0 Fin.elim0
      · rw [nnfSentenceRealize_def, boundedFormula_realize_toNNF,
          distSentence_def, InfNNFSentence.realize_def, realize_distFormula_zero_iff,
          sameLiterals_iff_sameAtomicType]
        have hbf : (L.hintikkaFormula 0 (Fin.elim0 : Fin 0 → M)).Realize Empty.elim
            (Fin.elim0 : Fin 0 → N) ↔
            TauCeti.BFEquiv (L := L) (0 : Ordinal.{0}) 0
              (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
          L.realize_hintikkaFormula_iff_bfEquiv.{u, v, w, w', 0}
        rw [TauCeti.BFEquiv.zero] at hbf
        exact hbf.symm
  | succ k =>
      by_cases hM : Nonempty M
      · let θ : L.Sentence := L.hintikkaFormula (k + 1) (Fin.elim0 : Fin 0 → M)
        refine ⟨θ.toNNF, ?_, fun N _ ↦ ?_⟩
        · rw [boundedFormula_quantifierRank_toNNF]
          exact L.quantifierRank_hintikkaFormula_le (k + 1) Fin.elim0
        · rw [nnfSentenceRealize_def, boundedFormula_realize_toNNF,
            distSentence_def, InfNNFSentence.realize_def, realize_distFormula_iff_bfEquiv]
          exact (L.realize_hintikkaFormula_iff_bfEquiv.{u, v, w, w', 0}).symm
      · rw [not_nonempty_iff] at hM
        refine ⟨(⊥ : L.BoundedFormula Empty 1).all.toNNF, ?_, fun N _ ↦ ?_⟩
        · rw [boundedFormula_quantifierRank_toNNF, BoundedFormula.quantifierRank_all,
            BoundedFormula.quantifierRank_bot]
          exact Nat.succ_le_succ (Nat.zero_le k)
        · rw [distSentence_def, InfNNFSentence.realize_def, distFormula_succ,
            InfNNF.realize_inf, InfNNF.realize_all, InfNNF.realize_iInf,
            nnfSentenceRealize_def, boundedFormula_realize_toNNF, BoundedFormula.realize_all]
          simp only [BoundedFormula.realize_bot]
          constructor
          · rintro ⟨hall, _⟩ y
            rcases (InfNNF.realize_iSup _).mp (hall y) with ⟨x | _, hx⟩
            · exact hM.false x
            · exact hx
          · intro hall
            refine ⟨fun y ↦ False.elim (hall y), fun i ↦ ?_⟩
            rcases i with x | _
            · exact False.elim (hM.false x)
            · trivial

/-- Mathlib `L.Sentence` variant of `exists_nnfSentence_equiv_distSentence`. -/
theorem exists_sentence_equiv_distSentence (L : Language.{u, v})
    [L.IsRelational] [Finite (Σ l, L.Relations l)]
    (M : Type w) [L.Structure M] (m : ℕ) :
    ∃ θ : L.Sentence, θ.quantifierRank ≤ m ∧
      ∀ (N : Type w') [L.Structure N], (distSentence L M m).Realize N ↔ N ⊨ θ := by
  obtain ⟨ψ, hqr, heqv⟩ := exists_nnfSentence_equiv_distSentence L M m
  refine ⟨ψ.toBoundedFormula, ?_, fun N _ ↦ ?_⟩
  · simpa using hqr
  · simpa [nnfSentenceRealize_toBoundedFormula] using heqv N

/-! ### Main Theorem 5 statement and canonical bridges -/

/-- **Theorem 5**: for any signature `L`, integer `m : ℕ`, and `L`-structure `M`,
there exist a branching type `κ : Type (max u v w)`, an $L_{\infty\omega}$-sentence
`φ : InfNNFSentence L κ` of quantifier rank at most `m` (exact rank `m` when `M` is nonempty), and
strategy mappings `Ξ_E` and `Ξ_A` taking any Abelard strategy `τ` in $\mathrm{EF}_m(M, N)$ to
strategies `Ξ_E N τ` in $G(M, \phi)$ and `Ξ_A N τ` in $G(N, \phi)$, both preserving winning
strategies. Moreover, when `L` is finite and relational, `φ` is logically equivalent across all
structures to a finitary first-order sentence of quantifier rank at most `m`. -/
theorem ef_abelard_to_eval_distinguishing_sentence {L : Language.{u, v}}
    (M : Type w) [L.Structure M] (m : ℕ) :
    ∃ (κ : Type (max u v w)) (φ : InfNNFSentence L κ)
      (Ξ_E : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalEloiseStrategy M φ Fin.elim0)
      (Ξ_A : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalAbelardStrategy N φ Fin.elim0),
      φ.qrank ≤ (m : Ordinal.{max u v w}) ∧
      (∀ (N : Type w') [L.Structure N]
        (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)),
        (Ξ_E N τ).IsWinning ∧ (τ.IsWinning (L := L) → (Ξ_A N τ).IsWinning)) :=
  ⟨DistKappa L M, distSentence L M m,
    fun N _ τ ↦ distinguishingEloiseStrategy L M N m τ,
    fun _ _ τ ↦ distinguishingAbelardStrategy L τ,
    qrank_distSentence_le M m,
    fun N _ τ ↦ ⟨isWinning_distinguishingEloiseStrategy M N m τ,
      fun hτ ↦ isWinning_distinguishingAbelardStrategy hτ⟩⟩

/-- Finite-relational strengthening of Theorem 5: in addition to the strategy translations
`Ξ_E` and `Ξ_A`, the separating sentence `φ` is logically equivalent across all structures `P`
to a finitary first-order sentence of quantifier rank at most `m`. -/
theorem ef_abelard_to_eval_distinguishing_sentence_finite_relational {L : Language.{u, v}}
    [L.IsRelational] [Finite (Σ l, L.Relations l)]
    (M : Type w) [L.Structure M] (m : ℕ) :
    ∃ (κ : Type (max u v w)) (φ : InfNNFSentence L κ)
      (θ : L.Sentence)
      (Ξ_E : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalEloiseStrategy M φ Fin.elim0)
      (Ξ_A : ∀ (N : Type w') [L.Structure N],
        EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) →
        EvalAbelardStrategy N φ Fin.elim0),
      φ.qrank ≤ (m : Ordinal.{max u v w}) ∧
      θ.quantifierRank ≤ m ∧
      (∀ (P : Type w'') [L.Structure P], φ.Realize P ↔ P ⊨ θ) ∧
      (∀ (N : Type w') [L.Structure N]
        (τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)),
        (Ξ_E N τ).IsWinning ∧ (τ.IsWinning (L := L) → (Ξ_A N τ).IsWinning)) := by
  obtain ⟨θ, hqrθ, heqv⟩ := exists_sentence_equiv_distSentence L M m
  exact ⟨DistKappa L M, distSentence L M m, θ,
    fun N _ τ ↦ distinguishingEloiseStrategy L M N m τ,
    fun _ _ τ ↦ distinguishingAbelardStrategy L τ,
    qrank_distSentence_le M m, hqrθ, heqv,
    fun N _ τ ↦ ⟨isWinning_distinguishingEloiseStrategy M N m τ,
      fun hτ ↦ isWinning_distinguishingAbelardStrategy hτ⟩⟩

/-- Bridge to `TauCeti`'s `SentenceInf`: `distSentence L M m` embeds as
`(distSentence L M m).toBoundedFormulaInf` of quantifier rank at most `m` satisfied in `M` and
refuted in `N` whenever Abelard wins $\mathrm{EF}_m(M, N)$. -/
theorem distSentence_toBoundedFormulaInf_separates {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m : ℕ}
    {τ : EFAbelardStrategy M N m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)}
    (hτ : τ.IsWinning (L := L)) :
    let φInf : L.SentenceInf (DistKappa L M) := (distSentence L M m).toBoundedFormulaInf
    φInf.qrank ≤ (m : Ordinal.{max u v w}) ∧
      SentenceInf.Realize φInf M ∧ ¬SentenceInf.Realize φInf N := by
  intro φInf
  refine ⟨?_, ?_, ?_⟩
  · simpa [φInf, InfNNF.qrank_toBoundedFormulaInf] using qrank_distSentence_le M m
  · rw [InfNNFSentence.realize_toBoundedFormulaInf, InfNNFSentence.realize_def]
    exact EvalEloiseStrategy.isWinning_realize (isWinning_distinguishingEloiseStrategy M N m τ)
  · rw [InfNNFSentence.realize_toBoundedFormulaInf, InfNNFSentence.realize_def]
    exact EvalAbelardStrategy.isWinning_not_realize (isWinning_distinguishingAbelardStrategy hτ)

/-- Bridge to `TauCeti.EFStrategy` and `FirstOrder.Language.BoundedRankEquiv`: over a finite
relational language with nonempty `M`, realization of `distSentence L M m` coincides with
`BoundedRankEquiv` and nonemptiness of `TauCeti.EFStrategy`. -/
theorem distSentence_realize_iff_boundedRankEquiv {L : Language.{u, v}}
    [L.IsRelational] [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] (m : ℕ) :
    (distSentence L M m).Realize N ↔
      L.BoundedRankEquiv m (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  rw [distSentence_def, InfNNFSentence.realize_def, realize_distFormula_iff_bfEquiv,
    bfEquiv_natCast_iff_boundedRankEquiv]

end Papers.arxiv_2212_01658
