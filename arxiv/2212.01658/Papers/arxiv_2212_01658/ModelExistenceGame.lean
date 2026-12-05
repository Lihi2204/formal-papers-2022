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

import Mathlib.Data.Nat.Pairing

/-!
# The Model Existence Game $\mathrm{MEG}(\phi)$ and Strategy Translations (Theorems 2 and 3)

This module formalizes Section 3 of Jouko Väänänen's *The Strategic Balance of Games in Logic*
(`arXiv:2212.01658`):

1. **The Model Existence Game $\mathrm{MEG}(\phi)$**: positions as finite collections of pairs
   `(\psi, s)` with `\psi` a first-order NNF formula and `s` a `C`-assignment (`C = ℕ`),
   moves for Abelard (`MEGAbelardMove`) and Eloise (`MEGAbelardMove.Response`), finite play
   histories (`MEGHistory`), strategies (`MEGEloiseStrategy`, `MEGAbelardStrategy`), Abelard's
   contradiction winning condition (`MEGPosition.HasContradiction`), and open-game determinacy
   (`megGame_determined`).
2. **Theorem 2 (From Model to Model Existence)**: for a nonempty model `M` in a language with
   countably many function symbols, the explicit translation `megPhi` mapping any strategy `\tau`
   of Eloise in `G(M, \phi)` to a strategy `\Phi(\tau)` of Eloise in `\mathrm{MEG}(\phi)`,
   preserving winningness (`isWinning_megPhi`, `eval_to_meg_translation`).
3. **Theorem 3 (From Model Existence to a Model)**: Abelard's enumeration strategy `megSigma0`,
   the induced canonical model `MEGModel` (`M(\tau)`), and the translation `megPsi` into
   `G(M(\tau), \phi)` preserving winningness under the relational and equality-free hypotheses
   from the proof (`isWinning_megPsi`, `meg_to_eval_translation`), together with compiling
   counterexamples (`not_meg_model_existence_of_equal`,
   `not_meg_model_existence_of_constants`) demonstrating necessity of those two hypotheses.
4. **Non-vacuity witnesses**: explicit inhabitation on nontrivial finite structures.
-/

public section

universe u v w

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### Positions, moves, strategies, and determinacy of $\mathrm{MEG}(\phi)$ -/

section MEGDefinitions

/-- A single item `(\psi, s)` in a position of $\mathrm{MEG}(\phi)$, pairing a bounded NNF formula
`\psi` in `n` bound variables with a `C`-assignment `s : Fin n → ℕ` (where `C = ℕ`). -/
abbrev MEGItem (L : Language.{u, v}) :=
  Σ n : ℕ, NNFFormula L Empty n × (Fin n → ℕ)

/-- Instantiate a term `t : L.Term (Empty ⊕ Fin n)` under a `C`-assignment `s : Fin n → ℕ` into
a term over `ℕ` (`C`). -/
def megSubstTerm {L : Language.{u, v}} {n : ℕ} (s : Fin n → ℕ)
    (t : L.Term (Empty ⊕ Fin n)) : L.Term ℕ :=
  t.subst (Sum.elim Empty.elim fun j ↦ .var (s j))

@[simp, grind =]
theorem megSubstTerm_realize {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (π : ℕ → M) {n : ℕ} (s : Fin n → ℕ) (t : L.Term (Empty ⊕ Fin n)) :
    (megSubstTerm s t).realize π = t.realize (Sum.elim Empty.elim (π ∘ s)) := by
  rw [megSubstTerm, Term.realize_subst]
  congr 1
  funext x
  rcases x with x | x
  · exact x.elim
  · rfl

/-- Predicate asserting that a position `S : List (MEGItem L)` contains a contradiction (either
`\bot` or a pair of complementary literals whose `C`-instantiated terms match). -/
def MEGPosition.HasContradiction {L : Language.{u, v}} (S : List (MEGItem L)) : Prop :=
  (∃ n s, (⟨n, .bot, s⟩ : MEGItem L) ∈ S) ∨
  (∃ (n₁ n₂ l : ℕ) (R : L.Relations l)
      (ts₁ : Fin l → L.Term (Empty ⊕ Fin n₁)) (s₁ : Fin n₁ → ℕ)
      (ts₂ : Fin l → L.Term (Empty ⊕ Fin n₂)) (s₂ : Fin n₂ → ℕ),
      (⟨n₁, .rel R ts₁, s₁⟩ : MEGItem L) ∈ S ∧
      (⟨n₂, .negRel R ts₂, s₂⟩ : MEGItem L) ∈ S ∧
      (∀ i, megSubstTerm s₁ (ts₁ i) = megSubstTerm s₂ (ts₂ i))) ∨
  (∃ (n₁ n₂ : ℕ) (t₁ t₂ : L.Term (Empty ⊕ Fin n₁)) (s₁ : Fin n₁ → ℕ)
      (t₁' t₂' : L.Term (Empty ⊕ Fin n₂)) (s₂ : Fin n₂ → ℕ),
      (⟨n₁, .equal t₁ t₂, s₁⟩ : MEGItem L) ∈ S ∧
      (⟨n₂, .notEqual t₁' t₂', s₂⟩ : MEGItem L) ∈ S ∧
      megSubstTerm s₁ t₁ = megSubstTerm s₂ t₁' ∧
      megSubstTerm s₁ t₂ = megSubstTerm s₂ t₂')

theorem MEGPosition.HasContradiction.mono {L : Language.{u, v}}
    {S₁ S₂ : List (MEGItem L)} (hsub : ∀ x ∈ S₁, x ∈ S₂)
    (h : MEGPosition.HasContradiction S₁) : MEGPosition.HasContradiction S₂ := by
  rcases h with ⟨n, s, hs⟩ |
    ⟨n₁, n₂, l, R, ts₁, s₁, ts₂, s₂, h₁, h₂, heq⟩ |
    ⟨n₁, n₂, t₁, t₂, s₁, t₁', t₂', s₂, h₁, h₂, heq₁, heq₂⟩
  · exact Or.inl ⟨n, s, hsub _ hs⟩
  · exact Or.inr (Or.inl ⟨n₁, n₂, l, R, ts₁, s₁, ts₂, s₂, hsub _ h₁, hsub _ h₂, heq⟩)
  · exact Or.inr (Or.inr
      ⟨n₁, n₂, t₁, t₂, s₁, t₁', t₂', s₂, hsub _ h₁, hsub _ h₂, heq₁, heq₂⟩)

/-- A legal move of Abelard at position `S` in $\mathrm{MEG}(\phi)$: either stuttering (`stutter`)
or selecting a compound formula in `S` to decompose. -/
inductive MEGAbelardMove {L : Language.{u, v}} (S : List (MEGItem L)) : Type (max u v) where
  | stutter : MEGAbelardMove S
  | infLeft {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
      (h : (⟨n, ψ₀.and ψ₁, s⟩ : MEGItem L) ∈ S) : MEGAbelardMove S
  | infRight {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
      (h : (⟨n, ψ₀.and ψ₁, s⟩ : MEGItem L) ∈ S) : MEGAbelardMove S
  | sup {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
      (h : (⟨n, ψ₀.or ψ₁, s⟩ : MEGItem L) ∈ S) : MEGAbelardMove S
  | all {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
      (h : (⟨n, θ.all, s⟩ : MEGItem L) ∈ S) (c : ℕ) : MEGAbelardMove S
  | ex {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
      (h : (⟨n, θ.ex, s⟩ : MEGItem L) ∈ S) : MEGAbelardMove S

/-- Type of Eloise's responses to Abelard's move `m` in $\mathrm{MEG}(\phi)$. -/
@[expose] def MEGAbelardMove.Response {L : Language.{u, v}} {S : List (MEGItem L)} :
    MEGAbelardMove S → Type
  | .stutter => PUnit
  | .infLeft _ => PUnit
  | .infRight _ => PUnit
  | .sup _ => Bool
  | .all _ _ => PUnit
  | .ex _ => ℕ

/-- Next position resulting from Abelard's move `m` and Eloise's response `r`, appending any newly
introduced item to `S`. -/
@[expose] def MEGAbelardMove.nextPos {L : Language.{u, v}} {S : List (MEGItem L)} :
    (m : MEGAbelardMove S) → m.Response → List (MEGItem L)
  | .stutter, _ => S
  | .infLeft (n := n) (ψ₀ := ψ₀) (s := s) _, _ => S ++ [⟨n, ψ₀, s⟩]
  | .infRight (n := n) (ψ₁ := ψ₁) (s := s) _, _ => S ++ [⟨n, ψ₁, s⟩]
  | .sup (n := n) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (s := s) _, b =>
      S ++ [⟨n, bif b then ψ₁ else ψ₀, s⟩]
  | .all (n := n) (θ := θ) (s := s) _ c, _ => S ++ [⟨n + 1, θ, Fin.snoc s c⟩]
  | .ex (n := n) (θ := θ) (s := s) _, c => S ++ [⟨n + 1, θ, Fin.snoc s c⟩]

theorem MEGAbelardMove.subset_nextPos {L : Language.{u, v}} {S : List (MEGItem L)}
    (m : MEGAbelardMove S) (r : m.Response) : ∀ x ∈ S, x ∈ m.nextPos r := by
  cases m with
  | stutter => exact fun _ hx ↦ hx
  | infLeft _ => exact fun _ hx ↦ List.mem_append_left _ hx
  | infRight _ => exact fun _ hx ↦ List.mem_append_left _ hx
  | sup _ => exact fun _ hx ↦ List.mem_append_left _ hx
  | all _ _ => exact fun _ hx ↦ List.mem_append_left _ hx
  | ex _ => exact fun _ hx ↦ List.mem_append_left _ hx

/-- Finite play trace in $\mathrm{MEG}(\phi)$ indexed by its current position `S`. -/
inductive MEGTrace {L : Language.{u, v}} (φ : NNFSentence L) :
    List (MEGItem L) → Type (max u v) where
  | nil : MEGTrace φ [⟨0, φ, Fin.elim0⟩]
  | cons {S : List (MEGItem L)} (h : MEGTrace φ S)
      (m : MEGAbelardMove S) (r : m.Response) : MEGTrace φ (m.nextPos r)

/-- Finite play history in $\mathrm{MEG}(\phi)$ paired with its current position. -/
abbrev MEGHistory {L : Language.{u, v}} (φ : NNFSentence L) : Type (max u v) :=
  Σ S : List (MEGItem L), MEGTrace φ S

/-- The position `S` at the end of a finite play history `h`. -/
@[expose] def MEGHistory.pos {L : Language.{u, v}} {φ : NNFSentence L} (h : MEGHistory φ) :
    List (MEGItem L) := h.1

/-- The initial history at position `[⟨0, φ, Fin.elim0⟩]`. -/
@[expose] def MEGHistory.nil {L : Language.{u, v}} {φ : NNFSentence L} : MEGHistory φ :=
  ⟨[⟨0, φ, Fin.elim0⟩], .nil⟩

/-- Extend a finite play history by Abelard's move `m` and Eloise's response `r`. -/
@[expose] def MEGHistory.cons {L : Language.{u, v}} {φ : NNFSentence L} (h : MEGHistory φ)
    (m : MEGAbelardMove h.pos) (r : m.Response) : MEGHistory φ :=
  ⟨m.nextPos r, .cons h.2 m r⟩

@[simp, grind =]
theorem MEGHistory.pos_nil {L : Language.{u, v}} (φ : NNFSentence L) :
    (MEGHistory.nil (φ := φ)).pos = [⟨0, φ, Fin.elim0⟩] := rfl

@[simp, grind =]
theorem MEGHistory.pos_cons {L : Language.{u, v}} {φ : NNFSentence L} (h : MEGHistory φ)
    (m : MEGAbelardMove h.pos) (r : m.Response) :
    (MEGHistory.cons h m r).pos = m.nextPos r := rfl

/-- A strategy for Eloise in $\mathrm{MEG}(\phi)$. -/
@[expose] def MEGEloiseStrategy {L : Language.{u, v}} (φ : NNFSentence L) : Type (max u v) :=
  ∀ (h : MEGHistory φ) (m : MEGAbelardMove h.pos), m.Response

/-- A strategy for Abelard in $\mathrm{MEG}(\phi)$. -/
@[expose] def MEGAbelardStrategy {L : Language.{u, v}} (φ : NNFSentence L) : Type (max u v) :=
  ∀ h : MEGHistory φ, MEGAbelardMove h.pos

/-- Finite play history after `k` steps of playing Eloise's strategy `τ` against Abelard's
strategy `σ` in $\mathrm{MEG}(\phi)$. -/
@[expose] def megPlaySeq {L : Language.{u, v}} {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) (σ : MEGAbelardStrategy φ) : ℕ → MEGHistory φ
  | 0 => .nil
  | k + 1 =>
      let h := megPlaySeq τ σ k
      .cons h (σ h) (τ h (σ h))

@[simp]
theorem megPlaySeq_zero {L : Language.{u, v}} {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) (σ : MEGAbelardStrategy φ) :
    megPlaySeq τ σ 0 = .nil := rfl

@[simp]
theorem megPlaySeq_succ {L : Language.{u, v}} {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) (σ : MEGAbelardStrategy φ) (k : ℕ) :
    megPlaySeq τ σ (k + 1) =
      .cons (megPlaySeq τ σ k) (σ (megPlaySeq τ σ k))
        (τ (megPlaySeq τ σ k) (σ (megPlaySeq τ σ k))) :=
  rfl

theorem megPlaySeq_pos_mono {L : Language.{u, v}} {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) (σ : MEGAbelardStrategy φ) {m k : ℕ} (hmk : m ≤ k) :
    ∀ x ∈ (megPlaySeq τ σ m).pos, x ∈ (megPlaySeq τ σ k).pos := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmk
    exact fun _ hx ↦ hx
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact fun _ hx ↦ hx
    · exact fun x hx ↦ MEGAbelardMove.subset_nextPos _ _ x (ih (Nat.lt_succ_iff.mp hlt) x hx)

/-- `τ` is a winning strategy for Eloise in $\mathrm{MEG}(\phi)$ if no finite play against any
strategy `σ` of Abelard produces a contradiction. -/
def MEGEloiseStrategy.IsWinning {L : Language.{u, v}} {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) : Prop :=
  ∀ (σ : MEGAbelardStrategy φ) (k : ℕ), ¬MEGPosition.HasContradiction (megPlaySeq τ σ k).pos

/-- `σ` is a winning strategy for Abelard in $\mathrm{MEG}(\phi)$ if against every strategy `τ`
of Eloise, some finite play produces a contradiction. -/
def MEGAbelardStrategy.IsWinning {L : Language.{u, v}} {φ : NNFSentence L}
    (σ : MEGAbelardStrategy φ) : Prop :=
  ∀ τ : MEGEloiseStrategy φ, ∃ k : ℕ, MEGPosition.HasContradiction (megPlaySeq τ σ k).pos

/-- Mutual exclusivity of winning strategies in $\mathrm{MEG}(\phi)$. -/
theorem not_megEloise_and_megAbelard_isWinning {L : Language.{u, v}} {φ : NNFSentence L}
    {τ : MEGEloiseStrategy φ} {σ : MEGAbelardStrategy φ}
    (hτ : τ.IsWinning) (hσ : σ.IsWinning) : False := by
  obtain ⟨k, hk⟩ := hσ τ
  exact hτ σ k hk

private inductive MEGWinTree {L : Language.{u, v}} {φ : NNFSentence L} :
    ∀ {S : List (MEGItem L)}, MEGTrace φ S → Type (max u v) where
  | win {S : List (MEGItem L)} {h : MEGTrace φ S} (hc : MEGPosition.HasContradiction S) :
      MEGWinTree h
  | step {S : List (MEGItem L)} {h : MEGTrace φ S} (m : MEGAbelardMove S)
      (cont : ∀ r : m.Response, MEGWinTree (.cons h m r)) : MEGWinTree h

private noncomputable def extractMEGWinTree {L : Language.{u, v}} {φ : NNFSentence L}
    (w₀ : MEGWinTree (.nil (L := L) (φ := φ))) :
    ∀ {S : List (MEGItem L)} (h : MEGTrace φ S), Option (MEGWinTree h)
  | _, .nil => some w₀
  | _, .cons h m r => by
      classical
      exact match extractMEGWinTree w₀ h with
        | some (.step m' cont) =>
            if heq : m = m' then some (by cases heq; exact cont r) else none
        | _ => none

private noncomputable def megAbelardOfWinTree {L : Language.{u, v}} {φ : NNFSentence L}
    (w₀ : MEGWinTree (.nil (L := L) (φ := φ))) : MEGAbelardStrategy φ :=
  fun ⟨_, h⟩ ↦
    match extractMEGWinTree w₀ h with
    | some (.step m _) => m
    | _ => .stutter

private theorem megWinTree_reaches_contradiction {L : Language.{u, v}} {φ : NNFSentence L}
    (w₀ : MEGWinTree (.nil (L := L) (φ := φ))) (τ : MEGEloiseStrategy φ) :
    ∀ {S : List (MEGItem L)} {tr : MEGTrace φ S} (w : MEGWinTree tr) (k : ℕ),
      megPlaySeq τ (megAbelardOfWinTree w₀) k = ⟨S, tr⟩ →
      extractMEGWinTree w₀ tr = some w →
      ∃ n : ℕ, MEGPosition.HasContradiction (megPlaySeq τ (megAbelardOfWinTree w₀) n).pos
  | _, _, .win hc, k, hk, _ => ⟨k, by rw [hk]; exact hc⟩
  | S, tr, .step m cont, k, hk, hw => by
      have hm : megAbelardOfWinTree w₀ ⟨S, tr⟩ = m := by
        dsimp only [megAbelardOfWinTree]
        rw [hw]
      have hk_succ : megPlaySeq τ (megAbelardOfWinTree w₀) (k + 1) =
          ⟨m.nextPos (τ ⟨S, tr⟩ m), .cons tr m (τ ⟨S, tr⟩ m)⟩ := by
        rw [megPlaySeq_succ, hk, hm]
        rfl
      have hnext : extractMEGWinTree w₀ (.cons tr m (τ ⟨S, tr⟩ m)) =
          some (cont (τ ⟨S, tr⟩ m)) := by
        dsimp only [extractMEGWinTree]
        rw [hw]
        exact dite_eq_left rfl
      exact megWinTree_reaches_contradiction w₀ τ (cont (τ ⟨S, tr⟩ m)) (k + 1) hk_succ hnext

/-- **Determinacy of $\mathrm{MEG}(\phi)$**: for every first-order NNF sentence `\phi`, either
Eloise has a winning strategy or Abelard has a winning strategy in $\mathrm{MEG}(\phi)$. -/
theorem megGame_determined {L : Language.{u, v}} (φ : NNFSentence L) :
    (∃ τ : MEGEloiseStrategy φ, τ.IsWinning) ∨ (∃ σ : MEGAbelardStrategy φ, σ.IsWinning) := by
  classical
  by_cases hwin : Nonempty (MEGWinTree (.nil (L := L) (φ := φ)))
  · obtain ⟨w₀⟩ := hwin
    refine Or.inr ⟨megAbelardOfWinTree w₀, fun τ ↦ ?_⟩
    exact megWinTree_reaches_contradiction w₀ τ w₀ 0 rfl rfl
  · have hstep : ∀ {S : List (MEGItem L)} (h : MEGTrace φ S) (m : MEGAbelardMove S),
        IsEmpty (MEGWinTree h) → ∃ r : m.Response, IsEmpty (MEGWinTree (.cons h m r)) := by
      intro S h m hEmpty
      by_contra hall
      push Not at hall
      exact hEmpty.false (.step m fun r ↦ Classical.choice (hall r))
    let τ : MEGEloiseStrategy φ := fun ⟨_, h⟩ m ↦
      if hE : IsEmpty (MEGWinTree h) then Classical.choose (hstep h m hE)
      else match m with
        | .stutter => PUnit.unit
        | .infLeft _ => PUnit.unit
        | .infRight _ => PUnit.unit
        | .sup _ => false
        | .all _ _ => PUnit.unit
        | .ex _ => (0 : ℕ)
    refine Or.inl ⟨τ, fun σ k ↦ ?_⟩
    have hk : IsEmpty (MEGWinTree (megPlaySeq τ σ k).2) := by
      induction k with
      | zero => exact not_nonempty_iff.mp hwin
      | succ k ih =>
        have hτ : τ (megPlaySeq τ σ k) (σ (megPlaySeq τ σ k)) =
            Classical.choose (hstep (megPlaySeq τ σ k).2 (σ (megPlaySeq τ σ k)) ih) := by
          dsimp only [τ]
          exact dite_eq_left ih
        change IsEmpty (MEGWinTree (.cons (megPlaySeq τ σ k).2 (σ (megPlaySeq τ σ k)) _))
        rw [hτ]
        exact Classical.choose_spec (hstep (megPlaySeq τ σ k).2 (σ (megPlaySeq τ σ k)) ih)
    intro hc
    exact hk.false (.win hc)

end MEGDefinitions

/-! ### Theorem 2: From Model to Model Existence -/

section Theorem2

variable {L : Language.{u, v}}

/-- Subtree reachability inside Eloise's Evaluation Game strategy `τ_root : EvalEloiseStrategy N
(nnfToInfNNF φ) Fin.elim0`: relates `(ψ, s)` to a continuation subtree `sub` reached from `τ_root`.
-/
inductive IsEvalTauSubtree {N : Type w} {φ : NNFSentence L}
    (τ_root : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0) :
    ∀ {n : ℕ} (ψ : NNFFormula L Empty n) (s : Fin n → N),
      EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ) s → Prop where
  | root : IsEvalTauSubtree τ_root φ Fin.elim0 τ_root
  | infLeft {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → N}
      {l : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₀) s}
      {r : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₁) s} :
      IsEvalTauSubtree τ_root (ψ₀.and ψ₁) s (.inf l r) →
      IsEvalTauSubtree τ_root ψ₀ s l
  | infRight {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → N}
      {l : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₀) s}
      {r : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₁) s} :
      IsEvalTauSubtree τ_root (ψ₀.and ψ₁) s (.inf l r) →
      IsEvalTauSubtree τ_root ψ₁ s r
  | supFalse {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → N}
      {cont : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₀) s} :
      IsEvalTauSubtree τ_root (ψ₀.or ψ₁) s (.sup false cont) →
      IsEvalTauSubtree τ_root ψ₀ s cont
  | supTrue {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → N}
      {cont : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ₁) s} :
      IsEvalTauSubtree τ_root (ψ₀.or ψ₁) s (.sup true cont) →
      IsEvalTauSubtree τ_root ψ₁ s cont
  | all {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → N}
      {cont : ∀ a : N, EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) θ) (Fin.snoc s a)} :
      IsEvalTauSubtree τ_root θ.all s (.all cont) →
      ∀ a : N, IsEvalTauSubtree τ_root θ (Fin.snoc s a) (cont a)
  | ex {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → N} {a : N}
      {cont : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) θ) (Fin.snoc s a)} :
      IsEvalTauSubtree τ_root θ.ex s (.ex a cont) →
      IsEvalTauSubtree τ_root θ (Fin.snoc s a) cont

private theorem isWinning_of_isEvalTauSubtree {N : Type w} [L.Structure N] {φ : NNFSentence L}
    {τ_root : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0}
    (hwin : τ_root.IsWinning) :
    ∀ {n : ℕ} {ψ : NNFFormula L Empty n} {s : Fin n → N}
      {sub : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ) s},
      IsEvalTauSubtree τ_root ψ s sub → sub.IsWinning := by
  intro n ψ s sub hsub
  induction hsub with
  | root => exact hwin
  | infLeft _ ih => exact ih.1
  | infRight _ ih => exact ih.2
  | supFalse _ ih => exact ih
  | supTrue _ ih => exact ih
  | all _ a ih => exact ih a
  | ex _ ih => exact ih

/-- A `C`-translation of a `τ_root`-position along `π : ℕ → N`: `item = ⟨n, ψ, s'⟩` satisfies
`π ∘ s' = s` for some reachable `τ_root`-subtree at `(ψ, s)`. -/
def IsMEGTranslation {N : Type w} {φ : NNFSentence L}
    (τ_root : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0)
    (π : ℕ → N) (item : MEGItem L) : Prop :=
  ∃ sub : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) item.2.1) (π ∘ item.2.2),
    IsEvalTauSubtree τ_root item.2.1 (π ∘ item.2.2) sub

private noncomputable def evalToCountableSubmodelAndSurj [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] [Nonempty M] {φ : NNFSentence L}
    (τ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0) :
    Σ (N : L.Substructure M),
      {τ_N : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 //
        (τ.IsWinning → τ_N.IsWinning) ∧ ∃ π : ℕ → N, Function.Surjective π} := by
  classical
  let a₀ : M := Classical.arbitrary M
  let A₀ : CubAbelardStrategy M := fun _ _ ↦ a₀
  have hS := isWinning_tauClosedSubmodels_lsUpsilon τ A₀
  let N : L.Substructure M := Classical.choose hS
  have hN : (N : Set M) = cubPlaySubset (lsUpsilon τ) A₀ ∧ τ.ClosedUnder (N : Set M) :=
    Classical.choose_spec hS
  have ha₀N : a₀ ∈ N := by
    have h0 : cubPlaySeq (lsUpsilon τ) A₀ 0 = a₀ := cubPlaySeq_two_mul _ A₀ 0
    have hmem : a₀ ∈ (cubPlaySubset (lsUpsilon τ) A₀ : Set M) := ⟨0, h0⟩
    rw [← hN.1] at hmem
    exact hmem
  have hNne : Nonempty N := ⟨⟨a₀, ha₀N⟩⟩
  have hcnt : Countable N := by
    have hsub : (N : Set M).Countable := by
      rw [hN.1]
      exact (cubPlaySubset (lsUpsilon τ) A₀).countable'
    exact hsub.to_subtype
  let heq : (fun i : Fin 0 ↦ (⟨(Fin.elim0 : Fin 0 → M) i, i.elim0⟩ : N)) = Fin.elim0 :=
    Subsingleton.elim _ _
  let τ_N : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 :=
    EvalEloiseStrategy.castAssign heq (τ.restrict N hN.2 fun i ↦ i.elim0)
  have hwin : τ.IsWinning → τ_N.IsWinning := fun hτ ↦
    EvalEloiseStrategy.isWinning_castAssign heq
      (EvalEloiseStrategy.isWinning_restrict N hN.2 (fun i ↦ i.elim0) hτ)
  exact ⟨N, ⟨τ_N, hwin, exists_surjective_nat N⟩⟩

private theorem isEvalTauSubtree_castAssign {N : Type w} {φ : NNFSentence L}
    {τ_root : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) φ) Fin.elim0}
    {n : ℕ} {ψ : NNFFormula L Empty n} {s s' : Fin n → N} (hs : s = s')
    {sub : EvalEloiseStrategy N (nnfToInfNNF (κ := ℕ) ψ) s}
    (hsub : IsEvalTauSubtree τ_root ψ s sub) :
    IsEvalTauSubtree τ_root ψ s' (EvalEloiseStrategy.castAssign hs sub) := by
  cases hs
  exact hsub

/-- The explicit strategy translation `\Phi(\tau)` of Theorem 2: given a nonempty `L`-structure `M`
in a language with countably many function symbols, an NNF sentence `\phi`, and a strategy `\tau` of
Eloise in `G(M, \phi)`, `megPhi τ` is a strategy of Eloise in `\mathrm{MEG}(\phi)`. -/
noncomputable def megPhi [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] [Nonempty M] {φ : NNFSentence L}
    (τ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0) :
    MEGEloiseStrategy φ := by
  classical
  let pkg := evalToCountableSubmodelAndSurj τ
  let N := pkg.1
  let τ_N := pkg.2.1
  let π : ℕ → N := Classical.choose pkg.2.2.2
  exact fun _ m ↦
    match m with
    | .stutter => PUnit.unit
    | .infLeft _ => PUnit.unit
    | .infRight _ => PUnit.unit
    | .all _ _ => PUnit.unit
    | .sup (n := n) (ψ₀ := ψ₀) (ψ₁ := ψ₁) (s := s) _ =>
        if htr : IsMEGTranslation τ_N π ⟨n, ψ₀.or ψ₁, s⟩ then
          match Classical.choose htr with
          | .sup choice _ => choice
        else false
    | .ex (n := n) (θ := θ) (s := s) _ =>
        if htr : IsMEGTranslation τ_N π ⟨n, θ.ex, s⟩ then
          match Classical.choose htr with
          | .ex a _ => Classical.choose ((Classical.choose_spec pkg.2.2.2) a)
        else (0 : ℕ)

private theorem isMEGTranslation_comp_snoc {N : Type w} {π : ℕ → N}
    {n : ℕ} {s : Fin n → ℕ} {c : ℕ} :
    Fin.snoc (π ∘ s) (π c) = π ∘ Fin.snoc s c :=
  (Fin.comp_snoc π s c).symm

/-- `megPhi τ` preserves the `C`-translation invariant at every reachable position against every
strategy `σ` of Abelard, and is winning whenever `τ` is winning. -/
theorem isWinning_megPhi [Countable (Σ l, L.Functions l)]
    {M : Type w} [L.Structure M] [Nonempty M] {φ : NNFSentence L}
    {τ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0}
    (hτ : τ.IsWinning) :
    (megPhi τ).IsWinning := by
  classical
  let pkg := evalToCountableSubmodelAndSurj τ
  let N := pkg.1
  let τ_N := pkg.2.1
  have hτN : τ_N.IsWinning := pkg.2.2.1 hτ
  let π : ℕ → N := Classical.choose pkg.2.2.2
  have hπ : Function.Surjective π := Classical.choose_spec pkg.2.2.2
  have hinv : ∀ (σ : MEGAbelardStrategy φ) (k : ℕ) (item : MEGItem L),
      item ∈ (megPlaySeq (megPhi τ) σ k).pos → IsMEGTranslation τ_N π item := by
    intro σ k
    induction k with
    | zero =>
      intro item hitem
      rw [megPlaySeq_zero, MEGHistory.pos_nil, List.mem_singleton] at hitem
      subst hitem
      have heq : Fin.elim0 = π ∘ (Fin.elim0 : Fin 0 → ℕ) := Subsingleton.elim _ _
      exact ⟨EvalEloiseStrategy.castAssign heq τ_N,
        isEvalTauSubtree_castAssign heq IsEvalTauSubtree.root⟩
    | succ k ih =>
      intro item hitem
      let h := megPlaySeq (megPhi τ) σ k
      change item ∈ (σ h).nextPos (megPhi τ h (σ h)) at hitem
      cases hm : σ h with
      | stutter =>
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos] at hitem
        exact ih item hitem
      | infLeft hmem =>
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hitem
        rcases hitem with hitem | rfl
        · exact ih item hitem
        · obtain ⟨sub, hsub⟩ := ih _ hmem
          cases sub with
          | inf l r => exact ⟨l, IsEvalTauSubtree.infLeft hsub⟩
      | infRight hmem =>
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hitem
        rcases hitem with hitem | rfl
        · exact ih item hitem
        · obtain ⟨sub, hsub⟩ := ih _ hmem
          cases sub with
          | inf l r => exact ⟨r, IsEvalTauSubtree.infRight hsub⟩
      | sup hmem =>
        rename_i n ψ₀ ψ₁ s
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hitem
        rcases hitem with hitem | rfl
        · exact ih item hitem
        · have htr : IsMEGTranslation τ_N π ⟨n, ψ₀.or ψ₁, s⟩ := ih _ hmem
          have hspec := Classical.choose_spec htr
          have hchoice : megPhi τ h (.sup hmem) =
              match Classical.choose htr with | .sup choice _ => choice := by
            dsimp only [megPhi]
            exact dite_eq_left htr
          rw [hchoice]
          generalize hsubeq : Classical.choose htr = sub at hspec ⊢
          cases sub with
          | sup choice cont =>
            cases choice
            · exact ⟨cont, IsEvalTauSubtree.supFalse hspec⟩
            · exact ⟨cont, IsEvalTauSubtree.supTrue hspec⟩
      | all hmem c =>
        rename_i n θ s
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hitem
        rcases hitem with hitem | rfl
        · exact ih item hitem
        · obtain ⟨sub, hsub⟩ := ih _ hmem
          cases sub with
          | all cont =>
            have hsnoc : Fin.snoc (π ∘ s) (π c) = π ∘ Fin.snoc s c :=
              (Fin.comp_snoc π s c).symm
            exact ⟨EvalEloiseStrategy.castAssign hsnoc (cont (π c)),
              isEvalTauSubtree_castAssign hsnoc (IsEvalTauSubtree.all hsub (π c))⟩
      | ex hmem =>
        rename_i n θ s
        revert hitem; rw [hm]; intro hitem
        rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hitem
        rcases hitem with hitem | rfl
        · exact ih item hitem
        · have htr : IsMEGTranslation τ_N π ⟨n, θ.ex, s⟩ := ih _ hmem
          have hspec := Classical.choose_spec htr
          have hwitness : megPhi τ h (.ex hmem) =
              match Classical.choose htr with
              | .ex a _ => Classical.choose (hπ a) := by
            dsimp only [megPhi]
            exact dite_eq_left htr
          rw [hwitness]
          generalize hsubeq : Classical.choose htr = sub at hspec ⊢
          cases sub with
          | ex a cont =>
            have hpa : π (Classical.choose (hπ a)) = a := Classical.choose_spec (hπ a)
            have hsnoc : Fin.snoc (π ∘ s) a = π ∘ Fin.snoc s (Classical.choose (hπ a)) := by
              funext i
              induction i using Fin.lastCases <;> simp [hpa]
            exact ⟨EvalEloiseStrategy.castAssign hsnoc cont,
              isEvalTauSubtree_castAssign hsnoc (IsEvalTauSubtree.ex hspec)⟩
  intro σ k hc
  rcases hc with ⟨n, s, hs⟩ |
    ⟨n₁, n₂, l, R, ts₁, s₁, ts₂, s₂, h₁, h₂, heq⟩ |
    ⟨n₁, n₂, t₁, t₂, s₁, t₁', t₂', s₂, h₁, h₂, heq₁, heq₂⟩
  · obtain ⟨sub, hsub⟩ := hinv σ k _ hs
    have hw := isWinning_of_isEvalTauSubtree hτN hsub
    cases sub
    exact hw
  · obtain ⟨sub₁, hsub₁⟩ := hinv σ k _ h₁
    obtain ⟨sub₂, hsub₂⟩ := hinv σ k _ h₂
    have hw₁ := EvalEloiseStrategy.isWinning_realize (isWinning_of_isEvalTauSubtree hτN hsub₁)
    have hw₂ := EvalEloiseStrategy.isWinning_realize (isWinning_of_isEvalTauSubtree hτN hsub₂)
    rw [realize_nnfToInfNNF] at hw₁ hw₂
    have hr₁ : RelMap R fun i ↦ (megSubstTerm s₁ (ts₁ i)).realize π := by
      simpa only [nnfRealize_rel, megSubstTerm_realize] using hw₁
    have hr₂ : ¬RelMap R fun i ↦ (megSubstTerm s₂ (ts₂ i)).realize π := by
      simpa only [nnfRealize_negRel, megSubstTerm_realize] using hw₂
    have hts : (fun i ↦ (megSubstTerm s₁ (ts₁ i)).realize π) =
        (fun i ↦ (megSubstTerm s₂ (ts₂ i)).realize π) := by
      funext i
      rw [heq i]
    rw [hts] at hr₁
    exact hr₂ hr₁
  · obtain ⟨sub₁, hsub₁⟩ := hinv σ k _ h₁
    obtain ⟨sub₂, hsub₂⟩ := hinv σ k _ h₂
    have hw₁ := EvalEloiseStrategy.isWinning_realize (isWinning_of_isEvalTauSubtree hτN hsub₁)
    have hw₂ := EvalEloiseStrategy.isWinning_realize (isWinning_of_isEvalTauSubtree hτN hsub₂)
    rw [realize_nnfToInfNNF] at hw₁ hw₂
    have hr₁ : (megSubstTerm s₁ t₁).realize π = (megSubstTerm s₁ t₂).realize π := by
      simpa only [nnfRealize_equal, megSubstTerm_realize] using hw₁
    have hr₂ : (megSubstTerm s₂ t₁').realize π ≠ (megSubstTerm s₂ t₂').realize π := by
      simpa only [nnfRealize_notEqual, megSubstTerm_realize] using hw₂
    rw [heq₁, heq₂] at hr₁
    exact hr₂ hr₁

/-- **Theorem 2**: For any nonempty $L$-structure `M` in a language with countably many function
symbols and any first-order NNF sentence `\phi`, there is a mapping `\Phi` sending every strategy
`\tau` of Eloise in `G(M, \phi)` to a strategy `\Phi(\tau)` of Eloise in `\mathrm{MEG}(\phi)`
such that if `\tau` is winning, then `\Phi(\tau)` is also winning. -/
theorem eval_to_meg_translation [Countable (Σ l, L.Functions l)]
    (M : Type w) [L.Structure M] [Nonempty M] (φ : NNFSentence L) :
    ∃ Φ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 → MEGEloiseStrategy φ,
      ∀ τ, τ.IsWinning → (Φ τ).IsWinning :=
  ⟨megPhi, fun _ hτ ↦ isWinning_megPhi hτ⟩

end Theorem2

/-! ### Theorem 3: From Model Existence to a Model (with Sharpness Counterexamples) -/

section Theorem3

variable {L : Language.{u, v}}

private theorem megPlaySeq_pos_getElem?_eq_of_le {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) (σ : MEGAbelardStrategy φ) {k₀ k : ℕ} (hk : k₀ ≤ k)
    {idx : ℕ} {item : MEGItem L} (hget : (megPlaySeq τ σ k₀).pos[idx]? = some item) :
    (megPlaySeq τ σ k).pos[idx]? = some item := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact hget
  | succ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hget
    · have ih' := ih (Nat.lt_succ_iff.mp hlt)
      change ((σ (megPlaySeq τ σ k)).nextPos _)[idx]? = some item
      cases σ (megPlaySeq τ σ k) <;>
        simp only [MEGAbelardMove.nextPos] <;>
        first
        | exact ih'
        | exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih').1 ▸ ih'

/-- Length (number of moves) of a finite play trace in `\mathrm{MEG}(\phi)`. -/
def MEGTrace.length {φ : NNFSentence L} :
    ∀ {S : List (MEGItem L)}, MEGTrace φ S → ℕ
  | _, .nil => 0
  | _, .cons h _ _ => h.length + 1

/-- Length (number of moves) of a finite play history in `\mathrm{MEG}(\phi)`. -/
def MEGHistory.length {φ : NNFSentence L} (h : MEGHistory φ) : ℕ :=
  h.2.length

@[simp]
theorem megPlaySeq_length {φ : NNFSentence L} (τ : MEGEloiseStrategy φ)
    (σ : MEGAbelardStrategy φ) : ∀ k : ℕ, (megPlaySeq τ σ k).length = k
  | 0 => rfl
  | k + 1 => by
      change ((megPlaySeq τ σ k).2.length + 1) = k + 1
      have ih : (megPlaySeq τ σ k).length = k := megPlaySeq_length τ σ k
      exact congrArg (· + 1) ih

private def megEnumMoveAtAux {L : Language.{u, v}} (S : List (MEGItem L)) (act : ℕ) :
    (opt : Option (MEGItem L)) → (∀ x, opt = some x → x ∈ S) → MEGAbelardMove S
  | none, _ => .stutter
  | some ⟨_, .and _ _, _⟩, hmem =>
      if act % 2 = 0 then .infLeft (hmem _ rfl) else .infRight (hmem _ rfl)
  | some ⟨_, .or _ _, _⟩, hmem => .sup (hmem _ rfl)
  | some ⟨_, .all _, _⟩, hmem => .all (hmem _ rfl) act
  | some ⟨_, .ex _, _⟩, hmem => .ex (hmem _ rfl)
  | some _, _ => .stutter

private def megEnumMoveAtPos {L : Language.{u, v}} (S : List (MEGItem L)) (idx act : ℕ) :
    MEGAbelardMove S :=
  megEnumMoveAtAux S act S[idx]? fun _ h ↦ List.mem_of_getElem? h

private def megEnumMoveAt {φ : NNFSentence L} (h : MEGHistory φ) (len : ℕ) :
    MEGAbelardMove h.pos :=
  megEnumMoveAtPos h.pos len.unpair.1.unpair.1 len.unpair.1.unpair.2

/-- Abelard's enumeration strategy `\sigma_0` in `\mathrm{MEG}(\phi)`, keyed directly by play
step `h.length` via `Nat.unpair`. -/
def megEnumStrategy {φ : NNFSentence L} : MEGAbelardStrategy φ := fun h ↦
  megEnumMoveAt h h.length

/-- Predicate asserting that `item` appears at some stage of playing `τ` against `megEnumStrategy`
in `\mathrm{MEG}(\phi)`. -/
def InMEGLimit {φ : NNFSentence L} (τ : MEGEloiseStrategy φ) (item : MEGItem L) : Prop :=
  ∃ k : ℕ, item ∈ (megPlaySeq τ megEnumStrategy k).pos

private theorem inMEGLimit_root {φ : NNFSentence L} (τ : MEGEloiseStrategy φ) :
    InMEGLimit τ ⟨0, φ, Fin.elim0⟩ :=
  ⟨0, by simp⟩

private theorem megEnumMoveAt_infLeft {φ : NNFSentence L} {h : MEGHistory φ}
    {idx k₀ : ℕ} {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (hget : h.pos[idx]? = some ⟨n, ψ₀.and ψ₁, s⟩) :
    megEnumMoveAt h (Nat.pair (Nat.pair idx 0) k₀) =
      .infLeft (List.mem_of_getElem? hget) := by
  dsimp only [megEnumMoveAt, megEnumMoveAtPos]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have aux : ∀ (opt : Option (MEGItem L)) (hopt : ∀ x, opt = some x → x ∈ h.pos),
      opt = some ⟨n, ψ₀.and ψ₁, s⟩ →
      megEnumMoveAtAux h.pos 0 opt hopt = .infLeft (List.mem_of_getElem? hget) := by
    rintro _ _ rfl; rfl
  exact aux h.pos[idx]? _ hget

private theorem megEnumMoveAt_infRight {φ : NNFSentence L} {h : MEGHistory φ}
    {idx k₀ : ℕ} {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (hget : h.pos[idx]? = some ⟨n, ψ₀.and ψ₁, s⟩) :
    megEnumMoveAt h (Nat.pair (Nat.pair idx 1) k₀) =
      .infRight (List.mem_of_getElem? hget) := by
  dsimp only [megEnumMoveAt, megEnumMoveAtPos]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have aux : ∀ (opt : Option (MEGItem L)) (hopt : ∀ x, opt = some x → x ∈ h.pos),
      opt = some ⟨n, ψ₀.and ψ₁, s⟩ →
      megEnumMoveAtAux h.pos 1 opt hopt = .infRight (List.mem_of_getElem? hget) := by
    rintro _ _ rfl; rfl
  exact aux h.pos[idx]? _ hget

private theorem megEnumMoveAt_sup {φ : NNFSentence L} {h : MEGHistory φ}
    {idx k₀ : ℕ} {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (hget : h.pos[idx]? = some ⟨n, ψ₀.or ψ₁, s⟩) :
    megEnumMoveAt h (Nat.pair (Nat.pair idx 0) k₀) =
      .sup (List.mem_of_getElem? hget) := by
  dsimp only [megEnumMoveAt, megEnumMoveAtPos]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have aux : ∀ (opt : Option (MEGItem L)) (hopt : ∀ x, opt = some x → x ∈ h.pos),
      opt = some ⟨n, ψ₀.or ψ₁, s⟩ →
      megEnumMoveAtAux h.pos 0 opt hopt = .sup (List.mem_of_getElem? hget) := by
    rintro _ _ rfl; rfl
  exact aux h.pos[idx]? _ hget

private theorem megEnumMoveAt_all {φ : NNFSentence L} {h : MEGHistory φ}
    {idx c k₀ : ℕ} {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
    (hget : h.pos[idx]? = some ⟨n, θ.all, s⟩) :
    megEnumMoveAt h (Nat.pair (Nat.pair idx c) k₀) =
      .all (List.mem_of_getElem? hget) c := by
  dsimp only [megEnumMoveAt, megEnumMoveAtPos]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have aux : ∀ (opt : Option (MEGItem L)) (hopt : ∀ x, opt = some x → x ∈ h.pos),
      opt = some ⟨n, θ.all, s⟩ →
      megEnumMoveAtAux h.pos c opt hopt = .all (List.mem_of_getElem? hget) c := by
    rintro _ _ rfl; rfl
  exact aux h.pos[idx]? _ hget

private theorem megEnumMoveAt_ex {φ : NNFSentence L} {h : MEGHistory φ}
    {idx k₀ : ℕ} {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
    (hget : h.pos[idx]? = some ⟨n, θ.ex, s⟩) :
    megEnumMoveAt h (Nat.pair (Nat.pair idx 0) k₀) =
      .ex (List.mem_of_getElem? hget) := by
  dsimp only [megEnumMoveAt, megEnumMoveAtPos]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have aux : ∀ (opt : Option (MEGItem L)) (hopt : ∀ x, opt = some x → x ∈ h.pos),
      opt = some ⟨n, θ.ex, s⟩ →
      megEnumMoveAtAux h.pos 0 opt hopt = .ex (List.mem_of_getElem? hget) := by
    rintro _ _ rfl; rfl
  exact aux h.pos[idx]? _ hget

private theorem mem_nextPos_sup {S : List (MEGItem L)} (m : MEGAbelardMove S)
    {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (hmem : (⟨n, ψ₀.or ψ₁, s⟩ : MEGItem L) ∈ S) (hm : m = .sup hmem) (r : m.Response) :
    (⟨n, ψ₀, s⟩ : MEGItem L) ∈ m.nextPos r ∨ (⟨n, ψ₁, s⟩ : MEGItem L) ∈ m.nextPos r := by
  subst hm
  cases r
  · exact Or.inl (by simp [MEGAbelardMove.nextPos])
  · exact Or.inr (by simp [MEGAbelardMove.nextPos])

private theorem mem_nextPos_ex {S : List (MEGItem L)} (m : MEGAbelardMove S)
    {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
    (hmem : (⟨n, θ.ex, s⟩ : MEGItem L) ∈ S) (hm : m = .ex hmem) (r : m.Response) :
    ∃ c : ℕ, (⟨n + 1, θ, Fin.snoc s c⟩ : MEGItem L) ∈ m.nextPos r := by
  subst hm
  exact ⟨r, by simp [MEGAbelardMove.nextPos]⟩

private theorem inMEGLimit_inf {φ : NNFSentence L} (τ : MEGEloiseStrategy φ)
    {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (h : InMEGLimit τ ⟨n, ψ₀.and ψ₁, s⟩) :
    InMEGLimit τ ⟨n, ψ₀, s⟩ ∧ InMEGLimit τ ⟨n, ψ₁, s⟩ := by
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hk₀
  constructor
  · let k := Nat.pair (Nat.pair idx 0) k₀
    have hk : k₀ ≤ k := Nat.right_le_pair _ _
    have hget := megPlaySeq_pos_getElem?_eq_of_le τ megEnumStrategy hk hidx
    refine ⟨k + 1, ?_⟩
    change ⟨n, ψ₀, s⟩ ∈ (megEnumStrategy (megPlaySeq τ megEnumStrategy k)).nextPos _
    have hm : megEnumStrategy (megPlaySeq τ megEnumStrategy k) =
        .infLeft (List.mem_of_getElem? hget) := by
      dsimp only [megEnumStrategy]
      rw [megPlaySeq_length]
      exact megEnumMoveAt_infLeft hget
    rw [hm, MEGAbelardMove.nextPos]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · let k := Nat.pair (Nat.pair idx 1) k₀
    have hk : k₀ ≤ k := Nat.right_le_pair _ _
    have hget := megPlaySeq_pos_getElem?_eq_of_le τ megEnumStrategy hk hidx
    refine ⟨k + 1, ?_⟩
    change ⟨n, ψ₁, s⟩ ∈ (megEnumStrategy (megPlaySeq τ megEnumStrategy k)).nextPos _
    have hm : megEnumStrategy (megPlaySeq τ megEnumStrategy k) =
        .infRight (List.mem_of_getElem? hget) := by
      dsimp only [megEnumStrategy]
      rw [megPlaySeq_length]
      exact megEnumMoveAt_infRight hget
    rw [hm, MEGAbelardMove.nextPos]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem inMEGLimit_sup {φ : NNFSentence L} (τ : MEGEloiseStrategy φ)
    {n : ℕ} {ψ₀ ψ₁ : NNFFormula L Empty n} {s : Fin n → ℕ}
    (h : InMEGLimit τ ⟨n, ψ₀.or ψ₁, s⟩) :
    InMEGLimit τ ⟨n, ψ₀, s⟩ ∨ InMEGLimit τ ⟨n, ψ₁, s⟩ := by
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hk₀
  let k := Nat.pair (Nat.pair idx 0) k₀
  have hk : k₀ ≤ k := Nat.right_le_pair _ _
  have hget := megPlaySeq_pos_getElem?_eq_of_le τ megEnumStrategy hk hidx
  have hm : megEnumStrategy (megPlaySeq τ megEnumStrategy k) =
      .sup (List.mem_of_getElem? hget) := by
    dsimp only [megEnumStrategy]
    rw [megPlaySeq_length]
    exact megEnumMoveAt_sup hget
  rcases mem_nextPos_sup (megEnumStrategy (megPlaySeq τ megEnumStrategy k))
      (List.mem_of_getElem? hget) hm
      (τ (megPlaySeq τ megEnumStrategy k) (megEnumStrategy (megPlaySeq τ megEnumStrategy k))) with
    h₀ | h₁
  · exact Or.inl ⟨k + 1, h₀⟩
  · exact Or.inr ⟨k + 1, h₁⟩

private theorem inMEGLimit_all {φ : NNFSentence L} (τ : MEGEloiseStrategy φ)
    {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
    (h : InMEGLimit τ ⟨n, θ.all, s⟩) (c : ℕ) :
    InMEGLimit τ ⟨n + 1, θ, Fin.snoc s c⟩ := by
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hk₀
  let k := Nat.pair (Nat.pair idx c) k₀
  have hk : k₀ ≤ k := Nat.right_le_pair _ _
  have hget := megPlaySeq_pos_getElem?_eq_of_le τ megEnumStrategy hk hidx
  refine ⟨k + 1, ?_⟩
  change ⟨n + 1, θ, Fin.snoc s c⟩ ∈
    (megEnumStrategy (megPlaySeq τ megEnumStrategy k)).nextPos _
  have hm : megEnumStrategy (megPlaySeq τ megEnumStrategy k) =
      .all (List.mem_of_getElem? hget) c := by
    dsimp only [megEnumStrategy]
    rw [megPlaySeq_length]
    exact megEnumMoveAt_all hget
  rw [hm, MEGAbelardMove.nextPos]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem inMEGLimit_ex {φ : NNFSentence L} (τ : MEGEloiseStrategy φ)
    {n : ℕ} {θ : NNFFormula L Empty (n + 1)} {s : Fin n → ℕ}
    (h : InMEGLimit τ ⟨n, θ.ex, s⟩) :
    ∃ c : ℕ, InMEGLimit τ ⟨n + 1, θ, Fin.snoc s c⟩ := by
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hk₀
  let k := Nat.pair (Nat.pair idx 0) k₀
  have hk : k₀ ≤ k := Nat.right_le_pair _ _
  have hget := megPlaySeq_pos_getElem?_eq_of_le τ megEnumStrategy hk hidx
  have hm : megEnumStrategy (megPlaySeq τ megEnumStrategy k) =
      .ex (List.mem_of_getElem? hget) := by
    dsimp only [megEnumStrategy]
    rw [megPlaySeq_length]
    exact megEnumMoveAt_ex hget
  obtain ⟨c, hc⟩ := mem_nextPos_ex (megEnumStrategy (megPlaySeq τ megEnumStrategy k))
    (List.mem_of_getElem? hget) hm
    (τ (megPlaySeq τ megEnumStrategy k) (megEnumStrategy (megPlaySeq τ megEnumStrategy k)))
  exact ⟨c, k + 1, hc⟩

/-- Carrier of the model induced by a play sequence `S : ℕ → List (MEGItem L)`, whose underlying
set represents the constants `C = \{c_0, c_1, \ldots\}` (`ℕ`). -/
@[expose] def MEGPlayModelCarrier (_S : ℕ → List (MEGItem L)) : Type := ℕ

instance (S : ℕ → List (MEGItem L)) : Nonempty (MEGPlayModelCarrier S) := ⟨(0 : ℕ)⟩

private def megPlayModelEquiv (S : ℕ → List (MEGItem L)) : MEGPlayModelCarrier S ≃ ℕ := Equiv.refl _

/-- Relational `L`-structure induced by an arbitrary play sequence `S : ℕ → List (MEGItem L)`:
`R(a_0, \ldots, a_{l-1})` holds iff some `(R(ts), s)` in `⋃_k S k` instantiates to
`R(a_0, \ldots, a_{l-1})`. -/
@[instance_reducible]
noncomputable def instMEGPlayModelStructure [L.IsRelational]
    (S : ℕ → List (MEGItem L)) : L.Structure (MEGPlayModelCarrier S) where
  funMap f := isEmptyElim f
  RelMap {l} R a :=
    ∃ (k n : ℕ) (ts : Fin l → L.Term (Empty ⊕ Fin n)) (s : Fin n → ℕ),
      (⟨n, .rel R ts, s⟩ : MEGItem L) ∈ S k ∧
      (∀ i : Fin l, megSubstTerm s (ts i) = .var ((megPlayModelEquiv S) (a i)))

/-- Carrier alias for the canonical model `M(\tau)` of Theorem 3 determined by playing `\tau`
against `megEnumStrategy`. -/
abbrev MEGModelCarrier {φ : NNFSentence L} (τ : MEGEloiseStrategy φ) : Type :=
  MEGPlayModelCarrier (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)

/-- Canonical relational `L`-structure `M(\tau)` on `MEGModelCarrier τ` determined by playing
`\tau` against `megEnumStrategy`. -/
@[instance_reducible]
noncomputable def instMEGModelStructure [L.IsRelational] {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) : L.Structure (MEGModelCarrier τ) :=
  instMEGPlayModelStructure (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)

private theorem megModel_realize_rel_iff [L.IsRelational] {φ : NNFSentence L}
    (τ : MEGEloiseStrategy φ) {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin n)) (s : Fin n → MEGModelCarrier τ) :
    @RelMap L (MEGModelCarrier τ) (instMEGModelStructure τ) l R
        (fun i ↦ @Term.realize L (MEGModelCarrier τ) (instMEGModelStructure τ) (Empty ⊕ Fin n)
          (Sum.elim Empty.elim s) (ts i)) ↔
      ∃ (m : ℕ) (ts' : Fin l → L.Term (Empty ⊕ Fin m)) (s' : Fin m → ℕ),
        InMEGLimit τ ⟨m, .rel R ts', s'⟩ ∧
        (∀ i : Fin l, megSubstTerm s' (ts' i) =
          megSubstTerm (fun j ↦ megPlayModelEquiv _ (s j)) (ts i)) := by
  let e := megPlayModelEquiv (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)
  have hterm_M : ∀ (m : ℕ) (s' : Fin m → MEGModelCarrier τ) (t : L.Term (Empty ⊕ Fin m)),
      Term.var (e (@Term.realize L (MEGModelCarrier τ) (instMEGModelStructure τ)
        (Empty ⊕ Fin m) (Sum.elim Empty.elim s') t)) =
        megSubstTerm (fun j ↦ e (s' j)) t := by
    intro m s' t
    cases t with
    | var x =>
      rcases x with x | x
      · exact x.elim
      · rfl
    | func f _ => exact isEmptyElim f
  dsimp only [instMEGModelStructure, instMEGPlayModelStructure, RelMap]
  constructor
  · rintro ⟨k, m, ts', s', hmem, hargs⟩
    refine ⟨m, ts', s', ⟨k, hmem⟩, fun i ↦ ?_⟩
    rw [hargs i]
    exact hterm_M n s (ts i)
  · rintro ⟨m, ts', s', ⟨k, hmem⟩, hargs⟩
    refine ⟨k, m, ts', s', hmem, fun i ↦ ?_⟩
    rw [hargs i]
    exact (hterm_M n s (ts i)).symm

private noncomputable def megPsiAux {φ : NNFSentence L} (τ : MEGEloiseStrategy φ) :
    ∀ {n : ℕ} (ψ : NNFFormula L Empty n) (s : Fin n → MEGModelCarrier τ),
      EvalEloiseStrategy (MEGModelCarrier τ) (nnfToInfNNF (κ := ℕ) ψ) s
  | _, .top, _ => .verum
  | _, .bot, _ => .falsum
  | _, .equal _ _, _ => .equal
  | _, .notEqual _ _, _ => .notEqual
  | _, .rel _ _, _ => .rel
  | _, .negRel _ _, _ => .notRel
  | _, .and ψ₀ ψ₁, s => .inf (megPsiAux τ ψ₀ s) (megPsiAux τ ψ₁ s)
  | _, .or ψ₀ ψ₁, s => by
      classical
      let e := megPlayModelEquiv (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)
      exact if _ : InMEGLimit τ ⟨_, ψ₀, fun j ↦ e (s j)⟩ then .sup false (megPsiAux τ ψ₀ s)
        else .sup true (megPsiAux τ ψ₁ s)
  | _, .all θ, s => .all fun a ↦ megPsiAux τ θ (Fin.snoc s a)
  | _, .ex θ, s => by
      classical
      let e := megPlayModelEquiv (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)
      exact if h : InMEGLimit τ ⟨_, θ.ex, fun j ↦ e (s j)⟩ then
        .ex (e.symm (Classical.choose (inMEGLimit_ex τ h)))
          (megPsiAux τ θ (Fin.snoc s (e.symm (Classical.choose (inMEGLimit_ex τ h)))))
      else .ex (e.symm 0) (megPsiAux τ θ (Fin.snoc s (e.symm 0)))

/-- The explicit strategy translation `\Psi(\tau)` of Theorem 3 mapping any strategy `\tau` of
Eloise in `\mathrm{MEG}(\phi)` to a strategy `\Psi(\tau)` of Eloise in `G(M(\tau), \phi)`. -/
noncomputable def megPsi {φ : NNFSentence L} (τ : MEGEloiseStrategy φ) :
    EvalEloiseStrategy (MEGModelCarrier τ) (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 :=
  megPsiAux τ φ Fin.elim0

private theorem isWinning_megPsiAux [L.IsRelational] {φ : NNFSentence L}
    {τ : MEGEloiseStrategy φ} (hτ : τ.IsWinning) :
    ∀ {n : ℕ} {ψ : NNFFormula L Empty n} {s : Fin n → MEGModelCarrier τ},
      NNFNoEqual ψ →
      InMEGLimit τ ⟨n, ψ, fun j ↦ megPlayModelEquiv _ (s j)⟩ →
      @EvalEloiseStrategy.IsWinning L ℕ (MEGModelCarrier τ) (instMEGModelStructure τ)
        n (nnfToInfNNF (κ := ℕ) ψ) s (megPsiAux τ ψ s)
  | _, .top, _, _, _ => trivial
  | _, .bot, s, _, hlim => by
      obtain ⟨k, hk⟩ := hlim
      exact False.elim (hτ megEnumStrategy k (Or.inl ⟨_, _, hk⟩))
  | _, .equal _ _, _, hno, _ => False.elim hno
  | _, .notEqual _ _, _, hno, _ => False.elim hno
  | n, .rel R ts, s, _, hlim => by
      let _ : L.Structure (MEGModelCarrier τ) := instMEGModelStructure τ
      rw [megPsiAux]
      exact (megModel_realize_rel_iff τ R ts s).mpr
        ⟨n, ts, fun j ↦ megPlayModelEquiv _ (s j), hlim, fun _ ↦ rfl⟩
  | n, .negRel R ts, s, _, hlim => by
      let _ : L.Structure (MEGModelCarrier τ) := instMEGModelStructure τ
      rw [megPsiAux]
      intro hr
      obtain ⟨m, ts', s', hlim', heq⟩ := (megModel_realize_rel_iff τ R ts s).mp hr
      obtain ⟨k₁, hk₁⟩ := hlim
      obtain ⟨k₂, hk₂⟩ := hlim'
      have hm₁ := megPlaySeq_pos_mono τ megEnumStrategy (Nat.le_max_left k₁ k₂) _ hk₁
      have hm₂ := megPlaySeq_pos_mono τ megEnumStrategy (Nat.le_max_right k₁ k₂) _ hk₂
      exact hτ megEnumStrategy (max k₁ k₂)
        (Or.inr (Or.inl ⟨m, n, _, R, ts', s', ts, _, hm₂, hm₁, heq⟩))
  | _, .and ψ₀ ψ₁, s, hno, hlim => by
      have hsub := inMEGLimit_inf τ hlim
      exact ⟨isWinning_megPsiAux hτ hno.1 hsub.1, isWinning_megPsiAux hτ hno.2 hsub.2⟩
  | _, .or ψ₀ ψ₁, s, hno, hlim => by
      classical
      let inst := instMEGModelStructure τ
      change @EvalEloiseStrategy.IsWinning L ℕ (MEGModelCarrier τ) inst _
          ((nnfToInfNNF (κ := ℕ) ψ₀).sup (nnfToInfNNF (κ := ℕ) ψ₁)) s
          (if _ : InMEGLimit τ ⟨_, ψ₀, fun j ↦ megPlayModelEquiv _ (s j)⟩ then
            EvalEloiseStrategy.sup false (megPsiAux τ ψ₀ s)
          else EvalEloiseStrategy.sup true (megPsiAux τ ψ₁ s))
      split_ifs with h₀
      · exact isWinning_megPsiAux hτ hno.1 h₀
      · exact isWinning_megPsiAux hτ hno.2 ((inMEGLimit_sup τ hlim).resolve_left h₀)
  | _, .all θ, s, hno, hlim => by
      dsimp only [megPsiAux]
      let e := megPlayModelEquiv (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)
      change ∀ a : MEGModelCarrier τ,
        @EvalEloiseStrategy.IsWinning L ℕ (MEGModelCarrier τ) (instMEGModelStructure τ)
          _ (nnfToInfNNF (κ := ℕ) θ) (Fin.snoc s a) (megPsiAux τ θ (Fin.snoc s a))
      intro a
      have ha : (fun j ↦ e ((Fin.snoc s a : Fin (_ + 1) → MEGModelCarrier τ) j)) =
          Fin.snoc (fun j ↦ e (s j)) (e a) := by
        funext i
        induction i using Fin.lastCases <;> simp
      have hlim' := inMEGLimit_all τ hlim (e a)
      rw [← ha] at hlim'
      exact isWinning_megPsiAux hτ hno hlim'
  | _, .ex θ, s, hno, hlim => by
      classical
      let e := megPlayModelEquiv (fun k ↦ (megPlaySeq τ megEnumStrategy k).pos)
      let inst := instMEGModelStructure τ
      change @EvalEloiseStrategy.IsWinning L ℕ (MEGModelCarrier τ) inst _
          (nnfToInfNNF (κ := ℕ) θ).ex s
          (if h : InMEGLimit τ ⟨_, θ.ex, fun j ↦ e (s j)⟩ then
            EvalEloiseStrategy.ex (e.symm (Classical.choose (inMEGLimit_ex τ h)))
              (megPsiAux τ θ (Fin.snoc s (e.symm (Classical.choose (inMEGLimit_ex τ h)))))
          else EvalEloiseStrategy.ex (e.symm 0) (megPsiAux τ θ (Fin.snoc s (e.symm 0))))
      rw [dite_eq_left hlim]
      have hc := Classical.choose_spec (inMEGLimit_ex τ hlim)
      have ha : (fun j ↦ e ((Fin.snoc s
          (e.symm (Classical.choose (inMEGLimit_ex τ hlim))) :
          Fin (_ + 1) → MEGModelCarrier τ) j)) =
          Fin.snoc (fun j ↦ e (s j)) (Classical.choose (inMEGLimit_ex τ hlim)) := by
        funext i
        induction i using Fin.lastCases
        · simp [e.apply_symm_apply]
        · simp
      rw [← ha] at hc
      exact isWinning_megPsiAux hτ hno hc

/-- If `\tau` is a winning strategy for Eloise in `\mathrm{MEG}(\phi)` (for a relational vocabulary
and equality-free `\phi`), then `megPsi τ` is a winning strategy for Eloise in
`G(M(\tau), \phi)`. -/
theorem isWinning_megPsi [L.IsRelational] {φ : NNFSentence L} (hno : NNFNoEqual φ)
    {τ : MEGEloiseStrategy φ} (hτ : τ.IsWinning) :
    @EvalEloiseStrategy.IsWinning L ℕ (MEGModelCarrier τ) (instMEGModelStructure τ)
      0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (megPsi τ) :=
  isWinning_megPsiAux hτ hno (by
    rw [show (fun j : Fin 0 ↦ megPlayModelEquiv _ (Fin.elim0 j)) = Fin.elim0 from
      Subsingleton.elim _ _]
    exact inMEGLimit_root τ)

/-- **Theorem 3 (Repaired with Relational and Equality-Free Hypotheses from Proof)**: for any
relational language `L` and equality-free first-order NNF sentence `\phi`, there exist an
enumeration strategy `\sigma_0` of Abelard in `\mathrm{MEG}(\phi)`, a canonical model map
`M_play` from infinite play sequences `(ℕ → List (MEGItem L))` so that playing `\tau` against
`\sigma_0` uniquely determines `M(\tau)`, and a mapping `\Psi` sending each Eloise strategy `\tau`
in `\mathrm{MEG}(\phi)` to an Eloise strategy `\Psi(\tau)` in `G(M(\tau), \phi)` such that
winningness is preserved. -/
theorem meg_to_eval_translation [L.IsRelational] {φ : NNFSentence L} (hno : NNFNoEqual φ) :
    ∃ (σ₀ : MEGAbelardStrategy φ)
      (M_play : (ℕ → List (MEGItem L)) → Type)
      (inst_play : ∀ S, L.Structure (M_play S))
      (Ψ : ∀ τ, EvalEloiseStrategy (M_play (fun k ↦ (megPlaySeq τ σ₀ k).pos))
        (nnfToInfNNF (κ := ℕ) φ) Fin.elim0),
      (∀ S, Nonempty (M_play S)) ∧
      ∀ τ, τ.IsWinning →
        @EvalEloiseStrategy.IsWinning L ℕ
          (M_play (fun k ↦ (megPlaySeq τ σ₀ k).pos))
          (inst_play (fun k ↦ (megPlaySeq τ σ₀ k).pos))
          0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (Ψ τ) :=
  ⟨megEnumStrategy, MEGPlayModelCarrier, instMEGPlayModelStructure, megPsi,
    fun S ↦ inferInstanceAs (Nonempty (MEGPlayModelCarrier S)),
    fun _ hτ ↦ isWinning_megPsi hno hτ⟩

/-! #### Counterexamples showing necessity of `NNFNoEqual` and `IsRelational` in Theorem 3 -/

/-- Counterexample demonstrating that under the stated rules of $\mathrm{MEG}(\phi)$ (without
reflexivity or equality rules), Theorem 3 fails when `\phi` contains the identity symbol: over
`Language.empty`, the unsatisfiable sentence `\phi := \exists x, x \neq x` admits a winning
strategy for Eloise in `\mathrm{MEG}(\phi)`, yet no `Language.empty`-structure satisfies `\phi`. -/
theorem not_meg_model_existence_of_equal :
    let φ : NNFSentence Language.empty :=
      .ex (.notEqual (.var (.inr 0)) (.var (.inr 0)))
    (∃ τ : MEGEloiseStrategy φ, τ.IsWinning) ∧
    (∀ (M : Type w) [Language.empty.Structure M],
      ¬∃ σ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0, σ.IsWinning) := by
  intro φ
  let τ : MEGEloiseStrategy φ := fun _ m ↦ match m with
    | .stutter => PUnit.unit
    | .infLeft _ => PUnit.unit
    | .infRight _ => PUnit.unit
    | .sup _ => false
    | .all _ _ => PUnit.unit
    | .ex _ => (0 : ℕ)
  refine ⟨⟨τ, fun σ k hc ↦ ?_⟩, fun M _ ⟨σ, hσ⟩ ↦ ?_⟩
  · have hsub : ∀ k (x : MEGItem Language.empty),
        x ∈ (megPlaySeq (φ := φ) τ σ k).pos →
        x = ⟨0, φ, Fin.elim0⟩ ∨ x = ⟨1, .notEqual (.var (.inr 0)) (.var (.inr 0)), ![0]⟩ := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [megPlaySeq_zero, MEGHistory.pos_nil, List.mem_singleton] at hx
        exact Or.inl hx
      | succ k ih =>
        intro x hx
        let h := megPlaySeq (φ := φ) τ σ k
        change x ∈ (σ h).nextPos (τ h (σ h)) at hx
        cases hm : σ h with
        | stutter =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos] at hx
          exact ih x hx
        | infLeft hmem | infRight hmem | sup hmem | all hmem _ =>
          rcases ih _ hmem with h | h <;>
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
        | ex hmem =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih x hx
          · rcases ih _ hmem with h | h
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              obtain ⟨hφ, _⟩ := hrest
              cases hφ
              right
              refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
              funext i
              exact Fin.cases rfl (fun j ↦ j.elim0) i
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq] at hrest
              cases hrest.1
    rcases hc with ⟨n, s, hs⟩ |
      ⟨n₁, n₂, l, R, ts₁, s₁, ts₂, s₂, h₁, h₂, _⟩ |
      ⟨n₁, n₂, t₁, t₂, s₁, t₁', t₂', s₂, h₁, _, _, _⟩
    · rcases hsub k _ hs with h | h <;>
        · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
          cases hn
          simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
          cases hrest.1
    · rcases hsub k _ h₁ with h | h <;>
        · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
          cases hn
          simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
          cases hrest.1
    · rcases hsub k _ h₁ with h | h <;>
        · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
          cases hn
          simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
          cases hrest.1
  · have hr := EvalEloiseStrategy.isWinning_realize hσ
    rw [realize_nnfToInfNNF] at hr
    obtain ⟨a, ha⟩ := hr
    exact ha rfl

/-- Signature with one constant symbol and one unary relation symbol, used to show necessity of
the relational hypothesis in Theorem 3 under the stated rules of $\mathrm{MEG}(\phi)$. -/
abbrev ConstUnaryLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- Counterexample demonstrating that under the stated rules of $\mathrm{MEG}(\phi)$ (where
universal quantifiers instantiate only with `C = \{c_n\}` and not arbitrary ground terms),
Theorem 3 fails when `L` has constant symbols: the unsatisfiable sentence
`(\forall x, R(x)) \wedge \neg R(c)` admits a winning strategy for Eloise in `\mathrm{MEG}(\phi)`,
yet no `ConstUnaryLang`-structure satisfies `\phi`. -/
theorem not_meg_model_existence_of_constants :
    let R : ConstUnaryLang.Relations 1 := ()
    let c : ConstUnaryLang.Term (Empty ⊕ Fin 0) := .func (l := 0) () Fin.elim0
    let φ : NNFSentence ConstUnaryLang :=
      NNFFormula.and (.all (.rel R ![.var (.inr 0)])) (.negRel R ![c])
    (∃ τ : MEGEloiseStrategy φ, τ.IsWinning) ∧
    (∀ (M : Type w) [ConstUnaryLang.Structure M],
      ¬∃ σ : EvalEloiseStrategy M (nnfToInfNNF (κ := ℕ) φ) Fin.elim0, σ.IsWinning) := by
  intro R c φ
  let τ : MEGEloiseStrategy φ := fun _ m ↦ match m with
    | .stutter => PUnit.unit
    | .infLeft _ => PUnit.unit
    | .infRight _ => PUnit.unit
    | .sup _ => false
    | .all _ _ => PUnit.unit
    | .ex _ => (0 : ℕ)
  refine ⟨⟨τ, fun σ k hc ↦ ?_⟩, fun M _ ⟨σ, hσ⟩ ↦ ?_⟩
  · have hsub : ∀ k (x : MEGItem ConstUnaryLang),
        x ∈ (megPlaySeq (φ := φ) τ σ k).pos →
        x = ⟨0, φ, Fin.elim0⟩ ∨
        x = ⟨0, .all (.rel R ![.var (.inr 0)]), Fin.elim0⟩ ∨
        x = ⟨0, .negRel R ![c], Fin.elim0⟩ ∨
        (∃ a : ℕ, x = ⟨1, .rel R ![.var (.inr 0)], ![a]⟩) := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [megPlaySeq_zero, MEGHistory.pos_nil, List.mem_singleton] at hx
        exact Or.inl hx
      | succ k ih =>
        intro x hx
        let h := megPlaySeq (φ := φ) τ σ k
        change x ∈ (σ h).nextPos (τ h (σ h)) at hx
        cases hm : σ h with
        | stutter =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos] at hx
          exact ih x hx
        | infLeft hmem =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih x hx
          · rcases ih _ hmem with h | h | h | ⟨a, h⟩
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
              exact Or.inr (Or.inl (Sigma.ext rfl
                (heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _)))))
            all_goals
              obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq] at hrest
              cases hrest.1
        | infRight hmem =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih x hx
          · rcases ih _ hmem with h | h | h | ⟨a, h⟩
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
              exact Or.inr (Or.inr (Or.inl (Sigma.ext rfl
                (heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))))))
            all_goals
              obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq] at hrest
              cases hrest.1
        | sup hmem =>
          rcases ih _ hmem with h | h | h | ⟨a, h⟩ <;>
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
        | all hmem cval =>
          revert hx; rw [hm]; intro hx
          rw [MEGAbelardMove.nextPos, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih x hx
          · rcases ih _ hmem with h | h | h | ⟨a, h⟩
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq] at hrest
              cases hrest.1
              refine Or.inr (Or.inr (Or.inr ⟨cval, ?_⟩))
              refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
              funext i
              exact Fin.cases rfl (fun j ↦ j.elim0) i
            all_goals
              obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq] at hrest
              cases hrest.1
        | ex hmem =>
          rcases ih _ hmem with h | h | h | ⟨a, h⟩ <;>
            · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
              cases hn
              simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
              cases hrest.1
    rcases hc with ⟨n, s, hs⟩ |
      ⟨n₁, n₂, l, R', ts₁, s₁, ts₂, s₂, h₁, h₂, heq⟩ |
      ⟨n₁, n₂, t₁, t₂, s₁, t₁', t₂', s₂, h₁, _, _, _⟩
    · rcases hsub k _ hs with h | h | h | ⟨a, h⟩ <;>
        · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
          cases hn
          simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
          cases hrest.1
    · rcases l with _ | _ | _
      · exact Empty.elim R'
      · have ht₁ : ∃ a : ℕ, megSubstTerm s₁ (ts₁ 0) = .var a := by
          rcases hsub k _ h₁ with h | h | h | ⟨a, h⟩
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest; cases hrest.1
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq] at hrest; cases hrest.1
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq] at hrest; cases hrest.1
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn
            simp only [heq_eq_eq, Prod.mk.injEq] at hrest
            obtain ⟨hrel, hs1⟩ := hrest
            cases hrel
            exact ⟨a, by rw [hs1]; rfl⟩
        have ht₂ : megSubstTerm s₂ (ts₂ 0) = .func (l := 0) () Fin.elim0 := by
          rcases hsub k _ h₂ with h | h | h | ⟨a, h⟩
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest; cases hrest.1
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq] at hrest; cases hrest.1
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn
            simp only [heq_eq_eq, Prod.mk.injEq] at hrest
            obtain ⟨hrel, _⟩ := hrest
            cases hrel
            simp only [Matrix.cons_val_zero, megSubstTerm, c, Term.subst]
            exact congrArg _ (Subsingleton.elim _ _)
          · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
            cases hn; simp only [heq_eq_eq, Prod.mk.injEq] at hrest; cases hrest.1
        obtain ⟨a, ha⟩ := ht₁
        have heq0 := heq 0
        rw [ha, ht₂] at heq0
        cases heq0
      · exact Empty.elim R'
    · rcases hsub k _ h₁ with h | h | h | ⟨a, h⟩ <;>
        · obtain ⟨hn, hrest⟩ := Sigma.ext_iff.mp h
          cases hn
          simp only [heq_eq_eq, Prod.mk.injEq, φ] at hrest
          cases hrest.1
  · have hr := EvalEloiseStrategy.isWinning_realize hσ
    rw [realize_nnfToInfNNF] at hr
    rcases hr with ⟨hall, hnot⟩
    have ha := hall (c.realize (Sum.elim Empty.elim Fin.elim0))
    apply hnot
    simpa [c, Fin.snoc] using ha

/-- Formal refutation of the unrestricted literal statement of Theorem 3 (when `[L.IsRelational]`
and `NNFNoEqual φ` are both omitted): even if `L` is relational (`Language.empty`), omitting
`NNFNoEqual φ` falsifies the conclusion; and even if `NNFNoEqual φ` holds, omitting
`[L.IsRelational]` falsifies the conclusion. -/
theorem not_unrestricted_meg_to_eval_translation :
    ¬(∀ (L : Language.{0, 0}) (φ : NNFSentence L),
        ∃ (_σ₀ : MEGAbelardStrategy φ)
          (M : MEGEloiseStrategy φ → Type w)
          (inst : ∀ τ, L.Structure (M τ))
          (Ψ : ∀ τ, EvalEloiseStrategy (M τ) (nnfToInfNNF (κ := ℕ) φ) Fin.elim0),
          ∀ τ, τ.IsWinning →
            @EvalEloiseStrategy.IsWinning L ℕ (M τ) (inst τ) 0
              (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (Ψ τ)) := by
  intro hall
  obtain ⟨hwin, hunsat⟩ := not_meg_model_existence_of_equal.{w}
  let φ : NNFSentence Language.empty := .ex (.notEqual (.var (.inr 0)) (.var (.inr 0)))
  obtain ⟨_, M, inst, Ψ, hpres⟩ := hall Language.empty φ
  obtain ⟨τ, hτ⟩ := hwin
  exact @hunsat (M τ) (inst τ) ⟨Ψ τ, hpres τ hτ⟩

/-- Even for relational vocabularies alone, Theorem 3 fails without the equality-free hypothesis
`NNFNoEqual φ`. -/
theorem not_relational_only_meg_to_eval_translation :
    ¬(∀ (L : Language.{0, 0}) [L.IsRelational] (φ : NNFSentence L),
        ∃ (_σ₀ : MEGAbelardStrategy φ)
          (M : MEGEloiseStrategy φ → Type w)
          (inst : ∀ τ, L.Structure (M τ))
          (Ψ : ∀ τ, EvalEloiseStrategy (M τ) (nnfToInfNNF (κ := ℕ) φ) Fin.elim0),
          ∀ τ, τ.IsWinning →
            @EvalEloiseStrategy.IsWinning L ℕ (M τ) (inst τ) 0
              (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (Ψ τ)) := by
  intro hall
  obtain ⟨hwin, hunsat⟩ := not_meg_model_existence_of_equal.{w}
  let φ : NNFSentence Language.empty := .ex (.notEqual (.var (.inr 0)) (.var (.inr 0)))
  obtain ⟨_, M, inst, Ψ, hpres⟩ := hall Language.empty φ
  obtain ⟨τ, hτ⟩ := hwin
  exact @hunsat (M τ) (inst τ) ⟨Ψ τ, hpres τ hτ⟩

/-- Even for equality-free sentences (`NNFNoEqual φ`) alone, Theorem 3 fails under the paper's
`C`-only rules when `L` contains constant symbols. -/
theorem not_noEqual_only_meg_to_eval_translation :
    ¬(∀ (L : Language.{0, 0}) (φ : NNFSentence L), NNFNoEqual φ →
        ∃ (_σ₀ : MEGAbelardStrategy φ)
          (M : MEGEloiseStrategy φ → Type w)
          (inst : ∀ τ, L.Structure (M τ))
          (Ψ : ∀ τ, EvalEloiseStrategy (M τ) (nnfToInfNNF (κ := ℕ) φ) Fin.elim0),
          ∀ τ, τ.IsWinning →
            @EvalEloiseStrategy.IsWinning L ℕ (M τ) (inst τ) 0
              (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (Ψ τ)) := by
  intro hall
  obtain ⟨hwin, hunsat⟩ := not_meg_model_existence_of_constants.{w}
  let R : ConstUnaryLang.Relations 1 := ()
  let c : ConstUnaryLang.Term (Empty ⊕ Fin 0) := .func (l := 0) () Fin.elim0
  let φ : NNFSentence ConstUnaryLang :=
    NNFFormula.and (.all (.rel R ![.var (.inr 0)])) (.negRel R ![c])
  have hno : NNFNoEqual φ := ⟨trivial, trivial⟩
  obtain ⟨_, M, inst, Ψ, hpres⟩ := hall ConstUnaryLang φ hno
  obtain ⟨τ, hτ⟩ := hwin
  exact @hunsat (M τ) (inst τ) ⟨Ψ τ, hpres τ hτ⟩

end Theorem3

/-! ### Non-vacuity witnesses on nontrivial structures -/

section NonVacuity

/-- A relational signature with one binary relation `R` for intended-domain non-vacuity checks. -/
abbrev BinRelLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

instance : BinRelLang.IsRelational := fun n ↦ by cases n <;> infer_instance

/-- Nontrivial `BinRelLang`-structure on `Fin 2` where `R` is strict inequality `≠`. -/
@[instance_reducible]
def finTwoNeStructure : BinRelLang.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap {n} r a := match n, r, a with
    | 2, _, a => a 0 ≠ a 1
    | 0, r, _ => Empty.elim r
    | 1, r, _ => Empty.elim r
    | _ + 3, r, _ => Empty.elim r

/-- Intended-domain witness verifying that Theorems 2 and 3 are jointly inhabited on the
nontrivial binary structure `finTwoNeStructure` and sentence `\exists x \exists y, R(x, y)`. -/
theorem exists_nontrivial_meg_translations :
    let R : BinRelLang.Relations 2 := ()
    let φ : NNFSentence BinRelLang :=
      .ex (.ex (.rel R ![.var (.inr 0), .var (.inr 1)]))
    NNFNoEqual φ ∧
    (∃ τ : @EvalEloiseStrategy BinRelLang ℕ (Fin 2) 0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0,
      @EvalEloiseStrategy.IsWinning BinRelLang ℕ (Fin 2) finTwoNeStructure
        0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 τ ∧
      (@megPhi BinRelLang _ (Fin 2) finTwoNeStructure _ φ τ).IsWinning) ∧
    (∃ τ : MEGEloiseStrategy φ,
      τ.IsWinning ∧
      @EvalEloiseStrategy.IsWinning BinRelLang ℕ (MEGModelCarrier τ)
        (instMEGModelStructure τ) 0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0 (megPsi τ)) := by
  intro R φ
  have hno : NNFNoEqual φ := trivial
  have hreal : @nnfSentenceRealize BinRelLang φ (Fin 2) finTwoNeStructure := by
    let inst := finTwoNeStructure
    refine ⟨0, 1, ?_⟩
    rw [nnfRealize_rel]
    dsimp only [Structure.RelMap, inst, finTwoNeStructure]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Term.realize_var, Sum.elim_inr, Fin.snoc]
    decide
  obtain ⟨τeval, hτeval⟩ := @evalEloiseStrategy_isWinning_of_realize BinRelLang ℕ (Fin 2)
    finTwoNeStructure 0 (nnfToInfNNF (κ := ℕ) φ) Fin.elim0
    ((@realize_nnfToInfNNF BinRelLang ℕ Empty (Fin 2) finTwoNeStructure 0 φ
      Empty.elim Fin.elim0).mpr hreal)
  have hτmeg : (@megPhi BinRelLang _ (Fin 2) finTwoNeStructure _ φ τeval).IsWinning :=
    @isWinning_megPhi BinRelLang _ (Fin 2) finTwoNeStructure _ φ τeval hτeval
  exact ⟨hno, ⟨τeval, hτeval, hτmeg⟩,
    ⟨@megPhi BinRelLang _ (Fin 2) finTwoNeStructure _ φ τeval, hτmeg,
      isWinning_megPsi hno hτmeg⟩⟩

end NonVacuity

end Papers.arxiv_2212_01658
