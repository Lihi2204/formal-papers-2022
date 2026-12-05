module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ElementaryFPT
public import CslibFrontier.Logics.FirstOrder.QuantifierRank
public import Mathlib.ModelTheory.Graph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# First-Order Logic on Terminal Graphs and Identical Parts

This module formalizes Section 2 and Section 3.1 of Michael Lampis, *First Order Logic on Pathwidth
Revisited Again* (`arXiv:2210.09899`, `fopathwidth.tex:435–661`):

* Exponential towers `tow` and elementary functions `IsElementary` (`fopathwidth.tex:443–446`).
* `k`-terminal graphs, terminal sets, non-terminal sets, and first-order graph formulas and
  sentences on canonical `SimpleGraph` and `FirstOrder.Language.graph.BoundedFormula` carriers
  (, `fopathwidth.tex:466–533`).
* Terminal-respecting isomorphisms and first-order invariance (,
  `fopathwidth.tex:539–553`).
* Identical vertex subsets, disjointness from terminals, transitivity on pairwise disjoint sets,
  and safe deletion of one among `q + 1` pairwise identical subsets (,
  , `fopathwidth.tex:580–661`).
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

/-! ### Section 2: Towers, terminal graphs, and first-order semantics -/

/-- Iterated base-`2` exponential tower `tow(0, n) = n`, `tow(i + 1, n) = 2 ^ tow(i, n)`
(`fopathwidth.tex:443–444`). -/
abbrev tow : ℕ → ℕ → ℕ := PaperLib.Complexity.expTower

/-- A function `f : ℕ → ℕ` is *elementary* if `∃ i, ∀ n, f n ≤ tow i n`
(`fopathwidth.tex:444–446`). -/
abbrev IsElementary : (ℕ → ℕ) → Prop := PaperLib.Complexity.IsElementaryBounded

/-- A `k`-terminal graph (, `fopathwidth.tex:466–471`): a simple graph `G`
equipped with a terminal labeling function `terminal : Fin k → V`. -/
structure TerminalGraph (V : Type*) (k : ℕ) where
  /-- The underlying simple graph. -/
  graph : _root_.SimpleGraph V
  /-- The terminal labeling function `𝒯 : [k] → V`. -/
  terminal : Fin k → V

/-- The set `T = Set.range 𝒯` of terminal vertices of a `k`-terminal labeling
(, `fopathwidth.tex:469–470`). -/
@[expose]
def terminalSet {V : Type*} {k : ℕ} (T : Fin k → V) : Set V :=
  Set.range T

/-- The set `V \ T` of non-terminal vertices of a `k`-terminal labeling
(, `fopathwidth.tex:470–471`). -/
@[expose]
def nonterminalSet {V : Type*} {k : ℕ} (T : Fin k → V) : Set V :=
  (terminalSet T)ᶜ

/-- Membership characterization of `terminalSet`. -/
theorem mem_terminalSet_iff {V : Type*} {k : ℕ} {T : Fin k → V} {v : V} :
    v ∈ terminalSet T ↔ ∃ i : Fin k, T i = v := Iff.rfl

/-- Every labeled terminal `T i` belongs to `terminalSet T`. -/
@[simp]
theorem terminal_mem_terminalSet {V : Type*} {k : ℕ} (T : Fin k → V) (i : Fin k) :
    T i ∈ terminalSet T := ⟨i, rfl⟩

/-- Membership characterization of `nonterminalSet`. -/
@[simp]
theorem mem_nonterminalSet_iff {V : Type*} {k : ℕ} {T : Fin k → V} {v : V} :
    v ∈ nonterminalSet T ↔ v ∉ terminalSet T := Iff.rfl

/-- Two terminal labelings with equal terminal sets have equal non-terminal sets. -/
theorem nonterminalSet_congr {V : Type*} {k₁ k₂ : ℕ} {T₁ : Fin k₁ → V} {T₂ : Fin k₂ → V}
    (h : terminalSet T₁ = terminalSet T₂) : nonterminalSet T₁ = nonterminalSet T₂ :=
  congrArg Compl.compl h

/-- Extending a terminal labeling `T` by a new `(k + 1)`-th terminal `v` adds `v` to the terminal
set (`fopathwidth.tex:522–524`). -/
theorem terminalSet_snoc {V : Type*} {k : ℕ} (T : Fin k → V) (v : V) :
    terminalSet (Fin.snoc T v) = insert v (terminalSet T) := by
  ext x
  simp only [mem_terminalSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

/-- Total number of quantifiers occurring in a first-order bounded formula. -/
@[expose]
def quantifierCount {L : Language} {α : Type*} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => quantifierCount φ + quantifierCount ψ
  | _, .all φ => quantifierCount φ + 1

/-- `falsum` has zero quantifiers. -/
@[simp]
theorem quantifierCount_falsum {L : Language} {α : Type*} {n : ℕ} :
    quantifierCount (.falsum : L.BoundedFormula α n) = 0 := rfl

/-- Atomic equality has zero quantifiers. -/
@[simp]
theorem quantifierCount_equal {L : Language} {α : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) : quantifierCount (t₁.bdEqual t₂) = 0 := rfl

/-- Atomic relation application has zero quantifiers. -/
@[simp]
theorem quantifierCount_rel {L : Language} {α : Type*} {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : quantifierCount (BoundedFormula.rel R ts) = 0 := rfl

/-- Quantifier count of an implication is the sum of the quantifier counts. -/
@[simp]
theorem quantifierCount_imp {L : Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ.imp ψ) = quantifierCount φ + quantifierCount ψ := rfl

/-- Universal quantification adds one to the quantifier count. -/
@[simp]
theorem quantifierCount_all {L : Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.all = quantifierCount φ + 1 := rfl

/-- Negation preserves quantifier count. -/
@[simp]
theorem quantifierCount_not {L : Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : quantifierCount φ.not = quantifierCount φ := by
  change quantifierCount φ + 0 = quantifierCount φ
  omega

/-- Disjunction adds quantifier counts. -/
@[simp]
theorem quantifierCount_sup {L : Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    quantifierCount (φ ⊔ ψ) = quantifierCount φ + quantifierCount ψ := by
  change quantifierCount φ.not + quantifierCount ψ = quantifierCount φ + quantifierCount ψ
  simp

/-- Existential quantification adds one to the quantifier count. -/
@[simp]
theorem quantifierCount_ex {L : Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    quantifierCount φ.ex = quantifierCount φ + 1 := by
  change quantifierCount φ.not.all.not = quantifierCount φ + 1
  simp

/-- Weakening the bound-variable context preserves `quantifierCount`. -/
@[simp]
theorem quantifierCount_castLE {L : Language} {α : Type*} :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m),
      quantifierCount (φ.castLE h) = quantifierCount φ
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, h, .imp φ ψ => by
    change quantifierCount (φ.castLE h) + quantifierCount (ψ.castLE h) =
      quantifierCount φ + quantifierCount ψ
    rw [quantifierCount_castLE h φ, quantifierCount_castLE h ψ]
  | _, _, h, .all φ => by
    change quantifierCount (φ.castLE (Nat.succ_le_succ h)) + 1 = quantifierCount φ + 1
    rw [quantifierCount_castLE (Nat.succ_le_succ h) φ]

/-- Weakening the bound-variable context preserves `quantifierRank`. -/
theorem quantifierRank_castLE {L : Language} {α : Type*} :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m),
      quantifierRank (φ.castLE h) = quantifierRank φ
  | _, _, _, .falsum => by
    change quantifierRank (.falsum : L.BoundedFormula α _) =
      quantifierRank (.falsum : L.BoundedFormula α _)
    rw [quantifierRank_falsum, quantifierRank_falsum]
  | _, _, h, .equal t₁ t₂ => by
    exact (quantifierRank_equal _ _).trans (quantifierRank_equal t₁ t₂).symm
  | _, _, h, .rel R ts => by
    change quantifierRank (BoundedFormula.rel R _) = quantifierRank (BoundedFormula.rel R ts)
    rw [quantifierRank_rel, quantifierRank_rel]
  | _, _, h, .imp φ ψ => by
    change quantifierRank ((φ.castLE h).imp (ψ.castLE h)) = quantifierRank (φ.imp ψ)
    rw [quantifierRank_imp, quantifierRank_imp,
      quantifierRank_castLE h φ, quantifierRank_castLE h ψ]
  | _, _, h, .all φ => by
    change quantifierRank (φ.castLE (Nat.succ_le_succ h)).all = quantifierRank φ.all
    rw [quantifierRank_all, quantifierRank_all, quantifierRank_castLE (Nat.succ_le_succ h) φ]

/-- The quantifier rank (nesting depth) of every formula is at most its total quantifier count. -/
theorem quantifierRank_le_quantifierCount {L : Language} {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), quantifierRank φ ≤ quantifierCount φ
  | _, .falsum => by simp [quantifierRank_falsum]
  | _, .equal _ _ => by simp [quantifierRank_equal]
  | _, .rel _ _ => by simp [quantifierRank_rel]
  | _, .imp φ ψ => by
    rw [quantifierRank_imp, quantifierCount_imp]
    have h₁ := quantifierRank_le_quantifierCount φ
    have h₂ := quantifierRank_le_quantifierCount ψ
    omega
  | _, .all φ => by
    rw [quantifierRank_all, quantifierCount_all]
    exact Nat.succ_le_succ (quantifierRank_le_quantifierCount φ)

/-- First-order satisfaction `G, 𝒯 ⊨ φ` of a graph formula `φ` referring to `k` terminal
constants on a `k`-terminal simple graph `(G, T)` (`fopathwidth.tex:501–526`). -/
def models {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (φ : Language.graph.BoundedFormula Empty k) : Prop :=
  @BoundedFormula.Realize Language.graph V G.structure Empty k φ Empty.elim T

/-- First-order satisfaction `G ⊨ φ` of a closed graph sentence `φ : Language.graph.Sentence` on
an unlabeled simple graph `G`. -/
def modelsSentence {V : Type*} (G : _root_.SimpleGraph V) (φ : Language.graph.Sentence) : Prop :=
  models G Fin.elim0 φ

/-- `modelsSentence G φ` coincides with Mathlib's `Sentence.Realize` on `G.structure`. -/
theorem modelsSentence_iff_realize {V : Type*} (G : _root_.SimpleGraph V)
    (φ : Language.graph.Sentence) :
    modelsSentence G φ ↔ @Sentence.Realize Language.graph V G.structure φ := by
  let _ : Language.graph.Structure V := G.structure
  change BoundedFormula.Realize φ (Empty.elim : Empty → V) (Fin.elim0 : Fin 0 → V) ↔
    BoundedFormula.Realize φ (default : Empty → V) (default : Fin 0 → V)
  have h1 : (Empty.elim : Empty → V) = default := funext fun e ↦ e.elim
  have h2 : (Fin.elim0 : Fin 0 → V) = default := funext fun i ↦ i.elim0
  rw [h1, h2]

/-- `models G Fin.elim0 φ` agrees with `modelsSentence G φ`. -/
theorem modelsSentence_iff_models {V : Type*} (G : _root_.SimpleGraph V)
    (φ : Language.graph.Sentence) :
    modelsSentence G φ ↔ models G Fin.elim0 φ := Iff.rfl

/-- `falsum` is never satisfied. -/
@[simp]
theorem models_falsum {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V) :
    ¬ models G T .falsum :=
  fun h ↦ h

/-- Equality clause for raw `BoundedFormula.equal`. -/
@[simp]
theorem models_equal_raw {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (i j : Fin k) :
    models G T (BoundedFormula.equal (.var (.inr i)) (.var (.inr j))) ↔ T i = T j :=
  Iff.rfl

/-- Semantic clause 1 (`fopathwidth.tex:509–510`): `G, 𝒯 ⊨ (ℓ_i = ℓ_j) ↔ 𝒯(i) = 𝒯(j)`. -/
@[simp]
theorem models_equal {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (i j : Fin k) :
    models G T ((Term.var (.inr i)).bdEqual (Term.var (.inr j))) ↔ T i = T j := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Semantic clause 2 (`fopathwidth.tex:512–513`): `G, 𝒯 ⊨ (ℓ_i ~ ℓ_j) ↔ G.Adj (𝒯 i) (𝒯 j)`. -/
@[simp]
theorem models_adj {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (i j : Fin k) :
    models G T (Language.adj.boundedFormula₂ (.var (.inr i)) (.var (.inr j))) ↔
      G.Adj (T i) (T j) := by
  let _ : Language.graph.Structure V := G.structure
  change G.Adj (T i) (T j) ↔ G.Adj (T i) (T j)
  exact Iff.rfl

/-- Semantic clause 3 (`fopathwidth.tex:515–516`): `G, 𝒯 ⊨ ¬ψ ↔ ¬ (G, 𝒯 ⊨ ψ)`. -/
@[simp]
theorem models_not {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (ψ : Language.graph.BoundedFormula Empty k) :
    models G T ψ.not ↔ ¬ models G T ψ := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Implication clause for `models`. -/
@[simp]
theorem models_imp {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (ψ₁ ψ₂ : Language.graph.BoundedFormula Empty k) :
    models G T (ψ₁.imp ψ₂) ↔ (models G T ψ₁ → models G T ψ₂) := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Semantic clause 4 (`fopathwidth.tex:518–519`): `G, 𝒯 ⊨ (ψ₁ ∨ ψ₂) ↔ G ⊨ ψ₁ ∨ G ⊨ ψ₂`. -/
@[simp]
theorem models_sup {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (ψ₁ ψ₂ : Language.graph.BoundedFormula Empty k) :
    models G T (ψ₁ ⊔ ψ₂) ↔ models G T ψ₁ ∨ models G T ψ₂ := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Semantic clause 5 (`fopathwidth.tex:521–525`): `G, 𝒯 ⊨ ∃ x. ψ ↔ ∃ v, G, snoc 𝒯 v ⊨ ψ`. -/
theorem models_ex {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (ψ : Language.graph.BoundedFormula Empty (k + 1)) :
    models G T ψ.ex ↔ ∃ v : V, models G (Fin.snoc T v) ψ := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Universal quantification semantics (`fopathwidth.tex:528–531`):
`G, 𝒯 ⊨ ∀ x. ψ ↔ ∀ v, G, snoc 𝒯 v ⊨ ψ`. -/
theorem models_all {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (ψ : Language.graph.BoundedFormula Empty (k + 1)) :
    models G T ψ.all ↔ ∀ v : V, models G (Fin.snoc T v) ψ := by
  let _ : Language.graph.Structure V := G.structure
  simp [models]

/-- Every term in `Language.graph.Term (Empty ⊕ Fin k)` is a bound terminal variable `.inr i`. -/
theorem eq_var_inr {k : ℕ} (t : Language.graph.Term (Empty ⊕ Fin k)) :
    ∃ i : Fin k, t = .var (.inr i) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact nomatch f

/-- Lifting bound variables via `BoundedFormula.liftAt` preserves `quantifierCount`. -/
@[simp]
theorem quantifierCount_liftAt {L : Language} {α : Type*} :
    ∀ {n : ℕ} (n' m : ℕ) (φ : L.BoundedFormula α n),
      quantifierCount (φ.liftAt n' m) = quantifierCount φ
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, n', m, .imp φ ψ => by
    change quantifierCount (φ.liftAt n' m) + quantifierCount (ψ.liftAt n' m) =
      quantifierCount φ + quantifierCount ψ
    rw [quantifierCount_liftAt n' m φ, quantifierCount_liftAt n' m ψ]
  | _, n', m, .all φ => by
    change quantifierCount ((φ.liftAt n' m).castLE _) + 1 = quantifierCount φ + 1
    rw [quantifierCount_castLE, quantifierCount_liftAt n' m φ]

/-- Lifting bound variables via `BoundedFormula.liftAt` preserves `quantifierRank`. -/
@[simp]
theorem quantifierRank_liftAt {L : Language} {α : Type*} :
    ∀ {n : ℕ} (n' m : ℕ) (φ : L.BoundedFormula α n),
      quantifierRank (φ.liftAt n' m) = quantifierRank φ
  | _, _, _, .falsum => by
    change quantifierRank (.falsum : L.BoundedFormula α _) =
      quantifierRank (.falsum : L.BoundedFormula α _)
    rw [quantifierRank_falsum, quantifierRank_falsum]
  | _, _, _, .equal t₁ t₂ => by
    exact (quantifierRank_equal _ _).trans (quantifierRank_equal t₁ t₂).symm
  | _, _, _, .rel R ts => by
    change quantifierRank (BoundedFormula.rel R _) = quantifierRank (BoundedFormula.rel R ts)
    rw [quantifierRank_rel, quantifierRank_rel]
  | _, n', m, .imp φ ψ => by
    change quantifierRank ((φ.liftAt n' m).imp (ψ.liftAt n' m)) = quantifierRank (φ.imp ψ)
    rw [quantifierRank_imp, quantifierRank_imp,
      quantifierRank_liftAt n' m φ, quantifierRank_liftAt n' m ψ]
  | _, n', m, .all φ => by
    change quantifierRank ((φ.liftAt n' m).castLE _).all = quantifierRank φ.all
    rw [quantifierRank_all, quantifierRank_all, quantifierRank_castLE,
      quantifierRank_liftAt n' m φ]

/-- View a closed sentence `φ : L.Sentence` as a `k`-terminal formula making no reference to any
of the `k` terminal labels (`fopathwidth.tex:1522–1524, 1614`). -/
def liftSentence {L : Language} (k : ℕ) (φ : L.Sentence) : L.BoundedFormula Empty k :=
  (φ.liftAt k 0).castLE (Nat.zero_add k).le

/-- `liftSentence k` preserves `quantifierRank`. -/
@[simp]
theorem quantifierRank_liftSentence {L : Language} (k : ℕ) (φ : L.Sentence) :
    quantifierRank (liftSentence k φ) = quantifierRank φ := by
  simp [liftSentence]

/-- `liftSentence k` preserves `quantifierCount`. -/
@[simp]
theorem quantifierCount_liftSentence {L : Language} (k : ℕ) (φ : L.Sentence) :
    quantifierCount (liftSentence k φ) = quantifierCount φ := by
  simp [liftSentence]

/-- Adding `n'` unused trailing terminal labels via `BoundedFormula.liftAt n' m` leaves
satisfaction unchanged (`fopathwidth.tex:1522–1524`). -/
theorem models_liftAt_iff {V : Type*} (G : _root_.SimpleGraph V) {m n' : ℕ}
    (T : Fin (m + n') → V) (φ : Language.graph.BoundedFormula Empty m) :
    models G T (φ.liftAt n' m) ↔ models G (fun i : Fin m ↦ T (Fin.castAdd n' i)) φ := by
  let _ : Language.graph.Structure V := G.structure
  change (φ.liftAt n' m).Realize Empty.elim T ↔ _
  rw [BoundedFormula.realize_liftAt (le_refl m)]
  have heq : (T ∘ fun i : Fin m ↦ if i.val < m then Fin.castAdd n' i else Fin.addNat i n') =
      (fun i : Fin m ↦ T (Fin.castAdd n' i)) := by
    funext i
    simp
  rw [heq]
  exact Iff.rfl

/-- Adding arbitrary terminal labels to an unlabeled graph preserves satisfaction of every closed
FO sentence (`fopathwidth.tex:1522–1524, 1614`). -/
theorem models_liftSentence_iff {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (φ : Language.graph.Sentence) :
    models G T (liftSentence k φ) ↔ modelsSentence G φ := by
  let _ : Language.graph.Structure V := G.structure
  change BoundedFormula.Realize ((φ.liftAt k 0).castLE (Nat.zero_add k).le)
      (Empty.elim : Empty → V) T ↔
    BoundedFormula.Realize φ (Empty.elim : Empty → V) (Fin.elim0 : Fin 0 → V)
  rw [BoundedFormula.realize_castLE_of_eq (Nat.zero_add k),
    BoundedFormula.realize_liftAt (le_refl 0)]
  have heq : ((T ∘ Fin.cast (Nat.zero_add k)) ∘
      fun i : Fin 0 ↦ if i.val < 0 then Fin.castAdd k i else Fin.addNat i k) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  rw [heq]

/-- Quantifier-free formulas depend solely on terminal equality and terminal adjacency. -/
theorem models_iff_of_quantifierRank_zero {V₁ V₂ : Type*}
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} {k : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    (heq : ∀ i j : Fin k, T₁ i = T₁ j ↔ T₂ i = T₂ j)
    (hadj : ∀ i j : Fin k, G₁.Adj (T₁ i) (T₁ j) ↔ G₂.Adj (T₂ i) (T₂ j))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ = 0) :
    models G₁ T₁ φ ↔ models G₂ T₂ φ := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := eq_var_inr t₁
    obtain ⟨j, rfl⟩ := eq_var_inr t₂
    exact heq i j
  | @rel _ l R ts =>
    cases R
    obtain ⟨i, hi⟩ := eq_var_inr (ts 0)
    obtain ⟨j, hj⟩ := eq_var_inr (ts 1)
    let _ : Language.graph.Structure V₁ := G₁.structure
    let _ : Language.graph.Structure V₂ := G₂.structure
    change G₁.Adj (Term.realize (Sum.elim Empty.elim T₁) (ts 0))
        (Term.realize (Sum.elim Empty.elim T₁) (ts 1)) ↔
      G₂.Adj (Term.realize (Sum.elim Empty.elim T₂) (ts 0))
        (Term.realize (Sum.elim Empty.elim T₂) (ts 1))
    rw [hi, hj]
    exact hadj i j
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [quantifierRank_imp, Nat.max_eq_zero_iff] at hφ
    rw [models_imp, models_imp, ih₁ heq hadj hφ.1, ih₂ heq hadj hφ.2]
  | all ψ =>
    rw [quantifierRank_all] at hφ
    omega

/-- Any two simple graphs agree on every quantifier-free closed FO sentence (`k = 0`). -/
theorem modelsSentence_iff_of_quantifierRank_zero {V₁ V₂ : Type*}
    (G₁ : _root_.SimpleGraph V₁) (G₂ : _root_.SimpleGraph V₂)
    {φ : Language.graph.Sentence} (hφ : quantifierRank φ = 0) :
    modelsSentence G₁ φ ↔ modelsSentence G₂ φ :=
  models_iff_of_quantifierRank_zero (fun i ↦ i.elim0) (fun i ↦ i.elim0) hφ

/-! ### Terminal-respecting isomorphisms (`fopathwidth.tex:539–553`) -/

/-- A graph isomorphism `f : G₁ ≃g G₂` is *terminal-respecting* if `f (T₁ i) = T₂ i` for every
`i : Fin k` (Definition, `fopathwidth.tex:539–544`). -/
@[expose]
def IsTerminalIso {V₁ V₂ : Type*} (G₁ : _root_.SimpleGraph V₁) {k : ℕ} (T₁ : Fin k → V₁)
    (G₂ : _root_.SimpleGraph V₂) (T₂ : Fin k → V₂) (f : G₁ ≃g G₂) : Prop :=
  ∀ i : Fin k, f (T₁ i) = T₂ i

/-- The identity graph isomorphism is terminal-respecting. -/
theorem IsTerminalIso.refl {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V) :
    IsTerminalIso G T G T _root_.SimpleGraph.Iso.refl :=
  fun _ ↦ rfl

/-- The inverse of a terminal-respecting isomorphism is terminal-respecting. -/
theorem IsTerminalIso.symm {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {f : G₁ ≃g G₂} (hf : IsTerminalIso G₁ T₁ G₂ T₂ f) :
    IsTerminalIso G₂ T₂ G₁ T₁ f.symm :=
  fun i ↦ by rw [← hf i, f.symm_apply_apply]

/-- Composition of terminal-respecting isomorphisms is terminal-respecting. -/
theorem IsTerminalIso.trans {V₁ V₂ V₃ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {G₃ : _root_.SimpleGraph V₃} {k : ℕ}
    {T₁ : Fin k → V₁} {T₂ : Fin k → V₂} {T₃ : Fin k → V₃}
    {f : G₁ ≃g G₂} {g : G₂ ≃g G₃}
    (hf : IsTerminalIso G₁ T₁ G₂ T₂ f) (hg : IsTerminalIso G₂ T₂ G₃ T₃ g) :
    IsTerminalIso G₁ T₁ G₃ T₃ (f.trans g) :=
  fun i ↦ by simp [hf i, hg i]

/-- A terminal-respecting isomorphism maps `snoc T₁ v` to `snoc T₂ (f v)`. -/
theorem IsTerminalIso.snoc {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {f : G₁ ≃g G₂} (hf : IsTerminalIso G₁ T₁ G₂ T₂ f) (v : V₁) :
    IsTerminalIso G₁ (Fin.snoc T₁ v) G₂ (Fin.snoc T₂ (f v)) f :=
  Fin.lastCases (by simp) fun i ↦ by simp [hf i]

/-- A terminal-respecting isomorphism preserves membership in `terminalSet`. -/
theorem IsTerminalIso.map_mem_terminalSet_iff {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    {f : G₁ ≃g G₂} (hf : IsTerminalIso G₁ T₁ G₂ T₂ f) {v : V₁} :
    f v ∈ terminalSet T₂ ↔ v ∈ terminalSet T₁ := by
  simp only [mem_terminalSet_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, f.injective (by rw [hf i, hi])⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, hf i]⟩⟩

/-- **Lemma (, `fopathwidth.tex:550–553`)**: Terminal-respecting isomorphic
`k`-terminal graphs satisfy the exact same first-order formulas. -/
theorem models_iff_of_isTerminalIso {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} {k : ℕ} {T₁ : Fin k → V₁} {T₂ : Fin k → V₂}
    (f : G₁ ≃g G₂) (hf : IsTerminalIso G₁ T₁ G₂ T₂ f)
    (φ : Language.graph.BoundedFormula Empty k) :
    models G₁ T₁ φ ↔ models G₂ T₂ φ := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := eq_var_inr t₁
    obtain ⟨j, rfl⟩ := eq_var_inr t₂
    change (T₁ i = T₁ j) ↔ (T₂ i = T₂ j)
    rw [← hf i, ← hf j]
    exact f.injective.eq_iff.symm
  | @rel _ l R ts =>
    cases R
    obtain ⟨i, hi⟩ := eq_var_inr (ts 0)
    obtain ⟨j, hj⟩ := eq_var_inr (ts 1)
    let _ : Language.graph.Structure V₁ := G₁.structure
    let _ : Language.graph.Structure V₂ := G₂.structure
    change G₁.Adj (Term.realize (Sum.elim Empty.elim T₁) (ts 0))
        (Term.realize (Sum.elim Empty.elim T₁) (ts 1)) ↔
      G₂.Adj (Term.realize (Sum.elim Empty.elim T₂) (ts 0))
        (Term.realize (Sum.elim Empty.elim T₂) (ts 1))
    rw [hi, hj]
    change G₁.Adj (T₁ i) (T₁ j) ↔ G₂.Adj (T₂ i) (T₂ j)
    rw [← hf i, ← hf j, f.map_adj_iff]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [models_imp, models_imp, ih₁ hf, ih₂ hf]
  | all ψ ih =>
    rw [models_all, models_all]
    refine ⟨fun h w ↦ ?_, fun h v ↦ (ih (hf.snoc v)).mpr (h (f v))⟩
    have hv := (ih (hf.snoc (f.symm w))).mp (h (f.symm w))
    rwa [f.apply_symm_apply] at hv

/-- Isomorphic simple graphs satisfy the exact same closed first-order sentences. -/
theorem modelsSentence_iff_of_iso {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} (f : G₁ ≃g G₂) (φ : Language.graph.Sentence) :
    modelsSentence G₁ φ ↔ modelsSentence G₂ φ :=
  models_iff_of_isTerminalIso f (fun i ↦ i.elim0) φ

/-! ### Section 3.1: Identical parts (`fopathwidth.tex:580–661`) -/

/-- **Definition (, `fopathwidth.tex:591–596`)**: Two disjoint subsets `C₁, C₂` of
a `k`-terminal graph `(G, T)` are *identical* if some terminal-respecting automorphism of `G` maps
`C₁` into `C₂`, `C₂` into `C₁`, and fixes every vertex outside `C₁ ∪ C₂`. -/
@[expose] def AreIdenticalSets {V : Type*} (G : _root_.SimpleGraph V) {k : ℕ} (T : Fin k → V)
    (C₁ C₂ : Set V) : Prop :=
  Disjoint C₁ C₂ ∧ ∃ f : G ≃g G, IsTerminalIso G T G T f ∧
    (∀ x ∈ C₁, f x ∈ C₂) ∧ (∀ x ∈ C₂, f x ∈ C₁) ∧ ∀ x, x ∉ C₁ ∪ C₂ → f x = x

/-- Symmetry of `AreIdenticalSets`. -/
theorem AreIdenticalSets.symm {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ} {T : Fin k → V}
    {C₁ C₂ : Set V} (h : AreIdenticalSets G T C₁ C₂) : AreIdenticalSets G T C₂ C₁ := by
  obtain ⟨hdisj, f, hT, h12, h21, hfix⟩ := h
  exact ⟨hdisj.symm, f, hT, h21, h12, fun x hx ↦ hfix x (Set.union_comm C₁ C₂ ▸ hx)⟩

/-- First prose observation (`fopathwidth.tex:598–601`): if `C₁` and `C₂` are identical in
`(G, T)`, then `(C₁ ∪ C₂) ∩ T = ∅`. -/
theorem AreIdenticalSets.disjoint_terminalSet {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {C₁ C₂ : Set V} (h : AreIdenticalSets G T C₁ C₂) :
    Disjoint (C₁ ∪ C₂) (terminalSet T) := by
  obtain ⟨hdisj, f, hT, h12, h21, _⟩ := h
  rw [Set.disjoint_left]
  rintro x (hx1 | hx2) ⟨i, rfl⟩
  · have hx2 : T i ∈ C₂ := hT i ▸ h12 (T i) hx1
    exact Set.disjoint_left.mp hdisj hx1 hx2
  · have hx1 : T i ∈ C₁ := hT i ▸ h21 (T i) hx2
    exact Set.disjoint_left.mp hdisj hx1 hx2

/-- Second prose observation (`fopathwidth.tex:601–604`): on pairwise disjoint subsets, being
identical is transitive (`C₁` identical to `C₂` and `C₂` identical to `C₃` implies `C₁` identical
to `C₃`). -/
theorem AreIdenticalSets.trans_of_disjoint {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {C₁ C₂ C₃ : Set V} (h13 : Disjoint C₁ C₃)
    (h12 : AreIdenticalSets G T C₁ C₂) (h23 : AreIdenticalSets G T C₂ C₃) :
    AreIdenticalSets G T C₁ C₃ := by
  obtain ⟨hd12, f, hfT, hf12, hf21, hffix⟩ := h12
  obtain ⟨hd23, g, hgT, hg23, hg32, hgfix⟩ := h23
  have hf_symm_fix {x : V} (hx : x ∉ C₁ ∪ C₂) : f.symm x = x :=
    f.injective (by rw [f.apply_symm_apply, hffix x hx])
  have hf_symm21 {x : V} (hx : x ∈ C₂) : f.symm x ∈ C₁ := by
    by_cases h1 : f.symm x ∈ C₁
    · exact h1
    · by_cases h2 : f.symm x ∈ C₂
      · exact absurd (f.apply_symm_apply x ▸ hf21 _ h2) (Set.disjoint_right.mp hd12 hx)
      · have heq : f (f.symm x) = f.symm x := hffix _ fun hu ↦ hu.elim h1 h2
        rw [f.apply_symm_apply] at heq
        exact absurd (heq ▸ hx) h2
  refine ⟨h13, f.trans (g.trans f.symm), hfT.trans (hgT.trans hfT.symm), ?_, ?_, ?_⟩
  · intro x hx
    have hx2 : f x ∈ C₂ := hf12 x hx
    have hx3 : g (f x) ∈ C₃ := hg23 (f x) hx2
    have hnot12 : g (f x) ∉ C₁ ∪ C₂ := fun hu ↦
      hu.elim (fun h1 ↦ Set.disjoint_left.mp h13 h1 hx3)
        (fun h2 ↦ Set.disjoint_left.mp hd23 h2 hx3)
    change f.symm (g (f x)) ∈ C₃
    rwa [hf_symm_fix hnot12]
  · intro x hx
    have hnot12 : x ∉ C₁ ∪ C₂ := fun hu ↦
      hu.elim (fun h1 ↦ Set.disjoint_left.mp h13 h1 hx)
        (fun h2 ↦ Set.disjoint_left.mp hd23 h2 hx)
    change f.symm (g (f x)) ∈ C₁
    rw [hffix x hnot12]
    exact hf_symm21 (hg32 x hx)
  · intro x hx
    change f.symm (g (f x)) = x
    by_cases hx2 : x ∈ C₂
    · have hx1 : f x ∈ C₁ := hf21 x hx2
      have hnot23 : f x ∉ C₂ ∪ C₃ := fun hu ↦
        hu.elim (fun h2 ↦ Set.disjoint_left.mp hd12 hx1 h2)
          (fun h3 ↦ Set.disjoint_left.mp h13 hx1 h3)
      rw [hgfix (f x) hnot23, f.symm_apply_apply]
    · have hnot12 : x ∉ C₁ ∪ C₂ := fun hu ↦
        hu.elim (fun h1 ↦ hx (Or.inl h1)) hx2
      have hnot23 : x ∉ C₂ ∪ C₃ := fun hu ↦
        hu.elim hx2 (fun h3 ↦ hx (Or.inr h3))
      rw [hffix x hnot12, hgfix x hnot23, hf_symm_fix hnot12]

/-- Adding a new terminal `v ∉ C₁ ∪ C₂` preserves `AreIdenticalSets G T C₁ C₂`. -/
theorem AreIdenticalSets.snoc_of_notMem {V : Type*} {G : _root_.SimpleGraph V} {k : ℕ}
    {T : Fin k → V} {C₁ C₂ : Set V} (h : AreIdenticalSets G T C₁ C₂) {v : V}
    (hv : v ∉ C₁ ∪ C₂) : AreIdenticalSets G (Fin.snoc T v) C₁ C₂ := by
  obtain ⟨hdisj, f, hfT, h12, h21, hfix⟩ := h
  refine ⟨hdisj, f, ?_, h12, h21, hfix⟩
  simpa only [hfix v hv] using hfT.snoc v

/-- Restrict a terminal labeling `T : Fin k → V` to `↥Cᶜ` when `C` contains no terminals. -/
@[expose]
def restrictTerminals {V : Type*} {k : ℕ} (T : Fin k → V) {C : Set V}
    (hC : Disjoint C (terminalSet T)) (i : Fin k) : (Cᶜ : Set V) :=
  ⟨T i, fun hmem ↦ Set.disjoint_left.mp hC hmem (terminal_mem_terminalSet T i)⟩

/-- Underlying vertex of `restrictTerminals T hC i`. -/
@[simp]
theorem restrictTerminals_val {V : Type*} {k : ℕ} (T : Fin k → V) {C : Set V}
    (hC : Disjoint C (terminalSet T)) (i : Fin k) :
    (restrictTerminals T hC i).val = T i := rfl

/-- Strengthened inductive form of  handling `q = 0` as well. -/
private lemma models_induce_compl_iff_aux {V : Type*} (G : _root_.SimpleGraph V) :
    ∀ (q k : ℕ) (T : Fin k → V) (C : Fin (q + 1) → Set V)
      (hC0 : Disjoint (C 0) (terminalSet T))
      (_hpair : ∀ a b : Fin (q + 1), a ≠ b → AreIdenticalSets G T (C a) (C b))
      (φ : Language.graph.BoundedFormula Empty k),
      quantifierRank φ ≤ q →
      (models G T φ ↔ models (G.induce (C 0)ᶜ) (restrictTerminals T hC0) φ) := by
  intro q k T C hC0 hpair φ hφ
  induction φ generalizing q with
  | falsum => simp
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := eq_var_inr t₁
    obtain ⟨j, rfl⟩ := eq_var_inr t₂
    change (T i = T j) ↔ (restrictTerminals T hC0 i = restrictTerminals T hC0 j)
    exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  | @rel _ l R ts =>
    exact models_iff_of_quantifierRank_zero (G₁ := G) (G₂ := G.induce (C 0)ᶜ)
      (T₁ := T) (T₂ := restrictTerminals T hC0)
      (fun _ _ ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩)
      (fun _ _ ↦ Iff.rfl) (quantifierRank_rel R ts)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [quantifierRank_imp] at hφ
    rw [models_imp, models_imp,
      ih₁ q T C hC0 hpair ((le_max_left _ _).trans hφ),
      ih₂ q T C hC0 hpair ((le_max_right _ _).trans hφ)]
  | @all k ψ ih =>
    rw [quantifierRank_all] at hφ
    cases q with
    | zero => omega
    | succ q' =>
      have hψ : quantifierRank ψ ≤ q' := by omega
      have hnotC0_iff : ∀ (v : V) (hv : v ∉ C 0),
          models G (Fin.snoc T v) ψ ↔
            models (G.induce (C 0)ᶜ) (Fin.snoc (restrictTerminals T hC0) ⟨v, hv⟩) ψ := by
        classical
        intro v hv
        have hC0' : Disjoint (C 0) (terminalSet (Fin.snoc T v)) := by
          rw [terminalSet_snoc]
          exact Set.disjoint_insert_right.mpr ⟨hv, hC0⟩
        have hex_skip : ∃ skip : Fin (q' + 1), ∀ j : Fin (q' + 1), j ≠ skip → v ∉ C j.succ := by
          by_cases hex : ∃ s : Fin (q' + 1), v ∈ C s.succ
          · obtain ⟨s, hs⟩ := hex
            refine ⟨s, fun j hjs hvj ↦ ?_⟩
            have hdisj := (hpair j.succ s.succ (fun h ↦ hjs (Fin.succ_inj.mp h))).1
            exact Set.disjoint_left.mp hdisj hvj hs
          · push Not at hex
            exact ⟨0, fun j _ ↦ hex j⟩
        obtain ⟨skip, hskip⟩ := hex_skip
        let emb : Fin (q' + 1) → Fin (q' + 2) :=
          Fin.cases 0 (fun j : Fin q' ↦ (skip.succAbove j).succ)
        have hemb_inj : Function.Injective emb := by
          intro a b
          refine Fin.cases ?_ (fun ia ↦ ?_) a
          · refine Fin.cases (fun _ ↦ rfl) (fun ib h ↦ absurd h (Fin.succ_ne_zero _).symm) b
          · refine Fin.cases (fun h ↦ absurd h (Fin.succ_ne_zero _)) (fun ib h ↦ ?_) b
            exact congrArg Fin.succ (skip.succAbove_right_injective (Fin.succ_inj.mp h))
        let C' : Fin (q' + 1) → Set V := fun a ↦ C (emb a)
        have hv_not : ∀ a : Fin (q' + 1), v ∉ C' a :=
          Fin.cases hv fun j ↦ hskip (skip.succAbove j) (Fin.succAbove_ne skip j)
        have hpair' : ∀ a b : Fin (q' + 1), a ≠ b →
            AreIdenticalSets G (Fin.snoc T v) (C' a) (C' b) := fun a b hab ↦
          (hpair (emb a) (emb b) (hemb_inj.ne hab)).snoc_of_notMem
            (fun hu ↦ hu.elim (hv_not a) (hv_not b))
        have hres_eq : restrictTerminals (Fin.snoc T v) hC0' =
            Fin.snoc (restrictTerminals T hC0) ⟨v, hv⟩ := by
          funext i
          apply Subtype.ext
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        have hih := ih q' (Fin.snoc T v) C' hC0' hpair' hψ
        change models G (Fin.snoc T v) ψ ↔
          models (G.induce (C 0)ᶜ) (restrictTerminals (Fin.snoc T v) hC0') ψ at hih
        rwa [hres_eq] at hih
      rw [models_all, models_all]
      constructor
      · rintro h ⟨v, hv⟩
        exact (hnotC0_iff v hv).mp (h v)
      · intro h v
        by_cases hv : v ∈ C 0
        · have h01 : (0 : Fin (q' + 2)) ≠ ⟨1, by omega⟩ := by simp
          obtain ⟨hdisj01, f, hfT, hf01, _, _⟩ := hpair 0 ⟨1, by omega⟩ h01
          have hfv_mem : f v ∈ C ⟨1, by omega⟩ := hf01 v hv
          have hfv_not : f v ∉ C 0 := Set.disjoint_right.mp hdisj01 hfv_mem
          have hiso := models_iff_of_isTerminalIso f (hfT.snoc v) ψ
          exact hiso.mpr ((hnotC0_iff (f v) hfv_not).mpr (h ⟨f v, hfv_not⟩))
        · exact (hnotC0_iff v hv).mpr (h ⟨v, hv⟩)

/-- **Lemma (, `fopathwidth.tex:606–611`)**: If `C : Fin (q + 1) → Set V`
(`1 ≤ q`) are `q + 1` pairwise identical subsets of a `k`-terminal graph `(G, T)`, then deleting
`C 0` leaves satisfaction unchanged for every FO formula of quantifier rank at most `q`. -/
theorem models_induce_compl_iff_of_pairwise_identical {V : Type*} (G : _root_.SimpleGraph V)
    {q k : ℕ} (hq : 1 ≤ q) (T : Fin k → V) (C : Fin (q + 1) → Set V)
    (hpair : ∀ a b : Fin (q + 1), a ≠ b → AreIdenticalSets G T (C a) (C b))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ ≤ q) :
    models G T φ ↔
      models (G.induce (C 0)ᶜ)
        (fun i ↦ ⟨T i, fun hm ↦ Set.disjoint_left.mp
          (Disjoint.mono_left Set.subset_union_left
            (hpair 0 ⟨1, by omega⟩ (by simp)).disjoint_terminalSet)
          hm (terminal_mem_terminalSet T i)⟩)
        φ :=
  models_induce_compl_iff_aux G q k T C
    (Disjoint.mono_left Set.subset_union_left
      (hpair 0 ⟨1, by omega⟩ (by simp)).disjoint_terminalSet)
    hpair φ hφ

/-- Version of `models_induce_compl_iff_of_pairwise_identical` valid for all `q : ℕ` (including
`q = 0`) when `Disjoint (C 0) (terminalSet T)` is supplied explicitly. -/
theorem models_induce_compl_iff_of_pairwise_identical' {V : Type*} {G : _root_.SimpleGraph V}
    {q k : ℕ} {T : Fin k → V} {C : Fin (q + 1) → Set V}
    (hC0 : Disjoint (C 0) (terminalSet T))
    (hpair : ∀ a b : Fin (q + 1), a ≠ b → AreIdenticalSets G T (C a) (C b))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ ≤ q) :
    models G T φ ↔ models (G.induce (C 0)ᶜ) (restrictTerminals T hC0) φ :=
  models_induce_compl_iff_aux G q k T C hC0 hpair φ hφ

/-- Direct specialization of  to formulas with at most `q` total
quantifiers (`quantifierCount φ ≤ q`). -/
theorem models_induce_compl_iff_of_quantifierCount_le {V : Type*} (G : _root_.SimpleGraph V)
    {q k : ℕ} (hq : 1 ≤ q) (T : Fin k → V) (C : Fin (q + 1) → Set V)
    (hpair : ∀ a b : Fin (q + 1), a ≠ b → AreIdenticalSets G T (C a) (C b))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierCount φ ≤ q) :
    models G T φ ↔
      models (G.induce (C 0)ᶜ)
        (fun i ↦ ⟨T i, fun hm ↦ Set.disjoint_left.mp
          (Disjoint.mono_left Set.subset_union_left
            (hpair 0 ⟨1, by omega⟩ (by simp)).disjoint_terminalSet)
          hm (terminal_mem_terminalSet T i)⟩)
        φ :=
  models_induce_compl_iff_of_pairwise_identical G hq T C hpair
    ((quantifierRank_le_quantifierCount φ).trans hφ)

end Papers.arxiv_2210_09899
