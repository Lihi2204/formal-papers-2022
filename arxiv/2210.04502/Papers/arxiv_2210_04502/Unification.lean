module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Reunion of Gödel,
   Tarski, Carnap, and Rosser", arXiv:2210.04502 (v2), https://arxiv.org/abs/2210.04502.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_04502.Coding

/-!
# Syntactic Unification of Gödel, Tarski, Carnap, and Rosser

Syntactic consistency, syntactic completeness, Tarski's truth-scheme theory, the four syntactic
principles $\mathrm{Godel}_T$, $\mathrm{Tarski}_T$, $\mathrm{Carnap}_T$, and
$\mathrm{Rosser}_T$, their cyclic equivalence over any extension $T \supseteq Q^-$, and
intended-domain non-vacuity checks on $\mathbb{N}$.

## Main declarations

- `Papers.arxiv_2210_04502.SyntacticConsistent`,
  `Papers.arxiv_2210_04502.SyntacticComplete`,
  `Papers.arxiv_2210_04502.syntacticComplete_iff_isComplete`: syntactic consistency and
  completeness of $\mathcal{L}^*$-theories and equivalence with semantic completeness for
  consistent theories.
- `Papers.arxiv_2210_04502.tarskiTruthSet`, `Papers.arxiv_2210_04502.GodelProp`,
  `Papers.arxiv_2210_04502.TarskiProp`, `Papers.arxiv_2210_04502.CarnapProp`,
  `Papers.arxiv_2210_04502.RosserProp`: the four syntactic formulations from Theorem
  .
- `Papers.arxiv_2210_04502.tarskiProp_of_godelProp`,
  `Papers.arxiv_2210_04502.carnapProp_of_tarskiProp`,
  `Papers.arxiv_2210_04502.rosserProp_of_carnapProp`,
  `Papers.arxiv_2210_04502.godelProp_of_rosserProp`:
  cyclic implications $(1 \Rightarrow 2 \Rightarrow 3 \Rightarrow 4 \Rightarrow 1)$.
- `Papers.arxiv_2210_04502.unification_tfae`,
  `Papers.arxiv_2210_04502.godelProp_iff_tarskiProp`,
  `Papers.arxiv_2210_04502.tarskiProp_iff_carnapProp`,
  `Papers.arxiv_2210_04502.carnapProp_iff_rosserProp`,
  `Papers.arxiv_2210_04502.godelProp_iff_rosserProp`,
  `Papers.arxiv_2210_04502.semantic_diagonal_of_carnapProp`: unified equivalence theorem,
  pairwise biconditionals, and semantic diagonal consequence.
- `Papers.arxiv_2210_04502.qMinus_syntacticConsistent`,
  `Papers.arxiv_2210_04502.unification_tfae_qMinus`,
  `Papers.arxiv_2210_04502.qMinus_standard_witness`: intended-domain non-vacuity checks on
  `T := QMinus G` and `ℕ`.

## Source correspondence (`main.tex`)

- : Section 2 syntactic formulations, unification cycle, and
  `semantic_diagonal_of_carnapProp`.
- : `GodelProp`, `TarskiProp`, `CarnapProp`, `RosserProp`, `unification_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04502

open FirstOrder FirstOrder.Language

attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt
/-! ### 1. Syntactic Consistency, Completeness, and the Four Principles -/

section Definitions

/-- An `LStar`-theory `U` is *syntactically consistent* if it does not derive `⊥`. -/
def SyntacticConsistent (U : LStar.Theory) : Prop := ¬ Theory.Provable U (⊥ : LStar.Sentence)
/-- Definitional equation unfolding `SyntacticConsistent`. -/
theorem syntacticConsistent_def (U : LStar.Theory) :
    SyntacticConsistent U = ¬ Theory.Provable U (⊥ : LStar.Sentence) := rfl
/-- Unfolds `SyntacticConsistent U` to `¬ Theory.Provable U ⊥`. -/
@[simp, grind =] theorem syntacticConsistent_iff (U : LStar.Theory) :
    SyntacticConsistent U ↔ ¬ Theory.Provable U (⊥ : LStar.Sentence) := Iff.rfl
/-- Syntactic consistency coincides with semantic satisfiability. -/
theorem syntacticConsistent_iff_isSatisfiable (U : LStar.Theory) :
    SyntacticConsistent U ↔ U.IsSatisfiable :=
  (Theory.isSatisfiable_iff_not_provable_bot U).symm

/-- An `LStar`-theory `U` is *syntactically complete* if for every sentence `σ`, `U` proves `σ`
or `∼σ`. -/
def SyntacticComplete (U : LStar.Theory) : Prop :=
  ∀ σ : LStar.Sentence, Theory.Provable U σ ∨ Theory.Provable U (∼σ)
/-- Definitional equation unfolding `SyntacticComplete`. -/
theorem syntacticComplete_def (U : LStar.Theory) :
    SyntacticComplete U = ∀ σ : LStar.Sentence, Theory.Provable U σ ∨ Theory.Provable U (∼σ) :=
  rfl
/-- Unfolds `SyntacticComplete U` into provability of each sentence or its negation. -/
@[simp, grind =] theorem syntacticComplete_iff (U : LStar.Theory) :
    SyntacticComplete U ↔ ∀ σ : LStar.Sentence, Theory.Provable U σ ∨ Theory.Provable U (∼σ) :=
  Iff.rfl
/-- For a syntactically consistent `LStar`-theory `U`, syntactic completeness is equivalent to
Mathlib's semantic completeness `Theory.IsComplete U`. -/
theorem syntacticComplete_iff_isComplete {U : LStar.Theory} (hU : SyntacticConsistent U) :
    SyntacticComplete U ↔ U.IsComplete := by
  have hsat : U.IsSatisfiable := (syntacticConsistent_iff_isSatisfiable U).1 hU
  simp only [SyntacticComplete, Theory.IsComplete, Theory.provable_iff_models]
  exact ⟨fun h ↦ ⟨hsat, h⟩, fun h ↦ h.2⟩

/-- Tarski's biconditional truth-schema theory $\{\Upsilon(\overline{\ulcorner \sigma \urcorner})
\leftrightarrow \sigma \mid \sigma \text{ a sentence}\}$ relative to coding `G`. -/
def tarskiTruthSet (G : GodelCoding LStar) (Υ : LStar.BoundedFormula Empty 1) : LStar.Theory :=
  {τ | ∃ σ : LStar.Sentence, τ = (Υ.substLast (quoteTerm G σ) ⇔ σ)}
/-- Definitional equation unfolding `tarskiTruthSet`. -/
theorem tarskiTruthSet_def (G : GodelCoding LStar) (Υ : LStar.BoundedFormula Empty 1) :
    tarskiTruthSet G Υ = {τ | ∃ σ : LStar.Sentence, τ = (Υ.substLast (quoteTerm G σ) ⇔ σ)} :=
  rfl
/-- Membership characterization of `tarskiTruthSet G Υ`. -/
@[simp, grind =] theorem mem_tarskiTruthSet_iff (G : GodelCoding LStar)
    (Υ : LStar.BoundedFormula Empty 1) (τ : LStar.Sentence) :
    τ ∈ tarskiTruthSet G Υ ↔ ∃ σ : LStar.Sentence, τ = (Υ.substLast (quoteTerm G σ) ⇔ σ) :=
  Iff.rfl

/-- Syntactic Gödel principle $\mathrm{Godel}_T$: every consistent extension $U \supseteq T$ with
a provability-like unary predicate $\Psi$ is syntactically incomplete. -/
def GodelProp (G : GodelCoding LStar) (T : LStar.Theory) : Prop :=
  ∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
    ∀ (Ψ : LStar.BoundedFormula Empty 1),
      (∀ σ : LStar.Sentence, Theory.Provable U σ ↔
        Theory.Provable U (Ψ.substLast (quoteTerm G σ))) →
      ¬ SyntacticComplete U
/-- Definitional equation unfolding `GodelProp`. -/
theorem godelProp_def (G : GodelCoding LStar) (T : LStar.Theory) :
    GodelProp G T =
      (∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
        ∀ (Ψ : LStar.BoundedFormula Empty 1),
          (∀ σ : LStar.Sentence, Theory.Provable U σ ↔
            Theory.Provable U (Ψ.substLast (quoteTerm G σ))) →
          ¬ SyntacticComplete U) := rfl
/-- Logical equivalence unfolding `GodelProp G T`. -/
@[simp, grind =] theorem godelProp_iff (G : GodelCoding LStar) (T : LStar.Theory) :
    GodelProp G T ↔
      ∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
        ∀ (Ψ : LStar.BoundedFormula Empty 1),
          (∀ σ : LStar.Sentence, Theory.Provable U σ ↔
            Theory.Provable U (Ψ.substLast (quoteTerm G σ))) →
          ¬ SyntacticComplete U := Iff.rfl

/-- Syntactic Tarski principle $\mathrm{Tarski}_T$: for every unary formula $\Upsilon$,
`T ∪ tarskiTruthSet G Υ` derives `⊥`. -/
def TarskiProp (G : GodelCoding LStar) (T : LStar.Theory) : Prop :=
  ∀ (Υ : LStar.BoundedFormula Empty 1),
    Theory.Provable (T ∪ tarskiTruthSet G Υ) (⊥ : LStar.Sentence)
/-- Definitional equation unfolding `TarskiProp`. -/
theorem tarskiProp_def (G : GodelCoding LStar) (T : LStar.Theory) :
    TarskiProp G T =
      (∀ (Υ : LStar.BoundedFormula Empty 1),
        Theory.Provable (T ∪ tarskiTruthSet G Υ) (⊥ : LStar.Sentence)) := rfl
/-- Logical equivalence unfolding `TarskiProp G T`. -/
@[simp, grind =] theorem tarskiProp_iff (G : GodelCoding LStar) (T : LStar.Theory) :
    TarskiProp G T ↔
      ∀ (Υ : LStar.BoundedFormula Empty 1),
        Theory.Provable (T ∪ tarskiTruthSet G Υ) (⊥ : LStar.Sentence) := Iff.rfl

/-- Weak syntactic Carnap diagonal principle $\mathrm{Carnap}_T$: every unary formula $\Lambda$
admits a finite disjunction of fixed-point biconditionals provable in $T$. -/
def CarnapProp (G : GodelCoding LStar) (T : LStar.Theory) : Prop :=
  ∀ (Λ : LStar.BoundedFormula Empty 1), ∃ l : List LStar.Sentence,
    Theory.Provable T (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (quoteTerm G A) ⇔ A))
/-- Definitional equation unfolding `CarnapProp`. -/
theorem carnapProp_def (G : GodelCoding LStar) (T : LStar.Theory) :
    CarnapProp G T =
      (∀ (Λ : LStar.BoundedFormula Empty 1), ∃ l : List LStar.Sentence,
        Theory.Provable T
          (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (quoteTerm G A) ⇔ A))) := rfl
/-- Logical equivalence unfolding `CarnapProp G T`. -/
@[simp, grind =] theorem carnapProp_iff (G : GodelCoding LStar) (T : LStar.Theory) :
    CarnapProp G T ↔
      ∀ (Λ : LStar.BoundedFormula Empty 1), ∃ l : List LStar.Sentence,
        Theory.Provable T
          (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (quoteTerm G A) ⇔ A)) := Iff.rfl

/-- Syntactic Rosser principle $\mathrm{Rosser}_T$: every consistent extension $U \supseteq T$
in which $U$-provability is bi-represented by a binary formula $\Theta(x, y)$ is syntactically
incomplete. -/
def RosserProp (G : GodelCoding LStar) (T : LStar.Theory) : Prop :=
  ∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
    ∀ (Θ : LStar.BoundedFormula Empty 2),
      (∀ σ : LStar.Sentence, Theory.Provable U σ →
        ∃ m : ℕ, Theory.Provable U ((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm m))) →
      (∀ σ : LStar.Sentence, ¬ Theory.Provable U σ →
        ∀ n : ℕ, Theory.Provable U
          (∼((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm n)))) →
      ¬ SyntacticComplete U
/-- Definitional equation unfolding `RosserProp`. -/
theorem rosserProp_def (G : GodelCoding LStar) (T : LStar.Theory) :
    RosserProp G T =
      (∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
        ∀ (Θ : LStar.BoundedFormula Empty 2),
          (∀ σ : LStar.Sentence, Theory.Provable U σ →
            ∃ m : ℕ, Theory.Provable U
              ((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm m))) →
          (∀ σ : LStar.Sentence, ¬ Theory.Provable U σ →
            ∀ n : ℕ, Theory.Provable U
              (∼((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm n)))) →
          ¬ SyntacticComplete U) := rfl
/-- Logical equivalence unfolding `RosserProp G T`. -/
@[simp, grind =] theorem rosserProp_iff (G : GodelCoding LStar) (T : LStar.Theory) :
    RosserProp G T ↔
      ∀ (U : LStar.Theory), T ⊆ U → SyntacticConsistent U →
        ∀ (Θ : LStar.BoundedFormula Empty 2),
          (∀ σ : LStar.Sentence, Theory.Provable U σ →
            ∃ m : ℕ, Theory.Provable U
              ((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm m))) →
          (∀ σ : LStar.Sentence, ¬ Theory.Provable U σ →
            ∀ n : ℕ, Theory.Provable U
              (∼((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm n)))) →
          ¬ SyntacticComplete U := Iff.rfl

end Definitions

/-! ### 2. Private Helpers for Bound-Variable Substitution and Completeness Semantics -/

section Helpers

private lemma fin_snoc_default_one {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
private lemma fin_snoc_one {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc_two {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by ext i; fin_cases i <;> rfl

private lemma sentence_realize_iff_empty {M : Type*} [LStar.Structure M] (φ : LStar.Sentence) :
    M ⊨ φ ↔ BoundedFormula.Realize φ Empty.elim (default : Fin 0 → M) := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  simp only [Sentence.Realize, Formula.Realize, hv]

private lemma realize_substLast_sentence {M : Type*} [LStar.Structure M]
    (φ : LStar.BoundedFormula Empty 1) (t : LStar.Term (Empty ⊕ Fin 0)) :
    M ⊨ φ.substLast t ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim (default : Fin 0 → M))] := by
  rw [sentence_realize_iff_empty, BoundedFormula.realize_substLast, fin_snoc_default_one]

private lemma realize_substLast_two {M : Type*} [LStar.Structure M]
    (Θ : LStar.BoundedFormula Empty 2) (t₀ : LStar.Term (Empty ⊕ Fin 0))
    (t₁ : LStar.Term (Empty ⊕ Fin 1)) :
    M ⊨ (Θ.substLast t₁).substLast t₀ ↔
      Θ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim (default : Fin 0 → M)),
          t₁.realize (Sum.elim Empty.elim
            ![t₀.realize (Sum.elim Empty.elim (default : Fin 0 → M))])] := by
  rw [realize_substLast_sentence, BoundedFormula.realize_substLast, fin_snoc_one]

private lemma realize_numeralTerm_const {M : Type*} [LStar.Structure M] {α β : Type*}
    (n : ℕ) (v : α → M) (w : β → M) :
    (numeralTerm n : LStar.Term α).realize v = (numeralTerm n : LStar.Term β).realize w := by
  match n with
  | 0 => simp only [numeralTerm_zero, lStar_zero_def, Term.realize_constants]
  | 1 => simp only [numeralTerm_one, lStar_one_def, Term.realize_constants]
  | n + 2 =>
    simp only [numeralTerm_add_two, lStar_add_def, Term.realize_functions_apply₂,
      lStar_one_def, Term.realize_constants, realize_numeralTerm_const (n + 1) v w]

private lemma provable_iff_realize_of_complete {U : LStar.Theory}
    (hcomp : SyntacticComplete U) {M : Type*} [Nonempty M] [LStar.Structure M] [M ⊨ U]
    (σ : LStar.Sentence) : Theory.Provable U σ ↔ M ⊨ σ := by
  refine ⟨fun h ↦ (Theory.Provable.models h).realize_sentence M, fun hM ↦ ?_⟩
  rcases hcomp σ with hσ | hnot
  · exact hσ
  · exact absurd ((Sentence.realize_not M).1 ((Theory.Provable.models hnot).realize_sentence M))
      (not_not_intro hM)

private def substVars {m : ℕ} :
    ∀ {n : ℕ}, LStar.BoundedFormula Empty n → (Fin n → LStar.Term (Empty ⊕ Fin m)) →
      LStar.BoundedFormula Empty m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, σ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .rel R ts, σ => .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .imp φ₁ φ₂, σ => (substVars φ₁ σ).imp (substVars φ₂ σ)
  | n, .all φ, σ =>
      (substVars φ
        (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).all

private lemma realize_substVars {M : Type*} [LStar.Structure M] {n m : ℕ}
    (φ : LStar.BoundedFormula Empty n) (σ : Fin n → LStar.Term (Empty ⊕ Fin m))
    (xs : Fin m → M) :
    (substVars φ σ).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substVars, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : Empty ⊕ Fin _ ↦
          (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim Empty.elim xs)) =
        Sum.elim Empty.elim (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) by
      ext (e | _); · exact e.elim
      · rfl]
  | rel R ts =>
    simp only [substVars, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : Empty ⊕ Fin _ ↦
          (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim Empty.elim xs)) =
        Sum.elim Empty.elim (fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) by
      ext (e | _); · exact e.elim
      · rfl]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [substVars, BoundedFormula.Realize, ih₁, ih₂]
  | @all l φ ih =>
    simp only [substVars, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ (ih _ _).trans (iff_of_eq (congrArg (φ.Realize Empty.elim) ?_))
    refine funext (Fin.lastCases (by simp) fun i ↦ ?_)
    simp only [Fin.snoc_castSucc, Term.realize_relabel]
    exact congrArg (Term.realize · (σ i)) (funext fun | .inl e => e.elim | .inr _ => by simp)

private def rosserFormula (Θ : LStar.BoundedFormula Empty 2) : LStar.BoundedFormula Empty 1 :=
  ∀' (substVars Θ ![&1, &0] ⟹ (ltFormula (&2) (&1) ⊓ substVars Θ ![&2, nuTerm (&0)]).ex)

private lemma realize_rosserFormula_substLast {M : Type*} [Zero M] [One M] [Add M] [LT M]
    [CompatibleLStar M] (G : GodelCoding LStar) (Θ : LStar.BoundedFormula Empty 2)
    (ρ : LStar.Sentence) :
    M ⊨ (rosserFormula Θ).substLast (quoteTerm G ρ) ↔
      ∀ y : M, Θ.Realize Empty.elim ![y, evalNumeral M (G.codeSentence ρ)] →
        ∃ z : M, z < y ∧
          Θ.Realize Empty.elim ![z, nuMap M (evalNumeral M (G.codeSentence ρ))] := by
  rw [realize_substLast_sentence, realize_quoteTerm]
  simp only [rosserFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_substVars, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_ltFormula]
  refine forall_congr' fun y ↦ imp_congr ?_ (exists_congr fun z ↦ and_congr_right fun _ ↦ ?_)
  · refine iff_of_eq (congrArg (Θ.Realize Empty.elim) ?_)
    ext i; fin_cases i <;> simp
  · refine iff_of_eq (congrArg (Θ.Realize Empty.elim) ?_)
    ext i; fin_cases i <;> simp

private def godelToRosserFormula (Ψ : LStar.BoundedFormula Empty 1) :
    LStar.BoundedFormula Empty 2 :=
  substVars Ψ ![&1] ⊓ (&0 =' &0)

private lemma realize_godelToRosserFormula_substLast {M : Type*} [LStar.Structure M]
    (G : GodelCoding LStar) (Ψ : LStar.BoundedFormula Empty 1) (σ : LStar.Sentence) (k : ℕ) :
    M ⊨ ((godelToRosserFormula Ψ).substLast (quoteTerm G σ)).substLast (numeralTerm k) ↔
      M ⊨ Ψ.substLast (quoteTerm G σ) := by
  rw [realize_substLast_two, realize_substLast_sentence]
  simp only [godelToRosserFormula, BoundedFormula.realize_inf, realize_substVars,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, and_true]
  refine iff_of_eq (congrArg (Ψ.Realize Empty.elim) ?_)
  ext i; fin_cases i
  simp only [quoteTerm_def]
  exact realize_numeralTerm_const _ _ _

end Helpers

/-! ### 3. Unification Cycle ($1 \Rightarrow 2 \Rightarrow 3 \Rightarrow 4 \Rightarrow 1$) -/

section CycleProofs

/-- **$(1 \Rightarrow 2)$**: $\mathrm{Godel}_T$ implies $\mathrm{Tarski}_T$. -/
theorem tarskiProp_of_godelProp {G : GodelCoding LStar} {T : LStar.Theory} (hG : GodelProp G T) :
    TarskiProp G T := by
  intro Υ; by_contra hnot
  obtain ⟨M⟩ := (Theory.isSatisfiable_iff_not_provable_bot (T ∪ tarskiTruthSet G Υ)).2 hnot
  let U : LStar.Theory := LStar.completeTheory M
  have hTU : T ⊆ U := fun σ hσ ↦
    Language.mem_completeTheory.2
      (Theory.realize_sentence_of_mem (T ∪ tarskiTruthSet G Υ) (Set.subset_union_left hσ))
  have hUcons : SyntacticConsistent U :=
    (syntacticConsistent_iff_isSatisfiable U).2 (Theory.Model.isSatisfiable M)
  have hUcomp : SyntacticComplete U := fun σ ↦
    (Language.completeTheory.mem_or_not_mem LStar M σ).elim
      (fun h ↦ .inl (.ax h)) fun h ↦ .inr (.ax h)
  have hEq : ∀ σ : LStar.Sentence,
      Theory.Provable U σ ↔ Theory.Provable U (Υ.substLast (quoteTerm G σ)) := by
    intro σ
    have hmem : (Υ.substLast (quoteTerm G σ) ⇔ σ) ∈ T ∪ tarskiTruthSet G Υ :=
      Set.subset_union_right ⟨σ, rfl⟩
    have hMiff : M ⊨ Υ.substLast (quoteTerm G σ) ↔ M ⊨ σ :=
      (Sentence.realize_iff M).1 (Theory.realize_sentence_of_mem _ hmem)
    rw [provable_iff_realize_of_complete (M := M) hUcomp,
      provable_iff_realize_of_complete (M := M) hUcomp]
    exact hMiff.symm
  exact hG U hTU hUcons Υ hEq hUcomp

/-- **$(2 \Rightarrow 3)$**: $\mathrm{Tarski}_T$ implies $\mathrm{Carnap}_T$. -/
theorem carnapProp_of_tarskiProp {G : GodelCoding LStar} {T : LStar.Theory}
    (hT : TarskiProp G T) : CarnapProp G T := by
  classical
  intro Λ
  obtain ⟨F, hFsub, hFbot⟩ := Theory.exists_finset_provable (hT (∼Λ))
  let F₁ : Finset LStar.Sentence := F.filter fun τ ↦ τ ∉ T
  have hF₁_mem : ∀ τ ∈ F₁, ∃ A : LStar.Sentence, τ = ((∼Λ).substLast (quoteTerm G A) ⇔ A) := by
    intro τ hτ; rcases Finset.mem_filter.1 hτ with ⟨hτF, hτnT⟩
    exact (hFsub hτF).elim (fun h ↦ absurd h hτnT) id
  let l : List LStar.Sentence :=
    F₁.toList.attach.map fun ⟨τ, hτ⟩ ↦ (hF₁_mem τ (Finset.mem_toList.1 hτ)).choose
  have hInf : Theory.Provable T
      (∼(BoundedFormula.listInf (l.map fun A ↦ (∼Λ).substLast (quoteTerm G A) ⇔ A))) := by
    rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
    rw [Sentence.realize_not, Sentence.Realize, Formula.Realize, BoundedFormula.realize_listInf]
    intro hall
    have hMF : M ⊨ (F : LStar.Theory) := by
      rw [Theory.model_iff]; intro τ hτF
      by_cases hτT : τ ∈ T
      · exact Theory.realize_sentence_of_mem T hτT
      · have hτF₁ : τ ∈ F₁ := Finset.mem_filter.2 ⟨hτF, hτT⟩
        have hτList : τ ∈ F₁.toList := Finset.mem_toList.2 hτF₁
        let A : LStar.Sentence := (hF₁_mem τ hτF₁).choose
        have hAeq : τ = ((∼Λ).substLast (quoteTerm G A) ⇔ A) := (hF₁_mem τ hτF₁).choose_spec
        have hAl : A ∈ l :=
          List.mem_map.2 ⟨⟨τ, hτList⟩, List.mem_attach F₁.toList ⟨τ, hτList⟩, rfl⟩
        have hmem_map : ((∼Λ).substLast (quoteTerm G A) ⇔ A) ∈
            l.map fun B ↦ (∼Λ).substLast (quoteTerm G B) ⇔ B := List.mem_map.2 ⟨A, hAl, rfl⟩
        rw [hAeq]; exact hall _ hmem_map
    exact (Theory.Provable.models hFbot).realize_sentence M
  refine ⟨l, ?_⟩
  have hInfMod : T ⊨ᵇ
      (∼(BoundedFormula.listInf (l.map fun A ↦ (∼Λ).substLast (quoteTerm G A) ⇔ A))) :=
    Theory.Provable.models hInf
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  have hInfM := hInfMod.realize_sentence M
  rw [Sentence.realize_not, Sentence.Realize, Formula.Realize, BoundedFormula.realize_listInf]
    at hInfM
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_listSup]
  by_contra hnone; apply hInfM; intro χ hχ
  rcases List.mem_map.1 hχ with ⟨A, hAl, rfl⟩
  have hnotA : ¬ (M ⊨ Λ.substLast (quoteTerm G A) ⇔ A) :=
    fun hA ↦ hnone ⟨Λ.substLast (quoteTerm G A) ⇔ A, List.mem_map.2 ⟨A, hAl, rfl⟩, hA⟩
  have hnotSub : M ⊨ (∼Λ).substLast (quoteTerm G A) ↔ ¬ (M ⊨ Λ.substLast (quoteTerm G A)) := by
    rw [realize_substLast_sentence, realize_substLast_sentence]
    simp only [BoundedFormula.realize_not]
  change M ⊨ ((∼Λ).substLast (quoteTerm G A) ⇔ A)
  rw [Sentence.realize_iff] at hnotA ⊢; rw [hnotSub]; tauto

private lemma rosserProp_contradiction_in_model (G : GodelCoding LStar) (U : LStar.Theory)
    (hUcomp : SyntacticComplete U) (Θ : LStar.BoundedFormula Empty 2)
    (hPos : ∀ σ : LStar.Sentence, Theory.Provable U σ →
      ∃ m : ℕ, Theory.Provable U ((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm m)))
    (hNeg : ∀ σ : LStar.Sentence, ¬ Theory.Provable U σ →
      ∀ n : ℕ, Theory.Provable U
        (∼((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm n))))
    (l : List LStar.Sentence)
    (hl : Theory.Provable U (BoundedFormula.listSup
      (l.map fun A ↦ (rosserFormula Θ).substLast (quoteTerm G A) ⇔ A)))
    (M : Type*) [Nonempty M] [Zero M] [One M] [Add M] [LT M] [CompatibleLStar M]
    [M ⊨ U] (hMQ : M ⊨ QMinus G) : False := by
  have hSupM : M ⊨ BoundedFormula.listSup
      (l.map fun A ↦ (rosserFormula Θ).substLast (quoteTerm G A) ⇔ A) :=
    (Theory.Provable.models hl).realize_sentence M
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_listSup] at hSupM
  obtain ⟨τ, hτmem, hτM⟩ := hSupM
  rcases List.mem_map.1 hτmem with ⟨ρ, _, rfl⟩
  have hρiff : M ⊨ (rosserFormula Θ).substLast (quoteTerm G ρ) ↔ M ⊨ ρ :=
    (Sentence.realize_iff M).1 hτM
  have hA3 : nuMap M (evalNumeral M (G.codeSentence ρ)) =
      evalNumeral M (G.codeSentence (∼ρ)) :=
    (realize_axiomA3_iff G ρ).1 (hMQ.realize_of_mem _ (axiomA3_mem_qMinus G ρ))
  by_cases hρM : M ⊨ ρ
  · obtain ⟨m, hmProv⟩ := hPos ρ ((provable_iff_realize_of_complete hUcomp ρ).2 hρM)
    have hmM : Θ.Realize Empty.elim ![evalNumeral M m, evalNumeral M (G.codeSentence ρ)] := by
      have hsat := (Theory.Provable.models hmProv).realize_sentence M
      rwa [realize_substLast_two, realize_numeralTerm, realize_quoteTerm] at hsat
    obtain ⟨z, hzlt, hzΘ⟩ :=
      (realize_rosserFormula_substLast G Θ ρ).1 (hρiff.2 hρM) (evalNumeral M m) hmM
    rw [hA3] at hzΘ
    obtain ⟨i, rfl⟩ :=
      ((realize_axiomA2_iff m).1 (hMQ.realize_of_mem _ (axiomA2_mem_qMinus G m)) z).1 hzlt
    have hnProvNot : ¬ Theory.Provable U (∼ρ) := fun h ↦
      (Sentence.realize_not M).1 ((Theory.Provable.models h).realize_sentence M) hρM
    have hiM := (Theory.Provable.models (hNeg (∼ρ) hnProvNot i.1)).realize_sentence M
    rw [Sentence.realize_not, realize_substLast_two, realize_numeralTerm, realize_quoteTerm] at hiM
    exact hiM hzΘ
  · obtain ⟨m, hmProv⟩ :=
      hPos (∼ρ) ((provable_iff_realize_of_complete hUcomp (∼ρ)).2 ((Sentence.realize_not M).2 hρM))
    have hmM : Θ.Realize Empty.elim ![evalNumeral M m, evalNumeral M (G.codeSentence (∼ρ))] := by
      have hsat := (Theory.Provable.models hmProv).realize_sentence M
      rwa [realize_substLast_two, realize_numeralTerm, realize_quoteTerm] at hsat
    have hDiagNot : ¬ ∀ y : M, Θ.Realize Empty.elim ![y, evalNumeral M (G.codeSentence ρ)] →
        ∃ z : M, z < y ∧
          Θ.Realize Empty.elim ![z, nuMap M (evalNumeral M (G.codeSentence ρ))] := by
      rw [← realize_rosserFormula_substLast G Θ ρ, hρiff]; exact hρM
    push Not at hDiagNot
    obtain ⟨y, hyΘ, hyAll⟩ := hDiagNot
    have hyExistsNat : ∃ n : ℕ, y = evalNumeral M n := by
      rcases (realize_axiomA1_iff m).1 (hMQ.realize_of_mem _ (axiomA1_mem_qMinus G m)) y with
        hlt | heq | hgt
      · obtain ⟨i, hi⟩ :=
          ((realize_axiomA2_iff m).1 (hMQ.realize_of_mem _ (axiomA2_mem_qMinus G m)) y).1 hlt
        exact ⟨i.1, hi⟩
      · exact ⟨m, heq⟩
      · have hcontra := hyAll (evalNumeral M m) hgt
        rw [hA3] at hcontra; exact False.elim (hcontra hmM)
    obtain ⟨n, rfl⟩ := hyExistsNat
    have hnProvρ : ¬ Theory.Provable U ρ := fun h ↦
      hρM ((Theory.Provable.models h).realize_sentence M)
    have hnM := (Theory.Provable.models (hNeg ρ hnProvρ n)).realize_sentence M
    rw [Sentence.realize_not, realize_substLast_two, realize_numeralTerm, realize_quoteTerm] at hnM
    exact hnM hyΘ

/-- **$(3 \Rightarrow 4)$**: over any extension $T \supseteq Q^-$, $\mathrm{Carnap}_T$ implies
$\mathrm{Rosser}_T$. -/
theorem rosserProp_of_carnapProp {G : GodelCoding LStar} {T : LStar.Theory}
    (hTQ : QMinus G ⊆ T) (hC : CarnapProp G T) : RosserProp G T := by
  intro U hTU hUcons Θ hPos hNeg hUcomp
  obtain ⟨l, hlT⟩ := hC (rosserFormula Θ)
  have hlU : Theory.Provable U (BoundedFormula.listSup
      (l.map fun A ↦ (rosserFormula Θ).substLast (quoteTerm G A) ⇔ A)) := hlT.mono hTU
  obtain ⟨M⟩ := (syntacticConsistent_iff_isSatisfiable U).1 hUcons
  let instZero : Zero M := ⟨Structure.funMap (L := LStar) LStarFunc.zero ![]⟩
  let instOne : One M := ⟨Structure.funMap (L := LStar) LStarFunc.one ![]⟩
  let instAdd : Add M := ⟨fun a b ↦ Structure.funMap (L := LStar) LStarFunc.add ![a, b]⟩
  let instLT : LT M := ⟨fun a b ↦ Structure.RelMap (L := LStar) LStarRel.lt ![a, b]⟩
  let instCompat : CompatibleLStar M :=
    { toStructure := M.struc
      funMap_zero := fun x ↦ by have hx : x = ![] := funext fun i ↦ i.elim0; rw [hx]; rfl
      funMap_one := fun x ↦ by have hx : x = ![] := funext fun i ↦ i.elim0; rw [hx]; rfl
      funMap_add := fun x ↦ by
        have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hx]; rfl
      relMap_lt := fun x ↦ by
        have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hx]; exact Iff.rfl }
  have hMQ : @Theory.Model LStar M instCompat.toStructure (QMinus G) :=
    M.is_model.mono (hTQ.trans hTU)
  exact @rosserProp_contradiction_in_model G U hUcomp Θ hPos hNeg l hlU
    M M.nonempty' instZero instOne instAdd instLT instCompat M.is_model hMQ

/-- **$(4 \Rightarrow 1)$**: $\mathrm{Rosser}_T$ implies $\mathrm{Godel}_T$. -/
theorem godelProp_of_rosserProp {G : GodelCoding LStar} {T : LStar.Theory}
    (hR : RosserProp G T) : GodelProp G T := by
  intro U hTU hUcons Ψ hEq hUcomp
  let Θ : LStar.BoundedFormula Empty 2 := godelToRosserFormula Ψ
  have hPos : ∀ σ : LStar.Sentence, Theory.Provable U σ →
      ∃ m : ℕ, Theory.Provable U ((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm m)) := by
    intro σ hσ; refine ⟨0, ?_⟩
    rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
    rw [realize_godelToRosserFormula_substLast]
    exact (Theory.Provable.models ((hEq σ).1 hσ)).realize_sentence M
  have hNeg : ∀ σ : LStar.Sentence, ¬ Theory.Provable U σ →
      ∀ n : ℕ, Theory.Provable U
        (∼((Θ.substLast (quoteTerm G σ)).substLast (numeralTerm n))) := by
    intro σ hnσ n
    have hnotPsi : ¬ Theory.Provable U (Ψ.substLast (quoteTerm G σ)) := fun h ↦ hnσ ((hEq σ).2 h)
    have hProvNotPsi : Theory.Provable U (∼(Ψ.substLast (quoteTerm G σ))) :=
      (hUcomp (Ψ.substLast (quoteTerm G σ))).resolve_left hnotPsi
    rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
    rw [Sentence.realize_not, realize_godelToRosserFormula_substLast]
    exact (Sentence.realize_not M).1 ((Theory.Provable.models hProvNotPsi).realize_sentence M)
  exact hR U hTU hUcons Θ hPos hNeg hUcomp

end CycleProofs

/-! ### 4. Main Unification Theorem and Non-Vacuity Checks -/

section MainTheorem

/-- **Main Unification Theorem**: over any extension $T \supseteq Q^-$ and
any Gödel coding `G`, the syntactic principles $\mathrm{Godel}_T$, $\mathrm{Tarski}_T$,
$\mathrm{Carnap}_T$, and $\mathrm{Rosser}_T$ are pairwise equivalent. -/
theorem unification_tfae {G : GodelCoding LStar} {T : LStar.Theory} (hT : QMinus G ⊆ T) :
    List.TFAE [GodelProp G T, TarskiProp G T, CarnapProp G T, RosserProp G T] := by
  have h12 : GodelProp G T → TarskiProp G T := tarskiProp_of_godelProp
  have h23 : TarskiProp G T → CarnapProp G T := carnapProp_of_tarskiProp
  have h34 : CarnapProp G T → RosserProp G T := rosserProp_of_carnapProp hT
  have h41 : RosserProp G T → GodelProp G T := godelProp_of_rosserProp
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    constructor <;> intro h <;> first
    | exact h
    | exact h12 h | exact h23 h | exact h34 h | exact h41 h
    | exact h23 (h12 h) | exact h34 (h23 h) | exact h41 (h34 h) | exact h12 (h41 h)
    | exact h34 (h23 (h12 h)) | exact h41 (h34 (h23 h))
    | exact h12 (h41 (h34 h)) | exact h23 (h12 (h41 h))

/-- Equivalence between $\mathrm{Godel}_T$ and $\mathrm{Tarski}_T$ over $T \supseteq Q^-$. -/
theorem godelProp_iff_tarskiProp {G : GodelCoding LStar} {T : LStar.Theory} (hT : QMinus G ⊆ T) :
    GodelProp G T ↔ TarskiProp G T := (unification_tfae hT).out 1 2

/-- Equivalence between $\mathrm{Tarski}_T$ and $\mathrm{Carnap}_T$ over $T \supseteq Q^-$. -/
theorem tarskiProp_iff_carnapProp {G : GodelCoding LStar} {T : LStar.Theory} (hT : QMinus G ⊆ T) :
    TarskiProp G T ↔ CarnapProp G T := (unification_tfae hT).out 2 3

/-- Equivalence between $\mathrm{Carnap}_T$ and $\mathrm{Rosser}_T$ over $T \supseteq Q^-$. -/
theorem carnapProp_iff_rosserProp {G : GodelCoding LStar} {T : LStar.Theory} (hT : QMinus G ⊆ T) :
    CarnapProp G T ↔ RosserProp G T := (unification_tfae hT).out 3 4

/-- Equivalence between $\mathrm{Godel}_T$ and $\mathrm{Rosser}_T$ over $T \supseteq Q^-$. -/
theorem godelProp_iff_rosserProp {G : GodelCoding LStar} {T : LStar.Theory} (hT : QMinus G ⊆ T) :
    GodelProp G T ↔ RosserProp G T := (unification_tfae hT).out 1 4

/-- Weak syntactic Carnap diagonalization (`CarnapProp G T`) implies the Semantic Diagonal Lemma
in every model `M ⊨ T`: every unary formula `Λ(x)` admits a sentence `A` with
`M ⊨ Λ(⌜A⌝) ↔ M ⊨ A`. -/
theorem semantic_diagonal_of_carnapProp {G : GodelCoding LStar} {T : LStar.Theory}
    (hC : CarnapProp G T) (M : Type*) [Nonempty M] [LStar.Structure M] [M ⊨ T]
    (Λ : LStar.BoundedFormula Empty 1) :
    ∃ A : LStar.Sentence, M ⊨ Λ.substLast (quoteTerm G A) ↔ M ⊨ A := by
  obtain ⟨l, hl⟩ := hC Λ
  have hSup : M ⊨ BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (quoteTerm G A) ⇔ A) :=
    (Theory.Provable.models hl).realize_sentence M
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_listSup] at hSup
  obtain ⟨_, hmem, hM⟩ := hSup
  rcases List.mem_map.1 hmem with ⟨A, _, rfl⟩
  exact ⟨A, (Sentence.realize_iff M).1 hM⟩

/-- Intended-domain non-vacuity check: `QMinus G` is syntactically consistent on `ℕ`. -/
theorem qMinus_syntacticConsistent (G : GodelCoding LStar) : SyntacticConsistent (QMinus G) :=
  (syntacticConsistent_iff_isSatisfiable (QMinus G)).2 (qMinus_isSatisfiable G)

/-- Specialization of `unification_tfae` to the base theory `T := QMinus G`. -/
theorem unification_tfae_qMinus (G : GodelCoding LStar) :
    List.TFAE [GodelProp G (QMinus G), TarskiProp G (QMinus G),
      CarnapProp G (QMinus G), RosserProp G (QMinus G)] :=
  unification_tfae Set.Subset.rfl

/-- Concrete intended-domain non-vacuity witness on `ℕ` for `standardGodelCoding LStar`: `ℕ`
models `QMinus`, `QMinus` is satisfiable and syntactically consistent, and `unification_tfae`
holds non-vacuously at `T := QMinus (standardGodelCoding LStar)`. -/
theorem qMinus_standard_witness :
    let G := standardGodelCoding LStar
    @Theory.Model LStar ℕ (compatibleLStarOf ℕ (nuOfCoding G)).toStructure (QMinus G) ∧
      (QMinus G).IsSatisfiable ∧ SyntacticConsistent (QMinus G) ∧
      List.TFAE [GodelProp G (QMinus G), TarskiProp G (QMinus G),
        CarnapProp G (QMinus G), RosserProp G (QMinus G)] :=
  let G := standardGodelCoding LStar
  ⟨nat_models_qMinus G, qMinus_isSatisfiable G, qMinus_syntacticConsistent G,
    unification_tfae_qMinus G⟩
end MainTheorem
end Papers.arxiv_2210_04502
