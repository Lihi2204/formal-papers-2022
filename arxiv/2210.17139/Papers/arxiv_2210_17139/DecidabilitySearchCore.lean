module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilityIrredundant

/-!
# Computable Primitives for Irredundant Proof Search

This module provides the concrete `List`-backed, axiom-free computable primitives underlying the
bounded irredundant proof-search procedure of Appendix A (`app-decid-proof.tex:96-111`) from
Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v1`), under standard Lean axioms.

Every `Bool`-valued function and `ℕ`-valued height bound defined here operates purely on `List`
representations over `ℕ` labels without invoking `Classical`, `Quot`, `Multiset`, or `Finset`, so
the executable decision procedures depend on zero Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.SeqState`, `Papers.arxiv_2210_17139.SeqState.toSequent`: Concrete
  `List`-backed sequent state over `ℕ` world labels.
* `Papers.arxiv_2210_17139.hasPropPathBool`,
  `Papers.arxiv_2210_17139.hasPropPathBool_eq_true_iff`: Zero-axiom computable decision procedure
  for `HasPropPath` in simple intuitionistic grammar logics.
* `Papers.arxiv_2210_17139.decideBoundedLeBool`,
  `Papers.arxiv_2210_17139.decideBoundedLeBool_eq_true_iff`: Zero-axiom computable decision
  procedure for the bounded sequent pre-order $\preceq$.
* `Papers.arxiv_2210_17139.searchHeightBound`,
  `Papers.arxiv_2210_17139.boundedCodeCardBound_le_searchHeightBound`: Zero-axiom computable
  height upper bound dominating `boundedCodeCardBound`.

## Source correspondence

* Decidability of simple propagation paths, boundedness, and $\preceq$
  (`app-decid-proof.tex:100`) -> `hasPropPathBool`, `decideBoundedLeBool`, `searchHeightBound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Concrete List-Backed Sequent States -/

/-- Concrete `List`-backed representation of a labeled sequent with `ℕ` world labels, used for
axiom-free computable proof search. -/
structure SeqState (P α : Type*) where
  /-- List of relational atoms $\mathcal{R}$. -/
  rels : List (RelAtom ℕ α)
  /-- List of antecedent labeled formulas $\Gamma$. -/
  ctx : List (LabeledFormula ℕ P α)
  /-- Consequent world label $w$. -/
  conclLabel : ℕ
  /-- Consequent formula $A$. -/
  conclForm : Formula P α

/-- Forget list ordering to view a `SeqState` as a `LabeledSequent ℕ P α`. -/
def SeqState.toSequent {P α : Type*} (s : SeqState P α) : LabeledSequent ℕ P α :=
  ⟨↑s.rels, ↑s.ctx, s.conclLabel, s.conclForm⟩

theorem SeqState.toSequent_def {P α : Type*} (s : SeqState P α) :
    s.toSequent = ⟨↑s.rels, ↑s.ctx, s.conclLabel, s.conclForm⟩ := rfl

/-- Computable list of all labels occurring in `s`. -/
def SeqState.labelsList {P α : Type*} (s : SeqState P α) : List ℕ :=
  s.conclLabel ::
    (s.rels.flatMap (fun r => [r.src, r.tgt]) ++ s.ctx.map LabeledFormula.label)

theorem SeqState.mem_labelsList_iff {P α : Type*} {s : SeqState P α} {z : ℕ} :
    z ∈ s.labelsList ↔ z ∈ s.toSequent.labels := by
  simp only [SeqState.labelsList, SeqState.toSequent, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro (rfl | ⟨r, hr, hrt⟩ | ⟨lf, hlf, rfl⟩)
    · exact Or.inr rfl
    · simp only [List.not_mem_nil, or_false] at hrt
      exact Or.inl (Or.inl ⟨r, Multiset.mem_coe.mpr hr, hrt⟩)
    · exact Or.inl (Or.inr ⟨lf, Multiset.mem_coe.mpr hlf, rfl⟩)
  · rintro ((⟨r, hr, hrt⟩ | ⟨lf, hlf, rfl⟩) | rfl)
    · exact Or.inr (Or.inl ⟨r, Multiset.mem_coe.mp hr, by simp [hrt]⟩)
    · exact Or.inr (Or.inr ⟨lf, Multiset.mem_coe.mp hlf, rfl⟩)
    · exact Or.inl rfl

/-- Maximum value in a list of natural numbers (0 if empty). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | n :: l => max n (listMaxNat l)

theorem le_listMaxNat_of_mem {l : List ℕ} {z : ℕ} (hz : z ∈ l) : z ≤ listMaxNat l := by
  induction l with
  | nil => cases hz
  | cons a l ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Nat.le_max_left _ _
    · exact le_trans (ih hz') (Nat.le_max_right _ _)

/-- Computable fresh label strictly exceeding every label in `act` and `s`. -/
def freshLabel {P α : Type*} (act : List ℕ) (s : SeqState P α) : ℕ :=
  max (listMaxNat act) (listMaxNat s.labelsList) + 1

theorem freshLabel_notMem_act {P α : Type*} (act : List ℕ) (s : SeqState P α) :
    freshLabel act s ∉ act := by
  intro h
  have hle := le_listMaxNat_of_mem h
  simp only [freshLabel] at hle
  omega

theorem freshLabel_notMem_labels {P α : Type*} (act : List ℕ) (s : SeqState P α) :
    freshLabel act s ∉ s.toSequent.labels := by
  intro h
  have hle := le_listMaxNat_of_mem (SeqState.mem_labelsList_iff.mpr h)
  simp only [freshLabel] at hle
  omega

/-- Computable modal depth of a `SeqState`. -/
def SeqState.modalDepth {P α : Type*} (s : SeqState P α) : ℕ :=
  max s.conclForm.modalDepth (modalDepthList s.ctx)

theorem SeqState.modalDepth_eq {P α : Type*} (s : SeqState P α) :
    s.modalDepth = modalDepthSeq s.toSequent := rfl

/-- Computable list of all subformulae occurring in a `SeqState`. -/
def SeqState.subformulaList {P α : Type*} (s : SeqState P α) : List (Formula P α) :=
  s.conclForm.subformulaList ++ s.ctx.flatMap (fun lf => lf.form.subformulaList)

theorem SeqState.mem_subformulaList_iff {P α : Type*} {s : SeqState P α} {B : Formula P α} :
    B ∈ s.subformulaList ↔ B ∈ subformulaSetSeq s.toSequent := by
  simp only [SeqState.subformulaList, SeqState.toSequent, mem_subformulaSetSeq_iff,
    mem_subformulaSetCtx_iff, List.mem_append, List.mem_flatMap, Multiset.mem_coe]

/-- Computable height upper bound for irredundant proof search on `s₀` over a modal alphabet
represented by `numChars` characters (`= 2 * card α` when `chars` enumerates `ModalChar α`). -/
def searchHeightBound {P α : Type*} (s₀ : SeqState P α) (numChars : ℕ) : ℕ :=
  s₀.subformulaList.length *
    Nat.pow (subtreeCodeCardBound s₀.subformulaList.length numChars s₀.modalDepth)
      s₀.labelsList.length

private theorem subtreeCodeCardBound_mono {s₁ s₂ c₁ c₂ : ℕ} (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) :
    ∀ k, subtreeCodeCardBound s₁ c₁ k ≤ subtreeCodeCardBound s₂ c₂ k
  | 0 => by
    rw [subtreeCodeCardBound_zero, subtreeCodeCardBound_zero]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega) hs)
  | k + 1 => by
    have ih := subtreeCodeCardBound_mono hs hc k
    rw [subtreeCodeCardBound_succ, subtreeCodeCardBound_succ]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hs) ?_
    refine Nat.mul_le_mul_left 2 ?_
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hc ih)

private theorem subtreeCodeCardBound_pos (s c : ℕ) : ∀ k, 1 ≤ subtreeCodeCardBound s c k
  | 0 => by
    rw [subtreeCodeCardBound_zero]
    have h1 : 1 ≤ Nat.pow 2 s := Nat.one_le_pow s 2 (by omega)
    omega
  | k + 1 => by
    rw [subtreeCodeCardBound_succ]
    have h1 : 1 ≤ Nat.pow 2 s := Nat.one_le_pow s 2 (by omega)
    have h2 : 1 ≤ 2 * Nat.pow 2 (c * subtreeCodeCardBound s c k) := by
      have h3 : 1 ≤ Nat.pow 2 (c * subtreeCodeCardBound s c k) := Nat.one_le_pow _ 2 (by omega)
      omega
    exact Nat.mul_le_mul h1 h2

theorem boundedCodeCardBound_le_searchHeightBound {P α : Type*} [DecidableEq P] [DecidableEq α]
    (s₀ : SeqState P α) {c numChars : ℕ} (hc : c ≤ numChars) :
    boundedCodeCardBound s₀.toSequent c ≤ searchHeightBound s₀ numChars := by
  have hsub : (subformulaeSeq s₀.toSequent).card ≤ s₀.subformulaList.length := by
    calc
      (subformulaeSeq s₀.toSequent).card ≤ s₀.subformulaList.toFinset.card := by
        apply Finset.card_le_card
        intro B hB
        rw [List.mem_toFinset, SeqState.mem_subformulaList_iff]
        exact mem_subformulaeSeq_iff.mp hB
      _ ≤ s₀.subformulaList.length := List.toFinset_card_le _
  have hlbl : (labelsFinset s₀.toSequent).card ≤ s₀.labelsList.length := by
    calc
      (labelsFinset s₀.toSequent).card ≤ s₀.labelsList.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        rw [List.mem_toFinset, SeqState.mem_labelsList_iff]
        exact mem_labelsFinset_iff.mp hz
      _ ≤ s₀.labelsList.length := List.toFinset_card_le _
  rw [boundedCodeCardBound_def, searchHeightBound, s₀.modalDepth_eq]
  have hstep1 :
      subtreeCodeCardBound (subformulaeSeq s₀.toSequent).card c (modalDepthSeq s₀.toSequent) ≤
      subtreeCodeCardBound s₀.subformulaList.length numChars (modalDepthSeq s₀.toSequent) :=
    subtreeCodeCardBound_mono hsub hc _
  have hpos :
      1 ≤ subtreeCodeCardBound s₀.subformulaList.length numChars (modalDepthSeq s₀.toSequent) :=
    subtreeCodeCardBound_pos _ _ _
  have hpow :
      (subtreeCodeCardBound (subformulaeSeq s₀.toSequent).card c (modalDepthSeq s₀.toSequent)) ^
        (labelsFinset s₀.toSequent).card ≤
      (subtreeCodeCardBound s₀.subformulaList.length numChars (modalDepthSeq s₀.toSequent)) ^
        s₀.labelsList.length :=
    le_trans (Nat.pow_le_pow_left hstep1 _) (Nat.pow_le_pow_right hpos hlbl)
  exact Nat.mul_le_mul hsub hpow

/-! ### Zero-Axiom Computable Simple Grammar & Propagation-Path Check -/

/-- Check whether `(x, r)` is a direct production rule of `grammar {ax | ax ∈ axList}`. -/
def hasDirectRuleBool {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (x : ModalChar α) (r : List (ModalChar α)) : Bool :=
  axList.any (fun ax => decide (ax = .ipa r x) || decide (ax = .ipa (strConv r) x.conv))

theorem hasDirectRuleBool_eq_true_iff {α : Type*} [DecidableEq α]
    {axList : List (AxiomSchema α)} {x : ModalChar α} {r : List (ModalChar α)} :
    hasDirectRuleBool axList x r = true ↔
      (x, r) ∈ grammar ({ax | ax ∈ axList} : Set (AxiomSchema α)) := by
  simp only [hasDirectRuleBool, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    mem_grammar_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ax, hmem, rfl | rfl⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

/-- One step of forward 1-character reachability closure in a simple grammar. -/
def reachStep {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) (cur : List (ModalChar α)) : List (ModalChar α) :=
  cur ++ chars.filter (fun z => cur.any (fun y => hasDirectRuleBool axList y [z]))

/-- Iterate `reachStep` `n` times starting from `[x]`. -/
def reachIter {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) : ℕ → List (ModalChar α) → List (ModalChar α)
  | 0, cur => cur
  | n + 1, cur => reachIter axList chars n (reachStep axList chars cur)

/-- Computable list of characters `z` such that `[z] ∈ charLang {ax | ax ∈ axList} x` (when
`chars` enumerates `ModalChar α` and `axList` is simple). -/
def reachableChars {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) (x : ModalChar α) : List (ModalChar α) :=
  reachIter axList chars chars.length [x]

private theorem oneStepDerives_singleton_iff {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {t : List (ModalChar α)} :
    OneStepDerives 𝒜 [x] t ↔ (x, t) ∈ grammar 𝒜 := by
  constructor
  · rintro ⟨s', t', y, r, hrule, h1, h2⟩
    cases s' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, ht'⟩
      subst ht'
      simp only [List.nil_append, List.append_nil] at h2
      subst h2
      exact hrule
    | cons a s'' =>
      simp only [List.cons_append, List.cons.injEq] at h1
      have hlen := congrArg List.length h1.2
      simp at hlen
  · intro hrule
    exact OneStepDerives.of_rule hrule

private theorem mem_reachIter_mono {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) :
    ∀ (n : ℕ) (cur : List (ModalChar α)) {z : ModalChar α},
      z ∈ cur → z ∈ reachIter axList chars n cur
  | 0, _, _, hz => hz
  | n + 1, cur, _, hz =>
    mem_reachIter_mono axList chars n (reachStep axList chars cur)
      (List.mem_append_left _ hz)

private theorem reachIter_sound {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) {x : ModalChar α} :
    ∀ (n : ℕ) (cur : List (ModalChar α)),
      (∀ y ∈ cur, [y] ∈ charLang ({ax | ax ∈ axList} : Set (AxiomSchema α)) x) →
      ∀ z ∈ reachIter axList chars n cur,
        [z] ∈ charLang ({ax | ax ∈ axList} : Set (AxiomSchema α)) x
  | 0, _, hcur, _, hz => hcur _ hz
  | n + 1, cur, hcur, z, hz => by
    apply reachIter_sound axList chars n (reachStep axList chars cur) _ z hz
    intro w hw
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact hcur w hw₁
    · rcases List.mem_filter.mp hw₂ with ⟨_, hstep⟩
      rcases List.any_eq_true.mp hstep with ⟨y, hy, hrule⟩
      have hry := hasDirectRuleBool_eq_true_iff.mp hrule
      exact Relation.ReflTransGen.tail (hcur y hy) (OneStepDerives.of_rule hry)

/-- A valid step chain starting at `x` and ending at `z` in a simple grammar. -/
private inductive SimpleChain {α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ModalChar α → ModalChar α → List (ModalChar α) → Prop
  | nil (x : ModalChar α) : SimpleChain 𝒜 x x []
  | cons {x y z : ModalChar α} {l : List (ModalChar α)} :
      (x, [y]) ∈ grammar 𝒜 → SimpleChain 𝒜 y z l → SimpleChain 𝒜 x z (y :: l)

private theorem SimpleChain.snoc {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x y z : ModalChar α} {l : List (ModalChar α)}
    (hc : SimpleChain 𝒜 x y l) (hstep : (y, [z]) ∈ grammar 𝒜) :
    SimpleChain 𝒜 x z (l ++ [z]) := by
  induction hc with
  | nil _ => exact .cons hstep (.nil z)
  | cons hr _ ih => exact .cons hr (ih hstep)

private theorem exists_simpleChain_of_grammarDerives {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {x z : ModalChar α}
    (hd : GrammarDerives 𝒜 [x] [z]) :
    ∃ l : List (ModalChar α), SimpleChain 𝒜 x z l := by
  suffices ∀ s, GrammarDerives 𝒜 [x] s → ∀ z, s = [z] →
      ∃ l : List (ModalChar α), SimpleChain 𝒜 x z l from
    this [z] hd z rfl
  intro s hder
  induction hder with
  | refl =>
    intro z hz
    rcases List.cons.inj hz with ⟨rfl, _⟩
    exact ⟨[], .nil x⟩
  | @tail u v huv hstep ih =>
    intro z hv
    subst hv
    rcases charLang_simple_length_le_one hS huv with rfl | ⟨y, rfl⟩
    · rcases hstep with ⟨s', t', c, r, _, h1, _⟩
      have hlen := congrArg List.length h1; simp at hlen
    · rcases ih y rfl with ⟨l, hchain⟩
      exact ⟨l ++ [z], hchain.snoc (oneStepDerives_singleton_iff.mp hstep)⟩

private theorem SimpleChain.split_of_mem {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x z w : ModalChar α} {l : List (ModalChar α)}
    (hc : SimpleChain 𝒜 x z l) (hw : w ∈ l) :
    ∃ l₁ l₂ : List (ModalChar α), l = l₁ ++ w :: l₂ ∧ SimpleChain 𝒜 w z l₂ := by
  induction hc with
  | nil _ => cases hw
  | @cons a b c l' hr hc' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨[], l', rfl, hc'⟩
    · rcases ih hw' with ⟨l₁, l₂, hl', hc₂⟩
      exact ⟨b :: l₁, l₂, by simp [hl'], hc₂⟩

private theorem exists_nodup_simpleChain {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x z : ModalChar α} {l : List (ModalChar α)} (hc : SimpleChain 𝒜 x z l) :
    ∃ l' : List (ModalChar α), (x :: l').Nodup ∧ SimpleChain 𝒜 x z l' := by
  classical
  induction n : l.length using Nat.strong_induction_on generalizing x l with
  | ind n ih =>
    cases hc with
    | nil => exact ⟨[], by simp, .nil _⟩
    | @cons _ y _ rest hr hc_rest =>
      rcases ih rest.length (by simp [← n]) hc_rest rfl with ⟨l', hnd', hc'⟩
      by_cases hx : x ∈ y :: l'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨l', hnd', hc'⟩
        · rcases hc'.split_of_mem hx' with ⟨l₁, l₂, hl', hc₂⟩
          have hnd₂ : (x :: l₂).Nodup := by
            have h1 : (l₁ ++ x :: l₂).Nodup := by
              rw [← hl']; exact (List.nodup_cons.mp hnd').2
            exact (List.nodup_append.mp h1).2.1
          exact ⟨l₂, hnd₂, hc₂⟩
      · exact ⟨y :: l', List.nodup_cons.mpr ⟨hx, hnd'⟩, .cons hr hc'⟩

private theorem mem_reachIter_of_simpleChain {α : Type*} [DecidableEq α]
    (axList : List (AxiomSchema α)) (chars : List (ModalChar α)) (hchars : ∀ z, z ∈ chars) :
    ∀ {x z : ModalChar α} {l : List (ModalChar α)},
      SimpleChain ({ax | ax ∈ axList} : Set (AxiomSchema α)) x z l →
      ∀ cur : List (ModalChar α), x ∈ cur →
        z ∈ reachIter axList chars l.length cur := by
  intro x z l hc
  induction hc with
  | nil _ => intro cur hx; exact hx
  | @cons a b c rest hr _ ih =>
    intro cur ha
    have hb : b ∈ reachStep axList chars cur := by
      apply List.mem_append_right
      exact List.mem_filter.mpr
        ⟨hchars b, List.any_eq_true.mpr ⟨a, ha, hasDirectRuleBool_eq_true_iff.mpr hr⟩⟩
    exact ih (reachStep axList chars cur) hb

theorem mem_reachableChars_iff {α : Type*} [DecidableEq α] {axList : List (AxiomSchema α)}
    {chars : List (ModalChar α)} (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set _))
    (hchars : ∀ z, z ∈ chars) {x z : ModalChar α} :
    z ∈ reachableChars axList chars x ↔
      [z] ∈ charLang ({ax | ax ∈ axList} : Set (AxiomSchema α)) x := by
  constructor
  · intro hz
    exact reachIter_sound axList chars chars.length [x]
      (fun y hy => by
        rw [List.mem_singleton.mp hy]; exact singleton_mem_charLang _ x) z hz
  · intro hz
    rcases exists_simpleChain_of_grammarDerives hS hz with ⟨l, hchain⟩
    rcases exists_nodup_simpleChain hchain with ⟨l', hnd, hchain'⟩
    have hlen_le : l'.length ≤ chars.length := by
      have hcard : (x :: l').toFinset.card ≤ chars.toFinset.card :=
        Finset.card_le_card (fun c _ => List.mem_toFinset.mpr (hchars c))
      have hnd_card : (x :: l').toFinset.card = (x :: l').length :=
        List.toFinset_card_of_nodup hnd
      have hcl : chars.toFinset.card ≤ chars.length := List.toFinset_card_le chars
      simp only [List.length_cons] at hnd_card
      omega
    have hmem_l' : z ∈ reachIter axList chars l'.length [x] :=
      mem_reachIter_of_simpleChain axList chars hchars hchain' [x] List.mem_cons_self
    have hsplit : ∀ (a b : ℕ) (cur : List (ModalChar α)),
        reachIter axList chars (a + b) cur =
          reachIter axList chars b (reachIter axList chars a cur) := by
      intro a
      induction a with
      | zero => intro b cur; simp [reachIter]
      | succ a ih =>
        intro b cur
        rw [Nat.succ_add]
        exact ih b (reachStep axList chars cur)
    have hadd : l'.length + (chars.length - l'.length) = chars.length := by omega
    rw [reachableChars, ← hadd, hsplit]
    exact mem_reachIter_mono axList chars _ _ hmem_l'

/-- Zero-axiom computable check whether `[] ∈ charLang {ax | ax ∈ axList} x` in a simple grammar. -/
def simpleCharLangNilBool {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) (x : ModalChar α) : Bool :=
  (reachableChars axList chars x).any (fun y => hasDirectRuleBool axList y [])

theorem simpleCharLangNilBool_eq_true_iff {α : Type*} [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) {x : ModalChar α} :
    simpleCharLangNilBool axList chars x = true ↔
      [] ∈ charLang ({ax | ax ∈ axList} : Set (AxiomSchema α)) x := by
  simp only [simpleCharLangNilBool, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hrule⟩
    have hy' := (mem_reachableChars_iff hS hchars).mp hy
    have hr' := hasDirectRuleBool_eq_true_iff.mp hrule
    exact Relation.ReflTransGen.tail hy' (OneStepDerives.of_rule hr')
  · intro hnil
    suffices ∀ s, GrammarDerives ({ax | ax ∈ axList} : Set (AxiomSchema α)) [x] s →
        s = [] → ∃ y ∈ reachableChars axList chars x, hasDirectRuleBool axList y [] = true from
      this [] hnil rfl
    intro s hder
    induction hder with
    | refl => intro h; cases h
    | @tail u v huv hstep ih =>
      intro hv; subst hv
      rcases charLang_simple_length_le_one hS huv with rfl | ⟨y, rfl⟩
      · exact ih rfl
      · exact ⟨y, (mem_reachableChars_iff hS hchars).mpr huv,
          hasDirectRuleBool_eq_true_iff.mpr (oneStepDerives_singleton_iff.mp hstep)⟩

/-- Zero-axiom computable check for `HasPropPath {ax | ax ∈ axList} ↑R x w₀ u₀` in a simple
intuitionistic grammar logic (implementing `hasPropPath_simple_iff`). -/
def hasPropPathBool {α : Type*} [DecidableEq α] (axList : List (AxiomSchema α))
    (chars : List (ModalChar α)) (R : List (RelAtom ℕ α))
    (x : ModalChar α) (w₀ u₀ : ℕ) : Bool :=
  (decide (w₀ = u₀) && simpleCharLangNilBool axList chars x) ||
  (reachableChars axList chars x).any (fun y =>
    R.any (fun r => decide (r = ⟨w₀, y, u₀⟩) || decide (r = ⟨u₀, y.conv, w₀⟩)))

theorem hasPropPathBool_eq_true_iff {α : Type*} [DecidableEq α]
    {axList : List (AxiomSchema α)} {chars : List (ModalChar α)}
    (hS : IsSimpleGrammarLogic ({ax | ax ∈ axList} : Set (AxiomSchema α)))
    (hchars : ∀ z, z ∈ chars) {R : List (RelAtom ℕ α)} {x : ModalChar α} {w₀ u₀ : ℕ} :
    hasPropPathBool axList chars R x w₀ u₀ = true ↔
      HasPropPath ({ax | ax ∈ axList} : Set (AxiomSchema α)) ↑R x w₀ u₀ := by
  rw [hasPropPath_simple_iff hS]
  simp only [hasPropPathBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, simpleCharLangNilBool_eq_true_iff hS hchars,
    mem_reachableChars_iff hS hchars, Multiset.mem_coe]
  constructor
  · rintro (h | ⟨y, hy, r, hr, rfl | rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, Or.inl hr⟩
    · exact Or.inr ⟨y, hy, Or.inr hr⟩
  · rintro (h | ⟨y, hy, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, ⟨w₀, y, u₀⟩, h1, Or.inl rfl⟩
    · exact Or.inr ⟨y, hy, ⟨u₀, y.conv, w₀⟩, h2, Or.inr rfl⟩

/-! ### Zero-Axiom Computable Decision Procedure for $\preceq$ (`BoundedLe`) -/

/-- Check whether `f : ℕ → ℕ` is a sequent morphism from `s₁` to `s₂` relative to `s₀`. -/
def checkIsSeqMorphismBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (s₀ s₁ s₂ : SeqState P α) (f : ℕ → ℕ) : Bool :=
  s₀.labelsList.all (fun u => decide (f u = u)) &&
  s₁.ctx.all (fun lf => s₂.ctx.any (fun lf' => decide (lf' = ⟨f lf.label, lf.form⟩))) &&
  decide (f s₁.conclLabel = s₂.conclLabel) &&
  s₁.rels.all (fun r => s₂.rels.any (fun r' => decide (r' = r.mapLabel f)))

theorem checkIsSeqMorphismBool_eq_true_iff {P α : Type*} [DecidableEq P] [DecidableEq α]
    {s₀ s₁ s₂ : SeqState P α} {f : ℕ → ℕ} :
    checkIsSeqMorphismBool s₀ s₁ s₂ f = true ↔
      IsSeqMorphism s₀.toSequent s₁.toSequent s₂.toSequent f := by
  simp only [checkIsSeqMorphismBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, isSeqMorphism_iff, SeqState.toSequent, Multiset.mem_coe]
  constructor
  · rintro ⟨⟨⟨hfix, hctx⟩, hconcl⟩, hrels⟩
    refine ⟨fun u hu => hfix u (SeqState.mem_labelsList_iff.mpr hu), fun u B hmem => ?_,
      hconcl, fun r hr => ?_⟩
    · rcases hctx ⟨u, B⟩ hmem with ⟨lf', hlf', rfl⟩; exact hlf'
    · rcases hrels r hr with ⟨r', hr', rfl⟩; exact hr'
  · rintro ⟨hfix, hctx, hconcl, hrels⟩
    refine ⟨⟨⟨fun u hu => hfix u (SeqState.mem_labelsList_iff.mp hu), fun lf hlf => ?_⟩,
      hconcl⟩, fun r hr => ?_⟩
    · exact ⟨⟨f lf.label, lf.form⟩, hctx lf.label lf.form hlf, rfl⟩
    · exact ⟨r.mapLabel f, hrels r hr, rfl⟩

/-- Recursively search all assignments of labels in `dom` to values in `cod`, starting from base
map `f`, testing predicate `pred`. -/
def existsMapBool (cod : List ℕ) (pred : (ℕ → ℕ) → Bool) : List ℕ → (ℕ → ℕ) → Bool
  | [], f => pred f
  | u :: rest, f =>
    cod.any (fun v => existsMapBool cod pred rest (fun z => if z = u then v else f z))

private theorem existsMapBool_sound {cod : List ℕ} {pred : (ℕ → ℕ) → Bool} :
    ∀ (dom : List ℕ) (f : ℕ → ℕ),
      existsMapBool cod pred dom f = true → ∃ g : ℕ → ℕ, pred g = true
  | [], f, h => ⟨f, h⟩
  | u :: rest, f, h => by
    rcases List.any_eq_true.mp h with ⟨v, _, hv⟩
    exact existsMapBool_sound rest _ hv

private theorem existsMapBool_complete {cod : List ℕ} {pred : (ℕ → ℕ) → Bool}
    (g : ℕ → ℕ) (hg : pred g = true) :
    ∀ (dom : List ℕ) (f : ℕ → ℕ),
      (∀ z ∈ dom, g z ∈ cod) →
      (∀ z, z ∉ dom → f z = g z) →
      (∀ f₁ f₂, (∀ z, f₁ z = f₂ z) → pred f₁ = pred f₂) →
      existsMapBool cod pred dom f = true
  | [], f, _, hagree, hcong => by
    rw [existsMapBool, hcong f g (fun z => hagree z (by simp))]
    exact hg
  | u :: rest, f, hcod, hagree, hcong => by
    simp only [existsMapBool, List.any_eq_true]
    refine ⟨g u, hcod u List.mem_cons_self, ?_⟩
    by_cases hu : u ∈ rest
    · refine existsMapBool_complete g hg rest _
        (fun z hz => hcod z (List.mem_cons_of_mem u hz)) ?_ hcong
      intro z hz
      have hne : z ≠ u := fun h => hz (h ▸ hu)
      simp only [hne, ↓reduceIte]
      exact hagree z (fun h => (List.mem_cons.mp h).elim hne hz)
    · refine existsMapBool_complete g hg rest _
        (fun z hz => hcod z (List.mem_cons_of_mem u hz)) ?_ hcong
      intro z hz
      by_cases hzu : z = u
      · subst hzu; simp
      · simp only [hzu, ↓reduceIte]
        exact hagree z (fun h => (List.mem_cons.mp h).elim hzu hz)

/-- Zero-axiom computable decision procedure for
`BoundedLe s₀.toSequent s₁.toSequent s₂.toSequent`. -/
def decideBoundedLeBool {P α : Type*} [DecidableEq P] [DecidableEq α]
    (s₀ s₁ s₂ : SeqState P α) : Bool :=
  decide (s₁.conclForm = s₂.conclForm) &&
    let dom := s₁.labelsList.filter (fun u => !(s₀.labelsList.any (fun v => decide (v = u))))
    existsMapBool s₂.labelsList (checkIsSeqMorphismBool s₀ s₁ s₂) dom id

theorem decideBoundedLeBool_eq_true_iff {P α : Type*} [DecidableEq P] [DecidableEq α]
    {s₀ s₁ s₂ : SeqState P α} :
    decideBoundedLeBool s₀ s₁ s₂ = true ↔
      BoundedLe s₀.toSequent s₁.toSequent s₂.toSequent := by
  simp only [decideBoundedLeBool, Bool.and_eq_true, decide_eq_true_eq, boundedLe_iff,
    SeqState.toSequent]
  constructor
  · rintro ⟨hA, hex⟩
    rcases existsMapBool_sound _ _ hex with ⟨f, hf⟩
    exact ⟨hA, f, checkIsSeqMorphismBool_eq_true_iff.mp hf⟩
  · rintro ⟨hA, g, hg⟩
    refine ⟨hA, ?_⟩
    let dom := s₁.labelsList.filter (fun u => !(s₀.labelsList.any (fun v => decide (v = u))))
    let g' : ℕ → ℕ := fun z => if z ∈ dom then g z else z
    have hdom_mem : ∀ z, z ∈ dom ↔ z ∈ s₁.toSequent.labels ∧ z ∉ s₀.toSequent.labels := by
      intro z
      simp only [dom, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
        SeqState.mem_labelsList_iff]
      constructor
      · rintro ⟨h1, h0⟩
        exact ⟨h1, fun hz => h0 z hz rfl⟩
      · rintro ⟨h1, h0⟩
        exact ⟨h1, fun v hv hveq => h0 (hveq ▸ hv)⟩
    have hg'_morph : IsSeqMorphism s₀.toSequent s₁.toSequent s₂.toSequent g' := by
      have hag1 : ∀ z ∈ s₁.toSequent.labels, g' z = g z := by
        intro z hz
        by_cases hz0 : z ∈ s₀.toSequent.labels
        · have hnd : z ∉ dom := fun h => ((hdom_mem z).mp h).2 hz0
          simp only [g', hnd, ↓reduceIte]
          exact (hg.1 z hz0).symm
        · have hd : z ∈ dom := (hdom_mem z).mpr ⟨hz, hz0⟩
          simp only [g', hd, ↓reduceIte]
      refine ⟨fun u hu => ?_, fun u B hmem => ?_, ?_, fun r hr => ?_⟩
      · have hnd : u ∉ dom := fun h => ((hdom_mem u).mp h).2 hu
        simp [g', hnd]
      · have hu1 : u ∈ s₁.toSequent.labels := Or.inl (Or.inr ⟨⟨u, B⟩, hmem, rfl⟩)
        rw [hag1 u hu1]; exact hg.2.1 u B hmem
      · have hc1 : s₁.toSequent.conclLabel ∈ s₁.toSequent.labels := Or.inr rfl
        rw [hag1 _ hc1]; exact hg.2.2.1
      · have hs1 : r.src ∈ s₁.toSequent.labels := Or.inl (Or.inl ⟨r, hr, Or.inl rfl⟩)
        have ht1 : r.tgt ∈ s₁.toSequent.labels := Or.inl (Or.inl ⟨r, hr, Or.inr rfl⟩)
        have hreq : r.mapLabel g' = r.mapLabel g := by
          cases r; simp only [relAtom_mapLabel_def, hag1 _ hs1, hag1 _ ht1]
        rw [hreq]; exact hg.2.2.2 r hr
    have hcod : ∀ z ∈ dom, g' z ∈ s₂.labelsList := by
      intro z hz
      have hz1 : z ∈ s₁.toSequent.labels := ((hdom_mem z).mp hz).1
      rw [SeqState.mem_labelsList_iff]
      rcases hz1 with (⟨r, hr, rfl | rfl⟩ | ⟨lf, hlf, rfl⟩) | rfl
      · exact Or.inl (Or.inl ⟨r.mapLabel g', hg'_morph.2.2.2 r hr, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨r.mapLabel g', hg'_morph.2.2.2 r hr, Or.inr rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨g' lf.label, lf.form⟩, hg'_morph.2.1 lf.label lf.form hlf, rfl⟩)
      · exact Or.inr (Set.mem_singleton_iff.mpr hg'_morph.2.2.1)
    have hcong : ∀ f₁ f₂ : ℕ → ℕ, (∀ z, f₁ z = f₂ z) →
        checkIsSeqMorphismBool s₀ s₁ s₂ f₁ = checkIsSeqMorphismBool s₀ s₁ s₂ f₂ := by
      intro f₁ f₂ hfeq
      have hf : f₁ = f₂ := funext hfeq
      rw [hf]
    exact existsMapBool_complete g' (checkIsSeqMorphismBool_eq_true_iff.mpr hg'_morph)
      dom id hcod (fun z hz => by simp [g', hz]) hcong

/-! ### List Splitting Helper for Context Formula Selection -/

/-- Enumerate all decompositions `(lf, rest)` of a list `l` obtained by picking one element `lf`
and collecting the remaining elements `rest`. -/
def listSplits {β : Type*} : List β → List (β × List β)
  | [] => []
  | a :: l => (a, l) :: (listSplits l).map (fun p => (p.1, a :: p.2))

theorem listSplits_perm {β : Type*} :
    ∀ {l : List β} {a : β} {rest : List β}, (a, rest) ∈ listSplits l → (a :: rest).Perm l
  | [], _, _, h => nomatch h
  | b :: l, a, rest, h => by
    rcases List.mem_cons.mp h with heq | hmem
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact List.Perm.refl _
    · rcases List.mem_map.mp hmem with ⟨⟨a', r'⟩, hr', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact (List.Perm.swap b a' r').trans ((listSplits_perm hr').cons b)

theorem mem_listSplits_of_perm {β : Type*} :
    ∀ {l : List β} {a : β} {rest : List β},
      (a :: rest).Perm l → ∃ rest', (a, rest') ∈ listSplits l ∧ rest'.Perm rest
  | [], a, _, h => by cases h.length_eq
  | b :: l, a, rest, h => by
    have ha_mem : a ∈ b :: l := h.subset List.mem_cons_self
    rcases List.mem_cons.mp ha_mem with rfl | ha_l
    · exact ⟨l, List.mem_cons_self, (List.perm_cons a).mp h.symm⟩
    · rcases List.mem_iff_append.mp ha_l with ⟨l₁, l₂, rfl⟩
      have hperm_l : (a :: (l₁ ++ l₂)).Perm (l₁ ++ a :: l₂) :=
        List.perm_middle.symm
      rcases mem_listSplits_of_perm hperm_l with ⟨r', hr', hpr'⟩
      refine ⟨b :: r', List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, r'), hr', rfl⟩), ?_⟩
      have h1 : (a :: (b :: r')).Perm (b :: (l₁ ++ a :: l₂)) :=
        (List.Perm.swap b a r').trans ((hpr'.cons a |>.trans hperm_l).cons b)
      exact (List.perm_cons a).mp (h1.trans h.symm)

end Papers.arxiv_2210_17139
