module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.ColoredSearch
public import Papers.arxiv_2205_02749.ProofSearch

/-!
# Counterexamples for the Literal Syntax-Tree Coloring and Subformula-Size Claims

Establishes compiling, genuine-carrier counterexamples verifying two exact discrepancies in
`arXiv:2205.02749v1` when Algorithms 1–3 and Theorems 3–4 are read literally over syntax-tree
colorings `Formula.pcs` and subformula-cardinality size `StandpointImplication.size`:

1. **Incompleteness/Unsoundness of literal `pcs`-coloring (`err1Implication`)**:
   $\emptyset \vdash (\Box_{s_1} \neg p \lor \Box_{s_2} q) \lor \Diamond_\star(p \land \neg q)$
   is invalid (falsified on a two-precisification standpoint model) and underivable in
   $\mathsf{NS}(\mathcal{V})$, yet `coloredProve` returns `true` (indeed, no sequence of
   `ColoredProofStep` transitions from any proper coloring in `pcs` can ever saturate), whereas the
   component-indexed `prove` in `ProofSearch.lean` correctly returns `false`.
2. **Exponential step lower bound under `StandpointImplication.size` (`err2Formula`)**:
   A family of standpoint implications $\emptyset \vdash \varphi_d$ over a 1-standpoint alphabet
   satisfies `|⟨∅, err2Formula d⟩| ≤ 2 * d + 5` in `StandpointImplication.size` (`|S| + |sufo|`),
   yet possesses a proper coloring in `(err2Formula d).pcs` forcing `coloredProofSearch` (and any
   saturating `ColoredProofStep` sequence) to generate at least $2^d$ distinct nestings and take
   at least $2^d$ recursive calls, refuting any polynomial $O(|\Phi|^2)$ bound in
   `StandpointImplication.size` (`thm:termination`).

## Main declarations

- `Papers.arxiv_2205_02749.Err1Standpoint`, `err1Formula`, `err1Implication`,
  `err1Implication_not_valid`, `err1_not_derivable`, `err1_no_saturated_from_pcs`,
  `err1_coloredProve_eq_true`, `err1_prove_eq_false`: first discrepancy counterexample and
  repair comparison.
- `Papers.arxiv_2205_02749.err2Formula`, `err2Formula_size_le`, `err2ColoredFormula`,
  `err2ColoredFormula_mem_pcs`, `err2_saturated_nestings_ge`, `err2_coloredProofSearch_steps_ge`,
  `err2_refutes_poly_bound`, `err2_repaired_quadratic_bound`: second discrepancy exponential
  counterexample and quadratic repaired bound.

## Source correspondence

- `proof-search.tex` (Lemma 2, lines 67--71, and
  Theorem 3, item 1, lines 233--241): `err1_coloredProve_eq_true` vs.
  `err1Implication_not_valid`.
- `proof-search.tex` (Theorem 4, lines 318--351, and
  Corollary 1 proof, lines 365--366) and `stpoint-logic.tex` (Definition 2, lines 100--113):
  `err2Formula_size_le`, `err2_coloredProofSearch_steps_ge`,
  `err2_refutes_poly_bound`.
-/

public section

namespace Papers.arxiv_2205_02749

/-! ### Discrepancy 1: Soundness Failure of Literal `Formula.pcs` Coloring -/

/-- Three-standpoint alphabet $\{\star, s_1, s_2\}$ for the `pcs` counterexample. -/
inductive Err1Standpoint : Type where
  | star : Err1Standpoint
  | s₁ : Err1Standpoint
  | s₂ : Err1Standpoint
  deriving DecidableEq

instance instFintypeErr1Standpoint : Fintype Err1Standpoint where
  elems := {.star, .s₁, .s₂}
  complete x := by cases x <;> simp

/-- Formula
$(\Box_{s_1} \neg p \lor \Box_{s_2} q) \lor \Diamond_\star(p \land \neg q)$ with `p = false`,
`q = true`. -/
def err1Formula : Formula Bool Err1Standpoint :=
  .or (.or (.box .s₁ (.negAtom false)) (.box .s₂ (.atom true)))
    (.dia .star (.and (.atom false) (.negAtom true)))

private lemma err1Formula_eq :
    err1Formula =
      .or (.or (.box .s₁ (.negAtom false)) (.box .s₂ (.atom true)))
        (.dia .star (.and (.atom false) (.negAtom true))) := rfl

/-- Standpoint implication $\emptyset \vdash \varphi_{\mathrm{err1}}$. -/
def err1Implication : StandpointImplication Bool Err1Standpoint := ⟨∅, err1Formula⟩

private lemma err1Implication_eq : err1Implication = ⟨∅, err1Formula⟩ := rfl

/-- Explicit two-precisification counter-model falsifying `err1Formula` at `0`. -/
def err1CounterModel : StandpointModel Bool Err1Standpoint .star (Fin 2) where
  standpoints
    | .star => Set.univ
    | .s₁ => {0}
    | .s₂ => {1}
  val
    | false => {0}
    | true => {0}
  standpoints_nonempty s := by
    cases s with
    | star => exact ⟨0, Set.mem_univ _⟩
    | s₁ => exact ⟨0, Set.mem_singleton _⟩
    | s₂ => exact ⟨1, Set.mem_singleton _⟩
  universal_eq_univ := rfl

/-- `err1CounterModel` falsifies `err1Formula` at precisification `0`. -/
theorem err1_not_satisfied_at_zero : ¬ err1Formula.Satisfies err1CounterModel 0 := by
  rw [err1Formula_eq]
  simp only [Formula.satisfies_or, Formula.satisfies_box, Formula.satisfies_negAtom,
    Formula.satisfies_atom, Formula.satisfies_dia, Formula.satisfies_and, not_or, not_forall,
    not_exists, not_and]
  refine ⟨⟨⟨0, Set.mem_singleton 0, ?_⟩, ⟨1, Set.mem_singleton 1, ?_⟩⟩, fun π _ hp hnq ↦ ?_⟩
  · simp [err1CounterModel]
  · simp [err1CounterModel]
  · rcases π with ⟨_ | _ | m, hm⟩
    · exact hnq (by change (0 : Fin 2) ∈ _; simp [err1CounterModel])
    · simp [err1CounterModel] at hp
    · omega

/-- `err1Implication` is invalid over `Err1Standpoint`. -/
theorem err1Implication_not_valid : ¬ err1Implication.Valid .star := by
  intro hv
  exact err1_not_satisfied_at_zero
    (hv (Fin 2) err1CounterModel 0 (fun _ hγ ↦ by simp [err1Implication] at hγ))

/-- `err1Implication` is not derivable in $\mathsf{NS}(\mathcal{V})$. -/
theorem err1_not_derivable :
    ¬ (NestedSequent.ofImplication err1Implication).Derivable Err1Standpoint.star :=
  fun hd ↦ err1Implication_not_valid
    ((NestedSequent.valid_ofImplication_iff Err1Standpoint.star _).mp hd.valid)

/-- Left active proper coloring of `err1Formula` activating `p = false`. -/
def err1PhiL : ColoredFormula Bool Err1Standpoint :=
  .or (.or (.box .s₁ (.negAtom false .active) .active)
      (.box .s₂ (.atom true .active) .active) .active)
    (.dia .star (.and (.atom false .active) (.negAtom true .inactive) .active) .active) .active

/-- Right active proper coloring of `err1Formula` activating `¬q = ¬true`. -/
def err1PhiR : ColoredFormula Bool Err1Standpoint :=
  .or (.or (.box .s₁ (.negAtom false .active) .active)
      (.box .s₂ (.atom true .active) .active) .active)
    (.dia .star (.and (.atom false .inactive) (.negAtom true .active) .active) .active) .active

theorem err1Formula_properColoringList :
    err1Formula.properColoringList = [err1PhiL, err1PhiR] := by
  simp [err1Formula_eq, Formula.properColoringList_def, Formula.inactiveColoring_def,
    err1PhiL, err1PhiR]

theorem err1Formula_pcs_eq : err1Formula.pcs = {err1PhiL, err1PhiR} := by
  rw [Formula.pcs_def, err1Formula_properColoringList]; simp [List.toFinset_cons]

/-- For every proper coloring `φc ∈ err1Formula.pcs`, NO reachable colored sequent along ANY
rule-application order of `ColoredProofStep` can ever saturate. -/
theorem err1_no_saturated_from_pcs {φc : ColoredFormula Bool Err1Standpoint}
    (hφc : φc ∈ err1Formula.pcs) {Φ' : ColoredSequent Bool Err1Standpoint}
    (hreach : Relation.ReflTransGen (ColoredProofStep .star)
      (ColoredSequent.initial ∅ φc) Φ')
    (hsat : Φ'.IsSaturated .star) : False := by
  rw [ColoredSequent.isSaturated_def] at hsat
  rcases hsat with ⟨hid, hor, hand, hdia, _, hbox, _⟩
  have hmem₀ : φc ∈ Φ'.root :=
    mem_root_of_reflTransGen_step hreach (by simp [ColoredSequent.initial_root])
  have hroot0 : φc ∈ Φ'.component 0 := by simpa [ColoredSequent.component_zero] using hmem₀
  rw [err1Formula_pcs_eq, Finset.mem_insert, Finset.mem_singleton] at hφc
  rcases hφc with rfl | rfl
  · rcases hor 0 _ _ hroot0 with ⟨hleft, hdiaMem⟩
    rcases hor 0 _ _ hleft with ⟨hbox1, _⟩
    rcases hbox 0 .s₁ (.negAtom false .active) hbox1 with ⟨j₁, _, hj₁_neg⟩
    have hconj : ColoredFormula.and (.atom false .active) (.negAtom true .inactive) .active ∈
        (Φ'.nestings.get j₁).formulas :=
      hdia 0 .star _ j₁ hdiaMem (Or.inr (Or.inl rfl))
    rcases hand j₁.succ _ _ (by simpa [ColoredSequent.component_succ] using hconj) with
      ⟨_, hp⟩ | ⟨hc, _⟩
    · exact hid j₁.succ false hp (by simpa [ColoredSequent.component_succ] using hj₁_neg)
    · simp at hc
  · rcases hor 0 _ _ hroot0 with ⟨hleft, hdiaMem⟩
    rcases hor 0 _ _ hleft with ⟨_, hbox2⟩
    rcases hbox 0 .s₂ (.atom true .active) hbox2 with ⟨j₂, _, hj₂_pos⟩
    have hconj : ColoredFormula.and (.atom false .inactive) (.negAtom true .active) .active ∈
        (Φ'.nestings.get j₂).formulas :=
      hdia 0 .star _ j₂ hdiaMem (Or.inr (Or.inl rfl))
    rcases hand j₂.succ _ _ (by simpa [ColoredSequent.component_succ] using hconj) with
      ⟨hc, _⟩ | ⟨_, hnq⟩
    · simp at hc
    · exact hid j₂.succ true (by simpa [ColoredSequent.component_succ] using hj₂_pos) hnq

/-- Under literal `Formula.pcs` (`coloredProve`), `err1Implication` is accepted (`true`) despite
being invalid (`err1Implication_not_valid`) and unprovable (`err1_not_derivable`). -/
theorem err1_coloredProve_eq_true : coloredProve .star err1Implication = true := by
  rw [coloredProve_eq_true_iff, err1Implication_eq]
  intro φc hφc
  by_contra hne
  have hf : (coloredProofSearch Err1Standpoint.star (ColoredSequent.initial ∅ φc)).1 = false :=
    Bool.eq_false_iff.mpr hne
  have hprop :
      (ColoredSequent.initial (∅ : Finset (Sharpening Err1Standpoint)) φc).ProperlyColored :=
    ColoredSequent.properlyColored_initial ∅ (Formula.isProperlyColored_of_mem_pcs hφc)
  exact err1_no_saturated_from_pcs hφc (coloredProofSearch_reaches Err1Standpoint.star _)
    (coloredProofSearch_false_isSaturated hf hprop).1

/-- Repair comparison: component-indexed `prove` in `ProofSearch.lean` correctly rejects
`err1Implication` (`false`). -/
theorem err1_prove_eq_false : prove .star err1Implication = false := by
  rw [← Bool.not_eq_true, prove_eq_true_iff_valid (fun _ hγ ↦ by simp [err1Implication_eq] at hγ)]
  exact err1Implication_not_valid

/-! ### Discrepancy 2: Exponential Lower Bound vs. `StandpointImplication.size` on `pcs` -/

/-- Base spine of `k + 1` shared `atom false ∧ atom true` subformulae with subformula cardinality
`≤ k + 3`. -/
def err2Base : ℕ → Formula Bool Unit
  | 0 => .and (.atom false) (.atom true)
  | k + 1 => .or (err2Base 0) (err2Base k)

private lemma err2Base_zero : err2Base 0 = .and (.atom false) (.atom true) := by
  unfold err2Base; rfl
private lemma err2Base_succ (k : ℕ) : err2Base (k + 1) = .or (err2Base 0) (err2Base k) := by
  conv_lhs => rw [err2Base]

/-- Doubling disjunction tree of depth `k` over $\Box_{()} (\mathrm{err2Base}\ d)$. -/
def err2TreeFormula (d : ℕ) : ℕ → Formula Bool Unit
  | 0 => .box () (err2Base d)
  | k + 1 => .or (err2TreeFormula d k) (err2TreeFormula d k)

/-- Family $\varphi_d$ demonstrating $2^d$ distinct colored $\Box$-branches vs. linear `size`. -/
def err2Formula (d : ℕ) : Formula Bool Unit := err2TreeFormula d d

private lemma err2Formula_eq (d : ℕ) : err2Formula d = err2TreeFormula d d := by
  unfold err2Formula; rfl

private lemma err2Base_zero_subformulas_subset (k : ℕ) :
    (err2Base 0).subformulas ⊆ (err2Base k).subformulas := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [err2Base_succ, Formula.subformulas_or]
    exact ih.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

private lemma err2Base_sufoCard_le (k : ℕ) : (err2Base k).sufoCard ≤ k + 3 := by
  induction k with
  | zero =>
    rw [Formula.sufoCard_def, err2Base_zero, Formula.subformulas_and]
    have h1 := Finset.card_insert_le ((Formula.atom false : Formula Bool Unit).and (.atom true))
      ((Formula.atom false : Formula Bool Unit).subformulas ∪
        (.atom true : Formula Bool Unit).subformulas)
    have h2 := Finset.card_union_le (Formula.atom false : Formula Bool Unit).subformulas
      (Formula.atom true : Formula Bool Unit).subformulas
    have ha : (Formula.atom false : Formula Bool Unit).subformulas.card = 1 := by
      simp [Formula.subformulas_atom]
    have hb : (Formula.atom true : Formula Bool Unit).subformulas.card = 1 := by
      simp [Formula.subformulas_atom]
    omega
  | succ k ih =>
    rw [Formula.sufoCard_def, err2Base_succ, Formula.subformulas_or]
    have hunion : (err2Base 0).subformulas ∪ (err2Base k).subformulas = (err2Base k).subformulas :=
      Finset.union_eq_right.mpr (err2Base_zero_subformulas_subset k)
    rw [hunion]
    have hle :=
      Finset.card_insert_le (Formula.or (err2Base 0) (err2Base k)) (err2Base k).subformulas
    rw [Formula.sufoCard_def] at ih
    omega

/-- The sequent size $|\emptyset \vdash \varphi_d| = |\mathcal{S}| + |\mathrm{sufo}(\varphi_d)|$ is
at most `2 * d + 5`. -/
theorem err2Formula_size_le (d : ℕ) :
    (⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size ≤ 2 * d + 5 := by
  have htree : ∀ k : ℕ, (err2TreeFormula d k).sufoCard ≤ (err2Base d).sufoCard + 1 + k := by
    intro k
    induction k with
    | zero =>
      rw [Formula.sufoCard_def, err2TreeFormula, Formula.subformulas_box]
      have hle := Finset.card_insert_le (Formula.box () (err2Base d)) (err2Base d).subformulas
      rw [Formula.sufoCard_def]; omega
    | succ k ih =>
      rw [Formula.sufoCard_def, err2TreeFormula, Formula.subformulas_or, Finset.union_idempotent]
      have hle := Finset.card_insert_le
        (Formula.or (err2TreeFormula d k) (err2TreeFormula d k)) (err2TreeFormula d k).subformulas
      rw [Formula.sufoCard_def] at ih; omega
  have hsz := htree d
  have hbase := err2Base_sufoCard_le d
  rw [StandpointImplication.size_def, err2Formula_eq]
  simp only [Fintype.card_unit]
  omega

private def err2LeafAtom : Bool → ColoredFormula Bool Unit
  | false => .and (.atom false .active) (.atom true .inactive) .active
  | true => .and (.atom false .inactive) (.atom true .active) .active

private lemma err2LeafAtom_inj : Function.Injective err2LeafAtom := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

private lemma err2LeafAtom_mem_pcs (b : Bool) : err2LeafAtom b ∈ (err2Base 0).pcs := by
  rw [err2Base_zero, Formula.mem_pcs_iff]
  cases b with
  | false =>
    exact .andActiveLeft (.atom .active false) (.atom .inactive true)
  | true =>
    exact .andActiveRight (.atom .inactive false) (.atom .active true)

/-- Colored spine encoding the binary expansion of `m` over the first `d` bits. -/
def err2BaseColored : ℕ → ℕ → ColoredFormula Bool Unit
  | 0, _ => err2LeafAtom false
  | d + 1, m => .or (err2LeafAtom (decide (m % 2 = 1))) (err2BaseColored d (m / 2)) .active

private lemma err2BaseColored_erase (d m : ℕ) : (err2BaseColored d m).erase = err2Base d := by
  induction d generalizing m with
  | zero =>
    change (err2LeafAtom false).erase = err2Base 0
    simp [err2LeafAtom, err2Base_zero]
  | succ d ih =>
    rw [err2BaseColored, err2Base_succ, ColoredFormula.erase_or, ih]
    cases decide (m % 2 = 1) <;> simp [err2LeafAtom, err2Base_zero]

private lemma err2BaseColored_astSize (d m : ℕ) :
    (err2BaseColored d m).astSize = (err2Base d).astSize := by
  rw [← ColoredFormula.astSize_erase, err2BaseColored_erase]

private lemma err2BaseColored_mem_pcs (d m : ℕ) : err2BaseColored d m ∈ (err2Base d).pcs := by
  induction d generalizing m with
  | zero => exact err2LeafAtom_mem_pcs false
  | succ d ih =>
    rw [err2BaseColored, err2Base_succ, Formula.mem_pcs_iff]
    exact .or .active ((Formula.mem_pcs_iff _ _).mp (err2LeafAtom_mem_pcs _))
      ((Formula.mem_pcs_iff _ _).mp (ih _))

private lemma err2BaseColored_inj {d m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ d) (hm₂ : m₂ < 2 ^ d)
    (heq : err2BaseColored d m₁ = err2BaseColored d m₂) : m₁ = m₂ := by
  induction d generalizing m₁ m₂ with
  | zero => simp at hm₁ hm₂; omega
  | succ d ih =>
    rw [err2BaseColored, err2BaseColored] at heq
    injection heq with hl hr _
    have hbit : decide (m₁ % 2 = 1) = decide (m₂ % 2 = 1) := err2LeafAtom_inj hl
    have hdiv : m₁ / 2 = m₂ / 2 :=
      ih (by rw [Nat.pow_succ] at hm₁; omega) (by rw [Nat.pow_succ] at hm₂; omega) hr
    have hmod : m₁ % 2 = m₂ % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m₁ with h₁ | h₁ <;>
        rcases Nat.mod_two_eq_zero_or_one m₂ with h₂ | h₂ <;> simp_all
    omega

/-- Proper coloring tree of depth `k` starting at leaf index `offset`. -/
def err2ColoredTree (d : ℕ) : ℕ → ℕ → ColoredFormula Bool Unit
  | 0, m => .box () (err2BaseColored d m) .active
  | k + 1, m => .or (err2ColoredTree d k m) (err2ColoredTree d k (m + 2 ^ k)) .active

/-- Explicit proper coloring of `err2Formula d` embedding $2^d$ distinct colored $\Box$-subformulae.
-/
def err2ColoredFormula (d : ℕ) : ColoredFormula Bool Unit := err2ColoredTree d d 0

theorem err2ColoredFormula_mem_pcs (d : ℕ) : err2ColoredFormula d ∈ (err2Formula d).pcs := by
  have haux : ∀ k m, err2ColoredTree d k m ∈ (err2TreeFormula d k).pcs := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [err2ColoredTree, err2TreeFormula, Formula.mem_pcs_iff]
      exact .box .active () ((Formula.mem_pcs_iff _ _).mp (err2BaseColored_mem_pcs d m))
    | succ k ih =>
      intro m
      rw [err2ColoredTree, err2TreeFormula, Formula.mem_pcs_iff]
      exact .or .active ((Formula.mem_pcs_iff _ _).mp (ih m))
        ((Formula.mem_pcs_iff _ _).mp (ih (m + 2 ^ k)))
  exact haux d 0

private def hasNoNegAtomOrDia : ColoredFormula Bool Unit → Prop
  | .atom _ _ => True
  | .negAtom _ _ => False
  | .or a b _ => hasNoNegAtomOrDia a ∧ hasNoNegAtomOrDia b
  | .and a b _ => hasNoNegAtomOrDia a ∧ hasNoNegAtomOrDia b
  | .box _ a _ => hasNoNegAtomOrDia a
  | .dia _ _ _ => False

private lemma hasNoNegAtomOrDia_err2LeafAtom (b : Bool) : hasNoNegAtomOrDia (err2LeafAtom b) := by
  cases b <;> exact ⟨trivial, trivial⟩

private lemma hasNoNegAtomOrDia_err2BaseColored (d m : ℕ) :
    hasNoNegAtomOrDia (err2BaseColored d m) := by
  induction d generalizing m with
  | zero => exact hasNoNegAtomOrDia_err2LeafAtom false
  | succ d ih => exact ⟨hasNoNegAtomOrDia_err2LeafAtom _, ih _⟩

private lemma hasNoNegAtomOrDia_err2ColoredTree (d k m : ℕ) :
    hasNoNegAtomOrDia (err2ColoredTree d k m) := by
  induction k generalizing m with
  | zero => exact hasNoNegAtomOrDia_err2BaseColored d m
  | succ k ih => exact ⟨ih m, ih _⟩

private def err2InUniverse (U : Finset (ColoredFormula Bool Unit))
    (Φ : ColoredSequent Bool Unit) : Prop :=
  (∀ ψc ∈ Φ.root, ψc ∈ U) ∧ ∀ N ∈ Φ.nestings, ∀ ψc ∈ N.formulas, ψc ∈ U

private lemma err2_mem_u_of_component {U : Finset (ColoredFormula Bool Unit)}
    {Φ : ColoredSequent Bool Unit} (hU : err2InUniverse U Φ)
    {i : Fin (Φ.nestings.length + 1)} {ψc : ColoredFormula Bool Unit}
    (hm : ψc ∈ Φ.component i) : ψc ∈ U := by
  refine Fin.cases ?_ ?_ i hm
  · intro hr; exact hU.1 ψc (by simpa using hr)
  · intro j hj; exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψc (by simpa using hj)

private lemma err2_inUniverse_addFormulas {U : Finset (ColoredFormula Bool Unit)}
    {Φ : ColoredSequent Bool Unit} {i : Fin (Φ.nestings.length + 1)}
    {Δ : Multiset (ColoredFormula Bool Unit)} (hU : err2InUniverse U Φ)
    (hΔ : ∀ χc ∈ Δ, χc ∈ U) : err2InUniverse U (Φ.addFormulas i Δ) := by
  refine Fin.cases ?_ ?_ i
  · rw [ColoredSequent.addFormulas_zero]
    refine ⟨fun ψc hm ↦ ?_, hU.2⟩
    rcases Multiset.mem_add.mp hm with hd | hr
    · exact hΔ ψc hd
    · exact hU.1 ψc hr
  · intro j
    rw [ColoredSequent.addFormulas_succ]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_or_eq_of_mem_set hN with hmem | rfl
    · exact hU.2 N hmem ψc hm
    · rcases Multiset.mem_add.mp hm with hd | hn
      · exact hΔ ψc hd
      · exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψc hn

private lemma err2_inUniverse_step {U : Finset (ColoredFormula Bool Unit)}
    (hclosed : ∀ ψc ∈ U, ψc.subformulas ⊆ U) {Φ Φ' : ColoredSequent Bool Unit}
    (h : ColoredProofStep () Φ Φ') (hU : err2InUniverse U Φ) : err2InUniverse U Φ' := by
  cases h with
  | orStep _ hmem _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    refine err2_inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · simp
    · rw [Multiset.mem_singleton.mp hχ']; simp
  | andLeftStep _ hmem _ _ _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    refine err2_inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | andRightStep _ hmem _ _ _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    refine err2_inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStep _ hmem _ _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    refine err2_inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStarStep _ hmem _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    refine err2_inUniverse_addFormulas hU fun χc hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | boxStep _ hmem _ _ =>
    have hsub := hclosed _ (err2_mem_u_of_component hU hmem)
    rw [ColoredSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψc hm
    · rw [List.mem_singleton.mp hsing] at hm
      rw [Multiset.mem_singleton.mp hm]
      exact hsub (by simp)
  | nestStep _ _ _ =>
    rw [ColoredSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψc hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψc hm
    · rw [List.mem_singleton.mp hsing] at hm; simp at hm

private lemma no_box_mem_subformulas_err2LeafAtom (b : Bool) {s : Unit}
    {χc : ColoredFormula Bool Unit} {c : Color} :
    ColoredFormula.box s χc c ∉ (err2LeafAtom b).subformulas := by
  cases b <;> simp [err2LeafAtom]

private lemma no_box_mem_subformulas_err2BaseColored (d m : ℕ) {s : Unit}
    {χc : ColoredFormula Bool Unit} {c : Color} :
    ColoredFormula.box s χc c ∉ (err2BaseColored d m).subformulas := by
  induction d generalizing m with
  | zero => exact no_box_mem_subformulas_err2LeafAtom false
  | succ d ih =>
    intro hm
    simp only [err2BaseColored, ColoredFormula.subformulas_or, Finset.mem_insert,
      Finset.mem_union] at hm
    rcases hm with hc | hm | hm
    · cases hc
    · exact no_box_mem_subformulas_err2LeafAtom _ hm
    · exact ih _ hm

private lemma box_mem_subformulas_err2ColoredTree (d k m : ℕ) {s : Unit}
    {χc : ColoredFormula Bool Unit} {c : Color}
    (hm : ColoredFormula.box s χc c ∈ (err2ColoredTree d k m).subformulas) :
    ∃ r < 2 ^ k, χc = err2BaseColored d (m + r) := by
  induction k generalizing m with
  | zero =>
    simp only [err2ColoredTree, ColoredFormula.subformulas_box, Finset.mem_insert] at hm
    rcases hm with hc | hsub
    · cases hc; exact ⟨0, Nat.one_pos, rfl⟩
    · exact False.elim (no_box_mem_subformulas_err2BaseColored d m hsub)
  | succ k ih =>
    simp only [err2ColoredTree, ColoredFormula.subformulas_or, Finset.mem_insert,
      Finset.mem_union] at hm
    rcases hm with hc | hm | hm
    · cases hc
    · rcases ih m hm with ⟨r, hr, hreq⟩
      exact ⟨r, lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)), hreq⟩
    · rcases ih (m + 2 ^ k) hm with ⟨r, hr, hreq⟩
      refine ⟨2 ^ k + r, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · simpa [Nat.add_assoc] using hreq

private lemma err2_invariant_step {d : ℕ} {Φ Φ' : ColoredSequent Bool Unit}
    (hstep : ColoredProofStep () Φ Φ')
    (hU : err2InUniverse (err2ColoredFormula d).subformulas Φ)
    (hno : ∀ i (ψc : ColoredFormula Bool Unit), ψc ∈ Φ.component i → hasNoNegAtomOrDia ψc)
    (hbd : ∀ N ∈ Φ.nestings, ∀ ψc ∈ N.formulas, ψc.astSize ≤ (err2Base d).astSize)
    (huniq : ∀ N ∈ Φ.nestings, ∀ χ₁ ∈ N.formulas, ∀ χ₂ ∈ N.formulas,
      χ₁.astSize = (err2Base d).astSize → χ₂.astSize = (err2Base d).astSize → χ₁ = χ₂) :
    err2InUniverse (err2ColoredFormula d).subformulas Φ' ∧
    (∀ i (ψc : ColoredFormula Bool Unit), ψc ∈ Φ'.component i → hasNoNegAtomOrDia ψc) ∧
    (∀ N ∈ Φ'.nestings, ∀ ψc ∈ N.formulas, ψc.astSize ≤ (err2Base d).astSize) ∧
    (∀ N ∈ Φ'.nestings, ∀ χ₁ ∈ N.formulas, ∀ χ₂ ∈ N.formulas,
      χ₁.astSize = (err2Base d).astSize → χ₂.astSize = (err2Base d).astSize → χ₁ = χ₂) := by
  have hU' : err2InUniverse (err2ColoredFormula d).subformulas Φ' :=
    err2_inUniverse_step (fun _ h ↦ ColoredFormula.subformulas_subset_of_mem h) hstep hU
  refine ⟨hU', ?_⟩
  have hadd_no : ∀ (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (ColoredFormula Bool Unit)),
      (∀ χ ∈ Δ, hasNoNegAtomOrDia χ) →
      ∀ k (ψc : ColoredFormula Bool Unit), ψc ∈ (Φ.addFormulas i Δ).component k →
        hasNoNegAtomOrDia ψc := by
    intro i Δ hΔ
    refine Fin.cases ?_ ?_ i
    · rw [ColoredSequent.addFormulas_zero]
      intro k ψc hm
      refine Fin.cases ?_ ?_ k hm
      · simp only [ColoredSequent.component_zero, Multiset.mem_add]
        rintro (hd | hr)
        · exact hΔ ψc hd
        · exact hno 0 ψc (by simpa using hr)
      · intro j hj
        exact hno j.succ ψc (by simpa using hj)
    · intro j
      rw [ColoredSequent.addFormulas_succ]
      intro k ψc hm
      refine Fin.cases ?_ ?_ k hm
      · intro hr
        exact hno 0 ψc (by simpa using hr)
      · intro j' hj'
        simp only [ColoredSequent.component_succ, List.get_eq_getElem, List.getElem_set] at hj'
        split_ifs at hj' with heq
        · simp only [Multiset.mem_add] at hj'
          rcases hj' with hd | hn
          · exact hΔ ψc hd
          · exact hno j.succ ψc (by simpa [List.get_eq_getElem] using hn)
        · have hj'_lt : j'.1 < Φ.nestings.length := by simpa using j'.2
          refine hno (Fin.succ ⟨j'.1, hj'_lt⟩) ψc ?_
          rw [ColoredSequent.component_succ]
          simpa [List.get_eq_getElem] using hj'
  have hadd_nest : ∀ (j : Fin Φ.nestings.length) (Δ : Multiset (ColoredFormula Bool Unit)),
      (∀ χ ∈ Δ, χ.astSize < (err2Base d).astSize) →
      (∀ N ∈ (Φ.addFormulas j.succ Δ).nestings, ∀ ψc ∈ N.formulas,
        ψc.astSize ≤ (err2Base d).astSize) ∧
      (∀ N ∈ (Φ.addFormulas j.succ Δ).nestings, ∀ χ₁ ∈ N.formulas, ∀ χ₂ ∈ N.formulas,
        χ₁.astSize = (err2Base d).astSize → χ₂.astSize = (err2Base d).astSize → χ₁ = χ₂) := by
    intro j Δ hΔ
    rw [ColoredSequent.addFormulas_succ]
    refine ⟨fun N hN ψc hm ↦ ?_, fun N hN χ₁ h₁ χ₂ h₂ hs₁ hs₂ ↦ ?_⟩
    · rcases List.mem_or_eq_of_mem_set hN with hmem | rfl
      · exact hbd N hmem ψc hm
      · rcases Multiset.mem_add.mp hm with hd | hn
        · exact Nat.le_of_lt (hΔ ψc hd)
        · exact hbd (Φ.nestings.get j) (List.get_mem _ _) ψc hn
    · rcases List.mem_or_eq_of_mem_set hN with hmem | rfl
      · exact huniq N hmem χ₁ h₁ χ₂ h₂ hs₁ hs₂
      · rcases Multiset.mem_add.mp h₁ with hd₁ | hn₁
        · exact False.elim (Nat.ne_of_lt (hΔ χ₁ hd₁) hs₁)
        · rcases Multiset.mem_add.mp h₂ with hd₂ | hn₂
          · exact False.elim (Nat.ne_of_lt (hΔ χ₂ hd₂) hs₂)
          · exact huniq (Φ.nestings.get j) (List.get_mem _ _) χ₁ hn₁ χ₂ hn₂ hs₁ hs₂
  cases hstep with
  | @orStep i φc ψc _ hmem _ =>
    have hno_or := hno i _ hmem
    refine ⟨hadd_no i (φc ::ₘ {ψc}) fun χ hχ ↦ ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hχ with rfl | hχ'
      · exact hno_or.1
      · rw [Multiset.mem_singleton.mp hχ']; exact hno_or.2
    · refine Fin.cases (fun _ ↦ ?_) (fun j hmj ↦ ?_) i hmem
      · rw [ColoredSequent.addFormulas_zero]; exact ⟨hbd, huniq⟩
      · have hsz := hbd (Φ.nestings.get j) (List.get_mem _ _) (.or φc ψc .active)
          (by simpa [ColoredSequent.component_succ] using hmj)
        exact hadd_nest j (φc ::ₘ {ψc}) fun χ hχ ↦ by
          rcases Multiset.mem_cons.mp hχ with rfl | hχ'
          · simp only [ColoredFormula.astSize_or] at hsz; omega
          · rw [Multiset.mem_singleton.mp hχ']
            simp only [ColoredFormula.astSize_or] at hsz; omega
  | @andLeftStep i φc ψc _ hmem _ _ _ =>
    have hno_and := hno i _ hmem
    refine ⟨hadd_no i {φc} fun χ hχ ↦ (Multiset.mem_singleton.mp hχ) ▸ hno_and.1, ?_⟩
    refine Fin.cases (fun _ ↦ ?_) (fun j hmj ↦ ?_) i hmem
    · rw [ColoredSequent.addFormulas_zero]; exact ⟨hbd, huniq⟩
    · have hsz := hbd (Φ.nestings.get j) (List.get_mem _ _) (.and φc ψc .active)
        (by simpa [ColoredSequent.component_succ] using hmj)
      exact hadd_nest j {φc} fun χ hχ ↦ by
        rw [Multiset.mem_singleton.mp hχ]; simp only [ColoredFormula.astSize_and] at hsz; omega
  | @andRightStep i φc ψc _ hmem _ _ _ =>
    have hno_and := hno i _ hmem
    refine ⟨hadd_no i {ψc} fun χ hχ ↦ (Multiset.mem_singleton.mp hχ) ▸ hno_and.2, ?_⟩
    refine Fin.cases (fun _ ↦ ?_) (fun j hmj ↦ ?_) i hmem
    · rw [ColoredSequent.addFormulas_zero]; exact ⟨hbd, huniq⟩
    · have hsz := hbd (Φ.nestings.get j) (List.get_mem _ _) (.and φc ψc .active)
        (by simpa [ColoredSequent.component_succ] using hmj)
      exact hadd_nest j {ψc} fun χ hχ ↦ by
        rw [Multiset.mem_singleton.mp hχ]; simp only [ColoredFormula.astSize_and] at hsz; omega
  | @diaStep i _ s φc _ hmem _ _ => exact False.elim (hno i _ hmem)
  | @diaStarStep i φc _ hmem _ => exact False.elim (hno i _ hmem)
  | @boxStep i s φc π' _ hmem _ _ =>
    have hno_box := hno i _ hmem
    have hbox_mem : ColoredFormula.box s φc .active ∈ (err2ColoredTree d d 0).subformulas :=
      err2_mem_u_of_component hU hmem
    have hbox_le : φc.astSize ≤ (err2Base d).astSize := by
      rcases box_mem_subformulas_err2ColoredTree d d 0 hbox_mem with ⟨r, _, rfl⟩
      exact Nat.le_of_eq (err2BaseColored_astSize d (0 + r))
    refine ⟨?_, ?_, ?_⟩
    · intro k ψc hk
      refine Fin.cases (fun hr ↦ ?_) (fun j hj ↦ ?_) k hk
      · exact hno 0 ψc (by simpa [ColoredSequent.component_zero,
          ColoredSequent.appendNesting_root] using hr)
      · rw [ColoredSequent.component_succ] at hj
        simp only [ColoredSequent.appendNesting_nestings, List.get_eq_getElem] at hj
        by_cases hlt : j.1 < Φ.nestings.length
        · rw [List.getElem_append_left hlt] at hj
          have hmem_succ : ψc ∈ Φ.component (Fin.succ ⟨j.1, hlt⟩) := by
            rw [ColoredSequent.component_succ, List.get_eq_getElem]; exact hj
          exact hno (Fin.succ ⟨j.1, hlt⟩) ψc hmem_succ
        · have heq : j.1 = Φ.nestings.length := by
            have hj2 := j.2
            simp only [ColoredSequent.appendNesting_nestings, List.length_append,
              List.length_singleton] at hj2
            omega
          rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hj
          simp only [heq, Nat.sub_self, List.getElem_singleton, Multiset.mem_singleton] at hj
          exact hj ▸ hno_box
    · intro N hN ψc hm
      rw [ColoredSequent.appendNesting_nestings, List.mem_append, List.mem_singleton] at hN
      rcases hN with hmem' | rfl
      · exact hbd N hmem' ψc hm
      · rw [Multiset.mem_singleton.mp hm]; exact hbox_le
    · intro N hN χ₁ h₁ χ₂ h₂ hs₁ hs₂
      rw [ColoredSequent.appendNesting_nestings, List.mem_append, List.mem_singleton] at hN
      rcases hN with hmem' | rfl
      · exact huniq N hmem' χ₁ h₁ χ₂ h₂ hs₁ hs₂
      · rw [Multiset.mem_singleton.mp h₁, Multiset.mem_singleton.mp h₂]
  | @nestStep s π' _ _ _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro k ψc hk
      refine Fin.cases (fun hr ↦ ?_) (fun j hj ↦ ?_) k hk
      · exact hno 0 ψc (by simpa [ColoredSequent.component_zero,
          ColoredSequent.appendNesting_root] using hr)
      · rw [ColoredSequent.component_succ] at hj
        simp only [ColoredSequent.appendNesting_nestings, List.get_eq_getElem] at hj
        by_cases hlt : j.1 < Φ.nestings.length
        · rw [List.getElem_append_left hlt] at hj
          have hmem_succ : ψc ∈ Φ.component (Fin.succ ⟨j.1, hlt⟩) := by
            rw [ColoredSequent.component_succ, List.get_eq_getElem]; exact hj
          exact hno (Fin.succ ⟨j.1, hlt⟩) ψc hmem_succ
        · have heq : j.1 = Φ.nestings.length := by
            have hj2 := j.2
            simp only [ColoredSequent.appendNesting_nestings, List.length_append,
              List.length_singleton] at hj2
            omega
          rw [List.getElem_append_right (Nat.le_of_eq heq.symm)] at hj
          simp only [heq, Nat.sub_self, List.getElem_singleton, Multiset.notMem_zero] at hj
    · intro N hN ψc hm
      rw [ColoredSequent.appendNesting_nestings, List.mem_append, List.mem_singleton] at hN
      rcases hN with hmem' | rfl
      · exact hbd N hmem' ψc hm
      · simp at hm
    · intro N hN χ₁ h₁ χ₂ h₂ hs₁ hs₂
      rw [ColoredSequent.appendNesting_nestings, List.mem_append, List.mem_singleton] at hN
      rcases hN with hmem' | rfl
      · exact huniq N hmem' χ₁ h₁ χ₂ h₂ hs₁ hs₂
      · simp at h₁

private lemma err2_invariant_reach {d : ℕ} {Φ' : ColoredSequent Bool Unit}
    (hreach : Relation.ReflTransGen (ColoredProofStep ())
      (ColoredSequent.initial ∅ (err2ColoredFormula d)) Φ') :
    err2InUniverse (err2ColoredFormula d).subformulas Φ' ∧
    (∀ i (ψc : ColoredFormula Bool Unit), ψc ∈ Φ'.component i → hasNoNegAtomOrDia ψc) ∧
    (∀ N ∈ Φ'.nestings, ∀ ψc ∈ N.formulas, ψc.astSize ≤ (err2Base d).astSize) ∧
    (∀ N ∈ Φ'.nestings, ∀ χ₁ ∈ N.formulas, ∀ χ₂ ∈ N.formulas,
      χ₁.astSize = (err2Base d).astSize → χ₂.astSize = (err2Base d).astSize → χ₁ = χ₂) := by
  induction hreach with
  | refl =>
    refine ⟨⟨fun ψc hψ ↦ ?_, fun _ hN ↦ by simp at hN⟩, fun i ψc hm ↦ ?_,
      fun _ hN ↦ by simp at hN, fun _ hN ↦ by simp at hN⟩
    · rw [ColoredSequent.initial_root, Multiset.mem_singleton] at hψ
      subst hψ; exact ColoredFormula.self_mem_subformulas _
    · refine Fin.cases (fun hr ↦ ?_) (fun j ↦ ?_) i hm
      · simp only [ColoredSequent.component_zero, ColoredSequent.initial_root,
          Multiset.mem_singleton] at hr
        subst hr; exact hasNoNegAtomOrDia_err2ColoredTree d d 0
      · have hj₀ : j.1 < 0 := by simpa [ColoredSequent.initial_nestings] using j.2
        omega
  | tail _ hstep ih =>
    exact err2_invariant_step hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

private lemma err2ColoredTree_boxes_mem_root {d : ℕ} {Φ' : ColoredSequent Bool Unit}
    (hsat : Φ'.IsSaturated ()) :
    ∀ k m, err2ColoredTree d k m ∈ Φ'.component 0 →
      ∀ r < 2 ^ k, ColoredFormula.box () (err2BaseColored d (m + r)) .active ∈ Φ'.component 0 := by
  have hor := ((ColoredSequent.isSaturated_def () Φ').mp hsat).2.1
  intro k
  induction k with
  | zero =>
    intro m hm r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simpa [err2ColoredTree] using hm
  | succ k ih =>
    intro m hm r hr
    rw [err2ColoredTree] at hm
    rcases hor 0 _ _ hm with ⟨hl, hr'⟩
    by_cases hlt : r < 2 ^ k
    · exact ih m hl r hlt
    · have hrsub : r - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hr; omega
      have hrec := ih (m + 2 ^ k) hr' (r - 2 ^ k) hrsub
      have hadd : m + 2 ^ k + (r - 2 ^ k) = m + r := by omega
      rwa [hadd] at hrec

/-- Every saturated colored sequent reachable from `err2ColoredFormula d` under `ColoredProofStep`
contains at least $2^d$ distinct nestings. -/
theorem err2_saturated_nestings_ge {d : ℕ} {Φ' : ColoredSequent Bool Unit}
    (hreach : Relation.ReflTransGen (ColoredProofStep ())
      (ColoredSequent.initial ∅ (err2ColoredFormula d)) Φ')
    (hsat : Φ'.IsSaturated ()) :
    2 ^ d ≤ Φ'.nestings.length := by
  classical
  have hinv := err2_invariant_reach hreach
  have hmem₀ : err2ColoredTree d d 0 ∈ Φ'.component 0 := by
    have heq : err2ColoredFormula d = err2ColoredTree d d 0 := by simp [err2ColoredFormula]
    rw [← heq]
    simpa [ColoredSequent.component_zero] using
      mem_root_of_reflTransGen_step hreach (by simp [ColoredSequent.initial_root])
  have hboxes := err2ColoredTree_boxes_mem_root hsat d 0 hmem₀
  have hbox := ((ColoredSequent.isSaturated_def () Φ').mp hsat).2.2.2.2.2.1
  have hchoose : ∀ m : Fin (2 ^ d), ∃ j : Fin Φ'.nestings.length,
      err2BaseColored d m.1 ∈ (Φ'.nestings.get j).formulas := fun m ↦ by
    rcases hbox 0 () (err2BaseColored d m.1) (by simpa using hboxes m.1 m.2) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let f : Fin (2 ^ d) → Fin Φ'.nestings.length := fun m ↦ (hchoose m).choose
  have hinj : Function.Injective f := by
    intro m₁ m₂ heq
    have hm₁ := (hchoose m₁).choose_spec
    have hm₂ := (hchoose m₂).choose_spec
    change err2BaseColored d m₂.1 ∈ (Φ'.nestings.get (f m₂)).formulas at hm₂
    rw [← heq] at hm₂
    have heqF := hinv.2.2.2 (Φ'.nestings.get (f m₁)) (List.get_mem _ _)
      (err2BaseColored d m₁.1) hm₁ (err2BaseColored d m₂.1) hm₂
      (err2BaseColored_astSize d m₁.1) (err2BaseColored_astSize d m₂.1)
    exact Fin.ext (err2BaseColored_inj m₁.2 m₂.2 heqF)
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- On the literal `pcs` algorithm `coloredProofSearch`, `err2ColoredFormula d` terminates with
`false` after at least $2^d$ recursive calls, despite `StandpointImplication.size ≤ 2 * d + 5`. -/
theorem err2_coloredProofSearch_steps_ge (d : ℕ) :
    (coloredProofSearch () (ColoredSequent.initial ∅ (err2ColoredFormula d))).1 = false ∧
    2 ^ d ≤ (coloredProofSearch () (ColoredSequent.initial ∅ (err2ColoredFormula d))).2.2 := by
  have hreach := coloredProofSearch_reaches () (ColoredSequent.initial ∅ (err2ColoredFormula d))
  have hinv := err2_invariant_reach hreach
  have hnoclash : ¬ (coloredProofSearch ()
      (ColoredSequent.initial ∅ (err2ColoredFormula d))).2.1.HasActiveClash := by
    rw [ColoredSequent.hasActiveClash_iff]
    rintro ⟨i, p, _, hnp⟩
    exact hinv.2.1 i (.negAtom p .active) hnp
  have hf :
      (coloredProofSearch () (ColoredSequent.initial ∅ (err2ColoredFormula d))).1 = false := by
    by_contra hne
    exact hnoclash (coloredProofSearch_true_hasActiveClash (Bool.eq_true_of_not_eq_false hne))
  have hprop₀ : (ColoredSequent.initial (∅ : Finset (Sharpening Unit))
      (err2ColoredFormula d)).ProperlyColored :=
    ColoredSequent.properlyColored_initial ∅
      (Formula.isProperlyColored_of_mem_pcs (err2ColoredFormula_mem_pcs d))
  have hsat := (coloredProofSearch_false_isSaturated hf hprop₀).1
  have hnest := err2_saturated_nestings_ge hreach hsat
  have hlen := coloredProofSearch_nestings_le () (ColoredSequent.initial ∅ (err2ColoredFormula d))
  simp only [ColoredSequent.initial_nestings, List.length_nil, Nat.zero_add] at hlen
  exact ⟨hf, hnest.trans hlen⟩

private lemma exists_pow_two_gt_mul_pow (C k : ℕ) :
    ∃ d : ℕ, C * (2 * d + 6) ^ k < 2 ^ d := by
  have hbase : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have hbig : ∀ M q : ℕ, 1 ≤ M → 2 * M + 5 ≤ q → 2 * (M * q + M) + 6 ≤ 2 ^ q :=
    fun M q hM hq ↦ by
      have hstep : ∀ t : ℕ, 2 * (M * (2 * M + 5 + t) + M) + 6 ≤ 2 ^ (2 * M + 5 + t) := fun t ↦ by
        induction t with
        | zero =>
          have hM2 : M * M ≤ 2 ^ (2 * M) := by
            have hm : M ≤ 2 ^ M := by have := hbase M; omega
            calc M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hm hm
              _ = 2 ^ (2 * M) := by rw [← Nat.pow_add]; congr 1; omega
          have hpow : 2 ^ (2 * M + 5) = 32 * 2 ^ (2 * M) := by
            rw [Nat.pow_add, Nat.mul_comm]
          have h12M : 12 * M ≤ 12 * (M * M) :=
            Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_left M hM)
          have h1M2 : 1 ≤ M * M := Nat.mul_pos hM hM
          have heq_lhs : 2 * (M * (2 * M + 5) + M) + 6 = 4 * (M * M) + 12 * M + 6 := by
            have h1 : M * (2 * M + 5) = 2 * (M * M) + 5 * M := by
              rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm M 5]
            rw [h1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
            omega
          rw [Nat.add_zero, hpow, heq_lhs]
          have h32 : 4 * (M * M) + 12 * M + 6 ≤ 32 * (M * M) := by omega
          exact h32.trans (Nat.mul_le_mul_left 32 hM2)
        | succ t iht =>
          have hadd : 2 * M ≤ 2 ^ (2 * M + 5 + t) := by
            have h1 : M ≤ M * (2 * M + 5 + t) := Nat.le_mul_of_pos_right M (by omega)
            have h2 : 2 * M ≤ 2 * (M * (2 * M + 5 + t) + M) + 6 := by omega
            exact h2.trans iht
          have heq1 : 2 * (M * (2 * M + 5 + (t + 1)) + M) + 6 =
              2 * (M * (2 * M + 5 + t) + M) + 6 + 2 * M := by
            rw [← Nat.add_assoc (2 * M + 5) t 1, Nat.mul_add M (2 * M + 5 + t) 1, Nat.mul_one]
            omega
          have heq2 : 2 ^ (2 * M + 5 + (t + 1)) = 2 ^ (2 * M + 5 + t) * 2 := by
            rw [← Nat.add_assoc, Nat.pow_succ]
          rw [heq1, heq2]
          omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
      exact hstep t
  let q := 2 * (k + 1) + 5 + C
  let d := (k + 1) * q
  refine ⟨d, ?_⟩
  have hlin : 2 * d + 6 ≤ 2 ^ q := by
    have hq_ge : 2 * (k + 1) + 5 ≤ q := by dsimp only [q]; omega
    have hle := hbig (k + 1) q (Nat.succ_pos k) hq_ge
    have hd_le : d ≤ (k + 1) * q + (k + 1) := by dsimp only [d]; omega
    exact le_trans (by omega) hle
  have hC_lt : C < 2 ^ q := by
    have hq_lt : C < q + 1 := by dsimp only [q]; omega
    exact lt_of_lt_of_le hq_lt (hbase q)
  have hpow_le : (2 * d + 6) ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left hlin k
  calc C * (2 * d + 6) ^ k < 2 ^ q * (2 * d + 6) ^ k :=
        Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega))
    _ ≤ 2 ^ q * (2 ^ q) ^ k := Nat.mul_le_mul_left _ hpow_le
    _ = 2 ^ q * 2 ^ (q * k) := by rw [Nat.pow_mul]
    _ = 2 ^ (q + q * k) := by rw [← Nat.pow_add]
    _ = 2 ^ d := by
        congr 1
        dsimp only [d]
        rw [Nat.add_one_mul, Nat.mul_comm k q, Nat.add_comm]

/-- Refutation of any polynomial bound in `StandpointImplication.size` when executing
`coloredProofSearch` over literal `Formula.pcs`: for every constant `C` and degree `k`, there
exists `d` with `(⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size ≤ 2 * d + 5` whose
literal-`pcs` recursive call count strictly exceeds `C * (size + 1) ^ k`. -/
theorem err2_refutes_poly_bound (C k : ℕ) :
    ∃ (d : ℕ) (φc : ColoredFormula Bool Unit),
      φc ∈ (err2Formula d).pcs ∧
      (⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size ≤ 2 * d + 5 ∧
      C * ((⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size + 1) ^ k <
        (coloredProofSearch () (ColoredSequent.initial ∅ φc)).2.2 := by
  rcases exists_pow_two_gt_mul_pow C k with ⟨d, hd⟩
  have hsz := err2Formula_size_le d
  have hsteps := (err2_coloredProofSearch_steps_ge d).2
  have hpow : C * ((⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size + 1) ^ k ≤
      C * (2 * d + 6) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) k)
  exact ⟨d, err2ColoredFormula d, err2ColoredFormula_mem_pcs d, hsz,
    lt_of_le_of_lt hpow (lt_of_lt_of_le hd hsteps)⟩

/-- Repair comparison: component-indexed `proofSearch` (`ProofSearch.lean`) runs on `err2Formula d`
in quadratic time in `StandpointImplication.size` for every `ComponentColoring`. -/
theorem err2_repaired_quadratic_bound (d : ℕ) (c : ComponentColoring Bool Unit) :
    (proofSearch () ∅ (err2Formula d) c).2.2.1 ≤
      (⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size *
        (1 + 2 * (⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size) ∧
    (proofSearch () ∅ (err2Formula d) c).2.2.1 ≤
      (2 * d + 5) * (1 + 2 * (2 * d + 5)) := by
  have h1 := proofSearch_steps_le_size_quadratic ()
    (⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit) c
  have hsz := err2Formula_size_le d
  exact ⟨h1, h1.trans (Nat.mul_le_mul hsz (by omega))⟩

end Papers.arxiv_2205_02749
