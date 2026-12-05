module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanobu Toyooka, Katsuhiko Sano, "Semantic
   Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
   Propositional Logic", arXiv:2207.07416, https://arxiv.org/abs/2207.07416. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Papers.arxiv_2207_07416.Defs
public import Papers.arxiv_2207_07416.KripkeAndHilbert
import Mathlib.Tactic.FinCases

/-!
# Three-Valued Semantics and Semantic Incompleteness of `(\mathbf{C+J})^-`

This module formalizes Section 2 of Masanobu Toyooka and Katsuhiko Sano,
*Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic
Propositional Logic* (`arXiv:2207.07416`, `main.tex`).

## Main results

- `mem_one_or_mem_zero_eval3Set`, `eval3Set_mem_threeValues`: Proposition `prop:lem`
  (`main.tex:270-278`) — every formula receives at least one of `1` or `0` under `\overline{v}`.
- `eval3Set_impC_eq_negC_or`, `eval3Kleene_negC`, `eval3Kleene_negI`,
  `not_definable_falsum_in_lpFragment`: Remark (`main.tex:280-358`, Tables `table:truth` and
  `tab:neg`) — classical implication equals `\neg_c A \lor B`, negation truth tables, and
  undefinability of `\bot` in `\{\land, \lor, \neg_c\}`.
- `not_entails3_mpc`: Lemma `lem:mpc_x` (`main.tex:360-369`) — `p, p \to_c q \not\models_3 q`.
- `isClassicalTautology_iff_valid3`: Proposition `prop:cllp` (`main.tex:376-392`) — a classical
  formula is a classical tautology iff it is 3-valid.
- `valid3_subst`, `valid3_subst_ofClassical`: Lemma `lem:sub` (`main.tex:394-437`) — closure of
  3-validity under uniform substitutions.
- `valid3_of_provableMinus`: Lemma `lem:lps` (`main.tex:438-477`) — every theorem of
  `(\mathbf{C+J})^-` is 3-valid.
- `valid3_mpc_imp_iff_entails3`, `valid3_ppq_iff_entails3`: Lemma `lem:mod` (`main.tex:479-486`)
  — `\models_3 (p \land (p \to_c q)) \to_i q \iff p, p \to_c q \models_3 q`.
- `not_provableMinus_ppq`: Theorem `thm:noc` (`main.tex:488-495`) —
  `(p \land (p \to_c q)) \to_i q` is not a theorem of `(\mathbf{C+J})^-`.
- `hilbertMinus_semantically_incomplete`: Corollary (`main.tex:497-505`) — `(\mathbf{C+J})^-` is
  not semantically complete with respect to Kripke semantics.
- `not_sound3_provableCJ`: Concluding remark (`main.tex:507`) — Lemma `lem:lps` fails for
  `\mathbf{C+J}`.
-/

public section

namespace Papers.arxiv_2207_07416

universe u v

/-! ### Proposition `prop:lem` and Remark (`main.tex:270-358`) -/

/-- Proposition `prop:lem` (`main.tex:270-278`): for every three-valued valuation `v` and every
formula `A`, `1 \in \overline{v}(A)` or `0 \in \overline{v}(A)`. -/
theorem mem_one_or_mem_zero_eval3Set {Atom : Type u} {v : Atom → Set (Fin 2)}
    (hv : IsLPValuation v) (A : Formula Atom) :
    (1 : Fin 2) ∈ eval3Set v A ∨ (0 : Fin 2) ∈ eval3Set v A := by
  classical
  induction A with
  | atom p =>
    rw [mem_one_eval3Set_atom_iff, mem_zero_eval3Set_atom_iff]
    exact mem_threeValues_iff.mp (isLPValuation_iff.mp hv p)
  | falsum =>
    exact Or.inr (mem_zero_eval3Set_falsum v)
  | and A B ihA ihB =>
    rw [mem_one_eval3Set_and_iff, mem_zero_eval3Set_and_iff]
    rcases ihA with hA1 | hA0
    · rcases ihB with hB1 | hB0
      · exact Or.inl ⟨hA1, hB1⟩
      · exact Or.inr (Or.inr hB0)
    · exact Or.inr (Or.inl hA0)
  | or A B ihA ihB =>
    rw [mem_one_eval3Set_or_iff, mem_zero_eval3Set_or_iff]
    rcases ihA with hA1 | hA0
    · exact Or.inl (Or.inl hA1)
    · rcases ihB with hB1 | hB0
      · exact Or.inl (Or.inr hB1)
      · exact Or.inr ⟨hA0, hB0⟩
  | impC A B ihA ihB =>
    rw [mem_one_eval3Set_impC_iff, mem_zero_eval3Set_impC_iff]
    rcases ihA with hA1 | hA0
    · rcases ihB with hB1 | hB0
      · exact Or.inl (Or.inr hB1)
      · exact Or.inr ⟨hA1, hB0⟩
    · exact Or.inl (Or.inl hA0)
  | impI A B _ ihB =>
    rw [mem_one_eval3Set_impI_iff, mem_zero_eval3Set_impI_iff]
    by_cases hA1 : (1 : Fin 2) ∈ eval3Set v A
    · rcases ihB with hB1 | hB0
      · exact Or.inl (Or.inr hB1)
      · exact Or.inr ⟨hA1, hB0⟩
    · exact Or.inl (Or.inl hA1)

/-- Well-definedness of `\overline{v}` into `\{\{0\}, \{0, 1\}, \{1\}\}` (Definition `def:non`
and Proposition `prop:lem`, `main.tex:254`, `270-278`). -/
theorem eval3Set_mem_threeValues {Atom : Type u} {v : Atom → Set (Fin 2)}
    (hv : IsLPValuation v) (A : Formula Atom) :
    eval3Set v A ∈ ThreeValues :=
  mem_threeValues_iff.mpr (mem_one_or_mem_zero_eval3Set hv A)

/-- Remark (`main.tex:354`): in the three-valued semantics, `A \to_c B` has the same truth set as
`\neg_c A \lor B`. -/
theorem eval3Set_impC_eq_negC_or {Atom : Type u} (v : Atom → Set (Fin 2))
    (A B : Formula Atom) :
    eval3Set v (.impC A B) = eval3Set v (.or (Formula.negC A) B) := by
  ext x; fin_cases x
  · rw [Fin.zero_eta, mem_zero_eval3Set_impC_iff, mem_zero_eval3Set_or_iff,
      mem_zero_eval3Set_negC_iff]
  · rw [Fin.mk_one, mem_one_eval3Set_impC_iff, mem_one_eval3Set_or_iff,
      mem_one_eval3Set_negC_iff]

/-- Remark (`main.tex:332-343`, Table `tab:neg`): `\neg_c` is De Morgan negation (`ᶜ`) on
`Cslib.Logic.Kleene.Value`. -/
theorem eval3Kleene_negC {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A : Formula Atom) :
    eval3Kleene v (Formula.negC A) = (eval3Kleene v A)ᶜ := by
  rw [Formula.negC_eq, eval3Kleene_impC, kleeneImpC_eq, eval3Kleene_falsum]
  exact Cslib.Logic.Kleene.Value.sup_false _

/-- Remark (`main.tex:345-350`, Table `tab:neg`): truth table for `\neg_i` on
`Cslib.Logic.Kleene.Value`. -/
theorem eval3Kleene_negI {Atom : Type u} (v : Atom → Cslib.Logic.Kleene.Value)
    (A : Formula Atom) :
    eval3Kleene v (Formula.negI A) =
      if eval3Kleene v A = .false then .true else .false := by
  rw [Formula.negI_eq, eval3Kleene_impI, eval3Kleene_falsum]
  cases eval3Kleene v A <;> simp

/-- Under the valuation sending every propositional variable to `\mathbf{b} = \{0, 1\}`, every
formula in the `\{\land, \lor, \neg_c\}` fragment evaluates to `\{0, 1\}` (`main.tex:354-355`). -/
theorem eval3Set_constBoth_of_isLPFragment {Atom : Type u} {A : Formula Atom}
    (hA : A.IsLPFragment) :
    eval3Set (fun _ : Atom ↦ ({(0 : Fin 2), 1} : Set (Fin 2))) A = {(0 : Fin 2), 1} := by
  let vB : Atom → Set (Fin 2) := fun _ ↦ {(0 : Fin 2), 1}
  have h0b : (0 : Fin 2) ∈ ({(0 : Fin 2), 1} : Set (Fin 2)) := Set.mem_insert 0 _
  have h1b : (1 : Fin 2) ∈ ({(0 : Fin 2), 1} : Set (Fin 2)) :=
    Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  induction hA with
  | atom p => exact eval3Set_atom vB p
  | and _ _ ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_and_iff, ihA, ihB]
      simp only [h0b, or_self]
    · rw [Fin.mk_one, mem_one_eval3Set_and_iff, ihA, ihB]
      simp only [h1b, and_self]
  | or _ _ ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_or_iff, ihA, ihB]
      simp only [h0b, and_self]
    · rw [Fin.mk_one, mem_one_eval3Set_or_iff, ihA, ihB]
      simp only [h1b, or_self]
  | negC _ ihA =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, mem_zero_eval3Set_negC_iff, ihA]
      simp only [h1b, h0b]
    · rw [Fin.mk_one, mem_one_eval3Set_negC_iff, ihA]
      simp only [h0b, h1b]

/-- Remark (`main.tex:354-355`): `\bot` cannot be defined in terms of `\{\land, \lor, \neg_c\}`
with respect to the three-valued semantics. -/
theorem not_definable_falsum_in_lpFragment {Atom : Type u} {A : Formula Atom}
    (hA : A.IsLPFragment) :
    ¬ ∀ v : Atom → Set (Fin 2), IsLPValuation v → eval3Set v A = eval3Set v .falsum := by
  intro hdef
  let vB : Atom → Set (Fin 2) := fun _ ↦ {(0 : Fin 2), 1}
  have hvB : IsLPValuation vB := isLPValuation_iff.mpr (fun _ ↦
    mem_threeValues_iff.mpr (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))))
  have heq := hdef vB hvB
  rw [eval3Set_constBoth_of_isLPFragment hA] at heq
  have h1 : (1 : Fin 2) ∈ eval3Set vB .falsum := by
    rw [← heq]
    exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  exact not_mem_one_eval3Set_falsum vB h1

/-! ### Lemma `lem:mpc_x`, Proposition `prop:cllp`, and Lemma `lem:sub` -/

/-- Lemma `lem:mpc_x` (`main.tex:360-369`): for distinct propositional variables `p \neq q`,
`p, p \to_c q \not\models_3 q`. -/
theorem not_entails3_mpc {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    ¬ Entails3 {Formula.atom p, .impC (.atom p) (.atom q)} (.atom q) := by
  classical
  rw [entails3_iff]
  intro hent
  let v : Atom → Set (Fin 2) := fun x ↦ if x = p then {(0 : Fin 2), 1} else {(0 : Fin 2)}
  have hv : IsLPValuation v := by
    rw [isLPValuation_iff]
    intro x
    by_cases hx : x = p
    · simp only [v, hx, ↓reduceIte]
      exact mem_threeValues_iff.mpr (Or.inl (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))
    · simp only [v, hx, ↓reduceIte]
      exact mem_threeValues_iff.mpr (Or.inr (Set.mem_singleton 0))
  have hprem : ∀ B ∈ ({Formula.atom p, .impC (.atom p) (.atom q)} : Set (Formula Atom)),
      (1 : Fin 2) ∈ eval3Set v B := by
    intro B hB
    rcases hB with rfl | hB
    · rw [mem_one_eval3Set_atom_iff]
      simp only [v, ↓reduceIte]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    · rcases hB with rfl
      rw [mem_one_eval3Set_impC_iff, mem_zero_eval3Set_atom_iff]
      left
      simp only [v, ↓reduceIte]
      exact Set.mem_insert 0 _
  have hq : (1 : Fin 2) ∈ eval3Set v (.atom q) := hent v hv hprem
  rw [mem_one_eval3Set_atom_iff] at hq
  simp only [v, hpq.symm, ↓reduceIte, Set.mem_singleton_iff] at hq
  exact absurd hq (by decide)

/-- Embedding a two-valued Boolean valuation into `ThreeValues` (`0 \mapsto \{0\}`,
`1 \mapsto \{1\}`). -/
private def ofBoolValuation {Atom : Type u} (w : Atom → Bool) : Atom → Set (Fin 2) :=
  fun p ↦ if w p then {(1 : Fin 2)} else {(0 : Fin 2)}

private theorem isLPValuation_ofBoolValuation {Atom : Type u} (w : Atom → Bool) :
    IsLPValuation (ofBoolValuation w) := by
  rw [isLPValuation_iff]
  intro p
  cases h : w p
  · simp only [ofBoolValuation, h, Bool.false_eq_true, ↓reduceIte]
    exact mem_threeValues_iff.mpr (Or.inr (Set.mem_singleton 0))
  · simp only [ofBoolValuation, h, ↓reduceIte]
    exact mem_threeValues_iff.mpr (Or.inl (Set.mem_singleton 1))

private theorem eval3Set_ofBoolValuation {Atom : Type u} (w : Atom → Bool)
    (B : Cslib.Logic.PL.Proposition Atom) :
    ((1 : Fin 2) ∈ eval3Set (ofBoolValuation w) (Formula.ofClassical B) ↔ B.eval w = true) ∧
    ((0 : Fin 2) ∈ eval3Set (ofBoolValuation w) (Formula.ofClassical B) ↔
      B.eval w = false) := by
  induction B with
  | atom p =>
    simp only [Formula.ofClassical_atom, mem_one_eval3Set_atom_iff, mem_zero_eval3Set_atom_iff,
      ofBoolValuation, Cslib.Logic.PL.Proposition.eval_atom_bool]
    cases w p <;> simp
  | falsum =>
    simp only [Formula.ofClassical_falsum, not_mem_one_eval3Set_falsum, mem_zero_eval3Set_falsum,
      Cslib.Logic.PL.Proposition.eval_falsum_bool, Bool.false_eq_true, and_self]
  | and A B ihA ihB =>
    simp only [Formula.ofClassical_and, Cslib.Logic.PL.Proposition.eval_and_bool]
    rw [mem_one_eval3Set_and_iff, mem_zero_eval3Set_and_iff, ihA.1, ihB.1, ihA.2, ihB.2]
    cases A.eval w <;> cases B.eval w <;> simp
  | or A B ihA ihB =>
    simp only [Formula.ofClassical_or, Cslib.Logic.PL.Proposition.eval_or_bool]
    rw [mem_one_eval3Set_or_iff, mem_zero_eval3Set_or_iff, ihA.1, ihB.1, ihA.2, ihB.2]
    cases A.eval w <;> cases B.eval w <;> simp
  | imp A B ihA ihB =>
    simp only [Formula.ofClassical_imp, Cslib.Logic.PL.Proposition.eval_imp_bool]
    rw [mem_one_eval3Set_impC_iff, mem_zero_eval3Set_impC_iff, ihA.1, ihA.2, ihB.1, ihB.2]
    cases A.eval w <;> cases B.eval w <;> simp

/-- Subset monotonicity of `\overline{v}` on `\mathsf{Form}_C` (`main.tex:387-388`): if
`v_1(p) \subseteq v(p)` for all `p`, then `\overline{v}_1(B) \subseteq \overline{v}(B)` for all
`B \in \mathsf{Form}_C`. -/
private theorem eval3Set_ofClassical_subset {Atom : Type u} {v₁ v₂ : Atom → Set (Fin 2)}
    (hsub : ∀ p, v₁ p ⊆ v₂ p) (B : Cslib.Logic.PL.Proposition Atom) :
    eval3Set v₁ (Formula.ofClassical B) ⊆ eval3Set v₂ (Formula.ofClassical B) := by
  have hpair :
      ((1 : Fin 2) ∈ eval3Set v₁ (Formula.ofClassical B) →
        (1 : Fin 2) ∈ eval3Set v₂ (Formula.ofClassical B)) ∧
      ((0 : Fin 2) ∈ eval3Set v₁ (Formula.ofClassical B) →
        (0 : Fin 2) ∈ eval3Set v₂ (Formula.ofClassical B)) := by
    induction B with
    | atom p =>
      simp only [Formula.ofClassical_atom, mem_one_eval3Set_atom_iff, mem_zero_eval3Set_atom_iff]
      exact ⟨fun h ↦ hsub p h, fun h ↦ hsub p h⟩
    | falsum =>
      simp only [Formula.ofClassical_falsum, not_mem_one_eval3Set_falsum, mem_zero_eval3Set_falsum,
        IsEmpty.forall_iff, forall_const, and_self]
    | and A B ihA ihB =>
      simp only [Formula.ofClassical_and]
      constructor
      · intro h
        rw [mem_one_eval3Set_and_iff] at h ⊢
        exact ⟨ihA.1 h.1, ihB.1 h.2⟩
      · intro h
        rw [mem_zero_eval3Set_and_iff] at h ⊢
        exact h.elim (fun hA ↦ Or.inl (ihA.2 hA)) (fun hB ↦ Or.inr (ihB.2 hB))
    | or A B ihA ihB =>
      simp only [Formula.ofClassical_or]
      constructor
      · intro h
        rw [mem_one_eval3Set_or_iff] at h ⊢
        exact h.elim (fun hA ↦ Or.inl (ihA.1 hA)) (fun hB ↦ Or.inr (ihB.1 hB))
      · intro h
        rw [mem_zero_eval3Set_or_iff] at h ⊢
        exact ⟨ihA.2 h.1, ihB.2 h.2⟩
    | imp A B ihA ihB =>
      simp only [Formula.ofClassical_imp]
      constructor
      · intro h
        rw [mem_one_eval3Set_impC_iff] at h ⊢
        exact h.elim (fun hA ↦ Or.inl (ihA.2 hA)) (fun hB ↦ Or.inr (ihB.1 hB))
      · intro h
        rw [mem_zero_eval3Set_impC_iff] at h ⊢
        exact ⟨ihA.1 h.1, ihB.2 h.2⟩
  intro x hx
  fin_cases x
  · exact hpair.2 hx
  · exact hpair.1 hx

/-- Proposition `prop:cllp` (`main.tex:376-392`): a classical formula `A \in \mathsf{Form}_C` is a
classical tautology iff it is 3-valid. -/
theorem isClassicalTautology_iff_valid3 {Atom : Type u} (A : Cslib.Logic.PL.Proposition Atom) :
    IsClassicalTautology A ↔ Valid3 (Formula.ofClassical A) := by
  constructor
  · intro htaut
    classical
    rw [valid3_iff]
    intro v hv
    let w : Atom → Bool := fun p ↦ decide ((1 : Fin 2) ∈ v p)
    have hsub : ∀ p, ofBoolValuation w p ⊆ v p := by
      intro p x hx
      by_cases h1 : (1 : Fin 2) ∈ v p
      · simp only [ofBoolValuation, w, h1, decide_true, ↓reduceIte, Set.mem_singleton_iff] at hx
        rwa [hx]
      · simp only [ofBoolValuation, w, h1, decide_false, Bool.false_eq_true, ↓reduceIte,
          Set.mem_singleton_iff] at hx
        have h0 : (0 : Fin 2) ∈ v p :=
          (mem_threeValues_iff.mp (isLPValuation_iff.mp hv p)).resolve_left h1
        rwa [hx]
    have h1w : (1 : Fin 2) ∈ eval3Set (ofBoolValuation w) (Formula.ofClassical A) :=
      (eval3Set_ofBoolValuation w A).1.mpr (isClassicalTautology_iff.mp htaut w)
    exact eval3Set_ofClassical_subset hsub A h1w
  · intro hval
    rw [isClassicalTautology_iff]
    intro w
    rw [valid3_iff] at hval
    have h1 := hval (ofBoolValuation w) (isLPValuation_ofBoolValuation w)
    exact (eval3Set_ofBoolValuation w A).1.mp h1

/-- Substitution lemma for `\overline{v}` (`main.tex:412-435`): for every formula `B`,
`\overline{v'}(B) = \overline{v}(\sigma(B))` where `v'(p) = \overline{v}(\sigma(p))`. -/
private theorem eval3Set_subst {Atom Atom' : Type*} (v : Atom' → Set (Fin 2))
    (σ : Atom → Formula Atom') (B : Formula Atom) :
    eval3Set (fun p ↦ eval3Set v (σ p)) B = eval3Set v (B.subst σ) := by
  induction B with
  | atom p =>
    rw [Formula.subst_atom, eval3Set_atom]
  | falsum =>
    rw [Formula.subst_falsum, eval3Set_falsum, eval3Set_falsum]
  | and A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, Formula.subst_and, mem_zero_eval3Set_and_iff, mem_zero_eval3Set_and_iff,
        ihA, ihB]
    · rw [Fin.mk_one, Formula.subst_and, mem_one_eval3Set_and_iff, mem_one_eval3Set_and_iff,
        ihA, ihB]
  | or A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, Formula.subst_or, mem_zero_eval3Set_or_iff, mem_zero_eval3Set_or_iff,
        ihA, ihB]
    · rw [Fin.mk_one, Formula.subst_or, mem_one_eval3Set_or_iff, mem_one_eval3Set_or_iff,
        ihA, ihB]
  | impC A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, Formula.subst_impC, mem_zero_eval3Set_impC_iff,
        mem_zero_eval3Set_impC_iff, ihA, ihB]
    · rw [Fin.mk_one, Formula.subst_impC, mem_one_eval3Set_impC_iff,
        mem_one_eval3Set_impC_iff, ihA, ihB]
  | impI A B ihA ihB =>
    ext x; fin_cases x
    · rw [Fin.zero_eta, Formula.subst_impI, mem_zero_eval3Set_impI_iff,
        mem_zero_eval3Set_impI_iff, ihA, ihB]
    · rw [Fin.mk_one, Formula.subst_impI, mem_one_eval3Set_impI_iff,
        mem_one_eval3Set_impI_iff, ihA, ihB]

/-- General form of Lemma `lem:sub` (`main.tex:394-437`): 3-validity is preserved under arbitrary
uniform substitutions `\sigma : Atom \to Formula Atom'`. -/
theorem valid3_subst {Atom Atom' : Type*} {A : Formula Atom}
    (σ : Atom → Formula Atom') (h : Valid3 A) : Valid3 (A.subst σ) := by
  rw [valid3_iff] at h ⊢
  intro v hv
  let v' : Atom → Set (Fin 2) := fun p ↦ eval3Set v (σ p)
  have hv' : IsLPValuation v' :=
    isLPValuation_iff.mpr (fun p ↦ eval3Set_mem_threeValues hv (σ p))
  have h1 := h v' hv'
  rw [eval3Set_subst] at h1
  exact h1

/-- Lemma `lem:sub` (`main.tex:394-437`): if `A \in \mathsf{Form}_C` is 3-valid, then `\sigma(A)`
is 3-valid for every uniform substitution `\sigma : \mathsf{Prop} \to \mathsf{Form}`. -/
theorem valid3_subst_ofClassical {Atom : Type u} {A : Cslib.Logic.PL.Proposition Atom}
    (σ : Atom → Formula Atom) (h : Valid3 (Formula.ofClassical A)) :
    Valid3 ((Formula.ofClassical A).subst σ) :=
  valid3_subst σ h

/-! ### Soundness of `(\mathbf{C+J})^-` in Three-Valued Semantics (`lem:lps`) -/

/-- Every axiom of `(\mathbf{C+J})^-` is 3-valid (`main.tex:444-470`). -/
theorem valid3_of_hilbertAxiom {Atom : Type u} {A : Formula Atom}
    (h : HilbertAxiom A) : Valid3 A := by
  classical
  cases h with
  | cl A' σ htaut =>
    exact valid3_subst σ ((isClassicalTautology_iff_valid3 A').mp htaut)
  | ck A B C =>
    rw [valid3_iff]
    intro v hv
    rw [mem_one_eval3Set_impC_iff, mem_one_eval3Set_impC_iff, mem_zero_eval3Set_impI_iff,
      mem_zero_eval3Set_impC_iff, mem_zero_eval3Set_impI_iff, mem_one_eval3Set_impI_iff]
    by_cases hA1 : (1 : Fin 2) ∈ eval3Set v A
    · by_cases hB1 : (1 : Fin 2) ∈ eval3Set v B
      · by_cases hC1 : (1 : Fin 2) ∈ eval3Set v C
        · exact Or.inr (Or.inr (Or.inr hC1))
        · have hC0 : (0 : Fin 2) ∈ eval3Set v C :=
            (mem_one_or_mem_zero_eval3Set hv C).resolve_left hC1
          exact Or.inl ⟨hA1, hB1, hC0⟩
      · have hB0 : (0 : Fin 2) ∈ eval3Set v B :=
          (mem_one_or_mem_zero_eval3Set hv B).resolve_left hB1
        exact Or.inr (Or.inl ⟨hA1, hB0⟩)
    · exact Or.inr (Or.inr (Or.inl hA1))
  | id A =>
    rw [valid3_iff]
    intro v _
    rw [mem_one_eval3Set_impI_iff]
    exact em' ((1 : Fin 2) ∈ eval3Set v A)
  | cmp A B =>
    rw [valid3_iff]
    intro v hv
    rw [mem_one_eval3Set_impC_iff, mem_zero_eval3Set_impI_iff, mem_one_eval3Set_impC_iff]
    by_cases hA1 : (1 : Fin 2) ∈ eval3Set v A
    · by_cases hB1 : (1 : Fin 2) ∈ eval3Set v B
      · exact Or.inr (Or.inr hB1)
      · have hB0 : (0 : Fin 2) ∈ eval3Set v B :=
          (mem_one_or_mem_zero_eval3Set hv B).resolve_left hB1
        exact Or.inl ⟨hA1, hB0⟩
    · have hA0 : (0 : Fin 2) ∈ eval3Set v A :=
        (mem_one_or_mem_zero_eval3Set hv A).resolve_left hA1
      exact Or.inr (Or.inl hA0)
  | per B _ =>
    rw [valid3_iff]
    intro v hv
    rw [mem_one_eval3Set_impC_iff, mem_one_eval3Set_impI_iff]
    rcases mem_one_or_mem_zero_eval3Set hv _ with h1 | h0
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h0

/-- Lemma `lem:lps` (`main.tex:438-477`): every theorem of `(\mathbf{C+J})^-` is 3-valid. -/
theorem valid3_of_provableMinus {Atom : Type u} {A : Formula Atom}
    (h : ProvableMinus A) : Valid3 A := by
  induction h with
  | ax hax => exact valid3_of_hilbertAxiom hax
  | mpi _ _ ihA ihAB =>
    rw [valid3_iff] at ihA ihAB ⊢
    intro v hv
    have hA := ihA v hv
    have hAB := ihAB v hv
    rw [mem_one_eval3Set_impI_iff] at hAB
    exact hAB.resolve_left (fun hnot ↦ hnot hA)
  | rcn B _ ihA =>
    rw [valid3_iff] at ihA ⊢
    intro v hv
    rw [mem_one_eval3Set_impI_iff]
    exact Or.inr (ihA v hv)

/-! ### Lemma `lem:mod`, Theorem `thm:noc`, and Semantic Incompleteness Corollary -/

/-- General form of Lemma `lem:mod` (`main.tex:479-486`):
`\models_3 (A \land (A \to_c B)) \to_i B \iff A, A \to_c B \models_3 B`. -/
theorem valid3_mpc_imp_iff_entails3 {Atom : Type u} (A B : Formula Atom) :
    Valid3 (.impI (.and A (.impC A B)) B) ↔ Entails3 {A, .impC A B} B := by
  classical
  rw [valid3_iff, entails3_iff]
  constructor
  · intro h v hv hprem
    have h1 := h v hv
    rw [mem_one_eval3Set_impI_iff, mem_one_eval3Set_and_iff] at h1
    have hA : (1 : Fin 2) ∈ eval3Set v A := hprem A (Set.mem_insert A _)
    have hAB : (1 : Fin 2) ∈ eval3Set v (.impC A B) :=
      hprem (.impC A B) (Set.mem_insert_of_mem A (Set.mem_singleton _))
    exact h1.resolve_left (fun hnot ↦ hnot ⟨hA, hAB⟩)
  · intro h v hv
    rw [mem_one_eval3Set_impI_iff, mem_one_eval3Set_and_iff]
    by_cases hand : (1 : Fin 2) ∈ eval3Set v A ∧ (1 : Fin 2) ∈ eval3Set v (.impC A B)
    · right
      refine h v hv (fun C hC ↦ ?_)
      rcases hC with rfl | hC
      · exact hand.1
      · rcases hC with rfl
        exact hand.2
    · exact Or.inl hand

/-- Lemma `lem:mod` (`main.tex:479-486`):
`\models_3 (p \land (p \to_c q)) \to_i q \iff p, p \to_c q \models_3 q`. -/
theorem valid3_ppq_iff_entails3 {Atom : Type u} (p q : Atom) :
    Valid3 (.impI (.and (.atom p) (.impC (.atom p) (.atom q))) (.atom q)) ↔
      Entails3 {.atom p, .impC (.atom p) (.atom q)} (.atom q) :=
  valid3_mpc_imp_iff_entails3 (.atom p) (.atom q)

/-- Theorem `thm:noc` (`main.tex:488-495`): for distinct propositional variables `p \neq q`,
`(p \land (p \to_c q)) \to_i q` is not a theorem of `(\mathbf{C+J})^-`. -/
theorem not_provableMinus_ppq {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    ¬ ProvableMinus (.impI (.and (.atom p) (.impC (.atom p) (.atom q))) (.atom q)) := by
  intro hprov
  have hval3 := valid3_of_provableMinus hprov
  have hent := (valid3_ppq_iff_entails3 p q).mp hval3
  exact not_entails3_mpc hpq hent

/-- Corollary (`main.tex:497-505`): Hilbert system `(\mathbf{C+J})^-` is not semantically
complete with respect to Kripke semantics (Definitions `def:model1` and `def:model2`), for any
type `Atom` with at least two propositional variables (in particular, countably infinite
`\mathsf{Prop}`). -/
theorem hilbertMinus_semantically_incomplete {Atom : Type u} [Nontrivial Atom] :
    ∃ C : Formula Atom, ¬ ProvableMinus C ∧ KripkeValid.{u, v} C := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  exact ⟨.impI (.and (.atom p) (.impC (.atom p) (.atom q))) (.atom q),
    not_provableMinus_ppq hpq, kripkeValid_ppq p q⟩

/-- Concluding remark (`main.tex:507`): Lemma `lem:lps` fails for `\mathbf{C+J}` because `(MPC)`
does not preserve 3-validity (and `(p \land (p \to_c q)) \to_i q` is provable in `\mathbf{C+J}`
while not 3-valid). -/
theorem not_sound3_provableCJ {Atom : Type u} [Nontrivial Atom] :
    ¬ ∀ A : Formula Atom, ProvableCJ A → Valid3 A := by
  intro hsound
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hval3 := hsound _ (provableCJ_ppq p q)
  exact not_entails3_mpc hpq ((valid3_ppq_iff_entails3 p q).mp hval3)

/-! ### Intended-Domain Non-Vacuity Witness on Countably Infinite `\mathsf{Prop} = \mathbb{N}` -/

/-- Joint intended-domain non-vacuity witness on `\mathsf{Prop} = \mathbb{N}`:
exhibits the witness formula `(p_0 \land (p_0 \to_c p_1)) \to_i p_1` demonstrating a concrete
separation between `(\mathbf{C+J})^-`, `\mathbf{C+J}`, Kripke validity, and 3-validity. -/
theorem nonvacuity_nat_incompleteness :
    ¬ ProvableMinus (.impI (.and (.atom (0 : ℕ)) (.impC (.atom 0) (.atom 1))) (.atom 1)) ∧
    ProvableCJ (.impI (.and (.atom (0 : ℕ)) (.impC (.atom 0) (.atom 1))) (.atom 1)) ∧
    KripkeValid.{0, 0} (.impI (.and (.atom (0 : ℕ)) (.impC (.atom 0) (.atom 1))) (.atom 1)) ∧
    ¬ Valid3 (.impI (.and (.atom (0 : ℕ)) (.impC (.atom 0) (.atom 1))) (.atom 1)) := by
  have h01 : (0 : ℕ) ≠ 1 := by decide
  refine ⟨not_provableMinus_ppq h01, provableCJ_ppq 0 1, kripkeValid_ppq 0 1, ?_⟩
  intro hval3
  exact not_entails3_mpc h01 ((valid3_ppq_iff_entails3 0 1).mp hval3)

end Papers.arxiv_2207_07416
