module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, Momoka Fujieda, "Static
   Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics",
   arXiv:2209.13082 (v1), https://arxiv.org/abs/2209.13082v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13082.Defs
public import Papers.arxiv_2209_13082.Generation

/-!
# Worked Examples and Diagram Verifications

Formalization of the two worked examples and complete verification of all commutative/Kripke
diagrams from Wang and Fujieda (`arXiv:2209.13082v1`):

1. **Knowledge-to-argumentation worked example**: a three-world $\mathbf{S5}$ epistemic Kripke
   model `example1Model` over propositions $\{p, q\}$ and agents $\{a, b\}$ where $p \land q$
   holds at $s_2$, agent $a$ knows $p$ (not $q$), and agent $b$ knows $q$ (not $p$), together
   with its seven-argument generated argument model `ex1GenArg = generatedArgumentModel
   example1Model .s₂`, exact agent-availability characterizations, verification of every attack
   edge in the partial diagram, irreflexivity, and nontriviality.
2. **Argumentation-to-knowledge worked example ("Running for the Mayor")**: a three-argument
   irreflexive argument Kripke model `mayorArgumentModel` over arguments $\{A_1, B, A_2\}$ where
   $B$ attacks $A_1$ on $p$, $A_2$ attacks $B$ on $q$, $G(a) = \{A_1, A_2\}$, and
   $G(b) = \emptyset$, together with the complete Hasse diagram of the attack-power preorder,
   complete classification of its two preorder ultrafilters $\{A_1, A_2\}$ (Alice's world) and
   $\{A_1, B\}$ (Bob's world), nontriviality, and complete verification of the generated
   $\mathbf{S5}$ epistemic Kripke model `mayorEpistemicModel = generatedEpistemicModel
   mayorArgumentModel .A₂`.

## Main declarations

- `Ex1Prop`, `Ex1Agent`, `Ex1World`, `example1Model`, `example1Model_isS5`,
  `example1Model_satisfies_s₂`: finite carriers, three-world $\mathbf{S5}$ epistemic Kripke model,
  and modal knowledge truths at world $s_2$.
- `ex1Arg123`, `ex1Arg12`, `ex1Arg13`, `ex1Arg23`, `ex1Arg1`, `ex1Arg2`, `ex1Arg3`, `ex1GenArg`,
  `ex1GenArg_avail_a_iff`, `ex1GenArg_avail_b_iff`, `ex1GenArg_diagram_attacks`,
  `ex1GenArg_isIrrefl`, `example1_generatedArgumentModel_isNontrivial`: all seven nonempty-subset
  arguments, generated argument Kripke model, availability characterizations, complete diagram
  attack verification, irreflexivity, and nontriviality.
- `MayorProp`, `MayorAgent`, `MayorArg`, `mayorArgumentModel`, `mayorArgumentModel_isIrrefl`,
  `mayorArgumentModel_attackLe_iff`, `mayorArgumentModel_attackLe_hasse`: finite carriers,
  mayor-debate argument Kripke model, irreflexivity, and Hasse diagram of attack strength.
- `mayorUltrafilterAliceSet`, `mayorUltrafilterBobSet`, `mayorWorldAlice`, `mayorWorldBob`,
  `mayorWorldAlice_ne_mayorWorldBob`, `mayorArgumentModel_isNontrivial`,
  `mayorArgumentModel_isArgUltrafilter_iff`, `mayorWorld_eq_alice_or_bob`: exact classification
  of all preorder ultrafilters of the mayor-debate argument model.
- `mayorEpistemicModel`, `mayorEpistemicModel_isS5`, `mayorEpistemicModel_rel_diagram`,
  `mayorEpistemicModel_satisfies_worlds`, `mayorEpistemicModel_satisfies_knowledge`: generated
  $\mathbf{S5}$ epistemic Kripke model and verification of its accessibility relations, atomic
  valuations, and epistemic knowledge formulas.

## Source correspondence

- `main.tex`:
  `Ex1Prop`, `Ex1Agent`, `Ex1World`, `example1Model`, `example1Model_isS5`,
  `example1Model_satisfies_s₂`, `ex1Arg123`, `ex1Arg12`, `ex1Arg13`, `ex1Arg23`, `ex1Arg1`,
  `ex1Arg2`, `ex1Arg3`, `ex1GenArg`, `ex1GenArg_avail_a_iff`, `ex1GenArg_avail_b_iff`,
  `ex1GenArg_diagram_attacks`, `ex1GenArg_isIrrefl`, and
  `example1_generatedArgumentModel_isNontrivial`.
- `main.tex`:
  `MayorProp`, `MayorAgent`, `MayorArg`, `mayorArgumentModel`, `mayorArgumentModel_isIrrefl`,
  `mayorArgumentModel_attackLe_iff`, `mayorArgumentModel_attackLe_hasse`,
  `mayorUltrafilterAliceSet`, `mayorUltrafilterBobSet`, `mayorWorldAlice`, `mayorWorldBob`,
  `mayorWorldAlice_ne_mayorWorldBob`, `mayorArgumentModel_isNontrivial`,
  `mayorArgumentModel_isArgUltrafilter_iff`, `mayorWorld_eq_alice_or_bob`,
  `mayorEpistemicModel`, `mayorEpistemicModel_isS5`, `mayorEpistemicModel_rel_diagram`,
  `mayorEpistemicModel_satisfies_worlds`, and `mayorEpistemicModel_satisfies_knowledge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_13082

/-! ### Knowledge-to-Argumentation Worked Example -/

section Example1

/-- Atomic propositions $p$ and $q$ for the three-world knowledge-to-argumentation model. -/
inductive Ex1Prop : Type
  | p : Ex1Prop
  | q : Ex1Prop
  deriving DecidableEq

/-- Epistemic agents $a$ and $b$ for the three-world knowledge-to-argumentation model. -/
inductive Ex1Agent : Type
  | a : Ex1Agent
  | b : Ex1Agent
  deriving DecidableEq

/-- Possible worlds $s_1, s_2, s_3$ for the three-world knowledge-to-argumentation model. -/
inductive Ex1World : Type
  | s₁ : Ex1World
  | s₂ : Ex1World
  | s₃ : Ex1World
  deriving DecidableEq

/-- Three-world epistemic Kripke model $\mathfrak{M} = (S, E, F)$ where $s_1$ satisfies $p$ only,
$s_2$ satisfies $p$ and $q$, $s_3$ satisfies $q$ only, $E(a)$ partitions $S$ into
$\{s_1, s_2\}$ and $\{s_3\}$, and $E(b)$ partitions $S$ into $\{s_1\}$ and $\{s_2, s_3\}$. -/
def example1Model : EpistemicKripkeModel Ex1Prop Ex1Agent Ex1World where
  rel
    | .a => {(s, t) | (s = .s₃) ↔ (t = .s₃)}
    | .b => {(s, t) | (s = .s₁) ↔ (t = .s₁)}
  val
    | .p => {.s₁, .s₂}
    | .q => {.s₂, .s₃}

/-- Definitional expansion of `example1Model`. -/
lemma example1Model_def :
    example1Model =
      { rel := fun i ↦ match i with
          | .a => {(s, t) | (s = .s₃) ↔ (t = .s₃)}
          | .b => {(s, t) | (s = .s₁) ↔ (t = .s₁)}
        val := fun r ↦ match r with
          | .p => {.s₁, .s₂}
          | .q => {.s₂, .s₃} } :=
  rfl

/-- Accessibility characterization for agent $a$ in `example1Model`. -/
@[simp, grind =]
theorem mem_example1Model_rel_a_iff {s t : Ex1World} :
    (s, t) ∈ example1Model.rel .a ↔ ((s = .s₃) ↔ (t = .s₃)) :=
  Iff.rfl

/-- Accessibility characterization for agent $b$ in `example1Model`. -/
@[simp, grind =]
theorem mem_example1Model_rel_b_iff {s t : Ex1World} :
    (s, t) ∈ example1Model.rel .b ↔ ((s = .s₁) ↔ (t = .s₁)) :=
  Iff.rfl

/-- Valuation of proposition $p$ in `example1Model` is $\{s_1, s_2\}$. -/
@[simp, grind =]
theorem example1Model_val_p :
    example1Model.val .p = {.s₁, .s₂} :=
  rfl

/-- Valuation of proposition $q$ in `example1Model` is $\{s_2, s_3\}$. -/
@[simp, grind =]
theorem example1Model_val_q :
    example1Model.val .q = {.s₂, .s₃} :=
  rfl

/-- `example1Model` is an $\mathbf{S5}$ epistemic Kripke model. -/
theorem example1Model_isS5 : example1Model.IsS5 := by
  rw [EpistemicKripkeModel.isS5_iff]
  intro i
  cases i with
  | a =>
    refine ⟨fun s ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
    · rw [mem_example1Model_rel_a_iff]
    · rw [mem_example1Model_rel_a_iff] at h ⊢
      exact h.symm
    · rw [mem_example1Model_rel_a_iff] at h₁ h₂ ⊢
      exact h₁.trans h₂
  | b =>
    refine ⟨fun s ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
    · rw [mem_example1Model_rel_b_iff]
    · rw [mem_example1Model_rel_b_iff] at h ⊢
      exact h.symm
    · rw [mem_example1Model_rel_b_iff] at h₁ h₂ ⊢
      exact h₁.trans h₂

/-- Agent $a$'s epistemic equivalence class at $s_2$ in `example1Model` is $\{s_1, s_2\}$. -/
theorem example1Model_equivClass_a_s₂ :
    example1Model.equivClass .a .s₂ = {.s₁, .s₂} := by
  ext t
  rw [EpistemicKripkeModel.mem_equivClass_iff, mem_example1Model_rel_a_iff]
  cases t <;> simp

/-- Agent $a$'s epistemic equivalence class at $s_3$ in `example1Model` is $\{s_3\}$. -/
theorem example1Model_equivClass_a_s₃ :
    example1Model.equivClass .a .s₃ = {.s₃} := by
  ext t
  rw [EpistemicKripkeModel.mem_equivClass_iff, mem_example1Model_rel_a_iff]
  cases t <;> simp

/-- Agent $b$'s epistemic equivalence class at $s_1$ in `example1Model` is $\{s_1\}$. -/
theorem example1Model_equivClass_b_s₁ :
    example1Model.equivClass .b .s₁ = {.s₁} := by
  ext t
  rw [EpistemicKripkeModel.mem_equivClass_iff, mem_example1Model_rel_b_iff]
  cases t <;> simp

/-- Agent $b$'s epistemic equivalence class at $s_2$ in `example1Model` is $\{s_2, s_3\}$. -/
theorem example1Model_equivClass_b_s₂ :
    example1Model.equivClass .b .s₂ = {.s₂, .s₃} := by
  ext t
  rw [EpistemicKripkeModel.mem_equivClass_iff, mem_example1Model_rel_b_iff]
  cases t <;> simp

/-- At the actual world $s_2$ of `example1Model`, $p \land q$ holds, agent $a$ knows $p$ but does
not know $q$, and agent $b$ knows $q$ but does not know $p$. -/
theorem example1Model_satisfies_s₂ :
    example1Model.Satisfies .s₂ (.and (.atom .p) (.atom .q)) ∧
      example1Model.Satisfies .s₂ (.know .a (.atom .p)) ∧
      ¬ example1Model.Satisfies .s₂ (.know .a (.atom .q)) ∧
      example1Model.Satisfies .s₂ (.know .b (.atom .q)) ∧
      ¬ example1Model.Satisfies .s₂ (.know .b (.atom .p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [EpistemicKripkeModel.satisfies_and, EpistemicKripkeModel.satisfies_atom,
      EpistemicKripkeModel.satisfies_atom, example1Model_val_p, example1Model_val_q]
    exact ⟨by simp, by simp⟩
  · rw [EpistemicKripkeModel.satisfies_know]
    intro t ht
    rw [mem_example1Model_rel_a_iff] at ht
    rw [EpistemicKripkeModel.satisfies_atom, example1Model_val_p]
    cases t <;> simp at ht ⊢
  · rw [EpistemicKripkeModel.satisfies_know]
    intro h
    have h1 := h .s₁ (by rw [mem_example1Model_rel_a_iff]; simp)
    rw [EpistemicKripkeModel.satisfies_atom, example1Model_val_q] at h1
    simp at h1
  · rw [EpistemicKripkeModel.satisfies_know]
    intro t ht
    rw [mem_example1Model_rel_b_iff] at ht
    rw [EpistemicKripkeModel.satisfies_atom, example1Model_val_q]
    cases t <;> simp at ht ⊢
  · rw [EpistemicKripkeModel.satisfies_know]
    intro h
    have h3 := h .s₃ (by rw [mem_example1Model_rel_b_iff]; simp)
    rw [EpistemicKripkeModel.satisfies_atom, example1Model_val_p] at h3
    simp at h3

/-- The universal possible argument $\{s_1, s_2, s_3\}$. -/
def ex1Arg123 : NonemptySet Ex1World :=
  ⟨{.s₁, .s₂, .s₃}, ⟨.s₁, Set.mem_insert _ _⟩⟩

/-- Definitional expansion of `ex1Arg123`. -/
lemma ex1Arg123_def :
    ex1Arg123 = ⟨{.s₁, .s₂, .s₃}, ⟨.s₁, Set.mem_insert _ _⟩⟩ :=
  rfl

/-- Underlying set of `ex1Arg123`. -/
@[simp, grind =]
theorem coe_ex1Arg123 :
    (ex1Arg123 : Set Ex1World) = {.s₁, .s₂, .s₃} :=
  rfl

/-- The two-world argument $\{s_1, s_2\}$ asserting $p$. -/
def ex1Arg12 : NonemptySet Ex1World :=
  ⟨{.s₁, .s₂}, ⟨.s₁, Set.mem_insert _ _⟩⟩

/-- Definitional expansion of `ex1Arg12`. -/
lemma ex1Arg12_def :
    ex1Arg12 = ⟨{.s₁, .s₂}, ⟨.s₁, Set.mem_insert _ _⟩⟩ :=
  rfl

/-- Underlying set of `ex1Arg12`. -/
@[simp, grind =]
theorem coe_ex1Arg12 :
    (ex1Arg12 : Set Ex1World) = {.s₁, .s₂} :=
  rfl

/-- The two-world argument $\{s_1, s_3\}$. -/
def ex1Arg13 : NonemptySet Ex1World :=
  ⟨{.s₁, .s₃}, ⟨.s₁, Set.mem_insert _ _⟩⟩

/-- Definitional expansion of `ex1Arg13`. -/
lemma ex1Arg13_def :
    ex1Arg13 = ⟨{.s₁, .s₃}, ⟨.s₁, Set.mem_insert _ _⟩⟩ :=
  rfl

/-- Underlying set of `ex1Arg13`. -/
@[simp, grind =]
theorem coe_ex1Arg13 :
    (ex1Arg13 : Set Ex1World) = {.s₁, .s₃} :=
  rfl

/-- The two-world argument $\{s_2, s_3\}$ asserting $q$. -/
def ex1Arg23 : NonemptySet Ex1World :=
  ⟨{.s₂, .s₃}, ⟨.s₂, Set.mem_insert _ _⟩⟩

/-- Definitional expansion of `ex1Arg23`. -/
lemma ex1Arg23_def :
    ex1Arg23 = ⟨{.s₂, .s₃}, ⟨.s₂, Set.mem_insert _ _⟩⟩ :=
  rfl

/-- Underlying set of `ex1Arg23`. -/
@[simp, grind =]
theorem coe_ex1Arg23 :
    (ex1Arg23 : Set Ex1World) = {.s₂, .s₃} :=
  rfl

/-- The singleton argument $\{s_1\}$. -/
def ex1Arg1 : NonemptySet Ex1World :=
  ⟨{.s₁}, Set.singleton_nonempty Ex1World.s₁⟩

/-- Definitional expansion of `ex1Arg1`. -/
lemma ex1Arg1_def :
    ex1Arg1 = ⟨{.s₁}, Set.singleton_nonempty Ex1World.s₁⟩ :=
  rfl

/-- Underlying set of `ex1Arg1`. -/
@[simp, grind =]
theorem coe_ex1Arg1 :
    (ex1Arg1 : Set Ex1World) = {.s₁} :=
  rfl

/-- The singleton argument $\{s_2\}$. -/
def ex1Arg2 : NonemptySet Ex1World :=
  ⟨{.s₂}, Set.singleton_nonempty Ex1World.s₂⟩

/-- Definitional expansion of `ex1Arg2`. -/
lemma ex1Arg2_def :
    ex1Arg2 = ⟨{.s₂}, Set.singleton_nonempty Ex1World.s₂⟩ :=
  rfl

/-- Underlying set of `ex1Arg2`. -/
@[simp, grind =]
theorem coe_ex1Arg2 :
    (ex1Arg2 : Set Ex1World) = {.s₂} :=
  rfl

/-- The singleton argument $\{s_3\}$. -/
def ex1Arg3 : NonemptySet Ex1World :=
  ⟨{.s₃}, Set.singleton_nonempty Ex1World.s₃⟩

/-- Definitional expansion of `ex1Arg3`. -/
lemma ex1Arg3_def :
    ex1Arg3 = ⟨{.s₃}, Set.singleton_nonempty Ex1World.s₃⟩ :=
  rfl

/-- Underlying set of `ex1Arg3`. -/
@[simp, grind =]
theorem coe_ex1Arg3 :
    (ex1Arg3 : Set Ex1World) = {.s₃} :=
  rfl

/-- Every nonempty subset of `Ex1World` is one of the seven arguments `ex1Arg123`, `ex1Arg12`,
`ex1Arg13`, `ex1Arg23`, `ex1Arg1`, `ex1Arg2`, `ex1Arg3`. -/
theorem nonemptySet_ex1World_eq (U : NonemptySet Ex1World) :
    U = ex1Arg123 ∨ U = ex1Arg12 ∨ U = ex1Arg13 ∨ U = ex1Arg23 ∨
      U = ex1Arg1 ∨ U = ex1Arg2 ∨ U = ex1Arg3 := by
  by_cases h1 : .s₁ ∈ U.1 <;> by_cases h2 : .s₂ ∈ U.1 <;> by_cases h3 : .s₃ ∈ U.1
  · exact Or.inl (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))
  · exact Or.inr (Or.inl (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3])))
  · exact Or.inr (Or.inr (Or.inl
      (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3])))))))
  · obtain ⟨s, hs⟩ := U.2
    cases s with
    | s₁ => exact absurd hs h1
    | s₂ => exact absurd hs h2
    | s₃ => exact absurd hs h3

/-- The argument Kripke model generated from `example1Model` at the actual world $s_2$. -/
def ex1GenArg : ArgumentKripkeModel Ex1Prop Ex1Agent (NonemptySet Ex1World) :=
  generatedArgumentModel example1Model .s₂

/-- Definitional expansion of `ex1GenArg`. -/
lemma ex1GenArg_def :
    ex1GenArg = generatedArgumentModel example1Model .s₂ :=
  rfl

/-- Attack relation of `ex1GenArg`. -/
@[simp, grind =]
theorem ex1GenArg_attack :
    ex1GenArg.attack = mediumAttackRel example1Model :=
  rfl

/-- Availability function of `ex1GenArg`. -/
@[simp, grind =]
theorem ex1GenArg_avail :
    ex1GenArg.avail = epistemicAvail example1Model .s₂ :=
  rfl

/-- `ex1GenArg` is an irreflexive argument Kripke model. -/
theorem ex1GenArg_isIrrefl : ex1GenArg.IsIrrefl :=
  isIrrefl_generatedArgumentModel example1Model .s₂

/-- Exact characterization of arguments available to agent $a$ in `ex1GenArg`: precisely the
supersets $\{s_1, s_2\}$ and $\{s_1, s_2, s_3\}$ of $[s_2]_a$. -/
theorem ex1GenArg_avail_a_iff (U : NonemptySet Ex1World) :
    U ∈ ex1GenArg.avail .a ↔ U = ex1Arg12 ∨ U = ex1Arg123 := by
  rw [ex1GenArg_avail, mem_epistemicAvail_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : .s₁ ∈ U.1 := h .s₁ (by simp)
    have h2 : .s₂ ∈ U.1 := h .s₂ (by simp)
    by_cases h3 : .s₃ ∈ U.1
    · exact Or.inr (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))
    · exact Or.inl (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))
  · rintro (rfl | rfl) t ht
    · rw [mem_example1Model_rel_a_iff] at ht
      cases t <;> simp at ht ⊢
    · rw [mem_example1Model_rel_a_iff] at ht
      cases t <;> simp at ht ⊢

/-- Exact characterization of arguments available to agent $b$ in `ex1GenArg`: precisely the
supersets $\{s_2, s_3\}$ and $\{s_1, s_2, s_3\}$ of $[s_2]_b$. -/
theorem ex1GenArg_avail_b_iff (U : NonemptySet Ex1World) :
    U ∈ ex1GenArg.avail .b ↔ U = ex1Arg23 ∨ U = ex1Arg123 := by
  rw [ex1GenArg_avail, mem_epistemicAvail_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h2 : .s₂ ∈ U.1 := h .s₂ (by simp)
    have h3 : .s₃ ∈ U.1 := h .s₃ (by simp)
    by_cases h1 : .s₁ ∈ U.1
    · exact Or.inr (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))
    · exact Or.inl (Subtype.ext (Set.ext fun s ↦ by cases s <;> simp [h1, h2, h3]))
  · rintro (rfl | rfl) t ht
    · rw [mem_example1Model_rel_b_iff] at ht
      cases t <;> simp at ht ⊢
    · rw [mem_example1Model_rel_b_iff] at ht
      cases t <;> simp at ht ⊢

private lemma mem_ex1GenArg_attack_of_witness {r : Ex1Prop} {U V : NonemptySet Ex1World}
    (t : Ex1World) (htU : t ∈ U.1)
    (hr : ∀ s ∈ V.1, (t ∈ example1Model.val r ∧ s ∉ example1Model.val r) ∨
      (t ∉ example1Model.val r ∧ s ∈ example1Model.val r)) :
    (U, V) ∈ ex1GenArg.attack r := by
  rw [ex1GenArg_attack, mem_mediumAttackRel_iff]
  exact ⟨t, htU, hr⟩

/-- Verification of every directed and bidirectional attack edge in the diagram of `ex1GenArg`. -/
theorem ex1GenArg_diagram_attacks :
    (ex1Arg123, ex1Arg12) ∈ ex1GenArg.attack .p ∧
      (ex1Arg123, ex1Arg23) ∈ ex1GenArg.attack .q ∧
      (ex1Arg12, ex1Arg23) ∈ ex1GenArg.attack .q ∧
      (ex1Arg13, ex1Arg12) ∈ ex1GenArg.attack .p ∧
      (ex1Arg13, ex1Arg23) ∈ ex1GenArg.attack .q ∧
      (ex1Arg23, ex1Arg12) ∈ ex1GenArg.attack .p ∧
      (ex1Arg1, ex1Arg2) ∈ ex1GenArg.attack .q ∧
      (ex1Arg2, ex1Arg1) ∈ ex1GenArg.attack .q ∧
      (ex1Arg1, ex1Arg3) ∈ ex1GenArg.attack .p ∧
      (ex1Arg3, ex1Arg1) ∈ ex1GenArg.attack .p ∧
      (ex1Arg1, ex1Arg3) ∈ ex1GenArg.attack .q ∧
      (ex1Arg3, ex1Arg1) ∈ ex1GenArg.attack .q ∧
      (ex1Arg3, ex1Arg2) ∈ ex1GenArg.attack .p ∧
      (ex1Arg2, ex1Arg3) ∈ ex1GenArg.attack .p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₂ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₁ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₃ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢
  · refine mem_ex1GenArg_attack_of_witness .s₂ (by simp) fun r hr ↦ ?_
    cases r <;> simp at hr ⊢

/-- `ex1GenArg` is a nontrivial argument Kripke model. -/
theorem example1_generatedArgumentModel_isNontrivial : ex1GenArg.IsNontrivial :=
  isNontrivial_generatedArgumentModel_of_exists_ne_val .s₂ (p := .p) (t₁ := .s₁) (t₂ := .s₃)
    (by simp) (by simp)

end Example1

/-! ### Argumentation-to-Knowledge Worked Example ("Running for the Mayor") -/

section MayorExample

/-- Propositions $p$ ("considerable unemployment exists") and $q$ ("considering aging,
unemployment is not a serious problem") in the mayor-election debate. -/
inductive MayorProp : Type
  | p : MayorProp
  | q : MayorProp
  deriving DecidableEq

/-- Candidates $a$ (Alice) and $b$ (Bob) in the mayor-election debate. -/
inductive MayorAgent : Type
  | a : MayorAgent
  | b : MayorAgent
  deriving DecidableEq

/-- Consecutive arguments $A_1, B, A_2$ uttered in the mayor-election debate. -/
inductive MayorArg : Type
  | A₁ : MayorArg
  | B : MayorArg
  | A₂ : MayorArg
  deriving DecidableEq

/-- Argument Kripke model $\mathfrak{N} = (\mathbb{W}, A, G)$ representing the mayor-election
debate: $B$ attacks $A_1$ with respect to $p$, $A_2$ attacks $B$ with respect to $q$,
$G(a) = \{A_1, A_2\}$, and $G(b) = \emptyset$. -/
def mayorArgumentModel : ArgumentKripkeModel MayorProp MayorAgent MayorArg where
  attack
    | .p => {(.A₁, .B)}
    | .q => {(.B, .A₂)}
  avail
    | .a => {.A₁, .A₂}
    | .b => ∅

/-- Definitional expansion of `mayorArgumentModel`. -/
lemma mayorArgumentModel_def :
    mayorArgumentModel =
      { attack := fun r ↦ match r with
          | .p => {(.A₁, .B)}
          | .q => {(.B, .A₂)}
        avail := fun i ↦ match i with
          | .a => {.A₁, .A₂}
          | .b => ∅ } :=
  rfl

/-- Attack relation for proposition $p$ in `mayorArgumentModel` is $\{(A_1, B)\}$. -/
@[simp, grind =]
theorem mayorArgumentModel_attack_p :
    mayorArgumentModel.attack .p = {(.A₁, .B)} :=
  rfl

/-- Attack relation for proposition $q$ in `mayorArgumentModel` is $\{(B, A_2)\}$. -/
@[simp, grind =]
theorem mayorArgumentModel_attack_q :
    mayorArgumentModel.attack .q = {(.B, .A₂)} :=
  rfl

/-- Availability set for Alice ($a$) in `mayorArgumentModel` is $\{A_1, A_2\}$. -/
@[simp, grind =]
theorem mayorArgumentModel_avail_a :
    mayorArgumentModel.avail .a = {.A₁, .A₂} :=
  rfl

/-- Availability set for Bob ($b$) in `mayorArgumentModel` is $\emptyset$. -/
@[simp, grind =]
theorem mayorArgumentModel_avail_b :
    mayorArgumentModel.avail .b = ∅ :=
  rfl

/-- `mayorArgumentModel` is an irreflexive argument Kripke model. -/
theorem mayorArgumentModel_isIrrefl : mayorArgumentModel.IsIrrefl := by
  rw [ArgumentKripkeModel.isIrrefl_iff]
  intro r
  cases r with
  | p =>
    refine ⟨fun U hUU ↦ ?_⟩
    rw [mayorArgumentModel_attack_p, Set.mem_singleton_iff, Prod.mk.injEq] at hUU
    cases hUU.1.symm.trans hUU.2
  | q =>
    refine ⟨fun U hUU ↦ ?_⟩
    rw [mayorArgumentModel_attack_q, Set.mem_singleton_iff, Prod.mk.injEq] at hUU
    cases hUU.1.symm.trans hUU.2

/-- Complete characterization of the attack-power preorder `mayorArgumentModel.attackLe`:
$U \le V$ holds if and only if $V = A_1$ or $U = V$. -/
theorem mayorArgumentModel_attackLe_iff (U V : MayorArg) :
    mayorArgumentModel.attackLe U V ↔ V = .A₁ ∨ U = V := by
  rw [ArgumentKripkeModel.attackLe_iff]
  refine ⟨fun h ↦ ?_, fun h r Z hZV ↦ ?_⟩
  · cases V with
    | A₁ => exact Or.inl rfl
    | B =>
      have hB := h .p .A₁ (by rw [mayorArgumentModel_attack_p]; exact Set.mem_singleton _)
      rw [mayorArgumentModel_attack_p, Set.mem_singleton_iff, Prod.mk.injEq] at hB
      exact Or.inr hB.2
    | A₂ =>
      have hA₂ := h .q .B (by rw [mayorArgumentModel_attack_q]; exact Set.mem_singleton _)
      rw [mayorArgumentModel_attack_q, Set.mem_singleton_iff, Prod.mk.injEq] at hA₂
      exact Or.inr hA₂.2
  · rcases h with rfl | rfl
    · cases r with
      | p =>
        rw [mayorArgumentModel_attack_p, Set.mem_singleton_iff, Prod.mk.injEq] at hZV
        cases hZV.2
      | q =>
        rw [mayorArgumentModel_attack_q, Set.mem_singleton_iff, Prod.mk.injEq] at hZV
        cases hZV.2
    · exact hZV

/-- Verification of the V-shaped Hasse diagram of `mayorArgumentModel.attackLe`: $A_2 \le A_1$
and $B \le A_1$, while no other distinct arguments are comparable. -/
theorem mayorArgumentModel_attackLe_hasse :
    mayorArgumentModel.attackLe .A₂ .A₁ ∧
      mayorArgumentModel.attackLe .B .A₁ ∧
      ¬ mayorArgumentModel.attackLe .A₁ .A₂ ∧
      ¬ mayorArgumentModel.attackLe .A₁ .B ∧
      ¬ mayorArgumentModel.attackLe .A₂ .B ∧
      ¬ mayorArgumentModel.attackLe .B .A₂ := by
  simp only [mayorArgumentModel_attackLe_iff]
  simp

/-- The ultrafilter subset $\{A_1, A_2\}$ corresponding to Alice's winning world. -/
def mayorUltrafilterAliceSet : Set MayorArg :=
  {.A₁, .A₂}

/-- Definitional expansion of `mayorUltrafilterAliceSet`. -/
lemma mayorUltrafilterAliceSet_def :
    mayorUltrafilterAliceSet = {.A₁, .A₂} :=
  rfl

/-- Membership characterization for `mayorUltrafilterAliceSet`. -/
@[simp, grind =]
theorem mem_mayorUltrafilterAliceSet_iff {x : MayorArg} :
    x ∈ mayorUltrafilterAliceSet ↔ x = .A₁ ∨ x = .A₂ :=
  Iff.rfl

/-- The ultrafilter subset $\{A_1, B\}$ corresponding to Bob's alternative world. -/
def mayorUltrafilterBobSet : Set MayorArg :=
  {.A₁, .B}

/-- Definitional expansion of `mayorUltrafilterBobSet`. -/
lemma mayorUltrafilterBobSet_def :
    mayorUltrafilterBobSet = {.A₁, .B} :=
  rfl

/-- Membership characterization for `mayorUltrafilterBobSet`. -/
@[simp, grind =]
theorem mem_mayorUltrafilterBobSet_iff {x : MayorArg} :
    x ∈ mayorUltrafilterBobSet ↔ x = .A₁ ∨ x = .B :=
  Iff.rfl

/-- `{A₁, A₂}` is an argument ultrafilter of `mayorArgumentModel`. -/
theorem mayorUltrafilterAliceSet_isArgUltrafilter :
    mayorArgumentModel.IsArgUltrafilter mayorUltrafilterAliceSet := by
  rw [ArgumentKripkeModel.isArgUltrafilter_iff, ArgumentKripkeModel.isProperArgFilter_iff,
    ArgumentKripkeModel.isArgFilter_iff]
  refine ⟨⟨⟨⟨.A₁, by simp⟩, fun u v hu huv ↦ ?_, fun u hu v hv ↦ ?_⟩, fun huniv ↦ ?_⟩, ?_⟩
  · rw [mayorArgumentModel_attackLe_iff] at huv
    rw [mem_mayorUltrafilterAliceSet_iff] at hu ⊢
    rcases huv with rfl | rfl
    · exact Or.inl rfl
    · exact hu
  · rw [mem_mayorUltrafilterAliceSet_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨.A₁, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.A₂, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.A₂, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.A₂, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
  · have hB : MayorArg.B ∈ mayorUltrafilterAliceSet := by
      rw [huniv]
      exact Set.mem_univ _
    simp at hB
  · rintro ⟨V, ⟨hsub, hnsub⟩, hV⟩
    rw [ArgumentKripkeModel.isArgFilter_iff] at hV
    have hBV : MayorArg.B ∈ V := by
      by_contra hnot
      apply hnsub
      intro x hxV
      rw [mem_mayorUltrafilterAliceSet_iff]
      cases x with
      | A₁ => exact Or.inl rfl
      | A₂ => exact Or.inr rfl
      | B => exact absurd hxV hnot
    have hA₂V : MayorArg.A₂ ∈ V := hsub (by simp)
    obtain ⟨w, _, hwA₂, hwB⟩ := hV.2.2 .A₂ hA₂V .B hBV
    rw [mayorArgumentModel_attackLe_iff] at hwA₂ hwB
    rcases hwA₂ with h1 | rfl
    · cases h1
    · rcases hwB with h2 | h2 <;> cases h2

/-- `{A₁, B}` is an argument ultrafilter of `mayorArgumentModel`. -/
theorem mayorUltrafilterBobSet_isArgUltrafilter :
    mayorArgumentModel.IsArgUltrafilter mayorUltrafilterBobSet := by
  rw [ArgumentKripkeModel.isArgUltrafilter_iff, ArgumentKripkeModel.isProperArgFilter_iff,
    ArgumentKripkeModel.isArgFilter_iff]
  refine ⟨⟨⟨⟨.A₁, by simp⟩, fun u v hu huv ↦ ?_, fun u hu v hv ↦ ?_⟩, fun huniv ↦ ?_⟩, ?_⟩
  · rw [mayorArgumentModel_attackLe_iff] at huv
    rw [mem_mayorUltrafilterBobSet_iff] at hu ⊢
    rcases huv with rfl | rfl
    · exact Or.inl rfl
    · exact hu
  · rw [mem_mayorUltrafilterBobSet_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨.A₁, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.B, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.B, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
    · exact ⟨.B, by simp, by rw [mayorArgumentModel_attackLe_iff]; simp,
        by rw [mayorArgumentModel_attackLe_iff]; simp⟩
  · have hA₂ : MayorArg.A₂ ∈ mayorUltrafilterBobSet := by
      rw [huniv]
      exact Set.mem_univ _
    simp at hA₂
  · rintro ⟨V, ⟨hsub, hnsub⟩, hV⟩
    rw [ArgumentKripkeModel.isArgFilter_iff] at hV
    have hA₂V : MayorArg.A₂ ∈ V := by
      by_contra hnot
      apply hnsub
      intro x hxV
      rw [mem_mayorUltrafilterBobSet_iff]
      cases x with
      | A₁ => exact Or.inl rfl
      | B => exact Or.inr rfl
      | A₂ => exact absurd hxV hnot
    have hBV : MayorArg.B ∈ V := hsub (by simp)
    obtain ⟨w, _, hwA₂, hwB⟩ := hV.2.2 .A₂ hA₂V .B hBV
    rw [mayorArgumentModel_attackLe_iff] at hwA₂ hwB
    rcases hwA₂ with h1 | rfl
    · cases h1
    · rcases hwB with h2 | h2 <;> cases h2

/-- Alice's ultrafilter possible world $\{A_1, A_2\}$ in `mayorArgumentModel.UltrafilterSet`. -/
def mayorWorldAlice : mayorArgumentModel.UltrafilterSet :=
  ⟨mayorUltrafilterAliceSet, mayorUltrafilterAliceSet_isArgUltrafilter⟩

/-- Definitional expansion of `mayorWorldAlice`. -/
lemma mayorWorldAlice_def :
    mayorWorldAlice = ⟨mayorUltrafilterAliceSet, mayorUltrafilterAliceSet_isArgUltrafilter⟩ :=
  rfl

/-- Underlying argument subset of `mayorWorldAlice`. -/
@[simp, grind =]
theorem coe_mayorWorldAlice :
    (mayorWorldAlice : Set MayorArg) = mayorUltrafilterAliceSet :=
  rfl

/-- Bob's ultrafilter possible world $\{A_1, B\}$ in `mayorArgumentModel.UltrafilterSet`. -/
def mayorWorldBob : mayorArgumentModel.UltrafilterSet :=
  ⟨mayorUltrafilterBobSet, mayorUltrafilterBobSet_isArgUltrafilter⟩

/-- Definitional expansion of `mayorWorldBob`. -/
lemma mayorWorldBob_def :
    mayorWorldBob = ⟨mayorUltrafilterBobSet, mayorUltrafilterBobSet_isArgUltrafilter⟩ :=
  rfl

/-- Underlying argument subset of `mayorWorldBob`. -/
@[simp, grind =]
theorem coe_mayorWorldBob :
    (mayorWorldBob : Set MayorArg) = mayorUltrafilterBobSet :=
  rfl

/-- The two ultrafilter possible worlds `mayorWorldAlice` and `mayorWorldBob` are distinct. -/
theorem mayorWorldAlice_ne_mayorWorldBob : mayorWorldAlice ≠ mayorWorldBob := by
  intro h
  have hmem : MayorArg.A₂ ∈ (mayorWorldAlice : Set MayorArg) := by simp
  rw [h] at hmem
  simp at hmem

/-- `mayorArgumentModel` is a nontrivial argument Kripke model. -/
theorem mayorArgumentModel_isNontrivial : mayorArgumentModel.IsNontrivial := by
  rw [ArgumentKripkeModel.isNontrivial_iff_exists]
  exact ⟨mayorUltrafilterAliceSet, mayorUltrafilterAliceSet_isArgUltrafilter⟩

/-- Complete classification of argument ultrafilters of `mayorArgumentModel`: the only
ultrafilters are `{A₁, A₂}` and `{A₁, B}`. -/
theorem mayorArgumentModel_isArgUltrafilter_iff (U : Set MayorArg) :
    mayorArgumentModel.IsArgUltrafilter U ↔
      U = mayorUltrafilterAliceSet ∨ U = mayorUltrafilterBobSet := by
  refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
  · have hfilt := hU.isArgFilter
    obtain ⟨x, hxU⟩ := hfilt.nonempty
    have hA₁ : MayorArg.A₁ ∈ U :=
      hfilt.mem_of_attackLe hxU (by rw [mayorArgumentModel_attackLe_iff]; exact Or.inl rfl)
    by_cases hA₂ : MayorArg.A₂ ∈ U
    · by_cases hB : MayorArg.B ∈ U
      · exfalso
        apply hU.ne_univ
        ext y
        refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
        cases y with
        | A₁ => exact hA₁
        | A₂ => exact hA₂
        | B => exact hB
      · left
        ext y
        rw [mem_mayorUltrafilterAliceSet_iff]
        cases y with
        | A₁ => exact iff_of_true hA₁ (Or.inl rfl)
        | A₂ => exact iff_of_true hA₂ (Or.inr rfl)
        | B => exact iff_of_false hB (by simp)
    · by_cases hB : MayorArg.B ∈ U
      · right
        ext y
        rw [mem_mayorUltrafilterBobSet_iff]
        cases y with
        | A₁ => exact iff_of_true hA₁ (Or.inl rfl)
        | B => exact iff_of_true hB (Or.inr rfl)
        | A₂ => exact iff_of_false hA₂ (by simp)
      · exfalso
        apply hU.not_isArgFilter_of_ssubset (V := mayorUltrafilterAliceSet)
        · refine ⟨fun y hy ↦ ?_, fun hsub ↦ hA₂ (hsub (by simp))⟩
          rw [mem_mayorUltrafilterAliceSet_iff]
          cases y with
          | A₁ => exact Or.inl rfl
          | A₂ => exact absurd hy hA₂
          | B => exact absurd hy hB
        · exact mayorUltrafilterAliceSet_isArgUltrafilter.isArgFilter
  · rcases h with rfl | rfl
    · exact mayorUltrafilterAliceSet_isArgUltrafilter
    · exact mayorUltrafilterBobSet_isArgUltrafilter

/-- Every possible world in `mayorArgumentModel.UltrafilterSet` equals either `mayorWorldAlice`
or `mayorWorldBob`. -/
theorem mayorWorld_eq_alice_or_bob (U : mayorArgumentModel.UltrafilterSet) :
    U = mayorWorldAlice ∨ U = mayorWorldBob := by
  rcases (mayorArgumentModel_isArgUltrafilter_iff U.1).mp U.2 with h | h
  · exact Or.inl (ArgumentKripkeModel.UltrafilterSet.ext h)
  · exact Or.inr (ArgumentKripkeModel.UltrafilterSet.ext h)

/-- The generated epistemic Kripke model $\mathfrak{M}_g(\mathfrak{N}, A_2)$ for the
mayor-election debate relative to Alice's winning argument $A_2$. -/
def mayorEpistemicModel :
    EpistemicKripkeModel MayorProp MayorAgent mayorArgumentModel.UltrafilterSet :=
  generatedEpistemicModel mayorArgumentModel .A₂

/-- Definitional expansion of `mayorEpistemicModel`. -/
lemma mayorEpistemicModel_def :
    mayorEpistemicModel = generatedEpistemicModel mayorArgumentModel .A₂ :=
  rfl

/-- Epistemic accessibility relation of `mayorEpistemicModel`. -/
@[simp, grind =]
theorem mayorEpistemicModel_rel :
    mayorEpistemicModel.rel = generatedEpistemicRel mayorArgumentModel :=
  rfl

/-- Atomic valuation of `mayorEpistemicModel`. -/
@[simp, grind =]
theorem mayorEpistemicModel_val :
    mayorEpistemicModel.val = generatedEpistemicVal mayorArgumentModel .A₂ :=
  rfl

/-- `mayorEpistemicModel` is an $\mathbf{S5}$ epistemic Kripke model. -/
theorem mayorEpistemicModel_isS5 : mayorEpistemicModel.IsS5 :=
  isS5_generatedEpistemicModel mayorArgumentModel .A₂

/-- Alice distinguishes `mayorWorldAlice` from `mayorWorldBob`, while Bob considers both worlds
epistemically indistinguishable. -/
theorem mayorEpistemicModel_rel_diagram :
    (mayorWorldAlice, mayorWorldBob) ∉ mayorEpistemicModel.rel .a ∧
      (mayorWorldAlice, mayorWorldBob) ∈ mayorEpistemicModel.rel .b := by
  refine ⟨?_, ?_⟩
  · rw [mayorEpistemicModel_rel, mem_generatedEpistemicRel_iff, coe_mayorWorldAlice,
      coe_mayorWorldBob, mayorArgumentModel_avail_a]
    intro heq
    have hmem : MayorArg.A₂ ∈ mayorUltrafilterAliceSet ∩ {.A₁, .A₂} := ⟨by simp, by simp⟩
    rw [heq] at hmem
    simp at hmem
  · rw [mayorEpistemicModel_rel, mem_generatedEpistemicRel_iff, mayorArgumentModel_avail_b,
      Set.inter_empty, Set.inter_empty]

/-- In `mayorEpistemicModel`, `mayorWorldAlice` satisfies $p \land q$ while `mayorWorldBob`
satisfies $p \land \neg q$. -/
theorem mayorEpistemicModel_satisfies_worlds :
    mayorEpistemicModel.Satisfies mayorWorldAlice (.and (.atom .p) (.atom .q)) ∧
      mayorEpistemicModel.Satisfies mayorWorldBob (.and (.atom .p) (.neg (.atom .q))) := by
  have hp_alice : mayorWorldAlice ∈ mayorEpistemicModel.val .p := by
    rw [mayorEpistemicModel_val, mem_generatedEpistemicVal_iff]
    refine ⟨.A₁, by simp, fun v _ _ hv ↦ ?_⟩
    rw [mayorArgumentModel_attack_p, Set.mem_singleton_iff, Prod.mk.injEq] at hv
    cases hv.2
  have hq_alice : mayorWorldAlice ∈ mayorEpistemicModel.val .q := by
    rw [mayorEpistemicModel_val, mem_generatedEpistemicVal_iff]
    refine ⟨.A₂, by simp, fun v hv hle hatt ↦ ?_⟩
    rw [mayorArgumentModel_attackLe_iff] at hle
    rw [mayorArgumentModel_attack_q, Set.mem_singleton_iff, Prod.mk.injEq] at hatt
    rcases hle with h1 | rfl
    · cases h1
    · cases hatt.1
  have hp_bob : mayorWorldBob ∈ mayorEpistemicModel.val .p := by
    rw [mayorEpistemicModel_val, mem_generatedEpistemicVal_iff]
    refine ⟨.A₁, by simp, fun v _ _ hv ↦ ?_⟩
    rw [mayorArgumentModel_attack_p, Set.mem_singleton_iff, Prod.mk.injEq] at hv
    cases hv.2
  have hq_bob : mayorWorldBob ∉ mayorEpistemicModel.val .q := by
    rw [mayorEpistemicModel_val, mem_generatedEpistemicVal_iff]
    rintro ⟨u, hu, hfor⟩
    have hle : mayorArgumentModel.attackLe .B u := by
      rw [coe_mayorWorldBob, mem_mayorUltrafilterBobSet_iff] at hu
      rw [mayorArgumentModel_attackLe_iff]
      rcases hu with rfl | rfl <;> simp
    apply hfor .B (by simp) hle
    rw [mayorArgumentModel_attack_q]
    exact Set.mem_singleton _
  refine ⟨?_, ?_⟩
  · rw [EpistemicKripkeModel.satisfies_and, EpistemicKripkeModel.satisfies_atom,
      EpistemicKripkeModel.satisfies_atom]
    exact ⟨hp_alice, hq_alice⟩
  · rw [EpistemicKripkeModel.satisfies_and, EpistemicKripkeModel.satisfies_atom,
      EpistemicKripkeModel.satisfies_neg, EpistemicKripkeModel.satisfies_atom]
    exact ⟨hp_bob, hq_bob⟩

/-- At `mayorWorldAlice`, Alice knows $q$ whereas Bob does not know $q$, and both Alice and Bob
know $p$. -/
theorem mayorEpistemicModel_satisfies_knowledge :
    mayorEpistemicModel.Satisfies mayorWorldAlice (.know .a (.atom .q)) ∧
      ¬ mayorEpistemicModel.Satisfies mayorWorldAlice (.know .b (.atom .q)) ∧
      mayorEpistemicModel.Satisfies mayorWorldAlice (.know .a (.atom .p)) ∧
      mayorEpistemicModel.Satisfies mayorWorldAlice (.know .b (.atom .p)) := by
  obtain ⟨⟨hp_alice, hq_alice⟩, ⟨hp_bob, hnq_bob⟩⟩ := mayorEpistemicModel_satisfies_worlds
  rw [EpistemicKripkeModel.satisfies_atom] at hp_alice hq_alice hp_bob
  rw [EpistemicKripkeModel.satisfies_neg, EpistemicKripkeModel.satisfies_atom] at hnq_bob
  obtain ⟨hrel_na, hrel_b⟩ := mayorEpistemicModel_rel_diagram
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EpistemicKripkeModel.satisfies_know]
    intro U hU
    rw [EpistemicKripkeModel.satisfies_atom]
    rcases mayorWorld_eq_alice_or_bob U with rfl | rfl
    · exact hq_alice
    · exact absurd hU hrel_na
  · rw [EpistemicKripkeModel.satisfies_know]
    intro h
    have hbob := h mayorWorldBob hrel_b
    rw [EpistemicKripkeModel.satisfies_atom] at hbob
    exact hnq_bob hbob
  · rw [EpistemicKripkeModel.satisfies_know]
    intro U _
    rw [EpistemicKripkeModel.satisfies_atom]
    rcases mayorWorld_eq_alice_or_bob U with rfl | rfl
    · exact hp_alice
    · exact hp_bob
  · rw [EpistemicKripkeModel.satisfies_know]
    intro U _
    rw [EpistemicKripkeModel.satisfies_atom]
    rcases mayorWorld_eq_alice_or_bob U with rfl | rfl
    · exact hp_alice
    · exact hp_bob

end MayorExample

end Papers.arxiv_2209_13082
