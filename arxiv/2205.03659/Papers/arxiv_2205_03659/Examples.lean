module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03659.G3KGL

/-!
# Section 6.3 Meta-Mathematical Examples and Countermodel Construction

Formalization of the meta-mathematical $\mathbb{GL}$-theorems, the explicit three-world finite
tree countermodel printed by `!the_gl_countermodel;;`, and companion reflection-variant
countermodel checks from Section 6.3 of Maggesi and Perini Brogi (*Mechanising Gödel-Löb
provability logic in HOL Light*, `arXiv:2205.03659v2`), under standard Lean axioms:

- **Formalized Gödel's Second Incompleteness Theorem**
  (`GLForm.gl_second_incompleteness_theorem`):
  $\mathbb{GL} \vdash \neg \Box \bot \to \neg \Box \Diamond \top$.
- **Undecidability of Consistency** (`GLForm.gl_pa_undecidability_of_consistency`):
  $\mathbb{GL} \vdash \neg \Box \Box \bot \to
  \neg \Box \neg \Box \bot \land \neg \Box \neg \neg \Box \bot$.
- **Undecidability of Gödel's Formula** (`GLForm.gl_undecidability_of_godels_formula`):
  $\forall p,\ \mathbb{GL} \vdash \Box(p \leftrightarrow \neg \Box p) \land \neg \Box \Box \bot
  \to \neg \Box p \land \neg \Box \neg p$.
- **Reflection and Iterated Consistency** (`GLForm.gl_reflection_and_iterated_consistency`):
  $\forall p,\ \mathbb{GL} \vdash \Box((\Box p \to p) \to \Diamond \Diamond \top) \to
  \Diamond \Diamond \top \to \Box p \to p$.
- **Explicit 3-world countermodel** (`GLForm.reflectionPrincipleTree`,
  `GLForm.the_gl_countermodel_spec`, `GLForm.reflectionPrinciple_countermodel`,
  `GLForm.reflectionPrinciple_not_glProves`, `GLForm.not_forall_reflectionPrinciple_glProves`):
  verifying all 11 conjuncts printed by `!the_gl_countermodel;;` and refuting the reflection
  principle $\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$.
- **Companion reflection-variant countermodel**
  (`GLForm.erratum_section63_threeWorld_holds_prose_formula`,
  `GLForm.erratumTwoWorldTree`, `GLForm.erratum_section63_prose_formula_not_glProves`):
  showing that `reflectionPrincipleTree` satisfies the negated-disjunct variant
  $\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \neg \Box \neg p)$, while the minimal 2-world
  `IsITF` tree `erratumTwoWorldTree` refutes it.

## Main declarations

- `Papers.arxiv_2205_03659.GLForm.gl_second_incompleteness_theorem`
- `Papers.arxiv_2205_03659.GLForm.gl_pa_undecidability_of_consistency`
- `Papers.arxiv_2205_03659.GLForm.gl_undecidability_of_godels_formula`
- `Papers.arxiv_2205_03659.GLForm.gl_reflection_and_iterated_consistency`
- `Papers.arxiv_2205_03659.GLForm.reflectionPrincipleTree`,
  `Papers.arxiv_2205_03659.GLForm.reflectionPrincipleTree_def`
- `Papers.arxiv_2205_03659.GLForm.the_gl_countermodel_spec`
- `Papers.arxiv_2205_03659.GLForm.reflectionPrinciple_countermodel`,
  `Papers.arxiv_2205_03659.GLForm.reflectionPrinciple_not_glProves`,
  `Papers.arxiv_2205_03659.GLForm.not_forall_reflectionPrinciple_glProves`
- `Papers.arxiv_2205_03659.GLForm.erratum_section63_threeWorld_holds_prose_formula`,
  `Papers.arxiv_2205_03659.GLForm.erratumTwoWorldTree`,
  `Papers.arxiv_2205_03659.GLForm.erratumTwoWorldTree_def`,
  `Papers.arxiv_2205_03659.GLForm.erratum_section63_prose_formula_not_glProves`

## Source correspondence

- `GL2.tex`, Section 6.3 (Examples and countermodel construction):
  `gl_second_incompleteness_theorem` (`GL_second_incompleteness_theorem`),
  `gl_pa_undecidability_of_consistency` (`GL_PA_undecidability_of_consistency`),
  `gl_undecidability_of_godels_formula` (`GL_undecidability_of_Godels_formula`),
  `gl_reflection_and_iterated_consistency` (Reflection and iterated consistency),
  `the_gl_countermodel_spec` (`!the_gl_countermodel;;` and countermodel diagram),
  `reflectionPrincipleTree`, `reflectionPrinciple_countermodel`,
  `reflectionPrinciple_not_glProves`, `not_forall_reflectionPrinciple_glProves`.
-/

public section

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Formalized Meta-Mathematical Theorems in $\mathbb{GL}$ -/

private lemma boxRWith {Γ : List LabelledItem} {Δ : List LabelledForm} {x : ℕ} {A : GLForm}
    (hr : ⟨x, .box A⟩ ∈ Δ)
    (h : ∀ y : ℕ, G3KGLDeriv (.rel x y :: .lform ⟨y, .box A⟩ :: Γ) (⟨y, A⟩ :: Δ)) :
    G3KGLDeriv Γ Δ :=
  .boxR hr (labelFresh_freshLabel Γ Δ) (h _)

/-- Formalized Gödel's second incompleteness theorem in provability logic:
$\mathbb{GL} \vdash \neg \Box \bot \to \neg \Box \Diamond \top$. -/
theorem gl_second_incompleteness_theorem :
    GLProves (.imp (.not (.box .false)) (.not (.box (.diam .true)))) := by
  have h : G3KGLDeriv [] [⟨0, .imp (.not (.box .false)) (.not (.box (.diam .true)))⟩] := by
    refine .impR (x := 0) (A := .not (.box .false)) (B := .not (.box (.diam .true)))
      (by simp) ?_
    refine .notR (x := 0) (A := .box (.diam .true)) (by simp) ?_
    refine .notL (x := 0) (A := .box .false) (by simp) ?_
    refine boxRWith (x := 0) (A := .false) (by simp) fun y₁ ↦ ?_
    refine .boxL (x := 0) (y := y₁) (A := .diam .true) (by simp) (by simp) ?_
    rw [diam_def]
    refine .notL (x := y₁) (A := .box (.not .true)) (by simp) ?_
    refine boxRWith (x := y₁) (A := .not .true) (by simp) fun y₂ ↦ ?_
    refine .boxL (x := y₁) (y := y₂) (A := .false) (by simp) (by simp) ?_
    exact .falseL (x := y₂) (by simp)
  exact glProves_of_g3kglDeriv h

/-- Formalized undecidability of consistency in provability logic:
$\mathbb{GL} \vdash \neg \Box \Box \bot \to
\neg \Box \neg \Box \bot \land \neg \Box \neg \neg \Box \bot$. -/
theorem gl_pa_undecidability_of_consistency :
    GLProves (.imp (.not (.box (.box .false)))
      (.and (.not (.box (.not (.box .false)))) (.not (.box (.not (.not (.box .false))))))) := by
  refine glProves_of_g3kglDeriv ?_
  refine .impR (x := 0) (A := .not (.box (.box .false)))
    (B := .and (.not (.box (.not (.box .false)))) (.not (.box (.not (.not (.box .false))))))
    (by simp) ?_
  refine .notL (x := 0) (A := .box (.box .false)) (by simp) ?_
  refine .andR (x := 0) (A := .not (.box (.not (.box .false))))
    (B := .not (.box (.not (.not (.box .false))))) (by simp) ?_ ?_
  · refine .notR (x := 0) (A := .box (.not (.box .false))) (by simp) ?_
    refine boxRWith (x := 0) (A := .box .false) (by simp) fun y₁ ↦ ?_
    refine .boxL (x := 0) (y := y₁) (A := .not (.box .false)) (by simp) (by simp) ?_
    refine .notL (x := y₁) (A := .box .false) (by simp) ?_
    refine boxRWith (x := y₁) (A := .false) (by simp) fun y₂ ↦ ?_
    refine .boxL (x := y₁) (y := y₂) (A := .box .false) (by simp) (by simp) ?_
    refine .trans (x := 0) (y := y₁) (z := y₂) (by simp) (by simp) ?_
    refine .boxL (x := 0) (y := y₂) (A := .not (.box .false)) (by simp) (by simp) ?_
    refine .notL (x := y₂) (A := .box .false) (by simp) ?_
    exact G3KGLDeriv.init (x := y₂) (A := .box .false) (by simp) (by simp)
  · refine .notR (x := 0) (A := .box (.not (.not (.box .false)))) (by simp) ?_
    refine boxRWith (x := 0) (A := .box .false) (by simp) fun y₁ ↦ ?_
    refine .boxL (x := 0) (y := y₁) (A := .not (.not (.box .false))) (by simp) (by simp) ?_
    refine .notL (x := y₁) (A := .not (.box .false)) (by simp) ?_
    refine .notR (x := y₁) (A := .box .false) (by simp) ?_
    exact G3KGLDeriv.init (x := y₁) (A := .box .false) (by simp) (by simp)

/-- Formalized undecidability of Gödel's self-referential formula in provability logic: for every
modal formula `p`,
$\mathbb{GL} \vdash \Box(p \leftrightarrow \neg \Box p) \land \neg \Box \Box \bot \to
\neg \Box p \land \neg \Box \neg p$. -/
theorem gl_undecidability_of_godels_formula (p : GLForm) :
    GLProves (.imp (.and (.box (.iff p (.not (.box p)))) (.not (.box (.box .false))))
      (.and (.not (.box p)) (.not (.box (.not p))))) := by
  refine glProves_of_g3kglDeriv ?_
  refine .impR (x := 0) (A := .and (.box (.iff p (.not (.box p)))) (.not (.box (.box .false))))
    (B := .and (.not (.box p)) (.not (.box (.not p)))) (by simp) ?_
  refine .andL (x := 0) (A := .box (.iff p (.not (.box p)))) (B := .not (.box (.box .false)))
    (by simp) ?_
  refine .notL (x := 0) (A := .box (.box .false)) (by simp) ?_
  refine .andR (x := 0) (A := .not (.box p)) (B := .not (.box (.not p))) (by simp) ?_ ?_
  · refine .notR (x := 0) (A := .box p) (by simp) ?_
    refine boxRWith (x := 0) (A := .box .false) (by simp) fun y₁ ↦ ?_
    refine .boxL (x := 0) (y := y₁) (A := p) (by simp) (by simp) ?_
    refine .boxL (x := 0) (y := y₁) (A := .iff p (.not (.box p))) (by simp) (by simp) ?_
    refine .iffL (x := y₁) (A := p) (B := .not (.box p)) (by simp) ?_ ?_
    · refine .notL (x := y₁) (A := .box p) (by simp) ?_
      refine boxRWith (x := y₁) (A := p) (by simp) fun y₂ ↦ ?_
      refine .trans (x := 0) (y := y₁) (z := y₂) (by simp) (by simp) ?_
      refine .boxL (x := 0) (y := y₂) (A := p) (by simp) (by simp) ?_
      exact G3KGLDeriv.init (x := y₂) (A := p) (by simp) (by simp)
    · exact G3KGLDeriv.init (x := y₁) (A := p) (by simp) (by simp)
  · refine .notR (x := 0) (A := .box (.not p)) (by simp) ?_
    refine boxRWith (x := 0) (A := .box .false) (by simp) fun y₁ ↦ ?_
    refine .boxL (x := 0) (y := y₁) (A := .not p) (by simp) (by simp) ?_
    refine .notL (x := y₁) (A := p) (by simp) ?_
    refine .boxL (x := 0) (y := y₁) (A := .iff p (.not (.box p))) (by simp) (by simp) ?_
    refine .iffL (x := y₁) (A := p) (B := .not (.box p)) (by simp) ?_ ?_
    · exact G3KGLDeriv.init (x := y₁) (A := p) (by simp) (by simp)
    · refine .notR (x := y₁) (A := .box p) (by simp) ?_
      refine boxRWith (x := y₁) (A := .false) (by simp) fun y₂ ↦ ?_
      refine .boxL (x := y₁) (y := y₂) (A := p) (by simp) (by simp) ?_
      refine .trans (x := 0) (y := y₁) (z := y₂) (by simp) (by simp) ?_
      refine .boxL (x := 0) (y := y₂) (A := .not p) (by simp) (by simp) ?_
      refine .notL (x := y₂) (A := p) (by simp) ?_
      exact G3KGLDeriv.init (x := y₂) (A := p) (by simp) (by simp)

/-- Formalized reflection and iterated consistency in provability logic: for every modal formula
`p`, $\mathbb{GL} \vdash \Box((\Box p \to p) \to \Diamond\Diamond\top) \to \Diamond\Diamond\top
\to \Box p \to p$. -/
theorem gl_reflection_and_iterated_consistency (p : GLForm) :
    GLProves (.imp (.box (.imp (.imp (.box p) p) (.diam (.diam .true))))
      (.imp (.diam (.diam .true)) (.imp (.box p) p))) := by
  refine glProves_of_g3kglDeriv ?_
  refine .impR (x := 0) (A := .box (.imp (.imp (.box p) p) (.diam (.diam .true))))
    (B := .imp (.diam (.diam .true)) (.imp (.box p) p)) (by simp) ?_
  refine .impR (x := 0) (A := .diam (.diam .true)) (B := .imp (.box p) p) (by simp) ?_
  refine .impR (x := 0) (A := .box p) (B := p) (by simp) ?_
  rw [diam_def (p := .diam .true)]
  refine .notL (x := 0) (A := .box (.not (.diam .true))) (by simp) ?_
  refine boxRWith (x := 0) (A := .not (.diam .true)) (by simp) fun y₁ ↦ ?_
  refine .boxL (x := 0) (y := y₁) (A := p) (by simp) (by simp) ?_
  refine .boxL (x := 0) (y := y₁)
    (A := .imp (.imp (.box p) p) (.not (.box (.not (.diam .true))))) (by simp) (by simp) ?_
  refine .impL (x := y₁) (A := .imp (.box p) p)
    (B := .not (.box (.not (.diam .true)))) (by simp) ?_ ?_
  · refine .impR (x := y₁) (A := .box p) (B := p) (by simp) ?_
    exact G3KGLDeriv.init (x := y₁) (A := p) (by simp) (by simp)
  · refine .notL (x := y₁) (A := .box (.not (.diam .true))) (by simp) ?_
    exact G3KGLDeriv.init (x := y₁) (A := .box (.not (.diam .true))) (by simp) (by simp)

/-! ### Explicit Three-World Countermodel and Reflection Principle Refutation -/

/-- Explicit three-world `IsITF` finite tree countermodel refuting the reflection principle
$\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$ for `p = .atom "p"`:
root `w` accesses two terminal leaves `y` (where `p` fails) and `y'` (where `p` holds). -/
@[expose] def reflectionPrincipleTree : FiniteTree :=
  .node (fun _ ↦ Bool.false)
    [ .node (fun _ ↦ Bool.false) [],
      .node (fun s ↦ decide (s = "p")) [] ]

/-- Definitional unfolding lemma for `reflectionPrincipleTree`. -/
lemma reflectionPrincipleTree_def :
    reflectionPrincipleTree =
      .node (fun _ ↦ Bool.false)
        [ .node (fun _ ↦ Bool.false) [],
          .node (fun s ↦ decide (s = "p")) [] ] := by
  rfl

private lemma holdsAtRoot_box_nil (v : String → Bool) (q : GLForm) :
    (FiniteTree.node v []).HoldsAtRoot (.box q) := by
  rw [FiniteTree.holdsAtRoot_box_iff]
  intro c hc
  cases hc

private lemma holds_box_leaf_root (v : String → Bool) (q : GLForm) :
    Holds (Set.univ, @TreeWorld.Rel (.node v [])) (fun a u ↦ u.val a = Bool.true)
      (.box q) .root := by
  rw [← FiniteTree.rootWorld_node v [], ← FiniteTree.holdsAtRoot_def]
  exact holdsAtRoot_box_nil v q

/-- Verification of all eleven conjuncts of the extracted countermodel specification and its
accessibility graph on `reflectionPrincipleTree`, with root `w` and terminal children `y`
(falsifying `"p"`) and `y'` (satisfying `"p"`). -/
theorem the_gl_countermodel_spec :
    let w : TreeWorld reflectionPrincipleTree := TreeWorld.root
    let y : TreeWorld reflectionPrincipleTree := TreeWorld.child ⟨0, by decide⟩ .root
    let y' : TreeWorld reflectionPrincipleTree := TreeWorld.child ⟨1, by decide⟩ .root
    let S : Set (TreeWorld reflectionPrincipleTree) := Set.univ
    let R := @TreeWorld.Rel reflectionPrincipleTree
    let V : String → TreeWorld reflectionPrincipleTree → Prop := fun a u ↦ u.val a = Bool.true
    let p : GLForm := .atom "p"
    Holds (S, R) V p y' ∧ Holds (S, R) V (.box (.not p)) y' ∧ R w y' ∧
      Holds (S, R) V (.box p) y' ∧ y' ∈ S ∧ R w y ∧ Holds (S, R) V (.box p) y ∧ y ∈ S ∧
      Holds (S, R) V (.box (.or (.box p) (.box (.not p)))) w ∧ w ∈ S ∧
      ¬ Holds (S, R) V p y := by
  intro w y y' S R V p
  have hpy' : Holds (S, R) V p y' := by
    have h : (FiniteTree.node (fun s ↦ decide (s = "p")) []).HoldsAtRoot (.atom "p") := by simp
    rw [FiniteTree.holdsAtRoot_def, FiniteTree.rootWorld_node] at h
    dsimp only [S, R, V, p, y']
    exact (TreeWorld.holds_child_iff _ (.atom "p") _).mpr h
  have hboxnpy' : Holds (S, R) V (.box (.not p)) y' := by
    dsimp only [S, R, V, y']
    refine (TreeWorld.holds_child_iff _ (.box (.not p)) _).mpr (holds_box_leaf_root _ _)
  have hboxpy' : Holds (S, R) V (.box p) y' := by
    dsimp only [S, R, V, y']
    refine (TreeWorld.holds_child_iff _ (.box p) _).mpr (holds_box_leaf_root _ _)
  have hboxpy : Holds (S, R) V (.box p) y := by
    dsimp only [S, R, V, y]
    refine (TreeWorld.holds_child_iff _ (.box p) _).mpr (holds_box_leaf_root _ _)
  have hboxw : Holds (S, R) V (.box (.or (.box p) (.box (.not p)))) w := by
    have hroot : (FiniteTree.node (fun _ ↦ Bool.false)
        [ .node (fun _ ↦ Bool.false) [], .node (fun s ↦ decide (s = "p")) [] ]).HoldsAtRoot
        (.box (.or (.box p) (.box (.not p)))) := by
      rw [FiniteTree.holdsAtRoot_box_iff]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨(FiniteTree.holdsAtRoot_or ..).mpr (Or.inl (holdsAtRoot_box_nil _ _)),
          holdsAtRoot_box_nil _ _⟩
      · exact ⟨(FiniteTree.holdsAtRoot_or ..).mpr (Or.inr (holdsAtRoot_box_nil _ _)),
          holdsAtRoot_box_nil _ _⟩
    rw [FiniteTree.holdsAtRoot_def, FiniteTree.rootWorld_node] at hroot
    dsimp only [S, R, V, w]
    exact hroot
  have hnpy : ¬ Holds (S, R) V p y := by
    dsimp only [S, R, V, p, y]
    intro h
    have h0 : (FiniteTree.node (fun _ ↦ Bool.false) []).HoldsAtRoot (.atom "p") := by
      rw [FiniteTree.holdsAtRoot_def, FiniteTree.rootWorld_node]
      exact (TreeWorld.holds_child_iff _ (.atom "p") _).mp h
    simp at h0
  have hrwy' : R w y' := by
    dsimp only [R, w, y']
    exact TreeWorld.Rel.fromRoot _ _
  have hrwy : R w y := by
    dsimp only [R, w, y]
    exact TreeWorld.Rel.fromRoot _ _
  exact ⟨hpy', hboxnpy', hrwy', hboxpy', trivial, hrwy, hboxpy, trivial, hboxw, trivial, hnpy⟩

/-- The three-world tree `reflectionPrincipleTree` falsifies the reflection principle
$\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$ for `p = .atom "p"`. -/
theorem reflectionPrinciple_countermodel :
    ¬ reflectionPrincipleTree.HoldsAtRoot
      (.imp (.box (.or (.box (.atom "p")) (.box (.not (.atom "p")))))
        (.or (.box (.atom "p")) (.box (.not (.atom "p"))))) := by
  intro h
  rw [FiniteTree.holdsAtRoot_imp, FiniteTree.holdsAtRoot_or] at h
  have hprem : reflectionPrincipleTree.HoldsAtRoot
      (.box (.or (.box (.atom "p")) (.box (.not (.atom "p"))))) := by
    rw [reflectionPrincipleTree_def, FiniteTree.holdsAtRoot_box_iff]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨(FiniteTree.holdsAtRoot_or ..).mpr (Or.inl (holdsAtRoot_box_nil _ _)),
        holdsAtRoot_box_nil _ _⟩
    · exact ⟨(FiniteTree.holdsAtRoot_or ..).mpr (Or.inr (holdsAtRoot_box_nil _ _)),
        holdsAtRoot_box_nil _ _⟩
  rcases h hprem with hboxp | hboxnp
  · rw [reflectionPrincipleTree_def, FiniteTree.holdsAtRoot_box_iff] at hboxp
    have hpy := (hboxp (.node (fun _ ↦ Bool.false) []) (by simp)).1
    simp at hpy
  · rw [reflectionPrincipleTree_def, FiniteTree.holdsAtRoot_box_iff] at hboxnp
    have hnpy' := (hboxnp (.node (fun s ↦ decide (s = "p")) []) (by simp)).1
    simp at hnpy'

/-- For `p = .atom "p"`, the reflection principle
$\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$ is unprovable in $\mathbb{GL}$. -/
theorem reflectionPrinciple_not_glProves :
    ¬ GLProves (.imp (.box (.or (.box (.atom "p")) (.box (.not (.atom "p")))))
      (.or (.box (.atom "p")) (.box (.not (.atom "p"))))) :=
  (G3KGLCountermodel.mk reflectionPrincipleTree reflectionPrinciple_countermodel).not_glProves

/-- The universally quantified reflection principle
$\forall p,\ \mathbb{GL} \vdash \Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$
is false. -/
theorem not_forall_reflectionPrinciple_glProves :
    ¬ ∀ p : GLForm,
      GLProves (.imp (.box (.or (.box p) (.box (.not p)))) (.or (.box p) (.box (.not p)))) :=
  fun h ↦ reflectionPrinciple_not_glProves (h (.atom "p"))

/-! ### Companion Reflection Variant and Two-World Countermodel -/

/-- The three-world tree `reflectionPrincipleTree` satisfies the negated-disjunct reflection
variant $\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \neg \Box \neg p)$ because its root
falsifies $\Box \neg p$. -/
theorem erratum_section63_threeWorld_holds_prose_formula :
    reflectionPrincipleTree.HoldsAtRoot
      (.imp (.box (.or (.box (.atom "p")) (.box (.not (.atom "p")))))
        (.or (.box (.atom "p")) (.not (.box (.not (.atom "p")))))) := by
  rw [FiniteTree.holdsAtRoot_imp, FiniteTree.holdsAtRoot_or, FiniteTree.holdsAtRoot_not]
  intro _
  right
  intro hboxnp
  rw [reflectionPrincipleTree_def, FiniteTree.holdsAtRoot_box_iff] at hboxnp
  have hnpy' := (hboxnp (.node (fun s ↦ decide (s = "p")) []) (by simp)).1
  simp at hnpy'

/-- Minimal two-world `IsITF` finite tree countermodel (`w ↦ y` with `y ⊭ "p"`) falsifying the
negated-disjunct reflection variant
$\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \neg \Box \neg p)$. -/
def erratumTwoWorldTree : FiniteTree :=
  .node (fun _ ↦ Bool.false) [ .node (fun _ ↦ Bool.false) [] ]

/-- Definitional unfolding lemma for `erratumTwoWorldTree`. -/
lemma erratumTwoWorldTree_def :
    erratumTwoWorldTree =
      .node (fun _ ↦ Bool.false) [ .node (fun _ ↦ Bool.false) [] ] := by
  rfl

/-- Countermodel refutation of the negated-disjunct reflection variant
$\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \neg \Box \neg p)$ via `erratumTwoWorldTree`. -/
theorem erratum_section63_prose_formula_not_glProves :
    ¬ GLProves (.imp (.box (.or (.box (.atom "p")) (.box (.not (.atom "p")))))
      (.or (.box (.atom "p")) (.not (.box (.not (.atom "p")))))) := by
  refine (G3KGLCountermodel.mk erratumTwoWorldTree ?_).not_glProves
  intro h
  rw [FiniteTree.holdsAtRoot_imp, FiniteTree.holdsAtRoot_or, FiniteTree.holdsAtRoot_not] at h
  have hprem : erratumTwoWorldTree.HoldsAtRoot
      (.box (.or (.box (.atom "p")) (.box (.not (.atom "p"))))) := by
    rw [erratumTwoWorldTree_def, FiniteTree.holdsAtRoot_box_iff]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨(FiniteTree.holdsAtRoot_or ..).mpr (Or.inl (holdsAtRoot_box_nil _ _)),
      holdsAtRoot_box_nil _ _⟩
  rcases h hprem with hboxp | hnboxnp
  · rw [erratumTwoWorldTree_def, FiniteTree.holdsAtRoot_box_iff] at hboxp
    have hpy := (hboxp (.node (fun _ ↦ Bool.false) []) List.mem_cons_self).1
    simp at hpy
  · apply hnboxnp
    rw [erratumTwoWorldTree_def, FiniteTree.holdsAtRoot_box_iff]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨?_, holdsAtRoot_box_nil _ _⟩
    simp

end Papers.arxiv_2205_03659.GLForm
