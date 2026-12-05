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

public import Papers.arxiv_2205_03659.Axiomatics

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Lattice

/-!
# Modal Completeness of $\mathbb{GL}$ via Maximal Consistent Lists

Henkin-style finite-model completeness proof for Gödel–Löb provability logic $\mathbb{GL}$ from
Maggesi and Perini Brogi (*Mechanising Gödel-Löb provability logic in HOL Light*,
`arXiv:2205.03659v2`) under standard Lean axioms:
- Syntactic consistency of formula lists (`GLForm.Consistent`) with basic properties
  (`consistent_lemma`, `consistent_nc`, `false_imp_not_consistent`, `consistent_em`,
  `consistent_em_append`).
- Maximal consistent lists relative to a target formula `p` (`GLForm.MaximalConsistent`), closure
  under $\mathbb{GL}$-implication (`maximalConsistent_lemma`), and Boolean bivalence
  (`maximalConsistent_mem_not`, `maximalConsistent_mem_cases`).
- Standard frames (`GLForm.StandardFrame`) and standard models (`GLForm.StandardModel`) for
  $\mathbb{GL}$.
- Finite Lindenbaum extension (`GLForm.extend_maximalConsistent`) and non-emptiness of the
  standard world set for any unprovable formula (`GLForm.nonempty_maximalConsistent`).
- Standard accessibility relation (`GLForm.StandardRel`), proof that the standard frame lies in
  `IsITF` (`GLForm.itf_maximalConsistent`), the accessibility lemma
  (`GLForm.accessibility_lemma`), and a non-degenerate multi-world Henkin model witness
  (`GLForm.exists_nontrivial_standardModel`).
- Truth lemma (`GLForm.gl_truth_lemma`) and modal completeness over `List GLForm`
  (`GLForm.completeness_theorem`).

## Main declarations

- `GLForm.Consistent`, `GLForm.consistent_lemma`, `GLForm.consistent_nc`,
  `GLForm.false_imp_not_consistent`, `GLForm.consistent_em`, `GLForm.consistent_em_append`.
- `GLForm.MaximalConsistent`, `GLForm.maximalConsistent_lemma`,
  `GLForm.maximalConsistent_mem_not`, `GLForm.maximalConsistent_mem_cases`.
- `GLForm.StandardFrame`, `GLForm.StandardModel`.
- `GLForm.extend_maximalConsistent`, `GLForm.nonempty_maximalConsistent`.
- `GLForm.StandardRel`, `GLForm.itf_maximalConsistent`, `GLForm.accessibility_lemma`,
  `GLForm.exists_nontrivial_standardModel`.
- `GLForm.gl_truth_lemma`, `GLForm.completeness_theorem`.

## Source correspondence

- `GL2.tex`, Section 4.1 (Maximal consistent lists):
  `GLForm.Consistent` (`CONSISTENT`), `GLForm.consistent_lemma` (`CONSISTENT_LEMMA`),
  `GLForm.consistent_nc` (`CONSISTENT_NC`), `GLForm.false_imp_not_consistent`
  (`FALSE_IMP_NOT_CONSISTENT`), `GLForm.consistent_em` / `GLForm.consistent_em_append`
  (`CONSISTENT_EM`), `GLForm.MaximalConsistent` (`MAXIMAL_CONSISTENT`),
  `GLForm.maximalConsistent_lemma` (`MAXIMAL_CONSISTENT_LEMMA`),
  `GLForm.maximalConsistent_mem_not` (`MAXIMAL_CONSISTENT_MEM_NOT`),
  `GLForm.maximalConsistent_mem_cases` (`MAXIMAL_CONSISTENT_MEM_CASES`),
  `GLForm.StandardFrame` (`GL_STANDARD_FRAME`), `GLForm.StandardModel` (`GL_STANDARD_MODEL`).
- `GL2.tex`, Section 4.2 (Maximal extensions):
  `GLForm.extend_maximalConsistent` (`EXTEND_MAXIMAL_CONSISTENT`, where HOL Light's `X SUBLIST M`
  is list-membership inclusion `∀ q ∈ X, q ∈ M`, necessary since `X` is not assumed duplicate-free
  while `M` has `Nodup`), `GLForm.nonempty_maximalConsistent` (`NONEMPTY_MAXIMAL_CONSISTENT`),
  `GLForm.StandardRel` (`GL_STANDARD_REL`), `GLForm.itf_maximalConsistent`
  (`ITF_MAXIMAL_CONSISTENT`), `GLForm.accessibility_lemma` (`ACCESSIBILITY_LEMMA`, generalized by
  omitting the mathematically unneeded ambient hypotheses `~ |-- p` and `M`).
- `GL2.tex`, Section 4.3 (Truth lemma and completeness):
  `GLForm.gl_truth_lemma` (`GL_truth_lemma`, generalized by omitting the unneeded ambient
  hypothesis `~ |-- p`), `GLForm.completeness_theorem` (`COMPLETENESS_THEOREM`).
-/

public section

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Consistent Lists of Formulas -/

/-- A list of formulas `l : List GLForm` is $\mathbb{GL}$-consistent iff
$\mathbb{GL} \nvdash \neg \bigwedge l$. -/
def Consistent (l : List GLForm) : Prop :=
  ¬ GLProves (.not (conjList l))

lemma consistent_def (l : List GLForm) : Consistent l = ¬ GLProves (.not (conjList l)) := by rfl

@[simp, grind =]
theorem consistent_iff {l : List GLForm} : Consistent l ↔ ¬ GLProves (.not (conjList l)) := by rfl

/-- Consistency is downward closed under list-membership inclusion: if every element of `A` lies
in `B` and `B` is consistent, then `A` is consistent. -/
theorem Consistent.of_subset {A B : List GLForm} (hB : Consistent B)
    (hsub : ∀ q ∈ A, q ∈ B) : Consistent A := by
  rw [consistent_iff] at hB ⊢
  intro hA
  exact hB (.mp (gl_contrapos (gl_conjList_imp_conjList_of_subset hsub)) hA)

/-- Every consistent list `l` satisfies $\mathbb{GL} \nvdash \bigwedge l \to \bot$. -/
theorem consistent_lemma {l : List GLForm} (h : Consistent l) :
    ¬ GLProves (.imp (conjList l) .false) :=
  fun hbot ↦ consistent_iff.mp h (.mp (gl_not_intro (conjList l)) hbot)

/-- Non-contradiction for consistent lists: no consistent list contains both `p` and `¬ p`. -/
theorem consistent_nc {l : List GLForm} {p : GLForm} (h : Consistent l)
    (hp : p ∈ l) (hnp : .not p ∈ l) : False := by
  have h1 : GLProves (.imp (conjList l) p) := gl_conjList_imp_mem hp
  have h2 : GLProves (.imp (conjList l) (.imp p .false)) :=
    gl_imp_trans (gl_conjList_imp_mem hnp) (gl_not_elim p)
  exact consistent_lemma h (.mp (.mp (.ax (.distribImp (conjList l) p .false)) h2) h1)

/-- No consistent list contains $\bot$. -/
theorem false_imp_not_consistent {l : List GLForm} (h : .false ∈ l) : ¬ Consistent l :=
  fun hc ↦ consistent_lemma hc (gl_conjList_imp_mem h)

/-- Excluded middle for consistent list extensions: if `X` is consistent, then either `p :: X` or
`¬ p :: X` is consistent. -/
theorem consistent_em {X : List GLForm} (hX : Consistent X) (p : GLForm) :
    Consistent (p :: X) ∨ Consistent (.not p :: X) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [consistent_iff, not_not] at h1 h2
  have ha : GLProves (.not (.and (conjList X) p)) := by
    have heq := gl_iff_trans (gl_conjList_cons p X) (gl_and_comm p (conjList X))
    exact .mp (gl_contrapos (gl_iff_mpr heq)) h1
  have hb : GLProves (.not (.and (conjList X) (.not p))) := by
    have heq := gl_iff_trans (gl_conjList_cons (.not p) X) (gl_and_comm (.not p) (conjList X))
    exact .mp (gl_contrapos (gl_iff_mpr heq)) h2
  exact consistent_iff.mp hX (gl_not_of_not_and_em ha hb)

/-- Append form of `consistent_em`: if `X` is consistent, then `X ++ [p]` or `X ++ [¬ p]` is
consistent. -/
theorem consistent_em_append {X : List GLForm} (hX : Consistent X) (p : GLForm) :
    Consistent (X ++ [p]) ∨ Consistent (X ++ [.not p]) := by
  rcases consistent_em hX p with h1 | h2
  · exact Or.inl (h1.of_subset fun q hq ↦ by simpa [or_comm] using hq)
  · exact Or.inr (h2.of_subset fun q hq ↦ by simpa [or_comm] using hq)

/-- If $\mathbb{GL} \nvdash p$, then the singleton list `[¬ p]` is consistent. -/
theorem consistent_singleton_not {p : GLForm} (hp : ¬ GLProves p) : Consistent [.not p] := by
  rw [consistent_iff]
  intro h
  have h1 : GLProves (.not (.not p)) := by simpa only [conjList_singleton] using h
  exact hp (.mp (gl_dne p) h1)

/-! ### Maximal Consistent Lists -/

/-- A list `X : List GLForm` is maximal consistent with respect to a formula `p` if `X` is
consistent, duplicate-free (`X.Nodup`), and contains `q` or `¬ q` for every subformula `q` of `p`.
-/
def MaximalConsistent (p : GLForm) (X : List GLForm) : Prop :=
  Consistent X ∧ X.Nodup ∧ ∀ q, IsSubformula q p → q ∈ X ∨ .not q ∈ X

lemma maximalConsistent_def (p : GLForm) (X : List GLForm) :
    MaximalConsistent p X =
      (Consistent X ∧ X.Nodup ∧ ∀ q, IsSubformula q p → q ∈ X ∨ .not q ∈ X) := by rfl

@[simp, grind =]
theorem maximalConsistent_iff {p : GLForm} {X : List GLForm} :
    MaximalConsistent p X ↔
      Consistent X ∧ X.Nodup ∧ ∀ q, IsSubformula q p → q ∈ X ∨ .not q ∈ X := by rfl

/-- Deductive closure of maximal consistent lists: if `X` is maximal consistent with respect to
`p`, every formula in `A` belongs to `X`, `b` is a subformula of `p`, and
$\mathbb{GL} \vdash \bigwedge A \to b$, then `b ∈ X`. -/
theorem maximalConsistent_lemma {p : GLForm} {X A : List GLForm} {b : GLForm}
    (hX : MaximalConsistent p X) (hAX : ∀ q ∈ A, q ∈ X) (hb : IsSubformula b p)
    (himp : GLProves (.imp (conjList A) b)) : b ∈ X := by
  rcases hX.2.2 b hb with hmem | hnmem
  · exact hmem
  · exfalso
    have hXb : GLProves (.imp (conjList X) b) :=
      gl_imp_trans (gl_conjList_imp_conjList_of_subset hAX) himp
    have hXnb : GLProves (.imp (conjList X) (.imp b .false)) :=
      gl_imp_trans (gl_conjList_imp_mem hnmem) (gl_not_elim b)
    exact consistent_lemma hX.1
      (.mp (.mp (.ax (.distribImp (conjList X) b .false)) hXnb) hXb)

/-- Bivalent negation characterization in maximal consistent lists: for any subformula `q` of `p`,
`¬ q ∈ X ↔ q ∉ X`. -/
theorem maximalConsistent_mem_not {p : GLForm} {X : List GLForm} {q : GLForm}
    (hX : MaximalConsistent p X) (hq : IsSubformula q p) :
    .not q ∈ X ↔ q ∉ X :=
  ⟨fun hnq hqX ↦ consistent_nc hX.1 hqX hnq,
    fun hqX ↦ (hX.2.2 q hq).resolve_left hqX⟩

/-- Case dichotomy for membership in a maximal consistent list: for any subformula `q` of `p`,
either `q ∈ X` and `¬ q ∉ X`, or `¬ q ∈ X` and `q ∉ X`. -/
theorem maximalConsistent_mem_cases {p : GLForm} {X : List GLForm} {q : GLForm}
    (hX : MaximalConsistent p X) (hq : IsSubformula q p) :
    (q ∈ X ∧ .not q ∉ X) ∨ (.not q ∈ X ∧ q ∉ X) := by
  rcases hX.2.2 q hq with hmem | hnmem
  · exact Or.inl ⟨hmem, fun hnq ↦ consistent_nc hX.1 hmem hnq⟩
  · exact Or.inr ⟨hnmem, fun hq' ↦ consistent_nc hX.1 hq' hnmem⟩

/-- Maximal consistent lists contain every subformula of `p` that is derivable in $\mathbb{GL}$. -/
theorem maximalConsistent_mem_of_proves {p : GLForm} {X : List GLForm} {b : GLForm}
    (hX : MaximalConsistent p X) (hb : IsSubformula b p) (hprov : GLProves b) : b ∈ X :=
  maximalConsistent_lemma hX (A := []) (fun _ h ↦ False.elim (List.not_mem_nil h)) hb
    (by rw [conjList_nil]; exact gl_add_assum .true hprov)

private lemma mc_mem_of_imp {p : GLForm} {X : List GLForm} {a b : GLForm}
    (hX : MaximalConsistent p X) (ha : a ∈ X) (hb : IsSubformula b p)
    (hprov : GLProves (.imp a b)) : b ∈ X :=
  maximalConsistent_lemma hX (A := [a]) (by simpa using ha) hb
    (by rw [conjList_singleton]; exact hprov)

private lemma mc_mem_of_and_imp {p : GLForm} {X : List GLForm} {a₁ a₂ b : GLForm}
    (hX : MaximalConsistent p X) (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X) (hb : IsSubformula b p)
    (hprov : GLProves (.imp (.and a₁ a₂) b)) : b ∈ X := by
  have hsubA : ∀ u ∈ [a₁, a₂], u ∈ X := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ha₁
    · rcases List.mem_singleton.mp hu' with rfl; exact ha₂
  exact maximalConsistent_lemma hX hsubA hb (by
    rw [conjList_cons_of_ne_nil a₁ (List.cons_ne_nil a₂ []), conjList_singleton]
    exact hprov)

/-! ### Standard Frames and Standard Models -/

/-- The canonical set of maximal consistent subsentence lists for `p`. -/
def standardWorlds (p : GLForm) : Set (List GLForm) :=
  {w : List GLForm | MaximalConsistent p w ∧ ∀ q ∈ w, IsSubsentence q p}

lemma standardWorlds_def (p : GLForm) :
    standardWorlds p =
      {w : List GLForm | MaximalConsistent p w ∧ ∀ q ∈ w, IsSubsentence q p} := by rfl

@[simp, grind =]
theorem mem_standardWorlds_iff {p : GLForm} {w : List GLForm} :
    w ∈ standardWorlds p ↔ MaximalConsistent p w ∧ ∀ q ∈ w, IsSubsentence q p := by rfl

/-- Standard frame predicate: a frame `(W, R)` on `List GLForm` is a standard frame for `p` if
`W = standardWorlds p`, `(W, R)` belongs to `IsITF`, and for every subformula $\Box q$ of `p` and
world `w ∈ W`, $\Box q \in w \iff \forall x, R\,w\,x \to q \in x$. -/
def StandardFrame (p : GLForm) (f : Set (List GLForm) × (List GLForm → List GLForm → Prop)) :
    Prop :=
  f.1 = standardWorlds p ∧
    IsITF f ∧
    ∀ q w, IsSubformula (.box q) p → w ∈ f.1 → (.box q ∈ w ↔ ∀ x, f.2 w x → q ∈ x)

lemma standardFrame_def (p : GLForm)
    (f : Set (List GLForm) × (List GLForm → List GLForm → Prop)) :
    StandardFrame p f =
      (f.1 = standardWorlds p ∧
        IsITF f ∧
        ∀ q w, IsSubformula (.box q) p → w ∈ f.1 → (.box q ∈ w ↔ ∀ x, f.2 w x → q ∈ x)) := by rfl

@[simp, grind =]
theorem standardFrame_iff {p : GLForm}
    {f : Set (List GLForm) × (List GLForm → List GLForm → Prop)} :
    StandardFrame p f ↔
      f.1 = standardWorlds p ∧
        IsITF f ∧
        ∀ q w, IsSubformula (.box q) p → w ∈ f.1 → (.box q ∈ w ↔ ∀ x, f.2 w x → q ∈ x) := by rfl

/-- Standard model predicate: `(W, R, V)` is a standard model for `p` if `(W, R)` is a standard
frame for `p` and for every atom `a` and world `w ∈ W`,
`V a w ↔ Atom a ∈ w ∧ IsSubformula (Atom a) p`. -/
def StandardModel (p : GLForm)
    (f : Set (List GLForm) × (List GLForm → List GLForm → Prop))
    (V : String → List GLForm → Prop) : Prop :=
  StandardFrame p f ∧
    ∀ a w, w ∈ f.1 → (V a w ↔ .atom a ∈ w ∧ IsSubformula (.atom a) p)

lemma standardModel_def (p : GLForm)
    (f : Set (List GLForm) × (List GLForm → List GLForm → Prop))
    (V : String → List GLForm → Prop) :
    StandardModel p f V =
      (StandardFrame p f ∧
        ∀ a w, w ∈ f.1 → (V a w ↔ .atom a ∈ w ∧ IsSubformula (.atom a) p)) := by rfl

@[simp, grind =]
theorem standardModel_iff {p : GLForm}
    {f : Set (List GLForm) × (List GLForm → List GLForm → Prop)}
    {V : String → List GLForm → Prop} :
    StandardModel p f V ↔
      StandardFrame p f ∧
        ∀ a w, w ∈ f.1 → (V a w ↔ .atom a ∈ w ∧ IsSubformula (.atom a) p) := by rfl

/-! ### Finite Lindenbaum Extension Lemma -/

private lemma extend_aux (p : GLForm) :
    ∀ (sub : List GLForm) (X : List GLForm),
      Consistent X → X.Nodup → (∀ q ∈ X, IsSubsentence q p) →
      (∀ q ∈ sub, IsSubformula q p) →
      ∃ M : List GLForm,
        Consistent M ∧ M.Nodup ∧ (∀ q ∈ M, IsSubsentence q p) ∧
          (∀ q ∈ X, q ∈ M) ∧ (∀ q ∈ sub, q ∈ M ∨ .not q ∈ M)
  | [], X, hcons, hnd, hsub, _ =>
    ⟨X, hcons, hnd, hsub, fun _ h ↦ h, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | q :: tl, X, hcons, hnd, hsub, htl => by
    have hqsub : IsSubformula q p := htl q List.mem_cons_self
    have htlsub : ∀ r ∈ tl, IsSubformula r p := fun r hr ↦ htl r (List.mem_cons_of_mem q hr)
    by_cases hmem : q ∈ X ∨ .not q ∈ X
    · obtain ⟨M, hMcons, hMnd, hMsub, hXM, hMtl⟩ := extend_aux p tl X hcons hnd hsub htlsub
      refine ⟨M, hMcons, hMnd, hMsub, hXM, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with heq | hrtl
      · rw [heq]; exact hmem.imp (hXM q) (hXM (.not q))
      · exact hMtl r hrtl
    · push Not at hmem
      obtain ⟨hqX, hnqX⟩ := hmem
      rcases consistent_em hcons q with h1 | h2
      · have hnd1 : (q :: X).Nodup := List.nodup_cons.mpr ⟨hqX, hnd⟩
        have hsub1 : ∀ r ∈ q :: X, IsSubsentence r p := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrX
          · exact IsSubsentence.of_isSubformula hqsub
          · exact hsub r hrX
        obtain ⟨M, hMcons, hMnd, hMsub, hXM, hMtl⟩ :=
          extend_aux p tl (q :: X) h1 hnd1 hsub1 htlsub
        refine ⟨M, hMcons, hMnd, hMsub,
          fun r hr ↦ hXM r (List.mem_cons_of_mem q hr), fun r hr ↦ ?_⟩
        rcases List.mem_cons.mp hr with heq | hrtl
        · rw [heq]; exact Or.inl (hXM q List.mem_cons_self)
        · exact hMtl r hrtl
      · have hnd2 : (.not q :: X).Nodup := List.nodup_cons.mpr ⟨hnqX, hnd⟩
        have hsub2 : ∀ r ∈ .not q :: X, IsSubsentence r p := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrX
          · exact IsSubsentence.not_of_isSubformula hqsub
          · exact hsub r hrX
        obtain ⟨M, hMcons, hMnd, hMsub, hXM, hMtl⟩ :=
          extend_aux p tl (.not q :: X) h2 hnd2 hsub2 htlsub
        refine ⟨M, hMcons, hMnd, hMsub,
          fun r hr ↦ hXM r (List.mem_cons_of_mem (.not q) hr), fun r hr ↦ ?_⟩
        rcases List.mem_cons.mp hr with heq | hrtl
        · rw [heq]; exact Or.inr (hXM (.not q) List.mem_cons_self)
        · exact hMtl r hrtl

/-- Finite Lindenbaum extension lemma: every consistent list `X` of subsentences of `p` extends
(with respect to list-membership inclusion `∀ q ∈ X, q ∈ M`) to a maximal consistent list `M` of
subsentences of `p`. -/
theorem extend_maximalConsistent {p : GLForm} {X : List GLForm} (hcons : Consistent X)
    (hsub : ∀ q ∈ X, IsSubsentence q p) :
    ∃ M : List GLForm,
      MaximalConsistent p M ∧ (∀ q ∈ M, IsSubsentence q p) ∧ ∀ q ∈ X, q ∈ M := by
  classical
  let X' : List GLForm := X.dedup
  have hcons' : Consistent X' :=
    hcons.of_subset fun q hq ↦ List.mem_dedup.mp hq
  have hnd' : X'.Nodup := List.nodup_dedup X
  have hsub' : ∀ q ∈ X', IsSubsentence q p := fun q hq ↦ hsub q (List.mem_dedup.mp hq)
  have hsf : ∀ q ∈ p.subformulaList, IsSubformula q p := fun _ hq ↦ mem_subformulaList_iff.mp hq
  obtain ⟨M, hMcons, hMnd, hMsub, hX'M, hMdec⟩ :=
    extend_aux p p.subformulaList X' hcons' hnd' hsub' hsf
  refine ⟨M, ⟨hMcons, hMnd, fun q hq ↦ hMdec q (mem_subformulaList_iff.mpr hq)⟩, hMsub,
    fun q hq ↦ hX'M q (List.mem_dedup.mpr hq)⟩

/-- Non-emptiness of maximal consistent worlds: if $\mathbb{GL} \nvdash p$, then there exists a
maximal consistent list `M` of subsentences of `p` containing `¬ p`. -/
theorem nonempty_maximalConsistent {p : GLForm} (hp : ¬ GLProves p) :
    ∃ M : List GLForm,
      MaximalConsistent p M ∧ .not p ∈ M ∧ ∀ q ∈ M, IsSubsentence q p := by
  have hcons : Consistent [.not p] := consistent_singleton_not hp
  have hsub : ∀ q ∈ [.not p], IsSubsentence q p := by
    intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]
    exact IsSubsentence.not_of_isSubformula (isSubformula_refl p)
  obtain ⟨M, hMmc, hMsub, hMext⟩ := extend_maximalConsistent hcons hsub
  exact ⟨M, hMmc, hMext (.not p) List.mem_cons_self, hMsub⟩

/-! ### Standard Accessibility Relation and `ITF` Verification -/

/-- Standard accessibility relation on maximal consistent lists of subsentences of `p`: `w`
accesses `x` iff both lie in `standardWorlds p`, every boxed formula $\Box B \in w$ yields both
$\Box B \in x$ and $B \in x$, and some boxed formula $\Box E \in x$ satisfies
$\neg \Box E \in w$. -/
def StandardRel (p : GLForm) (w x : List GLForm) : Prop :=
  MaximalConsistent p w ∧
    (∀ q ∈ w, IsSubsentence q p) ∧
    MaximalConsistent p x ∧
    (∀ q ∈ x, IsSubsentence q p) ∧
    (∀ B, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
    (∃ E, .box E ∈ x ∧ .not (.box E) ∈ w)

lemma standardRel_def (p : GLForm) (w x : List GLForm) :
    StandardRel p w x =
      (MaximalConsistent p w ∧
        (∀ q ∈ w, IsSubsentence q p) ∧
        MaximalConsistent p x ∧
        (∀ q ∈ x, IsSubsentence q p) ∧
        (∀ B, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
        (∃ E, .box E ∈ x ∧ .not (.box E) ∈ w)) := by rfl

@[simp, grind =]
theorem standardRel_iff {p : GLForm} {w x : List GLForm} :
    StandardRel p w x ↔
      MaximalConsistent p w ∧
        (∀ q ∈ w, IsSubsentence q p) ∧
        MaximalConsistent p x ∧
        (∀ q ∈ x, IsSubsentence q p) ∧
        (∀ B, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
        (∃ E, .box E ∈ x ∧ .not (.box E) ∈ w) := by rfl

private lemma finite_nodup_lists_in (l : List GLForm) :
    {w : List GLForm | w.Nodup ∧ ∀ q ∈ w, q ∈ l}.Finite := by
  classical
  have hlen : ∀ w : List GLForm, w.Nodup → (∀ q ∈ w, q ∈ l) → w.length ≤ l.length := by
    intro w hnd hsub
    have hcard : w.toFinset.card ≤ l.toFinset.card :=
      Finset.card_le_card fun q hq ↦ List.mem_toFinset.mpr (hsub q (List.mem_toFinset.mp hq))
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact hcard.trans (List.toFinset_card_le l)
  let S : Set (List GLForm) := ⋃ n : Fin (l.length + 1),
    {w : List GLForm | w.length = n.1 ∧ ∀ q ∈ w, q ∈ l}
  have hsubS : {w : List GLForm | w.Nodup ∧ ∀ q ∈ w, q ∈ l} ⊆ S := by
    intro w ⟨hnd, hmem⟩
    exact Set.mem_iUnion.mpr ⟨⟨w.length, Nat.lt_succ_of_le (hlen w hnd hmem)⟩, rfl, hmem⟩
  refine Set.Finite.subset ?_ hsubS
  refine Set.finite_iUnion fun n ↦ ?_
  have hfin_len : ∀ k : ℕ, {w : List GLForm | w.length = k ∧ ∀ q ∈ w, q ∈ l}.Finite := by
    intro k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton ([] : List GLForm)) ?_
      intro w ⟨hlen0, _⟩
      exact List.eq_nil_of_length_eq_zero hlen0
    | succ k ih =>
      let prev := {w : List GLForm | w.length = k ∧ ∀ q ∈ w, q ∈ l}
      have hprod : ({q : GLForm | q ∈ l} ×ˢ prev).Finite := l.finite_toSet.prod ih
      refine Set.Finite.subset
        (hprod.image (fun pair : GLForm × List GLForm ↦ pair.1 :: pair.2)) ?_
      intro w ⟨hlenS, hmem⟩
      cases w with
      | nil => cases hlenS
      | cons hd tl =>
        refine ⟨(hd, tl), ⟨hmem hd List.mem_cons_self, Nat.succ.inj hlenS,
          fun r hr ↦ hmem r (List.mem_cons_of_mem hd hr)⟩, rfl⟩
  exact hfin_len n.1

/-- The set `standardWorlds p` of maximal consistent subsentence lists is finite. -/
theorem finite_standardWorlds (p : GLForm) : (standardWorlds p).Finite := by
  refine Set.Finite.subset (finite_nodup_lists_in p.subsentenceList) ?_
  intro w ⟨hWmc, hWsub⟩
  exact ⟨hWmc.2.1, fun q hq ↦ mem_subsentenceList_iff.mpr (hWsub q hq)⟩

/-- If $\mathbb{GL} \nvdash p$, then `(standardWorlds p, StandardRel p)` is a non-empty irreflexive
transitive finite Kripke frame (`IsITF`). -/
theorem itf_maximalConsistent {p : GLForm} (hp : ¬ GLProves p) :
    IsITF (standardWorlds p, StandardRel p) := by
  rw [isITF_iff]
  obtain ⟨M, hMmc, _, hMsub⟩ := nonempty_maximalConsistent hp
  refine ⟨⟨M, hMmc, hMsub⟩, ?_, finite_standardWorlds p, ?_, ?_⟩
  · intro x y hxy
    exact ⟨⟨hxy.1, hxy.2.1⟩, ⟨hxy.2.2.1, hxy.2.2.2.1⟩⟩
  · intro x _ hxx
    obtain ⟨E, hboxE, hnboxE⟩ := hxx.2.2.2.2.2
    exact consistent_nc hxx.1.1 hboxE hnboxE
  · intro x y z _ _ _ hxy hyz
    refine ⟨hxy.1, hxy.2.1, hyz.2.2.1, hyz.2.2.2.1, ?_, ?_⟩
    · intro B hBx
      exact hyz.2.2.2.2.1 B (hxy.2.2.2.2.1 B hBx).1
    · obtain ⟨E, hEy, hnEx⟩ := hxy.2.2.2.2.2
      exact ⟨E, (hyz.2.2.2.2.1 E hEy).1, hnEx⟩

private lemma box_inner_mem_subformula {p q : GLForm} (h : IsSubsentence (.box q) p) :
    IsSubformula (.box q) p := by
  rcases isSubsentence_iff.mp h with hsub | ⟨q', hq', _⟩
  · exact hsub
  · cases hq'

/-- Accessibility lemma for the standard frame: if `w` is a maximal consistent list of
subsentences of `p`, $\Box q$ is a subformula of `p`, and every `StandardRel p`-successor `x` of
`w` contains `q`, then $\Box q \in w$. -/
theorem accessibility_lemma {p : GLForm} {w : List GLForm} {q : GLForm}
    (hwmc : MaximalConsistent p w) (hwsub : ∀ r ∈ w, IsSubsentence r p)
    (hboxq : IsSubformula (.box q) p)
    (hall : ∀ x, StandardRel p w x → q ∈ x) : .box q ∈ w := by
  by_contra hnotbox
  have hnbox_mem : .not (.box q) ∈ w := (maximalConsistent_mem_not hwmc hboxq).mpr hnotbox
  let boxList : List GLForm := w.filterMap fun r ↦ match r with | .box B => some B | _ => none
  have hmem_boxList : ∀ B, B ∈ boxList ↔ .box B ∈ w := by
    intro B
    simp only [boxList, List.mem_filterMap]
    constructor
    · rintro ⟨r, hrw, hmatch⟩
      cases r with
      | box C =>
        simp only [Option.some.injEq] at hmatch
        rwa [← hmatch]
      | _ => cases hmatch
    · intro hBw
      exact ⟨.box B, hBw, rfl⟩
  let X : List GLForm := (.not q) :: (.box q) :: (boxList.map .box ++ boxList)
  have hXsub : ∀ r ∈ X, IsSubsentence r p := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact IsSubsentence.not_of_isSubformula hboxq.of_box
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact IsSubsentence.of_isSubformula hboxq
      · rcases List.mem_append.mp hr2 with hbox | hunbox
        · rcases List.mem_map.mp hbox with ⟨B, hB, rfl⟩
          exact hwsub (.box B) ((hmem_boxList B).mp hB)
        · have hBw : .box r ∈ w := (hmem_boxList r).mp hunbox
          have hBsf : IsSubformula (.box r) p := box_inner_mem_subformula (hwsub (.box r) hBw)
          exact IsSubsentence.of_isSubformula hBsf.of_box
  by_cases hXcons : Consistent X
  · obtain ⟨x, hxmc, hxsub, hXx⟩ := extend_maximalConsistent hXcons hXsub
    have hrel : StandardRel p w x := by
      refine ⟨hwmc, hwsub, hxmc, hxsub, ?_,
        ⟨q, hXx (.box q) (List.mem_cons_of_mem _ List.mem_cons_self), hnbox_mem⟩⟩
      intro B hBw
      have hBlist : B ∈ boxList := (hmem_boxList B).mpr hBw
      exact ⟨hXx (.box B) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem hBlist)))),
        hXx B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ hBlist)))⟩
    have hqx : q ∈ x := hall x hrel
    have hnqx : .not q ∈ x := hXx (.not q) List.mem_cons_self
    exact consistent_nc hxmc.1 hqx hnqx
  · have hnotX : GLProves (.not (conjList X)) := by
      rwa [consistent_iff, not_not] at hXcons
    let C : GLForm := conjList (boxList.map .box ++ boxList)
    have hX_imp : GLProves (.imp (.and (.not q) (.and (.box q) C)) (conjList X)) := by
      have h1 := gl_iff_mpr (gl_conjList_cons (.not q) (.box q :: (boxList.map .box ++ boxList)))
      have h2 := gl_iff_mpr (gl_conjList_cons (.box q) (boxList.map .box ++ boxList))
      exact gl_imp_trans (gl_and_intro (gl_and_left _ _) (gl_imp_trans (gl_and_right _ _) h2)) h1
    have hbot : GLProves (.imp (.and (.not q) (.and (.box q) C)) .false) :=
      gl_imp_trans hX_imp (.mp (gl_not_elim (conjList X)) hnotX)
    have hC_boxq_q : GLProves (.imp C (.imp (.box q) q)) := by
      have h1 : GLProves (.imp (.and C (.box q)) (.imp (.not q) .false)) := by
        refine gl_curry ?_
        have ha : GLProves (.imp (.and (.and C (.box q)) (.not q))
            (.and (.not q) (.and (.box q) C))) :=
          gl_and_intro (gl_and_right _ _)
            (gl_and_intro (gl_imp_trans (gl_and_left _ _) (gl_and_right _ _))
              (gl_imp_trans (gl_and_left _ _) (gl_and_left _ _)))
        exact gl_imp_trans ha hbot
      have h2 : GLProves (.imp (.and C (.box q)) q) :=
        gl_imp_trans h1 (gl_imp_trans (gl_not_intro (.not q)) (gl_dne q))
      exact gl_curry h2
    have hboxC_boxq : GLProves (.imp (.box C) (.box q)) :=
      gl_imp_trans (gl_imp_box hC_boxq_q) (.ax (.lob q))
    have hmapped_imp_boxC : GLProves (.imp (conjList (boxList.map .box)) (.box C)) := by
      have hC_eq : GLProves (.imp (.and (conjList (boxList.map .box)) (conjList boxList)) C) :=
        gl_iff_mpr (gl_conjList_append (boxList.map .box) boxList)
      have hbox_and_C : GLProves (.imp (.and (.box (conjList (boxList.map .box)))
          (.box (conjList boxList))) (.box C)) :=
        gl_imp_trans (gl_iff_mpr (gl_box_and _ _)) (gl_imp_box hC_eq)
      have h1 : GLProves (.imp (conjList (boxList.map .box)) (.box (conjList boxList))) :=
        gl_iff_mpr (conjList_map_box boxList)
      have h2 : GLProves (.imp (conjList (boxList.map .box))
          (conjList ((boxList.map .box).map .box))) := by
        refine gl_imp_conjList fun r hr ↦ ?_
        rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨B, hB, rfl⟩
        exact gl_imp_trans (gl_conjList_imp_mem (List.mem_map_of_mem hB)) (gl_axiom_4 B)
      have h3 : GLProves (.imp (conjList (boxList.map .box))
          (.box (conjList (boxList.map .box)))) :=
        gl_imp_trans h2 (gl_iff_mpr (conjList_map_box (boxList.map .box)))
      exact gl_imp_trans (gl_and_intro h3 h1) hbox_and_C
    have hfinal : GLProves (.imp (conjList (boxList.map .box)) (.box q)) :=
      gl_imp_trans hmapped_imp_boxC hboxC_boxq
    have hsub_w : ∀ r ∈ boxList.map .box, r ∈ w := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨B, hB, rfl⟩
      exact (hmem_boxList B).mp hB
    exact hnotbox (maximalConsistent_lemma hwmc hsub_w hboxq hfinal)

/-- For any unprovable formula `p`, `(standardWorlds p, StandardRel p)` is a `StandardFrame p`. -/
theorem standardFrame_standardRel {p : GLForm} (hp : ¬ GLProves p) :
    StandardFrame p (standardWorlds p, StandardRel p) := by
  refine ⟨rfl, itf_maximalConsistent hp, fun q w hboxq hw ↦ ?_⟩
  refine ⟨fun hboxw x hwx ↦ (hwx.2.2.2.2.1 q hboxw).2, fun hall ↦ ?_⟩
  exact accessibility_lemma hw.1 hw.2 hboxq hall

/-- Standard atomic valuation on `List GLForm` for a target formula `p`. -/
def standardVal (p : GLForm) (a : String) (w : List GLForm) : Prop :=
  .atom a ∈ w ∧ IsSubformula (.atom a) p

lemma standardVal_def (p : GLForm) (a : String) (w : List GLForm) :
    standardVal p a w = (.atom a ∈ w ∧ IsSubformula (.atom a) p) := by rfl

@[simp, grind =]
theorem standardVal_iff {p : GLForm} {a : String} {w : List GLForm} :
    standardVal p a w ↔ .atom a ∈ w ∧ IsSubformula (.atom a) p := by rfl

/-- For any unprovable formula `p`, `(standardWorlds p, StandardRel p, standardVal p)` is a
`StandardModel p`. -/
theorem standardModel_standardRel {p : GLForm} (hp : ¬ GLProves p) :
    StandardModel p (standardWorlds p, StandardRel p) (standardVal p) :=
  ⟨standardFrame_standardRel hp, fun _ _ _ ↦ Iff.rfl⟩

/-- Non-vacuity witness: for `p = .box .false`, the canonical Henkin construction produces a
`StandardModel` with an active accessibility edge `StandardRel p w x` between distinct maximal
consistent worlds. -/
theorem exists_nontrivial_standardModel :
    ∃ (p : GLForm) (W : Set (List GLForm)) (R : List GLForm → List GLForm → Prop)
      (V : String → List GLForm → Prop),
      StandardModel p (W, R) V ∧ ∃ w x, R w x ∧ w ≠ x := by
  have hp : ¬ GLProves (.box .false) := by
    intro hprov
    let f : Set Bool × (Bool → Bool → Prop) := (Set.univ, fun a b ↦ a = Bool.false ∧ b = Bool.true)
    have hf : f ∈ itfClass Bool := by
      rw [mem_itfClass_iff, isITF_iff]
      refine ⟨⟨Bool.false, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩, Set.finite_univ, ?_, ?_⟩
      · rintro b _ ⟨rfl, h⟩; cases h
      · rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨h, _⟩; cases h
    have hbox := holdsIn_iff.mp (valid_iff.mp (gl_itf_valid hprov) f hf)
      (fun _ _ ↦ False) Bool.false trivial
    exact holds_false f (fun _ _ ↦ False) Bool.true
      ((holds_box f (fun _ _ ↦ False) .false Bool.false).mp hbox Bool.true
        ⟨trivial, rfl, rfl⟩)
  obtain ⟨M, hMmc, hMnotp, hMsub⟩ := nonempty_maximalConsistent hp
  have hrel_ex : ∃ x, StandardRel (.box .false) M x := by
    by_contra hnone
    push Not at hnone
    have hbox_mem : .box .false ∈ M :=
      accessibility_lemma hMmc hMsub (isSubformula_refl _) fun x hx ↦ False.elim (hnone x hx)
    exact consistent_nc hMmc.1 hbox_mem hMnotp
  obtain ⟨x, hMx⟩ := hrel_ex
  refine ⟨.box .false, standardWorlds (.box .false), StandardRel (.box .false),
    standardVal (.box .false), standardModel_standardRel hp, M, x, hMx, ?_⟩
  intro heq
  subst heq
  exact (isITF_iff.mp (itf_maximalConsistent hp)).2.2.2.1 M ⟨hMmc, hMsub⟩ hMx

/-! ### Truth Lemma and Modal Completeness over `List GLForm` -/

/-- Truth lemma for $\mathbb{GL}$: in any standard model `(W, R, V)` for a formula `p`, for every
subformula `q` of `p` and every world `w ∈ W`, `q ∈ w ↔ Holds (W, R) V q w`. -/
theorem gl_truth_lemma {W : Set (List GLForm)} {R : List GLForm → List GLForm → Prop}
    {p : GLForm} {V : String → List GLForm → Prop} {q : GLForm}
    (hmod : StandardModel p (W, R) V) (hq : IsSubformula q p) :
    ∀ w ∈ W, q ∈ w ↔ Holds (W, R) V q w := by
  obtain ⟨hframe, hV⟩ := standardModel_iff.mp hmod
  obtain ⟨hW, hITF, hbox_iff⟩ := standardFrame_iff.mp hframe
  have hW' : W = standardWorlds p := hW
  have hmc_of_mem : ∀ w ∈ W, MaximalConsistent p w := fun w hw ↦ (hW' ▸ hw).1
  induction q with
  | false =>
    intro w hw
    exact ⟨fun hmem ↦ False.elim (false_imp_not_consistent hmem (hmc_of_mem w hw).1),
      fun hh ↦ False.elim (holds_false (W, R) V w hh)⟩
  | true =>
    intro w hw
    exact ⟨fun _ ↦ holds_true (W, R) V w,
      fun _ ↦ maximalConsistent_mem_of_proves (hmc_of_mem w hw) hq gl_truth⟩
  | atom a =>
    intro w hw
    rw [holds_atom, hV a w hw]
    exact ⟨fun hm ↦ ⟨hm, hq⟩, fun ⟨hm, _⟩ ↦ hm⟩
  | not r ih =>
    intro w hw
    rw [holds_not, ← ih hq.of_not w hw]
    exact maximalConsistent_mem_not (hmc_of_mem w hw) hq.of_not
  | and r s ihr ihs =>
    intro w hw
    have hwmc := hmc_of_mem w hw
    rw [holds_and, ← ihr hq.of_and_left w hw, ← ihs hq.of_and_right w hw]
    exact ⟨fun hrs ↦ ⟨mc_mem_of_imp hwmc hrs hq.of_and_left (gl_and_left r s),
        mc_mem_of_imp hwmc hrs hq.of_and_right (gl_and_right r s)⟩,
      fun ⟨hr, hs⟩ ↦ mc_mem_of_and_imp hwmc hr hs hq (gl_imp_refl (.and r s))⟩
  | or r s ihr ihs =>
    intro w hw
    have hwmc := hmc_of_mem w hw
    rw [holds_or, ← ihr hq.of_or_left w hw, ← ihs hq.of_or_right w hw]
    constructor
    · intro hors
      by_contra hneither
      push Not at hneither
      obtain ⟨hnr, hns⟩ := hneither
      have hnrw : .not r ∈ w := (maximalConsistent_mem_not hwmc hq.of_or_left).mpr hnr
      have hnsw : .not s ∈ w := (maximalConsistent_mem_not hwmc hq.of_or_right).mpr hns
      have hsubA : ∀ u ∈ [.or r s, .not r, .not s], u ∈ w := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu1
        · exact hors
        · rcases List.mem_cons.mp hu1 with rfl | hu2
          · exact hnrw
          · rcases List.mem_singleton.mp hu2 with rfl; exact hnsw
      have hbot : GLProves (.imp (conjList [.or r s, .not r, .not s]) .false) := by
        have hor : GLProves (.imp (conjList [.or r s, .not r, .not s]) (.or r s)) :=
          gl_conjList_imp_mem List.mem_cons_self
        have hnr' : GLProves (.imp (conjList [.or r s, .not r, .not s]) (.imp r .false)) :=
          gl_imp_trans (gl_conjList_imp_mem (List.mem_cons_of_mem _ List.mem_cons_self))
            (gl_not_elim r)
        have hns' : GLProves (.imp (conjList [.or r s, .not r, .not s]) (.imp s .false)) :=
          gl_imp_trans
            (gl_conjList_imp_mem
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (gl_not_elim s)
        exact gl_imp_contr (gl_imp_trans hor (gl_or_elim (gl_imp_swap hnr') (gl_imp_swap hns')))
      exact consistent_lemma hwmc.1 (gl_imp_trans (gl_conjList_imp_conjList_of_subset hsubA) hbot)
    · rintro (hr | hs)
      · exact mc_mem_of_imp hwmc hr hq (gl_or_inl r s)
      · exact mc_mem_of_imp hwmc hs hq (gl_or_inr r s)
  | imp r s ihr ihs =>
    intro w hw
    have hwmc := hmc_of_mem w hw
    rw [holds_imp, ← ihr hq.of_imp_left w hw, ← ihs hq.of_imp_right w hw]
    constructor
    · intro himp hr
      exact mc_mem_of_and_imp hwmc himp hr hq.of_imp_right (gl_modusponens_th r s)
    · intro hfn
      by_cases hr : r ∈ w
      · exact mc_mem_of_imp hwmc (hfn hr) hq (.ax (.addImp s r))
      · have hnr : .not r ∈ w := (maximalConsistent_mem_not hwmc hq.of_imp_left).mpr hr
        exact mc_mem_of_imp hwmc hnr hq
          (gl_imp_trans (gl_not_elim r) (.mp (gl_imp_trans_th r .false s) (gl_ex_falso s)))
  | iff r s ihr ihs =>
    intro w hw
    have hwmc := hmc_of_mem w hw
    rw [holds_iff, ← ihr hq.of_iff_left w hw, ← ihs hq.of_iff_right w hw]
    constructor
    · intro hiff
      exact ⟨fun hr ↦ mc_mem_of_and_imp hwmc hiff hr hq.of_iff_right
          (gl_uncurry (.ax (.iffImp1 r s))),
        fun hs ↦ mc_mem_of_and_imp hwmc hiff hs hq.of_iff_left
          (gl_uncurry (.ax (.iffImp2 r s)))⟩
    · intro hfn
      by_cases hr : r ∈ w
      · have h1 : GLProves (.imp (.and r s) (.imp r s)) :=
          gl_imp_trans (gl_and_right r s) (.ax (.addImp s r))
        have h2 : GLProves (.imp (.and r s) (.imp s r)) :=
          gl_imp_trans (gl_and_left r s) (.ax (.addImp r s))
        exact mc_mem_of_and_imp hwmc hr (hfn.mp hr) hq
          (.mp (.mp (.ax (.distribImp (.and r s) (.imp s r) (.iff r s)))
            (gl_imp_trans h1 (.ax (.impIff r s)))) h2)
      · have hs : s ∉ w := fun hs' ↦ hr (hfn.mpr hs')
        have hnr : .not r ∈ w := (maximalConsistent_mem_not hwmc hq.of_iff_left).mpr hr
        have hns : .not s ∈ w := (maximalConsistent_mem_not hwmc hq.of_iff_right).mpr hs
        have h1 : GLProves (.imp (.and (.not r) (.not s)) (.imp r s)) :=
          gl_imp_trans (gl_and_left _ _)
            (gl_imp_trans (gl_not_elim r) (.mp (gl_imp_trans_th r .false s) (gl_ex_falso s)))
        have h2 : GLProves (.imp (.and (.not r) (.not s)) (.imp s r)) :=
          gl_imp_trans (gl_and_right _ _)
            (gl_imp_trans (gl_not_elim s) (.mp (gl_imp_trans_th s .false r) (gl_ex_falso r)))
        exact mc_mem_of_and_imp hwmc hnr hns hq
          (.mp (.mp (.ax (.distribImp (.and (.not r) (.not s)) (.imp s r) (.iff r s)))
            (gl_imp_trans h1 (.ax (.impIff r s)))) h2)
  | box r ih =>
    intro w hw
    rw [holds_box, hbox_iff r w hq hw]
    exact ⟨fun h u ⟨huW, hwu⟩ ↦ (ih hq.of_box u huW).mp (h u hwu),
      fun h x hwx ↦
        have hxW : x ∈ W := ((isITF_iff.mp hITF).2.1 w x hwx).2
        (ih hq.of_box x hxW).mpr (h x ⟨hxW, hwx⟩)⟩

/-- Modal completeness of $\mathbb{GL}$ on `List GLForm`: if a formula `p` is valid in every
irreflexive transitive finite Kripke frame over `List GLForm`, then $\mathbb{GL} \vdash p$. -/
theorem completeness_theorem {p : GLForm} (hvalid : Valid (itfClass (List GLForm)) p) :
    GLProves p := by
  by_contra hnot
  obtain ⟨M, hMmc, hMnotp, hMsub⟩ := nonempty_maximalConsistent hnot
  have hmod : StandardModel p (standardWorlds p, StandardRel p) (standardVal p) :=
    standardModel_standardRel hnot
  have hM_in : M ∈ standardWorlds p := ⟨hMmc, hMsub⟩
  have hholds : Holds (standardWorlds p, StandardRel p) (standardVal p) p M :=
    holdsIn_iff.mp
      (valid_iff.mp hvalid _ (mem_itfClass_iff.mpr hmod.1.2.1))
      (standardVal p) M hM_in
  have hp_in : p ∈ M := (gl_truth_lemma hmod (isSubformula_refl p) M hM_in).mpr hholds
  exact consistent_nc hMmc.1 hp_in hMnotp

end Papers.arxiv_2205_03659.GLForm
