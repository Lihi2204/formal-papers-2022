module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.NormalForm
import Mathlib.Basic.Finite.Sum

/-!
# Positive Closure Properties of `L(nrNFAwtl)` and `L(nrDFAwtl)` (Section 3)

This module formalizes the positive closure constructions of Section 3 (`main.tex:1014-1113`):
- **Theorem 16 (`ThmClosureNRNFAwtl`, `main.tex:1018-1070`)**: `L(nrNFAwtl)` is closed under
  union and disjoint shuffle.
- **Disjoint shuffle & complementation for `L(nrDFAwtl)` (`main.tex:1041-1113`)**: `L(nrDFAwtl)`
  is closed under disjoint shuffle and complementation.
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-! ## Union Construction for `NrNFAwtl` (`main.tex:1023-1038`) -/

/-- Disjoint-union `nrNFAwtl` accepting `L(A₁) ∪ L(A₂)`. -/
def NrNFAwtl.union {Q₁ Q₂ α : Type*} (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ α) :
    NrNFAwtl (Q₁ ⊕ Q₂) α where
  tau
    | .inl q => A₁.tau q
    | .inr q => A₂.tau q
  init := Sum.inl '' A₁.init ∪ Sum.inr '' A₂.init
  delta
    | .inl q, a => Sum.inl '' A₁.delta q a
    | .inr q, a => Sum.inr '' A₂.delta q a
  deltaEnd
    | .inl q =>
      match A₁.deltaEnd q with
      | .accept => .accept
      | .cont S => .cont (Sum.inl '' S)
    | .inr q =>
      match A₂.deltaEnd q with
      | .accept => .accept
      | .cont S => .cont (Sum.inr '' S)
  translucent_delta q a ha := by
    cases q with
    | inl q => simp [A₁.translucent_delta q a ha]
    | inr q => simp [A₂.translucent_delta q a ha]

private theorem nr_steps_accept_ind {Q α : Type*} {A : NrNFAwtl Q α}
    {P : List α → Q → List α → Prop}
    (hread : ∀ {x u₁ v : List α} {q q' : Q} {a : α},
      (∀ b ∈ u₁, b ∈ A.tau q) → a ∉ A.tau q → q' ∈ A.delta q a →
      P (x ++ u₁) q' v → P x q (u₁ ++ a :: v))
    (hrestart : ∀ {x u : List α} {q q' : Q} {S : Set Q},
      (∀ b ∈ u, b ∈ A.tau q) → A.deltaEnd q = .cont S → q' ∈ S →
      P [] q' (x ++ u) → P x q u)
    (hacc : ∀ {x u : List α} {q : Q},
      (∀ b ∈ u, b ∈ A.tau q) → A.deltaEnd q = .accept → P x q u)
    {x u : List α} {q : Q} (h : A.Steps (.running x q u) .accept) : P x q u := by
  generalize hc : Config.running x q u = c at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing x q u with
  | refl => cases hc
  | head hstep hrest ih =>
    subst hc
    rcases hstep.cases_running with
      ⟨q', u₁, v, a, rfl, hu, ha, hq', rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨q', S, hw, hEnd, hq', rfl⟩ |
      ⟨hw, hEnd, _⟩ | ⟨_, _, rfl⟩
    · exact hread hu ha hq' (ih rfl)
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (not_step_reject hbad)
    · exact hrestart hw hEnd hq' (ih rfl)
    · exact hacc hw hEnd
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (not_step_reject hbad)

private theorem union_steps_inl_iff {Q₁ Q₂ α : Type*} (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ α)
    (x u : List α) (q : Q₁) :
    (A₁.union A₂).Steps (.running x (.inl q) u) .accept ↔ A₁.Steps (.running x q u) .accept := by
  constructor
  · intro h
    have hgen : ∀ (x' u' : List α) (s : Q₁ ⊕ Q₂),
        (A₁.union A₂).Steps (.running x' s u') .accept →
        ∀ q' : Q₁, s = .inl q' → A₁.Steps (.running x' q' u') .accept := by
      intro x' u' s hs
      refine nr_steps_accept_ind (P := fun x' s u' => ∀ q', s = .inl q' →
          A₁.Steps (.running x' q' u') .accept) ?_ ?_ ?_ hs
      · rintro _ _ _ _ _ _ hu ha hq' ih q' rfl
        rcases hq' with ⟨r, hr, rfl⟩
        exact .head (.read hu ha hr) (ih r rfl)
      · rintro _ _ _ _ _ hw hEnd hq' ih q' rfl
        simp only [NrNFAwtl.union] at hEnd
        cases hA : A₁.deltaEnd q' with
        | accept => rw [hA] at hEnd; cases hEnd
        | cont S₁ =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          exact .head (.restart hw hA hr) (ih r rfl)
      · rintro _ _ _ hw hEnd q' rfl
        simp only [NrNFAwtl.union] at hEnd
        cases hA : A₁.deltaEnd q' with
        | accept => exact .head (.acceptEnd hw hA) .refl
        | cont _ => rw [hA] at hEnd; cases hEnd
    exact hgen x u (.inl q) h q rfl
  · intro h
    refine nr_steps_accept_ind
      (P := fun x' q' u' => (A₁.union A₂).Steps (.running x' (.inl q') u') .accept)
      ?_ ?_ ?_ h
    · rintro _ _ _ _ q' _ hu ha hq' ih
      exact .head (.read hu ha ⟨q', hq', rfl⟩) ih
    · rintro _ _ _ q' S hw hEnd hq' ih
      exact .head (.restart hw (S := Sum.inl '' S) (by simp [NrNFAwtl.union, hEnd])
        ⟨q', hq', rfl⟩) ih
    · rintro _ _ _ hw hEnd
      exact .head (.acceptEnd hw (by simp [NrNFAwtl.union, hEnd])) .refl

private theorem union_steps_inr_iff {Q₁ Q₂ α : Type*} (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ α)
    (x u : List α) (q : Q₂) :
    (A₁.union A₂).Steps (.running x (.inr q) u) .accept ↔ A₂.Steps (.running x q u) .accept := by
  constructor
  · intro h
    have hgen : ∀ (x' u' : List α) (s : Q₁ ⊕ Q₂),
        (A₁.union A₂).Steps (.running x' s u') .accept →
        ∀ q' : Q₂, s = .inr q' → A₂.Steps (.running x' q' u') .accept := by
      intro x' u' s hs
      refine nr_steps_accept_ind (P := fun x' s u' => ∀ q', s = .inr q' →
          A₂.Steps (.running x' q' u') .accept) ?_ ?_ ?_ hs
      · rintro _ _ _ _ _ _ hu ha hq' ih q' rfl
        rcases hq' with ⟨r, hr, rfl⟩
        exact .head (.read hu ha hr) (ih r rfl)
      · rintro _ _ _ _ _ hw hEnd hq' ih q' rfl
        simp only [NrNFAwtl.union] at hEnd
        cases hA : A₂.deltaEnd q' with
        | accept => rw [hA] at hEnd; cases hEnd
        | cont S₂ =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          exact .head (.restart hw hA hr) (ih r rfl)
      · rintro _ _ _ hw hEnd q' rfl
        simp only [NrNFAwtl.union] at hEnd
        cases hA : A₂.deltaEnd q' with
        | accept => exact .head (.acceptEnd hw hA) .refl
        | cont _ => rw [hA] at hEnd; cases hEnd
    exact hgen x u (.inr q) h q rfl
  · intro h
    refine nr_steps_accept_ind
      (P := fun x' q' u' => (A₁.union A₂).Steps (.running x' (.inr q') u') .accept)
      ?_ ?_ ?_ h
    · rintro _ _ _ _ q' _ hu ha hq' ih
      exact .head (.read hu ha ⟨q', hq', rfl⟩) ih
    · rintro _ _ _ q' S hw hEnd hq' ih
      exact .head (.restart hw (S := Sum.inr '' S) (by simp [NrNFAwtl.union, hEnd])
        ⟨q', hq', rfl⟩) ih
    · rintro _ _ _ hw hEnd
      exact .head (.acceptEnd hw (by simp [NrNFAwtl.union, hEnd])) .refl

/-- Language of the union `nrNFAwtl`. -/
theorem NrNFAwtl.union_language {Q₁ Q₂ α : Type*} (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ α) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  ext w
  simp only [Language.mem_add, mem_language_iff, accepts_iff]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    rcases hq with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · exact Or.inl ⟨q₁, hq₁, (union_steps_inl_iff A₁ A₂ [] w q₁).mp hsteps⟩
    · exact Or.inr ⟨q₂, hq₂, (union_steps_inr_iff A₁ A₂ [] w q₂).mp hsteps⟩
  · rintro (⟨q₁, hq₁, hsteps⟩ | ⟨q₂, hq₂, hsteps⟩)
    · exact ⟨.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, (union_steps_inl_iff A₁ A₂ [] w q₁).mpr hsteps⟩
    · exact ⟨.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, (union_steps_inr_iff A₁ A₂ [] w q₂).mpr hsteps⟩

/-- `L(nrNFAwtl)` is closed under union. -/
theorem inNrNFAwtl_union {α : Type*} {L₁ L₂ : Language α}
    (h₁ : InNrNFAwtl L₁) (h₂ : InNrNFAwtl L₂) : InNrNFAwtl (L₁ + L₂) := by
  obtain ⟨Q₁, _, A₁, rfl⟩ := inNrNFAwtl_iff.mp h₁
  obtain ⟨Q₂, _, A₂, rfl⟩ := inNrNFAwtl_iff.mp h₂
  rw [← NrNFAwtl.union_language A₁ A₂]
  exact inNrNFAwtl_of_finite (A₁.union A₂)

/-! ## Disjoint Shuffle Construction for `NrNFAwtl` & `NrDFAwtl` (`main.tex:1041-1069`) -/

/-- Project `List (α ⊕ β)` onto its left-alphabet subword. -/
def projLeft {α β : Type*} : List (α ⊕ β) → List α
  | [] => []
  | .inl a :: w => a :: projLeft w
  | .inr _ :: w => projLeft w

/-- Project `List (α ⊕ β)` onto its right-alphabet subword. -/
def projRight {α β : Type*} : List (α ⊕ β) → List β
  | [] => []
  | .inl _ :: w => projRight w
  | .inr b :: w => b :: projRight w

private theorem projLeft_append {α β : Type*} (u v : List (α ⊕ β)) :
    projLeft (u ++ v) = projLeft u ++ projLeft v := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [projLeft, ih]

private theorem projRight_append {α β : Type*} (u v : List (α ⊕ β)) :
    projRight (u ++ v) = projRight u ++ projRight v := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [projRight, ih]

private theorem projLeft_eq_filterMap {α β : Type*} (w : List (α ⊕ β)) :
    projLeft w = w.filterMap Sum.getLeft? := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [projLeft, Sum.getLeft?, List.filterMap_cons, ih]

private theorem projRight_eq_filterMap {α β : Type*} (w : List (α ⊕ β)) :
    projRight w = w.filterMap Sum.getRight? := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [projRight, Sum.getRight?, List.filterMap_cons, ih]

private theorem mem_projLeft_iff {α β : Type*} {w : List (α ⊕ β)} {a : α} :
    a ∈ projLeft w ↔ Sum.inl a ∈ w := by
  induction w with
  | nil => simp [projLeft]
  | cons x xs ih =>
    cases x <;> simp [projLeft, ih]

private theorem mem_projRight_iff {α β : Type*} {w : List (α ⊕ β)} {b : β} :
    b ∈ projRight w ↔ Sum.inr b ∈ w := by
  induction w with
  | nil => simp [projRight]
  | cons x xs ih =>
    cases x <;> simp [projRight, ih]

/-- Disjoint-shuffle `nrNFAwtl` (`main.tex:1045-1060`) accepting `disjointShuffle L(A₁) L(A₂)`. -/
def NrNFAwtl.disjointShuffleAuto {Q₁ Q₂ α β : Type*}
    (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ β) : NrNFAwtl (Q₁ ⊕ Q₂) (α ⊕ β) where
  tau
    | .inl q => Sum.inl '' A₁.tau q ∪ Set.range Sum.inr
    | .inr q => Sum.inr '' A₂.tau q ∪ Set.range Sum.inl
  init := Sum.inl '' A₁.init
  delta
    | .inl q, .inl a => Sum.inl '' A₁.delta q a
    | .inl _, .inr _ => ∅
    | .inr _, .inl _ => ∅
    | .inr q, .inr b => Sum.inr '' A₂.delta q b
  deltaEnd
    | .inl q =>
      match A₁.deltaEnd q with
      | .accept => .cont (Sum.inr '' A₂.init)
      | .cont S => .cont (Sum.inl '' S)
    | .inr q =>
      match A₂.deltaEnd q with
      | .accept => .accept
      | .cont S => .cont (Sum.inr '' S)
  translucent_delta q x hx := by
    cases q with
    | inl q =>
      cases x with
      | inl a =>
        have ha : a ∈ A₁.tau q := by
          rcases hx with ⟨a', ha', hEq⟩ | ⟨_, hEq⟩
          · cases hEq; exact ha'
          · cases hEq
        simp [A₁.translucent_delta q a ha]
      | inr _ => rfl
    | inr q =>
      cases x with
      | inl _ => rfl
      | inr b =>
        have hb : b ∈ A₂.tau q := by
          rcases hx with ⟨b', hb', hEq⟩ | ⟨_, hEq⟩
          · cases hEq; exact hb'
          · cases hEq
        simp [A₂.translucent_delta q b hb]

/-- `disjointShuffleAuto` preserves determinism (`nrDFAwtl`). -/
theorem NrNFAwtl.disjointShuffleAuto_isDet {Q₁ Q₂ α β : Type*}
    {A₁ : NrNFAwtl Q₁ α} {A₂ : NrNFAwtl Q₂ β} (h₁ : A₁.IsDet) (h₂ : A₂.IsDet) :
    (A₁.disjointShuffleAuto A₂).IsDet := by
  rw [NrNFAwtl.isDet_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := h₁.1
    refine ⟨.inl q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg Sum.inl (huniq q hq)
  · intro q x y₁ hy₁ y₂ hy₂
    cases q with
    | inl q =>
      cases x with
      | inl a =>
        rcases hy₁ with ⟨r₁, hr₁, rfl⟩
        rcases hy₂ with ⟨r₂, hr₂, rfl⟩
        exact congrArg Sum.inl (h₁.2.1 q a hr₁ hr₂)
      | inr _ => exact hy₁.elim
    | inr q =>
      cases x with
      | inl _ => exact hy₁.elim
      | inr b =>
        rcases hy₁ with ⟨r₁, hr₁, rfl⟩
        rcases hy₂ with ⟨r₂, hr₂, rfl⟩
        exact congrArg Sum.inr (h₂.2.1 q b hr₁ hr₂)
  · intro q S hEnd y₁ hy₁ y₂ hy₂
    cases q with
    | inl q =>
      simp only [disjointShuffleAuto] at hEnd
      cases hA : A₁.deltaEnd q with
      | accept =>
        rw [hA] at hEnd; cases hEnd
        rcases hy₁ with ⟨r₁, hr₁, rfl⟩
        rcases hy₂ with ⟨r₂, hr₂, rfl⟩
        obtain ⟨q₂, _, huniq₂⟩ := h₂.1
        exact congrArg Sum.inr ((huniq₂ r₁ hr₁).trans (huniq₂ r₂ hr₂).symm)
      | cont S₁ =>
        rw [hA] at hEnd; cases hEnd
        rcases hy₁ with ⟨r₁, hr₁, rfl⟩
        rcases hy₂ with ⟨r₂, hr₂, rfl⟩
        exact congrArg Sum.inl (h₁.2.2 q S₁ hA hr₁ hr₂)
    | inr q =>
      simp only [disjointShuffleAuto] at hEnd
      cases hA : A₂.deltaEnd q with
      | accept => rw [hA] at hEnd; cases hEnd
      | cont S₂ =>
        rw [hA] at hEnd; cases hEnd
        rcases hy₁ with ⟨r₁, hr₁, rfl⟩
        rcases hy₂ with ⟨r₂, hr₂, rfl⟩
        exact congrArg Sum.inr (h₂.2.2 q S₂ hA hr₁ hr₂)

/-- Phase 2 equivalence: from `.inr q`, `disjointShuffleAuto` ignores `.inl` letters and
simulates `A₂` verbatim on `projRight`. -/
private theorem disjointShuffle_steps_inr_iff {Q₁ Q₂ α β : Type*}
    (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ β) (x u : List (α ⊕ β)) (q : Q₂) :
    (A₁.disjointShuffleAuto A₂).Steps (.running x (.inr q) u) .accept ↔
      A₂.Steps (.running (projRight x) q (projRight u)) .accept := by
  constructor
  · intro h
    generalize hc : Config.running x (Sum.inr q : Q₁ ⊕ Q₂) u = c at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing x q u with
    | refl => cases hc
    | head hstep hrest ih =>
      subst hc
      rcases hstep.cases_running with
        ⟨q', u₁, v, ch, rfl, hu, ha, hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨q', S, hw, hEnd, hq', rfl⟩ |
        ⟨hw, hEnd, _⟩ | ⟨_, _, rfl⟩
      · cases ch with
        | inl a => exact False.elim (ha (Or.inr ⟨a, rfl⟩))
        | inr b =>
          rcases hq' with ⟨r, hr, rfl⟩
          have hu' : ∀ y ∈ projRight u₁, y ∈ A₂.tau q := by
            intro y hy
            rcases hu (.inr y) (mem_projRight_iff.mp hy) with ⟨y', hy', hEq⟩ | ⟨_, hEq⟩
            · cases hEq; exact hy'
            · cases hEq
          have hb' : b ∉ A₂.tau q := fun hb => ha (Or.inl ⟨b, hb, rfl⟩)
          have h1 : A₂.Step (.running (projRight x) q (projRight u₁ ++ b :: projRight v))
              (.running (projRight x ++ projRight u₁) r (projRight v)) :=
            .read hu' hb' hr
          rw [projRight_append, projRight]
          refine .head h1 ?_
          simpa [projRight_append] using ih (x ++ u₁) v r rfl
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      · simp only [NrNFAwtl.disjointShuffleAuto] at hEnd
        cases hA : A₂.deltaEnd q with
        | accept => rw [hA] at hEnd; cases hEnd
        | cont S₂ =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          have hw' : ∀ y ∈ projRight u, y ∈ A₂.tau q := by
            intro y hy
            rcases hw (.inr y) (mem_projRight_iff.mp hy) with ⟨y', hy', hEq⟩ | ⟨_, hEq⟩
            · cases hEq; exact hy'
            · cases hEq
          have h1 : A₂.Step (.running (projRight x) q (projRight u))
              (.running [] r (projRight x ++ projRight u)) := .restart hw' hA hr
          exact .head h1 (by simpa [projRight, projRight_append] using ih [] (x ++ u) r rfl)
      · simp only [NrNFAwtl.disjointShuffleAuto] at hEnd
        cases hA : A₂.deltaEnd q with
        | accept =>
          have hw' : ∀ y ∈ projRight u, y ∈ A₂.tau q := by
            intro y hy
            rcases hw (.inr y) (mem_projRight_iff.mp hy) with ⟨y', hy', hEq⟩ | ⟨_, hEq⟩
            · cases hEq; exact hy'
            · cases hEq
          exact .head (.acceptEnd hw' hA) .refl
        | cont _ => rw [hA] at hEnd; cases hEnd
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
  · intro h
    generalize hc : Config.running (projRight x) q (projRight u) = c at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing x q u with
    | refl => cases hc
    | head hstep hrest ih =>
      subst hc
      rcases hstep.cases_running with
        ⟨q', u₁', v', b, hEq, hu', hb', hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨q', S, hw', hEnd, hq', rfl⟩ |
        ⟨hw', hEnd, _⟩ | ⟨_, _, rfl⟩
      · rcases NFAwtl.exists_all_or_split (Sum.inr '' A₂.tau q ∪ Set.range Sum.inl) u with
          hall | ⟨u₁, ch, v, rfl, hu₁, hch⟩
        · exfalso
          have hb_mem : b ∈ projRight u := by rw [hEq]; simp
          rcases hall (.inr b) (mem_projRight_iff.mp hb_mem) with ⟨b', hb'', hEq'⟩ | ⟨_, hEq'⟩
          · cases hEq'; exact hb' hb''
          · cases hEq'
        · cases ch with
          | inl a => exact False.elim (hch (Or.inr ⟨a, rfl⟩))
          | inr b₀ =>
            have hu₁_pr : ∀ y ∈ projRight u₁, y ∈ A₂.tau q := by
              intro y hy
              rcases hu₁ (.inr y) (mem_projRight_iff.mp hy) with ⟨y', hy', hEq'⟩ | ⟨_, hEq'⟩
              · cases hEq'; exact hy'
              · cases hEq'
            have hb₀_nt : b₀ ∉ A₂.tau q := fun hb₀ => hch (Or.inl ⟨b₀, hb₀, rfl⟩)
            have hpr_eq : projRight u₁ ++ b₀ :: projRight v = u₁' ++ b :: v' := by
              rw [← hEq, projRight_append, projRight]
            obtain ⟨hu_eq, hb_eq, hv_eq⟩ := NFAwtl.split_unique hu₁_pr hb₀_nt hu' hb' hpr_eq
            subst hb_eq
            have h1 : (A₁.disjointShuffleAuto A₂).Step
                (.running x (.inr q) (u₁ ++ .inr b₀ :: v))
                (.running (x ++ u₁) (.inr q') v) :=
              .read hu₁ hch ⟨q', hq', rfl⟩
            refine .head h1 (ih (x ++ u₁) v q' ?_)
            rw [projRight_append, hu_eq, hv_eq]
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      · have hw : ∀ z ∈ u, z ∈ (A₁.disjointShuffleAuto A₂).tau (.inr q) := by
          intro z hz
          cases z with
          | inl a => exact Or.inr ⟨a, rfl⟩
          | inr b => exact Or.inl ⟨b, hw' b (mem_projRight_iff.mpr hz), rfl⟩
        have h1 : (A₁.disjointShuffleAuto A₂).Step (.running x (.inr q) u)
            (.running [] (.inr q') (x ++ u)) :=
          .restart hw (S := Sum.inr '' S) (by simp [NrNFAwtl.disjointShuffleAuto, hEnd])
            ⟨q', hq', rfl⟩
        exact .head h1 (ih [] (x ++ u) q' (by simp [projRight, projRight_append]))
      · have hw : ∀ z ∈ u, z ∈ (A₁.disjointShuffleAuto A₂).tau (.inr q) := by
          intro z hz
          cases z with
          | inl a => exact Or.inr ⟨a, rfl⟩
          | inr b => exact Or.inl ⟨b, hw' b (mem_projRight_iff.mpr hz), rfl⟩
        exact .head (.acceptEnd hw (by simp [NrNFAwtl.disjointShuffleAuto, hEnd])) .refl
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)

/-- Phase 1 equivalence: from `.inl q`, `disjointShuffleAuto` accepts iff `A₁` accepts the left
projection and `A₂` accepts the right projection of `x ++ u`. -/
private theorem disjointShuffle_steps_inl_iff {Q₁ Q₂ α β : Type*}
    (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ β) (x u : List (α ⊕ β)) (q : Q₁) :
    (A₁.disjointShuffleAuto A₂).Steps (.running x (.inl q) u) .accept ↔
      A₁.Steps (.running (projLeft x) q (projLeft u)) .accept ∧
        projRight (x ++ u) ∈ A₂.language := by
  constructor
  · intro h
    generalize hc : Config.running x (Sum.inl q : Q₁ ⊕ Q₂) u = c at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing x q u with
    | refl => cases hc
    | head hstep hrest ih =>
      subst hc
      rcases hstep.cases_running with
        ⟨q', u₁, v, ch, rfl, hu, ha, hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨q', S, hw, hEnd, hq', rfl⟩ |
        ⟨_, hEnd, _⟩ | ⟨_, _, rfl⟩
      · cases ch with
        | inr b => exact False.elim (ha (Or.inr ⟨b, rfl⟩))
        | inl a =>
          rcases hq' with ⟨r, hr, rfl⟩
          have hu' : ∀ y ∈ projLeft u₁, y ∈ A₁.tau q := by
            intro y hy
            rcases hu (.inl y) (mem_projLeft_iff.mp hy) with ⟨y', hy', hEq⟩ | ⟨_, hEq⟩
            · cases hEq; exact hy'
            · cases hEq
          have ha' : a ∉ A₁.tau q := fun ha₁ => ha (Or.inl ⟨a, ha₁, rfl⟩)
          obtain ⟨h1_rest, h2_rest⟩ := ih (x ++ u₁) v r rfl
          constructor
          · rw [projLeft_append, projLeft]
            exact .head (.read hu' ha' hr) (by simpa [projLeft_append] using h1_rest)
          · simpa [projRight_append, projRight, List.append_assoc] using h2_rest
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      · simp only [NrNFAwtl.disjointShuffleAuto] at hEnd
        have hw' : ∀ y ∈ projLeft u, y ∈ A₁.tau q := by
          intro y hy
          rcases hw (.inl y) (mem_projLeft_iff.mp hy) with ⟨y', hy', hEq⟩ | ⟨_, hEq⟩
          · cases hEq; exact hy'
          · cases hEq
        cases hA : A₁.deltaEnd q with
        | accept =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨q₂, hq₂, rfl⟩
          have h2 := (disjointShuffle_steps_inr_iff A₁ A₂ [] (x ++ u) q₂).mp hrest
          refine ⟨.head (.acceptEnd hw' hA) .refl, ?_⟩
          rw [mem_language_iff, accepts_iff]
          exact ⟨q₂, hq₂, by simpa [projRight] using h2⟩
        | cont S₁ =>
          rw [hA] at hEnd; cases hEnd
          rcases hq' with ⟨r, hr, rfl⟩
          obtain ⟨h1_rest, h2_rest⟩ := ih [] (x ++ u) r rfl
          refine ⟨.head (.restart hw' hA hr) (by simpa [projLeft, projLeft_append] using h1_rest),
            by simpa using h2_rest⟩
      · simp only [NrNFAwtl.disjointShuffleAuto] at hEnd
        cases hA : A₁.deltaEnd q <;> rw [hA] at hEnd <;> cases hEnd
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
  · rintro ⟨h₁, h2⟩
    generalize hc : Config.running (projLeft x) q (projLeft u) = c at h₁
    induction h₁ using Relation.ReflTransGen.head_induction_on generalizing x u q with
    | refl => cases hc
    | head hstep hrest ih =>
      subst hc
      rcases hstep.cases_running with
        ⟨q', u₁', v', a, hEq, hu', ha', hq', rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨q', S, hw', hEnd, hq', rfl⟩ |
        ⟨hw', hEnd, _⟩ | ⟨_, _, rfl⟩
      · rcases NFAwtl.exists_all_or_split (Sum.inl '' A₁.tau q ∪ Set.range Sum.inr) u with
          hall | ⟨u₁, ch, v, rfl, hu₁, hch⟩
        · exfalso
          have ha_mem : a ∈ projLeft u := by rw [hEq]; simp
          rcases hall (.inl a) (mem_projLeft_iff.mp ha_mem) with ⟨a', ha'', hEq'⟩ | ⟨_, hEq'⟩
          · cases hEq'; exact ha' ha''
          · cases hEq'
        · cases ch with
          | inr b => exact False.elim (hch (Or.inr ⟨b, rfl⟩))
          | inl a₀ =>
            have hu₁_pl : ∀ y ∈ projLeft u₁, y ∈ A₁.tau q := by
              intro y hy
              rcases hu₁ (.inl y) (mem_projLeft_iff.mp hy) with ⟨y', hy', hEq'⟩ | ⟨_, hEq'⟩
              · cases hEq'; exact hy'
              · cases hEq'
            have ha₀_nt : a₀ ∉ A₁.tau q := fun ha₀ => hch (Or.inl ⟨a₀, ha₀, rfl⟩)
            have hpl_eq : projLeft u₁ ++ a₀ :: projLeft v = u₁' ++ a :: v' := by
              rw [← hEq, projLeft_append, projLeft]
            obtain ⟨hu_eq, ha_eq, hv_eq⟩ := NFAwtl.split_unique hu₁_pl ha₀_nt hu' ha' hpl_eq
            subst ha_eq
            have h1 : (A₁.disjointShuffleAuto A₂).Step
                (.running x (.inl q) (u₁ ++ .inl a₀ :: v))
                (.running (x ++ u₁) (.inl q') v) :=
              .read hu₁ hch ⟨q', hq', rfl⟩
            have h2' : projRight ((x ++ u₁) ++ v) ∈ A₂.language := by
              simpa [projRight_append, projRight, List.append_assoc] using h2
            refine .head h1 (ih (x ++ u₁) v q' h2' ?_)
            rw [projLeft_append, hu_eq, hv_eq]
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)
      · have hw : ∀ z ∈ u, z ∈ (A₁.disjointShuffleAuto A₂).tau (.inl q) := by
          intro z hz
          cases z with
          | inr b => exact Or.inr ⟨b, rfl⟩
          | inl a => exact Or.inl ⟨a, hw' a (mem_projLeft_iff.mpr hz), rfl⟩
        have h1 : (A₁.disjointShuffleAuto A₂).Step (.running x (.inl q) u)
            (.running [] (.inl q') (x ++ u)) :=
          .restart hw (S := Sum.inl '' S) (by simp [NrNFAwtl.disjointShuffleAuto, hEnd])
            ⟨q', hq', rfl⟩
        exact .head h1 (ih [] (x ++ u) q' (by simpa using h2) (by simp [projLeft, projLeft_append]))
      · have hw : ∀ z ∈ u, z ∈ (A₁.disjointShuffleAuto A₂).tau (.inl q) := by
          intro z hz
          cases z with
          | inr b => exact Or.inr ⟨b, rfl⟩
          | inl a => exact Or.inl ⟨a, hw' a (mem_projLeft_iff.mpr hz), rfl⟩
        rw [mem_language_iff, accepts_iff] at h2
        obtain ⟨q₂, hq₂, hsteps₂⟩ := h2
        have h1 : (A₁.disjointShuffleAuto A₂).Step (.running x (.inl q) u)
            (.running [] (.inr q₂) (x ++ u)) :=
          .restart hw (S := Sum.inr '' A₂.init) (by simp [NrNFAwtl.disjointShuffleAuto, hEnd])
            ⟨q₂, hq₂, rfl⟩
        exact .head h1 ((disjointShuffle_steps_inr_iff A₁ A₂ [] (x ++ u) q₂).mpr
          (by simpa [projRight] using hsteps₂))
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_reject hbad)

/-- Language of the disjoint-shuffle `nrNFAwtl`. -/
theorem NrNFAwtl.disjointShuffleAuto_language {Q₁ Q₂ α β : Type*}
    (A₁ : NrNFAwtl Q₁ α) (A₂ : NrNFAwtl Q₂ β) :
    (A₁.disjointShuffleAuto A₂).language = disjointShuffle A₁.language A₂.language := by
  ext w
  rw [mem_disjointShuffle_iff, mem_language_iff, accepts_iff,
    ← projLeft_eq_filterMap, ← projRight_eq_filterMap]
  constructor
  · rintro ⟨q, ⟨q₁, hq₁, rfl⟩, hsteps⟩
    obtain ⟨h1, h2⟩ := (disjointShuffle_steps_inl_iff A₁ A₂ [] w q₁).mp hsteps
    refine ⟨?_, by simpa using h2⟩
    rw [mem_language_iff, accepts_iff]
    exact ⟨q₁, hq₁, by simpa [projLeft] using h1⟩
  · rintro ⟨h1, h2⟩
    rw [mem_language_iff, accepts_iff] at h1
    obtain ⟨q₁, hq₁, hsteps₁⟩ := h1
    refine ⟨.inl q₁, ⟨q₁, hq₁, rfl⟩, (disjointShuffle_steps_inl_iff A₁ A₂ [] w q₁).mpr ?_⟩
    exact ⟨by simpa [projLeft] using hsteps₁, by simpa using h2⟩

/-- `L(nrNFAwtl)` is closed under disjoint shuffle. -/
theorem inNrNFAwtl_disjointShuffle {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    (h₁ : InNrNFAwtl L₁) (h₂ : InNrNFAwtl L₂) : InNrNFAwtl (disjointShuffle L₁ L₂) := by
  obtain ⟨Q₁, _, A₁, rfl⟩ := inNrNFAwtl_iff.mp h₁
  obtain ⟨Q₂, _, A₂, rfl⟩ := inNrNFAwtl_iff.mp h₂
  rw [← NrNFAwtl.disjointShuffleAuto_language A₁ A₂]
  exact inNrNFAwtl_of_finite (A₁.disjointShuffleAuto A₂)

/-- `L(nrDFAwtl)` is closed under disjoint shuffle. -/
theorem inNrDFAwtl_disjointShuffle {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    (h₁ : InNrDFAwtl L₁) (h₂ : InNrDFAwtl L₂) : InNrDFAwtl (disjointShuffle L₁ L₂) := by
  obtain ⟨Q₁, _, A₁, hdet₁, rfl⟩ := inNrDFAwtl_iff.mp h₁
  obtain ⟨Q₂, _, A₂, hdet₂, rfl⟩ := inNrDFAwtl_iff.mp h₂
  rw [← NrNFAwtl.disjointShuffleAuto_language A₁ A₂]
  exact inNrDFAwtl_of_finite (A₁.disjointShuffleAuto A₂) (disjointShuffleAuto_isDet hdet₁ hdet₂)

/-- **Theorem 16 (`ThmClosureNRNFAwtl`, `main.tex:1018-1070`)**:
The language class `L(nrNFAwtl)` is closed under union and disjoint shuffle. -/
theorem thmClosureNrNFAwtl :
    (∀ {α : Type*} {L₁ L₂ : Language α}, InNrNFAwtl L₁ → InNrNFAwtl L₂ → InNrNFAwtl (L₁ + L₂)) ∧
    (∀ {α β : Type*} {L₁ : Language α} {L₂ : Language β},
      InNrNFAwtl L₁ → InNrNFAwtl L₂ → InNrNFAwtl (disjointShuffle L₁ L₂)) :=
  ⟨fun h₁ h₂ => inNrNFAwtl_union h₁ h₂, fun h₁ h₂ => inNrNFAwtl_disjointShuffle h₁ h₂⟩

/-! ## Complementation for `NrDFAwtl` (`main.tex:1089-1113`) -/

/-- Complement `nrDFAwtl` `A^c` on `Option Q` (with `none` as the accepting sink `q_+`).
Sound when `A` is deterministic and has no infinite computations (guaranteed by Prop. 9). -/
noncomputable def NrNFAwtl.complementAuto {Q α : Type*} (A : NrNFAwtl Q α) :
    NrNFAwtl (Option Q) α where
  tau
    | none => Set.univ
    | some q => A.tau q
  init := Option.some '' A.init
  delta
    | none, _ => ∅
    | some q, a => by
      classical
      exact if a ∈ A.tau q then ∅
        else if (A.delta q a).Nonempty then Option.some '' A.delta q a else {none}
  deltaEnd
    | none => .accept
    | some q => by
      classical
      exact match A.deltaEnd q with
        | .accept => .cont ∅
        | .cont S => if S.Nonempty then .cont (Option.some '' S) else .cont {none}
  translucent_delta q a ha := by
    cases q with
    | none => rfl
    | some q => simp [ha]

/-- `A.complementAuto` preserves determinism. -/
theorem NrNFAwtl.complementAuto_isDet {Q α : Type*} {A : NrNFAwtl Q α} (hdet : A.IsDet) :
    A.complementAuto.IsDet := by
  classical
  rw [NrNFAwtl.isDet_iff] at hdet ⊢
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨some q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact congrArg Option.some (huniq q hq)
  · intro q a x hx y hy
    cases q with
    | none => exact hx.elim
    | some q =>
      simp only [complementAuto] at hx hy
      split_ifs at hx hy
      · exact hx.elim
      · rcases hx with ⟨r₁, hr₁, rfl⟩
        rcases hy with ⟨r₂, hr₂, rfl⟩
        exact congrArg Option.some (hdet.2.1 q a hr₁ hr₂)
      · exact hx.trans hy.symm
  · intro q S hEnd x hx y hy
    cases q with
    | none => simp [complementAuto] at hEnd
    | some q =>
      simp only [complementAuto] at hEnd
      cases hA : A.deltaEnd q with
      | accept =>
        rw [hA] at hEnd; cases hEnd; exact hx.elim
      | cont S₀ =>
        simp only [hA] at hEnd
        split_ifs at hEnd
        · cases hEnd
          rcases hx with ⟨r₁, hr₁, rfl⟩
          rcases hy with ⟨r₂, hr₂, rfl⟩
          exact congrArg Option.some (hdet.2.2 q S₀ hA hr₁ hr₂)
        · cases hEnd
          exact hx.trans hy.symm

/-- Every running configuration of any `NrNFAwtl` has at least one outgoing `Step`. -/
private theorem exists_step_of_running {Q α : Type*} (A : NrNFAwtl Q α)
    (x : List α) (q : Q) (u : List α) : ∃ c', A.Step (.running x q u) c' := by
  classical
  rcases NFAwtl.exists_all_or_split (A.tau q) u with hall | ⟨u₁, a, v, rfl, hu₁, ha⟩
  · cases hEnd : A.deltaEnd q with
    | accept => exact ⟨.accept, .acceptEnd hall hEnd⟩
    | cont S =>
      by_cases hne : S.Nonempty
      · obtain ⟨q', hq'⟩ := hne
        exact ⟨.running [] q' (x ++ u), .restart hall hEnd hq'⟩
      · exact ⟨.reject, .rejectEnd hall (by rwa [Set.not_nonempty_iff_eq_empty.mp hne] at hEnd)⟩
  · by_cases hne : (A.delta q a).Nonempty
    · obtain ⟨q', hq'⟩ := hne
      exact ⟨.running (x ++ u₁) q' v, .read hu₁ ha hq'⟩
    · exact ⟨.reject, .rejectLetter hu₁ ha (Set.not_nonempty_iff_eq_empty.mp hne)⟩

/-- Under `NoInfiniteComp`, every configuration reaches `.accept` or `.reject`. -/
private theorem reaches_accept_or_reject {Q α : Type*} {A : NrNFAwtl Q α}
    (hno : A.NoInfiniteComp) (c : Config Q α) : A.Steps c .accept ∨ A.Steps c .reject := by
  classical
  by_contra hnot
  have hnext : ∀ c' : Config Q α, ¬ (A.Steps c' .accept ∨ A.Steps c' .reject) →
      ∃ c'', A.Step c' c'' ∧ ¬ (A.Steps c'' .accept ∨ A.Steps c'' .reject) := by
    intro c' hc'
    cases c' with
    | accept => exact False.elim (hc' (Or.inl .refl))
    | reject => exact False.elim (hc' (Or.inr .refl))
    | running x q u =>
      obtain ⟨c'', hstep⟩ := exists_step_of_running A x q u
      refine ⟨c'', hstep, fun h => hc' ?_⟩
      rcases h with ha | hr
      · exact Or.inl (.head hstep ha)
      · exact Or.inr (.head hstep hr)
  let nextFn : { c' : Config Q α // ¬ (A.Steps c' .accept ∨ A.Steps c' .reject) } →
      { c' : Config Q α // ¬ (A.Steps c' .accept ∨ A.Steps c' .reject) } :=
    fun ⟨c', hc'⟩ => ⟨Classical.choose (hnext c' hc'), (Classical.choose_spec (hnext c' hc')).2⟩
  let seq : ℕ → { c' : Config Q α // ¬ (A.Steps c' .accept ∨ A.Steps c' .reject) } :=
    fun n => Nat.rec ⟨c, hnot⟩ (fun _ cur => nextFn cur) n
  apply NrNFAwtl.noInfiniteComp_iff.mp hno
  refine ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (Classical.choose_spec (hnext (seq n).1 (seq n).2)).1

/-- Language of `A.complementAuto` when `A` is deterministic and has no infinite computations. -/
theorem NrNFAwtl.complementAuto_language {Q α : Type*} {A : NrNFAwtl Q α}
    (hdet : A.IsDet) (hno : A.NoInfiniteComp) :
    A.complementAuto.language = A.languageᶜ := by
  classical
  have hsim_acc : ∀ c, A.Steps c .accept → ∀ x q u, c = .running x q u →
      A.complementAuto.Steps (.running x (some q) u) .reject := by
    intro c hsteps x q u hc; subst hc
    refine nr_steps_accept_ind
      (P := fun x' q' u' => A.complementAuto.Steps (.running x' (some q') u') .reject)
      ?_ ?_ ?_ hsteps
    · rintro x' u₁ v q' r a hu ha hr ih
      have hne : (A.delta q' a).Nonempty := ⟨r, hr⟩
      have hstep' : A.complementAuto.Step (.running x' (some q') (u₁ ++ a :: v))
          (.running (x' ++ u₁) (some r) v) :=
        .read hu ha (by simpa [complementAuto, ha, hne] using hr)
      exact .head hstep' ih
    · rintro x' u' q' r S hw hEnd hr ih
      have hne : S.Nonempty := ⟨r, hr⟩
      have hstep' : A.complementAuto.Step (.running x' (some q') u')
          (.running [] (some r) (x' ++ u')) :=
        .restart hw (S := Option.some '' S) (by simp [complementAuto, hEnd, hne]) ⟨r, hr, rfl⟩
      exact .head hstep' ih
    · rintro x' u' q' hw hEnd
      exact .head (.rejectEnd hw (by simp [complementAuto, hEnd])) .refl
  have hsim_rej : ∀ c, A.Steps c .reject → ∀ x q u, c = .running x q u →
      A.complementAuto.Steps (.running x (some q) u) .accept := by
    intro c hsteps
    induction hsteps using Relation.ReflTransGen.head_induction_on with
    | refl => intro x q u hc; cases hc
    | head hstep hrest ih =>
      intro x q u hc; subst hc
      rcases hstep.cases_running with
        ⟨q', u₁, v, a, rfl, hu, ha, hq', rfl⟩ |
        ⟨u₁, v, a, rfl, hu, ha, hδ, rfl⟩ |
        ⟨q', S, hw, hEnd, hq', rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨hw, hEnd, rfl⟩
      · have hne : (A.delta q a).Nonempty := ⟨q', hq'⟩
        have hstep' : A.complementAuto.Step (.running x (some q) (u₁ ++ a :: v))
            (.running (x ++ u₁) (some q') v) :=
          .read hu ha (by simpa [complementAuto, ha, hne] using hq')
        exact .head hstep' (ih _ _ _ rfl)
      · have hstep1 : A.complementAuto.Step (.running x (some q) (u₁ ++ a :: v))
            (.running (x ++ u₁) none v) :=
          .read hu ha (by simp [complementAuto, ha, hδ])
        exact .head hstep1 (.head (.acceptEnd (by simp [complementAuto]) rfl) .refl)
      · have hne : S.Nonempty := ⟨q', hq'⟩
        have hstep' : A.complementAuto.Step (.running x (some q) u)
            (.running [] (some q') (x ++ u)) :=
          .restart hw (S := Option.some '' S) (by simp [complementAuto, hEnd, hne]) ⟨q', hq', rfl⟩
        exact .head hstep' (ih _ _ _ rfl)
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (not_step_accept hbad)
      · have hstep1 : A.complementAuto.Step (.running x (some q) u)
            (.running [] none (x ++ u)) :=
          .restart hw (S := {none}) (by simp [complementAuto, hEnd]) rfl
        exact .head hstep1 (.head (.acceptEnd (by simp [complementAuto]) rfl) .refl)
  obtain ⟨q₀, hq₀, huniq⟩ := (NrNFAwtl.isDet_iff.mp hdet).1
  ext w
  change w ∈ A.complementAuto.language ↔ ¬ w ∈ A.language
  simp only [mem_language_iff, accepts_iff]
  constructor
  · rintro ⟨_, ⟨q₁, hq₁, rfl⟩, hacc_c⟩ ⟨q₂, hq₂, hacc_A⟩
    have hq1_eq : q₁ = q₀ := huniq q₁ hq₁
    have hq2_eq : q₂ = q₀ := huniq q₂ hq₂
    subst q₁; subst q₂
    have hrej_c := hsim_acc _ hacc_A [] q₀ w rfl
    have hcontra := hrej_c.det_to_halting (complementAuto_isDet hdet) hacc_c
      (fun _ => not_step_accept)
    cases hcontra using Relation.ReflTransGen.head_induction_on with
    | head hbad _ => exact not_step_reject hbad
  · intro hnot
    rcases reaches_accept_or_reject hno (.running [] q₀ w) with hacc_A | hrej_A
    · exact False.elim (hnot ⟨q₀, hq₀, hacc_A⟩)
    · exact ⟨some q₀, ⟨q₀, hq₀, rfl⟩, hsim_rej _ hrej_A [] q₀ w rfl⟩

/-- `L(nrDFAwtl)` is closed under complementation (`main.tex:1089-1113`). -/
theorem inNrDFAwtl_compl {α : Type*} {L : Language α} (h : InNrDFAwtl L) :
    InNrDFAwtl Lᶜ := by
  obtain ⟨Q₀, _, A₀, hdet₀, rfl⟩ := inNrDFAwtl_iff.mp h
  obtain ⟨Q, _, A, hlang, hno, _, hdet_imp⟩ := lemNFnrNFAwtl A₀
  have hdet := hdet_imp hdet₀
  rw [← hlang, ← NrNFAwtl.complementAuto_language hdet hno]
  exact inNrDFAwtl_of_finite A.complementAuto (NrNFAwtl.complementAuto_isDet hdet)


end Papers.arxiv_2208_14729
