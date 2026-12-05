module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.Syntax

/-!
# Path Semantics for Attack Trees

Formalization of Section 4.2 of Brihaye, Pinchinat, and Terefenko (`arXiv:2209.10322`):

* Paths `Π_S` of a transition system (`TransitionSystem.IsPath`, `TransitionSystem.paths`).
* Synchronised concatenation `P₁ · P₂` (`syncConcat`, `syncConcatSet`) and its associativity.
* Merge `P₁ △ P₂` (`mergeSet`) and its commutativity, associativity (Section 4.2), and
  iterated characterization (`mem_foldl_mergeSet_iff`).
* Inductive path semantics `Paths_S(τ)` (`pathSemantics`, Definition `Def:semwords`) and
  game-arena path semantics `Paths_G(τ)` (`arenaPathSemantics`), together with
  prefix-prepending closure (`mem_pathSemantics_cons`, `mem_pathSemantics_append_left`, used in
  Section 5 for Theorem `Thm:polytimemem`) and the simultaneity property.
-/

public section

namespace Papers.arxiv_2209_10322

universe u v v₁ v₂ w

/-! ### Paths, synchronised concatenation, and merge -/

namespace TransitionSystem

variable {S : Type u} {PropVar : Type v}

/-- A finite non-empty sequence `s₀ … sₙ` is a path in `ts` (`π ∈ Π_S`) iff every adjacent pair
belongs to `ts.trans` (Section 4.2). -/
@[expose]
def IsPath (ts : TransitionSystem S PropVar) (π : List S) : Prop :=
  IsStepChain ts.trans π

/-- Semantic characterization of `TransitionSystem.IsPath`. -/
theorem isPath_iff (ts : TransitionSystem S PropVar) {π : List S} :
    ts.IsPath π ↔ IsStepChain ts.trans π := Iff.rfl

/-- The set `Π_S` of all paths in `ts`. -/
@[expose]
def paths (ts : TransitionSystem S PropVar) : Set (List S) :=
  {π | ts.IsPath π}

end TransitionSystem

section PathOps

variable {S : Type u}

/-- Synchronised concatenation `π₁ · π₂` of two paths when `last(π₁) = head(π₂)`
(Section 4.2, Definition 4.3). -/
@[expose]
def syncConcat (π₁ π₂ : List S) [DecidableEq S] : Option (List S) :=
  match π₁.reverse, π₂ with
  | s :: revInit, s' :: tail => if s = s' then some (revInit.reverse ++ s :: tail) else none
  | _, _ => none

/-- Synchronised concatenation lifted to sets of paths:
`P₁ · P₂ = {π₁ · π₂ | π₁ ∈ P₁, π₂ ∈ P₂, last(π₁) = head(π₂)}` (Section 4.2). -/
@[expose]
def syncConcatSet (P₁ P₂ : Set (List S)) : Set (List S) :=
  {π | ∃ (u : List S) (s : S) (v : List S),
    (u ++ [s]) ∈ P₁ ∧ (s :: v) ∈ P₂ ∧ π = u ++ s :: v}

/-- Characterization of `syncConcatSet` via `syncConcat`. -/
theorem mem_syncConcatSet_iff_syncConcat [DecidableEq S] {P₁ P₂ : Set (List S)} {π : List S} :
    π ∈ syncConcatSet P₁ P₂ ↔ ∃ π₁ ∈ P₁, ∃ π₂ ∈ P₂, syncConcat π₁ π₂ = some π := by
  constructor
  · rintro ⟨u, s, v, h₁, h₂, rfl⟩
    refine ⟨u ++ [s], h₁, s :: v, h₂, ?_⟩
    simp [syncConcat]
  · rintro ⟨π₁, h₁, π₂, h₂, hcat⟩
    unfold syncConcat at hcat
    cases hrev : π₁.reverse with
    | nil => simp [hrev] at hcat
    | cons s revInit =>
      cases π₂ with
      | nil => simp [hrev] at hcat
      | cons s' tail =>
        simp only [hrev] at hcat
        split_ifs at hcat with hs
        subst hs
        injection hcat with hπ
        have hπ₁ : π₁ = revInit.reverse ++ [s] := by
          have := congrArg List.reverse hrev
          simpa using this
        exact ⟨revInit.reverse, s, tail, hπ₁ ▸ h₁, h₂, hπ.symm⟩

/-- Synchronised concatenation on path sets is associative. -/
theorem syncConcatSet_assoc (P₁ P₂ P₃ : Set (List S)) :
    syncConcatSet (syncConcatSet P₁ P₂) P₃ = syncConcatSet P₁ (syncConcatSet P₂ P₃) := by
  ext π
  constructor
  · rintro ⟨u₁₂, s₂, v₃, ⟨u₁, s₁, v₂, h₁, h₂, hu₁₂⟩, h₃, rfl⟩
    cases hv₂ : v₂.reverse with
    | nil =>
      have hv₂_nil : v₂ = [] := by simpa using congrArg List.reverse hv₂
      subst hv₂_nil
      have hlast := List.append_inj_right' hu₁₂ rfl
      have hinit := List.append_inj_left' hu₁₂ rfl
      subst hinit
      injection hlast with hs
      subst hs
      exact ⟨u₁₂, s₂, v₃, h₁, ⟨[], s₂, v₃, h₂, h₃, rfl⟩, rfl⟩
    | cons t revMid =>
      have hv₂_eq : v₂ = revMid.reverse ++ [t] := by
        simpa using congrArg List.reverse hv₂
      subst hv₂_eq
      have hu₁₂' : u₁₂ ++ [s₂] = (u₁ ++ s₁ :: revMid.reverse) ++ [t] := by
        simpa [List.append_assoc] using hu₁₂
      have hlast := List.append_inj_right' hu₁₂' rfl
      have hinit := List.append_inj_left' hu₁₂' rfl
      injection hlast with hs
      subst hs hinit
      refine ⟨u₁, s₁, revMid.reverse ++ s₂ :: v₃, h₁,
        ⟨s₁ :: revMid.reverse, s₂, v₃, h₂, h₃, by simp⟩, by simp [List.append_assoc]⟩
  · rintro ⟨u₁, s₁, v₂₃, h₁, ⟨u₂, s₂, v₃, h₂, h₃, hv₂₃⟩, rfl⟩
    cases u₂ with
    | nil =>
      simp only [List.nil_append] at hv₂₃
      injection hv₂₃ with hs hv
      subst hs hv
      exact ⟨u₁, s₁, v₂₃, ⟨u₁, s₁, [], h₁, h₂, by simp⟩, h₃, rfl⟩
    | cons t mid =>
      simp only [List.cons_append] at hv₂₃
      injection hv₂₃ with hs hv
      subst hs hv
      refine ⟨u₁ ++ s₁ :: mid, s₂, v₃, ⟨u₁, s₁, mid ++ [s₂], h₁, h₂, by simp [List.append_assoc]⟩,
        h₃, by simp [List.append_assoc]⟩

/-- Synchronised concatenation preserves `IsStepChain`. -/
theorem syncConcatSet_subset_isStepChain {R : S → S → Prop} {P₁ P₂ : Set (List S)}
    (h₁ : ∀ π ∈ P₁, IsStepChain R π) (h₂ : ∀ π ∈ P₂, IsStepChain R π) :
    ∀ π ∈ syncConcatSet P₁ P₂, IsStepChain R π := by
  rintro π ⟨u, s, v, hu, hv, rfl⟩
  have hc₁ := h₁ _ hu
  have hc₂ := h₂ _ hv
  rw [IsStepChain.iff_forall_getElem] at hc₁ hc₂ ⊢
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases hiu : i + 1 ≤ u.length
  · have hi₁ : i + 1 < (u ++ [s]).length := by simp; omega
    have hstep := hc₁.2 i hi₁
    by_cases hilt : i + 1 < u.length
    · simpa [List.getElem_append_left (by omega : i < u.length),
        List.getElem_append_left hilt] using hstep
    · have hieq : i + 1 = u.length := by omega
      have hleft : (u ++ [s])[i]'(by omega) = (u ++ s :: v)[i]'(by omega) := by
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have hright : (u ++ [s])[i + 1]'hi₁ = (u ++ s :: v)[i + 1]'hi := by
        simp [hieq]
      rwa [hleft, hright] at hstep
  · have hge : u.length ≤ i := by omega
    have hi₂ : (i - u.length) + 1 < (s :: v).length := by simp at hi ⊢; omega
    have hstep := hc₂.2 (i - u.length) hi₂
    have hleft : (u ++ s :: v)[i]'(by omega) = (s :: v)[i - u.length]'(by omega) :=
      List.getElem_append_right hge
    have hright : (u ++ s :: v)[i + 1]'hi = (s :: v)[i - u.length + 1]'hi₂ := by
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    rwa [hleft, hright]

/-- The merge `P₁ △ P₂` of two sets of paths (Section 4.2, Definition 4.4). -/
@[expose]
def mergeSet (P₁ P₂ : Set (List S)) : Set (List S) :=
  {π | (π ∈ P₁ ∧ ∃ π₂ ∈ P₂, π₂ <+: π) ∨ (π ∈ P₂ ∧ ∃ π₁ ∈ P₁, π₁ <+: π)}

/-- Symmetric characterization of membership in `mergeSet P₁ P₂`. -/
theorem mem_mergeSet_iff {P₁ P₂ : Set (List S)} {π : List S} :
    π ∈ mergeSet P₁ P₂ ↔
      (π ∈ P₁ ∨ π ∈ P₂) ∧ (∃ π₁ ∈ P₁, π₁ <+: π) ∧ (∃ π₂ ∈ P₂, π₂ <+: π) := by
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₂, h₁⟩)
    · exact ⟨.inl h₁, ⟨π, h₁, List.prefix_rfl⟩, h₂⟩
    · exact ⟨.inr h₂, h₁, ⟨π, h₂, List.prefix_rfl⟩⟩
  · rintro ⟨h₁ | h₂, hp₁, hp₂⟩
    · exact .inl ⟨h₁, hp₂⟩
    · exact .inr ⟨h₂, hp₁⟩

/-- The merge operator is commutative. -/
theorem mergeSet_comm (P₁ P₂ : Set (List S)) : mergeSet P₁ P₂ = mergeSet P₂ P₁ := by
  ext π
  simp only [mergeSet, Set.mem_ofPred_eq, or_comm]

/-- Any two prefixes of the same list are comparable under the prefix order. -/
theorem prefix_total_of_prefix {u v w : List S} (hu : u <+: w) (hv : v <+: w) :
    u <+: v ∨ v <+: u := by
  by_cases hlen : u.length ≤ v.length
  · left
    obtain ⟨t₁, rfl⟩ := hu
    obtain ⟨t₂, heq⟩ := hv
    have htake := congrArg (List.take v.length) heq
    rw [List.take_left] at htake
    rw [htake, List.take_append, List.take_of_length_le hlen]
    exact List.prefix_append _ _
  · right
    have hlen' : v.length ≤ u.length := by omega
    obtain ⟨t₁, heq⟩ := hu
    obtain ⟨t₂, rfl⟩ := hv
    have htake := congrArg (List.take u.length) heq
    rw [List.take_left] at htake
    rw [htake, List.take_append, List.take_of_length_le hlen']
    exact List.prefix_append _ _

/-- The merge operator is associative (Section 4.2, remark after Definition 4.4). -/
theorem mergeSet_assoc (P₁ P₂ P₃ : Set (List S)) :
    mergeSet (mergeSet P₁ P₂) P₃ = mergeSet P₁ (mergeSet P₂ P₃) := by
  ext π
  simp only [mem_mergeSet_iff]
  constructor
  · rintro ⟨(⟨h₁ | h₂, _, _⟩ | h₃), ⟨π₁₂, hπ₁₂, hpref₁₂⟩, ⟨π₃, hπ₃, hpref₃⟩⟩
    · obtain ⟨_, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩ := hπ₁₂
      refine ⟨.inl h₁, ⟨π₁, hπ₁, hp₁.trans hpref₁₂⟩, ?_⟩
      rcases prefix_total_of_prefix (hp₂.trans hpref₁₂) hpref₃ with h23 | h32
      · exact ⟨π₃, ⟨.inr hπ₃, ⟨π₂, hπ₂, h23⟩, ⟨π₃, hπ₃, List.prefix_rfl⟩⟩, hpref₃⟩
      · exact ⟨π₂, ⟨.inl hπ₂, ⟨π₂, hπ₂, List.prefix_rfl⟩, ⟨π₃, hπ₃, h32⟩⟩, hp₂.trans hpref₁₂⟩
    · obtain ⟨_, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩ := hπ₁₂
      refine ⟨.inr ⟨.inl h₂, ⟨π, h₂, List.prefix_rfl⟩, ⟨π₃, hπ₃, hpref₃⟩⟩,
        ⟨π₁, hπ₁, hp₁.trans hpref₁₂⟩, ?_⟩
      exact ⟨π, ⟨.inl h₂, ⟨π, h₂, List.prefix_rfl⟩, ⟨π₃, hπ₃, hpref₃⟩⟩, List.prefix_rfl⟩
    · obtain ⟨_, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩ := hπ₁₂
      refine ⟨.inr ⟨.inr h₃, ⟨π₂, hπ₂, hp₂.trans hpref₁₂⟩, ⟨π, h₃, List.prefix_rfl⟩⟩,
        ⟨π₁, hπ₁, hp₁.trans hpref₁₂⟩, ?_⟩
      exact ⟨π, ⟨.inr h₃, ⟨π₂, hπ₂, hp₂.trans hpref₁₂⟩, ⟨π, h₃, List.prefix_rfl⟩⟩, List.prefix_rfl⟩
  · rintro ⟨(h₁ | ⟨h₂ | h₃, _, _⟩), ⟨π₁, hπ₁, hpref₁⟩, ⟨π₂₃, hπ₂₃, hpref₂₃⟩⟩
    · obtain ⟨_, ⟨π₂, hπ₂, hp₂⟩, ⟨π₃, hπ₃, hp₃⟩⟩ := hπ₂₃
      refine ⟨.inl ⟨.inl h₁, ⟨π, h₁, List.prefix_rfl⟩, ⟨π₂, hπ₂, hp₂.trans hpref₂₃⟩⟩,
        ?_, ⟨π₃, hπ₃, hp₃.trans hpref₂₃⟩⟩
      exact ⟨π, ⟨.inl h₁, ⟨π, h₁, List.prefix_rfl⟩, ⟨π₂, hπ₂, hp₂.trans hpref₂₃⟩⟩, List.prefix_rfl⟩
    · obtain ⟨_, ⟨π₂, hπ₂, hp₂⟩, ⟨π₃, hπ₃, hp₃⟩⟩ := hπ₂₃
      refine ⟨.inl ⟨.inr h₂, ⟨π₁, hπ₁, hpref₁⟩, ⟨π, h₂, List.prefix_rfl⟩⟩,
        ?_, ⟨π₃, hπ₃, hp₃.trans hpref₂₃⟩⟩
      exact ⟨π, ⟨.inr h₂, ⟨π₁, hπ₁, hpref₁⟩, ⟨π, h₂, List.prefix_rfl⟩⟩, List.prefix_rfl⟩
    · obtain ⟨_, ⟨π₂, hπ₂, hp₂⟩, ⟨π₃, hπ₃, hp₃⟩⟩ := hπ₂₃
      refine ⟨.inr h₃, ?_, ⟨π₃, hπ₃, hp₃.trans hpref₂₃⟩⟩
      rcases prefix_total_of_prefix hpref₁ (hp₂.trans hpref₂₃) with h12 | h21
      · exact ⟨π₂, ⟨.inr hπ₂, ⟨π₁, hπ₁, h12⟩, ⟨π₂, hπ₂, List.prefix_rfl⟩⟩, hp₂.trans hpref₂₃⟩
      · exact ⟨π₁, ⟨.inl hπ₁, ⟨π₁, hπ₁, List.prefix_rfl⟩, ⟨π₂, hπ₂, h21⟩⟩, hpref₁⟩

/-- Iterated `mergeSet` characterization over any non-empty list of path sets. -/
theorem mem_foldl_mergeSet_iff (hd : Set (List S)) (tl : List (Set (List S))) {π : List S} :
    π ∈ tl.foldl mergeSet hd ↔
      (∃ P ∈ hd :: tl, π ∈ P) ∧ ∀ P ∈ hd :: tl, ∃ π' ∈ P, π' <+: π := by
  induction tl generalizing hd with
  | nil =>
    simp only [List.foldl_nil, List.mem_singleton, exists_eq_left, forall_eq]
    exact ⟨fun h => ⟨h, π, h, List.prefix_rfl⟩, fun h => h.1⟩
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨⟨P, hP, hmem⟩, hall⟩
      rcases List.mem_cons.mp hP with rfl | hxs
      · obtain ⟨h₁ | h₂, hp₁, hp₂⟩ := mem_mergeSet_iff.mp hmem
        · refine ⟨⟨hd, List.mem_cons_self .., h₁⟩, fun Q hQ => ?_⟩
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact hp₁
          · rcases List.mem_cons.mp hQ' with rfl | hQ''
            · exact hp₂
            · exact hall Q (List.mem_cons_of_mem _ hQ'')
        · refine ⟨⟨x, List.mem_cons_of_mem _ (List.mem_cons_self ..), h₂⟩, fun Q hQ => ?_⟩
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact hp₁
          · rcases List.mem_cons.mp hQ' with rfl | hQ''
            · exact hp₂
            · exact hall Q (List.mem_cons_of_mem _ hQ'')
      · obtain ⟨π', hπ', hpref⟩ := hall (mergeSet hd x) (List.mem_cons_self ..)
        obtain ⟨_, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩ := mem_mergeSet_iff.mp hπ'
        refine ⟨⟨P, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxs), hmem⟩, fun Q hQ => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact ⟨π₁, hπ₁, hp₁.trans hpref⟩
        · rcases List.mem_cons.mp hQ' with rfl | hQ''
          · exact ⟨π₂, hπ₂, hp₂.trans hpref⟩
          · exact hall Q (List.mem_cons_of_mem _ hQ'')
    · rintro ⟨⟨P, hP, hmem⟩, hall⟩
      obtain ⟨π₁, hπ₁, hp₁⟩ := hall hd (List.mem_cons_self ..)
      obtain ⟨π₂, hπ₂, hp₂⟩ := hall x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hmerge_pref : ∃ π' ∈ mergeSet hd x, π' <+: π := by
        rcases prefix_total_of_prefix hp₁ hp₂ with h12 | h21
        · exact ⟨π₂, mem_mergeSet_iff.mpr ⟨.inr hπ₂, ⟨π₁, hπ₁, h12⟩, ⟨π₂, hπ₂, List.prefix_rfl⟩⟩,
            hp₂⟩
        · exact ⟨π₁, mem_mergeSet_iff.mpr ⟨.inl hπ₁, ⟨π₁, hπ₁, List.prefix_rfl⟩, ⟨π₂, hπ₂, h21⟩⟩,
            hp₁⟩
      have hall' : ∀ Q ∈ mergeSet hd x :: xs, ∃ π' ∈ Q, π' <+: π := by
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hmerge_pref
        · exact hall Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ'))
      refine ⟨?_, hall'⟩
      rcases List.mem_cons.mp hP with hPhd | hP'
      · subst hPhd
        exact ⟨mergeSet P x, List.mem_cons_self ..,
          mem_mergeSet_iff.mpr ⟨.inl hmem, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩⟩
      · rcases List.mem_cons.mp hP' with hPx | hP''
        · subst hPx
          exact ⟨mergeSet hd P, List.mem_cons_self ..,
            mem_mergeSet_iff.mpr ⟨.inr hmem, ⟨π₁, hπ₁, hp₁⟩, ⟨π₂, hπ₂, hp₂⟩⟩⟩
        · exact ⟨P, List.mem_cons_of_mem _ hP'', hmem⟩

end PathOps

/-! ### Path semantics of attack trees (Definition `Def:semwords`) -/

section PathSemantics

variable {S : Type u} {PropVar : Type v}

/-- Inductive path semantics `Paths_S(τ)` of an attack tree `τ` over transition system `ts`
(Definition `Def:semwords`, Section 4.2). -/
@[expose]
def pathSemantics (ts : TransitionSystem S PropVar) : AttackTree PropVar → Set (List S)
  | .leaf φ => {π | ∃ h : ts.IsPath π, ts.Satisfies (π.getLast h.ne_nil) φ}
  | .node .or head tail =>
      pathSemanticsOrList ts (pathSemantics ts head) tail
  | .node .sand head tail =>
      pathSemanticsSandList ts (pathSemantics ts head) tail
  | .node .and head tail =>
      pathSemanticsAndList ts (pathSemantics ts head) tail
where
  /-- Left fold of set union over remaining children of an `OR` node. -/
  pathSemanticsOrList (ts : TransitionSystem S PropVar) (acc : Set (List S)) :
      List (AttackTree PropVar) → Set (List S)
    | [] => acc
    | t :: ts' => pathSemanticsOrList ts (acc ∪ pathSemantics ts t) ts'
  /-- Left fold of synchronised concatenation over remaining children of a `SAND` node. -/
  pathSemanticsSandList (ts : TransitionSystem S PropVar) (acc : Set (List S)) :
      List (AttackTree PropVar) → Set (List S)
    | [] => acc
    | t :: ts' => pathSemanticsSandList ts (syncConcatSet acc (pathSemantics ts t)) ts'
  /-- Left fold of merge over remaining children of an `AND` node. -/
  pathSemanticsAndList (ts : TransitionSystem S PropVar) (acc : Set (List S)) :
      List (AttackTree PropVar) → Set (List S)
    | [] => acc
    | t :: ts' => pathSemanticsAndList ts (mergeSet acc (pathSemantics ts t)) ts'

/-- `pathSemanticsOrList` equals `List.foldl (· ∪ ·)`. -/
theorem pathSemanticsOrList_eq_foldl (ts : TransitionSystem S PropVar)
    (acc : Set (List S)) (tl : List (AttackTree PropVar)) :
    pathSemantics.pathSemanticsOrList ts acc tl =
      (tl.map (pathSemantics ts)).foldl (· ∪ ·) acc := by
  induction tl generalizing acc with
  | nil => rfl
  | cons t tl ih => exact ih (acc ∪ pathSemantics ts t)

/-- `pathSemanticsSandList` equals `List.foldl syncConcatSet`. -/
theorem pathSemanticsSandList_eq_foldl (ts : TransitionSystem S PropVar)
    (acc : Set (List S)) (tl : List (AttackTree PropVar)) :
    pathSemantics.pathSemanticsSandList ts acc tl =
      (tl.map (pathSemantics ts)).foldl syncConcatSet acc := by
  induction tl generalizing acc with
  | nil => rfl
  | cons t tl ih => exact ih (syncConcatSet acc (pathSemantics ts t))

/-- `pathSemanticsAndList` equals `List.foldl mergeSet`. -/
theorem pathSemanticsAndList_eq_foldl (ts : TransitionSystem S PropVar)
    (acc : Set (List S)) (tl : List (AttackTree PropVar)) :
    pathSemantics.pathSemanticsAndList ts acc tl =
      (tl.map (pathSemantics ts)).foldl mergeSet acc := by
  induction tl generalizing acc with
  | nil => rfl
  | cons t tl ih => exact ih (mergeSet acc (pathSemantics ts t))

/-- Path semantics of a leaf formula `φ`. -/
theorem mem_pathSemantics_leaf (ts : TransitionSystem S PropVar) (φ : BoolFormula PropVar)
    {π : List S} :
    π ∈ pathSemantics ts (.leaf φ) ↔
      ∃ h : ts.IsPath π, ts.Satisfies (π.getLast h.ne_nil) φ :=
  Iff.rfl

/-- Path semantics of an `OR` node is the union of the semantics of its children. -/
theorem mem_pathSemantics_or (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) {π : List S} :
    π ∈ pathSemantics ts (.node .or head tail) ↔
      ∃ t ∈ head :: tail, π ∈ pathSemantics ts t := by
  rw [pathSemantics, pathSemanticsOrList_eq_foldl]
  have hfold : ∀ (acc : Set (List S)) (ls : List (Set (List S))),
      π ∈ ls.foldl (· ∪ ·) acc ↔ π ∈ acc ∨ ∃ P ∈ ls, π ∈ P := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Set.mem_union, List.mem_cons, exists_eq_or_imp, or_assoc]
  rw [hfold]
  simp only [List.mem_map, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro (h | ⟨_, ⟨t, ht, rfl⟩, h⟩)
    · exact .inl h
    · exact .inr ⟨t, ht, h⟩
  · rintro (h | ⟨t, ht, h⟩)
    · exact .inl h
    · exact .inr ⟨pathSemantics ts t, ⟨t, ht, rfl⟩, h⟩

/-- Path semantics of an `AND` node is the iterated merge of its children. -/
theorem pathSemantics_and_eq_foldl (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) :
    pathSemantics ts (.node .and head tail) =
      (tail.map (pathSemantics ts)).foldl mergeSet (pathSemantics ts head) := by
  rw [pathSemantics, pathSemanticsAndList_eq_foldl]

/-- Characterization of `AND` path semantics via prefixes. -/
theorem mem_pathSemantics_and (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) {π : List S} :
    π ∈ pathSemantics ts (.node .and head tail) ↔
      (∃ t ∈ head :: tail, π ∈ pathSemantics ts t) ∧
        ∀ t ∈ head :: tail, ∃ π' ∈ pathSemantics ts t, π' <+: π := by
  rw [pathSemantics_and_eq_foldl, mem_foldl_mergeSet_iff]
  constructor
  · rintro ⟨⟨P, hP, hmem⟩, hall⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rcases List.mem_cons.mp hP with rfl | htl
      · exact ⟨head, List.mem_cons_self .., hmem⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htl
        exact ⟨t, List.mem_cons_of_mem _ ht, hmem⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact hall _ (List.mem_cons_self ..)
      · exact hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht'))
  · rintro ⟨⟨t, ht, hmem⟩, hall⟩
    refine ⟨?_, fun P hP => ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨pathSemantics ts t, List.mem_cons_self .., hmem⟩
      · exact ⟨pathSemantics ts t, List.mem_cons_of_mem _ (List.mem_map_of_mem ht'), hmem⟩
    · rcases List.mem_cons.mp hP with rfl | htl
      · exact hall head (List.mem_cons_self ..)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htl
        exact hall t (List.mem_cons_of_mem _ ht)

/-- Path semantics of a `SAND` node is the iterated synchronised concatenation of its children. -/
theorem pathSemantics_sand_eq_foldl (ts : TransitionSystem S PropVar) (head : AttackTree PropVar)
    (tail : List (AttackTree PropVar)) :
    pathSemantics ts (.node .sand head tail) =
      (tail.map (pathSemantics ts)).foldl syncConcatSet (pathSemantics ts head) := by
  rw [pathSemantics, pathSemanticsSandList_eq_foldl]

/-- Left-associating `foldl syncConcatSet` over an explicit initial accumulator. -/
theorem foldl_syncConcatSet_assoc (A B : Set (List S)) (ls : List (Set (List S))) :
    ls.foldl syncConcatSet (syncConcatSet A B) = syncConcatSet A (ls.foldl syncConcatSet B) := by
  induction ls generalizing B with
  | nil => rfl
  | cons C ls ih =>
    rw [List.foldl_cons, List.foldl_cons, syncConcatSet_assoc, ih]

/-- Recursive decomposition of `SAND(head, t :: tail)` into `head · SAND(t, tail)`. -/
theorem pathSemantics_sand_cons (ts : TransitionSystem S PropVar)
    (head t : AttackTree PropVar) (tail : List (AttackTree PropVar)) :
    pathSemantics ts (.node .sand head (t :: tail)) =
      syncConcatSet (pathSemantics ts head) (pathSemantics ts (.node .sand t tail)) := by
  rw [pathSemantics_sand_eq_foldl, pathSemantics_sand_eq_foldl, List.map_cons, List.foldl_cons,
    foldl_syncConcatSet_assoc]

/-- Unary `SAND(head)` has the same path semantics as `head`. -/
theorem pathSemantics_sand_nil (ts : TransitionSystem S PropVar) (head : AttackTree PropVar) :
    pathSemantics ts (.node .sand head []) = pathSemantics ts head := rfl

/-- Unary `OR(head)` has the same path semantics as `head`. -/
theorem pathSemantics_or_nil (ts : TransitionSystem S PropVar) (head : AttackTree PropVar) :
    pathSemantics ts (.node .or head []) = pathSemantics ts head := rfl

/-- Unary `AND(head)` has the same path semantics as `head`. -/
theorem pathSemantics_and_nil (ts : TransitionSystem S PropVar) (head : AttackTree PropVar) :
    pathSemantics ts (.node .and head []) = pathSemantics ts head := rfl

/-- Binary `OR(τ₁, τ₂)` path semantics is `Paths(τ₁) ∪ Paths(τ₂)`. -/
theorem pathSemantics_or₂ (ts : TransitionSystem S PropVar) (τ₁ τ₂ : AttackTree PropVar) :
    pathSemantics ts (.or₂ τ₁ τ₂) = pathSemantics ts τ₁ ∪ pathSemantics ts τ₂ := rfl

/-- Binary `SAND(τ₁, τ₂)` path semantics is `Paths(τ₁) · Paths(τ₂)`. -/
theorem pathSemantics_sand₂ (ts : TransitionSystem S PropVar) (τ₁ τ₂ : AttackTree PropVar) :
    pathSemantics ts (.sand₂ τ₁ τ₂) = syncConcatSet (pathSemantics ts τ₁) (pathSemantics ts τ₂) :=
  rfl

/-- Binary `AND(τ₁, τ₂)` path semantics is `Paths(τ₁) △ Paths(τ₂)`. -/
theorem pathSemantics_and₂ (ts : TransitionSystem S PropVar) (τ₁ τ₂ : AttackTree PropVar) :
    pathSemantics ts (.and₂ τ₁ τ₂) = mergeSet (pathSemantics ts τ₁) (pathSemantics ts τ₂) := rfl

/-- Path semantics of an attack tree over a game arena `G`, defined via `G.toTransitionSystem`. -/
@[expose]
def arenaPathSemantics {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar) : Set (List Pos) :=
  pathSemantics G.toTransitionSystem τ

/-- Membership in `arenaPathSemantics G τ` coincides with `pathSemantics G.toTransitionSystem τ`. -/
theorem mem_arenaPathSemantics {Pos : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂} {PropVar : Type w}
    (G : GameArena Pos Act₁ Act₂ PropVar) (τ : AttackTree PropVar) {π : List Pos} :
    π ∈ arenaPathSemantics G τ ↔ π ∈ pathSemantics G.toTransitionSystem τ := Iff.rfl

/-- Every word in `Paths_S(τ)` is a valid path of `ts`. -/
theorem pathSemantics_subset_paths (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar) :
    pathSemantics ts τ ⊆ ts.paths := by
  induction τ using AttackTree.induction with
  | leaf φ =>
    rintro π ⟨h, -⟩
    exact h
  | node op head tail ihh iht =>
    cases op with
    | or =>
      intro π hπ
      obtain ⟨t, ht, hmem⟩ := (mem_pathSemantics_or ts head tail).mp hπ
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ihh hmem
      · exact iht t ht' hmem
    | and =>
      intro π hπ
      obtain ⟨⟨t, ht, hmem⟩, -⟩ := (mem_pathSemantics_and ts head tail).mp hπ
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ihh hmem
      · exact iht t ht' hmem
    | sand =>
      rw [pathSemantics_sand_eq_foldl]
      have hfold : ∀ (acc : Set (List S)) (ts' : List (AttackTree PropVar)),
          acc ⊆ ts.paths → (∀ t ∈ ts', pathSemantics ts t ⊆ ts.paths) →
          (ts'.map (pathSemantics ts)).foldl syncConcatSet acc ⊆ ts.paths := by
        intro acc ts' hacc hts'
        induction ts' generalizing acc with
        | nil => exact hacc
        | cons t tl ih =>
          rw [List.map_cons, List.foldl_cons]
          exact ih (syncConcatSet acc (pathSemantics ts t))
            (syncConcatSet_subset_isStepChain hacc (hts' t (List.mem_cons_self ..)))
            (fun u hu => hts' u (List.mem_cons_of_mem _ hu))
      exact hfold (pathSemantics ts head) tail ihh iht

/-- **Prefix-prepending closure** (Section 5, proof of Theorem `Thm:polytimemem`): prepending
any state `s` with a valid transition `(s, head(π)) ∈ δ` to a path `π ∈ Paths_S(τ)` preserves
membership in `Paths_S(τ)`. -/
theorem mem_pathSemantics_cons (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    {s : S} {π : List S} (hπ : π ∈ pathSemantics ts τ)
    (hstep : ts.trans s (π.head (pathSemantics_subset_paths ts τ hπ).ne_nil)) :
    (s :: π) ∈ pathSemantics ts τ := by
  induction τ using AttackTree.induction generalizing π with
  | leaf φ =>
    obtain ⟨hpath, hsat⟩ := hπ
    cases π with
    | nil => exact hpath.ne_nil rfl |>.elim
    | cons s₀ rest =>
      refine ⟨⟨hstep, hpath⟩, ?_⟩
      simpa using hsat
  | node op head tail ihh iht =>
    cases op with
    | or =>
      obtain ⟨t, ht, hmem⟩ := (mem_pathSemantics_or ts head tail).mp hπ
      rw [mem_pathSemantics_or]
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨t, List.mem_cons_self .., ihh hmem hstep⟩
      · exact ⟨t, List.mem_cons_of_mem _ ht', iht t ht' hmem hstep⟩
    | and =>
      obtain ⟨⟨t, ht, hmem⟩, hall⟩ := (mem_pathSemantics_and ts head tail).mp hπ
      rw [mem_pathSemantics_and]
      have hhead_eq : ∀ {π' : List S} (hπ' : π' ≠ []) (hpref : π' <+: π),
          π'.head hπ' =
            π.head (pathSemantics_subset_paths ts (.node .and head tail) hπ).ne_nil := by
        intro π' hπ' hpref
        cases π' with
        | nil => exact (hπ' rfl).elim
        | cons a as =>
          obtain ⟨r, hr⟩ := hpref
          cases π with
          | nil =>
            exact (pathSemantics_subset_paths ts (.node .and head tail) hπ).ne_nil rfl |>.elim
          | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at hr
            exact hr.1
      refine ⟨?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨t, List.mem_cons_self .., ihh hmem hstep⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht', iht t ht' hmem hstep⟩
      · obtain ⟨π', hπ'mem, hpref⟩ := hall u hu
        have hstep' : ts.trans s (π'.head (pathSemantics_subset_paths ts u hπ'mem).ne_nil) := by
          rw [hhead_eq (pathSemantics_subset_paths ts u hπ'mem).ne_nil hpref]
          exact hstep
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨s :: π', ihh hπ'mem hstep', List.cons_prefix_cons.mpr ⟨rfl, hpref⟩⟩
        · exact ⟨s :: π', iht u hu' hπ'mem hstep', List.cons_prefix_cons.mpr ⟨rfl, hpref⟩⟩
    | sand =>
      cases tail with
      | nil => exact ihh hπ hstep
      | cons t tl =>
        rw [pathSemantics_sand_cons] at hπ ⊢
        obtain ⟨u, mid, v, hu, hv, rfl⟩ := hπ
        have hstep' :
            ts.trans s ((u ++ [mid]).head (pathSemantics_subset_paths ts head hu).ne_nil) := by
          cases u with
          | nil => simpa using hstep
          | cons a as => simpa using hstep
        refine ⟨s :: u, mid, v, ihh hu hstep', hv, rfl⟩

/-- Prepending any valid path `u ++ [s]` in front of `(s :: v) ∈ Paths_S(τ)` keeps the result
in `Paths_S(τ)`. -/
theorem mem_pathSemantics_append_left (ts : TransitionSystem S PropVar) (τ : AttackTree PropVar)
    {u : List S} {s : S} {v : List S}
    (hu : ts.IsPath (u ++ [s])) (hv : (s :: v) ∈ pathSemantics ts τ) :
    (u ++ s :: v) ∈ pathSemantics ts τ := by
  induction u with
  | nil => exact hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact mem_pathSemantics_cons ts τ hv hu.1
    | cons b bs =>
      have htail : (b :: bs ++ s :: v) ∈ pathSemantics ts τ := ih hu.2
      exact mem_pathSemantics_cons ts τ htail hu.1

/-- Simultaneity remark (Section 4.2, p. 6): if `s ⊨ φ₁` and `s ⊨ φ₂`, then the length-1 path
`[s]` belongs to both `Paths_S(SAND(φ₁, φ₂))` and `Paths_S(AND(φ₁, φ₂))`. -/
theorem singleton_mem_sand_and_of_satisfies (ts : TransitionSystem S PropVar)
    {s : S} {φ₁ φ₂ : BoolFormula PropVar}
    (h₁ : ts.Satisfies s φ₁) (h₂ : ts.Satisfies s φ₂) :
    [s] ∈ pathSemantics ts (.sand₂ (.leaf φ₁) (.leaf φ₂)) ∧
      [s] ∈ pathSemantics ts (.and₂ (.leaf φ₁) (.leaf φ₂)) := by
  have hs₁ : [s] ∈ pathSemantics ts (.leaf φ₁) := ⟨trivial, h₁⟩
  have hs₂ : [s] ∈ pathSemantics ts (.leaf φ₂) := ⟨trivial, h₂⟩
  exact ⟨⟨[], s, [], hs₁, hs₂, rfl⟩, Or.inl ⟨hs₁, [s], hs₂, List.prefix_rfl⟩⟩

end PathSemantics

end Papers.arxiv_2209_10322
