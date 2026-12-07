module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUnfold

/-!
# Markov States and Finite NFA Walk Summaries on the Horn-SROIQ Forest Model

This module builds the finite Markov-state abstraction (`MState`, `MStep`, `ReachableMState`) of
the forest unravelling `U = forestInterp T' s O' a₀ ha₀`, proves LCA-closure bounds (`lca`,
`lcaClosure_exists`), and defines the four finite inductive NFA walk summaries (`DownLoop`,
`SubToRoot`, `RootToSub`, `RootToRoot`), proving exact soundness and completeness with respect to
`RoleWalk U`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Finite Markov States of the Forest Unravelling -/

/-- Finite Markov state capturing everything relevant about a forest element's subtree. -/
inductive MState (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) where
  | root (q : NamedRoot T' s O')
  | anon (p : SatNode T'.concepts.length)
         (R : Finset (Fin T'.roles.length))
         (Y : Finset (Fin T'.concepts.length))

/-- Underlying `SatNode` of a Markov state. -/
@[expose] noncomputable def MState.node {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} :
    MState T' s O' → SatNode T'.concepts.length
  | .root q => q.rep
  | .anon _ _ Y => .anon Y

/-- Markov state of a forest element `x : UElem T' s O'`. -/
@[expose] noncomputable def mState {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : MState T' s O' :=
  match x.1 with
  | (q, []) => .root q
  | (q, (R, Y) :: rest) => .anon (rawNode (q, rest)) R Y

theorem mState_node {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : (mState x).node = x.node := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  cases l with
  | nil => rfl
  | cons hd rest => rcases hd with ⟨R, Y⟩; rfl

/-- Single parent-to-child Markov transition in the forest unravelling. -/
@[expose] def MStep (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    MState T' s O' → MState T' s O' → Prop
  | .root q, .anon p R Y =>
      p = q.rep ∧ IsMaxChild T' s O' q.rep R Y ∧ NotBlockedByNamed T' s O' q.rep R Y
  | .anon p R Y, .anon p' R' Y' =>
      p' = .anon Y ∧ IsMaxChild T' s O' (.anon Y) R' Y' ∧
      NotBlockedByNamed T' s O' (.anon Y) R' Y' ∧
      NotBlockedByParent T' s O' p R (.anon Y) R' Y'
  | _, .root _ => False

theorem validPath_step_iff_mStep {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') (R' : Finset (Fin T'.roles.length))
    (Y' : Finset (Fin T'.concepts.length)) :
    ValidPath T' s O' (x.1.1, (R', Y') :: x.1.2) ↔
      MStep T' s O' (mState x) (.anon x.node R' Y') := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  rw [validPath_step_iff]
  cases l with
  | nil => simp [mState, MStep, UElem.node_def, rawNode_eq1, hv]
  | cons hd rest => rcases hd with ⟨R, Y⟩; simp [mState, MStep, UElem.node_def, rawNode_eq2, hv]

theorem mStep_exists_child {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x : UElem T' s O'} {m₂ : MState T' s O'} (hs : MStep T' s O' (mState x) m₂) :
    ∃ (R' : Finset (Fin T'.roles.length)) (Y' : Finset (Fin T'.concepts.length))
      (hv : ValidPath T' s O' (x.1.1, (R', Y') :: x.1.2)),
      m₂ = .anon x.node R' Y' ∧
      mState ⟨(x.1.1, (R', Y') :: x.1.2), hv⟩ = m₂ := by
  cases m₂ with
  | root q =>
    rcases x with ⟨⟨q', l⟩, hv⟩
    cases l <;> simp [mState, MStep] at hs
  | anon p' R' Y' =>
    have hp : p' = x.node := by
      rcases x with ⟨⟨q', l⟩, hv⟩
      cases l with
      | nil => exact hs.1
      | cons hd rest => rcases hd with ⟨R, Y⟩; exact hs.1
    subst hp
    have hv : ValidPath T' s O' (x.1.1, (R', Y') :: x.1.2) :=
      (validPath_step_iff_mStep x R' Y').mpr hs
    exact ⟨R', Y', hv, rfl, rfl⟩

/-- Reachable Markov states in the forest unravelling. -/
inductive ReachableMState (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    MState T' s O' → Prop where
  | root (q : NamedRoot T' s O') : ReachableMState T' s O' (.root q)
  | step {m₁ m₂ : MState T' s O'} :
      ReachableMState T' s O' m₁ → MStep T' s O' m₁ m₂ → ReachableMState T' s O' m₂

theorem reachableMState_iff_exists_uElem {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (m : MState T' s O') :
    ReachableMState T' s O' m ↔ ∃ x : UElem T' s O', mState x = m := by
  constructor
  · intro hr
    induction hr with
    | root q => exact ⟨⟨(q, []), validPath_nil q⟩, rfl⟩
    | step _ hst ih =>
      obtain ⟨x, rfl⟩ := ih
      obtain ⟨R', Y', hv, _, hm⟩ := mStep_exists_child hst
      exact ⟨⟨(x.1.1, (R', Y') :: x.1.2), hv⟩, hm⟩
  · rintro ⟨⟨⟨q, l⟩, hv⟩, rfl⟩
    induction l with
    | nil => exact ReachableMState.root q
    | cons hd rest ih =>
      rcases hd with ⟨R, Y⟩
      have hpar : ValidPath T' s O' (q, rest) := ((validPath_step_iff q rest R Y).mp hv).1
      have hst : MStep T' s O' (mState ⟨(q, rest), hpar⟩)
          (.anon (rawNode (q, rest)) R Y) :=
        (validPath_step_iff_mStep ⟨(q, rest), hpar⟩ R Y).mp hv
      exact ReachableMState.step (ih hpar) hst

/-! ### Descendant Relation, Parents, and LCA Closure -/

/-- `IsDesc x u` holds when `u` is a descendant of `x` (including `x` itself) in the forest. -/
@[expose] def IsDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x u : UElem T' s O') : Prop :=
  x.1.1 = u.1.1 ∧ ∃ ext, u.1.2 = ext ++ x.1.2

theorem IsDesc.refl {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : IsDesc x x :=
  ⟨rfl, [], rfl⟩

theorem IsDesc.trans {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y z : UElem T' s O'} (h1 : IsDesc x y) (h2 : IsDesc y z) : IsDesc x z := by
  obtain ⟨hq1, ext1, he1⟩ := h1
  obtain ⟨hq2, ext2, he2⟩ := h2
  exact ⟨hq1.trans hq2, ext2 ++ ext1, by rw [he2, he1, List.append_assoc]⟩

theorem IsDesc.length_le {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x u : UElem T' s O'} (h : IsDesc x u) : x.1.2.length ≤ u.1.2.length := by
  obtain ⟨_, ext, he⟩ := h
  rw [he, List.length_append]; omega

theorem IsDesc.eq_of_length_le {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x u : UElem T' s O'} (h : IsDesc x u) (hle : u.1.2.length ≤ x.1.2.length) : u = x := by
  obtain ⟨hq, ext, he⟩ := h
  have hlen : ext.length = 0 := by
    have := congrArg List.length he; rw [List.length_append] at this; omega
  have hext : ext = [] := List.eq_nil_of_length_eq_zero hlen
  subst hext
  exact Subtype.ext (Prod.ext hq.symm he)

theorem IsDesc.antisymm {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y : UElem T' s O'} (h1 : IsDesc x y) (h2 : IsDesc y x) : x = y :=
  (h1.eq_of_length_le h2.length_le).symm

theorem IsDesc.root_le {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : IsDesc ⟨(x.1.1, []), validPath_nil _⟩ x :=
  ⟨rfl, x.1.2, by simp⟩

/-- If `x` and `y` are both ancestors of `z`, then one is an ancestor of the other. -/
theorem IsDesc.comparable {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y z : UElem T' s O'} (hx : IsDesc x z) (hy : IsDesc y z) :
    IsDesc x y ∨ IsDesc y x := by
  obtain ⟨hqx, ex, hex⟩ := hx
  obtain ⟨hqy, ey, hey⟩ := hy
  have hq : x.1.1 = y.1.1 := hqx.trans hqy.symm
  have happ : ex ++ x.1.2 = ey ++ y.1.2 := hex.symm.trans hey
  have hlen := congrArg List.length happ
  simp only [List.length_append] at hlen
  by_cases hle : ey.length ≤ ex.length
  · left
    refine ⟨hq, ex.drop ey.length, ?_⟩
    have hdrop := congrArg (List.drop ey.length) happ
    rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
    exact hdrop.symm
  · right
    refine ⟨hq.symm, ey.drop ex.length, ?_⟩
    have hle' : ex.length ≤ ey.length := by omega
    have hdrop := congrArg (List.drop ex.length) happ
    rw [List.drop_left, List.drop_append_of_le_length hle'] at hdrop
    exact hdrop

/-- Tree parent of a forest element (roots map to themselves). -/
@[expose] def uParent {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : UElem T' s O' :=
  match hx : x.1 with
  | (_, []) => x
  | (q, (R, Y) :: rest) =>
    ⟨(q, rest), ((validPath_step_iff q rest R Y).mp (hx ▸ x.2)).1⟩

theorem uParent_isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') : IsDesc (uParent x) x := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  cases l with
  | nil => exact IsDesc.refl _
  | cons hd rest =>
    rcases hd with ⟨R, Y⟩
    exact ⟨rfl, [(R, Y)], rfl⟩

theorem uParent_length_lt {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x : UElem T' s O'} (hne : x.1.2 ≠ []) : (uParent x).1.2.length < x.1.2.length := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons hd rest => rcases hd with ⟨R, Y⟩; simp [uParent]

theorem isDesc_uParent_of_ne {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {z x : UElem T' s O'} (h : IsDesc z x) (hne : z ≠ x) : IsDesc z (uParent x) := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  cases l with
  | nil =>
    exact absurd (h.eq_of_length_le (Nat.zero_le _)).symm hne
  | cons hd rest =>
    rcases hd with ⟨R, Y⟩
    obtain ⟨hq, ext, he⟩ := h
    cases ext with
    | nil => exact absurd (Subtype.ext (Prod.ext hq he.symm)) hne
    | cons hd' ext' =>
      dsimp only [List.cons_append] at he
      injection he with _ htail
      exact ⟨hq, ext', htail⟩

/-- Lowest common ancestor of two elements in the same tree. -/
noncomputable def uLca {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x y : UElem T' s O') (hq : x.1.1 = y.1.1) : UElem T' s O' := by
  classical
  exact if hlt : y.1.2.length < x.1.2.length then
    uLca (uParent x) y (by
      have := (uParent_isDesc x).1; exact this.trans hq)
  else if hgt : x.1.2.length < y.1.2.length then
    uLca x (uParent y) (by
      have := (uParent_isDesc y).1; exact hq.trans this.symm)
  else if heq : x = y then x
  else
    uLca (uParent x) (uParent y) (by
      have hx := (uParent_isDesc x).1
      have hy := (uParent_isDesc y).1
      exact hx.trans (hq.trans hy.symm))
termination_by x.1.2.length + y.1.2.length
decreasing_by
  · have : x.1.2 ≠ [] := fun h => by simp [h] at hlt
    have := uParent_length_lt this; omega
  · have : y.1.2 ≠ [] := fun h => by simp [h] at hgt
    have := uParent_length_lt this; omega
  · have hxne : x.1.2 ≠ [] := fun hx => by
      have hy : y.1.2 = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hx, List.length_nil] at hlt hgt; omega)
      exact heq (Subtype.ext (Prod.ext hq (by rw [hx, hy])))
    have := uParent_length_lt hxne
    have : (uParent y).1.2.length ≤ y.1.2.length := (uParent_isDesc y).length_le
    omega

theorem uLca_spec {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x y : UElem T' s O') (hq : x.1.1 = y.1.1) :
    IsDesc (uLca x y hq) x ∧ IsDesc (uLca x y hq) y ∧
    ∀ z, IsDesc z x → IsDesc z y → IsDesc z (uLca x y hq) := by
  induction hn : x.1.2.length + y.1.2.length using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    unfold uLca
    split_ifs with hlt hgt heq
    · have hxne : x.1.2 ≠ [] := fun h => by simp [h] at hlt
      have hlen : (uParent x).1.2.length + y.1.2.length < n := by
        have := uParent_length_lt hxne; omega
      obtain ⟨h1, h2, h3⟩ := ih _ hlen (uParent x) y ((uParent_isDesc x).1.trans hq) rfl
      refine ⟨h1.trans (uParent_isDesc x), h2, fun z hzx hzy => h3 z ?_ hzy⟩
      exact isDesc_uParent_of_ne hzx (fun h => by
        subst h; have := hzy.length_le; omega)
    · have hyne : y.1.2 ≠ [] := fun h => by simp [h] at hgt
      have hlen : x.1.2.length + (uParent y).1.2.length < n := by
        have := uParent_length_lt hyne; omega
      obtain ⟨h1, h2, h3⟩ := ih _ hlen x (uParent y) (hq.trans (uParent_isDesc y).1.symm) rfl
      refine ⟨h1, h2.trans (uParent_isDesc y), fun z hzx hzy => h3 z hzx ?_⟩
      exact isDesc_uParent_of_ne hzy (fun h => by
        subst h; have := hzx.length_le; omega)
    · subst heq
      exact ⟨IsDesc.refl x, IsDesc.refl x, fun _ hzx _ => hzx⟩
    · have hxne : x.1.2 ≠ [] := fun hx => by
        have hy : y.1.2 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hx, List.length_nil] at hlt hgt; omega)
        exact heq (Subtype.ext (Prod.ext hq (by rw [hx, hy])))
      have hlen : (uParent x).1.2.length + (uParent y).1.2.length < n := by
        have := uParent_length_lt hxne
        have := (uParent_isDesc y).length_le
        omega
      obtain ⟨h1, h2, h3⟩ := ih _ hlen (uParent x) (uParent y)
        ((uParent_isDesc x).1.trans (hq.trans (uParent_isDesc y).1.symm)) rfl
      refine ⟨h1.trans (uParent_isDesc x), h2.trans (uParent_isDesc y), fun z hzx hzy => ?_⟩
      refine h3 z (isDesc_uParent_of_ne hzx fun h => ?_) (isDesc_uParent_of_ne hzy fun h => ?_)
      · subst h; exact heq (hzy.eq_of_length_le (by omega)).symm
      · subst h; exact heq (hzx.eq_of_length_le (by omega))

/-- Every finite list `L` of forest elements extends to a root-closed, LCA-closed list `W` of size
at most `2 * L.length`. -/
theorem lcaClosure_exists {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (L : List (UElem T' s O')) :
    ∃ W : List (UElem T' s O'),
      W.length ≤ 2 * L.length ∧
      (∀ x ∈ L, x ∈ W) ∧
      (∀ x ∈ W, ⟨(x.1.1, []), validPath_nil _⟩ ∈ W) ∧
      (∀ x ∈ W, ∀ y ∈ W, ∀ (hq : x.1.1 = y.1.1), uLca x y hq ∈ W) := by
  classical
  induction L with
  | nil =>
    exact ⟨[], by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
  | cons x tl ih =>
    obtain ⟨W, hlen, hsub, hroot, hlca⟩ := ih
    let r : UElem T' s O' := ⟨(x.1.1, []), validPath_nil _⟩
    by_cases hr : r ∈ W
    · -- Pick `w ∈ W` in the same tree maximizing `(uLca x w _).1.2.length`
      have hex : ∃ w ∈ W, ∃ (hq : x.1.1 = w.1.1),
          ∀ w' ∈ W, ∀ (hq' : x.1.1 = w'.1.1),
            (uLca x w' hq').1.2.length ≤ (uLca x w hq).1.2.length := by
        have hS : ∀ (M : List (UElem T' s O')), (∃ w ∈ M, x.1.1 = w.1.1) →
            ∃ w ∈ M, ∃ (hq : x.1.1 = w.1.1),
              ∀ w' ∈ M, ∀ (hq' : x.1.1 = w'.1.1),
                (uLca x w' hq').1.2.length ≤ (uLca x w hq).1.2.length := by
          intro M
          induction M with
          | nil => rintro ⟨_, h, _⟩; cases h
          | cons hd rest ihM =>
            rintro ⟨w0, hw0, hq0⟩
            by_cases hrest : ∃ w ∈ rest, x.1.1 = w.1.1
            · obtain ⟨w, hw, hq, hmax⟩ := ihM hrest
              by_cases hhd : x.1.1 = hd.1.1
              · by_cases hcmp : (uLca x w hq).1.2.length ≤ (uLca x hd hhd).1.2.length
                · refine ⟨hd, List.mem_cons_self, hhd, fun w' hw' hq' => ?_⟩
                  rcases List.mem_cons.mp hw' with rfl | hw'r
                  · exact le_rfl
                  · exact (hmax w' hw'r hq').trans hcmp
                · refine ⟨w, List.mem_cons_of_mem _ hw, hq, fun w' hw' hq' => ?_⟩
                  rcases List.mem_cons.mp hw' with rfl | hw'r
                  · omega
                  · exact hmax w' hw'r hq'
              · refine ⟨w, List.mem_cons_of_mem _ hw, hq, fun w' hw' hq' => ?_⟩
                rcases List.mem_cons.mp hw' with rfl | hw'r
                · exact absurd hq' hhd
                · exact hmax w' hw'r hq'
            · rcases List.mem_cons.mp hw0 with rfl | hw0r
              · refine ⟨w0, List.mem_cons_self, hq0, fun w' hw' hq' => ?_⟩
                rcases List.mem_cons.mp hw' with rfl | hw'r
                · exact le_rfl
                · exact absurd ⟨w', hw'r, hq'⟩ hrest
              · exact absurd ⟨w0, hw0r, hq0⟩ hrest
        exact hS W ⟨r, hr, rfl⟩
      obtain ⟨w, hwW, hqw, hmax⟩ := hex
      let a := uLca x w hqw
      have ha_spec := uLca_spec x w hqw
      -- Show `uLca x w' _ ∈ a :: x :: W` for every `w' ∈ W` with `x.1.1 = w'.1.1`
      have hlca_xw : ∀ w' ∈ W, ∀ (hq' : x.1.1 = w'.1.1), uLca x w' hq' ∈ a :: x :: W := by
        intro w' hw'W hq'
        let b := uLca x w' hq'
        have hb_spec := uLca_spec x w' hq'
        have hble : b.1.2.length ≤ a.1.2.length := hmax w' hw'W hq'
        have hba : IsDesc b a := by
          rcases hb_spec.1.comparable ha_spec.1 with h1 | h2
          · exact h1
          · have h2eq : b = a := h2.eq_of_length_le hble
            rw [h2eq]; exact IsDesc.refl a
        by_cases hba_eq : b = a
        · change b ∈ a :: x :: W; rw [hba_eq]; exact List.mem_cons_self
        · -- `b` is a strict ancestor of `a`, so `b = uLca w w' _`
          have hqww' : w.1.1 = w'.1.1 := hqw.symm.trans hq'
          let c := uLca w w' hqww'
          have hc_spec := uLca_spec w w' hqww'
          have hbc : IsDesc b c := hc_spec.2.2 b (hba.trans ha_spec.2.1) hb_spec.2.1
          have hcb : IsDesc c b := by
            -- `c` and `a` are both ancestors of `w`, so comparable
            rcases hc_spec.1.comparable ha_spec.2.1 with hca | hac
            · exact hb_spec.2.2 c (hca.trans ha_spec.1) hc_spec.2.1
            · -- `a` is an ancestor of `c`, hence of `w'`, so `a ≤ b`, contradiction
              have hab : IsDesc a b := hb_spec.2.2 a ha_spec.1 (hac.trans hc_spec.2.1)
              exact absurd (hba.antisymm hab) hba_eq
          have heq : b = c := hbc.antisymm hcb
          change b ∈ a :: x :: W
          rw [heq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hlca w hwW w' hw'W hqww'))
      have hlca_aw : ∀ w' ∈ W, ∀ (hq' : a.1.1 = w'.1.1), uLca a w' hq' ∈ a :: x :: W := by
        intro w' hw'W hq'
        have hqxw' : x.1.1 = w'.1.1 := ha_spec.1.1.symm.trans hq'
        have h1 := uLca_spec a w' hq'
        have h2 := uLca_spec x w' hqxw'
        have hle : (uLca x w' hqxw').1.2.length ≤ a.1.2.length := hmax w' hw'W hqxw'
        have h2a : IsDesc (uLca x w' hqxw') a := by
          rcases h2.1.comparable ha_spec.1 with h | h
          · exact h
          · rw [h.eq_of_length_le hle]; exact IsDesc.refl _
        have heq : uLca a w' hq' = uLca x w' hqxw' :=
          (h2.2.2 _ (h1.1.trans ha_spec.1) h1.2.1).antisymm (h1.2.2 _ h2a h2.2.1)
        rw [heq]; exact hlca_xw w' hw'W hqxw'
      refine ⟨a :: x :: W, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub z hztl))
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · have : (⟨(a.1.1, []), validPath_nil _⟩ : UElem T' s O') = r :=
            Subtype.ext (Prod.ext ha_spec.1.1 rfl)
          rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
        · rcases List.mem_cons.mp hz' with rfl | hzW
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hroot z hzW))
      · intro u hu v hv hquv
        have hcomm : ∀ (p₁ p₂ : UElem T' s O') (hq1 : p₁.1.1 = p₂.1.1),
            uLca p₁ p₂ hq1 = uLca p₂ p₁ hq1.symm := fun p₁ p₂ hq1 =>
          let s1 := uLca_spec p₁ p₂ hq1
          let s2 := uLca_spec p₂ p₁ hq1.symm
          (s2.2.2 _ s1.2.1 s1.1).antisymm (s1.2.2 _ s2.2.1 s2.1)
        have hself : ∀ (p₁ : UElem T' s O'), uLca p₁ p₁ rfl = p₁ := fun p₁ =>
          let s1 := uLca_spec p₁ p₁ rfl
          s1.1.antisymm (s1.2.2 p₁ (IsDesc.refl p₁) (IsDesc.refl p₁))
        have hax : uLca a x ha_spec.1.1 = a :=
          let s1 := uLca_spec a x ha_spec.1.1
          s1.1.antisymm (s1.2.2 a (IsDesc.refl a) ha_spec.1)
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · rw [hself]; exact List.mem_cons_self
          · rcases List.mem_cons.mp hv' with rfl | hvW
            · rw [hax]; exact List.mem_cons_self
            · exact hlca_aw v hvW hquv
        · rcases List.mem_cons.mp hu' with rfl | huW
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [hcomm, hax]; exact List.mem_cons_self
            · rcases List.mem_cons.mp hv' with rfl | hvW
              · rw [hself]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact hlca_xw v hvW hquv
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [hcomm]; exact hlca_aw u huW hquv.symm
            · rcases List.mem_cons.mp hv' with rfl | hvW
              · rw [hcomm]; exact hlca_xw u huW hquv.symm
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hlca u huW v hvW hquv))
    · -- `r ∉ W`, so NO element of `W` shares root `x.1.1`
      have hno : ∀ w ∈ W, x.1.1 ≠ w.1.1 := fun w hw hq => by
        have hrw := hroot w hw
        have : (⟨(w.1.1, []), validPath_nil _⟩ : UElem T' s O') = r :=
          Subtype.ext (Prod.ext hq.symm rfl)
        exact hr (this ▸ hrw)
      refine ⟨r :: x :: W, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub z hztl))
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hz' with rfl | hzW
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hroot z hzW))
      · intro u hu v hv hquv
        have hrx : ∀ (p₁ p₂ : UElem T' s O') (hq1 : p₁.1.1 = p₂.1.1),
            IsDesc p₁ p₂ → uLca p₁ p₂ hq1 = p₁ := fun p₁ p₂ hq1 h =>
          let s1 := uLca_spec p₁ p₂ hq1
          s1.1.antisymm (s1.2.2 p₁ (IsDesc.refl p₁) h)
        have hcomm : ∀ (p₁ p₂ : UElem T' s O') (hq1 : p₁.1.1 = p₂.1.1),
            uLca p₁ p₂ hq1 = uLca p₂ p₁ hq1.symm := fun p₁ p₂ hq1 =>
          let s1 := uLca_spec p₁ p₂ hq1
          let s2 := uLca_spec p₂ p₁ hq1.symm
          (s2.2.2 _ s1.2.1 s1.1).antisymm (s1.2.2 _ s2.2.1 s2.1)
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · rw [hrx _ _ _ (IsDesc.refl r)]; exact List.mem_cons_self
          · rcases List.mem_cons.mp hv' with rfl | hvW
            · rw [hrx _ _ _ (IsDesc.root_le v)]; exact List.mem_cons_self
            · exact absurd hquv (hno v hvW)
        · rcases List.mem_cons.mp hu' with rfl | huW
          · rcases List.mem_cons.mp hv with rfl | hv'
            · rw [hcomm, hrx _ _ _ (IsDesc.root_le u)]; exact List.mem_cons_self
            · rcases List.mem_cons.mp hv' with rfl | hvW
              · rw [hrx _ _ _ (IsDesc.refl v)]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact absurd hquv (hno v hvW)
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact absurd hquv.symm (hno u huW)
            · rcases List.mem_cons.mp hv' with rfl | hvW
              · exact absurd hquv.symm (hno u huW)
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hlca u huW v hvW hquv))

/-! ### NFA Step Helpers and Role-Edge Predicates -/

theorem RoleNFA.Steps.split_cons {E : List (ℕ × Option ℕ × ℕ)} {p₁ p₂ r : ℕ} {tl : List ℕ}
    (h : RoleNFA.Steps E p₁ (r :: tl) p₂) :
    ∃ q₁ q₂, RoleNFA.Steps E p₁ [] q₁ ∧ (q₁, some r, q₂) ∈ E ∧ RoleNFA.Steps E q₂ tl p₂ := by
  have hgen : ∀ p w q, RoleNFA.Steps E p w q → ∀ r' tl', w = r' :: tl' →
      ∃ q₁ q₂, RoleNFA.Steps E p [] q₁ ∧ (q₁, some r', q₂) ∈ E ∧ RoleNFA.Steps E q₂ tl' q := by
    intro p w q hs
    induction hs with
    | refl _ => intro _ _ h; cases h
    | eps he _ ih =>
      intro r' tl' hw
      obtain ⟨q₁, q₂, h1, h2, h3⟩ := ih r' tl' hw
      exact ⟨q₁, q₂, RoleNFA.Steps.eps he h1, h2, h3⟩
    | role hr hrest _ =>
      intro r' tl' hw
      injection hw with hr' htl'
      subst hr'; subst htl'
      exact ⟨_, _, RoleNFA.Steps.refl _, hr, hrest⟩
  exact hgen p₁ (r :: tl) p₂ h r tl rfl

theorem RoleNFA.Steps.split_append {E : List (ℕ × Option ℕ × ℕ)} {p₁ p₂ : ℕ} {w₁ w₂ : List ℕ}
    (h : RoleNFA.Steps E p₁ (w₁ ++ w₂) p₂) :
    ∃ q, RoleNFA.Steps E p₁ w₁ q ∧ RoleNFA.Steps E q w₂ p₂ := by
  induction w₁ generalizing p₁ with
  | nil => exact ⟨p₁, RoleNFA.Steps.refl p₁, h⟩
  | cons r tl ih =>
    obtain ⟨q₁, q₂, heps, hr, hrest⟩ := RoleNFA.Steps.split_cons h
    obtain ⟨q, h1, h2⟩ := ih hrest
    exact ⟨q, heps.trans (RoleNFA.Steps.role hr h1), h2⟩

theorem RoleNFA.Steps.split_snoc {E : List (ℕ × Option ℕ × ℕ)} {p₁ p₂ r : ℕ} {w : List ℕ}
    (h : RoleNFA.Steps E p₁ (w ++ [r]) p₂) :
    ∃ q₁ q₂, RoleNFA.Steps E p₁ w q₁ ∧ (q₁, some r, q₂) ∈ E ∧ RoleNFA.Steps E q₂ [] p₂ := by
  obtain ⟨q, h1, h2⟩ := RoleNFA.Steps.split_append h
  obtain ⟨q₁, q₂, heps, hr, h3⟩ := RoleNFA.Steps.split_cons h2
  exact ⟨q₁, q₂, by simpa using h1.trans heps, hr, h3⟩

/-- NFA transition predicate along a downward tree edge labeled by role set `R`. -/
@[expose] def EdgeDown (T' : HornALCHOIQTBox) (A : RoleNFA)
    (R : Finset (Fin T'.roles.length)) (p₁ p₂ : ℕ) : Prop :=
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧ jr ∈ R

/-- NFA transition predicate along an upward tree edge labeled by role set `R`. -/
@[expose] def EdgeUp (T' : HornALCHOIQTBox) (A : RoleNFA)
    (R : Finset (Fin T'.roles.length)) (p₁ p₂ : ℕ) : Prop :=
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧ T'.invFin jr ∈ R

/-- NFA transition predicate along a role edge between two named roots `q₁` and `q₂`. -/
@[expose] def EdgeNamed (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA)
    (q₁ q₂ : NamedRoot T' s O') (p₁ p₂ : ℕ) : Prop :=
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧
    SatFact T' s O' (.role jr q₁.rep q₂.rep)

/-- NFA transition predicate along a role edge from an anonymous node of type `Y` to `q₂`. -/
@[expose] def EdgeAnonToNamed (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA)
    (Y : Finset (Fin T'.concepts.length)) (q₂ : NamedRoot T' s O') (p₁ p₂ : ℕ) : Prop :=
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧
    SatFact T' s O' (.role jr (.anon Y) q₂.rep)

/-- NFA transition predicate along a role edge from named root `q₁` to an anonymous node `Y`. -/
@[expose] def EdgeNamedToAnon (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA)
    (q₁ : NamedRoot T' s O') (Y : Finset (Fin T'.concepts.length)) (p₁ p₂ : ℕ) : Prop :=
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧
    SatFact T' s O' (.role (T'.invFin jr) (.anon Y) q₁.rep)

/-! ### Four Finite Inductive NFA Walk Summaries -/

/-- Downward-loop summary: tree-only walk starting and ending at a node of state `m`, staying
strictly within its subtree, driving NFA `A` from `p₁` to `p₂`. -/
inductive DownLoop (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    MState T' s O' → ℕ → ℕ → Prop where
  | refl (m : MState T' s O') {p : ℕ} (hp : p < A.numStates) :
      DownLoop T' s O' A m p p
  | eps (m : MState T' s O') {p₁ p₂ : ℕ} (he : (p₁, none, p₂) ∈ A.edges) :
      DownLoop T' s O' A m p₁ p₂
  | trans {m : MState T' s O'} {p₁ p₂ p₃ : ℕ} :
      DownLoop T' s O' A m p₁ p₂ → DownLoop T' s O' A m p₂ p₃ →
      DownLoop T' s O' A m p₁ p₃
  | child {m : MState T' s O'} {p : SatNode T'.concepts.length}
      {R' : Finset (Fin T'.roles.length)} {Y' : Finset (Fin T'.concepts.length)}
      {p₁ q₁ q₂ p₂ : ℕ} :
      MStep T' s O' m (.anon p R' Y') →
      EdgeDown T' A R' p₁ q₁ →
      DownLoop T' s O' A (.anon p R' Y') q₁ q₂ →
      EdgeUp T' A R' q₂ p₂ →
      DownLoop T' s O' A m p₁ p₂

/-- Subtree-to-root summary: walk starting at a node of state `m`, staying inside its subtree until
jumping directly to root `q₂` (or starting at `q₂` itself). -/
inductive SubToRoot (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    MState T' s O' → ℕ → NamedRoot T' s O' → ℕ → Prop where
  | root_self {q₂ : NamedRoot T' s O'} {p₁ p₂ : ℕ} :
      DownLoop T' s O' A (.root q₂) p₁ p₂ →
      SubToRoot T' s O' A (.root q₂) p₁ q₂ p₂
  | direct_jump {p : SatNode T'.concepts.length} {R : Finset (Fin T'.roles.length)}
      {Y : Finset (Fin T'.concepts.length)} {q₂ : NamedRoot T' s O'} {p₁ p' p₂ : ℕ} :
      DownLoop T' s O' A (.anon p R Y) p₁ p' →
      EdgeAnonToNamed T' s O' A Y q₂ p' p₂ →
      SubToRoot T' s O' A (.anon p R Y) p₁ q₂ p₂
  | via_child {m : MState T' s O'} {p : SatNode T'.concepts.length}
      {R' : Finset (Fin T'.roles.length)} {Y' : Finset (Fin T'.concepts.length)}
      {q₂ : NamedRoot T' s O'} {p₁ p' q₁ p₂ : ℕ} :
      DownLoop T' s O' A m p₁ p' →
      MStep T' s O' m (.anon p R' Y') →
      EdgeDown T' A R' p' q₁ →
      SubToRoot T' s O' A (.anon p R' Y') q₁ q₂ p₂ →
      SubToRoot T' s O' A m p₁ q₂ p₂
  | eps_r {m : MState T' s O'} {q₂ : NamedRoot T' s O'} {p₁ p' p₂ : ℕ} :
      SubToRoot T' s O' A m p₁ q₂ p' →
      (p', none, p₂) ∈ A.edges →
      SubToRoot T' s O' A m p₁ q₂ p₂

/-- Root-to-subtree summary: mirror image of `SubToRoot`. -/
inductive RootToSub (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    NamedRoot T' s O' → ℕ → MState T' s O' → ℕ → Prop where
  | root_self {q₁ : NamedRoot T' s O'} {p₁ p₂ : ℕ} :
      DownLoop T' s O' A (.root q₁) p₁ p₂ →
      RootToSub T' s O' A q₁ p₁ (.root q₁) p₂
  | eps_l {q₁ : NamedRoot T' s O'} {m : MState T' s O'} {p₁ p' p₂ : ℕ} :
      (p₁, none, p') ∈ A.edges →
      RootToSub T' s O' A q₁ p' m p₂ →
      RootToSub T' s O' A q₁ p₁ m p₂
  | direct_jump {q₁ : NamedRoot T' s O'} {p : SatNode T'.concepts.length}
      {R : Finset (Fin T'.roles.length)} {Y : Finset (Fin T'.concepts.length)}
      {p₁ p' p₂ : ℕ} :
      EdgeNamedToAnon T' s O' A q₁ Y p₁ p' →
      DownLoop T' s O' A (.anon p R Y) p' p₂ →
      RootToSub T' s O' A q₁ p₁ (.anon p R Y) p₂
  | via_child {q₁ : NamedRoot T' s O'} {m : MState T' s O'}
      {p : SatNode T'.concepts.length} {R' : Finset (Fin T'.roles.length)}
      {Y' : Finset (Fin T'.concepts.length)} {p₁ q₂ p' p₂ : ℕ} :
      MStep T' s O' m (.anon p R' Y') →
      RootToSub T' s O' A q₁ p₁ (.anon p R' Y') q₂ →
      EdgeUp T' A R' q₂ p' →
      DownLoop T' s O' A m p' p₂ →
      RootToSub T' s O' A q₁ p₁ m p₂

/-- Root-to-root summary: arbitrary walk in `U` between named roots `q₁` and `q₂`. -/
inductive RootToRoot (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    NamedRoot T' s O' → ℕ → NamedRoot T' s O' → ℕ → Prop where
  | down {q₁ : NamedRoot T' s O'} {p₁ p₂ : ℕ} :
      DownLoop T' s O' A (.root q₁) p₁ p₂ →
      RootToRoot T' s O' A q₁ p₁ q₁ p₂
  | named_edge {q₁ q₂ : NamedRoot T' s O'} {p₁ p₂ : ℕ} :
      EdgeNamed T' s O' A q₁ q₂ p₁ p₂ →
      RootToRoot T' s O' A q₁ p₁ q₂ p₂
  | via_child {q₁ q₂ : NamedRoot T' s O'} {p : SatNode T'.concepts.length}
      {R' : Finset (Fin T'.roles.length)} {Y' : Finset (Fin T'.concepts.length)}
      {p₁ q' p₂ : ℕ} :
      MStep T' s O' (.root q₁) (.anon p R' Y') →
      EdgeDown T' A R' p₁ q' →
      SubToRoot T' s O' A (.anon p R' Y') q' q₂ p₂ →
      RootToRoot T' s O' A q₁ p₁ q₂ p₂
  | via_jump_up {q₁ q₂ : NamedRoot T' s O'} {p : SatNode T'.concepts.length}
      {R' : Finset (Fin T'.roles.length)} {Y' : Finset (Fin T'.concepts.length)}
      {p₁ q' p₂ : ℕ} :
      MStep T' s O' (.root q₂) (.anon p R' Y') →
      RootToSub T' s O' A q₁ p₁ (.anon p R' Y') q' →
      EdgeUp T' A R' q' p₂ →
      RootToRoot T' s O' A q₁ p₁ q₂ p₂
  | via_jump_jump {q₁ q₂ : NamedRoot T' s O'} {m : MState T' s O'} {p₁ p' p₂ : ℕ} :
      ReachableMState T' s O' m →
      RootToSub T' s O' A q₁ p₁ m p' →
      SubToRoot T' s O' A m p' q₂ p₂ →
      RootToRoot T' s O' A q₁ p₁ q₂ p₂
  | trans {q₁ q₂ q₃ : NamedRoot T' s O'} {p₁ p₂ p₃ : ℕ} :
      RootToRoot T' s O' A q₁ p₁ q₂ p₂ →
      RootToRoot T' s O' A q₂ p₂ q₃ p₃ →
      RootToRoot T' s O' A q₁ p₁ q₃ p₃

/-! ### Soundness of the Four NFA Summaries -/

theorem RoleWalk.trans {Δ : Type*} {I : Interpretation Δ} {x y z : Δ} {w₁ w₂ : List ℕ}
    (h1 : RoleWalk I x w₁ y) (h2 : RoleWalk I y w₂ z) : RoleWalk I x (w₁ ++ w₂) z := by
  induction h1 with
  | nil _ => exact h2
  | cons hr _ ih => exact RoleWalk.cons hr (ih h2)

theorem downLoop_of_eps_steps {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (m : MState T' s O') {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates)
    (h : RoleNFA.Steps A.edges p₁ [] p₂) : DownLoop T' s O' A m p₁ p₂ := by
  have hacc : ∀ a w b, RoleNFA.Steps A.edges a w b → w = [] →
      ∀ s0, DownLoop T' s O' A m s0 a → DownLoop T' s O' A m s0 b := by
    intro a w b hs
    induction hs with
    | refl _ => intro _ _ hd; exact hd
    | eps he _ ih => intro hw s0 hd; exact ih hw s0 (DownLoop.trans hd (DownLoop.eps m he))
    | role _ _ _ => intro hw; cases hw
  exact hacc p₁ [] p₂ h rfl p₁ (DownLoop.refl m hp₁)

theorem downLoop_sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA}
    {m : MState T' s O'} {p₁ p₂ : ℕ} (h : DownLoop T' s O' A m p₁ p₂) :
    ∀ x : UElem T' s O', mState x = m →
      ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧ RoleWalk (forestInterp T' s O' a₀ ha₀) x w x := by
  induction h with
  | refl _ _ =>
    intro x _; exact ⟨[], RoleNFA.Steps.refl _, RoleWalk.nil x⟩
  | eps _ he =>
    intro x _; exact ⟨[], RoleNFA.Steps.eps he (RoleNFA.Steps.refl _), RoleWalk.nil x⟩
  | trans _ _ ih1 ih2 =>
    intro x hx
    obtain ⟨w₁, hs1, hw1⟩ := ih1 x hx
    obtain ⟨w₂, hs2, hw2⟩ := ih2 x hx
    exact ⟨w₁ ++ w₂, hs1.trans hs2, hw1.trans hw2⟩
  | child hst hdn _ hup ih =>
    intro x hx
    subst hx
    obtain ⟨Rc, Yc, hv, heq, hm⟩ := mStep_exists_child hst
    injection heq with _ hR _
    let y : UElem T' s O' := ⟨(x.1.1, (Rc, Yc) :: x.1.2), hv⟩
    obtain ⟨w, hsw, hww⟩ := ih y hm
    obtain ⟨r₁, jr₁, he1, hr1, hjr1⟩ := hdn
    obtain ⟨r₂, jr₂, he2, hr2, hjr2⟩ := hup
    rw [hR] at hjr1 hjr2
    have hxy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r₁) [x, y] := by
      rw [forestInterp_role_iff hr1]
      exact Or.inr (Or.inl ⟨x.1.1, x.1.2, Rc, Yc, rfl, rfl, hjr1⟩)
    have hyx : (forestInterp T' s O' a₀ ha₀).interp (rolePred r₂) [y, x] := by
      rw [forestInterp_role_iff hr2]
      exact Or.inr (Or.inr (Or.inl ⟨x.1.1, x.1.2, Rc, Yc, rfl, rfl, hjr2⟩))
    refine ⟨r₁ :: (w ++ [r₂]), ?_, ?_⟩
    · exact RoleNFA.Steps.role he1 (hsw.trans (RoleNFA.Steps.role he2 (RoleNFA.Steps.refl _)))
    · exact RoleWalk.cons hxy (hww.trans (RoleWalk.cons hyx (RoleWalk.nil x)))

theorem subToRoot_sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA}
    {m : MState T' s O'} {p₁ : ℕ} {q₂ : NamedRoot T' s O'} {p₂ : ℕ}
    (h : SubToRoot T' s O' A m p₁ q₂ p₂) :
    ∀ x : UElem T' s O', mState x = m →
      ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧
        RoleWalk (forestInterp T' s O' a₀ ha₀) x w ⟨(q₂, []), validPath_nil q₂⟩ := by
  induction h with
  | @root_self q₂ p₁ p₂ hdl =>
    intro x hx
    have hxeq : x = ⟨(q₂, []), validPath_nil q₂⟩ := by
      rcases x with ⟨⟨q, l⟩, hv⟩
      cases l with
      | nil => simp only [mState, MState.root.injEq] at hx; subst hx; rfl
      | cons hd rest => rcases hd with ⟨R, Y⟩; simp [mState] at hx
    subst hxeq
    exact downLoop_sound hdl _ rfl
  | @direct_jump p R Y q₂ p₁ p' p₂ hdl hedge =>
    intro x hx
    obtain ⟨w₁, hs1, hw1⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl x hx
    obtain ⟨r, jr, he, hr, hsat⟩ := hedge
    have hxy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r)
        [x, ⟨(q₂, []), validPath_nil q₂⟩] := by
      rw [forestInterp_role_iff hr]
      rcases x with ⟨⟨q, l⟩, hv⟩
      cases l with
      | nil => simp [mState] at hx
      | cons hd rest =>
        rcases hd with ⟨R', Y'⟩
        simp only [mState, MState.anon.injEq] at hx
        obtain ⟨_, rfl, rfl⟩ := hx
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rest, R', Y', q₂, rfl, rfl, hsat⟩)))
    exact ⟨w₁ ++ [r], hs1.trans (RoleNFA.Steps.role he (RoleNFA.Steps.refl _)),
      hw1.trans (RoleWalk.cons hxy (RoleWalk.nil _))⟩
  | via_child hdl hst hdn _ ih =>
    intro x hx
    obtain ⟨w₁, hs1, hw1⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl x hx
    subst hx
    obtain ⟨Rc, Yc, hv, heq, hm⟩ := mStep_exists_child hst
    injection heq with _ hR _
    let y : UElem T' s O' := ⟨(x.1.1, (Rc, Yc) :: x.1.2), hv⟩
    obtain ⟨w₂, hs2, hw2⟩ := ih y hm
    obtain ⟨r, jr, he, hr, hjr⟩ := hdn
    rw [hR] at hjr
    have hxy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [x, y] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inl ⟨x.1.1, x.1.2, Rc, Yc, rfl, rfl, hjr⟩)
    exact ⟨w₁ ++ (r :: w₂), hs1.trans (RoleNFA.Steps.role he hs2),
      hw1.trans (RoleWalk.cons hxy hw2)⟩
  | eps_r _ he ih =>
    intro x hx
    obtain ⟨w, hs, hw⟩ := ih x hx
    exact ⟨w, by simpa using hs.trans (RoleNFA.Steps.eps he (RoleNFA.Steps.refl _)), hw⟩

theorem rootToSub_sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA}
    {q₁ : NamedRoot T' s O'} {p₁ : ℕ} {m : MState T' s O'} {p₂ : ℕ}
    (h : RootToSub T' s O' A q₁ p₁ m p₂) :
    ∀ y : UElem T' s O', mState y = m →
      ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧
        RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₁, []), validPath_nil q₁⟩ w y := by
  induction h with
  | root_self hdl =>
    intro y hy
    have hyeq : y = ⟨(q₁, []), validPath_nil q₁⟩ := by
      rcases y with ⟨⟨q, l⟩, hv⟩
      cases l with
      | nil => simp only [mState, MState.root.injEq] at hy; subst hy; rfl
      | cons hd rest => rcases hd with ⟨R, Y⟩; simp [mState] at hy
    subst hyeq
    exact downLoop_sound hdl _ rfl
  | eps_l he _ ih =>
    intro y hy
    obtain ⟨w, hs, hw⟩ := ih y hy
    exact ⟨w, RoleNFA.Steps.eps he hs, hw⟩
  | direct_jump hedge hdl =>
    intro y hy
    obtain ⟨w₂, hs2, hw2⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl y hy
    obtain ⟨r, jr, he, hr, hsat⟩ := hedge
    have hqy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r)
        [⟨(q₁, []), validPath_nil q₁⟩, y] := by
      rw [forestInterp_role_iff hr]
      rcases y with ⟨⟨q, l⟩, hv⟩
      cases l with
      | nil => simp [mState] at hy
      | cons hd rest =>
        rcases hd with ⟨R', Y'⟩
        simp only [mState, MState.anon.injEq] at hy
        obtain ⟨_, rfl, rfl⟩ := hy
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, q, rest, R', Y', rfl, rfl, hsat⟩)))
    exact ⟨r :: w₂, RoleNFA.Steps.role he hs2, RoleWalk.cons hqy hw2⟩
  | via_child hst _ hup hdl ih =>
    intro y hy
    obtain ⟨w₂, hs2, hw2⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl y hy
    subst hy
    obtain ⟨Rc, Yc, hv, heq, hm⟩ := mStep_exists_child hst
    injection heq with _ hR _
    let z : UElem T' s O' := ⟨(y.1.1, (Rc, Yc) :: y.1.2), hv⟩
    obtain ⟨w₁, hs1, hw1⟩ := ih z hm
    obtain ⟨r, jr, he, hr, hjr⟩ := hup
    rw [hR] at hjr
    have hzy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [z, y] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inr (Or.inl ⟨y.1.1, y.1.2, Rc, Yc, rfl, rfl, hjr⟩))
    exact ⟨w₁ ++ (r :: w₂), hs1.trans (RoleNFA.Steps.role he hs2),
      hw1.trans (RoleWalk.cons hzy hw2)⟩

theorem rootToRoot_sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA}
    {q₁ : NamedRoot T' s O'} {p₁ : ℕ} {q₂ : NamedRoot T' s O'} {p₂ : ℕ}
    (h : RootToRoot T' s O' A q₁ p₁ q₂ p₂) :
    ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀)
        ⟨(q₁, []), validPath_nil q₁⟩ w ⟨(q₂, []), validPath_nil q₂⟩ := by
  induction h with
  | down hdl => exact downLoop_sound hdl _ rfl
  | @named_edge q₁ q₂ p₁ p₂ hedge =>
    obtain ⟨r, jr, he, hr, hsat⟩ := hedge
    have hq : (forestInterp T' s O' a₀ ha₀).interp (rolePred r)
        [⟨(q₁, []), validPath_nil q₁⟩, ⟨(q₂, []), validPath_nil q₂⟩] := by
      rw [forestInterp_role_iff hr]
      exact Or.inl ⟨q₁, q₂, rfl, rfl, hsat⟩
    exact ⟨[r], RoleNFA.Steps.role he (RoleNFA.Steps.refl _), RoleWalk.cons hq (RoleWalk.nil _)⟩
  | @via_child q₁ q₂ p R' Y' p₁ q' p₂ hst hdn hsub =>
    let r₁ : UElem T' s O' := ⟨(q₁, []), validPath_nil q₁⟩
    obtain ⟨Rc, Yc, hv, heq, hm⟩ := mStep_exists_child (x := r₁) hst
    injection heq with _ hR _
    let y : UElem T' s O' := ⟨(q₁, [(Rc, Yc)]), hv⟩
    obtain ⟨w, hs, hw⟩ := subToRoot_sound (a₀ := a₀) (ha₀ := ha₀) hsub y hm
    obtain ⟨r, jr, he, hr, hjr⟩ := hdn
    rw [hR] at hjr
    have hry : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [r₁, y] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inl ⟨q₁, [], Rc, Yc, rfl, rfl, hjr⟩)
    exact ⟨r :: w, RoleNFA.Steps.role he hs, RoleWalk.cons hry hw⟩
  | @via_jump_up q₁ q₂ p R' Y' p₁ q' p₂ hst hsub hup =>
    let r₂ : UElem T' s O' := ⟨(q₂, []), validPath_nil q₂⟩
    obtain ⟨Rc, Yc, hv, heq, hm⟩ := mStep_exists_child (x := r₂) hst
    injection heq with _ hR _
    let y : UElem T' s O' := ⟨(q₂, [(Rc, Yc)]), hv⟩
    obtain ⟨w, hs, hw⟩ := rootToSub_sound (a₀ := a₀) (ha₀ := ha₀) hsub y hm
    obtain ⟨r, jr, he, hr, hjr⟩ := hup
    rw [hR] at hjr
    have hyr : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [y, r₂] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inr (Or.inl ⟨q₂, [], Rc, Yc, rfl, rfl, hjr⟩))
    exact ⟨w ++ [r], hs.trans (RoleNFA.Steps.role he (RoleNFA.Steps.refl _)),
      hw.trans (RoleWalk.cons hyr (RoleWalk.nil _))⟩
  | via_jump_jump hreach h1 h2 =>
    obtain ⟨x, hx⟩ := (reachableMState_iff_exists_uElem _).mp hreach
    obtain ⟨w₁, hs1, hw1⟩ := rootToSub_sound (a₀ := a₀) (ha₀ := ha₀) h1 x hx
    obtain ⟨w₂, hs2, hw2⟩ := subToRoot_sound (a₀ := a₀) (ha₀ := ha₀) h2 x hx
    exact ⟨w₁ ++ w₂, hs1.trans hs2, hw1.trans hw2⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w₁, hs1, hw1⟩ := ih1
    obtain ⟨w₂, hs2, hw2⟩ := ih2
    exact ⟨w₁ ++ w₂, hs1.trans hs2, hw1.trans hw2⟩

theorem MStep_eq3 :
    ∀ (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (x : MState T' s O')
      (q : NamedRoot T' s O'), MStep T' s O' x (MState.root q) = False :=
  fun T' s O' x q =>
    (MStep.eq_3 T' s O' x q :
      MStep { T' with concepts := T'.concepts } s O' x (MState.root q) = False)

theorem EdgeDown_def (T' : HornALCHOIQTBox) (A : RoleNFA) (R : Finset (Fin T'.roles.length))
    (p₁ p₂ : ℕ) :
    EdgeDown T' A R p₁ p₂ = (
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧ jr ∈ R
  ) := rfl

theorem EdgeNamedToAnon_def (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA)
    (q₁ : NamedRoot T' s O') (Y : Finset (Fin T'.concepts.length)) (p₁ p₂ : ℕ) :
    EdgeNamedToAnon T' s O' A q₁ Y p₁ p₂ = (
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧
    SatFact T' s O' (.role (T'.invFin jr) (.anon Y) q₁.rep)
  ) := rfl

theorem EdgeUp_def (T' : HornALCHOIQTBox) (A : RoleNFA) (R : Finset (Fin T'.roles.length))
    (p₁ p₂ : ℕ) :
    EdgeUp T' A R p₁ p₂ = (
  ∃ r jr, (p₁, some r, p₂) ∈ A.edges ∧ T'.rIdx r = some jr ∧ T'.invFin jr ∈ R
  ) := rfl

theorem MState.node_eq1 {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} (q : NamedRoot T' s O') :
    (MState.root q).node = q.rep := rfl

theorem MState.node_eq2 {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (p : SatNode T'.concepts.length) (R : Finset (Fin T'.roles.length))
    (Y : Finset (Fin T'.concepts.length)) :
    (MState.anon (s := s) (O' := O') p R Y).node = SatNode.anon Y := rfl

theorem MStep_eq1 (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (q : NamedRoot T' s O')
    (p : SatNode T'.concepts.length) (R : Finset (Fin T'.roles.length))
    (Y : Finset (Fin T'.concepts.length)) :
    MStep T' s O' (MState.root q) (MState.anon p R Y) =
        (p = q.rep ∧ IsMaxChild T' s O' q.rep R Y ∧ NotBlockedByNamed T' s O' q.rep R Y) :=
  rfl

theorem MStep_eq2 (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (p : SatNode T'.concepts.length) (R : Finset (Fin T'.roles.length))
    (Y : Finset (Fin T'.concepts.length)) (p' : SatNode T'.concepts.length)
    (R' : Finset (Fin T'.roles.length)) (Y' : Finset (Fin T'.concepts.length)) :
    MStep T' s O' (MState.anon p R Y) (MState.anon p' R' Y') =
        (p' = SatNode.anon Y ∧
          IsMaxChild T' s O' (SatNode.anon Y) R' Y' ∧
            NotBlockedByNamed T' s O' (SatNode.anon Y) R' Y' ∧
              NotBlockedByParent T' s O' p R (SatNode.anon Y) R' Y') :=
  rfl

theorem mState_def {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} (x : UElem T' s O') :
    mState x = (
  match x.1 with
  | (q, []) => .root q
  | (q, (R, Y) :: rest) => .anon (rawNode (q, rest)) R Y
) := rfl

end Papers.arxiv_2203_09361
