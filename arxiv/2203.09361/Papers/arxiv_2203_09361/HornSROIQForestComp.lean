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

public import Papers.arxiv_2203_09361.HornSROIQForestBase

/-!
# Completeness of Finite NFA Walk Summaries on the Horn-SROIQ Forest Model

This module proves completeness of the four finite inductive NFA walk summaries (`DownLoop`,
`SubToRoot`, `RootToSub`, `RootToRoot`) and minimum-depth splitting for anonymous tree walks on
`forestInterp T' s O' a₀ ha₀`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Completeness of the Four NFA Summaries -/

/-- A single parent-child or child-parent role step in the forest unravelling `U`. -/
@[expose] def TreeStep (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (r : ℕ) (x y : UElem T' s O') : Prop :=
  (∃ q l R Y jr, T'.rIdx r = some jr ∧ x.1 = (q, l) ∧ y.1 = (q, (R, Y) :: l) ∧ jr ∈ R) ∨
  (∃ q l R Y jr, T'.rIdx r = some jr ∧ x.1 = (q, (R, Y) :: l) ∧ y.1 = (q, l) ∧ T'.invFin jr ∈ R)

/-- A tree-only walk staying within descendants of `root`. -/
inductive SubTreeWalk (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (root : UElem T' s O') : UElem T' s O' → List ℕ → UElem T' s O' → Prop where
  | nil {x : UElem T' s O'} (hx : IsDesc root x) : SubTreeWalk T' s O' root x [] x
  | cons {x y z : UElem T' s O'} {r : ℕ} {w : List ℕ}
      (hx : IsDesc root x) (hst : TreeStep T' s O' r x y)
      (hrest : SubTreeWalk T' s O' root y w z) :
      SubTreeWalk T' s O' root x (r :: w) z

theorem SubTreeWalk.start_isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {root x y : UElem T' s O'} {w : List ℕ} (h : SubTreeWalk T' s O' root x w y) :
    IsDesc root x := by
  cases h with | nil hx => exact hx | cons hx _ _ => exact hx

theorem SubTreeWalk.end_isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {root x y : UElem T' s O'} {w : List ℕ} (h : SubTreeWalk T' s O' root x w y) :
    IsDesc root y := by
  induction h with | nil hx => exact hx | cons _ _ _ ih => exact ih

theorem SubTreeWalk.mono {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {r₁ r₂ x y : UElem T' s O'} {w : List ℕ} (hr : IsDesc r₁ r₂)
    (h : SubTreeWalk T' s O' r₂ x w y) : SubTreeWalk T' s O' r₁ x w y := by
  induction h with
  | nil hx => exact SubTreeWalk.nil (hr.trans hx)
  | cons hx hst _ ih => exact SubTreeWalk.cons (hr.trans hx) hst ih

/-- First-hit decomposition: a `SubTreeWalk` starting at a strict child `y` of `x` and ending at `x`
first stays inside `y`'s subtree, returns to `y`, steps up `y → x`, and then finishes at `x`. -/
private theorem subTreeWalk_first_return {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y : UElem T' s O'} {R' Y'} (hy : y.1 = (x.1.1, (R', Y') :: x.1.2))
    {w : List ℕ} (hw : SubTreeWalk T' s O' x y w x) :
    ∃ w₁ r₂ w₂, w = w₁ ++ (r₂ :: w₂) ∧
      SubTreeWalk T' s O' y y w₁ y ∧
      (∃ jr₂, T'.rIdx r₂ = some jr₂ ∧ T'.invFin jr₂ ∈ R') ∧
      SubTreeWalk T' s O' x x w₂ x := by
  -- Generalize start vertex `u` with `IsDesc y u` and endpoint `v = x`
  have hgen : ∀ u w' v, SubTreeWalk T' s O' x u w' v → x = v → IsDesc y u →
      ∃ w₁ r₂ w₂, w' = w₁ ++ (r₂ :: w₂) ∧
        SubTreeWalk T' s O' y u w₁ y ∧
        (∃ jr₂, T'.rIdx r₂ = some jr₂ ∧ T'.invFin jr₂ ∈ R') ∧
        SubTreeWalk T' s O' x x w₂ x := by
    intro u w' v hwalk
    induction hwalk with
    | @nil u _ =>
      intro hvx huy
      rcases hvx with rfl
      have hlen := huy.length_le
      have : y.1.2.length = x.1.2.length + 1 := by rw [hy]; simp
      omega
    | @cons u v z r tl _ hst hrest ih =>
      intro hzx huy
      rcases hzx with rfl
      by_cases hv : x = v
      · rcases hv with rfl
        -- Step `u → x` is a `TreeStep` with `IsDesc y u`, so `u = y` and `TreeStep` is child →
        -- parent
        rcases hst with ⟨q, l, R, Y, jr, _, hu1, hx1, _⟩ | ⟨q, l, R, Y, jr, hr, hu1, hx1, hjr⟩
        · have h1 := huy.length_le
          have h2 : y.1.2.length = x.1.2.length + 1 := by rw [hy]; simp
          have h3 : x.1.2.length = u.1.2.length + 1 := by rw [hu1, hx1]; simp
          omega
        · have hu_eq : y = u := by
            have hlen : u.1.2.length = y.1.2.length := by
              have h2 : y.1.2.length = x.1.2.length + 1 := by rw [hy]; simp
              have h3 : u.1.2.length = x.1.2.length + 1 := by rw [hu1, hx1]; simp
              omega
            exact (huy.eq_of_length_le (le_of_eq hlen)).symm
          rcases hu_eq with rfl
          have hR_eq : R = R' := by
            rw [hy] at hu1; injection hu1 with _ hl; injection hl with hhd _
            injection hhd with hR _; exact hR.symm
          subst hR_eq
          exact ⟨[], r, tl, rfl, SubTreeWalk.nil (IsDesc.refl y), ⟨jr, hr, hjr⟩, hrest⟩
      · -- `x ≠ v` and `IsDesc y u` and `TreeStep r u v` implies `IsDesc y v`
        have hvy : IsDesc y v := by
          rcases hst with ⟨q, l, R, Y, jr, _, hu1, hv1, _⟩ | ⟨q, l, R, Y, jr, _, hu1, hv1, _⟩
          · exact huy.trans ⟨by rw [hu1, hv1], [(R, Y)], by rw [hu1, hv1]; rfl⟩
          · by_cases huy_eq : u = y
            · subst huy_eq
              -- `y` stepped up to its parent `x`, contradicting `x ≠ v`
              have hvx : x = v := by
                rw [hy] at hu1; injection hu1 with hq hl; injection hl with _ hrest'
                exact Subtype.ext (Prod.ext (by rw [hv1]; exact hq)
                  (by rw [hv1]; exact hrest'))
              exact absurd hvx hv
            · have hv_par : v = uParent u := by
                rcases u with ⟨⟨qu, lu⟩, hvu⟩
                dsimp only at hu1; injection hu1 with hq' hl'; subst hq'; subst hl'
                exact Subtype.ext hv1
              rw [hv_par]
              exact isDesc_uParent_of_ne huy (Ne.symm huy_eq)
        obtain ⟨w₁, r₂, w₂, rfl, h1, h2, h3⟩ := ih rfl hvy
        exact ⟨r :: w₁, r₂, w₂, rfl, SubTreeWalk.cons huy hst h1, h2, h3⟩
  exact hgen y w x hw rfl (IsDesc.refl y)

private theorem child_mStep_mState {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y : UElem T' s O'} {R' : Finset (Fin T'.roles.length)}
    {Y' : Finset (Fin T'.concepts.length)}
    (hy1 : y.1 = (x.1.1, (R', Y') :: x.1.2)) :
    MStep T' s O' (mState x) (.anon x.node R' Y') ∧ mState y = .anon x.node R' Y' := by
  refine ⟨(validPath_step_iff_mStep x R' Y').mp (hy1 ▸ y.2), ?_⟩
  rcases y with ⟨⟨qy, ly⟩, hvy⟩
  dsimp only at hy1; injection hy1 with hq' hl'; subst hq'; subst hl'; rfl

theorem downLoop_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {x : UElem T' s O'} {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates) {w : List ℕ}
    (hs : RoleNFA.Steps A.edges p₁ w p₂) (hw : SubTreeWalk T' s O' x x w x) :
    DownLoop T' s O' A (mState x) p₁ p₂ := by
  induction hn : w.length using Nat.strong_induction_on generalizing p₁ p₂ w x with
  | _ n ih =>
    cases w with
    | nil => exact downLoop_of_eps_steps (mState x) hp₁ hs
    | cons r tl =>
      obtain ⟨q₁, q₂, heps, hre, hrest⟩ := RoleNFA.Steps.split_cons hs
      have hdl0 : DownLoop T' s O' A (mState x) p₁ q₁ :=
        downLoop_of_eps_steps (mState x) hp₁ heps
      cases hw with
      | @cons _ y _ _ _ _ hst hwalk =>
        -- `x → y` is a `TreeStep` with `IsDesc x y`, so it MUST be parent → child
        rcases hst with ⟨q, l, R', Y', jr₁, hr1, hx1, hy1, hjr1⟩ |
          ⟨q, l, R', Y', jr₁, _, hx1, hy1, _⟩
        · have hq : q = x.1.1 := by rw [hx1]
          have hl : l = x.1.2 := by rw [hx1]
          subst hq; subst hl
          obtain ⟨w₁, r₂, w₂, htlEq, hw1, ⟨jr₂, hr2, hjr2⟩, hw2⟩ :=
            subTreeWalk_first_return hy1 hwalk
          subst htlEq
          obtain ⟨q₃, hsw1, hrem⟩ := RoleNFA.Steps.split_append hrest
          obtain ⟨q₄, q₅, heps2, hre2, hsw2⟩ := RoleNFA.Steps.split_cons hrem
          have hq2_lt : q₂ < A.numStates := (hAWF.2 _ hre).2
          have hq5_lt : q₅ < A.numStates := (hAWF.2 _ hre2).2
          have hdl_y : DownLoop T' s O' A (mState y) q₂ q₄ :=
            ih w₁.length (by simp only [List.length_cons, List.length_append] at hn; omega)
              hq2_lt (by simpa using hsw1.trans heps2) hw1 rfl
          have hdl_x2 : DownLoop T' s O' A (mState x) q₅ p₂ :=
            ih w₂.length (by simp only [List.length_cons, List.length_append] at hn; omega)
              hq5_lt hsw2 hw2 rfl
          obtain ⟨hmStep, hmy⟩ := child_mStep_mState hy1
          rw [hmy] at hdl_y
          have hchild := DownLoop.child hmStep ⟨r, jr₁, hre, hr1, hjr1⟩ hdl_y
            ⟨r₂, jr₂, hre2, hr2, hjr2⟩
          exact DownLoop.trans hdl0 (DownLoop.trans hchild hdl_x2)
        · have hlen := hwalk.start_isDesc.length_le
          have : x.1.2.length = y.1.2.length + 1 := by rw [hx1, hy1]; simp
          omega

/-- Walk staying inside anonymous descendants of `root`, ending with a Case 4 jump to `q₂`. -/
inductive AnonSubToRootWalk (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (root : UElem T' s O') (q₂ : NamedRoot T' s O') :
    UElem T' s O' → List ℕ → Prop where
  | jump {x : UElem T' s O'} {q l R Y r jr}
      (hx : IsDesc root x) (hx1 : x.1 = (q, (R, Y) :: l))
      (hr : T'.rIdx r = some jr) (hsat : SatFact T' s O' (.role jr (.anon Y) q₂.rep)) :
      AnonSubToRootWalk T' s O' root q₂ x [r]
  | step {x y : UElem T' s O'} {r : ℕ} {w : List ℕ}
      (hx : IsDesc root x) (hst : TreeStep T' s O' r x y)
      (hrest : AnonSubToRootWalk T' s O' root q₂ y w) :
      AnonSubToRootWalk T' s O' root q₂ x (r :: w)

theorem AnonSubToRootWalk.start_isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {root x : UElem T' s O'} {q₂ : NamedRoot T' s O'} {w : List ℕ}
    (h : AnonSubToRootWalk T' s O' root q₂ x w) : IsDesc root x := by
  cases h with | jump hx _ _ _ => exact hx | step hx _ _ => exact hx

/-- Last-visit decomposition of `AnonSubToRootWalk` at `root`. -/
private theorem anonSubToRootWalk_last_visit {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x : UElem T' s O'} {q₂ : NamedRoot T' s O'} {w : List ℕ}
    (h : AnonSubToRootWalk T' s O' x q₂ x w) :
    (∃ w₁ r q l R Y jr, w = w₁ ++ [r] ∧ SubTreeWalk T' s O' x x w₁ x ∧
      x.1 = (q, (R, Y) :: l) ∧ T'.rIdx r = some jr ∧
      SatFact T' s O' (.role jr (.anon Y) q₂.rep)) ∨
    (∃ w₁ r w₂, ∃ (y : UElem T' s O'), ∃ R' Y' jr, w = w₁ ++ (r :: w₂) ∧
      SubTreeWalk T' s O' x x w₁ x ∧
      y.1 = (x.1.1, (R', Y') :: x.1.2) ∧ T'.rIdx r = some jr ∧ jr ∈ R' ∧
      AnonSubToRootWalk T' s O' y q₂ y w₂) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases h with
    | @jump _ q l R Y r jr _ hx1 hr hsat =>
      exact Or.inl ⟨[], r, q, l, R, Y, jr, rfl, SubTreeWalk.nil (IsDesc.refl x), hx1, hr, hsat⟩
    | @step _ y r tl _ hst hrest =>
      -- `x → y` must be parent → child since `IsDesc x y`
      rcases hst with ⟨q, l, R', Y', jr, hr, hx1, hy1, hjr⟩ |
        ⟨q, l, R', Y', jr, _, hx1, hy1, _⟩
      · have hq : q = x.1.1 := by rw [hx1]
        have hl : l = x.1.2 := by rw [hx1]
        subst hq; subst hl
        -- Either `hrest` stays inside `y`'s subtree, or it returns to `x` at some point
        have hsplit : ∀ u w', AnonSubToRootWalk T' s O' x q₂ u w' → IsDesc y u →
            AnonSubToRootWalk T' s O' y q₂ u w' ∨
            ∃ w₁ r₂ w₂, w' = w₁ ++ (r₂ :: w₂) ∧ SubTreeWalk T' s O' y u w₁ y ∧
              (∃ jr₂, T'.rIdx r₂ = some jr₂ ∧ T'.invFin jr₂ ∈ R') ∧
              AnonSubToRootWalk T' s O' x q₂ x w₂ := by
          intro u w' hu
          induction hu with
          | @jump u q' l' R'' Y'' r' jr' _ hu1 hr' hsat' =>
            intro huy; exact Or.inl (AnonSubToRootWalk.jump huy hu1 hr' hsat')
          | @step u v r' tl' _ hst' hrest' ihu =>
            intro huy
            by_cases hv : v = x
            · rcases hv with rfl
              rcases hst' with ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩ |
                ⟨q', l', R'', Y'', jr', hr', hu1, hv1, hjr'⟩
              · have h1 := huy.length_le
                have h2 : y.1.2.length = v.1.2.length + 1 := by rw [hy1]; simp
                have h3 : v.1.2.length = u.1.2.length + 1 := by rw [hu1, hv1]; simp
                omega
              · have hu_eq : u = y := by
                  have h2 : y.1.2.length = v.1.2.length + 1 := by rw [hy1]; simp
                  have h3 : u.1.2.length = v.1.2.length + 1 := by rw [hu1, hv1]; simp
                  exact huy.eq_of_length_le (by omega)
                rcases hu_eq with rfl
                have hR_eq : R'' = R' := by
                  rw [hy1] at hu1; injection hu1 with _ hl'; injection hl' with hhd _
                  injection hhd with hR _; exact hR.symm
                subst hR_eq
                exact Or.inr ⟨[], r', tl', rfl, SubTreeWalk.nil (IsDesc.refl u),
                  ⟨jr', hr', hjr'⟩, hrest'⟩
            · have hvy : IsDesc y v := by
                rcases hst' with ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩ |
                  ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩
                · exact huy.trans ⟨by rw [hu1, hv1], [(R'', Y'')], by rw [hu1, hv1]; rfl⟩
                · by_cases huy_eq : u = y
                  · subst huy_eq
                    have hvx : v = x := by
                      rw [hy1] at hu1; injection hu1 with hq' hl'; injection hl' with _ ht'
                      exact Subtype.ext (Prod.ext (by rw [hv1]; exact hq'.symm)
                        (by rw [hv1]; exact ht'.symm))
                    exact absurd hvx hv
                  · have hv_par : v = uParent u := by
                      rcases u with ⟨⟨qu, lu⟩, hvu⟩
                      dsimp only at hu1; injection hu1 with hq' hl'; subst hq'; subst hl'
                      exact Subtype.ext hv1
                    rw [hv_par]; exact isDesc_uParent_of_ne huy (Ne.symm huy_eq)
              rcases ihu hvy with hstay | ⟨w₁, r₂, w₂, rfl, h1, h2, h3⟩
              · exact Or.inl (AnonSubToRootWalk.step huy hst' hstay)
              · exact Or.inr ⟨r' :: w₁, r₂, w₂, rfl, SubTreeWalk.cons huy hst' h1, h2, h3⟩
        rcases hsplit y tl hrest (IsDesc.refl y) with hstay | ⟨w₁, r₂, w₂, rfl, hw1, ⟨jr₂, hr2,
          hjr2⟩, hw2⟩
        · exact Or.inr ⟨[], r, tl, y, R', Y', jr, rfl, SubTreeWalk.nil (IsDesc.refl x),
            hy1, hr, hjr, hstay⟩
        · have hxyDesc : IsDesc x y := ⟨by rw [hy1], [(R', Y')], by rw [hy1]; rfl⟩
          have hpre : SubTreeWalk T' s O' x x (r :: (w₁ ++ [r₂])) x := by
            have h1 : SubTreeWalk T' s O' x y (w₁ ++ [r₂]) x := by
              have htrans : ∀ u v w', SubTreeWalk T' s O' x u w' v →
                  ∀ w'', SubTreeWalk T' s O' x v w'' x → SubTreeWalk T' s O' x u (w' ++ w'') x := by
                intro u v w' ha; induction ha with
                | nil _ => intro _ hb; exact hb
                | cons hx' hst' _ ih' => intro _ hb; exact SubTreeWalk.cons hx' hst' (ih' _ hb)
              have hstep_up : SubTreeWalk T' s O' x y [r₂] x :=
                SubTreeWalk.cons hxyDesc
                  (Or.inr ⟨x.1.1, x.1.2, R', Y', jr₂, hr2, hy1, rfl, hjr2⟩)
                  (SubTreeWalk.nil (IsDesc.refl x))
              exact htrans y y w₁ (hw1.mono hxyDesc) [r₂] hstep_up
            exact SubTreeWalk.cons (IsDesc.refl x)
              (Or.inl ⟨x.1.1, x.1.2, R', Y', jr, hr, rfl, hy1, hjr⟩) h1
          have htrans : ∀ u v w', SubTreeWalk T' s O' x u w' v →
              ∀ w'', SubTreeWalk T' s O' x v w'' x → SubTreeWalk T' s O' x u (w' ++ w'') x := by
            intro u v w' ha; induction ha with
            | nil _ => intro _ hb; exact hb
            | cons hx' hst' _ ih' => intro _ hb; exact SubTreeWalk.cons hx' hst' (ih' _ hb)
          rcases ih w₂.length (by simp only [List.length_cons, List.length_append] at hn; omega)
              hw2 rfl with
            ⟨w₃, r₃, q', l', R'', Y'', jr₃, rfl, hw3, hx1', hr3, hsat3⟩ |
            ⟨w₃, r₃, w₄, y', R'', Y'', jr₃, rfl, hw3, hy1', hr3, hjr3, hw4⟩
          · exact Or.inl ⟨(r :: (w₁ ++ [r₂])) ++ w₃, r₃, q', l', R'', Y'', jr₃,
              by simp [List.append_assoc], htrans _ _ _ hpre _ hw3, hx1', hr3, hsat3⟩
          · exact Or.inr ⟨(r :: (w₁ ++ [r₂])) ++ w₃, r₃, w₄, y', R'', Y'', jr₃,
              by simp [List.append_assoc], htrans _ _ _ hpre _ hw3, hy1', hr3, hjr3, hw4⟩
      · have hlen := hrest.start_isDesc.length_le
        have : x.1.2.length = y.1.2.length + 1 := by rw [hx1, hy1]; simp
        omega

theorem subToRoot_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {x : UElem T' s O'} {q₂ : NamedRoot T' s O'} {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates)
    {w : List ℕ} (hs : RoleNFA.Steps A.edges p₁ w p₂)
    (hw : AnonSubToRootWalk T' s O' x q₂ x w) :
    SubToRoot T' s O' A (mState x) p₁ q₂ p₂ := by
  have hepsR : ∀ m p q a b, RoleNFA.Steps A.edges a [] b →
      SubToRoot T' s O' A m p q a → SubToRoot T' s O' A m p q b := by
    intro m p q a b hst
    have hgen : ∀ a' w' b', RoleNFA.Steps A.edges a' w' b' → w' = [] →
        SubToRoot T' s O' A m p q a' → SubToRoot T' s O' A m p q b' := by
      intro a' w' b' hs'
      induction hs' with
      | refl _ => intro _ h; exact h
      | eps he _ ih => intro hw' h; exact ih hw' (SubToRoot.eps_r h he)
      | role _ _ _ => intro hw'; cases hw'
    exact hgen a [] b hst rfl
  induction hn : w.length using Nat.strong_induction_on generalizing x p₁ p₂ w with
  | _ n ih =>
    rcases anonSubToRootWalk_last_visit hw with
      ⟨w₁, r, q, l, R, Y, jr, rfl, hw1, hx1, hr, hsat⟩ |
      ⟨w₁, r, w₂, y, R', Y', jr, rfl, hw1, hy1, hr, hjr, hw2⟩
    · obtain ⟨q₁, q₃, hsw1, hre, heps⟩ := RoleNFA.Steps.split_snoc hs
      have hdl := downLoop_complete hAWF hp₁ hsw1 hw1
      have hmx : mState x = .anon (rawNode (q, l)) R Y := by
        rcases x with ⟨⟨qx, lx⟩, hvx⟩
        dsimp only at hx1; injection hx1 with hq' hl'; subst hq'; subst hl'; rfl
      rw [hmx] at hdl ⊢
      exact hepsR _ _ _ _ _ heps (SubToRoot.direct_jump hdl ⟨r, jr, hre, hr, hsat⟩)
    · obtain ⟨q₁, hsw1, hrem⟩ := RoleNFA.Steps.split_append hs
      obtain ⟨q₃, q₄, heps, hre, hsw2⟩ := RoleNFA.Steps.split_cons hrem
      have hdl := downLoop_complete hAWF hp₁ (by simpa using hsw1.trans heps) hw1
      have hq4_lt : q₄ < A.numStates := (hAWF.2 _ hre).2
      have hsub := ih w₂.length
        (by simp only [List.length_append, List.length_cons] at hn; omega) hq4_lt hsw2 hw2 rfl
      obtain ⟨hmStep, hmy⟩ := child_mStep_mState hy1
      rw [hmy] at hsub
      exact SubToRoot.via_child hdl hmStep ⟨r, jr, hre, hr, hjr⟩ hsub

/-- Walk starting with a Case 5 jump from `q₁` into anonymous descendants of `root`, then walking
via tree edges inside `root`'s subtree to `v`. -/
inductive RootToAnonSubWalk (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (q₁ : NamedRoot T' s O') (root : UElem T' s O') :
    List ℕ → UElem T' s O' → Prop where
  | jump {y : UElem T' s O'} {q l R Y r jr}
      (hy : IsDesc root y) (hy1 : y.1 = (q, (R, Y) :: l))
      (hr : T'.rIdx r = some jr) (hsat : SatFact T' s O' (.role (T'.invFin jr) (.anon Y) q₁.rep)) :
      RootToAnonSubWalk T' s O' q₁ root [r] y
  | snoc {y z : UElem T' s O'} {w : List ℕ} {r : ℕ}
      (hpre : RootToAnonSubWalk T' s O' q₁ root w y)
      (hst : TreeStep T' s O' r y z) (hz : IsDesc root z) :
      RootToAnonSubWalk T' s O' q₁ root (w ++ [r]) z

theorem RootToAnonSubWalk.end_isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {q₁ : NamedRoot T' s O'} {root y : UElem T' s O'} {w : List ℕ}
    (h : RootToAnonSubWalk T' s O' q₁ root w y) : IsDesc root y := by
  cases h with | jump hy _ _ _ => exact hy | snoc _ _ hz => exact hz

private theorem subTreeWalk_snoc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {root x y z : UElem T' s O'} {w : List ℕ} {r : ℕ}
    (h : SubTreeWalk T' s O' root x w y) (hst : TreeStep T' s O' r y z) (hz : IsDesc root z) :
    SubTreeWalk T' s O' root x (w ++ [r]) z := by
  induction h with
  | nil hx => exact SubTreeWalk.cons hx hst (SubTreeWalk.nil hz)
  | cons hx hst' _ ih => exact SubTreeWalk.cons hx hst' (ih hst)

private theorem subTreeWalk_trans {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {root x y z : UElem T' s O'} {w₁ w₂ : List ℕ}
    (h1 : SubTreeWalk T' s O' root x w₁ y) (h2 : SubTreeWalk T' s O' root y w₂ z) :
    SubTreeWalk T' s O' root x (w₁ ++ w₂) z := by
  induction h1 with
  | nil _ => exact h2
  | cons hx hst _ ih => exact SubTreeWalk.cons hx hst (ih h2)

/-- First-visit decomposition of `RootToAnonSubWalk` at `root`. -/
private theorem rootToAnonSubWalk_first_visit {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {q₁ : NamedRoot T' s O'} {x : UElem T' s O'} {w : List ℕ}
    (h : RootToAnonSubWalk T' s O' q₁ x w x) :
    (∃ r w₂ q l R Y jr, w = r :: w₂ ∧
      x.1 = (q, (R, Y) :: l) ∧ T'.rIdx r = some jr ∧
      SatFact T' s O' (.role (T'.invFin jr) (.anon Y) q₁.rep) ∧
      SubTreeWalk T' s O' x x w₂ x) ∨
    (∃ w₁ r w₂, ∃ (y : UElem T' s O'), ∃ R' Y' jr, w = w₁ ++ (r :: w₂) ∧
      y.1 = (x.1.1, (R', Y') :: x.1.2) ∧
      RootToAnonSubWalk T' s O' q₁ y w₁ y ∧
      T'.rIdx r = some jr ∧ T'.invFin jr ∈ R' ∧
      SubTreeWalk T' s O' x x w₂ x) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases h with
    | @jump _ q l R Y r jr _ hx1 hr hsat =>
      exact Or.inl ⟨r, [], q, l, R, Y, jr, rfl, hx1, hr, hsat, SubTreeWalk.nil (IsDesc.refl x)⟩
    | @snoc y _ wpre r hpre hst _ =>
      rcases hst with ⟨q, l, R', Y', jr, _, hy1, hx1, _⟩ |
        ⟨q, l, R', Y', jr, hr, hy1, hx1, hjr⟩
      · have hlen := hpre.end_isDesc.length_le
        have : x.1.2.length = y.1.2.length + 1 := by rw [hy1, hx1]; simp
        omega
      · have hq : q = x.1.1 := by rw [hx1]
        have hl : l = x.1.2 := by rw [hx1]
        subst hq; subst hl
        -- Either `hpre` never visits `x` (stays in `y`'s subtree), or it visits `x` earlier
        have hsplit : ∀ v w', RootToAnonSubWalk T' s O' q₁ x w' v → IsDesc y v →
            RootToAnonSubWalk T' s O' q₁ y w' v ∨
            ∃ w₁ r₂ w₂, w' = w₁ ++ (r₂ :: w₂) ∧
              RootToAnonSubWalk T' s O' q₁ x w₁ x ∧
              (∃ jr₂, T'.rIdx r₂ = some jr₂ ∧ jr₂ ∈ R') ∧
              SubTreeWalk T' s O' y y w₂ v := by
          intro v w' hv
          induction hv with
          | @jump v q' l' R'' Y'' r' jr' _ hv1 hr' hsat' =>
            intro hvy; exact Or.inl (RootToAnonSubWalk.jump hvy hv1 hr' hsat')
          | @snoc u v w'' r' hpre' hst' _ ihv =>
            intro hvy
            by_cases hu : u = x
            · rcases hu with rfl
              rcases hst' with ⟨q', l', R'', Y'', jr', hr', hu1, hv1, hjr'⟩ |
                ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩
              · have hv_eq : v = y := by
                  have h2 : y.1.2.length = u.1.2.length + 1 := by rw [hy1]; simp
                  have h3 : v.1.2.length = u.1.2.length + 1 := by rw [hu1, hv1]; simp
                  exact hvy.eq_of_length_le (by omega)
                rcases hv_eq with rfl
                have hR_eq : R'' = R' := by
                  rw [hy1] at hv1; injection hv1 with _ hl'; injection hl' with hhd _
                  injection hhd with hR _; exact hR.symm
                subst hR_eq
                exact Or.inr ⟨w'', r', [], rfl, hpre', ⟨jr', hr', hjr'⟩,
                  SubTreeWalk.nil (IsDesc.refl v)⟩
              · have h1 := hvy.length_le
                have h2 : y.1.2.length = u.1.2.length + 1 := by rw [hy1]; simp
                have h3 : u.1.2.length = v.1.2.length + 1 := by rw [hu1, hv1]; simp
                omega
            · have huy : IsDesc y u := by
                rcases hst' with ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩ |
                  ⟨q', l', R'', Y'', jr', _, hu1, hv1, _⟩
                · by_cases hvy_eq : v = y
                  · subst hvy_eq
                    have hux : u = x := by
                      rw [hy1] at hv1; injection hv1 with hq' hl'; injection hl' with _ ht'
                      exact Subtype.ext (Prod.ext (by rw [hu1]; exact hq'.symm)
                        (by rw [hu1]; exact ht'.symm))
                    exact absurd hux hu
                  · have hu_par : u = uParent v := by
                      rcases v with ⟨⟨qv, lv⟩, hvv⟩
                      dsimp only at hv1; injection hv1 with hq' hl'; subst hq'; subst hl'
                      exact Subtype.ext hu1
                    rw [hu_par]; exact isDesc_uParent_of_ne hvy (Ne.symm hvy_eq)
                · exact hvy.trans ⟨by rw [hu1, hv1], [(R'', Y'')], by rw [hu1, hv1]; rfl⟩
              rcases ihv huy with hstay | ⟨w₁, r₂, w₂, rfl, h1, h2, h3⟩
              · exact Or.inl (RootToAnonSubWalk.snoc hstay hst' hvy)
              · exact Or.inr ⟨w₁, r₂, w₂ ++ [r'], by simp [List.append_assoc], h1, h2,
                  subTreeWalk_snoc h3 hst' hvy⟩
        rcases hsplit y wpre hpre (IsDesc.refl y) with
          hstay | ⟨w₁, r₂, w₂, rfl, hw1, ⟨jr₂, hr2, hjr2⟩, hw2⟩
        · exact Or.inr ⟨wpre, r, [], y, R', Y', jr, rfl, hy1, hstay, hr, hjr,
            SubTreeWalk.nil (IsDesc.refl x)⟩
        · have hxyDesc : IsDesc x y := ⟨by rw [hy1], [(R', Y')], by rw [hy1]; rfl⟩
          have hsuf : SubTreeWalk T' s O' x x (r₂ :: (w₂ ++ [r])) x := by
            have h1 : SubTreeWalk T' s O' x y (w₂ ++ [r]) x :=
              subTreeWalk_snoc (hw2.mono hxyDesc)
                (Or.inr ⟨x.1.1, x.1.2, R', Y', jr, hr, hy1, rfl, hjr⟩) (IsDesc.refl x)
            exact SubTreeWalk.cons (IsDesc.refl x)
              (Or.inl ⟨x.1.1, x.1.2, R', Y', jr₂, hr2, rfl, hy1, hjr2⟩) h1
          rcases ih w₁.length
              (by simp only [List.length_append, List.length_cons] at hn; omega) hw1 rfl with
            ⟨r₃, w₃, q', l', R'', Y'', jr₃, rfl, hx1', hr3, hsat3, hw3⟩ |
            ⟨w₃, r₃, w₄, y', R'', Y'', jr₃, rfl, hy1', hw3, hr3, hjr3, hw4⟩
          · exact Or.inl ⟨r₃, w₃ ++ (r₂ :: (w₂ ++ [r])), q', l', R'', Y'', jr₃,
              by simp [List.append_assoc], hx1', hr3, hsat3, subTreeWalk_trans hw3 hsuf⟩
          · exact Or.inr ⟨w₃, r₃, w₄ ++ (r₂ :: (w₂ ++ [r])), y', R'', Y'', jr₃,
              by simp [List.append_assoc], hy1', hw3, hr3, hjr3, subTreeWalk_trans hw4 hsuf⟩

theorem rootToSub_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {q₁ : NamedRoot T' s O'} {x : UElem T' s O'} {p₁ p₂ : ℕ}
    {w : List ℕ} (hs : RoleNFA.Steps A.edges p₁ w p₂)
    (hw : RootToAnonSubWalk T' s O' q₁ x w x) :
    RootToSub T' s O' A q₁ p₁ (mState x) p₂ := by
  have hepsL : ∀ a b m p, RoleNFA.Steps A.edges a [] b →
      RootToSub T' s O' A q₁ b m p → RootToSub T' s O' A q₁ a m p := by
    intro a b m p hst
    have hgen : ∀ a' w' b', RoleNFA.Steps A.edges a' w' b' → w' = [] →
        RootToSub T' s O' A q₁ b' m p → RootToSub T' s O' A q₁ a' m p := by
      intro a' w' b' hs'
      induction hs' with
      | refl _ => intro _ h; exact h
      | eps he _ ih => intro hw' h; exact RootToSub.eps_l he (ih hw' h)
      | role _ _ _ => intro hw'; cases hw'
    exact hgen a [] b hst rfl
  induction hn : w.length using Nat.strong_induction_on generalizing x p₁ p₂ w with
  | _ n ih =>
    rcases rootToAnonSubWalk_first_visit hw with
      ⟨r, w₂, q, l, R, Y, jr, rfl, hx1, hr, hsat, hw2⟩ |
      ⟨w₁, r, w₂, y, R', Y', jr, rfl, hy1, hw1, hr, hjr, hw2⟩
    · obtain ⟨q₃, q₄, heps, hre, hsw2⟩ := RoleNFA.Steps.split_cons hs
      have hq4_lt : q₄ < A.numStates := (hAWF.2 _ hre).2
      have hdl := downLoop_complete hAWF hq4_lt hsw2 hw2
      have hmx : mState x = .anon (rawNode (q, l)) R Y := by
        rcases x with ⟨⟨qx, lx⟩, hvx⟩
        dsimp only at hx1; injection hx1 with hq' hl'; subst hq'; subst hl'; rfl
      rw [hmx] at hdl ⊢
      exact hepsL _ _ _ _ heps (RootToSub.direct_jump ⟨r, jr, hre, hr, hsat⟩ hdl)
    · obtain ⟨q₃, hsw1, hrem⟩ := RoleNFA.Steps.split_append hs
      obtain ⟨q₄, q₅, heps, hre, hsw2⟩ := RoleNFA.Steps.split_cons hrem
      have hsub := ih w₁.length
        (by simp only [List.length_append, List.length_cons] at hn; omega)
        (by simpa using hsw1.trans heps) hw1 rfl
      have hq5_lt : q₅ < A.numStates := (hAWF.2 _ hre).2
      have hdl := downLoop_complete hAWF hq5_lt hsw2 hw2
      obtain ⟨hmStep, hmy⟩ := child_mStep_mState hy1
      rw [hmy] at hsub
      exact RootToSub.via_child hmStep hsub ⟨r, jr, hre, hr, hjr⟩ hdl

/-! ### Completeness of `RootToRoot` and Minimum-Depth Tree Walk Splitting -/

/-- A `RoleWalk` on `U` whose vertices are ALL anonymous (`u.1.2 ≠ []`), hence every step is a
`TreeStep` and all vertices lie in the same tree. -/
theorem anon_roleWalk_min_depth {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'}
    {x y : UElem T' s O'} {w : List ℕ}
    (hroles : ∀ r ∈ w, r ∈ T'.roles)
    (hw : RoleWalk (forestInterp T' s O' a₀ ha₀) x w y)
    (hnoRoot : ∀ z w₁ w₂, w = w₁ ++ w₂ →
      RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ z →
      RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ y → z.1.2 ≠ []) :
    ∃ u w₁ w₂, w = w₁ ++ w₂ ∧
      SubTreeWalk T' s O' u x w₁ u ∧ SubTreeWalk T' s O' u u w₂ y ∧ u.1.2 ≠ [] := by
  -- Induct on `w`, maintaining minimum-depth node `u` visited along the walk
  induction hw with
  | nil a =>
    exact ⟨a, [], [], rfl, SubTreeWalk.nil (IsDesc.refl a), SubTreeWalk.nil (IsDesc.refl a),
      hnoRoot a [] [] rfl (RoleWalk.nil a) (RoleWalk.nil a)⟩
  | @cons a b c r tl hr hrest ih =>
    have ha_ne : a.1.2 ≠ [] := hnoRoot a [] (r :: tl) rfl (RoleWalk.nil a) (RoleWalk.cons hr hrest)
    have hb_ne : b.1.2 ≠ [] := hnoRoot b [r] tl rfl
      (RoleWalk.cons hr (RoleWalk.nil b)) hrest
    obtain ⟨jr, hjr⟩ := T'.rIdx_some_of_mem (hroles r List.mem_cons_self)
    have hrU := (forestInterp_role_iff hjr a b).mp hr
    have hst : TreeStep T' s O' r a b := by
      rcases hrU with ⟨_, _, ha1, _, _⟩ | ⟨q, l, R, Y, ha1, hb1, hmem⟩ |
        ⟨q, l, R, Y, ha1, hb1, hmem⟩ | ⟨_, _, _, _, _, _, hb1, _⟩ | ⟨_, _, _, _, _, ha1, _, _⟩
      · exact absurd (by rw [ha1]) ha_ne
      · exact Or.inl ⟨q, l, R, Y, jr, hjr, ha1, hb1, hmem⟩
      · exact Or.inr ⟨q, l, R, Y, jr, hjr, ha1, hb1, hmem⟩
      · exact absurd (by rw [hb1]) hb_ne
      · exact absurd (by rw [ha1]) ha_ne
    have hnoRoot' : ∀ z w₁ w₂, tl = w₁ ++ w₂ →
        RoleWalk (forestInterp T' s O' a₀ ha₀) b w₁ z →
        RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ c → z.1.2 ≠ [] :=
      fun z w₁ w₂ htl h1 h2 => hnoRoot z (r :: w₁) w₂ (by rw [htl]; rfl) (RoleWalk.cons hr h1) h2
    obtain ⟨u, w₁, w₂, rfl, h1, h2, hu_ne⟩ :=
      ih (fun r' hr' => hroles r' (List.mem_cons_of_mem _ hr')) hnoRoot'
    -- Compare `a` and `u` using `TreeStep r a b` and `IsDesc u b`
    rcases hst with ⟨q, l, R, Y, jr', hr', ha1, hb1, hmem⟩ |
      ⟨q, l, R, Y, jr', hr', ha1, hb1, hmem⟩
    · -- `b` is a child of `a`, and `IsDesc u b`
      by_cases hub : u = b
      · subst hub
        -- `a` is parent of `u`, so `a` is the new minimum-depth node!
        have hau : IsDesc a u := ⟨by rw [ha1, hb1], [(R, Y)], by rw [ha1, hb1]; rfl⟩
        exact ⟨a, [], r :: (w₁ ++ w₂), rfl, SubTreeWalk.nil (IsDesc.refl a),
          SubTreeWalk.cons (IsDesc.refl a) (Or.inl ⟨q, l, R, Y, jr', hr', ha1, hb1, hmem⟩)
            (subTreeWalk_trans (h1.mono hau) (h2.mono hau)), ha_ne⟩
      · have hua : IsDesc u a := by
          have ha_par : a = uParent b := by
            rcases b with ⟨⟨qb, lb⟩, hvb⟩
            dsimp only at hb1; injection hb1 with hq' hl'; subst hq'; subst hl'
            exact Subtype.ext ha1
          rw [ha_par]; exact isDesc_uParent_of_ne h1.start_isDesc hub
        exact ⟨u, r :: w₁, w₂, rfl,
          SubTreeWalk.cons hua (Or.inl ⟨q, l, R, Y, jr', hr', ha1, hb1, hmem⟩) h1, h2, hu_ne⟩
    · -- `a` is a child of `b`, and `IsDesc u b`, so `IsDesc u a`
      have hua : IsDesc u a := h1.start_isDesc.trans
        ⟨by rw [ha1, hb1], [(R, Y)], by rw [ha1, hb1]; rfl⟩
      exact ⟨u, r :: w₁, w₂, rfl,
        SubTreeWalk.cons hua (Or.inr ⟨q, l, R, Y, jr', hr', ha1, hb1, hmem⟩) h1, h2, hu_ne⟩

/-- Convert a `RoleWalk` whose interior vertices are anonymous into `RootToRoot` completeness. -/
theorem rootToRoot_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA} (hAWF : A.WellFormed)
    (hAroles : ∀ e ∈ A.edges, ∀ r, e.2.1 = some r → r ∈ T'.roles)
    {q₁ q₂ : NamedRoot T' s O'} {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates) {w : List ℕ}
    (hs : RoleNFA.Steps A.edges p₁ w p₂)
    (hw : RoleWalk (forestInterp T' s O' a₀ ha₀)
      ⟨(q₁, []), validPath_nil q₁⟩ w ⟨(q₂, []), validPath_nil q₂⟩) :
    RootToRoot T' s O' A q₁ p₁ q₂ p₂ := by
  have hsteps_roles : ∀ a u b, RoleNFA.Steps A.edges a u b → ∀ r ∈ u, r ∈ T'.roles := by
    intro a u b hst
    induction hst with
    | refl _ => intro _ h; cases h
    | eps _ _ ih => exact ih
    | role hr _ ih =>
      intro r' hr'; rcases List.mem_cons.mp hr' with rfl | htl
      · exact hAroles _ hr _ rfl
      · exact ih r' htl
  have hsteps_lt : ∀ a u b, a < A.numStates → RoleNFA.Steps A.edges a u b → b < A.numStates := by
    intro a u b ha hst
    induction hst with
    | refl _ => exact ha
    | eps he _ ih => exact ih (hAWF.2 _ he).2
    | role hr _ ih => exact ih (hAWF.2 _ hr).2
  induction hn : w.length using Nat.strong_induction_on generalizing q₁ q₂ p₁ p₂ w with
  | _ n ih =>
    cases w with
    | nil =>
      cases hw
      exact RootToRoot.down (downLoop_of_eps_steps _ hp₁ hs)
    | cons r tl =>
      -- Check if there is a strictly intermediate root visited
      by_cases hmid : ∃ (qm : NamedRoot T' s O'), ∃ w₁ w₂,
          r :: tl = w₁ ++ w₂ ∧ w₁ ≠ [] ∧ w₂ ≠ [] ∧
          RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₁, []), validPath_nil q₁⟩ w₁
            ⟨(qm, []), validPath_nil qm⟩ ∧
          RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(qm, []), validPath_nil qm⟩ w₂
            ⟨(q₂, []), validPath_nil q₂⟩
      · obtain ⟨qm, w₁, w₂, heq, hw1ne, hw2ne, hw1, hw2⟩ := hmid
        rw [heq] at hs
        obtain ⟨pm, hs1, hs2⟩ := RoleNFA.Steps.split_append hs
        have hlen1 : w₁.length < n := by
          have := congrArg List.length heq; rw [List.length_append] at this
          have : 0 < w₂.length := List.length_pos_of_ne_nil hw2ne; omega
        have hlen2 : w₂.length < n := by
          have := congrArg List.length heq; rw [List.length_append] at this
          have : 0 < w₁.length := List.length_pos_of_ne_nil hw1ne; omega
        exact RootToRoot.trans
          (ih w₁.length hlen1 hp₁ hs1 hw1 rfl)
          (ih w₂.length hlen2 (hsteps_lt _ _ _ hp₁ hs1) hs2 hw2 rfl)
      · -- No strictly intermediate root!
        cases hw with
        | @cons _ b _ _ _ hr1 hrest =>
          cases tl with
          | nil =>
            -- Single step `q₁ → q₂` (Case 1)
            cases hrest
            obtain ⟨qa, qb, heps1, hre, heps2⟩ := RoleNFA.Steps.split_cons hs
            obtain ⟨jr, hjr⟩ := T'.rIdx_some_of_mem (hAroles _ hre r rfl)
            rw [forestInterp_role_iff hjr] at hr1
            have hsat : SatFact T' s O' (.role jr q₁.rep q₂.rep) := by
              rcases hr1 with ⟨q₁', q₂', h1, h2, hs'⟩ | ⟨_, _, _, _, _, h2, _⟩ |
                ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, _, h2, _⟩
              · injection h1 with hq1 _; injection h2 with hq2 _; subst hq1; subst hq2; exact hs'
              · cases h2
              · cases h1
              · cases h1
              · cases h2
            have hqb_lt : qb < A.numStates := (hAWF.2 _ hre).2
            exact RootToRoot.trans (RootToRoot.down (downLoop_of_eps_steps _ hp₁ heps1))
              (RootToRoot.trans (RootToRoot.named_edge ⟨r, jr, hre, hjr, hsat⟩)
                (RootToRoot.down (downLoop_of_eps_steps _ hqb_lt heps2)))
          | cons r₂ tl₂ =>
            -- At least 2 steps: split off last step `c → q₂`, interior `b ⇝ c` is all anonymous!
            have hsplit_last : ∀ (x : UElem T' s O') (u : List ℕ) (z : UElem T' s O'),
                u ≠ [] → RoleWalk (forestInterp T' s O' a₀ ha₀) x u z →
                ∃ u' r_last y, u = u' ++ [r_last] ∧
                  RoleWalk (forestInterp T' s O' a₀ ha₀) x u' y ∧
                  (forestInterp T' s O' a₀ ha₀).interp (rolePred r_last) [y, z] := by
              intro x u z hne hwk
              induction hwk with
              | nil _ => exact absurd rfl hne
              | @cons a' b' c' r' tl' hr' hrest' ih' =>
                cases tl' with
                | nil => cases hrest'; exact ⟨[], r', a', rfl, RoleWalk.nil a', hr'⟩
                | cons r'' tl'' =>
                  obtain ⟨u', rl, y, heq', hw', hrl⟩ := ih' (List.cons_ne_nil _ _)
                  exact ⟨r' :: u', rl, y, by rw [heq']; rfl, RoleWalk.cons hr' hw', hrl⟩
            obtain ⟨wmid, r_last, c, htl_eq, hmidW, hlast⟩ :=
              hsplit_last b (r₂ :: tl₂) _ (List.cons_ne_nil _ _) hrest
            have hnoRootMid : ∀ z w₁ w₂, wmid = w₁ ++ w₂ →
                RoleWalk (forestInterp T' s O' a₀ ha₀) b w₁ z →
                RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ c → z.1.2 ≠ [] := by
              intro z w₁ w₂ hwmid hw1 hw2 hz
              rcases z with ⟨⟨qz, lz⟩, hvz⟩
              dsimp only at hz; subst hz
              exact hmid ⟨qz, r :: w₁, w₂ ++ [r_last],
                by rw [htl_eq, hwmid]; simp [List.append_assoc],
                List.cons_ne_nil _ _, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
                RoleWalk.cons hr1 hw1, hw2.trans (RoleWalk.cons hlast (RoleWalk.nil _))⟩
            have hmid_roles : ∀ z ∈ wmid, z ∈ T'.roles := fun z hz =>
              hsteps_roles p₁ (r :: (r₂ :: tl₂)) p₂ hs z
                (List.mem_cons_of_mem _ (by rw [htl_eq]; exact List.mem_append_left _ hz))
            obtain ⟨u, w₁, w₂, hwmid_eq, hbu, huc, hu_ne⟩ :=
              anon_roleWalk_min_depth hmid_roles hmidW hnoRootMid
            -- Split `hs` into `p₁ -[r]-> qa -[w₁]-> qm -[w₂]-> qb -[r_last]-> p₂`
            rw [htl_eq, hwmid_eq] at hs
            obtain ⟨q_a0, q_a1, heps0, hre1, hs_after1⟩ := RoleNFA.Steps.split_cons hs
            obtain ⟨q_b0, q_b1, hs_mid, hre2, heps2⟩ := RoleNFA.Steps.split_snoc hs_after1
            obtain ⟨q_m, hs_w1, hs_w2⟩ := RoleNFA.Steps.split_append hs_mid
            have hqa1_lt : q_a1 < A.numStates := (hAWF.2 _ hre1).2
            have hqm_lt : q_m < A.numStates := hsteps_lt _ _ _ hqa1_lt hs_w1
            have hqb1_lt : q_b1 < A.numStates := (hAWF.2 _ hre2).2
            -- Classify first step `q₁ → b` (Case 2 or Case 5) and last step `c → q₂` (Case 3 or 4)
            obtain ⟨jr1, hjr1⟩ := T'.rIdx_some_of_mem (hAroles _ hre1 r rfl)
            obtain ⟨jr2, hjr2⟩ := T'.rIdx_some_of_mem (hAroles _ hre2 r_last rfl)
            rw [forestInterp_role_iff hjr1] at hr1
            rw [forestInterp_role_iff hjr2] at hlast
            have hb_ne : b.1.2 ≠ [] := hnoRootMid b [] wmid rfl (RoleWalk.nil b) hmidW
            have hc_ne : c.1.2 ≠ [] := hnoRootMid c wmid [] (by simp) hmidW (RoleWalk.nil c)
            -- Wrap prefix ε-steps and suffix ε-steps
            suffices hcore : RootToRoot T' s O' A q₁ q_a0 q₂ q_b1 by
              exact RootToRoot.trans (RootToRoot.down (downLoop_of_eps_steps _ hp₁ heps0))
                (RootToRoot.trans hcore (RootToRoot.down (downLoop_of_eps_steps _ hqb1_lt heps2)))
            -- Build `SubToRoot` or `EdgeUp` for the right half `u ⇝ c → q₂`
            have hSubTree_to_Anon : ∀ {v : UElem T' s O'} {w' : List ℕ}
                {q' l' R'' Y''}, SubTreeWalk T' s O' u v w' c →
                c.1 = (q', (R'', Y'') :: l') →
                SatFact T' s O' (.role jr2 (.anon Y'') q₂.rep) →
                AnonSubToRootWalk T' s O' u q₂ v (w' ++ [r_last]) := by
              intro v w' q' l' R'' Y'' hsw hc1 hsat
              have hgen : ∀ a w'' z, SubTreeWalk T' s O' u a w'' z → z = c →
                  AnonSubToRootWalk T' s O' u q₂ a (w'' ++ [r_last]) := by
                intro a w'' z ha
                induction ha with
                | nil hx =>
                  intro hzc; subst hzc; exact AnonSubToRootWalk.jump hx hc1 hjr2 hsat
                | cons hx hst _ ihs =>
                  intro hzc; exact AnonSubToRootWalk.step hx hst (ihs hzc)
              exact hgen v w' c hsw rfl
            have hSubTree_to_RootSub : ∀ {v : UElem T' s O'} {w' : List ℕ}
                {q' l' R'' Y''}, SubTreeWalk T' s O' u b w' v →
                b.1 = (q', (R'', Y'') :: l') →
                SatFact T' s O' (.role (T'.invFin jr1) (.anon Y'') q₁.rep) →
                RootToAnonSubWalk T' s O' q₁ u (r :: w') v := by
              intro v w' q' l' R'' Y'' hsw hb1 hsat
              have hgen : ∀ x' w'' v', SubTreeWalk T' s O' u x' w'' v' →
                  ∀ w0, RootToAnonSubWalk T' s O' q₁ u w0 x' →
                  RootToAnonSubWalk T' s O' q₁ u (w0 ++ w'') v' := by
                intro x' w'' v' ha
                induction ha with
                | nil _ => intro w0 h0; simpa using h0
                | cons _ hst hrst ih' =>
                  intro w0 h0
                  have h1 := ih' (w0 ++ [_]) (RootToAnonSubWalk.snoc h0 hst hrst.start_isDesc)
                  simpa [List.append_assoc] using h1
              exact hgen b w' v hsw [r] (RootToAnonSubWalk.jump hsw.start_isDesc hb1 hjr1 hsat)
            rcases hr1 with ⟨_, _, _, hb1, _⟩ | ⟨q', l', R1, Y1, hq1', hb1, hmem1⟩ |
              ⟨_, _, _, _, hq1', _, _⟩ | ⟨_, _, _, _, _, hq1', _, _⟩ |
              ⟨q1', q', l', R1, Y1, hq1', hb1, hsat1⟩
            · exact absurd (by rw [hb1]) hb_ne
            · -- First step is Case 2: `b = (q₁, [(R1, Y1)])`, so `b.1.2.length = 1`
              injection hq1' with hq1eq hl1eq; subst hq1eq; subst hl1eq
              have hub : u = b := by
                have hle := hbu.start_isDesc.length_le
                have hpos : 0 < u.1.2.length := List.length_pos_of_ne_nil hu_ne
                have hb1len : b.1.2.length = 1 := by rw [hb1]; rfl
                exact (hbu.start_isDesc.eq_of_length_le (by omega)).symm
              subst hub
              have hmb : mState u = .anon q₁.rep R1 Y1 := by
                rcases u with ⟨⟨qb, lb⟩, hvb⟩
                dsimp only at hb1; injection hb1 with hq' hl'; subst hq'; subst hl'; rfl
              have hmStep1 : MStep T' s O' (.root q₁) (.anon q₁.rep R1 Y1) :=
                (validPath_step_iff_mStep ⟨(q₁, []), validPath_nil q₁⟩ R1 Y1).mp (hb1 ▸ u.2)
              -- Now classify last step `c → q₂` (Case 3 or Case 4)
              rcases hlast with ⟨_, _, hc1, _, _⟩ | ⟨_, _, _, _, _, hq2', _⟩ |
                ⟨q2', l2', R2, Y2, hc1, hq2', hmem2⟩ |
                ⟨q', l', R2, Y2, q2', hc1, hq2', hsat2⟩ | ⟨_, _, _, _, _, hc1, _, _⟩
              · exact absurd (by rw [hc1]) hc_ne
              · cases hq2'
              · -- Case 3: `c = (q₂, [(R2, Y2)])`; depth 1 + `IsDesc u c` forces `c = u`, `q₂ = q₁`
                injection hq2' with hq2eq hl2eq; subst hq2eq; subst hl2eq
                have hcb : c = u := by
                  have hle := huc.end_isDesc.length_le
                  have hblen : u.1.2.length = 1 := by rw [hb1]; rfl
                  have hclen : c.1.2.length = 1 := by rw [hc1]; rfl
                  exact huc.end_isDesc.eq_of_length_le (by omega)
                subst hcb
                rw [hb1] at hc1; injection hc1 with hqeq hlist
                injection hlist with hpair _; injection hpair with hReq _
                subst hqeq; subst hReq
                have hdl := downLoop_complete hAWF hqa1_lt hs_mid (subTreeWalk_trans hbu huc)
                rw [hmb] at hdl
                exact RootToRoot.down (DownLoop.child hmStep1 ⟨r, jr1, hre1, hjr1, hmem1⟩ hdl
                  ⟨r_last, jr2, hre2, hjr2, hmem2⟩)
              · -- Case 4: `c → q₂` via `AnonSubToRootWalk` from `u`
                injection hq2' with hq2eq _; subst hq2eq
                have hwalkB : AnonSubToRootWalk T' s O' u q₂ u ((w₁ ++ w₂) ++ [r_last]) :=
                  hSubTree_to_Anon (subTreeWalk_trans hbu huc) hc1 hsat2
                have hsub := subToRoot_complete hAWF hqa1_lt
                  (hs_mid.trans (RoleNFA.Steps.role hre2 (RoleNFA.Steps.refl _))) hwalkB
                rw [hmb] at hsub
                exact RootToRoot.via_child hmStep1 ⟨r, jr1, hre1, hjr1, hmem1⟩ hsub
              · exact absurd (by rw [hc1]) hc_ne
            · cases hq1'
            · cases hq1'
            · -- First step is Case 5: `q₁ → b` via `RootToAnonSubWalk` to `u`
              injection hq1' with hq1eq _; subst hq1eq
              have hr2u := rootToSub_complete hAWF (RoleNFA.Steps.role hre1 hs_w1)
                (hSubTree_to_RootSub hbu hb1 hsat1)
              -- Now classify last step `c → q₂` (Case 3 or Case 4)
              rcases hlast with ⟨_, _, hc1, _, _⟩ | ⟨_, _, _, _, _, hq2', _⟩ |
                ⟨q2', l2', R2, Y2, hc1, hq2', hmem2⟩ |
                ⟨q', l', R2, Y2, q2', hc1, hq2', hsat2⟩ | ⟨_, _, _, _, _, hc1, _, _⟩
              · exact absurd (by rw [hc1]) hc_ne
              · cases hq2'
              · -- Case 3: `c = (q₂, [(R2, Y2)])` has depth 1, so `u = c`!
                injection hq2' with hq2eq hl2eq; subst hq2eq; subst hl2eq
                have huc_eq : c = u := by
                  have hpos : 0 < u.1.2.length := List.length_pos_of_ne_nil hu_ne
                  have hclen : c.1.2.length = 1 := by rw [hc1]; rfl
                  exact huc.end_isDesc.eq_of_length_le (by omega)
                subst huc_eq
                have hmc : mState c = .anon q₂.rep R2 Y2 := by
                  rcases c with ⟨⟨qc, lc⟩, hvc⟩
                  dsimp only at hc1; injection hc1 with hq' hl'; subst hq'; subst hl'; rfl
                have hmStep2 : MStep T' s O' (.root q₂) (.anon q₂.rep R2 Y2) :=
                  (validPath_step_iff_mStep ⟨(q₂, []), validPath_nil q₂⟩ R2 Y2).mp (hc1 ▸ c.2)
                have hr2c := rootToSub_complete hAWF (RoleNFA.Steps.role hre1 hs_mid)
                  (hSubTree_to_RootSub (subTreeWalk_trans hbu huc) hb1 hsat1)
                rw [hmc] at hr2c
                exact RootToRoot.via_jump_up hmStep2 hr2c ⟨r_last, jr2, hre2, hjr2, hmem2⟩
              · -- Case 4: `c → q₂` via `SubToRoot` from `u`!
                injection hq2' with hq2eq _; subst hq2eq
                have hsub := subToRoot_complete hAWF hqm_lt
                  (hs_w2.trans (RoleNFA.Steps.role hre2 (RoleNFA.Steps.refl _)))
                  (hSubTree_to_Anon huc hc1 hsat2)
                have hreach : ReachableMState T' s O' (mState u) :=
                  (reachableMState_iff_exists_uElem _).mpr ⟨u, rfl⟩
                exact RootToRoot.via_jump_jump hreach hr2u hsub
              · exact absurd (by rw [hc1]) hc_ne

end Papers.arxiv_2203_09361
