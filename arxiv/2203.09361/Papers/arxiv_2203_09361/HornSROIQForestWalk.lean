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

public import Papers.arxiv_2203_09361.HornSROIQForestComp

/-!
# Up/Down Tree Walks, Role-Walk Decomposition, and Compressed-Edge Reachability

This module builds on `HornSROIQForestComp` to prove:
1. `UpWalk` and `DnWalk` along ancestor-descendant branches (soundness, transitivity, splitting,
   and completeness from `SubTreeWalk`).
2. `roleWalk_decomp_iff`: exact decomposition of NFA-accepted `RoleWalk`s in `forestInterp` into
   either a root-free `UpWalk`/`DnWalk` pair or a root-touching 5-piece walk through `SubToRoot`,
   `RootToRoot`, and `RootToSub`.
3. `ChainStep1` and `ChainReachPos`: exact simultaneous finite Markov-product reachability for
   multiple `UpWalk` and `DnWalk` demands traversing a compressed Steiner tree edge.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Helper Bounds on NFA States -/

theorem RoleNFA.Steps.end_lt {A : RoleNFA} (hAWF : A.WellFormed) {p q : ℕ} {w : List ℕ}
    (hp : p < A.numStates) (h : RoleNFA.Steps A.edges p w q) : q < A.numStates := by
  induction h with
  | refl _ => exact hp
  | eps he _ ih => exact ih (hAWF.2 _ he).2
  | role hr _ ih => exact ih (hAWF.2 _ hr).2

theorem RoleNFA.Steps.roles_mem {T' : HornALCHOIQTBox} {A : RoleNFA}
    (hAroles : ∀ e ∈ A.edges, ∀ r, e.2.1 = some r → r ∈ T'.roles)
    {p q : ℕ} {w : List ℕ} (h : RoleNFA.Steps A.edges p w q) :
    ∀ r ∈ w, r ∈ T'.roles := by
  induction h with
  | refl _ => intro _ hr; cases hr
  | eps _ _ ih => exact ih
  | role hr _ ih =>
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | htl
    · exact hAroles _ hr _ rfl
    · exact ih r' htl

theorem DownLoop.end_lt {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed) {m : MState T' s O'} {p₁ p₂ : ℕ}
    (h : DownLoop T' s O' A m p₁ p₂) : p₂ < A.numStates := by
  induction h with
  | refl _ hp => exact hp
  | eps _ he => exact (hAWF.2 _ he).2
  | trans _ _ _ ih2 => exact ih2
  | child _ _ _ hup _ => obtain ⟨_, _, he, _, _⟩ := hup; exact (hAWF.2 _ he).2

theorem DownLoop.start_lt {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed) {m : MState T' s O'} {p₁ p₂ : ℕ}
    (h : DownLoop T' s O' A m p₁ p₂) : p₁ < A.numStates := by
  induction h with
  | refl _ hp => exact hp
  | eps _ he => exact (hAWF.2 _ he).1
  | trans _ _ ih1 _ => exact ih1
  | child _ hdn _ _ _ => obtain ⟨_, _, he, _, _⟩ := hdn; exact (hAWF.2 _ he).1

/-! ### Upward and Downward Tree Walks (`UpWalk` and `DnWalk`) -/

/-- Upward walk from `x` to ancestor `y` staying inside `y`'s subtree, summarized by `DownLoop`
and `EdgeUp` at each parent step. -/
inductive UpWalk (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    UElem T' s O' → UElem T' s O' → ℕ → ℕ → Prop where
  | refl {x : UElem T' s O'} {p₁ p₂ : ℕ} :
      DownLoop T' s O' A (mState x) p₁ p₂ →
      UpWalk T' s O' A x x p₁ p₂
  | step {x y z : UElem T' s O'} {R Y p₁ p₂ p₃ p₄} :
      x.1 = (y.1.1, (R, Y) :: y.1.2) →
      DownLoop T' s O' A (mState x) p₁ p₂ →
      EdgeUp T' A R p₂ p₃ →
      UpWalk T' s O' A y z p₃ p₄ →
      UpWalk T' s O' A x z p₁ p₄

/-- Downward walk from ancestor `y` to descendant `x` staying inside `y`'s subtree, summarized by
`DownLoop` and `EdgeDown` at each child step. -/
inductive DnWalk (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA) :
    UElem T' s O' → UElem T' s O' → ℕ → ℕ → Prop where
  | refl {x : UElem T' s O'} {p₁ p₂ : ℕ} :
      DownLoop T' s O' A (mState x) p₁ p₂ →
      DnWalk T' s O' A x x p₁ p₂
  | step {y z x : UElem T' s O'} {R Y p₁ p₂ p₃ p₄} :
      z.1 = (y.1.1, (R, Y) :: y.1.2) →
      DownLoop T' s O' A (mState y) p₁ p₂ →
      EdgeDown T' A R p₂ p₃ →
      DnWalk T' s O' A z x p₃ p₄ →
      DnWalk T' s O' A y x p₁ p₄

theorem UpWalk.isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {x y : UElem T' s O'} {p₁ p₂ : ℕ} (h : UpWalk T' s O' A x y p₁ p₂) : IsDesc y x := by
  induction h with
  | refl _ => exact IsDesc.refl _
  | @step x y z R Y _ _ _ _ hpar _ _ _ ih =>
    exact ih.trans ⟨by rw [hpar], [(R, Y)], by rw [hpar]; rfl⟩

theorem DnWalk.isDesc {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {y x : UElem T' s O'} {p₁ p₂ : ℕ} (h : DnWalk T' s O' A y x p₁ p₂) : IsDesc y x := by
  induction h with
  | refl _ => exact IsDesc.refl _
  | @step y z x R Y _ _ _ _ hpar _ _ _ ih =>
    exact IsDesc.trans ⟨by rw [hpar], [(R, Y)], by rw [hpar]; rfl⟩ ih

theorem UpWalk.downLoop_left {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {x y : UElem T' s O'} {p₀ p₁ p₂ : ℕ}
    (hdl : DownLoop T' s O' A (mState x) p₀ p₁) (h : UpWalk T' s O' A x y p₁ p₂) :
    UpWalk T' s O' A x y p₀ p₂ := by
  cases h with
  | refl hdl' => exact UpWalk.refl (DownLoop.trans hdl hdl')
  | step hpar hdl' hup hrest => exact UpWalk.step hpar (DownLoop.trans hdl hdl') hup hrest

theorem UpWalk.downLoop_right {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {x y : UElem T' s O'} {p₁ p₂ p₃ : ℕ}
    (h : UpWalk T' s O' A x y p₁ p₂) (hdl : DownLoop T' s O' A (mState y) p₂ p₃) :
    UpWalk T' s O' A x y p₁ p₃ := by
  induction h with
  | refl hdl' => exact UpWalk.refl (DownLoop.trans hdl' hdl)
  | step hpar hdl' hup _ ih => exact UpWalk.step hpar hdl' hup (ih hdl)

theorem DnWalk.downLoop_left {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {y x : UElem T' s O'} {p₀ p₁ p₂ : ℕ}
    (hdl : DownLoop T' s O' A (mState y) p₀ p₁) (h : DnWalk T' s O' A y x p₁ p₂) :
    DnWalk T' s O' A y x p₀ p₂ := by
  cases h with
  | refl hdl' => exact DnWalk.refl (DownLoop.trans hdl hdl')
  | step hpar hdl' hdn hrest => exact DnWalk.step hpar (DownLoop.trans hdl hdl') hdn hrest

theorem DnWalk.downLoop_right {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {y x : UElem T' s O'} {p₁ p₂ p₃ : ℕ}
    (h : DnWalk T' s O' A y x p₁ p₂) (hdl : DownLoop T' s O' A (mState x) p₂ p₃) :
    DnWalk T' s O' A y x p₁ p₃ := by
  induction h with
  | refl hdl' => exact DnWalk.refl (DownLoop.trans hdl' hdl)
  | step hpar hdl' hdn _ ih => exact DnWalk.step hpar hdl' hdn (ih hdl)

theorem UpWalk.trans {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {x y z : UElem T' s O'} {p₁ p₂ p₃ : ℕ}
    (h1 : UpWalk T' s O' A x y p₁ p₂) (h2 : UpWalk T' s O' A y z p₂ p₃) :
    UpWalk T' s O' A x z p₁ p₃ := by
  induction h1 with
  | refl hdl => exact h2.downLoop_left hdl
  | step hpar hdl hup _ ih => exact UpWalk.step hpar hdl hup (ih h2)

theorem DnWalk.trans {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {A : RoleNFA}
    {z y x : UElem T' s O'} {p₁ p₂ p₃ : ℕ}
    (h1 : DnWalk T' s O' A z y p₁ p₂) (h2 : DnWalk T' s O' A y x p₂ p₃) :
    DnWalk T' s O' A z x p₁ p₃ := by
  induction h1 with
  | refl hdl => exact h2.downLoop_left hdl
  | step hpar hdl hdn _ ih => exact DnWalk.step hpar hdl hdn (ih h2)

theorem UpWalk.sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA} {x y : UElem T' s O'} {p₁ p₂ : ℕ}
    (h : UpWalk T' s O' A x y p₁ p₂) :
    ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧ RoleWalk (forestInterp T' s O' a₀ ha₀) x w y := by
  induction h with
  | refl hdl => exact downLoop_sound hdl _ rfl
  | @step x y z R Y _ _ _ _ hpar hdl hup _ ih =>
    obtain ⟨w₁, hs1, hw1⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl x rfl
    obtain ⟨r, jr, hre, hr, hjr⟩ := hup
    obtain ⟨w₂, hs2, hw2⟩ := ih
    have hxy : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [x, y] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inr (Or.inl ⟨y.1.1, y.1.2, R, Y, hpar, rfl, hjr⟩))
    exact ⟨w₁ ++ (r :: w₂), hs1.trans (RoleNFA.Steps.role hre hs2),
      hw1.trans (RoleWalk.cons hxy hw2)⟩

theorem DnWalk.sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA} {y x : UElem T' s O'} {p₁ p₂ : ℕ}
    (h : DnWalk T' s O' A y x p₁ p₂) :
    ∃ w, RoleNFA.Steps A.edges p₁ w p₂ ∧ RoleWalk (forestInterp T' s O' a₀ ha₀) y w x := by
  induction h with
  | refl hdl => exact downLoop_sound hdl _ rfl
  | @step y z x R Y _ _ _ _ hpar hdl hdn _ ih =>
    obtain ⟨w₁, hs1, hw1⟩ := downLoop_sound (a₀ := a₀) (ha₀ := ha₀) hdl y rfl
    obtain ⟨r, jr, hre, hr, hjr⟩ := hdn
    obtain ⟨w₂, hs2, hw2⟩ := ih
    have hyz : (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [y, z] := by
      rw [forestInterp_role_iff hr]
      exact Or.inr (Or.inl ⟨y.1.1, y.1.2, R, Y, rfl, hpar, hjr⟩)
    exact ⟨w₁ ++ (r :: w₂), hs1.trans (RoleNFA.Steps.role hre hs2),
      hw1.trans (RoleWalk.cons hyz hw2)⟩

theorem UpWalk.split {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {x y z : UElem T' s O'} {p₁ p₃ : ℕ}
    (h : UpWalk T' s O' A x z p₁ p₃) (hzy : IsDesc z y) (hyx : IsDesc y x) :
    ∃ p₂ < A.numStates, UpWalk T' s O' A x y p₁ p₂ ∧ UpWalk T' s O' A y z p₂ p₃ := by
  induction h with
  | @refl x p₁ p₃ hdl =>
    have hxy : x = y := (hyx.antisymm hzy).symm
    subst hxy
    exact ⟨p₃, hdl.end_lt hAWF, UpWalk.refl hdl, UpWalk.refl (DownLoop.refl _ (hdl.end_lt hAWF))⟩
  | @step x u z R Y p₁ p₂ p₃ p₄ hpar hdl hup hrest ih =>
    by_cases hxy : y = x
    · subst hxy
      exact ⟨p₁, hdl.start_lt hAWF, UpWalk.refl (DownLoop.refl _ (hdl.start_lt hAWF)),
        UpWalk.step hpar hdl hup hrest⟩
    · have hyu : IsDesc y u := by
        have hu_par : u = uParent x := by
          rcases x with ⟨⟨qx, lx⟩, hvx⟩
          dsimp only at hpar; injection hpar with hq hl; subst hq; subst hl; rfl
        rw [hu_par]; exact isDesc_uParent_of_ne hyx hxy
      obtain ⟨pm, hpm, h1, h2⟩ := ih hzy hyu
      exact ⟨pm, hpm, UpWalk.step hpar hdl hup h1, h2⟩

theorem DnWalk.split {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {z y x : UElem T' s O'} {p₁ p₃ : ℕ}
    (h : DnWalk T' s O' A z x p₁ p₃) (hzy : IsDesc z y) (hyx : IsDesc y x) :
    ∃ p₂ < A.numStates, DnWalk T' s O' A z y p₁ p₂ ∧ DnWalk T' s O' A y x p₂ p₃ := by
  induction h with
  | @refl x p₁ p₃ hdl =>
    have hxy : x = y := hzy.antisymm hyx
    subst hxy
    exact ⟨p₃, hdl.end_lt hAWF, DnWalk.refl hdl, DnWalk.refl (DownLoop.refl _ (hdl.end_lt hAWF))⟩
  | @step z u x R Y p₁ p₂ p₃ p₄ hpar hdl hdn hrest ih =>
    by_cases hzy_eq : z = y
    · subst hzy_eq
      exact ⟨p₁, hdl.start_lt hAWF, DnWalk.refl (DownLoop.refl _ (hdl.start_lt hAWF)),
        DnWalk.step hpar hdl hdn hrest⟩
    · -- `u` is the unique child of `z` on the path to `x`; since `z ≠ y`, `IsDesc u y`!
      have huy : IsDesc u y := by
        rcases hyx.comparable hrest.isDesc with h1 | h2
        · -- `IsDesc z y` and `IsDesc y u`: since `u.length = z.length + 1`, `y = z` or `y = u`
          have hlen1 := hzy.length_le
          have hlen2 := h1.length_le
          have hulen : u.1.2.length = z.1.2.length + 1 := by rw [hpar]; simp
          by_cases hle : y.1.2.length ≤ z.1.2.length
          · exact absurd (hzy.eq_of_length_le hle).symm hzy_eq
          · have huy_eq : u = y := h1.eq_of_length_le (by omega)
            rw [huy_eq]; exact IsDesc.refl y
        · exact h2
      obtain ⟨pm, hpm, h1, h2⟩ := ih huy hyx
      exact ⟨pm, hpm, DnWalk.step hpar hdl hdn h1, h2⟩

/-- First exit of a `SubTreeWalk` from a strict descendant `x` up to `uParent x`. -/
private theorem subTreeWalk_first_up {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {y x : UElem T' s O'} {R Y} (hyx : IsDesc y x) (hne : y ≠ x)
    (hxpar : x.1 = ((uParent x).1.1, (R, Y) :: (uParent x).1.2))
    {w : List ℕ} (hw : SubTreeWalk T' s O' y x w y) :
    ∃ w₁ r w₂, w = w₁ ++ (r :: w₂) ∧
      SubTreeWalk T' s O' x x w₁ x ∧
      (∃ jr, T'.rIdx r = some jr ∧ T'.invFin jr ∈ R) ∧
      SubTreeWalk T' s O' y (uParent x) w₂ y := by
  have hgen : ∀ u w' v, SubTreeWalk T' s O' y u w' v → y = v → IsDesc x u →
      ∃ w₁ r w₂, w' = w₁ ++ (r :: w₂) ∧
        SubTreeWalk T' s O' x u w₁ x ∧
        (∃ jr, T'.rIdx r = some jr ∧ T'.invFin jr ∈ R) ∧
        SubTreeWalk T' s O' y (uParent x) w₂ y := by
    intro u w' v hwalk
    induction hwalk with
    | @nil u _ =>
      intro hyv hxu
      rcases hyv with rfl
      exact absurd (hyx.antisymm hxu) hne
    | @cons u v z r tl _ hst hrest ih =>
      intro hzv hxu
      rcases hzv with rfl
      by_cases hv : IsDesc x v
      · obtain ⟨w₁, r', w₂, rfl, h1, h2, h3⟩ := ih rfl hv
        exact ⟨r :: w₁, r', w₂, rfl, SubTreeWalk.cons hxu hst h1, h2, h3⟩
      · -- `IsDesc x u` and `¬ IsDesc x v` with `TreeStep r u v` forces `u = x` and `v = uParent x`
        rcases hst with ⟨q, l, R', Y', jr, _, hu1, hv1, _⟩ | ⟨q, l, R', Y', jr, hr, hu1, hv1, hjr⟩
        · exact absurd (hxu.trans ⟨by rw [hu1, hv1], [(R', Y')], by rw [hu1, hv1]; rfl⟩) hv
        · have hux : x = u := by
            by_contra hne_xu
            have hv_par : v = uParent u := by
              rcases u with ⟨⟨qu, lu⟩, hvu⟩
              dsimp only at hu1; injection hu1 with hq hl; subst hq; subst hl
              exact Subtype.ext hv1
            exact hv (hv_par ▸ isDesc_uParent_of_ne hxu hne_xu)
          rcases hux with rfl
          have hvp : v = uParent x := by
            rcases x with ⟨⟨qx, lx⟩, hvx⟩
            dsimp only at hu1; injection hu1 with hq hl; subst hq; subst hl
            exact Subtype.ext hv1
          subst hvp
          have hR_eq : R' = R := by
            rw [hxpar] at hu1; injection hu1 with _ hl; injection hl with hhd _
            injection hhd with hR _; exact hR.symm
          subst hR_eq
          exact ⟨[], r, tl, rfl, SubTreeWalk.nil (IsDesc.refl x), ⟨jr, hr, hjr⟩, hrest⟩
  exact hgen x w y hw rfl (IsDesc.refl x)

theorem upWalk_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {x y : UElem T' s O'} {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates) {w : List ℕ}
    (hs : RoleNFA.Steps A.edges p₁ w p₂) (hw : SubTreeWalk T' s O' y x w y) :
    UpWalk T' s O' A x y p₁ p₂ := by
  induction hd : x.1.2.length generalizing x p₁ p₂ w with
  | zero =>
    have hxy : y = x := (hw.start_isDesc.eq_of_length_le (by omega)).symm
    subst hxy
    exact UpWalk.refl (downLoop_complete hAWF hp₁ hs hw)
  | succ k ih =>
    by_cases hxy : y = x
    · subst hxy
      exact UpWalk.refl (downLoop_complete hAWF hp₁ hs hw)
    · have hne_l : x.1.2 ≠ [] := fun h => by rw [h] at hd; cases hd
      obtain ⟨R, Y, rest, hxl⟩ : ∃ R Y rest, x.1.2 = (R, Y) :: rest := by
        cases h : x.1.2 with
        | nil => exact absurd h hne_l
        | cons p tl => exact ⟨p.1, p.2, tl, rfl⟩
      have hxpar : x.1 = ((uParent x).1.1, (R, Y) :: (uParent x).1.2) := by
        rcases x with ⟨⟨qx, lx⟩, hvx⟩
        dsimp only at hxl ⊢; subst hxl; rfl
      obtain ⟨w₁, r, w₂, rfl, hw1, ⟨jr, hr, hjr⟩, hw2⟩ :=
        subTreeWalk_first_up hw.start_isDesc hxy hxpar hw
      obtain ⟨q₁, hsw1, hrem⟩ := RoleNFA.Steps.split_append hs
      obtain ⟨q₂, q₃, heps, hre, hsw2⟩ := RoleNFA.Steps.split_cons hrem
      have hdl := downLoop_complete hAWF hp₁ (by simpa using hsw1.trans heps) hw1
      have hq3_lt : q₃ < A.numStates := (hAWF.2 _ hre).2
      have hplen : (uParent x).1.2.length = k := by
        have : x.1.2.length = (uParent x).1.2.length + 1 := by rw [hxpar]; simp
        omega
      have hup := ih hq3_lt hsw2 hw2 hplen
      exact UpWalk.step hxpar hdl ⟨r, jr, hre, hr, hjr⟩ hup

/-- Last entry from `y` to its child `z` along a `SubTreeWalk` from `y` to descendant `x`. -/
private theorem subTreeWalk_last_dn {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {y z x : UElem T' s O'} {R Y} (hzpar : z.1 = (y.1.1, (R, Y) :: y.1.2))
    (hzx : IsDesc z x) {w : List ℕ} (hw : SubTreeWalk T' s O' y y w x) :
    ∃ w₁ r w₂, w = w₁ ++ (r :: w₂) ∧
      SubTreeWalk T' s O' y y w₁ y ∧
      (∃ jr, T'.rIdx r = some jr ∧ jr ∈ R) ∧
      SubTreeWalk T' s O' z z w₂ x := by
  have hsub_snoc : ∀ {root a b c : UElem T' s O'} {w' : List ℕ} {r : ℕ},
      SubTreeWalk T' s O' root a w' b → TreeStep T' s O' r b c → IsDesc root c →
      SubTreeWalk T' s O' root a (w' ++ [r]) c := by
    intro root a b c w' r ha hst hc
    induction ha with
    | nil h => exact SubTreeWalk.cons h hst (SubTreeWalk.nil hc)
    | cons h hst' _ ih => exact SubTreeWalk.cons h hst' (ih hst)
  -- Induct on `w.length` by splitting off the last step of `SubTreeWalk`
  have hsplit_snoc : ∀ {root a b : UElem T' s O'} {w' : List ℕ},
      w' ≠ [] → SubTreeWalk T' s O' root a w' b →
      ∃ u wpre r, w' = wpre ++ [r] ∧ SubTreeWalk T' s O' root a wpre u ∧
        TreeStep T' s O' r u b := by
    intro root a b w' hne hwalk
    induction hwalk with
    | nil _ => exact absurd rfl hne
    | @cons u v c r tl hu hst hrest ih =>
      cases tl with
      | nil => cases hrest; exact ⟨u, [], r, rfl, SubTreeWalk.nil hu, hst⟩
      | cons r' tl' =>
        obtain ⟨u', wpre, rlast, heq, hpre, hlast⟩ := ih (by simp)
        exact ⟨u', r :: wpre, rlast, by rw [heq]; rfl, SubTreeWalk.cons hu hst hpre, hlast⟩
  have hgen : ∀ n, ∀ (v : UElem T' s O') (w' : List ℕ), w'.length = n →
      IsDesc z v → SubTreeWalk T' s O' y y w' v →
      ∃ w₁ r w₂, w' = w₁ ++ (r :: w₂) ∧
        SubTreeWalk T' s O' y y w₁ y ∧
        (∃ jr, T'.rIdx r = some jr ∧ jr ∈ R) ∧
        SubTreeWalk T' s O' z z w₂ v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v w' hn hzv hwalk
      cases w' with
      | nil =>
        cases hwalk
        have hlen := hzv.length_le
        have : z.1.2.length = y.1.2.length + 1 := by rw [hzpar]; simp
        omega
      | cons r0 tl0 =>
        obtain ⟨u, wpre, rlast, heq, hpre, hlast⟩ := hsplit_snoc (by simp) hwalk
        by_cases hzu : IsDesc z u
        · have hlen : wpre.length < n := by
            have h1 := congrArg List.length heq
            rw [List.length_append, List.length_singleton] at h1
            omega
          obtain ⟨w₁, r, w₂, rfl, h1, h2, h3⟩ := ih wpre.length hlen u wpre rfl hzu hpre
          exact ⟨w₁, r, w₂ ++ [rlast], by rw [heq]; simp [List.append_assoc], h1, h2,
            hsub_snoc h3 hlast hzv⟩
        · -- `¬ IsDesc z u`, `IsDesc z v`, `TreeStep rlast u v` forces `u = y` and `v = z`!
          rcases hlast with ⟨q, l, R', Y', jr, hr, hu1, hv1, hjr⟩ |
            ⟨q, l, R', Y', jr, _, hu1, hv1, _⟩
          · have hvz : z = v := by
              by_contra hne_zv
              have hu_par : u = uParent v := by
                rcases v with ⟨⟨qv, lv⟩, hvv⟩
                dsimp only at hv1; injection hv1 with hq hl; subst hq; subst hl
                exact Subtype.ext hu1
              exact hzu (hu_par ▸ isDesc_uParent_of_ne hzv hne_zv)
            rcases hvz with rfl
            have huy : u = y := by
              rw [hzpar] at hv1; injection hv1 with hq hl; injection hl with _ ht
              exact Subtype.ext (Prod.ext (by rw [hu1]; exact hq.symm) (by rw [hu1]; exact ht.symm))
            subst huy
            have hR_eq : R' = R := by
              rw [hzpar] at hv1; injection hv1 with _ hl; injection hl with hhd _
              injection hhd with hR _; exact hR.symm
            subst hR_eq
            exact ⟨wpre, rlast, [], heq, hpre, ⟨jr, hr, hjr⟩, SubTreeWalk.nil (IsDesc.refl z)⟩
          · exact absurd (hzv.trans ⟨by rw [hu1, hv1], [(R', Y')], by rw [hu1, hv1]; rfl⟩) hzu
  exact hgen w.length x w rfl hzx hw

theorem dnWalk_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {A : RoleNFA} (hAWF : A.WellFormed)
    {y x : UElem T' s O'} {p₁ p₂ : ℕ} (hp₁ : p₁ < A.numStates) {w : List ℕ}
    (hs : RoleNFA.Steps A.edges p₁ w p₂) (hw : SubTreeWalk T' s O' y y w x) :
    DnWalk T' s O' A y x p₁ p₂ := by
  induction hd : x.1.2.length - y.1.2.length generalizing y p₁ p₂ w with
  | zero =>
    have hxy : y = x := (hw.end_isDesc.eq_of_length_le (by omega)).symm
    subst hxy
    exact DnWalk.refl (downLoop_complete hAWF hp₁ hs hw)
  | succ k ih =>
    -- Find unique child `z` of `y` with `IsDesc z x`
    have hdesc := hw.end_isDesc
    obtain ⟨hq, ext, hext⟩ := hdesc
    have hext_ne : ext ≠ [] := by
      intro h0; rw [h0, List.nil_append] at hext; rw [hext] at hd; omega
    obtain ⟨pre, p, hpre_eq⟩ : ∃ pre p, ext = pre ++ [p] := by
      rcases List.eq_nil_or_concat ext with rfl | ⟨pre, p, heq⟩
      · exact absurd rfl hext_ne
      · exact ⟨pre, p, by simpa [List.concat_eq_append] using heq⟩
    -- Wait: `x.1.2 = ext ++ y.1.2 = pre ++ [p] ++ y.1.2 = pre ++ (p :: y.1.2)`
    have hsplit_x : x.1.2 = pre ++ (p :: y.1.2) := by
      rw [hext, hpre_eq, List.append_assoc, List.singleton_append]
    have hvz : ValidPath T' s O' (y.1.1, p :: y.1.2) := by
      have hvx : ValidPath T' s O' (y.1.1, pre ++ (p :: y.1.2)) := by
        have : (y.1.1, pre ++ (p :: y.1.2)) = x.1 := Prod.ext hq hsplit_x.symm
        exact this ▸ x.2
      have hdrop :
          ∀ (l₁ l₂ : List (Finset (Fin T'.roles.length) × Finset (Fin T'.concepts.length))),
          ValidPath T' s O' (y.1.1, l₁ ++ l₂) → ValidPath T' s O' (y.1.1, l₂) := by
        intro l₁ l₂ hv
        induction l₁ with
        | nil => exact hv
        | cons a tl ihl =>
          rcases a with ⟨Ra, Ya⟩
          exact ihl ((validPath_step_iff y.1.1 (tl ++ l₂) Ra Ya).mp hv).1
      exact hdrop pre (p :: y.1.2) hvx
    let z : UElem T' s O' := ⟨(y.1.1, p :: y.1.2), hvz⟩
    have hzpar : z.1 = (y.1.1, (p.1, p.2) :: y.1.2) := rfl
    have hzx : IsDesc z x := ⟨hq, pre, hsplit_x⟩
    obtain ⟨w₁, r, w₂, rfl, hw1, ⟨jr, hr, hjr⟩, hw2⟩ := subTreeWalk_last_dn hzpar hzx hw
    obtain ⟨q₁, hsw1, hrem⟩ := RoleNFA.Steps.split_append hs
    obtain ⟨q₂, q₃, heps, hre, hsw2⟩ := RoleNFA.Steps.split_cons hrem
    have hdl := downLoop_complete hAWF hp₁ (by simpa using hsw1.trans heps) hw1
    have hq3_lt : q₃ < A.numStates := (hAWF.2 _ hre).2
    have hdiff : x.1.2.length - z.1.2.length = k := by
      have : z.1.2.length = y.1.2.length + 1 := rfl
      omega
    have hdn := ih hq3_lt hsw2 hw2 hdiff
    exact DnWalk.step hzpar hdl ⟨r, jr, hre, hr, hjr⟩ hdn

/-! ### Exact Decomposition of NFA-Accepted `RoleWalk`s -/

/-- Exact finite-summary decomposition of an NFA-accepted role walk from `x` to `y` in
`forestInterp`: either root-free (`UpWalk` + `DnWalk` meeting at `h`), or root-touching
(`UpWalk` + `SubToRoot` + `RootToRoot` + `RootToSub` + `DnWalk`). -/
@[expose] def RoleDecomp (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (A : RoleNFA)
    (x y : UElem T' s O') : Prop :=
  (∃ h : UElem T' s O', ∃ p < A.numStates,
    UpWalk T' s O' A x h 0 p ∧ DnWalk T' s O' A h y p 1) ∨
  (∃ h₁ h₂ : UElem T' s O', ∃ q₁ q₂ : NamedRoot T' s O',
    ∃ p₁ < A.numStates, ∃ p₂ < A.numStates, ∃ p₃ < A.numStates, ∃ p₄ < A.numStates,
    UpWalk T' s O' A x h₁ 0 p₁ ∧
    SubToRoot T' s O' A (mState h₁) p₁ q₁ p₂ ∧
    RootToRoot T' s O' A q₁ p₂ q₂ p₃ ∧
    RootToSub T' s O' A q₂ p₃ (mState h₂) p₄ ∧
    DnWalk T' s O' A h₂ y p₄ 1)

/-- Minimize prefix length to the first visited named root via `Nat.find`. -/
private theorem roleWalk_first_root' {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {x y : UElem T' s O'} {w : List ℕ}
    (hvis : ∃ z w₁ w₂, w = w₁ ++ w₂ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ z ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ y ∧ z.1.2 = []) :
    ∃ (q₁ : NamedRoot T' s O'), ∃ w₁ w₂, w = w₁ ++ w₂ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ ⟨(q₁, []), validPath_nil q₁⟩ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₁, []), validPath_nil q₁⟩ w₂ y ∧
      (∀ z u₁ u₂, w₁ = u₁ ++ u₂ → u₂ ≠ [] →
        RoleWalk (forestInterp T' s O' a₀ ha₀) x u₁ z →
        RoleWalk (forestInterp T' s O' a₀ ha₀) z u₂ ⟨(q₁, []), validPath_nil q₁⟩ →
        z.1.2 ≠ []) := by
  classical
  let P : ℕ → Prop := fun k => ∃ z w₁ w₂, w = w₁ ++ w₂ ∧ w₁.length = k ∧
    RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ z ∧
    RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ y ∧ z.1.2 = []
  have hP : ∃ k, P k := by
    obtain ⟨z, w₁, w₂, heq, h1, h2, hz0⟩ := hvis
    exact ⟨w₁.length, z, w₁, w₂, heq, rfl, h1, h2, hz0⟩
  let k := Nat.find hP
  obtain ⟨z, w₁, w₂, heq, hlen, h1, h2, hz0⟩ := Nat.find_spec hP
  have hz_eq : z = ⟨(z.1.1, []), validPath_nil z.1.1⟩ := Subtype.ext (Prod.ext rfl hz0)
  rw [hz_eq] at h1 h2
  refine ⟨z.1.1, w₁, w₂, heq, h1, h2, fun z' u₁ u₂ hu hu2 hu1 hu2w hz'0 => ?_⟩
  have hlt : u₁.length < k := by
    have := congrArg List.length hu; rw [List.length_append] at this
    have : 0 < u₂.length := List.length_pos_of_ne_nil hu2
    omega
  exact Nat.find_min hP hlt ⟨z', u₁, u₂ ++ w₂, by rw [heq, hu, List.append_assoc], rfl,
    hu1, hu2w.trans h2, hz'0⟩

/-- Minimize suffix length from the last visited named root via `Nat.find`. -/
private theorem roleWalk_last_root {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {q₁ : NamedRoot T' s O'} {y : UElem T' s O'} {w : List ℕ}
    (hw : RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₁, []), validPath_nil q₁⟩ w y) :
    ∃ (q₂ : NamedRoot T' s O'), ∃ w₁ w₂, w = w₁ ++ w₂ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀)
        ⟨(q₁, []), validPath_nil q₁⟩ w₁ ⟨(q₂, []), validPath_nil q₂⟩ ∧
      RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₂, []), validPath_nil q₂⟩ w₂ y ∧
      (∀ z u₁ u₂, w₂ = u₁ ++ u₂ → u₁ ≠ [] →
        RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₂, []), validPath_nil q₂⟩ u₁ z →
        RoleWalk (forestInterp T' s O' a₀ ha₀) z u₂ y → z.1.2 ≠ []) := by
  classical
  let P : ℕ → Prop := fun k => ∃ (q₂ : NamedRoot T' s O'), ∃ w₁ w₂, w = w₁ ++ w₂ ∧
    w₂.length = k ∧
    RoleWalk (forestInterp T' s O' a₀ ha₀)
      ⟨(q₁, []), validPath_nil q₁⟩ w₁ ⟨(q₂, []), validPath_nil q₂⟩ ∧
    RoleWalk (forestInterp T' s O' a₀ ha₀) ⟨(q₂, []), validPath_nil q₂⟩ w₂ y
  have hP : ∃ k, P k := ⟨w.length, q₁, [], w, rfl, rfl, RoleWalk.nil _, hw⟩
  let k := Nat.find hP
  obtain ⟨q₂, w₁, w₂, heq, hlen, h1, h2⟩ := Nat.find_spec hP
  refine ⟨q₂, w₁, w₂, heq, h1, h2, fun z u₁ u₂ hu hu1 hu1w hu2w hz0 => ?_⟩
  have hlt : u₂.length < k := by
    have := congrArg List.length hu; rw [List.length_append] at this
    have : 0 < u₁.length := List.length_pos_of_ne_nil hu1
    omega
  have hz_eq : z = ⟨(z.1.1, []), validPath_nil z.1.1⟩ := Subtype.ext (Prod.ext rfl hz0)
  rw [hz_eq] at hu1w hu2w
  exact Nat.find_min hP hlt ⟨z.1.1, w₁ ++ u₁, u₂, by rw [heq, hu, List.append_assoc], rfl,
    h1.trans hu1w, hu2w⟩

/-- Lift `SubTreeWalk` ending at `c` plus a Case 4 jump `c → q` to `AnonSubToRootWalk`. -/
private theorem subTreeWalk_to_anonSubToRoot {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {u c : UElem T' s O'} {q₂ : NamedRoot T' s O'} {r : ℕ} {jr : Fin T'.roles.length}
    {q' l' R'' Y''} (hjr : T'.rIdx r = some jr) (hc1 : c.1 = (q', (R'', Y'') :: l'))
    (hsat : SatFact T' s O' (.role jr (.anon Y'') q₂.rep))
    {v : UElem T' s O'} {w' : List ℕ} (hsw : SubTreeWalk T' s O' u v w' c) :
    AnonSubToRootWalk T' s O' u q₂ v (w' ++ [r]) := by
  have hgen : ∀ a w'' z, SubTreeWalk T' s O' u a w'' z → z = c →
      AnonSubToRootWalk T' s O' u q₂ a (w'' ++ [r]) := by
    intro a w'' z ha
    induction ha with
    | nil hx => intro hzc; subst hzc; exact AnonSubToRootWalk.jump hx hc1 hjr hsat
    | cons hx hst _ ih => intro hzc; exact AnonSubToRootWalk.step hx hst (ih hzc)
  exact hgen v w' c hsw rfl

/-- Lift a Case 5 jump `q₁ → b` plus `SubTreeWalk` from `b` to `v` to `RootToAnonSubWalk`. -/
private theorem subTreeWalk_to_rootToAnonSub {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {q₁ : NamedRoot T' s O'} {u b : UElem T' s O'} {r : ℕ} {jr : Fin T'.roles.length}
    {q' l' R'' Y''} (hjr : T'.rIdx r = some jr) (hb1 : b.1 = (q', (R'', Y'') :: l'))
    (hsat : SatFact T' s O' (.role (T'.invFin jr) (.anon Y'') q₁.rep))
    {v : UElem T' s O'} {w' : List ℕ} (hsw : SubTreeWalk T' s O' u b w' v) :
    RootToAnonSubWalk T' s O' q₁ u (r :: w') v := by
  have hgen : ∀ a w'' z, SubTreeWalk T' s O' u a w'' z →
      ∀ w0, RootToAnonSubWalk T' s O' q₁ u w0 a →
      RootToAnonSubWalk T' s O' q₁ u (w0 ++ w'') z := by
    intro a w'' z ha
    induction ha with
    | nil _ => intro w0 h0; simpa using h0
    | cons _ hst hrest ih =>
      intro w0 h0
      have h1 := ih (w0 ++ [_]) (RootToAnonSubWalk.snoc h0 hst hrest.start_isDesc)
      simpa [List.append_assoc] using h1
  exact hgen b w' v hsw [r] (RootToAnonSubWalk.jump hsw.start_isDesc hb1 hjr hsat)

/-- Exact characterization of NFA-accepted `RoleWalk`s in `forestInterp` via `RoleDecomp`. -/
theorem roleWalk_decomp_iff {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {A : RoleNFA} (hAWF : A.WellFormed)
    (hAroles : ∀ e ∈ A.edges, ∀ r, e.2.1 = some r → r ∈ T'.roles)
    (x y : UElem T' s O') :
    (∃ w, A.Accepts w ∧ RoleWalk (forestInterp T' s O' a₀ ha₀) x w y) ↔
      RoleDecomp T' s O' A x y := by
  constructor
  · rintro ⟨w, hacc, hw⟩
    have h0_lt : 0 < A.numStates := by have := hAWF.1; omega
    have hw_roles : ∀ r ∈ w, r ∈ T'.roles := hacc.roles_mem hAroles
    by_cases hvis : ∃ z w₁ w₂, w = w₁ ++ w₂ ∧
        RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ z ∧
        RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ y ∧ z.1.2 = []
    · -- Root-touching case!
      right
      obtain ⟨q₁, w_pre, w_rem, hw1_eq, hw_pre, hw_rem, hno_pre⟩ := roleWalk_first_root' hvis
      obtain ⟨q₂, w_mid, w_suf, hw2_eq, hw_mid, hw_suf, hno_suf⟩ := roleWalk_last_root hw_rem
      have hwall : w = w_pre ++ (w_mid ++ w_suf) := by rw [hw1_eq, hw2_eq]
      rw [hwall] at hacc
      obtain ⟨p₂, hs_pre, hs_rem⟩ := RoleNFA.Steps.split_append hacc
      obtain ⟨p₃, hs_mid, hs_suf⟩ := RoleNFA.Steps.split_append hs_rem
      have hp2_lt : p₂ < A.numStates := hs_pre.end_lt hAWF h0_lt
      have hp3_lt : p₃ < A.numStates := hs_mid.end_lt hAWF hp2_lt
      have hrr : RootToRoot T' s O' A q₁ p₂ q₂ p₃ :=
        rootToRoot_complete hAWF hAroles hp2_lt hs_mid hw_mid
      -- Decompose prefix `x ⇝ (q₁, [])`
      have hpre_piece : ∃ h₁ : UElem T' s O', ∃ p₁ < A.numStates,
          UpWalk T' s O' A x h₁ 0 p₁ ∧ SubToRoot T' s O' A (mState h₁) p₁ q₁ p₂ := by
        cases w_pre with
        | nil =>
          cases hw_pre
          have hdl := downLoop_of_eps_steps (.root q₁) h0_lt hs_pre
          exact ⟨⟨(q₁, []), validPath_nil q₁⟩, 0, h0_lt,
            UpWalk.refl (DownLoop.refl _ h0_lt), SubToRoot.root_self hdl⟩
        | cons r0 tl0 =>
          -- Split off last step `c → (q₁, [])`
          have hsplit_last : ∀ {a b : UElem T' s O'} {u : List ℕ}, u ≠ [] →
              RoleWalk (forestInterp T' s O' a₀ ha₀) a u b →
              ∃ u' rl c, u = u' ++ [rl] ∧
                RoleWalk (forestInterp T' s O' a₀ ha₀) a u' c ∧
                (forestInterp T' s O' a₀ ha₀).interp (rolePred rl) [c, b] := by
            intro a b u hne hk
            induction hk with
            | nil _ => exact absurd rfl hne
            | @cons a d e r' tl' hr' htl' ih' =>
              cases tl' with
              | nil => cases htl'; exact ⟨[], r', a, rfl, RoleWalk.nil a, hr'⟩
              | cons r'' tl'' =>
                obtain ⟨u', rl, c, heq', hu', hcl⟩ := ih' (by simp)
                exact ⟨r' :: u', rl, c, by rw [heq']; rfl, RoleWalk.cons hr' hu', hcl⟩
          obtain ⟨u_pre, rl, c, hpre_eq, hwu, hlast⟩ := hsplit_last (by simp) hw_pre
          have hu_noRoot : ∀ z u₁ u₂, u_pre = u₁ ++ u₂ →
              RoleWalk (forestInterp T' s O' a₀ ha₀) x u₁ z →
              RoleWalk (forestInterp T' s O' a₀ ha₀) z u₂ c → z.1.2 ≠ [] :=
            fun z u₁ u₂ hu h1 h2 =>
              hno_pre z u₁ (u₂ ++ [rl]) (by rw [hpre_eq, hu, List.append_assoc])
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
                h1 (h2.trans (RoleWalk.cons hlast (RoleWalk.nil _)))
          have hu_roles : ∀ r' ∈ u_pre, r' ∈ T'.roles := fun r' hr' =>
            hs_pre.roles_mem hAroles r' (by rw [hpre_eq]; exact List.mem_append_left _ hr')
          obtain ⟨h₁, w_a1, w_a2, hu_eq, hxa1, ha1c, hh1_ne⟩ :=
            anon_roleWalk_min_depth hu_roles hwu hu_noRoot
          have hc_ne : c.1.2 ≠ [] :=
            hu_noRoot c u_pre [] (by simp) hwu (RoleWalk.nil c)
          rw [hpre_eq, hu_eq] at hs_pre
          obtain ⟨p_mid, hs_a12, hs_last⟩ := RoleNFA.Steps.split_append hs_pre
          obtain ⟨p₁, hs_a1, hs_a2⟩ := RoleNFA.Steps.split_append hs_a12
          obtain ⟨qa, qb, heps_l, hre_l, heps_r⟩ := RoleNFA.Steps.split_cons hs_last
          have hp1_lt : p₁ < A.numStates := hs_a1.end_lt hAWF h0_lt
          have hqb_lt : qb < A.numStates := (hAWF.2 _ hre_l).2
          have hup : UpWalk T' s O' A x h₁ 0 p₁ := upWalk_complete hAWF h0_lt hs_a1 hxa1
          obtain ⟨jr, hjr⟩ := T'.rIdx_some_of_mem (hAroles _ hre_l rl rfl)
          have hlastU := (forestInterp_role_iff hjr c ⟨(q₁, []), validPath_nil q₁⟩).mp hlast
          rcases hlastU with ⟨_, _, hc1, _, _⟩ | ⟨_, _, _, _, _, hq1', _⟩ |
            ⟨q1', l1', R1, Y1, hc1, hq1', hmem1⟩ |
            ⟨q', l', R1, Y1, q1', hc1, hq1', hsat1⟩ | ⟨_, _, _, _, _, hc1, _, _⟩
          · exact absurd (by rw [hc1]) hc_ne
          · cases hq1'
          · -- Case 3: `c = (q₁, [(R1, Y1)])`, so `h₁ = c`, extend `UpWalk` to `(q₁, [])`!
            injection hq1' with hq1eq hl1eq; subst hq1eq; subst hl1eq
            have hch1 : c = h₁ := by
              have hpos : 0 < h₁.1.2.length := List.length_pos_of_ne_nil hh1_ne
              have hclen : c.1.2.length = 1 := by rw [hc1]; rfl
              exact ha1c.end_isDesc.eq_of_length_le (by omega)
            subst hch1
            have hdl_c : DownLoop T' s O' A (mState c) p₁ qa :=
              downLoop_complete hAWF hp1_lt (by simpa using hs_a2.trans heps_l) ha1c
            have hup_q1 : UpWalk T' s O' A x ⟨(q₁, []), validPath_nil q₁⟩ 0 qb :=
              hup.trans (UpWalk.step hc1 hdl_c ⟨rl, jr, hre_l, hjr, hmem1⟩
                (UpWalk.refl (DownLoop.refl _ hqb_lt)))
            exact ⟨⟨(q₁, []), validPath_nil q₁⟩, qb, hqb_lt, hup_q1,
              SubToRoot.root_self (downLoop_of_eps_steps _ hqb_lt heps_r)⟩
          · -- Case 4: `c → (q₁, [])` via `SubToRoot` from `h₁`!
            injection hq1' with hq1eq _; subst hq1eq
            have hwalk_sub := subTreeWalk_to_anonSubToRoot hjr hc1 hsat1 ha1c
            have hsub := subToRoot_complete hAWF hp1_lt
              (hs_a2.trans hs_last) hwalk_sub
            exact ⟨h₁, p₁, hp1_lt, hup, hsub⟩
          · exact absurd (by rw [hc1]) hc_ne
      -- Decompose suffix `(q₂, []) ⇝ y`
      have hsuf_piece : ∃ h₂ : UElem T' s O', ∃ p₄ < A.numStates,
          RootToSub T' s O' A q₂ p₃ (mState h₂) p₄ ∧ DnWalk T' s O' A h₂ y p₄ 1 := by
        cases w_suf with
        | nil =>
          cases hw_suf
          have hdl := downLoop_of_eps_steps (.root q₂) hp3_lt hs_suf
          exact ⟨⟨(q₂, []), validPath_nil q₂⟩, p₃, hp3_lt,
            RootToSub.root_self (DownLoop.refl _ hp3_lt), DnWalk.refl hdl⟩
        | cons r0 tl0 =>
          cases hw_suf with
          | cons hfirst hrest_suf =>
            rename_i b
            have hb_noRoot : ∀ z u₁ u₂, tl0 = u₁ ++ u₂ →
                RoleWalk (forestInterp T' s O' a₀ ha₀) b u₁ z →
                RoleWalk (forestInterp T' s O' a₀ ha₀) z u₂ y → z.1.2 ≠ [] :=
              fun z u₁ u₂ hu h1 h2 =>
                hno_suf z (r0 :: u₁) u₂ (by rw [hu]; rfl) (List.cons_ne_nil _ _)
                  (RoleWalk.cons hfirst h1) h2
            have hb_roles : ∀ r' ∈ tl0, r' ∈ T'.roles := fun r' hr' =>
              hs_suf.roles_mem hAroles r' (List.mem_cons_of_mem _ hr')
            obtain ⟨h₂, w_b1, w_b2, htl_eq, hbh2, hh2y, hh2_ne⟩ :=
              anon_roleWalk_min_depth hb_roles hrest_suf hb_noRoot
            have hb_ne : b.1.2 ≠ [] :=
              hb_noRoot b [] tl0 rfl (RoleWalk.nil b) hrest_suf
            rw [htl_eq] at hs_suf
            obtain ⟨qa, qb, heps_l, hre_f, hs_b12⟩ := RoleNFA.Steps.split_cons hs_suf
            obtain ⟨p₄, hs_b1, hs_b2⟩ := RoleNFA.Steps.split_append hs_b12
            have hqb_lt : qb < A.numStates := (hAWF.2 _ hre_f).2
            have hp4_lt : p₄ < A.numStates := hs_b1.end_lt hAWF hqb_lt
            have hdn : DnWalk T' s O' A h₂ y p₄ 1 := dnWalk_complete hAWF hp4_lt hs_b2 hh2y
            obtain ⟨jr, hjr⟩ := T'.rIdx_some_of_mem (hAroles _ hre_f r0 rfl)
            have hfirstU := (forestInterp_role_iff hjr ⟨(q₂, []), validPath_nil q₂⟩ b).mp hfirst
            rcases hfirstU with ⟨_, _, _, hb1, _⟩ | ⟨q2', l2', R2, Y2, hq2', hb1, hmem2⟩ |
              ⟨_, _, _, _, hq2', _, _⟩ | ⟨_, _, _, _, _, hq2', _, _⟩ |
              ⟨q2', q', l', R2, Y2, hq2', hb1, hsat2⟩
            · exact absurd (by rw [hb1]) hb_ne
            · -- Case 2: `b = (q₂, [(R2, Y2)])`, so `h₂ = b`, extend `DnWalk` from `(q₂, [])`!
              injection hq2' with hq2eq hl2eq; subst hq2eq; subst hl2eq
              have hbh2_eq : h₂ = b := by
                have hpos : 0 < h₂.1.2.length := List.length_pos_of_ne_nil hh2_ne
                have hblen : b.1.2.length = 1 := by rw [hb1]; rfl
                exact (hbh2.start_isDesc.eq_of_length_le (by omega)).symm
              subst hbh2_eq
              have hdl_b : DownLoop T' s O' A (mState h₂) qb p₄ :=
                downLoop_complete hAWF hqb_lt hs_b1 hbh2
              have hdn_q2 : DnWalk T' s O' A ⟨(q₂, []), validPath_nil q₂⟩ y p₃ 1 :=
                DnWalk.step hb1 (downLoop_of_eps_steps _ hp3_lt heps_l)
                  ⟨r0, jr, hre_f, hjr, hmem2⟩ (hdn.downLoop_left hdl_b)
              exact ⟨⟨(q₂, []), validPath_nil q₂⟩, p₃, hp3_lt,
                RootToSub.root_self (DownLoop.refl _ hp3_lt), hdn_q2⟩
            · cases hq2'
            · cases hq2'
            · -- Case 5: `(q₂, []) → b` via `RootToSub` to `h₂`!
              injection hq2' with hq2eq _; subst hq2eq
              have hwalk_r2s := subTreeWalk_to_rootToAnonSub hjr hb1 hsat2 hbh2
              have hr2s := rootToSub_complete hAWF
                (heps_l.trans (RoleNFA.Steps.role hre_f hs_b1)) hwalk_r2s
              exact ⟨h₂, p₄, hp4_lt, hr2s, hdn⟩
      obtain ⟨h₁, p₁, hp1_lt, hup, hsub⟩ := hpre_piece
      obtain ⟨h₂, p₄, hp4_lt, hr2s, hdn⟩ := hsuf_piece
      exact ⟨h₁, h₂, q₁, q₂, p₁, hp1_lt, p₂, hp2_lt, p₃, hp3_lt, p₄, hp4_lt,
        hup, hsub, hrr, hr2s, hdn⟩
    · -- Root-free case!
      left
      have hnoRoot : ∀ z w₁ w₂, w = w₁ ++ w₂ →
          RoleWalk (forestInterp T' s O' a₀ ha₀) x w₁ z →
          RoleWalk (forestInterp T' s O' a₀ ha₀) z w₂ y → z.1.2 ≠ [] :=
        fun z w₁ w₂ heq h1 h2 hz0 => hvis ⟨z, w₁, w₂, heq, h1, h2, hz0⟩
      obtain ⟨h, w₁, w₂, rfl, h1, h2, _⟩ := anon_roleWalk_min_depth hw_roles hw hnoRoot
      obtain ⟨p, hs1, hs2⟩ := RoleNFA.Steps.split_append hacc
      have hp_lt : p < A.numStates := hs1.end_lt hAWF h0_lt
      exact ⟨h, p, hp_lt, upWalk_complete hAWF h0_lt hs1 h1, dnWalk_complete hAWF hp_lt hs2 h2⟩
  · -- Reverse direction: soundness!
    rintro (⟨h, p, _, hup, hdn⟩ | ⟨h₁, h₂, q₁, q₂, p₁, _, p₂, _, p₃, _, p₄, _,
      hup, hsub, hrr, hr2s, hdn⟩)
    · obtain ⟨w₁, hs1, hw1⟩ := hup.sound (a₀ := a₀) (ha₀ := ha₀)
      obtain ⟨w₂, hs2, hw2⟩ := hdn.sound (a₀ := a₀) (ha₀ := ha₀)
      exact ⟨w₁ ++ w₂, hs1.trans hs2, hw1.trans hw2⟩
    · obtain ⟨w₁, hs1, hw1⟩ := hup.sound (a₀ := a₀) (ha₀ := ha₀)
      obtain ⟨w₂, hs2, hw2⟩ := subToRoot_sound (a₀ := a₀) (ha₀ := ha₀) hsub h₁ rfl
      obtain ⟨w₃, hs3, hw3⟩ := rootToRoot_sound (a₀ := a₀) (ha₀ := ha₀) hrr
      obtain ⟨w₄, hs4, hw4⟩ := rootToSub_sound (a₀ := a₀) (ha₀ := ha₀) hr2s h₂ rfl
      obtain ⟨w₅, hs5, hw5⟩ := hdn.sound (a₀ := a₀) (ha₀ := ha₀)
      exact ⟨w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))),
        hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5))),
        hw1.trans (hw2.trans (hw3.trans (hw4.trans hw5)))⟩

/-! ### Simultaneous Compressed-Edge Reachability (`ChainStep1` and `ChainReachPos`) -/

/-- One parent-to-child Markov step simultaneously advancing a tuple of upward NFA demands
(read top-down) and a tuple of downward NFA demands. -/
@[expose] def ChainStep1 (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (uNFAs dNFAs : List RoleNFA)
    (v₁ v₂ : MState T' s O' × List ℕ × List ℕ) : Prop :=
  ∃ R Y, v₂.1 = .anon v₁.1.node R Y ∧ MStep T' s O' v₁.1 v₂.1 ∧
    v₁.2.1.length = uNFAs.length ∧ v₂.2.1.length = uNFAs.length ∧
    v₁.2.2.length = dNFAs.length ∧ v₂.2.2.length = dNFAs.length ∧
    (∀ k (hk : k < uNFAs.length),
      v₁.2.1.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates ∧
      v₂.2.1.getD k 0 < (uNFAs.get ⟨k, hk⟩).numStates ∧
      ∃ q' < (uNFAs.get ⟨k, hk⟩).numStates,
        DownLoop T' s O' (uNFAs.get ⟨k, hk⟩) v₂.1 (v₂.2.1.getD k 0) q' ∧
        EdgeUp T' (uNFAs.get ⟨k, hk⟩) R q' (v₁.2.1.getD k 0)) ∧
    (∀ k (hk : k < dNFAs.length),
      v₁.2.2.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates ∧
      v₂.2.2.getD k 0 < (dNFAs.get ⟨k, hk⟩).numStates ∧
      ∃ p' < (dNFAs.get ⟨k, hk⟩).numStates,
        DownLoop T' s O' (dNFAs.get ⟨k, hk⟩) v₁.1 (v₁.2.2.getD k 0) p' ∧
        EdgeDown T' (dNFAs.get ⟨k, hk⟩) R p' (v₂.2.2.getD k 0))

/-- Non-empty (`≥ 1` steps) reachability in the simultaneous Markov product graph. -/
inductive ChainReachPos (T' : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (uNFAs dNFAs : List RoleNFA) :
    MState T' s O' × List ℕ × List ℕ → MState T' s O' × List ℕ × List ℕ → Prop where
  | single {v₁ v₂} :
      ChainStep1 T' s O' uNFAs dNFAs v₁ v₂ →
      ChainReachPos T' s O' uNFAs dNFAs v₁ v₂
  | cons {v₁ v₂ v₃} :
      ChainStep1 T' s O' uNFAs dNFAs v₁ v₂ →
      ChainReachPos T' s O' uNFAs dNFAs v₂ v₃ →
      ChainReachPos T' s O' uNFAs dNFAs v₁ v₃

theorem chainReachPos_sound {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {uNFAs dNFAs : List RoleNFA}
    {m₁ m₂ : MState T' s O'} {u₁ d₁ u₂ d₂ : List ℕ}
    (h : ChainReachPos T' s O' uNFAs dNFAs (m₁, u₁, d₁) (m₂, u₂, d₂)) :
    ∀ (y : UElem T' s O'), mState y = m₁ →
      ∀ (uTop dBot : List ℕ),
        (∀ k (hk : k < uNFAs.length),
          DownLoop T' s O' (uNFAs.get ⟨k, hk⟩) m₁ (u₁.getD k 0) (uTop.getD k 0)) →
        (∀ k (hk : k < dNFAs.length),
          DownLoop T' s O' (dNFAs.get ⟨k, hk⟩) m₂ (d₂.getD k 0) (dBot.getD k 0)) →
        ∃ x : UElem T' s O', IsDesc y x ∧ y ≠ x ∧ mState x = m₂ ∧
          (∀ k (hk : k < uNFAs.length),
            UpWalk T' s O' (uNFAs.get ⟨k, hk⟩) x y (u₂.getD k 0) (uTop.getD k 0)) ∧
          (∀ k (hk : k < dNFAs.length),
            DnWalk T' s O' (dNFAs.get ⟨k, hk⟩) y x (d₁.getD k 0) (dBot.getD k 0)) := by
  have hgen : ∀ v₁ v₂, ChainReachPos T' s O' uNFAs dNFAs v₁ v₂ →
      ∀ (y : UElem T' s O'), mState y = v₁.1 →
        ∀ (uTop dBot : List ℕ),
          (∀ k (hk : k < uNFAs.length),
            DownLoop T' s O' (uNFAs.get ⟨k, hk⟩) v₁.1 (v₁.2.1.getD k 0) (uTop.getD k 0)) →
          (∀ k (hk : k < dNFAs.length),
            DownLoop T' s O' (dNFAs.get ⟨k, hk⟩) v₂.1 (v₂.2.2.getD k 0) (dBot.getD k 0)) →
          ∃ x : UElem T' s O', IsDesc y x ∧ y ≠ x ∧ mState x = v₂.1 ∧
            (∀ k (hk : k < uNFAs.length),
              UpWalk T' s O' (uNFAs.get ⟨k, hk⟩) x y (v₂.2.1.getD k 0) (uTop.getD k 0)) ∧
            (∀ k (hk : k < dNFAs.length),
              DnWalk T' s O' (dNFAs.get ⟨k, hk⟩) y x (v₁.2.2.getD k 0) (dBot.getD k 0)) := by
    intro v₁ v₂ hcr
    induction hcr with
    | @single v₁ v₂ hst =>
      intro y hy uTop dBot huTop hdBot
      obtain ⟨R, Y, hv2eq, hmst, _, _, _, _, hup, hdn⟩ := hst
      rw [← hy] at hmst
      obtain ⟨Rc, Yc, hv, heq, hmx⟩ := mStep_exists_child hmst
      have hR_eq : Rc = R := by
        rw [hv2eq] at heq; injection heq with _ hR _; exact hR.symm
      let x : UElem T' s O' := ⟨(y.1.1, (Rc, Yc) :: y.1.2), hv⟩
      have hne : y ≠ x := fun h => by
        have := congrArg (fun u : UElem T' s O' => u.1.2.length) h
        simp [x] at this
      refine ⟨x, ⟨rfl, [(Rc, Yc)], rfl⟩, hne, hmx, fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨_, _, q', _, hdl_x, hedge⟩ := hup k hk
        rw [← hmx] at hdl_x
        rw [← hR_eq] at hedge
        exact UpWalk.step rfl hdl_x hedge (UpWalk.refl (hy ▸ huTop k hk))
      · obtain ⟨_, _, p', _, hdl_y, hedge⟩ := hdn k hk
        rw [← hy] at hdl_y
        rw [← hR_eq] at hedge
        exact DnWalk.step rfl hdl_y hedge (DnWalk.refl (hmx ▸ hdBot k hk))
    | @cons v₁ v₂ v₃ hst _ ih =>
      intro y hy uTop dBot huTop hdBot
      obtain ⟨R, Y, hv2eq, hmst, _, _, _, _, hup, hdn⟩ := hst
      rw [← hy] at hmst
      obtain ⟨Rc, Yc, hv, heq, hmz⟩ := mStep_exists_child hmst
      have hR_eq : Rc = R := by
        rw [hv2eq] at heq; injection heq with _ hR _; exact hR.symm
      let z : UElem T' s O' := ⟨(y.1.1, (Rc, Yc) :: y.1.2), hv⟩
      have hu2_dl : ∀ k (hk : k < uNFAs.length),
          DownLoop T' s O' (uNFAs.get ⟨k, hk⟩) v₂.1 (v₂.2.1.getD k 0) (v₂.2.1.getD k 0) :=
        fun k hk => DownLoop.refl _ (hup k hk).2.1
      obtain ⟨x, hzx, hne_zx, hmx, hup_xz, hdn_zx⟩ := ih z hmz v₂.2.1 dBot hu2_dl hdBot
      have hyz : IsDesc y z := ⟨rfl, [(Rc, Yc)], rfl⟩
      have hne_yx : y ≠ x := fun h => by
        subst h
        have h1 := hzx.length_le
        have h2 : z.1.2.length = y.1.2.length + 1 := rfl
        omega
      refine ⟨x, hyz.trans hzx, hne_yx, hmx, fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨_, _, q', _, hdl_z, hedge⟩ := hup k hk
        rw [← hmz] at hdl_z
        rw [← hR_eq] at hedge
        have hstep_zy : UpWalk T' s O' (uNFAs.get ⟨k, hk⟩) z y (v₂.2.1.getD k 0) (uTop.getD k 0) :=
          UpWalk.step rfl hdl_z hedge (UpWalk.refl (hy ▸ huTop k hk))
        exact (hup_xz k hk).trans hstep_zy
      · obtain ⟨_, _, p', _, hdl_y, hedge⟩ := hdn k hk
        rw [← hy] at hdl_y
        rw [← hR_eq] at hedge
        exact DnWalk.step rfl hdl_y hedge (hdn_zx k hk)
  exact hgen (m₁, u₁, d₁) (m₂, u₂, d₂) h

/-- Exact completeness of `ChainReachPos`: any strict ancestor-descendant pair `(y, x)` carrying
simultaneous `UpWalk`s and `DnWalk`s yields a `ChainReachPos` witness. -/
theorem chainReachPos_complete {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {uNFAs dNFAs : List RoleNFA}
    (hWFu : ∀ A ∈ uNFAs, A.WellFormed) (hWFd : ∀ A ∈ dNFAs, A.WellFormed)
    {y x : UElem T' s O'} (hyx : IsDesc y x) (hne : y ≠ x)
    {uBot uTop dTop dBot : List ℕ}
    (huB : uBot.length = uNFAs.length) (huT : uTop.length = uNFAs.length)
    (hdT : dTop.length = dNFAs.length)
    (hUp : ∀ k (hk : k < uNFAs.length),
      UpWalk T' s O' (uNFAs.get ⟨k, hk⟩) x y (uBot.getD k 0) (uTop.getD k 0))
    (hDn : ∀ k (hk : k < dNFAs.length),
      DnWalk T' s O' (dNFAs.get ⟨k, hk⟩) y x (dTop.getD k 0) (dBot.getD k 0)) :
    ∃ u₀ dEnd : List ℕ,
      u₀.length = uNFAs.length ∧ dEnd.length = dNFAs.length ∧
      ChainReachPos T' s O' uNFAs dNFAs (mState y, u₀, dTop) (mState x, uBot, dEnd) ∧
      (∀ k (hk : k < uNFAs.length),
        DownLoop T' s O' (uNFAs.get ⟨k, hk⟩) (mState y) (u₀.getD k 0) (uTop.getD k 0)) ∧
      (∀ k (hk : k < dNFAs.length),
        DownLoop T' s O' (dNFAs.get ⟨k, hk⟩) (mState x) (dEnd.getD k 0) (dBot.getD k 0)) := by
  classical
  -- Unpack a 1-step `UpWalk z y` where `z` is a child of `y`
  have hUp1 : ∀ {A : RoleNFA} (hA : A.WellFormed) {z y : UElem T' s O'} {R Y p₁ p₄},
      z.1 = (y.1.1, (R, Y) :: y.1.2) → UpWalk T' s O' A z y p₁ p₄ →
      ∃ q' p₃, q' < A.numStates ∧ p₃ < A.numStates ∧ p₁ < A.numStates ∧
        DownLoop T' s O' A (mState z) p₁ q' ∧ EdgeUp T' A R q' p₃ ∧
        DownLoop T' s O' A (mState y) p₃ p₄ := by
    intro A hA z y R Y p₁ p₄ hpar h
    cases h with
    | refl _ =>
      have := congrArg (fun p => p.2.length) hpar
      simp at this
    | @step _ y' _ R' Y' _ q' p₃ _ hpar' hdl hup hrest =>
      have hy' : y' = y := by
        rw [hpar] at hpar'; injection hpar' with hq hl; injection hl with _ ht
        exact Subtype.ext (Prod.ext hq.symm ht.symm)
      subst hy'
      have hR : R' = R := by
        rw [hpar] at hpar'; injection hpar' with _ hl; injection hl with hp _
        injection hp with hR _; exact hR.symm
      subst hR
      cases hrest with
      | refl hdl_y =>
        have ⟨_, _, hre, _, _⟩ := hup
        exact ⟨q', p₃, (hA.2 _ hre).1, (hA.2 _ hre).2, hdl.start_lt hA, hdl, hup, hdl_y⟩
      | step hpar2 _ _ hrest2 =>
        have hlen := hrest2.isDesc.length_le
        have := congrArg (fun p => p.2.length) hpar2
        simp at this; omega
  -- Unpack a 1-step `DnWalk y z` where `z` is a child of `y`
  have hDn1 : ∀ {A : RoleNFA} (hA : A.WellFormed) {y z : UElem T' s O'} {R Y p₁ p₄},
      z.1 = (y.1.1, (R, Y) :: y.1.2) → DnWalk T' s O' A y z p₁ p₄ →
      ∃ p' q₃, p' < A.numStates ∧ q₃ < A.numStates ∧ p₁ < A.numStates ∧
        DownLoop T' s O' A (mState y) p₁ p' ∧ EdgeDown T' A R p' q₃ ∧
        DownLoop T' s O' A (mState z) q₃ p₄ := by
    intro A hA y z R Y p₁ p₄ hpar h
    cases h with
    | refl _ =>
      have := congrArg (fun p => p.2.length) hpar
      simp at this
    | @step _ z' _ R' Y' _ p' q₃ _ hpar' hdl hdn hrest =>
      have hz' : z' = z := by
        have hlen := hrest.isDesc.length_le
        have h1 : z.1.2.length = y.1.2.length + 1 := by rw [hpar]; simp
        have h2 : z'.1.2.length = y.1.2.length + 1 := by rw [hpar']; simp
        exact (hrest.isDesc.eq_of_length_le (by omega)).symm
      subst hz'
      have hR : R' = R := by
        rw [hpar] at hpar'; injection hpar' with _ hl; injection hl with hp _
        injection hp with hR _; exact hR.symm
      subst hR
      cases hrest with
      | refl hdl_z =>
        have ⟨_, _, hre, _, _⟩ := hdn
        exact ⟨p', q₃, (hA.2 _ hre).1, (hA.2 _ hre).2, hdl.start_lt hA, hdl, hdn, hdl_z⟩
      | step hpar2 _ _ hrest2 =>
        have hlen := hrest2.isDesc.length_le
        have := congrArg (fun p => p.2.length) hpar2
        simp at this; omega
  -- Induct on `x.1.2.length - y.1.2.length` (≥ 1)
  induction hd : x.1.2.length - y.1.2.length generalizing y uTop dTop with
  | zero => exact absurd (hyx.eq_of_length_le (by omega)).symm hne
  | succ k ih =>
    obtain ⟨hq, ext, hext⟩ := hyx
    have hext_ne : ext ≠ [] := fun h0 => by
      rw [h0, List.nil_append] at hext; rw [hext] at hd; omega
    obtain ⟨pre, p, hpre_eq⟩ : ∃ pre p, ext = pre ++ [p] := by
      rcases List.eq_nil_or_concat ext with rfl | ⟨pre, p, heq⟩
      · exact absurd rfl hext_ne
      · exact ⟨pre, p, by simpa [List.concat_eq_append] using heq⟩
    have hsplit_x : x.1.2 = pre ++ (p :: y.1.2) := by
      rw [hext, hpre_eq, List.append_assoc, List.singleton_append]
    have hvz : ValidPath T' s O' (y.1.1, p :: y.1.2) := by
      have hvx : ValidPath T' s O' (y.1.1, pre ++ (p :: y.1.2)) :=
        (Prod.ext hq hsplit_x.symm : (y.1.1, pre ++ (p :: y.1.2)) = x.1) ▸ x.2
      have hdrop :
          ∀ (l₁ l₂ : List (Finset (Fin T'.roles.length) × Finset (Fin T'.concepts.length))),
          ValidPath T' s O' (y.1.1, l₁ ++ l₂) → ValidPath T' s O' (y.1.1, l₂) := by
        intro l₁ l₂ hv
        induction l₁ with
        | nil => exact hv
        | cons a tl ihl =>
          rcases a with ⟨Ra, Ya⟩
          exact ihl ((validPath_step_iff y.1.1 (tl ++ l₂) Ra Ya).mp hv).1
      exact hdrop pre (p :: y.1.2) hvx
    let z : UElem T' s O' := ⟨(y.1.1, p :: y.1.2), hvz⟩
    have hzpar : z.1 = (y.1.1, (p.1, p.2) :: y.1.2) := rfl
    have hyz : IsDesc y z := ⟨rfl, [p], rfl⟩
    have hzx : IsDesc z x := ⟨hq, pre, hsplit_x⟩
    have hmz : mState z = .anon (mState y).node p.1 p.2 := by
      rw [mState_node]; rfl
    have hmst : MStep T' s O' (mState y) (mState z) :=
      (validPath_step_iff_mStep y p.1 p.2).mp hvz
    cases k with
    | zero =>
      -- `z = x`! Single step!
      have hzlen : z.1.2.length = y.1.2.length + 1 := rfl
      have hzx_eq : z = x := (hzx.eq_of_length_le (by omega)).symm
      subst hzx_eq
      have hUex : ∀ k : Fin uNFAs.length,
          ∃ q' p₃, q' < (uNFAs.get k).numStates ∧ p₃ < (uNFAs.get k).numStates ∧
            uBot.getD k.1 0 < (uNFAs.get k).numStates ∧
            DownLoop T' s O' (uNFAs.get k) (mState z) (uBot.getD k.1 0) q' ∧
            EdgeUp T' (uNFAs.get k) p.1 q' p₃ ∧
            DownLoop T' s O' (uNFAs.get k) (mState y) p₃ (uTop.getD k.1 0) :=
        fun k => hUp1 (hWFu _ (List.get_mem _ _)) hzpar (hUp k.1 k.2)
      have hDex : ∀ k : Fin dNFAs.length,
          ∃ p' q₃, p' < (dNFAs.get k).numStates ∧ q₃ < (dNFAs.get k).numStates ∧
            dTop.getD k.1 0 < (dNFAs.get k).numStates ∧
            DownLoop T' s O' (dNFAs.get k) (mState y) (dTop.getD k.1 0) p' ∧
            EdgeDown T' (dNFAs.get k) p.1 p' q₃ ∧
            DownLoop T' s O' (dNFAs.get k) (mState z) q₃ (dBot.getD k.1 0) :=
        fun k => hDn1 (hWFd _ (List.get_mem _ _)) hzpar (hDn k.1 k.2)
      let u₀ : List ℕ := List.ofFn fun k : Fin uNFAs.length =>
        Classical.choose (Classical.choose_spec (hUex k))
      let dEnd : List ℕ := List.ofFn fun k : Fin dNFAs.length =>
        Classical.choose (Classical.choose_spec (hDex k))
      refine ⟨u₀, dEnd, List.length_ofFn, List.length_ofFn, ChainReachPos.single ?_, ?_, ?_⟩
      · refine ⟨p.1, p.2, hmz, hmst, List.length_ofFn, huB, hdT, List.length_ofFn,
          fun k hk => ?_, fun k hk => ?_⟩
        · have hsp := Classical.choose_spec (Classical.choose_spec (hUex ⟨k, hk⟩))
          have hget : u₀.getD k 0 = Classical.choose (Classical.choose_spec (hUex ⟨k, hk⟩)) := by
            simp [u₀, List.getD_eq_getElem?_getD, hk]
          rw [hget]
          exact ⟨hsp.2.1, hsp.2.2.1, _, hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
        · have hsp := Classical.choose_spec (Classical.choose_spec (hDex ⟨k, hk⟩))
          have hget : dEnd.getD k 0 = Classical.choose (Classical.choose_spec (hDex ⟨k, hk⟩)) := by
            simp [dEnd, List.getD_eq_getElem?_getD, hk]
          rw [hget]
          exact ⟨hsp.2.2.1, hsp.2.1, _, hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
      · intro k hk
        have hsp := Classical.choose_spec (Classical.choose_spec (hUex ⟨k, hk⟩))
        have hget : u₀.getD k 0 = Classical.choose (Classical.choose_spec (hUex ⟨k, hk⟩)) := by
          simp [u₀, List.getD_eq_getElem?_getD, hk]
        rw [hget]; exact hsp.2.2.2.2.2
      · intro k hk
        have hsp := Classical.choose_spec (Classical.choose_spec (hDex ⟨k, hk⟩))
        have hget : dEnd.getD k 0 = Classical.choose (Classical.choose_spec (hDex ⟨k, hk⟩)) := by
          simp [dEnd, List.getD_eq_getElem?_getD, hk]
        rw [hget]; exact hsp.2.2.2.2.2
    | succ k' =>
      -- `z ≠ x`! Split every `UpWalk` and `DnWalk` at `z`, then apply IH!
      have hne_zx : z ≠ x := fun h => by
        subst h; have : z.1.2.length = y.1.2.length + 1 := rfl; omega
      have hUsplit : ∀ k : Fin uNFAs.length,
          ∃ pm < (uNFAs.get k).numStates,
            UpWalk T' s O' (uNFAs.get k) x z (uBot.getD k.1 0) pm ∧
            UpWalk T' s O' (uNFAs.get k) z y pm (uTop.getD k.1 0) :=
        fun k => (hUp k.1 k.2).split (hWFu _ (List.get_mem _ _)) hyz hzx
      have hDsplit : ∀ k : Fin dNFAs.length,
          ∃ pm < (dNFAs.get k).numStates,
            DnWalk T' s O' (dNFAs.get k) y z (dTop.getD k.1 0) pm ∧
            DnWalk T' s O' (dNFAs.get k) z x pm (dBot.getD k.1 0) :=
        fun k => (hDn k.1 k.2).split (hWFd _ (List.get_mem _ _)) hyz hzx
      let uMid : List ℕ := List.ofFn fun k : Fin uNFAs.length => Classical.choose (hUsplit k)
      have hU1_step : ∀ k : Fin uNFAs.length,
          ∃ q' p₃, q' < (uNFAs.get k).numStates ∧ p₃ < (uNFAs.get k).numStates ∧
            uMid.getD k.1 0 < (uNFAs.get k).numStates ∧
            DownLoop T' s O' (uNFAs.get k) (mState z) (uMid.getD k.1 0) q' ∧
            EdgeUp T' (uNFAs.get k) p.1 q' p₃ ∧
            DownLoop T' s O' (uNFAs.get k) (mState y) p₃ (uTop.getD k.1 0) := fun k => by
        have hget : uMid.getD k.1 0 = Classical.choose (hUsplit k) := by
          simp [uMid, List.getD_eq_getElem?_getD, k.2]
        rw [hget]
        exact hUp1 (hWFu _ (List.get_mem _ _)) hzpar (Classical.choose_spec (hUsplit k)).2.2
      have hD1_step : ∀ k : Fin dNFAs.length,
          ∃ p' q₃, p' < (dNFAs.get k).numStates ∧ q₃ < (dNFAs.get k).numStates ∧
            dTop.getD k.1 0 < (dNFAs.get k).numStates ∧
            DownLoop T' s O' (dNFAs.get k) (mState y) (dTop.getD k.1 0) p' ∧
            EdgeDown T' (dNFAs.get k) p.1 p' q₃ ∧
            DownLoop T' s O' (dNFAs.get k) (mState z) q₃ (Classical.choose (hDsplit k)) := fun k =>
        hDn1 (hWFd _ (List.get_mem _ _)) hzpar (Classical.choose_spec (hDsplit k)).2.1
      let dMid : List ℕ := List.ofFn fun k : Fin dNFAs.length =>
        Classical.choose (Classical.choose_spec (hD1_step k))
      have hUp_z : ∀ k (hk : k < uNFAs.length),
          UpWalk T' s O' (uNFAs.get ⟨k, hk⟩) x z (uBot.getD k 0) (uMid.getD k 0) := fun k hk => by
        have hget : uMid.getD k 0 = Classical.choose (hUsplit ⟨k, hk⟩) := by
          simp [uMid, List.getD_eq_getElem?_getD, hk]
        rw [hget]; exact (Classical.choose_spec (hUsplit ⟨k, hk⟩)).2.1
      have hDn_z : ∀ k (hk : k < dNFAs.length),
          DnWalk T' s O' (dNFAs.get ⟨k, hk⟩) z x (dMid.getD k 0) (dBot.getD k 0) := fun k hk => by
        have hget : dMid.getD k 0 =
          Classical.choose (Classical.choose_spec (hD1_step ⟨k, hk⟩)) := by
          simp [dMid, List.getD_eq_getElem?_getD, hk]
        rw [hget]
        have hdl := (Classical.choose_spec (Classical.choose_spec (hD1_step ⟨k, hk⟩))).2.2.2.2.2
        exact (Classical.choose_spec (hDsplit ⟨k, hk⟩)).2.2.downLoop_left hdl
      have hdiff_z : x.1.2.length - z.1.2.length = k' + 1 := by
        have : z.1.2.length = y.1.2.length + 1 := rfl; omega
      obtain ⟨uZ0, dEnd, huZ0, hdEnd, hcr_zx, huZ_dl, hdEnd_dl⟩ :=
        ih hzx hne_zx List.length_ofFn List.length_ofFn hUp_z hDn_z hdiff_z
      -- Absorb `huZ_dl : DownLoop z (uZ0[k]) (uMid[k])` into `hU1_step`!
      let u₀ : List ℕ := List.ofFn fun k : Fin uNFAs.length =>
        Classical.choose (Classical.choose_spec (hU1_step k))
      refine ⟨u₀, dEnd, List.length_ofFn, hdEnd,
        ChainReachPos.cons ?_ hcr_zx, ?_, hdEnd_dl⟩
      · refine ⟨p.1, p.2, hmz, hmst, List.length_ofFn, huZ0, hdT, List.length_ofFn,
          fun k hk => ?_, fun k hk => ?_⟩
        · have hsp := Classical.choose_spec (Classical.choose_spec (hU1_step ⟨k, hk⟩))
          have hget0 : u₀.getD k 0 =
            Classical.choose (Classical.choose_spec (hU1_step ⟨k, hk⟩)) := by
            simp [u₀, List.getD_eq_getElem?_getD, hk]
          rw [hget0]
          exact ⟨hsp.2.1, (huZ_dl k hk).start_lt (hWFu _ (List.get_mem _ _)), _, hsp.1,
            DownLoop.trans (huZ_dl k hk) hsp.2.2.2.1, hsp.2.2.2.2.1⟩
        · have hsp := Classical.choose_spec (Classical.choose_spec (hD1_step ⟨k, hk⟩))
          have hgetm : dMid.getD k 0 =
            Classical.choose (Classical.choose_spec (hD1_step ⟨k, hk⟩)) := by
            simp [dMid, List.getD_eq_getElem?_getD, hk]
          rw [hgetm]
          exact ⟨hsp.2.2.1, hsp.2.1, _, hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
      · intro k hk
        have hsp := Classical.choose_spec (Classical.choose_spec (hU1_step ⟨k, hk⟩))
        have hget0 : u₀.getD k 0 = Classical.choose (Classical.choose_spec (hU1_step ⟨k, hk⟩)) := by
          simp [u₀, List.getD_eq_getElem?_getD, hk]
        rw [hget0]; exact hsp.2.2.2.2.2

end Papers.arxiv_2203_09361
