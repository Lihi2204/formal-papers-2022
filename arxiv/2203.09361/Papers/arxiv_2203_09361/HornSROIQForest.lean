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

public import Papers.arxiv_2203_09361.HornSROIQForestWalk

/-!
# Bounded Steiner-Tree Witness Characterization for CQ Answering in Horn-SROIQ

This module defines `SteinerWitness` — a finite witness of at most `8 * cq.atoms.length + 1`
Markov states linked by `ChainReachPos` compressed tree edges — and proves the exact equivalence
`cq_evalOW_sroiqRBoxClosure_iff_steinerWitness` between evaluating a conjunctive query `cq` in
the universal model `sroiqRBoxClosure T rank dir B (forestInterp T' s O' a₀ ha₀)` and the
existence of a `SteinerWitness`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Helper Lemmas on Terms, Named Roots, and Steiner Ancestry -/

/-- Named root quotient class of a constant `a ∈ O'`. -/
@[expose] noncomputable def namedRootOf {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a : ℕ} (ha : a ∈ O') : NamedRoot T' s O' :=
  Quotient.mk (namedSetoid T' s O') ⟨.ind a, SatFact.named_ind ha⟩

theorem mState_eq_root_iff {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T' s O') (q : NamedRoot T' s O') :
    mState x = .root q ↔ x = ⟨(q, []), validPath_nil q⟩ := by
  rcases x with ⟨⟨qx, lx⟩, hvx⟩
  cases lx with
  | nil =>
    simp only [mState_def, MState.root.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true]
  | cons hd tl =>
    rcases hd with ⟨R, Y⟩
    simp [mState_def]

theorem forestInterp_concept_none_iff {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (hsO : s.adom ⊆ O') {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {c : ℕ} (hc : T'.cIdx c = none)
    (x : UElem T' s O') :
    (forestInterp T' s O' a₀ ha₀).interp (conceptPred c) [x] ↔
      ∃ a, ∃ (ha : a ∈ O'), ⟨conceptPred c, [a]⟩ ∈ s ∧ mState x = .root (namedRootOf ha) := by
  simp only [forestInterp_def, conceptPred_def, ↓reduceIte, hc]
  constructor
  · rintro ⟨args, hmem, hmap⟩
    cases args with
    | nil => simp at hmap
    | cons a tl =>
      cases tl with
      | cons _ _ => simp at hmap
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
        have ha : a ∈ O' := hsO (mem_adom_of_mem_state hmem List.mem_cons_self)
        refine ⟨a, ha, hmem, (mState_eq_root_iff x _).mpr ?_⟩
        rw [hmap]
        exact forestInterp_const_of_mem (ha₀ := ha₀) ha
  · rintro ⟨a, ha, hmem, hms⟩
    refine ⟨[a], hmem, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [(mState_eq_root_iff x _).mp hms]
    exact (forestInterp_const_of_mem (ha₀ := ha₀) ha).symm

theorem forestInterp_role_none_iff {T' : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (hsO : s.adom ⊆ O') {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {r : ℕ} (hr : T'.rIdx r = none)
    (x y : UElem T' s O') :
    (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [x, y] ↔
      ∃ a₁, ∃ (ha₁ : a₁ ∈ O'), ∃ a₂, ∃ (ha₂ : a₂ ∈ O'),
        ⟨rolePred r, [a₁, a₂]⟩ ∈ s ∧
        mState x = .root (namedRootOf ha₁) ∧ mState y = .root (namedRootOf ha₂) := by
  simp only [forestInterp_def, rolePred_def, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hr]
  constructor
  · rintro ⟨args, hmem, hmap⟩
    cases args with
    | nil => simp at hmap
    | cons a₁ tl =>
      cases tl with
      | nil => simp at hmap
      | cons a₂ tl₂ =>
        cases tl₂ with
        | cons _ _ => simp at hmap
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
          have ha₁ : a₁ ∈ O' := hsO (mem_adom_of_mem_state hmem List.mem_cons_self)
          have ha₂ : a₂ ∈ O' := hsO (mem_adom_of_mem_state hmem (by simp))
          refine ⟨a₁, ha₁, a₂, ha₂, hmem, (mState_eq_root_iff x _).mpr ?_,
            (mState_eq_root_iff y _).mpr ?_⟩
          · rw [hmap.1]; exact forestInterp_const_of_mem (ha₀ := ha₀) ha₁
          · rw [hmap.2]; exact forestInterp_const_of_mem (ha₀ := ha₀) ha₂
  · rintro ⟨a₁, ha₁, a₂, ha₂, hmem, hmx, hmy⟩
    refine ⟨[a₁, a₂], hmem, ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨by
        rw [(mState_eq_root_iff x _).mp hmx]
        exact (forestInterp_const_of_mem (ha₀ := ha₀) ha₁).symm,
      by
        rw [(mState_eq_root_iff y _).mp hmy]
        exact (forestInterp_const_of_mem (ha₀ := ha₀) ha₂).symm⟩

/-- Ground constant value of a term `t` under free-variable assignment `θ`, or `none` if `t` is
an existentially quantified variable of `cq`. -/
@[expose] def termGroundVal (cq : CQ) (θ : ℕ → ℕ) : Term → Option ℕ
  | .const c => some c
  | .var v => if v ∈ cq.exVars then none else some (θ v)

/-- Terms occurring directly in a `CQAtom`. -/
@[expose] def CQAtom.terms : CQAtom → List Term
  | .top t => [t]
  | .bot t => [t]
  | .concept _ t => [t]
  | .role _ t₁ t₂ => [t₁, t₂]

/-- Reflexive-transitive ancestor relation on a Steiner forest `par : Fin N → Option (Fin N)`:
`SteinerAnc par i k` means `i` is an ancestor of `k`. -/
inductive SteinerAnc {N : ℕ} (par : Fin N → Option (Fin N)) : Fin N → Fin N → Prop where
  | refl (i : Fin N) : SteinerAnc par i i
  | step {i j k : Fin N} : par k = some j → SteinerAnc par i j → SteinerAnc par i k

theorem SteinerAnc.trans {N : ℕ} {par : Fin N → Option (Fin N)} {i j k : Fin N}
    (h1 : SteinerAnc par i j) (h2 : SteinerAnc par j k) : SteinerAnc par i k := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact SteinerAnc.step hp ih

theorem SteinerAnc.le_of_par_lt {N : ℕ} {par : Fin N → Option (Fin N)}
    (hpar : ∀ i j, par i = some j → j.1 < i.1) {i k : Fin N} (h : SteinerAnc par i k) :
    i.1 ≤ k.1 := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih => have := hpar _ _ hp; omega

/-- Decidable check for `SteinerAnc` by following `par` at most `fuel` steps. -/
@[expose] def steinerAncB {N : ℕ} (par : Fin N → Option (Fin N)) : ℕ → Fin N → Fin N → Bool
  | 0, i, k => i == k
  | fuel + 1, i, k =>
    if i == k then true
    else match par k with
      | none => false
      | some j => steinerAncB par fuel i j

theorem steinerAncB_sound {N : ℕ} {par : Fin N → Option (Fin N)} :
    ∀ fuel (i k : Fin N), steinerAncB par fuel i k = true → SteinerAnc par i k
  | 0, i, k, h => by
    simp only [steinerAncB, beq_iff_eq] at h; subst h; exact SteinerAnc.refl _
  | fuel + 1, i, k, h => by
    simp only [steinerAncB] at h
    split_ifs at h with heq
    · rw [beq_iff_eq] at heq; subst heq; exact SteinerAnc.refl _
    · cases hp : par k with
      | none => simp [hp] at h
      | some j =>
        rw [hp] at h
        exact SteinerAnc.step hp (steinerAncB_sound fuel i j h)

theorem steinerAncB_complete {N : ℕ} {par : Fin N → Option (Fin N)}
    (hpar : ∀ i j, par i = some j → j.1 < i.1) {i k : Fin N} (h : SteinerAnc par i k) :
    ∀ fuel, k.1 ≤ fuel → steinerAncB par fuel i k = true := by
  induction h with
  | refl =>
    intro fuel _
    cases fuel with
    | zero => simp [steinerAncB]
    | succ f => simp [steinerAncB]
  | @step j k hp hanc ih =>
    intro fuel hle
    have hlt : j.1 < k.1 := hpar k j hp
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [steinerAncB]
      split_ifs with heq
      · rfl
      · rw [hp]; exact ih f (by omega)

theorem steinerAnc_iff_steinerAncB {N : ℕ} {par : Fin N → Option (Fin N)}
    (hpar : ∀ i j, par i = some j → j.1 < i.1) (i k : Fin N) :
    SteinerAnc par i k ↔ steinerAncB par N i k = true :=
  ⟨fun h => steinerAncB_complete hpar h N (Nat.le_of_lt k.2), steinerAncB_sound N i k⟩

/-! ### Bounded Steiner Witness Structure -/

/-- Role-atom indices traversing Steiner edge `(j, i)` upward (`i` on path `h₁ k ⇝ i₁`). -/
@[expose] def edgeUpAtoms (T : HornSROIQTBox) (cq : CQ) {N : ℕ}
    (par : Fin N → Option (Fin N)) (nodeOf : Term → Fin N)
    (h₁ : Fin cq.atoms.length → Fin N) (j i : Fin N) : List (Fin cq.atoms.length) :=
  (List.finRange cq.atoms.length).filter fun k =>
    match cq.atoms.get k with
    | .role r t₁ _ =>
      decide (r ∈ T.base.roles) &&
      steinerAncB par N i (nodeOf t₁) &&
      steinerAncB par N (h₁ k) j
    | _ => false

/-- Role-atom indices traversing Steiner edge `(j, i)` downward (`i` on path `h₂ k ⇝ i₂`). -/
@[expose] def edgeDnAtoms (T : HornSROIQTBox) (cq : CQ) {N : ℕ}
    (par : Fin N → Option (Fin N)) (nodeOf : Term → Fin N)
    (h₂ : Fin cq.atoms.length → Fin N) (j i : Fin N) : List (Fin cq.atoms.length) :=
  (List.finRange cq.atoms.length).filter fun k =>
    match cq.atoms.get k with
    | .role r _ t₂ =>
      decide (r ∈ T.base.roles) &&
      steinerAncB par N i (nodeOf t₂) &&
      steinerAncB par N (h₂ k) j
    | _ => false

/-- Role NFA associated to atom index `k` (or `singleRoleNFA 0` for non-role atoms). -/
@[expose] def atomRoleNFA (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ)
    (cq : CQ) (k : Fin cq.atoms.length) : RoleNFA :=
  match cq.atoms.get k with
  | .role r _ _ => buildRoleNFAs T rank dir B r
  | _ => singleRoleNFA 0

/-- A finite bounded Steiner-tree witness of size `0 < N ≤ 8 * cq.atoms.length + 1` certifying
that `cq` holds under `θ` in `sroiqRBoxClosure T rank dir B (forestInterp T' s O' a₀ ha₀)`. -/
structure SteinerWitness (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase : ℕ) (s : State) (O' : Finset ℕ) (cq : CQ) (θ : ℕ → ℕ) where
  /-- Number of Steiner forest nodes (`0 < N ≤ 8 * cq.atoms.length + 1`). -/
  N : ℕ
  hN_pos : 0 < N
  hN_le : N ≤ 8 * cq.atoms.length + 1
  /-- Parent pointer in the Steiner forest (`none` for named roots). -/
  par : Fin N → Option (Fin N)
  hpar_lt : ∀ i j, par i = some j → j.1 < i.1
  /-- Finite Markov state assigned to each Steiner node. -/
  ms : Fin N → MState (unfoldSROIQ T rank dir B freshBase) s O'
  hroot : ∀ i, par i = none ↔ ∃ q, ms i = .root q
  /-- Steiner node assigned to each query term. -/
  nodeOf : Term → Fin N
  hground : ∀ at_ ∈ cq.atoms, ∀ t ∈ at_.terms, ∀ a (ha : a ∈ O'),
    termGroundVal cq θ t = some a → ms (nodeOf t) = .root (namedRootOf ha)
  /-- Source-side high-point Steiner node for each role atom. -/
  h₁ : Fin cq.atoms.length → Fin N
  /-- Target-side high-point Steiner node for each role atom. -/
  h₂ : Fin cq.atoms.length → Fin N
  /-- Upward-leg NFA state annotation at each Steiner node for each role atom. -/
  uSt : Fin cq.atoms.length → Fin N → ℕ
  /-- Downward-leg NFA state annotation at each Steiner node for each role atom. -/
  dSt : Fin cq.atoms.length → Fin N → ℕ
  /-- Local satisfaction of every CQ atom. -/
  hatom : ∀ k : Fin cq.atoms.length,
    let T' := unfoldSROIQ T rank dir B freshBase
    match cq.atoms.get k with
    | .top _ => True
    | .bot _ => False
    | .concept c t =>
      match T'.cIdx c with
      | some jc => SatFact T' s O' (.concept jc (ms (nodeOf t)).node)
      | none => ∃ a, ∃ (ha : a ∈ O'), ⟨conceptPred c, [a]⟩ ∈ s ∧
          ms (nodeOf t) = .root (namedRootOf ha)
    | .role r t₁ t₂ =>
      if r ∈ T.base.roles then
        let A := buildRoleNFAs T rank dir B r
        let i₁ := nodeOf t₁
        let i₂ := nodeOf t₂
        SteinerAnc par (h₁ k) i₁ ∧ SteinerAnc par (h₂ k) i₂ ∧
        (∀ i, uSt k i < A.numStates ∧ dSt k i < A.numStates) ∧
        DownLoop T' s O' A (ms i₁) 0 (uSt k i₁) ∧
        DownLoop T' s O' A (ms i₂) (dSt k i₂) 1 ∧
        ((h₁ k = h₂ k ∧ DownLoop T' s O' A (ms (h₁ k)) (uSt k (h₁ k)) (dSt k (h₂ k))) ∨
         (∃ q₁ q₂ pm₁ pm₂, pm₁ < A.numStates ∧ pm₂ < A.numStates ∧
           SubToRoot T' s O' A (ms (h₁ k)) (uSt k (h₁ k)) q₁ pm₁ ∧
           RootToRoot T' s O' A q₁ pm₁ q₂ pm₂ ∧
           RootToSub T' s O' A q₂ pm₂ (ms (h₂ k)) (dSt k (h₂ k))))
      else
        ∃ a₁, ∃ (ha₁ : a₁ ∈ O'), ∃ a₂, ∃ (ha₂ : a₂ ∈ O'),
          ⟨rolePred r, [a₁, a₂]⟩ ∈ s ∧
          ms (nodeOf t₁) = .root (namedRootOf ha₁) ∧
          ms (nodeOf t₂) = .root (namedRootOf ha₂)
  /-- Compressed-edge simultaneous reachability on every Steiner edge `par i = some j`. -/
  hedge : ∀ i j : Fin N, par i = some j →
    let T' := unfoldSROIQ T rank dir B freshBase
    let uList := edgeUpAtoms T cq par nodeOf h₁ j i
    let dList := edgeDnAtoms T cq par nodeOf h₂ j i
    let uNFAs := uList.map (atomRoleNFA T rank dir B cq)
    let dNFAs := dList.map (atomRoleNFA T rank dir B cq)
    ∃ u₀ dEnd : List ℕ,
      u₀.length = uList.length ∧ dEnd.length = dList.length ∧
      ChainReachPos T' s O' uNFAs dNFAs
        (ms j, u₀, dList.map fun k => dSt k j)
        (ms i, uList.map fun k => uSt k i, dEnd) ∧
      (∀ idx (hidx : idx < uList.length),
        DownLoop T' s O' (atomRoleNFA T rank dir B cq (uList.get ⟨idx, hidx⟩))
          (ms j) (u₀.getD idx 0) (uSt (uList.get ⟨idx, hidx⟩) j)) ∧
      (∀ idx (hidx : idx < dList.length),
        DownLoop T' s O' (atomRoleNFA T rank dir B cq (dList.get ⟨idx, hidx⟩))
          (ms i) (dEnd.getD idx 0) (dSt (dList.get ⟨idx, hidx⟩) i))

/-! ### Helper: Top-Down Realization of a `SteinerWitness` in `forestInterp` -/

/-- Recursive top-down realization of Steiner nodes `0, ..., N-1` as elements of `UElem T' s O'`,
together with `mState (x i) = W.ms i` and `UpWalk`/`DnWalk` along every Steiner edge. -/
private theorem steinerWitness_realize {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {B freshBase : ℕ} {s : State} {O' : Finset ℕ} {cq : CQ} {θ : ℕ → ℕ}
    (W : SteinerWitness T rank dir B freshBase s O' cq θ) :
    let T' := unfoldSROIQ T rank dir B freshBase
    ∃ x : Fin W.N → UElem T' s O',
      (∀ i, mState (x i) = W.ms i) ∧
      (∀ i j, W.par i = some j →
        let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i
        let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i
        (∀ k ∈ uList,
          UpWalk T' s O' (atomRoleNFA T rank dir B cq k) (x i) (x j) (W.uSt k i) (W.uSt k j)) ∧
        (∀ k ∈ dList,
          DnWalk T' s O' (atomRoleNFA T rank dir B cq k) (x j) (x i) (W.dSt k j) (W.dSt k i))) := by
  classical
  let T' := unfoldSROIQ T rank dir B freshBase
  -- Build by strong induction on `m ≤ W.N`
  have hprefix : ∀ m, m ≤ W.N →
      ∃ x : (i : Fin W.N) → i.1 < m → UElem T' s O',
        (∀ i (hi : i.1 < m), mState (x i hi) = W.ms i) ∧
        (∀ i (hi : i.1 < m) j (hp : W.par i = some j),
          let hj : j.1 < m := Nat.lt_trans (W.hpar_lt i j hp) hi
          (∀ k ∈ edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i,
            UpWalk T' s O' (atomRoleNFA T rank dir B cq k)
              (x i hi) (x j hj) (W.uSt k i) (W.uSt k j)) ∧
          (∀ k ∈ edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i,
            DnWalk T' s O' (atomRoleNFA T rank dir B cq k)
              (x j hj) (x i hi) (W.dSt k j) (W.dSt k i))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨xPrev, hmsPrev, hedgePrev⟩ := ih (Nat.le_of_succ_le hm)
      let i0 : Fin W.N := ⟨m, hm⟩
      -- Construct `xi0 : UElem T' s O'` for node `i0`
      have hex_i0 : ∃ xi0 : UElem T' s O',
          mState xi0 = W.ms i0 ∧
          (∀ j (hp : W.par i0 = some j),
            let hj : j.1 < m := W.hpar_lt i0 j hp
            (∀ k ∈ edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i0,
              UpWalk T' s O' (atomRoleNFA T rank dir B cq k)
                xi0 (xPrev j hj) (W.uSt k i0) (W.uSt k j)) ∧
            (∀ k ∈ edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i0,
              DnWalk T' s O' (atomRoleNFA T rank dir B cq k)
                (xPrev j hj) xi0 (W.dSt k j) (W.dSt k i0))) := by
        by_cases hnone : W.par i0 = none
        · obtain ⟨q, hq⟩ := (W.hroot i0).mp hnone
          refine ⟨⟨(q, []), validPath_nil q⟩, by rw [hq]; rfl,
            fun j hp' => by simp [hnone] at hp'⟩
        · obtain ⟨j0, hp⟩ := Option.ne_none_iff_exists'.mp hnone
          have hj0 : j0.1 < m := W.hpar_lt i0 j0 hp
          obtain ⟨u₀, dEnd, _, _, hcr, huDL, hdDL⟩ := W.hedge i0 j0 hp
          let uList := edgeUpAtoms T cq W.par W.nodeOf W.h₁ j0 i0
          let dList := edgeDnAtoms T cq W.par W.nodeOf W.h₂ j0 i0
          let uTop := uList.map fun k => W.uSt k j0
          let dBot := dList.map fun k => W.dSt k i0
          have huDL' : ∀ idx (hidx : idx < (uList.map (atomRoleNFA T rank dir B cq)).length),
              DownLoop T' s O' ((uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩)
                (W.ms j0) (u₀.getD idx 0) (uTop.getD idx 0) := by
            intro idx hidx
            have hidx' : idx < uList.length := by simpa using hidx
            have hgetA : (uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩ =
                atomRoleNFA T rank dir B cq (uList.get ⟨idx, hidx'⟩) := by
              simp [List.get_eq_getElem]
            have hgetT : uTop.getD idx 0 = W.uSt (uList.get ⟨idx, hidx'⟩) j0 := by
              simp [uTop, List.getD_eq_getElem?_getD, hidx']
            rw [hgetA, hgetT]
            exact huDL idx hidx'
          have hdDL' : ∀ idx (hidx : idx < (dList.map (atomRoleNFA T rank dir B cq)).length),
              DownLoop T' s O' ((dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩)
                (W.ms i0) (dEnd.getD idx 0) (dBot.getD idx 0) := by
            intro idx hidx
            have hidx' : idx < dList.length := by simpa using hidx
            have hgetA : (dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx⟩ =
                atomRoleNFA T rank dir B cq (dList.get ⟨idx, hidx'⟩) := by
              simp [List.get_eq_getElem]
            have hgetB : dBot.getD idx 0 = W.dSt (dList.get ⟨idx, hidx'⟩) i0 := by
              simp [dBot, List.getD_eq_getElem?_getD, hidx']
            rw [hgetA, hgetB]
            exact hdDL idx hidx'
          obtain ⟨xi0, _, _, hmx, hUp, hDn⟩ :=
            chainReachPos_sound hcr (xPrev j0 hj0) (hmsPrev j0 hj0) uTop dBot huDL' hdDL'
          refine ⟨xi0, hmx, fun j hp' => ?_⟩
          have hjeq : j = j0 := by rw [hp] at hp'; injection hp' with h; exact h.symm
          subst hjeq
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨idx, hidx, hkeq⟩ := List.getElem_of_mem hk
            have hidx_map : idx < (uList.map (atomRoleNFA T rank dir B cq)).length := by
              simpa [uList] using hidx
            have hw := hUp idx hidx_map
            have hgetA : (uList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx_map⟩ =
                atomRoleNFA T rank dir B cq k := by
              simp only [List.get_eq_getElem, List.getElem_map]
              exact congrArg _ hkeq
            have hget1 : (uList.map fun k' => W.uSt k' i0).getD idx 0 = W.uSt k i0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
              simp [hkeq]
            have hget2 : uTop.getD idx 0 = W.uSt k j := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
              simp [hkeq]
            rw [hgetA, hget1, hget2] at hw
            exact hw
          · obtain ⟨idx, hidx, hkeq⟩ := List.getElem_of_mem hk
            have hidx_map : idx < (dList.map (atomRoleNFA T rank dir B cq)).length := by
              simpa [dList] using hidx
            have hw := hDn idx hidx_map
            have hgetA : (dList.map (atomRoleNFA T rank dir B cq)).get ⟨idx, hidx_map⟩ =
                atomRoleNFA T rank dir B cq k := by
              simp only [List.get_eq_getElem, List.getElem_map]
              exact congrArg _ hkeq
            have hget1 : (dList.map fun k' => W.dSt k' j).getD idx 0 = W.dSt k j := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
              simp [hkeq]
            have hget2 : dBot.getD idx 0 = W.dSt k i0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
              simp [hkeq]
            rw [hgetA, hget1, hget2] at hw
            exact hw
      obtain ⟨xi0, hmsi0, hedgei0⟩ := hex_i0
      let xNew : (i : Fin W.N) → i.1 < m + 1 → UElem T' s O' := fun i hi =>
        if hlt : i.1 < m then xPrev i hlt else xi0
      refine ⟨xNew, fun i hi => ?_, fun i hi j hp => ?_⟩
      · dsimp only [xNew]
        split_ifs with hlt
        · exact hmsPrev i hlt
        · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst heq; exact hmsi0
      · have hjlt : j.1 < m := by have := W.hpar_lt i j hp; omega
        dsimp only [xNew]
        simp only [hjlt, ↓reduceDIte]
        split_ifs with hlt
        · exact hedgePrev i hlt j hp
        · have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst heq; exact hedgei0 j hp
  obtain ⟨xAll, hmsAll, hedgeAll⟩ := hprefix W.N le_rfl
  exact ⟨fun i => xAll i i.2, fun i => hmsAll i i.2, fun i j hp => hedgeAll i i.2 j hp⟩

/-! ### Exact Equivalence: `cq.evalOW UStar θ ↔ Nonempty SteinerWitness` -/

/-- Exact equivalence between CQ evaluation in the universal RBox-closed forest model `UStar`
and existence of a bounded `SteinerWitness`. -/
theorem cq_evalOW_sroiqRBoxClosure_iff_steinerWitness
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    (rank : ℕ → ℕ) (dir : ℕ → Bool) (B freshBase : ℕ)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (a₀ : ℕ) (ha₀ : a₀ ∈ O')
    (cq : CQ) (θ : ℕ → ℕ)
    (hcqC : ∀ a ∈ cq.atoms, a.consts ⊆ O')
    (hcqV : ∀ v ∈ cq.freeVars, θ v ∈ O') :
    let T' := unfoldSROIQ T rank dir B freshBase
    let UStar := sroiqRBoxClosure T rank dir B (forestInterp T' s O' a₀ ha₀)
    cq.evalOW UStar θ ↔ Nonempty (SteinerWitness T rank dir B freshBase s O' cq θ) := by
  classical
  let T' := unfoldSROIQ T rank dir B freshBase
  let U := forestInterp T' s O' a₀ ha₀
  let UStar := sroiqRBoxClosure T rank dir B U
  have hT'roles : T'.roles = T.base.roles := rfl
  have hmem_freeVars : ∀ {a : CQAtom} {v : ℕ}, a ∈ cq.atoms → v ∈ a.vars →
      v ∉ cq.exVars → v ∈ cq.freeVars := by
    intro a v ha hv hne
    rw [CQ.freeVars_def, Finset.mem_sdiff]
    refine ⟨?_, by simpa using hne⟩
    have hfold : ∀ (as : List CQAtom), a ∈ as → v ∈ as.foldr (fun x acc => x.vars ∪ acc) ∅ := by
      intro as has
      induction as with
      | nil => cases has
      | cons b bs ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp has with rfl | htl
        · exact Or.inl hv
        · exact Or.inr (ih htl)
    exact hfold cq.atoms ha
  constructor
  · -- FORWARD: `cq.evalOW UStar θ → Nonempty SteinerWitness`
    rintro ⟨σ, hσfree, hσatoms⟩
    -- Trivial case: `cq.atoms = []`
    by_cases hempty : cq.atoms = []
    · let q0 : NamedRoot T' s O' := namedRootOf ha₀
      have hlen0 : cq.atoms.length = 0 := by simp [hempty]
      refine ⟨{
        N := 1
        hN_pos := Nat.zero_lt_one
        hN_le := by omega
        par := fun _ => none
        hpar_lt := fun _ _ h => by cases h
        ms := fun _ => .root q0
        hroot := fun _ => ⟨fun _ => ⟨q0, rfl⟩, fun _ => rfl⟩
        nodeOf := fun _ => ⟨0, Nat.zero_lt_one⟩
        hground := fun _ hat => by rw [hempty] at hat; cases hat
        h₁ := fun k => absurd k.2 (by omega)
        h₂ := fun k => absurd k.2 (by omega)
        uSt := fun k => absurd k.2 (by omega)
        dSt := fun k => absurd k.2 (by omega)
        hatom := fun k => absurd k.2 (by omega)
        hedge := fun _ _ h => by cases h
      }⟩
    -- Non-empty `cq.atoms`: extract `RoleDecomp` for each TBox-role atom
    have hdecomp : ∀ (k : Fin cq.atoms.length) (r : ℕ) (t₁ t₂ : Term),
        cq.atoms.get k = .role r t₁ t₂ → r ∈ T.base.roles →
        let A := buildRoleNFAs T rank dir B r
        let x₁ := t₁.evalOW UStar σ
        let x₂ := t₂.evalOW UStar σ
        ∃ h₁ h₂ : UElem T' s O', ∃ p₁ p₂ : ℕ,
          p₁ < A.numStates ∧ p₂ < A.numStates ∧
          UpWalk T' s O' A x₁ h₁ 0 p₁ ∧ DnWalk T' s O' A h₂ x₂ p₂ 1 ∧
          ((h₁ = h₂ ∧ p₁ = p₂) ∨
           ∃ q₁ q₂ pm₁ pm₂, pm₁ < A.numStates ∧ pm₂ < A.numStates ∧
             SubToRoot T' s O' A (mState h₁) p₁ q₁ pm₁ ∧
             RootToRoot T' s O' A q₁ pm₁ q₂ pm₂ ∧
             RootToSub T' s O' A q₂ pm₂ (mState h₂) p₂) := by
      intro k r t₁ t₂ hget hr
      have hat := hσatoms (cq.atoms.get k) (List.get_mem _ _)
      rw [hget] at hat
      simp only [CQAtom.evalOW_eq4] at hat
      have hwalk := (sroiqRBoxClosure_role_mem_iff T rank dir B U hr _ _).mp hat
      have hwfA := buildRoleNFAsUpTo_wellFormed hwf rank dir B r
      have hAroles : ∀ e ∈ (buildRoleNFAs T rank dir B r).edges,
          ∀ r', e.2.1 = some r' → r' ∈ T'.roles := hwfA.2 hr
      rcases (roleWalk_decomp_iff hwfA.1 hAroles _ _).mp hwalk with
        ⟨h, p, hp, hup, hdn⟩ |
        ⟨h₁, h₂, q₁, q₂, p₁, hp1, pm₁, hpm1, pm₂, hpm2, p₂, hp2, hup, hsub, hrr, hr2s, hdn⟩
      · exact ⟨h, h, p, p, hp, hp, hup, hdn, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨h₁, h₂, p₁, p₂, hp1, hp2, hup, hdn,
          Or.inr ⟨q₁, q₂, pm₁, pm₂, hpm1, hpm2, hsub, hrr, hr2s⟩⟩
    -- Choose `h₁Elem k`, `h₂Elem k` for each atom `k`
    let h₁Elem : Fin cq.atoms.length → UElem T' s O' := fun k =>
      match hget : cq.atoms.get k with
      | .role r t₁ t₂ =>
        if hr : r ∈ T.base.roles then Classical.choose (hdecomp k r t₁ t₂ hget hr)
        else ⟨(namedRootOf ha₀, []), validPath_nil _⟩
      | _ => ⟨(namedRootOf ha₀, []), validPath_nil _⟩
    let h₂Elem : Fin cq.atoms.length → UElem T' s O' := fun k =>
      match hget : cq.atoms.get k with
      | .role r t₁ t₂ =>
        if hr : r ∈ T.base.roles then
          Classical.choose (Classical.choose_spec (hdecomp k r t₁ t₂ hget hr))
        else ⟨(namedRootOf ha₀, []), validPath_nil _⟩
      | _ => ⟨(namedRootOf ha₀, []), validPath_nil _⟩
    -- Collect `L : List (UElem T' s O')` of length `≤ 4 * cq.atoms.length`
    let atomPts (k : Fin cq.atoms.length) : List (UElem T' s O') :=
      match cq.atoms.get k with
      | .top t => [t.evalOW UStar σ]
      | .bot t => [t.evalOW UStar σ]
      | .concept _ t => [t.evalOW UStar σ]
      | .role r t₁ t₂ =>
        if r ∈ T.base.roles then [t₁.evalOW UStar σ, t₂.evalOW UStar σ, h₁Elem k, h₂Elem k]
        else [t₁.evalOW UStar σ, t₂.evalOW UStar σ]
    have hatomPts_le : ∀ k, (atomPts k).length ≤ 4 := fun k => by
      dsimp only [atomPts]
      cases cq.atoms.get k with
      | role r _ _ => by_cases h : r ∈ T.base.roles <;> simp [h]
      | _ => simp
    let L : List (UElem T' s O') := (List.finRange cq.atoms.length).flatMap atomPts
    have hL_le : L.length ≤ 4 * cq.atoms.length := by
      have hflat : ∀ (ks : List (Fin cq.atoms.length)),
          (ks.flatMap atomPts).length ≤ 4 * ks.length := by
        intro ks
        induction ks with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hatomPts_le k
          omega
      simpa [L, List.length_finRange] using hflat (List.finRange cq.atoms.length)
    have hL_ne : L ≠ [] := by
      have hpos : 0 < cq.atoms.length := List.length_pos_of_ne_nil hempty
      let k0 : Fin cq.atoms.length := ⟨0, hpos⟩
      have hne0 : atomPts k0 ≠ [] := by
        dsimp only [atomPts]
        cases cq.atoms.get k0 with
        | role r _ _ => by_cases h : r ∈ T.base.roles <;> simp [h]
        | _ => simp
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne0
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨k0, List.mem_finRange k0, hu⟩)
    -- Apply `lcaClosure_exists L`, deduplicate, and sort by ascending depth!
    obtain ⟨W0, hW0_le, hW0_sub, hW0_root, _⟩ := lcaClosure_exists L
    let Wnodup := W0.dedup
    let W := Wnodup.mergeSort (fun u v => decide (u.1.2.length ≤ v.1.2.length))
    have hW_mem : ∀ u, u ∈ W ↔ u ∈ W0 := fun u => by
      simp [W, Wnodup, List.mem_mergeSort, List.mem_dedup]
    have hW_nodup : W.Nodup := (List.nodup_mergeSort.mpr (List.nodup_dedup W0))
    have hW_len_le : W.length ≤ 8 * cq.atoms.length := by
      have h1 : W.length = Wnodup.length := List.length_mergeSort _
      have h2 : Wnodup.length ≤ W0.length := (List.dedup_sublist W0).length_le
      omega
    have hW_pos : 0 < W.length := by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hL_ne
      exact List.length_pos_of_mem ((hW_mem u).mpr (hW0_sub u hu))
    have hW_sorted : W.Pairwise (fun u v => u.1.2.length ≤ v.1.2.length) := by
      have hp := List.pairwise_mergeSort
        (le := fun u v : UElem T' s O' => decide (u.1.2.length ≤ v.1.2.length))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        Wnodup
      exact hp.imp (fun h => by simpa using h)
    have hW_idx_lt : ∀ i j : Fin W.length,
        (W.get j).1.2.length < (W.get i).1.2.length → j.1 < i.1 := by
      intro i j hlt
      by_contra hge
      have hij : i.1 ≤ j.1 := by omega
      rcases Nat.eq_or_lt_of_le hij with heq | hlt'
      · have : i = j := Fin.ext heq; subst this; omega
      · have hle := List.pairwise_iff_get.mp hW_sorted i j hlt'
        omega
    -- Every element of `L` is in `W`
    have hW_sub_L : ∀ u ∈ L, u ∈ W := fun u hu => (hW_mem u).mpr (hW0_sub u hu)
    -- `W` is root-closed
    have hW_root : ∀ u ∈ W, ⟨(u.1.1, []), validPath_nil _⟩ ∈ W := fun u hu =>
      (hW_mem _).mpr (hW0_root u ((hW_mem u).mp hu))
    -- Index lookup for any element in `W`
    have hidxOf : ∀ u ∈ W, ∃ i : Fin W.length, W.get i = u := fun u hu => by
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hu
      exact ⟨⟨idx, hidx⟩, heq⟩
    -- Define `par : Fin W.length → Option (Fin W.length)` = deepest strict ancestor in `W`
    have hpar_ex : ∀ i : Fin W.length,
        (W.get i).1.2 = [] ∨
        ∃ j : Fin W.length, IsDesc (W.get j) (W.get i) ∧ W.get j ≠ W.get i ∧
          ∀ j' : Fin W.length, IsDesc (W.get j') (W.get i) → W.get j' ≠ W.get i →
            IsDesc (W.get j') (W.get j) := by
      intro i
      by_cases hl0 : (W.get i).1.2 = []
      · exact Or.inl hl0
      · right
        let r : UElem T' s O' := ⟨((W.get i).1.1, []), validPath_nil _⟩
        have hrW : r ∈ W := hW_root (W.get i) (List.get_mem _ _)
        obtain ⟨jr, hjr⟩ := hidxOf r hrW
        have hne_r : W.get jr ≠ W.get i := fun h => by
          have : (W.get i).1.2 = [] := by rw [← h, hjr]
          exact hl0 this
        have hdesc_r : IsDesc (W.get jr) (W.get i) := by
          rw [hjr]; exact IsDesc.root_le (W.get i)
        -- Maximize `(W.get j).1.2.length` over strict ancestors `j` of `i` in `Fin W.length`
        let S : Finset (Fin W.length) :=
          Finset.univ.filter fun j => IsDesc (W.get j) (W.get i) ∧ W.get j ≠ W.get i
        have hSne : S.Nonempty := ⟨jr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdesc_r, hne_r⟩⟩
        obtain ⟨jmax, hjmaxS, hmax⟩ := S.exists_max_image (fun j => (W.get j).1.2.length) hSne
        have ⟨hdesc_m, hne_m⟩ := (Finset.mem_filter.mp hjmaxS).2
        refine ⟨jmax, hdesc_m, hne_m, fun j' hdj' hnej' => ?_⟩
        have hle := hmax j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj', hnej'⟩)
        rcases hdj'.comparable hdesc_m with h1 | h2
        · exact h1
        · have heq := h2.eq_of_length_le hle
          rw [heq]; exact IsDesc.refl _
    let par : Fin W.length → Option (Fin W.length) := fun i =>
      if h : (W.get i).1.2 = [] then none
      else some (Classical.choose ((hpar_ex i).resolve_left h))
    have hpar_spec : ∀ i j, par i = some j →
        IsDesc (W.get j) (W.get i) ∧ W.get j ≠ W.get i ∧
        ∀ j', IsDesc (W.get j') (W.get i) → W.get j' ≠ W.get i →
          IsDesc (W.get j') (W.get j) := by
      intro i j hp
      by_cases h0 : (W.get i).1.2 = []
      · simp only [par, h0, ↓reduceDIte] at hp; cases hp
      · simp only [par, h0, ↓reduceDIte, Option.some.injEq] at hp
        subst hp
        exact Classical.choose_spec ((hpar_ex i).resolve_left h0)
    have hpar_lt : ∀ i j, par i = some j → j.1 < i.1 := by
      intro i j hp
      obtain ⟨hdesc, hne, _⟩ := hpar_spec i j hp
      have hlt : (W.get j).1.2.length < (W.get i).1.2.length := by
        have hle := hdesc.length_le
        by_contra hge
        exact hne (hdesc.eq_of_length_le (by omega)).symm
      exact hW_idx_lt i j hlt
    -- `SteinerAnc par a b ↔ IsDesc (W.get a) (W.get b)`!
    have hanc_iff : ∀ a b : Fin W.length, SteinerAnc par a b ↔ IsDesc (W.get a) (W.get b) := by
      intro a b
      constructor
      · intro h
        induction h with
        | refl => exact IsDesc.refl _
        | step hp _ ih => exact ih.trans (hpar_spec _ _ hp).1
      · intro hdesc
        induction hb : b.1 using Nat.strong_induction_on generalizing b with
        | _ n ih =>
          by_cases hab : a = b
          · subst hab; exact SteinerAnc.refl a
          · have hne : W.get a ≠ W.get b := fun h => hab (hW_nodup.get_inj_iff.mp h)
            have hbl0 : (W.get b).1.2 ≠ [] := fun hb0 => by
              exact hne (hdesc.eq_of_length_le (by rw [hb0]; exact Nat.zero_le _)).symm
            have hp : ∃ j, par b = some j := by
              refine ⟨Classical.choose ((hpar_ex b).resolve_left hbl0), ?_⟩
              simp only [par, hbl0, ↓reduceDIte]
            obtain ⟨j, hpb⟩ := hp
            have haj : IsDesc (W.get a) (W.get j) := (hpar_spec b j hpb).2.2 a hdesc hne
            have hjlt : j.1 < n := by rw [← hb]; exact hpar_lt b j hpb
            exact SteinerAnc.step hpb (ih j.1 hjlt j haj rfl)
    -- `nodeOf : Term → Fin W.length`
    let nodeOf : Term → Fin W.length := fun t =>
      if h : t.evalOW UStar σ ∈ W then Classical.choose (hidxOf _ h) else ⟨0, hW_pos⟩
    have hnodeOf_eq : ∀ t, t.evalOW UStar σ ∈ W → W.get (nodeOf t) = t.evalOW UStar σ := by
      intro t ht
      simp only [nodeOf, ht, ↓reduceDIte]
      exact Classical.choose_spec (hidxOf _ ht)
    -- Terms of every atom in `cq.atoms` evaluate into `W`
    have hterm_in_W : ∀ k : Fin cq.atoms.length, ∀ t ∈ (cq.atoms.get k).terms,
        t.evalOW UStar σ ∈ W := by
      intro k t ht
      apply hW_sub_L
      refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩
      cases hget : cq.atoms.get k with
      | top t' =>
        rw [hget] at ht; simp only [CQAtom.terms, List.mem_singleton] at ht
        subst ht; dsimp only [atomPts]; rw [hget]; exact List.mem_cons_self
      | bot t' =>
        rw [hget] at ht; simp only [CQAtom.terms, List.mem_singleton] at ht
        subst ht; dsimp only [atomPts]; rw [hget]; exact List.mem_cons_self
      | concept c t' =>
        rw [hget] at ht; simp only [CQAtom.terms, List.mem_singleton] at ht
        subst ht; dsimp only [atomPts]; rw [hget]; exact List.mem_cons_self
      | role r t₁ t₂ =>
        rw [hget] at ht
        simp only [CQAtom.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
        dsimp only [atomPts]; rw [hget]
        by_cases hr : r ∈ T.base.roles
        · simp only [hr, ↓reduceIte]; rcases ht with rfl | rfl <;> simp
        · simp only [hr, ↓reduceIte]; rcases ht with rfl | rfl <;> simp
    -- High-point indices `h₁Idx k, h₂Idx k : Fin W.length`
    let h₁Idx : Fin cq.atoms.length → Fin W.length := fun k =>
      if h : h₁Elem k ∈ W then Classical.choose (hidxOf _ h) else ⟨0, hW_pos⟩
    let h₂Idx : Fin cq.atoms.length → Fin W.length := fun k =>
      if h : h₂Elem k ∈ W then Classical.choose (hidxOf _ h) else ⟨0, hW_pos⟩
    have hh1_in_W : ∀ k : Fin cq.atoms.length, ∀ r t₁ t₂, cq.atoms.get k = .role r t₁ t₂ →
        r ∈ T.base.roles → h₁Elem k ∈ W := fun k r t₁ t₂ hget hr => by
      apply hW_sub_L
      refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩
      dsimp only [atomPts]; rw [hget]; simp [hr]
    have hh2_in_W : ∀ k : Fin cq.atoms.length, ∀ r t₁ t₂, cq.atoms.get k = .role r t₁ t₂ →
        r ∈ T.base.roles → h₂Elem k ∈ W := fun k r t₁ t₂ hget hr => by
      apply hW_sub_L
      refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩
      dsimp only [atomPts]; rw [hget]; simp [hr]
    have hh1Elem_eq : ∀ k r t₁ t₂ (hget : cq.atoms.get k = .role r t₁ t₂) (hr : r ∈ T.base.roles),
        h₁Elem k = Classical.choose (hdecomp k r t₁ t₂ hget hr) := by
      intro k r t₁ t₂ hget hr
      dsimp only [h₁Elem]
      split
      · rename_i r' t₁' t₂' h'
        have heq := h'.symm.trans hget
        cases heq
        simp only [hr, ↓reduceDIte]
      · rename_i h'
        exact absurd hget (h' r t₁ t₂)
    have hh2Elem_eq : ∀ k r t₁ t₂ (hget : cq.atoms.get k = .role r t₁ t₂) (hr : r ∈ T.base.roles),
        h₂Elem k = Classical.choose (Classical.choose_spec (hdecomp k r t₁ t₂ hget hr)) := by
      intro k r t₁ t₂ hget hr
      dsimp only [h₂Elem]
      split
      · rename_i r' t₁' t₂' h'
        have heq := h'.symm.trans hget
        cases heq
        simp only [hr, ↓reduceDIte]
      · rename_i h'
        exact absurd hget (h' r t₁ t₂)
    -- Build NFA state annotations `uSt k, dSt k : Fin W.length → ℕ` by splitting `UpWalk`/`DnWalk`
    have huWalk_split : ∀ (k : Fin cq.atoms.length) (r : ℕ) (t₁ t₂ : Term),
        (hget : cq.atoms.get k = .role r t₁ t₂) → (hr : r ∈ T.base.roles) →
        let A := buildRoleNFAs T rank dir B r
        let p₁ := Classical.choose (Classical.choose_spec
          (Classical.choose_spec (hdecomp k r t₁ t₂ hget hr)))
        ∃ st : Fin W.length → ℕ,
          (∀ i, st i < A.numStates) ∧
          DownLoop T' s O' A (mState (W.get (nodeOf t₁))) 0 (st (nodeOf t₁)) ∧
          st (h₁Idx k) = p₁ ∧
          (∀ i j, par i = some j →
            SteinerAnc par i (nodeOf t₁) → SteinerAnc par (h₁Idx k) j →
            UpWalk T' s O' A (W.get i) (W.get j) (st i) (st j)) := by
      intro k r t₁ t₂ hget hr
      let A := buildRoleNFAs T rank dir B r
      have hAWF : A.WellFormed := (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
      have h0_lt : 0 < A.numStates := by have := hAWF.1; omega
      have hex := hdecomp k r t₁ t₂ hget hr
      let p₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      have hp1_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      have hp2_sp := Classical.choose_spec hp1_sp
      have hp1_lt : p₁ < A.numStates := hp2_sp.1
      have hup_all : UpWalk T' s O' A (t₁.evalOW UStar σ) (h₁Elem k) 0 p₁ := by
        rw [hh1Elem_eq k r t₁ t₂ hget hr]; exact hp2_sp.2.2.1
      have ht1W : W.get (nodeOf t₁) = t₁.evalOW UStar σ :=
        hnodeOf_eq t₁ (hterm_in_W k t₁ (by rw [hget]; simp [CQAtom.terms]))
      have hh1W : W.get (h₁Idx k) = h₁Elem k := by
        have hm := hh1_in_W k r t₁ t₂ hget hr
        simp only [h₁Idx, hm, ↓reduceDIte]; exact Classical.choose_spec (hidxOf _ hm)
      rw [← ht1W, ← hh1W] at hup_all
      have hpath : ∀ (a : Fin W.length), SteinerAnc par (h₁Idx k) a →
          ∀ (p_a : ℕ), p_a < A.numStates →
          UpWalk T' s O' A (W.get a) (W.get (h₁Idx k)) p_a p₁ →
          ∃ st : Fin W.length → ℕ,
            (∀ i, st i < A.numStates) ∧
            DownLoop T' s O' A (mState (W.get a)) p_a (st a) ∧
            st (h₁Idx k) = p₁ ∧
            (∀ i j, par i = some j → SteinerAnc par i a → SteinerAnc par (h₁Idx k) j →
              UpWalk T' s O' A (W.get i) (W.get j) (st i) (st j)) := by
        intro a
        induction ha_val : a.1 using Nat.strong_induction_on generalizing a with
        | _ n ih =>
          intro ha p_a hpa hup_a
          by_cases heq : a = h₁Idx k
          · subst heq
            have hdl_a : DownLoop T' s O' A (mState (W.get (h₁Idx k))) p_a p₁ := by
              cases hup_a with
              | refl hdl => exact hdl
              | step hpar' _ _ hrest =>
                have h1 := hrest.isDesc.length_le
                have h2 := congrArg (fun p => p.2.length) hpar'
                simp at h1 h2; omega
            refine ⟨fun _ => p₁, fun _ => hp1_lt, hdl_a, rfl, fun i j hp hia haj => ?_⟩
            have h1 := hpar_lt i j hp
            have h2 := SteinerAnc.le_of_par_lt hpar_lt hia
            have h3 := SteinerAnc.le_of_par_lt hpar_lt haj
            omega
          · have hab_desc : IsDesc (W.get (h₁Idx k)) (W.get a) := (hanc_iff _ _).mp ha
            have hne_W : W.get (h₁Idx k) ≠ W.get a :=
              fun h => heq (hW_nodup.get_inj_iff.mp h).symm
            have hal0 : (W.get a).1.2 ≠ [] := fun ha0 => by
              exact hne_W (hab_desc.eq_of_length_le (by rw [ha0]; exact Nat.zero_le _)).symm
            have hpa_some : ∃ b, par a = some b := by
              refine ⟨Classical.choose ((hpar_ex a).resolve_left hal0), ?_⟩
              simp only [par, hal0, ↓reduceDIte]
            obtain ⟨b, hpab⟩ := hpa_some
            have hblt : b.1 < n := by rw [← ha_val]; exact hpar_lt a b hpab
            have hhb_desc : IsDesc (W.get (h₁Idx k)) (W.get b) :=
              (hpar_spec a b hpab).2.2 _ hab_desc hne_W
            have hhb_anc : SteinerAnc par (h₁Idx k) b := (hanc_iff _ _).mpr hhb_desc
            obtain ⟨p_b, hpb_lt, hup_ab, hup_bh⟩ :=
              hup_a.split hAWF hhb_desc (hpar_spec a b hpab).1
            obtain ⟨st', hst'_lt, hst'_dl, hst'_h, hst'_edge⟩ :=
              ih b.1 hblt b rfl hhb_anc p_b hpb_lt hup_bh
            refine ⟨fun i => if i = a then p_a else st' i,
              fun i => by dsimp only; split_ifs; exacts [hpa, hst'_lt i],
              by simp [DownLoop.refl _ hpa], by simp [Ne.symm heq, hst'_h],
              fun i j hp hia haj => ?_⟩
            by_cases hia_eq : i = a
            · subst hia_eq
              have hjb : j = b := by rw [hpab] at hp; injection hp with h; exact h.symm
              subst hjb
              have hba_ne : j ≠ i := fun h => by
                have := congrArg Fin.val h; omega
              simp only [↓reduceIte, hba_ne]
              exact hup_ab.downLoop_right hst'_dl
            · have hib : SteinerAnc par i b := by
                cases hia with
                | refl => exact absurd rfl hia_eq
                | @step j' _ hp' hanc' =>
                  have hbeq : j' = b := by rw [hpab] at hp'; injection hp' with h; exact h.symm
                  rw [← hbeq]; exact hanc'
              have hj_ne_a : j ≠ a := fun h => by
                subst h
                have h1 := hpar_lt i j hp
                have h2 := SteinerAnc.le_of_par_lt hpar_lt hib
                omega
              simp only [hia_eq, hj_ne_a, ↓reduceIte]
              exact hst'_edge i j hp hib haj
      exact hpath (nodeOf t₁) ((hanc_iff _ _).mpr hup_all.isDesc) 0 h0_lt hup_all
    have hdWalk_split : ∀ (k : Fin cq.atoms.length) (r : ℕ) (t₁ t₂ : Term),
        (hget : cq.atoms.get k = .role r t₁ t₂) → (hr : r ∈ T.base.roles) →
        let A := buildRoleNFAs T rank dir B r
        let p₂ := Classical.choose (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hdecomp k r t₁ t₂ hget hr))))
        ∃ st : Fin W.length → ℕ,
          (∀ i, st i < A.numStates) ∧
          DownLoop T' s O' A (mState (W.get (nodeOf t₂))) (st (nodeOf t₂)) 1 ∧
          st (h₂Idx k) = p₂ ∧
          (∀ i j, par i = some j →
            SteinerAnc par i (nodeOf t₂) → SteinerAnc par (h₂Idx k) j →
            DnWalk T' s O' A (W.get j) (W.get i) (st j) (st i)) := by
      intro k r t₁ t₂ hget hr
      let A := buildRoleNFAs T rank dir B r
      have hAWF : A.WellFormed := (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
      have h1_lt : 1 < A.numStates := by have := hAWF.1; omega
      have hex := hdecomp k r t₁ t₂ hget hr
      have hp1_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      let p₂ := Classical.choose hp1_sp
      have hp2_sp := Classical.choose_spec hp1_sp
      have hp2_lt : p₂ < A.numStates := hp2_sp.2.1
      have hdn_all : DnWalk T' s O' A (h₂Elem k) (t₂.evalOW UStar σ) p₂ 1 := by
        rw [hh2Elem_eq k r t₁ t₂ hget hr]; exact hp2_sp.2.2.2.1
      have ht2W : W.get (nodeOf t₂) = t₂.evalOW UStar σ :=
        hnodeOf_eq t₂ (hterm_in_W k t₂ (by rw [hget]; simp [CQAtom.terms]))
      have hh2W : W.get (h₂Idx k) = h₂Elem k := by
        have hm := hh2_in_W k r t₁ t₂ hget hr
        simp only [h₂Idx, hm, ↓reduceDIte]; exact Classical.choose_spec (hidxOf _ hm)
      rw [← ht2W, ← hh2W] at hdn_all
      have hpathD : ∀ (a : Fin W.length), SteinerAnc par (h₂Idx k) a →
          ∀ (p_a : ℕ), p_a < A.numStates →
          DnWalk T' s O' A (W.get (h₂Idx k)) (W.get a) p₂ p_a →
          ∃ st : Fin W.length → ℕ,
            (∀ i, st i < A.numStates) ∧
            DownLoop T' s O' A (mState (W.get a)) (st a) p_a ∧
            st (h₂Idx k) = p₂ ∧
            (∀ i j, par i = some j → SteinerAnc par i a → SteinerAnc par (h₂Idx k) j →
              DnWalk T' s O' A (W.get j) (W.get i) (st j) (st i)) := by
        intro a
        induction ha_val : a.1 using Nat.strong_induction_on generalizing a with
        | _ n ih =>
          intro ha p_a hpa hdn_a
          by_cases heq : a = h₂Idx k
          · subst heq
            have hdl_a : DownLoop T' s O' A (mState (W.get (h₂Idx k))) p₂ p_a := by
              cases hdn_a with
              | refl hdl => exact hdl
              | step hpar' _ _ hrest =>
                have h1 := hrest.isDesc.length_le
                have h2 := congrArg (fun p => p.2.length) hpar'
                simp at h1 h2; omega
            refine ⟨fun _ => p₂, fun _ => hp2_lt, hdl_a, rfl, fun i j hp hia haj => ?_⟩
            have h1 := hpar_lt i j hp
            have h2 := SteinerAnc.le_of_par_lt hpar_lt hia
            have h3 := SteinerAnc.le_of_par_lt hpar_lt haj
            omega
          · have hab_desc : IsDesc (W.get (h₂Idx k)) (W.get a) := (hanc_iff _ _).mp ha
            have hne_W : W.get (h₂Idx k) ≠ W.get a :=
              fun h => heq (hW_nodup.get_inj_iff.mp h).symm
            have hal0 : (W.get a).1.2 ≠ [] := fun ha0 => by
              exact hne_W (hab_desc.eq_of_length_le (by rw [ha0]; exact Nat.zero_le _)).symm
            have hpa_some : ∃ b, par a = some b := by
              refine ⟨Classical.choose ((hpar_ex a).resolve_left hal0), ?_⟩
              simp only [par, hal0, ↓reduceDIte]
            obtain ⟨b, hpab⟩ := hpa_some
            have hblt : b.1 < n := by rw [← ha_val]; exact hpar_lt a b hpab
            have hhb_desc : IsDesc (W.get (h₂Idx k)) (W.get b) :=
              (hpar_spec a b hpab).2.2 _ hab_desc hne_W
            have hhb_anc : SteinerAnc par (h₂Idx k) b := (hanc_iff _ _).mpr hhb_desc
            obtain ⟨p_b, hpb_lt, hdn_hb, hdn_ba⟩ :=
              hdn_a.split hAWF hhb_desc (hpar_spec a b hpab).1
            obtain ⟨st', hst'_lt, hst'_dl, hst'_h, hst'_edge⟩ :=
              ih b.1 hblt b rfl hhb_anc p_b hpb_lt hdn_hb
            refine ⟨fun i => if i = a then p_a else st' i,
              fun i => by dsimp only; split_ifs; exacts [hpa, hst'_lt i],
              by simp [DownLoop.refl _ hpa], by simp [Ne.symm heq, hst'_h],
              fun i j hp hia haj => ?_⟩
            by_cases hia_eq : i = a
            · subst hia_eq
              have hjb : j = b := by rw [hpab] at hp; injection hp with h; exact h.symm
              subst hjb
              have hba_ne : j ≠ i := fun h => by
                have := congrArg Fin.val h; omega
              simp only [↓reduceIte, hba_ne]
              exact hdn_ba.downLoop_left hst'_dl
            · have hib : SteinerAnc par i b := by
                cases hia with
                | refl => exact absurd rfl hia_eq
                | @step j' _ hp' hanc' =>
                  have hbeq : j' = b := by rw [hpab] at hp'; injection hp' with h; exact h.symm
                  rw [← hbeq]; exact hanc'
              have hj_ne_a : j ≠ a := fun h => by
                subst h
                have h1 := hpar_lt i j hp
                have h2 := SteinerAnc.le_of_par_lt hpar_lt hib
                omega
              simp only [hia_eq, hj_ne_a, ↓reduceIte]
              exact hst'_edge i j hp hib haj
      exact hpathD (nodeOf t₂) ((hanc_iff _ _).mpr hdn_all.isDesc) 1 h1_lt hdn_all
    let uSt : Fin cq.atoms.length → Fin W.length → ℕ := fun k =>
      match hget : cq.atoms.get k with
      | .role r t₁ t₂ =>
        if hr : r ∈ T.base.roles then Classical.choose (huWalk_split k r t₁ t₂ hget hr)
        else fun _ => 0
      | _ => fun _ => 0
    let dSt : Fin cq.atoms.length → Fin W.length → ℕ := fun k =>
      match hget : cq.atoms.get k with
      | .role r t₁ t₂ =>
        if hr : r ∈ T.base.roles then Classical.choose (hdWalk_split k r t₁ t₂ hget hr)
        else fun _ => 0
      | _ => fun _ => 0
    have huSt_eq : ∀ k r t₁ t₂ (hget : cq.atoms.get k = .role r t₁ t₂) (hr : r ∈ T.base.roles),
        uSt k = Classical.choose (huWalk_split k r t₁ t₂ hget hr) := by
      intro k r t₁ t₂ hget hr
      dsimp only [uSt]
      split
      · rename_i r' t₁' t₂' h'
        have heq := h'.symm.trans hget
        cases heq
        simp only [hr, ↓reduceDIte]
      · rename_i h'
        exact absurd hget (h' r t₁ t₂)
    have hdSt_eq : ∀ k r t₁ t₂ (hget : cq.atoms.get k = .role r t₁ t₂) (hr : r ∈ T.base.roles),
        dSt k = Classical.choose (hdWalk_split k r t₁ t₂ hget hr) := by
      intro k r t₁ t₂ hget hr
      dsimp only [dSt]
      split
      · rename_i r' t₁' t₂' h'
        have heq := h'.symm.trans hget
        cases heq
        simp only [hr, ↓reduceDIte]
      · rename_i h'
        exact absurd hget (h' r t₁ t₂)
    refine ⟨⟨W.length, hW_pos, by omega, par, hpar_lt, fun i => mState (W.get i),
      fun i => ?_, nodeOf, ?_, h₁Idx, h₂Idx, uSt, dSt, ?_, ?_⟩⟩
    · -- `hroot`
      dsimp only [par]
      split_ifs with h0
      · exact ⟨fun _ => ⟨(W.get i).1.1, (mState_eq_root_iff _ _).mpr
          (Subtype.ext (Prod.ext rfl h0))⟩, fun _ => rfl⟩
      · constructor
        · intro h; cases h
        · rintro ⟨q, hq⟩
          have heq := (mState_eq_root_iff _ q).mp hq
          exact absurd (congrArg (fun u : UElem T' s O' => u.1.2) heq) h0
    · -- `hground`
      intro at_ hat t ht a ha hgv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hat
      have htW : W.get (nodeOf t) = t.evalOW UStar σ := hnodeOf_eq t (hterm_in_W ⟨idx, hidx⟩ t ht)
      rw [htW]
      have hteq : t.evalOW UStar σ = UStar.const a := by
        cases t with
        | const c => simp only [termGroundVal, Option.some.injEq] at hgv; subst hgv; rfl
        | var v =>
          by_cases hv : v ∈ cq.exVars
          · simp [termGroundVal, hv] at hgv
          · simp only [termGroundVal, hv, ↓reduceIte, Option.some.injEq] at hgv
            subst hgv; exact hσfree v hv
      rw [hteq]
      exact (mState_eq_root_iff _ _).mpr (forestInterp_const_of_mem (ha₀ := ha₀) ha)
    · -- `hatom`
      intro k
      have hat := hσatoms (cq.atoms.get k) (List.get_mem _ k)
      dsimp only
      cases hget : cq.atoms.get k with
      | top _ => trivial
      | bot _ => rw [hget] at hat; exact hat
      | concept c t =>
        rw [hget] at hat
        have htW : W.get (nodeOf t) = t.evalOW UStar σ :=
          hnodeOf_eq t (hterm_in_W k t (by rw [hget]; simp [CQAtom.terms]))
        change UStar.interp (conceptPred c) [t.evalOW UStar σ] at hat
        rw [← htW, sroiqRBoxClosure_concept_iff] at hat
        change match T'.cIdx c with
          | some jc => SatFact T' s O' (.concept jc (mState (W.get (nodeOf t))).node)
          | none => ∃ a, ∃ (ha : a ∈ O'), ⟨conceptPred c, [a]⟩ ∈ s ∧
              mState (W.get (nodeOf t)) = .root (namedRootOf ha)
        cases hc : T'.cIdx c with
        | some jc =>
          rw [forestInterp_concept_iff hc, ← mState_node] at hat
          exact hat
        | none =>
          rw [forestInterp_concept_none_iff hsO hc] at hat
          exact hat
      | role r t₁ t₂ =>
        rw [hget] at hat
        have ht1W : W.get (nodeOf t₁) = t₁.evalOW UStar σ :=
          hnodeOf_eq t₁ (hterm_in_W k t₁ (by rw [hget]; simp [CQAtom.terms]))
        have ht2W : W.get (nodeOf t₂) = t₂.evalOW UStar σ :=
          hnodeOf_eq t₂ (hterm_in_W k t₂ (by rw [hget]; simp [CQAtom.terms]))
        change UStar.interp (rolePred r) [t₁.evalOW UStar σ, t₂.evalOW UStar σ] at hat
        by_cases hr : r ∈ T.base.roles
        · simp only [hr, ↓reduceIte]
          have hUs := Classical.choose_spec (huWalk_split k r t₁ t₂ hget hr)
          have hDs := Classical.choose_spec (hdWalk_split k r t₁ t₂ hget hr)
          have huEq := huSt_eq k r t₁ t₂ hget hr
          have hdEq := hdSt_eq k r t₁ t₂ hget hr
          have hex := hdecomp k r t₁ t₂ hget hr
          have hp1_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
          have hp2_sp := Classical.choose_spec hp1_sp
          have hh1W : W.get (h₁Idx k) = Classical.choose hex := by
            have hm := hh1_in_W k r t₁ t₂ hget hr
            simp only [h₁Idx, hm, ↓reduceDIte]
            rw [Classical.choose_spec (hidxOf _ hm), hh1Elem_eq k r t₁ t₂ hget hr]
          have hh2W : W.get (h₂Idx k) = Classical.choose (Classical.choose_spec hex) := by
            have hm := hh2_in_W k r t₁ t₂ hget hr
            simp only [h₂Idx, hm, ↓reduceDIte]
            rw [Classical.choose_spec (hidxOf _ hm), hh2Elem_eq k r t₁ t₂ hget hr]
          have hanc1 : SteinerAnc par (h₁Idx k) (nodeOf t₁) :=
            (hanc_iff _ _).mpr (by rw [hh1W, ht1W]; exact hp2_sp.2.2.1.isDesc)
          have hanc2 : SteinerAnc par (h₂Idx k) (nodeOf t₂) :=
            (hanc_iff _ _).mpr (by rw [hh2W, ht2W]; exact hp2_sp.2.2.2.1.isDesc)
          rw [huEq, hdEq]
          refine ⟨hanc1, hanc2, fun i => ⟨hUs.1 i, hDs.1 i⟩, hUs.2.1, hDs.2.1, ?_⟩
          rcases hp2_sp.2.2.2.2 with
            ⟨hhEq, hpEq⟩ | ⟨q₁, q₂, pm₁, pm₂, hpm1, hpm2, hsub, hrr, hr2s⟩
          · left
            have hidxEq : h₁Idx k = h₂Idx k :=
              hW_nodup.get_inj_iff.mp (hh1W.trans (hhEq.trans hh2W.symm))
            refine ⟨hidxEq, ?_⟩
            have hstEq : Classical.choose (huWalk_split k r t₁ t₂ hget hr) (h₁Idx k) =
                Classical.choose (hdWalk_split k r t₁ t₂ hget hr) (h₂Idx k) :=
              hUs.2.2.1.trans (hpEq.trans hDs.2.2.1.symm)
            rw [hstEq]
            exact DownLoop.refl _ (hDs.1 _)
          · right
            refine ⟨q₁, q₂, pm₁, pm₂, hpm1, hpm2, ?_, hrr, ?_⟩
            · rw [hUs.2.2.1, hh1W]; exact hsub
            · rw [hDs.2.2.1, hh2W]; exact hr2s
        · simp only [hr, ↓reduceIte]
          rw [← ht1W, ← ht2W, sroiqRBoxClosure_role_not_mem_iff T rank dir B U hr] at hat
          have hrNone : T'.rIdx r = none := by
            cases h : T'.rIdx r with
            | none => rfl
            | some jr => exact absurd (T'.get_rIdx h ▸ List.get_mem T'.roles jr) hr
          rw [forestInterp_role_none_iff hsO hrNone] at hat
          exact hat
    · -- `hedge`: apply `chainReachPos_complete`!
      intro i j hp
      let uList := edgeUpAtoms T cq par nodeOf h₁Idx j i
      let dList := edgeDnAtoms T cq par nodeOf h₂Idx j i
      let uNFAs := uList.map (atomRoleNFA T rank dir B cq)
      let dNFAs := dList.map (atomRoleNFA T rank dir B cq)
      have hWFu : ∀ A ∈ uNFAs, A.WellFormed := by
        intro A hA
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hA
        dsimp only [atomRoleNFA]
        cases cq.atoms.get k with
        | role r _ _ => exact (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
        | _ => exact singleRoleNFA_wellFormed 0
      have hWFd : ∀ A ∈ dNFAs, A.WellFormed := by
        intro A hA
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hA
        dsimp only [atomRoleNFA]
        cases cq.atoms.get k with
        | role r _ _ => exact (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).1
        | _ => exact singleRoleNFA_wellFormed 0
      have hUpE : ∀ idx (hidx : idx < uNFAs.length),
          UpWalk T' s O' (uNFAs.get ⟨idx, hidx⟩) (W.get i) (W.get j)
            ((uList.map fun k => uSt k i).getD idx 0)
            ((uList.map fun k => uSt k j).getD idx 0) := by
        intro idx hidx
        have hidx' : idx < uList.length := by simpa [uNFAs] using hidx
        let k := uList.get ⟨idx, hidx'⟩
        have hk_mem : k ∈ uList := List.get_mem _ _
        simp only [uList, edgeUpAtoms, List.mem_filter, List.mem_finRange, true_and] at hk_mem
        cases hget : cq.atoms.get k with
        | role r t₁ t₂ =>
          rw [hget] at hk_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
          have hr : r ∈ T.base.roles := hk_mem.1.1
          have ha1 := (steinerAnc_iff_steinerAncB hpar_lt i (nodeOf t₁)).mpr hk_mem.1.2
          have ha2 := (steinerAnc_iff_steinerAncB hpar_lt (h₁Idx k) j).mpr hk_mem.2
          have hAeq : uNFAs.get ⟨idx, hidx⟩ = buildRoleNFAs T rank dir B r := by
            simp only [uNFAs, List.get_eq_getElem, List.getElem_map]
            change atomRoleNFA T rank dir B cq k = buildRoleNFAs T rank dir B r
            dsimp only [atomRoleNFA]; rw [hget]
          have hget1 : (uList.map fun k' => uSt k' i).getD idx 0 = uSt k i := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx']
            rfl
          have hget2 : (uList.map fun k' => uSt k' j).getD idx 0 = uSt k j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx']
            rfl
          rw [hAeq, hget1, hget2, huSt_eq k r t₁ t₂ hget hr]
          exact (Classical.choose_spec (huWalk_split k r t₁ t₂ hget hr)).2.2.2 i j hp ha1 ha2
        | _ => rw [hget] at hk_mem; simp at hk_mem
      have hDnE : ∀ idx (hidx : idx < dNFAs.length),
          DnWalk T' s O' (dNFAs.get ⟨idx, hidx⟩) (W.get j) (W.get i)
            ((dList.map fun k => dSt k j).getD idx 0)
            ((dList.map fun k => dSt k i).getD idx 0) := by
        intro idx hidx
        have hidx' : idx < dList.length := by simpa [dNFAs] using hidx
        let k := dList.get ⟨idx, hidx'⟩
        have hk_mem : k ∈ dList := List.get_mem _ _
        simp only [dList, edgeDnAtoms, List.mem_filter, List.mem_finRange, true_and] at hk_mem
        cases hget : cq.atoms.get k with
        | role r t₁ t₂ =>
          rw [hget] at hk_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_mem
          have hr : r ∈ T.base.roles := hk_mem.1.1
          have ha1 := (steinerAnc_iff_steinerAncB hpar_lt i (nodeOf t₂)).mpr hk_mem.1.2
          have ha2 := (steinerAnc_iff_steinerAncB hpar_lt (h₂Idx k) j).mpr hk_mem.2
          have hAeq : dNFAs.get ⟨idx, hidx⟩ = buildRoleNFAs T rank dir B r := by
            simp only [dNFAs, List.get_eq_getElem, List.getElem_map]
            change atomRoleNFA T rank dir B cq k = buildRoleNFAs T rank dir B r
            dsimp only [atomRoleNFA]; rw [hget]
          have hget1 : (dList.map fun k' => dSt k' j).getD idx 0 = dSt k j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx']
            rfl
          have hget2 : (dList.map fun k' => dSt k' i).getD idx 0 = dSt k i := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx']
            rfl
          rw [hAeq, hget1, hget2, hdSt_eq k r t₁ t₂ hget hr]
          exact (Classical.choose_spec (hdWalk_split k r t₁ t₂ hget hr)).2.2.2 i j hp ha1 ha2
        | _ => rw [hget] at hk_mem; simp at hk_mem
      obtain ⟨hdesc, hne, _⟩ := hpar_spec i j hp
      obtain ⟨u₀, dEnd, hu0len, hdEndlen, hcr, huDL, hdDL⟩ :=
        chainReachPos_complete hWFu hWFd hdesc hne
          (by simp [uNFAs]) (by simp [uNFAs]) (by simp [dNFAs]) hUpE hDnE
      refine ⟨u₀, dEnd, by simpa [uNFAs] using hu0len, by simpa [dNFAs] using hdEndlen, hcr,
        fun idx hidx => ?_, fun idx hidx => ?_⟩
      · have hidxM : idx < uNFAs.length := by simpa [uNFAs] using hidx
        have hdl := huDL idx hidxM
        have hAeq : uNFAs.get ⟨idx, hidxM⟩ =
          atomRoleNFA T rank dir B cq (uList.get ⟨idx, hidx⟩) := by
          simp [uNFAs, List.get_eq_getElem]
        have hTeq : (uList.map fun k => uSt k j).getD idx 0 = uSt (uList.get ⟨idx, hidx⟩) j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
          rfl
        rw [hAeq, hTeq] at hdl; exact hdl
      · have hidxM : idx < dNFAs.length := by simpa [dNFAs] using hidx
        have hdl := hdDL idx hidxM
        have hAeq : dNFAs.get ⟨idx, hidxM⟩ =
          atomRoleNFA T rank dir B cq (dList.get ⟨idx, hidx⟩) := by
          simp [dNFAs, List.get_eq_getElem]
        have hBeq : (dList.map fun k => dSt k i).getD idx 0 = dSt (dList.get ⟨idx, hidx⟩) i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
          rfl
        rw [hAeq, hBeq] at hdl; exact hdl
  · -- REVERSE: `Nonempty SteinerWitness → cq.evalOW UStar θ`
    rintro ⟨W⟩
    obtain ⟨x, hmx, hedge⟩ := steinerWitness_realize W
    let σ : ℕ → UElem T' s O' := fun v =>
      if v ∈ cq.exVars then x (W.nodeOf (.var v)) else UStar.const (θ v)
    -- Every term occurring in `cq.atoms` evaluates to `x (W.nodeOf t)`
    have hterm_eq : ∀ at_ ∈ cq.atoms, ∀ t ∈ at_.terms, t.evalOW UStar σ = x (W.nodeOf t) := by
      intro at_ hat t ht
      cases t with
      | const c =>
        simp only [Term.evalOW_eq2]
        have hcO : c ∈ O' := by
          apply hcqC at_ hat
          cases at_ <;> simp only [CQAtom.terms, List.mem_cons, List.not_mem_nil,
            or_false] at ht <;>
            rcases ht with rfl | rfl <;> simp [CQAtom.consts_eq1, CQAtom.consts_eq2,
              CQAtom.consts_eq3, CQAtom.consts_eq4, Term.consts_eq2]
        have hms := W.hground at_ hat (.const c) ht c hcO rfl
        rw [← hmx (W.nodeOf (.const c))] at hms
        rw [(mState_eq_root_iff _ _).mp hms]
        exact forestInterp_const_of_mem (ha₀ := ha₀) hcO
      | var v =>
        simp only [Term.evalOW_eq1, σ]
        by_cases hv : v ∈ cq.exVars
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          have hv_at : v ∈ at_.vars := by
            cases at_ <;> simp only [CQAtom.terms, List.mem_cons, List.not_mem_nil,
              or_false] at ht <;>
              rcases ht with rfl | rfl <;> simp [CQAtom.vars_eq1, CQAtom.vars_eq2, CQAtom.vars_eq3,
                CQAtom.vars_eq4, Term.vars_eq1]
          have hθO : θ v ∈ O' := hcqV v (hmem_freeVars hat hv_at hv)
          have hms := W.hground at_ hat (.var v) ht (θ v) hθO (by simp [termGroundVal, hv])
          rw [← hmx (W.nodeOf (.var v))] at hms
          rw [(mState_eq_root_iff _ _).mp hms]
          exact forestInterp_const_of_mem (ha₀ := ha₀) hθO
    refine ⟨σ, fun v hv => by simp [σ, hv]; rfl, fun at_ hat => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hat
    let k : Fin cq.atoms.length := ⟨idx, hidx⟩
    have hget_eq : cq.atoms[idx] = cq.atoms.get k := rfl
    rw [hget_eq]
    have hatk := W.hatom k
    dsimp only at hatk
    cases hget : cq.atoms.get k with
    | top t => trivial
    | bot t => rw [hget] at hatk; exact hatk.elim
    | concept c t =>
      rw [hget] at hatk
      have heq_t : t.evalOW UStar σ = x (W.nodeOf t) :=
        hterm_eq _ (List.get_mem _ k) t (by rw [hget]; simp [CQAtom.terms])
      change UStar.interp (conceptPred c) [t.evalOW UStar σ]
      rw [heq_t, sroiqRBoxClosure_concept_iff]
      change match T'.cIdx c with
        | some jc => SatFact T' s O' (.concept jc (W.ms (W.nodeOf t)).node)
        | none => ∃ a, ∃ (ha : a ∈ O'), ⟨conceptPred c, [a]⟩ ∈ s ∧
            W.ms (W.nodeOf t) = .root (namedRootOf ha) at hatk
      cases hc : T'.cIdx c with
      | some jc =>
        rw [hc] at hatk
        rw [forestInterp_concept_iff hc, ← mState_node, hmx]
        exact hatk
      | none =>
        rw [hc] at hatk
        rw [forestInterp_concept_none_iff hsO hc, hmx]
        exact hatk
    | role r t₁ t₂ =>
      rw [hget] at hatk
      have heq_t1 : t₁.evalOW UStar σ = x (W.nodeOf t₁) :=
        hterm_eq _ (List.get_mem _ k) t₁ (by rw [hget]; simp [CQAtom.terms])
      have heq_t2 : t₂.evalOW UStar σ = x (W.nodeOf t₂) :=
        hterm_eq _ (List.get_mem _ k) t₂ (by rw [hget]; simp [CQAtom.terms])
      change UStar.interp (rolePred r) [t₁.evalOW UStar σ, t₂.evalOW UStar σ]
      rw [heq_t1, heq_t2]
      by_cases hr : r ∈ T.base.roles
      · simp only [hr, ↓reduceIte] at hatk
        obtain ⟨hanc1, hanc2, hst_lt, hdl1, hdl2, hbridge⟩ := hatk
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hr]
        have hwfA := buildRoleNFAsUpTo_wellFormed hwf rank dir B r
        have hAroles : ∀ e ∈ (buildRoleNFAs T rank dir B r).edges,
            ∀ s', e.2.1 = some s' → s' ∈ T'.roles := hwfA.2 hr
        refine (roleWalk_decomp_iff (T' := T') (a₀ := a₀) (ha₀ := ha₀) hwfA.1 hAroles _ _).mpr ?_
        -- Compose `UpWalk` along Steiner path `W.nodeOf t₁ ⇝ W.h₁ k`
        have hUpChain : ∀ a, SteinerAnc W.par (W.h₁ k) a → SteinerAnc W.par a (W.nodeOf t₁) →
            UpWalk T' s O' (buildRoleNFAs T rank dir B r)
              (x a) (x (W.h₁ k)) (W.uSt k a) (W.uSt k (W.h₁ k)) := by
          intro a ha1 ha2
          induction ha1 with
          | refl =>
            exact UpWalk.refl (DownLoop.refl _ (hst_lt _).1)
          | @step j i hp hanc ih =>
            have hmemU : k ∈ edgeUpAtoms T cq W.par W.nodeOf W.h₁ j i := by
              simp only [edgeUpAtoms, List.mem_filter, List.mem_finRange, true_and, hget,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hr, (steinerAnc_iff_steinerAncB W.hpar_lt i (W.nodeOf t₁)).mp ha2⟩,
                (steinerAnc_iff_steinerAncB W.hpar_lt (W.h₁ k) j).mp hanc⟩
            have hstep := (hedge i j hp).1 k hmemU
            have hnf : atomRoleNFA T rank dir B cq k = buildRoleNFAs T rank dir B r := by
              dsimp only [atomRoleNFA]; rw [hget]
            rw [hnf] at hstep
            exact hstep.trans (ih (SteinerAnc.trans (SteinerAnc.step hp (SteinerAnc.refl j)) ha2))
        -- Compose `DnWalk` along Steiner path `W.h₂ k ⇝ W.nodeOf t₂`
        have hDnChain : ∀ a, SteinerAnc W.par (W.h₂ k) a → SteinerAnc W.par a (W.nodeOf t₂) →
            DnWalk T' s O' (buildRoleNFAs T rank dir B r)
              (x (W.h₂ k)) (x a) (W.dSt k (W.h₂ k)) (W.dSt k a) := by
          intro a ha1 ha2
          induction ha1 with
          | refl =>
            exact DnWalk.refl (DownLoop.refl _ (hst_lt _).2)
          | @step j i hp hanc ih =>
            have hmemD : k ∈ edgeDnAtoms T cq W.par W.nodeOf W.h₂ j i := by
              simp only [edgeDnAtoms, List.mem_filter, List.mem_finRange, true_and, hget,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hr, (steinerAnc_iff_steinerAncB W.hpar_lt i (W.nodeOf t₂)).mp ha2⟩,
                (steinerAnc_iff_steinerAncB W.hpar_lt (W.h₂ k) j).mp hanc⟩
            have hstep := (hedge i j hp).2 k hmemD
            have hnf : atomRoleNFA T rank dir B cq k = buildRoleNFAs T rank dir B r := by
              dsimp only [atomRoleNFA]; rw [hget]
            rw [hnf] at hstep
            exact (ih (SteinerAnc.trans (SteinerAnc.step hp (SteinerAnc.refl j)) ha2)).trans hstep
        have hUpFull : UpWalk T' s O' (buildRoleNFAs T rank dir B r)
            (x (W.nodeOf t₁)) (x (W.h₁ k)) 0 (W.uSt k (W.h₁ k)) :=
          (hUpChain _ hanc1 (SteinerAnc.refl _)).downLoop_left (by rw [hmx]; exact hdl1)
        have hDnFull : DnWalk T' s O' (buildRoleNFAs T rank dir B r)
            (x (W.h₂ k)) (x (W.nodeOf t₂)) (W.dSt k (W.h₂ k)) 1 :=
          (hDnChain _ hanc2 (SteinerAnc.refl _)).downLoop_right (by rw [hmx]; exact hdl2)
        rcases hbridge with ⟨hhEq, hdlBridge⟩ | ⟨q₁, q₂, pm₁, pm₂, hpm1, hpm2, hsub, hrr, hr2s⟩
        · left
          refine ⟨x (W.h₁ k), W.dSt k (W.h₂ k), (hst_lt _).2,
            hUpFull.downLoop_right (by rw [hmx]; exact hdlBridge), ?_⟩
          rw [hhEq]; exact hDnFull
        · right
          exact ⟨x (W.h₁ k), x (W.h₂ k), q₁, q₂,
            W.uSt k (W.h₁ k), (hst_lt _).1, pm₁, hpm1, pm₂, hpm2, W.dSt k (W.h₂ k), (hst_lt _).2,
            hUpFull, by rw [hmx]; exact hsub, hrr, by rw [hmx]; exact hr2s, hDnFull⟩
      · simp only [hr, ↓reduceIte] at hatk
        rw [sroiqRBoxClosure_role_not_mem_iff T rank dir B U hr]
        have hrNone : T'.rIdx r = none := by
          cases h : T'.rIdx r with
          | none => rfl
          | some jr => exact absurd (T'.get_rIdx h ▸ List.get_mem T'.roles jr) hr
        rw [forestInterp_role_none_iff hsO hrNone, hmx, hmx]
        exact hatk

theorem CQAtom.terms_eq1 (t : Term) :
    (CQAtom.top t).terms = [t] := rfl

theorem CQAtom.terms_eq2 (t : Term) :
    (CQAtom.bot t).terms = [t] := rfl

theorem CQAtom.terms_eq3 (c : ℕ) (t : Term) :
    (CQAtom.concept c t).terms = [t] := rfl

theorem CQAtom.terms_eq4 (r : ℕ) (t₁ t₂ : Term) :
    (CQAtom.role r t₁ t₂).terms = [t₁, t₂] := rfl

theorem atomRoleNFA_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) (cq : CQ)
    (k : Fin cq.atoms.length) :
    atomRoleNFA T rank dir B cq k = (
  match cq.atoms.get k with
  | .role r _ _ => buildRoleNFAs T rank dir B r
  | _ => singleRoleNFA 0
  ) := rfl

theorem edgeDnAtoms_def (T : HornSROIQTBox) (cq : CQ) {N : ℕ} (par : Fin N → Option (Fin N))
    (nodeOf : Term → Fin N) (h₂ : Fin cq.atoms.length → Fin N) (j i : Fin N) :
    edgeDnAtoms T cq par nodeOf h₂ j i = (
  (List.finRange cq.atoms.length).filter fun k =>
    match cq.atoms.get k with
    | .role r _ t₂ =>
      decide (r ∈ T.base.roles) &&
      steinerAncB par N i (nodeOf t₂) &&
      steinerAncB par N (h₂ k) j
    | _ => false
  ) := rfl

theorem edgeUpAtoms_def (T : HornSROIQTBox) (cq : CQ) {N : ℕ} (par : Fin N → Option (Fin N))
    (nodeOf : Term → Fin N) (h₁ : Fin cq.atoms.length → Fin N) (j i : Fin N) :
    edgeUpAtoms T cq par nodeOf h₁ j i = (
  (List.finRange cq.atoms.length).filter fun k =>
    match cq.atoms.get k with
    | .role r t₁ _ =>
      decide (r ∈ T.base.roles) &&
      steinerAncB par N i (nodeOf t₁) &&
      steinerAncB par N (h₁ k) j
    | _ => false
  ) := rfl

theorem steinerAncB_eq1 {N : ℕ} (par : Fin N → Option (Fin N)) (x x_1 : Fin N) :
    steinerAncB par 0 x x_1 = (x == x_1) := rfl

theorem steinerAncB_eq2 {N : ℕ} (par : Fin N → Option (Fin N)) (x x_1 : Fin N) (fuel : ℕ) :
    steinerAncB par fuel.succ x x_1 =
        if (x == x_1) = true then true
        else
          match par x_1 with
          | none => false
          | some j => steinerAncB par fuel x j :=
  rfl

theorem termGroundVal_eq1 (cq : CQ) (θ : ℕ → ℕ) (c : ℕ) :
    termGroundVal cq θ (Term.const c) = some c := rfl

theorem termGroundVal_eq2 (cq : CQ) (θ : ℕ → ℕ) (v : ℕ) :
    termGroundVal cq θ (Term.var v) = if v ∈ cq.exVars then none else some (θ v) := rfl

end Papers.arxiv_2203_09361
