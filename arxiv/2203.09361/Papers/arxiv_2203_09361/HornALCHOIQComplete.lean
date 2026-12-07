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

public import Papers.arxiv_2203_09361.HornALCHOIQSound
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Completeness of Horn-ALCHOIQ Query Filtration via Forest Unravelling

This module constructs the canonical forest-shaped model `U` from `SatFact T s O'` (whenever
`¬ SatFact T s O' .bot`), proves that `U` is a model of `s ∪ T.toTBox`, defines the 3-colored
projection `π : UElem → COElem`, and proves completeness of filtration:
`EntailsUCQ s T.toTBox θ uq → UCQMatchCO T s O' θ uq` (`ucqMatchCO_complete`), yielding the exact
semantic characterization `entailsUCQ_iff_ucqMatchCO`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Auxiliary Structural Properties of `SatFact` -/

/-- All nominal constants appearing in a Horn-$\mathcal{ALCHOIQ}$ TBox. -/
@[expose]
def HornALCHOIQTBox.nominals (T : HornALCHOIQTBox) : Finset ℕ :=
  T.axioms.foldr (fun ax acc =>
    match ax with
    | .nomR _ a | .nomL a _ => insert a acc
    | _ => acc) ∅

theorem HornALCHOIQTBox.mem_nominals_of_nomR {T : HornALCHOIQTBox} {c a : ℕ}
    (h : .nomR c a ∈ T.axioms) : a ∈ T.nominals := by
  unfold HornALCHOIQTBox.nominals
  generalize T.axioms = axs at h
  induction axs with
  | nil => cases h
  | cons ax tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Finset.mem_insert_self _ _
    · cases ax <;> simp only [Finset.mem_insert] <;> first | exact ih htl | exact Or.inr (ih htl)

theorem HornALCHOIQTBox.mem_nominals_of_nomL {T : HornALCHOIQTBox} {a c : ℕ}
    (h : .nomL a c ∈ T.axioms) : a ∈ T.nominals := by
  unfold HornALCHOIQTBox.nominals
  generalize T.axioms = axs at h
  induction axs with
  | nil => cases h
  | cons ax tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Finset.mem_insert_self _ _
    · cases ax <;> simp only [Finset.mem_insert] <;> first | exact ih htl | exact Or.inr (ih htl)

private theorem mem_state_adom_of_mem {s : State} {a : GroundAtom} {c : ℕ}
    (ha : a ∈ s) (hc : c ∈ a.args) : c ∈ s.adom := by
  dsimp only [State.adom_def]
  induction s with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Or.inl hc
    · exact Or.inr (ih htl)

/-- Every `SatFact` node is active, every `.roles R u v` has nonempty `R`, and every `.roles R u v`
has `R` closed under `roleSub` and inverse `roleSub`. -/
private theorem satFact_invariants {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O')
    {q : SatQuery T.concepts.length T.roles.length} (h : SatFact T s O' q) :
    match q with
    | .active u => SatFact T s O' (.active u)
    | .named u => SatFact T s O' (.active u)
    | .eq u v => SatFact T s O' (.active u) ∧ SatFact T s O' (.active v)
    | .concept _ u => SatFact T s O' (.active u)
    | .role _ u v => SatFact T s O' (.active u) ∧ SatFact T s O' (.active v)
    | .roles R u v =>
        SatFact T s O' (.active u) ∧ SatFact T s O' (.active v) ∧ R.Nonempty ∧
        (∀ r s' jr js, .roleSub r s' ∈ T.axioms → T.rIdx r = some jr → T.rIdx s' = some js →
          (jr ∈ R → js ∈ R) ∧ (T.invFin jr ∈ R → T.invFin js ∈ R))
    | .bot => True := by
  induction h with
  | active_ind ha => exact SatFact.active_ind ha
  | named_ind ha => exact SatFact.active_ind ha
  | abox_concept hm _ =>
    exact SatFact.active_ind (hsO (mem_state_adom_of_mem hm List.mem_cons_self))
  | abox_role hm _ =>
    exact ⟨SatFact.active_ind (hsO (mem_state_adom_of_mem hm List.mem_cons_self)),
      SatFact.active_ind (hsO (mem_state_adom_of_mem hm
        (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | role_of_roles _ _ ih => exact ⟨ih.1, ih.2.1⟩
  | roles_of_role _ ih =>
    exact ⟨ih.1, ih.2, ⟨_, T.mem_supClosure_self _⟩,
      fun _ _ _ _ hax hr hs' => T.supClosure_closed _ hax hr hs'⟩
  | roles_inv_named _ _ ihR _ =>
    obtain ⟨hu, hv, ⟨j, hj⟩, hcl⟩ := ihR
    refine ⟨hv, hu, ⟨T.invFin j, (T.mem_invFinset hwf).mpr (by rwa [T.invFin_invFin hwf])⟩,
      fun r s' jr js hax hr hs' => ?_⟩
    have ⟨h1, h2⟩ := hcl r s' jr js hax hr hs'
    refine ⟨fun hjr => (T.mem_invFinset hwf).mpr (h2 ((T.mem_invFinset hwf).mp hjr)),
      fun hinv => (T.mem_invFinset hwf).mpr ?_⟩
    rw [T.invFin_invFin hwf]
    have hjr := (T.mem_invFinset hwf).mp hinv
    rw [T.invFin_invFin hwf] at hjr
    exact h1 hjr
  | roles_active_r hR _ => exact SatFact.roles_active_r hR
  | anon_mem_concept _ _ ih => exact ih.2
  | eq_symm _ ih => exact ⟨ih.2, ih.1⟩
  | eq_trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | concept_eq _ _ _ iheq => exact iheq.2
  | named_eq _ _ _ iheq => exact iheq.2
  | roles_eq_l _ _ ihR iheq => exact ⟨iheq.2, ihR.2.1, ihR.2.2⟩
  | roles_eq_r _ _ ihR iheq => exact ⟨ihR.1, iheq.2, ihR.2.2⟩
  | ax_conj_pos _ _ hact _ _ _ => exact hact
  | ax_conj_bot _ _ _ _ _ => trivial
  | ax_exR hax hc hr hd hu ih =>
    exact ⟨ih, SatFact.roles_active_r (SatFact.roles_of_role (SatFact.ax_exR hax hc hr hd hu))⟩
  | ax_exL_fwd _ _ _ _ _ _ ihrel _ => exact ihrel.1
  | ax_exL_anon hax hr hc hd hu hrel hmem _ ihrel =>
    exact ⟨ihrel.1,
      SatFact.roles_active_r (SatFact.ax_exL_anon hax hr hc hd hu hrel hmem), ihrel.2.2⟩
  | ax_func_eq _ _ _ _ _ _ _ _ _ _ ihdy _ _ _ _ ihnz => exact ⟨ihdy, ihnz⟩
  | ax_func_merge hax hc hr hd hcx hrR hR hdY hrS hS hdZ _ ihR _ ihS _ =>
    refine ⟨ihR.1,
      SatFact.roles_active_r (SatFact.ax_func_merge hax hc hr hd hcx hrR hR hdY hrS hS hdZ),
      ihR.2.2.1.mono Finset.subset_union_left, fun r s' jr js hax' hr' hs' => ?_⟩
    have ⟨hR1, hR2⟩ := ihR.2.2.2 r s' jr js hax' hr' hs'
    have ⟨hS1, hS2⟩ := ihS.2.2.2 r s' jr js hax' hr' hs'
    exact ⟨fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ (hR1 h1)
        · exact Finset.mem_union_right _ (hS1 h2), fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_union_left _ (hR2 h1)
        · exact Finset.mem_union_right _ (hS2 h2)⟩
  | ax_func_pull_concept _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihdy _ _ => exact ihdy
  | ax_func_pull_roles _ _ _ _ _ _ _ _ _ _ _ _ ihR _ ihS _ =>
    refine ⟨ihR.1, ihR.2.1, ihR.2.2.1.mono Finset.subset_union_left,
      fun r s' jr js hax' hr' hs' => ?_⟩
    have ⟨hR1, hR2⟩ := ihR.2.2.2 r s' jr js hax' hr' hs'
    have ⟨hS1, hS2⟩ := ihS.2.2.2 r s' jr js hax' hr' hs'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_union_left _ (hR1 h1)
      · exact Finset.mem_union_right _
          ((T.mem_invFinset hwf).mpr (hS2 ((T.mem_invFinset hwf).mp h2)))
    · rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_union_left _ (hR2 h1)
      · refine Finset.mem_union_right _ ((T.mem_invFinset hwf).mpr ?_)
        rw [T.invFin_invFin hwf]
        have h2' := (T.mem_invFinset hwf).mp h2
        rw [T.invFin_invFin hwf] at h2'
        exact hS1 h2'
  | ax_func_named _ _ _ _ _ _ _ _ ihdy _ _ _ => exact ihdy
  | ax_func_named_role _ _ _ _ _ _ _ _ _ _ _ _ _ ihR _ _ _ ihny => exact ⟨ihR.1, ihny⟩
  | ax_func_named_concept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihny => exact ihny
  | ax_func_parent_eq _ _ _ _ _ _ _ _ _ _ _ ihR _ _ _ _ ihnz => exact ⟨ihR.1, ihnz⟩
  | ax_nomR hax _ _ ihu =>
    exact ⟨SatFact.active_ind (hTO (T.mem_nominals_of_nomR hax)), ihu⟩
  | ax_nomL hax _ =>
    exact SatFact.active_ind (hTO (T.mem_nominals_of_nomL hax))

private theorem satFact_role_eq_l {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j : Fin T.roles.length} {u v w : SatNode T.concepts.length}
    (hr : SatFact T s O' (.role j u v)) (heq : SatFact T s O' (.eq u w)) :
    SatFact T s O' (.role j w v) :=
  SatFact.role_of_roles (SatFact.roles_eq_l (SatFact.roles_of_role hr) heq)
    (T.mem_supClosure_self j)

private theorem satFact_role_eq_r {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j : Fin T.roles.length} {u v w : SatNode T.concepts.length}
    (hr : SatFact T s O' (.role j u v)) (heq : SatFact T s O' (.eq v w)) :
    SatFact T s O' (.role j u w) :=
  SatFact.role_of_roles (SatFact.roles_eq_r (SatFact.roles_of_role hr) heq)
    (T.mem_supClosure_self j)

private theorem satFact_role_inv_named {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} {j : Fin T.roles.length} {u v : SatNode T.concepts.length}
    (hr : SatFact T s O' (.role j u v)) (hnv : SatFact T s O' (.named v)) :
    SatFact T s O' (.role (T.invFin j) v u) :=
  SatFact.role_of_roles (SatFact.roles_inv_named (SatFact.roles_of_role hr) hnv)
    ((T.mem_invFinset hwf).mpr (by rw [T.invFin_invFin hwf]; exact T.mem_supClosure_self j))

private theorem satFact_role_sub {T : HornALCHOIQTBox}
    {s : State} {O' : Finset ℕ} {r s' : ℕ} {jr js : Fin T.roles.length}
    {u v : SatNode T.concepts.length}
    (hax : .roleSub r s' ∈ T.axioms) (hr : T.rIdx r = some jr) (hs' : T.rIdx s' = some js)
    (hrel : SatFact T s O' (.role jr u v)) :
    SatFact T s O' (.role js u v) :=
  SatFact.role_of_roles (SatFact.roles_of_role hrel)
    ((T.supClosure_closed jr hax hr hs').1 (T.mem_supClosure_self jr))

private theorem satFact_role_sub_inv {T : HornALCHOIQTBox}
    {s : State} {O' : Finset ℕ} {r s' : ℕ} {jr js : Fin T.roles.length}
    {u v : SatNode T.concepts.length}
    (hax : .roleSub r s' ∈ T.axioms) (hr : T.rIdx r = some jr) (hs' : T.rIdx s' = some js)
    (hrel : SatFact T s O' (.role (T.invFin jr) u v)) :
    SatFact T s O' (.role (T.invFin js) u v) :=
  SatFact.role_of_roles (SatFact.roles_of_role hrel)
    ((T.supClosure_closed (T.invFin jr) hax hr hs').2 (T.mem_supClosure_self (T.invFin jr)))

/-! ### Forest Unravelling Canonical Model `U` -/

/-- Equivalence relation `u = v ∨ u ≈ v` on `SatNode`s. -/
@[expose] def NodeEq (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u v : SatNode T.concepts.length) : Prop :=
  u = v ∨ SatFact T s O' (.eq u v)

theorem nodeEq_refl (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (u) :
    NodeEq T s O' u u :=
  (Or.inl rfl : u = u ∨ SatFact T s O' (.eq u u))

theorem nodeEq_symm {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {u v}
    (h : NodeEq T s O' u v) : NodeEq T s O' v u := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (SatFact.eq_symm h)

theorem nodeEq_trans {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {u v w}
    (h1 : NodeEq T s O' u v) (h2 : NodeEq T s O' v w) : NodeEq T s O' u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (SatFact.eq_trans h1 h2)

private theorem satFact_concept_of_nodeEq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {i u v} (h : SatFact T s O' (.concept i u)) (heq : NodeEq T s O' u v) :
    SatFact T s O' (.concept i v) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.concept_eq h heq

private theorem satFact_role_of_nodeEq_l {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j u v w} (h : SatFact T s O' (.role j u v)) (heq : NodeEq T s O' u w) :
    SatFact T s O' (.role j w v) := by
  rcases heq with rfl | heq
  · exact h
  · exact satFact_role_eq_l h heq

private theorem satFact_role_of_nodeEq_r {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j u v w} (h : SatFact T s O' (.role j u v)) (heq : NodeEq T s O' v w) :
    SatFact T s O' (.role j u w) := by
  rcases heq with rfl | heq
  · exact h
  · exact satFact_role_eq_r h heq

private theorem satFact_roles_of_nodeEq_l {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {R u v w} (h : SatFact T s O' (.roles R u v)) (heq : NodeEq T s O' u w) :
    SatFact T s O' (.roles R w v) := by
  rcases heq with rfl | heq
  · exact h
  · exact SatFact.roles_eq_l h heq

/-- Setoid identifying `NodeEq`-equivalent named nodes. -/
@[expose] def namedSetoid (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    Setoid { u : SatNode T.concepts.length // SatFact T s O' (.named u) } where
  r a b := NodeEq T s O' a.1 b.1
  iseqv := ⟨fun a => nodeEq_refl T s O' a.1,
    fun h => nodeEq_symm h, fun h1 h2 => nodeEq_trans h1 h2⟩

/-- Named roots of the forest unravelling `U` (quotient of `named` nodes by `NodeEq`). -/
abbrev NamedRoot (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :=
  Quotient (namedSetoid T s O')

/-- Representative `SatNode` of a `NamedRoot`. -/
@[expose] noncomputable def NamedRoot.rep {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (q : NamedRoot T s O') : SatNode T.concepts.length :=
  (@Quotient.out _ (namedSetoid T s O') q).1

theorem NamedRoot.rep_named {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (q : NamedRoot T s O') : SatFact T s O' (.named q.rep) :=
  (@Quotient.out _ (namedSetoid T s O') q).2

theorem NamedRoot.mk_rep_eq {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (u : SatNode T.concepts.length) (hu : SatFact T s O' (.named u)) :
    NodeEq T s O' u (NamedRoot.rep (Quotient.mk (namedSetoid T s O') ⟨u, hu⟩)) := by
  have h : Quotient.mk (namedSetoid T s O') ⟨u, hu⟩ =
      Quotient.mk (namedSetoid T s O') (@Quotient.out _ (namedSetoid T s O')
        (Quotient.mk (namedSetoid T s O') ⟨u, hu⟩)) :=
    (Quotient.out_eq _).symm
  exact Quotient.exact h

/-- Unrestricted maximal anonymous successor predicate on `SatFact`. -/
@[expose] def IsMaxChild (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) : Prop :=
  SatFact T s O' (.roles R u (.anon Y)) ∧
  ¬ SatFact T s O' (.named (.anon Y)) ∧
  ∀ R' Y', SatFact T s O' (.roles R' u (.anon Y')) → R ⊆ R' → Y ⊆ Y' → R' = R ∧ Y' = Y

/-- Blocking condition against named `r`-successors under `C ⊑ ≤1 r. D`. -/
@[expose] def NotBlockedByNamed (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) : Prop :=
  ∀ c r d ic jr id v,
    .func c r d ∈ T.axioms → T.cIdx c = some ic → T.rIdx r = some jr → T.cIdx d = some id →
    SatFact T s O' (.concept ic u) → jr ∈ R → SatFact T s O' (.concept id (.anon Y)) →
    SatFact T s O' (.role jr u v) → SatFact T s O' (.concept id v) →
    ¬ SatFact T s O' (.named v)

/-- Blocking condition against the tree parent under `C ⊑ ≤1 r. D`. -/
@[expose] def NotBlockedByParent (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (p : SatNode T.concepts.length) (R_par : Finset (Fin T.roles.length))
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) : Prop :=
  ∀ c r d ic jr id,
    .func c r d ∈ T.axioms → T.cIdx c = some ic → T.rIdx r = some jr → T.cIdx d = some id →
    SatFact T s O' (.concept ic u) → T.invFin jr ∈ R_par → SatFact T s O' (.concept id p) →
    jr ∈ R → ¬ SatFact T s O' (.concept id (.anon Y))

/-- Raw forest path stored leaf-first: `(root, [(R_k, Y_k), ..., (R_1, Y_1)])`. -/
abbrev RawPath (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :=
  NamedRoot T s O' × List (Finset (Fin T.roles.length) × Finset (Fin T.concepts.length))

/-- Underlying `SatNode` of a raw forest path. -/
@[expose] noncomputable def rawNode {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} :
    RawPath T s O' → SatNode T.concepts.length
  | (q, []) => q.rep
  | (_, (_, Y) :: _) => .anon Y

/-- Validity predicate for a forest unravelling path. -/
@[expose] def ValidPath (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    RawPath T s O' → Prop
  | (_, []) => True
  | (q, [(R, Y)]) =>
      IsMaxChild T s O' q.rep R Y ∧ NotBlockedByNamed T s O' q.rep R Y
  | (q, (R, Y) :: (R_par, X_par) :: rest) =>
      ValidPath T s O' (q, (R_par, X_par) :: rest) ∧
      IsMaxChild T s O' (.anon X_par) R Y ∧
      NotBlockedByNamed T s O' (.anon X_par) R Y ∧
      NotBlockedByParent T s O' (rawNode (q, rest)) R_par (.anon X_par) R Y

/-- Domain of the forest unravelling `U`. -/
abbrev UElem (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :=
  { p : RawPath T s O' // ValidPath T s O' p }

/-- Underlying `SatNode` of a forest element `x : UElem`. -/
@[expose] noncomputable def UElem.node {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : UElem T s O') : SatNode T.concepts.length :=
  rawNode x.1

theorem validPath_nil {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (q : NamedRoot T s O') : ValidPath T s O' (q, []) := by
  simp [ValidPath]

theorem validPath_step_iff {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (q : NamedRoot T s O') (l : List (Finset (Fin T.roles.length) × Finset (Fin T.concepts.length)))
    (R : Finset (Fin T.roles.length)) (Y : Finset (Fin T.concepts.length)) :
    ValidPath T s O' (q, (R, Y) :: l) ↔
      ValidPath T s O' (q, l) ∧
      IsMaxChild T s O' (rawNode (q, l)) R Y ∧
      NotBlockedByNamed T s O' (rawNode (q, l)) R Y ∧
      match l with
      | [] => True
      | (R_par, X_par) :: rest =>
          NotBlockedByParent T s O' (rawNode (q, rest)) R_par (.anon X_par) R Y := by
  cases l with
  | nil => simp [ValidPath, rawNode]
  | cons hd rest => rcases hd with ⟨R_par, X_par⟩; simp [ValidPath, rawNode]

theorem uElem_anon_not_named {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {q : NamedRoot T s O'} {R Y l} (hv : ValidPath T s O' (q, (R, Y) :: l)) :
    ¬ SatFact T s O' (.named (.anon Y)) :=
  ((validPath_step_iff q l R Y).mp hv).2.1.2.1

theorem uElem_active {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O')
    (x : UElem T s O') : SatFact T s O' (.active x.node) := by
  rcases x with ⟨⟨q, l⟩, hv⟩
  cases l with
  | nil =>
    exact satFact_invariants hwf hsO hTO q.rep_named
  | cons hd rest =>
    rcases hd with ⟨R, Y⟩
    have hR := ((validPath_step_iff q rest R Y).mp hv).2.1.1
    exact SatFact.roles_active_r hR

/-- Role relation in the forest unravelling `U`. -/
@[expose] def URole (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (jr : Fin T.roles.length) (x y : UElem T s O') : Prop :=
  -- Case 1: named-named
  (∃ q₁ q₂, x.1 = (q₁, []) ∧ y.1 = (q₂, []) ∧ SatFact T s O' (.role jr q₁.rep q₂.rep)) ∨
  -- Case 2: parent -> child
  (∃ q l R Y, x.1 = (q, l) ∧ y.1 = (q, (R, Y) :: l) ∧ jr ∈ R) ∨
  -- Case 3: child -> parent
  (∃ q l R Y, x.1 = (q, (R, Y) :: l) ∧ y.1 = (q, l) ∧ T.invFin jr ∈ R) ∨
  -- Case 4: anon -> named
  (∃ q l R Y q₂, x.1 = (q, (R, Y) :: l) ∧ y.1 = (q₂, []) ∧
    SatFact T s O' (.role jr (.anon Y) q₂.rep)) ∨
  -- Case 5: named -> anon
  (∃ q₁ q l R Y, x.1 = (q₁, []) ∧ y.1 = (q, (R, Y) :: l) ∧
    SatFact T s O' (.role (T.invFin jr) (.anon Y) q₁.rep))

/-- Constant interpretation in the forest unravelling `U`. -/
@[expose] def forestConst (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (a₀ : ℕ) (ha₀ : a₀ ∈ O') (a : ℕ) : UElem T s O' :=
  if h : a ∈ O' then
    ⟨(Quotient.mk (namedSetoid T s O') ⟨.ind a, SatFact.named_ind h⟩, []), validPath_nil _⟩
  else
    ⟨(Quotient.mk (namedSetoid T s O') ⟨.ind a₀, SatFact.named_ind ha₀⟩, []), validPath_nil _⟩

/-- Forest unravelling first-order interpretation `U`. -/
@[expose] noncomputable def forestInterp (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (a₀ : ℕ) (ha₀ : a₀ ∈ O') : Interpretation (UElem T s O') where
  const := forestConst T s O' a₀ ha₀
  interp p ds :=
    if p.arity = 1 then
      match ds, T.cIdx p.id with
      | [x], some ic => SatFact T s O' (.concept ic x.node)
      | _, _ => ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)
    else if p.arity = 2 then
      match ds, T.rIdx p.id with
      | [x, y], some jr => URole T s O' jr x y
      | _, _ => ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)
    else
      ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)

theorem forestInterp_concept_iff {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {c : ℕ} {ic : Fin T.concepts.length} (hc : T.cIdx c = some ic)
    (x : UElem T s O') :
    (forestInterp T s O' a₀ ha₀).interp (conceptPred c) [x] ↔
      SatFact T s O' (.concept ic x.node) := by
  simp only [forestInterp, conceptPred_def, ↓reduceIte, hc]

theorem forestInterp_role_iff {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {r : ℕ} {jr : Fin T.roles.length} (hr : T.rIdx r = some jr)
    (x y : UElem T s O') :
    (forestInterp T s O' a₀ ha₀).interp (rolePred r) [x, y] ↔ URole T s O' jr x y := by
  simp only [forestInterp, rolePred_def, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hr]

theorem forestInterp_const_of_mem {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {a₀ : ℕ} {ha₀ : a₀ ∈ O'} {a : ℕ} (ha : a ∈ O') :
    (forestInterp T s O' a₀ ha₀).const a =
      ⟨(Quotient.mk (namedSetoid T s O') ⟨.ind a, SatFact.named_ind ha⟩, []), validPath_nil _⟩ := by
  simp only [forestInterp, forestConst, ha, ↓reduceDIte]

theorem forestInterp_satisfiesState {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (hsO : s.adom ⊆ O') (a₀ : ℕ) (ha₀ : a₀ ∈ O') :
    (forestInterp T s O' a₀ ha₀).satisfiesState s := by
  intro a hm
  dsimp only [forestInterp]
  split_ifs with h1 h2
  · cases hargs : a.args with
    | nil => exact ⟨[], hargs ▸ hm, rfl⟩
    | cons c1 tl =>
      cases tl with
      | cons c2 tl2 => exact ⟨c1 :: c2 :: tl2, hargs ▸ hm, rfl⟩
      | nil =>
        cases hc : T.cIdx a.pred.id with
        | none => exact ⟨[c1], hargs ▸ hm, rfl⟩
        | some ic =>
          have hc1 : c1 ∈ O' :=
            hsO (mem_state_adom_of_mem hm (by rw [hargs]; exact List.mem_cons_self))
          simp only [List.map_cons, List.map_nil, forestConst, hc1, ↓reduceDIte]
          have ha_eq : a = ⟨conceptPred a.pred.id, [c1]⟩ := by
            cases a with | mk p args =>
              cases p with | mk pid par =>
                simp only at h1 hargs; subst h1; subst hargs; rfl
          rw [ha_eq] at hm
          have hsat : SatFact T s O' (.concept ic (.ind c1)) := SatFact.abox_concept hm hc
          exact satFact_concept_of_nodeEq hsat
            (NamedRoot.mk_rep_eq (.ind c1) (SatFact.named_ind hc1))
  · cases hargs : a.args with
    | nil => exact ⟨[], hargs ▸ hm, rfl⟩
    | cons c1 tl =>
      cases tl with
      | nil => exact ⟨[c1], hargs ▸ hm, rfl⟩
      | cons c2 tl2 =>
        cases tl2 with
        | cons c3 tl3 => exact ⟨c1 :: c2 :: c3 :: tl3, hargs ▸ hm, rfl⟩
        | nil =>
          cases hr : T.rIdx a.pred.id with
          | none => exact ⟨[c1, c2], hargs ▸ hm, rfl⟩
          | some jr =>
            have hc1 : c1 ∈ O' :=
              hsO (mem_state_adom_of_mem hm (by rw [hargs]; exact List.mem_cons_self))
            have hc2 : c2 ∈ O' :=
              hsO (mem_state_adom_of_mem hm
                (by rw [hargs]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            simp only [List.map_cons, List.map_nil, forestConst, hc1, hc2, ↓reduceDIte]
            have ha_eq : a = ⟨rolePred a.pred.id, [c1, c2]⟩ := by
              cases a with | mk p args =>
                cases p with | mk pid par =>
                  simp only at h2 hargs; subst h2; subst hargs; rfl
            rw [ha_eq] at hm
            have hsat : SatFact T s O' (.role jr (.ind c1) (.ind c2)) :=
              SatFact.abox_role hm hr
            left
            refine ⟨_, _, rfl, rfl, ?_⟩
            exact satFact_role_of_nodeEq_r
              (satFact_role_of_nodeEq_l hsat
                (NamedRoot.mk_rep_eq (.ind c1) (SatFact.named_ind hc1)))
              (NamedRoot.mk_rep_eq (.ind c2) (SatFact.named_ind hc2))
  · exact ⟨a.args, hm, rfl⟩

/-- Any `SatFact (.roles R₀ u (.anon Y₀))` extends to an unrestrictedly maximal `(R*, Y*)`. -/
private theorem exists_maximal_roles {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {u : SatNode T.concepts.length} {R₀ : Finset (Fin T.roles.length)}
    {Y₀ : Finset (Fin T.concepts.length)}
    (h₀ : SatFact T s O' (.roles R₀ u (.anon Y₀))) :
    ∃ R Y, R₀ ⊆ R ∧ Y₀ ⊆ Y ∧ SatFact T s O' (.roles R u (.anon Y)) ∧
      ∀ R' Y', SatFact T s O' (.roles R' u (.anon Y')) → R ⊆ R' → Y ⊆ Y' → R' = R ∧ Y' = Y := by
  classical
  let S : Finset (Finset (Fin T.roles.length) × Finset (Fin T.concepts.length)) :=
    Finset.univ.filter fun p => R₀ ⊆ p.1 ∧ Y₀ ⊆ p.2 ∧ SatFact T s O' (.roles p.1 u (.anon p.2))
  have hne : S.Nonempty := ⟨(R₀, Y₀), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.rfl, Finset.Subset.rfl, h₀⟩⟩
  obtain ⟨⟨R, Y⟩, hmem, hmax⟩ := Finset.exists_max_image S (fun p => p.1.card + p.2.card) hne
  have hspec := (Finset.mem_filter.mp hmem).2
  refine ⟨R, Y, hspec.1, hspec.2.1, hspec.2.2, fun R' Y' hRY' hRR' hYY' => ?_⟩
  have hmem' : (R', Y') ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hspec.1.trans hRR', hspec.2.1.trans hYY', hRY'⟩
  have hle := hmax (R', Y') hmem'
  dsimp only at hle
  have hc1 := Finset.card_le_card hRR'
  have hc2 := Finset.card_le_card hYY'
  exact ⟨(Finset.eq_of_subset_of_card_le hRR' (by omega)).symm,
    (Finset.eq_of_subset_of_card_le hYY' (by omega)).symm⟩

/-- Every `UElem` satisfies the full Horn-$\mathcal{ALCHOIQ}$ TBox `T.toTBox` when
`¬ SatFact .bot`. -/
theorem forestInterp_satisfiesTBox {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O')
    (hnbot : ¬ SatFact T s O' .bot) (a₀ : ℕ) (ha₀ : a₀ ∈ O') :
    (forestInterp T s O' a₀ ha₀).satisfiesTBox T.toTBox := by
  have : Nonempty (UElem T s O') := ⟨(forestInterp T s O' a₀ ha₀).const a₀⟩
  rw [satisfies_hornALCHOIQ_iff]
  refine ⟨?_, ?_⟩
  · -- Inverse role axioms
    intro r hr x y hxy
    obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hr
    have hinv_idx : T.rIdx (invRole r) = some (T.invFin jr) := by
      have := T.get_invFin hwf jr
      rw [T.get_rIdx hjr] at this
      rw [← this]
      exact T.rIdx_get hwf (T.invFin jr)
    rw [forestInterp_role_iff hjr] at hxy
    rw [forestInterp_role_iff hinv_idx]
    rcases hxy with ⟨q₁, q₂, hx, hy, hrel⟩ | ⟨q, l, R, Y, hx, hy, hjR⟩ |
      ⟨q, l, R, Y, hx, hy, hjR⟩ | ⟨q, l, R, Y, q₂, hx, hy, hrel⟩ |
      ⟨q₁, q, l, R, Y, hx, hy, hrel⟩
    · exact Or.inl ⟨q₂, q₁, hy, hx, satFact_role_inv_named hwf hrel q₂.rep_named⟩
    · exact Or.inr (Or.inr (Or.inl ⟨q, l, R, Y, hy, hx, by rwa [T.invFin_invFin hwf]⟩))
    · exact Or.inr (Or.inl ⟨q, l, R, Y, hy, hx, hjR⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, q, l, R, Y, hy, hx, by rwa [T.invFin_invFin hwf]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, l, R, Y, q₁, hy, hx, hrel⟩)))
  · -- Axioms (i)-(vii)
    intro ax haxm
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | some d =>
        intro x hlhs
        obtain ⟨id, hid⟩ := T.cIdx_some_of_mem (hwf.2.2.2 _ haxm).2
        rw [forestInterp_concept_iff hid]
        refine SatFact.ax_conj_pos haxm hid (uElem_active hwf hsO hTO x) fun c hc ic hic => ?_
        exact (forestInterp_concept_iff hic x).mp (hlhs c hc)
      | none =>
        intro x hlhs
        apply hnbot
        refine SatFact.ax_conj_bot haxm (uElem_active hwf hsO hTO x) fun c hc ic hic => ?_
        exact (forestInterp_concept_iff hic x).mp (hlhs c hc)
    | exR c r d =>
      intro x hcx
      obtain ⟨hcT, hrT, hdT⟩ := hwf.2.2.2 _ haxm
      obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hcT
      obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hrT
      obtain ⟨id, hid⟩ := T.cIdx_some_of_mem hdT
      rw [forestInterp_concept_iff hic] at hcx
      have hex := SatFact.roles_of_role (SatFact.ax_exR haxm hic hjr hid hcx)
      obtain ⟨R, Y, hsubR, hsubY, hRY, hmax⟩ := exists_maximal_roles hex
      have hjrR : jr ∈ R := hsubR (T.mem_supClosure_self jr)
      have hidY : id ∈ Y := hsubY (Finset.mem_singleton_self id)
      have hdY : SatFact T s O' (.concept id (.anon Y)) :=
        SatFact.anon_mem_concept (SatFact.role_of_roles hRY hjrR) hidY
      by_cases hnamY : SatFact T s O' (.named (.anon Y))
      · -- Subcase A: `(.anon Y)` is named
        let q₂ : NamedRoot T s O' := Quotient.mk (namedSetoid T s O') ⟨.anon Y, hnamY⟩
        let y : UElem T s O' := ⟨(q₂, []), validPath_nil q₂⟩
        refine ⟨y, ?_, ?_⟩
        · rw [forestInterp_role_iff hjr]
          have hrel := satFact_role_of_nodeEq_r (SatFact.role_of_roles hRY hjrR)
            (NamedRoot.mk_rep_eq (.anon Y) hnamY)
          rcases x with ⟨⟨qx, lx⟩, hvx⟩
          cases lx with
          | nil => exact Or.inl ⟨qx, q₂, rfl, rfl, hrel⟩
          | cons hd rest =>
            rcases hd with ⟨Rx, Xx⟩
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qx, rest, Rx, Xx, q₂, rfl, rfl, hrel⟩)))
        · rw [forestInterp_concept_iff hid]
          exact satFact_concept_of_nodeEq hdY (NamedRoot.mk_rep_eq (.anon Y) hnamY)
      · -- Subcase B: `¬ named (.anon Y)`
        by_cases hblkN : NotBlockedByNamed T s O' x.node R Y
        · rcases x with ⟨⟨qx, lx⟩, hvx⟩
          cases lx with
          | nil =>
            -- Root has no parent, so `(R, Y)` spawns cleanly!
            have hvalid : ValidPath T s O' (qx, [(R, Y)]) :=
              (validPath_step_iff qx [] R Y).mpr
                ⟨validPath_nil qx, ⟨hRY, hnamY, hmax⟩, hblkN, trivial⟩
            let y : UElem T s O' := ⟨(qx, [(R, Y)]), hvalid⟩
            refine ⟨y, ?_, ?_⟩
            · rw [forestInterp_role_iff hjr]
              exact Or.inr (Or.inl ⟨qx, [], R, Y, rfl, rfl, hjrR⟩)
            · rw [forestInterp_concept_iff hid]; exact hdY
          | cons hd rest =>
            rcases hd with ⟨R_par, X_par⟩
            by_cases hblkP : NotBlockedByParent T s O' (rawNode (qx, rest)) R_par (.anon X_par) R Y
            · have hvalid : ValidPath T s O' (qx, (R, Y) :: (R_par, X_par) :: rest) :=
                (validPath_step_iff qx ((R_par, X_par) :: rest) R Y).mpr
                  ⟨hvx, ⟨hRY, hnamY, hmax⟩, hblkN, hblkP⟩
              let y : UElem T s O' := ⟨(qx, (R, Y) :: (R_par, X_par) :: rest), hvalid⟩
              refine ⟨y, ?_, ?_⟩
              · rw [forestInterp_role_iff hjr]
                exact Or.inr (Or.inl ⟨qx, (R_par, X_par) :: rest, R, Y, rfl, rfl, hjrR⟩)
              · rw [forestInterp_concept_iff hid]; exact hdY
            · -- Blocked by parent `p := (qx, rest)`!
              unfold NotBlockedByParent at hblkP
              push Not at hblkP
              obtain ⟨c', r', d', ic', jr', id', hax', hc', hr', hd', hcx', hinv_par, hdp',
                hjr'R, hd'Y⟩ := hblkP
              have hstep := (validPath_step_iff qx rest R_par X_par).mp hvx
              have hRpar : SatFact T s O' (.roles R_par (rawNode (qx, rest)) (.anon X_par)) :=
                hstep.2.1.1
              have hRY' : SatFact T s O' (.roles R (.anon X_par) (.anon Y)) := hRY
              have hpull_c : SatFact T s O' (.concept id (rawNode (qx, rest))) :=
                SatFact.ax_func_pull_concept hax' hc' hr' hd' hcx' hinv_par hRpar hdp' hjr'R hRY'
                  hd'Y hidY
              have hpull_r :
                  SatFact T s O' (.roles (R_par ∪ T.invFinset R) (rawNode (qx, rest))
                    (.anon X_par)) :=
                SatFact.ax_func_pull_roles hax' hc' hr' hd' hcx' hinv_par hRpar hdp' hjr'R hRY' hd'Y
              have hR_eq := (hstep.2.1.2.2 _ _ hpull_r Finset.subset_union_left
                Finset.Subset.rfl).1
              have hinv_jr : T.invFin jr ∈ R_par := by
                rw [← hR_eq]
                exact Finset.mem_union_right _ ((T.mem_invFinset hwf).mpr
                  (by rwa [T.invFin_invFin hwf]))
              let p : UElem T s O' := ⟨(qx, rest), hstep.1⟩
              refine ⟨p, ?_, ?_⟩
              · rw [forestInterp_role_iff hjr]
                exact Or.inr (Or.inr (Or.inl ⟨qx, rest, R_par, X_par, rfl, rfl, hinv_jr⟩))
              · rw [forestInterp_concept_iff hid]; exact hpull_c
        · -- Blocked by a named successor `v`!
          unfold NotBlockedByNamed at hblkN
          push Not at hblkN
          obtain ⟨c', r', d', ic', jr', id', v, hax', hc', hr', hd', hcx', hjr'R, hd'Y,
            hxv, hdv, hnv⟩ := hblkN
          have hrel_v := SatFact.ax_func_named_role hax' hc' hr' hd' hcx' hjr'R hRY hd'Y hxv hdv
            hnv hjrR
          have hcon_v := SatFact.ax_func_named_concept hax' hc' hr' hd' hcx' hjr'R hRY hd'Y hxv hdv
            hnv hidY
          let qv : NamedRoot T s O' := Quotient.mk (namedSetoid T s O') ⟨v, hnv⟩
          let y : UElem T s O' := ⟨(qv, []), validPath_nil qv⟩
          refine ⟨y, ?_, ?_⟩
          · rw [forestInterp_role_iff hjr]
            have hrel' := satFact_role_of_nodeEq_r hrel_v (NamedRoot.mk_rep_eq v hnv)
            rcases x with ⟨⟨qx, lx⟩, hvx⟩
            cases lx with
            | nil => exact Or.inl ⟨qx, qv, rfl, rfl, hrel'⟩
            | cons hd rest =>
              rcases hd with ⟨Rx, Xx⟩
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨qx, rest, Rx, Xx, qv, rfl, rfl, hrel'⟩)))
          · rw [forestInterp_concept_iff hid]
            exact satFact_concept_of_nodeEq hcon_v (NamedRoot.mk_rep_eq v hnv)
    | exL r c d =>
      intro x y hxy hcy
      obtain ⟨hrT, hcT, hdT⟩ := hwf.2.2.2 _ haxm
      obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hrT
      obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hcT
      obtain ⟨id, hid⟩ := T.cIdx_some_of_mem hdT
      rw [forestInterp_role_iff hjr] at hxy
      rw [forestInterp_concept_iff hic] at hcy
      rw [forestInterp_concept_iff hid]
      rcases hxy with ⟨q₁, q₂, hx, hy, hrel⟩ | ⟨q, l, R, Y, hx, hy, hjR⟩ |
        ⟨q, l, R, Y, hx, hy, hinvR⟩ | ⟨q, l, R, Y, q₂, hx, hy, hrel⟩ |
        ⟨q₁, q, l, R, Y, hx, hy, hrel⟩
      · have hxn : x.node = q₁.rep := by simp [UElem.node, hx, rawNode]
        have hyn : y.node = q₂.rep := by simp [UElem.node, hy, rawNode]
        rw [hxn]; rw [hyn] at hcy
        exact SatFact.ax_exL_fwd haxm hjr hic hid hrel hcy
      · have hstep := (validPath_step_iff q l R Y).mp (by rw [← hy]; exact y.2)
        have hxn : x.node = rawNode (q, l) := by simp [UElem.node, hx]
        have hyn : y.node = .anon Y := by simp [UElem.node, hy, rawNode]
        rw [hxn]; rw [hyn] at hcy
        exact SatFact.ax_exL_fwd haxm hjr hic hid (SatFact.role_of_roles hstep.2.1.1 hjR) hcy
      · have hstep := (validPath_step_iff q l R Y).mp (by rw [← hx]; exact x.2)
        have hxn : x.node = .anon Y := by simp [UElem.node, hx, rawNode]
        have hyn : y.node = rawNode (q, l) := by simp [UElem.node, hy]
        rw [hxn]; rw [hyn] at hcy
        have hins := SatFact.ax_exL_anon haxm hjr hic hid hcy hstep.2.1.1 hinvR
        have hYeq := (hstep.2.1.2.2 R (insert id Y) hins Finset.Subset.rfl
          (Finset.subset_insert _ _)).2
        have hidY : id ∈ Y := hYeq ▸ Finset.mem_insert_self id Y
        exact SatFact.anon_mem_concept (SatFact.role_of_roles hstep.2.1.1 hinvR) hidY
      · have hxn : x.node = .anon Y := by simp [UElem.node, hx, rawNode]
        have hyn : y.node = q₂.rep := by simp [UElem.node, hy, rawNode]
        rw [hxn]; rw [hyn] at hcy
        exact SatFact.ax_exL_fwd haxm hjr hic hid hrel hcy
      · have hxn : x.node = q₁.rep := by simp [UElem.node, hx, rawNode]
        have hyn : y.node = .anon Y := by simp [UElem.node, hy, rawNode]
        rw [hxn]; rw [hyn] at hcy
        have hfwd := satFact_role_inv_named hwf hrel q₁.rep_named
        rw [T.invFin_invFin hwf] at hfwd
        exact SatFact.ax_exL_fwd haxm hjr hic hid hfwd hcy
    | func c r d =>
      intro x y z hcx hxy hdy hxz hdz
      obtain ⟨hcT, hrT, hdT⟩ := hwf.2.2.2 _ haxm
      obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hcT
      obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hrT
      obtain ⟨id, hid⟩ := T.cIdx_some_of_mem hdT
      rw [forestInterp_concept_iff hic] at hcx
      rw [forestInterp_role_iff hjr] at hxy hxz
      rw [forestInterp_concept_iff hid] at hdy hdz
      -- Classify any `(r, D)`-neighbor `w` of `x`: Case 5 is impossible by `ax_func_named`!
      have hclass : ∀ w : UElem T s O', URole T s O' jr x w →
          SatFact T s O' (.concept id w.node) →
          (∃ qw, w.1 = (qw, []) ∧ SatFact T s O' (.role jr x.node qw.rep)) ∨
          (∃ q l R Y, x.1 = (q, l) ∧ w.1 = (q, (R, Y) :: l) ∧ jr ∈ R) ∨
          (∃ q l R Y, x.1 = (q, (R, Y) :: l) ∧ w.1 = (q, l) ∧ T.invFin jr ∈ R) := by
        intro w hxw hdw
        rcases hxw with ⟨q₁, q₂, hx, hw, hrel⟩ | ⟨q, l, R, Y, hx, hw, hjR⟩ |
          ⟨q, l, R, Y, hx, hw, hinvR⟩ | ⟨q, l, R, Y, q₂, hx, hw, hrel⟩ |
          ⟨q₁, q, l, R, Y, hx, hw, hrel⟩
        · have hxn : x.node = q₁.rep := by simp [UElem.node, hx, rawNode]
          exact Or.inl ⟨q₂, hw, hxn ▸ hrel⟩
        · exact Or.inr (Or.inl ⟨q, l, R, Y, hx, hw, hjR⟩)
        · exact Or.inr (Or.inr ⟨q, l, R, Y, hx, hw, hinvR⟩)
        · have hxn : x.node = .anon Y := by simp [UElem.node, hx, rawNode]
          exact Or.inl ⟨q₂, hw, hxn ▸ hrel⟩
        · exfalso
          have hxn : x.node = q₁.rep := by simp [UElem.node, hx, rawNode]
          have hwn : w.node = .anon Y := by simp [UElem.node, hw, rawNode]
          rw [hxn] at hcx; rw [hwn] at hdw
          have hnamY := SatFact.ax_func_named haxm hic hjr hid hdw hrel hcx q₁.rep_named
          exact uElem_anon_not_named (hw ▸ w.2) hnamY
      -- Helper for `(P, N)` contradiction / equality
      have hPN : ∀ (q : NamedRoot T s O') l R Y (qz : NamedRoot T s O'),
          x.1 = (q, (R, Y) :: l) → T.invFin jr ∈ R →
          SatFact T s O' (.concept id (rawNode (q, l))) →
          SatFact T s O' (.role jr x.node qz.rep) →
          SatFact T s O' (.concept id qz.rep) →
          (q, l) = (qz, []) := by
        intro q l R Y qz hx hinvR hdp hrel_z hdz'
        have hstep := (validPath_step_iff q l R Y).mp (hx ▸ x.2)
        have hxn : x.node = .anon Y := by simp [UElem.node, hx, rawNode]
        rw [hxn] at hcx hrel_z
        have heq := SatFact.ax_func_parent_eq haxm hic hjr hid hstep.2.1.1 hinvR hcx hdp hrel_z
          hdz' qz.rep_named
        cases l with
        | nil =>
          have hqq : q = qz := by
            rw [← Quotient.out_eq q, ← Quotient.out_eq qz]
            exact Quotient.sound (Or.inr heq)
          rw [hqq]
        | cons hd rest =>
          rcases hd with ⟨Rp, Xp⟩
          exfalso
          have hnam := SatFact.named_eq qz.rep_named (SatFact.eq_symm heq)
          exact uElem_anon_not_named hstep.1 hnam
      -- Helper for `(C, N)` impossibility
      have hCN : ∀ (q : NamedRoot T s O') l R Y (qz : NamedRoot T s O'),
          x.1 = (q, l) → ValidPath T s O' (q, (R, Y) :: l) → jr ∈ R →
          SatFact T s O' (.concept id (.anon Y)) →
          SatFact T s O' (.role jr x.node qz.rep) →
          SatFact T s O' (.concept id qz.rep) → False := by
        intro q l R Y qz hx hvy hjR hdy' hrel_z hdz'
        have hstep := (validPath_step_iff q l R Y).mp hvy
        have hxn : x.node = rawNode (q, l) := by simp [UElem.node, hx]
        rw [hxn] at hcx hrel_z
        exact hstep.2.2.1 c r d ic jr id qz.rep haxm hic hjr hid hcx hjR hdy' hrel_z hdz'
          qz.rep_named
      -- Helper for `(P, C)` impossibility
      have hPC : ∀ (q : NamedRoot T s O') l R_par X_par R Y,
          x.1 = (q, (R_par, X_par) :: l) → T.invFin jr ∈ R_par →
          SatFact T s O' (.concept id (rawNode (q, l))) →
          ValidPath T s O' (q, (R, Y) :: (R_par, X_par) :: l) → jr ∈ R →
          SatFact T s O' (.concept id (.anon Y)) → False := by
        intro q l R_par X_par R Y hx hinvR hdp hvz hjR hdz'
        have hxn : x.node = .anon X_par := by simp [UElem.node, hx, rawNode]
        rw [hxn] at hcx
        have hstep := (validPath_step_iff q ((R_par, X_par) :: l) R Y).mp hvz
        exact hstep.2.2.2 c r d ic jr id haxm hic hjr hid hcx hinvR hdp hjR hdz'
      rcases hclass y hxy hdy with ⟨qy, hy, hry⟩ | ⟨q, l, Ry, Yy, hx, hy, hjRy⟩ |
        ⟨q, l, Rx, Xx, hx, hy, hinvRx⟩
      · rcases hclass z hxz hdz with ⟨qz, hz, hrz⟩ | ⟨q, l, Rz, Yz, hx, hz, hjRz⟩ |
          ⟨q, l, Rx, Xx, hx, hz, hinvRx⟩
        · -- (N, N)
          have hyn : y.node = qy.rep := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = qz.rep := by simp [UElem.node, hz, rawNode]
          rw [hyn] at hdy; rw [hzn] at hdz
          have hyx := satFact_role_inv_named hwf hry qy.rep_named
          have heq := SatFact.ax_func_eq haxm hic hjr hid hdy hyx hcx hrz hdz qz.rep_named
          have hqq : qy = qz := by
            rw [← Quotient.out_eq qy, ← Quotient.out_eq qz]
            exact Quotient.sound (Or.inr heq)
          exact Subtype.ext (by rw [hy, hz, hqq])
        · -- (N, C)
          have hyn : y.node = qy.rep := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = .anon Yz := by simp [UElem.node, hz, rawNode]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact False.elim (hCN q l Rz Yz qy hx (hz ▸ z.2) hjRz hdz hry hdy)
        · -- (N, P)
          have hyn : y.node = qy.rep := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = rawNode (q, l) := by simp [UElem.node, hz]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact Subtype.ext (by rw [hy, hz]; exact (hPN q l Rx Xx qy hx hinvRx hdz hry hdy).symm)
      · rcases hclass z hxz hdz with ⟨qz, hz, hrz⟩ | ⟨q', l', Rz, Yz, hx', hz, hjRz⟩ |
          ⟨q', l', Rx, Xx, hx', hz, hinvRx⟩
        · -- (C, N)
          have hyn : y.node = .anon Yy := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = qz.rep := by simp [UElem.node, hz, rawNode]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact False.elim (hCN q l Ry Yy qz hx (hy ▸ y.2) hjRy hdy hrz hdz)
        · -- (C, C)
          rw [hx] at hx'; cases hx'
          have hsy := (validPath_step_iff q l Ry Yy).mp (hy ▸ y.2)
          have hsz := (validPath_step_iff q l Rz Yz).mp (hz ▸ z.2)
          have hxn : x.node = rawNode (q, l) := by simp [UElem.node, hx]
          have hyn : y.node = .anon Yy := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = .anon Yz := by simp [UElem.node, hz, rawNode]
          rw [hxn] at hcx; rw [hyn] at hdy; rw [hzn] at hdz
          have hm := SatFact.ax_func_merge haxm hic hjr hid hcx hjRy hsy.2.1.1 hdy hjRz hsz.2.1.1
            hdz
          have ⟨hR1, hY1⟩ := hsy.2.1.2.2 _ _ hm Finset.subset_union_left Finset.subset_union_left
          have ⟨hR2, hY2⟩ := hsz.2.1.2.2 _ _ hm Finset.subset_union_right Finset.subset_union_right
          have hR : Ry = Rz := hR1.symm.trans hR2
          have hY : Yy = Yz := hY1.symm.trans hY2
          exact Subtype.ext (by rw [hy, hz, hR, hY])
        · -- (C, P)
          rw [hx] at hx'; cases hx'
          have hyn : y.node = .anon Yy := by simp [UElem.node, hy, rawNode]
          have hzn : z.node = rawNode (q, l') := by simp [UElem.node, hz]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact False.elim (hPC q l' Rx Xx Ry Yy hx hinvRx hdz (hy ▸ y.2) hjRy hdy)
      · rcases hclass z hxz hdz with ⟨qz, hz, hrz⟩ | ⟨q', l', Rz, Yz, hx', hz, hjRz⟩ |
          ⟨q', l', Rx', Xx', hx', hz, _⟩
        · -- (P, N)
          have hyn : y.node = rawNode (q, l) := by simp [UElem.node, hy]
          have hzn : z.node = qz.rep := by simp [UElem.node, hz, rawNode]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact Subtype.ext (by rw [hy, hz]; exact hPN q l Rx Xx qz hx hinvRx hdy hrz hdz)
        · -- (P, C)
          rw [hx] at hx'; cases hx'
          have hyn : y.node = rawNode (q, l) := by simp [UElem.node, hy]
          have hzn : z.node = .anon Yz := by simp [UElem.node, hz, rawNode]
          rw [hyn] at hdy; rw [hzn] at hdz
          exact False.elim (hPC q l Rx Xx Rz Yz hx hinvRx hdy (hz ▸ z.2) hjRz hdz)
        · -- (P, P)
          rw [hx] at hx'; cases hx'
          exact Subtype.ext (by rw [hy, hz])
    | nomR c a =>
      intro x hcx
      obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem (hwf.2.2.2 _ haxm).1
      rw [forestInterp_concept_iff hic] at hcx
      have haO : a ∈ O' := hTO (T.mem_nominals_of_nomR haxm)
      have heq := SatFact.ax_nomR haxm hic hcx
      have hnam := SatFact.named_eq (SatFact.named_ind haO) heq
      rw [forestInterp_const_of_mem haO]
      rcases x with ⟨⟨qx, lx⟩, hvx⟩
      cases lx with
      | nil =>
        have hqq : qx = Quotient.mk (namedSetoid T s O') ⟨.ind a, SatFact.named_ind haO⟩ := by
          rw [← Quotient.out_eq qx]
          exact Quotient.sound (Or.inr (SatFact.eq_symm heq))
        exact Subtype.ext (by simp [hqq])
      | cons hd rest =>
        rcases hd with ⟨Rx, Xx⟩
        exact False.elim (uElem_anon_not_named hvx hnam)
    | roleSub r s' =>
      intro x y hxy
      obtain ⟨hrT, hsT⟩ := hwf.2.2.2 _ haxm
      obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hrT
      obtain ⟨js, hjs⟩ := T.rIdx_some_of_mem hsT
      rw [forestInterp_role_iff hjr] at hxy
      rw [forestInterp_role_iff hjs]
      rcases hxy with ⟨q₁, q₂, hx, hy, hrel⟩ | ⟨q, l, R, Y, hx, hy, hjR⟩ |
        ⟨q, l, R, Y, hx, hy, hinvR⟩ | ⟨q, l, R, Y, q₂, hx, hy, hrel⟩ |
        ⟨q₁, q, l, R, Y, hx, hy, hrel⟩
      · exact Or.inl ⟨q₁, q₂, hx, hy, satFact_role_sub haxm hjr hjs hrel⟩
      · have hstep := (validPath_step_iff q l R Y).mp (hy ▸ y.2)
        have hcl := (satFact_invariants hwf hsO hTO hstep.2.1.1).2.2.2 r s' jr js haxm hjr hjs
        exact Or.inr (Or.inl ⟨q, l, R, Y, hx, hy, hcl.1 hjR⟩)
      · have hstep := (validPath_step_iff q l R Y).mp (hx ▸ x.2)
        have hcl := (satFact_invariants hwf hsO hTO hstep.2.1.1).2.2.2 r s' jr js haxm hjr hjs
        exact Or.inr (Or.inr (Or.inl ⟨q, l, R, Y, hx, hy, hcl.2 hinvR⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, l, R, Y, q₂, hx, hy,
          satFact_role_sub haxm hjr hjs hrel⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, q, l, R, Y, hx, hy,
          satFact_role_sub_inv haxm hjr hjs hrel⟩)))
    | nomL a c =>
      dsimp only
      obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem (hwf.2.2.2 _ haxm).2
      have haO : a ∈ O' := hTO (T.mem_nominals_of_nomL haxm)
      rw [forestInterp_const_of_mem haO, forestInterp_concept_iff hic]
      exact satFact_concept_of_nodeEq (SatFact.ax_nomL haxm hic)
        (NamedRoot.mk_rep_eq (.ind a) (SatFact.named_ind haO))

/-! ### 3-Colored Projection `U → C_O` and Completeness of Filtration -/

/-- 3-colored projection of a raw forest path into `COElem`. -/
private noncomputable def projRaw {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} :
    RawPath T s O' → COElem T.concepts.length T.roles.length
  | (q, []) => .named q.rep
  | (_, [(R, Y)]) => .anon R Y 0
  | (q, (S, Z) :: (R, Y) :: rest) =>
      match projRaw (q, (R, Y) :: rest) with
      | .anon _ _ c =>
          .anon S Z (@ite _ (anonLe (R, Y) (S, Z)) (Classical.propDecidable _) (nextColor c) c)
      | .named _ => .anon S Z 0

private theorem projRaw_node {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (p : RawPath T s O') : (projRaw p).node = rawNode p := by
  rcases p with ⟨q, l⟩
  cases l with
  | nil => simp only [projRaw, COElem.node_eq1, rawNode]
  | cons hd rest =>
    rcases hd with ⟨R, Y⟩
    cases rest with
    | nil => simp only [projRaw, COElem.node_eq2, rawNode]
    | cons hd2 rest2 =>
      rcases hd2 with ⟨R2, Y2⟩
      simp only [projRaw]
      cases projRaw (q, (R2, Y2) :: rest2) <;> rfl

private theorem projRaw_cons_eq_anon {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (q : NamedRoot T s O') (R Y l) :
    ∃ c : Fin 3, projRaw (q, (R, Y) :: l) = .anon R Y c := by
  cases l with
  | nil => exact ⟨0, by simp only [projRaw]⟩
  | cons hd rest =>
    rcases hd with ⟨Rp, Xp⟩
    simp only [projRaw]
    cases projRaw (q, (Rp, Xp) :: rest) with
    | named _ => exact ⟨0, rfl⟩
    | anon _ _ c => exact ⟨_, rfl⟩

private theorem projRaw_step_roleTr {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O') :
    ∀ (q : NamedRoot T s O') l R Y, ValidPath T s O' (q, (R, Y) :: l) →
      ∀ j ∈ R, RoleTr T s O' j (projRaw (q, l)) (projRaw (q, (R, Y) :: l)) := by
  intro q l
  induction l with
  | nil =>
    intro R Y hv j hj
    have hstep := (validPath_step_iff q [] R Y).mp hv
    simp only [projRaw]
    exact RoleTr.named_to_anon q.rep_named hstep.2.1.1 hstep.2.1.2.1 hj
  | cons hd rest ih =>
    rcases hd with ⟨Rp, Xp⟩
    intro R Y hv j hj
    have hstep := (validPath_step_iff q ((Rp, Xp) :: rest) R Y).mp hv
    have hprev_step := (validPath_step_iff q rest Rp Xp).mp hstep.1
    obtain ⟨j0, hj0⟩ := (satFact_invariants hwf hsO hTO hprev_step.2.1.1).2.2.1
    have htr_prev := ih Rp Xp hstep.1 j0 hj0
    obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q Rp Xp rest
    rw [hc] at htr_prev
    simp only [projRaw, hc]
    by_cases hle : anonLe (Rp, Xp) (R, Y)
    · simp only [hle, ↓reduceIte]
      exact RoleTr.anon_to_anon_inc htr_prev hstep.2.1.1 hstep.2.1.2.1 hj hle
    · simp only [hle, ↓reduceIte]
      exact RoleTr.anon_to_anon_same htr_prev hstep.2.1.1 hstep.2.1.2.1 hj hle

private theorem projRaw_active_anon {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O')
    {q : NamedRoot T s O'} {l R Y} (hv : ValidPath T s O' (q, (R, Y) :: l)) :
    ∃ r0 y, RoleTr T s O' r0 y (projRaw (q, (R, Y) :: l)) := by
  have hstep := (validPath_step_iff q l R Y).mp hv
  obtain ⟨j0, hj0⟩ := (satFact_invariants hwf hsO hTO hstep.2.1.1).2.2.1
  exact ⟨j0, projRaw (q, l), projRaw_step_roleTr hwf hsO hTO q l R Y hv j0 hj0⟩

/-- `RoleTr` is invariant under replacing named endpoints by `NodeEq`-equivalent named nodes. -/
private theorem roleTr_congr_named {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j x₁ x₂ y₁ y₂} (hx : COEq T s O' x₁ x₂) (hy : COEq T s O' y₁ y₂)
    (h : RoleTr T s O' j x₁ y₁) : RoleTr T s O' j x₂ y₂ := by
  have hnam_eq : ∀ {u v}, SatFact T s O' (.named u) → NodeEq T s O' u v →
      SatFact T s O' (.named v) := fun hu heq => by
    rcases heq with rfl | heq
    · exact hu
    · exact SatFact.named_eq hu heq
  cases h with
  | named_named hu hr hv =>
    cases x₂ with
    | anon _ _ _ => exact False.elim hx
    | named u₂ =>
      cases y₂ with
      | anon _ _ _ => exact False.elim hy
      | named v₂ =>
        exact RoleTr.named_named (hnam_eq hu hx)
          (satFact_role_of_nodeEq_r (satFact_role_of_nodeEq_l hr hx) hy) (hnam_eq hv hy)
  | named_named_inv hu hr hv =>
    cases x₂ with
    | anon _ _ _ => exact False.elim hx
    | named v₂ =>
      cases y₂ with
      | anon _ _ _ => exact False.elim hy
      | named u₂ =>
        exact RoleTr.named_named_inv (hnam_eq hu hy)
          (satFact_role_of_nodeEq_r (satFact_role_of_nodeEq_l hr hy) hx) (hnam_eq hv hx)
  | named_to_anon hu hR hnY hj =>
    cases x₂ with
    | anon _ _ _ => exact False.elim hx
    | named u₂ =>
      cases y₂ with
      | named _ => exact False.elim hy
      | anon _ _ _ =>
        rcases hy with ⟨rfl, rfl, rfl⟩
        exact RoleTr.named_to_anon (hnam_eq hu hx) (satFact_roles_of_nodeEq_l hR hx) hnY hj
  | anon_to_anon_inc hprev hS hnZ hj hle =>
    cases x₂ with
    | named _ => exact False.elim hx
    | anon _ _ _ =>
      rcases hx with ⟨rfl, rfl, rfl⟩
      cases y₂ with
      | named _ => exact False.elim hy
      | anon _ _ _ =>
        rcases hy with ⟨rfl, rfl, rfl⟩
        exact RoleTr.anon_to_anon_inc hprev hS hnZ hj hle
  | anon_to_anon_same hprev hS hnZ hj hnle =>
    cases x₂ with
    | named _ => exact False.elim hx
    | anon _ _ _ =>
      rcases hx with ⟨rfl, rfl, rfl⟩
      cases y₂ with
      | named _ => exact False.elim hy
      | anon _ _ _ =>
        rcases hy with ⟨rfl, rfl, rfl⟩
        exact RoleTr.anon_to_anon_same hprev hS hnZ hj hnle
  | anon_to_named hprev hr hnz =>
    cases x₂ with
    | named _ => exact False.elim hx
    | anon _ _ _ =>
      rcases hx with ⟨rfl, rfl, rfl⟩
      cases y₂ with
      | anon _ _ _ => exact False.elim hy
      | named z₂ =>
        exact RoleTr.anon_to_named hprev (satFact_role_of_nodeEq_r hr hy) (hnam_eq hnz hy)
  | anon_to_named_inv hprev hr hnz =>
    cases x₂ with
    | anon _ _ _ => exact False.elim hx
    | named z₂ =>
      cases y₂ with
      | named _ => exact False.elim hy
      | anon _ _ _ =>
        rcases hy with ⟨rfl, rfl, rfl⟩
        exact RoleTr.anon_to_named_inv hprev (satFact_role_of_nodeEq_r hr hx) (hnam_eq hnz hx)

private theorem coEq_refl {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    (x : COElem T.concepts.length T.roles.length) : COEq T s O' x x := by
  cases x with
  | named _ => exact Or.inl rfl
  | anon _ _ _ => exact ⟨rfl, rfl, rfl⟩

private theorem coEq_symm {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y : COElem T.concepts.length T.roles.length} (h : COEq T s O' x y) : COEq T s O' y x := by
  cases x <;> cases y
  · exact nodeEq_symm h
  · exact False.elim h
  · exact False.elim h
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem coEq_trans {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {x y z : COElem T.concepts.length T.roles.length}
    (h1 : COEq T s O' x y) (h2 : COEq T s O' y z) : COEq T s O' x z := by
  cases x <;> cases y <;> cases z
  · exact nodeEq_trans h1 h2
  · exact False.elim h2
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · rcases h1 with ⟨rfl, rfl, rfl⟩; exact h2

/-- All constants occurring in a CQ. -/
@[expose]
def CQ.consts (cq : CQ) : Finset ℕ :=
  cq.atoms.foldr (fun a acc =>
    match a with
    | .top t | .bot t | .concept _ t => t.consts ∪ acc
    | .role _ t₁ t₂ => t₁.consts ∪ t₂.consts ∪ acc) ∅

/-- All constants occurring in a UCQ. -/
@[expose]
def UCQ.consts (uq : UCQ) : Finset ℕ :=
  uq.foldr (fun cq acc => cq.consts ∪ acc) ∅

/-- A UCQ is over the signature of `T` if every concept/role in it is in `T.concepts`/`T.roles`. -/
@[expose]
def UCQ.OverTBox (uq : UCQ) (T : HornALCHOIQTBox) : Prop :=
  ∀ cq ∈ uq, ∀ a ∈ cq.atoms, match a with
    | .top _ | .bot _ => True
    | .concept c _ => c ∈ T.concepts
    | .role r _ _ => r ∈ T.roles

private theorem term_mem_cq_terms_of_atom {cq : CQ} {a : CQAtom} (ha : a ∈ cq.atoms) :
    match a with
    | .top t | .bot t | .concept _ t => t ∈ cq.terms
    | .role _ t₁ t₂ => t₁ ∈ cq.terms ∧ t₂ ∈ cq.terms := by
  cases a with
  | top t | bot t | concept _ t =>
    dsimp only; dsimp only [CQ.terms_def]
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨_, ha, List.mem_singleton_self t⟩
  | role _ t₁ t₂ =>
    dsimp only; dsimp only [CQ.terms_def]
    constructor
    · rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨_, ha, List.mem_cons_self⟩
    · rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨_, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem const_mem_cq_consts_of_term {cq : CQ} {c : ℕ} (ht : Term.const c ∈ cq.terms) :
    c ∈ cq.consts := by
  dsimp only [CQ.terms_def] at ht
  rw [List.mem_dedup, List.mem_flatMap] at ht
  obtain ⟨a, ha, hmem⟩ := ht
  unfold CQ.consts
  generalize cq.atoms = axs at ha
  induction axs with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · cases a with
      | top t | bot t | concept _ t =>
        simp only [List.mem_singleton] at hmem; subst hmem
        exact Finset.mem_union_left _ (Finset.mem_singleton_self c)
      | role _ t₁ t₂ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        dsimp only
        rcases hmem with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self c))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self c))
    · cases hd <;> exact Finset.mem_union_right _ (ih htl)

private theorem cq_consts_subset_ucq {uq : UCQ} {cq : CQ} (hcq : cq ∈ uq) :
    cq.consts ⊆ uq.consts := by
  unfold UCQ.consts
  induction uq with
  | nil => cases hcq
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hcq with rfl | htl
    · exact Finset.subset_union_left
    · exact (ih htl).trans Finset.subset_union_right

/-- **Completeness of Horn-ALCHOIQ Filtration**: if `s ∪ T.toTBox, θ ⊨ uq`, then `UCQMatchCO`
holds (provided `O'` contains `s.adom`, `T.nominals`, `uq.consts`, and `θ(freeVars)` and is
nonempty). -/
theorem ucqMatchCO_complete (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (uq : UCQ)
    (hneO : O'.Nonempty)
    (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O') (hqO : uq.consts ⊆ O')
    (hqSig : uq.OverTBox T)
    (hθO : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → θ v ∈ O')
    (hent : EntailsUCQ s T.toTBox θ uq) :
    UCQMatchCO T s O' θ uq := by
  by_cases hbot : SatFact T s O' .bot
  · exact Or.inl hbot
  · right
    obtain ⟨a₀, ha₀⟩ := hneO
    let U := forestInterp T s O' a₀ ha₀
    have hUs : U.satisfiesState s := forestInterp_satisfiesState hsO a₀ ha₀
    have hUT : U.satisfiesTBox T.toTBox := forestInterp_satisfiesTBox hwf hsO hTO hbot a₀ ha₀
    obtain ⟨cq, hcq, ν, hν_free, hν_atoms⟩ :=
      @hent (UElem T s O') ⟨U.const a₀⟩ U hUs hUT
    let u (i : Fin cq.terms.length) : UElem T s O' := (cq.terms.get i).evalOW U ν
    -- Match `V` agrees with `θ`/constants syntactically and is `COEq` to `projRaw (u i).1`.
    let V (i : Fin cq.terms.length) : COElem T.concepts.length T.roles.length :=
      match cq.terms.get i with
      | .const c => .named (.ind c)
      | .var v => if v ∉ cq.exVars then .named (.ind (θ v)) else projRaw (u i).1
    have hV_coEq : ∀ i, COEq T s O' (V i) (projRaw (u i).1) := by
      intro i
      dsimp only [V, u]
      cases ht : cq.terms.get i with
      | const c =>
        have hcO : c ∈ O' := hqO (cq_consts_subset_ucq hcq
          (const_mem_cq_consts_of_term (ht ▸ List.get_mem _ _)))
        simp only [Term.evalOW_eq2, U, forestInterp_const_of_mem hcO, projRaw, COEq_eq1]
        exact NamedRoot.mk_rep_eq (.ind c) (SatFact.named_ind hcO)
      | var v =>
        by_cases hv : v ∉ cq.exVars
        · simp only [hv, not_false_eq_true, ↓reduceIte, Term.evalOW_eq1, hν_free v hv]
          have hθv : θ v ∈ O' := hθO cq hcq v (ht ▸ List.get_mem _ _) hv
          simp only [U, forestInterp_const_of_mem hθv, projRaw, COEq_eq1]
          exact NamedRoot.mk_rep_eq (.ind (θ v)) (SatFact.named_ind hθv)
        · simp only [hv, ↓reduceIte]
          exact coEq_refl _
    -- Prove `URole jr x y → RoleCO jr (projRaw x.1) (projRaw y.1)`
    have hURole_co : ∀ {jr} {x y : UElem T s O'}, URole T s O' jr x y →
        RoleCO T s O' jr (projRaw x.1) (projRaw y.1) := by
      intro jr x y hxy
      rcases hxy with ⟨q₁, q₂, hx, hy, hrel⟩ | ⟨q, l, R, Y, hx, hy, hjR⟩ |
        ⟨q, l, R, Y, hx, hy, hinvR⟩ | ⟨q, l, R, Y, q₂, hx, hy, hrel⟩ |
        ⟨q₁, q, l, R, Y, hx, hy, hrel⟩
      · rw [hx, hy]; simp only [projRaw]
        exact Or.inl (RoleTr.named_named q₁.rep_named hrel q₂.rep_named)
      · rw [hx, hy]
        exact Or.inl (projRaw_step_roleTr hwf hsO hTO q l R Y (hy ▸ y.2) jr hjR)
      · rw [hx, hy]
        exact Or.inr (projRaw_step_roleTr hwf hsO hTO q l R Y (hx ▸ x.2) (T.invFin jr) hinvR)
      · rw [hx, hy]
        obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q R Y l
        obtain ⟨r0, z0, hz0⟩ := projRaw_active_anon hwf hsO hTO (hx ▸ x.2)
        rw [hc] at hz0 ⊢; simp only [projRaw]
        exact Or.inl (RoleTr.anon_to_named hz0 hrel q₂.rep_named)
      · rw [hx, hy]
        obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q R Y l
        obtain ⟨r0, z0, hz0⟩ := projRaw_active_anon hwf hsO hTO (hy ▸ y.2)
        rw [hc] at hz0 ⊢; simp only [projRaw]
        have htr := RoleTr.anon_to_named_inv hz0 hrel q₁.rep_named
        rw [T.invFin_invFin hwf] at htr
        exact Or.inl htr
    -- Prove `ValidCOMatch`
    have hvalid : ValidCOMatch T s O' θ cq V := by
      refine ⟨?_, ?_, ?_⟩
      · intro idx
        dsimp only [V]
        cases cq.terms.get idx with
        | const _ => rfl
        | var v => intro hv; simp only [hv, not_false_eq_true, ↓reduceIte]
      · intro idx
        have hco := hV_coEq idx
        cases hVi : V idx with
        | named w =>
          rw [hVi] at hco
          cases hp : projRaw (u idx).1 with
          | anon _ _ _ => rw [hp] at hco; exact False.elim hco
          | named w' =>
            rw [hp] at hco
            have hnw' : SatFact T s O' (.named w') := by
              rcases hu : (u idx).1 with ⟨q, l⟩
              cases l with
              | nil => rw [hu] at hp; simp only [projRaw] at hp; cases hp; exact q.rep_named
              | cons hd rest =>
                rcases hd with ⟨R, Y⟩
                obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q R Y rest
                rw [hu, hc] at hp; cases hp
            rcases nodeEq_symm hco with rfl | heq
            · exact hnw'
            · exact SatFact.named_eq hnw' heq
        | anon R Y c =>
          rw [hVi] at hco
          cases hp : projRaw (u idx).1 with
          | named _ => rw [hp] at hco; exact False.elim hco
          | anon R' Y' c' =>
            rw [hp] at hco; rcases hco with ⟨rfl, rfl, rfl⟩
            rcases hu : (u idx).1 with ⟨q, l⟩
            cases l with
            | nil => rw [hu] at hp; simp only [projRaw] at hp; cases hp
            | cons hd rest =>
              rcases hd with ⟨R0, Y0⟩
              obtain ⟨r0, y0, hy0⟩ := projRaw_active_anon hwf hsO hTO (hu ▸ (u idx).2)
              rw [← hu, hp] at hy0
              exact ⟨r0, y0, hy0⟩
      · intro a ha
        have hsat := hν_atoms a ha
        have hsig := hqSig cq hcq a ha
        cases a with
        | top _ => trivial
        | bot _ => exact hsat
        | concept c t =>
          obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hsig
          have htmem : t ∈ cq.terms := term_mem_cq_terms_of_atom ha
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp htmem
          refine ⟨idx, ic, hidx, hic, ?_⟩
          have hcon : SatFact T s O' (.concept ic (u idx).node) := by
            dsimp only [u]; rw [hidx]
            exact (forestInterp_concept_iff hic _).mp hsat
          have hco := hV_coEq idx
          cases hVi : V idx with
          | named w =>
            rw [hVi] at hco
            cases hp : projRaw (u idx).1 with
            | anon _ _ _ => rw [hp] at hco; exact False.elim hco
            | named w' =>
              rw [hp] at hco
              have hnw' : SatFact T s O' (.named w') := by
                rcases hu : (u idx).1 with ⟨q, l⟩
                cases l with
                | nil => rw [hu] at hp; simp only [projRaw] at hp; cases hp; exact q.rep_named
                | cons hd rest =>
                  rcases hd with ⟨R, Y⟩
                  obtain ⟨c0, hc0⟩ := projRaw_cons_eq_anon q R Y rest
                  rw [hu, hc0] at hp; cases hp
              have hw'_eq : (u idx).node = w' := by
                have := projRaw_node (u idx).1; rw [hp] at this; exact this.symm
              rw [hw'_eq] at hcon
              rcases nodeEq_symm hco with rfl | heq
              · exact ⟨hnw', hcon⟩
              · exact ⟨SatFact.named_eq hnw' heq, SatFact.concept_eq hcon heq⟩
          | anon R Y col =>
            rw [hVi] at hco
            cases hp : projRaw (u idx).1 with
            | named _ => rw [hp] at hco; exact False.elim hco
            | anon R' Y' col' =>
              rw [hp] at hco; rcases hco with ⟨rfl, rfl, rfl⟩
              have hun : (u idx).node = .anon Y := by
                have := projRaw_node (u idx).1; rw [hp] at this; exact this.symm
              rw [hun] at hcon
              rcases hu : (u idx).1 with ⟨q, l⟩
              cases l with
              | nil => rw [hu] at hp; simp only [projRaw] at hp; cases hp
              | cons hd rest =>
                obtain ⟨r0, y0, hy0⟩ := projRaw_active_anon hwf hsO hTO (hu ▸ (u idx).2)
                rw [← hu, hp] at hy0
                exact ⟨⟨r0, y0, hy0⟩, hcon⟩
        | role r t₁ t₂ =>
          obtain ⟨jr, hjr⟩ := T.rIdx_some_of_mem hsig
          obtain ⟨ht1, ht2⟩ := term_mem_cq_terms_of_atom ha
          obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_get.mp ht1
          obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_get.mp ht2
          refine ⟨idx₁, idx₂, jr, hidx₁, hidx₂, hjr, ?_⟩
          have hrel : URole T s O' jr (u idx₁) (u idx₂) := by
            dsimp only [u]; rw [hidx₁, hidx₂]
            exact (forestInterp_role_iff hjr _ _).mp hsat
          rcases hURole_co hrel with htr | htr_inv
          · exact Or.inl (roleTr_congr_named (coEq_symm (hV_coEq idx₁))
              (coEq_symm (hV_coEq idx₂)) htr)
          · exact Or.inr (roleTr_congr_named (coEq_symm (hV_coEq idx₂))
              (coEq_symm (hV_coEq idx₁)) htr_inv)
    -- Key filtration lemma: every `FiltEdge i j` corresponds to a parent->child edge in `U`!
    have hedge_parent : ∀ {i j}, FiltEdge T s O' cq V i j →
        ∃ q l R Y, (u i).1 = (q, l) ∧ (u j).1 = (q, (R, Y) :: l) := by
      intro i j ⟨r, t₁, t₂, jr, ha, hjr, hdir⟩
      have hrel_u : ∀ {a b j0}, URole T s O' j0 (u a) (u b) →
          RoleTr T s O' j0 (V a) (V b) →
          ¬ RoleTr T s O' (T.invFin j0) (V b) (V a) →
          ∃ q l R Y, (u a).1 = (q, l) ∧ (u b).1 = (q, (R, Y) :: l) := by
        intro a b j0 hrel htr hnt
        have htr' := roleTr_congr_named (hV_coEq a) (hV_coEq b) htr
        have hnt' : ¬ RoleTr T s O' (T.invFin j0) (projRaw (u b).1) (projRaw (u a).1) :=
          fun h => hnt (roleTr_congr_named (coEq_symm (hV_coEq b)) (coEq_symm (hV_coEq a)) h)
        rcases hrel with ⟨q₁, q₂, ha', hb', hr⟩ | ⟨q, l, R, Y, ha', hb', _⟩ |
          ⟨q, l, R, Y, ha', hb', hinvR⟩ | ⟨q, l, R, Y, q₂, ha', hb', hr⟩ |
          ⟨q₁, q, l, R, Y, ha', hb', hr⟩
        · exfalso; apply hnt'; rw [ha', hb']; simp only [projRaw]
          exact RoleTr.named_named_inv q₁.rep_named hr q₂.rep_named
        · exact ⟨q, l, R, Y, ha', hb'⟩
        · exfalso; apply hnt'; rw [ha', hb']
          exact projRaw_step_roleTr hwf hsO hTO q l R Y (ha' ▸ (u a).2) (T.invFin j0) hinvR
        · exfalso; apply hnt'; rw [ha', hb']
          obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q R Y l
          obtain ⟨r0, z0, hz0⟩ := projRaw_active_anon hwf hsO hTO (ha' ▸ (u a).2)
          rw [hc] at hz0 ⊢; simp only [projRaw]
          exact RoleTr.anon_to_named_inv hz0 hr q₂.rep_named
        · exfalso; apply hnt'; rw [ha', hb']
          obtain ⟨c, hc⟩ := projRaw_cons_eq_anon q R Y l
          obtain ⟨r0, z0, hz0⟩ := projRaw_active_anon hwf hsO hTO (hb' ▸ (u b).2)
          rw [hc] at hz0 ⊢; simp only [projRaw]
          exact RoleTr.anon_to_named hz0 hr q₁.rep_named
      rcases hdir with ⟨h1, h2, htr, hnt⟩ | ⟨h1, h2, htr, hnt⟩
      · have h := hν_atoms (.role r t₁ t₂) ha
        dsimp only [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4] at h; rw [← h1, ← h2] at h
        exact hrel_u ((forestInterp_role_iff hjr _ _).mp h) htr hnt
      · have h := hν_atoms (.role r t₁ t₂) ha
        dsimp only [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4] at h; rw [← h1, ← h2] at h
        have hinv_idx : T.rIdx (invRole r) = some (T.invFin jr) := by
          have := T.get_invFin hwf jr; rw [T.get_rIdx hjr] at this
          rw [← this]; exact T.rIdx_get hwf (T.invFin jr)
        have hinv_sat := ((@satisfies_hornALCHOIQ_iff _ ⟨U.const a₀⟩ U T).mp hUT).1 r
          (T.get_rIdx hjr ▸ List.get_mem _ _) (u j) (u i) h
        have hnt' : ¬ RoleTr T s O' (T.invFin (T.invFin jr)) (V j) (V i) := by
          rwa [T.invFin_invFin hwf]
        exact hrel_u ((forestInterp_role_iff hinv_idx _ _).mp hinv_sat) htr hnt'
    -- `FiltEqual i j → u i = u j`
    have heq_u : ∀ {i j}, FiltEqual T s O' cq V i j → u i = u j := by
      intro i j hij
      induction hij with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | share_child h1 h2 =>
        obtain ⟨q1, l1, R1, Y1, hi1, hj1⟩ := hedge_parent h1
        obtain ⟨q2, l2, R2, Y2, hi2, hj2⟩ := hedge_parent h2
        rw [hj1] at hj2; cases hj2
        exact Subtype.ext (hi1.trans hi2.symm)
      | eq_child h1 h2 _ ih =>
        obtain ⟨q1, l1, R1, Y1, hi1, hj1⟩ := hedge_parent h1
        obtain ⟨q2, l2, R2, Y2, hi2, hj2⟩ := hedge_parent h2
        have hjn : (u _).1 = (u _).1 := congrArg Subtype.val ih
        rw [hj1, hj2] at hjn; cases hjn
        exact Subtype.ext (hi1.trans hi2.symm)
    -- `FiltReach i j → (u i).1.2.length < (u j).1.2.length`
    have hreach_depth : ∀ {i j}, FiltReach T s O' cq V i j →
        (u i).1.2.length < (u j).1.2.length := by
      intro i j h
      induction h with
      | base he =>
        obtain ⟨q, l, R, Y, hi, hj⟩ := hedge_parent he
        simp [hi, hj]
      | eq_r _ heq ih => rw [← heq_u heq]; exact ih
      | eq_l _ heq ih => rw [← heq_u heq]; exact ih
      | step _ he ih =>
        obtain ⟨q, l, R, Y, hi, hj⟩ := hedge_parent he
        rw [hi] at ih; rw [hj]; dsimp only at ih ⊢; simp only [List.length_cons]; omega
    -- Decomposition of `FiltReach a b` at its final step
    have hreach_last : ∀ {a b}, FiltReach T s O' cq V a b →
        (∃ a' b', FiltEqual T s O' cq V a a' ∧ FiltEqual T s O' cq V b b' ∧
          FiltEdge T s O' cq V a' b') ∨
        (∃ c b', FiltReach T s O' cq V a c ∧ FiltEqual T s O' cq V b b' ∧
          FiltEdge T s O' cq V c b') := by
      intro a b h
      induction h with
      | base he => exact Or.inl ⟨_, _, FiltEqual.refl _, FiltEqual.refl _, he⟩
      | eq_r _ heq ih =>
        rcases ih with ⟨a', b', ha', hb', he⟩ | ⟨c, b', hr, hb', he⟩
        · exact Or.inl ⟨a', b', ha', FiltEqual.trans (FiltEqual.symm heq) hb', he⟩
        · exact Or.inr ⟨c, b', hr, FiltEqual.trans (FiltEqual.symm heq) hb', he⟩
      | eq_l _ heq ih =>
        rcases ih with ⟨a', b', ha', hb', he⟩ | ⟨c, b', hr, hb', he⟩
        · exact Or.inl ⟨a', b', FiltEqual.trans (FiltEqual.symm heq) ha', hb', he⟩
        · exact Or.inr ⟨c, b', FiltReach.eq_l hr heq, hb', he⟩
      | step hr he _ =>
        exact Or.inr ⟨_, _, hr, FiltEqual.refl _, he⟩
    -- Bottom-up diamond collapse: equal-depth ancestors of the same node are `FiltEqual`!
    have hanc_eq : ∀ d : ℕ, ∀ {a b n}, (u n).1.2.length - (u a).1.2.length = d →
        (u a).1.2.length = (u b).1.2.length →
        FiltReach T s O' cq V a n → FiltReach T s O' cq V b n →
        FiltEqual T s O' cq V a b := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a b n hd hab han hbn
        have hlt_a := hreach_depth han
        rcases hreach_last han with ⟨a', n1, ha', hn1, he1⟩ | ⟨c1, n1, hac1, hn1, he1⟩
        · obtain ⟨q1, l1, R1, Y1, ha1, hnn1⟩ := hedge_parent he1
          have hdep_a : (u a).1.2.length + 1 = (u n).1.2.length := by
            rw [heq_u ha', heq_u hn1]; simp [ha1, hnn1]
          rcases hreach_last hbn with ⟨b', n2, hb', hn2, he2⟩ | ⟨c2, n2, hbc2, hn2, he2⟩
          · have h12 := FiltEqual.eq_child he1 he2 (FiltEqual.trans (FiltEqual.symm hn1) hn2)
            exact FiltEqual.trans ha' (FiltEqual.trans h12 (FiltEqual.symm hb'))
          · exfalso
            obtain ⟨q2, l2, R2, Y2, hc2, hnn2⟩ := hedge_parent he2
            have hdep_c2 : (u c2).1.2.length + 1 = (u n).1.2.length := by
              rw [heq_u hn2]; simp [hc2, hnn2]
            have hlt_bc2 := hreach_depth hbc2
            omega
        · obtain ⟨q1, l1, R1, Y1, hc1, hnn1⟩ := hedge_parent he1
          have hdep_c1 : (u c1).1.2.length + 1 = (u n).1.2.length := by
            rw [heq_u hn1]; simp [hc1, hnn1]
          have hlt_ac1 := hreach_depth hac1
          rcases hreach_last hbn with ⟨b', n2, hb', hn2, he2⟩ | ⟨c2, n2, hbc2, hn2, he2⟩
          · exfalso
            obtain ⟨q2, l2, R2, Y2, hb2, hnn2⟩ := hedge_parent he2
            have hdep_b : (u b).1.2.length + 1 = (u n).1.2.length := by
              rw [heq_u hb', heq_u hn2]; simp [hb2, hnn2]
            omega
          · have hcc : FiltEqual T s O' cq V c1 c2 :=
              FiltEqual.eq_child he1 he2 (FiltEqual.trans (FiltEqual.symm hn1) hn2)
            have hbc1 : FiltReach T s O' cq V b c1 := FiltReach.eq_r hbc2 (FiltEqual.symm hcc)
            exact ih ((u c1).1.2.length - (u a).1.2.length) (by omega) rfl hab hac1 hbc1
    -- Finally, rule out all three disjuncts of `FiltBad`!
    refine ⟨cq, hcq, V, hvalid, ?_⟩
    rintro (⟨i, hcyc⟩ | ⟨i, j, hij, hnco⟩ | ⟨i, j, m, n, hij, him, hnjm, hjn, hmn⟩)
    · have := hreach_depth hcyc; omega
    · apply hnco
      have huij := heq_u hij
      exact coEq_trans (hV_coEq i) (huij ▸ coEq_symm (hV_coEq j))
    · obtain ⟨q1, l1, R1, Y1, hi1, hj1⟩ := hedge_parent hij
      obtain ⟨q2, l2, R2, Y2, hi2, hm2⟩ := hedge_parent him
      rw [hi1] at hi2; cases hi2
      have hjm_dep : (u j).1.2.length = (u m).1.2.length := by simp [hj1, hm2]
      exact hnjm (hanc_eq _ rfl hjm_dep hjn hmn)

/-- Exact semantic equivalence between Horn-$\mathcal{ALCHOIQ}$ UCQ entailment and 3-colored
canonical-model filtration (`UCQMatchCO`). -/
theorem entailsUCQ_iff_ucqMatchCO (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (uq : UCQ)
    (hneO : O'.Nonempty)
    (hsO : s.adom ⊆ O') (hTO : T.nominals ⊆ O') (hqO : uq.consts ⊆ O')
    (hqSig : uq.OverTBox T)
    (hθO : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → θ v ∈ O') :
    EntailsUCQ s T.toTBox θ uq ↔ UCQMatchCO T s O' θ uq :=
  ⟨ucqMatchCO_complete T hwf s O' θ uq hneO hsO hTO hqO hqSig hθO, ucqMatchCO_sound T hwf s O' θ uq⟩

end Papers.arxiv_2203_09361
