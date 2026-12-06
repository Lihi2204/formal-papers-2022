module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.CompleteSublattice
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2204_11376.Substructure

import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image

/-!
# Symmetry Groups, G-Closed Substructures, and Quotient Kripke Structures

Formalization of Section 5.1 and the first part of Section 5.2 of Paul Attie and William Cocke,
*Model Repair via Symmetry* (`arXiv:2204.11376`): state-mappings, `G`-closed substructures,
Lemma `lem:g-closedlattice`, the lattice `Λ_{M, G}`, representative maps `ϑ_G`, quotient
structures `M / (G, ϑ_G)`, and Theorem `thm:path-correspondence` (Path Correspondence Theorem).

## Main definitions

- `Papers.arxiv_2204_11376.StateMapping`: Graph automorphisms of `M` preserving `M.init`
  (extended canonically by the identity outside `M.states`), equipped with its `Group` structure.
- `Papers.arxiv_2204_11376.IsGClosed`: A substructure `N` of `M` is `G`-closed when every
  `g ∈ G` preserves both `N.states` and `N.rel` (i.e., `G` restricts to state-mappings of `N`).
- `Papers.arxiv_2204_11376.gClosedCompleteSublattice` and
  `Papers.arxiv_2204_11376.GClosedSubstructure`: The complete sublattice `Λ_{M, G}` of
  `G`-closed substructures of `M`.
- `Papers.arxiv_2204_11376.RepMap`: Representative map `ϑ_G : M_S → M_S` respecting orbits,
  separating orbits, and idempotent.
- `Papers.arxiv_2204_11376.KripkeStructure.quotient`: The quotient Kripke structure
  `M / (G, ϑ_G)`.

## Main results

- `Papers.arxiv_2204_11376.IsGClosed.sup` and `Papers.arxiv_2204_11376.IsGClosed.inf`:
  Lemma `lem:g-closedlattice` (joins and meets of `G`-closed substructures are `G`-closed).
- `Papers.arxiv_2204_11376.RepMap.exists_repMap`: Existence of representative maps for any
  group of state-mappings.
- `Papers.arxiv_2204_11376.KripkeStructure.path_correspondence_forward` and
  `Papers.arxiv_2204_11376.KripkeStructure.path_correspondence_backward`:
  Theorem `thm:path-correspondence` (Path Correspondence Theorem) for infinite fullpaths,
  plus finite-path counterparts `finite_path_correspondence_forward` and
  `finite_path_correspondence_backward`.
-/

public section

namespace Papers.arxiv_2204_11376

universe u v

/-! ### State-Mappings (Section 5.1) -/

/-- A state-mapping of a Kripke structure `M` is a bijection of `M.states` preserving `M.init`
and `M.rel` (Section 5.1, L703–710). Represented canonically as a permutation of `U` fixing
every element outside `M.states`. -/
@[ext]
structure StateMapping {U : Type u} {AP : Type v} (M : KripkeStructure U AP) where
  /-- Underlying permutation of the ambient universe `U`. -/
  toEquiv : Equiv.Perm U
  /-- `toEquiv` restricts to a bijection of `M.states`. -/
  mem_states_iff : ∀ s : U, toEquiv s ∈ M.states ↔ s ∈ M.states
  /-- Canonical extension by the identity outside `M.states`. -/
  fix_outside : ∀ s : U, s ∉ M.states → toEquiv s = s
  /-- `toEquiv` preserves initial states (`f(M_{S₀}) = M_{S₀}`). -/
  mem_init_iff : ∀ s : U, toEquiv s ∈ M.init ↔ s ∈ M.init
  /-- `toEquiv` is a directed-graph automorphism of `(M_S, M_T)`. -/
  rel_iff : ∀ s t : U, M.rel (toEquiv s) (toEquiv t) ↔ M.rel s t

namespace StateMapping

variable {U : Type u} {AP : Type v} {M : KripkeStructure U AP}

instance instEquivLike : EquivLike (StateMapping M) U U where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' _ _ h _ := StateMapping.ext (Equiv.coe_fn_injective h)

@[simp] theorem coe_toEquiv (g : StateMapping M) : (g.toEquiv : U → U) = g := by rfl

theorem coe_apply (g : StateMapping M) (s : U) : g s = g.toEquiv s := by rfl

theorem map_mem_states_iff (g : StateMapping M) (s : U) :
    g s ∈ M.states ↔ s ∈ M.states :=
  g.mem_states_iff s

theorem map_mem_init_iff (g : StateMapping M) (s : U) :
    g s ∈ M.init ↔ s ∈ M.init :=
  g.mem_init_iff s

theorem map_rel_iff (g : StateMapping M) (s t : U) :
    M.rel (g s) (g t) ↔ M.rel s t :=
  g.rel_iff s t

/-- Image characterization `f(M_{S₀}) = M_{S₀}` matching Section 5.1, L706. -/
theorem image_init_eq (g : StateMapping M) : g '' M.init = M.init := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (g.mem_init_iff x).2 hx
  · intro hy
    refine ⟨g.toEquiv.symm y, ?_, g.toEquiv.apply_symm_apply y⟩
    exact (g.mem_init_iff _).1 (by simpa using hy)

/-- The set of all state-mappings of `M` forms a group under composition (Section 5.1, L712). -/
instance instGroup : Group (StateMapping M) where
  one :=
    { toEquiv := 1
      mem_states_iff := fun _ ↦ Iff.rfl
      fix_outside := fun _ _ ↦ rfl
      mem_init_iff := fun _ ↦ Iff.rfl
      rel_iff := fun _ _ ↦ Iff.rfl }
  mul g h :=
    { toEquiv := g.toEquiv * h.toEquiv
      mem_states_iff := fun s ↦ (g.mem_states_iff (h.toEquiv s)).trans (h.mem_states_iff s)
      fix_outside := fun s hs ↦ by
        change g.toEquiv (h.toEquiv s) = s
        rw [h.fix_outside s hs, g.fix_outside s hs]
      mem_init_iff := fun s ↦ (g.mem_init_iff (h.toEquiv s)).trans (h.mem_init_iff s)
      rel_iff := fun s t ↦ (g.rel_iff (h.toEquiv s) (h.toEquiv t)).trans (h.rel_iff s t) }
  inv g :=
    { toEquiv := g.toEquiv⁻¹
      mem_states_iff := fun s ↦ by
        have h := g.mem_states_iff (g.toEquiv⁻¹ s)
        simpa using h.symm
      fix_outside := fun s hs ↦ by
        have h := g.fix_outside s hs
        exact g.toEquiv.injective (by simpa using h.symm)
      mem_init_iff := fun s ↦ by
        have h := g.mem_init_iff (g.toEquiv⁻¹ s)
        simpa using h.symm
      rel_iff := fun s t ↦ by
        have h := g.rel_iff (g.toEquiv⁻¹ s) (g.toEquiv⁻¹ t)
        simpa using h.symm }
  mul_assoc _ _ _ := by apply StateMapping.ext; exact mul_assoc _ _ _
  one_mul _ := by apply StateMapping.ext; exact one_mul _
  mul_one _ := by apply StateMapping.ext; exact mul_one _
  inv_mul_cancel g := by apply StateMapping.ext; exact inv_mul_cancel g.toEquiv

@[simp] theorem one_apply (s : U) : ((1 : StateMapping M) : U → U) s = s := by
  change (1 : Equiv.Perm U) s = s
  rfl

@[simp] theorem mul_apply (g h : StateMapping M) (s : U) : (g * h) s = g (h s) := by
  change (g.toEquiv * h.toEquiv) s = g.toEquiv (h.toEquiv s)
  rfl

@[simp] theorem inv_toEquiv (g : StateMapping M) : g⁻¹.toEquiv = g.toEquiv⁻¹ := by rfl

@[simp] theorem inv_apply_apply (g : StateMapping M) (s : U) : g⁻¹ (g s) = s := by
  change g.toEquiv.symm (g.toEquiv s) = s
  exact g.toEquiv.symm_apply_apply s

@[simp] theorem apply_inv_apply (g : StateMapping M) (s : U) : g (g⁻¹ s) = s := by
  change g.toEquiv (g.toEquiv.symm s) = s
  exact g.toEquiv.apply_symm_apply s

/-- Construct a `StateMapping M` from a permutation of `M.states` preserving `M.init` and
`M.rel`. -/
noncomputable def ofPermStates (e : Equiv.Perm M.states)
    (hinit : ∀ s : M.states, (e s : U) ∈ M.init ↔ (s : U) ∈ M.init)
    (hrel : ∀ s t : M.states, M.rel (e s) (e t) ↔ M.rel s t) : StateMapping M := by
  classical
  refine
    { toEquiv := Equiv.Perm.ofSubtype e
      mem_states_iff := fun s ↦ ?_
      fix_outside := fun s hs ↦ Equiv.Perm.ofSubtype_apply_of_not_mem e hs
      mem_init_iff := fun s ↦ ?_
      rel_iff := fun s t ↦ ?_ }
  · by_cases hs : s ∈ M.states
    · rw [Equiv.Perm.ofSubtype_apply_of_mem e hs]
      exact ⟨fun _ ↦ hs, fun _ ↦ (e ⟨s, hs⟩).2⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem e hs]
  · by_cases hs : s ∈ M.states
    · rw [Equiv.Perm.ofSubtype_apply_of_mem e hs]
      exact hinit ⟨s, hs⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem e hs]
  · by_cases hs : s ∈ M.states
    · by_cases ht : t ∈ M.states
      · rw [Equiv.Perm.ofSubtype_apply_of_mem e hs, Equiv.Perm.ofSubtype_apply_of_mem e ht]
        exact hrel ⟨s, hs⟩ ⟨t, ht⟩
      · rw [Equiv.Perm.ofSubtype_apply_of_mem e hs, Equiv.Perm.ofSubtype_apply_of_not_mem e ht]
        exact ⟨fun h ↦ False.elim (ht (M.rel_right h)), fun h ↦ False.elim (ht (M.rel_right h))⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem e hs]
      exact ⟨fun h ↦ False.elim (hs (M.rel_left h)), fun h ↦ False.elim (hs (M.rel_left h))⟩

theorem ofPermStates_apply_of_mem (e : Equiv.Perm M.states)
    (hinit : ∀ s : M.states, (e s : U) ∈ M.init ↔ (s : U) ∈ M.init)
    (hrel : ∀ s t : M.states, M.rel (e s) (e t) ↔ M.rel s t)
    {s : U} (hs : s ∈ M.states) :
    ofPermStates e hinit hrel s = e ⟨s, hs⟩ := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem e hs

/-- Action of a state-mapping `g` on the lattice of substructures `Substructure M`. -/
def smulSubstructure (g : StateMapping M) (N : Substructure M) : Substructure M where
  states := g '' N.states
  states_subset := by
    rintro _ ⟨s, hs, rfl⟩
    exact (g.mem_states_iff s).2 (N.states_subset hs)
  edges := { p | N.rel (g⁻¹ p.1) (g⁻¹ p.2) }
  rel_subset := fun s t hr ↦ by
    have h := N.rel_subset hr
    have h' := (g.rel_iff (g⁻¹ s) (g⁻¹ t)).2 h
    simpa using h'
  rel_left := fun s t hr ↦ ⟨g⁻¹ s, N.rel_left hr, g.apply_inv_apply s⟩
  rel_right := fun s t hr ↦ ⟨g⁻¹ t, N.rel_right hr, g.apply_inv_apply t⟩
  total := fun _ ⟨s, hs, hs_eq⟩ ↦ by
    subst hs_eq
    obtain ⟨t, ht, hr⟩ := N.total hs
    exact ⟨g t, ⟨t, ht, rfl⟩, by simpa using hr⟩
  nonempty_init := fun ⟨_, s, hs, _⟩ ↦ by
    obtain ⟨s₀, hs₀M, hs₀N⟩ := N.nonempty_init ⟨s, hs⟩
    exact ⟨g s₀, (g.mem_init_iff s₀).2 hs₀M, s₀, hs₀N, rfl⟩

instance instMulActionSubstructure : MulAction (StateMapping M) (Substructure M) where
  smul := smulSubstructure
  one_smul N := by
    apply Substructure.ext
    · ext s
      change (∃ x ∈ N.states, (1 : StateMapping M) x = s) ↔ s ∈ N.states
      simp [one_apply]
    · ext ⟨s, t⟩
      change N.rel ((1 : StateMapping M)⁻¹ s) ((1 : StateMapping M)⁻¹ t) ↔ N.rel s t
      simp
  mul_smul g h N := by
    apply Substructure.ext
    · ext s
      change (∃ x ∈ N.states, (g * h) x = s) ↔ ∃ y ∈ (h '' N.states), g y = s
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨h x, ⟨x, hx, rfl⟩, (mul_apply g h x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, mul_apply g h x⟩
    · ext ⟨s, t⟩
      change N.rel ((g * h)⁻¹ s) ((g * h)⁻¹ t) ↔ N.rel (h⁻¹ (g⁻¹ s)) (h⁻¹ (g⁻¹ t))
      rw [mul_inv_rev, mul_apply, mul_apply]

@[simp] theorem smulSubstructure_states (g : StateMapping M) (N : Substructure M) :
    (g • N).states = g '' N.states := by rfl

theorem smulSubstructure_rel_iff (g : StateMapping M) (N : Substructure M) (s t : U) :
    (g • N).rel s t ↔ N.rel (g⁻¹ s) (g⁻¹ t) := by rfl

theorem smulSubstructure_rel_apply_iff (g : StateMapping M) (N : Substructure M) (s t : U) :
    (g • N).rel (g s) (g t) ↔ N.rel s t := by
  simp [smulSubstructure_rel_iff g N]

theorem smulSubstructure_mono (g : StateMapping M) {N₁ N₂ : Substructure M} (h : N₁ ≤ N₂) :
    g • N₁ ≤ g • N₂ :=
  ⟨Set.image_mono h.1, fun _ _ hr ↦ h.2 hr⟩

theorem smulSubstructure_le_iff (g : StateMapping M) (N₁ N₂ : Substructure M) :
    g • N₁ ≤ N₂ ↔ N₁ ≤ g⁻¹ • N₂ := by
  constructor
  · intro h
    have h' := smulSubstructure_mono g⁻¹ h
    simpa [inv_smul_smul] using h'
  · intro h
    have h' := smulSubstructure_mono g h
    simpa [smul_inv_smul] using h'

end StateMapping

/-! ### `G`-Closed Substructures and the Lattice `Λ_{M, G}` (Section 5.1) -/

section GClosed

variable {U : Type u} {AP : Type v} {M : KripkeStructure U AP}

/-- A substructure `N` of `M` is `G`-closed if `G` restricts to a group of state-mappings of `N`,
i.e., every `g ∈ G` preserves both `N.states` and `N.rel` (Definition, Section 5.1, L714–716). -/
structure IsGClosed (G : Subgroup (StateMapping M)) (N : Substructure M) : Prop where
  /-- Every `g ∈ G` maps `N.states` into `N.states`. -/
  states_closed : ∀ g ∈ G, ∀ ⦃s⦄, s ∈ N.states → g s ∈ N.states
  /-- Every `g ∈ G` preserves `N.rel`. -/
  rel_closed : ∀ g ∈ G, ∀ ⦃s t⦄, N.rel s t → N.rel (g s) (g t)

theorem isGClosed_iff_smul_le {G : Subgroup (StateMapping M)} {N : Substructure M} :
    IsGClosed G N ↔ ∀ g ∈ G, g • N ≤ N := by
  constructor
  · intro h g hg
    refine ⟨?_, fun s t hr ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact h.states_closed g hg hs
    · have h' := h.rel_closed g hg hr
      simpa using h'
  · intro h
    refine ⟨fun g hg s hs ↦ (h g hg).1 ⟨s, hs, rfl⟩, fun g hg s t hr ↦ ?_⟩
    exact (h g hg).2 ((StateMapping.smulSubstructure_rel_apply_iff g N s t).2 hr)

theorem isGClosed_iff_smul_eq {G : Subgroup (StateMapping M)} {N : Substructure M} :
    IsGClosed G N ↔ ∀ g ∈ G, g • N = N := by
  rw [isGClosed_iff_smul_le]
  constructor
  · intro h g hg
    apply le_antisymm (h g hg)
    have h' := StateMapping.smulSubstructure_mono g (h g⁻¹ (G.inv_mem hg))
    simpa [smul_inv_smul] using h'
  · intro h g hg
    exact (h g hg).le

/-- Characterization matching Definition 5.2 verbatim: a nonempty substructure `N` is `G`-closed
iff every `g ∈ G` restricts to a state-mapping of `N.toKripkeStructure hN`. -/
theorem isGClosed_iff_stateMapping {G : Subgroup (StateMapping M)} {N : Substructure M}
    (hN : N.states.Nonempty) :
    IsGClosed G N ↔
      ∀ g ∈ G, ∃ gN : StateMapping (N.toKripkeStructure hN), ∀ s ∈ N.states, gN s = g s := by
  constructor
  · intro h g hg
    let hst := Substructure.toKripkeStructure_states N hN
    let e : Equiv.Perm (N.toKripkeStructure hN).states :=
      { toFun := fun s ↦ ⟨g s.1,
          Eq.mpr (congrArg (fun S ↦ g s.1 ∈ S) hst)
            (h.states_closed g hg (Eq.mp (congrArg (fun S ↦ s.1 ∈ S) hst) s.2))⟩
        invFun := fun s ↦ ⟨g⁻¹ s.1,
          Eq.mpr (congrArg (fun S ↦ g⁻¹ s.1 ∈ S) hst)
            (h.states_closed g⁻¹ (G.inv_mem hg)
              (Eq.mp (congrArg (fun S ↦ s.1 ∈ S) hst) s.2))⟩
        left_inv := fun s ↦ Subtype.ext (g.inv_apply_apply s.1)
        right_inv := fun s ↦ Subtype.ext (g.apply_inv_apply s.1) }
    refine ⟨StateMapping.ofPermStates e (fun s ↦ ?_) (fun s t ↦ ?_), fun s hs ↦ ?_⟩
    · have hsN : (s : U) ∈ N.states := by
        simpa [Substructure.toKripkeStructure_states] using s.2
      simp only [Substructure.toKripkeStructure_init, Substructure.mem_init_iff]
      change (g s.1 ∈ M.init ∧ g s.1 ∈ N.states) ↔ (s.1 ∈ M.init ∧ s.1 ∈ N.states)
      rw [g.map_mem_init_iff]
      exact ⟨fun h₁ ↦ ⟨h₁.1, hsN⟩, fun h₁ ↦ ⟨h₁.1, h.states_closed g hg hsN⟩⟩
    · simp only [Substructure.toKripkeStructure_rel]
      change N.rel (g s.1) (g t.1) ↔ N.rel s.1 t.1
      exact ⟨fun hr ↦ by simpa using h.rel_closed g⁻¹ (G.inv_mem hg) hr,
        fun hr ↦ h.rel_closed g hg hr⟩
    · have hs' : s ∈ (N.toKripkeStructure hN).states := by
        simpa [Substructure.toKripkeStructure_states] using hs
      exact StateMapping.ofPermStates_apply_of_mem e _ _ hs'
  · intro h
    refine ⟨fun g hg s hs ↦ ?_, fun g hg s t hr ↦ ?_⟩
    · obtain ⟨gN, hgN⟩ := h g hg
      rw [← hgN s hs]
      have hs' : s ∈ (N.toKripkeStructure hN).states := by
        simpa [Substructure.toKripkeStructure_states] using hs
      simpa [Substructure.toKripkeStructure_states] using (gN.map_mem_states_iff s).2 hs'
    · obtain ⟨gN, hgN⟩ := h g hg
      rw [← hgN s (N.rel_left hr), ← hgN t (N.rel_right hr)]
      simpa [Substructure.toKripkeStructure_rel] using
        (gN.map_rel_iff s t).2 (by simpa [Substructure.toKripkeStructure_rel] using hr)

/-- **Lemma `lem:g-closedlattice` (join)** (Section 5.1): the join of two `G`-closed
substructures is `G`-closed. -/
theorem IsGClosed.sup {G : Subgroup (StateMapping M)} {N₁ N₂ : Substructure M}
    (h₁ : IsGClosed G N₁) (h₂ : IsGClosed G N₂) : IsGClosed G (N₁ ⊔ N₂) where
  states_closed g hg _ hs := by
    rw [Substructure.sup_states] at hs ⊢
    exact hs.elim (fun h ↦ Or.inl (h₁.states_closed g hg h))
      (fun h ↦ Or.inr (h₂.states_closed g hg h))
  rel_closed g hg _ _ hr := by
    rw [Substructure.sup_rel_iff] at hr ⊢
    exact hr.elim (fun h ↦ Or.inl (h₁.rel_closed g hg h))
      (fun h ↦ Or.inr (h₂.rel_closed g hg h))

/-- Arbitrary joins of `G`-closed substructures are `G`-closed. -/
theorem IsGClosed.sSup {G : Subgroup (StateMapping M)} {X : Set (Substructure M)}
    (hX : ∀ N ∈ X, IsGClosed G N) : IsGClosed G (sSup X) where
  states_closed g hg _ hs := by
    rw [Substructure.sSup_states, Set.mem_iUnion₂] at hs ⊢
    rcases hs with ⟨N, hN, hsN⟩
    exact ⟨N, hN, (hX N hN).states_closed g hg hsN⟩
  rel_closed g hg _ _ hr := by
    rw [Substructure.sSup_rel_iff] at hr ⊢
    rcases hr with ⟨N, hN, hrN⟩
    exact ⟨N, hN, (hX N hN).rel_closed g hg hrN⟩

/-- **Lemma `lem:g-closedlattice` (meet)** (Section 5.1): the meet of two `G`-closed
substructures is `G`-closed. -/
theorem IsGClosed.inf {G : Subgroup (StateMapping M)} {N₁ N₂ : Substructure M}
    (h₁ : IsGClosed G N₁) (h₂ : IsGClosed G N₂) : IsGClosed G (N₁ ⊓ N₂) := by
  rw [isGClosed_iff_smul_le] at h₁ h₂ ⊢
  intro g hg
  refine le_inf ?_ ?_
  · exact (StateMapping.smulSubstructure_mono g inf_le_left).trans (h₁ g hg)
  · exact (StateMapping.smulSubstructure_mono g inf_le_right).trans (h₂ g hg)

/-- Arbitrary meets of `G`-closed substructures are `G`-closed. -/
theorem IsGClosed.sInf {G : Subgroup (StateMapping M)} {X : Set (Substructure M)}
    (hX : ∀ N ∈ X, IsGClosed G N) : IsGClosed G (sInf X) := by
  rw [isGClosed_iff_smul_le]
  intro g hg
  refine le_sInf fun N hN ↦ ?_
  exact (StateMapping.smulSubstructure_mono g (sInf_le hN)).trans
    ((isGClosed_iff_smul_le.1 (hX N hN)) g hg)

theorem IsGClosed.bot (G : Subgroup (StateMapping M)) : IsGClosed G (⊥ : Substructure M) where
  states_closed _ _ _ h := by
    rw [Substructure.bot_states] at h
    exact False.elim h
  rel_closed _ _ _ _ h := False.elim (Substructure.bot_rel _ _ h)

theorem IsGClosed.top (G : Subgroup (StateMapping M)) : IsGClosed G (⊤ : Substructure M) where
  states_closed g _ s hs := by
    rw [Substructure.top_states] at hs ⊢
    exact (g.mem_states_iff s).2 hs
  rel_closed g _ s t hr := by
    rw [Substructure.top_rel_iff] at hr ⊢
    exact (g.rel_iff s t).2 hr

/-- The sublattice `Λ_{M, G}` of `G`-closed substructures of `M` (Section 5.1, L739). -/
def gClosedSublattice (M : KripkeStructure U AP) (G : Subgroup (StateMapping M)) :
    Sublattice (Substructure M) where
  carrier := { N : Substructure M | IsGClosed G N }
  supClosed' _ h₁ _ h₂ := h₁.sup h₂
  infClosed' _ h₁ _ h₂ := h₁.inf h₂

/-- The complete sublattice `Λ_{M, G}` of `G`-closed substructures of `M`. -/
def gClosedCompleteSublattice (M : KripkeStructure U AP) (G : Subgroup (StateMapping M)) :
    CompleteSublattice (Substructure M) where
  carrier := { N : Substructure M | IsGClosed G N }
  supClosed' _ h₁ _ h₂ := h₁.sup h₂
  infClosed' _ h₁ _ h₂ := h₁.inf h₂
  sSupClosed' _ hX := IsGClosed.sSup hX
  sInfClosed' _ hX := IsGClosed.sInf hX

/-- Carrier type of the lattice `Λ_{M, G}` of `G`-closed substructures of `M`
(Definition, Section 5.1, L739–740). -/
abbrev GClosedSubstructure (M : KripkeStructure U AP) (G : Subgroup (StateMapping M)) :=
  ↥(gClosedCompleteSublattice M G)

@[simp] theorem mem_gClosedCompleteSublattice_iff {G : Subgroup (StateMapping M)}
    {N : Substructure M} :
    N ∈ gClosedCompleteSublattice M G ↔ IsGClosed G N := by rfl

/-- Extract the `G`-closedness witness from an element of `GClosedSubstructure M G`. -/
theorem GClosedSubstructure.isGClosed {G : Subgroup (StateMapping M)}
    (N : GClosedSubstructure M G) : IsGClosed G N.1 :=
  N.2

/-- Construct an element of `GClosedSubstructure M G` from a `G`-closed substructure. -/
def GClosedSubstructure.mkOfIsGClosed {G : Subgroup (StateMapping M)}
    (N : Substructure M) (hN : IsGClosed G N) : GClosedSubstructure M G :=
  ⟨N, hN⟩

@[simp] theorem GClosedSubstructure.mkOfIsGClosed_val {G : Subgroup (StateMapping M)}
    (N : Substructure M) (hN : IsGClosed G N) :
    (GClosedSubstructure.mkOfIsGClosed N hN).1 = N := by rfl

@[simp] theorem GClosedSubstructure.mkOfIsGClosed_eta {G : Subgroup (StateMapping M)}
    (N : GClosedSubstructure M G) :
    GClosedSubstructure.mkOfIsGClosed N.1 N.isGClosed = N :=
  Subtype.ext (GClosedSubstructure.mkOfIsGClosed_val N.1 N.isGClosed)

@[simp] theorem GClosedSubstructure.coe_sup {G : Subgroup (StateMapping M)}
    (N₁ N₂ : GClosedSubstructure M G) :
    (N₁ ⊔ N₂ : GClosedSubstructure M G).1 = N₁.1 ⊔ N₂.1 := by rfl

@[simp] theorem GClosedSubstructure.coe_inf {G : Subgroup (StateMapping M)}
    (N₁ N₂ : GClosedSubstructure M G) :
    (N₁ ⊓ N₂ : GClosedSubstructure M G).1 = N₁.1 ⊓ N₂.1 := by rfl

theorem GClosedSubstructure.coe_sSup {G : Subgroup (StateMapping M)}
    (X : Set (GClosedSubstructure M G)) :
    (sSup X : GClosedSubstructure M G).1 = sSup (Subtype.val '' X) :=
  CompleteSublattice.coe_sSup X

theorem GClosedSubstructure.coe_sInf {G : Subgroup (StateMapping M)}
    (X : Set (GClosedSubstructure M G)) :
    (sInf X : GClosedSubstructure M G).1 = sInf (Subtype.val '' X) :=
  CompleteSublattice.coe_sInf X

@[simp] theorem GClosedSubstructure.coe_bot {G : Subgroup (StateMapping M)} :
    (⊥ : GClosedSubstructure M G).1 = ⊥ := by rfl

end GClosed

/-! ### Representative Maps and Quotient Kripke Structures (Section 5.2) -/

/-- A representative map `ϑ_G : M_S → M_S` of `M` with respect to a group `G` of state-mappings
(Definition, Section 5.2, L806–814): respects orbits, separates orbits, and is idempotent. -/
structure RepMap {U : Type u} {AP : Type v} (M : KripkeStructure U AP)
    (G : Subgroup (StateMapping M)) where
  /-- Underlying state function `ϑ_G`. -/
  toFun : U → U
  /-- Maps states of `M` to states of `M`. -/
  map_mem : ∀ ⦃s⦄, s ∈ M.states → toFun s ∈ M.states
  /-- States in the same `G`-orbit have the same representative. -/
  respects_orbits :
    ∀ ⦃s s'⦄, s ∈ M.states → s' ∈ M.states → (∃ g ∈ G, g s = s') → toFun s = toFun s'
  /-- States in distinct `G`-orbits have distinct representatives. -/
  separates_orbits :
    ∀ ⦃s s'⦄, s ∈ M.states → s' ∈ M.states → (¬ ∃ g ∈ G, g s = s') → toFun s ≠ toFun s'
  /-- Every orbit has a stable representative (`ϑ_G (ϑ_G s) = ϑ_G s`). -/
  idempotent : ∀ ⦃s⦄, s ∈ M.states → toFun (toFun s) = toFun s

namespace RepMap

variable {U : Type u} {AP : Type v} {M : KripkeStructure U AP} {G : Subgroup (StateMapping M)}

instance instFunLike : FunLike (RepMap M G) U U where
  coe ϑ := ϑ.toFun
  coe_injective ϑ₁ ϑ₂ h := by
    cases ϑ₁; cases ϑ₂; congr

theorem coe_apply (ϑ : RepMap M G) (s : U) : ϑ s = ϑ.toFun s := by rfl

theorem eq_iff_same_orbit (ϑ : RepMap M G) {s s' : U} (hs : s ∈ M.states) (hs' : s' ∈ M.states) :
    ϑ s = ϑ s' ↔ ∃ g ∈ G, g s = s' := by
  constructor
  · intro heq
    by_contra hno
    exact ϑ.separates_orbits hs hs' hno heq
  · exact ϑ.respects_orbits hs hs'

/-- Every state `s ∈ M.states` lies in the same `G`-orbit as its representative `ϑ s`. -/
theorem exists_smul_eq (ϑ : RepMap M G) {s : U} (hs : s ∈ M.states) :
    ∃ g ∈ G, g s = ϑ s :=
  (ϑ.eq_iff_same_orbit hs (ϑ.map_mem hs)).1 (ϑ.idempotent hs).symm

theorem map_smul (ϑ : RepMap M G) {g : StateMapping M} (hg : g ∈ G) {s : U} (hs : s ∈ M.states) :
    ϑ (g s) = ϑ s :=
  (ϑ.respects_orbits hs ((g.mem_states_iff s).2 hs) ⟨g, hg, rfl⟩).symm

/-- Every Kripke structure `M` and group `G` of state-mappings admits a representative map. -/
theorem exists_repMap (M : KripkeStructure U AP) (G : Subgroup (StateMapping M)) :
    Nonempty (RepMap M G) := by
  classical
  let orbit : U → Set U := fun s ↦ { t | ∃ g ∈ G, g s = t }
  have horbit_nonempty : ∀ s, (orbit s).Nonempty :=
    fun s ↦ ⟨s, 1, G.one_mem, StateMapping.one_apply s⟩
  let f : U → U := fun s ↦ (horbit_nonempty s).some
  have hf_mem_orbit : ∀ s, ∃ g ∈ G, g s = f s := fun s ↦ (horbit_nonempty s).some_mem
  have horbit_eq : ∀ {s s'}, (∃ g ∈ G, g s = s') → orbit s = orbit s' := by
    rintro s s' ⟨g, hg, rfl⟩
    ext t
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), by simp⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g, G.mul_mem hh hg, rfl⟩
  refine ⟨{
    toFun := f
    map_mem := fun s hs ↦ by
      obtain ⟨g, _, hgs⟩ := hf_mem_orbit s
      rw [← hgs]
      exact (g.mem_states_iff s).2 hs
    respects_orbits := fun s s' _ _ h ↦ by
      change (horbit_nonempty s).some = (horbit_nonempty s').some
      have heq := horbit_eq h
      grind
    separates_orbits := fun s s' _ _ hno heq ↦ by
      obtain ⟨g₁, hg₁, h₁⟩ := hf_mem_orbit s
      obtain ⟨g₂, hg₂, h₂⟩ := hf_mem_orbit s'
      apply hno
      refine ⟨g₂⁻¹ * g₁, G.mul_mem (G.inv_mem hg₂) hg₁, ?_⟩
      change g₂⁻¹ (g₁ s) = s'
      rw [h₁, heq, ← h₂, StateMapping.inv_apply_apply]
    idempotent := fun s _ ↦ by
      have heq : orbit (f s) = orbit s := (horbit_eq (hf_mem_orbit s)).symm
      change (horbit_nonempty (f s)).some = (horbit_nonempty s).some
      grind
  }⟩

end RepMap

namespace KripkeStructure

variable {U : Type u} {AP : Type v} (M : KripkeStructure U AP)
variable (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)

/-- The quotient Kripke structure `M / (G, ϑ_G)` (Definition, Section 5.2, L818–832). -/
def quotient : KripkeStructure U AP where
  states := ϑ '' M.states
  finite := M.finite.image ϑ
  nonempty := M.nonempty.image ϑ
  init := ϑ '' M.init
  init_subset := Set.image_mono M.init_subset
  init_nonempty := M.init_nonempty.image ϑ
  edges := { p | ∃ s t, M.rel s t ∧ ϑ s = p.1 ∧ ϑ t = p.2 }
  rel_left := fun _ _ ⟨s, _, hr, hs, _⟩ ↦ ⟨s, M.rel_left hr, hs⟩
  rel_right := fun _ _ ⟨_, t, hr, _, ht⟩ ↦ ⟨t, M.rel_right hr, ht⟩
  label := fun s ↦ { p | s ∈ ϑ '' M.states ∧ p ∈ M.label s }
  label_outside := fun s hs ↦ by
    ext p
    simp [hs]
  total := fun _ ⟨s, hs, hsq⟩ ↦ by
    subst hsq
    obtain ⟨t, ht, hr⟩ := M.total hs
    exact ⟨ϑ t, ⟨t, ht, rfl⟩, s, t, hr, rfl, rfl⟩

@[simp] theorem quotient_states : (M.quotient G ϑ).states = ϑ '' M.states := by rfl
@[simp] theorem quotient_init : (M.quotient G ϑ).init = ϑ '' M.init := by rfl

theorem quotient_rel_iff (q₁ q₂ : U) :
    (M.quotient G ϑ).rel q₁ q₂ ↔ ∃ s t, M.rel s t ∧ ϑ s = q₁ ∧ ϑ t = q₂ := by rfl

theorem quotient_label_of_mem {q : U} (hq : q ∈ (M.quotient G ϑ).states) :
    (M.quotient G ϑ).label q = M.label q := by
  ext p
  change (q ∈ ϑ '' M.states ∧ p ∈ M.label q) ↔ p ∈ M.label q
  have hq' : q ∈ ϑ '' M.states := by simpa [quotient_states] using hq
  simp [hq']

theorem mem_quotient_states_iff (q : U) :
    q ∈ (M.quotient G ϑ).states ↔ q ∈ M.states ∧ ϑ q = q := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨ϑ.map_mem hs, ϑ.idempotent hs⟩
  · rintro ⟨hq, hfix⟩
    exact ⟨q, hq, hfix⟩

/-- Single-step lifting of transitions from `M / (G, ϑ_G)` back to `M`. -/
theorem quotient_rel_lift {s : U} (hs : s ∈ M.states) {q' : U}
    (hrel : (M.quotient G ϑ).rel (ϑ s) q') :
    ∃ t : U, M.rel s t ∧ ϑ t = q' := by
  rcases hrel with ⟨u, v, huv, hu, hv⟩
  obtain ⟨g, hg, hgu⟩ := (ϑ.eq_iff_same_orbit (M.rel_left huv) hs).1 hu
  refine ⟨g v, ?_, ?_⟩
  · rw [← hgu]
    exact (g.rel_iff u v).2 huv
  · rw [ϑ.map_smul hg (M.rel_right huv), hv]

/-! ### Path Correspondence Theorem (Theorem `thm:path-correspondence`, Section 5.2) -/

/-- **Theorem `thm:path-correspondence`, Part 1 (fullpaths)**: the `ϑ_G`-image of any fullpath
in `M` is a fullpath in `M / (G, ϑ_G)`. -/
theorem path_correspondence_forward {π : ℕ → U} (hπ : M.IsFullpath π) :
    (M.quotient G ϑ).IsFullpath (fun i ↦ ϑ (π i)) := by
  rw [isFullpath_iff]
  intro i
  exact ⟨π i, π (i + 1), hπ.step i, rfl, rfl⟩

/-- **Theorem `thm:path-correspondence`, Part 2 (fullpaths)**: every fullpath in `M / (G, ϑ_G)`
lifts to a fullpath in `M` from any chosen starting state `s₀'` in the initial orbit. -/
theorem path_correspondence_backward {πbar : ℕ → U} (hπ : (M.quotient G ϑ).IsFullpath πbar)
    {s₀' : U} (hs₀ : s₀' ∈ M.states) (hstart : ϑ s₀' = πbar 0) :
    ∃ π' : ℕ → U, M.IsFullpath π' ∧ π' 0 = s₀' ∧ ∀ i : ℕ, ϑ (π' i) = πbar i := by
  classical
  let liftAux : ∀ n : ℕ, { s : U // s ∈ M.states ∧ ϑ s = πbar n } :=
    Nat.rec ⟨s₀', hs₀, hstart⟩ fun n prev ↦
      have hrel : (M.quotient G ϑ).rel (ϑ prev.1) (πbar (n + 1)) := by
        rw [prev.2.2]
        exact hπ.step n
      let ex := M.quotient_rel_lift G ϑ prev.2.1 hrel
      ⟨ex.choose, M.rel_right ex.choose_spec.1, ex.choose_spec.2⟩
  refine ⟨fun n ↦ (liftAux n).1, ?_, rfl, fun n ↦ (liftAux n).2.2⟩
  rw [isFullpath_iff]
  intro n
  dsimp only [liftAux]
  exact (M.quotient_rel_lift G ϑ (liftAux n).2.1
    (by rw [(liftAux n).2.2]; exact hπ.step n)).choose_spec.1

/-- **Theorem `thm:path-correspondence`, Part 1 (finite paths)**: the `ϑ_G`-image of any finite
path in `M` is a finite path in `M / (G, ϑ_G)`. -/
theorem finite_path_correspondence_forward {π : List U} (hπ : M.IsPath π) :
    (M.quotient G ϑ).IsPath (π.map ϑ) := by
  rw [isPath_iff] at hπ ⊢
  rcases hπ with ⟨hne, hmem, hstep⟩
  refine ⟨by simp [hne], ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨s, hs, rfl⟩
    exact ⟨s, hmem s hs, rfl⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ⟨π[i]'(by omega), π[i + 1]'hi, hstep i hi, rfl, rfl⟩

/-- **Theorem `thm:path-correspondence`, Part 2 (finite paths)**: every finite path in
`M / (G, ϑ_G)` lifts to a finite path in `M` from any starting state `s₀'` in the initial orbit. -/
theorem finite_path_correspondence_backward {πbar : List U} (hπ : (M.quotient G ϑ).IsPath πbar)
    {s₀' : U} (hs₀ : s₀' ∈ M.states)
    (hstart : ϑ s₀' = πbar.head hπ.ne_nil) :
    ∃ π' : List U, ∃ hne : π' ≠ [],
      M.IsPath π' ∧ π'.head hne = s₀' ∧ π'.map ϑ = πbar := by
  induction πbar generalizing s₀' with
  | nil => exact False.elim (hπ.ne_nil rfl)
  | cons q₀ qs ih =>
      cases qs with
      | nil =>
          refine ⟨[s₀'], List.cons_ne_nil _ _, ?_, rfl, ?_⟩
          · rw [isPath_iff]
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · intro s hs
              simp only [List.mem_singleton] at hs
              exact hs ▸ hs₀
            · intro i hi
              simp at hi
          · simp only [List.head_cons] at hstart
            simp [hstart]
      | cons q₁ qs' =>
          simp only [List.head_cons] at hstart
          have hrel0 : (M.quotient G ϑ).rel (ϑ s₀') q₁ := by
            rw [hstart]
            exact hπ.step 0 (by simp)
          obtain ⟨s₁', hs₀₁, hs₁_eq⟩ := M.quotient_rel_lift G ϑ hs₀ hrel0
          have htail : (M.quotient G ϑ).IsPath (q₁ :: qs') := by
            rw [isPath_iff]
            refine ⟨List.cons_ne_nil _ _,
              fun q hq ↦ hπ.mem_states (List.mem_cons_of_mem q₀ hq),
              fun i hi ↦ hπ.step (i + 1) (by simpa using hi)⟩
          obtain ⟨rest, hrest_ne, hrest_path, hrest_head, hrest_map⟩ :=
            ih htail (M.rel_right hs₀₁) hs₁_eq
          refine ⟨s₀' :: rest, List.cons_ne_nil _ _, ?_, rfl, ?_⟩
          · rw [isPath_iff]
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs_rest
              · exact hs₀
              · exact hrest_path.mem_states hs_rest
            · intro i hi
              cases i with
              | zero =>
                  have h0 : rest[0]'(List.length_pos_of_ne_nil hrest_ne) = s₁' := by
                    simpa [List.head_eq_getElem_zero] using hrest_head
                  simpa [h0] using hs₀₁
              | succ j =>
                  exact hrest_path.step j (by simpa using hi)
          · simp [hstart, hrest_map]

end KripkeStructure

end Papers.arxiv_2204_11376
