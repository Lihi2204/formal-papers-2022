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

public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Hom.Lattice
public import Papers.arxiv_2204_11376.Symmetry

import Mathlib.Order.GaloisConnection.Basic

/-!
# Galois Connection and G-Maximal Lattice Correspondence

Formalization of the second part of Section 5.2 of Paul Attie and William Cocke,
*Model Repair via Symmetry* (`arXiv:2204.11376`): the quotient map `Φ : Λ_{M, G} → Λ_{M̄}`,
Lemma `lem:closed_are_surjective`, join preservation (L877), `G`-maximal substructures,
Lemmas `lem:G-maximal_join` and `lem:G-maximal_meet`, the sublattice `Λ_{M, G-max}` of `Λ_M`,
and Theorem `thm:correspondence` (`G`-Maximal Lattice Correspondence).

## Main definitions

- `Papers.arxiv_2204_11376.quotientMap`: The quotient map `N ↦ N / (G, ϑ_G)` from
  `GClosedSubstructure M G` to `Substructure (M.quotient G ϑ)`.
- `Papers.arxiv_2204_11376.liftSubstructure`: The upper adjoint lifting a substructure of
  `M / (G, ϑ_G)` to the largest `G`-closed substructure of `M` mapping into it.
- `Papers.arxiv_2204_11376.IsGMaximal` and
  `Papers.arxiv_2204_11376.GMaximalSubstructure`: `G`-maximal substructures and the
  sublattice `Λ_{M, G-max}` of `Λ_M`.

## Main results

- `Papers.arxiv_2204_11376.quotientMapLiftGaloisInsertion`: The quotient and
  lifting maps form a Galois insertion (monotone Galois connection with right inverse).
- `Papers.arxiv_2204_11376.quotientMap_surjective`: Lemma `lem:closed_are_surjective`.
- `Papers.arxiv_2204_11376.quotientMap_sup`: The quotient map preserves joins (L877).
- `Papers.arxiv_2204_11376.IsGMaximal.sup` and `Papers.arxiv_2204_11376.IsGMaximal.inf`:
  Lemmas `lem:G-maximal_join` and `lem:G-maximal_meet`.
- `Papers.arxiv_2204_11376.gMaximalOrderIso`: Theorem `thm:correspondence` (`G`-Maximal
  Lattice Correspondence), establishing a complete-lattice isomorphism
  `Λ_{M, G-max} ≃o Λ_{M / (G, ϑ_G)}`.
-/

public section

namespace Papers.arxiv_2204_11376

universe u v

variable {U : Type u} {AP : Type v} {M : KripkeStructure U AP}
variable (G : Subgroup (StateMapping M)) (ϑ : RepMap M G)

/-! ### Quotient Map and Lifting Adjunction -/

/-- The quotient map `N ↦ N / (G, ϑ_G)` from `G`-closed substructures of `M` to substructures
of `M / (G, ϑ_G)` (Section 5.2, L861). -/
def quotientMap (N : GClosedSubstructure M G) : Substructure (M.quotient G ϑ) where
  states := ϑ '' N.1.states
  states_subset := by
    rw [KripkeStructure.quotient_states]
    exact Set.image_mono N.1.states_subset
  edges := { p | ∃ s t, N.1.rel s t ∧ ϑ s = p.1 ∧ ϑ t = p.2 }
  rel_subset := fun _ _ ⟨s, t, hr, hs, ht⟩ ↦ by
    rw [KripkeStructure.quotient_rel_iff]
    exact ⟨s, t, N.1.rel_subset hr, hs, ht⟩
  rel_left := fun _ _ ⟨s, _, hr, hs, _⟩ ↦ ⟨s, N.1.rel_left hr, hs⟩
  rel_right := fun _ _ ⟨_, t, hr, _, ht⟩ ↦ ⟨t, N.1.rel_right hr, ht⟩
  total := fun _ ⟨s, hs, hsq⟩ ↦ by
    subst hsq
    obtain ⟨t, ht, hr⟩ := N.1.total hs
    exact ⟨ϑ t, ⟨t, ht, rfl⟩, s, t, hr, rfl, rfl⟩
  nonempty_init := fun ⟨_, s, hs, _⟩ ↦ by
    obtain ⟨s₀, hs₀M, hs₀N⟩ := N.1.nonempty_init ⟨s, hs⟩
    refine ⟨ϑ s₀, ?_, ⟨s₀, hs₀N, rfl⟩⟩
    rw [KripkeStructure.quotient_init]
    exact ⟨s₀, hs₀M, rfl⟩

@[simp] theorem quotientMap_states (N : GClosedSubstructure M G) :
    (quotientMap G ϑ N).states = ϑ '' N.1.states := by rfl

theorem quotientMap_rel_iff (N : GClosedSubstructure M G) (q₁ q₂ : U) :
    (quotientMap G ϑ N).rel q₁ q₂ ↔ ∃ s t, N.1.rel s t ∧ ϑ s = q₁ ∧ ϑ t = q₂ := by rfl

theorem quotientMap_init (N : GClosedSubstructure M G) :
    (quotientMap G ϑ N).init = ϑ '' N.1.init := by
  ext q
  simp only [Substructure.mem_init_iff, KripkeStructure.quotient_init, quotientMap_states,
    Set.mem_image]
  constructor
  · rintro ⟨⟨s₀, hs₀M, rfl⟩, ⟨s, hsN, hseq⟩⟩
    obtain ⟨g, hg, hgs⟩ := (ϑ.eq_iff_same_orbit (N.1.states_subset hsN) (M.init_subset hs₀M)).1 hseq
    refine ⟨s₀, ⟨hs₀M, ?_⟩, rfl⟩
    rw [← hgs]
    exact N.isGClosed.states_closed g hg hsN
  · rintro ⟨s₀, ⟨hs₀M, hs₀N⟩, rfl⟩
    exact ⟨⟨s₀, hs₀M, rfl⟩, ⟨s₀, hs₀N, rfl⟩⟩

theorem quotientMap_states_nonempty_iff (N : GClosedSubstructure M G) :
    (quotientMap G ϑ N).states.Nonempty ↔ N.1.states.Nonempty := by
  rw [quotientMap_states]
  exact ⟨fun ⟨_, s, hs, _⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨ϑ s, s, hs, rfl⟩⟩

theorem mem_quotientMap_states_iff {N : GClosedSubstructure M G} {s : U} (hs : s ∈ M.states) :
    ϑ s ∈ (quotientMap G ϑ N).states ↔ s ∈ N.1.states := by
  rw [quotientMap_states]
  constructor
  · rintro ⟨t, ht, hteq⟩
    obtain ⟨g, hg, hgt⟩ := (ϑ.eq_iff_same_orbit (N.1.states_subset ht) hs).1 hteq
    rw [← hgt]
    exact N.isGClosed.states_closed g hg ht
  · intro hsN
    exact ⟨s, hsN, rfl⟩

/-- The lifting map `Γ : Λ_{M̄} → Λ_{M, G}` sending a substructure `Q` of `M / (G, ϑ_G)` to the
largest `G`-closed substructure of `M` whose quotient is contained in `Q`. -/
def liftSubstructure (Q : Substructure (M.quotient G ϑ)) : GClosedSubstructure M G :=
  GClosedSubstructure.mkOfIsGClosed
    { states := { s | s ∈ M.states ∧ ϑ s ∈ Q.states }
      states_subset := fun _ hs ↦ hs.1
      edges := { p | M.rel p.1 p.2 ∧ Q.rel (ϑ p.1) (ϑ p.2) }
      rel_subset := fun _ _ hr ↦ hr.1
      rel_left := fun _ _ hr ↦ ⟨M.rel_left hr.1, Q.rel_left hr.2⟩
      rel_right := fun _ _ hr ↦ ⟨M.rel_right hr.1, Q.rel_right hr.2⟩
      total := fun s ⟨hsM, hsQ⟩ ↦ by
        obtain ⟨q', hq'Q, hrelQ⟩ := Q.total hsQ
        obtain ⟨t, hrelM, ht_eq⟩ := M.quotient_rel_lift G ϑ hsM (Q.rel_subset hrelQ)
        exact ⟨t, ⟨M.rel_right hrelM, ht_eq ▸ hq'Q⟩, hrelM, ht_eq ▸ hrelQ⟩
      nonempty_init := fun ⟨s, _, hsQ⟩ ↦ by
        obtain ⟨q₀, hq₀init, hq₀Q⟩ := Q.nonempty_init ⟨ϑ s, hsQ⟩
        rw [KripkeStructure.quotient_init] at hq₀init
        rcases hq₀init with ⟨s₀, hs₀M, rfl⟩
        exact ⟨s₀, hs₀M, M.init_subset hs₀M, hq₀Q⟩ }
    { states_closed := fun g hg s ⟨hsM, hsQ⟩ ↦
        ⟨(g.mem_states_iff s).2 hsM, by rwa [ϑ.map_smul hg hsM]⟩
      rel_closed := fun g hg s t ⟨hrelM, hrelQ⟩ ↦
        ⟨(g.rel_iff s t).2 hrelM, by
          rw [ϑ.map_smul hg (M.rel_left hrelM), ϑ.map_smul hg (M.rel_right hrelM)]
          exact hrelQ⟩ }

@[simp] theorem liftSubstructure_states (Q : Substructure (M.quotient G ϑ)) :
    (liftSubstructure G ϑ Q).1.states = { s | s ∈ M.states ∧ ϑ s ∈ Q.states } := by
  have _ := Q.states
  rw [liftSubstructure, GClosedSubstructure.mkOfIsGClosed_val]

theorem liftSubstructure_rel_iff (Q : Substructure (M.quotient G ϑ)) (s t : U) :
    (liftSubstructure G ϑ Q).1.rel s t ↔ M.rel s t ∧ Q.rel (ϑ s) (ϑ t) := by
  have _ := Q.states
  rw [liftSubstructure, GClosedSubstructure.mkOfIsGClosed_val]
  rfl

/-- Right-inverse identity `(liftSubstructure G ϑ Q) / (G, ϑ_G) = Q`. -/
theorem quotientMap_liftSubstructure (Q : Substructure (M.quotient G ϑ)) :
    quotientMap G ϑ (liftSubstructure G ϑ Q) = Q := by
  apply Substructure.ext
  · ext q
    rw [quotientMap_states]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [liftSubstructure_states] at hs
      exact hs.2
    · intro hqQ
      have hqM : q ∈ (M.quotient G ϑ).states := Q.states_subset hqQ
      have ⟨hq_mem, hq_fix⟩ := (M.mem_quotient_states_iff G ϑ q).1 hqM
      refine ⟨q, ?_, hq_fix⟩
      rw [liftSubstructure_states]
      exact ⟨hq_mem, hq_fix.symm ▸ hqQ⟩
  · ext ⟨q₁, q₂⟩
    simp only [Substructure.mem_edges_iff, quotientMap_rel_iff]
    constructor
    · rintro ⟨s, t, hrel, rfl, rfl⟩
      exact ((liftSubstructure_rel_iff G ϑ Q s t).1 hrel).2
    · intro hrelQ
      have hM : (M.quotient G ϑ).rel q₁ q₂ := Q.rel_subset hrelQ
      rw [KripkeStructure.quotient_rel_iff] at hM
      obtain ⟨s, t, hrelM, hs, ht⟩ := hM
      refine ⟨s, t, ?_, hs, ht⟩
      rw [liftSubstructure_rel_iff]
      exact ⟨hrelM, hs.symm ▸ ht.symm ▸ hrelQ⟩

/-- **Lemma `lem:closed_are_surjective`** (Section 5.2): for every substructure `N` of
`M / (G, ϑ_G)`, there exists a `G`-closed substructure `N'` of `M` with
`N' / (G, ϑ_G) = N`. -/
theorem quotientMap_surjective : Function.Surjective (quotientMap G ϑ) :=
  fun Q ↦ ⟨liftSubstructure G ϑ Q, quotientMap_liftSubstructure G ϑ Q⟩

/-- Monotone Galois connection between `Λ_{M, G}` and `Λ_{M / (G, ϑ_G)}`:
`N / (G, ϑ_G) ≤ Q ↔ N ≤ liftSubstructure G ϑ Q`. -/
theorem galoisConnection_quotientMap_liftSubstructure :
    GaloisConnection (quotientMap G ϑ) (liftSubstructure G ϑ) := by
  intro N Q
  constructor
  · intro hle
    change N.1 ≤ (liftSubstructure G ϑ Q).1
    rw [Substructure.le_iff] at hle ⊢
    refine ⟨fun s hsN ↦ ?_, fun s t hrelN ↦ ?_⟩
    · rw [liftSubstructure_states]
      exact ⟨N.1.states_subset hsN, hle.1 (by rw [quotientMap_states]; exact ⟨s, hsN, rfl⟩)⟩
    · rw [liftSubstructure_rel_iff]
      exact ⟨N.1.rel_subset hrelN,
        hle.2 ((quotientMap_rel_iff G ϑ N _ _).2 ⟨s, t, hrelN, rfl, rfl⟩)⟩
  · intro hle
    change N.1 ≤ (liftSubstructure G ϑ Q).1 at hle
    rw [Substructure.le_iff] at hle ⊢
    refine ⟨fun q hq ↦ ?_, fun q₁ q₂ hrel ↦ ?_⟩
    · rw [quotientMap_states] at hq
      rcases hq with ⟨s, hsN, rfl⟩
      have hsL := hle.1 hsN
      rw [liftSubstructure_states] at hsL
      exact hsL.2
    · rw [quotientMap_rel_iff] at hrel
      rcases hrel with ⟨s, t, hrelN, rfl, rfl⟩
      exact ((liftSubstructure_rel_iff G ϑ Q s t).1 (hle.2 hrelN)).2

/-- Galois insertion between `Λ_{M, G}` and `Λ_{M / (G, ϑ_G)}`. -/
def quotientMapLiftGaloisInsertion :
    GaloisInsertion (quotientMap G ϑ) (liftSubstructure G ϑ) :=
  GaloisInsertion.monotoneIntro
    (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_u
    (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_l
    (galoisConnection_quotientMap_liftSubstructure G ϑ).le_u_l
    (quotientMap_liftSubstructure G ϑ)

/-- **Lemma (Quotient map respects join, Section 5.2, L877–889)**: for `N, N' ∈ Λ_{M, G}`,
`(N ⊔ N') / (G, ϑ_G) = N / (G, ϑ_G) ⊔ N' / (G, ϑ_G)`. -/
theorem quotientMap_sup (N₁ N₂ : GClosedSubstructure M G) :
    quotientMap G ϑ (N₁ ⊔ N₂) = quotientMap G ϑ N₁ ⊔ quotientMap G ϑ N₂ :=
  (galoisConnection_quotientMap_liftSubstructure G ϑ).l_sup

/-- The quotient map preserves arbitrary joins. -/
theorem quotientMap_sSup (X : Set (GClosedSubstructure M G)) :
    quotientMap G ϑ (sSup X) = sSup (quotientMap G ϑ '' X) := by
  rw [sSup_image]
  exact (galoisConnection_quotientMap_liftSubstructure G ϑ).l_sSup

/-- The quotient map bundled as a join-semilattice homomorphism (`SupHom`). -/
def quotientMapSupHom : SupHom (GClosedSubstructure M G) (Substructure (M.quotient G ϑ)) where
  toFun := quotientMap G ϑ
  map_sup' := quotientMap_sup G ϑ

/-- The lifting map preserves binary joins (in addition to all meets). -/
theorem liftSubstructure_sup (Q₁ Q₂ : Substructure (M.quotient G ϑ)) :
    liftSubstructure G ϑ (Q₁ ⊔ Q₂) = liftSubstructure G ϑ Q₁ ⊔ liftSubstructure G ϑ Q₂ := by
  apply Subtype.ext
  apply Substructure.ext
  · ext s
    simp only [liftSubstructure_states, GClosedSubstructure.coe_sup, Substructure.sup_states,
      Set.mem_ofPred_eq, Set.mem_union]
    exact and_or_left
  · ext ⟨s, t⟩
    simp only [Substructure.mem_edges_iff, liftSubstructure_rel_iff, GClosedSubstructure.coe_sup,
      Substructure.sup_rel_iff]
    exact and_or_left

/-- The lifting map preserves arbitrary joins. -/
theorem liftSubstructure_sSup (X : Set (Substructure (M.quotient G ϑ))) :
    liftSubstructure G ϑ (sSup X) = sSup (liftSubstructure G ϑ '' X) := by
  apply Subtype.ext
  apply Substructure.ext
  · ext s
    simp only [liftSubstructure_states, Substructure.sSup_states, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, GClosedSubstructure.coe_sSup, Set.mem_image,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨hsM, Q, hQ, hQs⟩ ↦ ⟨Q, hQ, hsM, hQs⟩,
      fun ⟨Q, hQ, hsM, hQs⟩ ↦ ⟨hsM, Q, hQ, hQs⟩⟩
  · ext ⟨s, t⟩
    simp only [Substructure.mem_edges_iff]
    rw [liftSubstructure_rel_iff, Substructure.sSup_rel_iff, GClosedSubstructure.coe_sSup,
      Substructure.sSup_rel_iff]
    simp only [Set.mem_image, exists_exists_and_eq_and, liftSubstructure_rel_iff]
    exact ⟨fun ⟨hM, Q, hQ, hQr⟩ ↦ ⟨Q, hQ, hM, hQr⟩,
      fun ⟨Q, hQ, hM, hQr⟩ ↦ ⟨hM, Q, hQ, hQr⟩⟩

/-- The lifting map preserves binary meets (automatic from the Galois connection). -/
theorem liftSubstructure_inf (Q₁ Q₂ : Substructure (M.quotient G ϑ)) :
    liftSubstructure G ϑ (Q₁ ⊓ Q₂) = liftSubstructure G ϑ Q₁ ⊓ liftSubstructure G ϑ Q₂ :=
  (galoisConnection_quotientMap_liftSubstructure G ϑ).u_inf

/-- The lifting map preserves arbitrary meets (automatic from the Galois connection). -/
theorem liftSubstructure_sInf (X : Set (Substructure (M.quotient G ϑ))) :
    liftSubstructure G ϑ (sInf X) = sInf (liftSubstructure G ϑ '' X) := by
  rw [sInf_image]
  exact (galoisConnection_quotientMap_liftSubstructure G ϑ).u_sInf

/-! ### `G`-Maximal Substructures and Theorem `thm:correspondence` -/

/-- A `G`-closed substructure `N` of `M` is `G`-maximal iff it equals the join of all `G`-closed
substructures `N'` whose quotient is contained in `N / (G, ϑ_G)`
(Definition, Section 5.2, L905–911). -/
def IsGMaximal (N : GClosedSubstructure M G) : Prop :=
  N = sSup { N' : GClosedSubstructure M G | quotientMap G ϑ N' ≤ quotientMap G ϑ N }

/-- Characterization of `G`-maximality as being a fixed point of the closure operator
`liftSubstructure G ϑ ∘ quotientMap G ϑ`. -/
theorem isGMaximal_iff_eq_lift {N : GClosedSubstructure M G} :
    IsGMaximal G ϑ N ↔ N = liftSubstructure G ϑ (quotientMap G ϑ N) := by
  have hsup :
      sSup { N' : GClosedSubstructure M G | quotientMap G ϑ N' ≤ quotientMap G ϑ N } =
        liftSubstructure G ϑ (quotientMap G ϑ N) := by
    apply le_antisymm
    · refine sSup_le fun N' hN' ↦ ?_
      exact (galoisConnection_quotientMap_liftSubstructure G ϑ N' (quotientMap G ϑ N)).1 hN'
    · refine le_sSup ?_
      change quotientMap G ϑ (liftSubstructure G ϑ (quotientMap G ϑ N)) ≤ quotientMap G ϑ N
      rw [quotientMap_liftSubstructure]
  rw [IsGMaximal, hsup]

/-- Every lifted substructure `liftSubstructure G ϑ Q` is `G`-maximal. -/
theorem isGMaximal_liftSubstructure (Q : Substructure (M.quotient G ϑ)) :
    IsGMaximal G ϑ (liftSubstructure G ϑ Q) := by
  rw [isGMaximal_iff_eq_lift, quotientMap_liftSubstructure G ϑ Q]

/-- **Lemma `lem:G-maximal_join`** (Section 5.2): the join of two `G`-maximal substructures is
`G`-maximal. -/
theorem IsGMaximal.sup {N₁ N₂ : GClosedSubstructure M G}
    (h₁ : IsGMaximal G ϑ N₁) (h₂ : IsGMaximal G ϑ N₂) :
    IsGMaximal G ϑ (N₁ ⊔ N₂) := by
  rw [isGMaximal_iff_eq_lift] at h₁ h₂ ⊢
  rw [quotientMap_sup, liftSubstructure_sup, ← h₁, ← h₂]

/-- Arbitrary joins of `G`-maximal substructures are `G`-maximal. -/
theorem IsGMaximal.sSup {X : Set (GClosedSubstructure M G)}
    (hX : ∀ N ∈ X, IsGMaximal G ϑ N) :
    IsGMaximal G ϑ (sSup X) := by
  rw [isGMaximal_iff_eq_lift, quotientMap_sSup, liftSubstructure_sSup]
  congr 1
  ext K
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · intro hK
    exact ⟨K, hK, ((isGMaximal_iff_eq_lift G ϑ).1 (hX K hK)).symm⟩
  · rintro ⟨N, hN, rfl⟩
    rwa [← (isGMaximal_iff_eq_lift G ϑ).1 (hX N hN)]

/-- **Lemma `lem:G-maximal_meet`** (Section 5.2): the meet of two `G`-maximal substructures is
`G`-maximal. -/
theorem IsGMaximal.inf {N₁ N₂ : GClosedSubstructure M G}
    (h₁ : IsGMaximal G ϑ N₁) (h₂ : IsGMaximal G ϑ N₂) :
    IsGMaximal G ϑ (N₁ ⊓ N₂) := by
  rw [isGMaximal_iff_eq_lift] at h₁ h₂ ⊢
  apply le_antisymm
  · exact (galoisConnection_quotientMap_liftSubstructure G ϑ).le_u_l _
  · refine le_inf ?_ ?_
    · calc
        liftSubstructure G ϑ (quotientMap G ϑ (N₁ ⊓ N₂))
            ≤ liftSubstructure G ϑ (quotientMap G ϑ N₁) :=
              (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_u
                ((galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_l inf_le_left)
        _ = N₁ := h₁.symm
    · calc
        liftSubstructure G ϑ (quotientMap G ϑ (N₁ ⊓ N₂))
            ≤ liftSubstructure G ϑ (quotientMap G ϑ N₂) :=
              (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_u
                ((galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_l inf_le_right)
        _ = N₂ := h₂.symm

/-- Arbitrary meets of `G`-maximal substructures are `G`-maximal. -/
theorem IsGMaximal.sInf {X : Set (GClosedSubstructure M G)}
    (hX : ∀ N ∈ X, IsGMaximal G ϑ N) :
    IsGMaximal G ϑ (InfSet.sInf X) := by
  rw [isGMaximal_iff_eq_lift]
  apply le_antisymm
  · exact (galoisConnection_quotientMap_liftSubstructure G ϑ).le_u_l _
  · refine le_sInf fun N hN ↦ ?_
    calc
      liftSubstructure G ϑ (quotientMap G ϑ (InfSet.sInf X))
          ≤ liftSubstructure G ϑ (quotientMap G ϑ N) :=
            (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_u
              ((galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_l (sInf_le hN))
      _ = N := ((isGMaximal_iff_eq_lift G ϑ).1 (hX N hN)).symm

/-- Predicate for a substructure `N : Substructure M` to be `G`-maximal (i.e. `G`-closed and
`G`-maximal in `Λ_{M, G}`). -/
def IsGMaximalSubstructure (N : Substructure M) : Prop :=
  ∃ hN : IsGClosed G N, IsGMaximal G ϑ (GClosedSubstructure.mkOfIsGClosed N hN)

private theorem isGMaximalSubstructure_sup {N₁ N₂ : Substructure M}
    (h₁ : IsGMaximalSubstructure G ϑ N₁) (h₂ : IsGMaximalSubstructure G ϑ N₂) :
    IsGMaximalSubstructure G ϑ (N₁ ⊔ N₂) := by
  rcases h₁ with ⟨hc₁, hm₁⟩
  rcases h₂ with ⟨hc₂, hm₂⟩
  refine ⟨hc₁.sup hc₂, ?_⟩
  have heq : GClosedSubstructure.mkOfIsGClosed (N₁ ⊔ N₂) (hc₁.sup hc₂) =
      GClosedSubstructure.mkOfIsGClosed N₁ hc₁ ⊔ GClosedSubstructure.mkOfIsGClosed N₂ hc₂ := by
    apply Subtype.ext
    simp
  rw [heq]
  exact hm₁.sup G ϑ hm₂

private theorem isGMaximalSubstructure_inf {N₁ N₂ : Substructure M}
    (h₁ : IsGMaximalSubstructure G ϑ N₁) (h₂ : IsGMaximalSubstructure G ϑ N₂) :
    IsGMaximalSubstructure G ϑ (N₁ ⊓ N₂) := by
  rcases h₁ with ⟨hc₁, hm₁⟩
  rcases h₂ with ⟨hc₂, hm₂⟩
  refine ⟨hc₁.inf hc₂, ?_⟩
  have heq : GClosedSubstructure.mkOfIsGClosed (N₁ ⊓ N₂) (hc₁.inf hc₂) =
      GClosedSubstructure.mkOfIsGClosed N₁ hc₁ ⊓ GClosedSubstructure.mkOfIsGClosed N₂ hc₂ := by
    apply Subtype.ext
    simp
  rw [heq]
  exact hm₁.inf G ϑ hm₂

/-- The sublattice `Λ_{M, G-max}` of `G`-maximal substructures inside `Λ_M`
(Definition, Section 5.2, L931–933). -/
def gMaximalSublattice (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (ϑ : RepMap M G) : Sublattice (Substructure M) where
  carrier := { N : Substructure M | IsGMaximalSubstructure G ϑ N }
  supClosed' := fun _ h₁ _ h₂ ↦ isGMaximalSubstructure_sup G ϑ h₁ h₂
  infClosed' := fun _ h₁ _ h₂ ↦ isGMaximalSubstructure_inf G ϑ h₁ h₂

/-- The complete sublattice `Λ_{M, G-max}` of `G`-maximal substructures inside `Λ_M`. -/
def gMaximalCompleteSublattice (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (ϑ : RepMap M G) : CompleteSublattice (Substructure M) where
  carrier := { N : Substructure M | IsGMaximalSubstructure G ϑ N }
  supClosed' := fun _ h₁ _ h₂ ↦ isGMaximalSubstructure_sup G ϑ h₁ h₂
  infClosed' := fun _ h₁ _ h₂ ↦ isGMaximalSubstructure_inf G ϑ h₁ h₂
  sSupClosed' := fun X hX ↦ by
    have hclosed : ∀ N ∈ X, IsGClosed G N := fun N hN ↦ (hX hN).1
    have hX' : IsGClosed G (sSup X) := IsGClosed.sSup hclosed
    refine ⟨hX', ?_⟩
    let Y : Set (GClosedSubstructure M G) := { K | K.1 ∈ X }
    have hY_max : ∀ K ∈ Y, IsGMaximal G ϑ K := fun K hK ↦ by
      obtain ⟨_, hm⟩ := hX hK
      simpa [GClosedSubstructure.mkOfIsGClosed_eta] using hm
    have hval : (sSup Y : GClosedSubstructure M G).1 = sSup X := by
      rw [GClosedSubstructure.coe_sSup]
      congr 1
      ext N
      exact ⟨fun ⟨K, hK, hEq⟩ ↦ hEq ▸ hK,
        fun hN ↦ ⟨GClosedSubstructure.mkOfIsGClosed N (hclosed N hN),
          by simpa [Y] using hN, GClosedSubstructure.mkOfIsGClosed_val _ _⟩⟩
    have hsub : GClosedSubstructure.mkOfIsGClosed (sSup X) hX' = sSup Y :=
      Subtype.ext (by rw [GClosedSubstructure.mkOfIsGClosed_val, hval])
    rw [hsub]
    exact IsGMaximal.sSup G ϑ hY_max
  sInfClosed' := fun X hX ↦ by
    have hclosed : ∀ N ∈ X, IsGClosed G N := fun N hN ↦ (hX hN).1
    have hX' : IsGClosed G (sInf X) := IsGClosed.sInf hclosed
    refine ⟨hX', ?_⟩
    let Y : Set (GClosedSubstructure M G) := { K | K.1 ∈ X }
    have hY_max : ∀ K ∈ Y, IsGMaximal G ϑ K := fun K hK ↦ by
      obtain ⟨_, hm⟩ := hX hK
      simpa [GClosedSubstructure.mkOfIsGClosed_eta] using hm
    have hval : (sInf Y : GClosedSubstructure M G).1 = sInf X := by
      rw [GClosedSubstructure.coe_sInf]
      congr 1
      ext N
      exact ⟨fun ⟨K, hK, hEq⟩ ↦ hEq ▸ hK,
        fun hN ↦ ⟨GClosedSubstructure.mkOfIsGClosed N (hclosed N hN),
          by simpa [Y] using hN, GClosedSubstructure.mkOfIsGClosed_val _ _⟩⟩
    have hsub : GClosedSubstructure.mkOfIsGClosed (sInf X) hX' = sInf Y :=
      Subtype.ext (by rw [GClosedSubstructure.mkOfIsGClosed_val, hval])
    rw [hsub]
    exact IsGMaximal.sInf G ϑ hY_max

/-- Carrier type of the lattice `Λ_{M, G-max}` of `G`-maximal substructures of `M`
(Definition, Section 5.2, L931–933). -/
abbrev GMaximalSubstructure (M : KripkeStructure U AP) (G : Subgroup (StateMapping M))
    (ϑ : RepMap M G) :=
  ↥(gMaximalCompleteSublattice M G ϑ)

@[simp] theorem mem_gMaximalCompleteSublattice_iff {N : Substructure M} :
    N ∈ gMaximalCompleteSublattice M G ϑ ↔ IsGMaximalSubstructure G ϑ N := by rfl

/-- View a `G`-maximal substructure as an element of `GClosedSubstructure M G`. -/
def GMaximalSubstructure.toGClosed {G : Subgroup (StateMapping M)} {ϑ : RepMap M G}
    (N : GMaximalSubstructure M G ϑ) : GClosedSubstructure M G :=
  GClosedSubstructure.mkOfIsGClosed N.1 ((mem_gMaximalCompleteSublattice_iff G ϑ).1 N.2).1

theorem GMaximalSubstructure.isGMaximal {G : Subgroup (StateMapping M)} {ϑ : RepMap M G}
    (N : GMaximalSubstructure M G ϑ) : IsGMaximal G ϑ N.toGClosed :=
  ((mem_gMaximalCompleteSublattice_iff G ϑ).1 N.2).2

/-- Construct a `GMaximalSubstructure M G ϑ` from a `G`-maximal `G`-closed substructure. -/
def GMaximalSubstructure.mkOfIsGMaximal {G : Subgroup (StateMapping M)} {ϑ : RepMap M G}
    (N : GClosedSubstructure M G) (hm : IsGMaximal G ϑ N) : GMaximalSubstructure M G ϑ :=
  ⟨N.1, (mem_gMaximalCompleteSublattice_iff G ϑ).2
    ⟨N.isGClosed, by simpa [GClosedSubstructure.mkOfIsGClosed_eta] using hm⟩⟩

@[simp] theorem GMaximalSubstructure.toGClosed_val {G : Subgroup (StateMapping M)} {ϑ : RepMap M G}
    (N : GMaximalSubstructure M G ϑ) : N.toGClosed.1 = N.1 := by
  rw [toGClosed, GClosedSubstructure.mkOfIsGClosed_val]

@[simp] theorem GMaximalSubstructure.mkOfIsGMaximal_val {G : Subgroup (StateMapping M)}
    {ϑ : RepMap M G} (N : GClosedSubstructure M G) (hm : IsGMaximal G ϑ N) :
    (GMaximalSubstructure.mkOfIsGMaximal N hm).1 = N.1 := by rfl

/-- **Theorem `thm:correspondence` (`G`-Maximal Lattice Correspondence)** (Section 5.2, L937–945):
the quotient map `N ↦ N / (G, ϑ_G)` restricts to a complete-lattice isomorphism
`Λ_{M, G-max} ≃o Λ_{M / (G, ϑ_G)}`. -/
def gMaximalOrderIso :
    GMaximalSubstructure M G ϑ ≃o Substructure (M.quotient G ϑ) where
  toFun N := quotientMap G ϑ N.toGClosed
  invFun Q := GMaximalSubstructure.mkOfIsGMaximal (liftSubstructure G ϑ Q)
    (isGMaximal_liftSubstructure G ϑ Q)
  left_inv N := by
    apply Subtype.ext
    rw [GMaximalSubstructure.mkOfIsGMaximal_val]
    have hm := (isGMaximal_iff_eq_lift G ϑ).1 N.isGMaximal
    have hval := congrArg Subtype.val hm.symm
    simpa [GMaximalSubstructure.toGClosed_val] using hval
  right_inv Q := by
    have hto : (GMaximalSubstructure.mkOfIsGMaximal (liftSubstructure G ϑ Q)
        (isGMaximal_liftSubstructure G ϑ Q)).toGClosed = liftSubstructure G ϑ Q := by
      apply Subtype.ext
      rw [GMaximalSubstructure.toGClosed_val, GMaximalSubstructure.mkOfIsGMaximal_val]
    change quotientMap G ϑ _ = Q
    rw [hto]
    exact quotientMap_liftSubstructure G ϑ Q
  map_rel_iff' := by
    intro N₁ N₂
    constructor
    · intro hle
      have h1 : N₁.toGClosed ≤ liftSubstructure G ϑ (quotientMap G ϑ N₂.toGClosed) :=
        (galoisConnection_quotientMap_liftSubstructure G ϑ _ _).1 hle
      have hm₂ := (isGMaximal_iff_eq_lift G ϑ).1 N₂.isGMaximal
      rw [← hm₂] at h1
      change N₁.1 ≤ N₂.1
      have h1' : N₁.toGClosed.1 ≤ N₂.toGClosed.1 := h1
      simpa [GMaximalSubstructure.toGClosed_val] using h1'
    · intro hle
      have hle' : N₁.toGClosed ≤ N₂.toGClosed := by
        change N₁.toGClosed.1 ≤ N₂.toGClosed.1
        rw [GMaximalSubstructure.toGClosed_val, GMaximalSubstructure.toGClosed_val]
        exact hle
      exact (galoisConnection_quotientMap_liftSubstructure G ϑ).monotone_l hle'

@[simp] theorem gMaximalOrderIso_apply (N : GMaximalSubstructure M G ϑ) :
    gMaximalOrderIso G ϑ N = quotientMap G ϑ N.toGClosed := by rfl

@[simp] theorem gMaximalOrderIso_symm_val (Q : Substructure (M.quotient G ϑ)) :
    ((gMaximalOrderIso G ϑ).symm Q).1 = (liftSubstructure G ϑ Q).1 := by rfl

/-- Explicit preservation of binary joins by the `G`-maximal lattice isomorphism. -/
theorem gMaximalOrderIso_map_sup (N₁ N₂ : GMaximalSubstructure M G ϑ) :
    gMaximalOrderIso G ϑ (N₁ ⊔ N₂) = gMaximalOrderIso G ϑ N₁ ⊔ gMaximalOrderIso G ϑ N₂ :=
  map_sup (gMaximalOrderIso G ϑ) N₁ N₂

/-- Explicit preservation of binary meets by the `G`-maximal lattice isomorphism. -/
theorem gMaximalOrderIso_map_inf (N₁ N₂ : GMaximalSubstructure M G ϑ) :
    gMaximalOrderIso G ϑ (N₁ ⊓ N₂) = gMaximalOrderIso G ϑ N₁ ⊓ gMaximalOrderIso G ϑ N₂ :=
  map_inf (gMaximalOrderIso G ϑ) N₁ N₂

/-- Explicit monotone Galois connection induced by `gMaximalOrderIso` between `Λ_{M, G-max}`
and `Λ_{M / (G, ϑ_G)}` (Abstract, L379–382). -/
theorem gMaximalOrderIso_galoisConnection :
    GaloisConnection (gMaximalOrderIso G ϑ) (gMaximalOrderIso G ϑ).symm :=
  (gMaximalOrderIso G ϑ).to_galoisConnection

end Papers.arxiv_2204_11376
