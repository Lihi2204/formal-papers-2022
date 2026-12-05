module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_32.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lovász Isomorphism Theorems and Morphism-Count Algorithm Equivalences

This module establishes the foundational structural identities relating homomorphism, embedding,
epimorphism, strong homomorphism, and strong embedding counts, together with the left and right
Lovász Isomorphism Theorems and the full Section 3 equivalence (Proposition 3.4 and Remark 3.5)
from *On Algorithms Based on Finitely Many Homomorphism Counts* (MFCS 2022,
DOI: 10.4230/LIPIcs.MFCS.2022.32).

## Main results

- `homCount_eq_sum_embCount_quotient`: decomposition of `hom(F, G)` into embeddings of
  independent-set quotients of `F`.
- `homCount_eq_sum_epi_emb`: Equation (4) expressing `hom(F, G)` via epimorphism, automorphism,
  and embedding counts over isomorphism classes `F' ≤ F`.
- `lovasz_isomorphism_theorem`: Theorem 2.2 (Lovász Isomorphism Theorem [16]).
- `chaudhuri_vardi_isomorphism_theorem`: Chaudhuri–Vardi Right Lovász Isomorphism Theorem [6].
- `exists_small_graph_same_homCount`, `remark_3_2_canonical_accepting_set`: bounded-size
  realizability and decidability characterization of the accepting set `X` (Remark 3.2).
- `example_3_3_a`, `example_3_3_b`, `example_3_3_c`: Examples 3.3(a)–(c).
- `proposition_3_4_bounded`, `proposition_3_4`: 5-way equivalence of `hom`, `emb`, `s-hom`,
  `s-emb`, and complement `hom` algorithms with sharp vertex-count preservation (Proposition 3.4
  and Remark 3.5).
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph

section FiberCounting

/-- Generic finite fiberwise counting identity: if `f : α → β` maps into a finset `S` and each
fiber `{ a : α // f a = b }` has cardinality `w b`, then `Nat.card α = ∑ b ∈ S, w b`. -/
private theorem natCard_eq_sum_fiber {α β : Type*} [Finite α] (S : Finset β)
    (f : α → β) (hf : ∀ a, f a ∈ S) (w : β → ℕ)
    (hw : ∀ b ∈ S, Nat.card { a : α // f a = b } = w b) :
    Nat.card α = ∑ b ∈ S, w b := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun a _ ↦ hf a)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← hw b hb, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `Setoid V` is finite whenever `V` is finite. -/
private theorem finite_setoid {V : Type*} [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V ↦ s.r) fun s t h ↦ by
    ext a b; exact iff_of_eq (congrFun (congrFun h a) b)

end FiberCounting

section QuotientsAndDecompositions

variable {V W : Type*}

/-- An equivalence relation on `V` whose equivalence classes are independent sets of `F`. -/
@[expose]
def IsIndepSetoid (F : SimpleGraph V) (s : Setoid V) : Prop :=
  ∀ ⦃u v : V⦄, s.r u v → ¬ F.Adj u v

/-- The finite set of all independent-set equivalence relations on `V` for a finite graph `F`. -/
noncomputable def indepSetoidFinset [Finite V] (F : SimpleGraph V) :
    Finset { s : Setoid V // IsIndepSetoid F s } := by
  have := finite_setoid (V := V)
  exact (Set.finite_univ (α := { s : Setoid V // IsIndepSetoid F s })).toFinset

/-- Every independent setoid belongs to `indepSetoidFinset`. -/
@[simp]
theorem mem_indepSetoidFinset [Finite V] {F : SimpleGraph V}
    {s : { s : Setoid V // IsIndepSetoid F s }} :
    s ∈ indepSetoidFinset F := by
  simp [indepSetoidFinset]

/-- Quotient simple graph `F / s` induced by an independent-set equivalence relation `s`. -/
@[expose]
def quotientGraph (F : SimpleGraph V) (s : Setoid V) (hs : IsIndepSetoid F s) :
    SimpleGraph (Quotient s) where
  Adj x y := ∃ u v : V, Quotient.mk s u = x ∧ Quotient.mk s v = y ∧ F.Adj u v
  symm := ⟨fun _ _ ⟨u, v, hu, hv, hadj⟩ ↦ ⟨v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu, hv, hadj⟩ ↦
    hs (Quotient.exact (hu.trans hv.symm)) hadj⟩

/-- The canonical projection `V → Quotient s` is an epimorphism `F → F / s`. -/
def quotientEpi (F : SimpleGraph V) (s : Setoid V) (hs : IsIndepSetoid F s) :
    Epi F (quotientGraph F s hs) where
  toHom := ⟨Quotient.mk s, fun {u v} h ↦ ⟨u, v, rfl, rfl, h⟩⟩
  surjective' := Quotient.mk_surjective
  map_edge_surj' := fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨u, v, hadj, hu, hv⟩

/-- The quotient of a connected graph is connected. -/
theorem connected_quotientGraph {F : SimpleGraph V} (hF : F.Connected) (s : Setoid V)
    (hs : IsIndepSetoid F s) : (quotientGraph F s hs).Connected := by
  have : Nonempty (Quotient s) := ⟨Quotient.mk s hF.nonempty.some⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  exact (hF u v).map (quotientEpi F s hs).toHom

/-- Every homomorphism `f : F →g G` has an independent kernel equivalence relation. -/
theorem isIndepSetoid_ker {F : SimpleGraph V} {G : SimpleGraph W} (f : F →g G) :
    IsIndepSetoid F (Setoid.ker f) := by
  intro u v huv hadj
  have h1 := f.map_rel hadj
  rw [show f u = f v from huv] at h1
  exact G.loopless.irrefl _ h1

/-- Quotient-embedding decomposition of `hom(F, G)`: summing `emb(F / s, G)` over all independent
partitions `s` of `V`. -/
theorem homCount_eq_sum_embCount_quotient [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      ∑ s ∈ indepSetoidFinset F, embCount (quotientGraph F s.1 s.2) G := by
  have := finite_hom F G
  refine natCard_eq_sum_fiber (indepSetoidFinset F)
    (fun f : F →g G ↦ ⟨Setoid.ker f, isIndepSetoid_ker f⟩) (fun _ ↦ mem_indepSetoidFinset)
    (fun s ↦ embCount (quotientGraph F s.1 s.2) G) fun ⟨s, hs⟩ _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hker⟩ ↦
        have hker' : Setoid.ker f = s := congrArg Subtype.val hker
        ⟨⟨Quotient.lift f (fun a b hab ↦ by
            have : (Setoid.ker f).r a b := hker'.symm ▸ hab
            exact this),
          by
            intro x y ⟨u, v, hu, hv, hadj⟩
            subst hu; subst hv; exact f.map_rel hadj⟩,
          by
            intro x y hxy
            obtain ⟨u, rfl⟩ := Quotient.exists_rep x
            obtain ⟨v, rfl⟩ := Quotient.exists_rep y
            apply Quotient.sound
            have : (Setoid.ker f).r u v := hxy
            exact hker' ▸ this⟩
      invFun := fun g ↦
        ⟨g.toHom.comp (quotientEpi F s hs).toHom, Subtype.ext (by
          ext u v
          change g.toHom (Quotient.mk s u) = g.toHom (Quotient.mk s v) ↔ s.r u v
          rw [g.injective.eq_iff]
          exact Quotient.eq (r := s))⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext x; rfl
      right_inv := fun g ↦ by
        apply Copy.ext; intro x
        obtain ⟨u, rfl⟩ := Quotient.exists_rep x
        rfl }

private lemma card_quotient_le [Fintype V] (s : Setoid V) [DecidableRel s.r] :
    Fintype.card (Quotient s) ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective

private lemma card_quotient_lt_of_ne_bot [Fintype V] (s : Setoid V) [DecidableRel s.r]
    (hne : s ≠ ⊥) : Fintype.card (Quotient s) < Fintype.card V := by
  have hle := card_quotient_le s
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hinj : Function.Injective (Quotient.mk s) :=
    (Fintype.bijective_iff_surjective_and_card (Quotient.mk s)).mpr
      ⟨Quotient.mk_surjective, heq.symm⟩ |>.1
  ext u v
  exact ⟨fun h ↦ hinj (Quotient.sound h), fun h ↦ h ▸ s.refl u⟩

/-- The quotient by the discrete partition `⊥` is isomorphic to `F`. -/
def quotientBotIso (F : SimpleGraph V) :
    quotientGraph F ⊥ (fun _ _ h hadj ↦ F.loopless.irrefl _ (h ▸ hadj)) ≃g F where
  toFun := Quotient.lift id (fun _ _ h ↦ h)
  invFun := Quotient.mk ⊥
  left_inv x := by obtain ⟨u, rfl⟩ := Quotient.exists_rep x; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    constructor
    · intro h; exact ⟨u, v, rfl, rfl, h⟩
    · rintro ⟨a, b, ha, hb, hadj⟩
      have hau : a = u := Quotient.exact ha
      have hbv : b = v := Quotient.exact hb
      exact hau ▸ hbv ▸ hadj

/-- If `G` and `H` agree on `hom(F, ·)` for all finite nonempty graphs `F` with `|V(F)| ≤ m`,
then they agree on `emb(F, ·)` for all `F` with `|V(F)| ≤ m`. -/
theorem embCount_eq_of_forall_homCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hhom : ∀ F : FinGraph, F.n ≤ m → homCount F.graph G = homCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → embCount F.graph G = embCount F.graph H := by
  classical
  have hstrong : ∀ k ≤ m, ∀ F : FinGraph, F.n = k → embCount F.graph G = embCount F.graph H := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm F hFn
      have hsumG := homCount_eq_sum_embCount_quotient F.graph G
      have hsumH := homCount_eq_sum_embCount_quotient F.graph H
      have hbot : IsIndepSetoid F.graph ⊥ := fun _ _ h hadj ↦ F.graph.loopless.irrefl _ (h ▸ hadj)
      let botElem : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } := ⟨⊥, hbot⟩
      have hsplitG := Finset.add_sum_erase (indepSetoidFinset F.graph)
        (fun s ↦ embCount (quotientGraph F.graph s.1 s.2) G) mem_indepSetoidFinset (a := botElem)
      have hsplitH := Finset.add_sum_erase (indepSetoidFinset F.graph)
        (fun s ↦ embCount (quotientGraph F.graph s.1 s.2) H) mem_indepSetoidFinset (a := botElem)
      have hrest :
          ∑ s ∈ (indepSetoidFinset F.graph).erase botElem,
            embCount (quotientGraph F.graph s.1 s.2) G =
          ∑ s ∈ (indepSetoidFinset F.graph).erase botElem,
            embCount (quotientGraph F.graph s.1 s.2) H := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsne : s.1 ≠ ⊥ := fun heq ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext heq)
        have hlt : Fintype.card (Quotient s.1) < k := by
          have hlt' := card_quotient_lt_of_ne_bot s.1 hsne
          rw [Fintype.card_fin] at hlt'
          omega
        have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
        let Q : FinGraph := FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2)
        have hQiso := FinGraph.isoOfSimpleGraph (quotientGraph F.graph s.1 s.2)
        rw [← embCount_congr hQiso Iso.refl, ← embCount_congr hQiso Iso.refl]
        have hQn : Q.n = Fintype.card (Quotient s.1) := FinGraph.ofSimpleGraph_n _
        exact ih Q.n (hQn ▸ hlt) (le_trans (Nat.le_of_lt (hQn ▸ hlt)) hkm) Q rfl
      have hhomF : homCount F.graph G = homCount F.graph H := hhom F (hFn ▸ hkm)
      rw [hsumG, hsumH, ← hsplitG, ← hsplitH, hrest] at hhomF
      have hbotEq := Nat.add_right_cancel hhomF
      rw [← embCount_congr (quotientBotIso F.graph) Iso.refl,
        ← embCount_congr (quotientBotIso F.graph) Iso.refl]
      exact hbotEq
  intro F hFm
  exact hstrong F.n hFm F rfl

/-- Converse direction: if `G` and `H` agree on `emb(F', ·)` for all connected graphs `F'` with
`|V(F')| ≤ |V(F)|` (for connected `F`), then `hom(F, G) = hom(F, H)`. -/
theorem homCount_eq_of_forall_connected_embCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {F : FinGraph} (hF : F.graph.Connected)
    (hemb : ∀ F' : FinGraph, F'.graph.Connected → F'.n ≤ F.n →
      embCount F'.graph G = embCount F'.graph H) :
    homCount F.graph G = homCount F.graph H := by
  classical
  rw [homCount_eq_sum_embCount_quotient, homCount_eq_sum_embCount_quotient]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hQconn : (quotientGraph F.graph s.1 s.2).Connected := connected_quotientGraph hF s.1 s.2
  have : Nonempty (Quotient s.1) := hQconn.nonempty
  let Q : FinGraph := FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2)
  have hQiso := FinGraph.isoOfSimpleGraph (quotientGraph F.graph s.1 s.2)
  rw [← embCount_congr hQiso Iso.refl, ← embCount_congr hQiso Iso.refl]
  refine hemb Q (hQiso.connected_iff.mpr hQconn) ?_
  rw [FinGraph.ofSimpleGraph_n]
  simpa using card_quotient_le s.1

/-- Two finite graphs with injective homomorphisms in both directions are isomorphic. -/
theorem nonempty_iso_of_copy_both [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (g : H.Copy G) : Nonempty (G ≃g H) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card V = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f f.injective)
      (Fintype.card_le_of_injective g g.injective)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  have hedge : Fintype.card G.edgeSet = Fintype.card H.edgeSet :=
    le_antisymm (Fintype.card_le_of_injective f.mapEdgeSet f.mapEdgeSet.injective)
      (Fintype.card_le_of_injective g.mapEdgeSet g.mapEdgeSet.injective)
  have hsurjE : Function.Surjective f.mapEdgeSet :=
    ((Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr
      ⟨f.mapEdgeSet.injective, hedge⟩).2
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }⟩
  intro a b
  constructor
  · intro hadj
    obtain ⟨⟨s, hs⟩, hse⟩ := hsurjE ⟨s(f a, f b), hadj⟩
    obtain ⟨x, y⟩ := s
    have hsym : s(f x, f y) = s(f a, f b) := congrArg Subtype.val hse
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [← f.injective hx, ← f.injective hy]; exact hs
    · rw [← f.injective hx, ← f.injective hy]; exact hs.symm
  · exact fun h ↦ f.toHom.map_rel h

/-- **Theorem 2.2 (Lovász Isomorphism Theorem [16])**: finite nonempty graphs `G` and `H` are
isomorphic if `hom(F, G) = hom(F, H)` for all finite nonempty graphs `F` with
`|V(F)| ≤ min(|V(G)|, |V(H)|)`. -/
theorem lovasz_isomorphism_theorem [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ F : FinGraph, F.n ≤ min (Fintype.card V) (Fintype.card W) →
      homCount F.graph G = homCount F.graph H) :
    Nonempty (G ≃g H) := by
  have h1 : 1 ≤ min (Fintype.card V) (Fintype.card W) :=
    le_min Fintype.card_pos Fintype.card_pos
  have hcard : Fintype.card V = Fintype.card W := by
    have hk := h (FinGraph.complete 1 Nat.one_pos) h1
    simpa [homCount_finGraph_complete_one_left, Nat.card_eq_fintype_card] using hk
  have hemb := embCount_eq_of_forall_homCount_eq h
  let FG := FinGraph.ofSimpleGraph G
  let FH := FinGraph.ofSimpleGraph H
  have hG_le : FG.n ≤ min (Fintype.card V) (Fintype.card W) := by
    rw [FinGraph.ofSimpleGraph_n]; omega
  have hH_le : FH.n ≤ min (Fintype.card V) (Fintype.card W) := by
    rw [FinGraph.ofSimpleGraph_n]; omega
  have hGH_pos : 0 < embCount G H := by
    rw [← embCount_congr (FinGraph.isoOfSimpleGraph G) Iso.refl, ← hemb FG hG_le,
      embCount_congr (FinGraph.isoOfSimpleGraph G) Iso.refl]
    exact embCount_pos_iff.mpr ⟨Copy.id G⟩
  have hHG_pos : 0 < embCount H G := by
    rw [← embCount_congr (FinGraph.isoOfSimpleGraph H) Iso.refl, hemb FH hH_le,
      embCount_congr (FinGraph.isoOfSimpleGraph H) Iso.refl]
    exact embCount_pos_iff.mpr ⟨Copy.id H⟩
  obtain ⟨f⟩ := embCount_pos_iff.mp hGH_pos
  obtain ⟨g⟩ := embCount_pos_iff.mp hHG_pos
  exact nonempty_iso_of_copy_both f g

/-- `FinGraph` specialization of Theorem 2.2 (Lovász Isomorphism Theorem). -/
theorem lovasz_isomorphism_finGraph {G H : FinGraph}
    (h : ∀ F : FinGraph, F.n ≤ min G.n H.n → homCount F.graph G.graph = homCount F.graph H.graph) :
    G.Iso H := by
  have := G.nonempty
  have := H.nonempty
  rw [FinGraph.iso_iff]
  exact lovasz_isomorphism_theorem (G := G.graph) (H := H.graph) fun F hF ↦
    h F (by simpa using hF)

/-- An epimorphism `g : Epi F F'` implies `F' ≤ F`. -/
theorem epi_implies_finGraph_le {F F' : FinGraph} (g : Epi F.graph F'.graph) : F'.le F := by
  classical
  rw [FinGraph.le_iff]
  have hleV : F'.n ≤ F.n := by
    simpa using Fintype.card_le_of_surjective g g.surjective
  rcases lt_or_eq_of_le hleV with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨g.surjective, by simpa using heq.symm⟩
    have hinjE : Function.Injective (fun e : F'.graph.edgeSet ↦
        (⟨Sym2.map (Equiv.ofBijective g hbij).symm e.1, by
          obtain ⟨⟨u', v'⟩, hadj⟩ := e
          obtain ⟨u, v, huv, hu, hv⟩ := g.map_edge_surj hadj
          have h1 : (Equiv.ofBijective g hbij).symm u' = u :=
            (Equiv.ofBijective g hbij).symm_apply_eq.mpr hu.symm
          have h2 : (Equiv.ofBijective g hbij).symm v' = v :=
            (Equiv.ofBijective g hbij).symm_apply_eq.mpr hv.symm
          simpa [h1, h2] using huv⟩ : F.graph.edgeSet)) := by
      intro e₁ e₂ h12
      apply Subtype.ext
      have hval : Sym2.map (Equiv.ofBijective g hbij).symm e₁.1 =
          Sym2.map (Equiv.ofBijective g hbij).symm e₂.1 := congrArg Subtype.val h12
      have hmap := congrArg (Sym2.map (Equiv.ofBijective g hbij)) hval
      rw [Sym2.map_map, Sym2.map_map] at hmap
      have hid : ((Equiv.ofBijective g hbij) ∘ (Equiv.ofBijective g hbij).symm) = id :=
        Equiv.self_comp_symm _
      rw [hid, Sym2.map_id] at hmap
      exact hmap
    rw [FinGraph.edgeCount_eq_card_edgeSet, FinGraph.edgeCount_eq_card_edgeSet]
    exact Nat.card_le_card_of_injective _ hinjE

/-- Every epimorphism `g : Epi F F'` induces an isomorphism `quotientGraph F (ker g) ≃g F'`. -/
noncomputable def epiQuotientIso {F : SimpleGraph V} {F' : SimpleGraph W} (g : Epi F F') :
    quotientGraph F (Setoid.ker g.toHom) (isIndepSetoid_ker g.toHom) ≃g F' := by
  classical
  let qFun : Quotient (Setoid.ker g.toHom) → W := Quotient.lift g (fun _ _ h ↦ h)
  have hbij : Function.Bijective qFun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨u, rfl⟩ := Quotient.exists_rep x
      obtain ⟨v, rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound hxy
    · intro w
      obtain ⟨u, rfl⟩ := g.surjective w
      exact ⟨Quotient.mk _ u, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective qFun hbij
      map_rel_iff' := by
        intro x y
        obtain ⟨u, rfl⟩ := Quotient.exists_rep x
        obtain ⟨v, rfl⟩ := Quotient.exists_rep y
        constructor
        · intro hadj
          obtain ⟨a, b, hab, ha, hb⟩ := g.map_edge_surj hadj
          exact ⟨a, b, Quotient.sound ha, Quotient.sound hb, hab⟩
        · rintro ⟨a, b, ha, hb, hab⟩
          have ha' : g a = g u := Quotient.exact ha
          have hb' : g b = g v := Quotient.exact hb
          change F'.Adj (g u) (g v)
          rw [← ha', ← hb']
          exact g.toHom.map_rel hab }

private lemma epiQuotientIso_mk {F : SimpleGraph V} {F' : SimpleGraph W} (g : Epi F F') (u : V) :
    epiQuotientIso g (Quotient.mk (Setoid.ker g.toHom) u) = g u := rfl

private def quotientGraphCast {F : SimpleGraph V} {s₁ s₂ : Setoid V}
    (hs₁ : IsIndepSetoid F s₁) (hs₂ : IsIndepSetoid F s₂) (h : s₁ = s₂) :
    quotientGraph F s₁ hs₁ ≃g quotientGraph F s₂ hs₂ := by
  subst h; exact Iso.refl

private lemma quotientGraphCast_symm_mk {F : SimpleGraph V} {s₁ s₂ : Setoid V}
    (hs₁ : IsIndepSetoid F s₁) (hs₂ : IsIndepSetoid F s₂) (h : s₁ = s₂) (u : V) :
    (quotientGraphCast hs₁ hs₂ h).symm (Quotient.mk s₂ u) = Quotient.mk s₁ u := by
  subst h; rfl

/-- `autCount F'` counts the epimorphisms `F → F'` with a fixed kernel partition `s` whenever
`quotientGraph F s ≃g F'`. -/
theorem card_epi_with_ker_eq_autCount {F : SimpleGraph V} {F' : SimpleGraph W}
    (s : Setoid V) (hs : IsIndepSetoid F s) (e₀ : quotientGraph F s hs ≃g F') :
    Nat.card { g : Epi F F' // Setoid.ker g.toHom = s } = autCount F' := by
  have e : { g : Epi F F' // Setoid.ker g.toHom = s } ≃ (F' ≃g F') :=
    { toFun := fun ⟨g, hker⟩ ↦
        (e₀.symm.trans (quotientGraphCast (isIndepSetoid_ker g.toHom) hs hker).symm).trans
          (epiQuotientIso g)
      invFun := fun σ ↦
        ⟨{ toHom := (σ.toHom.comp e₀.toHom).comp (quotientEpi F s hs).toHom
           surjective' := σ.surjective.comp (e₀.surjective.comp (quotientEpi F s hs).surjective)
           map_edge_surj' := by
             intro u' v' hadj
             have h1 : (quotientGraph F s hs).Adj (e₀.symm (σ.symm u')) (e₀.symm (σ.symm v')) := by
               simpa using (e₀.symm.map_rel_iff.mpr (σ.symm.map_rel_iff.mpr hadj))
             obtain ⟨u, v, huv, hu, hv⟩ := (quotientEpi F s hs).map_edge_surj h1
             refine ⟨u, v, huv, ?_, ?_⟩
             · change σ (e₀ (Quotient.mk s u)) = u'
               have hu' : Quotient.mk s u = e₀.symm (σ.symm u') := hu
               rw [hu']; simp
             · change σ (e₀ (Quotient.mk s v)) = v'
               have hv' : Quotient.mk s v = e₀.symm (σ.symm v') := hv
               rw [hv']; simp },
         by
           ext u v
           change σ (e₀ (Quotient.mk s u)) = σ (e₀ (Quotient.mk s v)) ↔ s.r u v
           rw [σ.injective.eq_iff, e₀.injective.eq_iff]
           exact Quotient.eq (r := s)⟩
      left_inv := fun ⟨g, hker⟩ ↦ by
        apply Subtype.ext; apply Epi.ext; intro u
        change (epiQuotientIso g)
          ((quotientGraphCast (isIndepSetoid_ker g.toHom) hs hker).symm
            (e₀.symm (e₀ (Quotient.mk s u)))) = g u
        rw [e₀.symm_apply_apply, quotientGraphCast_symm_mk]
        exact epiQuotientIso_mk g u
      right_inv := fun σ ↦ by
        ext w
        obtain ⟨x, rfl⟩ := e₀.surjective w
        obtain ⟨u, rfl⟩ := Quotient.exists_rep x
        change (epiQuotientIso _)
          ((quotientGraphCast _ hs _).symm (e₀.symm (e₀ (Quotient.mk s u)))) =
          σ (e₀ (Quotient.mk s u))
        rw [e₀.symm_apply_apply, quotientGraphCast_symm_mk]
        exact epiQuotientIso_mk _ u }
  exact Nat.card_congr e

/-- Number of independent partitions of `F` whose quotient is isomorphic to `F'` times `aut(F')`
equals `epi(F, F')`. -/
theorem card_indepSetoid_iso_mul_autCount [Finite V] [Finite W]
    (F : SimpleGraph V) (F' : SimpleGraph W) :
    Nat.card { s : { s : Setoid V // IsIndepSetoid F s } //
      Nonempty (quotientGraph F s.1 s.2 ≃g F') } * autCount F' = epiCount F F' := by
  classical
  have := finite_setoid (V := V)
  have := finite_epi F F'
  let S := { s : { s : Setoid V // IsIndepSetoid F s } //
    Nonempty (quotientGraph F s.1 s.2 ≃g F') }
  have : Fintype S := Fintype.ofFinite S
  have h1 : epiCount F F' = ∑ s : S, autCount F' := by
    refine natCard_eq_sum_fiber (Finset.univ : Finset S)
      (fun g : Epi F F' ↦ ⟨⟨Setoid.ker g.toHom, isIndepSetoid_ker g.toHom⟩, ⟨epiQuotientIso g⟩⟩)
      (fun _ ↦ Finset.mem_univ _) (fun _ ↦ autCount F') fun s _ ↦ ?_
    have heq : Nat.card { g : Epi F F' //
        (⟨⟨Setoid.ker g.toHom, isIndepSetoid_ker g.toHom⟩, ⟨epiQuotientIso g⟩⟩ : S) = s } =
        Nat.card { g : Epi F F' // Setoid.ker g.toHom = s.1.1 } := by
      refine Nat.card_congr
        { toFun := fun ⟨g, hg⟩ ↦ ⟨g, congrArg (fun t : S ↦ t.1.1) hg⟩
          invFun := fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext (Subtype.ext hg)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq]
    exact card_epi_with_ker_eq_autCount s.1.1 s.1.2 s.2.some
  rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- **Equation (4)**: `hom(F, G) = ∑_{F' ≤ F} (1 / aut(F')) * epi(F, F') * emb(F', G)`, summed
over the finite set of indices `i` in `E` with `E.enum i ≤ F`. -/
theorem homCount_eq_sum_epi_emb (E : GraphEnumeration) (F G : FinGraph) :
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ (E.enum i).le F) ∧
      ((homCount F.graph G.graph : ℚ) =
        ∑ i ∈ S,
          (1 / (autCount (E.enum i).graph : ℚ)) *
            (epiCount F.graph (E.enum i).graph : ℚ) *
            (embCount (E.enum i).graph G.graph : ℚ)) := by
  classical
  obtain ⟨N, hN, _⟩ := E.iso_unique (FinGraph.complete (F.n + 1) (Nat.succ_pos F.n))
  have hbound : ∀ i, (E.enum i).le F → i < N := by
    intro i hi
    by_contra hge
    have hle := E.mono (Nat.le_of_not_lt hge)
    have hN_n : (E.enum N).n = F.n + 1 := hN.card_eq
    have hleF : (E.enum N).le F := FinGraph.le_trans hle hi
    rw [FinGraph.le_iff] at hleF
    rcases hleF with h1 | ⟨h2, _⟩ <;> omega
  let R := (Finset.range N).filter (fun i ↦ (E.enum i).le F)
  refine ⟨R, fun i ↦ ?_, ?_⟩
  · simp only [R, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbound i h, h⟩⟩
  · have hsum := homCount_eq_sum_embCount_quotient F.graph G.graph
    let idxOf : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } → ℕ := fun s ↦
      have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
      (E.iso_unique (FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2))).choose
    have hidx_iso : ∀ s : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s },
        Nonempty (quotientGraph F.graph s.1 s.2 ≃g (E.enum (idxOf s)).graph) := fun s ↦ by
      have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
      have hspec :=
        (E.iso_unique (FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2))).choose_spec
      obtain ⟨e1⟩ := FinGraph.iso_iff.mp hspec.1
      exact ⟨(FinGraph.isoOfSimpleGraph (quotientGraph F.graph s.1 s.2)).symm.trans e1.symm⟩
    have hidx_mem : ∀ s : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s }, idxOf s ∈ R := by
      intro s
      obtain ⟨e⟩ := hidx_iso s
      let g : Epi F.graph (E.enum (idxOf s)).graph :=
        { toHom := e.toHom.comp (quotientEpi F.graph s.1 s.2).toHom
          surjective' := e.surjective.comp (quotientEpi F.graph s.1 s.2).surjective
          map_edge_surj' := fun {u' v'} hadj ↦ by
            have h1 := e.symm.map_rel_iff.mpr hadj
            obtain ⟨u, v, huv, hu, hv⟩ := (quotientEpi F.graph s.1 s.2).map_edge_surj h1
            refine ⟨u, v, huv, ?_, ?_⟩
            · change e (Quotient.mk s.1 u) = u'
              have hu' : Quotient.mk s.1 u = e.symm u' := hu
              rw [hu']; simp
            · change e (Quotient.mk s.1 v) = v'
              have hv' : Quotient.mk s.1 v = e.symm v' := hv
              rw [hv']; simp }
      have hle := epi_implies_finGraph_le g
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound _ hle), hle⟩
    rw [hsum, Nat.cast_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (fun s _ ↦ hidx_mem s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := finite_setoid (V := Fin F.n)
    have : Fintype { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } := Fintype.ofFinite _
    have hfiber :
        ∑ s ∈ (indepSetoidFinset F.graph).filter (fun s ↦ idxOf s = i),
          (embCount (quotientGraph F.graph s.1 s.2) G.graph : ℚ) =
        (Nat.card { s : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } //
            Nonempty (quotientGraph F.graph s.1 s.2 ≃g (E.enum i).graph) } : ℚ) *
          (embCount (E.enum i).graph G.graph : ℚ) := by
      have hterm : ∀ s ∈ (indepSetoidFinset F.graph).filter (fun s ↦ idxOf s = i),
          (embCount (quotientGraph F.graph s.1 s.2) G.graph : ℚ) =
          (embCount (E.enum i).graph G.graph : ℚ) := by
        intro s hs
        have hsi : idxOf s = i := (Finset.mem_filter.mp hs).2
        obtain ⟨e⟩ := hidx_iso s
        rw [hsi] at e
        exact congrArg Nat.cast (embCount_congr e Iso.refl)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : ((indepSetoidFinset F.graph).filter (fun s ↦ idxOf s = i)).card =
          Nat.card { s : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } //
            Nonempty (quotientGraph F.graph s.1 s.2 ≃g (E.enum i).graph) } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext s
        simp only [Finset.mem_filter, mem_indepSetoidFinset, Finset.mem_univ, true_and]
        constructor
        · intro hsi; rw [← hsi]; exact hidx_iso s
        · rintro ⟨e⟩
          have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
          have hspec := (E.iso_unique
            (FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2))).choose_spec
          have hi_iso : (E.enum i).Iso (FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2)) :=
            FinGraph.iso_iff.mpr
              ⟨e.symm.trans (FinGraph.isoOfSimpleGraph (quotientGraph F.graph s.1 s.2)).symm⟩
          exact (hspec.2 i hi_iso).symm
      exact congrArg Nat.cast hcard_eq
    rw [hfiber]
    have haut_pos : (0 : ℚ) < (autCount (E.enum i).graph : ℚ) :=
      Nat.cast_pos.mpr (autCount_pos _)
    have hmul : ((Nat.card { s : { s : Setoid (Fin F.n) // IsIndepSetoid F.graph s } //
        Nonempty (quotientGraph F.graph s.1 s.2 ≃g (E.enum i).graph) } : ℚ) *
        (autCount (E.enum i).graph : ℚ)) = (epiCount F.graph (E.enum i).graph : ℚ) := by
      exact_mod_cast card_indepSetoid_iso_mul_autCount F.graph (E.enum i).graph
    have haut_ne : (autCount (E.enum i).graph : ℚ) ≠ 0 := ne_of_gt haut_pos
    rw [← hmul]
    field_simp

end QuotientsAndDecompositions

section ChaudhuriVardi

variable {V W : Type*}

/-- Number of vertex-surjective homomorphisms from `G` to `H`. -/
noncomputable def surjHomCount (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  Nat.card { f : G →g H // Function.Surjective f }

/-- `surjHomCount` is invariant under graph isomorphism on both sides. -/
theorem surjHomCount_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    surjHomCount G₁ H₁ = surjHomCount G₂ H₂ := by
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨(eH.toHom.comp f).comp eG.symm.toHom,
          eH.surjective.comp (hf.comp eG.symm.surjective)⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨(eH.symm.toHom.comp g).comp eG.toHom,
          eH.symm.surjective.comp (hg.comp eG.surjective)⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext x; simp
      right_inv := fun ⟨g, _⟩ ↦ by apply Subtype.ext; ext x; simp }

/-- Decomposition of `hom(G, F)` by image subset `S ⊆ V(F)` into vertex-surjective homomorphisms
onto induced subgraphs `F[S]`. -/
theorem homCount_eq_sum_surjHomCount [Finite V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    homCount G F =
      ∑ S : { S : Finset W // S.Nonempty }, surjHomCount G (F.induce (S.1 : Set W)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have := finite_hom G F
  refine natCard_eq_sum_fiber (Finset.univ : Finset { S : Finset W // S.Nonempty })
    (fun f : G →g F ↦
      ⟨Finset.univ.image f, ⟨f (Classical.arbitrary V), Finset.mem_image_of_mem f
        (Finset.mem_univ _)⟩⟩)
    (fun _ ↦ Finset.mem_univ _)
    (fun S ↦ surjHomCount G (F.induce (S.1 : Set W))) fun ⟨S, hSne⟩ _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hS⟩ ↦
        have hS' : Finset.univ.image f = S := congrArg Subtype.val hS
        have hmem : ∀ v : V, f v ∈ (S : Set W) := fun v ↦ by
          have : f v ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ v)
          exact Finset.mem_coe.mpr (hS' ▸ this)
        ⟨⟨fun v ↦ ⟨f v, hmem v⟩, fun hadj ↦ f.map_rel hadj⟩, fun ⟨w, hw⟩ ↦ by
          have hw' : w ∈ Finset.univ.image f := hS'.symm ▸ Finset.mem_coe.mp hw
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw'
          exact ⟨v, Subtype.ext hv⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨(Embedding.induce (S : Set W)).toHom.comp g, Subtype.ext (by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, rfl⟩; exact Finset.mem_coe.mp (g v).2
          · intro hw
            obtain ⟨v, hv⟩ := hg ⟨w, Finset.mem_coe.mpr hw⟩
            exact ⟨v, congrArg Subtype.val hv⟩)⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; rfl
      right_inv := fun ⟨g, _⟩ ↦ by apply Subtype.ext; ext v; rfl }

/-- **Chaudhuri–Vardi Right Lovász Isomorphism Theorem [6]**: finite nonempty graphs `G` and `H`
are isomorphic if `hom(G, F) = hom(H, F)` for all finite nonempty graphs `F` with
`|V(F)| ≤ max(|V(G)|, |V(H)|)`. -/
theorem chaudhuri_vardi_isomorphism_theorem [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ F : FinGraph, F.n ≤ max (Fintype.card V) (Fintype.card W) →
      homCount G F.graph = homCount H F.graph) :
    Nonempty (G ≃g H) := by
  classical
  have hsurj : ∀ k ≤ max (Fintype.card V) (Fintype.card W),
      ∀ F : FinGraph, F.n = k → surjHomCount G F.graph = surjHomCount H F.graph := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm F hFn
      have hG := homCount_eq_sum_surjHomCount G F.graph
      have hH := homCount_eq_sum_surjHomCount H F.graph
      let topS : { S : Finset (Fin F.n) // S.Nonempty } :=
        ⟨Finset.univ, ⟨⟨0, F.hn⟩, Finset.mem_univ _⟩⟩
      have hsplitG := Finset.add_sum_erase Finset.univ
        (fun S : { S : Finset (Fin F.n) // S.Nonempty } ↦
          surjHomCount G (F.graph.induce (S.1 : Set (Fin F.n)))) (Finset.mem_univ topS)
      have hsplitH := Finset.add_sum_erase Finset.univ
        (fun S : { S : Finset (Fin F.n) // S.Nonempty } ↦
          surjHomCount H (F.graph.induce (S.1 : Set (Fin F.n)))) (Finset.mem_univ topS)
      have hrest :
          ∑ S ∈ Finset.univ.erase topS, surjHomCount G (F.graph.induce (S.1 : Set (Fin F.n))) =
          ∑ S ∈ Finset.univ.erase topS, surjHomCount H (F.graph.induce (S.1 : Set (Fin F.n))) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSne : S.1 ≠ Finset.univ := fun heq ↦ (Finset.mem_erase.mp hS).1 (Subtype.ext heq)
        have hlt : S.1.card < k := by
          have hlt' := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
          rw [Finset.card_univ, Fintype.card_fin] at hlt'
          omega
        have : Nonempty (S.1 : Set (Fin F.n)) := ⟨⟨S.2.choose, Finset.mem_coe.mpr S.2.choose_spec⟩⟩
        let FS := FinGraph.ofSimpleGraph (F.graph.induce (S.1 : Set (Fin F.n)))
        have hFSiso := FinGraph.isoOfSimpleGraph (F.graph.induce (S.1 : Set (Fin F.n)))
        rw [← surjHomCount_congr Iso.refl hFSiso, ← surjHomCount_congr Iso.refl hFSiso]
        have hFSn : FS.n = S.1.card := by
          rw [FinGraph.ofSimpleGraph_n]; exact Fintype.card_coe S.1
        exact ih FS.n (hFSn ▸ hlt) (le_trans (Nat.le_of_lt (hFSn ▸ hlt)) hkm) FS rfl
      have hhomF : homCount G F.graph = homCount H F.graph := h F (hFn ▸ hkm)
      rw [hG, hH, ← hsplitG, ← hsplitH, hrest] at hhomF
      have htop := Nat.add_right_cancel hhomF
      let eUniv : F.graph.induce ((Finset.univ : Finset (Fin F.n)) : Set (Fin F.n)) ≃g F.graph :=
        { toEquiv := Equiv.subtypeUnivEquiv (fun x ↦ Finset.mem_coe.mpr (Finset.mem_univ x))
          map_rel_iff' := Iff.rfl }
      rw [← surjHomCount_congr Iso.refl eUniv, ← surjHomCount_congr Iso.refl eUniv]
      exact htop
  let FG := FinGraph.ofSimpleGraph G
  let FH := FinGraph.ofSimpleGraph H
  have hG_le : FG.n ≤ max (Fintype.card V) (Fintype.card W) := by
    rw [FinGraph.ofSimpleGraph_n]; exact le_max_left _ _
  have hH_le : FH.n ≤ max (Fintype.card V) (Fintype.card W) := by
    rw [FinGraph.ofSimpleGraph_n]; exact le_max_right _ _
  have hGH_eq : surjHomCount G H = surjHomCount H H := by
    rw [← surjHomCount_congr Iso.refl (FinGraph.isoOfSimpleGraph H),
      ← surjHomCount_congr Iso.refl (FinGraph.isoOfSimpleGraph H)]
    exact hsurj FH.n hH_le FH rfl
  have hHG_eq : surjHomCount H G = surjHomCount G G := by
    rw [← surjHomCount_congr Iso.refl (FinGraph.isoOfSimpleGraph G),
      ← surjHomCount_congr Iso.refl (FinGraph.isoOfSimpleGraph G)]
    exact (hsurj FG.n hG_le FG rfl).symm
  have hfinGG : Finite { f : G →g G // Function.Surjective f } :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hfinHH : Finite { f : H →g H // Function.Surjective f } :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hGH_pos : 0 < surjHomCount G H := by
    rw [hGH_eq]; exact Nat.card_pos_iff.mpr ⟨⟨⟨Hom.id, Function.surjective_id⟩⟩, hfinHH⟩
  have hHG_pos : 0 < surjHomCount H G := by
    rw [hHG_eq]; exact Nat.card_pos_iff.mpr ⟨⟨⟨Hom.id, Function.surjective_id⟩⟩, hfinGG⟩
  obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.mp hGH_pos).1
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.mp hHG_pos).1
  have hcard : Fintype.card V = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_surjective g hg) (Fintype.card_le_of_surjective f hf)
  have hfinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩).1
  have hginj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg, hcard.symm⟩).1
  exact nonempty_iso_of_copy_both ⟨f, hfinj⟩ ⟨g, hginj⟩

end ChaudhuriVardi

section StrongAndSupergraphDecompositions

variable {V W : Type*}

/-- A setoid `s` on `V` is twin-compatible with `F` when `s`-equivalent vertices are non-adjacent
and have identical neighborhoods in `F`. -/
@[expose]
def IsTwinSetoid (F : SimpleGraph V) (s : Setoid V) : Prop :=
  (∀ ⦃u v : V⦄, s.r u v → ¬ F.Adj u v) ∧
  (∀ ⦃u v w : V⦄, s.r u v → (F.Adj u w ↔ F.Adj v w))

/-- Finite set of all twin-compatible setoids on `V` for `F`. -/
noncomputable def twinSetoidFinset [Finite V] (F : SimpleGraph V) :
    Finset { s : Setoid V // IsTwinSetoid F s } := by
  have := finite_setoid (V := V)
  exact (Set.finite_univ (α := { s : Setoid V // IsTwinSetoid F s })).toFinset

/-- Every twin setoid belongs to `twinSetoidFinset`. -/
@[simp]
theorem mem_twinSetoidFinset [Finite V] {F : SimpleGraph V}
    {s : { s : Setoid V // IsTwinSetoid F s }} :
    s ∈ twinSetoidFinset F := by
  simp [twinSetoidFinset]

/-- Strong quotient graph `F / s` for a twin-compatible equivalence relation `s`. -/
@[expose]
def strongQuotientGraph (F : SimpleGraph V) (s : Setoid V) (hs : IsTwinSetoid F s) :
    SimpleGraph (Quotient s) where
  Adj := Quotient.lift₂ F.Adj (fun a₁ b₁ a₂ b₂ ha hb ↦ propext
    ((hs.2 ha).trans (by rw [adj_comm, hs.2 hb, adj_comm])))
  symm := ⟨fun x y h ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    exact F.symm.symm _ _ h⟩
  loopless := ⟨fun x ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    exact F.loopless.irrefl u⟩

/-- The kernel of any `StrongHom` is twin-compatible. -/
theorem isTwinSetoid_ker {F : SimpleGraph V} {G : SimpleGraph W} (f : StrongHom F G) :
    IsTwinSetoid F (Setoid.ker f) := by
  refine ⟨fun u v huv hadj ↦ ?_, fun u v w huv ↦ ?_⟩
  · have h1 := f.map_rel_iff.mpr hadj
    rw [show f u = f v from huv] at h1
    exact G.loopless.irrefl _ h1
  · rw [← f.map_rel_iff, show f u = f v from huv, f.map_rel_iff]

/-- Decomposition of `s-hom(F, G)` into strong embeddings of twin quotients of `F`. -/
theorem sHomCount_eq_sum_sEmbCount_quotient [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    sHomCount F G =
      ∑ s ∈ twinSetoidFinset F, sEmbCount (strongQuotientGraph F s.1 s.2) G := by
  have := finite_strongHom F G
  refine natCard_eq_sum_fiber (twinSetoidFinset F)
    (fun f : StrongHom F G ↦ ⟨Setoid.ker f, isTwinSetoid_ker f⟩) (fun _ ↦ mem_twinSetoidFinset)
    (fun s ↦ sEmbCount (strongQuotientGraph F s.1 s.2) G) fun ⟨s, hs⟩ _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hker⟩ ↦
        have hker' : Setoid.ker f = s := congrArg Subtype.val hker
        { toFun := Quotient.lift f (fun a b hab ↦ by
            have : (Setoid.ker f).r a b := hker'.symm ▸ hab
            exact this)
          inj' := by
            intro x y hxy
            obtain ⟨u, rfl⟩ := Quotient.exists_rep x
            obtain ⟨v, rfl⟩ := Quotient.exists_rep y
            apply Quotient.sound
            have : (Setoid.ker f).r u v := hxy
            exact hker' ▸ this
          map_rel_iff' := by
            intro x y
            obtain ⟨u, rfl⟩ := Quotient.exists_rep x
            obtain ⟨v, rfl⟩ := Quotient.exists_rep y
            exact f.map_rel_iff }
      invFun := fun g ↦
        ⟨{ toFun := fun v ↦ g (Quotient.mk s v)
           map_rel_iff' := by intro a b; exact g.map_rel_iff },
         Subtype.ext (by
           ext u v
           change g (Quotient.mk s u) = g (Quotient.mk s v) ↔ s.r u v
           rw [g.injective.eq_iff]
           exact Quotient.eq (r := s))⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; rfl
      right_inv := fun g ↦ by
        ext x; obtain ⟨u, rfl⟩ := Quotient.exists_rep x; rfl }

/-- The strong quotient by the discrete partition `⊥` is isomorphic to `F`. -/
def strongQuotientBotIso (F : SimpleGraph V) :
    strongQuotientGraph F ⊥
      ⟨fun _ _ h hadj ↦ F.loopless.irrefl _ (h ▸ hadj), fun _ _ _ h ↦ h ▸ Iff.rfl⟩ ≃g F where
  toFun := Quotient.lift id (fun _ _ h ↦ h)
  invFun := Quotient.mk ⊥
  left_inv x := by obtain ⟨u, rfl⟩ := Quotient.exists_rep x; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    rfl

/-- Finite set of all supergraphs `F' ≥ F` on a finite vertex type `V`. -/
noncomputable def supergraphFinset [Finite V] (F : SimpleGraph V) :
    Finset { F' : SimpleGraph V // F ≤ F' } := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun G H h ↦ by
      ext u v; exact iff_of_eq (congrFun (congrFun h u) v)
  exact (Set.finite_univ (α := { F' : SimpleGraph V // F ≤ F' })).toFinset

/-- Every supergraph `F' ≥ F` belongs to `supergraphFinset F`. -/
@[simp]
theorem mem_supergraphFinset [Finite V] {F : SimpleGraph V}
    {F' : { F' : SimpleGraph V // F ≤ F' }} :
    F' ∈ supergraphFinset F := by
  simp [supergraphFinset]

/-- Decomposition of `emb(F, G)` into strong embeddings of supergraphs `F' ≥ F` on the same vertex
set `V`. -/
theorem embCount_eq_sum_sEmbCount_supergraphs [Finite V] [Finite W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    embCount F G = ∑ F' ∈ supergraphFinset F, sEmbCount F'.1 G := by
  have := finite_copy F G
  refine natCard_eq_sum_fiber (supergraphFinset F)
    (fun f : F.Copy G ↦ ⟨G.comap f, fun _ _ h ↦ f.toHom.map_rel h⟩)
    (fun _ ↦ mem_supergraphFinset)
    (fun F' ↦ sEmbCount F'.1 G) fun ⟨F', hle⟩ _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun ⟨f, hcomap⟩ ↦
        { toFun := f
          inj' := f.injective
          map_rel_iff' := by
            intro a b
            have h1 : G.comap f = F' := congrArg Subtype.val hcomap
            exact iff_of_eq (congrArg (fun H : SimpleGraph V ↦ H.Adj a b) h1) }
      invFun := fun g ↦
        ⟨⟨⟨g, fun h ↦ g.map_rel_iff.mpr (hle h)⟩, g.injective⟩,
         Subtype.ext (by ext u v; exact g.map_rel_iff)⟩
      left_inv := fun ⟨f, _⟩ ↦ by apply Subtype.ext; ext v; rfl
      right_inv := fun g ↦ by ext v; rfl }

/-- If `G` and `H` agree on `s-hom(F, ·)` for all `|V(F)| ≤ m`, they agree on `s-emb(F, ·)` for
all `|V(F)| ≤ m`. -/
theorem sEmbCount_eq_of_forall_sHomCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hs : ∀ F : FinGraph, F.n ≤ m → sHomCount F.graph G = sHomCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → sEmbCount F.graph G = sEmbCount F.graph H := by
  classical
  have hstrong : ∀ k ≤ m, ∀ F : FinGraph, F.n = k →
      sEmbCount F.graph G = sEmbCount F.graph H := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm F hFn
      have hsumG := sHomCount_eq_sum_sEmbCount_quotient F.graph G
      have hsumH := sHomCount_eq_sum_sEmbCount_quotient F.graph H
      have hbot : IsTwinSetoid F.graph ⊥ :=
        ⟨fun _ _ h hadj ↦ F.graph.loopless.irrefl _ (h ▸ hadj), fun _ _ _ h ↦ h ▸ Iff.rfl⟩
      let botElem : { s : Setoid (Fin F.n) // IsTwinSetoid F.graph s } := ⟨⊥, hbot⟩
      have hsplitG := Finset.add_sum_erase (twinSetoidFinset F.graph)
        (fun s ↦ sEmbCount (strongQuotientGraph F.graph s.1 s.2) G)
        mem_twinSetoidFinset (a := botElem)
      have hsplitH := Finset.add_sum_erase (twinSetoidFinset F.graph)
        (fun s ↦ sEmbCount (strongQuotientGraph F.graph s.1 s.2) H)
        mem_twinSetoidFinset (a := botElem)
      have hrest :
          ∑ s ∈ (twinSetoidFinset F.graph).erase botElem,
            sEmbCount (strongQuotientGraph F.graph s.1 s.2) G =
          ∑ s ∈ (twinSetoidFinset F.graph).erase botElem,
            sEmbCount (strongQuotientGraph F.graph s.1 s.2) H := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsne : s.1 ≠ ⊥ := fun heq ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext heq)
        have hlt : Fintype.card (Quotient s.1) < k := by
          have hlt' := card_quotient_lt_of_ne_bot s.1 hsne
          rw [Fintype.card_fin] at hlt'
          omega
        have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
        let Q := FinGraph.ofSimpleGraph (strongQuotientGraph F.graph s.1 s.2)
        have hQiso := FinGraph.isoOfSimpleGraph (strongQuotientGraph F.graph s.1 s.2)
        rw [← sEmbCount_congr hQiso Iso.refl, ← sEmbCount_congr hQiso Iso.refl]
        have hQn : Q.n = Fintype.card (Quotient s.1) := FinGraph.ofSimpleGraph_n _
        exact ih Q.n (hQn ▸ hlt) (le_trans (Nat.le_of_lt (hQn ▸ hlt)) hkm) Q rfl
      have hshF : sHomCount F.graph G = sHomCount F.graph H := hs F (hFn ▸ hkm)
      rw [hsumG, hsumH, ← hsplitG, ← hsplitH, hrest] at hshF
      have hbotEq := Nat.add_right_cancel hshF
      rw [← sEmbCount_congr (strongQuotientBotIso F.graph) Iso.refl,
        ← sEmbCount_congr (strongQuotientBotIso F.graph) Iso.refl]
      exact hbotEq
  intro F hFm
  exact hstrong F.n hFm F rfl

/-- If `G` and `H` agree on `s-emb(F, ·)` for all `|V(F)| ≤ m`, they agree on `s-hom(F, ·)` for
all `|V(F)| ≤ m`. -/
theorem sHomCount_eq_of_forall_sEmbCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hs : ∀ F : FinGraph, F.n ≤ m → sEmbCount F.graph G = sEmbCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → sHomCount F.graph G = sHomCount F.graph H := by
  classical
  intro F hFm
  rw [sHomCount_eq_sum_sEmbCount_quotient, sHomCount_eq_sum_sEmbCount_quotient]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
  let Q := FinGraph.ofSimpleGraph (strongQuotientGraph F.graph s.1 s.2)
  have hQiso := FinGraph.isoOfSimpleGraph (strongQuotientGraph F.graph s.1 s.2)
  rw [← sEmbCount_congr hQiso Iso.refl, ← sEmbCount_congr hQiso Iso.refl]
  refine hs Q (le_trans ?_ hFm)
  rw [FinGraph.ofSimpleGraph_n]
  simpa using card_quotient_le s.1

/-- If `G` and `H` agree on `emb(F, ·)` for all `|V(F)| ≤ m`, they agree on `s-emb(F, ·)` for
all `|V(F)| ≤ m`. -/
theorem sEmbCount_eq_of_forall_embCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (he : ∀ F : FinGraph, F.n ≤ m → embCount F.graph G = embCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → sEmbCount F.graph G = sEmbCount F.graph H := by
  classical
  intro F hFm
  have hind : ∀ d : ℕ, ∀ F₀ : SimpleGraph (Fin F.n),
      Nat.card F₀ᶜ.edgeSet = d → sEmbCount F₀ G = sEmbCount F₀ H := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro F₀ hd
      have hG := embCount_eq_sum_sEmbCount_supergraphs F₀ G
      have hH := embCount_eq_sum_sEmbCount_supergraphs F₀ H
      let selfElem : { F' : SimpleGraph (Fin F.n) // F₀ ≤ F' } := ⟨F₀, le_rfl⟩
      have hsplitG := Finset.add_sum_erase (supergraphFinset F₀)
        (fun F' ↦ sEmbCount F'.1 G) mem_supergraphFinset (a := selfElem)
      have hsplitH := Finset.add_sum_erase (supergraphFinset F₀)
        (fun F' ↦ sEmbCount F'.1 H) mem_supergraphFinset (a := selfElem)
      have hrest :
          ∑ F' ∈ (supergraphFinset F₀).erase selfElem, sEmbCount F'.1 G =
          ∑ F' ∈ (supergraphFinset F₀).erase selfElem, sEmbCount F'.1 H := by
        refine Finset.sum_congr rfl fun F' hF' ↦ ?_
        have hne : F'.1 ≠ F₀ := fun h ↦ (Finset.mem_erase.mp hF').1 (Subtype.ext h)
        have hlt_c : Nat.card F'.1ᶜ.edgeSet < d := by
          rw [← hd, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hssub : F'.1ᶜ.edgeFinset ⊂ F₀ᶜ.edgeFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e hmem ↦ ?_, fun heq ↦ hne ?_⟩
            · rw [mem_edgeFinset] at hmem ⊢
              obtain ⟨u, v⟩ := e
              rw [mem_edgeSet, compl_adj] at hmem ⊢
              exact ⟨hmem.1, fun h0 ↦ hmem.2 (F'.2 h0)⟩
            · have hceq : F'.1ᶜ = F₀ᶜ := by
                rw [← edgeSet_inj]
                ext e
                simpa [mem_edgeFinset] using Finset.ext_iff.mp heq e
              exact compl_injective hceq
          have hltF := Finset.card_lt_card hssub
          simpa [edgeFinset, Fintype.card_coe] using hltF
        exact ih _ hlt_c F'.1 rfl
      have hemb0 : embCount F₀ G = embCount F₀ H := he ⟨F.n, F.hn, F₀⟩ hFm
      rw [hG, hH, ← hsplitG, ← hsplitH, hrest] at hemb0
      exact Nat.add_right_cancel hemb0
  exact hind _ F.graph rfl

/-- If `G` and `H` agree on `s-emb(F, ·)` for all `|V(F)| ≤ m`, they agree on `emb(F, ·)` for
all `|V(F)| ≤ m`. -/
theorem embCount_eq_of_forall_sEmbCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hs : ∀ F : FinGraph, F.n ≤ m → sEmbCount F.graph G = sEmbCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → embCount F.graph G = embCount F.graph H := by
  classical
  intro F hFm
  rw [embCount_eq_sum_sEmbCount_supergraphs, embCount_eq_sum_sEmbCount_supergraphs]
  refine Finset.sum_congr rfl fun F' _ ↦ hs ⟨F.n, F.hn, F'.1⟩ hFm

/-- If `G` and `H` agree on `emb(F, ·)` for all `|V(F)| ≤ m`, they agree on `hom(F, ·)` for
all `|V(F)| ≤ m`. -/
theorem homCount_eq_of_forall_embCount_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (he : ∀ F : FinGraph, F.n ≤ m → embCount F.graph G = embCount F.graph H) :
    ∀ F : FinGraph, F.n ≤ m → homCount F.graph G = homCount F.graph H := by
  classical
  intro F hFm
  rw [homCount_eq_sum_embCount_quotient, homCount_eq_sum_embCount_quotient]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have : Nonempty (Quotient s.1) := ⟨Quotient.mk s.1 ⟨0, F.hn⟩⟩
  let Q := FinGraph.ofSimpleGraph (quotientGraph F.graph s.1 s.2)
  have hQiso := FinGraph.isoOfSimpleGraph (quotientGraph F.graph s.1 s.2)
  rw [← embCount_congr hQiso Iso.refl, ← embCount_congr hQiso Iso.refl]
  refine he Q (le_trans ?_ hFm)
  rw [FinGraph.ofSimpleGraph_n]
  simpa using card_quotient_le s.1

end StrongAndSupergraphDecompositions

section Section3Results

/-- Generic equivalence between accepting sets `X ⊆ ℕ^k` and pairwise distinguishability. -/
theorem exists_accepting_set_iff {α : Type*} {k : ℕ} (eval : α → Fin k → ℕ) (C : α → Prop) :
    (∃ X : Set (Fin k → ℕ), ∀ G, C G ↔ eval G ∈ X) ↔
      ∀ G H, eval G = eval H → (C G ↔ C H) := by
  constructor
  · rintro ⟨X, hX⟩ G H heq
    rw [hX G, hX H, heq]
  · intro hpair
    refine ⟨{ v | ∃ G, C G ∧ eval G = v }, fun G ↦ ?_⟩
    constructor
    · intro hG; exact ⟨G, hG, rfl⟩
    · rintro ⟨H, hH, heq⟩; exact (hpair H G heq).mp hH

/-- Pairwise-indistinguishability characterization of `HasHomAlgorithm` (Section 3, line 118). -/
theorem hasHomAlgorithm_iff_pairwise {C : FinGraph → Prop} :
    HasHomAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        ∀ G H : FinGraph,
          (∀ i, homCount (F i).graph G.graph = homCount (F i).graph H.graph) →
          (C G ↔ C H) := by
  simp only [hasHomAlgorithm_iff, exists_accepting_set_iff, funext_iff]

/-- Pairwise characterization of `HasHomAlgorithmBounded`. -/
theorem hasHomAlgorithmBounded_iff_pairwise {m : ℕ} {C : FinGraph → Prop} :
    HasHomAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G H : FinGraph,
          (∀ i, homCount (F i).graph G.graph = homCount (F i).graph H.graph) →
          (C G ↔ C H) := by
  rw [hasHomAlgorithmBounded_iff]
  constructor
  · rintro ⟨k, hk, F, X, hbd, hX⟩
    exact ⟨k, hk, F, hbd, fun G H heq ↦ by
      rw [hX G, hX H, funext heq]⟩
  · rintro ⟨k, hk, F, hbd, hpair⟩
    obtain ⟨X, hX⟩ := (exists_accepting_set_iff (fun G i ↦ homCount (F i).graph G.graph) C).mpr
      (fun G H heq ↦ hpair G H (fun i ↦ congrFun heq i))
    exact ⟨k, hk, F, X, hbd, hX⟩

/-- Pairwise characterization of `HasEmbAlgorithmBounded`. -/
theorem hasEmbAlgorithmBounded_iff_pairwise {m : ℕ} {C : FinGraph → Prop} :
    HasEmbAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G H : FinGraph,
          (∀ i, embCount (F i).graph G.graph = embCount (F i).graph H.graph) →
          (C G ↔ C H) := by
  rw [hasEmbAlgorithmBounded_iff]
  constructor
  · rintro ⟨k, hk, F, X, hbd, hX⟩
    exact ⟨k, hk, F, hbd, fun G H heq ↦ by
      rw [hX G, hX H, funext heq]⟩
  · rintro ⟨k, hk, F, hbd, hpair⟩
    obtain ⟨X, hX⟩ := (exists_accepting_set_iff (fun G i ↦ embCount (F i).graph G.graph) C).mpr
      (fun G H heq ↦ hpair G H (fun i ↦ congrFun heq i))
    exact ⟨k, hk, F, X, hbd, hX⟩

/-- Pairwise characterization of `HasSHomAlgorithmBounded`. -/
theorem hasSHomAlgorithmBounded_iff_pairwise {m : ℕ} {C : FinGraph → Prop} :
    HasSHomAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G H : FinGraph,
          (∀ i, sHomCount (F i).graph G.graph = sHomCount (F i).graph H.graph) →
          (C G ↔ C H) := by
  rw [hasSHomAlgorithmBounded_iff]
  constructor
  · rintro ⟨k, hk, F, X, hbd, hX⟩
    exact ⟨k, hk, F, hbd, fun G H heq ↦ by
      rw [hX G, hX H, funext heq]⟩
  · rintro ⟨k, hk, F, hbd, hpair⟩
    obtain ⟨X, hX⟩ := (exists_accepting_set_iff (fun G i ↦ sHomCount (F i).graph G.graph) C).mpr
      (fun G H heq ↦ hpair G H (fun i ↦ congrFun heq i))
    exact ⟨k, hk, F, X, hbd, hX⟩

/-- Pairwise characterization of `HasSEmbAlgorithmBounded`. -/
theorem hasSEmbAlgorithmBounded_iff_pairwise {m : ℕ} {C : FinGraph → Prop} :
    HasSEmbAlgorithmBounded m C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        (∀ i, (F i).n ≤ m) ∧
        ∀ G H : FinGraph,
          (∀ i, sEmbCount (F i).graph G.graph = sEmbCount (F i).graph H.graph) →
          (C G ↔ C H) := by
  rw [hasSEmbAlgorithmBounded_iff]
  constructor
  · rintro ⟨k, hk, F, X, hbd, hX⟩
    exact ⟨k, hk, F, hbd, fun G H heq ↦ by
      rw [hX G, hX H, funext heq]⟩
  · rintro ⟨k, hk, F, hbd, hpair⟩
    obtain ⟨X, hX⟩ := (exists_accepting_set_iff (fun G i ↦ sEmbCount (F i).graph G.graph) C).mpr
      (fun G H heq ↦ hpair G H (fun i ↦ congrFun heq i))
    exact ⟨k, hk, F, X, hbd, hX⟩

/-- Pairwise characterization of `HasRightHomAlgorithm` (Definition 8.1). -/
theorem hasRightHomAlgorithm_iff_pairwise {C : FinGraph → Prop} :
    HasRightHomAlgorithm C ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (F : Fin k → FinGraph),
        ∀ G H : FinGraph,
          (∀ i, homCount G.graph (F i).graph = homCount H.graph (F i).graph) →
          (C G ↔ C H) := by
  simp only [hasRightHomAlgorithm_iff, exists_accepting_set_iff, funext_iff]

/-- Finite set of all `FinGraph`s with `1 ≤ n ≤ m`. -/
noncomputable def allFinGraphsLe (m : ℕ) : Finset FinGraph := by
  classical
  exact ((Finset.Icc 1 m).attach).biUnion fun ⟨n, hn⟩ ↦
    (Finset.univ : Finset (SimpleGraph (Fin n))).image
      fun G ↦ (⟨n, (Finset.mem_Icc.mp hn).1, G⟩ : FinGraph)

/-- Membership characterization for `allFinGraphsLe`. -/
theorem mem_allFinGraphsLe {m : ℕ} {F : FinGraph} :
    F ∈ allFinGraphsLe m ↔ F.n ≤ m := by
  classical
  simp only [allFinGraphsLe, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Finset.mem_univ, Subtype.exists, Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨_, hnm⟩, G, rfl⟩; exact hnm
  · intro hFm
    exact ⟨F.n, ⟨F.hn, hFm⟩, F.graph, by cases F; rfl⟩

/-- `allFinGraphsLe m` is nonempty whenever `1 ≤ m`. -/
theorem allFinGraphsLe_nonempty {m : ℕ} (hm : 1 ≤ m) : (allFinGraphsLe m).Nonempty :=
  ⟨FinGraph.complete 1 Nat.one_pos, mem_allFinGraphsLe.mpr hm⟩

private lemma hasHom_iff_hasSEmb_bounded {m : ℕ} (hm : 1 ≤ m) (C : FinGraph → Prop) :
    (HasHomAlgorithmBounded m C ↔ HasEmbAlgorithmBounded m C) ∧
    (HasEmbAlgorithmBounded m C ↔ HasSEmbAlgorithmBounded m C) := by
  classical
  let A := allFinGraphsLe m
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr (allFinGraphsLe_nonempty hm)
  let eA : Fin A.card ≃ { F // F ∈ A } := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let FA : Fin A.card → FinGraph := fun i ↦ (eA i).1
  have hFA_bd : ∀ i, (FA i).n ≤ m := fun i ↦ mem_allFinGraphsLe.mp (eA i).2
  have hFA_all : ∀ F : FinGraph, F.n ≤ m → ∃ i, FA i = F := fun F hFm ↦
    ⟨eA.symm ⟨F, mem_allFinGraphsLe.mpr hFm⟩, by simp [FA]⟩
  constructor
  · rw [hasHomAlgorithmBounded_iff_pairwise, hasEmbAlgorithmBounded_iff_pairwise]
    constructor
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine homCount_eq_of_forall_embCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine embCount_eq_of_forall_homCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i
  · rw [hasEmbAlgorithmBounded_iff_pairwise, hasSEmbAlgorithmBounded_iff_pairwise]
    constructor
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine embCount_eq_of_forall_sEmbCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine sEmbCount_eq_of_forall_embCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i

/-- **Proposition 3.4 & Remark 3.5 (bounded-size 5-way equivalence)**: for every `m ≥ 1` and graph
class `C`, the existence of a `hom`, `emb`, `s-hom`, or `s-emb` algorithm for `C` using graphs of
at most `m` vertices is equivalent to each other and to the existence of a `hom` algorithm for
`C^c` using graphs of at most `m` vertices. -/
theorem proposition_3_4_bounded {m : ℕ} (hm : 1 ≤ m) (C : FinGraph → Prop) :
    (HasHomAlgorithmBounded m C ↔ HasEmbAlgorithmBounded m C) ∧
    (HasEmbAlgorithmBounded m C ↔ HasSEmbAlgorithmBounded m C) ∧
    (HasSHomAlgorithmBounded m C ↔ HasSEmbAlgorithmBounded m C) ∧
    (HasSEmbAlgorithmBounded m C ↔ HasHomAlgorithmBounded m (complClass C)) := by
  classical
  let A := allFinGraphsLe m
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr (allFinGraphsLe_nonempty hm)
  let eA : Fin A.card ≃ { F // F ∈ A } := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let FA : Fin A.card → FinGraph := fun i ↦ (eA i).1
  have hFA_bd : ∀ i, (FA i).n ≤ m := fun i ↦ mem_allFinGraphsLe.mp (eA i).2
  have hFA_all : ∀ F : FinGraph, F.n ≤ m → ∃ i, FA i = F := fun F hFm ↦
    ⟨eA.symm ⟨F, mem_allFinGraphsLe.mpr hFm⟩, by simp [FA]⟩
  have ⟨h_hom_emb, h_emb_semb⟩ := hasHom_iff_hasSEmb_bounded hm C
  have h_shom_semb : HasSHomAlgorithmBounded m C ↔ HasSEmbAlgorithmBounded m C := by
    rw [hasSHomAlgorithmBounded_iff_pairwise, hasSEmbAlgorithmBounded_iff_pairwise]
    constructor
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine sHomCount_eq_of_forall_sEmbCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i
    · rintro ⟨k, _, F, hbd, hpair⟩
      refine ⟨A.card, hApos, FA, hFA_bd, fun G H heq ↦ hpair G H fun j ↦ ?_⟩
      refine sEmbCount_eq_of_forall_sHomCount_eq (m := m) (fun F' hF' ↦ ?_) (F j) (hbd j)
      obtain ⟨i, rfl⟩ := hFA_all F' hF'; exact heq i
  have h_semb_compl : HasSEmbAlgorithmBounded m C ↔ HasSEmbAlgorithmBounded m (complClass C) := by
    rw [hasSEmbAlgorithmBounded_iff_pairwise, hasSEmbAlgorithmBounded_iff_pairwise]
    constructor
    · rintro ⟨k, hk, F, hbd, hpair⟩
      refine ⟨k, hk, fun i ↦ (F i).compl, hbd, fun G H heq ↦ ?_⟩
      simp only [complClass_iff]
      refine hpair G.compl H.compl fun i ↦ ?_
      have hi : sEmbCount (F i).graphᶜ G.graph = sEmbCount (F i).graphᶜ H.graph := heq i
      change sEmbCount (F i).graph G.graphᶜ = sEmbCount (F i).graph H.graphᶜ
      have hG : sEmbCount (F i).graph G.graphᶜ = sEmbCount (F i).graphᶜ G.graph := by
        rw [← sEmbCount_compl, _root_.compl_compl]
      have hH : sEmbCount (F i).graph H.graphᶜ = sEmbCount (F i).graphᶜ H.graph := by
        rw [← sEmbCount_compl, _root_.compl_compl]
      rw [hG, hH]
      exact hi
    · rintro ⟨k, hk, F, hbd, hpair⟩
      refine ⟨k, hk, fun i ↦ (F i).compl, hbd, fun G H heq ↦ ?_⟩
      have h1 := hpair G.compl H.compl fun i ↦ by
        have hi : sEmbCount (F i).graphᶜ G.graph = sEmbCount (F i).graphᶜ H.graph := heq i
        change sEmbCount (F i).graph G.graphᶜ = sEmbCount (F i).graph H.graphᶜ
        have hG : sEmbCount (F i).graph G.graphᶜ = sEmbCount (F i).graphᶜ G.graph := by
          rw [← sEmbCount_compl, _root_.compl_compl]
        have hH : sEmbCount (F i).graph H.graphᶜ = sEmbCount (F i).graphᶜ H.graph := by
          rw [← sEmbCount_compl, _root_.compl_compl]
        rw [hG, hH]
        exact hi
      simpa [complClass_iff] using h1
  have ⟨h1c, h2c⟩ := hasHom_iff_hasSEmb_bounded hm (complClass C)
  exact ⟨h_hom_emb, h_emb_semb, h_shom_semb, h_semb_compl.trans (h1c.trans h2c).symm⟩

private lemma exists_bound_of_fin {k : ℕ} (hk : 1 ≤ k) (F : Fin k → FinGraph) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i, (F i).n ≤ m := by
  let m := Finset.univ.sup (fun i : Fin k ↦ (F i).n)
  have hm : 1 ≤ m := le_trans (F ⟨0, hk⟩).hn (Finset.le_sup (f := fun i ↦ (F i).n)
    (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  exact ⟨m, hm, fun i ↦ Finset.le_sup (f := fun j ↦ (F j).n) (Finset.mem_univ i)⟩

/-- **Proposition 3.4**: for any graph class `C`, the existence of a `hom`, `emb`, `s-hom`, or
`s-emb` algorithm for `C` and the existence of a `hom` algorithm for `C^c` are all equivalent. -/
theorem proposition_3_4 (C : FinGraph → Prop) :
    (HasHomAlgorithm C ↔ HasEmbAlgorithm C) ∧
    (HasEmbAlgorithm C ↔ HasSEmbAlgorithm C) ∧
    (HasSHomAlgorithm C ↔ HasSEmbAlgorithm C) ∧
    (HasSEmbAlgorithm C ↔ HasHomAlgorithm (complClass C)) := by
  have h1 : HasHomAlgorithm C ↔ ∃ m, 1 ≤ m ∧ HasHomAlgorithmBounded m C := by
    rw [hasHomAlgorithm_iff]
    constructor
    · rintro ⟨k, hk, F, X, hX⟩
      obtain ⟨m, hm, hbd⟩ := exists_bound_of_fin hk F
      exact ⟨m, hm, hasHomAlgorithmBounded_iff.mpr ⟨k, hk, F, X, hbd, hX⟩⟩
    · rintro ⟨_, _, h⟩
      obtain ⟨k, hk, F, X, _, hX⟩ := hasHomAlgorithmBounded_iff.mp h
      exact ⟨k, hk, F, X, hX⟩
  have h2 : HasEmbAlgorithm C ↔ ∃ m, 1 ≤ m ∧ HasEmbAlgorithmBounded m C := by
    rw [hasEmbAlgorithm_iff]
    constructor
    · rintro ⟨k, hk, F, X, hX⟩
      obtain ⟨m, hm, hbd⟩ := exists_bound_of_fin hk F
      exact ⟨m, hm, hasEmbAlgorithmBounded_iff.mpr ⟨k, hk, F, X, hbd, hX⟩⟩
    · rintro ⟨_, _, h⟩
      obtain ⟨k, hk, F, X, _, hX⟩ := hasEmbAlgorithmBounded_iff.mp h
      exact ⟨k, hk, F, X, hX⟩
  have h3 : HasSHomAlgorithm C ↔ ∃ m, 1 ≤ m ∧ HasSHomAlgorithmBounded m C := by
    rw [hasSHomAlgorithm_iff]
    constructor
    · rintro ⟨k, hk, F, X, hX⟩
      obtain ⟨m, hm, hbd⟩ := exists_bound_of_fin hk F
      exact ⟨m, hm, hasSHomAlgorithmBounded_iff.mpr ⟨k, hk, F, X, hbd, hX⟩⟩
    · rintro ⟨_, _, h⟩
      obtain ⟨k, hk, F, X, _, hX⟩ := hasSHomAlgorithmBounded_iff.mp h
      exact ⟨k, hk, F, X, hX⟩
  have h4 : HasSEmbAlgorithm C ↔ ∃ m, 1 ≤ m ∧ HasSEmbAlgorithmBounded m C := by
    rw [hasSEmbAlgorithm_iff]
    constructor
    · rintro ⟨k, hk, F, X, hX⟩
      obtain ⟨m, hm, hbd⟩ := exists_bound_of_fin hk F
      exact ⟨m, hm, hasSEmbAlgorithmBounded_iff.mpr ⟨k, hk, F, X, hbd, hX⟩⟩
    · rintro ⟨_, _, h⟩
      obtain ⟨k, hk, F, X, _, hX⟩ := hasSEmbAlgorithmBounded_iff.mp h
      exact ⟨k, hk, F, X, hX⟩
  have h5 : HasHomAlgorithm (complClass C) ↔
      ∃ m, 1 ≤ m ∧ HasHomAlgorithmBounded m (complClass C) := by
    rw [hasHomAlgorithm_iff]
    constructor
    · rintro ⟨k, hk, F, X, hX⟩
      obtain ⟨m, hm, hbd⟩ := exists_bound_of_fin hk F
      exact ⟨m, hm, hasHomAlgorithmBounded_iff.mpr ⟨k, hk, F, X, hbd, hX⟩⟩
    · rintro ⟨_, _, h⟩
      obtain ⟨k, hk, F, X, _, hX⟩ := hasHomAlgorithmBounded_iff.mp h
      exact ⟨k, hk, F, X, hX⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h2]; exact exists_congr fun m ↦ and_congr_right fun hm ↦
      (proposition_3_4_bounded hm C).1
  · rw [h2, h4]; exact exists_congr fun m ↦ and_congr_right fun hm ↦
      (proposition_3_4_bounded hm C).2.1
  · rw [h3, h4]; exact exists_congr fun m ↦ and_congr_right fun hm ↦
      (proposition_3_4_bounded hm C).2.2.1
  · rw [h4, h5]; exact exists_congr fun m ↦ and_congr_right fun hm ↦
      (proposition_3_4_bounded hm C).2.2.2

/-- **Bounded-size realization lemma** (underlying Remark 3.2): for any finite tuple `F` of graphs
and any graph `G`, there exists a graph `G'` on at most `max 1 (∑ i, hom(F_i, G) * |V(F_i)|)`
vertices having the exact same `hom(F_i, ·)` values as `G`. -/
theorem exists_small_graph_same_homCount {k : ℕ} (F : Fin k → FinGraph) (G : FinGraph) :
    ∃ G' : FinGraph,
      G'.n ≤ max 1 (∑ i : Fin k, homCount (F i).graph G.graph * (F i).n) ∧
      ∀ i : Fin k, homCount (F i).graph G'.graph = homCount (F i).graph G.graph := by
  classical
  by_cases hall : ∀ i : Fin k, homCount (F i).graph G.graph = 0
  · refine ⟨FinGraph.complete 1 Nat.one_pos, le_max_left _ _, fun i ↦ ?_⟩
    rw [hall i, homCount_eq_zero_iff]
    refine ⟨fun f ↦ ?_⟩
    have hno : ∀ u v, ¬ (F i).graph.Adj u v := fun u v huv ↦ by
      have h1 : (completeGraph (Fin 1)).Adj (f u) (f v) := f.map_rel huv
      exact (completeGraph (Fin 1)).loopless.irrefl _
        (Subsingleton.elim (α := Fin 1) (f u) (f v) ▸ h1)
    have hconst : (F i).graph →g G.graph :=
      ⟨fun _ ↦ ⟨0, G.hn⟩, fun h ↦ (hno _ _ h).elim⟩
    exact (homCount_eq_zero_iff.mp (hall i)).false hconst
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hpos : 0 < homCount (F i₀).graph G.graph := Nat.pos_of_ne_zero hi₀
    obtain ⟨f₀⟩ := homCount_pos_iff.mp hpos
    have hfin : ∀ i : Fin k, Fintype ((F i).graph →g G.graph) :=
      fun i ↦ Fintype.ofFinite _
    let U : Finset (Fin G.n) :=
      Finset.univ.biUnion fun i : Fin k ↦
        (Finset.univ : Finset ((F i).graph →g G.graph)).biUnion fun f ↦
          Finset.univ.image (fun v : Fin (F i).n ↦ f v)
    have hUne : U.Nonempty := by
      refine ⟨f₀ ⟨0, (F i₀).hn⟩, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨f₀, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hUcard : U.card ≤ ∑ i : Fin k, homCount (F i).graph G.graph * (F i).n := by
      calc U.card
          ≤ ∑ i : Fin k, ((Finset.univ : Finset ((F i).graph →g G.graph)).biUnion
              fun f ↦ Finset.univ.image (fun v : Fin (F i).n ↦ f v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin k, ∑ _f : (F i).graph →g G.graph,
              (Finset.univ.image (fun v : Fin (F i).n ↦ _f v)).card :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ i : Fin k, ∑ _f : (F i).graph →g G.graph, (F i).n :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun f _ ↦ by
              simpa using Finset.card_image_le (f := fun v : Fin (F i).n ↦ f v)
                (s := Finset.univ)
        _ = ∑ i : Fin k, homCount (F i).graph G.graph * (F i).n := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [homCount_eq_card_hom, Nat.card_eq_fintype_card]
    have : Nonempty (U : Set (Fin G.n)) := ⟨⟨hUne.choose, Finset.mem_coe.mpr hUne.choose_spec⟩⟩
    let G' := FinGraph.ofSimpleGraph (G.graph.induce (U : Set (Fin G.n)))
    have hG'iso := FinGraph.isoOfSimpleGraph (G.graph.induce (U : Set (Fin G.n)))
    refine ⟨G', le_trans (by
        rw [FinGraph.ofSimpleGraph_n]; simpa [Fintype.card_coe] using hUcard)
        (le_max_right _ _), fun i ↦ ?_⟩
    rw [homCount_congr Iso.refl hG'iso]
    refine Nat.card_congr
      { toFun := fun f ↦ (Embedding.induce (U : Set (Fin G.n))).toHom.comp f
        invFun := fun f ↦
          ⟨fun v ↦ ⟨f v, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _,
              Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩⟩)⟩,
           fun hadj ↦ f.map_rel hadj⟩
        left_inv := fun f ↦ by ext v; rfl
        right_inv := fun f ↦ by ext v; rfl }

/-- **Remark 3.2**: if `C` has a hom algorithm `(k, F, X)`, then the accepting set `X` can be
replaced by the canonical bounded-search set `X'` ranging over `allFinGraphsLe`, which is
effectively decidable whenever `C` is decidable. -/
theorem remark_3_2_canonical_accepting_set {C : FinGraph → Prop} {k : ℕ}
    (F : Fin k → FinGraph) (X : Set (Fin k → ℕ))
    (hX : ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X) :
    let X' : Set (Fin k → ℕ) :=
      { v | ∃ G ∈ allFinGraphsLe (max 1 (∑ i, v i * (F i).n)),
          (fun i ↦ homCount (F i).graph G.graph) = v ∧ C G }
    ∀ G : FinGraph, C G ↔ (fun i ↦ homCount (F i).graph G.graph) ∈ X' := by
  intro X' G
  constructor
  · intro hG
    obtain ⟨G', hG'n, hG'hom⟩ := exists_small_graph_same_homCount F G
    refine ⟨G', mem_allFinGraphsLe.mpr hG'n, funext hG'hom, ?_⟩
    rw [hX G', show (fun i ↦ homCount (F i).graph G'.graph) =
        (fun i ↦ homCount (F i).graph G.graph) from funext hG'hom]
    exact (hX G).mp hG
  · rintro ⟨H, _, heq, hH⟩
    rw [hX G, ← heq]
    exact (hX H).mp hH

/-- **Examples 3.3 (a)**: for any set `X ⊆ ℕ`, the class `{G | |V(G)| ∈ X}` has a `hom` algorithm
with `k = 1` and `F₁ = K₁`. -/
theorem example_3_3_a (X : Set ℕ) :
    HasHomAlgorithm (fun G : FinGraph ↦ G.n ∈ X) := by
  rw [hasHomAlgorithm_iff]
  refine ⟨1, le_rfl, fun _ ↦ FinGraph.complete 1 Nat.one_pos,
    { v | v 0 ∈ X }, fun G ↦ ?_⟩
  simp [homCount_finGraph_complete_one_left, Nat.card_eq_fintype_card]

/-- **Examples 3.3 (b)**: every isomorphism-closed class `C` containing only finitely many graphs up
to isomorphism has a `hom` algorithm (via Theorem 2.2). -/
theorem example_3_3_b {C : FinGraph → Prop} (hiso : IsIsoClosed C)
    (hfin : ∃ S : Finset FinGraph, ∀ G : FinGraph, C G → ∃ H ∈ S, G.Iso H) :
    HasHomAlgorithm C := by
  classical
  obtain ⟨S, hS⟩ := hfin
  let m := max 1 (S.sup FinGraph.n)
  have hm : 1 ≤ m := le_max_left _ _
  let A := allFinGraphsLe m
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr (allFinGraphsLe_nonempty hm)
  let eA : Fin A.card ≃ { F // F ∈ A } := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  rw [hasHomAlgorithm_iff_pairwise]
  refine ⟨A.card, hApos, fun i ↦ (eA i).1, fun G H heq ↦ ?_⟩
  have hsame : ∀ F : FinGraph, F.n ≤ m → homCount F.graph G.graph = homCount F.graph H.graph := by
    intro F hFm
    have h1 := heq (eA.symm ⟨F, mem_allFinGraphsLe.mpr hFm⟩)
    dsimp only at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  constructor
  · intro hG
    obtain ⟨G₀, hG₀S, hGG₀⟩ := hS G hG
    have hGn : G.n ≤ m := by
      rw [hGG₀.card_eq]
      exact le_trans (Finset.le_sup (f := FinGraph.n) hG₀S) (le_max_right _ _)
    have hGH : G.Iso H := lovasz_isomorphism_finGraph fun F hF ↦
      hsame F (le_trans hF (le_trans (min_le_left _ _) hGn))
    exact (hiso.iff_of_iso hGH).mp hG
  · intro hH
    obtain ⟨H₀, hH₀S, hHH₀⟩ := hS H hH
    have hHn : H.n ≤ m := by
      rw [hHH₀.card_eq]
      exact le_trans (Finset.le_sup (f := FinGraph.n) hH₀S) (le_max_right _ _)
    have hGH : G.Iso H := lovasz_isomorphism_finGraph fun F hF ↦
      hsame F (le_trans hF (le_trans (min_le_right _ _) hHn))
    exact (hiso.iff_of_iso hGH).mpr hH

/-- **Examples 3.3 (c)**: if `C` has a `hom` algorithm, then its logical complement `C^{comp}` also
has a `hom` algorithm. -/
theorem example_3_3_c {C : FinGraph → Prop} (hC : HasHomAlgorithm C) :
    HasHomAlgorithm (negClass C) := by
  obtain ⟨k, hk, F, X, hX⟩ := hasHomAlgorithm_iff.mp hC
  exact hasHomAlgorithm_iff.mpr ⟨k, hk, F, Xᶜ, fun G ↦ by simp [negClass_iff, hX G]⟩

end Section3Results

end Papers.lipics_mfcs_2022_32
