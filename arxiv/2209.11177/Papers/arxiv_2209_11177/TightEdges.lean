module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11177.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Edges, Covering Facts, Dissociation, Extended Dissociation, and Tight Edges

Formalizes Section 3 and Appendix `apx:basic` of Antoine Amarilli,
*"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`):

* Covering facts (`coveringFacts`), edges (`IsEdge`), directional edge types (`edgeType`,
  `instantiateEdgeType`), edge copying (`copyEdge`), Example 3.1 (`example_3_1_copyEdge`),
  left/right incident facts (`leftIncidentFacts`, `rightIncidentFacts`, `incidentFacts`,
  `nonIncidentFacts`), non-leaf edges (`IsNonLeafEdge`), leaf edges (`IsLeafEdge`), and non-edges
  (`IsNonEdge`) (`basic.tex:15–58, 138–144`).
* Dissociation (`dissocWith`, `dissoc`), extended dissociation (`extDissoc`), Claim 3.3
  (`dissocWith_hasHom`, `dissoc_hasHom`, `extDissoc_hasHom`), preservation of homomorphism-closed
  queries under extended dissociation of leaf edges and non-edges
  (`hasHom_extDissoc_of_not_isNonLeafEdge`, `extDissoc_iff_of_not_isNonLeafEdge`), and edge
  removal (`not_isEdge_dissoc`, `not_isEdge_extDissoc`) (`basic.tex:71–85, 137–164`).
* Tight edges (`Query.IsTightEdge`, `Query.HasTightEdge`) and the complete proof of **Theorem 3.4**
  (`exists_tightEdge_of_isUnbounded`) under standard Lean axioms via terminating iterative
  dissociation and bounded star-forest reduction (`basic.tex:91–124`).
-/

public section

namespace Papers.arxiv_2209_11177

section Edges

variable {σ : Type}

/-- The **covering facts** of an ordered pair `(u, v)` in `I`: for `u ≠ v`, all facts of `I` of the
form `R(u, v)` or `R(v, u)` (empty when `u = v`, `basic.tex:15–18`). -/
def coveringFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  if u = v then ∅
  else I.filter fun F ↦ (F.fst = u ∧ F.snd = v) ∨ (F.fst = v ∧ F.snd = u)

theorem mem_coveringFacts {I : DBInstance σ} {u v : ℕ} {F : Fact σ} :
    F ∈ coveringFacts I u v ↔
      u ≠ v ∧ F ∈ I ∧ ((F.fst = u ∧ F.snd = v) ∨ (F.fst = v ∧ F.snd = u)) := by
  unfold coveringFacts
  split_ifs with h <;> simp [h]

theorem coveringFacts_subset (I : DBInstance σ) (u v : ℕ) : coveringFacts I u v ⊆ I :=
  fun _ hF ↦ (mem_coveringFacts.mp hF).2.1

theorem coveringFacts_comm (I : DBInstance σ) (u v : ℕ) :
    coveringFacts I u v = coveringFacts I v u := by
  ext F
  simp only [mem_coveringFacts, ne_comm, or_comm]

@[simp]
theorem coveringFacts_self (I : DBInstance σ) (u : ℕ) : coveringFacts I u u = ∅ := by
  simp [coveringFacts]

theorem coveringFacts_isBinary {I : DBInstance σ} {u v : ℕ} {F : Fact σ}
    (hF : F ∈ coveringFacts I u v) : F.IsBinary := by
  obtain ⟨hne, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_coveringFacts.mp hF
  · exact hne
  · exact hne.symm

theorem coveringFacts_uses_iff {I : DBInstance σ} {u v : ℕ} {F : Fact σ}
    (hF : F ∈ coveringFacts I u v) (x : ℕ) : F.Uses x ↔ x = u ∨ x = v := by
  obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_coveringFacts.mp hF <;>
    simp [Fact.uses_iff, h1, h2, or_comm]

/-- A fact of `I` lies in `coveringFacts I u v` (for `u ≠ v`) iff it uses both `u` and `v`. -/
theorem mem_coveringFacts_iff_uses {I : DBInstance σ} {u v : ℕ} (hne : u ≠ v) {F : Fact σ} :
    F ∈ coveringFacts I u v ↔ F ∈ I ∧ F.Uses u ∧ F.Uses v := by
  rw [mem_coveringFacts, Fact.uses_iff, Fact.uses_iff]
  constructor
  · rintro ⟨_, hF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨hF, by tauto, by tauto⟩
  · rintro ⟨hF, rfl | rfl, h1 | h2⟩
    · exact absurd h1.symm hne
    · exact ⟨hne, hF, Or.inl ⟨rfl, h2.symm⟩⟩
    · exact ⟨hne, hF, Or.inr ⟨h1.symm, rfl⟩⟩
    · exact absurd h2.symm hne

/-- An **edge** in `I` is an ordered pair `(u, v)` of distinct elements with at least one covering
fact in `I` (`basic.tex:15–18`). -/
@[expose]
def IsEdge (I : DBInstance σ) (u v : ℕ) : Prop :=
  u ≠ v ∧ (coveringFacts I u v).Nonempty

/-- Characterization of `IsEdge I u v` via `u ≠ v` and nonemptiness of `coveringFacts I u v`. -/
theorem isEdge_iff {I : DBInstance σ} {u v : ℕ} :
    IsEdge I u v ↔ u ≠ v ∧ (coveringFacts I u v).Nonempty :=
  Iff.rfl

instance instDecidableIsEdge (I : DBInstance σ) (u v : ℕ) : Decidable (IsEdge I u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (coveringFacts I u v).Nonempty))

theorem isEdge_comm {I : DBInstance σ} {u v : ℕ} : IsEdge I u v ↔ IsEdge I v u := by
  simp only [IsEdge, ne_comm, coveringFacts_comm I u v]

theorem IsEdge.ne {I : DBInstance σ} {u v : ℕ} (h : IsEdge I u v) : u ≠ v := h.1

theorem IsEdge.fst_mem_dom {I : DBInstance σ} {u v : ℕ} (h : IsEdge I u v) : u ∈ dom I := by
  obtain ⟨F, hF⟩ := h.2
  have ⟨hFI, hu, _⟩ := (mem_coveringFacts_iff_uses h.1).mp hF
  exact mem_dom.mpr ⟨F, hFI, hu⟩

theorem IsEdge.snd_mem_dom {I : DBInstance σ} {u v : ℕ} (h : IsEdge I u v) : v ∈ dom I :=
  (isEdge_comm.mp h).fst_mem_dom

theorem IsEdge.mono {I J : DBInstance σ} (hIJ : I ⊆ J) {u v : ℕ} (he : IsEdge I u v) :
    IsEdge J u v := by
  obtain ⟨hne, F, hF⟩ := he
  obtain ⟨_, hFI, hdir⟩ := mem_coveringFacts.mp hF
  exact ⟨hne, F, mem_coveringFacts.mpr ⟨hne, hIJ hFI, hdir⟩⟩

/-- Replace a single constant `src` by `dst`, leaving all other constants unchanged. -/
@[expose]
def replaceConst (src dst x : ℕ) : ℕ :=
  if x = src then dst else x

/-- `replaceConst` maps `src` to `dst`. -/
@[simp]
theorem replaceConst_self (src dst : ℕ) : replaceConst src dst src = dst :=
  ite_eq_left rfl

/-- `replaceConst` fixes every constant distinct from `src`. -/
theorem replaceConst_of_ne {src dst x : ℕ} (h : x ≠ src) : replaceConst src dst x = x :=
  ite_eq_right h

/-- Conditional-expression form of `replaceConst`. -/
theorem replaceConst_ite (src dst x : ℕ) :
    replaceConst src dst x = if x = src then dst else x :=
  rfl

/-- **Left-incident facts** of `(u, v)` in `I`: facts using `u` and not `v` (including unary facts
on `u`, `basic.tex:24,28`). -/
def leftIncidentFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  I.filter fun F ↦ F.Uses u ∧ ¬ F.Uses v

/-- **Right-incident facts** of `(u, v)` in `I`: facts using `v` and not `u` (including unary facts
on `v`, `basic.tex:25,28`). -/
def rightIncidentFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  I.filter fun F ↦ F.Uses v ∧ ¬ F.Uses u

/-- Facts of `I` using neither `u` nor `v`. -/
def nonIncidentFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  I.filter fun F ↦ ¬ F.Uses u ∧ ¬ F.Uses v

theorem rightIncidentFacts_eq_left (I : DBInstance σ) (u v : ℕ) :
    rightIncidentFacts I u v = leftIncidentFacts I v u := by
  ext F; simp [rightIncidentFacts, leftIncidentFacts]

theorem mem_leftIncidentFacts {I : DBInstance σ} {u v : ℕ} {F : Fact σ} :
    F ∈ leftIncidentFacts I u v ↔ F ∈ I ∧ F.Uses u ∧ ¬ F.Uses v :=
  Finset.mem_filter

theorem mem_rightIncidentFacts {I : DBInstance σ} {u v : ℕ} {F : Fact σ} :
    F ∈ rightIncidentFacts I u v ↔ F ∈ I ∧ F.Uses v ∧ ¬ F.Uses u :=
  Finset.mem_filter

theorem mem_nonIncidentFacts {I : DBInstance σ} {u v : ℕ} {F : Fact σ} :
    F ∈ nonIncidentFacts I u v ↔ F ∈ I ∧ ¬ F.Uses u ∧ ¬ F.Uses v :=
  Finset.mem_filter

/-- An edge `(u, v)` is a **non-leaf edge** if both `leftIncidentFacts I u v` and
`rightIncidentFacts I u v` are nonempty (`basic.tex:23–25`). -/
@[expose]
def IsNonLeafEdge (I : DBInstance σ) (u v : ℕ) : Prop :=
  IsEdge I u v ∧ (leftIncidentFacts I u v).Nonempty ∧ (rightIncidentFacts I u v).Nonempty

instance instDecidableIsNonLeafEdge (I : DBInstance σ) (u v : ℕ) :
    Decidable (IsNonLeafEdge I u v) :=
  inferInstanceAs (Decidable
    (IsEdge I u v ∧ (leftIncidentFacts I u v).Nonempty ∧ (rightIncidentFacts I u v).Nonempty))

theorem isNonLeafEdge_comm {I : DBInstance σ} {u v : ℕ} :
    IsNonLeafEdge I u v ↔ IsNonLeafEdge I v u := by
  simp only [IsNonLeafEdge, isEdge_comm, rightIncidentFacts_eq_left, and_comm]

/-- A **leaf edge** is an edge that is not a non-leaf edge (`basic.tex:143–144`). -/
@[expose]
def IsLeafEdge (I : DBInstance σ) (u v : ℕ) : Prop :=
  IsEdge I u v ∧ ¬ IsNonLeafEdge I u v

/-- A **non-edge** is an ordered pair of distinct elements of `dom I` with no covering facts
(`basic.tex:138–140`). -/
@[expose]
def IsNonEdge (I : DBInstance σ) (u v : ℕ) : Prop :=
  u ∈ dom I ∧ v ∈ dom I ∧ u ≠ v ∧ ¬ IsEdge I u v

/-- Forward fact builder from a directional label `(R, dir)` on `(u', v')`. -/
@[expose]
def mkEdgeFact (p : σ × Bool) (u' v' : ℕ) : Fact σ :=
  if p.2 then ⟨p.1, u', v'⟩ else ⟨p.1, v', u'⟩

/-- Forward directional label `(R, true)` builds `⟨R, u', v'⟩`. -/
@[simp]
theorem mkEdgeFact_true (R : σ) (u' v' : ℕ) : mkEdgeFact (R, true) u' v' = ⟨R, u', v'⟩ :=
  rfl

/-- Backward directional label `(R, false)` builds `⟨R, v', u'⟩`. -/
@[simp]
theorem mkEdgeFact_false (R : σ) (u' v' : ℕ) : mkEdgeFact (R, false) u' v' = ⟨R, v', u'⟩ :=
  rfl

/-- Relation symbol of `mkEdgeFact p u' v'`. -/
@[simp]
theorem mkEdgeFact_rel (p : σ × Bool) (u' v' : ℕ) : (mkEdgeFact p u' v').rel = p.1 := by
  rcases p with ⟨_, _ | _⟩ <;> rfl

/-- First constant of `mkEdgeFact p u' v'`. -/
@[simp]
theorem mkEdgeFact_fst (p : σ × Bool) (u' v' : ℕ) :
    (mkEdgeFact p u' v').fst = if p.2 then u' else v' := by
  rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Second constant of `mkEdgeFact p u' v'`. -/
@[simp]
theorem mkEdgeFact_snd (p : σ × Bool) (u' v' : ℕ) :
    (mkEdgeFact p u' v').snd = if p.2 then v' else u' := by
  rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Constants used by `mkEdgeFact p u' v'`. -/
theorem mkEdgeFact_uses_iff (p : σ × Bool) (u' v' x : ℕ) :
    (mkEdgeFact p u' v').Uses x ↔ x = u' ∨ x = v' := by
  rcases p with ⟨_, _ | _⟩ <;> simp [Fact.uses_mk, or_comm]

/-- Renaming `mkEdgeFact p u' v'` by `h` yields `mkEdgeFact p (h u') (h v')`. -/
theorem map_mkEdgeFact (h : ℕ → ℕ) (p : σ × Bool) (u' v' : ℕ) :
    (mkEdgeFact p u' v').map h = mkEdgeFact p (h u') (h v') := by
  rcases p with ⟨_, _ | _⟩ <;> rfl

variable [DecidableEq σ]

/-- **Incident facts** of `(u, v)` in `I`: left-incident and right-incident facts together
(`basic.tex:27–28`). -/
@[expose]
def incidentFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  leftIncidentFacts I u v ∪ rightIncidentFacts I u v

/-- Every instance `I` splits into covering, left-incident, right-incident, and non-incident facts
around any distinct pair `u ≠ v`. -/
theorem instance_eq_four_part (I : DBInstance σ) {u v : ℕ} (hne : u ≠ v) :
    I = coveringFacts I u v ∪ leftIncidentFacts I u v ∪ rightIncidentFacts I u v ∪
      nonIncidentFacts I u v := by
  ext F
  simp only [Finset.mem_union, mem_coveringFacts_iff_uses hne, mem_leftIncidentFacts,
    mem_rightIncidentFacts, mem_nonIncidentFacts]
  tauto

/-- Directional edge type of `(u, v)` in `I`: pairs `(R, true)` for forward facts `R(u, v) ∈ I` and
`(R, false)` for backward facts `R(v, u) ∈ I` (empty if `u = v`). Two edges `(u', v')` and `(u, v)`
have covering facts isomorphic via `u' ↦ u, v' ↦ v` iff `edgeType I u' v' = edgeType I u v`. -/
@[expose]
def edgeType (I : DBInstance σ) (u v : ℕ) : Finset (σ × Bool) :=
  (coveringFacts I u v).image fun F ↦ (F.rel, decide (F.fst = u))

/-- Instantiate a directional edge type `τ : Finset (σ × Bool)` on an ordered pair `(u', v')`. -/
@[expose]
def instantiateEdgeType (τ : Finset (σ × Bool)) (u' v' : ℕ) : DBInstance σ :=
  τ.image fun p ↦ if p.2 then ⟨p.1, u', v'⟩ else ⟨p.1, v', u'⟩

/-- Membership in `instantiateEdgeType τ u' v'`. -/
theorem mem_instantiateEdgeType {τ : Finset (σ × Bool)} {u' v' : ℕ} {F : Fact σ} :
    F ∈ instantiateEdgeType τ u' v' ↔ ∃ p ∈ τ, mkEdgeFact p u' v' = F := by
  simp only [instantiateEdgeType, Finset.mem_image]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Instantiating the empty edge type produces `∅`. -/
@[simp]
theorem instantiateEdgeType_empty (u' v' : ℕ) :
    instantiateEdgeType (∅ : Finset (σ × Bool)) u' v' = ∅ :=
  Finset.image_empty _

/-- Instantiating a singleton edge type `{p}` produces `{mkEdgeFact p u' v'}`. -/
@[simp]
theorem instantiateEdgeType_singleton (p : σ × Bool) (u' v' : ℕ) :
    instantiateEdgeType {p} u' v' = {mkEdgeFact p u' v'} := by
  rcases p with ⟨_, _ | _⟩ <;> exact Finset.image_singleton _ _

/-- `edgeType I u v` depends only on `coveringFacts I u v` and `u`. -/
theorem edgeType_eq_image_coveringFacts (I : DBInstance σ) (u v : ℕ) :
    edgeType I u v = (coveringFacts I u v).image fun F ↦ (F.rel, decide (F.fst = u)) :=
  rfl

/-- Congruence of `edgeType` when `coveringFacts` coincide. -/
theorem edgeType_congr_coveringFacts {I J : DBInstance σ} {u v : ℕ}
    (h : coveringFacts I u v = coveringFacts J u v) :
    edgeType I u v = edgeType J u v := by
  simp only [edgeType, h]

/-- Reversing the orientation of a directional edge type flips each direction flag `(R, b)` to
`(R, !b)`. -/
@[expose]
def swapEdgeType (τ : Finset (σ × Bool)) : Finset (σ × Bool) :=
  τ.image fun p ↦ (p.1, !p.2)

theorem mem_edgeType {I : DBInstance σ} {u v : ℕ} {p : σ × Bool} :
    p ∈ edgeType I u v ↔ u ≠ v ∧ mkEdgeFact p u v ∈ I := by
  simp only [edgeType, Finset.mem_image, mem_coveringFacts, mkEdgeFact]
  constructor
  · rintro ⟨F, ⟨hne, hFI, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl⟩
    · simp [hFI, hne]
    · simp [hFI, hne, hne.symm]
  · rintro ⟨hne, hI⟩
    rcases p with ⟨R, _ | _⟩
    · exact ⟨⟨R, v, u⟩, ⟨hne, hI, Or.inr ⟨rfl, rfl⟩⟩, by simp [hne.symm]⟩
    · exact ⟨⟨R, u, v⟩, ⟨hne, hI, Or.inl ⟨rfl, rfl⟩⟩, by simp⟩

@[simp]
theorem edgeType_self (I : DBInstance σ) (u : ℕ) : edgeType I u u = ∅ := by
  simp [edgeType]

theorem edgeType_swap (I : DBInstance σ) (u v : ℕ) :
    edgeType I v u = swapEdgeType (edgeType I u v) := by
  ext ⟨R, b⟩
  simp only [swapEdgeType, Finset.mem_image, mem_edgeType, mkEdgeFact, ne_comm]
  constructor
  · rintro ⟨hne, hI⟩
    exact ⟨(R, !b), ⟨hne, by cases b <;> simpa using hI⟩, by simp⟩
  · rintro ⟨⟨R', b'⟩, ⟨hne, hI⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hne, by cases b' <;> simpa using hI⟩

@[simp]
theorem instantiateEdgeType_swapEdgeType (τ : Finset (σ × Bool)) (u' v' : ℕ) :
    instantiateEdgeType (swapEdgeType τ) u' v' = instantiateEdgeType τ v' u' := by
  ext F
  simp only [instantiateEdgeType, swapEdgeType, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨R, _ | _⟩, h, rfl⟩, rfl⟩
    · exact ⟨(R, false), h, rfl⟩
    · exact ⟨(R, true), h, rfl⟩
  · rintro ⟨⟨R, _ | _⟩, h, rfl⟩
    · exact ⟨(R, true), ⟨(R, false), h, rfl⟩, rfl⟩
    · exact ⟨(R, false), ⟨(R, true), h, rfl⟩, rfl⟩

@[simp]
theorem card_swapEdgeType (τ : Finset (σ × Bool)) : (swapEdgeType τ).card = τ.card := by
  refine Finset.card_image_of_injOn fun ⟨R₁, b₁⟩ _ ⟨R₂, b₂⟩ _ h ↦ ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Bool.not_inj h.2)

theorem edgeType_mono {I J : DBInstance σ} (hIJ : I ⊆ J) (u v : ℕ) :
    edgeType I u v ⊆ edgeType J u v :=
  fun _ hp ↦ mem_edgeType.mpr ⟨(mem_edgeType.mp hp).1, hIJ (mem_edgeType.mp hp).2⟩

theorem instantiateEdgeType_mono {τ₁ τ₂ : Finset (σ × Bool)} (h : τ₁ ⊆ τ₂) (u' v' : ℕ) :
    instantiateEdgeType τ₁ u' v' ⊆ instantiateEdgeType τ₂ u' v' :=
  Finset.image_subset_image h

theorem instantiateEdgeType_edgeType (I : DBInstance σ) (u v : ℕ) :
    instantiateEdgeType (edgeType I u v) u v = coveringFacts I u v := by
  ext F
  simp only [instantiateEdgeType, Finset.mem_image, mem_edgeType, mem_coveringFacts, mkEdgeFact]
  constructor
  · rintro ⟨⟨R, _ | _⟩, ⟨hne, hI⟩, rfl⟩
    · exact ⟨hne, hI, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨hne, hI, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨hne, hFI, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(F.rel, true), ⟨hne, by cases F; simp_all⟩, by cases F; simp_all⟩
    · exact ⟨(F.rel, false), ⟨hne, by cases F; simp_all⟩, by cases F; simp_all⟩

theorem card_instantiateEdgeType {τ : Finset (σ × Bool)} {u' v' : ℕ} (hne : u' ≠ v') :
    (instantiateEdgeType τ u' v').card = τ.card := by
  refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq ↦ ?_
  rcases p₁ with ⟨R₁, _ | _⟩ <;> rcases p₂ with ⟨R₂, _ | _⟩ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Fact.mk.injEq] at heq
  · exact Prod.ext heq.1 rfl
  · exact absurd heq.2.1 hne.symm
  · exact absurd heq.2.1 hne
  · exact Prod.ext heq.1 rfl

@[simp]
theorem card_edgeType (I : DBInstance σ) (u v : ℕ) :
    (edgeType I u v).card = (coveringFacts I u v).card := by
  by_cases h : u = v
  · simp [h]
  · rw [← card_instantiateEdgeType h, instantiateEdgeType_edgeType]

theorem edgeType_nonempty_iff {I : DBInstance σ} {u v : ℕ} :
    (edgeType I u v).Nonempty ↔ IsEdge I u v := by
  by_cases h : u = v
  · simp [h, IsEdge]
  · simp [IsEdge, h, ← Finset.card_pos]

@[simp]
theorem edgeType_instantiateEdgeType {τ : Finset (σ × Bool)} {u' v' : ℕ} (hne : u' ≠ v') :
    edgeType (instantiateEdgeType τ u' v') u' v' = τ := by
  ext ⟨R, b⟩
  simp only [mem_edgeType, ne_eq, hne, not_false_eq_true, true_and, instantiateEdgeType,
    Finset.mem_image, mkEdgeFact]
  constructor
  · rintro ⟨⟨R', b'⟩, hmem, heq⟩
    cases b <;> cases b' <;> simp only [↓reduceIte, Bool.false_eq_true, Fact.mk.injEq] at heq
    · rwa [← heq.1]
    · exact absurd heq.2.1 hne
    · exact absurd heq.2.1 hne.symm
    · rwa [← heq.1]
  · intro hmem
    exact ⟨(R, b), hmem, by cases b <;> rfl⟩

theorem mem_instantiateEdgeType_uses {τ : Finset (σ × Bool)} {u' v' : ℕ} {F : Fact σ}
    (hF : F ∈ instantiateEdgeType τ u' v') (x : ℕ) :
    F.Uses x ↔ x = u' ∨ x = v' := by
  obtain ⟨⟨R, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hF <;> simp [Fact.uses_mk, or_comm]

theorem map_instantiateEdgeType (τ : Finset (σ × Bool)) (a b : ℕ) (h : ℕ → ℕ) :
    (instantiateEdgeType τ a b).image (Fact.map h) = instantiateEdgeType τ (h a) (h b) := by
  ext F
  simp only [instantiateEdgeType, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨R, _ | _⟩, hp, rfl⟩, rfl⟩
    · exact ⟨(R, false), hp, rfl⟩
    · exact ⟨(R, true), hp, rfl⟩
  · rintro ⟨⟨R, _ | _⟩, hp, rfl⟩
    · exact ⟨⟨R, b, a⟩, ⟨(R, false), hp, rfl⟩, rfl⟩
    · exact ⟨⟨R, a, b⟩, ⟨(R, true), hp, rfl⟩, rfl⟩

theorem map_mem_of_edgeType_subset {τ : Finset (σ × Bool)} {I' : DBInstance σ}
    {a b : ℕ} {h : ℕ → ℕ} (hsub : τ ⊆ edgeType I' (h a) (h b))
    {F : Fact σ} (hF : F ∈ instantiateEdgeType τ a b) : F.map h ∈ I' := by
  obtain ⟨⟨R, dir⟩, hmem, rfl⟩ := Finset.mem_image.mp hF
  have hmem' := (mem_edgeType.mp (hsub hmem)).2
  cases dir <;> simpa using hmem'

theorem edgeType_map_subset {I I' : DBInstance σ} {h : ℕ → ℕ} (hh : IsHom I I' h)
    {a b : ℕ} (hne : h a ≠ h b) : edgeType I a b ⊆ edgeType I' (h a) (h b) := by
  intro ⟨R, dir⟩ hp
  have ⟨_, hmem⟩ := mem_edgeType.mp hp
  refine mem_edgeType.mpr ⟨hne, ?_⟩
  cases dir <;> simpa using hh hmem

/-- Copy the covering facts of `(u, v)` in `I` onto `(u', v')`, replacing `u ↦ u'` and `v ↦ v'`
(`basic.tex:43–53`). -/
@[expose]
def copyEdge (I : DBInstance σ) (u v u' v' : ℕ) : DBInstance σ :=
  instantiateEdgeType (edgeType I u v) u' v'

/-- Expression of `copyEdge` as `instantiateEdgeType (edgeType I u v)`. -/
theorem copyEdge_eq_instantiateEdgeType (I : DBInstance σ) (u v u' v' : ℕ) :
    copyEdge I u v u' v' = instantiateEdgeType (edgeType I u v) u' v' :=
  rfl

/-- Renaming a copied edge `(u', v')` by `h` copies onto `(h u', h v')`. -/
theorem map_copyEdge (I : DBInstance σ) (u v a b : ℕ) (h : ℕ → ℕ) :
    (copyEdge I u v a b).image (Fact.map h) = copyEdge I u v (h a) (h b) :=
  map_instantiateEdgeType (edgeType I u v) a b h

/-- Copying `(u, v)` onto `(u', v')` equals copying `(v, u)` onto `(v', u')` (`basic.tex:50–51`). -/
theorem copyEdge_swap (I : DBInstance σ) (u v u' v' : ℕ) :
    copyEdge I u v u' v' = copyEdge I v u v' u' := by
  rw [copyEdge, copyEdge, edgeType_swap, instantiateEdgeType_swapEdgeType]

/-! ### Example 3.1 (`basic.tex:55–58`) -/

/-- Verification of Example 3.1 (`basic.tex:55–58`): in `I = {R(a,a), S(a,b), S'(b,a), T(b,b)}` with
`a ≠ b` and fresh `b'`, copying `(a, b)` onto `(a, b')` adds exactly `{S(a, b'), S'(b', a)}`. -/
theorem example_3_1_copyEdge {R S S' T : σ} {a b b' : ℕ} (hab : a ≠ b) :
    let I : DBInstance σ := {⟨R, a, a⟩, ⟨S, a, b⟩, ⟨S', b, a⟩, ⟨T, b, b⟩}
    copyEdge I a b a b' = {⟨S, a, b'⟩, ⟨S', b', a⟩} := by
  ext F
  simp only [copyEdge, instantiateEdgeType, Finset.mem_image, mem_edgeType, ne_eq, hab,
    not_false_eq_true, true_and, mkEdgeFact, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨rel, _ | _⟩, hmem, rfl⟩
    · rcases hmem with h | h | h | h <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Fact.mk.injEq] at h
      · exact absurd h.2.1 hab.symm
      · exact absurd h.2.1 hab.symm
      · exact Or.inr (by simp [h.1])
      · exact absurd h.2.2 hab
    · rcases hmem with h | h | h | h <;> simp only [↓reduceIte, Fact.mk.injEq] at h
      · exact absurd h.2.2 hab.symm
      · exact Or.inl (by simp [h.1])
      · exact absurd h.2.1 hab
      · exact absurd h.2.1 hab
  · rintro (rfl | rfl)
    · exact ⟨(S, true), by simp, rfl⟩
    · exact ⟨(S', false), by simp, rfl⟩

/-! ### Dissociation, extended dissociation, Claim 3.3, and tight edges -/

/-- Dissociation of `(u, v)` in `I` with explicit fresh elements `u'` and `v'`: removes
`coveringFacts I u v` and copies `(u, v)` onto `(u, v')` and `(u', v)` (`basic.tex:71–76`). -/
@[expose]
def dissocWith (I : DBInstance σ) (u v u' v' : ℕ) : DBInstance σ :=
  (I \ coveringFacts I u v) ∪ copyEdge I u v u v' ∪ copyEdge I u v u' v

/-- Union decomposition of `dissocWith I u v u' v'`. -/
theorem dissocWith_eq_union (I : DBInstance σ) (u v u' v' : ℕ) :
    dissocWith I u v u' v' =
      (I \ coveringFacts I u v) ∪ copyEdge I u v u v' ∪ copyEdge I u v u' v :=
  rfl

/-- Membership characterization for `dissocWith I u v u' v'`. -/
theorem mem_dissocWith {I : DBInstance σ} {u v u' v' : ℕ} {F : Fact σ} :
    F ∈ dissocWith I u v u' v' ↔
      (F ∈ I ∧ F ∉ coveringFacts I u v) ∨
      F ∈ copyEdge I u v u v' ∨ F ∈ copyEdge I u v u' v := by
  simp only [dissocWith, Finset.mem_union, Finset.mem_sdiff, or_assoc]

/-- Canonical **dissociation** of a non-leaf edge `(u, v)` in `I`, picking fresh constants
`u' = freshBase I + u + v` and `v' = freshBase I + u + v + 1` (`basic.tex:71–76`). -/
@[expose]
def dissoc (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  let m := freshBase I + u + v
  dissocWith I u v m (m + 1)

/-- Canonical `dissoc` expressed via `dissocWith` at `freshBase I + u + v`. -/
theorem dissoc_eq_dissocWith (I : DBInstance σ) (u v : ℕ) :
    dissoc I u v = dissocWith I u v (freshBase I + u + v) (freshBase I + u + v + 1) :=
  rfl

/-- Membership characterization for `dissoc I u v`. -/
theorem mem_dissoc {I : DBInstance σ} {u v : ℕ} {F : Fact σ} :
    F ∈ dissoc I u v ↔
      let m := freshBase I + u + v
      (F ∈ I ∧ F ∉ coveringFacts I u v) ∨
      F ∈ copyEdge I u v u (m + 1) ∨ F ∈ copyEdge I u v m v :=
  mem_dissocWith

/-- Symmetric dissociation preserves isomorphism: `dissoc I v u` is isomorphic to `dissoc I u v`
(by swapping the two fresh elements `m ↔ m + 1`). -/
theorem hasHom_dissoc_comm (I : DBInstance σ) (u v : ℕ) :
    HasHom (dissoc I u v) (dissoc I v u) := by
  have hm_eq : freshBase I + v + u = freshBase I + u + v := by omega
  set m := freshBase I + u + v
  have hm0 : m ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  have hm1 : m + 1 ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  let h : ℕ → ℕ := fun x ↦ if x = m then m + 1 else if x = m + 1 then m else x
  have hfix : ∀ x ∈ dom I, h x = x := fun x hx ↦ by
    have h1 : x ≠ m := fun r ↦ hm0 (r ▸ hx)
    have h2 : x ≠ m + 1 := fun r ↦ hm1 (r ▸ hx)
    simp [h, h1, h2]
  refine ⟨h, fun F hF ↦ ?_⟩
  simp only [dissoc, hm_eq, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hF ⊢
  rcases hF with (⟨hFI, hnc⟩ | h1) | h2
  · rw [Fact.map_congr (h := id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
    exact Or.inl (Or.inl ⟨hFI, by rwa [coveringFacts_comm]⟩)
  · by_cases he : IsEdge I u v
    · have hhu : h u = u := hfix u he.fst_mem_dom
      have hhm1 : h (m + 1) = m := by simp [h]
      refine Or.inr ?_
      rw [copyEdge_swap I v u m u]
      have hmap : F.map h ∈ copyEdge I u v (h u) (h (m + 1)) := by
        rw [copyEdge, ← map_instantiateEdgeType]
        exact Finset.mem_image_of_mem _ h1
      rwa [hhu, hhm1] at hmap
    · have hcov : coveringFacts I u v = ∅ := by
        by_cases huv : u = v
        · simp [huv]
        · exact Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ he ⟨huv, hn⟩
      simp [copyEdge, edgeType, hcov, instantiateEdgeType] at h1
  · by_cases he : IsEdge I u v
    · have hhv : h v = v := hfix v he.snd_mem_dom
      have hhm0 : h m = m + 1 := by simp [h]
      refine Or.inl (Or.inr ?_)
      rw [copyEdge_swap I v u v (m + 1)]
      have hmap : F.map h ∈ copyEdge I u v (h m) (h v) := by
        rw [copyEdge, ← map_instantiateEdgeType]
        exact Finset.mem_image_of_mem _ h2
      rwa [hhv, hhm0] at hmap
    · have hcov : coveringFacts I u v = ∅ := by
        by_cases huv : u = v
        · simp [huv]
        · exact Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ he ⟨huv, hn⟩
      simp [copyEdge, edgeType, hcov, instantiateEdgeType] at h2

/-- Canonical **extended dissociation** of any distinct ordered pair `(u, v)` in `I`
(`basic.tex:137–164`):
* non-edge: returns `I` unchanged;
* non-leaf edge: returns `dissoc I u v`;
* leaf edge with only `v` leaf: renames `v` to fresh `v'` on `coveringFacts I u v`;
* leaf edge with only `u` leaf: renames `u` to fresh `u'` on `coveringFacts I u v`;
* leaf edge with both `u, v` leaf: replaces `coveringFacts I u v` by a copy on `(u', v')`. -/
@[expose]
def extDissoc (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  let m := freshBase I + u + v
  let u' := m
  let v' := m + 1
  if ¬ IsEdge I u v then I
  else if (leftIncidentFacts I u v).Nonempty then
    if (rightIncidentFacts I u v).Nonempty then
      dissocWith I u v u' v'
    else
      (I \ coveringFacts I u v) ∪ copyEdge I u v u v'
  else if (rightIncidentFacts I u v).Nonempty then
    (I \ coveringFacts I u v) ∪ copyEdge I u v u' v
  else
    (I \ coveringFacts I u v) ∪ copyEdge I u v u' v'

/-- On any non-leaf edge `(u, v)`, `extDissoc I u v` coincides with `dissoc I u v`. -/
theorem extDissoc_eq_dissoc {I : DBInstance σ} {u v : ℕ} (h : IsNonLeafEdge I u v) :
    extDissoc I u v = dissoc I u v := by
  obtain ⟨he, hL, hR⟩ := h
  simp [extDissoc, dissoc, he, hL, hR]

/-- On any non-edge `(u, v)`, `extDissoc I u v` leaves `I` unchanged. -/
theorem extDissoc_of_not_isEdge {I : DBInstance σ} {u v : ℕ} (h : ¬ IsEdge I u v) :
    extDissoc I u v = I := by
  simp [extDissoc, h]

/-- Explicit case expression of `extDissoc I u v` when `(u, v)` is an edge of `I`. -/
theorem extDissoc_of_isEdge {I : DBInstance σ} {u v : ℕ} (he : IsEdge I u v) :
    let m := freshBase I + u + v
    extDissoc I u v =
      if (leftIncidentFacts I u v).Nonempty then
        if (rightIncidentFacts I u v).Nonempty then dissocWith I u v m (m + 1)
        else (I \ coveringFacts I u v) ∪ copyEdge I u v u (m + 1)
      else if (rightIncidentFacts I u v).Nonempty then
        (I \ coveringFacts I u v) ∪ copyEdge I u v m v
      else (I \ coveringFacts I u v) ∪ copyEdge I u v m (m + 1) := by
  simp [extDissoc, he]

/-- **Claim 3.3** (`basic.tex:83–85`): the dissociation of an edge `(u, v)` in `I` has a
homomorphism back to `I`. -/
theorem dissocWith_hasHom (I : DBInstance σ) (u v : ℕ) {u' v' : ℕ}
    (hu' : u' ∉ dom I) (hv' : v' ∉ dom I) (huv' : u' ≠ v') :
    HasHom (dissocWith I u v u' v') I := by
  by_cases he : IsEdge I u v
  · let h : ℕ → ℕ := fun x ↦ if x = u' then u else if x = v' then v else x
    have hfix : ∀ x ∈ dom I, h x = x := fun x hx ↦ by
      have hx1 : x ≠ u' := fun hr ↦ hu' (hr ▸ hx)
      have hx2 : x ≠ v' := fun hr ↦ hv' (hr ▸ hx)
      simp [h, hx1, hx2]
    have hhu : h u = u := hfix u he.fst_mem_dom
    have hhv : h v = v := hfix v he.snd_mem_dom
    have hhu' : h u' = u := by simp [h]
    have hhv' : h v' = v := by simp [h, huv'.symm]
    refine ⟨h, fun F hF ↦ ?_⟩
    simp only [dissocWith, Finset.mem_union, Finset.mem_sdiff] at hF
    rcases hF with (⟨hFI, _⟩ | hL) | hR
    · rwa [Fact.map_congr (h :=
      id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
    · exact map_mem_of_edgeType_subset (by simp [hhu, hhv']) hL
    · exact map_mem_of_edgeType_subset (by simp [hhu', hhv]) hR
  · have hcov : coveringFacts I u v = ∅ := by
      by_cases huv : u = v
      · simp [huv]
      · exact Finset.not_nonempty_iff_eq_empty.mp fun hn ↦ he ⟨huv, hn⟩
    have htype : edgeType I u v = ∅ := by simp [edgeType, hcov]
    simp only [dissocWith, hcov, Finset.sdiff_empty, copyEdge, htype, instantiateEdgeType,
      Finset.image_empty, Finset.union_empty]
    exact HasHom.refl I

/-- **Claim 3.3** (`basic.tex:83–85`): the dissociation of an edge `(u, v)` in `I` has a
homomorphism back to `I`. -/
theorem dissoc_hasHom (I : DBInstance σ) (u v : ℕ) : HasHom (dissoc I u v) I :=
  dissocWith_hasHom I u v
    (notMem_dom_of_freshBase_le (by omega))
    (notMem_dom_of_freshBase_le (by omega))
    (by omega)

/-- Extended dissociation always has a homomorphism back to `I` (`basic.tex:83–85, 156–159`). -/
theorem extDissoc_hasHom (I : DBInstance σ) (u v : ℕ) : HasHom (extDissoc I u v) I := by
  set m := freshBase I + u + v
  have hm0 : m ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  have hm1 : m + 1 ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  by_cases he : IsEdge I u v
  · have hsub : extDissoc I u v ⊆ dissocWith I u v m (m + 1) ∪ copyEdge I u v m (m + 1) := by
      dsimp only [extDissoc, m]
      simp only [he, not_true_eq_false, ↓reduceIte]
      split_ifs <;> intro F hF <;> simp only [dissocWith, Finset.mem_union] at hF ⊢ <;> tauto
    let h : ℕ → ℕ := fun x ↦ if x = m then u else if x = m + 1 then v else x
    have hfix : ∀ x ∈ dom I, h x = x := fun x hx ↦ by
      have hx1 : x ≠ m := fun hr ↦ hm0 (hr ▸ hx)
      have hx2 : x ≠ m + 1 := fun hr ↦ hm1 (hr ▸ hx)
      simp [h, hx1, hx2]
    have hhu : h u = u := hfix u he.fst_mem_dom
    have hhv : h v = v := hfix v he.snd_mem_dom
    have hhm0 : h m = u := by simp [h]
    have hhm1 : h (m + 1) = v := by simp [h]
    refine ⟨h, fun F hF ↦ ?_⟩
    have hF' := hsub hF
    simp only [dissocWith, Finset.mem_union, Finset.mem_sdiff] at hF'
    rcases hF' with ((⟨hFI, _⟩ | h1) | h2) | h3
    · rwa [Fact.map_congr (h :=
      id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
    · exact map_mem_of_edgeType_subset (by simp [hhu, hhm1]) h1
    · exact map_mem_of_edgeType_subset (by simp [hhm0, hhv]) h2
    · exact map_mem_of_edgeType_subset (by simp [hhm0, hhm1]) h3
  · simp only [extDissoc, he, not_false_eq_true, ↓reduceIte]
    exact HasHom.refl I

/-- When `(u, v)` is a non-edge or a leaf edge, `I` has a homomorphism to `extDissoc I u v` (indeed
is isomorphic to it), so `extDissoc` preserves any homomorphism-closed query
(`basic.tex:156–159`). -/
theorem hasHom_extDissoc_of_not_isNonLeafEdge {I : DBInstance σ} {u v : ℕ}
    (hnot : ¬ IsNonLeafEdge I u v) : HasHom I (extDissoc I u v) := by
  set m := freshBase I + u + v
  dsimp only [extDissoc]
  by_cases he : IsEdge I u v
  · simp only [he, not_true_eq_false, ↓reduceIte]
    by_cases hL : (leftIncidentFacts I u v).Nonempty
    · have hR : ¬ (rightIncidentFacts I u v).Nonempty := fun hR ↦ hnot ⟨he, hL, hR⟩
      simp only [hL, hR, ↓reduceIte]
      have hR_empty : rightIncidentFacts I u v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      let g : ℕ → ℕ := replaceConst v (m + 1)
      have hgu : g u = u := by simp [g, replaceConst, he.1]
      have hgv : g v = m + 1 := by simp [g]
      refine ⟨g, fun F hF ↦ ?_⟩
      by_cases hFv : F.Uses v
      · have hFu : F.Uses u := by
          by_contra hnu
          have : F ∈ rightIncidentFacts I u v := mem_rightIncidentFacts.mpr ⟨hF, hFv, hnu⟩
          simp [hR_empty] at this
        have hcov : F ∈ coveringFacts I u v :=
          (mem_coveringFacts_iff_uses he.1).mpr ⟨hF, hFu, hFv⟩
        rw [← instantiateEdgeType_edgeType] at hcov
        refine Finset.mem_union_right _ ?_
        have hsub : edgeType I u v ⊆ edgeType (copyEdge I u v u (m + 1)) (g u) (g v) := by
          rw [hgu, hgv, copyEdge, edgeType_instantiateEdgeType (by
            have hu_lt : u < freshBase I := lt_freshBase_of_mem_dom he.fst_mem_dom
            omega)]
        exact map_mem_of_edgeType_subset hsub hcov
      · have hfg : F.map g = F := by
          refine (Fact.map_congr (h := id) ?_ ?_).trans F.map_id
          · simp [g, replaceConst, show F.fst ≠ v from fun hr ↦ hFv (Or.inl hr.symm)]
          · simp [g, replaceConst, show F.snd ≠ v from fun hr ↦ hFv (Or.inr hr.symm)]
        rw [hfg]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF, fun hc ↦ ?_⟩)
        exact hFv ((mem_coveringFacts_iff_uses he.1).mp hc).2.2
    · have hL_empty : leftIncidentFacts I u v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      simp only [hL, ↓reduceIte]
      by_cases hR : (rightIncidentFacts I u v).Nonempty
      · simp only [hR, ↓reduceIte]
        let g : ℕ → ℕ := replaceConst u m
        have hgu : g u = m := by simp [g]
        have hgv : g v = v := by simp [g, replaceConst, he.1.symm]
        refine ⟨g, fun F hF ↦ ?_⟩
        by_cases hFu : F.Uses u
        · have hFv : F.Uses v := by
            by_contra hnv
            have : F ∈ leftIncidentFacts I u v := mem_leftIncidentFacts.mpr ⟨hF, hFu, hnv⟩
            simp [hL_empty] at this
          have hcov : F ∈ coveringFacts I u v :=
            (mem_coveringFacts_iff_uses he.1).mpr ⟨hF, hFu, hFv⟩
          rw [← instantiateEdgeType_edgeType] at hcov
          refine Finset.mem_union_right _ ?_
          have hsub : edgeType I u v ⊆ edgeType (copyEdge I u v m v) (g u) (g v) := by
            rw [hgu, hgv, copyEdge, edgeType_instantiateEdgeType (by
              have hv_lt : v < freshBase I := lt_freshBase_of_mem_dom he.snd_mem_dom
              omega)]
          exact map_mem_of_edgeType_subset hsub hcov
        · have hfg : F.map g = F := by
            refine (Fact.map_congr (h := id) ?_ ?_).trans F.map_id
            · simp [g, replaceConst, show F.fst ≠ u from fun hr ↦ hFu (Or.inl hr.symm)]
            · simp [g, replaceConst, show F.snd ≠ u from fun hr ↦ hFu (Or.inr hr.symm)]
          rw [hfg]
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF, fun hc ↦ ?_⟩)
          exact hFu ((mem_coveringFacts_iff_uses he.1).mp hc).2.1
      · simp only [hR, ↓reduceIte]
        have hR_empty : rightIncidentFacts I u v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
        let g : ℕ → ℕ := fun x ↦ if x = u then m else if x = v then m + 1 else x
        have hgu : g u = m := by simp [g]
        have hgv : g v = m + 1 := by simp [g, he.1.symm]
        refine ⟨g, fun F hF ↦ ?_⟩
        by_cases hFuv : F.Uses u ∨ F.Uses v
        · have hboth : F.Uses u ∧ F.Uses v := by
            rcases hFuv with hFu | hFv
            · refine ⟨hFu, ?_⟩
              by_contra hnv
              have : F ∈ leftIncidentFacts I u v := mem_leftIncidentFacts.mpr ⟨hF, hFu, hnv⟩
              simp [hL_empty] at this
            · refine ⟨?_, hFv⟩
              by_contra hnu
              have : F ∈ rightIncidentFacts I u v := mem_rightIncidentFacts.mpr ⟨hF, hFv, hnu⟩
              simp [hR_empty] at this
          have hcov : F ∈ coveringFacts I u v :=
            (mem_coveringFacts_iff_uses he.1).mpr ⟨hF, hboth.1, hboth.2⟩
          rw [← instantiateEdgeType_edgeType] at hcov
          refine Finset.mem_union_right _ ?_
          have hsub : edgeType I u v ⊆ edgeType (copyEdge I u v m (m + 1)) (g u) (g v) := by
            rw [hgu, hgv, copyEdge, edgeType_instantiateEdgeType (by omega)]
          exact map_mem_of_edgeType_subset hsub hcov
        · push Not at hFuv
          have hfg : F.map g = F := by
            refine (Fact.map_congr (h := id) ?_ ?_).trans F.map_id
            · simp [g, show F.fst ≠ u from fun r ↦ hFuv.1 (Or.inl r.symm),
                show F.fst ≠ v from fun r ↦ hFuv.2 (Or.inl r.symm)]
            · simp [g, show F.snd ≠ u from fun r ↦ hFuv.1 (Or.inr r.symm),
                show F.snd ≠ v from fun r ↦ hFuv.2 (Or.inr r.symm)]
          rw [hfg]
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF, fun hc ↦ ?_⟩)
          exact hFuv.1 ((mem_coveringFacts_iff_uses he.1).mp hc).2.1
  · simp only [he, not_false_eq_true, ↓reduceIte]
    exact HasHom.refl I

/-- Extended dissociation of a non-edge or leaf edge preserves satisfaction of any
homomorphism-closed query (`basic.tex:156–159`). -/
theorem extDissoc_iff_of_not_isNonLeafEdge {Q : Query σ} (hQ : Q.IsHomClosed)
    {I : DBInstance σ} {u v : ℕ} (hnot : ¬ IsNonLeafEdge I u v) :
    Q (extDissoc I u v) ↔ Q I :=
  ⟨fun h ↦ hQ h (extDissoc_hasHom I u v),
   fun h ↦ hQ h (hasHom_extDissoc_of_not_isNonLeafEdge hnot)⟩

/-- After dissociating `(u, v)`, `(u, v)` is no longer an edge (`basic.tex:161–163`). -/
theorem not_isEdge_dissoc (I : DBInstance σ) (u v : ℕ) : ¬ IsEdge (dissoc I u v) u v := by
  rintro ⟨hne, F, hF⟩
  obtain ⟨hmem, hu, hv⟩ := (mem_coveringFacts_iff_uses hne).mp hF
  have hfb : 0 < freshBase I := freshBase_pos I
  set m := freshBase I + u + v
  have hmem' : F ∈ (I \ coveringFacts I u v) ∪ copyEdge I u v u (m + 1) ∪ copyEdge I u v m v := hmem
  simp only [Finset.mem_union, Finset.mem_sdiff] at hmem'
  rcases hmem' with (⟨hFI, hnc⟩ | h1) | h2
  · exact hnc ((mem_coveringFacts_iff_uses hne).mpr ⟨hFI, hu, hv⟩)
  · have := (mem_instantiateEdgeType_uses h1 v).mp hv; omega
  · have := (mem_instantiateEdgeType_uses h2 u).mp hu; omega

/-- After extended dissociation of `(u, v)`, `(u, v)` is no longer an edge (`basic.tex:161–163`). -/
theorem not_isEdge_extDissoc (I : DBInstance σ) (u v : ℕ) : ¬ IsEdge (extDissoc I u v) u v := by
  by_cases he : IsEdge I u v
  · rintro ⟨hne, F, hF⟩
    have hfb : 0 < freshBase I := freshBase_pos I
    set m := freshBase I + u + v
    have hcases : extDissoc I u v = dissoc I u v ∨
        extDissoc I u v = (I \ coveringFacts I u v) ∪ copyEdge I u v u (m + 1) ∨
        extDissoc I u v = (I \ coveringFacts I u v) ∪ copyEdge I u v m v ∨
        extDissoc I u v = (I \ coveringFacts I u v) ∪ copyEdge I u v m (m + 1) := by
      simp only [extDissoc, dissoc, m, he, not_true_eq_false, ↓reduceIte]
      split_ifs <;> tauto
    rcases hcases with hE | hE | hE | hE
    · exact not_isEdge_dissoc I u v (hE ▸ ⟨hne, F, hF⟩)
    · obtain ⟨hmem, hu, hv⟩ := (mem_coveringFacts_iff_uses hne).mp hF
      rw [hE] at hmem
      rcases Finset.mem_union.mp hmem with hsd | hcp
      · exact (Finset.mem_sdiff.mp hsd).2
          ((mem_coveringFacts_iff_uses hne).mpr ⟨(Finset.mem_sdiff.mp hsd).1, hu, hv⟩)
      · have := (mem_instantiateEdgeType_uses hcp v).mp hv; omega
    · obtain ⟨hmem, hu, hv⟩ := (mem_coveringFacts_iff_uses hne).mp hF
      rw [hE] at hmem
      rcases Finset.mem_union.mp hmem with hsd | hcp
      · exact (Finset.mem_sdiff.mp hsd).2
          ((mem_coveringFacts_iff_uses hne).mpr ⟨(Finset.mem_sdiff.mp hsd).1, hu, hv⟩)
      · have := (mem_instantiateEdgeType_uses hcp u).mp hu; omega
    · obtain ⟨hmem, hu, hv⟩ := (mem_coveringFacts_iff_uses hne).mp hF
      rw [hE] at hmem
      rcases Finset.mem_union.mp hmem with hsd | hcp
      · exact (Finset.mem_sdiff.mp hsd).2
          ((mem_coveringFacts_iff_uses hne).mpr ⟨(Finset.mem_sdiff.mp hsd).1, hu, hv⟩)
      · have := (mem_instantiateEdgeType_uses hcp u).mp hu; omega
  · simp [extDissoc, he]

/-- A non-leaf edge `(u, v)` in `I` is **tight** for `Q` if `I` satisfies `Q` while `dissoc I u v`
does not (`basic.tex:91–95`). -/
@[expose]
def Query.IsTightEdge (Q : Query σ) (I : DBInstance σ) (u v : ℕ) : Prop :=
  IsNonLeafEdge I u v ∧ Q I ∧ ¬ Q (dissoc I u v)

/-- Tightness is symmetric on homomorphism-closed queries: `(u, v)` is tight iff `(v, u)` is
tight. -/
theorem Query.IsTightEdge.symm {Q : Query σ} (hQ : Q.IsHomClosed) {I : DBInstance σ} {u v : ℕ}
    (ht : Q.IsTightEdge I u v) : Q.IsTightEdge I v u :=
  ⟨isNonLeafEdge_comm.mp ht.1, ht.2.1, fun hvu ↦ ht.2.2 (hQ hvu (hasHom_dissoc_comm I v u))⟩

/-- Predicate stating that `Q` admits at least one model with a tight edge (`basic.tex:123–124`). -/
@[expose]
def Query.HasTightEdge (Q : Query σ) : Prop :=
  ∃ (I : DBInstance σ) (u v : ℕ), Q.IsTightEdge I u v

/-! ### Proof of Theorem 3.4 (`\label{thm:tight}`, `basic.tex:102–121`) -/

private def nonLeafPairs (I : DBInstance σ) : Finset (ℕ × ℕ) :=
  (dom I ×ˢ dom I).filter fun p ↦ IsNonLeafEdge I p.1 p.2

private lemma card_nonLeafPairs_dissoc_lt {I : DBInstance σ} {u v : ℕ}
    (hnl : IsNonLeafEdge I u v) :
    (nonLeafPairs (dissoc I u v)).card < (nonLeafPairs I).card := by
  have huv_mem : (u, v) ∈ nonLeafPairs I :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hnl.1.fst_mem_dom, hnl.1.snd_mem_dom⟩, hnl⟩
  refine (Finset.card_le_card ?_).trans_lt (Finset.card_erase_lt_of_mem huv_mem)
  intro ⟨a, b⟩ hab
  have hab_nl : IsNonLeafEdge (dissoc I u v) a b := (Finset.mem_filter.mp hab).2
  set m := freshBase I + u + v
  have hm0_not : ∀ F ∈ I, ¬ F.Uses m := fun F hF ↦ not_uses_of_freshBase_le hF (by omega)
  have hm1_not : ∀ F ∈ I, ¬ F.Uses (m + 1) := fun F hF ↦ not_uses_of_freshBase_le hF (by omega)
  have hfresh_only_m : ∀ F ∈ dissoc I u v, F.Uses m → F.Uses v := by
    intro F hF hFm
    simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hF
    rcases hF with (⟨hFI, _⟩ | h1) | h2
    · exact absurd hFm (hm0_not F hFI)
    · have hu_lt : u < freshBase I :=
        lt_freshBase_of_mem_dom hnl.1.fst_mem_dom
      have := (mem_instantiateEdgeType_uses h1 m).mp hFm
      omega
    · exact (mem_instantiateEdgeType_uses h2 v).mpr (Or.inr rfl)
  have hfresh_only_m1 : ∀ F ∈ dissoc I u v, F.Uses (m + 1) → F.Uses u := by
    intro F hF hFm
    simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hF
    rcases hF with (⟨hFI, _⟩ | h1) | h2
    · exact absurd hFm (hm1_not F hFI)
    · exact (mem_instantiateEdgeType_uses h1 u).mpr (Or.inl rfl)
    · have hv_lt : v < freshBase I :=
        lt_freshBase_of_mem_dom hnl.1.snd_mem_dom
      have := (mem_instantiateEdgeType_uses h2 (m + 1)).mp hFm
      omega
  have ha_ne_m : a ≠ m := by
    rintro rfl
    obtain ⟨F, hF⟩ := hab_nl.1.2
    obtain ⟨hFD, hFm, hFb⟩ := (mem_coveringFacts_iff_uses hab_nl.1.1).mp hF
    have hbv : b = v := by
      simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hFD
      rcases hFD with (⟨hFI, _⟩ | h1) | h2
      · exact absurd hFm (hm0_not F hFI)
      · have := (mem_instantiateEdgeType_uses h1 m).mp hFm
        have := lt_freshBase_of_mem_dom hnl.1.fst_mem_dom
        omega
      · have := (mem_instantiateEdgeType_uses h2 b).mp hFb
        have := hab_nl.1.1
        omega
    subst hbv
    obtain ⟨G, hG⟩ := hab_nl.2.1
    obtain ⟨hGD, hGm, hGnv⟩ := mem_leftIncidentFacts.mp hG
    exact hGnv (hfresh_only_m G hGD hGm)
  have ha_ne_m1 : a ≠ m + 1 := by
    rintro rfl
    obtain ⟨F, hF⟩ := hab_nl.1.2
    obtain ⟨hFD, hFm, hFb⟩ := (mem_coveringFacts_iff_uses hab_nl.1.1).mp hF
    have hbu : b = u := by
      simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hFD
      rcases hFD with (⟨hFI, _⟩ | h1) | h2
      · exact absurd hFm (hm1_not F hFI)
      · have := (mem_instantiateEdgeType_uses h1 b).mp hFb
        have := hab_nl.1.1
        omega
      · have := (mem_instantiateEdgeType_uses h2 (m + 1)).mp hFm
        have := lt_freshBase_of_mem_dom hnl.1.snd_mem_dom
        omega
    subst hbu
    obtain ⟨G, hG⟩ := hab_nl.2.1
    obtain ⟨hGD, hGm, hGnu⟩ := mem_leftIncidentFacts.mp hG
    exact hGnu (hfresh_only_m1 G hGD hGm)
  have hab_sym := isNonLeafEdge_comm.mp hab_nl
  have hb_ne_m : b ≠ m := by
    rintro rfl
    obtain ⟨F, hF⟩ := hab_sym.1.2
    obtain ⟨hFD, hFm, hFa⟩ := (mem_coveringFacts_iff_uses hab_sym.1.1).mp hF
    have hav : a = v := by
      simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hFD
      rcases hFD with (⟨hFI, _⟩ | h1) | h2
      · exact absurd hFm (hm0_not F hFI)
      · have := (mem_instantiateEdgeType_uses h1 m).mp hFm
        have := lt_freshBase_of_mem_dom hnl.1.fst_mem_dom
        omega
      · have := (mem_instantiateEdgeType_uses h2 a).mp hFa
        have := hab_sym.1.1
        omega
    subst hav
    obtain ⟨G, hG⟩ := hab_sym.2.1
    obtain ⟨hGD, hGm, hGnv⟩ := mem_leftIncidentFacts.mp hG
    exact hGnv (hfresh_only_m G hGD hGm)
  have hb_ne_m1 : b ≠ m + 1 := by
    rintro rfl
    obtain ⟨F, hF⟩ := hab_sym.1.2
    obtain ⟨hFD, hFm, hFa⟩ := (mem_coveringFacts_iff_uses hab_sym.1.1).mp hF
    have hau : a = u := by
      simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hFD
      rcases hFD with (⟨hFI, _⟩ | h1) | h2
      · exact absurd hFm (hm1_not F hFI)
      · have := (mem_instantiateEdgeType_uses h1 a).mp hFa
        have := hab_sym.1.1
        omega
      · have := (mem_instantiateEdgeType_uses h2 (m + 1)).mp hFm
        have := lt_freshBase_of_mem_dom hnl.1.snd_mem_dom
        omega
    subst hau
    obtain ⟨G, hG⟩ := hab_sym.2.1
    obtain ⟨hGD, hGm, hGnu⟩ := mem_leftIncidentFacts.mp hG
    exact hGnu (hfresh_only_m1 G hGD hGm)
  have hne_uv : (a, b) ≠ (u, v) := by
    rintro ⟨rfl, rfl⟩
    exact not_isEdge_dissoc I u v hab_nl.1
  have hne_vu : (a, b) ≠ (v, u) := by
    rintro ⟨rfl, rfl⟩
    exact not_isEdge_dissoc I u v (isEdge_comm.mp hab_nl.1)
  have hedge_I : IsEdge I a b := by
    obtain ⟨F, hF⟩ := hab_nl.1.2
    obtain ⟨hFI_d, hFa, hFb⟩ := (mem_coveringFacts_iff_uses hab_nl.1.1).mp hF
    simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hFI_d
    rcases hFI_d with (⟨hFI, _⟩ | h1) | h2
    · exact ⟨hab_nl.1.1, F, (mem_coveringFacts_iff_uses hab_nl.1.1).mpr ⟨hFI, hFa, hFb⟩⟩
    · have ha' := (mem_instantiateEdgeType_uses h1 a).mp hFa
      have hb' := (mem_instantiateEdgeType_uses h1 b).mp hFb
      rcases ha' with rfl | h'
      · rcases hb' with rfl | h''
        · exact absurd rfl hab_nl.1.1
        · exact absurd h'' hb_ne_m1
      · exact absurd h' ha_ne_m1
    · have ha' := (mem_instantiateEdgeType_uses h2 a).mp hFa
      have hb' := (mem_instantiateEdgeType_uses h2 b).mp hFb
      rcases ha' with h' | rfl
      · exact absurd h' ha_ne_m
      · rcases hb' with h'' | rfl
        · exact absurd h'' hb_ne_m
        · exact absurd rfl hab_nl.1.1
  have hinc_transfer : ∀ {x y : ℕ}, x ≠ m → x ≠ m + 1 → (x, y) ≠ (u, v) → (x, y) ≠ (v, u) →
      (leftIncidentFacts (dissoc I u v) x y).Nonempty → (leftIncidentFacts I x y).Nonempty := by
    intro x y hxm hxm1 hxuv hxvu ⟨G, hG⟩
    obtain ⟨hGD, hGx, hGny⟩ := mem_leftIncidentFacts.mp hG
    simp only [dissoc, dissocWith, Finset.mem_union, Finset.mem_sdiff] at hGD
    rcases hGD with (⟨hGI, _⟩ | h1) | h2
    · exact ⟨G, mem_leftIncidentFacts.mpr ⟨hGI, hGx, hGny⟩⟩
    · rcases (mem_instantiateEdgeType_uses h1 x).mp hGx with rfl | hx'
      · obtain ⟨C, hC⟩ := hnl.1.2
        have ⟨hCI, hCu, _⟩ := (mem_coveringFacts_iff_uses hnl.1.1).mp hC
        refine ⟨C, mem_leftIncidentFacts.mpr ⟨hCI, hCu, fun hCy ↦ ?_⟩⟩
        rcases (coveringFacts_uses_iff hC y).mp hCy with rfl | rfl
        · exact hGny hGx
        · exact hxuv rfl
      · exact absurd hx' hxm1
    · rcases (mem_instantiateEdgeType_uses h2 x).mp hGx with hx' | rfl
      · exact absurd hx' hxm
      · obtain ⟨C, hC⟩ := hnl.1.2
        have ⟨hCI, _, hCv⟩ := (mem_coveringFacts_iff_uses hnl.1.1).mp hC
        refine ⟨C, mem_leftIncidentFacts.mpr ⟨hCI, hCv, fun hCy ↦ ?_⟩⟩
        rcases (coveringFacts_uses_iff hC y).mp hCy with rfl | rfl
        · exact hxvu rfl
        · exact hGny hGx
  have hL_I := hinc_transfer ha_ne_m ha_ne_m1 hne_uv hne_vu hab_nl.2.1
  have hR_I := hinc_transfer hb_ne_m hb_ne_m1
    (fun h ↦ hne_vu (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    (fun h ↦ hne_uv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))) hab_nl.2.2
  exact Finset.mem_erase.mpr ⟨hne_uv, Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hedge_I.fst_mem_dom, hedge_I.snd_mem_dom⟩, hedge_I, hL_I, hR_I⟩⟩

private lemma exists_no_nonLeafEdge_of_not_hasTightEdge {Q : Query σ}
    (hnt : ¬ Q.HasTightEdge) {I : DBInstance σ} (hQI : Q I) :
    ∃ I' : DBInstance σ, Q I' ∧ HasHom I' I ∧ ∀ u v, ¬ IsNonLeafEdge I' u v := by
  have haux : ∀ (n : ℕ) (K : DBInstance σ), (nonLeafPairs K).card = n → Q K →
      ∃ I' : DBInstance σ, Q I' ∧ HasHom I' K ∧ ∀ u v, ¬ IsNonLeafEdge I' u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard hQK
      by_cases hsome : ∃ u v, IsNonLeafEdge K u v
      · obtain ⟨u, v, hnl⟩ := hsome
        have hQd : Q (dissoc K u v) := by
          by_contra hnot
          exact hnt ⟨K, u, v, hnl, hQK, hnot⟩
        have hlt : (nonLeafPairs (dissoc K u v)).card < n :=
          hcard ▸ card_nonLeafPairs_dissoc_lt hnl
        obtain ⟨I', hQI', hhom, hno⟩ := ih _ hlt (dissoc K u v) rfl hQd
        exact ⟨I', hQI', hhom.trans (dissoc_hasHom K u v), hno⟩
      · push Not at hsome
        exact ⟨K, hQK, HasHom.refl K, hsome⟩
  exact haux (nonLeafPairs I).card I rfl hQI

private def IsAssignedParent (I : DBInstance σ) (x c : ℕ) : Prop :=
  IsEdge I c x ∧ leftIncidentFacts I x c = ∅ ∧
    ((leftIncidentFacts I c x).Nonempty ∨ c < x)

omit [DecidableEq σ] in
private lemma isAssignedParent_unique {I : DBInstance σ} {x c₁ c₂ : ℕ}
    (h₁ : IsAssignedParent I x c₁) (h₂ : IsAssignedParent I x c₂) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨F, hF⟩ := h₂.1.2
  have ⟨hFI, _, hFx⟩ := (mem_coveringFacts_iff_uses h₂.1.1).mp hF
  have hnc₁ : ¬ F.Uses c₁ := fun hc₁ ↦ by
    rcases (coveringFacts_uses_iff hF c₁).mp hc₁ with h | h
    · exact hne h
    · exact h₁.1.1 h
  have : F ∈ leftIncidentFacts I x c₁ := mem_leftIncidentFacts.mpr ⟨hFI, hFx, hnc₁⟩
  simp [h₁.2.1] at this

omit [DecidableEq σ] in
private lemma not_isAssignedParent_of_parent {I : DBInstance σ} {x c d : ℕ}
    (h₁ : IsAssignedParent I x c) (h₂ : IsAssignedParent I c d) : False := by
  have hdx : d = x := by
    by_contra hne
    obtain ⟨F, hF⟩ := h₁.1.2
    have ⟨hFI, hFc, _⟩ := (mem_coveringFacts_iff_uses h₁.1.1).mp hF
    have hnd : ¬ F.Uses d := fun hd ↦ by
      rcases (coveringFacts_uses_iff hF d).mp hd with h | h
      · exact h₂.1.1 h
      · exact hne h
    have : F ∈ leftIncidentFacts I c d := mem_leftIncidentFacts.mpr ⟨hFI, hFc, hnd⟩
    simp [h₂.2.1] at this
  subst hdx
  rcases h₁.2.2 with hne1 | hlt1
  · simp [h₂.2.1] at hne1
  · rcases h₂.2.2 with hne2 | hlt2
    · simp [h₁.2.1] at hne2
    · omega

omit [DecidableEq σ] in
private lemma edge_parent_dichotomy {I : DBInstance σ}
    (hno : ∀ u v, ¬ IsNonLeafEdge I u v) {a b : ℕ} (he : IsEdge I a b) :
    IsAssignedParent I a b ∨ IsAssignedParent I b a := by
  have hnot := hno a b
  by_cases hLa : (leftIncidentFacts I a b).Nonempty
  · have hLb : leftIncidentFacts I b a = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hRb ↦ hnot ⟨he, hLa, hRb⟩
    exact Or.inr ⟨he, hLb, Or.inl hLa⟩
  · have hLa' : leftIncidentFacts I a b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLa
    by_cases hLb : (leftIncidentFacts I b a).Nonempty
    · exact Or.inl ⟨isEdge_comm.mp he, hLa', Or.inl hLb⟩
    · rcases lt_or_gt_of_ne he.1 with hlt | hgt
      · exact Or.inr ⟨he, Finset.not_nonempty_iff_eq_empty.mp hLb, Or.inr hlt⟩
      · exact Or.inl ⟨isEdge_comm.mp he, hLa', Or.inr hgt⟩

/-- Constant upper bound on the size of a core subinstance of any instance without non-leaf edges
over a finite binary signature `σ`. -/
def starCoreBound (σ : Type) [Fintype σ] : ℕ :=
  let s := Fintype.card σ
  let edgeTypes := 2 ^ (2 * s)
  let starTypes := 2 ^ (s + edgeTypes)
  starTypes * (s + edgeTypes * (2 * s))

omit [DecidableEq σ] in
private lemma exists_bounded_subinstance_of_no_nonLeafEdge [Fintype σ] (I : DBInstance σ)
    (hno : ∀ u v, ¬ IsNonLeafEdge I u v) :
    ∃ J ⊆ I, HasHom I J ∧ J.card ≤ starCoreBound σ := by
  classical
  let isLeaf (x : ℕ) : Prop := ∃ c, IsAssignedParent I x c
  let centers : Finset ℕ := (dom I).filter fun c ↦ ¬ isLeaf c
  let leavesOf (c : ℕ) : Finset ℕ := (dom I).filter fun x ↦ IsAssignedParent I x c
  let unaryType (c : ℕ) : Finset σ := Finset.univ.filter fun R ↦ (⟨R, c, c⟩ : Fact σ) ∈ I
  let unaryFacts (c : ℕ) : DBInstance σ := (unaryType c).image fun R ↦ ⟨R, c, c⟩
  let leafTypes (c : ℕ) : Finset (Finset (σ × Bool)) := (leavesOf c).image (edgeType I c)
  let starSig (c : ℕ) : Finset σ × Finset (Finset (σ × Bool)) := (unaryType c, leafTypes c)
  let realizedSigs : Finset (Finset σ × Finset (Finset (σ × Bool))) := centers.image starSig
  have hrepC_ex : ∀ S ∈ realizedSigs, ∃ c ∈ centers, starSig c = S :=
    fun S hS ↦ Finset.mem_image.mp hS
  let repCenter (S : Finset σ × Finset (Finset (σ × Bool))) : ℕ :=
    if hS : S ∈ realizedSigs then (hrepC_ex S hS).choose else 0
  have hrepC_sig : ∀ {S}, S ∈ realizedSigs → starSig (repCenter S) = S := fun hS ↦ by
    simp only [repCenter, hS, ↓reduceDIte]; exact (hrepC_ex _ hS).choose_spec.2
  have hrepL_ex : ∀ (c : ℕ) (τ : Finset (σ × Bool)), τ ∈ leafTypes c →
      ∃ x ∈ leavesOf c, edgeType I c x = τ :=
    fun c τ hτ ↦ Finset.mem_image.mp hτ
  let repLeaf (c : ℕ) (τ : Finset (σ × Bool)) : ℕ :=
    if hτ : τ ∈ leafTypes c then (hrepL_ex c τ hτ).choose else 0
  have hrepL_type : ∀ {c τ}, τ ∈ leafTypes c → edgeType I c (repLeaf c τ) = τ := fun hτ ↦ by
    simp only [repLeaf, hτ, ↓reduceDIte]; exact (hrepL_ex _ _ hτ).choose_spec.2
  let chosenCenters : Finset ℕ := realizedSigs.image repCenter
  let chosenStarFacts (c : ℕ) : DBInstance σ :=
    unaryFacts c ∪ (leafTypes c).biUnion fun τ ↦ coveringFacts I c (repLeaf c τ)
  let J : DBInstance σ := chosenCenters.biUnion chosenStarFacts
  have hJ_sub : J ⊆ I := by
    intro F hF
    obtain ⟨c, _, hFc⟩ := Finset.mem_biUnion.mp hF
    rcases Finset.mem_union.mp hFc with hu | hl
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hR).2
    · obtain ⟨τ, _, hcov⟩ := Finset.mem_biUnion.mp hl
      exact coveringFacts_subset I c _ hcov
  let g : ℕ → ℕ := fun x ↦
    if hl : isLeaf x then
      let c := hl.choose
      repLeaf (repCenter (starSig c)) (edgeType I c x)
    else
      repCenter (starSig x)
  have hg_center : ∀ {c}, c ∈ centers →
      g c ∈ chosenCenters ∧ starSig (g c) = starSig c := by
    intro c hc
    have hnl : ¬ isLeaf c := (Finset.mem_filter.mp hc).2
    have hS : starSig c ∈ realizedSigs := Finset.mem_image_of_mem starSig hc
    simp only [g, hnl, ↓reduceDIte]
    exact ⟨Finset.mem_image_of_mem repCenter hS, hrepC_sig hS⟩
  have hg_leaf : ∀ {x c}, IsAssignedParent I x c →
      c ∈ centers ∧
        edgeType I c x ∈ leafTypes (g c) ∧
        g x = repLeaf (g c) (edgeType I c x) ∧
        edgeType I (g c) (g x) = edgeType I c x := by
    intro x c hxc
    have hc_not_leaf : ¬ isLeaf c := fun ⟨d, hcd⟩ ↦ not_isAssignedParent_of_parent hxc hcd
    have hc_mem : c ∈ centers := Finset.mem_filter.mpr ⟨hxc.1.fst_mem_dom, hc_not_leaf⟩
    have hx_leaf : isLeaf x := ⟨c, hxc⟩
    have hc_eq : hx_leaf.choose = c := isAssignedParent_unique hx_leaf.choose_spec hxc
    have hgx : g x = repLeaf (repCenter (starSig c)) (edgeType I c x) := by
      simp only [g, hx_leaf, ↓reduceDIte, hc_eq]
    have hgc : g c = repCenter (starSig c) := by simp only [g, hc_not_leaf, ↓reduceDIte]
    have hx_in : x ∈ leavesOf c := Finset.mem_filter.mpr ⟨hxc.1.snd_mem_dom, hxc⟩
    have hτ_c : edgeType I c x ∈ leafTypes c := Finset.mem_image_of_mem _ hx_in
    have hτ_gc : edgeType I c x ∈ leafTypes (g c) := by
      have hsig : leafTypes (g c) = leafTypes c := congrArg Prod.snd (hg_center hc_mem).2
      rwa [hsig]
    exact ⟨hc_mem, hτ_gc, hgx.trans (by rw [hgc]), by rw [hgx, ← hgc, hrepL_type hτ_gc]⟩
  have hhom : HasHom I J := by
    refine ⟨g, fun F hF ↦ ?_⟩
    by_cases hxy : F.fst = F.snd
    · set c := F.fst
      have hF_eq : F = ⟨F.rel, c, c⟩ := Fact.ext rfl rfl hxy.symm
      have hc_not_leaf : ¬ isLeaf c := by
        rintro ⟨d, hcd⟩
        have hmem : F ∈ leftIncidentFacts I c d :=
          mem_leftIncidentFacts.mpr ⟨hF, Or.inl rfl, fun hd ↦ by
            rw [hF_eq] at hd; rcases hd with rfl | rfl <;> exact hcd.1.1 rfl⟩
        simp [hcd.2.1] at hmem
      have hc_mem : c ∈ centers := Finset.mem_filter.mpr ⟨fst_mem_dom hF, hc_not_leaf⟩
      obtain ⟨hgc_in, hsig⟩ := hg_center hc_mem
      have hR : F.rel ∈ unaryType (g c) := by
        have hu : unaryType (g c) = unaryType c := congrArg Prod.fst hsig
        rw [hu]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_eq ▸ hF⟩
      refine Finset.mem_biUnion.mpr ⟨g c, hgc_in, Finset.mem_union_left _ ?_⟩
      refine Finset.mem_image.mpr ⟨F.rel, hR, ?_⟩
      rw [hF_eq]
      rfl
    · have hedge : IsEdge I F.fst F.snd :=
        ⟨hxy, F, mem_coveringFacts.mpr ⟨hxy, hF, Or.inl ⟨rfl, rfl⟩⟩⟩
      rcases edge_parent_dichotomy hno hedge with hpar | hpar
      · obtain ⟨hc_mem, hτ, hgx, htype⟩ := hg_leaf hpar
        obtain ⟨hgc_in, _⟩ := hg_center hc_mem
        have hF_cov : F ∈ instantiateEdgeType (edgeType I F.snd F.fst) F.snd F.fst := by
          rw [instantiateEdgeType_edgeType]
          exact mem_coveringFacts.mpr ⟨Ne.symm hxy, hF, Or.inr ⟨rfl, rfl⟩⟩
        have hmapped : F.map g ∈ coveringFacts I (g F.snd) (g F.fst) := by
          have hne_g : g F.snd ≠ g F.fst :=
            (edgeType_nonempty_iff.mp (htype ▸ edgeType_nonempty_iff.mpr hpar.1)).1
          have hmap_in := map_mem_of_edgeType_subset
            (I' := I) (a := F.snd) (b := F.fst) (h := g) htype.symm.subset hF_cov
          exact (mem_coveringFacts_iff_uses hne_g).mpr ⟨hmap_in, Or.inr rfl, Or.inl rfl⟩
        exact Finset.mem_biUnion.mpr ⟨g F.snd, hgc_in, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨edgeType I F.snd F.fst, hτ, hgx ▸ hmapped⟩)⟩
      · obtain ⟨hc_mem, hτ, hgx, htype⟩ := hg_leaf hpar
        obtain ⟨hgc_in, _⟩ := hg_center hc_mem
        have hF_cov : F ∈ instantiateEdgeType (edgeType I F.fst F.snd) F.fst F.snd := by
          rw [instantiateEdgeType_edgeType]
          exact mem_coveringFacts.mpr ⟨hxy, hF, Or.inl ⟨rfl, rfl⟩⟩
        have hmapped : F.map g ∈ coveringFacts I (g F.fst) (g F.snd) := by
          have hne_g : g F.fst ≠ g F.snd :=
            (edgeType_nonempty_iff.mp (htype ▸ edgeType_nonempty_iff.mpr hpar.1)).1
          have hmap_in := map_mem_of_edgeType_subset
            (I' := I) (a := F.fst) (b := F.snd) (h := g) htype.symm.subset hF_cov
          exact (mem_coveringFacts_iff_uses hne_g).mpr ⟨hmap_in, Or.inl rfl, Or.inr rfl⟩
        exact Finset.mem_biUnion.mpr ⟨g F.fst, hgc_in, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨edgeType I F.fst F.snd, hτ, hgx ▸ hmapped⟩)⟩
  have hJ_card : J.card ≤ starCoreBound σ := by
    set s := Fintype.card σ
    have hsb : Fintype.card (σ × Bool) = 2 * s := by simp [s, Nat.mul_comm]
    have het : Fintype.card (Finset (σ × Bool)) = 2 ^ (2 * s) := by simp [hsb]
    have hst : Fintype.card (Finset σ × Finset (Finset (σ × Bool))) = 2 ^ (s + 2 ^ (2 * s)) := by
      simp [s, het, pow_add]
    have hcc : chosenCenters.card ≤ 2 ^ (s + 2 ^ (2 * s)) :=
      Finset.card_image_le.trans ((Finset.card_le_univ realizedSigs).trans_eq hst)
    have hstar : ∀ c : ℕ, (chosenStarFacts c).card ≤ s + 2 ^ (2 * s) * (2 * s) := fun c ↦ by
      have hu : (unaryFacts c).card ≤ s :=
        Finset.card_image_le.trans (Finset.card_le_univ (unaryType c))
      have hl : ((leafTypes c).biUnion fun τ ↦ coveringFacts I c (repLeaf c τ)).card ≤
          2 ^ (2 * s) * (2 * s) := by
        calc ((leafTypes c).biUnion fun τ ↦ coveringFacts I c (repLeaf c τ)).card
            ≤ ∑ τ ∈ leafTypes c, (coveringFacts I c (repLeaf c τ)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _τ ∈ leafTypes c, (2 * s) := Finset.sum_le_sum fun τ _ ↦ by
              rw [← card_edgeType]
              exact (Finset.card_le_univ _).trans_eq hsb
          _ = (leafTypes c).card * (2 * s) := by simp
          _ ≤ 2 ^ (2 * s) * (2 * s) :=
              Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq het)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hu hl)
    calc J.card
        ≤ ∑ c ∈ chosenCenters, (chosenStarFacts c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ chosenCenters, (s + 2 ^ (2 * s) * (2 * s)) :=
          Finset.sum_le_sum fun c _ ↦ hstar c
      _ = chosenCenters.card * (s + 2 ^ (2 * s) * (2 * s)) := by simp
      _ ≤ starCoreBound σ := Nat.mul_le_mul_right _ hcc
  exact ⟨J, hJ_sub, hhom, hJ_card⟩

/-- **Theorem 3.4** (`\label{thm:tight}`, `basic.tex:102–105`; Theorem 6.6 of
Amarilli–Ceylan 2021): every unbounded homomorphism-closed query `Q` on a finite binary signature
`σ` has a model with a tight edge. Proved under standard Lean axioms by terminating iterative
dissociation and bounded star-forest reduction (`basic.tex:110–121`). -/
theorem exists_tightEdge_of_isUnbounded [Finite σ] {Q : Query σ}
    (hQ : Q.IsHomClosed) (hUnb : Q.IsUnbounded) : Q.HasTightEdge := by
  let _ := Fintype.ofFinite σ
  by_contra hnt
  obtain ⟨I, hmin, hgt⟩ :=
    Query.isUnbounded_iff_forall_exists_minimal_card_gt.mp hUnb (starCoreBound σ)
  obtain ⟨I', hQI', ⟨h, hh⟩, hno⟩ := exists_no_nonLeafEdge_of_not_hasTightEdge hnt hmin.1
  obtain ⟨J', hJ'sub, hhomJ', hJ'card⟩ := exists_bounded_subinstance_of_no_nonLeafEdge I' hno
  have hQJ' : Q J' := hQ hQI' hhomJ'
  let J : DBInstance σ := J'.image (Fact.map h)
  have hJsub : J ⊆ I := (Finset.image_subset_image hJ'sub).trans hh.image_subset
  have hQJ : Q J := hQ hQJ' (hasHom_image J' h)
  have hJcard : J.card < I.card := Finset.card_image_le.trans_lt (hJ'card.trans_lt hgt)
  have hJssub : J ⊂ I :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hJsub, fun heq ↦ hJcard.ne (congrArg Finset.card heq)⟩
  exact hmin.2 hJssub hQJ

end Edges

end Papers.arxiv_2209_11177
