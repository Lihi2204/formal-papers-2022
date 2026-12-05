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

public import Papers.arxiv_2209_11177.TightEdges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Critical Weights, Clean Tight Edges, Sequential Dissociation, and Critical Models

Formalizes Section 4 and Appendix `apx:minimal` of Antoine Amarilli,
*"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`):

* Edge weight (`edgeWeight`, Example 4.2), critical weight `Θ` (`Query.criticalWeight`), Claim 4.4
  (`Query.dissoc_of_edgeWeight_lt`), and Example 4.5 (`minimal.tex:35–91`).
* Left and right garbage facts (`leftGarbageElems`, `rightGarbageElems`, `leftGarbageFacts`,
  `rightGarbageFacts`, `garbageFacts`), clean edges (`IsCleanEdge`), Example 4.7, a general
  sequential extended-dissociation record (`DanglingExt`) reused across Sections 4–6, and Claim 4.8
  (`Query.exists_clean_tightEdge`) (`minimal.tex:96–278`).
* Triangles (`FormsTriangle`), copy edges (`IsCopyEdge`), left and right copy elements, copy facts,
  and extra facts (`leftCopyElems`, `rightCopyElems`, `leftCopyFacts`, `rightCopyFacts`,
  `copyFacts`, `leftExtraFacts`, `rightExtraFacts`, `extraFacts`), extra weight (`extraWeight`),
  critical extra weight `Ξ` (`Query.criticalExtraWeight`), Example 4.12, and Claim 4.13
  (`Query.dissoc_of_extraWeight_lt`) (`minimal.tex:303–464`).
* Lexicographic weight (`lexWeight`, `LexLt`), critical lexicographic weight `Λ`
  (`Query.criticalLexWeight`), and Claim 4.15 (`Query.dissoc_of_lexWeight_lt`)
  (`minimal.tex:477–507`).
* Critical models (`CriticalModel`), Lemma 4.18 (`subinstance_weight_step`), and **Proposition
  4.17** (`Query.exists_criticalModel`) (`minimal.tex:521–741`).
-/

public section

namespace Papers.arxiv_2209_11177

section Weights

variable {σ : Type}

/-! ### Edge weight, critical weight `Θ`, and Claim 4.4 (`minimal.tex:35–91`) -/

/-- **Definition 4.1** (`minimal.tex:35–38`): the **weight** of an ordered pair `e = (u, v)` in `I`
is the number of covering facts of `e` (strictly positive whenever `e` is an edge). -/
@[expose]
def edgeWeight (I : DBInstance σ) (u v : ℕ) : ℕ :=
  (coveringFacts I u v).card

theorem edgeWeight_pos {I : DBInstance σ} {u v : ℕ} (he : IsEdge I u v) :
    0 < edgeWeight I u v :=
  Finset.card_pos.mpr he.2

theorem edgeWeight_comm (I : DBInstance σ) (u v : ℕ) :
    edgeWeight I u v = edgeWeight I v u := by
  simp only [edgeWeight, coveringFacts_comm]

/-- `edgeWeight I u v` equals `(coveringFacts I u v).card`. -/
theorem edgeWeight_eq_card_coveringFacts (I : DBInstance σ) (u v : ℕ) :
    edgeWeight I u v = (coveringFacts I u v).card :=
  rfl

/-- Congruence of `edgeWeight` when `coveringFacts` coincide. -/
theorem edgeWeight_congr_coveringFacts {I J : DBInstance σ} {u v : ℕ}
    (h : coveringFacts I u v = coveringFacts J u v) :
    edgeWeight I u v = edgeWeight J u v := by
  simp only [edgeWeight, h]

theorem edgeWeight_mono {I J : DBInstance σ} (hIJ : I ⊆ J) (u v : ℕ) :
    edgeWeight I u v ≤ edgeWeight J u v :=
  Finset.card_le_card fun _ hF ↦ by
    obtain ⟨hne, hI, hdir⟩ := mem_coveringFacts.mp hF
    exact mem_coveringFacts.mpr ⟨hne, hIJ hI, hdir⟩

variable [DecidableEq σ]

theorem edgeWeight_eq_card_edgeType (I : DBInstance σ) (u v : ℕ) :
    edgeWeight I u v = (edgeType I u v).card :=
  (card_edgeType I u v).symm

/-- **Example 4.2** (`minimal.tex:40–43`): the weight of `(a, b)` in
`I = {R(b, b), T(b, c), S(b, a), S'(b, a), U(a, b)}` (with distinct `S, S'` and distinct `a, b, c`)
is `3`. -/
theorem example_4_2_edgeWeight {R T S S' U : σ} (hSS' : S ≠ S')
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) :
    let I : DBInstance σ := {⟨R, b, b⟩, ⟨T, b, c⟩, ⟨S, b, a⟩, ⟨S', b, a⟩, ⟨U, a, b⟩}
    edgeWeight I a b = 3 := by
  intro I
  have hcov : coveringFacts I a b = {⟨S, b, a⟩, ⟨S', b, a⟩, ⟨U, a, b⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, hab, not_false_eq_true, true_and, I, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp_all
    · rintro (rfl | rfl | rfl) <;> simp
  rw [edgeWeight, hcov, Finset.card_insert_of_notMem (by simp [hSS', hab.symm]),
    Finset.card_insert_of_notMem (by simp [hab.symm]), Finset.card_singleton]

/-- **Definition 4.3** (`minimal.tex:48–52`): the **critical weight** `Θ` of a query `Q` is the
minimum weight of a tight edge across all models of `Q` (`0` if `Q` has no tight edge). -/
noncomputable def Query.criticalWeight (Q : Query σ) : ℕ := by
  classical
  exact if h : ∃ w, ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = w then
    Nat.find h
  else 0

private lemma exists_tight_weight {Q : Query σ} (h : Q.HasTightEdge) :
    ∃ w, ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = w := by
  obtain ⟨I, u, v, ht⟩ := h
  exact ⟨edgeWeight I u v, I, u, v, ht, rfl⟩

/-- When `Q` has a tight edge, some model and tight edge achieve `Q.criticalWeight`. -/
theorem Query.exists_tightEdge_criticalWeight {Q : Query σ} (h : Q.HasTightEdge) :
    ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight := by
  classical
  have hex := exists_tight_weight h
  simpa only [Query.criticalWeight, hex, ↓reduceDIte] using Nat.find_spec hex

/-- Every tight edge of `Q` has weight at least `Q.criticalWeight`. -/
theorem Query.criticalWeight_le {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (ht : Q.IsTightEdge I u v) : Q.criticalWeight ≤ edgeWeight I u v := by
  classical
  have hex : ∃ w, ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = w :=
    ⟨edgeWeight I u v, I, u, v, ht, rfl⟩
  simp only [Query.criticalWeight, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨I, u, v, ht, rfl⟩

/-- When `Q` has a tight edge, `Q.criticalWeight ≥ 1` (`minimal.tex:49`). -/
theorem Query.criticalWeight_pos {Q : Query σ} (h : Q.HasTightEdge) :
    0 < Q.criticalWeight := by
  obtain ⟨I, u, v, ht, hw⟩ := Q.exists_tightEdge_criticalWeight h
  rw [← hw]
  exact edgeWeight_pos ht.1.1

/-- **Claim 4.4** (`\label{clm:dissocweight}`, `minimal.tex:61–71`): if `I` satisfies `Q` and
`e = (u, v)` is a non-leaf edge of `I` with `edgeWeight I u v < Q.criticalWeight`, then
`dissoc I u v` also satisfies `Q`. -/
theorem Query.dissoc_of_edgeWeight_lt {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (hQI : Q I) (hnl : IsNonLeafEdge I u v) (hlt : edgeWeight I u v < Q.criticalWeight) :
    Q (dissoc I u v) := by
  by_contra hnot
  exact (not_le_of_gt hlt) (Q.criticalWeight_le ⟨hnl, hQI, hnot⟩)

/-- Extended dissociation of any distinct pair `(u, v)` with `edgeWeight I u v < Q.criticalWeight`
preserves any homomorphism-closed query `Q`. -/
theorem Query.extDissoc_of_edgeWeight_lt {Q : Query σ} (hQ : Q.IsHomClosed)
    {I : DBInstance σ} {u v : ℕ} (hQI : Q I) (hlt : edgeWeight I u v < Q.criticalWeight) :
    Q (extDissoc I u v) := by
  by_cases hnl : IsNonLeafEdge I u v
  · rw [extDissoc_eq_dissoc hnl]
    exact Q.dissoc_of_edgeWeight_lt hQI hnl hlt
  · exact (extDissoc_iff_of_not_isNonLeafEdge hQ hnl).mpr hQI

/-! ### Garbage facts and clean edges (`minimal.tex:96–123`) -/

/-- Elements `t` such that `(u, t)` is an edge whose directional type is a strict subset of
`edgeType I u v` (`minimal.tex:100–102`). -/
@[expose]
def leftGarbageElems (I : DBInstance σ) (u v : ℕ) : Finset ℕ :=
  (dom I).filter fun t ↦ IsEdge I u t ∧ edgeType I u t ⊂ edgeType I u v

/-- Elements `w` such that `(w, v)` is an edge whose directional type is a strict subset of
`edgeType I u v` (`minimal.tex:102–104`). -/
@[expose]
def rightGarbageElems (I : DBInstance σ) (u v : ℕ) : Finset ℕ :=
  (dom I).filter fun w ↦ IsEdge I w v ∧ edgeType I w v ⊂ edgeType I u v

/-- **Left garbage facts** of `(u, v)` in `I` (`minimal.tex:100–102`). -/
@[expose]
def leftGarbageFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  (leftGarbageElems I u v).biUnion fun t ↦ coveringFacts I u t

/-- **Right garbage facts** of `(u, v)` in `I` (`minimal.tex:102–104`). -/
@[expose]
def rightGarbageFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  (rightGarbageElems I u v).biUnion fun w ↦ coveringFacts I w v

/-- All **garbage facts** of `(u, v)` in `I` (`minimal.tex:106–108`). -/
@[expose]
def garbageFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  leftGarbageFacts I u v ∪ rightGarbageFacts I u v

theorem leftGarbageElems_notMem_v (I : DBInstance σ) (u v : ℕ) :
    v ∉ leftGarbageElems I u v := fun h ↦ (Finset.mem_filter.mp h).2.2.ne rfl

theorem rightGarbageElems_notMem_u (I : DBInstance σ) (u v : ℕ) :
    u ∉ rightGarbageElems I u v := fun h ↦ (Finset.mem_filter.mp h).2.2.ne rfl

theorem leftGarbageFacts_subset_leftIncident (I : DBInstance σ) (u v : ℕ) :
    leftGarbageFacts I u v ⊆ leftIncidentFacts I u v := by
  intro F hF
  obtain ⟨t, ht, hcov⟩ := Finset.mem_biUnion.mp hF
  have ht_ne_v : t ≠ v := fun r ↦ leftGarbageElems_notMem_v I u v (r ▸ ht)
  obtain ⟨_, hut, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hFI, hFu, _⟩ := (mem_coveringFacts_iff_uses hut.1).mp hcov
  refine mem_leftIncidentFacts.mpr ⟨hFI, hFu, fun hFv ↦ ?_⟩
  rcases (coveringFacts_uses_iff hcov v).mp hFv with rfl | rfl
  · exact (Finset.mem_filter.mp ht).2.2.not_subset (by simp)
  · exact ht_ne_v rfl

theorem rightGarbageFacts_subset_rightIncident (I : DBInstance σ) (u v : ℕ) :
    rightGarbageFacts I u v ⊆ rightIncidentFacts I u v := by
  intro F hF
  obtain ⟨w, hw, hcov⟩ := Finset.mem_biUnion.mp hF
  have hw_ne_u : w ≠ u := fun r ↦ rightGarbageElems_notMem_u I u v (r ▸ hw)
  obtain ⟨_, hwv, _⟩ := Finset.mem_filter.mp hw
  obtain ⟨hFI, _, hFv⟩ := (mem_coveringFacts_iff_uses hwv.1).mp hcov
  refine mem_rightIncidentFacts.mpr ⟨hFI, hFv, fun hFu ↦ ?_⟩
  rcases (coveringFacts_uses_iff hcov u).mp hFu with rfl | rfl
  · exact hw_ne_u rfl
  · exact (Finset.mem_filter.mp hw).2.2.not_subset (by simp)

/-- An edge `(u, v)` in `I` is **clean** if it has no left or right garbage facts
(`minimal.tex:106–108`). -/
@[expose]
def IsCleanEdge (I : DBInstance σ) (u v : ℕ) : Prop :=
  garbageFacts I u v = ∅

theorem isCleanEdge_iff {I : DBInstance σ} {u v : ℕ} :
    IsCleanEdge I u v ↔ leftGarbageElems I u v = ∅ ∧ rightGarbageElems I u v = ∅ := by
  constructor
  · intro h
    obtain ⟨hL, hR⟩ := Finset.union_eq_empty.mp h
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · obtain ⟨F, hF⟩ := (Finset.mem_filter.mp ht).2.1.2
      exact Finset.notMem_empty F (hL ▸ Finset.mem_biUnion.mpr ⟨t, ht, hF⟩)
    · obtain ⟨F, hF⟩ := (Finset.mem_filter.mp hw).2.1.2
      exact Finset.notMem_empty F (hR ▸ Finset.mem_biUnion.mpr ⟨w, hw, hF⟩)
  · rintro ⟨hL, hR⟩
    simp [IsCleanEdge, garbageFacts, leftGarbageFacts, rightGarbageFacts, hL, hR]

/-- **Example 4.7** (`minimal.tex:111–123`): exact computation of the left and right garbage facts
of `(a, b)` in `I = {S(a, b'), U(a, a), S(a, b), S'(b, a), T(c, b), S(c, b), S'(d, b), S'(b, e),
S(f, b)}`. -/
theorem example_4_7_garbageFacts {S S' T U : σ} (hSS' : S ≠ S') (hTS : T ≠ S)
    {a b b' c d e f : ℕ}
    (hdist : ([a, b, b', c, d, e, f] : List ℕ).Nodup) :
    let I : DBInstance σ :=
      {⟨S, a, b'⟩, ⟨U, a, a⟩, ⟨S, a, b⟩, ⟨S', b, a⟩,
       ⟨T, c, b⟩, ⟨S, c, b⟩, ⟨S', d, b⟩, ⟨S', b, e⟩, ⟨S, f, b⟩}
    leftGarbageFacts I a b = {⟨S, a, b'⟩} ∧
    rightGarbageFacts I a b = {⟨S', b, e⟩, ⟨S, f, b⟩} := by
  intro I
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hab, hab', hac, had, hae, haf⟩, ⟨hbb', hbc, hbd, hbe, hbf⟩,
    ⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, _, _⟩ := hdist
  have htype_ab : edgeType I a b = {(S, true), (S', false)} := by
    have hcov_ab : coveringFacts I a b = {⟨S, a, b⟩, ⟨S', b, a⟩} := by
      ext F
      simp only [mem_coveringFacts, ne_eq, hab, not_false_eq_true, true_and, I, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
          simp_all
      · rintro (rfl | rfl) <;> simp
    simp [edgeType_eq_image_coveringFacts, hcov_ab, hab.symm]
  have hcov_ab' : coveringFacts I a b' = {⟨S, a, b'⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, hab', not_false_eq_true, true_and, I, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro rfl; simp
  have htype_ab' : edgeType I a b' = {(S, true)} := by
    simp [edgeType_eq_image_coveringFacts, hcov_ab']
  have hL : leftGarbageElems I a b = {b'} := by
    ext x
    simp only [leftGarbageElems, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨hax, F, hF⟩, hss⟩
      obtain ⟨_, hFI, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_coveringFacts.mp hF
      · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hFI
        rcases hFI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hFI
        rcases hFI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · intro hx; subst x
      refine ⟨snd_mem_dom (F := ⟨S, a, b'⟩) (by simp [I]),
        ⟨hab', ⟨S, a, b'⟩, by simp [hcov_ab']⟩, ?_⟩
      rw [htype_ab', htype_ab, Finset.ssubset_iff_subset_ne]
      refine ⟨by simp, fun h ↦ ?_⟩
      have : (S', false) ∈ ({(S, true)} : Finset (σ × Bool)) := h ▸ by simp
      simp at this
  have hcov_eb : coveringFacts I e b = {⟨S', b, e⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, hbe.symm, not_false_eq_true, true_and, I,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro rfl; simp
  have hcov_fb : coveringFacts I f b = {⟨S, f, b⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, hbf.symm, not_false_eq_true, true_and, I,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro rfl; simp
  have hR : rightGarbageElems I a b = {e, f} := by
    ext x
    simp only [rightGarbageElems, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨hxb, F, hF⟩, hss⟩
      obtain ⟨_, hFI, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_coveringFacts.mp hF
      · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hFI
        rcases hFI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        · have hT : (T, true) ∈ edgeType I x b :=
            mem_edgeType.mpr ⟨by assumption, by simp [I, h1]⟩
          have := hss.1 hT; simp [hTS] at this
        · have hT : (T, true) ∈ edgeType I x b :=
            mem_edgeType.mpr ⟨by assumption, by simp [I, h1]⟩
          have := hss.1 hT; simp [hTS] at this
        · have hS' : (S', true) ∈ edgeType I x b :=
            mem_edgeType.mpr ⟨by assumption, by simp [I, h1]⟩
          exact hSS' (by have := hss.1 hS'; simp at this; exact this.symm)
      · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hFI
        rcases hFI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · rintro (hx | hx) <;> subst x
      · refine ⟨snd_mem_dom (F := ⟨S', b, e⟩) (by simp [I]),
          ⟨hbe.symm, ⟨S', b, e⟩, by simp [hcov_eb]⟩, ?_⟩
        have ht : edgeType I e b = {(S', false)} := by
          simp [edgeType_eq_image_coveringFacts, hcov_eb, hbe]
        rw [ht, htype_ab, Finset.ssubset_iff_subset_ne]
        refine ⟨by simp, fun h ↦ ?_⟩
        have : (S, true) ∈ ({(S', false)} : Finset (σ × Bool)) := h ▸ by simp
        simp at this
      · refine ⟨fst_mem_dom (F := ⟨S, f, b⟩) (by simp [I]),
          ⟨hbf.symm, ⟨S, f, b⟩, by simp [hcov_fb]⟩, ?_⟩
        have ht : edgeType I f b = {(S, true)} := by simp [edgeType_eq_image_coveringFacts, hcov_fb]
        rw [ht, htype_ab, Finset.ssubset_iff_subset_ne]
        refine ⟨by simp, fun h ↦ ?_⟩
        have : (S', false) ∈ ({(S, true)} : Finset (σ × Bool)) := h ▸ by simp
        simp at this
  simp [leftGarbageFacts, rightGarbageFacts, hL, hR, hcov_ab', hcov_eb, hcov_fb]

/-! ### Triangles, copy elements/facts, extra facts/weight,
  and Claim 4.13 (`minimal.tex:303–464`) -/

/-- An element `w` forms a **triangle** with `(u, v)` in `I` if both `(u, w)` and `(v, w)` are
edges of `I` (`minimal.tex:305–308`). -/
@[expose]
def FormsTriangle (I : DBInstance σ) (u v w : ℕ) : Prop :=
  IsEdge I u w ∧ IsEdge I v w

instance instDecidableFormsTriangle (I : DBInstance σ) (u v w : ℕ) :
    Decidable (FormsTriangle I u v w) :=
  inferInstanceAs (Decidable (IsEdge I u w ∧ IsEdge I v w))

/-- An edge `(u', v')` is a **copy** of `(u, v)` in `I` if its directional edge type equals that
of `(u, v)` (`minimal.tex:310–313`). -/
@[expose]
def IsCopyEdge (I : DBInstance σ) (u v u' v' : ℕ) : Prop :=
  IsEdge I u' v' ∧ edgeType I u' v' = edgeType I u v

/-- Characterization of `IsCopyEdge I u v u' v'`. -/
theorem isCopyEdge_iff {I : DBInstance σ} {u v u' v' : ℕ} :
    IsCopyEdge I u v u' v' ↔ IsEdge I u' v' ∧ edgeType I u' v' = edgeType I u v :=
  Iff.rfl

instance instDecidableIsCopyEdge (I : DBInstance σ) (u v u' v' : ℕ) :
    Decidable (IsCopyEdge I u v u' v') :=
  inferInstanceAs (Decidable (IsEdge I u' v' ∧ edgeType I u' v' = edgeType I u v))

/-- **Left copy elements** of `(u, v)` in `I`: elements `t ≠ v` such that `(u, t)` is a copy of
`(u, v)` and `t` does not form a triangle with `(u, v)` (`minimal.tex:323–326`). -/
@[expose]
def leftCopyElems (I : DBInstance σ) (u v : ℕ) : Finset ℕ :=
  (dom I).filter fun t ↦ t ≠ v ∧ IsCopyEdge I u v u t ∧ ¬ FormsTriangle I u v t

/-- Membership in `leftCopyElems I u v`. -/
theorem mem_leftCopyElems {I : DBInstance σ} {u v t : ℕ} :
    t ∈ leftCopyElems I u v ↔
      t ∈ dom I ∧ t ≠ v ∧ IsCopyEdge I u v u t ∧ ¬ FormsTriangle I u v t :=
  Finset.mem_filter

/-- **Right copy elements** of `(u, v)` in `I`: elements `w ≠ u` such that `(w, v)` is a copy of
`(u, v)` and `w` does not form a triangle with `(u, v)` (`minimal.tex:351–353`). -/
@[expose]
def rightCopyElems (I : DBInstance σ) (u v : ℕ) : Finset ℕ :=
  (dom I).filter fun w ↦ w ≠ u ∧ IsCopyEdge I u v w v ∧ ¬ FormsTriangle I u v w

/-- Membership in `rightCopyElems I u v`. -/
theorem mem_rightCopyElems {I : DBInstance σ} {u v w : ℕ} :
    w ∈ rightCopyElems I u v ↔
      w ∈ dom I ∧ w ≠ u ∧ IsCopyEdge I u v w v ∧ ¬ FormsTriangle I u v w :=
  Finset.mem_filter

/-- Left and right copy elements are always disjoint (`minimal.tex:354–355`). -/
theorem disjoint_leftCopyElems_rightCopyElems (I : DBInstance σ) (u v : ℕ) :
    Disjoint (leftCopyElems I u v) (rightCopyElems I u v) := by
  rw [Finset.disjoint_left]
  intro x hL hR
  obtain ⟨_, _, hcL, hnt⟩ := Finset.mem_filter.mp hL
  obtain ⟨_, _, hcR, _⟩ := Finset.mem_filter.mp hR
  exact hnt ⟨hcL.1, isEdge_comm.mp hcR.1⟩

/-- **Left copy facts** of `(u, v)` in `I` (`minimal.tex:323–326`). -/
@[expose]
def leftCopyFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  (leftCopyElems I u v).biUnion fun t ↦ coveringFacts I u t

/-- **Right copy facts** of `(u, v)` in `I` (`minimal.tex:351–353`). -/
@[expose]
def rightCopyFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  (rightCopyElems I u v).biUnion fun w ↦ coveringFacts I w v

/-- All **copy facts** of `(u, v)` in `I` (`minimal.tex:356–358`). -/
@[expose]
def copyFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  leftCopyFacts I u v ∪ rightCopyFacts I u v

theorem leftCopyFacts_subset_leftIncident (I : DBInstance σ) (u v : ℕ) :
    leftCopyFacts I u v ⊆ leftIncidentFacts I u v := by
  intro F hF
  obtain ⟨t, ht, hcov⟩ := Finset.mem_biUnion.mp hF
  obtain ⟨_, htv, hcopy, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hFI, hFu, _⟩ := (mem_coveringFacts_iff_uses hcopy.1.1).mp hcov
  refine mem_leftIncidentFacts.mpr ⟨hFI, hFu, fun hFv ↦ ?_⟩
  rcases (coveringFacts_uses_iff hcov v).mp hFv with rfl | rfl
  · exact hcopy.1.2.ne_empty (by simp [← Finset.card_eq_zero, ← card_edgeType, hcopy.2])
  · exact htv rfl

theorem rightCopyFacts_subset_rightIncident (I : DBInstance σ) (u v : ℕ) :
    rightCopyFacts I u v ⊆ rightIncidentFacts I u v := by
  intro F hF
  obtain ⟨w, hw, hcov⟩ := Finset.mem_biUnion.mp hF
  obtain ⟨_, hwu, hcopy, _⟩ := Finset.mem_filter.mp hw
  obtain ⟨hFI, _, hFv⟩ := (mem_coveringFacts_iff_uses hcopy.1.1).mp hcov
  refine mem_rightIncidentFacts.mpr ⟨hFI, hFv, fun hFu ↦ ?_⟩
  rcases (coveringFacts_uses_iff hcov u).mp hFu with rfl | rfl
  · exact hwu rfl
  · exact hcopy.1.2.ne_empty (by simp [← Finset.card_eq_zero, ← card_edgeType, hcopy.2])

theorem card_leftCopyFacts (I : DBInstance σ) (u v : ℕ) :
    (leftCopyFacts I u v).card = (leftCopyElems I u v).card * edgeWeight I u v := by
  have hdisj : (leftCopyElems I u v : Set ℕ).PairwiseDisjoint (coveringFacts I u) := by
    intro t₁ ht₁ t₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    have hu1 := (Finset.mem_filter.mp ht₁).2.2.1.1.1
    have ht1F := ((mem_coveringFacts_iff_uses hu1).mp h1).2.2
    rcases (coveringFacts_uses_iff h2 t₁).mp ht1F with rfl | rfl
    · exact hu1 rfl
    · exact hne rfl
  rw [leftCopyFacts, Finset.card_biUnion hdisj]
  have hcard : ∀ t ∈ leftCopyElems I u v, (coveringFacts I u t).card = edgeWeight I u v := by
    intro t ht
    rw [← card_edgeType, (Finset.mem_filter.mp ht).2.2.1.2, edgeWeight_eq_card_edgeType]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

theorem card_rightCopyFacts (I : DBInstance σ) (u v : ℕ) :
    (rightCopyFacts I u v).card = (rightCopyElems I u v).card * edgeWeight I u v := by
  have hdisj : (rightCopyElems I u v : Set ℕ).PairwiseDisjoint (fun w ↦ coveringFacts I w v) := by
    intro w₁ hw₁ w₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    have hv1 := (Finset.mem_filter.mp hw₁).2.2.1.1.1
    have hw1F := ((mem_coveringFacts_iff_uses hv1).mp h1).2.1
    rcases (coveringFacts_uses_iff h2 w₁).mp hw1F with rfl | rfl
    · exact hne rfl
    · exact hv1 rfl
  rw [rightCopyFacts, Finset.card_biUnion hdisj]
  have hcard : ∀ w ∈ rightCopyElems I u v, (coveringFacts I w v).card = edgeWeight I u v := by
    intro w hw
    rw [← card_edgeType, (Finset.mem_filter.mp hw).2.2.1.2, edgeWeight_eq_card_edgeType]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

/-- **Left extra facts** of `(u, v)` in `I`: all non-garbage, non-copy left-incident facts
(`minimal.tex:331–340`). -/
@[expose]
def leftExtraFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  leftIncidentFacts I u v \ (leftGarbageFacts I u v ∪ leftCopyFacts I u v)

/-- **Right extra facts** of `(u, v)` in `I`: all non-garbage, non-copy right-incident facts
(`minimal.tex:351–353`). -/
@[expose]
def rightExtraFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  rightIncidentFacts I u v \ (rightGarbageFacts I u v ∪ rightCopyFacts I u v)

/-- All **extra facts** of `(u, v)` in `I` (`minimal.tex:356–358`). -/
@[expose]
def extraFacts (I : DBInstance σ) (u v : ℕ) : DBInstance σ :=
  leftExtraFacts I u v ∪ rightExtraFacts I u v

theorem disjoint_leftExtraFacts_rightExtraFacts (I : DBInstance σ) (u v : ℕ) :
    Disjoint (leftExtraFacts I u v) (rightExtraFacts I u v) := by
  rw [Finset.disjoint_left]
  intro F hL hR
  exact (mem_leftIncidentFacts.mp (Finset.mem_sdiff.mp hL).1).2.2
    (mem_rightIncidentFacts.mp (Finset.mem_sdiff.mp hR).1).2.1

/-- Structural characterization of `leftExtraFacts` matching the bullet list of Definition 4.9
(`minimal.tex:331–340`): a fact `F ∈ I` is a left extra fact of `(u, v)` iff either `F` is a unary
fact on `u`, or `F ∈ coveringFacts I u x` for some `x ∉ {u, v}` with `¬ (edgeType I u x ⊂
edgeType I u v)` such that `FormsTriangle I u v x` or `edgeType I u x ≠ edgeType I u v`. -/
theorem mem_leftExtraFacts_iff {I : DBInstance σ} {u v : ℕ} (huv : u ≠ v) {F : Fact σ} :
    F ∈ leftExtraFacts I u v ↔
      (F ∈ I ∧ F.fst = u ∧ F.snd = u) ∨
      ∃ x, x ≠ u ∧ x ≠ v ∧ F ∈ coveringFacts I u x ∧
        ¬ (edgeType I u x ⊂ edgeType I u v) ∧
        (FormsTriangle I u v x ∨ edgeType I u x ≠ edgeType I u v) := by
  constructor
  · intro hF
    obtain ⟨hLI, hnotGC⟩ := Finset.mem_sdiff.mp hF
    obtain ⟨hFI, hFu, hFnv⟩ := mem_leftIncidentFacts.mp hLI
    by_cases hun : F.fst = u ∧ F.snd = u
    · exact Or.inl ⟨hFI, hun⟩
    · let x := if F.fst = u then F.snd else F.fst
      have hxu : x ≠ u := by
        dsimp [x]
        rcases hFu with rfl | rfl
        · simp only [↓reduceIte]; intro hr; exact hun ⟨rfl, hr⟩
        · split_ifs with h <;> [exact absurd ⟨h, rfl⟩ hun; exact fun hr ↦ h hr]
      have hFx : F.Uses x := by
        dsimp [x]; split_ifs with h <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hxv : x ≠ v := fun hr ↦ hFnv (hr ▸ hFx)
      have hcov : F ∈ coveringFacts I u x :=
        (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hFI, hFu, hFx⟩
      have hedge : IsEdge I u x := ⟨hxu.symm, F, hcov⟩
      have hnss : ¬ (edgeType I u x ⊂ edgeType I u v) := fun hss ↦ hnotGC <|
        Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hedge.snd_mem_dom, hedge, hss⟩, hcov⟩
      have htri_or : FormsTriangle I u v x ∨ edgeType I u x ≠ edgeType I u v := by
        by_contra h
        push Not at h
        exact hnotGC <| Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hedge.snd_mem_dom, hxv, ⟨hedge, h.2⟩, h.1⟩, hcov⟩
      exact Or.inr ⟨x, hxu, hxv, hcov, hnss, htri_or⟩
  · rintro (⟨hFI, h1, h2⟩ | ⟨x, hxu, hxv, hcov, hnss, htri_or⟩)
    · refine Finset.mem_sdiff.mpr ⟨mem_leftIncidentFacts.mpr
        ⟨hFI, Or.inl h1.symm, fun hv ↦ by rcases hv with h | h <;> omega⟩, fun hgc ↦ ?_⟩
      rcases Finset.mem_union.mp hgc with hg | hc
      · obtain ⟨t, _, hct⟩ := Finset.mem_biUnion.mp hg
        exact coveringFacts_isBinary hct (h1.trans h2.symm)
      · obtain ⟨t, _, hct⟩ := Finset.mem_biUnion.mp hc
        exact coveringFacts_isBinary hct (h1.trans h2.symm)
    · obtain ⟨hFI, hFu, hFx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hcov
      have hFnv : ¬ F.Uses v := fun hv ↦ by
        rcases (coveringFacts_uses_iff hcov v).mp hv with rfl | rfl
        · exact huv rfl
        · exact hxv rfl
      refine Finset.mem_sdiff.mpr ⟨mem_leftIncidentFacts.mpr ⟨hFI, hFu, hFnv⟩, fun hgc ↦ ?_⟩
      rcases Finset.mem_union.mp hgc with hg | hc
      · obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hg
        have htx : t = x := by
          rcases (coveringFacts_uses_iff hct x).mp hFx with rfl | rfl
          · exact absurd rfl hxu
          · rfl
        subst htx
        exact hnss (Finset.mem_filter.mp ht).2.2
      · obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hc
        have htx : t = x := by
          rcases (coveringFacts_uses_iff hct x).mp hFx with rfl | rfl
          · exact absurd rfl hxu
          · rfl
        subst htx
        obtain ⟨_, _, hcopy, hnt⟩ := Finset.mem_filter.mp ht
        rcases htri_or with htr | hne
        · exact hnt htr
        · exact hne hcopy.2

theorem mem_rightExtraFacts_iff {I : DBInstance σ} {u v : ℕ} (huv : u ≠ v) {F : Fact σ} :
    F ∈ rightExtraFacts I u v ↔
      (F ∈ I ∧ F.fst = v ∧ F.snd = v) ∨
      ∃ w, w ≠ v ∧ w ≠ u ∧ F ∈ coveringFacts I w v ∧
        ¬ (edgeType I w v ⊂ edgeType I u v) ∧
        (FormsTriangle I u v w ∨ edgeType I w v ≠ edgeType I u v) := by
  constructor
  · intro hF
    obtain ⟨hRI, hnotGC⟩ := Finset.mem_sdiff.mp hF
    obtain ⟨hFI, hFv, hFnu⟩ := mem_rightIncidentFacts.mp hRI
    by_cases hun : F.fst = v ∧ F.snd = v
    · exact Or.inl ⟨hFI, hun⟩
    · let w := if F.fst = v then F.snd else F.fst
      have hwv : w ≠ v := by
        dsimp [w]
        rcases hFv with rfl | rfl
        · simp only [↓reduceIte]; intro hr; exact hun ⟨rfl, hr⟩
        · split_ifs with h <;> [exact absurd ⟨h, rfl⟩ hun; exact fun hr ↦ h hr]
      have hFw : F.Uses w := by
        dsimp [w]; split_ifs with h <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hwu : w ≠ u := fun hr ↦ hFnu (hr ▸ hFw)
      have hcov : F ∈ coveringFacts I w v :=
        (mem_coveringFacts_iff_uses hwv).mpr ⟨hFI, hFw, hFv⟩
      have hedge : IsEdge I w v := ⟨hwv, F, hcov⟩
      have hnss : ¬ (edgeType I w v ⊂ edgeType I u v) := fun hss ↦ hnotGC <|
        Finset.mem_union_left _ <| Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨hedge.fst_mem_dom, hedge, hss⟩, hcov⟩
      have htri_or : FormsTriangle I u v w ∨ edgeType I w v ≠ edgeType I u v := by
        by_contra h
        push Not at h
        exact hnotGC <| Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨hedge.fst_mem_dom, hwu, ⟨hedge, h.2⟩, h.1⟩, hcov⟩
      exact Or.inr ⟨w, hwv, hwu, hcov, hnss, htri_or⟩
  · rintro (⟨hFI, h1, h2⟩ | ⟨w, hwv, hwu, hcov, hnss, htri_or⟩)
    · refine Finset.mem_sdiff.mpr ⟨mem_rightIncidentFacts.mpr
        ⟨hFI, Or.inl h1.symm, fun hu ↦ by rcases hu with h | h <;> omega⟩, fun hgc ↦ ?_⟩
      rcases Finset.mem_union.mp hgc with hg | hc
      · obtain ⟨t, _, hct⟩ := Finset.mem_biUnion.mp hg
        exact coveringFacts_isBinary hct (h1.trans h2.symm)
      · obtain ⟨t, _, hct⟩ := Finset.mem_biUnion.mp hc
        exact coveringFacts_isBinary hct (h1.trans h2.symm)
    · obtain ⟨hFI, hFw, hFv⟩ := (mem_coveringFacts_iff_uses hwv).mp hcov
      have hFnu : ¬ F.Uses u := fun hu ↦ by
        rcases (coveringFacts_uses_iff hcov u).mp hu with rfl | rfl
        · exact hwu rfl
        · exact huv rfl
      refine Finset.mem_sdiff.mpr ⟨mem_rightIncidentFacts.mpr ⟨hFI, hFv, hFnu⟩, fun hgc ↦ ?_⟩
      rcases Finset.mem_union.mp hgc with hg | hc
      · obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hg
        have htw : t = w := by
          rcases (coveringFacts_uses_iff hct w).mp hFw with rfl | rfl
          · rfl
          · exact absurd rfl hwv
        subst htw
        exact hnss (Finset.mem_filter.mp ht).2.2
      · obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hc
        have htw : t = w := by
          rcases (coveringFacts_uses_iff hct w).mp hFw with rfl | rfl
          · rfl
          · exact absurd rfl hwv
        subst htw
        obtain ⟨_, _, hcopy, hnt⟩ := Finset.mem_filter.mp ht
        rcases htri_or with htr | hne
        · exact hnt htr
        · exact hne hcopy.2

/-- Key monotonicity lemma: if `J ⊆ I` preserves `edgeType` on `(u, v)`, then every left (resp.
right) extra fact of `(u, v)` in `J` is also a left (resp. right) extra fact of `(u, v)` in `I`
(`minimal.tex:606–627`). -/
theorem extraFacts_mono_of_edgeType_eq {J I : DBInstance σ} {u v : ℕ} (huv : u ≠ v)
    (hJI : J ⊆ I) (htype : edgeType J u v = edgeType I u v) :
    leftExtraFacts J u v ⊆ leftExtraFacts I u v ∧
    rightExtraFacts J u v ⊆ rightExtraFacts I u v := by
  constructor
  · intro F hF
    rw [mem_leftExtraFacts_iff huv] at hF ⊢
    rcases hF with ⟨hFJ, h1, h2⟩ | ⟨x, hxu, hxv, hcov, hnss, htri | hne⟩
    · exact Or.inl ⟨hJI hFJ, h1, h2⟩
    · have hcovI : F ∈ coveringFacts I u x := by
        obtain ⟨hFJ, hFu, hFx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hcov
        exact (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hJI hFJ, hFu, hFx⟩
      refine Or.inr ⟨x, hxu, hxv, hcovI, fun hss ↦ hnss ?_,
        Or.inl ⟨htri.1.mono hJI, htri.2.mono hJI⟩⟩
      exact lt_of_le_of_lt (edgeType_mono hJI u x) (htype.symm ▸ hss)
    · have hcovI : F ∈ coveringFacts I u x := by
        obtain ⟨hFJ, hFu, hFx⟩ := (mem_coveringFacts_iff_uses hxu.symm).mp hcov
        exact (mem_coveringFacts_iff_uses hxu.symm).mpr ⟨hJI hFJ, hFu, hFx⟩
      have hnsub : ¬ (edgeType J u x ⊆ edgeType I u v) := fun hsub ↦
        hnss (Finset.ssubset_iff_subset_ne.mpr ⟨htype ▸ hsub, hne⟩)
      refine Or.inr ⟨x, hxu, hxv, hcovI,
        fun hss ↦ hnsub ((edgeType_mono hJI u x).trans hss.subset),
        Or.inr fun heq ↦ hnsub (heq ▸ edgeType_mono hJI u x)⟩
  · intro F hF
    rw [mem_rightExtraFacts_iff huv] at hF ⊢
    rcases hF with ⟨hFJ, h1, h2⟩ | ⟨w, hwv, hwu, hcov, hnss, htri | hne⟩
    · exact Or.inl ⟨hJI hFJ, h1, h2⟩
    · have hcovI : F ∈ coveringFacts I w v := by
        obtain ⟨hFJ, hFw, hFv⟩ := (mem_coveringFacts_iff_uses hwv).mp hcov
        exact (mem_coveringFacts_iff_uses hwv).mpr ⟨hJI hFJ, hFw, hFv⟩
      refine Or.inr ⟨w, hwv, hwu, hcovI, fun hss ↦ hnss ?_,
        Or.inl ⟨htri.1.mono hJI, htri.2.mono hJI⟩⟩
      exact lt_of_le_of_lt (edgeType_mono hJI w v) (htype.symm ▸ hss)
    · have hcovI : F ∈ coveringFacts I w v := by
        obtain ⟨hFJ, hFw, hFv⟩ := (mem_coveringFacts_iff_uses hwv).mp hcov
        exact (mem_coveringFacts_iff_uses hwv).mpr ⟨hJI hFJ, hFw, hFv⟩
      have hnsub : ¬ (edgeType J w v ⊆ edgeType I u v) := fun hsub ↦
        hnss (Finset.ssubset_iff_subset_ne.mpr ⟨htype ▸ hsub, hne⟩)
      refine Or.inr ⟨w, hwv, hwu, hcovI,
        fun hss ↦ hnsub ((edgeType_mono hJI w v).trans hss.subset),
        Or.inr fun heq ↦ hnsub (heq ▸ edgeType_mono hJI w v)⟩

/-- The **extra weight** of `(u, v)` in `I`: number of extra facts of `(u, v)` in `I`
(`minimal.tex:439–443`). -/
@[expose]
def extraWeight (I : DBInstance σ) (u v : ℕ) : ℕ :=
  (extraFacts I u v).card

/-- **Definition 4.11** (`minimal.tex:439–443`): the **critical extra weight** `Ξ` of `Q` is the
minimum extra weight across all models `I` of `Q` and tight edges of weight `Q.criticalWeight`. -/
noncomputable def Query.criticalExtraWeight (Q : Query σ) : ℕ := by
  classical
  exact if h : ∃ ξ, ∃ I u v,
      Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧ extraWeight I u v = ξ then
    Nat.find h
  else 0

theorem Query.exists_tightEdge_criticalExtraWeight {Q : Query σ} (h : Q.HasTightEdge) :
    ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧
      extraWeight I u v = Q.criticalExtraWeight := by
  classical
  obtain ⟨I, u, v, ht, hw⟩ := Q.exists_tightEdge_criticalWeight h
  have hex : ∃ ξ, ∃ I u v,
      Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧ extraWeight I u v = ξ :=
    ⟨extraWeight I u v, I, u, v, ht, hw, rfl⟩
  simpa only [Query.criticalExtraWeight, hex, ↓reduceDIte] using Nat.find_spec hex

theorem Query.criticalExtraWeight_le {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (ht : Q.IsTightEdge I u v) (hw : edgeWeight I u v = Q.criticalWeight) :
    Q.criticalExtraWeight ≤ extraWeight I u v := by
  classical
  have hex : ∃ ξ, ∃ I u v,
      Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧ extraWeight I u v = ξ :=
    ⟨extraWeight I u v, I, u, v, ht, hw, rfl⟩
  simp only [Query.criticalExtraWeight, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨I, u, v, ht, hw, rfl⟩

/-- **Claim 4.13** (`\label{clm:dissocextra}`, `minimal.tex:459–464`): a non-leaf edge of weight
`Θ` and extra weight `< Ξ` can be dissociated in any model of `Q` without violating `Q`. -/
theorem Query.dissoc_of_extraWeight_lt {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (hQI : Q I) (hnl : IsNonLeafEdge I u v) (hw : edgeWeight I u v = Q.criticalWeight)
    (hlt : extraWeight I u v < Q.criticalExtraWeight) :
    Q (dissoc I u v) := by
  by_contra hnot
  exact (not_le_of_gt hlt) (Q.criticalExtraWeight_le ⟨hnl, hQI, hnot⟩ hw)

theorem Query.extDissoc_of_extraWeight_lt {Q : Query σ} (hQ : Q.IsHomClosed)
    {I : DBInstance σ} {u v : ℕ} (hQI : Q I) (hw : edgeWeight I u v = Q.criticalWeight)
    (hlt : extraWeight I u v < Q.criticalExtraWeight) :
    Q (extDissoc I u v) := by
  by_cases hnl : IsNonLeafEdge I u v
  · rw [extDissoc_eq_dissoc hnl]
    exact Q.dissoc_of_extraWeight_lt hQI hnl hw hlt
  · exact (extDissoc_iff_of_not_isNonLeafEdge hQ hnl).mpr hQI

/-! ### Examples 4.5 and 4.12 (`minimal.tex:73–84, 445–451`) -/

/-- **Examples 4.5 & 4.12 (part 1)** (`minimal.tex:73–84, 446–447`): the conjunctive query
`Q' : R(x), S(x, y), S'(x, y), T(y)` (for pairwise distinct `R, S, S', T ∈ σ`) has critical weight
`Θ = 2` and critical extra weight `Ξ = 2`, witnessed by `I' = {R(0,0), S(0,1), S'(0,1), T(1,1)}`. -/
theorem example_4_5_and_4_12_cq1 {R S S' T : σ}
    (hRS : R ≠ S) (hRS' : R ≠ S') (hRT : R ≠ T) (hSS' : S ≠ S') (hST : S ≠ T) (hS'T : S' ≠ T) :
    let I' : DBInstance σ := {⟨R, 0, 0⟩, ⟨S, 0, 1⟩, ⟨S', 0, 1⟩, ⟨T, 1, 1⟩}
    let Q' : Query σ := fun I ↦ HasHom I' I
    Q'.IsTightEdge I' 0 1 ∧ Q'.criticalWeight = 2 ∧ Q'.criticalExtraWeight = 2 := by
  intro I' Q'
  have hcov01 : coveringFacts I' 0 1 = {⟨S, 0, 1⟩, ⟨S', 0, 1⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, Nat.zero_ne_one, not_false_eq_true, true_and, I',
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp
  have hw01 : edgeWeight I' 0 1 = 2 := by
    rw [edgeWeight, hcov01, Finset.card_pair (by simp [hSS'])]
  have hnl : IsNonLeafEdge I' 0 1 :=
    ⟨⟨by omega, ⟨S, 0, 1⟩, by simp [hcov01]⟩,
     ⟨⟨R, 0, 0⟩, mem_leftIncidentFacts.mpr
       ⟨by simp [I'], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩,
     ⟨⟨T, 1, 1⟩, mem_rightIncidentFacts.mpr
       ⟨by simp [I'], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩⟩
  have htight : Q'.IsTightEdge I' 0 1 := by
    refine ⟨hnl, HasHom.refl I', ?_⟩
    rintro ⟨h, hh⟩
    have hR := hh (F := ⟨R, 0, 0⟩) (by simp [I'])
    have hS := hh (F := ⟨S, 0, 1⟩) (by simp [I'])
    have hT := hh (F := ⟨T, 1, 1⟩) (by simp [I'])
    set m := freshBase I' + 0 + 1
    have hm : 2 ≤ m := by
      have h1 : 1 ∈ dom I' := fst_mem_dom (F := ⟨T, 1, 1⟩) (by simp [I'])
      have := lt_freshBase_of_mem_dom h1
      dsimp only [m]; omega
    have hh0 : h 0 = 0 := by
      rw [mem_dissoc] at hR
      rcases hR with ⟨hRI, _⟩ | hcp1 | hcp2
      · simp only [I', Finset.mem_insert, Finset.mem_singleton, Fact.map_mk, Fact.mk.injEq] at hRI
        rcases hRI with h1 | h1 | h1 | h1
        · exact h1.2.1
        · exact absurd h1.1 hRS
        · exact absurd h1.1 hRS'
        · exact absurd h1.1 hRT
      · obtain ⟨⟨r, _ | _⟩, _, heq⟩ := mem_instantiateEdgeType.mp hcp1 <;>
          simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.map_mk, Fact.mk.injEq] at heq <;>
          omega
      · obtain ⟨⟨r, _ | _⟩, _, heq⟩ := mem_instantiateEdgeType.mp hcp2 <;>
          simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.map_mk, Fact.mk.injEq] at heq <;>
          omega
    have hh1 : h 1 = 1 := by
      rw [mem_dissoc] at hT
      rcases hT with ⟨hTI, _⟩ | hcp1 | hcp2
      · simp only [I', Finset.mem_insert, Finset.mem_singleton, Fact.map_mk, Fact.mk.injEq] at hTI
        rcases hTI with h1 | h1 | h1 | h1
        · exact absurd h1.1 hRT.symm
        · exact absurd h1.1 hST.symm
        · exact absurd h1.1 hS'T.symm
        · exact h1.2.1
      · obtain ⟨⟨r, _ | _⟩, _, heq⟩ := mem_instantiateEdgeType.mp hcp1 <;>
          simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.map_mk, Fact.mk.injEq] at heq <;>
          omega
      · obtain ⟨⟨r, _ | _⟩, _, heq⟩ := mem_instantiateEdgeType.mp hcp2 <;>
          simp only [mkEdgeFact_true, mkEdgeFact_false, Fact.map_mk, Fact.mk.injEq] at heq <;>
          omega
    rw [Fact.map_mk, hh0, hh1] at hS
    have hedge : IsEdge (dissoc I' 0 1) 0 1 :=
      ⟨by omega, ⟨S, 0, 1⟩, mem_coveringFacts.mpr ⟨by omega, hS, Or.inl ⟨rfl, rfl⟩⟩⟩
    exact not_isEdge_dissoc I' 0 1 hedge
  have hcw : Q'.criticalWeight = 2 := by
    refine le_antisymm (hw01 ▸ Q'.criticalWeight_le htight) ?_
    obtain ⟨I, u, v, ht, hw⟩ := Q'.exists_tightEdge_criticalWeight ⟨I', 0, 1, htight⟩
    rw [← hw]
    by_contra hlt
    have hw1 : edgeWeight I u v = 1 := by have := edgeWeight_pos ht.1.1; omega
    obtain ⟨⟨h, hh⟩, hnd⟩ := ht.2
    refine hnd ?_
    by_cases hpair : (h 0 = u ∧ h 1 = v) ∨ (h 0 = v ∧ h 1 = u)
    · have hS : (⟨S, h 0, h 1⟩ : Fact σ) ∈ coveringFacts I u v := by
        refine mem_coveringFacts.mpr ⟨ht.1.1.1, hh (F := ⟨S, 0, 1⟩) (by simp [I']), ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hS' : (⟨S', h 0, h 1⟩ : Fact σ) ∈ coveringFacts I u v := by
        refine mem_coveringFacts.mpr ⟨ht.1.1.1, hh (F := ⟨S', 0, 1⟩) (by simp [I']), ?_⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hge : 2 ≤ edgeWeight I u v := by
        rw [edgeWeight, ← Finset.card_pair (a := (⟨S, h 0, h 1⟩ : Fact σ))
          (b := ⟨S', h 0, h 1⟩) (by simp [hSS'])]
        exact Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hS
          · rw [Finset.mem_singleton.mp hx']; exact hS'
      omega
    · refine ⟨h, fun F hF ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hh hF, fun hc ↦ ?_⟩))⟩
      simp only [I', Finset.mem_insert, Finset.mem_singleton] at hF
      obtain ⟨_, _, heq⟩ := mem_coveringFacts.mp hc
      rcases hF with rfl | rfl | rfl | rfl
      · exact coveringFacts_isBinary hc rfl
      · exact hpair heq
      · exact hpair heq
      · exact coveringFacts_isBinary hc rfl
  have hextra01 : extraWeight I' 0 1 = 2 := by
    have hL : leftExtraFacts I' 0 1 = {⟨R, 0, 0⟩} := by
      ext F
      simp only [leftExtraFacts, Finset.mem_sdiff, mem_leftIncidentFacts, Fact.uses_iff, I',
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl | rfl, h0, hn1⟩, _⟩ <;> simp_all
      · rintro rfl
        refine ⟨⟨by simp, by simp, by simp⟩, fun hgc ↦ ?_⟩
        rcases Finset.mem_union.mp hgc with hg | hc <;>
          obtain ⟨_, _, hct⟩ := Finset.mem_biUnion.mp (by assumption) <;>
          exact coveringFacts_isBinary hct rfl
    have hR : rightExtraFacts I' 0 1 = {⟨T, 1, 1⟩} := by
      ext F
      simp only [rightExtraFacts, Finset.mem_sdiff, mem_rightIncidentFacts, Fact.uses_iff, I',
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl | rfl, h1, hn0⟩, _⟩ <;> simp_all
      · rintro rfl
        refine ⟨⟨by simp, by simp, by simp⟩, fun hgc ↦ ?_⟩
        rcases Finset.mem_union.mp hgc with hg | hc <;>
          obtain ⟨_, _, hct⟩ := Finset.mem_biUnion.mp (by assumption) <;>
          exact coveringFacts_isBinary hct rfl
    have hun : ({⟨R, 0, 0⟩} ∪ {⟨T, 1, 1⟩} : DBInstance σ) = {⟨R, 0, 0⟩, ⟨T, 1, 1⟩} := by
      ext F; simp
    rw [extraWeight, extraFacts, hL, hR, hun, Finset.card_pair (by simp [hRT])]
  have hcew : Q'.criticalExtraWeight = 2 := by
    refine le_antisymm (hextra01 ▸ Q'.criticalExtraWeight_le htight (hw01.trans hcw.symm)) ?_
    obtain ⟨I, u, v, ht, hw, hξ⟩ := Q'.exists_tightEdge_criticalExtraWeight ⟨I', 0, 1, htight⟩
    rw [← hξ]
    obtain ⟨⟨h, hh⟩, hnd⟩ := ht.2
    have hpair : (h 0 = u ∧ h 1 = v) ∨ (h 0 = v ∧ h 1 = u) := by
      by_contra hnp
      refine hnd ⟨h, fun F hF ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hh hF, fun hc ↦ ?_⟩))⟩
      simp only [I', Finset.mem_insert, Finset.mem_singleton] at hF
      obtain ⟨_, _, heq⟩ := mem_coveringFacts.mp hc
      rcases hF with rfl | rfl | rfl | rfl
      · exact coveringFacts_isBinary hc rfl
      · exact hnp heq
      · exact hnp heq
      · exact coveringFacts_isBinary hc rfl
    have hR : (⟨R, h 0, h 0⟩ : Fact σ) ∈ I := hh (F := ⟨R, 0, 0⟩) (by simp [I'])
    have hT : (⟨T, h 1, h 1⟩ : Fact σ) ∈ I := hh (F := ⟨T, 1, 1⟩) (by simp [I'])
    have hsub : ({⟨R, h 0, h 0⟩, ⟨T, h 1, h 1⟩} : DBInstance σ) ⊆ extraFacts I u v := by
      intro F hF
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases Finset.mem_insert.mp hF with rfl | hF'
        · exact Finset.mem_union_left _ ((mem_leftExtraFacts_iff ht.1.1.1).mpr
            (Or.inl ⟨hR, rfl, rfl⟩))
        · rw [Finset.mem_singleton.mp hF']
          exact Finset.mem_union_right _ ((mem_rightExtraFacts_iff ht.1.1.1).mpr
            (Or.inl ⟨hT, rfl, rfl⟩))
      · rcases Finset.mem_insert.mp hF with rfl | hF'
        · exact Finset.mem_union_right _ ((mem_rightExtraFacts_iff ht.1.1.1).mpr
            (Or.inl ⟨hR, rfl, rfl⟩))
        · rw [Finset.mem_singleton.mp hF']
          exact Finset.mem_union_left _ ((mem_leftExtraFacts_iff ht.1.1.1).mpr
            (Or.inl ⟨hT, rfl, rfl⟩))
    have := hw
    rw [extraWeight, ← Finset.card_pair (a := (⟨R, h 0, h 0⟩ : Fact σ))
      (b := ⟨T, h 1, h 1⟩) (by simp [hRT])]
    exact Finset.card_le_card hsub
  exact ⟨htight, hcw, hcew⟩

/-- **Example 4.12 (part 2)** (`minimal.tex:447–451`): the conjunctive query
`Q'' : R(x), S(x, y), S(x', y), S(x', y'), T(y')` has critical weight `Θ = 1` and critical extra
weight `Ξ = 0`, witnessed by `I'' = {R(0,0), S(0,1), S(2,1), S(2,3), T(3,3)}` on edge `(2, 1)`. -/
theorem example_4_12_cq2 {R S T : σ} (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T) :
    let I'' : DBInstance σ := {⟨R, 0, 0⟩, ⟨S, 0, 1⟩, ⟨S, 2, 1⟩, ⟨S, 2, 3⟩, ⟨T, 3, 3⟩}
    let Q'' : Query σ := fun I ↦ HasHom I'' I
    Q''.IsTightEdge I'' 2 1 ∧ Q''.criticalWeight = 1 ∧ Q''.criticalExtraWeight = 0 := by
  intro I'' Q''
  have hcov21 : coveringFacts I'' 2 1 = {⟨S, 2, 1⟩} := by
    ext F
    simp only [mem_coveringFacts, ne_eq, show ¬(2 : ℕ) = 1 by omega, not_false_eq_true, true_and,
      I'', Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro rfl; simp
  have hw21 : edgeWeight I'' 2 1 = 1 := by simp [edgeWeight, hcov21]
  have hnl : IsNonLeafEdge I'' 2 1 :=
    ⟨⟨by omega, ⟨S, 2, 1⟩, by simp [hcov21]⟩,
     ⟨⟨S, 2, 3⟩, mem_leftIncidentFacts.mpr
       ⟨by simp [I''], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩,
     ⟨⟨S, 0, 1⟩, mem_rightIncidentFacts.mpr
       ⟨by simp [I''], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩⟩
  have htype21 : edgeType I'' 2 1 = {(S, true)} := by
    simp [edgeType_eq_image_coveringFacts, hcov21]
  have htight : Q''.IsTightEdge I'' 2 1 := by
    refine ⟨hnl, HasHom.refl I'', ?_⟩
    rintro ⟨h, hh⟩
    set m := freshBase I'' + 2 + 1
    have hm : 4 ≤ m := by
      have h3 : 3 ∈ dom I'' := fst_mem_dom (F := ⟨T, 3, 3⟩) (by simp [I''])
      have := lt_freshBase_of_mem_dom h3
      dsimp only [m]; omega
    have hD : dissoc I'' 2 1 ⊆
        {⟨R, 0, 0⟩, ⟨S, 0, 1⟩, ⟨S, 2, 3⟩, ⟨T, 3, 3⟩, ⟨S, 2, m + 1⟩, ⟨S, m, 1⟩} := by
      intro F hF
      simp only [dissoc_eq_dissocWith, dissocWith_eq_union, hcov21,
        copyEdge_eq_instantiateEdgeType, htype21, instantiateEdgeType_singleton, mkEdgeFact_true,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, I'', Finset.mem_insert] at hF ⊢
      rcases hF with (⟨rfl | rfl | rfl | rfl | rfl, hne⟩ | rfl) | rfl <;> simp_all [m, I'']
    have hmem (F : Fact σ) (hF : F ∈ I'') : F.map h ∈
        ({⟨R, 0, 0⟩, ⟨S, 0, 1⟩, ⟨S, 2, 3⟩, ⟨T, 3, 3⟩, ⟨S, 2, m + 1⟩, ⟨S, m, 1⟩} : DBInstance σ) :=
      hD (hh hF)
    have hR := hmem ⟨R, 0, 0⟩ (by simp [I''])
    have hT := hmem ⟨T, 3, 3⟩ (by simp [I''])
    have h01 := hmem ⟨S, 0, 1⟩ (by simp [I''])
    have h21 := hmem ⟨S, 2, 1⟩ (by simp [I''])
    have h23 := hmem ⟨S, 2, 3⟩ (by simp [I''])
    simp only [Fact.map_mk, Finset.mem_insert, Finset.mem_singleton, Fact.mk.injEq, hRS, hRT, hST,
      hRS.symm, hRT.symm, hST.symm, false_and, true_and, false_or, or_false] at hR hT h01 h21 h23
    have hh0 : h 0 = 0 := hR.1
    have hh3 : h 3 = 3 := hT.1
    have hh1 : h 1 = 1 := by rcases h01 with h1 | h1 | h1 | h1 <;> omega
    have hh2 : h 2 = 2 := by rcases h23 with h1 | h1 | h1 | h1 <;> omega
    rcases h21 with h1 | h1 | h1 | h1 <;> omega
  have hcw : Q''.criticalWeight = 1 :=
    le_antisymm (hw21 ▸ Q''.criticalWeight_le htight) (Q''.criticalWeight_pos ⟨I'', 2, 1, htight⟩)
  have hextra : extraWeight I'' 2 1 = 0 := by
    have hcov23 : coveringFacts I'' 2 3 = {⟨S, 2, 3⟩} := by
      ext F
      simp only [mem_coveringFacts, ne_eq, show ¬(2 : ℕ) = 3 by omega, not_false_eq_true, true_and,
        I'', Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
      · rintro rfl; simp
    have hcov01 : coveringFacts I'' 0 1 = {⟨S, 0, 1⟩} := by
      ext F
      simp only [mem_coveringFacts, ne_eq, Nat.zero_ne_one, not_false_eq_true, true_and, I'',
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
      · rintro rfl; simp
    have h3copy : 3 ∈ leftCopyElems I'' 2 1 := by
      refine Finset.mem_filter.mpr ⟨snd_mem_dom (F := ⟨S, 2, 3⟩) (by simp [I'']), by omega,
        ⟨⟨by omega, ⟨S, 2, 3⟩, by simp [hcov23]⟩,
          by rw [htype21]; simp [edgeType_eq_image_coveringFacts, hcov23]⟩, ?_⟩
      rintro ⟨_, _, F, hF⟩
      obtain ⟨_, hFI, ⟨_, _⟩ | ⟨_, _⟩⟩ := mem_coveringFacts.mp hF <;>
        simp only [I'', Finset.mem_insert, Finset.mem_singleton] at hFI <;>
        rcases hFI with rfl | rfl | rfl | rfl | rfl <;> simp_all
    have h0copy : 0 ∈ rightCopyElems I'' 2 1 := by
      refine Finset.mem_filter.mpr ⟨fst_mem_dom (F := ⟨S, 0, 1⟩) (by simp [I'']), by omega,
        ⟨⟨by omega, ⟨S, 0, 1⟩, by simp [hcov01]⟩,
          by rw [htype21]; simp [edgeType_eq_image_coveringFacts, hcov01]⟩, ?_⟩
      rintro ⟨⟨_, F, hF⟩, _⟩
      obtain ⟨_, hFI, ⟨_, _⟩ | ⟨_, _⟩⟩ := mem_coveringFacts.mp hF <;>
        simp only [I'', Finset.mem_insert, Finset.mem_singleton] at hFI <;>
        rcases hFI with rfl | rfl | rfl | rfl | rfl <;> simp_all
    have hL : leftExtraFacts I'' 2 1 = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      obtain ⟨hLI, hnc⟩ := Finset.mem_sdiff.mp hF
      obtain ⟨hFI, hF2, hFn1⟩ := mem_leftIncidentFacts.mp hLI
      simp only [I'', Finset.mem_insert, Finset.mem_singleton, Fact.uses_iff] at hFI hF2 hFn1
      have hFeq : F = ⟨S, 2, 3⟩ := by
        rcases hFI with rfl | rfl | rfl | rfl | rfl <;> simp_all
      subst hFeq
      exact hnc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨3, h3copy, by simp [hcov23]⟩))
    have hR : rightExtraFacts I'' 2 1 = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      obtain ⟨hRI, hnc⟩ := Finset.mem_sdiff.mp hF
      obtain ⟨hFI, hF1, hFn2⟩ := mem_rightIncidentFacts.mp hRI
      simp only [I'', Finset.mem_insert, Finset.mem_singleton, Fact.uses_iff] at hFI hF1 hFn2
      have hFeq : F = ⟨S, 0, 1⟩ := by
        rcases hFI with rfl | rfl | rfl | rfl | rfl <;> simp_all
      subst hFeq
      exact hnc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, h0copy, by simp [hcov01]⟩))
    simp [extraWeight, extraFacts, hL, hR]
  have hcew : Q''.criticalExtraWeight = 0 :=
    Nat.eq_zero_of_le_zero (hextra ▸ Q''.criticalExtraWeight_le htight (hw21.trans hcw.symm))
  exact ⟨htight, hcw, hcew⟩

/-! ### Lexicographic weight, critical lexicographic weight `Λ`, and Claim 4.15 -/

/-- **Definition 4.14** (`minimal.tex:477–481`): the **lexicographic weight** `(τ, ω)` of `(u, v)`
in `I`, where `τ = |leftCopyElems I u v|` and `ω = |rightCopyElems I u v|`. -/
@[expose]
def lexWeight (I : DBInstance σ) (u v : ℕ) : ℕ × ℕ :=
  ((leftCopyElems I u v).card, (rightCopyElems I u v).card)

/-- First component `τ` of `lexWeight I u v`. -/
@[simp]
theorem lexWeight_fst (I : DBInstance σ) (u v : ℕ) :
    (lexWeight I u v).1 = (leftCopyElems I u v).card :=
  rfl

/-- Second component `ω` of `lexWeight I u v`. -/
@[simp]
theorem lexWeight_snd (I : DBInstance σ) (u v : ℕ) :
    (lexWeight I u v).2 = (rightCopyElems I u v).card :=
  rfl

/-- Congruence of `lexWeight` when left and right copy element sets coincide. -/
theorem lexWeight_congr {I J : DBInstance σ} {u v a b : ℕ}
    (hL : leftCopyElems I u v = leftCopyElems J a b)
    (hR : rightCopyElems I u v = rightCopyElems J a b) :
    lexWeight I u v = lexWeight J a b := by
  simp only [lexWeight, hL, hR]

/-- Strict lexicographic ordering on `ℕ × ℕ` (`minimal.tex:481–483`). -/
@[expose]
def LexLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem LexLt.irrefl (p : ℕ × ℕ) : ¬ LexLt p p := by
  unfold LexLt; omega

theorem LexLt.of_le_le_ne {p q : ℕ × ℕ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) (hne : p ≠ q) :
    LexLt p q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  unfold LexLt; dsimp only at *
  by_cases hac : a = c
  · subst hac; exact Or.inr ⟨rfl, lt_of_le_of_ne h2 fun hbd ↦ hne (by rw [hbd])⟩
  · exact Or.inl (lt_of_le_of_ne h1 hac)

/-- **Critical lexicographic weight** `Λ = (τ, ω)` of `Q` (`minimal.tex:485–488`): lexicographic
minimum of `lexWeight I u v` over all models `I` and tight edges `(u, v)` of weight `Θ` and extra
weight `Ξ`. -/
noncomputable def Query.criticalLexWeight (Q : Query σ) : ℕ × ℕ := by
  classical
  let P (τ : ℕ) : Prop := ∃ ω I u v,
    Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧
    extraWeight I u v = Q.criticalExtraWeight ∧ lexWeight I u v = (τ, ω)
  exact if hτ : ∃ τ, P τ then
    let τ₀ := Nat.find hτ
    (τ₀, Nat.find (Nat.find_spec hτ))
  else (0, 0)

theorem Query.exists_tightEdge_criticalLexWeight {Q : Query σ} (h : Q.HasTightEdge) :
    ∃ I u v, Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧
      extraWeight I u v = Q.criticalExtraWeight ∧ lexWeight I u v = Q.criticalLexWeight := by
  classical
  obtain ⟨I, u, v, ht, hw, hξ⟩ := Q.exists_tightEdge_criticalExtraWeight h
  let P (τ : ℕ) : Prop := ∃ ω I u v,
    Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧
    extraWeight I u v = Q.criticalExtraWeight ∧ lexWeight I u v = (τ, ω)
  have hτ : ∃ τ, P τ :=
    ⟨(lexWeight I u v).1, (lexWeight I u v).2, I, u, v, ht, hw, hξ, (Prod.eta _).symm⟩
  rw [Query.criticalLexWeight, dite_eq_left hτ]
  exact Nat.find_spec (Nat.find_spec hτ)

theorem Query.not_lexLt_criticalLexWeight {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (ht : Q.IsTightEdge I u v) (hw : edgeWeight I u v = Q.criticalWeight)
    (hξ : extraWeight I u v = Q.criticalExtraWeight) :
    ¬ LexLt (lexWeight I u v) Q.criticalLexWeight := by
  classical
  let P (τ : ℕ) : Prop := ∃ ω I u v,
    Q.IsTightEdge I u v ∧ edgeWeight I u v = Q.criticalWeight ∧
    extraWeight I u v = Q.criticalExtraWeight ∧ lexWeight I u v = (τ, ω)
  have hτ : ∃ τ, P τ :=
    ⟨(lexWeight I u v).1, (lexWeight I u v).2, I, u, v, ht, hw, hξ, (Prod.eta _).symm⟩
  rw [Query.criticalLexWeight, dite_eq_left hτ, LexLt]
  dsimp only
  have h1 : Nat.find hτ ≤ (lexWeight I u v).1 :=
    Nat.find_min' hτ ⟨(lexWeight I u v).2, I, u, v, ht, hw, hξ, (Prod.eta _).symm⟩
  rintro (hlt1 | ⟨heq1, hlt2⟩)
  · omega
  · have h2 : Nat.find (Nat.find_spec hτ) ≤ (lexWeight I u v).2 :=
      Nat.find_min' (Nat.find_spec hτ) ⟨I, u, v, ht, hw, hξ, Prod.ext heq1 rfl⟩
    omega

/-- **Claim 4.15** (`\label{clm:dissoclex}`, `minimal.tex:502–507`): a non-leaf edge of weight `Θ`,
extra weight `Ξ`, and lexicographic weight `< Λ` can be dissociated in any model of `Q` without
violating `Q`. -/
theorem Query.dissoc_of_lexWeight_lt {Q : Query σ} {I : DBInstance σ} {u v : ℕ}
    (hQI : Q I) (hnl : IsNonLeafEdge I u v) (hw : edgeWeight I u v = Q.criticalWeight)
    (hξ : extraWeight I u v = Q.criticalExtraWeight)
    (hlt : LexLt (lexWeight I u v) Q.criticalLexWeight) :
    Q (dissoc I u v) := by
  by_contra hnot
  exact Q.not_lexLt_criticalLexWeight ⟨hnl, hQI, hnot⟩ hw hξ hlt

/-- Combined dissociation criterion combining Claims 4.4, 4.13, and 4.15 with extended dissociation
on leaf edges and non-edges. -/
theorem Query.extDissoc_of_subcritical {Q : Query σ} (hQ : Q.IsHomClosed)
    {I : DBInstance σ} {u v : ℕ} (hQI : Q I)
    (hsub : edgeWeight I u v < Q.criticalWeight ∨
      (edgeWeight I u v = Q.criticalWeight ∧ extraWeight I u v < Q.criticalExtraWeight) ∨
      (edgeWeight I u v = Q.criticalWeight ∧ extraWeight I u v = Q.criticalExtraWeight ∧
        LexLt (lexWeight I u v) Q.criticalLexWeight)) :
    Q (extDissoc I u v) := by
  by_cases hnl : IsNonLeafEdge I u v
  · rw [extDissoc_eq_dissoc hnl]
    rcases hsub with h1 | ⟨hw, h2⟩ | ⟨hw, hξ, h3⟩
    · exact Q.dissoc_of_edgeWeight_lt hQI hnl h1
    · exact Q.dissoc_of_extraWeight_lt hQI hnl hw h2
    · exact Q.dissoc_of_lexWeight_lt hQI hnl hw hξ h3
  · exact (extDissoc_iff_of_not_isNonLeafEdge hQ hnl).mpr hQI

/-! ### Reusable sequential extended-dissociation record (`DanglingExt`) -/

/-- Core subinstance obtained from `J₀` by deleting `coveringFacts J₀ p.1 p.2` for all `p ∈ rem`. -/
@[expose]
def removedCore (J₀ : DBInstance σ) (rem : Finset (ℕ × ℕ)) : DBInstance σ :=
  J₀ \ rem.biUnion fun p ↦ coveringFacts J₀ p.1 p.2

/-- Inserting `p` into `rem` removes `coveringFacts J₀ p.1 p.2` from `removedCore J₀ rem`. -/
theorem removedCore_insert (J₀ : DBInstance σ) (p : ℕ × ℕ) (rem : Finset (ℕ × ℕ)) :
    removedCore J₀ (insert p rem) = removedCore J₀ rem \ coveringFacts J₀ p.1 p.2 := by
  ext F
  simp only [removedCore, Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union]
  tauto

/-- Bookkeeping certificate for the result `inst` of performing sequential `extDissoc` steps on a
set `rem` of distinct, un-reversed ordered pairs in a base instance `J₀`.
Each removed edge `p = (a, b) ∈ rem` deletes `coveringFacts J₀ a b` from the core and contributes
at most:
* a left-anchored leaf edge `copyEdge J₀ a b a (vLeaf p)` (for `p ∈ L`),
* a right-anchored leaf edge `copyEdge J₀ a b (uLeaf p) b` (for `p ∈ R`), or
* a detached edge `copyEdge J₀ a b (dFst p) (dSnd p)` (for `p ∈ D`),
where all fresh leaf constants live outside `dom J₀` and are pairwise distinct. -/
structure DanglingExt (J₀ : DBInstance σ) (rem : Finset (ℕ × ℕ)) (inst : DBInstance σ) where
  /-- Removed pairs retaining a left-anchored leaf edge `(p.1, vLeaf p)`. -/
  L : Finset (ℕ × ℕ)
  /-- Removed pairs retaining a right-anchored leaf edge `(uLeaf p, p.2)`. -/
  R : Finset (ℕ × ℕ)
  /-- Removed pairs retaining a detached leaf edge `(dFst p, dSnd p)`. -/
  D : Finset (ℕ × ℕ)
  /-- Fresh leaf constant on `(p.1, vLeaf p)` for `p ∈ L`. -/
  vLeaf : ℕ × ℕ → ℕ
  /-- Fresh leaf constant on `(uLeaf p, p.2)` for `p ∈ R`. -/
  uLeaf : ℕ × ℕ → ℕ
  /-- First fresh constant on `(dFst p, dSnd p)` for `p ∈ D`. -/
  dFst : ℕ × ℕ → ℕ
  /-- Second fresh constant on `(dFst p, dSnd p)` for `p ∈ D`. -/
  dSnd : ℕ × ℕ → ℕ
  /-- Base threshold strictly above every element of `dom J₀`. -/
  base : ℕ
  /-- Every element of `dom J₀` is `< base`. -/
  dom_lt_base : ∀ ⦃x⦄, x ∈ dom J₀ → x < base
  /-- Every pair in `rem` consists of distinct elements `< base` without reversed duplicates. -/
  rem_wf : ∀ ⦃p⦄, p ∈ rem → p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem
  /-- `L ⊆ rem`, and every `p ∈ L` was an actual edge of `J₀`. -/
  L_sub : ∀ ⦃p⦄, p ∈ L → p ∈ rem ∧ IsEdge J₀ p.1 p.2
  /-- `R ⊆ rem`, and every `p ∈ R` was an actual edge of `J₀`. -/
  R_sub : ∀ ⦃p⦄, p ∈ R → p ∈ rem ∧ IsEdge J₀ p.1 p.2
  /-- `D ⊆ rem`, and every `p ∈ D` was an actual edge of `J₀`. -/
  D_sub : ∀ ⦃p⦄, p ∈ D → p ∈ rem ∧ IsEdge J₀ p.1 p.2
  /-- All fresh constants are `≥ base`. -/
  leaves_ge : (∀ ⦃p⦄, p ∈ L → base ≤ vLeaf p) ∧ (∀ ⦃p⦄, p ∈ R → base ≤ uLeaf p) ∧
    (∀ ⦃p⦄, p ∈ D → base ≤ dFst p ∧ base ≤ dSnd p ∧ dFst p ≠ dSnd p)
  /-- Injective freshness across `L`, `R`, and `D`. -/
  vLeaf_inj : Set.InjOn vLeaf L
  uLeaf_inj : Set.InjOn uLeaf R
  dFst_inj : Set.InjOn dFst D
  dSnd_inj : Set.InjOn dSnd D
  disj_LR : ∀ ⦃p⦄, p ∈ L → ∀ ⦃q⦄, q ∈ R → vLeaf p ≠ uLeaf q
  disj_LD : ∀ ⦃p⦄, p ∈ L → ∀ ⦃q⦄, q ∈ D → vLeaf p ≠ dFst q ∧ vLeaf p ≠ dSnd q
  disj_RD : ∀ ⦃p⦄, p ∈ R → ∀ ⦃q⦄, q ∈ D → uLeaf p ≠ dFst q ∧ uLeaf p ≠ dSnd q
  disj_DD : ∀ ⦃p⦄, p ∈ D → ∀ ⦃q⦄, q ∈ D → dFst p ≠ dSnd q
  /-- Exact fact decomposition of `inst`. -/
  inst_eq : inst = removedCore J₀ rem ∪
    L.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 p.1 (vLeaf p)) ∪
    R.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (uLeaf p) p.2) ∪
    D.biUnion (fun p ↦ copyEdge J₀ p.1 p.2 (dFst p) (dSnd p))

/-- Empty `DanglingExt` certificate for `J₀` with custom threshold `base ≥ freshBase J₀`. -/
@[expose]
def DanglingExt.empty (J₀ : DBInstance σ) (base : ℕ) (hbase : freshBase J₀ ≤ base) :
    DanglingExt J₀ ∅ J₀ where
  L := ∅
  R := ∅
  D := ∅
  vLeaf _ := 0
  uLeaf _ := 0
  dFst _ := 0
  dSnd _ := 0
  base := base
  dom_lt_base _ hx := (lt_freshBase_of_mem_dom hx).trans_le hbase
  rem_wf _ hp := by simp at hp
  L_sub _ hp := by simp at hp
  R_sub _ hp := by simp at hp
  D_sub _ hp := by simp at hp
  leaves_ge := ⟨by simp, by simp, by simp⟩
  vLeaf_inj := by simp
  uLeaf_inj := by simp
  dFst_inj := by simp
  dSnd_inj := by simp
  disj_LR := by simp
  disj_LD := by simp
  disj_RD := by simp
  disj_DD := by simp
  inst_eq := by simp [removedCore]

/-- For core vertices `a, b < d.base` with `a ≠ b`, `coveringFacts inst a b` equals `∅` if
`(a, b) ∈ rem ∨ (b, a) ∈ rem` and `coveringFacts J₀ a b` otherwise. -/
theorem DanglingExt.coveringFacts_core {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {a b : ℕ} (ha : a < d.base) (hb : b < d.base) (hab : a ≠ b) :
    coveringFacts inst a b =
      if (a, b) ∈ rem ∨ (b, a) ∈ rem then ∅ else coveringFacts J₀ a b := by
  ext F
  simp only [mem_coveringFacts_iff_uses hab]
  have hno_ab : F.Uses a → F.Uses b →
      (F ∈ inst ↔ F ∈ removedCore J₀ rem) := by
    intro hFa hFb
    rw [d.inst_eq]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Or.inl (Or.inl h))⟩
    rcases h with ((hc | ⟨p, hp, hF⟩) | ⟨p, hp, hF⟩) | ⟨p, hp, hF⟩
    · exact hc
    · have := d.leaves_ge.1 hp
      have := (mem_instantiateEdgeType_uses hF a).mp hFa
      have := (mem_instantiateEdgeType_uses hF b).mp hFb
      omega
    · have := d.leaves_ge.2.1 hp
      have := (mem_instantiateEdgeType_uses hF a).mp hFa
      have := (mem_instantiateEdgeType_uses hF b).mp hFb
      omega
    · have := d.leaves_ge.2.2 hp
      have := (mem_instantiateEdgeType_uses hF a).mp hFa
      have := (mem_instantiateEdgeType_uses hF b).mp hFb
      omega
  split_ifs with hrem
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hFi hFa hFb
    obtain ⟨hFJ, hnb⟩ := Finset.mem_sdiff.mp ((hno_ab hFa hFb).mp hFi)
    refine hnb (Finset.mem_biUnion.mpr ?_)
    rcases hrem with h1 | h2
    · exact ⟨(a, b), h1, (mem_coveringFacts_iff_uses hab).mpr ⟨hFJ, hFa, hFb⟩⟩
    · exact ⟨(b, a), h2, (mem_coveringFacts_iff_uses hab.symm).mpr ⟨hFJ, hFb, hFa⟩⟩
  · push Not at hrem
    rw [mem_coveringFacts_iff_uses hab]
    constructor
    · rintro ⟨hFi, hFa, hFb⟩
      exact ⟨(Finset.mem_sdiff.mp ((hno_ab hFa hFb).mp hFi)).1, hFa, hFb⟩
    · rintro ⟨hFJ, hFa, hFb⟩
      refine ⟨(hno_ab hFa hFb).mpr (Finset.mem_sdiff.mpr ⟨hFJ, fun hb' ↦ ?_⟩), hFa, hFb⟩
      obtain ⟨p, hp, hcp⟩ := Finset.mem_biUnion.mp hb'
      have ha' := (coveringFacts_uses_iff hcp a).mp hFa
      have hb'' := (coveringFacts_uses_iff hcp b).mp hFb
      rcases p with ⟨x, y⟩
      dsimp at ha' hb''
      rcases ha' with rfl | rfl <;> rcases hb'' with rfl | rfl
      · exact hab rfl
      · exact hrem.1 hp
      · exact hrem.2 hp
      · exact hab rfl

theorem DanglingExt.edgeType_core {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {a b : ℕ} (ha : a < d.base) (hb : b < d.base) (hab : a ≠ b) :
    edgeType inst a b =
      if (a, b) ∈ rem ∨ (b, a) ∈ rem then ∅ else edgeType J₀ a b := by
  have hcov := d.coveringFacts_core ha hb hab
  split_ifs at hcov ⊢ with h
  · simp [edgeType_eq_image_coveringFacts, hcov]
  · exact edgeType_congr_coveringFacts hcov

/-- Exact characterization of all edges incident to a core vertex `x < d.base` in `d.inst`. -/
theorem DanglingExt.coveringFacts_leaf_left {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {p : ℕ × ℕ} (hp : p ∈ d.L) :
    coveringFacts inst p.1 (d.vLeaf p) = copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p) ∧
    edgeType inst p.1 (d.vLeaf p) = edgeType J₀ p.1 p.2 := by
  have hwf := d.rem_wf (d.L_sub hp).1
  have hge := d.leaves_ge.1 hp
  have hne : p.1 ≠ d.vLeaf p := by omega
  have hcov : coveringFacts inst p.1 (d.vLeaf p) = copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p) := by
    ext F
    rw [mem_coveringFacts_iff_uses hne]
    constructor
    · rintro ⟨hFi, hF1, hFv⟩
      rw [d.inst_eq] at hFi
      simp only [Finset.mem_union, Finset.mem_biUnion] at hFi
      rcases hFi with ((hc | ⟨q, hq, hF⟩) | ⟨q, hq, hF⟩) | ⟨q, hq, hF⟩
      · have hmem : d.vLeaf p ∈ dom J₀ :=
          mem_dom.mpr ⟨F, (Finset.mem_sdiff.mp hc).1, hFv⟩
        exact absurd (d.dom_lt_base hmem) (by omega)
      · rcases (mem_instantiateEdgeType_uses hF (d.vLeaf p)).mp hFv with heq | heq
        · have := (d.rem_wf (d.L_sub hq).1).2.1; omega
        · have hpq : p = q := d.vLeaf_inj hp hq heq
          rwa [hpq]
      · rcases (mem_instantiateEdgeType_uses hF (d.vLeaf p)).mp hFv with heq | heq
        · exact absurd heq (d.disj_LR hp hq)
        · have := (d.rem_wf (d.R_sub hq).1).2.2.1; omega
      · rcases (mem_instantiateEdgeType_uses hF (d.vLeaf p)).mp hFv with heq | heq
        · exact absurd heq (d.disj_LD hp hq).1
        · exact absurd heq (d.disj_LD hp hq).2
    · intro hF
      refine ⟨?_,
        (mem_instantiateEdgeType_uses hF p.1).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hF (d.vLeaf p)).mpr (Or.inr rfl)⟩
      rw [d.inst_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, hF⟩)))
  refine ⟨hcov, ?_⟩
  have hcov_self : coveringFacts (copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) p.1 (d.vLeaf p) =
      copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p) := by
    ext F; rw [mem_coveringFacts_iff_uses hne]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
      (mem_instantiateEdgeType_uses h p.1).mpr (Or.inl rfl),
      (mem_instantiateEdgeType_uses h (d.vLeaf p)).mpr (Or.inr rfl)⟩⟩
  calc edgeType inst p.1 (d.vLeaf p)
      = edgeType (copyEdge J₀ p.1 p.2 p.1 (d.vLeaf p)) p.1 (d.vLeaf p) :=
        edgeType_congr_coveringFacts (hcov.trans hcov_self.symm)
    _ = edgeType J₀ p.1 p.2 := edgeType_instantiateEdgeType hne

theorem DanglingExt.coveringFacts_leaf_right {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {p : ℕ × ℕ} (hp : p ∈ d.R) :
    coveringFacts inst (d.uLeaf p) p.2 = copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2 ∧
    edgeType inst (d.uLeaf p) p.2 = edgeType J₀ p.1 p.2 := by
  have hwf := d.rem_wf (d.R_sub hp).1
  have hge := d.leaves_ge.2.1 hp
  have hne : d.uLeaf p ≠ p.2 := by omega
  have hcov : coveringFacts inst (d.uLeaf p) p.2 = copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2 := by
    ext F
    rw [mem_coveringFacts_iff_uses hne]
    constructor
    · rintro ⟨hFi, hFu, hF2⟩
      rw [d.inst_eq] at hFi
      simp only [Finset.mem_union, Finset.mem_biUnion] at hFi
      rcases hFi with ((hc | ⟨q, hq, hF⟩) | ⟨q, hq, hF⟩) | ⟨q, hq, hF⟩
      · have hmem : d.uLeaf p ∈ dom J₀ :=
          mem_dom.mpr ⟨F, (Finset.mem_sdiff.mp hc).1, hFu⟩
        exact absurd (d.dom_lt_base hmem) (by omega)
      · rcases (mem_instantiateEdgeType_uses hF (d.uLeaf p)).mp hFu with heq | heq
        · have := (d.rem_wf (d.L_sub hq).1).2.1; omega
        · exact absurd heq.symm (d.disj_LR hq hp)
      · rcases (mem_instantiateEdgeType_uses hF (d.uLeaf p)).mp hFu with heq | heq
        · have hpq : p = q := d.uLeaf_inj hp hq heq
          rwa [hpq]
        · have := (d.rem_wf (d.R_sub hq).1).2.2.1; omega
      · rcases (mem_instantiateEdgeType_uses hF (d.uLeaf p)).mp hFu with heq | heq
        · exact absurd heq (d.disj_RD hp hq).1
        · exact absurd heq (d.disj_RD hp hq).2
    · intro hF
      refine ⟨?_,
        (mem_instantiateEdgeType_uses hF (d.uLeaf p)).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hF p.2).mpr (Or.inr rfl)⟩
      rw [d.inst_eq]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, hF⟩))
  refine ⟨hcov, ?_⟩
  have hcov_self : coveringFacts (copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) (d.uLeaf p) p.2 =
      copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2 := by
    ext F; rw [mem_coveringFacts_iff_uses hne]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
      (mem_instantiateEdgeType_uses h (d.uLeaf p)).mpr (Or.inl rfl),
      (mem_instantiateEdgeType_uses h p.2).mpr (Or.inr rfl)⟩⟩
  calc edgeType inst (d.uLeaf p) p.2
      = edgeType (copyEdge J₀ p.1 p.2 (d.uLeaf p) p.2) (d.uLeaf p) p.2 :=
        edgeType_congr_coveringFacts (hcov.trans hcov_self.symm)
    _ = edgeType J₀ p.1 p.2 := edgeType_instantiateEdgeType hne

/-- Any edge `(x, z)` in `d.inst` between a core vertex `x < d.base` and a fresh vertex
`z ≥ d.base` must be either `(p.1, d.vLeaf p)` for some `p ∈ d.L` with `p.1 = x` or
`(p.2, d.uLeaf p)` for some `p ∈ d.R` with `p.2 = x`. -/
theorem DanglingExt.edge_core_fresh_iff {J₀ inst : DBInstance σ} {rem : Finset (ℕ × ℕ)}
    (d : DanglingExt J₀ rem inst) {x z : ℕ} (hx : x < d.base) (hz : d.base ≤ z) :
    IsEdge inst x z ↔
      (∃ p ∈ d.L, p.1 = x ∧ d.vLeaf p = z) ∨ (∃ p ∈ d.R, p.2 = x ∧ d.uLeaf p = z) := by
  constructor
  · rintro ⟨hxz, F, hF⟩
    obtain ⟨hFi, hFx, hFz⟩ := (mem_coveringFacts_iff_uses hxz).mp hF
    rw [d.inst_eq] at hFi
    simp only [Finset.mem_union, Finset.mem_biUnion] at hFi
    rcases hFi with ((hc | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩) | ⟨p, hp, hFp⟩
    · exact absurd (d.dom_lt_base (mem_dom.mpr ⟨F, (Finset.mem_sdiff.mp hc).1, hFz⟩)) (by omega)
    · have h1 := (mem_instantiateEdgeType_uses hFp x).mp hFx
      have h2 := (mem_instantiateEdgeType_uses hFp z).mp hFz
      have := (d.rem_wf (d.L_sub hp).1).2.1
      have := d.leaves_ge.1 hp
      exact Or.inl ⟨p, hp, by omega, by omega⟩
    · have h1 := (mem_instantiateEdgeType_uses hFp x).mp hFx
      have h2 := (mem_instantiateEdgeType_uses hFp z).mp hFz
      have := (d.rem_wf (d.R_sub hp).1).2.2.1
      have := d.leaves_ge.2.1 hp
      exact Or.inr ⟨p, hp, by omega, by omega⟩
    · have h1 := (mem_instantiateEdgeType_uses hFp x).mp hFx
      have := d.leaves_ge.2.2 hp
      omega
  · rintro (⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
    · rw [← edgeType_nonempty_iff, (d.coveringFacts_leaf_left hp).2, edgeType_nonempty_iff]
      exact (d.L_sub hp).2
    · rw [isEdge_comm, ← edgeType_nonempty_iff, (d.coveringFacts_leaf_right hp).2,
        edgeType_nonempty_iff]
      exact (d.R_sub hp).2

/-- Extended dissociation using an explicit fresh base `M ≥ freshBase inst`. -/
@[expose]
def extDissocAt (I : DBInstance σ) (u v M : ℕ) : DBInstance σ :=
  if ¬ IsEdge I u v then I
  else if (leftIncidentFacts I u v).Nonempty then
    if (rightIncidentFacts I u v).Nonempty then
      dissocWith I u v M (M + 1)
    else
      (I \ coveringFacts I u v) ∪ copyEdge I u v u (M + 1)
  else if (rightIncidentFacts I u v).Nonempty then
    (I \ coveringFacts I u v) ∪ copyEdge I u v M v
  else
    (I \ coveringFacts I u v) ∪ copyEdge I u v M (M + 1)

/-- On any non-edge `(u, v)`, `extDissocAt I u v M` leaves `I` unchanged. -/
theorem extDissocAt_of_not_isEdge {I : DBInstance σ} {u v M : ℕ} (h : ¬ IsEdge I u v) :
    extDissocAt I u v M = I := by
  simp [extDissocAt, h]

/-- Explicit case expression of `extDissocAt I u v M` when `(u, v)` is an edge of `I`. -/
theorem extDissocAt_of_isEdge {I : DBInstance σ} {u v M : ℕ} (he : IsEdge I u v) :
    extDissocAt I u v M =
      if (leftIncidentFacts I u v).Nonempty then
        if (rightIncidentFacts I u v).Nonempty then dissocWith I u v M (M + 1)
        else (I \ coveringFacts I u v) ∪ copyEdge I u v u (M + 1)
      else if (rightIncidentFacts I u v).Nonempty then
        (I \ coveringFacts I u v) ∪ copyEdge I u v M v
      else (I \ coveringFacts I u v) ∪ copyEdge I u v M (M + 1) := by
  simp [extDissocAt, he]

/-- `extDissoc I u v` always maps homomorphically to `extDissocAt I u v M` (renaming the two fresh
constants `(m, m + 1) ↦ (M, M + 1)`). -/
theorem hasHom_extDissoc_extDissocAt (I : DBInstance σ) (u v M : ℕ) :
    HasHom (extDissoc I u v) (extDissocAt I u v M) := by
  set m := freshBase I + u + v
  have hm0 : m ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  have hm1 : m + 1 ∉ dom I := notMem_dom_of_freshBase_le (by omega)
  let h (x : ℕ) : ℕ := if x = m then M else if x = m + 1 then M + 1 else x
  have hfix : ∀ x ∈ dom I, h x = x := fun x hx ↦ by
    have h1 : x ≠ m := fun r ↦ hm0 (r ▸ hx)
    have h2 : x ≠ m + 1 := fun r ↦ hm1 (r ▸ hx)
    simp [h, h1, h2]
  have hhm0 : h m = M := by simp [h]
  have hhm1 : h (m + 1) = M + 1 := by simp [h]
  have hmap_cp : ∀ (a b a' b' : ℕ), h a = a' → h b = b' →
      ∀ F ∈ copyEdge I u v a b, F.map h ∈ copyEdge I u v a' b' := by
    intro a b a' b' ha hb F hF
    rw [← ha, ← hb, ← map_copyEdge]
    exact Finset.mem_image_of_mem _ hF
  refine ⟨h, fun F hF ↦ ?_⟩
  by_cases he : IsEdge I u v
  · rw [extDissoc_of_isEdge he] at hF
    rw [extDissocAt_of_isEdge he]
    have hhu := hfix u he.fst_mem_dom
    have hhv := hfix v he.snd_mem_dom
    by_cases hL : (leftIncidentFacts I u v).Nonempty <;>
      by_cases hR : (rightIncidentFacts I u v).Nonempty <;>
      simp only [hL, hR, ↓reduceIte, dissocWith_eq_union, Finset.mem_union,
        Finset.mem_sdiff] at hF ⊢
    · rcases hF with (⟨hFI, hnc⟩ | h1) | h2
      · rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
        exact Or.inl (Or.inl ⟨hFI, hnc⟩)
      · exact Or.inl (Or.inr (hmap_cp u (m + 1) u (M + 1) hhu hhm1 F h1))
      · exact Or.inr (hmap_cp m v M v hhm0 hhv F h2)
    · rcases hF with ⟨hFI, hnc⟩ | h1
      · rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
        exact Or.inl ⟨hFI, hnc⟩
      · exact Or.inr (hmap_cp u (m + 1) u (M + 1) hhu hhm1 F h1)
    · rcases hF with ⟨hFI, hnc⟩ | h2
      · rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
        exact Or.inl ⟨hFI, hnc⟩
      · exact Or.inr (hmap_cp m v M v hhm0 hhv F h2)
    · rcases hF with ⟨hFI, hnc⟩ | h3
      · rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
        exact Or.inl ⟨hFI, hnc⟩
      · exact Or.inr (hmap_cp m (m + 1) M (M + 1) hhm0 hhm1 F h3)
  · rw [extDissoc_of_not_isEdge he] at hF
    rw [extDissocAt_of_not_isEdge he]
    rwa [Fact.map_congr (h := id) (hfix _ (fst_mem_dom hF)) (hfix _ (snd_mem_dom hF)), Fact.map_id]


end Weights

end Papers.arxiv_2209_11177
