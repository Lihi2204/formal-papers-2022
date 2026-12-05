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

public import Papers.arxiv_2209_11177.FineDissoc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Pure Bipartite Extensions and Explosion of Critical Models (Section 6, Part II)

Formalizes pure critical models (`Ξ = 0`), their bipartite extension API, and the explosion
construction in Section 6 and Appendix `apx:iter` (`iter.tex:195–219, 918–1164`) of Antoine
Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"*
(`arXiv:2209.11177`), proved solely under standard Lean axioms:

## Main definitions

* `CriticalModel.tau`, `CriticalModel.omega`, `CriticalModel.tElem`, `CriticalModel.wElem`,
  `CriticalModel.pureBase`: pure critical model parameters (`iter.tex:198–204, 757–758`).
* `PureBipSpec`: unified bipartite extension and two-stage dissociation interface for pure critical
  models.
* `CriticalModel.explosion`: explosion of a pure critical model (**Definition 6.11**,
  `iter.tex:923–970`).

## Main results

* `CriticalModel.not_query_explosion`: the explosion of any pure critical model violates `Q`
  (**Lemma 6.12**, `iter.tex:972–1163`).
-/

public section

namespace Papers.arxiv_2209_11177

section PureBipartite

variable {σ : Type} [DecidableEq σ]

/-! ### Pure critical models (`Ξ = 0`) and `PureBipSpec` engine -/

/-- Left copy cardinality `τ = |leftCopyElems M.I M.u M.v|` (`iter.tex:198–204`). -/
@[expose]
def CriticalModel.tau {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  (leftCopyElems M.I M.u M.v).card

theorem CriticalModel.tau_eq_card_leftCopyElems {Q : Query σ} (M : CriticalModel Q) :
    M.tau = (leftCopyElems M.I M.u M.v).card := rfl

/-- Right copy cardinality `ω = |rightCopyElems M.I M.u M.v|` (`iter.tex:199–204`). -/
@[expose]
def CriticalModel.omega {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  (rightCopyElems M.I M.u M.v).card

theorem CriticalModel.omega_eq_card_rightCopyElems {Q : Query σ} (M : CriticalModel Q) :
    M.omega = (rightCopyElems M.I M.u M.v).card := rfl

/-- Distinguished left copy element `t` occurring in `M.FL` when `Ξ = 0` (`iter.tex:198–202`). -/
@[expose]
def CriticalModel.tElem {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  if M.FL.fst = M.u then M.FL.snd else M.FL.fst

theorem CriticalModel.tElem_of_fst_eq {Q : Query σ} (M : CriticalModel Q) (h : M.FL.fst = M.u) :
    M.tElem = M.FL.snd := ite_eq_left h

theorem CriticalModel.tElem_of_fst_ne {Q : Query σ} (M : CriticalModel Q) (h : M.FL.fst ≠ M.u) :
    M.tElem = M.FL.fst := ite_eq_right h

/-- Distinguished right copy element `w` occurring in `M.FR` when `Ξ = 0` (`iter.tex:199–202`). -/
@[expose]
def CriticalModel.wElem {Q : Query σ} (M : CriticalModel Q) : ℕ :=
  if M.FR.snd = M.v then M.FR.fst else M.FR.snd

theorem CriticalModel.wElem_of_snd_eq {Q : Query σ} (M : CriticalModel Q) (h : M.FR.snd = M.v) :
    M.wElem = M.FR.fst := ite_eq_left h

theorem CriticalModel.wElem_of_snd_ne {Q : Query σ} (M : CriticalModel Q) (h : M.FR.snd ≠ M.v) :
    M.wElem = M.FR.snd := ite_eq_right h

/-- Base facts of a pure critical model `M`: facts of `M.I` using neither `M.u` nor `M.v`
(`iter.tex:757–758`). -/
@[expose]
def CriticalModel.pureBase {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  M.I.filter fun F ↦ ¬ F.Uses M.u ∧ ¬ F.Uses M.v

theorem CriticalModel.lexWeight_eq_tau_omega {Q : Query σ} (M : CriticalModel Q) :
    Q.criticalLexWeight = (M.tau, M.omega) :=
  M.lexWeight_eq.symm

theorem CriticalModel.pure_incident_eq_copy {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) :
    leftIncidentFacts M.I M.u M.v = leftCopyFacts M.I M.u M.v ∧
    rightIncidentFacts M.I M.u M.v = rightCopyFacts M.I M.u M.v := by
  have hex : extraFacts M.I M.u M.v = ∅ :=
    Finset.card_eq_zero.mp (M.extraWeight_eq.trans hξ)
  obtain ⟨hLE, hRE⟩ := Finset.union_eq_empty.mp hex
  obtain ⟨hLG, hRG⟩ := Finset.union_eq_empty.mp M.clean
  refine ⟨Finset.Subset.antisymm (fun F hF ↦ ?_) fun F hF ↦ ?_,
    Finset.Subset.antisymm (fun F hF ↦ ?_) fun F hF ↦ ?_⟩
  · by_contra hnc
    have hmem : F ∈ leftExtraFacts M.I M.u M.v :=
      Finset.mem_sdiff.mpr ⟨hF, by simp [hLG, hnc]⟩
    simp [hLE] at hmem
  · obtain ⟨t, ht, hcov⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨_, htv, hut, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hFI, hFu, _⟩ := (mem_coveringFacts_iff_uses hut.1.1).mp hcov
    exact mem_leftIncidentFacts.mpr ⟨hFI, hFu, fun hv ↦ by
      rcases (coveringFacts_uses_iff hcov M.v).mp hv with heq | heq
      · exact M.uv_ne heq.symm
      · exact htv heq.symm⟩
  · by_contra hnc
    have hmem : F ∈ rightExtraFacts M.I M.u M.v :=
      Finset.mem_sdiff.mpr ⟨hF, by simp [hRG, hnc]⟩
    simp [hRE] at hmem
  · obtain ⟨w, hw, hcov⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨_, hwu, hwv, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hFI, _, hFv⟩ := (mem_coveringFacts_iff_uses hwv.1.1).mp hcov
    exact mem_rightIncidentFacts.mpr ⟨hFI, hFv, fun hu ↦ by
      rcases (coveringFacts_uses_iff hcov M.u).mp hu with heq | heq
      · exact hwu heq.symm
      · exact M.uv_ne heq⟩

theorem CriticalModel.tElem_mem {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) :
    M.tElem ∈ leftCopyElems M.I M.u M.v ∧ M.FL ∈ coveringFacts M.I M.u M.tElem ∧
    M.satT = (leftCopyElems M.I M.u M.v).erase M.tElem ∧
    1 ≤ M.tau ∧ M.satT.card = M.tau - 1 := by
  have hFL_cp : M.FL ∈ leftCopyFacts M.I M.u M.v :=
    (M.pure_incident_eq_copy hξ).1 ▸ M.FL_mem
  obtain ⟨t, ht, hcov⟩ := Finset.mem_biUnion.mp hFL_cp
  have hut : M.u ≠ t := (Finset.mem_filter.mp ht).2.2.1.1.1
  have hteq : M.tElem = t := by
    obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_coveringFacts.mp hcov
    · simp [tElem, h1, h2]
    · simp only [tElem, h1, h2]; split_ifs <;> omega
  rw [hteq]
  have hsat : M.satT = (leftCopyElems M.I M.u M.v).erase t := by
    ext s
    simp only [M.mem_satT, Finset.mem_erase]
    refine ⟨fun ⟨hs, hnu⟩ ↦ ⟨fun r ↦ hnu (r ▸ (mem_coveringFacts_iff_uses hut).mp hcov).2.2, hs⟩,
      fun ⟨hne, hs⟩ ↦ ⟨hs, fun hu ↦ ?_⟩⟩
    rcases (coveringFacts_uses_iff hcov s).mp hu with rfl | rfl
    · exact (Finset.mem_filter.mp hs).2.2.1.1.1 rfl
    · exact hne rfl
  exact ⟨ht, hcov, hsat, Finset.card_pos.mpr ⟨t, ht⟩, by
    rw [hsat, Finset.card_erase_of_mem ht]; rfl⟩

theorem CriticalModel.wElem_mem {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) :
    M.wElem ∈ rightCopyElems M.I M.u M.v ∧ M.FR ∈ coveringFacts M.I M.wElem M.v ∧
    M.satW = (rightCopyElems M.I M.u M.v).erase M.wElem ∧
    1 ≤ M.omega ∧ M.satW.card = M.omega - 1 := by
  have hFR_cp : M.FR ∈ rightCopyFacts M.I M.u M.v :=
    (M.pure_incident_eq_copy hξ).2 ▸ M.FR_mem
  obtain ⟨w, hw, hcov⟩ := Finset.mem_biUnion.mp hFR_cp
  have hwv : w ≠ M.v := (Finset.mem_filter.mp hw).2.2.1.1.1
  have hweq : M.wElem = w := by
    obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_coveringFacts.mp hcov
    · simp [wElem, h1, h2]
    · simp only [wElem, h1, h2]; split_ifs <;> omega
  rw [hweq]
  have hsat : M.satW = (rightCopyElems M.I M.u M.v).erase w := by
    ext s
    simp only [M.mem_satW, Finset.mem_erase]
    refine ⟨fun ⟨hs, hnu⟩ ↦ ⟨fun r ↦ hnu (r ▸ (mem_coveringFacts_iff_uses hwv).mp hcov).2.1, hs⟩,
      fun ⟨hne, hs⟩ ↦ ⟨hs, fun hu ↦ ?_⟩⟩
    rcases (coveringFacts_uses_iff hcov s).mp hu with rfl | rfl
    · exact hne rfl
    · exact (Finset.mem_filter.mp hs).2.2.1.1.1 rfl
  exact ⟨hw, hcov, hsat, Finset.card_pos.mpr ⟨w, hw⟩,
    by rw [hsat, Finset.card_erase_of_mem hw]; rfl⟩

theorem CriticalModel.pure_decomp {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) :
    M.I = M.pureBase ∪ instantiateEdgeType M.edgeSig M.u M.v ∪
      (leftCopyElems M.I M.u M.v).biUnion (fun t ↦ instantiateEdgeType M.edgeSig M.u t) ∪
      (rightCopyElems M.I M.u M.v).biUnion (fun w ↦ instantiateEdgeType M.edgeSig w M.v) := by
  obtain ⟨hL, hR⟩ := M.pure_incident_eq_copy hξ
  have hcov_uv : instantiateEdgeType M.edgeSig M.u M.v = coveringFacts M.I M.u M.v :=
    instantiateEdgeType_edgeType M.I M.u M.v
  have hcov_L : ∀ t ∈ leftCopyElems M.I M.u M.v,
      instantiateEdgeType M.edgeSig M.u t = coveringFacts M.I M.u t := fun t ht ↦ by
    change instantiateEdgeType (edgeType M.I M.u M.v) M.u t = _
    rw [← (Finset.mem_filter.mp ht).2.2.1.2, instantiateEdgeType_edgeType]
  have hcov_R : ∀ w ∈ rightCopyElems M.I M.u M.v,
      instantiateEdgeType M.edgeSig w M.v = coveringFacts M.I w M.v := fun w hw ↦ by
    change instantiateEdgeType (edgeType M.I M.u M.v) w M.v = _
    rw [← (Finset.mem_filter.mp hw).2.2.1.2, instantiateEdgeType_edgeType]
  rw [hcov_uv, Finset.biUnion_congr rfl hcov_L, Finset.biUnion_congr rfl hcov_R]
  change M.I = M.pureBase ∪ coveringFacts M.I M.u M.v ∪ leftCopyFacts M.I M.u M.v ∪
    rightCopyFacts M.I M.u M.v
  rw [← hL, ← hR]
  ext F
  simp only [CriticalModel.pureBase, Finset.mem_union, Finset.mem_filter,
    mem_coveringFacts_iff_uses M.uv_ne, mem_leftIncidentFacts, mem_rightIncidentFacts]
  by_cases h1 : F.Uses M.u <;> by_cases h2 : F.Uses M.v <;> simp [h1, h2]

theorem CriticalModel.copyElems_sub_dom_sdiff {Q : Query σ} (M : CriticalModel Q) :
    leftCopyElems M.I M.u M.v ⊆ dom M.I \ {M.u, M.v} ∧
    rightCopyElems M.I M.u M.v ⊆ dom M.I \ {M.u, M.v} ∧
    dom M.pureBase ⊆ dom M.I \ {M.u, M.v} := by
  refine ⟨fun t ht ↦ ?_, fun w hw ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hd, htv, hut, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_sdiff.mpr ⟨hd, by simp [hut.1.1.symm, htv]⟩
  · obtain ⟨hd, hwu, hwv, _⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_sdiff.mpr ⟨hd, by simp [hwu, hwv.1.1]⟩
  · obtain ⟨F, hFp, hFx⟩ := mem_dom.mp hx
    obtain ⟨hFI, hnu, hnv⟩ := Finset.mem_filter.mp hFp
    exact Finset.mem_sdiff.mpr ⟨mem_dom.mpr ⟨F, hFI, hFx⟩, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun r ↦ hnu (r ▸ hFx), fun r ↦ hnv (r ▸ hFx)⟩⟩

/-- Bipartite edge-copy specification over a pure critical model `M` (`Ξ = 0`), unifying `M.I`, the
pure fine dissociation, `n`-step iterations, the explosion, and the Section 6 graph coding. -/
structure PureBipSpec {Q : Query σ} (M : CriticalModel Q) where
  /-- Left-copy vertices (replacing `M.u`). -/
  U : Finset ℕ
  /-- Right-copy vertices (replacing `M.v`). -/
  V : Finset ℕ
  /-- Internal `C`-edges `(a, b) ∈ U × V`. -/
  E : Finset (ℕ × ℕ)
  /-- Attached left copy elements `L a ⊆ leftCopyElems M.I M.u M.v` for `a ∈ U`. -/
  L : ℕ → Finset ℕ
  /-- Attached right copy elements `R b ⊆ rightCopyElems M.I M.u M.v` for `b ∈ V`. -/
  R : ℕ → Finset ℕ
  /-- `U` and `V` are disjoint. -/
  disj_UV : Disjoint U V
  /-- `U` avoids `dom M.I \ {M.u, M.v}` (so avoids `dom M.pureBase` and all copy elements). -/
  U_fresh : ∀ a ∈ U, a ∉ dom M.I \ {M.u, M.v}
  /-- `V` avoids `dom M.I \ {M.u, M.v}`. -/
  V_fresh : ∀ b ∈ V, b ∉ dom M.I \ {M.u, M.v}
  /-- Every internal edge goes from `U` to `V`. -/
  E_sub : ∀ {p}, p ∈ E → p.1 ∈ U ∧ p.2 ∈ V
  /-- Every `L a` lies in `leftCopyElems M.I M.u M.v`. -/
  L_sub : ∀ {a}, a ∈ U → L a ⊆ leftCopyElems M.I M.u M.v
  /-- Every `R b` lies in `rightCopyElems M.I M.u M.v`. -/
  R_sub : ∀ {b}, b ∈ V → R b ⊆ rightCopyElems M.I M.u M.v

/-- All directed `C`-copy pairs `(x, y)` added by `S` over `M.pureBase`. -/
@[expose]
def PureBipSpec.allEdges {Q : Query σ} {M : CriticalModel Q}
    (S : PureBipSpec M) : Finset (ℕ × ℕ) :=
  S.E ∪ S.U.biUnion (fun a ↦ (S.L a).image (a, ·)) ∪
    S.V.biUnion (fun b ↦ (S.R b).image (·, b))

theorem PureBipSpec.mem_allEdges {Q : Query σ} {M : CriticalModel Q} {S : PureBipSpec M}
    {p : ℕ × ℕ} :
    p ∈ S.allEdges ↔
      (p ∈ S.E ∨ ∃ a ∈ S.U, ∃ t ∈ S.L a, (a, t) = p) ∨
        ∃ b ∈ S.V, ∃ w ∈ S.R b, (w, b) = p := by
  simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

/-- Database instance realized by `S : PureBipSpec M`. -/
@[expose]
def PureBipSpec.inst {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M) : DBInstance σ :=
  M.pureBase ∪ S.allEdges.biUnion (fun p ↦ instantiateEdgeType M.edgeSig p.1 p.2)

theorem PureBipSpec.mem_inst {Q : Query σ} {M : CriticalModel Q} {S : PureBipSpec M}
    {F : Fact σ} :
    F ∈ S.inst ↔
      F ∈ M.pureBase ∨ ∃ p ∈ S.allEdges, F ∈ instantiateEdgeType M.edgeSig p.1 p.2 := by
  simp only [inst, Finset.mem_union, Finset.mem_biUnion]

theorem PureBipSpec.mem_allEdges_sides {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {p : ℕ × ℕ} (hp : p ∈ S.allEdges) :
    (p.1 ∈ S.U ∨ p.1 ∈ rightCopyElems M.I M.u M.v) ∧
    (p.2 ∈ S.V ∨ p.2 ∈ leftCopyElems M.I M.u M.v) := by
  simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hp
  rcases hp with (hE | ⟨a, ha, t, ht, rfl⟩) | ⟨b, hb, w, hw, rfl⟩
  · exact ⟨Or.inl (S.E_sub hE).1, Or.inl (S.E_sub hE).2⟩
  · exact ⟨Or.inl ha, Or.inr (S.L_sub ha ht)⟩
  · exact ⟨Or.inr (S.R_sub hb hw), Or.inl hb⟩

theorem PureBipSpec.sides_disjoint {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M) {x : ℕ}
    (h1 : x ∈ S.U ∨ x ∈ rightCopyElems M.I M.u M.v)
    (h2 : x ∈ S.V ∨ x ∈ leftCopyElems M.I M.u M.v) : False := by
  obtain ⟨hLC, hRC, _⟩ := M.copyElems_sub_dom_sdiff
  rcases h1 with hU | hR <;> rcases h2 with hV | hL
  · exact Finset.disjoint_left.mp S.disj_UV hU hV
  · exact S.U_fresh x hU (hLC hL)
  · exact S.V_fresh x hV (hRC hR)
  · exact Finset.disjoint_left.mp (disjoint_leftCopyElems_rightCopyElems M.I M.u M.v) hL hR

theorem PureBipSpec.allEdges_irrefl_asym {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {p : ℕ × ℕ} (hp : p ∈ S.allEdges) : p.1 ≠ p.2 ∧ (p.2, p.1) ∉ S.allEdges :=
  ⟨fun h ↦ S.sides_disjoint (S.mem_allEdges_sides hp).1 (h ▸ (S.mem_allEdges_sides hp).2),
   fun hr ↦ S.sides_disjoint (S.mem_allEdges_sides hr).1 (S.mem_allEdges_sides hp).2⟩

theorem PureBipSpec.pureBase_not_uses {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {F : Fact σ} (hF : F ∈ M.pureBase) {x : ℕ} (hx : x ∈ S.U ∨ x ∈ S.V) : ¬ F.Uses x := fun h ↦ by
  have hd := M.copyElems_sub_dom_sdiff.2.2 (mem_dom.mpr ⟨F, hF, h⟩)
  rcases hx with hU | hV
  · exact S.U_fresh x hU hd
  · exact S.V_fresh x hV hd

theorem PureBipSpec.no_unary {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {F : Fact σ} (hF : F ∈ S.inst) {x : ℕ} (hx : x ∈ S.U ∨ x ∈ S.V)
    (h1 : F.fst = x) (h2 : F.snd = x) : False := by
  rcases Finset.mem_union.mp hF with hb | he
  · exact S.pureBase_not_uses hb hx (Or.inl h1.symm)
  · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
    have hne := (S.allEdges_irrefl_asym hp).1
    obtain ⟨⟨_, _ | _⟩, _, rfl⟩ := Finset.mem_image.mp hFp <;> dsimp at h1 h2 <;> omega

theorem PureBipSpec.coveringFacts_of_UV {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {x y : ℕ} (hxy : x ≠ y) (huv : (x ∈ S.U ∨ x ∈ S.V) ∨ (y ∈ S.U ∨ y ∈ S.V)) :
    coveringFacts S.inst x y =
      if (x, y) ∈ S.allEdges then instantiateEdgeType M.edgeSig x y
      else if (y, x) ∈ S.allEdges then instantiateEdgeType M.edgeSig y x
      else ∅ := by
  ext F
  rw [mem_coveringFacts_iff_uses hxy]
  constructor
  · rintro ⟨hFi, hFx, hFy⟩
    rcases Finset.mem_union.mp hFi with hb | he
    · rcases huv with hx | hy
      · exact absurd hFx (S.pureBase_not_uses hb hx)
      · exact absurd hFy (S.pureBase_not_uses hb hy)
    · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
      have h1 := (mem_instantiateEdgeType_uses hFp x).mp hFx
      have h2 := (mem_instantiateEdgeType_uses hFp y).mp hFy
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hxy
      · simp [hp, hFp]
      · rw [ite_eq_right (S.allEdges_irrefl_asym hp).2, ite_eq_left hp]; exact hFp
      · exact absurd rfl hxy
  · intro hF
    by_cases h1 : (x, y) ∈ S.allEdges
    · rw [ite_eq_left h1] at hF
      exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), h1, hF⟩),
        (mem_instantiateEdgeType_uses hF x).mpr (Or.inl rfl),
        (mem_instantiateEdgeType_uses hF y).mpr (Or.inr rfl)⟩
    · by_cases h2 : (y, x) ∈ S.allEdges
      · rw [ite_eq_right h1, ite_eq_left h2] at hF
        exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, x), h2, hF⟩),
          (mem_instantiateEdgeType_uses hF x).mpr (Or.inr rfl),
          (mem_instantiateEdgeType_uses hF y).mpr (Or.inl rfl)⟩
      · rw [ite_eq_right h1, ite_eq_right h2] at hF; simp at hF

theorem PureBipSpec.allEdges_of_left {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {a y : ℕ} (ha : a ∈ S.U) :
    ((a, y) ∈ S.allEdges ↔ (a, y) ∈ S.E ∨ y ∈ S.L a) ∧ (y, a) ∉ S.allEdges := by
  refine ⟨?_, fun hr ↦ S.sides_disjoint (Or.inl ha) (S.mem_allEdges_sides hr).2⟩
  simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ((hE | ⟨a', _, t, ht, rfl, rfl⟩) | ⟨b, hb, w, hw, rfl, rfl⟩)
    · exact Or.inl hE
    · exact Or.inr ht
    · exact (S.U_fresh _ ha (M.copyElems_sub_dom_sdiff.2.1 (S.R_sub hb hw))).elim
  · rintro (hE | hL)
    · exact Or.inl (Or.inl hE)
    · exact Or.inl (Or.inr ⟨a, ha, y, hL, rfl, rfl⟩)

theorem PureBipSpec.allEdges_of_right {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {x b : ℕ} (hb : b ∈ S.V) :
    ((x, b) ∈ S.allEdges ↔ (x, b) ∈ S.E ∨ x ∈ S.R b) ∧ (b, x) ∉ S.allEdges := by
  refine ⟨?_, fun hr ↦ S.sides_disjoint (S.mem_allEdges_sides hr).1 (Or.inl hb)⟩
  simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ((hE | ⟨_, _, t, ht, _, rfl⟩) | ⟨b', _, w, hw, rfl, rfl⟩)
    · exact Or.inl hE
    · exact absurd (M.copyElems_sub_dom_sdiff.1 (S.L_sub (by assumption) ht)) (S.V_fresh _ hb)
    · exact Or.inr hw
  · rintro (hE | hR)
    · exact Or.inl (Or.inl hE)
    · exact Or.inr ⟨b, hb, x, hR, rfl, rfl⟩

theorem PureBipSpec.edge_props {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    {a b : ℕ} (hab : (a, b) ∈ S.E) :
    let VL := S.V.filter fun b' ↦ b' ≠ b ∧ (a, b') ∈ S.E
    let UR := S.U.filter fun a' ↦ a' ≠ a ∧ (a', b) ∈ S.E
    a ≠ b ∧
    edgeType S.inst a b = M.edgeSig ∧
    edgeWeight S.inst a b = Q.criticalWeight ∧
    IsCleanEdge S.inst a b ∧
    extraWeight S.inst a b = 0 ∧
    leftCopyElems S.inst a b = S.L a ∪ VL ∧
    rightCopyElems S.inst a b = S.R b ∪ UR ∧
    lexWeight S.inst a b = ((S.L a).card + VL.card, (S.R b).card + UR.card) := by
  intro VL UR
  obtain ⟨ha, hb⟩ := S.E_sub hab
  have hab_all : (a, b) ∈ S.allEdges := Finset.mem_union_left _ (Finset.mem_union_left _ hab)
  have hne : a ≠ b := (S.allEdges_irrefl_asym hab_all).1
  have htype_L {y : ℕ} (hay : a ≠ y) :
      edgeType S.inst a y = if (a, y) ∈ S.allEdges then M.edgeSig else ∅ := by
    have hc := S.coveringFacts_of_UV hay (Or.inl (Or.inl ha))
    rw [ite_eq_right (S.allEdges_of_left ha).2] at hc
    by_cases h : (a, y) ∈ S.allEdges
    · rw [ite_eq_left h] at hc ⊢
      exact edgeType_of_coveringFacts_eq_instantiate hay hc
    · rw [ite_eq_right h] at hc ⊢; simp [edgeType_eq_image_coveringFacts, hc]
  have htype_R {x : ℕ} (hxb : x ≠ b) :
      edgeType S.inst x b = if (x, b) ∈ S.allEdges then M.edgeSig else ∅ := by
    have hc := S.coveringFacts_of_UV hxb (Or.inr (Or.inr hb))
    rw [ite_eq_right (S.allEdges_of_right hb).2] at hc
    by_cases h : (x, b) ∈ S.allEdges
    · rw [ite_eq_left h] at hc ⊢
      exact edgeType_of_coveringFacts_eq_instantiate hxb hc
    · rw [ite_eq_right h] at hc ⊢; simp [edgeType_eq_image_coveringFacts, hc]
  have htab : edgeType S.inst a b = M.edgeSig := by rw [htype_L hne, ite_eq_left hab_all]
  have hnotri {z : ℕ} (h1 : (a, z) ∈ S.allEdges) (h2 : IsEdge S.inst b z) : False := by
    have hcv := S.coveringFacts_of_UV h2.1 (Or.inl (Or.inr hb))
    rw [ite_eq_right (S.allEdges_of_right hb).2] at hcv
    obtain ⟨F, hF⟩ := h2.2
    rw [hcv] at hF
    by_cases hzb : (z, b) ∈ S.allEdges
    · exact S.sides_disjoint (S.mem_allEdges_sides hzb).1 (S.mem_allEdges_sides h1).2
    · rw [ite_eq_right hzb] at hF; simp at hF
  have hclean : IsCleanEdge S.inst a b := by
    rw [isCleanEdge_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_,
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · obtain ⟨_, hat, hss⟩ := Finset.mem_filter.mp ht
      have h0 := htype_L hat.1; rw [htab] at hss
      split_ifs at h0 with h <;> rw [h0] at hss
      · exact hss.ne rfl
      · exact (edgeType_nonempty_iff.mpr hat).ne_empty h0
    · obtain ⟨_, hwb, hss⟩ := Finset.mem_filter.mp hw
      have h0 := htype_R hwb.1; rw [htab] at hss
      split_ifs at h0 with h <;> rw [h0] at hss
      · exact hss.ne rfl
      · exact (edgeType_nonempty_iff.mpr hwb).ne_empty h0
  have hex : extraWeight S.inst a b = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.union_eq_empty.mpr ⟨?_, ?_⟩)
    · refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      rcases (mem_leftExtraFacts_iff hne).mp hF with ⟨hFi, h1, h2⟩ | ⟨x, hxa, _, hcov, _, htri⟩
      · exact S.no_unary hFi (Or.inl ha) h1 h2
      · have htx := htype_L hxa.symm
        by_cases hx : (a, x) ∈ S.allEdges
        · rw [ite_eq_left hx] at htx; rw [htx, htab] at htri
          exact htri.elim (fun ⟨_, hbx⟩ ↦ hnotri hx hbx) fun h ↦ h rfl
        · rw [ite_eq_right hx] at htx
          exact (edgeType_nonempty_iff.mpr ⟨hxa.symm, F, hcov⟩).ne_empty htx
    · refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      rcases (mem_rightExtraFacts_iff hne).mp hF with ⟨hFi, h1, h2⟩ | ⟨w, hwb, _, hcov, _, htri⟩
      · exact S.no_unary hFi (Or.inr hb) h1 h2
      · have htw := htype_R hwb
        by_cases hw : (w, b) ∈ S.allEdges
        · rw [ite_eq_left hw] at htw; rw [htw, htab] at htri
          refine htri.elim (fun ⟨haw, _⟩ ↦ ?_) fun h ↦ h rfl
          have hta := htype_L haw.1
          by_cases ha' : (a, w) ∈ S.allEdges
          · exact hnotri ha' (isEdge_comm.mp ⟨hwb, F, hcov⟩)
          · rw [ite_eq_right ha'] at hta; exact (edgeType_nonempty_iff.mpr haw).ne_empty hta
        · rw [ite_eq_right hw] at htw
          exact (edgeType_nonempty_iff.mpr ⟨hwb, F, hcov⟩).ne_empty htw
  have hLC : leftCopyElems S.inst a b = S.L a ∪ VL := by
    ext t
    simp only [mem_leftCopyElems, Finset.mem_union, VL, Finset.mem_filter, isCopyEdge_iff, htab]
    constructor
    · rintro ⟨_, htb, ⟨hat, htat⟩, _⟩
      have hmem : (a, t) ∈ S.allEdges := by
        by_contra hn; rw [htype_L hat.1, ite_eq_right hn] at htat
        exact M.edgeSig_nonempty.ne_empty htat.symm
      rcases (S.allEdges_of_left ha).1.mp hmem with hE | hL
      · exact Or.inr ⟨(S.E_sub hE).2, htb, hE⟩
      · exact Or.inl hL
    · intro h
      have hmem : (a, t) ∈ S.allEdges := (S.allEdges_of_left ha).1.mpr
        (h.elim Or.inr fun hV ↦ Or.inl hV.2.2)
      have hat_ne : a ≠ t := (S.allEdges_irrefl_asym hmem).1
      have htat : edgeType S.inst a t = M.edgeSig := by rw [htype_L hat_ne, ite_eq_left hmem]
      have hat : IsEdge S.inst a t := edgeType_nonempty_iff.mp (htat.symm ▸ M.edgeSig_nonempty)
      have htb : t ≠ b := by
        rcases h with hL | ⟨_, htb, _⟩
        · exact fun r ↦ S.V_fresh b hb (M.copyElems_sub_dom_sdiff.1 (S.L_sub ha (r ▸ hL)))
        · exact htb
      exact ⟨hat.snd_mem_dom, htb, ⟨hat, htat⟩, fun ⟨_, hbt⟩ ↦ hnotri hmem hbt⟩
  have hRC : rightCopyElems S.inst a b = S.R b ∪ UR := by
    ext w
    simp only [mem_rightCopyElems, Finset.mem_union, UR, Finset.mem_filter, isCopyEdge_iff, htab]
    constructor
    · rintro ⟨_, hwa, ⟨hwb, htwb⟩, _⟩
      have hmem : (w, b) ∈ S.allEdges := by
        by_contra hn; rw [htype_R hwb.1, ite_eq_right hn] at htwb
        exact M.edgeSig_nonempty.ne_empty htwb.symm
      rcases (S.allEdges_of_right hb).1.mp hmem with hE | hR
      · exact Or.inr ⟨(S.E_sub hE).1, hwa, hE⟩
      · exact Or.inl hR
    · intro h
      have hmem : (w, b) ∈ S.allEdges := (S.allEdges_of_right hb).1.mpr
        (h.elim Or.inr fun hU ↦ Or.inl hU.2.2)
      have hwb_ne : w ≠ b := (S.allEdges_irrefl_asym hmem).1
      have htwb : edgeType S.inst w b = M.edgeSig := by rw [htype_R hwb_ne, ite_eq_left hmem]
      have hwb : IsEdge S.inst w b := edgeType_nonempty_iff.mp (htwb.symm ▸ M.edgeSig_nonempty)
      have hwa : w ≠ a := by
        rcases h with hR | ⟨_, hwa, _⟩
        · exact fun r ↦ S.U_fresh a ha (M.copyElems_sub_dom_sdiff.2.1 (S.R_sub hb (r ▸ hR)))
        · exact hwa
      refine ⟨hwb.fst_mem_dom, hwa, ⟨hwb, htwb⟩, fun ⟨haw, _⟩ ↦ ?_⟩
      have ha' : (a, w) ∈ S.allEdges := by
        by_contra hn; have := htype_L haw.1; rw [ite_eq_right hn] at this
        exact (edgeType_nonempty_iff.mpr haw).ne_empty this
      exact hnotri ha' (isEdge_comm.mp hwb)
  have hdL : Disjoint (S.L a) VL := Finset.disjoint_left.mpr fun t hL hV ↦
    S.V_fresh t (Finset.mem_filter.mp hV).1 (M.copyElems_sub_dom_sdiff.1 (S.L_sub ha hL))
  have hdR : Disjoint (S.R b) UR := Finset.disjoint_left.mpr fun w hR hU ↦
    S.U_fresh w (Finset.mem_filter.mp hU).1 (M.copyElems_sub_dom_sdiff.2.1 (S.R_sub hb hR))
  exact ⟨hne, htab, by rw [edgeWeight_eq_card_edgeType, htab, M.card_edgeSig], hclean, hex,
    hLC, hRC, Prod.ext (by simp [hLC, Finset.card_union_of_disjoint hdL])
      (by simp [hRC, Finset.card_union_of_disjoint hdR])⟩

/-- Canonical vertex map induced by `(fU, fV)` out of `S : PureBipSpec M`. -/
def PureBipSpec.mkHom {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    (fU fV : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ S.U then fU x else if x ∈ S.V then fV x else x

theorem PureBipSpec.mkHom_apply {Q : Query σ} {M : CriticalModel Q} (S : PureBipSpec M)
    (fU fV : ℕ → ℕ) :
    (∀ a ∈ S.U, S.mkHom fU fV a = fU a) ∧
    (∀ b ∈ S.V, S.mkHom fU fV b = fV b) ∧
    (∀ z ∈ dom M.I \ {M.u, M.v}, S.mkHom fU fV z = z) :=
  ⟨fun a ha ↦ ite_eq_left ha,
   fun b hb ↦ by rw [mkHom, ite_eq_right (Finset.disjoint_right.mp S.disj_UV hb), ite_eq_left hb],
   fun z hz ↦ by
     rw [mkHom, ite_eq_right (fun h ↦ S.U_fresh z h hz), ite_eq_right (fun h ↦ S.V_fresh z h hz)]⟩

theorem PureBipSpec.isHom_mkHom {Q : Query σ} {M : CriticalModel Q}
    (S₁ S₂ : PureBipSpec M) (fU fV : ℕ → ℕ)
    (hU : ∀ a ∈ S₁.U, fU a ∈ S₂.U ∧ S₁.L a ⊆ S₂.L (fU a))
    (hV : ∀ b ∈ S₁.V, fV b ∈ S₂.V ∧ S₁.R b ⊆ S₂.R (fV b))
    (hE : ∀ p ∈ S₁.E, (fU p.1, fV p.2) ∈ S₂.E) :
    IsHom S₁.inst S₂.inst (S₁.mkHom fU fV) := by
  obtain ⟨mU, mV, mD⟩ := S₁.mkHom_apply fU fV
  obtain ⟨cL, cR, cB⟩ := M.copyElems_sub_dom_sdiff
  intro F hF
  rcases Finset.mem_union.mp hF with hb | he
  · rw [Fact.map_congr (h :=
    id) (mD _ (cB (fst_mem_dom hb))) (mD _ (cB (snd_mem_dom hb))), Fact.map_id]
    exact Finset.mem_union_left _ hb
  · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
    have himg : (S₁.mkHom fU fV p.1, S₁.mkHom fU fV p.2) ∈ S₂.allEdges := by
      simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hp
      rcases hp with (hpE | ⟨a, ha, t, ht, rfl⟩) | ⟨b, hb, w, hw, rfl⟩
      · rw [mU _ (S₁.E_sub hpE).1, mV _ (S₁.E_sub hpE).2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hE p hpE))
      · dsimp only; rw [mU a ha, mD t (cL (S₁.L_sub ha ht))]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨fU a, (hU a ha).1, Finset.mem_image_of_mem _ ((hU a ha).2 ht)⟩))
      · dsimp only; rw [mD w (cR (S₁.R_sub hb hw)), mV b hb]
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨fV b, (hV b hb).1, Finset.mem_image_of_mem _ ((hV b hb).2 hw)⟩)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, himg, ?_⟩)
    rw [← map_instantiateEdgeType]
    exact Finset.mem_image_of_mem _ hFp

/-- Target `S₂ : PureBipSpec M` admits arbitrary dangling `C`-edges (satisfied by both
`pureFineDissocSpec` and `explosionSpec`). -/
def PureBipSpec.RichTarget {Q : Query σ} {M : CriticalModel Q} (S₂ : PureBipSpec M) : Prop :=
  S₂.E.Nonempty ∧
  (∀ a ∈ S₂.U, ∃ b ∈ S₂.V, (a, b) ∈ S₂.E) ∧
  (∀ b ∈ S₂.V, ∃ a ∈ S₂.U, (a, b) ∈ S₂.E) ∧
  (M.u ∈ S₂.U ∧ S₂.L M.u = leftCopyElems M.I M.u M.v) ∧
  (M.v ∈ S₂.V ∧ S₂.R M.v = rightCopyElems M.I M.u M.v)

/-- Unified two-stage subinstance dissociation and cut-homomorphism lemma over any pure critical
model `M` (`Ξ = 0`): given `J ⊆ S₁.inst` with `Q J`, dissociating all incomplete `C`-edges `rem₁`
(by weight `< Θ`) and any subcritical `rem₂ ⊆ S₁.E \ rem₁` (by lex weight `< (τ, ω)`) and mapping
the surviving edges into a rich target `S₂` yields `Q S₂.inst`. -/
theorem PureBipSpec.query_target_of_cut {Q : Query σ} (hQ : Q.IsHomClosed) {M : CriticalModel Q}
    (hξ : Q.criticalExtraWeight = 0) (S₁ S₂ : PureBipSpec M) (hrich : S₂.RichTarget)
    {J : DBInstance σ} (hJS : J ⊆ S₁.inst) (hQJ : Q J)
    (rem₂ : Finset (ℕ × ℕ))
    (hrem₂_sub : rem₂ ⊆ S₁.E.filter fun p ↦ edgeType J p.1 p.2 = M.edgeSig)
    (hrem₂_lex : ∀ p ∈ rem₂,
      let cL := ((S₁.L p.1).filter fun t ↦ edgeType J p.1 t = M.edgeSig).card +
        (S₁.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ S₁.E ∧ edgeType J p.1 b' = M.edgeSig).card
      let cR := ((S₁.R p.2).filter fun w ↦ edgeType J w p.2 = M.edgeSig).card +
        (S₁.U.filter fun a' ↦ a' ≠ p.1 ∧ (a', p.2) ∈ S₁.E ∧ edgeType J a' p.2 = M.edgeSig).card
      LexLt (cL, cR) (M.tau, M.omega))
    (fU fV : ℕ → ℕ)
    (hU : ∀ a ∈ S₁.U, fU a ∈ S₂.U ∧
      ∀ t ∈ S₁.L a, edgeType J a t = M.edgeSig → t ∈ S₂.L (fU a))
    (hV : ∀ b ∈ S₁.V, fV b ∈ S₂.V ∧
      ∀ w ∈ S₁.R b, edgeType J w b = M.edgeSig → w ∈ S₂.R (fV b))
    (hE : ∀ p ∈ S₁.E, edgeType J p.1 p.2 = M.edgeSig → p ∉ rem₂ → (fU p.1, fV p.2) ∈ S₂.E) :
    Q S₂.inst := by
  let rem₁ : Finset (ℕ × ℕ) := S₁.allEdges.filter fun p ↦ edgeType J p.1 p.2 ≠ M.edgeSig
  have htype_all {p : ℕ × ℕ} (hp : p ∈ S₁.allEdges) : edgeType J p.1 p.2 ⊆ M.edgeSig := by
    refine (edgeType_mono hJS p.1 p.2).trans ?_
    have hne := (S₁.allEdges_irrefl_asym hp).1
    have huv : (p.1 ∈ S₁.U ∨ p.1 ∈ S₁.V) ∨ (p.2 ∈ S₁.U ∨ p.2 ∈ S₁.V) := by
      have hp' := hp
      simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hp'
      rcases hp' with (hE' | ⟨_, ha', _, _, rfl⟩) | ⟨_, hb', _, _, rfl⟩
      · exact Or.inl (Or.inl (S₁.E_sub hE').1)
      · exact Or.inl (Or.inl ha')
      · exact Or.inr (Or.inr hb')
    have hc := S₁.coveringFacts_of_UV hne huv
    rw [ite_eq_left hp] at hc
    exact (edgeType_of_coveringFacts_eq_instantiate hne hc).subset
  let base : ℕ := max (freshBase J) (S₁.allEdges.sup (fun p ↦ max p.1 p.2) + 1)
  have hlt_base {p : ℕ × ℕ} (hp : p ∈ S₁.allEdges) : p.1 < base ∧ p.2 < base := by
    have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact ⟨by dsimp [base]; omega, by dsimp [base]; omega⟩
  have hwf_of_sub {R : Finset (ℕ × ℕ)} (hR : R ⊆ S₁.allEdges) :
      ∀ p ∈ R, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ R := fun p hp ↦
    ⟨(S₁.allEdges_irrefl_asym (hR hp)).1, (hlt_base (hR hp)).1, (hlt_base (hR hp)).2,
      fun hr ↦ (S₁.allEdges_irrefl_asym (hR hp)).2 (hR hr)⟩
  -- Stage 1: dissociate all `p ∈ rem₁` (weight `< Θ`), then Stage 2: dissociate all `p ∈ rem₂`.
  let rem : Finset (ℕ × ℕ) := rem₁ ∪ rem₂
  have hrem_all : rem ⊆ S₁.allEdges := Finset.union_subset (Finset.filter_subset _ _)
    (hrem₂_sub.trans ((Finset.filter_subset _ _).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
  have hdisj_12 : Disjoint rem₁ rem₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hrem₂_sub h2)).2
  have hexJ_zero {p : ℕ × ℕ} (hp : p ∈ S₁.E) (htp : edgeType J p.1 p.2 = M.edgeSig) :
      extraWeight J p.1 p.2 = 0 := by
    obtain ⟨ha, hb⟩ := S₁.E_sub hp
    have hne := (S₁.edge_props hp).1
    refine Finset.card_eq_zero.mpr (Finset.union_eq_empty.mpr ⟨?_, ?_⟩)
    · refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      rcases (mem_leftExtraFacts_iff hne).mp hF with ⟨hFJ, h1, h2⟩ | ⟨x, hxa, _, hcov, hnss, htri⟩
      · exact S₁.no_unary (hJS hFJ) (Or.inl ha) h1 h2
      · have hcS := S₁.coveringFacts_of_UV hxa.symm (Or.inl (Or.inl ha))
        rw [ite_eq_right (S₁.allEdges_of_left ha).2] at hcS
        have hcovS : F ∈ coveringFacts S₁.inst p.1 x := (mem_coveringFacts_iff_uses hxa.symm).mpr
          ⟨hJS ((mem_coveringFacts_iff_uses hxa.symm).mp hcov).1,
           ((mem_coveringFacts_iff_uses hxa.symm).mp hcov).2⟩
        have hax : (p.1, x) ∈ S₁.allEdges := by
          by_contra hn; rw [hcS, ite_eq_right hn] at hcovS; simp at hcovS
        have hsub := htype_all hax
        rw [htp] at hnss htri
        have heq := hsub.eq_of_not_ssubset hnss
        rcases htri with ⟨_, hbx⟩ | hne'
        · have hbxS := hbx.mono hJS
          have hcb := S₁.coveringFacts_of_UV hbxS.1 (Or.inl (Or.inr hb))
          rw [ite_eq_right (S₁.allEdges_of_right hb).2] at hcb
          obtain ⟨G, hG⟩ := hbxS.2; rw [hcb] at hG
          by_cases hxb : (x, p.2) ∈ S₁.allEdges
          · exact S₁.sides_disjoint (S₁.mem_allEdges_sides hxb).1 (S₁.mem_allEdges_sides hax).2
          · rw [ite_eq_right hxb] at hG; simp at hG
        · exact hne' heq
    · refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
      rcases (mem_rightExtraFacts_iff hne).mp hF with ⟨hFJ, h1, h2⟩ | ⟨w, hwb, _, hcov, hnss, htri⟩
      · exact S₁.no_unary (hJS hFJ) (Or.inr hb) h1 h2
      · have hcS := S₁.coveringFacts_of_UV hwb (Or.inr (Or.inr hb))
        rw [ite_eq_right (S₁.allEdges_of_right hb).2] at hcS
        have hcovS : F ∈ coveringFacts S₁.inst w p.2 := (mem_coveringFacts_iff_uses hwb).mpr
          ⟨hJS ((mem_coveringFacts_iff_uses hwb).mp hcov).1,
           ((mem_coveringFacts_iff_uses hwb).mp hcov).2⟩
        have hwb_all : (w, p.2) ∈ S₁.allEdges := by
          by_contra hn; rw [hcS, ite_eq_right hn] at hcovS; simp at hcovS
        have hsub := htype_all hwb_all
        rw [htp] at hnss htri
        have heq := hsub.eq_of_not_ssubset hnss
        rcases htri with ⟨haw, _⟩ | hne'
        · have hawS := haw.mono hJS
          have hca := S₁.coveringFacts_of_UV hawS.1 (Or.inl (Or.inl ha))
          rw [ite_eq_right (S₁.allEdges_of_left ha).2] at hca
          obtain ⟨G, hG⟩ := hawS.2; rw [hca] at hG
          by_cases haw_all : (p.1, w) ∈ S₁.allEdges
          · exact S₁.sides_disjoint (S₁.mem_allEdges_sides hwb_all).1
              (S₁.mem_allEdges_sides haw_all).2
          · rw [ite_eq_right haw_all] at hG; simp at hG
        · exact hne' heq
  obtain ⟨inst, d, _, hQi⟩ := DanglingExt.exists_seq hQ hQJ rem base (le_max_left _ _)
    (hwf_of_sub hrem_all) fun sub inst d hsr hdb p hp ↦ by
      obtain ⟨hpr, hpns⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hne, ha, hb, hrev⟩ := hwf_of_sub hrem_all p hpr
      have hn2 : (p.2, p.1) ∉ sub := fun hr ↦ hrev (hsr hr)
      rcases Finset.mem_union.mp hpr with hp1 | hp2
      · refine Or.inl ?_
        rw [edgeWeight_eq_card_edgeType,
          d.edgeType_core (hdb.symm ▸ ha) (hdb.symm ▸ hb) hne, ite_eq_right (by tauto),
          ← M.card_edgeSig]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨htype_all (Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp1).2⟩)
      · obtain ⟨hpE, htp⟩ := Finset.mem_filter.mp (hrem₂_sub hp2)
        obtain ⟨hpU, hpV⟩ := S₁.E_sub hpE
        have hnoR : ∀ q ∈ d.R, q.2 ≠ p.1 := fun q hq heq ↦
          S₁.sides_disjoint (Or.inl hpU)
            (heq ▸ (S₁.mem_allEdges_sides (hrem_all (hsr (d.R_sub hq).1))).2)
        have hnoL : ∀ q ∈ d.L, q.1 ≠ p.2 := fun q hq heq ↦
          S₁.sides_disjoint (heq ▸ (S₁.mem_allEdges_sides (hrem_all (hsr (d.L_sub hq).1))).1)
            (Or.inl hpV)
        obtain ⟨hti, _, _, hex_d, hLC_d, hRC_d⟩ := d.extra_and_lex_le
          (fun q hq ↦ htype_all (hrem_all (hsr hq))) hne
          (hdb.symm ▸ ha) (hdb.symm ▸ hb) hpns hn2 htp M.edgeSig_nonempty hnoR hnoL
        have hw_eq : edgeWeight inst p.1 p.2 = Q.criticalWeight := by
          rw [edgeWeight_eq_card_edgeType, hti, M.card_edgeSig]
        have hξ_eq : extraWeight inst p.1 p.2 = Q.criticalExtraWeight := by
          have := hex_d.trans (hexJ_zero hpE htp).le; omega
        set TL := ((S₁.L p.1).filter fun t ↦ edgeType J p.1 t = M.edgeSig) ∪
          (S₁.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ S₁.E ∧ edgeType J p.1 b' = M.edgeSig)
        set TR := ((S₁.R p.2).filter fun w ↦ edgeType J w p.2 = M.edgeSig) ∪
          (S₁.U.filter fun a' ↦ a' ≠ p.1 ∧ (a', p.2) ∈ S₁.E ∧ edgeType J a' p.2 = M.edgeSig)
        have hcL_le : (leftCopyElems inst p.1 p.2).card ≤ TL.card := by
          classical
          let fL (t : ℕ) : ℕ :=
            if h : ∃ q ∈ d.L, d.vLeaf q = t then h.choose.2 else t
          refine Finset.card_le_card_of_injOn fL (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
          · rcases hLC_d t ht with ⟨htlt, htb, _, _, htat, _⟩ | ⟨q, hq, hqa, hqt, htq⟩
            · have hn : ¬ ∃ q ∈ d.L, d.vLeaf q = t := fun ⟨q, hq, h⟩ ↦ by
                have := d.leaves_ge.1 hq; omega
              simp only [fL, dite_eq_right hn]
              have hatS : IsEdge S₁.inst p.1 t :=
                (edgeType_nonempty_iff.mp (htat.symm ▸ M.edgeSig_nonempty)).mono hJS
              have hax : (p.1, t) ∈ S₁.allEdges := by
                by_contra hna
                have hc := S₁.coveringFacts_of_UV hatS.1 (Or.inl (Or.inl hpU))
                rw [ite_eq_right (S₁.allEdges_of_left hpU).2, ite_eq_right hna] at hc
                obtain ⟨F, hF⟩ := hatS.2; rw [hc] at hF; simp at hF
              rcases (S₁.allEdges_of_left hpU).1.mp hax with hE' | hL'
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨(S₁.E_sub hE').2, htb, hE', htat⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL', htat⟩)
            · have hex : ∃ q' ∈ d.L, d.vLeaf q' = t := ⟨q, hq, hqt⟩
              have hqeq : hex.choose = q :=
                d.vLeaf_inj hex.choose_spec.1 hq (hex.choose_spec.2.trans hqt.symm)
              simp only [fL, dite_eq_left hex, hqeq]
              have hqr := hsr (d.L_sub hq).1
              have hq2 : q ∈ rem₂ := (Finset.mem_union.mp hqr).resolve_left
                fun h1 ↦ (Finset.mem_filter.mp h1).2 htq
              have hqE := (Finset.mem_filter.mp (hrem₂_sub hq2)).1
              have hne_b : q.2 ≠ p.2 := fun hb' ↦ hpns (by
                have : q = p := Prod.ext hqa hb'; exact this ▸ (d.L_sub hq).1)
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨(S₁.E_sub hqE).2, hne_b, hqa ▸ hqE, hqa ▸ htq⟩)
          · rcases hLC_d t₁ ht₁ with ⟨h1lt, _, h1nr, _, _, _⟩ | ⟨q₁, hq₁, hq₁a, hq₁t, _⟩ <;>
              rcases hLC_d t₂ ht₂ with ⟨h2lt, _, h2nr, _, _, _⟩ | ⟨q₂, hq₂, hq₂a, hq₂t, _⟩
            · have n1 : ¬ ∃ q ∈ d.L, d.vLeaf q = t₁ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.1 hq; omega
              have n2 : ¬ ∃ q ∈ d.L, d.vLeaf q = t₂ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.1 hq; omega
              simp only [fL, dite_eq_right n1, dite_eq_right n2] at heq; exact heq
            · have n1 : ¬ ∃ q ∈ d.L, d.vLeaf q = t₁ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.1 hq; omega
              have e2 : ∃ q ∈ d.L, d.vLeaf q = t₂ := ⟨q₂, hq₂, hq₂t⟩
              have hqeq := d.vLeaf_inj e2.choose_spec.1 hq₂ (e2.choose_spec.2.trans hq₂t.symm)
              simp only [fL, dite_eq_right n1, dite_eq_left e2, hqeq] at heq
              exact absurd (show (p.1, t₁) ∈ sub by
                rw [heq, ← hq₂a]; exact (d.L_sub hq₂).1) h1nr
            · have e1 : ∃ q ∈ d.L, d.vLeaf q = t₁ := ⟨q₁, hq₁, hq₁t⟩
              have n2 : ¬ ∃ q ∈ d.L, d.vLeaf q = t₂ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.1 hq; omega
              have hqeq := d.vLeaf_inj e1.choose_spec.1 hq₁ (e1.choose_spec.2.trans hq₁t.symm)
              simp only [fL, dite_eq_left e1, dite_eq_right n2, hqeq] at heq
              exact absurd (show (p.1, t₂) ∈ sub by
                rw [← heq, ← hq₁a]; exact (d.L_sub hq₁).1) h2nr
            · have e1 : ∃ q ∈ d.L, d.vLeaf q = t₁ := ⟨q₁, hq₁, hq₁t⟩
              have e2 : ∃ q ∈ d.L, d.vLeaf q = t₂ := ⟨q₂, hq₂, hq₂t⟩
              have h1 := d.vLeaf_inj e1.choose_spec.1 hq₁ (e1.choose_spec.2.trans hq₁t.symm)
              have h2 := d.vLeaf_inj e2.choose_spec.1 hq₂ (e2.choose_spec.2.trans hq₂t.symm)
              simp only [fL, dite_eq_left e1, dite_eq_left e2, h1, h2] at heq
              rw [← hq₁t, ← hq₂t, show q₁ = q₂ from Prod.ext (hq₁a.trans hq₂a.symm) heq]
        have hcR_le : (rightCopyElems inst p.1 p.2).card ≤ TR.card := by
          classical
          let fR (w : ℕ) : ℕ :=
            if h : ∃ q ∈ d.R, d.uLeaf q = w then h.choose.1 else w
          refine Finset.card_le_card_of_injOn fR (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
          · rcases hRC_d w hw with ⟨hwlt, hwa, _, _, htwb, _⟩ | ⟨q, hq, hqb, hqw, htq⟩
            · have hn : ¬ ∃ q ∈ d.R, d.uLeaf q = w := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.2.1 hq; omega
              simp only [fR, dite_eq_right hn]
              have hwbS : IsEdge S₁.inst w p.2 :=
                (edgeType_nonempty_iff.mp (htwb.symm ▸ M.edgeSig_nonempty)).mono hJS
              have hwb_all : (w, p.2) ∈ S₁.allEdges := by
                by_contra hna
                have hc := S₁.coveringFacts_of_UV hwbS.1 (Or.inr (Or.inr hpV))
                rw [ite_eq_right (S₁.allEdges_of_right hpV).2, ite_eq_right hna] at hc
                obtain ⟨F, hF⟩ := hwbS.2; rw [hc] at hF; simp at hF
              rcases (S₁.allEdges_of_right hpV).1.mp hwb_all with hE' | hR'
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨(S₁.E_sub hE').1, hwa, hE', htwb⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR', htwb⟩)
            · have hex : ∃ q' ∈ d.R, d.uLeaf q' = w := ⟨q, hq, hqw⟩
              have hqeq := d.uLeaf_inj hex.choose_spec.1 hq (hex.choose_spec.2.trans hqw.symm)
              simp only [fR, dite_eq_left hex, hqeq]
              have hqr := hsr (d.R_sub hq).1
              have hq2 : q ∈ rem₂ := (Finset.mem_union.mp hqr).resolve_left
                fun h1 ↦ (Finset.mem_filter.mp h1).2 htq
              have hqE := (Finset.mem_filter.mp (hrem₂_sub hq2)).1
              have hne_a : q.1 ≠ p.1 := fun ha' ↦ hpns (by
                have : q = p := Prod.ext ha' hqb; exact this ▸ (d.R_sub hq).1)
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨(S₁.E_sub hqE).1, hne_a, hqb ▸ hqE, hqb ▸ htq⟩)
          · rcases hRC_d w₁ hw₁ with ⟨h1lt, _, h1nr, _, _, _⟩ | ⟨q₁, hq₁, hq₁b, hq₁w, _⟩ <;>
              rcases hRC_d w₂ hw₂ with ⟨h2lt, _, h2nr, _, _, _⟩ | ⟨q₂, hq₂, hq₂b, hq₂w, _⟩
            · have n1 : ¬ ∃ q ∈ d.R, d.uLeaf q = w₁ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.2.1 hq; omega
              have n2 : ¬ ∃ q ∈ d.R, d.uLeaf q = w₂ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.2.1 hq; omega
              simp only [fR, dite_eq_right n1, dite_eq_right n2] at heq; exact heq
            · have n1 : ¬ ∃ q ∈ d.R, d.uLeaf q = w₁ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.2.1 hq; omega
              have e2 : ∃ q ∈ d.R, d.uLeaf q = w₂ := ⟨q₂, hq₂, hq₂w⟩
              have hqeq := d.uLeaf_inj e2.choose_spec.1 hq₂ (e2.choose_spec.2.trans hq₂w.symm)
              simp only [fR, dite_eq_right n1, dite_eq_left e2, hqeq] at heq
              exact absurd (show (w₁, p.2) ∈ sub by
                rw [heq, ← hq₂b]; exact (d.R_sub hq₂).1) h1nr
            · have e1 : ∃ q ∈ d.R, d.uLeaf q = w₁ := ⟨q₁, hq₁, hq₁w⟩
              have n2 : ¬ ∃ q ∈ d.R, d.uLeaf q = w₂ := fun ⟨q, hq, _⟩ ↦ by
                have := d.leaves_ge.2.1 hq; omega
              have hqeq := d.uLeaf_inj e1.choose_spec.1 hq₁ (e1.choose_spec.2.trans hq₁w.symm)
              simp only [fR, dite_eq_left e1, dite_eq_right n2, hqeq] at heq
              exact absurd (show (w₂, p.2) ∈ sub by
                rw [← heq, ← hq₁b]; exact (d.R_sub hq₁).1) h2nr
            · have e1 : ∃ q ∈ d.R, d.uLeaf q = w₁ := ⟨q₁, hq₁, hq₁w⟩
              have e2 : ∃ q ∈ d.R, d.uLeaf q = w₂ := ⟨q₂, hq₂, hq₂w⟩
              have h1 := d.uLeaf_inj e1.choose_spec.1 hq₁ (e1.choose_spec.2.trans hq₁w.symm)
              have h2 := d.uLeaf_inj e2.choose_spec.1 hq₂ (e2.choose_spec.2.trans hq₂w.symm)
              simp only [fR, dite_eq_left e1, dite_eq_left e2, h1, h2] at heq
              rw [← hq₁w, ← hq₂w, show q₁ = q₂ from Prod.ext heq (hq₁b.trans hq₂b.symm)]
        have hTL_le : TL.card ≤ ((S₁.L p.1).filter fun t ↦ edgeType J p.1 t = M.edgeSig).card +
            (S₁.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ S₁.E ∧
              edgeType J p.1 b' = M.edgeSig).card := Finset.card_union_le _ _
        have hTR_le : TR.card ≤ ((S₁.R p.2).filter fun w ↦ edgeType J w p.2 = M.edgeSig).card +
            (S₁.U.filter fun a' ↦ a' ≠ p.1 ∧ (a', p.2) ∈ S₁.E ∧
              edgeType J a' p.2 = M.edgeSig).card := Finset.card_union_le _ _
        refine Or.inr (Or.inr ⟨hw_eq, hξ_eq, ?_⟩)
        rw [M.lexWeight_eq_tau_omega]
        rcases hrem₂_lex p hp2 with h1 | ⟨h1, h2⟩
        · exact Or.inl ((hcL_le.trans hTL_le).trans_lt h1)
        · rcases lt_or_eq_of_le ((hcL_le.trans hTL_le).trans h1.le) with hlt' | heq'
          · exact Or.inl hlt'
          · exact Or.inr ⟨heq', (hcR_le.trans hTR_le).trans_lt h2⟩
  -- Map `inst` into `S₂.inst`.
  refine hQ hQi ?_
  let h := S₁.mkHom fU fV
  obtain ⟨mU, mV, mD⟩ := S₁.mkHom_apply fU fV
  obtain ⟨cL, cR, cB⟩ := M.copyElems_sub_dom_sdiff
  have hedge_S₂ {x y : ℕ} (hxy : (x, y) ∈ S₂.allEdges) : M.edgeSig ⊆ edgeType S₂.inst x y :=
    fun ⟨R, b⟩ hlbl ↦ mem_edgeType.mpr ⟨(S₂.allEdges_irrefl_asym hxy).1,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), hxy,
        by cases b <;> exact Finset.mem_image_of_mem _ hlbl⟩)⟩
  refine d.hasHom h (fun F hF ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hFJ, hnc⟩ := Finset.mem_sdiff.mp hF
    rcases Finset.mem_union.mp (hJS hFJ) with hb | he
    · rw [Fact.map_congr (h :=
      id) (mD _ (cB (fst_mem_dom hb))) (mD _ (cB (snd_mem_dom hb))), Fact.map_id]
      exact Finset.mem_union_left _ hb
    · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
      have hne := (S₁.allEdges_irrefl_asym hp).1
      have hpr : p ∉ rem := fun hr ↦ hnc (Finset.mem_biUnion.mpr ⟨p, hr,
        (mem_coveringFacts_iff_uses hne).mpr ⟨hFJ,
          (mem_instantiateEdgeType_uses hFp p.1).mpr (Or.inl rfl),
          (mem_instantiateEdgeType_uses hFp p.2).mpr (Or.inr rfl)⟩⟩)
      have hfull : edgeType J p.1 p.2 = M.edgeSig := by
        by_contra hnf
        exact hpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hnf⟩))
      have hn2 : p ∉ rem₂ := fun h2 ↦ hpr (Finset.mem_union_right _ h2)
      have himg : (h p.1, h p.2) ∈ S₂.allEdges := by
        simp only [allEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hp
        rcases hp with (hpE | ⟨a, ha, t, ht, rfl⟩) | ⟨b, hb, w, hw, rfl⟩
        · dsimp only [h]; rw [mU _ (S₁.E_sub hpE).1, mV _ (S₁.E_sub hpE).2]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (hE p hpE hfull hn2))
        · dsimp only [h]; rw [mU a ha, mD t (cL (S₁.L_sub ha ht))]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨fU a, (hU a ha).1,
              Finset.mem_image_of_mem _ ((hU a ha).2 t ht hfull)⟩))
        · dsimp only [h]; rw [mD w (cR (S₁.R_sub hb hw)), mV b hb]
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨fV b, (hV b hb).1,
              Finset.mem_image_of_mem _ ((hV b hb).2 w hw hfull)⟩)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, himg, ?_⟩)
      rw [← map_instantiateEdgeType]
      exact Finset.mem_image_of_mem _ hFp
  · have hp_all := hrem_all (d.L_sub hp).1
    rcases (S₁.mem_allEdges_sides hp_all).1 with hpU | hpR
    · obtain ⟨b, _, hE₂⟩ := hrich.2.1 (fU p.1) (hU p.1 hpU).1
      refine ⟨b, (htype_all hp_all).trans ?_⟩
      dsimp only [h]; rw [mU p.1 hpU]
      exact hedge_S₂ (Finset.mem_union_left _ (Finset.mem_union_left _ hE₂))
    · refine ⟨M.v, (htype_all hp_all).trans ?_⟩
      dsimp only [h]; rw [mD p.1 (cR hpR)]
      exact hedge_S₂ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M.v, hrich.2.2.2.2.1,
        Finset.mem_image_of_mem _ (hrich.2.2.2.2.2.symm ▸ hpR)⟩))
  · have hp_all := hrem_all (d.R_sub hp).1
    rcases (S₁.mem_allEdges_sides hp_all).2 with hpV | hpL
    · obtain ⟨a, _, hE₂⟩ := hrich.2.2.1 (fV p.2) (hV p.2 hpV).1
      refine ⟨a, (htype_all hp_all).trans ?_⟩
      dsimp only [h]; rw [mV p.2 hpV]
      exact hedge_S₂ (Finset.mem_union_left _ (Finset.mem_union_left _ hE₂))
    · refine ⟨M.u, (htype_all hp_all).trans ?_⟩
      dsimp only [h]; rw [mD p.2 (cL hpL)]
      exact hedge_S₂ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨M.u, hrich.2.2.2.1.1,
          Finset.mem_image_of_mem _ (hrich.2.2.2.1.2.symm ▸ hpL)⟩)))
  · obtain ⟨q, hq⟩ := hrich.1
    exact ⟨q.1, q.2, (htype_all (hrem_all (d.D_sub hp).1)).trans
      (hedge_S₂ (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))⟩

/-! ### Pure fine dissociation and Definition 6.11 / Lemma 6.12: Explosion (`iter.tex:923–1163`) -/

/-- `PureBipSpec` for the garbage-free subinstance of `M.fineDissoc` (when `Ξ = 0`). -/
@[expose, simps]
def CriticalModel.pureFineSpec {Q : Query σ} (M : CriticalModel Q) : PureBipSpec M where
  U := {M.u, M.uPrime}
  V := {M.vPrime, M.v}
  E := {(M.u, M.vPrime), (M.uPrime, M.v)}
  L a := if a = M.u then leftCopyElems M.I M.u M.v else M.satT
  R b := if b = M.v then rightCopyElems M.I M.u M.v else M.satW
  disj_UV := by
    obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime; have := M.uv_ne
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega
  U_fresh a ha hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have := M.dom_lt_uPrime h1
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact h2 (by simp)
    · rw [Finset.mem_singleton.mp ha'] at this; omega
  V_fresh b hb hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have := M.dom_lt_uPrime h1; have := M.uv_lt_uPrime.2.2
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · omega
    · exact h2 (by simp [Finset.mem_singleton.mp hb'])
  E_sub {p} hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp
    · rw [Finset.mem_singleton.mp hp']; simp
  L_sub {a} _ := by
    split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]
  R_sub {b} _ := by
    split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]

theorem CriticalModel.pureFineSpec_rich {Q : Query σ} (M : CriticalModel Q) :
    M.pureFineSpec.RichTarget :=
  ⟨⟨(M.u, M.vPrime), by simp [pureFineSpec]⟩,
   fun a ha ↦ by
     rcases Finset.mem_insert.mp ha with rfl | ha'
     · exact ⟨M.vPrime, by simp [pureFineSpec], by simp [pureFineSpec]⟩
     · rw [Finset.mem_singleton.mp ha']
       exact ⟨M.v, by simp [pureFineSpec], by simp [pureFineSpec]⟩,
   fun b hb ↦ by
     rcases Finset.mem_insert.mp hb with rfl | hb'
     · exact ⟨M.u, by simp [pureFineSpec], by simp [pureFineSpec]⟩
     · rw [Finset.mem_singleton.mp hb']
       exact ⟨M.uPrime, by simp [pureFineSpec], by simp [pureFineSpec]⟩,
   ⟨by simp [pureFineSpec], by simp [pureFineSpec]⟩,
   ⟨by simp [pureFineSpec], by simp [pureFineSpec]⟩⟩

theorem CriticalModel.not_query_pureFineSpec {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) : ¬ Q M.pureFineSpec.inst := by
  intro hQp
  refine M.not_query_fineDissoc hQ (hQ hQp (HasHom.of_subset fun F hF ↦ ?_))
  have hnot_cov {G : Fact σ} (h : ¬ G.Uses M.u ∨ ¬ G.Uses M.v) :
      G ∉ coveringFacts M.I M.u M.v := fun hc ↦ by
    obtain ⟨_, hu, hv⟩ := (mem_coveringFacts_iff_uses M.uv_ne).mp hc; tauto
  rcases Finset.mem_union.mp hF with hb | he
  · obtain ⟨hFI, hnu, _⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFI, hnot_cov (Or.inl hnu)⟩))))
  · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
    simp only [PureBipSpec.allEdges, pureFineSpec, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ((rfl | rfl) | ⟨a, rfl | rfl, t, ht, rfl⟩) | ⟨b, rfl | rfl, w, hw, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hFp)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hFp))
    · simp only [↓reduceIte] at ht
      obtain ⟨_, htv, ⟨hut, hteq⟩, _⟩ := Finset.mem_filter.mp ht
      have hcov : F ∈ coveringFacts M.I M.u t := by
        change F ∈ instantiateEdgeType (edgeType M.I M.u M.v) M.u t at hFp
        rwa [← hteq, instantiateEdgeType_edgeType] at hFp
      have hnv : ¬ F.Uses M.v := fun hv ↦ by
        rcases (coveringFacts_uses_iff hcov M.v).mp hv with heq | heq
        · exact M.uv_ne heq.symm
        · exact htv heq.symm
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨coveringFacts_subset _ _ _ hcov, hnot_cov (Or.inr hnv)⟩))))
    · have hne : M.uPrime ≠ M.u := M.uv_lt_uPrime.1.ne'
      simp only [ite_eq_right hne] at ht
      obtain ⟨htL, hnFL⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, htv, ⟨hut, hteq⟩, _⟩ := Finset.mem_filter.mp htL
      obtain ⟨⟨R₀, b₀⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFp
      let G : Fact σ := mkEdgeFact (R₀, b₀) M.u t
      have hGc : G ∈ coveringFacts M.I M.u t := by
        rw [← instantiateEdgeType_edgeType]
        exact Finset.mem_image_of_mem _ ((show M.edgeSig =
          edgeType M.I M.u t from hteq.symm) ▸ hlbl)
      have hGL : G ∈ (leftIncidentFacts M.I M.u M.v).erase M.FL := Finset.mem_erase.mpr
        ⟨fun r ↦ hnFL (r ▸ (mem_coveringFacts_iff_uses hut.1).mp hGc).2.2,
         mem_leftIncidentFacts.mpr ⟨coveringFacts_subset _ _ _ hGc,
           ((mem_coveringFacts_iff_uses hut.1).mp hGc).2.1, fun hv ↦ by
             rcases (coveringFacts_uses_iff hGc M.v).mp hv with heq | heq
             · exact M.uv_ne heq.symm
             · exact htv heq.symm⟩⟩
      have hmap : G.map (replaceConst M.u M.uPrime) = mkEdgeFact (R₀, b₀) M.uPrime t := by
        cases b₀ <;> simp [G, replaceConst_of_ne hut.1.symm]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨G, hGL, hmap⟩))
    · have hne : M.vPrime ≠ M.v := (M.uv_lt_uPrime.2.1.trans M.uv_lt_uPrime.2.2).ne'
      simp only [ite_eq_right hne] at hw
      obtain ⟨hwR, hnFR⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hwu, ⟨hwv, hweq⟩, _⟩ := Finset.mem_filter.mp hwR
      obtain ⟨⟨R₀, b₀⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFp
      let G : Fact σ := mkEdgeFact (R₀, b₀) w M.v
      have hGc : G ∈ coveringFacts M.I w M.v := by
        rw [← instantiateEdgeType_edgeType]
        exact Finset.mem_image_of_mem _ ((show M.edgeSig =
          edgeType M.I w M.v from hweq.symm) ▸ hlbl)
      have hGR : G ∈ (rightIncidentFacts M.I M.u M.v).erase M.FR := Finset.mem_erase.mpr
        ⟨fun r ↦ hnFR (r ▸ (mem_coveringFacts_iff_uses hwv.1).mp hGc).2.1,
         mem_rightIncidentFacts.mpr ⟨coveringFacts_subset _ _ _ hGc,
           ((mem_coveringFacts_iff_uses hwv.1).mp hGc).2.2, fun hu ↦ by
             rcases (coveringFacts_uses_iff hGc M.u).mp hu with heq | heq
             · exact hwu heq.symm
             · exact M.uv_ne heq⟩⟩
      have hmap : G.map (replaceConst M.v M.vPrime) = mkEdgeFact (R₀, b₀) w M.vPrime := by
        cases b₀ <;> simp [G, replaceConst_of_ne hwv.1]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G, hGR, hmap⟩)
    · simp only [↓reduceIte] at hw
      obtain ⟨_, hwu, ⟨hwv, hweq⟩, _⟩ := Finset.mem_filter.mp hw
      have hcov : F ∈ coveringFacts M.I w M.v := by
        change F ∈ instantiateEdgeType (edgeType M.I M.u M.v) w M.v at hFp
        rwa [← hweq, instantiateEdgeType_edgeType] at hFp
      have hnu : ¬ F.Uses M.u := fun hu ↦ by
        rcases (coveringFacts_uses_iff hcov M.u).mp hu with heq | heq
        · exact hwu heq.symm
        · exact M.uv_ne heq
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨coveringFacts_subset _ _ _ hcov, hnot_cov (Or.inl hnu)⟩))))

private theorem sum_two_pow_lt (m : ℕ) {S : Finset ℕ} (hS : ∀ x ∈ S, x < m) :
    ∑ x ∈ S, (2 : ℕ) ^ x < 2 ^ m := by
  have hrange : ∀ k, ∑ x ∈ Finset.range k, (2 : ℕ) ^ x < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact (Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr (hS x hx)).trans_lt (hrange m)

private theorem sum_two_pow_injective : Function.Injective (fun S : Finset ℕ ↦ ∑ x ∈ S, 2 ^ x) := by
  intro S₁ S₂ heq
  by_contra hne
  let D := (S₁ \ S₂) ∪ (S₂ \ S₁)
  have hDne : D.Nonempty := by
    by_contra he
    exact hne (Finset.Subset.antisymm
      (fun x hx ↦ by
        by_contra hx2
        exact he ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)⟩)
      (fun x hx ↦ by
        by_contra hx1
        exact he ⟨x, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)⟩))
  set m := D.max' hDne
  have hm_lt : ∀ x ∈ D, x ≠ m → x < m := fun x hx hxm ↦
    lt_of_le_of_ne (Finset.le_max' D x hx) hxm
  have hdiff : ∑ x ∈ S₁ \ S₂, 2 ^ x = ∑ x ∈ S₂ \ S₁, 2 ^ x := by
    have h1 := Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (s₂ := S₁) (f := (2 ^ ·)) Finset.inter_subset_left
    have h2 := Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (s₂ := S₂) (f := (2 ^ ·)) Finset.inter_subset_right
    have e1 : S₁ \ (S₁ ∩ S₂) = S₁ \ S₂ := by simp
    have e2 : S₂ \ (S₁ ∩ S₂) = S₂ \ S₁ := by simp
    dsimp only at heq; rw [e1] at h1; rw [e2] at h2; omega
  rcases Finset.mem_union.mp (Finset.max'_mem D hDne) with hm1 | hm2
  · have hge : 2 ^ m ≤ ∑ x ∈ S₁ \ S₂, 2 ^ x :=
      Finset.single_le_sum (f := (2 ^ ·)) (fun _ _ ↦ Nat.zero_le _) hm1
    have hlt : ∑ x ∈ S₂ \ S₁, 2 ^ x < 2 ^ m := sum_two_pow_lt m fun x hx ↦
      hm_lt x (Finset.mem_union_right _ hx) fun r ↦
        (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp (r ▸ hx)).1
    omega
  · have hge : 2 ^ m ≤ ∑ x ∈ S₂ \ S₁, 2 ^ x :=
      Finset.single_le_sum (f := (2 ^ ·)) (fun _ _ ↦ Nat.zero_le _) hm2
    have hlt : ∑ x ∈ S₁ \ S₂, 2 ^ x < 2 ^ m := sum_two_pow_lt m fun x hx ↦
      hm_lt x (Finset.mem_union_left _ hx) fun r ↦
        (Finset.mem_sdiff.mp hm2).2 (Finset.mem_sdiff.mp (r ▸ hx)).1
    omega

/-- Fresh constant `u_Σ` in `M.explosion` indexed injectively by `Σ ⊂ M.satT`
(`iter.tex:940–945`). -/
@[expose]
def CriticalModel.uSub {Q : Query σ} (M : CriticalModel Q) (S : Finset ℕ) : ℕ :=
  M.uPrime + 2 + ∑ t ∈ S, 2 ^ t

theorem CriticalModel.vPrime_lt_uSub {Q : Query σ} (M : CriticalModel Q) (S : Finset ℕ) :
    M.vPrime < M.uSub S := by
  rw [M.vPrime_eq_uPrime_add_one, uSub]; omega

theorem CriticalModel.uPrime_lt_uSub {Q : Query σ} (M : CriticalModel Q) (S : Finset ℕ) :
    M.uPrime < M.uSub S :=
  M.uv_lt_uPrime.2.2.trans (M.vPrime_lt_uSub S)

@[simp]
theorem CriticalModel.uSub_ne_u {Q : Query σ} (M : CriticalModel Q) (S : Finset ℕ) :
    M.uSub S ≠ M.u :=
  (M.uv_lt_uPrime.1.trans (M.uPrime_lt_uSub S)).ne'

@[simp]
theorem CriticalModel.uSub_ne_uPrime {Q : Query σ} (M : CriticalModel Q) (S : Finset ℕ) :
    M.uSub S ≠ M.uPrime :=
  (M.uPrime_lt_uSub S).ne'

theorem CriticalModel.uSub_injective {Q : Query σ} (M : CriticalModel Q) :
    Function.Injective M.uSub := fun _ _ h ↦
  sum_two_pow_injective (Nat.add_left_cancel h)

/-- Strict subsets `Σ ⊂ M.satT` indexing the intermediate left vertices of `M.explosion`. -/
@[expose]
def CriticalModel.strictSatSubs {Q : Query σ} (M : CriticalModel Q) : Finset (Finset ℕ) :=
  M.satT.powerset.erase M.satT

/-- `PureBipSpec` for **Definition 6.11** (the explosion of `M`, `iter.tex:923–948`). -/
@[expose, simps]
def CriticalModel.explosionSpec {Q : Query σ} (M : CriticalModel Q) : PureBipSpec M where
  U := {M.u, M.uPrime} ∪ M.strictSatSubs.image M.uSub
  V := {M.vPrime, M.v}
  E := {(M.u, M.vPrime), (M.uPrime, M.v)} ∪
    M.strictSatSubs.biUnion (fun S ↦ {(M.uSub S, M.vPrime), (M.uSub S, M.v)})
  L a :=
    if a = M.u then leftCopyElems M.I M.u M.v
    else if a = M.uPrime then M.satT
    else (M.strictSatSubs.filter fun S ↦ M.uSub S = a).biUnion id
  R b := if b = M.v then rightCopyElems M.I M.u M.v else M.satW
  disj_UV := by
    obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime; have := M.uv_ne
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx hy
    rcases hx with (rfl | rfl) | ⟨S, _, rfl⟩ <;> rcases hy with h | h
    · omega
    · omega
    · omega
    · omega
    · exact (M.vPrime_lt_uSub S).ne' h
    · exact (hv.trans (M.uPrime_lt_uSub S)).ne' h
  U_fresh a ha hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have hlt := M.dom_lt_uPrime h1
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at ha
    rcases ha with (rfl | rfl) | ⟨S, _, rfl⟩
    · exact h2 (by simp)
    · omega
    · have := M.uPrime_lt_uSub S; omega
  V_fresh b hb hd := M.pureFineSpec.V_fresh b hb hd
  E_sub {p} hp := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hp
    rcases hp with (rfl | rfl) | ⟨S, hS, rfl | rfl⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS), by simp⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS), by simp⟩
  L_sub {a} _ := by
    split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.filter_subset _ _
    · intro t ht
      obtain ⟨S, hSf, htS⟩ := Finset.mem_biUnion.mp ht
      have hSsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hSf).1).2
      exact Finset.filter_subset _ _ (hSsub htS)
  R_sub {b} _ := by
    split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]

theorem CriticalModel.explosionSpec_L_uSub {Q : Query σ} (M : CriticalModel Q) {S : Finset ℕ}
    (hS : S ∈ M.strictSatSubs) : M.explosionSpec.L (M.uSub S) = S := by
  simp only [explosionSpec_L, ite_eq_right (M.uSub_ne_u S), ite_eq_right (M.uSub_ne_uPrime S)]
  have hflt : (M.strictSatSubs.filter fun S' ↦ M.uSub S' = M.uSub S) = {S} := by
    ext S'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ M.uSub_injective h, fun r ↦ ⟨r ▸ hS, r ▸ rfl⟩⟩
  simp [hflt]

theorem CriticalModel.explosionSpec_rich {Q : Query σ} (M : CriticalModel Q) :
    M.explosionSpec.RichTarget :=
  ⟨⟨(M.u, M.vPrime), by simp [explosionSpec]⟩,
   fun a ha ↦ by
     simp only [explosionSpec, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
       Finset.mem_image] at ha
     rcases ha with (rfl | rfl) | ⟨S, hS, rfl⟩
     · exact ⟨M.vPrime, by simp [explosionSpec], by simp [explosionSpec]⟩
     · exact ⟨M.v, by simp [explosionSpec], by simp [explosionSpec]⟩
     · exact ⟨M.vPrime, by simp [explosionSpec],
         Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, by simp⟩)⟩,
   fun b hb ↦ by
     rcases Finset.mem_insert.mp hb with rfl | hb'
     · exact ⟨M.u, by simp [explosionSpec], by simp [explosionSpec]⟩
     · rw [Finset.mem_singleton.mp hb']
       exact ⟨M.uPrime, by simp [explosionSpec], by simp [explosionSpec]⟩,
   ⟨by simp [explosionSpec], by simp [explosionSpec]⟩,
   ⟨by simp [explosionSpec], by simp [explosionSpec]⟩⟩

/-- **Definition 6.11** (`\label{def:explosion}`, `iter.tex:923–948`): the **explosion** of a pure
critical model `M`. -/
@[expose]
def CriticalModel.explosion {Q : Query σ} (M : CriticalModel Q) : DBInstance σ :=
  M.explosionSpec.inst

/-- **Lemma 6.12** (`\label{lem:lopsided}`, `iter.tex:1115–1163`): the explosion of a pure critical
model `M` (`Ξ = 0`) of a homomorphism-closed query `Q` does not satisfy `Q`. -/
theorem CriticalModel.not_query_explosion {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) (hξ : Q.criticalExtraWeight = 0) : ¬ Q M.explosion := by
  intro hQe
  let rem₂ := M.strictSatSubs.biUnion fun S ↦ {(M.uSub S, M.vPrime), (M.uSub S, M.v)}
  have hE_type {p : ℕ × ℕ} (hp : p ∈ M.explosionSpec.E) :
      edgeType M.explosion p.1 p.2 = M.edgeSig := (M.explosionSpec.edge_props hp).2.1
  refine M.not_query_pureFineSpec hQ
    (PureBipSpec.query_target_of_cut hQ hξ M.explosionSpec M.pureFineSpec M.pureFineSpec_rich
      Finset.Subset.rfl hQe rem₂
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ hp, hE_type (Finset.mem_union_right _ hp)⟩)
      (fun p hp ↦ ?_)
      (fun a ↦ if a = M.uPrime then M.uPrime else M.u) id
      (fun a ha ↦ ?_) (fun b hb ↦ ?_) (fun p hp _ hnr ↦ ?_))
  · obtain ⟨S, hS, hpS⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hSne, hSpow⟩ := Finset.mem_erase.mp hS
    have hSlt : S.card < M.satT.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hSpow, hSne⟩)
    obtain ⟨_, _, _, hτ1, hsat_card⟩ := M.tElem_mem hξ
    have hL_le : ((M.explosionSpec.L p.1).filter
        fun t ↦ edgeType M.explosionSpec.inst p.1 t = M.edgeSig).card ≤ S.card := by
      have hp1 : p.1 = M.uSub S := by
        rcases Finset.mem_insert.mp hpS with rfl | h'
        · rfl
        · rw [Finset.mem_singleton.mp h']
      rw [hp1, M.explosionSpec_L_uSub hS]
      exact Finset.card_filter_le _ _
    have hV_le : (M.explosionSpec.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ M.explosionSpec.E ∧
        edgeType M.explosionSpec.inst p.1 b' = M.edgeSig).card ≤ 1 := by
      rcases Finset.mem_insert.mp hpS with rfl | h'
      · refine (Finset.card_le_card (t := {M.v}) fun b' hb' ↦ ?_).trans (by simp)
        obtain ⟨hbV, hne, _⟩ := Finset.mem_filter.mp hb'
        rcases Finset.mem_insert.mp hbV with rfl | h0
        · exact absurd rfl hne
        · exact h0
      · rw [Finset.mem_singleton.mp h']
        refine (Finset.card_le_card (t := {M.vPrime}) fun b' hb' ↦ ?_).trans (by simp)
        obtain ⟨hbV, hne, _⟩ := Finset.mem_filter.mp hb'
        rcases Finset.mem_insert.mp hbV with rfl | h0
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp h0) hne
    exact Or.inl (by omega)
  · by_cases hau' : a = M.uPrime
    · subst hau'
      exact ⟨by simp [pureFineSpec], fun t ht _ ↦ by
        simpa [explosionSpec, pureFineSpec, M.uv_lt_uPrime.1.ne'] using ht⟩
    · refine ⟨by simp [pureFineSpec, hau'], fun t ht _ ↦ ?_⟩
      simp only [ite_eq_right hau', pureFineSpec, ↓reduceIte]
      exact M.explosionSpec.L_sub ha ht
  · exact ⟨hb, fun w hw _ ↦ hw⟩
  · have hp0 := (Finset.mem_union.mp hp).resolve_right hnr
    rcases Finset.mem_insert.mp hp0 with rfl | h'
    · simp [pureFineSpec, M.uv_lt_uPrime.1.ne]
    · rw [Finset.mem_singleton.mp h']; simp [pureFineSpec]


end PureBipartite

end Papers.arxiv_2209_11177
