module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto
import Papers.arxiv_2210_09080.NetworkDissimilarities

/-!
# Double Penalization Principle, Spoke-Graph Composability, and Jordan-Part Monotonicity

This module formalizes the first half of the signed-network comparison theory in Chapter 8
(`network_comparison/introduction.tex:6–108` and `network_comparison/technical_details.tex:1–545`)
of `arXiv:2210.09080v1` under standard Lean axioms:

1. Bijective node correspondences, matrix reindexing compatibility, and monotone / antitone
   dissimilarity–similarity extrema duality;
2. Single-edge qualitative sign taxonomy (`3` signs, `9` ordered pairs, `6` unordered pairs, `4`
   comparison categories, `(TM, FH, FM, TH)_±` binary classification, and `16 / 4 / 12 / 6` shift
   counts), the `spokeGraph` star `K_{1,3}`, path-composability of double penalization,
   independence of sparsity-savviness, and weighted magnitude transition paths;
3. Edge-erasure algebra (`eraseEdges`), weak and strong double penalization, monotonicity,
   sparsity-savviness, simultaneous Jordan-part monotonicity, maximum and minimum characterizations,
   and finite-matrix counterexamples to the parenthetical converse questions.

## Main declarations

* `Papers.«arxiv-2210.09080».nodeCorrespondence`,
  `Papers.«arxiv-2210.09080».reindex_nodeCorrespondence`,
  `Papers.«arxiv-2210.09080».objective_extrema_duality`.
* `Papers.«arxiv-2210.09080».EdgeSign`,
  `Papers.«arxiv-2210.09080».EdgeComparisonCategory`,
  `Papers.«arxiv-2210.09080».classifySignPair`,
  `Papers.«arxiv-2210.09080».classifyUnorderedSignPair`,
  `Papers.«arxiv-2210.09080».singleEdge_taxonomy_counts`,
  `Papers.«arxiv-2210.09080».spokeGraph`,
  `Papers.«arxiv-2210.09080».spokeGraph_adj_iff`,
  `Papers.«arxiv-2210.09080».spoke_composability_and_weighted_paths`.
* `Papers.«arxiv-2210.09080».nontrivialSignDisagreements`,
  `Papers.«arxiv-2210.09080».trivialSignDisagreements`,
  `Papers.«arxiv-2210.09080».nontrivialSignAgreements`,
  `Papers.«arxiv-2210.09080».trivialSignAgreements`,
  `Papers.«arxiv-2210.09080».SatisfiesWeakDPP`,
  `Papers.«arxiv-2210.09080».IsMonotonicDissimilarity`,
  `Papers.«arxiv-2210.09080».SatisfiesStrongDPP`,
  `Papers.«arxiv-2210.09080».SatisfiesSimultaneousJordanMonotonicity`,
  `Papers.«arxiv-2210.09080».IsSparsitySavvy`,
  `Papers.«arxiv-2210.09080».satisfiesStrongDPP_iff_monotonic_and_weakDPP`,
  `Papers.«arxiv-2210.09080».satisfiesStrongDPP_iff_simultaneousJordanMonotonicity`,
  `Papers.«arxiv-2210.09080».claims1_2fn_4_counterexamples`.

## Source correspondence

* `network_comparison/technical_details.tex:7–38` (`eq:dissim_minimization`,
  `eq:dissim_maximization`): `nodeCorrespondence`, `reindex_nodeCorrespondence`,
  `objective_extrema_duality`.
* `network_comparison/technical_details.tex:62–397` (`table:single_edge_comparison`,
  `fig:spoke_graph`, `tab:trivial_specifications`, `fig:sparse_savvy_consistency`,
  `fig:double_penalization_consistency`, `eq:magnitude_path_from_nta_to_ntda_1`,
  `eq:magnitude_path_from_nta_to_ntda_2`): `EdgeSign` through
  `spoke_composability_and_weighted_paths`.
* `network_comparison/introduction.tex:53–108` &
  `network_comparison/technical_details.tex:398–545` (`eq:weak_double_penalization` through
  `eq:sparsity_savvy_definition`): `eraseEdges_of_eq_empty` through `claims1_2fn_4_counterexamples`.

## Formalization notes

* `network_comparison/technical_details.tex:458–462` (`eq:monotonic_dissimilarity_min`) and
  `:493–497` (`\label{eq:double_penalization_min}`, `arXiv:2210.09080v1`): the parenthetical
  converse questions asking whether attaining the minimum at full erasure characterizes
  monotonicity or strong double penalization have negative answers on `Matrix (Fin 2) (Fin 2) ℝ`
  (`claims1_2fn_4_counterexamples`), whereas the forward implications hold
  (`IsMonotonicDissimilarity.isLeast_fullErasure`,
  `SatisfiesStrongDPP.isLeast_fullDisagreementErasure`).
-/

public section

namespace Papers.arxiv_2210_09080

open scoped Matrix symmDiff

noncomputable section

/-! ### Section 1: Node Correspondences, Objective Duality, and Spoke-Graph Composability -/

/-- Bijective node correspondence `f₂⁻¹ ∘ f₁ : V₁ ≃ V₂` induced by shared indexings `V₁ ≃ ι` and
`V₂ ≃ ι`. -/
def nodeCorrespondence {V₁ V₂ ι : Type*} (f₁ : V₁ ≃ ι) (f₂ : V₂ ≃ ι) : V₁ ≃ V₂ := f₁.trans f₂.symm

@[simp] theorem nodeCorrespondence_apply {V₁ V₂ ι : Type*} (f₁ : V₁ ≃ ι) (f₂ : V₂ ≃ ι) (v : V₁) :
    nodeCorrespondence f₁ f₂ v = f₂.symm (f₁ v) := (rfl)
@[simp] theorem nodeCorrespondence_symm {V₁ V₂ ι : Type*} (f₁ : V₁ ≃ ι) (f₂ : V₂ ≃ ι) :
    (nodeCorrespondence f₁ f₂).symm = nodeCorrespondence f₂ f₁ := (rfl)
@[simp] theorem nodeCorrespondence_refl (ι : Type*) :
    nodeCorrespondence (Equiv.refl ι) (Equiv.refl ι) = Equiv.refl ι := by ext; rfl

/-- Reindexing `A₁` along `nodeCorrespondence f₁ f₂` and then along `f₂` recovers reindexing `A₁`
directly along `f₁`. -/
theorem reindex_nodeCorrespondence {V₁ V₂ ι : Type*} (f₁ : V₁ ≃ ι) (f₂ : V₂ ≃ ι)
    (A₁ : Matrix V₁ V₁ ℝ) :
    Matrix.reindex f₂ f₂ (Matrix.reindex (nodeCorrespondence f₁ f₂) (nodeCorrespondence f₁ f₂) A₁) =
      Matrix.reindex f₁ f₁ A₁ := by ext; simp [nodeCorrespondence]

/-- Monotone, antitone, and strictly antitone extrema duality between network dissimilarities and
similarities, together with candidate-slice minimization against a fixed ground-truth matrix. -/
theorem objective_extrema_duality {ι : Type*} (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ)
    (G : Set (Matrix ι ι ℝ × Matrix ι ι ℝ)) {p₀ : Matrix ι ι ℝ × Matrix ι ι ℝ} :
    (∀ {φ : ℝ → ℝ}, Monotone φ →
      (IsMinOn (fun p ↦ D p.1 p.2) G p₀ → IsMinOn (fun p ↦ φ (D p.1 p.2)) G p₀) ∧
      (IsMaxOn (fun p ↦ D p.1 p.2) G p₀ → IsMaxOn (fun p ↦ φ (D p.1 p.2)) G p₀)) ∧
    (∀ {ψ : ℝ → ℝ}, Antitone ψ →
      (IsMinOn (fun p ↦ D p.1 p.2) G p₀ → IsMaxOn (fun p ↦ ψ (D p.1 p.2)) G p₀) ∧
      (IsMaxOn (fun p ↦ D p.1 p.2) G p₀ → IsMinOn (fun p ↦ ψ (D p.1 p.2)) G p₀)) ∧
    (∀ {ψ : ℝ → ℝ}, StrictAnti ψ →
      (IsMinOn (fun p ↦ D p.1 p.2) G p₀ ↔ IsMaxOn (fun p ↦ ψ (D p.1 p.2)) G p₀) ∧
      (IsMaxOn (fun p ↦ D p.1 p.2) G p₀ ↔ IsMinOn (fun p ↦ ψ (D p.1 p.2)) G p₀)) ∧
    (∀ (candidates : Set (Matrix ι ι ℝ)) (Ahat Astar : Matrix ι ι ℝ),
      IsMinOn (fun p ↦ D p.1 p.2) (candidates ×ˢ {Astar}) (Ahat, Astar) ↔
        IsMinOn (fun B ↦ D B Astar) candidates Ahat) :=
  ⟨fun hφ ↦ ⟨fun h _ hp ↦ hφ (h hp), fun h _ hp ↦ hφ (h hp)⟩,
   fun hψ ↦ ⟨fun h _ hp ↦ hψ (h hp), fun h _ hp ↦ hψ (h hp)⟩,
   fun hψ ↦ ⟨⟨fun h _ hp ↦ hψ.antitone (h hp), fun h _ hp ↦ hψ.le_iff_ge.mp (h hp)⟩,
     ⟨fun h _ hp ↦ hψ.antitone (h hp), fun h _ hp ↦ hψ.le_iff_ge.mp (h hp)⟩⟩,
   fun _ _ _ ↦ by simp [IsMinOn, IsMinFilter, Filter.eventually_principal]⟩

/-- Three qualitative single-edge sign states `{-, 0, +}`. -/
inductive EdgeSign : Type
  /-- Strictly negative edge weight (`-`). -/
  | neg
  /-- Absent / zero edge weight (`0`). -/
  | zero
  /-- Strictly positive edge weight (`+`). -/
  | pos
  deriving DecidableEq, Repr

/-- Finite enumeration of the three qualitative single-edge signs. -/
instance instFintypeEdgeSign : Fintype EdgeSign where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Four qualitative single-edge sign-comparison categories. -/
inductive EdgeComparisonCategory : Type
  /-- Both edges are absent (`(0, 0)`). -/
  | trivialAgreement
  /-- Exactly one edge is absent (`(0, ±)` or `(±, 0)`). -/
  | trivialDisagreement
  /-- Both edges are present with the same sign (`(+, +)` or `(-, -)`). -/
  | nontrivialAgreement
  /-- Both edges are present with opposite signs (`(+, -)` or `(-, +)`). -/
  | nontrivialDisagreement
  deriving DecidableEq, Repr

/-- Finite enumeration of the four qualitative single-edge comparison categories. -/
instance instFintypeEdgeComparisonCategory : Fintype EdgeComparisonCategory where
  elems := {.trivialAgreement, .trivialDisagreement, .nontrivialAgreement, .nontrivialDisagreement}
  complete c := by cases c <;> simp

/-- Classification of an ordered qualitative sign pair into one of the four comparison
categories. -/
def classifySignPair : EdgeSign × EdgeSign → EdgeComparisonCategory
  | (.zero, .zero) => .trivialAgreement
  | (.pos, .pos) | (.neg, .neg) => .nontrivialAgreement
  | (.pos, .neg) | (.neg, .pos) => .nontrivialDisagreement
  | (.zero, .pos) | (.pos, .zero) | (.zero, .neg) | (.neg, .zero) => .trivialDisagreement

@[simp] theorem classifySignPair_swap (p : EdgeSign × EdgeSign) :
    classifySignPair p.swap = classifySignPair p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Symmetric lift of `classifySignPair` to unordered sign pairs `Sym2 EdgeSign`. -/
def classifyUnorderedSignPair : Sym2 EdgeSign → EdgeComparisonCategory :=
  Sym2.lift ⟨fun s₁ s₂ ↦ classifySignPair (s₁, s₂),
    fun s₁ s₂ ↦ (classifySignPair_swap (s₁, s₂)).symm⟩

/-- Exact cardinality counts for qualitative signs (`3`), ordered sign pairs (`9`), unordered sign
pairs (`6`), category fibers (`1, 4, 2, 2`), categories (`4`), and category shifts (`16, 4, 12,
6`). -/
theorem singleEdge_taxonomy_counts :
    Fintype.card EdgeSign = 3 ∧ Fintype.card (EdgeSign × EdgeSign) = 9 ∧
    Fintype.card (Sym2 EdgeSign) = 6 ∧
    (Finset.univ.filter fun p ↦ classifySignPair p = .trivialAgreement) = {(.zero, .zero)} ∧
    (Finset.univ.filter fun p ↦ classifySignPair p = .trivialDisagreement) =
      {(.zero, .pos), (.pos, .zero), (.zero, .neg), (.neg, .zero)} ∧
    (Finset.univ.filter fun p ↦ classifySignPair p = .nontrivialAgreement) =
      {(.pos, .pos), (.neg, .neg)} ∧
    (Finset.univ.filter fun p ↦ classifySignPair p = .nontrivialDisagreement) =
      {(.pos, .neg), (.neg, .pos)} ∧
    Fintype.card EdgeComparisonCategory = 4 ∧
    Fintype.card (EdgeComparisonCategory × EdgeComparisonCategory) = 16 ∧
    (Finset.univ.filter fun p : EdgeComparisonCategory × EdgeComparisonCategory ↦ p.1 = p.2).card =
      4 ∧
    (Finset.univ.filter fun p : EdgeComparisonCategory × EdgeComparisonCategory ↦ p.1 ≠ p.2).card =
      12 ∧
    (Finset.powersetCard 2 (Finset.univ : Finset EdgeComparisonCategory)).card = 6 := by decide

/-- Qualitative sign `edgeSignOfReal x ∈ {neg, zero, pos}` of a real edge weight `x : ℝ`. -/
def edgeSignOfReal (x : ℝ) : EdgeSign := if 0 < x then .pos else if x < 0 then .neg else .zero

@[simp] theorem edgeSignOfReal_zero : edgeSignOfReal 0 = .zero := by simp [edgeSignOfReal]

/-- Positive real weights have qualitative sign `.pos`. -/
theorem edgeSignOfReal_of_pos {x : ℝ} (h : 0 < x) : edgeSignOfReal x = .pos := by
  simp [edgeSignOfReal, h]

/-- Negative real weights have qualitative sign `.neg`. -/
theorem edgeSignOfReal_of_neg {x : ℝ} (h : x < 0) : edgeSignOfReal x = .neg := by
  simp [edgeSignOfReal, not_lt.mpr h.le, h]

/-- Single-edge comparison category of a pair of real edge weights `(a, b) ∈ ℝ × ℝ`. -/
def classifyEdgePair (a b : ℝ) : EdgeComparisonCategory :=
  classifySignPair (edgeSignOfReal a, edgeSignOfReal b)

/-- Binary edge-presence classification outcome (`TM`, `FH`, `FM`, `TH`). -/
inductive BinaryClassOutcome : Type
  /-- Both actual and inferred edges absent (`TM`). -/
  | trueMiss
  /-- Actual absent, inferred present (`FH`). -/
  | falseHit
  /-- Actual present, inferred absent (`FM`). -/
  | falseMiss
  /-- Both actual and inferred edges present (`TH`). -/
  | trueHit
  deriving DecidableEq, Repr

/-- Positive-part binary classification outcome for actual weight `actual` and inferred weight
`inferred`. -/
def posBinaryClass (actual inferred : ℝ) : BinaryClassOutcome :=
  if 0 < actual then (if 0 < inferred then .trueHit else .falseMiss)
  else (if 0 < inferred then .falseHit else .trueMiss)

/-- Negative-part binary classification outcome for actual weight `actual` and inferred weight
`inferred`. -/
def negBinaryClass (actual inferred : ℝ) : BinaryClassOutcome :=
  posBinaryClass (-actual) (-inferred)

/-- Equivalence between the four single-edge comparison categories, open quadrant / axis / origin
regions of `ℝ²`, and joint `(posBinaryClass, negBinaryClass)` outcomes, together with reduction on
nonnegative edge weights. -/
theorem classifyEdgePair_regions_and_binaryClass (a b : ℝ) :
    (classifyEdgePair a b = .nontrivialAgreement ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) ∧
    (classifyEdgePair a b = .nontrivialDisagreement ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) ∧
    (classifyEdgePair a b = .trivialDisagreement ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) ∧
    (classifyEdgePair a b = .trivialAgreement ↔ a = 0 ∧ b = 0) ∧
    (classifyEdgePair a b = .trivialAgreement ↔
      (posBinaryClass a b, negBinaryClass a b) = (.trueMiss, .trueMiss)) ∧
    (classifyEdgePair a b = .trivialDisagreement ↔ (posBinaryClass a b, negBinaryClass a b) ∈
      ({(.falseHit, .trueMiss), (.trueMiss, .falseHit), (.falseMiss, .trueMiss),
        (.trueMiss, .falseMiss)} : Finset _)) ∧
    (classifyEdgePair a b = .nontrivialAgreement ↔ (posBinaryClass a b, negBinaryClass a b) ∈
      ({(.trueHit, .trueMiss), (.trueMiss, .trueHit)} : Finset _)) ∧
    (classifyEdgePair a b = .nontrivialDisagreement ↔ (posBinaryClass a b, negBinaryClass a b) ∈
      ({(.falseHit, .falseMiss), (.falseMiss, .falseHit)} : Finset _)) ∧
    (0 ≤ a → 0 ≤ b → negBinaryClass a b = .trueMiss ∧
      classifyEdgePair a b ≠ .nontrivialDisagreement) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, posBinaryClass, negBinaryClass,
      ha, hb, ha.ne, hb.ne, lt_asymm ha, lt_asymm hb, neg_pos.mpr ha, neg_pos.mpr hb]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, posBinaryClass, negBinaryClass,
      ha, ha.ne, lt_asymm ha, neg_pos.mpr ha]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, edgeSignOfReal_of_pos,
      posBinaryClass, negBinaryClass, ha, hb, ha.ne, hb.ne', lt_asymm ha, lt_asymm hb,
      neg_pos.mpr ha, not_lt.mpr (neg_nonpos.mpr hb.le)]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, posBinaryClass, negBinaryClass,
      hb, hb.ne, lt_asymm hb, neg_pos.mpr hb]
  · simp [classifyEdgePair, classifySignPair, posBinaryClass, negBinaryClass]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, posBinaryClass, negBinaryClass,
      hb, hb.ne', not_lt.mpr (neg_nonpos.mpr hb.le)]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, edgeSignOfReal_of_neg,
      posBinaryClass, negBinaryClass, ha, hb, ha.ne', hb.ne, lt_asymm ha, lt_asymm hb,
      neg_pos.mpr hb, not_lt.mpr (neg_nonpos.mpr ha.le)]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, posBinaryClass, negBinaryClass,
      ha, ha.ne', not_lt.mpr (neg_nonpos.mpr ha.le)]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, posBinaryClass, negBinaryClass,
      ha, hb, ha.ne', hb.ne', lt_asymm ha, lt_asymm hb, not_lt.mpr (neg_nonpos.mpr ha.le),
      not_lt.mpr (neg_nonpos.mpr hb.le)]

/-- Adjacent single-edge qualitative signs (`{-, 0}` or `{0, +}` without skipping `0`). -/
def adjEdgeSign (s₁ s₂ : EdgeSign) : Prop :=
  (s₁ = .neg ∧ s₂ = .zero) ∨ (s₁ = .zero ∧ s₂ = .neg) ∨
    (s₁ = .zero ∧ s₂ = .pos) ∨ (s₁ = .pos ∧ s₂ = .zero)

/-- Single-coordinate adjacent-sign transition between ordered sign pairs. -/
def singleSignEdit (p q : EdgeSign × EdgeSign) : Prop :=
  (adjEdgeSign p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ adjEdgeSign p.2 q.2)

/-- Simple graph on `EdgeComparisonCategory` induced by single-coordinate adjacent-sign edits. -/
def spokeGraph : SimpleGraph EdgeComparisonCategory where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ p q, classifySignPair p = c₁ ∧ classifySignPair q = c₂ ∧
    singleSignEdit p q
  symm := ⟨fun _ _ ⟨hne, ⟨a, b⟩, ⟨c, d⟩, hp, hq, h⟩ ↦ ⟨hne.symm, (c, d), (a, b), hq, hp, by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [singleSignEdit, adjEdgeSign] at h ⊢⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `spokeGraph` is the `3`-spoke star `K_{1,3}` centered at `.trivialDisagreement`. -/
theorem spokeGraph_adj_iff (c₁ c₂ : EdgeComparisonCategory) :
    spokeGraph.Adj c₁ c₂ ↔
      (c₁ = .trivialDisagreement ∧ c₂ ≠ .trivialDisagreement) ∨
        (c₂ = .trivialDisagreement ∧ c₁ ≠ .trivialDisagreement) := by
  have hub : ∀ c ≠ EdgeComparisonCategory.trivialDisagreement,
      spokeGraph.Adj .trivialDisagreement c := fun c hc ↦ by
    cases c with
    | trivialAgreement => exact ⟨by decide, (.zero, .pos), (.zero, .zero), rfl, rfl,
        Or.inr ⟨rfl, by simp [adjEdgeSign]⟩⟩
    | trivialDisagreement => exact (hc rfl).elim
    | nontrivialAgreement => exact ⟨by decide, (.pos, .zero), (.pos, .pos), rfl, rfl,
        Or.inr ⟨rfl, by simp [adjEdgeSign]⟩⟩
    | nontrivialDisagreement => exact ⟨by decide, (.pos, .zero), (.pos, .neg), rfl, rfl,
        Or.inr ⟨rfl, by simp [adjEdgeSign]⟩⟩
  constructor
  · rintro ⟨hne, ⟨p₁, p₂⟩, ⟨q₁, q₂⟩, rfl, rfl, hedit⟩
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
      simp [classifySignPair, singleSignEdit, adjEdgeSign] at hne hedit ⊢
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · exact hub c₂ hc
    · exact (hub c₁ hc).symm

/-- Decidability of adjacency in `spokeGraph`. -/
instance instDecidableRelSpokeGraphAdj : DecidableRel spokeGraph.Adj := fun c₁ c₂ ↦
  decidable_of_iff _ (spokeGraph_adj_iff c₁ c₂).symm

/-- `spokeGraph` has exactly `6` directed length-`2` simple paths, every one of which passes
through the hub `.trivialDisagreement`. -/
theorem card_spokeGraph_length_two_paths :
    (Finset.univ.filter fun t :
        EdgeComparisonCategory × EdgeComparisonCategory × EdgeComparisonCategory ↦
      spokeGraph.Adj t.1 t.2.1 ∧ spokeGraph.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2).card = 6 ∧
    ∀ c₁ mid c₂, spokeGraph.Adj c₁ mid → spokeGraph.Adj mid c₂ → c₁ ≠ c₂ →
      mid = .trivialDisagreement := by
  have hf : (Finset.univ.filter fun t :
        EdgeComparisonCategory × EdgeComparisonCategory × EdgeComparisonCategory ↦
        spokeGraph.Adj t.1 t.2.1 ∧ spokeGraph.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2) =
      Finset.univ.filter fun t :
        EdgeComparisonCategory × EdgeComparisonCategory × EdgeComparisonCategory ↦
        t.2.1 = .trivialDisagreement ∧ t.1 ≠ .trivialDisagreement ∧
          t.2.2 ≠ .trivialDisagreement ∧ t.1 ≠ t.2.2 := by
    ext ⟨c₁, mid, c₂⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, spokeGraph_adj_iff]
    cases c₁ <;> cases mid <;> cases c₂ <;> decide
  rw [hf]; refine ⟨by decide, fun c₁ mid c₂ h₁ h₂ _ ↦ ?_⟩
  rw [spokeGraph_adj_iff] at h₁ h₂; cases c₁ <;> cases mid <;> cases c₂ <;> simp_all

/-- Four elementary agreement-to-disagreement shift constraints on a binary relation over
`EdgeComparisonCategory`. -/
def TrivialShiftSpec (r : EdgeComparisonCategory → EdgeComparisonCategory → Prop) : Prop :=
  r .trivialAgreement .trivialDisagreement ∧ r .trivialAgreement .nontrivialDisagreement ∧
    r .nontrivialAgreement .trivialDisagreement ∧ r .nontrivialAgreement .nontrivialDisagreement

/-- Transitivity of a category relation along every length-`2` simple path in `spokeGraph`. -/
def SpokeComposable (r : EdgeComparisonCategory → EdgeComparisonCategory → Prop) : Prop :=
  ∀ c₁ mid c₂, spokeGraph.Adj c₁ mid → spokeGraph.Adj mid c₂ → c₁ ≠ c₂ →
    r c₁ mid → r mid c₂ → r c₁ c₂

/-- Path-composability of double penalization along `spokeGraph`, logical independence of the
anti-double-penalization ordering and of sparsity-savviness, and categorical traces of the two
weighted single-edge magnitude paths from `(z₁, z₂)` to `(x, -y)`. -/
theorem spoke_composability_and_weighted_paths :
    (∀ f : EdgeComparisonCategory → ℝ,
      f .trivialAgreement ≤ f .trivialDisagreement →
      f .nontrivialAgreement ≤ f .trivialDisagreement →
      f .trivialDisagreement ≤ f .nontrivialDisagreement →
        TrivialShiftSpec (fun c₁ c₂ ↦ f c₁ ≤ f c₂) ∧
          SpokeComposable (fun c₁ c₂ ↦ f c₁ ≤ f c₂)) ∧
    (∃ f : EdgeComparisonCategory → ℝ,
      f .trivialAgreement < f .trivialDisagreement ∧
      f .nontrivialAgreement < f .trivialDisagreement ∧
      f .nontrivialDisagreement < f .trivialDisagreement ∧
      ¬ TrivialShiftSpec (fun c₁ c₂ ↦ f c₁ ≤ f c₂)) ∧
    (∃ f : EdgeComparisonCategory → ℝ,
      TrivialShiftSpec (fun c₁ c₂ ↦ f c₁ ≤ f c₂) ∧
      SpokeComposable (fun c₁ c₂ ↦ f c₁ ≤ f c₂) ∧
      f .trivialAgreement < f .nontrivialDisagreement ∧
      f .nontrivialDisagreement < f .trivialDisagreement) ∧
    (∃ fSavvy fNonsavvy : EdgeComparisonCategory → ℝ,
      TrivialShiftSpec (fun c₁ c₂ ↦ fSavvy c₁ < fSavvy c₂) ∧
      fSavvy .trivialDisagreement < fSavvy .nontrivialDisagreement ∧
      SpokeComposable (fun c₁ c₂ ↦ fSavvy c₁ ≤ fSavvy c₂) ∧
      fSavvy .nontrivialAgreement < fSavvy .trivialAgreement ∧
      TrivialShiftSpec (fun c₁ c₂ ↦ fNonsavvy c₁ < fNonsavvy c₂) ∧
      fNonsavvy .trivialDisagreement < fNonsavvy .nontrivialDisagreement ∧
      SpokeComposable (fun c₁ c₂ ↦ fNonsavvy c₁ ≤ fNonsavvy c₂) ∧
      fNonsavvy .trivialAgreement < fNonsavvy .nontrivialAgreement) ∧
    (∀ {x y z₁ z₂ : ℝ}, 0 < x → 0 < y → 0 < z₁ → 0 < z₂ →
      ([(z₁, z₂), (x, z₂), (x, (0 : ℝ)), (x, -y)].map fun p ↦ classifyEdgePair p.1 p.2) =
        [.nontrivialAgreement, .nontrivialAgreement, .trivialDisagreement,
          .nontrivialDisagreement] ∧
      ([(z₁, z₂), ((0 : ℝ), z₂), ((0 : ℝ), (0 : ℝ)), (x, (0 : ℝ)), (x, -y)].map
          fun p ↦ classifyEdgePair p.1 p.2) =
        [.nontrivialAgreement, .trivialDisagreement, .trivialAgreement, .trivialDisagreement,
          .nontrivialDisagreement]) :=
  ⟨fun _ hTA hNTA hDP ↦ ⟨⟨hTA, hTA.trans hDP, hNTA, hNTA.trans hDP⟩,
     fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩,
   ⟨fun | .trivialAgreement => 1 | .nontrivialAgreement => 1
        | .trivialDisagreement => 2 | .nontrivialDisagreement => 0,
     by norm_num, by norm_num, by norm_num, by simp [TrivialShiftSpec]⟩,
   ⟨fun | .trivialAgreement => 0 | .nontrivialAgreement => 0
        | .nontrivialDisagreement => 1 | .trivialDisagreement => 2,
     by simp [TrivialShiftSpec], fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, by norm_num, by norm_num⟩,
   ⟨fun | .nontrivialAgreement => 0 | .trivialAgreement => 1
        | .trivialDisagreement => 2 | .nontrivialDisagreement => 3,
    fun | .trivialAgreement => 0 | .nontrivialAgreement => 1
        | .trivialDisagreement => 2 | .nontrivialDisagreement => 3,
    by simp [TrivialShiftSpec], by norm_num, fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, by norm_num,
    by simp [TrivialShiftSpec], by norm_num, fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, by norm_num⟩,
   fun {x y z₁ z₂} hx hy hz₁ hz₂ ↦ by
     have hny : -y < 0 := neg_lt_zero.mpr hy
     simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos hx, edgeSignOfReal_of_pos hz₁,
       edgeSignOfReal_of_pos hz₂, edgeSignOfReal_of_neg hny]⟩

/-! ### Section 2: Precise Double Penalization, Monotonicity, Sparsity-Savviness, and Erasure -/

section EdgeErasureAndDPP

variable {ι : Type*}

@[simp] theorem eraseEdges_of_eq_empty (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (hE : E = ∅)
    (A : Matrix ι ι ℝ) : eraseEdges E A = A := by ext i j; simp [hE]

@[simp] theorem eraseEdges_idem (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (A : Matrix ι ι ℝ) :
    eraseEdges E (eraseEdges E A) = eraseEdges E A := by
  ext i j; by_cases h : (i, j) ∈ E <;> simp [h]

/-- Sequential edge erasures compose by union of erased edge sets. -/
theorem eraseEdges_eraseEdges (E₁ E₂ : Set (ι × ι)) [DecidablePred (· ∈ E₁)]
    [DecidablePred (· ∈ E₂)] [DecidablePred (· ∈ E₁ ∪ E₂)] (A : Matrix ι ι ℝ) :
    eraseEdges E₁ (eraseEdges E₂ A) = eraseEdges (E₁ ∪ E₂) A := by
  ext i j; by_cases h₁ : (i, j) ∈ E₁ <;> by_cases h₂ : (i, j) ∈ E₂ <;> simp [h₁, h₂]

private lemma eraseEdges_sdiff_eraseEdges [DecidableEq ι] {E F : Finset (ι × ι)} (hEF : E ⊆ F)
    (A : Matrix ι ι ℝ) :
    eraseEdges ((F \ E : Finset (ι × ι)) : Set (ι × ι)) (eraseEdges (E : Set (ι × ι)) A) =
      eraseEdges (F : Set (ι × ι)) A := by
  ext i j; by_cases hF : (i, j) ∈ F <;> by_cases hE : (i, j) ∈ E
  · simp [hF, hE]
  · simp [hF, hE]
  · exact absurd (hEF hE) hF
  · simp [hF, hE]

@[simp] theorem posPartMatrix_eraseEdges (E : Set (ι × ι)) [DecidablePred (· ∈ E)]
    (A : Matrix ι ι ℝ) : posPartMatrix (eraseEdges E A) = eraseEdges E (posPartMatrix A) := by
  ext i j; by_cases h : (i, j) ∈ E <;> simp [h]

@[simp] theorem negPartMatrix_eraseEdges (E : Set (ι × ι)) [DecidablePred (· ∈ E)]
    (A : Matrix ι ι ℝ) : negPartMatrix (eraseEdges E A) = eraseEdges E (negPartMatrix A) := by
  ext i j; by_cases h : (i, j) ∈ E <;> simp [h]

/-- Compatibility of `eraseEdges` with the Jordan decomposition `A = A⁺ - A⁻`. -/
theorem jordan_eraseEdges (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (A : Matrix ι ι ℝ) :
    eraseEdges E (posPartMatrix A) - eraseEdges E (negPartMatrix A) = eraseEdges E A := by
  rw [← posPartMatrix_eraseEdges, ← negPartMatrix_eraseEdges, posPartMatrix_sub_negPartMatrix]

/-- Positive Jordan part after independent edge erasures on `A⁺` and `A⁻`. -/
theorem posPartMatrix_eraseEdges_jordan [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Ep En : Finset (ι × ι)}
    (hEp : Ep ⊆ edgeSupport (posPartMatrix A)) (hEn : En ⊆ edgeSupport (negPartMatrix A)) :
    posPartMatrix (eraseEdges (Ep : Set _) (posPartMatrix A) -
      eraseEdges (En : Set _) (negPartMatrix A)) = eraseEdges (Ep : Set _) (posPartMatrix A) := by
  ext i j; simp only [posPartMatrix_apply, Matrix.sub_apply, eraseEdges_apply]
  by_cases hp : (i, j) ∈ Ep
  · have hpos : 0 < A i j := mem_edgeSupport_posPartMatrix.mp (hEp hp)
    have hn : (i, j) ∉ En := fun h ↦ (lt_asymm hpos (mem_edgeSupport_negPartMatrix.mp (hEn h))).elim
    simp [hp, hn, max_eq_right (neg_nonpos.mpr hpos.le)]
  · by_cases hn : (i, j) ∈ En
    · simp [hp, hn, max_eq_right (mem_edgeSupport_negPartMatrix.mp (hEn hn)).le]
    · rcases le_total 0 (A i j) with h | h
      · simp [hp, hn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [hp, hn, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Negative Jordan part after independent edge erasures on `A⁺` and `A⁻`. -/
theorem negPartMatrix_eraseEdges_jordan [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {Ep En : Finset (ι × ι)}
    (hEp : Ep ⊆ edgeSupport (posPartMatrix A)) (hEn : En ⊆ edgeSupport (negPartMatrix A)) :
    negPartMatrix (eraseEdges (Ep : Set _) (posPartMatrix A) -
      eraseEdges (En : Set _) (negPartMatrix A)) = eraseEdges (En : Set _) (negPartMatrix A) := by
  ext i j; simp only [negPartMatrix_apply, posPartMatrix_apply, Matrix.sub_apply, eraseEdges_apply]
  by_cases hn : (i, j) ∈ En
  · have hneg : A i j < 0 := mem_edgeSupport_negPartMatrix.mp (hEn hn)
    have hp : (i, j) ∉ Ep := fun h ↦ (lt_asymm (mem_edgeSupport_posPartMatrix.mp (hEp h)) hneg).elim
    simp [hp, hn, max_eq_right hneg.le]
  · by_cases hp : (i, j) ∈ Ep
    · simp [hp, hn, max_eq_right (neg_nonpos.mpr (mem_edgeSupport_posPartMatrix.mp (hEp hp)).le)]
    · rcases le_total 0 (A i j) with h | h
      · simp [hp, hn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [hp, hn, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- Set of non-trivial sign disagreements `{e | A₁ e ≠ 0 ∧ A₂ e ≠ 0 ∧ sign(A₁ e) ≠ sign(A₂ e)}`. -/
def nontrivialSignDisagreements [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦
    A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0 ∧ realSign (A₁ e.1 e.2) ≠ realSign (A₂ e.1 e.2)

@[simp, grind =] theorem mem_nontrivialSignDisagreements [Fintype ι] {A₁ A₂ : Matrix ι ι ℝ}
    {e : ι × ι} : e ∈ nontrivialSignDisagreements A₁ A₂ ↔
      A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0 ∧ realSign (A₁ e.1 e.2) ≠ realSign (A₂ e.1 e.2) := by
  simp [nontrivialSignDisagreements]

/-- Symmetry of `nontrivialSignDisagreements`. -/
theorem nontrivialSignDisagreements_comm [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) :
    nontrivialSignDisagreements A₁ A₂ = nontrivialSignDisagreements A₂ A₁ := by
  ext; simp only [mem_nontrivialSignDisagreements, ne_comm]; tauto

/-- Set of trivial sign disagreements `{e | (A₁ e = 0 ∧ A₂ e ≠ 0) ∨ (A₁ e ≠ 0 ∧ A₂ e = 0)}`. -/
def trivialSignDisagreements [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦
    (A₁ e.1 e.2 = 0 ∧ A₂ e.1 e.2 ≠ 0) ∨ (A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 = 0)

@[simp, grind =] theorem mem_trivialSignDisagreements [Fintype ι] {A₁ A₂ : Matrix ι ι ℝ}
    {e : ι × ι} : e ∈ trivialSignDisagreements A₁ A₂ ↔
      (A₁ e.1 e.2 = 0 ∧ A₂ e.1 e.2 ≠ 0) ∨ (A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 = 0) := by
  simp [trivialSignDisagreements]

/-- Set of non-trivial sign agreements `{e | A₁ e ≠ 0 ∧ A₂ e ≠ 0 ∧ sign(A₁ e) = sign(A₂ e)}`. -/
def nontrivialSignAgreements [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦
    A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0 ∧ realSign (A₁ e.1 e.2) = realSign (A₂ e.1 e.2)

@[simp, grind =] theorem mem_nontrivialSignAgreements [Fintype ι] {A₁ A₂ : Matrix ι ι ℝ}
    {e : ι × ι} : e ∈ nontrivialSignAgreements A₁ A₂ ↔
      A₁ e.1 e.2 ≠ 0 ∧ A₂ e.1 e.2 ≠ 0 ∧ realSign (A₁ e.1 e.2) = realSign (A₂ e.1 e.2) := by
  simp [nontrivialSignAgreements]

/-- Set of trivial sign agreements `{e | A₁ e = 0 ∧ A₂ e = 0}`. -/
def trivialSignAgreements [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦ A₁ e.1 e.2 = 0 ∧ A₂ e.1 e.2 = 0

@[simp, grind =] theorem mem_trivialSignAgreements [Fintype ι] {A₁ A₂ : Matrix ι ι ℝ}
    {e : ι × ι} : e ∈ trivialSignAgreements A₁ A₂ ↔ A₁ e.1 e.2 = 0 ∧ A₂ e.1 e.2 = 0 := by
  simp [trivialSignAgreements]

/-- Membership in each of the four edge-comparison sets is equivalent to the corresponding value of
`classifyEdgePair`. -/
theorem mem_edgeComparison_iff_classify [Fintype ι] (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) :
    (e ∈ nontrivialSignDisagreements A₁ A₂ ↔
        classifyEdgePair (A₁ e.1 e.2) (A₂ e.1 e.2) = .nontrivialDisagreement) ∧
    (e ∈ trivialSignDisagreements A₁ A₂ ↔
        classifyEdgePair (A₁ e.1 e.2) (A₂ e.1 e.2) = .trivialDisagreement) ∧
    (e ∈ nontrivialSignAgreements A₁ A₂ ↔
        classifyEdgePair (A₁ e.1 e.2) (A₂ e.1 e.2) = .nontrivialAgreement) ∧
    (e ∈ trivialSignAgreements A₁ A₂ ↔
        classifyEdgePair (A₁ e.1 e.2) (A₂ e.1 e.2) = .trivialAgreement) := by
  rcases lt_trichotomy (A₁ e.1 e.2) 0 with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy (A₂ e.1 e.2) 0 with h₂ | h₂ | h₂
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, realSign_of_neg,
      h₁, h₂, h₁.ne, h₂.ne]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, h₁, h₂, h₁.ne]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, edgeSignOfReal_of_pos,
      realSign_of_neg, realSign_of_pos, h₁, h₂, h₁.ne, h₂.ne']; norm_num
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_neg, h₁, h₂, h₂.ne]
  · simp [classifyEdgePair, classifySignPair, h₁, h₂]
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, h₁, h₂, h₂.ne']
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, edgeSignOfReal_of_neg,
      realSign_of_pos, realSign_of_neg, h₁, h₂, h₁.ne', h₂.ne]; norm_num
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, h₁, h₂, h₁.ne']
  · simp [classifyEdgePair, classifySignPair, edgeSignOfReal_of_pos, realSign_of_pos,
      h₁, h₂, h₁.ne', h₂.ne']

/-- Non-trivial sign disagreement at `e` is equivalent to `A₁ e * A₂ e < 0`. -/
theorem mem_nontrivialSignDisagreements_iff_mul_neg [Fintype ι] {A₁ A₂ : Matrix ι ι ℝ}
    {e : ι × ι} : e ∈ nontrivialSignDisagreements A₁ A₂ ↔ A₁ e.1 e.2 * A₂ e.1 e.2 < 0 := by
  rw [(mem_edgeComparison_iff_classify A₁ A₂ e).1,
    (classifyEdgePair_regions_and_binaryClass _ _).2.1, mul_neg_iff]

/-- Symmetric-difference identity for `trivialSignDisagreements` and pairwise disjointness of the
four-category partition of `Finset.univ`. -/
theorem edgeComparison_partition [Fintype ι] [DecidableEq ι] (A₁ A₂ : Matrix ι ι ℝ) :
    trivialSignDisagreements A₁ A₂ = (edgeSupport A₁) ∆ (edgeSupport A₂) ∧
    edgeSupport (eraseEdges (trivialSignDisagreements A₁ A₂ : Set (ι × ι)) A₁) =
      edgeSupport A₁ ∩ edgeSupport A₂ ∧
    nontrivialSignDisagreements A₁ A₂ ∪ trivialSignDisagreements A₁ A₂ ∪
        nontrivialSignAgreements A₁ A₂ ∪ trivialSignAgreements A₁ A₂ = Finset.univ ∧
    Disjoint (nontrivialSignDisagreements A₁ A₂) (trivialSignDisagreements A₁ A₂) ∧
    Disjoint (nontrivialSignDisagreements A₁ A₂) (nontrivialSignAgreements A₁ A₂) ∧
    Disjoint (nontrivialSignAgreements A₁ A₂) (trivialSignAgreements A₁ A₂) := by
  refine ⟨by ext; simp [Finset.mem_symmDiff]; tauto, by ext; simp; tauto, ?_, ?_, ?_, ?_⟩
  · ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true,
      (mem_edgeComparison_iff_classify A₁ A₂ e).1, (mem_edgeComparison_iff_classify A₁ A₂ e).2.1,
      (mem_edgeComparison_iff_classify A₁ A₂ e).2.2.1,
      (mem_edgeComparison_iff_classify A₁ A₂ e).2.2.2]
    cases classifyEdgePair (A₁ e.1 e.2) (A₂ e.1 e.2) <;> simp
  · rw [Finset.disjoint_left]; intro e h₁ h₂
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).1] at h₁
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).2.1] at h₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · rw [Finset.disjoint_left]; intro e h₁ h₂
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).1] at h₁
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).2.2.1] at h₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · rw [Finset.disjoint_left]; intro e h₁ h₂
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).2.2.1] at h₁
    rw [(mem_edgeComparison_iff_classify A₁ A₂ e).2.2.2] at h₂
    exact absurd (h₁.symm.trans h₂) (by decide)

@[simp] theorem edgeSupport_eraseEdges [Fintype ι] [DecidableEq ι] (E : Finset (ι × ι))
    (A : Matrix ι ι ℝ) : edgeSupport (eraseEdges (E : Set (ι × ι)) A) = edgeSupport A \ E := by
  ext e; by_cases he : e ∈ E <;> simp [he]

variable [Fintype ι] [DecidableEq ι]

/-- Weak double penalization principle: erasing disjoint subsets of non-trivial sign disagreements
never increases network dissimilarity. -/
def SatisfiesWeakDPP (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
    Disjoint E₁ E₂ →
    D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂

@[simp, grind =] theorem satisfiesWeakDPP_iff {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesWeakDPP D ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
      Disjoint E₁ E₂ →
      D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂ := Iff.rfl

/-- Attainment of the finite minimum over disjoint subsets of non-trivial sign disagreements. -/
theorem weakDPP_min_attained (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) (A₁ A₂ : Matrix ι ι ℝ) :
    ∃ E₁ E₂ : Finset (ι × ι),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ ∧ E₂ ⊆ nontrivialSignDisagreements A₁ A₂ ∧
      Disjoint E₁ E₂ ∧
      IsLeast {x : ℝ | ∃ F₁ F₂ : Finset (ι × ι),
        F₁ ⊆ nontrivialSignDisagreements A₁ A₂ ∧ F₂ ⊆ nontrivialSignDisagreements A₁ A₂ ∧
        Disjoint F₁ F₂ ∧
        x = D (eraseEdges (F₁ : Set (ι × ι)) A₁) (eraseEdges (F₂ : Set (ι × ι)) A₂)}
        (D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)) := by
  let M := nontrivialSignDisagreements A₁ A₂
  let pairs := (M.powerset ×ˢ M.powerset).filter fun p ↦ Disjoint p.1 p.2
  obtain ⟨⟨E₁, E₂⟩, hp, hmin⟩ := Finset.exists_min_image pairs
    (fun p ↦ D (eraseEdges (p.1 : Set (ι × ι)) A₁) (eraseEdges (p.2 : Set (ι × ι)) A₂))
    ⟨(∅, ∅), by simp [pairs]⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  refine ⟨E₁, E₂, hp.1.1, hp.1.2, hp.2, ⟨E₁, E₂, hp.1.1, hp.1.2, hp.2, rfl⟩, ?_⟩
  rintro _ ⟨F₁, F₂, hF₁, hF₂, hdisj, rfl⟩
  exact hmin (F₁, F₂) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hF₁, Finset.mem_powerset.mpr hF₂⟩, hdisj⟩)

/-- Monotonicity principle for network dissimilarities: erasing trivial sign disagreements never
increases dissimilarity. -/
def IsMonotonicDissimilarity (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ → E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ →
    D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂

@[simp, grind =] theorem isMonotonicDissimilarity_iff {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    IsMonotonicDissimilarity D ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ → E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ →
      D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂ := Iff.rfl

/-- Unrestricted non-trivial sign-disagreement erasure clause (allowing overlapping `E₁` and
`E₂`). -/
def SatisfiesStrongDPPClause (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
    D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂

@[simp, grind =] theorem satisfiesStrongDPPClause_iff {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesStrongDPPClause D ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
      D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂ := Iff.rfl

/-- Strong double penalization principle: monotonicity combined with unrestricted non-trivial
sign-disagreement erasure monotonicity. -/
def SatisfiesStrongDPP (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  IsMonotonicDissimilarity D ∧ SatisfiesStrongDPPClause D

theorem satisfiesStrongDPP_def {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesStrongDPP D ↔ IsMonotonicDissimilarity D ∧ SatisfiesStrongDPPClause D := Iff.rfl

/-- Simultaneous monotonicity with respect to trivial sign disagreements on both positive and
negative Jordan parts. -/
def SatisfiesSimultaneousJordanMonotonicity (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁p E₂p E₁n E₂n : Finset (ι × ι)),
    E₁p ⊆ edgeSupport (posPartMatrix A₁) \ edgeSupport (posPartMatrix A₂) →
    E₂p ⊆ edgeSupport (posPartMatrix A₂) \ edgeSupport (posPartMatrix A₁) →
    E₁n ⊆ edgeSupport (negPartMatrix A₁) \ edgeSupport (negPartMatrix A₂) →
    E₂n ⊆ edgeSupport (negPartMatrix A₂) \ edgeSupport (negPartMatrix A₁) →
    D (eraseEdges (E₁p : Set (ι × ι)) (posPartMatrix A₁) -
        eraseEdges (E₁n : Set (ι × ι)) (negPartMatrix A₁))
      (eraseEdges (E₂p : Set (ι × ι)) (posPartMatrix A₂) -
        eraseEdges (E₂n : Set (ι × ι)) (negPartMatrix A₂)) ≤ D A₁ A₂

@[simp, grind =] theorem satisfiesSimultaneousJordanMonotonicity_iff
    {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesSimultaneousJordanMonotonicity D ↔
      ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁p E₂p E₁n E₂n : Finset (ι × ι)),
        E₁p ⊆ edgeSupport (posPartMatrix A₁) \ edgeSupport (posPartMatrix A₂) →
        E₂p ⊆ edgeSupport (posPartMatrix A₂) \ edgeSupport (posPartMatrix A₁) →
        E₁n ⊆ edgeSupport (negPartMatrix A₁) \ edgeSupport (negPartMatrix A₂) →
        E₂n ⊆ edgeSupport (negPartMatrix A₂) \ edgeSupport (negPartMatrix A₁) →
        D (eraseEdges (E₁p : Set (ι × ι)) (posPartMatrix A₁) -
            eraseEdges (E₁n : Set (ι × ι)) (negPartMatrix A₁))
          (eraseEdges (E₂p : Set (ι × ι)) (posPartMatrix A₂) -
            eraseEdges (E₂n : Set (ι × ι)) (negPartMatrix A₂)) ≤ D A₁ A₂ := Iff.rfl

/-- Monotonicity principle for network similarities: erasing trivial sign disagreements never
decreases similarity. -/
def IsMonotonicSimilarity (S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ → E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ →
    S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)

@[simp, grind =] theorem isMonotonicSimilarity_iff {S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    IsMonotonicSimilarity S ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ → E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ →
      S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) := Iff.rfl

/-- Weak double penalization principle for network similarities. -/
def SatisfiesWeakDPPSim (S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
    Disjoint E₁ E₂ →
    S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)

@[simp, grind =] theorem satisfiesWeakDPPSim_iff {S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesWeakDPPSim S ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
      Disjoint E₁ E₂ →
      S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) := Iff.rfl

/-- Strong double penalization principle for network similarities. -/
def SatisfiesStrongDPPSim (S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  IsMonotonicSimilarity S ∧
    ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
      S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)

theorem satisfiesStrongDPPSim_def {S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    SatisfiesStrongDPPSim S ↔ IsMonotonicSimilarity S ∧
      ∀ (A₁ A₂ : Matrix ι ι ℝ) (E₁ E₂ : Finset (ι × ι)),
        E₁ ⊆ nontrivialSignDisagreements A₁ A₂ → E₂ ⊆ nontrivialSignDisagreements A₁ A₂ →
        S A₁ A₂ ≤ S (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂) := Iff.rfl

/-- Sparsity-savviness for network similarities: erasing common non-trivial sign agreements never
increases similarity. -/
def IsSparsitySavvy (S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (E : Finset (ι × ι)),
    E ⊆ nontrivialSignAgreements A₁ A₂ →
    S (eraseEdges (E : Set (ι × ι)) A₁) (eraseEdges (E : Set (ι × ι)) A₂) ≤ S A₁ A₂

@[simp, grind =] theorem isSparsitySavvy_iff {S : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ} :
    IsSparsitySavvy S ↔ ∀ (A₁ A₂ : Matrix ι ι ℝ) (E : Finset (ι × ι)),
      E ⊆ nontrivialSignAgreements A₁ A₂ →
      S (eraseEdges (E : Set (ι × ι)) A₁) (eraseEdges (E : Set (ι × ι)) A₂) ≤ S A₁ A₂ := Iff.rfl

/-- Strictly antitone transformations exchange dissimilarity and similarity monotonicity and double
penalization principles. -/
theorem dpp_strictAnti_duality (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) {ψ : ℝ → ℝ}
    (hψ : StrictAnti ψ) :
    (IsMonotonicDissimilarity D ↔ IsMonotonicSimilarity fun A₁ A₂ ↦ ψ (D A₁ A₂)) ∧
    (SatisfiesWeakDPP D ↔ SatisfiesWeakDPPSim fun A₁ A₂ ↦ ψ (D A₁ A₂)) ∧
    (SatisfiesStrongDPP D ↔ SatisfiesStrongDPPSim fun A₁ A₂ ↦ ψ (D A₁ A₂)) := by
  simp only [IsMonotonicDissimilarity, IsMonotonicSimilarity, SatisfiesWeakDPP,
    SatisfiesWeakDPPSim, SatisfiesStrongDPP, SatisfiesStrongDPPClause, SatisfiesStrongDPPSim,
    hψ.le_iff_ge, and_self]

/-- Exact maximum characterizations of `IsMonotonicDissimilarity` and `SatisfiesStrongDPPClause`
at the unerased pair `(A₁, A₂)`. -/
theorem max_characterizations_iff (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) :
    (IsMonotonicDissimilarity D ↔
      ∀ A₁ A₂ : Matrix ι ι ℝ,
        IsGreatest {x : ℝ | ∃ E₁ E₂ : Finset (ι × ι),
          E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ ∧ E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ ∧
          x = D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)}
          (D A₁ A₂)) ∧
    (SatisfiesStrongDPPClause D ↔
      ∀ A₁ A₂ : Matrix ι ι ℝ,
        IsGreatest {x : ℝ | ∃ E₁ E₂ : Finset (ι × ι),
          E₁ ⊆ nontrivialSignDisagreements A₁ A₂ ∧ E₂ ⊆ nontrivialSignDisagreements A₁ A₂ ∧
          x = D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)}
          (D A₁ A₂)) :=
  ⟨⟨fun h A₁ A₂ ↦ ⟨⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, by simp⟩,
      by rintro _ ⟨E₁, E₂, h₁, h₂, rfl⟩; exact h A₁ A₂ E₁ E₂ h₁ h₂⟩,
    fun h A₁ A₂ E₁ E₂ h₁ h₂ ↦ (h A₁ A₂).2 ⟨E₁, E₂, h₁, h₂, rfl⟩⟩,
   ⟨fun h A₁ A₂ ↦ ⟨⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, by simp⟩,
      by rintro _ ⟨E₁, E₂, h₁, h₂, rfl⟩; exact h A₁ A₂ E₁ E₂ h₁ h₂⟩,
    fun h A₁ A₂ E₁ E₂ h₁ h₂ ↦ (h A₁ A₂).2 ⟨E₁, E₂, h₁, h₂, rfl⟩⟩⟩

/-- Monotonicity implies that full erasure of all trivial sign disagreements achieves the minimum
dissimilarity over all partial trivial-disagreement erasures. -/
theorem IsMonotonicDissimilarity.isLeast_fullErasure {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ}
    (hmono : IsMonotonicDissimilarity D) (A₁ A₂ : Matrix ι ι ℝ) :
    IsLeast {x : ℝ | ∃ E₁ E₂ : Finset (ι × ι),
      E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ ∧ E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ ∧
      x = D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)}
      (D (eraseEdges ((edgeSupport A₁ \ edgeSupport A₂ : Finset (ι × ι)) : Set (ι × ι)) A₁)
         (eraseEdges ((edgeSupport A₂ \ edgeSupport A₁ : Finset (ι × ι)) : Set (ι × ι)) A₂)) := by
  set F₁ := edgeSupport A₁ \ edgeSupport A₂; set F₂ := edgeSupport A₂ \ edgeSupport A₁
  refine ⟨⟨F₁, F₂, Finset.Subset.refl _, Finset.Subset.refl _, rfl⟩, ?_⟩
  rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩
  set B₁ := eraseEdges (E₁ : Set (ι × ι)) A₁; set B₂ := eraseEdges (E₂ : Set (ι × ι)) A₂
  have h1 : F₁ \ E₁ ⊆ edgeSupport B₁ \ edgeSupport B₂ := fun e he ↦ by
    simp only [F₁, Finset.mem_sdiff, edgeSupport_eraseEdges, B₁, B₂] at he ⊢
    exact ⟨⟨he.1.1, he.2⟩, fun h ↦ he.1.2 h.1⟩
  have h2 : F₂ \ E₂ ⊆ edgeSupport B₂ \ edgeSupport B₁ := fun e he ↦ by
    simp only [F₂, Finset.mem_sdiff, edgeSupport_eraseEdges, B₁, B₂] at he ⊢
    exact ⟨⟨he.1.1, he.2⟩, fun h ↦ he.1.2 h.1⟩
  have hstep := hmono B₁ B₂ (F₁ \ E₁) (F₂ \ E₂) h1 h2
  rwa [eraseEdges_sdiff_eraseEdges hE₁, eraseEdges_sdiff_eraseEdges hE₂] at hstep

private def fin2Row0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
private def fin2E00 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Strong double penalization is equivalent to the conjunction of monotonicity and weak double
penalization. -/
theorem satisfiesStrongDPP_iff_monotonic_and_weakDPP (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) :
    SatisfiesStrongDPP D ↔ IsMonotonicDissimilarity D ∧ SatisfiesWeakDPP D := by
  refine ⟨fun ⟨hm, hc⟩ ↦ ⟨hm, fun A₁ A₂ E₁ E₂ h₁ h₂ _ ↦ hc A₁ A₂ E₁ E₂ h₁ h₂⟩,
    fun ⟨hmono, hweak⟩ ↦ ⟨hmono, fun A₁ A₂ E₁ E₂ hE₁ hE₂ ↦ ?_⟩⟩
  have hw := hweak A₁ A₂ E₁ (E₂ \ E₁) hE₁ (Finset.sdiff_subset.trans hE₂) Finset.disjoint_sdiff
  set B₁ := eraseEdges (E₁ : Set (ι × ι)) A₁
  set B₂ := eraseEdges ((E₂ \ E₁ : Finset (ι × ι)) : Set (ι × ι)) A₂
  have hm := hmono B₁ B₂ ∅ (E₁ ∩ E₂) (Finset.empty_subset _) fun e he ↦ by
    rcases Finset.mem_inter.mp he with ⟨he₁, he₂⟩
    simp [B₁, B₂, he₁, (mem_nontrivialSignDisagreements.mp (hE₂ he₂)).2.1]
  have heq₂ : eraseEdges ((E₁ ∩ E₂ : Finset (ι × ι)) : Set (ι × ι)) B₂ =
      eraseEdges (E₂ : Set (ι × ι)) A₂ := by
    ext i j; by_cases h₁ : (i, j) ∈ E₁ <;> by_cases h₂ : (i, j) ∈ E₂ <;> simp [B₂, h₁, h₂]
  simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, heq₂] at hm; exact hm.trans hw

/-- Combined union-erasure characterization of `SatisfiesStrongDPP` over arbitrary subsets of
`(edgeSupport A₁ \ edgeSupport A₂) ∪ nontrivialSignDisagreements A₁ A₂` and its symmetric
counterpart. -/
theorem satisfiesStrongDPP_iff_union_erasure (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) :
    SatisfiesStrongDPP D ↔
      ∀ (A₁ A₂ : Matrix ι ι ℝ) (F₁ F₂ : Finset (ι × ι)),
        F₁ ⊆ (edgeSupport A₁ \ edgeSupport A₂) ∪ nontrivialSignDisagreements A₁ A₂ →
        F₂ ⊆ (edgeSupport A₂ \ edgeSupport A₁) ∪ nontrivialSignDisagreements A₁ A₂ →
        D (eraseEdges (F₁ : Set (ι × ι)) A₁) (eraseEdges (F₂ : Set (ι × ι)) A₂) ≤ D A₁ A₂ := by
  refine ⟨fun ⟨hmono, hcl⟩ A₁ A₂ F₁ F₂ hF₁ hF₂ ↦ ?_, fun hu ↦
    ⟨fun A₁ A₂ E₁ E₂ h₁ h₂ ↦
        hu A₁ A₂ E₁ E₂ (h₁.trans Finset.subset_union_left) (h₂.trans Finset.subset_union_left),
      fun A₁ A₂ E₁ E₂ h₁ h₂ ↦
        hu A₁ A₂ E₁ E₂ (h₁.trans Finset.subset_union_right) (h₂.trans Finset.subset_union_right)⟩⟩
  let N₁ := F₁ ∩ nontrivialSignDisagreements A₁ A₂; let N₂ := F₂ ∩ nontrivialSignDisagreements A₁ A₂
  let T₁ := F₁ ∩ (edgeSupport A₁ \ edgeSupport A₂); let T₂ := F₂ ∩ (edgeSupport A₂ \ edgeSupport A₁)
  have hstep₁ := hcl A₁ A₂ N₁ N₂ Finset.inter_subset_right Finset.inter_subset_right
  set B₁ := eraseEdges (N₁ : Set (ι × ι)) A₁; set B₂ := eraseEdges (N₂ : Set (ι × ι)) A₂
  have hstep₂ := hmono B₁ B₂ T₁ T₂
    (fun e he ↦ by
      rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2 with ⟨ha₁, ha₂⟩
      have hn : e ∉ N₁ := fun h ↦ ha₂
        (mem_edgeSupport.mpr (mem_nontrivialSignDisagreements.mp (Finset.mem_inter.mp h).2).2.1)
      simp [B₁, B₂, mem_edgeSupport.mp ha₁, mem_edgeSupport.not.mp ha₂, hn])
    (fun e he ↦ by
      rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2 with ⟨ha₂, ha₁⟩
      have hn : e ∉ N₂ := fun h ↦ ha₁
        (mem_edgeSupport.mpr (mem_nontrivialSignDisagreements.mp (Finset.mem_inter.mp h).2).1)
      simp [B₁, B₂, mem_edgeSupport.mp ha₂, mem_edgeSupport.not.mp ha₁, hn])
  have heq₁ : eraseEdges (T₁ : Set _) B₁ = eraseEdges (F₁ : Set _) A₁ := by
    ext i j; by_cases hF : (i, j) ∈ F₁
    · rcases Finset.mem_union.mp (hF₁ hF) with hT | hN
      · have : (i, j) ∈ T₁ := Finset.mem_inter.mpr ⟨hF, hT⟩; simp [B₁, hF, this]
      · have : (i, j) ∈ N₁ := Finset.mem_inter.mpr ⟨hF, hN⟩; simp [B₁, hF, this]
    · simp [B₁, T₁, N₁, hF]
  have heq₂ : eraseEdges (T₂ : Set _) B₂ = eraseEdges (F₂ : Set _) A₂ := by
    ext i j; by_cases hF : (i, j) ∈ F₂
    · rcases Finset.mem_union.mp (hF₂ hF) with hT | hN
      · have : (i, j) ∈ T₂ := Finset.mem_inter.mpr ⟨hF, hT⟩; simp [B₂, hF, this]
      · have : (i, j) ∈ N₂ := Finset.mem_inter.mpr ⟨hF, hN⟩; simp [B₂, hF, this]
    · simp [B₂, T₂, N₂, hF]
  rw [heq₁, heq₂] at hstep₂; exact hstep₂.trans hstep₁

private lemma jordan_sdiff_union_eq (A₁ A₂ : Matrix ι ι ℝ) :
    (edgeSupport (posPartMatrix A₁) \ edgeSupport (posPartMatrix A₂)) ∪
        (edgeSupport (negPartMatrix A₁) \ edgeSupport (negPartMatrix A₂)) =
      (edgeSupport A₁ \ edgeSupport A₂) ∪ nontrivialSignDisagreements A₁ A₂ := by
  ext e; simp only [Finset.mem_union, Finset.mem_sdiff, mem_edgeSupport,
    mem_nontrivialSignDisagreements_iff_mul_neg, mul_neg_iff]
  rcases lt_trichotomy (A₁ e.1 e.2) 0 with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy (A₂ e.1 e.2) 0 with h₂ | h₂ | h₂
  · simp [h₁, h₂, lt_asymm h₁, lt_asymm h₂, h₁.ne, h₂.ne]
  · simp [h₁, h₂, lt_asymm h₁, h₁.ne]
  · simp [h₁, h₂, lt_asymm h₁, lt_asymm h₂, h₁.ne, h₂.ne']
  · simp [h₁, h₂, lt_asymm h₂, h₂.ne]
  · simp [h₁, h₂]
  · simp [h₁, h₂, lt_asymm h₂, h₂.ne']
  · simp [h₁, h₂, lt_asymm h₁, lt_asymm h₂, h₁.ne', h₂.ne]
  · simp [h₁, h₂, lt_asymm h₁, h₁.ne']
  · simp [h₁, h₂, lt_asymm h₁, lt_asymm h₂, h₁.ne', h₂.ne']

private lemma eraseEdges_jordan_sub_eq_union {A : Matrix ι ι ℝ} {Ep En : Finset (ι × ι)}
    (hEp : Ep ⊆ edgeSupport (posPartMatrix A)) (hEn : En ⊆ edgeSupport (negPartMatrix A)) :
    eraseEdges (Ep : Set _) (posPartMatrix A) - eraseEdges (En : Set _) (negPartMatrix A) =
      eraseEdges ((Ep ∪ En : Finset _) : Set _) A := by
  ext i j; by_cases hp : (i, j) ∈ Ep
  · have hpos : 0 < A i j := mem_edgeSupport_posPartMatrix.mp (hEp hp)
    have hn : (i, j) ∉ En := fun h ↦ (lt_asymm hpos (mem_edgeSupport_negPartMatrix.mp (hEn h))).elim
    simp [hp, hn, max_eq_right (neg_nonpos.mpr hpos.le)]
  · by_cases hn : (i, j) ∈ En
    · simp [hp, hn, max_eq_right (mem_edgeSupport_negPartMatrix.mp (hEn hn)).le]
    · simp [hp, hn]

/-- Strong double penalization is equivalent to simultaneous monotonicity on both the positive and
negative Jordan parts. -/
theorem satisfiesStrongDPP_iff_simultaneousJordanMonotonicity
    (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) :
    SatisfiesStrongDPP D ↔ SatisfiesSimultaneousJordanMonotonicity D := by
  rw [satisfiesStrongDPP_iff_union_erasure]
  refine ⟨fun hu A₁ A₂ E₁p E₂p E₁n E₂n h₁p h₂p h₁n h₂n ↦ ?_, fun hjord A₁ A₂ F₁ F₂ hF₁ hF₂ ↦ ?_⟩
  · rw [eraseEdges_jordan_sub_eq_union (h₁p.trans Finset.sdiff_subset)
          (h₁n.trans Finset.sdiff_subset),
        eraseEdges_jordan_sub_eq_union (h₂p.trans Finset.sdiff_subset)
          (h₂n.trans Finset.sdiff_subset)]
    refine hu A₁ A₂ (E₁p ∪ E₁n) (E₂p ∪ E₂n) ?_ ?_
    · rw [← jordan_sdiff_union_eq]; exact Finset.union_subset_union h₁p h₁n
    · rw [nontrivialSignDisagreements_comm, ← jordan_sdiff_union_eq]
      exact Finset.union_subset_union h₂p h₂n
  · have hsub : ∀ {B₁ B₂ : Matrix ι ι ℝ} {F : Finset (ι × ι)},
        F ⊆ (edgeSupport B₁ \ edgeSupport B₂) ∪ nontrivialSignDisagreements B₁ B₂ →
        (F ∩ edgeSupport (posPartMatrix B₁) ⊆
          edgeSupport (posPartMatrix B₁) \ edgeSupport (posPartMatrix B₂)) ∧
        (F ∩ edgeSupport (negPartMatrix B₁) ⊆
          edgeSupport (negPartMatrix B₁) \ edgeSupport (negPartMatrix B₂)) ∧
        eraseEdges (((F ∩ edgeSupport (posPartMatrix B₁)) ∪
          (F ∩ edgeSupport (negPartMatrix B₁)) : Finset _) : Set _) B₁ =
          eraseEdges (F : Set _) B₁ := by
      intro B₁ B₂ F hF; rw [← jordan_sdiff_union_eq] at hF
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
      · rcases Finset.mem_inter.mp he with ⟨heF, hep⟩
        rcases Finset.mem_union.mp (hF heF) with hp | hn
        · exact hp
        · exact (Finset.disjoint_left.mp (disjoint_edgeSupport_pos_neg B₁) hep
            (Finset.mem_sdiff.mp hn).1).elim
      · rcases Finset.mem_inter.mp he with ⟨heF, hen⟩
        rcases Finset.mem_union.mp (hF heF) with hp | hn
        · exact (Finset.disjoint_left.mp (disjoint_edgeSupport_pos_neg B₁)
            (Finset.mem_sdiff.mp hp).1 hen).elim
        · exact hn
      · ext i j; by_cases hij : (i, j) ∈ F
        · have hm : (i, j) ∈ (F ∩ edgeSupport (posPartMatrix B₁)) ∪
              (F ∩ edgeSupport (negPartMatrix B₁)) := by
            rcases Finset.mem_union.mp (hF hij) with hp | hn
            · exact Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hij, (Finset.mem_sdiff.mp hp).1⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hij, (Finset.mem_sdiff.mp hn).1⟩)
          simp only [eraseEdges_apply, Finset.mem_coe, hm, hij, ↓reduceIte]
        · simp [hij]
    have hF₂' : F₂ ⊆ (edgeSupport A₂ \ edgeSupport A₁) ∪ nontrivialSignDisagreements A₂ A₁ := by
      rwa [nontrivialSignDisagreements_comm]
    obtain ⟨h₁p, h₁n, heq₁⟩ := hsub hF₁; obtain ⟨h₂p, h₂n, heq₂⟩ := hsub hF₂'
    have hstep := hjord A₁ A₂ (F₁ ∩ edgeSupport (posPartMatrix A₁))
      (F₂ ∩ edgeSupport (posPartMatrix A₂)) (F₁ ∩ edgeSupport (negPartMatrix A₁))
      (F₂ ∩ edgeSupport (negPartMatrix A₂)) h₁p h₂p h₁n h₂n
    rwa [eraseEdges_jordan_sub_eq_union Finset.inter_subset_right Finset.inter_subset_right,
      eraseEdges_jordan_sub_eq_union Finset.inter_subset_right Finset.inter_subset_right,
      heq₁, heq₂] at hstep

/-- Strong double penalization implies that erasing all non-trivial sign disagreements in both
arguments simultaneously achieves the minimum dissimilarity over all partial erasures of
non-trivial sign disagreements. -/
theorem SatisfiesStrongDPP.isLeast_fullDisagreementErasure {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ}
    (hdpp : SatisfiesStrongDPP D) (A₁ A₂ : Matrix ι ι ℝ) :
    IsLeast {x : ℝ | ∃ E₁ E₂ : Finset (ι × ι),
      E₁ ⊆ nontrivialSignDisagreements A₁ A₂ ∧ E₂ ⊆ nontrivialSignDisagreements A₁ A₂ ∧
      x = D (eraseEdges (E₁ : Set (ι × ι)) A₁) (eraseEdges (E₂ : Set (ι × ι)) A₂)}
      (D (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set (ι × ι)) A₁)
         (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set (ι × ι)) A₂)) := by
  have hunion := (satisfiesStrongDPP_iff_union_erasure D).mp hdpp
  set M := nontrivialSignDisagreements A₁ A₂
  refine ⟨⟨M, M, Finset.Subset.refl _, Finset.Subset.refl _, rfl⟩, ?_⟩
  rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩
  set B₁ := eraseEdges (E₁ : Set (ι × ι)) A₁; set B₂ := eraseEdges (E₂ : Set (ι × ι)) A₂
  have hstep := hunion B₁ B₂ (M \ E₁) (M \ E₂)
    (fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heM, heE₁⟩
      have hnt := mem_nontrivialSignDisagreements.mp heM
      by_cases heE₂ : e ∈ E₂
      · exact Finset.mem_union_left _ (by simp [B₁, B₂, heE₁, heE₂, hnt.1])
      · exact Finset.mem_union_right _ (by simp [B₁, B₂, heE₁, heE₂, hnt.1, hnt.2.1, hnt.2.2]))
    (fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heM, heE₂⟩
      have hnt := mem_nontrivialSignDisagreements.mp heM
      by_cases heE₁ : e ∈ E₁
      · exact Finset.mem_union_left _ (by simp [B₁, B₂, heE₁, heE₂, hnt.2.1])
      · exact Finset.mem_union_right _ (by simp [B₁, B₂, heE₁, heE₂, hnt.1, hnt.2.1, hnt.2.2]))
  rwa [eraseEdges_sdiff_eraseEdges hE₁, eraseEdges_sdiff_eraseEdges hE₂] at hstep

/-- Counterexamples on `Matrix (Fin 2) (Fin 2) ℝ` showing that: (1) attaining the minimum at full
trivial-disagreement erasure does not imply `IsMonotonicDissimilarity`, (2)
`SatisfiesStrongDPPClause` alone does not imply `IsMonotonicDissimilarity`, and (3) even under
`IsMonotonicDissimilarity`, attaining the minimum at full non-trivial-disagreement erasure implies
neither `SatisfiesWeakDPP` nor `SatisfiesStrongDPP`. -/
theorem claims1_2fn_4_counterexamples :
    (∃ D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      (∀ A₁ A₂, IsLeast {x : ℝ | ∃ E₁ E₂ : Finset (Fin 2 × Fin 2),
          E₁ ⊆ edgeSupport A₁ \ edgeSupport A₂ ∧ E₂ ⊆ edgeSupport A₂ \ edgeSupport A₁ ∧
          x = D (eraseEdges (E₁ : Set _) A₁) (eraseEdges (E₂ : Set _) A₂)}
        (D (eraseEdges ((edgeSupport A₁ \ edgeSupport A₂ : Finset _) : Set _) A₁)
           (eraseEdges ((edgeSupport A₂ \ edgeSupport A₁ : Finset _) : Set _) A₂))) ∧
      ¬ IsMonotonicDissimilarity D) ∧
    (∃ D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      SatisfiesStrongDPPClause D ∧ ¬ IsMonotonicDissimilarity D) ∧
    (∃ D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      IsMonotonicDissimilarity D ∧
      (∀ A₁ A₂, IsLeast {x : ℝ | ∃ E₁ E₂ : Finset (Fin 2 × Fin 2),
          E₁ ⊆ nontrivialSignDisagreements A₁ A₂ ∧ E₂ ⊆ nontrivialSignDisagreements A₁ A₂ ∧
          x = D (eraseEdges (E₁ : Set _) A₁) (eraseEdges (E₂ : Set _) A₂)}
        (D (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₁)
           (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₂))) ∧
      ¬ SatisfiesWeakDPP D ∧ ¬ SatisfiesStrongDPP D) := by
  let E₁ : Finset (Fin 2 × Fin 2) := {(0, 0)}
  refine ⟨?_, ?_, ?_⟩
  · let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A₁ A₂ ↦
      if (trivialSignDisagreements A₁ A₂).card = 1 then 2
      else if (trivialSignDisagreements A₁ A₂).card = 0 then 0 else 1
    refine ⟨D, fun A₁ A₂ ↦ ⟨⟨_, _, Finset.Subset.refl _, Finset.Subset.refl _, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨_, _, _, _, rfl⟩
      have hz : trivialSignDisagreements
          (eraseEdges ((edgeSupport A₁ \ edgeSupport A₂ : Finset _) : Set _) A₁)
          (eraseEdges ((edgeSupport A₂ \ edgeSupport A₁ : Finset _) : Set _) A₂) = ∅ := by
        ext e; by_cases h₁ : A₁ e.1 e.2 = 0 <;> by_cases h₂ : A₂ e.1 e.2 = 0 <;> simp [h₁, h₂]
      have h0 : D (eraseEdges ((edgeSupport A₁ \ edgeSupport A₂ : Finset _) : Set _) A₁)
          (eraseEdges ((edgeSupport A₂ \ edgeSupport A₁ : Finset _) : Set _) A₂) = 0 := by
        simp [D, hz]
      rw [h0]; dsimp only [D]; split_ifs <;> norm_num
    · intro hmono
      have hle := hmono fin2Row0 0 E₁ ∅
        (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [fin2Row0])
        (Finset.empty_subset _)
      have h2 : trivialSignDisagreements fin2Row0 0 = {(0, 0), (0, 1)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2Row0]
      have h1 : trivialSignDisagreements (eraseEdges (E₁ : Set _) fin2Row0) 0 = {(0, 1)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2Row0, E₁]
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, D, h2, h1] at hle; norm_num at hle
  · let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun A₁ A₂ ↦ -((trivialSignDisagreements A₁ A₂).card : ℝ)
    refine ⟨D, fun A₁ A₂ F₁ F₂ hF₁ hF₂ ↦ ?_, fun hmono ↦ ?_⟩
    · simp only [D, neg_le_neg_iff, Nat.cast_le]
      refine Finset.card_le_card fun e he ↦ ?_
      have he₁ : e ∉ F₁ := fun h ↦ by
        have hnt := mem_nontrivialSignDisagreements.mp (hF₁ h)
        rcases mem_trivialSignDisagreements.mp he with ⟨h0, _⟩ | ⟨_, h0⟩ <;> simp_all
      have he₂ : e ∉ F₂ := fun h ↦ by
        have hnt := mem_nontrivialSignDisagreements.mp (hF₂ h)
        rcases mem_trivialSignDisagreements.mp he with ⟨h0, _⟩ | ⟨_, h0⟩ <;> simp_all
      simpa [he₁, he₂] using he
    · have hle := hmono fin2E00 0 E₁ ∅
        (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [fin2E00])
        (Finset.empty_subset _)
      have h1 : trivialSignDisagreements fin2E00 0 = {(0, 0)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2E00]
      have h0 : trivialSignDisagreements (eraseEdges (E₁ : Set _) fin2E00) 0 = ∅ := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2E00, E₁]
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, D, h1, h0, Finset.card_singleton,
        Finset.card_empty] at hle; norm_num at hle
  · let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A₁ A₂ ↦
      if (nontrivialSignDisagreements A₁ A₂).card = 1 then 2
      else if (nontrivialSignDisagreements A₁ A₂).card = 0 then 0 else 1
    have hmono : IsMonotonicDissimilarity D := fun A₁ A₂ F₁ F₂ hF₁ hF₂ ↦ by
      have heq : nontrivialSignDisagreements (eraseEdges (F₁ : Set _) A₁)
          (eraseEdges (F₂ : Set _) A₂) = nontrivialSignDisagreements A₁ A₂ := by
        ext e; simp only [mem_nontrivialSignDisagreements, eraseEdges_apply]
        by_cases he₁ : e ∈ F₁
        · have h0 : A₂ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp (hF₁ he₁)).2
          simp [he₁, h0]
        · by_cases he₂ : e ∈ F₂
          · have h0 : A₁ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp (hF₂ he₂)).2
            simp [he₁, he₂, h0]
          · simp [he₁, he₂]
      simp [D, heq]
    have hnw : ¬ SatisfiesWeakDPP D := fun hweak ↦ by
      have hsub : E₁ ⊆ nontrivialSignDisagreements fin2Row0 (-fin2Row0) := fun e he ↦ by
        rcases Finset.mem_singleton.mp he with rfl
        simp [fin2Row0, realSign_of_pos zero_lt_one, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]
        norm_num
      have hle := hweak fin2Row0 (-fin2Row0) E₁ ∅ hsub (Finset.empty_subset _)
        (Finset.disjoint_empty_right E₁)
      have h2 : nontrivialSignDisagreements fin2Row0 (-fin2Row0) = {(0, 0), (0, 1)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [fin2Row0, realSign_of_pos zero_lt_one, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]
          <;> norm_num
      have h1 : nontrivialSignDisagreements (eraseEdges (E₁ : Set _) fin2Row0) (-fin2Row0) =
          {(0, 1)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [fin2Row0, E₁, realSign_of_pos zero_lt_one,
            realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, D, h2, h1] at hle; norm_num at hle
    refine ⟨D, hmono, fun A₁ A₂ ↦ ⟨⟨_, _, Finset.Subset.refl _, Finset.Subset.refl _, rfl⟩, ?_⟩,
      hnw, fun hs ↦ hnw ((satisfiesStrongDPP_iff_monotonic_and_weakDPP D).mp hs).2⟩
    rintro _ ⟨_, _, _, _, rfl⟩
    have he : nontrivialSignDisagreements
        (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₁)
        (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₂) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro e he
      have hm : e ∈ nontrivialSignDisagreements A₁ A₂ := by
        rw [mem_nontrivialSignDisagreements] at he ⊢
        by_cases h : e ∈ nontrivialSignDisagreements A₁ A₂
        · exact mem_nontrivialSignDisagreements.mp h
        · simpa [h] using he
      rw [mem_nontrivialSignDisagreements] at he; simp [hm] at he
    have h0 : D (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₁)
        (eraseEdges (nontrivialSignDisagreements A₁ A₂ : Set _) A₂) = 0 := by simp [D, he]
    rw [h0]; dsimp only [D]; split_ifs <;> norm_num

end EdgeErasureAndDPP

end

end Papers.arxiv_2210_09080
