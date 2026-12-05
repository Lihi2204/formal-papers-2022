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

public import Papers.arxiv_2209_11177.HardUSTCON
public import Papers.arxiv_2209_11177.IterableModel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Undirected Graph Coding in Iterable Critical Models (Section 6, Part IV)

Formalizes the polynomial-time graph coding `I_G` of an undirected `(G, r, s)` instance in a pure
critical model, together with the ill-formed and good-subinstance analyses from Section 6 and
Appendix `apx:iter` (`iter.tex:697–898`) of Antoine Amarilli, *"Uniform Reliability for Unbounded
Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`), proved solely under standard Lean axioms:

## Main definitions

* `CriticalModel.graphCoding`: polynomial-time coding `I_G` of an undirected `(G, r, s)` in a pure
  critical model `M` (**Definition 6.7**, `iter.tex:705–755`).
* `CriticalModel.IsGoodIter`, `CriticalModel.IsBadIter`: good and bad well-formed subinstances of
  `I_G` (`iter.tex:820–832`).

## Main results

* `CriticalModel.not_query_of_isIllFormedIter`: every ill-formed subinstance `J ⊆ I_G` violates `Q`
  (**Claim 6.8**, `iter.tex:763–817`).
* `CriticalModel.hasHom_nStepIteration_of_completeWalk`, `CriticalModel.query_of_isGoodIter`: every
  good well-formed subinstance receives a homomorphism from a `(2n + 1)`-step iteration and
  satisfies `Q` (**Claim 6.9**, `iter.tex:834–895`).
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM

section GraphCoding

variable {σ : Type} [DecidableEq σ]

/-! ### Definition 6.7: Coding `I_G` of an undirected `(G, r, s)` in `M` (`iter.tex:705–755`) -/

/-- Strict upper bound `K > a` for every vertex `a ∈ X.G.W`, used to encode edge pairs `(a, b)` in
polynomial bit-length as `a * K + b`. -/
@[expose]
def graphStride (X : ProbUSTCONInput) : ℕ :=
  (X.G.W.sort (· ≤ ·)).foldl max 0 + 1

private theorem lt_graphStride {X : ProbUSTCONInput} {a : ℕ} (ha : a ∈ X.G.W) :
    a < graphStride X := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc y)
      refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  have := (hfold (X.G.W.sort (· ≤ ·)) 0).2 a ((Finset.mem_sort _).mpr ha)
  dsimp [graphStride]; omega

theorem pair_stride_inj {X : ProbUSTCONInput} {e₁ e₂ : ℕ × ℕ}
    (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
    (heq : e₁.1 * graphStride X + e₁.2 = e₂.1 * graphStride X + e₂.2) : e₁ = e₂ := by
  set K := graphStride X
  have hb1 : e₁.2 < K := lt_graphStride (X.G.valid h1).2.1
  have hb2 : e₂.2 < K := lt_graphStride (X.G.valid h2).2.1
  have hK : 0 < K := by dsimp [K, graphStride]; omega
  have hfst : e₁.1 = e₂.1 := by
    have d1 : (e₁.2 + K * e₁.1) / K = e₁.1 := by
      rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hb1, zero_add]
    have d2 : (e₂.2 + K * e₂.1) / K = e₂.1 := by
      rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hb2, zero_add]
    rw [← d1, ← d2, show e₁.2 + K * e₁.1 = e₁.1 * K + e₁.2 by ring,
      show e₂.2 + K * e₂.1 = e₂.1 * K + e₂.2 by ring, heq]
  exact Prod.ext hfst (by rw [hfst] at heq; omega)

/-- Vertex constant `u_a` (`a ∈ V`), identifying `u_r = M.u` (`iter.tex:718–722`). -/
@[expose]
def CriticalModel.uVert {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput) (a : ℕ) : ℕ :=
  if a = X.r then M.u else freshBase M.I + 4 * a

/-- Edge midpoint constant `u_π` for `π = (a, b) ∈ E` (`iter.tex:727–732`). -/
@[expose]
def CriticalModel.uEdge {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : ℕ :=
  freshBase M.I + 4 * (e.1 * graphStride X + e.2) + 1

/-- Left-endpoint right constant `v_{π, a}` for `π = (a, b) ∈ E` (`iter.tex:727–732`). -/
@[expose]
def CriticalModel.vEdgeL {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : ℕ :=
  freshBase M.I + 4 * (e.1 * graphStride X + e.2) + 2

/-- Right-endpoint right constant `v_{π, b}` for `π = (a, b) ∈ E` (`iter.tex:727–732`). -/
@[expose]
def CriticalModel.vEdgeR {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : ℕ :=
  freshBase M.I + 4 * (e.1 * graphStride X + e.2) + 3

theorem CriticalModel.uVert_inj {Q : Query σ} (M : CriticalModel Q) {X : ProbUSTCONInput}
    {a₁ a₂ : ℕ} (h : M.uVert X a₁ = M.uVert X a₂) : a₁ = a₂ := by
  have hu : M.u < freshBase M.I :=
    (lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom)
  dsimp [uVert] at h; split_ifs at h <;> omega

theorem CriticalModel.uVert_eq_u_iff {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) (a : ℕ) : M.uVert X a = M.u ↔ a = X.r :=
  ⟨fun h ↦ M.uVert_inj (h.trans (by simp [uVert])), fun h ↦ by simp [uVert, h]⟩

theorem CriticalModel.uEdge_inj {Q : Query σ} (M : CriticalModel Q) {X : ProbUSTCONInput}
    {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
    (he : M.uEdge X e₁ = M.uEdge X e₂) : e₁ = e₂ :=
  pair_stride_inj h1 h2 (by dsimp [uEdge] at he; omega)

theorem CriticalModel.vEdgeL_inj {Q : Query σ} (M : CriticalModel Q) {X : ProbUSTCONInput}
    {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
    (he : M.vEdgeL X e₁ = M.vEdgeL X e₂) : e₁ = e₂ :=
  pair_stride_inj h1 h2 (by dsimp [vEdgeL] at he; omega)

theorem CriticalModel.vEdgeR_inj {Q : Query σ} (M : CriticalModel Q) {X : ProbUSTCONInput}
    {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ X.G.F) (h2 : e₂ ∈ X.G.F)
    (he : M.vEdgeR X e₁ = M.vEdgeR X e₂) : e₁ = e₂ :=
  pair_stride_inj h1 h2 (by dsimp [vEdgeR] at he; omega)

@[simp]
theorem CriticalModel.uEdge_ne_u {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : M.uEdge X e ≠ M.u := by
  have := lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom
  dsimp [uEdge]; omega

@[simp]
theorem CriticalModel.uEdge_ne_uVert {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) (a : ℕ) : M.uEdge X e ≠ M.uVert X a := by
  have := lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom
  dsimp [uEdge, uVert]; split_ifs <;> omega

@[simp]
theorem CriticalModel.vEdgeL_ne_v {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : M.vEdgeL X e ≠ M.v := by
  have := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
  dsimp [vEdgeL]; omega

@[simp]
theorem CriticalModel.vEdgeR_ne_v {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e : ℕ × ℕ) : M.vEdgeR X e ≠ M.v := by
  have := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
  dsimp [vEdgeR]; omega

@[simp]
theorem CriticalModel.vEdgeL_ne_vEdgeR {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (e e' : ℕ × ℕ) : M.vEdgeL X e ≠ M.vEdgeR X e' := by
  dsimp [vEdgeL, vEdgeR]; omega

/-- `PureBipSpec` for **Definition 6.7** (`iter.tex:705–735`): coding of `X = (G, r, s)` in `M`. -/
@[expose, simps]
def CriticalModel.graphCodingSpec {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) : PureBipSpec M where
  U := X.G.W.image (M.uVert X) ∪ X.G.F.image (M.uEdge X)
  V := insert M.v (X.G.F.image (M.vEdgeL X) ∪ X.G.F.image (M.vEdgeR X))
  E := insert (M.uVert X X.s, M.v)
    (X.G.F.biUnion fun e ↦
      {(M.uVert X e.1, M.vEdgeL X e), (M.uEdge X e, M.vEdgeL X e),
       (M.uEdge X e, M.vEdgeR X e), (M.uVert X e.2, M.vEdgeR X e)})
  L a := if a = M.u then leftCopyElems M.I M.u M.v else M.satT
  R b := if b = M.v then rightCopyElems M.I M.u M.v else M.satW
  disj_UV := by
    have hu : M.u < freshBase M.I :=
      (lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom)
    have hv : M.v < freshBase M.I :=
      (lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom)
    have huv := M.uv_ne
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with ⟨a, _, rfl⟩ | ⟨e₁, _, rfl⟩ <;>
      rcases hy with heq | (⟨e₂, _, heq⟩ | ⟨e₂, _, heq⟩) <;>
      dsimp [uVert, uEdge, vEdgeL, vEdgeR] at heq <;>
      (try split_ifs at heq) <;> omega
  U_fresh a ha hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have hlt : a < freshBase M.I := (lt_freshBase_of_mem_dom h1)
    rcases Finset.mem_union.mp ha with hW | hF
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hW
      dsimp [uVert] at hlt h2
      split_ifs at hlt h2 <;> [exact h2 (by simp); omega]
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hF
      dsimp [uEdge] at hlt; omega
  V_fresh b hb hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have hlt : b < freshBase M.I := (lt_freshBase_of_mem_dom h1)
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact h2 (by simp)
    · rcases Finset.mem_union.mp hb' with hL | hR
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL; dsimp [vEdgeL] at hlt; omega
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hR; dsimp [vEdgeR] at hlt; omega
  E_sub {p} hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ X.s_mem),
        Finset.mem_insert_self _ _⟩
    · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp'
      obtain ⟨he1, he2, _⟩ := X.G.valid he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
      rcases hpe with rfl | rfl | rfl | rfl
      · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he1),
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
      · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he2),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  L_sub {a} _ := by split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]
  R_sub {b} _ := by split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]

/-- Supplementary base facts of `I_G` (`iter.tex:745–748`). -/
@[expose]
def CriticalModel.iterSuppFacts {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) : DBInstance σ :=
  (leftCopyElems M.I M.u M.v).biUnion (fun t ↦ instantiateEdgeType M.edgeSig M.u t) ∪
  instantiateEdgeType M.edgeSig (M.uVert X X.s) M.v ∪
  (rightCopyElems M.I M.u M.v).biUnion (fun w ↦ instantiateEdgeType M.edgeSig w M.v)

/-- Vertex facts of `a ∈ V \ {r}` in `I_G` (`iter.tex:749–750`). -/
@[expose]
def CriticalModel.iterVertexFacts {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) (a : ℕ) : DBInstance σ :=
  M.satT.biUnion fun t ↦ instantiateEdgeType M.edgeSig (M.uVert X a) t

/-- Edge facts of `e = (a, b) ∈ E` in `I_G` (`iter.tex:751–755`). -/
@[expose]
def CriticalModel.iterEdgeFacts {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) (e : ℕ × ℕ) : DBInstance σ :=
  instantiateEdgeType M.edgeSig (M.uVert X e.1) (M.vEdgeL X e) ∪
  instantiateEdgeType M.edgeSig (M.uEdge X e) (M.vEdgeL X e) ∪
  instantiateEdgeType M.edgeSig (M.uEdge X e) (M.vEdgeR X e) ∪
  instantiateEdgeType M.edgeSig (M.uVert X e.2) (M.vEdgeR X e) ∪
  M.satT.biUnion (fun t ↦ instantiateEdgeType M.edgeSig (M.uEdge X e) t) ∪
  M.satW.biUnion (fun w ↦ instantiateEdgeType M.edgeSig w (M.vEdgeL X e)) ∪
  M.satW.biUnion (fun w ↦ instantiateEdgeType M.edgeSig w (M.vEdgeR X e))

theorem CriticalModel.mem_iterEdgeFacts {Q : Query σ} {M : CriticalModel Q}
    {X : ProbUSTCONInput} {e : ℕ × ℕ} {F : Fact σ} :
    F ∈ M.iterEdgeFacts X e ↔
      (((((F ∈ instantiateEdgeType M.edgeSig (M.uVert X e.1) (M.vEdgeL X e) ∨
           F ∈ instantiateEdgeType M.edgeSig (M.uEdge X e) (M.vEdgeL X e)) ∨
          F ∈ instantiateEdgeType M.edgeSig (M.uEdge X e) (M.vEdgeR X e)) ∨
         F ∈ instantiateEdgeType M.edgeSig (M.uVert X e.2) (M.vEdgeR X e)) ∨
        ∃ t ∈ M.satT, F ∈ instantiateEdgeType M.edgeSig (M.uEdge X e) t) ∨
       ∃ w ∈ M.satW, F ∈ instantiateEdgeType M.edgeSig w (M.vEdgeL X e)) ∨
      ∃ w ∈ M.satW, F ∈ instantiateEdgeType M.edgeSig w (M.vEdgeR X e) := by
  simp only [iterEdgeFacts, Finset.mem_union, Finset.mem_biUnion]

/-- Fixed (mandatory) facts of `I_G`: base facts plus supplementary base facts
(`iter.tex:758–760`). -/
@[expose]
def CriticalModel.iterFixedFacts {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) : DBInstance σ :=
  M.pureBase ∪ M.iterSuppFacts X

/-- Active (probabilistic) facts of `I_G`: all vertex facts (`a ∈ V \ {r}`) and edge facts
(`e ∈ E`). -/
@[expose]
def CriticalModel.iterActiveFacts {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) : DBInstance σ :=
  (X.G.W.erase X.r).biUnion (M.iterVertexFacts X) ∪ X.G.F.biUnion (M.iterEdgeFacts X)

/-- **Definition 6.7** (`iter.tex:705–755`): the **coding** `I_G` of an undirected `(G, r, s)` in a
pure critical model `M`. -/
@[expose]
def CriticalModel.graphCoding {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) : DBInstance σ :=
  (M.graphCodingSpec X).inst

theorem CriticalModel.graphCoding_eq_partition {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) :
    M.graphCoding X = M.iterFixedFacts X ∪ M.iterActiveFacts X := by
  have hu : M.u < freshBase M.I :=
    (lt_freshBase_of_mem_dom M.tight.1.1.fst_mem_dom)
  have hv : M.v < freshBase M.I :=
    (lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom)
  have huE_ne (e : ℕ × ℕ) : M.uEdge X e ≠ M.u := by dsimp [uEdge]; omega
  have hvL_ne (e : ℕ × ℕ) : M.vEdgeL X e ≠ M.v := by dsimp [vEdgeL]; omega
  have hvR_ne (e : ℕ × ℕ) : M.vEdgeR X e ≠ M.v := by dsimp [vEdgeR]; omega
  ext F
  simp only [graphCoding, PureBipSpec.mem_inst, PureBipSpec.mem_allEdges, graphCodingSpec_U,
    graphCodingSpec_V, graphCodingSpec_E, graphCodingSpec_L, graphCodingSpec_R, iterFixedFacts,
    iterSuppFacts, iterActiveFacts, iterVertexFacts, iterEdgeFacts, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (hb | ⟨p, ((rfl | ⟨e, he, rfl | rfl | rfl | rfl⟩) |
        ⟨_, (⟨a, ha, rfl⟩ | ⟨e, he, rfl⟩), t, ht, rfl⟩) |
        ⟨_, (rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩), w, hw, rfl⟩, hFp⟩)
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (Or.inl (Or.inr hFp)))
    · exact Or.inr (Or.inr ⟨e, he, by tauto⟩)
    · exact Or.inr (Or.inr ⟨e, he, by tauto⟩)
    · exact Or.inr (Or.inr ⟨e, he, by tauto⟩)
    · exact Or.inr (Or.inr ⟨e, he, by tauto⟩)
    · by_cases har : a = X.r
      · subst har; simp only [uVert, ↓reduceIte] at ht hFp
        exact Or.inl (Or.inr (Or.inl (Or.inl ⟨t, ht, hFp⟩)))
      · simp only [ite_eq_right ((M.uVert_eq_u_iff X a).not.mpr har)] at ht
        exact Or.inr (Or.inl ⟨a, ⟨har, ha⟩, t, ht, hFp⟩)
    · simp only [ite_eq_right (huE_ne e)] at ht
      exact Or.inr (Or.inr ⟨e, he, Or.inl (Or.inl (Or.inr ⟨t, ht, hFp⟩))⟩)
    · simp only [↓reduceIte] at hw
      exact Or.inl (Or.inr (Or.inr ⟨w, hw, hFp⟩))
    · simp only [ite_eq_right (hvL_ne e)] at hw
      exact Or.inr (Or.inr ⟨e, he, Or.inl (Or.inr ⟨w, hw, hFp⟩)⟩)
    · simp only [ite_eq_right (hvR_ne e)] at hw
      exact Or.inr (Or.inr ⟨e, he, Or.inr ⟨w, hw, hFp⟩⟩)
  · rintro ((hb | ((⟨t, ht, hFp⟩ | hFp) | ⟨w, hw, hFp⟩)) |
        (⟨a, ⟨har, ha⟩, t, ht, hFp⟩ | ⟨e, he, hFe⟩))
    · exact Or.inl hb
    · exact Or.inr ⟨(M.u, t), Or.inl (Or.inr ⟨M.u, Or.inl ⟨X.r, X.r_mem, by simp [uVert]⟩,
        t, by simp [ht], rfl⟩), hFp⟩
    · exact Or.inr ⟨(M.uVert X X.s, M.v), Or.inl (Or.inl (Or.inl rfl)), hFp⟩
    · exact Or.inr ⟨(w, M.v), Or.inr ⟨M.v, Or.inl rfl, w, by simp [hw], rfl⟩, hFp⟩
    · exact Or.inr ⟨(M.uVert X a, t), Or.inl (Or.inr ⟨M.uVert X a, Or.inl ⟨a, ha, rfl⟩,
        t, by simp [(M.uVert_eq_u_iff X a).not.mpr har, ht], rfl⟩), hFp⟩
    · rcases hFe with (((((h1 | h2) | h3) | h4) | ⟨t, ht, h5⟩) | ⟨w, hw, h6⟩) | ⟨w, hw, h7⟩
      · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨e, he, Or.inl rfl⟩)), h1⟩
      · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr (Or.inl rfl)⟩)), h2⟩
      · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr (Or.inr (Or.inl rfl))⟩)), h3⟩
      · exact Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr (Or.inr (Or.inr rfl))⟩)), h4⟩
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨M.uEdge X e, Or.inr ⟨e, he, rfl⟩,
          t, by simp [huE_ne e, ht], rfl⟩), h5⟩
      · exact Or.inr ⟨_, Or.inr ⟨M.vEdgeL X e, Or.inr (Or.inl ⟨e, he, rfl⟩),
          w, by simp [hvL_ne e, hw], rfl⟩, h6⟩
      · exact Or.inr ⟨_, Or.inr ⟨M.vEdgeR X e, Or.inr (Or.inr ⟨e, he, rfl⟩),
          w, by simp [hvR_ne e, hw], rfl⟩, h7⟩

/-- Disjointness and uniform block cardinalities of the 4-way partition of `I_G`. -/
theorem CriticalModel.graphCoding_disjoint_cards {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) (X : ProbUSTCONInput) :
    let Θ := Q.criticalWeight
    let kV := Θ * (M.tau - 1)
    let kE := Θ * (4 + (M.tau - 1) + 2 * (M.omega - 1))
    Disjoint (M.iterFixedFacts X) (M.iterActiveFacts X) ∧
    Disjoint ((X.G.W.erase X.r).biUnion (M.iterVertexFacts X))
      (X.G.F.biUnion (M.iterEdgeFacts X)) ∧
    (∀ a₁ ∈ X.G.W.erase X.r, ∀ a₂ ∈ X.G.W.erase X.r, a₁ ≠ a₂ →
      Disjoint (M.iterVertexFacts X a₁) (M.iterVertexFacts X a₂)) ∧
    (∀ e₁ ∈ X.G.F, ∀ e₂ ∈ X.G.F, e₁ ≠ e₂ →
      Disjoint (M.iterEdgeFacts X e₁) (M.iterEdgeFacts X e₂)) ∧
    (∀ a ∈ X.G.W.erase X.r, (M.iterVertexFacts X a).card = kV) ∧
    (∀ e ∈ X.G.F, (M.iterEdgeFacts X e).card = kE) ∧
    (M.iterActiveFacts X).card = (X.G.W.card - 1) * kV + X.G.F.card * kE := by
  intro Θ kV kE
  set B := freshBase M.I
  have hdom_lt {z : ℕ} (hz : z ∈ dom M.I) : z < B := (lt_freshBase_of_mem_dom hz)
  have hu : M.u < B := hdom_lt M.tight.1.1.fst_mem_dom
  have hv : M.v < B := hdom_lt M.tight.1.1.snd_mem_dom
  have ht_lt {t : ℕ} (ht : t ∈ leftCopyElems M.I M.u M.v) : t < B :=
    hdom_lt (Finset.mem_filter.mp ht).1
  have hw_lt {w : ℕ} (hw : w ∈ rightCopyElems M.I M.u M.v) : w < B :=
    hdom_lt (Finset.mem_filter.mp hw).1
  -- Every edge fact of `e` uses a constant `z ≥ B` with `(z - B) % 4 ∈ {1, 2, 3}` and
  -- `(z - B) / 4 = e.1 * graphStride X + e.2`.
  have hedge_tag {e : ℕ × ℕ} {F : Fact σ} (hF : F ∈ M.iterEdgeFacts X e) :
      ∃ z, F.Uses z ∧ B ≤ z ∧ (z - B) % 4 ≠ 0 ∧ (z - B) / 4 = e.1 * graphStride X + e.2 := by
    simp only [iterEdgeFacts, Finset.mem_union, Finset.mem_biUnion] at hF
    rcases hF with (((((h1 | h2) | h3) | h4) | ⟨t, _, h5⟩) | ⟨w, _, h6⟩) | ⟨w, _, h7⟩
    · exact ⟨M.vEdgeL X e, (mem_instantiateEdgeType_uses h1 _).mpr (Or.inr rfl),
        by dsimp [vEdgeL]; omega, by dsimp [vEdgeL]; omega, by dsimp [vEdgeL]; omega⟩
    · exact ⟨M.uEdge X e, (mem_instantiateEdgeType_uses h2 _).mpr (Or.inl rfl),
        by dsimp [uEdge]; omega, by dsimp [uEdge]; omega, by dsimp [uEdge]; omega⟩
    · exact ⟨M.uEdge X e, (mem_instantiateEdgeType_uses h3 _).mpr (Or.inl rfl),
        by dsimp [uEdge]; omega, by dsimp [uEdge]; omega, by dsimp [uEdge]; omega⟩
    · exact ⟨M.vEdgeR X e, (mem_instantiateEdgeType_uses h4 _).mpr (Or.inr rfl),
        by dsimp [vEdgeR]; omega, by dsimp [vEdgeR]; omega, by dsimp [vEdgeR]; omega⟩
    · exact ⟨M.uEdge X e, (mem_instantiateEdgeType_uses h5 _).mpr (Or.inl rfl),
        by dsimp [uEdge]; omega, by dsimp [uEdge]; omega, by dsimp [uEdge]; omega⟩
    · exact ⟨M.vEdgeL X e, (mem_instantiateEdgeType_uses h6 _).mpr (Or.inr rfl),
        by dsimp [vEdgeL]; omega, by dsimp [vEdgeL]; omega, by dsimp [vEdgeL]; omega⟩
    · exact ⟨M.vEdgeR X e, (mem_instantiateEdgeType_uses h7 _).mpr (Or.inr rfl),
        by dsimp [vEdgeR]; omega, by dsimp [vEdgeR]; omega, by dsimp [vEdgeR]; omega⟩
  have hfixed_notag {F : Fact σ} (hF : F ∈ M.iterFixedFacts X) {z : ℕ} (hz : F.Uses z)
      (hge : B ≤ z) : z = B + 4 * X.s ∧ F.Uses M.v := by
    simp only [iterFixedFacts, iterSuppFacts, Finset.mem_union, Finset.mem_biUnion] at hF
    rcases hF with hb | ((⟨t, ht, h1⟩ | h2) | ⟨w, hw, h3⟩)
    · exact absurd (hdom_lt (mem_dom.mpr ⟨F, (Finset.mem_filter.mp hb).1, hz⟩)) (by omega)
    · have := ht_lt ht; have := (mem_instantiateEdgeType_uses h1 z).mp hz; omega
    · have hsr : X.s ≠ X.r := X.rs_ne.symm
      simp only [uVert, ite_eq_right hsr] at h2
      rcases (mem_instantiateEdgeType_uses h2 z).mp hz with rfl | rfl
      · exact ⟨rfl, (mem_instantiateEdgeType_uses h2 M.v).mpr (Or.inr rfl)⟩
      · omega
    · have := hw_lt hw; have := (mem_instantiateEdgeType_uses h3 z).mp hz; omega
  have hvert_tag {a : ℕ} (har : a ≠ X.r) {F : Fact σ} (hF : F ∈ M.iterVertexFacts X a) :
      F.Uses (B + 4 * a) ∧ ¬ F.Uses M.v ∧ ∀ z, F.Uses z → B ≤ z → z = B + 4 * a := by
    obtain ⟨t, ht, hFt⟩ := Finset.mem_biUnion.mp hF
    have htL := Finset.filter_subset _ _ ht
    have htv : t ≠ M.v := (Finset.mem_filter.mp htL).2.1
    have htl := ht_lt htL
    simp only [uVert, ite_eq_right har] at hFt
    refine ⟨(mem_instantiateEdgeType_uses hFt _).mpr (Or.inl rfl), fun hv' ↦ ?_,
      fun z hz hge ↦ ?_⟩
    · rcases (mem_instantiateEdgeType_uses hFt M.v).mp hv' with h | h <;> [omega; exact htv h.symm]
    · rcases (mem_instantiateEdgeType_uses hFt z).mp hz with rfl | rfl <;> [rfl; omega]
  have hd_FA : Disjoint (M.iterFixedFacts X) (M.iterActiveFacts X) :=
    Finset.disjoint_left.mpr fun F hFix hAct ↦ by
      rcases Finset.mem_union.mp hAct with hV | hE
      · obtain ⟨a, ha, hFa⟩ := Finset.mem_biUnion.mp hV
        obtain ⟨h1, hnv, _⟩ := hvert_tag (Finset.mem_erase.mp ha).1 hFa
        exact hnv (hfixed_notag hFix h1 (by omega)).2
      · obtain ⟨e, _, hFe⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨z, hz, hge, hmod, _⟩ := hedge_tag hFe
        have := (hfixed_notag hFix hz hge).1; omega
  have hd_VE : Disjoint ((X.G.W.erase X.r).biUnion (M.iterVertexFacts X))
      (X.G.F.biUnion (M.iterEdgeFacts X)) :=
    Finset.disjoint_left.mpr fun F hV hE ↦ by
      obtain ⟨a, ha, hFa⟩ := Finset.mem_biUnion.mp hV
      obtain ⟨e, _, hFe⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨z, hz, hge, hmod, _⟩ := hedge_tag hFe
      have := (hvert_tag (Finset.mem_erase.mp ha).1 hFa).2.2 z hz hge; omega
  have hd_VV : ∀ a₁ ∈ X.G.W.erase X.r, ∀ a₂ ∈ X.G.W.erase X.r, a₁ ≠ a₂ →
      Disjoint (M.iterVertexFacts X a₁) (M.iterVertexFacts X a₂) := fun a₁ h1 a₂ h2 hne ↦
    Finset.disjoint_left.mpr fun F hF1 hF2 ↦ by
      have ha1 := (hvert_tag (Finset.mem_erase.mp h1).1 hF1).1
      have heq := (hvert_tag (Finset.mem_erase.mp h2).1 hF2).2.2 _ ha1 (by omega)
      omega
  have hd_EE : ∀ e₁ ∈ X.G.F, ∀ e₂ ∈ X.G.F, e₁ ≠ e₂ →
      Disjoint (M.iterEdgeFacts X e₁) (M.iterEdgeFacts X e₂) := fun e₁ h1 e₂ h2 hne ↦
    Finset.disjoint_left.mpr fun F hF1 hF2 ↦ hne (pair_stride_inj h1 h2 (by
      -- Every fact in `iterEdgeFacts X e` has all its `≥ B` non-`0 mod 4` constants dividing to
      -- `e`.
      obtain ⟨z, hz, hge, hmod, hdiv1⟩ := hedge_tag hF1
      have hdiv2 : (z - B) / 4 = e₂.1 * graphStride X + e₂.2 := by
        simp only [iterEdgeFacts, Finset.mem_union, Finset.mem_biUnion] at hF2
        have hnv : ∀ a, M.uVert X a = z → False := fun a r ↦ by
          dsimp [uVert] at r; split_ifs at r <;> omega
        rcases hF2 with (((((g1 | g2) | g3) | g4) | ⟨t, ht, g5⟩) | ⟨w, hw, g6⟩) | ⟨w, hw, g7⟩
        · rcases (mem_instantiateEdgeType_uses g1 z).mp hz with rfl | rfl
          · exact (hnv _ rfl).elim
          · dsimp [vEdgeL]; omega
        · rcases (mem_instantiateEdgeType_uses g2 z).mp hz with rfl | rfl <;>
            [dsimp [uEdge]; dsimp [vEdgeL]] <;> omega
        · rcases (mem_instantiateEdgeType_uses g3 z).mp hz with rfl | rfl <;>
            [dsimp [uEdge]; dsimp [vEdgeR]] <;> omega
        · rcases (mem_instantiateEdgeType_uses g4 z).mp hz with rfl | rfl
          · exact (hnv _ rfl).elim
          · dsimp [vEdgeR]; omega
        · rcases (mem_instantiateEdgeType_uses g5 z).mp hz with rfl | rfl
          · dsimp [uEdge]; omega
          · have := ht_lt (Finset.filter_subset _ _ ht); omega
        · rcases (mem_instantiateEdgeType_uses g6 z).mp hz with rfl | rfl
          · have := hw_lt (Finset.filter_subset _ _ hw); omega
          · dsimp [vEdgeL]; omega
        · rcases (mem_instantiateEdgeType_uses g7 z).mp hz with rfl | rfl
          · have := hw_lt (Finset.filter_subset _ _ hw); omega
          · dsimp [vEdgeR]; omega
      exact hdiv1.symm.trans hdiv2))
  have hdisj_inst {x₁ y₁ x₂ y₂ : ℕ} (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂)
      (hnp : ¬ (x₁ = x₂ ∧ y₁ = y₂) ∧ ¬ (x₁ = y₂ ∧ y₁ = x₂)) :
      Disjoint (instantiateEdgeType M.edgeSig x₁ y₁) (instantiateEdgeType M.edgeSig x₂ y₂) :=
    Finset.disjoint_left.mpr fun F hF1 hF2 ↦ by
      have a1 := (mem_instantiateEdgeType_uses hF2 x₁).mp
        ((mem_instantiateEdgeType_uses hF1 x₁).mpr (Or.inl rfl))
      have b1 := (mem_instantiateEdgeType_uses hF2 y₁).mp
        ((mem_instantiateEdgeType_uses hF1 y₁).mpr (Or.inr rfl))
      omega
  have hcard_inst {x y : ℕ} (hxy : x ≠ y) : (instantiateEdgeType M.edgeSig x y).card = Θ := by
    rw [card_instantiateEdgeType hxy, M.card_edgeSig]
  obtain ⟨_, _, _, _, hsatT_c⟩ := M.tElem_mem hξ
  obtain ⟨_, _, _, _, hsatW_c⟩ := M.wElem_mem hξ
  have hcV : ∀ a ∈ X.G.W.erase X.r, (M.iterVertexFacts X a).card = kV := fun a ha ↦ by
    have har := (Finset.mem_erase.mp ha).1
    have hge_a : B ≤ M.uVert X a := by simp [uVert, har, B]
    rw [iterVertexFacts, Finset.card_biUnion fun t₁ h1 t₂ h2 hne ↦ by
      have l1 := ht_lt (Finset.filter_subset _ _ h1)
      have l2 := ht_lt (Finset.filter_subset _ _ h2)
      exact hdisj_inst (by omega) (by omega) (by omega)]
    rw [Finset.sum_const_nat fun t ht ↦ by
      have := ht_lt (Finset.filter_subset _ _ ht); exact hcard_inst (by omega)]
    rw [hsatT_c]; dsimp [kV]; ring
  have hcE : ∀ e ∈ X.G.F, (M.iterEdgeFacts X e).card = kE := fun e _ ↦ by
    set u₁ := M.uVert X e.1; set u₂ := M.uVert X e.2
    set ue := M.uEdge X e; set vl := M.vEdgeL X e; set vr := M.vEdgeR X e
    have hsep : u₁ ≠ ue ∧ u₁ ≠ vl ∧ u₁ ≠ vr ∧ u₂ ≠ ue ∧ u₂ ≠ vl ∧ u₂ ≠ vr ∧
        ue ≠ vl ∧ ue ≠ vr ∧ vl ≠ vr ∧ B < ue ∧ B < vl ∧ B < vr := by
      dsimp [u₁, u₂, ue, vl, vr, uVert, uEdge, vEdgeL, vEdgeR]
      split_ifs <;> omega
    let P : Finset (ℕ × ℕ) :=
      {(u₁, vl), (ue, vl), (ue, vr), (u₂, vr)} ∪
      M.satT.image (ue, ·) ∪ M.satW.image (·, vl) ∪ M.satW.image (·, vr)
    have hPeq : M.iterEdgeFacts X e =
        P.biUnion (fun p ↦ instantiateEdgeType M.edgeSig p.1 p.2) := by
      ext F
      simp only [iterEdgeFacts, P, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ((((((h | h) | h) | h) | ⟨t, ht, h⟩) | ⟨w, hw, h⟩) | ⟨w, hw, h⟩)
        · exact ⟨(u₁, vl), by tauto, h⟩
        · exact ⟨(ue, vl), by tauto, h⟩
        · exact ⟨(ue, vr), by tauto, h⟩
        · exact ⟨(u₂, vr), by tauto, h⟩
        · exact ⟨(ue, t), Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)), h⟩
        · exact ⟨(w, vl), Or.inl (Or.inr ⟨w, hw, rfl⟩), h⟩
        · exact ⟨(w, vr), Or.inr ⟨w, hw, rfl⟩, h⟩
      · rintro ⟨p, (((rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩, h⟩
        · tauto
        · tauto
        · tauto
        · tauto
        · exact Or.inl (Or.inl (Or.inr ⟨t, ht, h⟩))
        · exact Or.inl (Or.inr ⟨w, hw, h⟩)
        · exact Or.inr ⟨w, hw, h⟩
    have hPne : ∀ p ∈ P, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ P := by
      intro p hp
      have hside : ∀ q ∈ P,
          (q.1 = u₁ ∨ q.1 = u₂ ∨ q.1 = ue ∨ q.1 < B) ∧ (q.2 = vl ∨ q.2 = vr ∨ q.2 < B) ∧
          ¬ (q.1 < B ∧ q.2 < B) := fun q hq ↦ by
        simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image] at hq
        rcases hq with (((rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
        · exact ⟨by tauto, by tauto, by omega⟩
        · exact ⟨by tauto, by tauto, by omega⟩
        · exact ⟨by tauto, by tauto, by omega⟩
        · exact ⟨by tauto, by tauto, by omega⟩
        · have := ht_lt (Finset.filter_subset _ _ ht); exact ⟨by tauto, by tauto, by omega⟩
        · have := hw_lt (Finset.filter_subset _ _ hw); exact ⟨by tauto, by tauto, by omega⟩
        · have := hw_lt (Finset.filter_subset _ _ hw); exact ⟨by tauto, by tauto, by omega⟩
      obtain ⟨s1, s2, sn⟩ := hside p hp
      have hdisj_sides {z : ℕ} (hA : z = u₁ ∨ z = u₂ ∨ z = ue ∨ z < B)
          (hB : z = vl ∨ z = vr) : False := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11, h12⟩ := hsep
        rcases hB with rfl | rfl <;> rcases hA with h | h | h | h
        · exact h2 h.symm
        · exact h5 h.symm
        · exact h7 h.symm
        · exact absurd h (not_lt_of_gt h11)
        · exact h3 h.symm
        · exact h6 h.symm
        · exact h8 h.symm
        · exact absurd h (not_lt_of_gt h12)
      refine ⟨by
        have := hsep.2.2.2.2.2.2.2.2.2.1; have := hsep.2.2.2.2.2.2.2.2.2.2.1
        have := hsep.2.2.2.2.2.2.2.2.2.2.2
        rcases s2 with h2 | h2 | h2
        · exact fun heq ↦ hdisj_sides s1 (Or.inl (heq.trans h2))
        · exact fun heq ↦ hdisj_sides s1 (Or.inr (heq.trans h2))
        · exact fun heq ↦ sn ⟨heq ▸ h2, h2⟩, fun hr ↦ ?_⟩
      · obtain ⟨r1, r2, _⟩ := hside (p.2, p.1) hr
        dsimp only at r1 r2
        rcases s2 with h | h | h2
        · exact hdisj_sides r1 (Or.inl h)
        · exact hdisj_sides r1 (Or.inr h)
        · rcases r2 with h | h | h1
          · exact hdisj_sides s1 (Or.inl h)
          · exact hdisj_sides s1 (Or.inr h)
          · exact sn ⟨h1, h2⟩
    have hPcard : P.card = 4 + (M.tau - 1) + 2 * (M.omega - 1) := by
      have hd1 : Disjoint ({(u₁, vl), (ue, vl), (ue, vr), (u₂, vr)} : Finset (ℕ × ℕ))
          (M.satT.image (ue, ·)) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
        have := ht_lt (Finset.filter_subset _ _ ht)
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1; omega
      have hd2 : Disjoint ({(u₁, vl), (ue, vl), (ue, vr), (u₂, vr)} ∪ M.satT.image (ue, ·))
          (M.satW.image (·, vl)) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        have := hw_lt (Finset.filter_subset _ _ hw)
        have hwu1 : w ≠ u₁ := fun r ↦ (M.graphCodingSpec X).U_fresh u₁
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (X.G.valid ‹e ∈ X.G.F›).1))
          (r ▸ M.copyElems_sub_dom_sdiff.2.1 (Finset.filter_subset _ _ hw))
        have hwu2 : w ≠ u₂ := fun r ↦ (M.graphCodingSpec X).U_fresh u₂
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (X.G.valid ‹e ∈ X.G.F›).2.1))
          (r ▸ M.copyElems_sub_dom_sdiff.2.1 (Finset.filter_subset _ _ hw))
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Prod.mk.injEq] at h1
        rcases h1 with (h | h | h | h) | ⟨_, _, h⟩ <;> omega
      have hd3 : Disjoint ({(u₁, vl), (ue, vl), (ue, vr), (u₂, vr)} ∪ M.satT.image (ue, ·) ∪
          M.satW.image (·, vl)) (M.satW.image (·, vr)) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        have := hw_lt (Finset.filter_subset _ _ hw)
        have hwu2 : w ≠ u₂ := fun r ↦ (M.graphCodingSpec X).U_fresh u₂
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (X.G.valid ‹e ∈ X.G.F›).2.1))
          (r ▸ M.copyElems_sub_dom_sdiff.2.1 (Finset.filter_subset _ _ hw))
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Prod.mk.injEq] at h1
        rcases h1 with ((h | h | h | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> omega
      have hc4 : ({(u₁, vl), (ue, vl), (ue, vr), (u₂, vr)} : Finset (ℕ × ℕ)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
          Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
          Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega), Finset.card_singleton]
      dsimp only [P]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hc4,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hsatT_c, hsatW_c]
      omega
    rw [hPeq, Finset.card_biUnion fun p₁ h1 p₂ h2 hne ↦
      hdisj_inst (hPne p₁ h1).1 (hPne p₂ h2).1
        ⟨fun h ↦ hne (Prod.ext h.1 h.2), fun h ↦ (hPne p₁ h1).2 (by
          have : (p₁.2, p₁.1) = p₂ := Prod.ext h.2 h.1; rwa [this])⟩,
      Finset.sum_const_nat fun p hp ↦ hcard_inst (hPne p hp).1, hPcard]
    dsimp [kE]; ring
  have hcAct : (M.iterActiveFacts X).card = (X.G.W.card - 1) * kV + X.G.F.card * kE := by
    rw [iterActiveFacts, Finset.card_union_of_disjoint hd_VE,
      Finset.card_biUnion fun a₁ h1 a₂ h2 hne ↦ hd_VV a₁ h1 a₂ h2 hne,
      Finset.card_biUnion fun e₁ h1 e₂ h2 hne ↦ hd_EE e₁ h1 e₂ h2 hne,
      Finset.sum_const_nat hcV, Finset.sum_const_nat hcE, Finset.card_erase_of_mem X.r_mem]
  exact ⟨hd_FA, hd_VE, hd_VV, hd_EE, hcV, hcE, hcAct⟩

/-! ### Polynomial-time computability of `graphCoding` (`iter.tex:739, 1364–1365`) -/

/-- For a fixed critical model `M`, `M.graphCoding` is computable in polynomial time. -/
theorem CriticalModel.computableInPolyTime_graphCoding {Q : Query σ} [Finite σ]
    (M : CriticalModel Q) :
    ComputableInPolyTime M.graphCoding encProbUSTCON (encDBInstance σ) := by
  let cSig : List (σ × Bool) := M.edgeSig.toList
  let lCopy : List ℕ := (leftCopyElems M.I M.u M.v).toList
  let rCopy : List ℕ := (rightCopyElems M.I M.u M.v).toList
  let tSat : List ℕ := M.satT.toList
  let wSat : List ℕ := M.satW.toList
  let baseL : List (Fact σ) := M.pureBase.toList
  let mkEdge (x y : ℕ) : List (Fact σ) :=
    cSig.map fun lbl ↦ if lbl.2 then ⟨lbl.1, x, y⟩ else ⟨lbl.1, y, x⟩
  have hmkEdge_mem (x y : ℕ) (F : Fact σ) :
      F ∈ mkEdge x y ↔ F ∈ instantiateEdgeType M.edgeSig x y := by
    simp only [mkEdge, cSig, List.mem_map, Finset.mem_toList, mem_instantiateEdgeType]
    exact exists_congr fun ⟨_, b⟩ ↦ and_congr_right fun _ ↦ by cases b <;> rfl
  have hmkEdge : ComputableInPolyTime (fun p : ℕ × ℕ ↦ mkEdge p.1 p.2)
      (encPair encNat encNat) (encList (encFact σ)) := by
    have hf (lbl : σ × Bool) : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ if lbl.2 then (⟨lbl.1, p.1, p.2⟩ : Fact σ) else ⟨lbl.1, p.2, p.1⟩)
        (encPair encNat encNat) (encFact σ) := by
      cases lbl.2
      · exact ((ComputableInPolyTime.const (encOut := encFinite σ) lbl.1).prod
          ((ComputableInPolyTime.snd encNat encNat).prod
            (ComputableInPolyTime.fst encNat encNat))).of_enc_eq fun _ ↦ rfl
      · exact ((ComputableInPolyTime.const (encOut := encFinite σ) lbl.1).prod
          (ComputableInPolyTime.id' (encIn := encPair encNat encNat))).of_enc_eq fun _ ↦ rfl
    have hlist : ∀ l : List (σ × Bool), ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ l.map fun lbl ↦ if lbl.2 then (⟨lbl.1, p.1, p.2⟩ : Fact σ)
          else ⟨lbl.1, p.2, p.1⟩)
        (encPair encNat encNat) (encList (encFact σ)) := by
      intro l
      induction l with
      | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
      | cons lbl ls ih =>
        exact ((ComputableInPolyTime.cons (encFact σ)).comp ((hf lbl).prod ih)).of_enc_eq
          fun _ ↦ rfl
    exact hlist cSig
  have appL {α : Type} {encA : α ↪ List Bool} {f g : α → List (Fact σ)}
      (hf : ComputableInPolyTime f encA (encList (encFact σ)))
      (hg : ComputableInPolyTime g encA (encList (encFact σ))) :
      ComputableInPolyTime (fun x ↦ f x ++ g x) encA (encList (encFact σ)) :=
    (ComputableInPolyTime.listAppend (encFact σ)).comp (hf.prod hg)
  have hLlist : ∀ ts : List ℕ, ComputableInPolyTime
      (fun x : ℕ ↦ ts.flatMap fun t ↦ mkEdge x t) encNat (encList (encFact σ)) := by
    intro ts; induction ts with
    | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
    | cons t rest ih =>
      exact (appL (hmkEdge.comp
        ((ComputableInPolyTime.id' (encIn := encNat)).prod
          (ComputableInPolyTime.const (encOut := encNat) t))) ih).of_enc_eq fun _ ↦ rfl
  have hRlist : ∀ ws : List ℕ, ComputableInPolyTime
      (fun y : ℕ ↦ ws.flatMap fun w ↦ mkEdge w y) encNat (encList (encFact σ)) := by
    intro ws; induction ws with
    | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
    | cons w rest ih =>
      exact (appL (hmkEdge.comp
        ((ComputableInPolyTime.const (encOut := encNat) w).prod
          (ComputableInPolyTime.id' (encIn := encNat)))) ih).of_enc_eq fun _ ↦ rfl
  have hXraw : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ (X.G, (X.r, X.s)))
      encProbUSTCON (encPair encFinSimpleGraph (encPair encNat encNat)) :=
    (ComputableInPolyTime.id' (encIn := encProbUSTCON)).of_enc_eq fun _ ↦ rfl
  have hG : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.G) encProbUSTCON
      encFinSimpleGraph :=
    ((ComputableInPolyTime.fst encFinSimpleGraph (encPair encNat encNat)).comp hXraw).of_enc_eq
      fun _ ↦ rfl
  have hrs := (ComputableInPolyTime.snd encFinSimpleGraph (encPair encNat encNat)).comp hXraw
  have hr : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.r) encProbUSTCON encNat :=
    ((ComputableInPolyTime.fst encNat encNat).comp hrs).of_enc_eq fun _ ↦ rfl
  have hs : ComputableInPolyTime (fun X : ProbUSTCONInput ↦ X.s) encProbUSTCON encNat :=
    ((ComputableInPolyTime.snd encNat encNat).comp hrs).of_enc_eq fun _ ↦ rfl
  have hWs := computableInPolyTime_graphVertices.comp hG
  have hFs := computableInPolyTime_graphEdges.comp hG
  have hmax : ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 0) (encList encNat) encNat := by
    have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2)
        (encPair encNat encNat) encNat :=
      ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)).ite' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)).of_enc_eq fun ⟨x, y⟩ ↦ by
        congr 1; by_cases h : x < y <;> simp [h, max_def] <;> omega
    refine ComputableInPolyTime.foldl'
      (encA := encNat) (encL := encList encNat) (encB := encNat)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
      (B := fun l ↦ (encList encNat l).length) .self fun l i _ ↦ ?_
    have hbd : ∀ (xs : List ℕ) (acc : ℕ), (encNat acc).length ≤ (encList encNat l).length →
        (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
        (encNat (xs.foldl max acc)).length ≤ (encList encNat l).length := by
      intro xs; induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hxs
        exact ih (max acc x)
          (by rcases max_choice acc x with h | h <;> rw [h] <;>
            [exact hacc; exact hxs x List.mem_cons_self])
          fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    exact hbd (l.take i) 0 (by simp) fun x hx ↦
      Turing.MultiTapeTM.length_le_encList_of_mem encNat (List.mem_of_mem_take hx)
  have hK : ComputableInPolyTime graphStride encProbUSTCON encNat :=
    (ComputableInPolyTime.binary_add' (hmax.comp hWs)
      (ComputableInPolyTime.const (encOut := encNat) 1)).of_enc_eq fun _ ↦ rfl
  have huV : ComputableInPolyTime (fun p : ProbUSTCONInput × ℕ ↦ M.uVert p.1 p.2)
      (encPair encProbUSTCON encNat) encNat := by
    have hpX := ComputableInPolyTime.fst encProbUSTCON encNat
    have hpa := ComputableInPolyTime.snd encProbUSTCON encNat
    exact ((ComputableInPolyTime.decide_eq' hpa (hr.comp hpX)).ite'
      (ComputableInPolyTime.const (encOut := encNat) M.u)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.const (encOut := encNat) (freshBase M.I))
        (ComputableInPolyTime.binary_mul'
          (ComputableInPolyTime.const (encOut := encNat) 4) hpa))).of_enc_eq fun p ↦
      congrArg encNat (by dsimp [uVert]; by_cases h : p.2 = p.1.r <;> simp [h])
  -- Supplementary list
  let suppFn (X : ProbUSTCONInput) : List (Fact σ) :=
    baseL ++ lCopy.flatMap (mkEdge M.u) ++ mkEdge (M.uVert X X.s) M.v ++
      rCopy.flatMap (fun w ↦ mkEdge w M.v)
  have hsupp : ComputableInPolyTime suppFn encProbUSTCON (encList (encFact σ)) :=
    (appL
      (appL
        (ComputableInPolyTime.const (encOut := encList (encFact σ))
          (baseL ++ lCopy.flatMap (mkEdge M.u)))
        (hmkEdge.comp
          ((huV.comp ((ComputableInPolyTime.id' (encIn := encProbUSTCON)).prod hs)).prod
            (ComputableInPolyTime.const (encOut := encNat) M.v))))
      (ComputableInPolyTime.const (encOut := encList (encFact σ))
        (rCopy.flatMap fun w ↦ mkEdge w M.v))).of_enc_eq fun _ ↦ rfl
  -- Vertex facts flatMap over `ws`
  let vOne (p : ProbUSTCONInput × ℕ) : List (Fact σ) :=
    if p.2 = p.1.r then [] else tSat.flatMap (mkEdge (M.uVert p.1 p.2))
  have hvOne : ComputableInPolyTime vOne (encPair encProbUSTCON encNat) (encList (encFact σ)) :=
    ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encProbUSTCON encNat)
      (hr.comp (ComputableInPolyTime.fst encProbUSTCON encNat))).ite'
      (ComputableInPolyTime.const (encOut := encList (encFact σ)) [])
      ((hLlist tSat).comp huV)).of_enc_eq fun p ↦
      congrArg (encList (encFact σ)) (by dsimp [vOne]; by_cases h : p.2 = p.1.r <;> simp [h])
  have hvAll : ComputableInPolyTime
      (fun X : ProbUSTCONInput ↦ (X.G.W.sort (· ≤ ·)).flatMap fun a ↦ vOne (X, a))
      encProbUSTCON (encList (encFact σ)) :=
    ((ComputableInPolyTime.flatten (encFact σ)).comp
      (ComputableInPolyTime.mapWithInput (f := fun (X : ProbUSTCONInput) (a : ℕ) ↦ vOne (X, a))
        hWs hvOne)).of_enc_eq fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  -- Edge facts flatMap over `fs`
  let eOne (p : ProbUSTCONInput × (ℕ × ℕ)) : List (Fact σ) :=
    let X := p.1; let e := p.2
    mkEdge (M.uVert X e.1) (M.vEdgeL X e) ++
    mkEdge (M.uEdge X e) (M.vEdgeL X e) ++
    mkEdge (M.uEdge X e) (M.vEdgeR X e) ++
    mkEdge (M.uVert X e.2) (M.vEdgeR X e) ++
    tSat.flatMap (mkEdge (M.uEdge X e)) ++
    wSat.flatMap (fun w ↦ mkEdge w (M.vEdgeL X e)) ++
    wSat.flatMap (fun w ↦ mkEdge w (M.vEdgeR X e))
  have heOne : ComputableInPolyTime eOne
      (encPair encProbUSTCON (encPair encNat encNat)) (encList (encFact σ)) := by
    have hpX := ComputableInPolyTime.fst encProbUSTCON (encPair encNat encNat)
    have hpe := ComputableInPolyTime.snd encProbUSTCON (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp hpe
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp hpe
    have hidx := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 4)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' he1 (hK.comp hpX)) he2)
    have hbase := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.const (encOut := encNat) (freshBase M.I)) hidx
    have hue := ComputableInPolyTime.binary_add' hbase
      (ComputableInPolyTime.const (encOut := encNat) 1)
    have hvl := ComputableInPolyTime.binary_add' hbase
      (ComputableInPolyTime.const (encOut := encNat) 2)
    have hvr := ComputableInPolyTime.binary_add' hbase
      (ComputableInPolyTime.const (encOut := encNat) 3)
    have hu1 := huV.comp (hpX.prod he1)
    have hu2 := huV.comp (hpX.prod he2)
    exact (appL (appL (appL (appL (appL (appL
      (hmkEdge.comp (hu1.prod hvl))
      (hmkEdge.comp (hue.prod hvl)))
      (hmkEdge.comp (hue.prod hvr)))
      (hmkEdge.comp (hu2.prod hvr)))
      ((hLlist tSat).comp hue))
      ((hRlist wSat).comp hvl))
      ((hRlist wSat).comp hvr)).of_enc_eq fun _ ↦ rfl
  have heAll : ComputableInPolyTime
      (fun X : ProbUSTCONInput ↦ (X.G.F.sort prodNatLe).flatMap fun e ↦ eOne (X, e))
      encProbUSTCON (encList (encFact σ)) :=
    ((ComputableInPolyTime.flatten (encFact σ)).comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (X : ProbUSTCONInput) (e : ℕ × ℕ) ↦ eOne (X, e)) hFs heOne)).of_enc_eq
      fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  have hraw := appL (appL hsupp hvAll) heAll
  refine (computableInPolyTime_toDBInstance.comp hraw).of_enc_eq fun X ↦ congrArg _ ?_
  ext F
  rw [M.graphCoding_eq_partition X]
  change _ ↔ F ∈ (suppFn X ++ (X.G.W.sort (· ≤ ·)).flatMap (fun a ↦ vOne (X, a)) ++
      (X.G.F.sort prodNatLe).flatMap (fun e ↦ eOne (X, e))).toFinset
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, Finset.mem_sort,
    suppFn, vOne, eOne, hmkEdge_mem, baseL, lCopy, rCopy, tSat, wSat, Finset.mem_toList,
    iterFixedFacts, iterSuppFacts, iterActiveFacts, iterVertexFacts, iterEdgeFacts,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
  refine Iff.symm ⟨?_, ?_⟩
  · rintro (((((hb | hL) | hs') | hR) | ⟨a, ha, hfa⟩) | ⟨e, he, hfe⟩)
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (Or.inl (Or.inl hL)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr hs')))
    · exact Or.inl (Or.inr (Or.inr hR))
    · by_cases har : a = X.r
      · simp [har] at hfa
      · simp only [ite_eq_right har, List.mem_flatMap, Finset.mem_toList, hmkEdge_mem] at hfa
        exact Or.inr (Or.inl ⟨a, ⟨har, ha⟩, hfa⟩)
    · exact Or.inr (Or.inr ⟨e, he, hfe⟩)
  · rintro ((hb | ((hL | hs') | hR)) | (⟨a, ⟨har, ha⟩, hfa⟩ | ⟨e, he, hfe⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hL))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hs')))
    · exact Or.inl (Or.inl (Or.inr hR))
    · refine Or.inl (Or.inr ⟨a, ha, ?_⟩)
      simp only [ite_eq_right har, List.mem_flatMap, Finset.mem_toList, hmkEdge_mem]; exact hfa
    · exact Or.inr ⟨e, he, hfe⟩

/-! ### Claim 6.8: Ill-formed subinstances violate `Q` (`iter.tex:763–817`) -/

/-- A subinstance `J ⊆ M.graphCoding X` is **well-formed** if it contains all base and
supplementary base facts (`iter.tex:758–760`). -/
@[expose]
def CriticalModel.IsWellFormedIter {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) (J : DBInstance σ) : Prop :=
  J ⊆ M.graphCoding X ∧ M.iterFixedFacts X ⊆ J

/-- **Claim 6.8** (`\label{clm:ill3}`, `iter.tex:763–817`): if all critical models of `Q` are
iterable, every ill-formed subinstance `J ⊆ M.graphCoding X` violates `Q`. -/
theorem CriticalModel.not_query_of_isIllFormedIter {Q : Query σ} (hQ : Q.IsHomClosed)
    (hall : ∀ M' : CriticalModel Q, M'.IsIterable) (M : CriticalModel Q)
    (X : ProbUSTCONInput) {J : DBInstance σ}
    (hJ : J ⊆ M.graphCoding X) (hill : ¬ M.iterFixedFacts X ⊆ J) : ¬ Q J := by
  intro hQJ
  obtain ⟨hξ, hmin2⟩ := M.nStepIteration_isSubinstanceMinimal hQ hall (n := 2) (by omega)
  rw [M.nStepIteration_of_ne_zero (by omega)] at hmin2
  obtain ⟨F, hFFix, hFJ⟩ := Finset.not_subset.mp hill
  set S := M.graphCodingSpec X
  set S₂ := M.nStepSpec 2
  obtain ⟨cL, cR, cB⟩ := M.copyElems_sub_dom_sdiff
  have hu0 : M.uIter 0 = M.u := M.uIter_zero
  have hv1 : M.vIter 2 1 = M.v := M.vIter_of_add_one_eq rfl
  have hu1_ne : M.uIter 1 ≠ M.u := fun h ↦
    Nat.one_ne_zero (M.uIter_inj (h.trans M.uIter_zero.symm))
  have hv0_ne : M.vIter 2 0 ≠ M.v := fun h ↦ by
    have := M.vIter_inj (h.trans (M.vIter_of_add_one_eq (n := 2) (j := 1) rfl).symm); omega
  have hu_s_ne : M.uVert X X.s ≠ M.u := (M.uVert_eq_u_iff X X.s).not.mpr X.rs_ne.symm
  rcases Finset.mem_union.mp hFFix with hb | hsupp
  · -- Case 1: missing base fact `F` → map `J` to `M.I.erase F` (`iter.tex:772–774`).
    have hI1 : (M.nStepSpec 1).inst = M.I :=
      (M.nStepIteration_of_ne_zero Nat.one_ne_zero).symm.trans (M.nStepIteration_one hξ)
    have hhom := PureBipSpec.isHom_mkHom S (M.nStepSpec 1) (fun _ ↦ M.u) (fun _ ↦ M.v)
      (fun a ha ↦ ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩,
        by simpa using S.L_sub ha⟩)
      (fun b hb' ↦ ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩,
        by simpa using S.R_sub hb'⟩)
      (fun _ _ ↦ Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨0, by simp, by simp⟩))
    obtain ⟨mU, mV, mD⟩ := S.mkHom_apply (fun _ ↦ M.u) (fun _ ↦ M.v)
    refine M.minimal.2 (Finset.erase_ssubset (Finset.mem_filter.mp hb).1)
      (hQ hQJ ⟨S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v), fun G hGJ ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ ?_, hI1 ▸ hhom (hJ hGJ)⟩⟩)
    rcases Finset.mem_union.mp (hJ hGJ) with hGb | hGe
    · rw [Fact.map_congr (h := id) (mD _ (cB (fst_mem_dom hGb))) (mD _ (cB (snd_mem_dom hGb))),
        Fact.map_id] at heq
      exact hFJ (heq ▸ hGJ)
    · obtain ⟨p, hp, hGp⟩ := Finset.mem_biUnion.mp hGe
      have hGp' : G.map (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v)) ∈
          instantiateEdgeType M.edgeSig (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v) p.1)
            (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v) p.2) := by
        rw [← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hGp
      obtain ⟨_, hnu, hnv⟩ := Finset.mem_filter.mp hb
      rcases Finset.mem_union.mp hp with hUL | hpR
      · rcases Finset.mem_union.mp hUL with hpE | hpL
        · rw [mU _ (S.E_sub hpE).1, heq] at hGp'
          exact hnu ((mem_instantiateEdgeType_uses hGp' M.u).mpr (Or.inl rfl))
        · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp hpL
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
          rw [mU _ ha, heq] at hGp'
          exact hnu ((mem_instantiateEdgeType_uses hGp' M.u).mpr (Or.inl rfl))
      · obtain ⟨b, hbV, h⟩ := Finset.mem_biUnion.mp hpR
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
        rw [mV _ hbV, heq] at hGp'
        exact hnv ((mem_instantiateEdgeType_uses hGp' M.v).mpr (Or.inr rfl))
  · have hdom_out {z : ℕ} (hz : z ∈ dom S.inst) (hzU : z ∉ S.U) (hzV : z ∉ S.V) :
        z ∈ dom M.I \ {M.u, M.v} := by
      obtain ⟨G, hGS, hGz⟩ := mem_dom.mp hz
      rcases Finset.mem_union.mp hGS with hGb | hGe
      · exact cB (mem_dom.mpr ⟨G, hGb, hGz⟩)
      · obtain ⟨p, hp, hGp⟩ := Finset.mem_biUnion.mp hGe
        rcases (mem_instantiateEdgeType_uses hGp z).mp hGz with rfl | rfl
        · exact cR ((S.mem_allEdges_sides hp).1.resolve_left hzU)
        · exact cL ((S.mem_allEdges_sides hp).2.resolve_left hzV)
    simp only [iterSuppFacts, Finset.mem_union, Finset.mem_biUnion] at hsupp
    rcases hsupp with (⟨t, ht, hFt⟩ | hFsv) | ⟨w, hw, hFw⟩
    · -- Case 2: missing `(M.u, t)` fact → map `J` to `S₂.inst.erase F` (`iter.tex:776–800`).
      let fU (a : ℕ) : ℕ := if a = M.u then M.u else M.uIter 1
      let fV (b : ℕ) : ℕ := if (M.u, b) ∈ S.E then M.vIter 2 0 else M.v
      have hnv_adj : (M.u, M.v) ∉ S.E := by
        simp only [S, graphCodingSpec, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h, _⟩ | ⟨e, _, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩)
        · exact hu_s_ne h.symm
        · have hv : M.v < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
          dsimp [vEdgeL] at h; omega
        · have hv : M.v < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
          dsimp [vEdgeL] at h; omega
        · have hv : M.v < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
          dsimp [vEdgeR] at h; omega
        · have hv : M.v < freshBase M.I := lt_freshBase_of_mem_dom M.tight.1.1.snd_mem_dom
          dsimp [vEdgeR] at h; omega
      have hhom := PureBipSpec.isHom_mkHom S S₂ fU fV
        (fun a _ ↦ by
          by_cases hau : a = M.u
          · subst hau
            exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fU, hu0]⟩,
              by simp [fU, S, S₂]⟩
          · exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fU, hau]⟩,
              by simp [fU, hau, S, S₂, hu1_ne]⟩)
        (fun b hb' ↦ by
          by_cases hE : (M.u, b) ∈ S.E
          · have hbv : b ≠ M.v := fun r ↦ hnv_adj (r ▸ hE)
            exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fV, hE]⟩,
              by dsimp only [fV]; rw [ite_eq_left hE]
                 simp [S, S₂, hbv, hv0_ne]⟩
          · exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fV, hE]⟩,
              by simpa [fV, hE, S₂] using S.R_sub hb'⟩)
        (fun p hp ↦ by
          by_cases hp1 : p.1 = M.u
          · have hpE : (M.u, p.2) ∈ S.E := hp1 ▸ hp
            simp only [fU, fV, ite_eq_left hp1, ite_eq_left hpE]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, by simp [hu0]⟩)
          · by_cases hpE : (M.u, p.2) ∈ S.E
            · simp only [fU, fV, ite_eq_right hp1, ite_eq_left hpE]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
            · simp only [fU, fV, ite_eq_right hp1, ite_eq_right hpE]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, by simp, by simp⟩))
      have hFS₂ : F ∈ S₂.inst := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(M.u, t), Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨M.u, Finset.mem_image.mpr ⟨0, by simp, hu0⟩,
            Finset.mem_image.mpr ⟨t, by simp [S₂, ht], rfl⟩⟩)), hFt⟩)
      obtain ⟨mU, mV, mD⟩ := S.mkHom_apply fU fV
      have hpre_u {z : ℕ} (hzd : z ∈ dom S.inst) (hz : S.mkHom fU fV z = M.u) : z = M.u := by
        by_cases hzU : z ∈ S.U
        · rw [mU z hzU] at hz; dsimp [fU] at hz
          split_ifs at hz with h <;> [exact h; exact absurd hz hu1_ne]
        · by_cases hzV : z ∈ S.V
          · rw [mV z hzV] at hz; dsimp [fV] at hz
            split_ifs at hz
            · exact absurd hz.symm (M.uIter_zero ▸ M.uIter_ne_vIter 2 0 0)
            · exact absurd hz.symm M.uv_ne
          · exact (mD z (hdom_out hzd hzU hzV)).symm.trans hz
      have hpre_t {z : ℕ} (hzd : z ∈ dom S.inst) (hz : S.mkHom fU fV z = t) : z = t := by
        by_cases hzU : z ∈ S.U
        · exfalso; rw [mU z hzU] at hz; dsimp [fU] at hz
          split_ifs at hz
          · exact (Finset.mem_filter.mp ht).2.2.1.1.1 hz
          · have := M.dom_lt_uPrime (Finset.mem_filter.mp ht).1
            have := M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
        · by_cases hzV : z ∈ S.V
          · exfalso; rw [mV z hzV] at hz; dsimp [fV] at hz
            split_ifs at hz
            · have := M.dom_lt_uPrime (Finset.mem_filter.mp ht).1
              have := M.uPrime_lt_vIter_of_add_one_ne (n := 2) (j := 0) (by omega); omega
            · exact (Finset.mem_filter.mp ht).2.1 hz.symm
          · exact (mD z (hdom_out hzd hzU hzV)).symm.trans hz
      refine hmin2.2 (Finset.erase_ssubset hFS₂) (hQ hQJ ⟨S.mkHom fU fV, fun G hGJ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hFJ ?_, hhom (hJ hGJ)⟩⟩)
      have hGS := hJ hGJ
      obtain ⟨⟨R, b⟩, _, rfl⟩ := Finset.mem_image.mp hFt
      cases G with | mk Rg xg yg =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Fact.map_mk, Fact.mk.injEq] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_t (z := xg) (fst_mem_dom hGS) h1, hpre_u (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ
      · simp only [↓reduceIte, Fact.map_mk, Fact.mk.injEq] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_u (z := xg) (fst_mem_dom hGS) h1, hpre_t (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ
    · -- Case 3a: missing `(u_s, M.v)` fact → map `J` to `S₂.inst.erase (h F)` (`iter.tex:801–810`).
      let fU (a : ℕ) : ℕ := if a = M.uVert X X.s then M.uIter 1 else M.u
      let fV (b : ℕ) : ℕ := if b = M.v then M.v else M.vIter 2 0
      have hhom := PureBipSpec.isHom_mkHom S S₂ fU fV
        (fun a ha ↦ by
          by_cases has : a = M.uVert X X.s
          · subst has
            exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fU]⟩,
              by simp [fU, S, S₂, hu_s_ne, hu1_ne]⟩
          · exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fU, has, hu0]⟩,
              by simpa [fU, has, S₂] using S.L_sub ha⟩)
        (fun b _ ↦ by
          by_cases hbv : b = M.v
          · subst hbv
            exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fV]⟩,
              by simp [fV, S, S₂]⟩
          · exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fV, hbv]⟩,
              by simp [fV, hbv, S, S₂, hv0_ne]⟩)
        (fun p hp ↦ by
          by_cases hp2 : p.2 = M.v
          · have hp1 : p.1 = M.uVert X X.s := by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · rfl
              · obtain ⟨e, _, hpe⟩ := Finset.mem_biUnion.mp hp'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
                rcases hpe with rfl | rfl | rfl | rfl <;> simp at hp2
            simp only [fU, fV, ite_eq_left hp1, ite_eq_left hp2]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, by simp, by simp⟩)
          · simp only [fV, ite_eq_right hp2, fU]
            split_ifs
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, by simp [hu0]⟩))
      obtain ⟨mU, mV, mD⟩ := S.mkHom_apply fU fV
      have husU : M.uVert X X.s ∈ S.U :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ X.s_mem)
      have hvV : M.v ∈ S.V := Finset.mem_insert_self _ _
      have hFS : F ∈ S.inst := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(M.uVert X X.s, M.v), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_self _ _)), hFsv⟩)
      have hpre_v {z : ℕ} (hzd : z ∈ dom S.inst) (hz : S.mkHom fU fV z = M.v) : z = M.v := by
        by_cases hzU : z ∈ S.U
        · exfalso; rw [mU z hzU] at hz; dsimp [fU] at hz
          split_ifs at hz
          · have := M.uv_lt_uPrime.2.1; have := M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
          · exact M.uv_ne hz
        · by_cases hzV : z ∈ S.V
          · rw [mV z hzV] at hz; dsimp [fV] at hz
            split_ifs at hz with hv' <;> [exact hv'; exact absurd hz hv0_ne]
          · exact (mD z (hdom_out hzd hzU hzV)).symm.trans hz
      have hpre_u1 {z : ℕ} (hz : z ∈ dom S.inst) (he : S.mkHom fU fV z = M.uIter 1) :
          z = M.uVert X X.s := by
        by_cases hzU : z ∈ S.U
        · rw [mU z hzU] at he; dsimp [fU] at he
          split_ifs at he with hs' <;> [exact hs'; exact absurd he.symm hu1_ne]
        · by_cases hzV : z ∈ S.V
          · exfalso; rw [mV z hzV] at he; dsimp [fV] at he
            split_ifs at he
            · have := M.uv_lt_uPrime.2.1; have :=
              M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
            · exact (M.uIter_ne_vIter 2 1 0) he.symm
          · exfalso
            have hzd := hdom_out hz hzU hzV
            have hz_eq : z = M.uIter 1 := (mD z hzd).symm.trans he
            have := M.dom_lt_uPrime (Finset.mem_sdiff.mp hzd).1
            have := M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
      refine hmin2.2 (Finset.erase_ssubset (hhom hFS)) (hQ hQJ ⟨S.mkHom fU fV, fun G hGJ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hFJ ?_, hhom (hJ hGJ)⟩⟩)
      have hhus : S.mkHom fU fV (M.uVert X X.s) = M.uIter 1 := by simp [mU _ husU, fU]
      have hhv : S.mkHom fU fV M.v = M.v := by simp [mV _ hvV, fV]
      obtain ⟨⟨R, b⟩, _, rfl⟩ := Finset.mem_image.mp hFsv
      have hGS := hJ hGJ
      cases G with | mk Rg xg yg =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Fact.map_mk, Fact.mk.injEq, hhus, hhv] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_v (z := xg) (fst_mem_dom hGS) h1, hpre_u1 (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ
      · simp only [↓reduceIte, Fact.map_mk, Fact.mk.injEq, hhus, hhv] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_u1 (z := xg) (fst_mem_dom hGS) h1, hpre_v (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ
    · -- Case 3b: missing `(w, M.v)` fact → same homomorphism to `S₂.inst.erase F` (`iter.tex:801`).
      let fU (a : ℕ) : ℕ := if a = M.uVert X X.s then M.uIter 1 else M.u
      let fV (b : ℕ) : ℕ := if b = M.v then M.v else M.vIter 2 0
      have hhom := PureBipSpec.isHom_mkHom S S₂ fU fV
        (fun a ha ↦ by
          by_cases has : a = M.uVert X X.s
          · subst has
            exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fU]⟩,
              by simp [fU, S, S₂, hu_s_ne, hu1_ne]⟩
          · exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fU, has, hu0]⟩,
              by simpa [fU, has, S₂] using S.L_sub ha⟩)
        (fun b _ ↦ by
          by_cases hbv : b = M.v
          · subst hbv
            exact ⟨Finset.mem_image.mpr ⟨1, by simp, by simp [fV]⟩,
              by simp [fV, S, S₂]⟩
          · exact ⟨Finset.mem_image.mpr ⟨0, by simp, by simp [fV, hbv]⟩,
              by simp [fV, hbv, S, S₂, hv0_ne]⟩)
        (fun p hp ↦ by
          by_cases hp2 : p.2 = M.v
          · have hp1 : p.1 = M.uVert X X.s := by
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · rfl
              · obtain ⟨e, _, hpe⟩ := Finset.mem_biUnion.mp hp'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
                rcases hpe with rfl | rfl | rfl | rfl <;> simp at hp2
            simp only [fU, fV, ite_eq_left hp1, ite_eq_left hp2]
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, by simp, by simp⟩)
          · simp only [fV, ite_eq_right hp2, fU]
            split_ifs
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, by simp [hu0]⟩))
      obtain ⟨mU, mV, mD⟩ := S.mkHom_apply fU fV
      have hFS₂ : F ∈ S₂.inst := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(w, M.v), Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨M.v, Finset.mem_image.mpr ⟨1, by simp, hv1⟩,
            Finset.mem_image.mpr ⟨w, by simp [S₂, hw], rfl⟩⟩), hFw⟩)
      have hpre_v {z : ℕ} (hzd : z ∈ dom S.inst) (hz : S.mkHom fU fV z = M.v) : z = M.v := by
        by_cases hzU : z ∈ S.U
        · exfalso; rw [mU z hzU] at hz; dsimp [fU] at hz
          split_ifs at hz
          · have := M.uv_lt_uPrime.2.1; have := M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
          · exact M.uv_ne hz
        · by_cases hzV : z ∈ S.V
          · rw [mV z hzV] at hz; dsimp [fV] at hz
            split_ifs at hz with hv' <;> [exact hv'; exact absurd hz hv0_ne]
          · exact (mD z (hdom_out hzd hzU hzV)).symm.trans hz
      have hpre_w {z : ℕ} (hzd : z ∈ dom S.inst) (hz : S.mkHom fU fV z = w) : z = w := by
        by_cases hzU : z ∈ S.U
        · exfalso; rw [mU z hzU] at hz; dsimp [fU] at hz
          split_ifs at hz
          · have := M.dom_lt_uPrime (Finset.mem_filter.mp hw).1
            have := M.uPrime_lt_uIter_of_ne_zero Nat.one_ne_zero; omega
          · exact (Finset.mem_filter.mp hw).2.1 hz.symm
        · by_cases hzV : z ∈ S.V
          · exfalso; rw [mV z hzV] at hz; dsimp [fV] at hz
            split_ifs at hz
            · exact (Finset.mem_filter.mp hw).2.2.1.1.1 hz.symm
            · have := M.dom_lt_uPrime (Finset.mem_filter.mp hw).1
              have := M.uPrime_lt_vIter_of_add_one_ne (n := 2) (j := 0) (by omega); omega
          · exact (mD z (hdom_out hzd hzU hzV)).symm.trans hz
      refine hmin2.2 (Finset.erase_ssubset hFS₂) (hQ hQJ ⟨S.mkHom fU fV, fun G hGJ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hFJ ?_, hhom (hJ hGJ)⟩⟩)
      have hGS := hJ hGJ
      obtain ⟨⟨R, b⟩, _, rfl⟩ := Finset.mem_image.mp hFw
      cases G with | mk Rg xg yg =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Fact.map_mk, Fact.mk.injEq] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_v (z := xg) (fst_mem_dom hGS) h1, hpre_w (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ
      · simp only [↓reduceIte, Fact.map_mk, Fact.mk.injEq] at heq
        obtain ⟨rfl, h1, h2⟩ := heq
        rw [hpre_w (z := xg) (fst_mem_dom hGS) h1, hpre_v (z := yg) (snd_mem_dom hGS) h2] at hGJ
        simpa using hGJ

/-! ### Complete vertices/edges, Claim 6.9 (good) & Claim 6.10 (bad) (`iter.tex:820–1345`) -/

/-- Complete vertices of `G` in `J` (including `r`, together with every `a ∈ V \ {r}` whose vertex
facts all lie in `J`, `iter.tex:821–830`). -/
@[expose]
def CriticalModel.completeVerts {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (J : DBInstance σ) : Finset ℕ :=
  insert X.r ((X.G.W.erase X.r).filter fun a ↦ M.iterVertexFacts X a ⊆ J)

/-- Complete edges of `G` in `J` (`iter.tex:824–827`). -/
@[expose]
def CriticalModel.completeEdges {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (J : DBInstance σ) : Finset (ℕ × ℕ) :=
  X.G.F.filter fun e ↦ M.iterEdgeFacts X e ⊆ J

/-- A subinstance `J ⊆ I_G` is **good** if `r` and `s` are connected by a complete path in `J`
(`iter.tex:827–830`). -/
@[expose]
def CriticalModel.IsGoodIter {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (J : DBInstance σ) : Prop :=
  graphConn (M.completeVerts X J) (M.completeEdges X J) X.r X.s

theorem CriticalModel.isGoodIter_iff {Q : Query σ} {M : CriticalModel Q}
    {X : ProbUSTCONInput} {J : DBInstance σ} :
    M.IsGoodIter X J ↔ graphConn (M.completeVerts X J) (M.completeEdges X J) X.r X.s :=
  Iff.rfl

/-- A subinstance `J ⊆ I_G` is **bad** if it has no complete `r`–`s` path (`iter.tex:829–830`). -/
@[expose]
def CriticalModel.IsBadIter {Q : Query σ} (M : CriticalModel Q) (X : ProbUSTCONInput)
    (J : DBInstance σ) : Prop :=
  ¬ M.IsGoodIter X J

/-- **Claim 6.9** (`\label{clm:good3}`, `iter.tex:834–895`): for any well-formed subinstance
`J ⊆ I_G` and any complete walk `p` from `r` to `s` of edge length `n = p.length - 1`, there is a
homomorphism from `M.nStepIteration (2 * n + 1)` to `J`. -/
theorem CriticalModel.hasHom_nStepIteration_of_completeWalk {Q : Query σ} (M : CriticalModel Q)
    (X : ProbUSTCONInput) {J : DBInstance σ} (hwf : M.IsWellFormedIter X J)
    {p : List ℕ} (hp : IsGraphWalk (M.completeVerts X J) (M.completeEdges X J) X.r X.s p) :
    HasHom (M.nStepIteration (2 * (p.length - 1) + 1)) J := by
  obtain ⟨hpne, hhead, hlast, hverts, hchain⟩ := hp
  set n := p.length - 1
  have hplen : p.length = n + 1 := by
    have := List.length_pos_of_ne_nil hpne; omega
  let aAt (k : ℕ) : ℕ := p.getD k X.r
  have ha0 : aAt 0 = X.r := by
    cases p with
    | nil => exact absurd rfl hpne
    | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [aAt, hhead]
  have han : aAt n = X.s := by
    rw [List.getLast?_eq_getElem?, hplen, Nat.add_sub_cancel] at hlast
    simp [aAt, List.getD_eq_getElem?_getD, hlast]
  have ha_mem {k : ℕ} (hk : k ≤ n) : aAt k ∈ M.completeVerts X J := by
    have hlt : k < p.length := by omega
    simpa [aAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt] using hverts p[k] (by simp)
  have hadj {k : ℕ} (hk : k < n) :
      graphAdj (M.completeEdges X J) (aAt k) (aAt (k + 1)) := by
    have h1 : k < p.length := by omega
    have h2 : k + 1 < p.length := by omega
    simpa [aAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using List.isChain_iff_getElem.mp hchain k (by omega)
  let eAt (k : ℕ) : ℕ × ℕ := if aAt k < aAt (k + 1) then (aAt k, aAt (k + 1))
    else (aAt (k + 1), aAt k)
  let vFst (k : ℕ) : ℕ := if aAt k < aAt (k + 1) then M.vEdgeL X (eAt k) else M.vEdgeR X (eAt k)
  let vSnd (k : ℕ) : ℕ := if aAt k < aAt (k + 1) then M.vEdgeR X (eAt k) else M.vEdgeL X (eAt k)
  have he_mem {k : ℕ} (hk : k < n) :
      eAt k ∈ X.G.F ∧ M.iterEdgeFacts X (eAt k) ⊆ J ∧
      (aAt k < aAt (k + 1) ∧ eAt k = (aAt k, aAt (k + 1)) ∨
       aAt (k + 1) < aAt k ∧ eAt k = (aAt (k + 1), aAt k)) := by
    rcases hadj hk with h1 | h2
    · obtain ⟨hF, hsub⟩ := Finset.mem_filter.mp h1
      have hlt := (X.G.valid hF).2.2
      exact ⟨by simpa [eAt, hlt] using hF, by simpa [eAt, hlt] using hsub,
        Or.inl ⟨hlt, ite_eq_left hlt⟩⟩
    · obtain ⟨hF, hsub⟩ := Finset.mem_filter.mp h2
      have hlt := (X.G.valid hF).2.2
      have hnlt : ¬ aAt k < aAt (k + 1) := by omega
      exact ⟨by simpa [eAt, hnlt] using hF, by simpa [eAt, hnlt] using hsub,
        Or.inr ⟨hlt, ite_eq_right hnlt⟩⟩
  set N := 2 * n + 1
  rw [M.nStepIteration_of_ne_zero (show N ≠ 0 by omega)]
  set SN := M.nStepSpec N
  let fU (x : ℕ) : ℕ :=
    let i := if x = M.u then 0 else (x - M.uPrime) / 2
    if i % 2 = 0 then M.uVert X (aAt (i / 2)) else M.uEdge X (eAt (i / 2))
  let fV (y : ℕ) : ℕ :=
    if y = M.v then M.v
    else
      let j := (y - M.uPrime - 1) / 2
      if j % 2 = 0 then vFst (j / 2) else vSnd (j / 2)
  obtain ⟨hu_lt, hv_lt, _⟩ := M.uv_lt_uPrime
  have hfU (i : ℕ) : fU (M.uIter i) =
      if i % 2 = 0 then M.uVert X (aAt (i / 2)) else M.uEdge X (eAt (i / 2)) := by
    by_cases hi0 : i = 0
    · subst hi0; simp [fU]
    · rw [M.uIter_of_ne_zero hi0]
      have hne : M.uPrime + 2 * i ≠ M.u := by omega
      simp [fU, hne]
  have hfV (j : ℕ) (hj : j < N) : fV (M.vIter N j) =
      if j = 2 * n then M.v else if j % 2 = 0 then vFst (j / 2) else vSnd (j / 2) := by
    by_cases hjn : j = 2 * n
    · subst hjn; simp [fV, N]
    · have h1 : j + 1 ≠ N := by omega
      rw [M.vIter_of_add_one_ne h1]
      have hne : M.uPrime + 2 * j + 1 ≠ M.v := by omega
      have hidx : (M.uPrime + 2 * j + 1 - M.uPrime - 1) / 2 = j := by omega
      simp [fV, hne, hidx, hjn]
  obtain ⟨mU, mV, mD⟩ := SN.mkHom_apply fU fV
  obtain ⟨cL, cR, cB⟩ := M.copyElems_sub_dom_sdiff
  have hsend {x₀ y₀ x y : ℕ} (hx : SN.mkHom fU fV x₀ = x) (hy : SN.mkHom fU fV y₀ = y)
      (hsub : instantiateEdgeType M.edgeSig x y ⊆ J)
      {F : Fact σ} (hFp : F ∈ instantiateEdgeType M.edgeSig x₀ y₀) :
      F.map (SN.mkHom fU fV) ∈ J := by
    apply hsub; rw [← hx, ← hy, ← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hFp
  have hsupp_sub : M.iterSuppFacts X ⊆ J := Finset.subset_union_right.trans hwf.2
  refine ⟨SN.mkHom fU fV, fun F hF ↦ ?_⟩
  rcases Finset.mem_union.mp hF with hb | he
  · rw [Fact.map_congr (h :=
    id) (mD _ (cB (fst_mem_dom hb))) (mD _ (cB (snd_mem_dom hb))), Fact.map_id]
    exact hwf.2 (Finset.mem_union_left _ hb)
  · obtain ⟨q, hq, hFq⟩ := Finset.mem_biUnion.mp he
    simp only [PureBipSpec.mem_allEdges, SN, nStepSpec_U, nStepSpec_V, nStepSpec_E, nStepSpec_L,
      nStepSpec_R, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
    rcases hq with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨_, ⟨i, hi, rfl⟩, t, ht, rfl⟩) |
        ⟨_, ⟨j, hj, rfl⟩, w, hw, rfl⟩
    · have hu_m : SN.mkHom fU fV (M.uIter i) = fU (M.uIter i) :=
        mU _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      have hv_m : SN.mkHom fU fV (M.vIter N i) = fV (M.vIter N i) :=
        mV _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      by_cases hin : i = 2 * n
      · subst hin
        have hu' : SN.mkHom fU fV (M.uIter (2 * n)) = M.uVert X X.s := by
          rw [hu_m, hfU]; simp [han]
        have hv' : SN.mkHom fU fV (M.vIter N (2 * n)) = M.v := by rw [hv_m, hfV _ hi]; simp
        refine hsend hu' hv' ?_ hFq
        exact (Finset.subset_union_right.trans Finset.subset_union_left).trans hsupp_sub
      · set k := i / 2
        have hk : k < n := by omega
        obtain ⟨_, heJ, hdir⟩ := he_mem hk
        by_cases hpar : i % 2 = 0
        · have hu' : SN.mkHom fU fV (M.uIter i) = M.uVert X (aAt k) := by
            rw [hu_m, hfU, ite_eq_left hpar]
          have hv' : SN.mkHom fU fV (M.vIter N i) = vFst k := by
            rw [hv_m, hfV i hi, ite_eq_right hin, ite_eq_left hpar]
          refine hsend hu' hv' ?_ hFq
          intro G hG; apply heJ
          rcases hdir with ⟨hlt, heq⟩ | ⟨hlt, heq⟩
          · simp only [vFst, ite_eq_left hlt] at hG
            have h1 : (eAt k).1 = aAt k := by rw [heq]
            rw [← h1] at hG
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hG)))))
          · have hnlt : ¬ aAt k < aAt (k + 1) := by omega
            simp only [vFst, ite_eq_right hnlt] at hG
            have h2 : (eAt k).2 = aAt k := by rw [heq]
            rw [← h2] at hG
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hG)))
        · have hu' : SN.mkHom fU fV (M.uIter i) = M.uEdge X (eAt k) := by
            rw [hu_m, hfU, ite_eq_right hpar]
          have hv' : SN.mkHom fU fV (M.vIter N i) = vSnd k := by
            rw [hv_m, hfV i hi, ite_eq_right hin, ite_eq_right hpar]
          refine hsend hu' hv' ?_ hFq
          intro G hG; apply heJ
          rcases hdir with ⟨hlt, _⟩ | ⟨hlt, _⟩
          · simp only [vSnd, ite_eq_left hlt] at hG
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ hG))))
          · have hnlt : ¬ aAt k < aAt (k + 1) := by omega
            simp only [vSnd, ite_eq_right hnlt] at hG
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hG)))))
    · have hi' : i < 2 * n := by omega
      have hu_m := mU (M.uIter (i + 1))
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have hv_m := mV (M.vIter N i)
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      set k := i / 2
      have hk : k < n := by omega
      obtain ⟨_, heJ, hdir⟩ := he_mem hk
      by_cases hpar : i % 2 = 0
      · have hp1 : (i + 1) % 2 ≠ 0 := by omega
        have hd1 : (i + 1) / 2 = k := by omega
        have hu' : SN.mkHom fU fV (M.uIter (i + 1)) = M.uEdge X (eAt k) := by
          rw [hu_m, hfU, ite_eq_right hp1, hd1]
        have hv' : SN.mkHom fU fV (M.vIter N i) = vFst k := by
          rw [hv_m, hfV i (by omega), ite_eq_right hi'.ne, ite_eq_left hpar]
        refine hsend hu' hv' ?_ hFq
        intro G hG; apply heJ
        rcases hdir with ⟨hlt, _⟩ | ⟨hlt, _⟩
        · simp only [vFst, ite_eq_left hlt] at hG
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hG)))))
        · simp only [vFst, ite_eq_right (show ¬ aAt k < aAt (k + 1) by omega)] at hG
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hG))))
      · have hp1 : (i + 1) % 2 = 0 := by omega
        have hd1 : (i + 1) / 2 = k + 1 := by omega
        have hu' : SN.mkHom fU fV (M.uIter (i + 1)) = M.uVert X (aAt (k + 1)) := by
          rw [hu_m, hfU, ite_eq_left hp1, hd1]
        have hv' : SN.mkHom fU fV (M.vIter N i) = vSnd k := by
          rw [hv_m, hfV i (by omega), ite_eq_right hi'.ne, ite_eq_right hpar]
        refine hsend hu' hv' ?_ hFq
        intro G hG; apply heJ
        rcases hdir with ⟨hlt, heq⟩ | ⟨hlt, heq⟩
        · simp only [vSnd, ite_eq_left hlt] at hG
          have h2 : (eAt k).2 = aAt (k + 1) := by rw [heq]
          rw [← h2] at hG
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hG)))
        · simp only [vSnd, ite_eq_right (show ¬ aAt k < aAt (k + 1) by omega)] at hG
          have h1 : (eAt k).1 = aAt (k + 1) := by rw [heq]
          rw [← h1] at hG
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hG)))))
    · have hu_m := mU (M.uIter i) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      have htL : t ∈ leftCopyElems M.I M.u M.v := by
        split_ifs at ht <;> [exact ht; exact Finset.filter_subset _ _ ht]
      have ht_m := mD t (cL htL)
      by_cases hi0 : i = 0
      · subst hi0
        have hu' : SN.mkHom fU fV (M.uIter 0) = M.u := by rw [hu_m, hfU]; simp [ha0, uVert]
        refine hsend hu' ht_m ?_ hFq
        exact fun G hG ↦ hsupp_sub (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨t, htL, hG⟩)))
      · have hne : M.uIter i ≠ M.u := fun r ↦ hi0 (M.uIter_inj (r.trans M.uIter_zero.symm))
        have hts : t ∈ M.satT := by simpa [hne] using ht
        by_cases hpar : i % 2 = 0
        · have hk : i / 2 ≤ n := by omega
          rcases Finset.mem_insert.mp (ha_mem hk) with har | hflt
          · have hu' : SN.mkHom fU fV (M.uIter i) = M.u := by
              rw [hu_m, hfU, ite_eq_left hpar, har]; simp [uVert]
            refine hsend hu' ht_m ?_ hFq
            exact fun G hG ↦ hsupp_sub (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨t, htL, hG⟩)))
          · refine hsend (hu_m.trans ((hfU i).trans (ite_eq_left hpar))) ht_m ?_ hFq
            exact fun G hG ↦ (Finset.mem_filter.mp hflt).2 (Finset.mem_biUnion.mpr ⟨t, hts, hG⟩)
        · have hk : i / 2 < n := by omega
          refine hsend (hu_m.trans ((hfU i).trans (ite_eq_right hpar))) ht_m ?_ hFq
          exact fun G hG ↦ (he_mem hk).2.1 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, hts, hG⟩))))
    · have hv_m := mV (M.vIter N j) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
      have hwR : w ∈ rightCopyElems M.I M.u M.v := by
        split_ifs at hw <;> [exact hw; exact Finset.filter_subset _ _ hw]
      have hw_m := mD w (cR hwR)
      by_cases hjn : j = 2 * n
      · subst hjn
        refine hsend hw_m (hv_m.trans ((hfV _ hj).trans (ite_eq_left rfl))) ?_ hFq
        exact fun G hG ↦ hsupp_sub
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwR, hG⟩))
      · have h1 : j + 1 ≠ N := by omega
        have hne : M.vIter N j ≠ M.v := fun r ↦ h1 (by
          have := M.vIter_inj (r.trans (M.vIter_of_add_one_eq (n := N) (j := 2 * n) rfl).symm)
          omega)
        have hws : w ∈ M.satW := by simpa [hne] using hw
        have hk : j / 2 < n := by omega
        have heJ := (he_mem hk).2.1
        refine hsend hw_m (hv_m.trans ((hfV j hj).trans (ite_eq_right hjn))) ?_ hFq
        intro G hG; apply heJ
        by_cases hpar : j % 2 = 0 <;> by_cases hlt : aAt (j / 2) < aAt (j / 2 + 1) <;>
          simp only [hpar, ↓reduceIte, vFst, vSnd, hlt] at hG
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨w, hws, hG⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hws, hG⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hws, hG⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨w, hws, hG⟩))

/-- Corollary of **Claim 6.9** and **Proposition 6.6**: every good well-formed subinstance of
`M.graphCoding X` satisfies `Q`. -/
theorem CriticalModel.query_of_isGoodIter {Q : Query σ} (hQ : Q.IsHomClosed)
    (hall : ∀ M' : CriticalModel Q, M'.IsIterable) (M : CriticalModel Q)
    {X : ProbUSTCONInput} {J : DBInstance σ}
    (hwf : M.IsWellFormedIter X J) (hgood : M.IsGoodIter X J) : Q J := by
  obtain ⟨p, hp⟩ := hgood
  exact hQ (M.nStepIteration_isSubinstanceMinimal hQ hall (by omega)).2.1
    (M.hasHom_nStepIteration_of_completeWalk X hwf hp)


end GraphCoding

end Papers.arxiv_2209_11177
