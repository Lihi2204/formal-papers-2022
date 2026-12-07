module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SimpleGraph.RamseyCore
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2203_10120.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Graph Representations and Error/Stall Patterns

This module formalizes Subsections 5.1–5.3 (graph representations and stall pattern
characterizations) of Sukmadji, Martínez-Peñas, and Kschischang (`arXiv:2203.10120v2`):

1. **Multigraph representation**: `zipperMultigraph` and exact vertex degree formula
   `zipperMultigraph_degree_eq`.
2. **Simple graph representation and Example 1**: `zipperSimpleGraph`, `zipperMultigraph_simple`,
   `zipperSimpleGraph_adj_iff_multigraph`, `tiledDiagZipper`, and `example1_diag_graph_adj` /
   `example1_diag_graph_degree`.
3. **Error patterns, stall patterns, and error-pattern graphs**: `extendedErrorCoords`,
   `affectedRows`, `rowErrorCount`, `IsStallPattern`, `errorMultigraph`, `errorSimpleGraph`,
   graph-theoretic edge/degree identities (`card_edgeFinset_errorSimpleGraph`,
   `errorSimpleGraph_degree_eq_rowErrorCount`), and `(t + 1)`-core existence
   (`isStallPattern_hasNonemptyCore`).

## Main declarations

- `Papers.arxiv_2203_10120.zipperMultigraph`,
  `Papers.arxiv_2203_10120.zipperMultigraph_degree_eq`.
- `Papers.arxiv_2203_10120.zipperSimpleGraph`,
  `Papers.arxiv_2203_10120.zipperMultigraph_simple`,
  `Papers.arxiv_2203_10120.zipperSimpleGraph_adj_iff_multigraph`,
  `Papers.arxiv_2203_10120.zipperSimpleGraph_degree_eq_multigraph_degree`,
  `Papers.arxiv_2203_10120.tiledDiagZipper`, `Papers.arxiv_2203_10120.example1_diag_graph_adj`,
  `Papers.arxiv_2203_10120.example1_diag_graph_degree`.
- `Papers.arxiv_2203_10120.extendedErrorCoords`, `Papers.arxiv_2203_10120.affectedRows`,
  `Papers.arxiv_2203_10120.rowErrorCount`,
  `Papers.arxiv_2203_10120.sum_rowErrorCount_affectedRows`,
  `Papers.arxiv_2203_10120.IsStallPattern`, `Papers.arxiv_2203_10120.errorMultigraph`,
  `Papers.arxiv_2203_10120.errorMultigraph_degree_eq_rowErrorCount`,
  `Papers.arxiv_2203_10120.errorSimpleGraph`,
  `Papers.arxiv_2203_10120.card_edgeFinset_errorSimpleGraph`,
  `Papers.arxiv_2203_10120.errorSimpleGraph_degree_eq_rowErrorCount`,
  `Papers.arxiv_2203_10120.isStallPattern_iff_errorSimpleGraph_degree`,
  `Papers.arxiv_2203_10120.isStallPattern_hasNonemptyCore`.

## Source correspondence

- `main.tex` (, lines 785–904):
  - Section 5.1 & Example 1 (, Fig. 11 ):
    `zipperMultigraph`, `zipperMultigraph_degree_eq`, `zipperSimpleGraph`, `tiledDiagZipper`,
    `example1_diag_graph_adj`, `example1_diag_graph_degree`.
  - Section 5.2 & Section 5.3 (graph representation $G_S$): `extendedErrorCoords`,
    `affectedRows`, `rowErrorCount`, `IsStallPattern`, `errorMultigraph`, `errorSimpleGraph`,
    `card_edgeFinset_errorSimpleGraph`, `errorSimpleGraph_degree_eq_rowErrorCount`,
    `isStallPattern_hasNonemptyCore`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function ZipperCode
open scoped Graph

private def castRowFin {Z : ZipperCode} {r i : ℕ} (h : r = i)
    (c : Fin (Z.rowLen r)) : Fin (Z.rowLen i) := ⟨c.1, h ▸ c.2⟩

private lemma castRowFin_mem_virtualPos_iff {Z : ZipperCode} {r i : ℕ} (h : r = i)
    (c : Fin (Z.rowLen r)) : castRowFin h c ∈ Z.virtualPos i ↔ c ∈ Z.virtualPos r := by
  subst h; rfl

private lemma sigma_mk_castRowFin {Z : ZipperCode} {r i : ℕ} (h : r = i)
    (c : Fin (Z.rowLen r)) : (⟨i, castRowFin h c⟩ : Σ k, Fin (Z.rowLen k)) = ⟨r, c⟩ := by
  subst h; rfl

private lemma sigma_rowFin_ext {Z : ZipperCode} {p q : Σ i : ℕ, Fin (Z.rowLen i)}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩; dsimp only at h1 h2; subst h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

private lemma realPos_ext {Z : ZipperCode} {e₁ e₂ : Z.RealPos}
    (h1 : e₁.1.1 = e₂.1.1) (h2 : e₁.1.2.1 = e₂.1.2.1) : e₁ = e₂ :=
  Subtype.ext (sigma_rowFin_ext h1 h2)

private lemma finite_of_equiv {α : Type*} (T : Type*) [Finite T] {S : Set α}
    (e : T ≃ S) : S.Finite :=
  @Set.toFinite _ S (Finite.of_equiv T e)

private lemma set_ncard_equiv {α β : Type*} (S : Set α) (T : Set β) (e : S ≃ T) :
    S.ncard = T.ncard :=
  Set.ncard_congr (fun a ha ↦ (e ⟨a, ha⟩).1) (fun a ha ↦ (e ⟨a, ha⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun b hb ↦ ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩)

/-! ### Multigraph Representation of Zipper Codes -/

/-- Multigraph representation of a zipper code `Z` with bijective interleaver `hbij`: vertices are
row indices `ℕ`, edges are real positions `Z.RealPos`, and each real position `(r, c)` links row
`r` with the row `(realPreimage hbij r c hc).1` holding its unique virtual duplicate. -/
def zipperMultigraph (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver) :
    Graph ℕ Z.RealPos where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e.1.1 ∧ y = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
    (x = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ y = e.1.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1.1, (realPreimage hbij e.1.1 e.1.2 e.2).1, Or.inl ⟨rfl, rfl⟩⟩,
     fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem zipperMultigraph_vertexSet (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver) :
    V(zipperMultigraph Z hbij) = Set.univ := rfl

@[simp] theorem zipperMultigraph_edgeSet (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver) :
    E(zipperMultigraph Z hbij) = Set.univ := rfl

@[simp] theorem zipperMultigraph_isLink (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (e : Z.RealPos) (x y : ℕ) : (zipperMultigraph Z hbij).IsLink e x y ↔
      (x = e.1.1 ∧ y = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
      (x = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ y = e.1.1) := Iff.rfl

@[simp] theorem zipperMultigraph_inc (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (e : Z.RealPos) (x : ℕ) : (zipperMultigraph Z hbij).Inc e x ↔
      x = e.1.1 ∨ x = (realPreimage hbij e.1.1 e.1.2 e.2).1 := by
  refine ⟨fun ⟨_, hy⟩ ↦ ?_, ?_⟩
  · rw [zipperMultigraph_isLink] at hy; tauto
  · rintro (rfl | rfl)
    · exact ⟨(realPreimage hbij e.1.1 e.1.2 e.2).1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e.1.1, Or.inr ⟨rfl, rfl⟩⟩

@[simp] theorem zipperMultigraph_isLoopAt (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (e : Z.RealPos) (x : ℕ) : (zipperMultigraph Z hbij).IsLoopAt e x ↔
      x = e.1.1 ∧ x = (realPreimage hbij e.1.1 e.1.2 e.2).1 := by
  rw [← Graph.isLink_self_iff, zipperMultigraph_isLink]; tauto

private lemma exists_realPos_of_interleaver_nonneg {Z : ZipperCode} {i : ℕ}
    {j : Fin (Z.rowLen i)} (hj : j ∈ Z.virtualPos i) (h0 : ¬ (Z.interleaver i j.1).1 < 0) :
    ∃ e : Z.RealPos, Z.interleaver i j.1 = ((e.1.1 : ℤ), e.1.2.1) := by
  rcases Z.interleaver_maps_to_real i j hj with hneg | ⟨r, c, heq, hc⟩
  · exact absurd hneg h0
  · exact ⟨⟨⟨r, c⟩, hc⟩, heq⟩

private noncomputable def realRowEquiv (Z : ZipperCode) (i : ℕ) :
    {j : Fin (Z.rowLen i) // j ∉ Z.virtualPos i} ≃ {e : Z.RealPos // e.1.1 = i} where
  toFun j := ⟨⟨⟨i, j.1⟩, j.2⟩, rfl⟩
  invFun e := ⟨castRowFin e.2 e.1.1.2, (castRowFin_mem_virtualPos_iff e.2 _).not.mpr e.1.2⟩
  left_inv j := by ext; rfl
  right_inv e := by obtain ⟨⟨⟨r, c⟩, hc⟩, rfl⟩ := e; rfl

private noncomputable def virtualNonnegRowEquiv (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (i : ℕ) :
    {j : Fin (Z.rowLen i) // j ∈ Z.virtualPos i ∧ ¬ (Z.interleaver i j.1).1 < 0} ≃
      {e : Z.RealPos // (realPreimage hbij e.1.1 e.1.2 e.2).1 = i} := by
  refine Equiv.ofBijective (fun j ↦ let hex := exists_realPos_of_interleaver_nonneg j.2.1 j.2.2
    ⟨hex.choose, congrArg Sigma.fst (realPreimage_eq_of_interleaver_eq hbij j.2.1 hex.choose_spec)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨j₁, hj₁, h0₁⟩ ⟨j₂, hj₂, h0₂⟩ heq
    set hex₁ := exists_realPos_of_interleaver_nonneg hj₁ h0₁
    set hex₂ := exists_realPos_of_interleaver_nonneg hj₂ h0₂
    have hchoose : hex₁.choose = hex₂.choose := Subtype.ext_iff.mp heq
    have hinter : Z.interleaver i j₁.1 = Z.interleaver i j₂.1 :=
      hex₁.choose_spec.trans (hchoose ▸ hex₂.choose_spec.symm)
    have hp1 := @realPreimage_eq_of_interleaver_eq Z hbij _ i _ hex₁.choose.2 j₁ hj₁
      hex₁.choose_spec
    have hp2 := @realPreimage_eq_of_interleaver_eq Z hbij _ i _ hex₁.choose.2 j₂ hj₂
      (hinter ▸ hex₁.choose_spec)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (hp1.symm.trans hp2)).2)
  · rintro ⟨e, he⟩; set p := realPreimage hbij e.1.1 e.1.2 e.2
    let j : Fin (Z.rowLen i) := castRowFin he p.2
    have hj : j ∈ Z.virtualPos i :=
      (castRowFin_mem_virtualPos_iff he p.2).mpr (realPreimage_mem_virtualPos hbij _ _ _)
    have hinter : Z.interleaver i j.1 = ((e.1.1 : ℤ), e.1.2.1) := by
      have h1 : (⟨i, j⟩ : Σ k, Fin (Z.rowLen k)) = p := sigma_mk_castRowFin he p.2
      have h2 : Z.interleaver (⟨i, j⟩ : Σ k, Fin (Z.rowLen k)).1
          (⟨i, j⟩ : Σ k, Fin (Z.rowLen k)).2.1 = ((e.1.1 : ℤ), e.1.2.1) := by
        rw [h1]; exact interleaver_realPreimage hbij e.1.1 e.1.2 e.2
      exact h2
    have h0 : ¬ (Z.interleaver i j.1).1 < 0 := by rw [hinter]; omega
    have hprod := (exists_realPos_of_interleaver_nonneg hj h0).choose_spec.symm.trans hinter
    exact ⟨⟨j, hj, h0⟩, Subtype.ext
      (realPos_ext (Nat.cast_injective (Prod.ext_iff.mp hprod).1) (Prod.ext_iff.mp hprod).2)⟩

theorem finite_zipperMultigraph_incidenceSet (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (i : ℕ) :
    ((zipperMultigraph Z hbij).incidenceSet i).Finite := by
  have heq : (zipperMultigraph Z hbij).incidenceSet i = {e : Z.RealPos | e.1.1 = i} ∪
      {e : Z.RealPos | (realPreimage hbij e.1.1 e.1.2 e.2).1 = i} := by
    ext e; simp only [Graph.mem_incidenceSet, zipperMultigraph_inc, Set.mem_union,
      Set.mem_ofPred_eq]; tauto
  exact heq ▸ (finite_of_equiv _ (realRowEquiv Z i)).union
    (finite_of_equiv _ (virtualNonnegRowEquiv Z hbij i))

/-- Exact vertex degree formula for `zipperMultigraph`: vertex `i` has degree equal to the
block length `Z.rowLen i` minus the number of virtual positions in row `i` copied from
negative rows. -/
theorem zipperMultigraph_degree_eq (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (i : ℕ) : (zipperMultigraph Z hbij).degree i = Z.rowLen i -
      {j : Fin (Z.rowLen i) | j ∈ Z.virtualPos i ∧ (Z.interleaver i j.1).1 < 0}.ncard := by
  let A : Set Z.RealPos := {e | e.1.1 = i}
  let B : Set Z.RealPos := {e | (realPreimage hbij e.1.1 e.1.2 e.2).1 = i}
  have hinc : (zipperMultigraph Z hbij).incidenceSet i = A ∪ B := by
    ext e; simp only [Graph.mem_incidenceSet, zipperMultigraph_inc, Set.mem_union,
      Set.mem_ofPred_eq, A, B]; tauto
  have hloop : (zipperMultigraph Z hbij).loopSet i = A ∩ B := by
    ext e; simp only [Graph.mem_loopSet, zipperMultigraph_isLoopAt, Set.mem_inter_iff,
      Set.mem_ofPred_eq, A, B]; tauto
  have hdeg := (zipperMultigraph Z hbij).degree_eq_ncard_add_ncard
    (finite_zipperMultigraph_incidenceSet Z hbij i)
  rw [hinc, hloop, Set.ncard_union_add_ncard_inter A B
    (finite_of_equiv _ (realRowEquiv Z i))
    (finite_of_equiv _ (virtualNonnegRowEquiv Z hbij i))] at hdeg
  let Vpos : Set (Fin (Z.rowLen i)) := {j | j ∈ Z.virtualPos i}
  let Vneg : Set (Fin (Z.rowLen i)) := {j | j ∈ Z.virtualPos i ∧ (Z.interleaver i j.1).1 < 0}
  have hsdiff : Vpos \ Vneg =
      {j : Fin (Z.rowLen i) | j ∈ Z.virtualPos i ∧ ¬ (Z.interleaver i j.1).1 < 0} := by
    ext j; simp [Vpos, Vneg]
  have hsub : Vneg ⊆ Vpos := fun _ hj ↦ hj.1
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite Vpos)
  rw [hsdiff, set_ncard_equiv _ B (virtualNonnegRowEquiv Z hbij i)] at h1
  have hcompl : Vposᶜ = {j : Fin (Z.rowLen i) | j ∉ Z.virtualPos i} := by ext j; simp [Vpos]
  have h2 := Set.ncard_add_ncard_compl Vpos
  rw [hcompl] at h2
  rw [set_ncard_equiv {j : Fin (Z.rowLen i) | j ∉ Z.virtualPos i} A (realRowEquiv Z i),
    Nat.card_fin] at h2
  change B.ncard + {j : Fin (Z.rowLen i) | j ∈ Z.virtualPos i ∧
    (Z.interleaver i j.1).1 < 0}.ncard = Vpos.ncard at h1
  omega

/-! ### Simple Graph Representation and Example 1 -/

/-- Simple graph representation `zipperSimpleGraph Z` on vertex set `ℕ`: distinct rows `u ≠ v`
are adjacent whenever a virtual symbol in row `u` is copied from row `v`, or vice versa. -/
def zipperSimpleGraph (Z : ZipperCode) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ((∃ j ∈ Z.virtualPos u, (Z.interleaver u j.1).1 = v) ∨
    (∃ j ∈ Z.virtualPos v, (Z.interleaver v j.1).1 = u))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

@[simp] theorem zipperSimpleGraph_adj (Z : ZipperCode) (u v : ℕ) :
    (zipperSimpleGraph Z).Adj u v ↔ u ≠ v ∧
      ((∃ j ∈ Z.virtualPos u, (Z.interleaver u j.1).1 = v) ∨
       (∃ j ∈ Z.virtualPos v, (Z.interleaver v j.1).1 = u)) := Iff.rfl

theorem zipperMultigraph_loopless (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsStrictlyCausal) : (zipperMultigraph Z hbij).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩; rw [zipperMultigraph_isLoopAt] at hx; rcases hx with ⟨rfl, hpre⟩
  let p := realPreimage hbij e.1.1 e.1.2 e.2
  have hlt := hsc p.1 p.2 (realPreimage_mem_virtualPos hbij e.1.1 e.1.2 e.2)
  change (Z.interleaver p.1 p.2.1).1 < (p.1 : ℤ) at hlt
  rw [interleaver_realPreimage hbij e.1.1 e.1.2 e.2, ← hpre] at hlt; exact lt_irrefl _ hlt

theorem zipperMultigraph_ne_of_isLink {Z : ZipperCode}
    {hbij : Z.IsBijectiveInterleaver} (hsc : Z.IsStrictlyCausal)
    {e : Z.RealPos} {u v : ℕ} (h : (zipperMultigraph Z hbij).IsLink e u v) : u ≠ v := by
  rintro rfl; exact @Graph.not_isLoopAt _ _ (zipperMultigraph Z hbij)
    (zipperMultigraph_loopless Z hbij hsc) e u h

/-- When `Z` is bijective and scattering, `zipperMultigraph Z hbij` is a simple multigraph. -/
theorem zipperMultigraph_simple (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) : (zipperMultigraph Z hbij).Simple where
  not_isLoopAt := (zipperMultigraph_loopless Z hbij hsc.strictlyCausal).not_isLoopAt
  eq_of_isLink e f x y he hf := by
    rw [zipperMultigraph_isLink] at he hf
    let pe := realPreimage hbij e.1.1 e.1.2 e.2; let pf := realPreimage hbij f.1.1 f.1.2 f.2
    have hpe_inter : Z.interleaver pe.1 pe.2.1 = ((e.1.1 : ℤ), e.1.2.1) :=
      interleaver_realPreimage hbij _ _ _
    have hpf_inter : Z.interleaver pf.1 pf.2.1 = ((f.1.1 : ℤ), f.1.2.1) :=
      interleaver_realPreimage hbij _ _ _
    have hset_e : ({(pe.1 : ℤ), (Z.interleaver pe.1 pe.2.1).1} : Finset ℤ) =
        {(x : ℤ), (y : ℤ)} := by
      rw [hpe_inter]; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [pe, Finset.pair_comm]
    have hset_f : ({(pf.1 : ℤ), (Z.interleaver pf.1 pf.2.1).1} : Finset ℤ) =
        {(x : ℤ), (y : ℤ)} := by
      rw [hpf_inter]; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [pf, Finset.pair_comm]
    have h0 : 0 ≤ (Z.interleaver pe.1 pe.2.1).1 := by rw [hpe_inter]; exact Int.natCast_nonneg _
    obtain ⟨hp1, hp2⟩ := hsc.2 pe.1 pf.1 pe.2 pf.2
      (realPreimage_mem_virtualPos hbij _ _ _) (realPreimage_mem_virtualPos hbij _ _ _)
      h0 (hset_e.trans hset_f.symm)
    have hinter_eq : Z.interleaver pe.1 pe.2.1 = Z.interleaver pf.1 pf.2.1 := by
      rw [sigma_rowFin_ext hp1 hp2]
    rw [hpe_inter, hpf_inter] at hinter_eq
    exact realPos_ext (Nat.cast_injective (Prod.ext_iff.mp hinter_eq).1)
      (Prod.ext_iff.mp hinter_eq).2

private lemma exists_edge_of_virtual_row_eq {Z : ZipperCode}
    (hbij : Z.IsBijectiveInterleaver) {u v : ℕ} {j : Fin (Z.rowLen u)}
    (hj : j ∈ Z.virtualPos u) (hinter : (Z.interleaver u j.1).1 = v) :
    ∃ e : Z.RealPos, (zipperMultigraph Z hbij).IsLink e v u := by
  obtain ⟨e, he⟩ := exists_realPos_of_interleaver_nonneg hj (by rw [hinter]; omega)
  have hr : e.1.1 = v := by
    have h2 := congrArg Prod.fst he.symm; dsimp only at h2; rw [hinter] at h2
    exact Nat.cast_injective h2
  have hpre := @realPreimage_eq_of_interleaver_eq Z hbij _ u _ e.2 j hj he
  exact ⟨e, Or.inl ⟨hr.symm, (congrArg Sigma.fst hpre).symm⟩⟩

/-- For a bijective and scattering zipper code, adjacency in `zipperSimpleGraph Z` coincides with
adjacency in `zipperMultigraph Z hbij`. -/
theorem zipperSimpleGraph_adj_iff_multigraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (u v : ℕ) :
    (zipperSimpleGraph Z).Adj u v ↔ (zipperMultigraph Z hbij).Adj u v := by
  constructor
  · rintro ⟨_, ⟨j, hj, hinter⟩ | ⟨j, hj, hinter⟩⟩
    · obtain ⟨e, he⟩ := exists_edge_of_virtual_row_eq hbij hj hinter; exact ⟨e, he.symm⟩
    · exact exists_edge_of_virtual_row_eq hbij hj hinter
  · rintro ⟨e, he⟩
    have hne : u ≠ v := zipperMultigraph_ne_of_isLink hsc.strictlyCausal he
    rw [zipperMultigraph_isLink] at he; refine ⟨hne, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨(realPreimage hbij e.1.1 e.1.2 e.2).2,
        realPreimage_mem_virtualPos hbij _ _ _, by rw [interleaver_realPreimage]⟩
    · exact Or.inl ⟨(realPreimage hbij e.1.1 e.1.2 e.2).2,
        realPreimage_mem_virtualPos hbij _ _ _, by rw [interleaver_realPreimage]⟩

private lemma simple_multigraph_degree_eq_simpleGraph_degree {E : Type*}
    {G : Graph ℕ E} (hsimp : G.Simple) {H : SimpleGraph ℕ}
    (hadj : ∀ u v, H.Adj u v ↔ G.Adj u v) (i : ℕ)
    (hfin : (G.incidenceSet i).Finite) [Fintype (H.neighborSet i)] : H.degree i = G.degree i := by
  have hdeg_m := G.degree_eq_ncard_add_ncard hfin
  have hloop_empty : G.loopSet i = ∅ := @Graph.loopSet_eq_empty _ _ G hsimp.toLoopless i
  rw [hloop_empty, Set.ncard_empty, add_zero] at hdeg_m
  rw [← SimpleGraph.ncard_neighborSet, hdeg_m]; refine (set_ncard_equiv _ _ ?_).symm
  refine Equiv.ofBijective (fun e ↦
    ⟨e.2.choose, (hadj i _).mpr ⟨e.1, e.2.choose_spec⟩⟩) ⟨?_, ?_⟩
  · rintro e₁ e₂ heq
    have hv : e₁.2.choose = e₂.2.choose := Subtype.ext_iff.mp heq
    exact Subtype.ext (hsimp.eq_of_isLink e₁.2.choose_spec (hv ▸ e₂.2.choose_spec))
  · rintro ⟨v, hv⟩; obtain ⟨e, he⟩ := (hadj i v).mp hv
    exact ⟨⟨e, he.inc_left⟩,
      Subtype.ext (he.right_unique (⟨v, he⟩ : G.Inc e i).choose_spec).symm⟩

/-- For a bijective scattering zipper code, vertex degrees in `zipperSimpleGraph Z` equal
vertex degrees in `zipperMultigraph Z hbij`. -/
theorem zipperSimpleGraph_degree_eq_multigraph_degree (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (i : ℕ)
    [Fintype ((zipperSimpleGraph Z).neighborSet i)] :
    (zipperSimpleGraph Z).degree i = (zipperMultigraph Z hbij).degree i :=
  simple_multigraph_degree_eq_simpleGraph_degree (zipperMultigraph_simple Z hbij hsc)
    (zipperSimpleGraph_adj_iff_multigraph Z hbij hsc) i
    (finite_zipperMultigraph_incidenceSet Z hbij i)

/-- The `w = 1` tiled diagonal zipper code with parameter `m : ℕ`: constant row length `2 * m`,
virtual positions `A_i = {0, ..., m - 1}`, and interleaver `φ(i, j) = (i - j - 1, m + j)`. -/
def tiledDiagZipper (m : ℕ) : ZipperCode where
  rowLen _ := 2 * m; code _ := ⊤; infoSet _ := Set.univ
  isInfoSet _ := TauCeti.isInformationSet_top
  virtualPos _ := {j : Fin (2 * m) | j.1 < m}; virtual_subset_info _ _ _ := Set.mem_univ _
  interleaver i j := ((i : ℤ) - j - 1, m + j)
  interleaver_maps_to_real i j hj := by
    change j.1 < m at hj
    by_cases hneg : (i : ℤ) - j.1 - 1 < 0
    · exact Or.inl hneg
    · exact Or.inr ⟨i - j.1 - 1, ⟨m + j.1, by omega⟩,
        Prod.ext (by dsimp only; omega) (by simp), by simp⟩

@[simp] theorem tiledDiagZipper_rowLen (m i : ℕ) : (tiledDiagZipper m).rowLen i = 2 * m := rfl

/-- Any zipper code with `w = 1` tiled diagonal geometry (`rowLen = 2 * m`, `virtualPos = [m]`,
`φ(i, j) = (i - j - 1, m + j)`) has a bijective interleaver. -/
theorem diag_isBijectiveInterleaver {Z : ZipperCode} (m : ℕ)
    (hlen : ∀ i, Z.rowLen i = 2 * m)
    (hvirt : ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i ↔ j.1 < m)
    (hphi : ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
      Z.interleaver i j.1 = ((i : ℤ) - j.1 - 1, m + j.1)) : Z.IsBijectiveInterleaver := by
  rw [isBijectiveInterleaver_def]; intro r c hc
  have hcm : m ≤ c.1 := Nat.le_of_not_lt fun hlt ↦ hc ((hvirt r c).mpr hlt)
  have hc2m : c.1 < 2 * m := hlen r ▸ c.2
  let jval := c.1 - m; have hjval : jval < m := by omega
  let i := r + jval + 1; let j : Fin (Z.rowLen i) := ⟨jval, by rw [hlen i]; omega⟩
  have hj_virt : j ∈ Z.virtualPos i := (hvirt i j).mpr hjval
  refine ⟨⟨i, j⟩, ⟨hj_virt, ?_⟩, ?_⟩
  · rw [hphi i j hj_virt]
    exact Prod.ext (by dsimp only [i, j, jval]; omega) (by dsimp only [j, jval]; omega)
  · rintro ⟨i', j'⟩ ⟨hj'_virt, hj'_eq⟩; rw [hphi i' j' hj'_virt] at hj'_eq
    have hp1 := (Prod.ext_iff.mp hj'_eq).1; have hp2 := (Prod.ext_iff.mp hj'_eq).2
    have hj'_val : j'.1 = jval := by omega
    have hi'_eq : i' = i := by omega
    subst hi'_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj'_val))

/-- Any zipper code with `w = 1` tiled diagonal geometry has a strictly causal and scattering
interleaver. -/
theorem diag_isScattering {Z : ZipperCode} (m : ℕ)
    (hphi : ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
      Z.interleaver i j.1 = ((i : ℤ) - j.1 - 1, m + j.1)) : Z.IsScattering := by
  rw [isScattering_iff_sameRow_inj]; refine ⟨?_, ?_⟩
  · rw [isStrictlyCausal_def]; intro i j hj; rw [hphi i j hj]; omega
  · intro i j₁ j₂ hj₁ hj₂ _ heq; rw [hphi i j₁ hj₁, hphi i j₂ hj₂] at heq; exact Fin.ext (by omega)

theorem tiledDiagZipper_bijective (m : ℕ) : (tiledDiagZipper m).IsBijectiveInterleaver :=
  diag_isBijectiveInterleaver m (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)

theorem tiledDiagZipper_scattering (m : ℕ) : (tiledDiagZipper m).IsScattering :=
  diag_isScattering m (fun _ _ _ ↦ rfl)

/-- Adjacency characterization for any `w = 1` tiled diagonal zipper code. -/
theorem diag_zipperSimpleGraph_adj {Z : ZipperCode} (m : ℕ)
    (hlen : ∀ i, Z.rowLen i = 2 * m)
    (hvirt : ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i ↔ j.1 < m)
    (hphi : ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
      Z.interleaver i j.1 = ((i : ℤ) - j.1 - 1, m + j.1)) (i k : ℕ) :
    (zipperSimpleGraph Z).Adj i k ↔
      i ≠ k ∧ ((i < k ∧ k ≤ i + m) ∨ (k < i ∧ i ≤ k + m)) := by
  rw [zipperSimpleGraph_adj]; refine and_congr_right fun _ ↦ ?_; constructor
  · rintro (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩)
    · have hjm : j.1 < m := (hvirt i j).mp hj; rw [hphi i j hj] at heq
      exact Or.inr ⟨by omega, by omega⟩
    · have hjm : j.1 < m := (hvirt k j).mp hj; rw [hphi k j hj] at heq
      exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨hik, hki⟩ | ⟨hki, hik⟩)
    · refine Or.inr ⟨⟨k - i - 1, by rw [hlen k]; omega⟩, (hvirt k _).mpr (by dsimp only; omega), ?_⟩
      rw [hphi k _ ((hvirt k _).mpr (by dsimp only; omega))]; dsimp only; omega
    · refine Or.inl ⟨⟨i - k - 1, by rw [hlen i]; omega⟩, (hvirt i _).mpr (by dsimp only; omega), ?_⟩
      rw [hphi i _ ((hvirt i _).mpr (by dsimp only; omega))]; dsimp only; omega

/-- In the `w = 1` tiled diagonal zipper code `tiledDiagZipper m`, distinct vertices `i` and `k`
are adjacent if and only if `1 ≤ |i - k| ≤ m`. -/
theorem example1_diag_graph_adj (m i k : ℕ) :
    (zipperSimpleGraph (tiledDiagZipper m)).Adj i k ↔
      i ≠ k ∧ ((i < k ∧ k ≤ i + m) ∨ (k < i ∧ i ≤ k + m)) :=
  diag_zipperSimpleGraph_adj m (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl) i k

/-- Every vertex in `zipperSimpleGraph (tiledDiagZipper m)` has a finite neighbor set. -/
noncomputable instance instFintypeNeighborSetTiledDiagZipper (m i : ℕ) :
    Fintype ((zipperSimpleGraph (tiledDiagZipper m)).neighborSet i) := by
  refine Set.Finite.fintype ((Finset.range (i + m + 1)).finite_toSet.subset fun k hk ↦ ?_)
  rw [SimpleGraph.mem_neighborSet,
    diag_zipperSimpleGraph_adj m (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)] at hk
  simp only [Finset.mem_coe, Finset.mem_range]; omega

/-- For the `w = 1` tiled diagonal zipper code `tiledDiagZipper m`, every vertex `i ≥ m` has
degree `2 * m` in both the multigraph and the simple graph representations. -/
theorem example1_diag_graph_degree (m : ℕ) {i : ℕ} (hi : m ≤ i) :
    (zipperMultigraph (tiledDiagZipper m) (tiledDiagZipper_bijective m)).degree i = 2 * m ∧
      (zipperSimpleGraph (tiledDiagZipper m)).degree i = 2 * m := by
  have hmult :
      (zipperMultigraph (tiledDiagZipper m) (tiledDiagZipper_bijective m)).degree i = 2 * m := by
    rw [zipperMultigraph_degree_eq]
    have hempty :
        ({j : Fin (2 * m) | j.1 < m ∧ ((i : ℤ) - j.1 - 1) < 0} : Set (Fin (2 * m))) = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hjm; omega
    change 2 * m - ({j : Fin (2 * m) | j.1 < m ∧ ((i : ℤ) - j.1 - 1) < 0} :
        Set (Fin (2 * m))).ncard = 2 * m
    rw [hempty, Set.ncard_empty, Nat.sub_zero]
  exact ⟨hmult, (zipperSimpleGraph_degree_eq_multigraph_degree (tiledDiagZipper m)
    (tiledDiagZipper_bijective m) (tiledDiagZipper_scattering m) i).trans hmult⟩

/-! ### Error Patterns, Stall Patterns, and Error-Pattern Graphs -/

/-- Extended set of error coordinates `S^* = S ∪ ⋃_{s ∈ S} φ⁻¹(s)` combining real error
positions `S` with their unique virtual copies. -/
def extendedErrorCoords (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : Set (Σ i : ℕ, Fin (Z.rowLen i)) :=
  {p | (∃ s ∈ S, p = s.1) ∨ (∃ s ∈ S, p = realPreimage hbij s.1.1 s.1.2 s.2)}

theorem extendedErrorCoords_def (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : extendedErrorCoords Z hbij S =
      {p | (∃ s ∈ S, p = s.1) ∨ (∃ s ∈ S, p = realPreimage hbij s.1.1 s.1.2 s.2)} := rfl

@[simp] theorem mem_extendedErrorCoords (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (p : Σ i : ℕ, Fin (Z.rowLen i)) : p ∈ extendedErrorCoords Z hbij S ↔
      (∃ s ∈ S, p = s.1) ∨ (∃ s ∈ S, p = realPreimage hbij s.1.1 s.1.2 s.2) := Iff.rfl

/-- Set of affected rows `π(S^*) = {i : (i, j) ∈ S^*}` touched by an error pattern `S`. -/
noncomputable def affectedRows (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : Finset ℕ :=
  (S.image fun s ↦ s.1.1) ∪ (S.image fun s ↦ (realPreimage hbij s.1.1 s.1.2 s.2).1)

theorem affectedRows_def (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : affectedRows Z hbij S =
      (S.image fun s ↦ s.1.1) ∪ (S.image fun s ↦ (realPreimage hbij s.1.1 s.1.2 s.2).1) := rfl

@[simp] theorem mem_affectedRows (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (i : ℕ) : i ∈ affectedRows Z hbij S ↔
      (∃ s ∈ S, s.1.1 = i) ∨ (∃ s ∈ S, (realPreimage hbij s.1.1 s.1.2 s.2).1 = i) := by
  simp [affectedRows]

theorem mem_affectedRows_iff_exists_coord (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (i : ℕ) : i ∈ affectedRows Z hbij S ↔
      ∃ j : Fin (Z.rowLen i), (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) ∈ extendedErrorCoords Z hbij S := by
  rw [mem_affectedRows]; constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s.1.2, Or.inl ⟨s, hs, rfl⟩⟩
    · exact ⟨(realPreimage hbij s.1.1 s.1.2 s.2).2, Or.inr ⟨s, hs, rfl⟩⟩
  · rintro ⟨j, ⟨s, hs, hj⟩ | ⟨s, hs, hj⟩⟩
    · exact Or.inl ⟨s, hs, (congrArg Sigma.fst hj).symm⟩
    · exact Or.inr ⟨s, hs, (congrArg Sigma.fst hj).symm⟩

/-- Number of erroneous symbols (both real and virtual) in row `i` under error pattern `S`. -/
noncomputable def rowErrorCount (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (i : ℕ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
    (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) ∈ extendedErrorCoords Z hbij S)

private lemma card_filter_sigma_eq {Z : ZipperCode} (S : Finset Z.RealPos)
    (f : Z.RealPos → Σ r, Fin (Z.rowLen r)) (hf : Function.Injective f) (i : ℕ)
    [DecidablePred fun j : Fin (Z.rowLen i) ↦ ∃ s ∈ S, (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) = f s]
    [DecidablePred fun s : Z.RealPos ↦ (f s).1 = i] :
    #(Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
        ∃ s ∈ S, (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) = f s) = #(S.filter fun s ↦ (f s).1 = i) := by
  refine Finset.card_bij (fun j hj ↦ (Finset.mem_filter.mp hj).2.choose)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2.choose_spec.1,
       (congrArg Sigma.fst (Finset.mem_filter.mp hj).2.choose_spec.2).symm⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2.choose_spec.2
      have h2 := (Finset.mem_filter.mp hj₂).2.choose_spec.2
      rw [heq] at h1; exact eq_of_heq (Sigma.mk.inj (h1.trans h2.symm)).2)
    (fun s hs ↦ by
      obtain ⟨hsS, hsi⟩ := Finset.mem_filter.mp hs
      let j : Fin (Z.rowLen i) := castRowFin hsi (f s).2
      have hj : j ∈ Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
          ∃ s ∈ S, (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) = f s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, s, hsS, sigma_mk_castRowFin hsi (f s).2⟩
      exact ⟨j, hj, hf ((Finset.mem_filter.mp hj).2.choose_spec.2.symm.trans
        (sigma_mk_castRowFin hsi (f s).2))⟩)

theorem rowErrorCount_eq_filter_add_filter (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (i : ℕ) :
    rowErrorCount Z hbij S i =
      #(S.filter fun s ↦ s.1.1 = i) +
        #(S.filter fun s ↦ (realPreimage hbij s.1.1 s.1.2 s.2).1 = i) := by
  classical
  unfold rowErrorCount
  let f₁ : Z.RealPos → Σ r, Fin (Z.rowLen r) := Subtype.val
  let f₂ : Z.RealPos → Σ r, Fin (Z.rowLen r) := fun s ↦ realPreimage hbij s.1.1 s.1.2 s.2
  have hf₂ : Function.Injective f₂ := fun s₁ s₂ heq ↦ by
    obtain ⟨hr, hc⟩ := realPreimage_injective hbij heq; exact realPos_ext hr hc
  let R := Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
    ∃ s ∈ S, (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) = f₁ s
  let V := Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
    ∃ s ∈ S, (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) = f₂ s
  have hunion : (Finset.univ.filter fun j : Fin (Z.rowLen i) ↦
      (⟨i, j⟩ : Σ r, Fin (Z.rowLen r)) ∈ extendedErrorCoords Z hbij S) = R ∪ V := by
    ext j; simp [R, V, f₁, f₂, Finset.filter_or]
  have hdisj : Disjoint R V := by
    rw [Finset.disjoint_left]; rintro j hjR hjV
    obtain ⟨s₁, _, hs₁⟩ := (Finset.mem_filter.mp hjR).2
    obtain ⟨s₂, _, hs₂⟩ := (Finset.mem_filter.mp hjV).2
    have h1 : j = castRowFin (congrArg Sigma.fst hs₁).symm s₁.1.2 :=
      eq_of_heq (Sigma.mk.inj (hs₁.trans (sigma_mk_castRowFin _ s₁.1.2).symm)).2
    have h2 : j = castRowFin (congrArg Sigma.fst hs₂).symm (f₂ s₂).2 :=
      eq_of_heq (Sigma.mk.inj (hs₂.trans (sigma_mk_castRowFin _ (f₂ s₂).2).symm)).2
    have hnv : j ∉ Z.virtualPos i := by rw [h1, castRowFin_mem_virtualPos_iff]; exact s₁.2
    have hv : j ∈ Z.virtualPos i := by
      rw [h2, castRowFin_mem_virtualPos_iff]; exact realPreimage_mem_virtualPos hbij _ _ _
    exact hnv hv
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_sigma_eq S f₁ Subtype.val_injective i, card_filter_sigma_eq S f₂ hf₂ i]

/-- Sum of `rowErrorCount` over all affected rows equals `2 * S.card` for any bijective
interleaver. -/
theorem sum_rowErrorCount_affectedRows (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) :
    ∑ i ∈ affectedRows Z hbij S, rowErrorCount Z hbij S i = 2 * S.card := by
  simp_rw [rowErrorCount_eq_filter_add_filter, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ affectedRows Z hbij S, #(S.filter fun s ↦ s.1.1 = i)) = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_eq_iff.mpr fun s hs ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  have h2 : (∑ i ∈ affectedRows Z hbij S,
      #(S.filter fun s ↦ (realPreimage hbij s.1.1 s.1.2 s.2).1 = i)) = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_eq_iff.mpr fun s hs ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  rw [h1, h2, two_mul]

/-- A nonempty error pattern `S` is a `t`-stall pattern if every affected row contains at least
`t + 1` erroneous symbols. -/
def IsStallPattern (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (t : ℕ) (S : Finset Z.RealPos) : Prop :=
  S.Nonempty ∧ ∀ i ∈ affectedRows Z hbij S, t + 1 ≤ rowErrorCount Z hbij S i

theorem isStallPattern_def (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (t : ℕ) (S : Finset Z.RealPos) : IsStallPattern Z hbij t S =
      (S.Nonempty ∧ ∀ i ∈ affectedRows Z hbij S, t + 1 ≤ rowErrorCount Z hbij S i) := rfl

theorem isStallPattern_iff (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (t : ℕ) (S : Finset Z.RealPos) : IsStallPattern Z hbij t S ↔
      S.Nonempty ∧ ∀ i ∈ affectedRows Z hbij S, t + 1 ≤ rowErrorCount Z hbij S i := Iff.rfl

/-- Multigraph representation `G_S` of an error pattern `S`: vertices are `affectedRows Z hbij S`
and edges are the real error symbols `S`. -/
noncomputable def errorMultigraph (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : Graph ℕ Z.RealPos where
  vertexSet := (affectedRows Z hbij S : Set ℕ)
  edgeSet := (S : Set Z.RealPos)
  IsLink e x y := e ∈ S ∧ ((x = e.1.1 ∧ y = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
    (x = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ y = e.1.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨e.1.1, (realPreimage hbij e.1.1 e.1.2 e.2).1, he, Or.inl ⟨rfl, rfl⟩⟩,
     fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ h := by
    rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h.1))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h.1))

@[simp] theorem errorMultigraph_vertexSet (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : V(errorMultigraph Z hbij S) = (affectedRows Z hbij S : Set ℕ) := rfl

@[simp] theorem errorMultigraph_edgeSet (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : E(errorMultigraph Z hbij S) = (S : Set Z.RealPos) := rfl

@[simp] theorem errorMultigraph_isLink (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (e : Z.RealPos) (x y : ℕ) :
    (errorMultigraph Z hbij S).IsLink e x y ↔ e ∈ S ∧
      ((x = e.1.1 ∧ y = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
       (x = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ y = e.1.1)) := Iff.rfl

theorem errorMultigraph_le_zipperMultigraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) :
    errorMultigraph Z hbij S ≤ zipperMultigraph Z hbij where
  vertexSet_mono _ _ := Set.mem_univ _
  isLink_mono _ _ _ h := h.2

theorem finite_errorMultigraph_incidenceSet (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) (i : ℕ) :
    ((errorMultigraph Z hbij S).incidenceSet i).Finite :=
  S.finite_toSet.subset ((errorMultigraph Z hbij S).incidenceSet_subset_edgeSet i)

/-- Vertex degree in `errorMultigraph Z hbij S` equals `rowErrorCount Z hbij S i` for every
bijective interleaver (even when parallel edges or self-loops are present). -/
theorem errorMultigraph_degree_eq_rowErrorCount (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) (i : ℕ) :
    (errorMultigraph Z hbij S).degree i = rowErrorCount Z hbij S i := by
  classical
  let A : Set Z.RealPos := {e | e ∈ S ∧ e.1.1 = i}
  let B : Set Z.RealPos := {e | e ∈ S ∧ (realPreimage hbij e.1.1 e.1.2 e.2).1 = i}
  have hinc : (errorMultigraph Z hbij S).incidenceSet i = A ∪ B := by
    ext e; simp only [Graph.mem_incidenceSet, Set.mem_union, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro ⟨_, hy⟩; rw [errorMultigraph_isLink] at hy; tauto
    · rintro (⟨heS, rfl⟩ | ⟨heS, rfl⟩)
      · exact ⟨(realPreimage hbij e.1.1 e.1.2 e.2).1, heS, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e.1.1, heS, Or.inr ⟨rfl, rfl⟩⟩
  have hloop : (errorMultigraph Z hbij S).loopSet i = A ∩ B := by
    ext e; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, errorMultigraph_isLink,
      Set.mem_inter_iff, Set.mem_ofPred_eq, A, B]; tauto
  rw [(errorMultigraph Z hbij S).degree_eq_ncard_add_ncard
    (finite_errorMultigraph_incidenceSet Z hbij S i), hinc, hloop,
    Set.ncard_union_add_ncard_inter A B (S.finite_toSet.subset fun _ h ↦ h.1)
      (S.finite_toSet.subset fun _ h ↦ h.1),
    rowErrorCount_eq_filter_add_filter]
  have hAeq : A = (S.filter fun s ↦ s.1.1 = i : Finset Z.RealPos) := by ext e; simp [A]
  have hBeq : B = (S.filter fun s ↦ (realPreimage hbij s.1.1 s.1.2 s.2).1 = i :
      Finset Z.RealPos) := by ext e; simp [B]
  rw [hAeq, hBeq, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- Simple graph representation `G_S` of an error pattern `S`: distinct rows `u ≠ v` are
adjacent whenever an error `e ∈ S` links row `u` with row `v`. -/
def errorSimpleGraph (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ S,
    (u = e.1.1 ∧ v = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
    (u = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ v = e.1.1)
  symm.symm _ _ h := ⟨h.1.symm, by obtain ⟨e, he, hlink⟩ := h.2; exact ⟨e, he, by tauto⟩⟩
  loopless.irrefl _ h := h.1 rfl

@[simp] theorem errorSimpleGraph_adj (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (u v : ℕ) :
    (errorSimpleGraph Z hbij S).Adj u v ↔ u ≠ v ∧ ∃ e ∈ S,
      (u = e.1.1 ∧ v = (realPreimage hbij e.1.1 e.1.2 e.2).1) ∨
      (u = (realPreimage hbij e.1.1 e.1.2 e.2).1 ∧ v = e.1.1) := Iff.rfl

/-- Classical decidability of adjacency in `errorSimpleGraph Z hbij S`. -/
noncomputable instance instDecidableRelErrorSimpleGraphAdj (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) :
    DecidableRel (errorSimpleGraph Z hbij S).Adj := Classical.decRel _

theorem errorSimpleGraph_adj_mem_affectedRows {Z : ZipperCode}
    {hbij : Z.IsBijectiveInterleaver} {S : Finset Z.RealPos} {u v : ℕ}
    (h : (errorSimpleGraph Z hbij S).Adj u v) :
    u ∈ affectedRows Z hbij S ∧ v ∈ affectedRows Z hbij S := by
  obtain ⟨_, e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ heS),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ heS)⟩
  · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ heS),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ heS)⟩

theorem errorSimpleGraph_le_zipperSimpleGraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (S : Finset Z.RealPos) :
    errorSimpleGraph Z hbij S ≤ zipperSimpleGraph Z := by
  intro u v hadj; rw [zipperSimpleGraph_adj_iff_multigraph Z hbij hsc]
  obtain ⟨_, e, _, hlink⟩ := hadj; exact ⟨e, (zipperMultigraph_isLink Z hbij e u v).mpr hlink⟩

/-- Every vertex in `errorSimpleGraph Z hbij S` has a finite neighbor set. -/
noncomputable instance instFintypeNeighborSetErrorSimpleGraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) (v : ℕ) :
    Fintype ((errorSimpleGraph Z hbij S).neighborSet v) :=
  Set.Finite.fintype ((affectedRows Z hbij S).finite_toSet.subset
    fun _ hw ↦ (errorSimpleGraph_adj_mem_affectedRows hw).2)

/-- Unordered endpoint pair `s(i, r) : Sym2 ℕ` associated to a real position `e`. -/
noncomputable def errorEdgeSym2 (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (e : Z.RealPos) : Sym2 ℕ := s(e.1.1, (realPreimage hbij e.1.1 e.1.2 e.2).1)

/-- The edge set of `errorSimpleGraph Z hbij S` is finite. -/
noncomputable instance instFintypeEdgeSetErrorSimpleGraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (S : Finset Z.RealPos) :
    Fintype (errorSimpleGraph Z hbij S).edgeSet := by
  classical
  refine Set.Finite.fintype ((S.image (errorEdgeSym2 Z hbij)).finite_toSet.subset fun p hp ↦ ?_)
  induction p using Sym2.ind with
  | h u v =>
    obtain ⟨_, e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (SimpleGraph.mem_edgeSet _).mp hp
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ heS)
    · rw [Sym2.eq_swap]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ heS)

private lemma errorEdgeSym2_injOn (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) : Function.Injective (errorEdgeSym2 Z hbij) := by
  intro e f hef
  have he : (zipperMultigraph Z hbij).IsLink e e.1.1 (realPreimage hbij e.1.1 e.1.2 e.2).1 :=
    (zipperMultigraph_isLink Z hbij e _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  have hf : (zipperMultigraph Z hbij).IsLink f e.1.1 (realPreimage hbij e.1.1 e.1.2 e.2).1 := by
    rw [zipperMultigraph_isLink]
    rcases Sym2.eq_iff.mp hef.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  exact (zipperMultigraph_simple Z hbij hsc).eq_of_isLink he hf

/-- For a bijective scattering zipper code, the number of edges in `errorSimpleGraph Z hbij S`
equals `S.card` (`|E_S| = |S|`). -/
theorem card_edgeFinset_errorSimpleGraph (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (S : Finset Z.RealPos) :
    #(errorSimpleGraph Z hbij S).edgeFinset = S.card := by
  classical
  have heq : (errorSimpleGraph Z hbij S).edgeFinset = S.image (errorEdgeSym2 Z hbij) := by
    ext p; induction p using Sym2.ind with
    | h u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, errorSimpleGraph_adj,
        Finset.mem_image, errorEdgeSym2, Sym2.eq_iff]
      constructor
      · rintro ⟨_, e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨zipperMultigraph_ne_of_isLink hsc.strictlyCausal
            ((zipperMultigraph_isLink Z hbij e _ _).mpr (Or.inl ⟨rfl, rfl⟩)),
            e, heS, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨zipperMultigraph_ne_of_isLink hsc.strictlyCausal
            ((zipperMultigraph_isLink Z hbij e _ _).mpr (Or.inr ⟨rfl, rfl⟩)),
            e, heS, Or.inr ⟨rfl, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective S (errorEdgeSym2_injOn Z hbij hsc)]

/-- For a bijective scattering zipper code, the vertex degree of row `i` in
`errorSimpleGraph Z hbij S` equals `rowErrorCount Z hbij S i`. -/
theorem errorSimpleGraph_degree_eq_rowErrorCount (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (S : Finset Z.RealPos) (i : ℕ) :
    (errorSimpleGraph Z hbij S).degree i = rowErrorCount Z hbij S i := by
  have hsimp : (errorMultigraph Z hbij S).Simple :=
    (zipperMultigraph_simple Z hbij hsc).anti (errorMultigraph_le_zipperMultigraph Z hbij S)
  rw [← errorMultigraph_degree_eq_rowErrorCount Z hbij S i]
  refine simple_multigraph_degree_eq_simpleGraph_degree hsimp (fun u v ↦ ?_) i
    (finite_errorMultigraph_incidenceSet Z hbij S i)
  rw [errorSimpleGraph_adj]
  constructor
  · rintro ⟨_, e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨e, he⟩
    have hne : u ≠ v := zipperMultigraph_ne_of_isLink hsc.strictlyCausal
      ((errorMultigraph_le_zipperMultigraph Z hbij S).isLink_mono he)
    rw [errorMultigraph_isLink] at he; exact ⟨hne, e, he.1, he.2⟩

/-- Characterization of `IsStallPattern` via degrees in `errorSimpleGraph Z hbij S`. -/
theorem isStallPattern_iff_errorSimpleGraph_degree (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering) (t : ℕ) (S : Finset Z.RealPos) :
    IsStallPattern Z hbij t S ↔
      S.Nonempty ∧ ∀ i ∈ affectedRows Z hbij S, t + 1 ≤ (errorSimpleGraph Z hbij S).degree i := by
  rw [isStallPattern_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ by
    rw [errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S i]

/-- Every `t`-stall pattern induces a nonempty `(t + 1)`-core in `errorSimpleGraph Z hbij S`. -/
theorem isStallPattern_hasNonemptyCore (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering)
    {t : ℕ} {S : Finset Z.RealPos} (hstall : IsStallPattern Z hbij t S) :
    (errorSimpleGraph Z hbij S).HasNonemptyCore (t + 1) := by
  obtain ⟨⟨e₀, he₀⟩, hdeg⟩ := hstall
  let V_S : Finset ℕ := affectedRows Z hbij S
  refine ⟨(⊤ : (errorSimpleGraph Z hbij S).Subgraph).induce (V_S : Set ℕ),
    ⟨e₀.1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀))⟩,
    fun v hv ↦ ?_⟩
  have hsub_eq : ((⊤ : (errorSimpleGraph Z hbij S).Subgraph).induce (V_S : Set ℕ)).neighborSet v =
      (errorSimpleGraph Z hbij S).neighborSet v := by
    ext w; exact ⟨fun hw ↦ hw.2.2,
      fun hw ↦ ⟨hv, Finset.mem_coe.mpr (errorSimpleGraph_adj_mem_affectedRows hw).2, hw⟩⟩
  rw [hsub_eq, SimpleGraph.encard_neighborSet, Nat.cast_le,
    errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S v]
  exact hdeg v (Finset.mem_coe.mp hv)

end Papers.arxiv_2203_10120
