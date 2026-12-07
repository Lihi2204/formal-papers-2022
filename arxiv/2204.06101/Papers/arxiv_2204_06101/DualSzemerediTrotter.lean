module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, "The
   Dirac–Goodman–Pollack Conjecture", arXiv:2204.06101v3, https://arxiv.org/abs/2204.06101v3, DOI:
   https://doi.org/10.1007/s00454-023-00487-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.AckermanCrossing
public import Papers.arxiv_2204_06101.PseudolineArrangements

import PaperLib.Data.Set.DoubleCounting
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Székely's Method and the Dual Szemerédi–Trotter Theorem for Pseudolines

This module formalizes Section 3 (Lemma 2) of Adrian
Dumitrescu, *"The Dirac–Goodman–Pollack Conjecture"* (`arXiv:2204.06101v3`, *Discrete &
Computational Geometry*, 2023), proving the dual Szemerédi–Trotter upper bound on $k$-rich
crossing points of a Euclidean pseudoline arrangement via Székely's graph-drawing method.

## Main definitions and results

- `Papers.arxiv_2204_06101.richVertices`, `Papers.arxiv_2204_06101.richVertexCount`,
  `Papers.arxiv_2204_06101.ConsecutiveOnPseudoline`, `Papers.arxiv_2204_06101.richnessGraph`.
- `Papers.arxiv_2204_06101.IsEuclideanPseudolineArrangement.mul_richVertexCount_le_edgeSet_add`:
  $k \cdot |V_k| \le |E(G)| + n$.
- `Papers.arxiv_2204_06101.richnessGraph_isGoodDrawing`,
  `Papers.arxiv_2204_06101.richnessGraph_isSimpleDrawing_of_le_three`,
  `Papers.arxiv_2204_06101.richnessGraph_topologicalCrossingNumber_le`:
  $\mathrm{cr}(G) \le \binom{n}{2}$.
- `Papers.arxiv_2204_06101.dual_szemeredi_trotter`:
  $|V_k| \le 5 n / k + (125 / 2) n^2 / k^3$ for $5 \le k \le n - 1$ under standard Lean axioms.
- `Papers.arxiv_2204_06101.ackerman_crossing_lemma`,
  `Papers.arxiv_2204_06101.dual_szemeredi_trotter_sharp`:
  Lemma 1 ($1 / 64$ and $1 / 29$ Crossing Lemma bounds) and Lemma 2's
  sharper $k \ge 8$ bound $|V_k| \le 14 n / k + 18.12 \, n^2 / k^3$.
-/

public section

namespace Papers.arxiv_2204_06101

open Complex Set
open scoped unitInterval

/-! ### 1. $k$-Rich Vertices and Székely's Richness Graph -/

section RichnessGraph

/-- The set of $k$-rich crossing vertices of the pseudoline family `f`. -/
@[expose] def richVertices {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ LineArrangement.vertices (pseudolineFamily f) |
    k ≤ LineArrangement.multiplicity (pseudolineFamily f) p}
/-- Definitional unfolding of `richVertices`. -/
lemma richVertices_def {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) :
    richVertices f k = {p ∈ LineArrangement.vertices (pseudolineFamily f) |
      k ≤ LineArrangement.multiplicity (pseudolineFamily f) p} := rfl
/-- Membership characterization for `richVertices`. -/
@[simp, grind =]
lemma mem_richVertices_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ richVertices f k ↔ p ∈ LineArrangement.vertices (pseudolineFamily f) ∧
      k ≤ LineArrangement.multiplicity (pseudolineFamily f) p := Iff.rfl
/-- The number of $k$-rich crossing vertices of `f`. -/
@[expose] noncomputable def richVertexCount {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) : ℕ :=
  (richVertices f k).ncard
/-- Definitional unfolding of `richVertexCount`. -/
lemma richVertexCount_def {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) :
    richVertexCount f k = (richVertices f k).ncard := rfl
/-- Every $k$-rich vertex belongs to `LineArrangement.vertices (pseudolineFamily f)`. -/
lemma richVertices_subset_vertices {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) :
    richVertices f k ⊆ LineArrangement.vertices (pseudolineFamily f) := Set.sep_subset _ _
/-- The set of $k$-rich vertices of any Euclidean pseudoline arrangement is finite. -/
lemma IsEuclideanPseudolineArrangement.finite_richVertices {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) : (richVertices f k).Finite :=
  hf.finite_vertices.subset (richVertices_subset_vertices f k)
/-- Two distinct $k$-rich vertices `u` and `v` are consecutive along pseudoline `i` if both lie
on `pseudolineGraph (f i)` and no $k$-rich vertex on `pseudolineGraph (f i)` has first coordinate
strictly between `u.1 0` and `v.1 0`. -/
@[expose] def ConsecutiveOnPseudoline {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) (i : Fin n)
    (u v : ↥(richVertices f k)) : Prop :=
  u.1 ∈ pseudolineGraph (f i) ∧ v.1 ∈ pseudolineGraph (f i) ∧ u ≠ v ∧
    ∀ w ∈ richVertices f k ∩ pseudolineGraph (f i),
      ¬ (min (u.1 0) (v.1 0) < w 0 ∧ w 0 < max (u.1 0) (v.1 0))
/-- Symmetry of `ConsecutiveOnPseudoline`. -/
lemma ConsecutiveOnPseudoline.symm {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} {i : Fin n}
    {u v : ↥(richVertices f k)} (h : ConsecutiveOnPseudoline f k i u v) :
    ConsecutiveOnPseudoline f k i v u := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun w hw hbtw ↦ h.2.2.2 w hw ?_⟩; rwa [min_comm, max_comm]
/-- Distinct points on the same pseudoline `pseudolineGraph g` have distinct first coordinates. -/
lemma ne_zero_coord_of_mem_pseudolineGraph {g : ℝ → ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ pseudolineGraph g) (hq : q ∈ pseudolineGraph g) (hpq : p ≠ q) : p 0 ≠ q 0 := by
  intro hx; apply hpq; rw [euclideanSpace_fin2_eq_mkPoint p, euclideanSpace_fin2_eq_mkPoint q]
  exact mkPoint_inj.mpr ⟨hx, hp.trans (hx ▸ hq.symm)⟩
/-- Consecutive $k$-rich vertices along a pseudoline have distinct first coordinates. -/
lemma ConsecutiveOnPseudoline.ne_x {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} {i : Fin n}
    {u v : ↥(richVertices f k)} (h : ConsecutiveOnPseudoline f k i u v) : u.1 0 ≠ v.1 0 :=
  ne_zero_coord_of_mem_pseudolineGraph h.1 h.2.1 (Subtype.coe_ne_coe.mpr h.2.2.1)
/-- In a Euclidean pseudoline arrangement, at most one pseudoline passes through two distinct
points. -/
lemma IsEuclideanPseudolineArrangement.unique_pseudoline_of_mem {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {i j : Fin n} (hpi : p ∈ pseudolineGraph (f i)) (hqi : q ∈ pseudolineGraph (f i))
    (hpj : p ∈ pseudolineGraph (f j)) (hqj : q ∈ pseudolineGraph (f j)) : i = j := by
  by_contra hij; exact hpq ((hf.eq_crossingPoint_of_mem hij hpi hpj).trans
    (hf.eq_crossingPoint_of_mem hij hqi hqj).symm)

/-- Székely's simple graph on `richVertices f k`, joining consecutive $k$-rich vertices along
each pseudoline of `f`. -/
@[expose] def richnessGraph {n : ℕ} {f : Fin n → ℝ → ℝ}
    (_hf : IsEuclideanPseudolineArrangement f) (k : ℕ) : SimpleGraph ↥(richVertices f k) where
  Adj u v := ∃ i : Fin n, ConsecutiveOnPseudoline f k i u v
  symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h.2.2.1 rfl⟩

/-- Adjacency characterization for `richnessGraph`. -/
lemma richnessGraph_adj_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {hf : IsEuclideanPseudolineArrangement f} {k : ℕ} {u v : ↥(richVertices f k)} :
    (richnessGraph hf k).Adj u v ↔ ∃ i : Fin n, ConsecutiveOnPseudoline f k i u v := Iff.rfl

/-- The unique pseudoline index `i : Fin n` joining two adjacent $k$-rich vertices. -/
@[expose] noncomputable def IsEuclideanPseudolineArrangement.edgePseudoline
    {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) : Fin n := h.choose

/-- Specification of `edgePseudoline`. -/
lemma IsEuclideanPseudolineArrangement.edgePseudoline_spec {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) : ConsecutiveOnPseudoline f k (hf.edgePseudoline k h) u v :=
  h.choose_spec

/-- Uniqueness of `edgePseudoline`: any pseudoline containing both endpoints equals
`edgePseudoline`. -/
lemma IsEuclideanPseudolineArrangement.edgePseudoline_eq_of_mem {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) {i : Fin n}
    (hui : u.1 ∈ pseudolineGraph (f i)) (hvi : v.1 ∈ pseudolineGraph (f i)) :
    i = hf.edgePseudoline k h :=
  have hsp := hf.edgePseudoline_spec k h
  hf.unique_pseudoline_of_mem (Subtype.coe_ne_coe.mpr hsp.2.2.1) hui hvi hsp.1 hsp.2.1

/-- Symmetry of `edgePseudoline`. -/
lemma IsEuclideanPseudolineArrangement.edgePseudoline_symm {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) : hf.edgePseudoline k h.symm = hf.edgePseudoline k h :=
  have hsp := hf.edgePseudoline_spec k h; (hf.edgePseudoline_eq_of_mem k h.symm hsp.2.1 hsp.1).symm

/-- Two distinct edges along the same pseudoline `i : Fin n` have disjoint open first-coordinate
intervals. -/
lemma disjoint_Ioo_x_of_consecutive {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} {i : Fin n}
    {u₁ v₁ u₂ v₂ : ↥(richVertices f k)}
    (h₁ : ConsecutiveOnPseudoline f k i u₁ v₁) (h₂ : ConsecutiveOnPseudoline f k i u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint (Ioo (min (u₁.1 0) (v₁.1 0)) (max (u₁.1 0) (v₁.1 0)))
      (Ioo (min (u₂.1 0) (v₂.1 0)) (max (u₂.1 0) (v₂.1 0))) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hno : ∀ {a₁ b₁ a₂ b₂ : ↥(richVertices f k)},
      ConsecutiveOnPseudoline f k i a₁ b₁ → ConsecutiveOnPseudoline f k i a₂ b₂ →
      x ∈ Ioo (min (a₁.1 0) (b₁.1 0)) (max (a₁.1 0) (b₁.1 0)) →
      x ∈ Ioo (min (a₂.1 0) (b₂.1 0)) (max (a₂.1 0) (b₂.1 0)) →
      min (a₂.1 0) (b₂.1 0) ≤ min (a₁.1 0) (b₁.1 0) ∧
        max (a₁.1 0) (b₁.1 0) ≤ max (a₂.1 0) (b₂.1 0) := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hxa₁ hxa₂
    have hlo : ∀ w ∈ richVertices f k ∩ pseudolineGraph (f i), w 0 < x →
        w 0 ≤ min (a₁.1 0) (b₁.1 0) := fun w hw hwlt ↦
      by_contra fun hlt ↦ ha₁.2.2.2 w hw ⟨not_le.mp hlt, hwlt.trans hxa₁.2⟩
    have hhi : ∀ w ∈ richVertices f k ∩ pseudolineGraph (f i), x < w 0 →
        max (a₁.1 0) (b₁.1 0) ≤ w 0 := fun w hw hwgt ↦
      by_contra fun hlt ↦ ha₁.2.2.2 w hw ⟨hxa₁.1.trans hwgt, not_le.mp hlt⟩
    exact ⟨min_le_iff.mpr (Or.imp (hlo a₂.1 ⟨a₂.2, ha₂.1⟩) (hlo b₂.1 ⟨b₂.2, ha₂.2.1⟩)
        (min_lt_iff.mp hxa₂.1)),
      le_max_iff.mpr (Or.imp (hhi a₂.1 ⟨a₂.2, ha₂.1⟩) (hhi b₂.1 ⟨b₂.2, ha₂.2.1⟩)
        (lt_max_iff.mp hxa₂.2))⟩
  obtain ⟨hmin2, hmax1⟩ := hno h₁ h₂ hx₁ hx₂; obtain ⟨hmin1, hmax2⟩ := hno h₂ h₁ hx₂ hx₁
  have hmin := le_antisymm hmin1 hmin2; have hmax := le_antisymm hmax1 hmax2
  have hinj : ∀ a b : ↥(richVertices f k),
      a.1 ∈ pseudolineGraph (f i) → b.1 ∈ pseudolineGraph (f i) → a.1 0 = b.1 0 → a = b :=
    fun a b ha hb hxab ↦ by_contra fun hab ↦
      ne_zero_coord_of_mem_pseudolineGraph ha hb (Subtype.coe_ne_coe.mpr hab) hxab
  rcases le_total (u₁.1 0) (v₁.1 0) with h1 | h1 <;> rcases le_total (u₂.1 0) (v₂.1 0) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at hmin; rw [max_eq_right h1, max_eq_right h2] at hmax
    exact hne (by rw [hinj u₁ u₂ h₁.1 h₂.1 hmin, hinj v₁ v₂ h₁.2.1 h₂.2.1 hmax])
  · rw [min_eq_left h1, min_eq_right h2] at hmin; rw [max_eq_right h1, max_eq_left h2] at hmax
    exact hne (by rw [hinj u₁ v₂ h₁.1 h₂.2.1 hmin, hinj v₁ u₂ h₁.2.1 h₂.1 hmax, Sym2.eq_swap])
  · rw [min_eq_right h1, min_eq_left h2] at hmin; rw [max_eq_left h1, max_eq_right h2] at hmax
    exact hne (by rw [hinj v₁ u₂ h₁.2.1 h₂.1 hmin, hinj u₁ v₂ h₁.1 h₂.2.1 hmax, Sym2.eq_swap])
  · rw [min_eq_right h1, min_eq_right h2] at hmin; rw [max_eq_left h1, max_eq_left h2] at hmax
    exact hne (by rw [hinj v₁ v₂ h₁.2.1 h₂.2.1 hmin, hinj u₁ u₂ h₁.1 h₂.1 hmax])

end RichnessGraph

/-! ### 2. Double-Counting Edge Lower Bound -/

section EdgeLowerBound

/-- The edges of `richnessGraph hf k` lying along pseudoline `i : Fin n`. -/
@[expose] def pseudolineEdges {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) (i : Fin n) :
    Set (Sym2 ↥(richVertices f k)) :=
  {e ∈ (richnessGraph hf k).edgeSet | ∀ u ∈ e, u.1 ∈ pseudolineGraph (f i)}

private lemma ncard_pseudolineGraph_eq_multiplicity {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (p : EuclideanSpace ℝ (Fin 2)) :
    {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard =
      LineArrangement.multiplicity (pseudolineFamily f) p := by
  have himg : (fun i : Fin n ↦ pseudolineGraph (f i)) ''
      {i : Fin n | p ∈ pseudolineGraph (f i)} = {L ∈ pseudolineFamily f | p ∈ L} := by
    ext L; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_pseudolineFamily_iff]
    exact ⟨fun ⟨i, hpi, hL⟩ ↦ ⟨⟨i, hL⟩, hL ▸ hpi⟩, fun ⟨⟨i, hL⟩, hpL⟩ ↦ ⟨i, hL.symm ▸ hpL, hL⟩⟩
  rw [LineArrangement.multiplicity_def, ← himg,
    Set.ncard_image_of_injective _ hf.injective_pseudolineGraph]

private lemma pairwiseDisjoint_pseudolineEdges {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (pseudolineEdges hf k) := by
  intro i _ j _ hij; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro e hei hej
  induction e using Sym2.ind with | _ u v =>
    exact hij (hf.unique_pseudoline_of_mem
      (Subtype.coe_ne_coe.mpr ((richnessGraph hf k).ne_of_adj hei.1))
      (hei.2 u (Sym2.mem_mk_left u v)) (hei.2 v (Sym2.mem_mk_right u v))
      (hej.2 u (Sym2.mem_mk_left u v)) (hej.2 v (Sym2.mem_mk_right u v)))

private lemma iUnion_pseudolineEdges {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    (⋃ i : Fin n, pseudolineEdges hf k i) = (richnessGraph hf k).edgeSet := by
  ext e; simp only [Set.mem_iUnion, pseudolineEdges, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    have hadj : (richnessGraph hf k).Adj u v := he
    exact ⟨hf.edgePseudoline k hadj, he, fun w hw ↦
      Sym2.mem_iff.mp hw |>.elim (fun e ↦ e ▸ (hf.edgePseudoline_spec k hadj).1)
        (fun e ↦ e ▸ (hf.edgePseudoline_spec k hadj).2.1)⟩

private lemma ncard_edgeSet_richnessGraph_eq_sum {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    (richnessGraph hf k).edgeSet.ncard = ∑ i : Fin n, (pseudolineEdges hf k i).ncard := by
  classical
  let instFinV : Finite ↥(richVertices f k) := (hf.finite_richVertices k).to_subtype
  have hfin : ∀ i : Fin n, (pseudolineEdges hf k i).Finite := fun _ ↦ Set.toFinite _
  have hE : (richnessGraph hf k).edgeSet.Finite := Set.toFinite _
  have heq : hE.toFinset = Finset.univ.biUnion (fun i : Fin n ↦ (hfin i).toFinset) := by
    ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← iUnion_pseudolineEdges hf k, Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card _ hE, heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card _ (hfin i)).symm
  · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e hei hej
    exact Set.disjoint_left.mp (pairwiseDisjoint_pseudolineEdges hf k (Set.mem_univ i)
      (Set.mem_univ j) hij) ((hfin i).mem_toFinset.mp hei) ((hfin j).mem_toFinset.mp hej)

private lemma ncard_richVertices_inter_le_pseudolineEdges_add_one {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) (i : Fin n) :
    (richVertices f k ∩ pseudolineGraph (f i)).ncard ≤ (pseudolineEdges hf k i).ncard + 1 := by
  classical
  let S := richVertices f k ∩ pseudolineGraph (f i)
  have hS : S.Finite := (hf.finite_richVertices k).inter_of_left _
  let X : Finset ℝ := hS.toFinset.image (fun p ↦ p 0)
  have hinjX : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hS.toFinset :=
    fun _ hp _ hq hpq ↦ by_contra fun hne ↦ ne_zero_coord_of_mem_pseudolineGraph
      (hS.mem_toFinset.mp hp).2 (hS.mem_toFinset.mp hq).2 hne hpq
  have hXcard : X.card = S.ncard := by
    rw [Finset.card_image_of_injOn hinjX, Set.ncard_eq_toFinset_card _ hS]
  let emb : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
  have hlift : ∀ idx : Fin X.card,
      ∃ p : ↥(richVertices f k), p.1 ∈ pseudolineGraph (f i) ∧ p.1 0 = emb idx := fun idx ↦ by
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl idx)
    exact ⟨⟨p, (hS.mem_toFinset.mp hp).1⟩, (hS.mem_toFinset.mp hp).2, hpx⟩
  let pt : Fin X.card → ↥(richVertices f k) := fun idx ↦ (hlift idx).choose
  have hpt_mem : ∀ idx, (pt idx).1 ∈ pseudolineGraph (f i) := fun idx ↦ (hlift idx).choose_spec.1
  have hpt_x : ∀ idx, (pt idx).1 0 = emb idx := fun idx ↦ (hlift idx).choose_spec.2
  let u : Fin (X.card - 1) → ↥(richVertices f k) := fun r ↦ pt ⟨r.1, by omega⟩
  let v : Fin (X.card - 1) → ↥(richVertices f k) := fun r ↦ pt ⟨r.1 + 1, by omega⟩
  let φ : Fin (X.card - 1) → Sym2 ↥(richVertices f k) := fun r ↦ s(u r, v r)
  have hcons : ∀ r : Fin (X.card - 1), ConsecutiveOnPseudoline f k i (u r) (v r) := by
    intro r; have hlt : emb ⟨r.1, by omega⟩ < emb ⟨r.1 + 1, by omega⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hne : u r ≠ v r := fun h ↦ by
      have h0 : (u r).1 0 = (v r).1 0 := congrArg (fun z : ↥(richVertices f k) ↦ z.1 0) h
      dsimp only [u, v] at h0; rw [hpt_x, hpt_x] at h0; linarith
    refine ⟨hpt_mem _, hpt_mem _, hne, fun w hw hbtw ↦ ?_⟩
    dsimp only [u, v] at hbtw; rw [hpt_x, hpt_x, min_eq_left hlt.le, max_eq_right hlt.le] at hbtw
    obtain ⟨m, hmx⟩ : w 0 ∈ Set.range emb :=
      (Finset.range_orderEmbOfFin X rfl).symm ▸ Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hw)
    have hrm : r.1 < m.1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp (hmx.symm ▸ hbtw.1))
    have hmr : m.1 < r.1 + 1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp (hmx ▸ hbtw.2)); omega
  have hφ_mem : Set.range φ ⊆ pseudolineEdges hf k i := by
    rintro _ ⟨r, rfl⟩; exact ⟨⟨i, hcons r⟩, fun w hw ↦
      Sym2.mem_iff.mp hw |>.elim (fun e ↦ e ▸ (hcons r).1) (fun e ↦ e ▸ (hcons r).2.1)⟩
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    have hlt₁ : emb ⟨r₁.1, by omega⟩ < emb ⟨r₁.1 + 1, by omega⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlt₂ : emb ⟨r₂.1, by omega⟩ < emb ⟨r₂.1 + 1, by omega⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hmin_eq : min ((u r₁).1 0) ((v r₁).1 0) = min ((u r₂).1 0) ((v r₂).1 0) := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, min_comm]
    dsimp only [u, v] at hmin_eq
    rw [hpt_x, hpt_x, hpt_x, hpt_x, min_eq_left hlt₁.le, min_eq_left hlt₂.le] at hmin_eq
    exact Fin.ext (congrArg (fun idx : Fin X.card ↦ idx.1) (emb.injective hmin_eq))
  let instFinV : Finite ↥(richVertices f k) := (hf.finite_richVertices k).to_subtype
  have hle := Set.ncard_le_ncard hφ_mem (Set.toFinite _)
  rw [Set.ncard_range_of_injective hφ_inj, Nat.card_fin, hXcard] at hle
  dsimp only [S] at hle; omega

/-- Double-counting edge lower bound for Székely's richness graph:
$k \cdot |V_k| \le |E(G)| + n$. -/
theorem IsEuclideanPseudolineArrangement.mul_richVertexCount_le_edgeSet_add
    {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    k * richVertexCount f k ≤ (richnessGraph hf k).edgeSet.ncard + n := by
  have hVk : (richVertices f k).Finite := hf.finite_richVertices k
  have hdc := PaperLib.Set.finsum_ncard_rel_eq_finsum_ncard_rel hVk (Set.finite_univ (α := Fin n))
    (fun p (i : Fin n) ↦ p ∈ pseudolineGraph (f i))
  have hdc' : (∑ᶠ p ∈ richVertices f k, {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard) =
      ∑ᶠ i ∈ (Set.univ : Set (Fin n)),
        {p ∈ richVertices f k | p ∈ pseudolineGraph (f i)}.ncard := by
    simpa only [Set.mem_univ, true_and] using hdc
  have hleft : k * richVertexCount f k ≤
      ∑ᶠ p ∈ richVertices f k, {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hVk, richVertexCount_def,
      Set.ncard_eq_toFinset_card _ hVk]
    calc k * hVk.toFinset.card = ∑ _ ∈ hVk.toFinset, k := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ hVk.toFinset, {i : Fin n | p ∈ pseudolineGraph (f i)}.ncard :=
          Finset.sum_le_sum fun p hp ↦ by
            rw [ncard_pseudolineGraph_eq_multiplicity hf p]; exact (hVk.mem_toFinset.mp hp).2
  have hright : (∑ᶠ i ∈ (Set.univ : Set (Fin n)),
      {p ∈ richVertices f k | p ∈ pseudolineGraph (f i)}.ncard) ≤
      (richnessGraph hf k).edgeSet.ncard + n := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.finite_univ (α := Fin n)),
      Set.Finite.toFinset_univ, ncard_edgeSet_richnessGraph_eq_sum hf k]
    calc (∑ i : Fin n, {p ∈ richVertices f k | p ∈ pseudolineGraph (f i)}.ncard) ≤
          ∑ i : Fin n, ((pseudolineEdges hf k i).ncard + 1) :=
          Finset.sum_le_sum fun i _ ↦ ncard_richVertices_inter_le_pseudolineEdges_add_one hf k i
      _ = (∑ i : Fin n, (pseudolineEdges hf k i).ncard) + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  exact hleft.trans (hdc'.le.trans hright)

end EdgeLowerBound

/-! ### 3. Planar Pseudoline Drawing and Topological Crossing Bound -/

section PlanarDrawing

/-- Complex-plane vertex placement sending `u : ↥(richVertices f k)` to `u.1 0 + u.1 1 * I`. -/
@[expose] noncomputable def richnessVertexPos {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ}
    (u : ↥(richVertices f k)) : ℂ := ⟨u.1 0, u.1 1⟩

/-- Expansion of `richnessVertexPos` as `x + y * Complex.I`. -/
lemma richnessVertexPos_eq {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} (u : ↥(richVertices f k)) :
    richnessVertexPos u = (u.1 0 : ℂ) + (u.1 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [richnessVertexPos]

/-- Vertex placement `richnessVertexPos` is injective. -/
lemma richnessVertexPos_injective {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ} :
    Function.Injective (richnessVertexPos (f := f) (k := k)) := by
  intro u v huv; apply Subtype.ext
  rw [euclideanSpace_fin2_eq_mkPoint u.1, euclideanSpace_fin2_eq_mkPoint v.1, mkPoint_inj]
  exact ⟨congrArg Complex.re huv, congrArg Complex.im huv⟩

/-- Continuous path tracing an edge along any continuous curve family `g` agreeing with `f` at
the $k$-rich vertices. -/
@[expose] noncomputable def curveEdgePath {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hagree : ∀ u : ↥(richVertices f k), ∀ i, u.1 ∈ pseudolineGraph (f i) → g i (u.1 0) = u.1 1)
    {u v : ↥(richVertices f k)} (h : (richnessGraph hf k).Adj u v) :
    _root_.Path (richnessVertexPos u) (richnessVertexPos v) where
  toFun t := let x := (1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0; ⟨x, g (hf.edgePseudoline k h) x⟩
  continuous_toFun := by
    have hc : Continuous (fun t : I ↦ (1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0) := by fun_prop
    have hc2 := (hg (hf.edgePseudoline k h)).comp hc
    have heq : (fun t : I ↦ (⟨(1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0,
        g (hf.edgePseudoline k h) ((1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0)⟩ : ℂ)) =
        fun t : I ↦ (((1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0 : ℝ) : ℂ) +
          ((g (hf.edgePseudoline k h) ((1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0) : ℝ) : ℂ) *
            Complex.I := by funext t; apply Complex.ext <;> simp
    rw [heq]; fun_prop
  source' := by
    apply Complex.ext <;> simp [richnessVertexPos, hagree u _ (hf.edgePseudoline_spec k h).1]
  target' := by
    apply Complex.ext <;> simp [richnessVertexPos, hagree v _ (hf.edgePseudoline_spec k h).2.1]

/-- Canonical edge path tracing each edge of `richnessGraph hf k` along its unique pseudoline in
`f`. -/
@[expose] noncomputable def richnessEdgePath {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) : _root_.Path (richnessVertexPos u) (richnessVertexPos v) :=
  curveEdgePath hf k hf.continuous (fun _ _ hi ↦ hi.symm) h

/-- Evaluation formula for `richnessEdgePath`. -/
lemma richnessEdgePath_apply {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {u v : ↥(richVertices f k)}
    (h : (richnessGraph hf k).Adj u v) (t : I) :
    richnessEdgePath hf k h t =
      ((1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0 : ℂ) +
        (f (hf.edgePseudoline k h) ((1 - (t : ℝ)) * u.1 0 + (t : ℝ) * v.1 0) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [richnessEdgePath, curveEdgePath]

private lemma curveEdgePath_injective {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hagree : ∀ u : ↥(richVertices f k), ∀ i, u.1 ∈ pseudolineGraph (f i) → g i (u.1 0) = u.1 1)
    {u v : ↥(richVertices f k)} (h : (richnessGraph hf k).Adj u v) :
    Function.Injective (curveEdgePath hf k hg hagree h) := by
  intro s t hst; have hre := congrArg Complex.re hst
  dsimp only [curveEdgePath, Path.coe_mk_mk] at hre
  have hne : v.1 0 - u.1 0 ≠ 0 := sub_ne_zero.mpr (hf.edgePseudoline_spec k h).ne_x.symm
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    ((s : ℝ) - (t : ℝ)) * (v.1 0 - u.1 0) = 0)).resolve_right hne))

private lemma curveEdgePath_range_symm {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hagree : ∀ u : ↥(richVertices f k), ∀ i, u.1 ∈ pseudolineGraph (f i) → g i (u.1 0) = u.1 1)
    {u v : ↥(richVertices f k)} (h : (richnessGraph hf k).Adj u v) :
    Set.range (curveEdgePath hf k hg hagree h.symm) =
      Set.range (curveEdgePath hf k hg hagree h) := by
  have heq_curve (t : I) : curveEdgePath hf k hg hagree h.symm (unitInterval.symm t) =
      curveEdgePath hf k hg hagree h t := by
    apply Complex.ext <;>
      simp only [curveEdgePath, Path.coe_mk_mk, unitInterval.coe_symm_eq,
        hf.edgePseudoline_symm k h] <;> ring_nf
  ext z; simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, by rw [← heq_curve, unitInterval.symm_symm, ht]⟩,
    fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, by rw [heq_curve, ht]⟩⟩

private lemma mem_curveEdgePath_image_Ioo_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i))
    (hagree : ∀ u : ↥(richVertices f k), ∀ i, u.1 ∈ pseudolineGraph (f i) → g i (u.1 0) = u.1 1)
    {u v : ↥(richVertices f k)} (h : (richnessGraph hf k).Adj u v) (z : ℂ) :
    z ∈ curveEdgePath hf k hg hagree h '' Ioo (0 : I) 1 ↔
      z.re ∈ Ioo (min (u.1 0) (v.1 0)) (max (u.1 0) (v.1 0)) ∧
        z.im = g (hf.edgePseudoline k h) z.re := by
  have hxne := (hf.edgePseudoline_spec k h).ne_x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩; have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    refine ⟨?_, rfl⟩; rcases lt_or_gt_of_ne hxne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; dsimp only [curveEdgePath, Path.coe_mk_mk]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; dsimp only [curveEdgePath, Path.coe_mk_mk]
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy⟩
    let tr : ℝ := (z.re - u.1 0) / (v.1 0 - u.1 0); have htr : tr ∈ Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx
        have hpos : 0 < v.1 0 - u.1 0 := sub_pos.mpr hlt
        exact ⟨div_pos (sub_pos.mpr hx.1) hpos, (div_lt_one hpos).mpr (by linarith [hx.2])⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hx
        have hneg : v.1 0 - u.1 0 < 0 := sub_neg.mpr hgt
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hx.2) hneg,
          (div_lt_one_of_neg hneg).mpr (by linarith [hx.1])⟩
    have hlin : (1 - tr) * u.1 0 + tr * v.1 0 = z.re := by
      dsimp only [tr]; field_simp [sub_ne_zero.mpr hxne.symm]; ring
    refine ⟨⟨tr, htr.1.le, htr.2.le⟩, ⟨htr.1, htr.2⟩, Complex.ext hlin ?_⟩
    dsimp only [curveEdgePath, Path.coe_mk_mk]; rw [hlin, hy]

private lemma mem_richnessEdgePath_image_Ioo_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ)
    {u v : ↥(richVertices f k)} (h : (richnessGraph hf k).Adj u v) (z : ℂ) :
    z ∈ richnessEdgePath hf k h '' Ioo (0 : I) 1 ↔
      z.re ∈ Ioo (min (u.1 0) (v.1 0)) (max (u.1 0) (v.1 0)) ∧
        z.im = f (hf.edgePseudoline k h) z.re :=
  mem_curveEdgePath_image_Ioo_iff hf k hf.continuous (fun _ _ hi ↦ hi.symm) h z

/-- The canonical pseudoline drawing `(richnessVertexPos, fun _ _ h ↦ richnessEdgePath hf k h)` is
a good topological drawing of `richnessGraph hf k` in `ℂ`. -/
theorem richnessGraph_isGoodDrawing {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    (richnessGraph hf k).IsGoodDrawing richnessVertexPos (fun _ _ h ↦ richnessEdgePath hf k h) := by
  refine ⟨richnessVertexPos_injective,
    fun _ _ h ↦ curveEdgePath_injective hf k hf.continuous (fun _ _ hi ↦ hi.symm) h,
    fun _ _ h ↦ curveEdgePath_range_symm hf k hf.continuous (fun _ _ hi ↦ hi.symm) h, ?_, ?_⟩
  · intro u v h w hw; rw [mem_richnessEdgePath_image_Ioo_iff] at hw
    exact (hf.edgePseudoline_spec k h).2.2.2 w.1 ⟨w.2, hw.2⟩ hw.1
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    rw [Set.disjoint_left]; intro z hz₁ hz₂; rw [mem_richnessEdgePath_image_Ioo_iff] at hz₁ hz₂
    have hsp₁ := hf.edgePseudoline_spec k h; have hsp₂ := hf.edgePseudoline_spec k h'
    have hw_mem₁ : w.1 ∈ pseudolineGraph (f (hf.edgePseudoline k h)) :=
      Sym2.mem_iff.mp hw₁ |>.elim (fun e ↦ e ▸ hsp₁.1) (fun e ↦ e ▸ hsp₁.2.1)
    have hw_mem₂ : w.1 ∈ pseudolineGraph (f (hf.edgePseudoline k h')) :=
      Sym2.mem_iff.mp hw₂ |>.elim (fun e ↦ e ▸ hsp₂.1) (fun e ↦ e ▸ hsp₂.2.1)
    by_cases hij : hf.edgePseudoline k h = hf.edgePseudoline k h'
    · rw [← hij] at hsp₂
      exact Set.disjoint_left.mp (disjoint_Ioo_x_of_consecutive hsp₁ hsp₂ hne) hz₁.1 hz₂.1
    · have hp_eq : mkPoint z.re z.im = w.1 := (hf.eq_crossingPoint_of_mem hij hz₁.2 hz₂.2).trans
          (hf.eq_crossingPoint_of_mem hij hw_mem₁ hw_mem₂).symm
      rw [show z = richnessVertexPos w from
        Complex.ext (congrArg (· 0) hp_eq) (congrArg (· 1) hp_eq)] at hz₁
      exact hsp₁.2.2.2 w.1 ⟨w.2, hw_mem₁⟩ hz₁.1

/-- When `k ≤ 3`, the canonical pseudoline drawing `(richnessVertexPos, fun _ _ h ↦ richnessEdgePath
hf k h)` is already a simple (general-position) drawing because every crossing point of two open
edge arcs has multiplicity `< k ≤ 3`. -/
theorem richnessGraph_isSimpleDrawing_of_le_three {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) {k : ℕ} (hk : k ≤ 3) :
    (richnessGraph hf k).IsSimpleDrawing richnessVertexPos
      (fun _ _ h ↦ richnessEdgePath hf k h) := by
  have hinter_eq : ∀ {u₁ v₁ u₂ v₂ : ↥(richVertices f k)}
      (h₁ : (richnessGraph hf k).Adj u₁ v₁) (h₂ : (richnessGraph hf k).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z,
      z ∈ (richnessEdgePath hf k h₁ '' Ioo (0 : I) 1) ∩
          (richnessEdgePath hf k h₂ '' Ioo (0 : I) 1) →
      ∃ (hij : hf.edgePseudoline k h₁ ≠ hf.edgePseudoline k h₂),
        mkPoint z.re z.im = hf.crossingPoint hij ∧
          LineArrangement.multiplicity (pseudolineFamily f) (mkPoint z.re z.im) < k := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z ⟨hz₁, hz₂⟩; rw [mem_richnessEdgePath_image_Ioo_iff] at hz₁ hz₂
    have hsp₁ := hf.edgePseudoline_spec k h₁; have hsp₂ := hf.edgePseudoline_spec k h₂
    have hij : hf.edgePseudoline k h₁ ≠ hf.edgePseudoline k h₂ := fun heq ↦
      Set.disjoint_left.mp (disjoint_Ioo_x_of_consecutive hsp₁ (heq ▸ hsp₂) hne) hz₁.1 hz₂.1
    have hp₁_mem : mkPoint z.re z.im ∈ pseudolineGraph (f (hf.edgePseudoline k h₁)) := by
      simpa using hz₁.2
    have hp₂_mem : mkPoint z.re z.im ∈ pseudolineGraph (f (hf.edgePseudoline k h₂)) := by
      simpa using hz₂.2
    have hp_eq := hf.eq_crossingPoint_of_mem hij hp₁_mem hp₂_mem
    refine ⟨hij, hp_eq, by_contra fun hge ↦ hsp₁.2.2.2 (mkPoint z.re z.im)
      ⟨⟨hp_eq ▸ hf.crossingPoint_mem_vertices hij, Nat.le_of_not_lt hge⟩, hp₁_mem⟩ hz₁.1⟩
  refine ⟨richnessGraph_isGoodDrawing hf k,
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ ?_,
    fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  · obtain ⟨_, hp₁, _⟩ := hinter_eq h₁ h₂ hne z₁ hz₁
    obtain ⟨_, hp₂, _⟩ := hinter_eq h₁ h₂ hne z₂ hz₂
    have hpeq := mkPoint_inj.mp (hp₁.trans hp₂.symm); exact Complex.ext hpeq.1 hpeq.2
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    obtain ⟨h12_i, _, hmul⟩ := hinter_eq h₁ h₂ h12 z ⟨hz₁, hz₂⟩
    obtain ⟨h13_i, _, _⟩ := hinter_eq h₁ h₃ h13 z ⟨hz₁, hz₃⟩
    obtain ⟨h23_i, _, _⟩ := hinter_eq h₂ h₃ h23 z ⟨hz₂, hz₃⟩
    rw [mem_richnessEdgePath_image_Ioo_iff] at hz₁ hz₂ hz₃
    let S3 : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
      {pseudolineGraph (f (hf.edgePseudoline k h₁)), pseudolineGraph (f (hf.edgePseudoline k h₂)),
        pseudolineGraph (f (hf.edgePseudoline k h₃))}
    have hsub : S3 ⊆ {L ∈ pseudolineFamily f | mkPoint z.re z.im ∈ L} := by
      rintro L (rfl | rfl | rfl)
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f _, hz₁.2⟩
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f _, hz₂.2⟩
      · exact ⟨pseudolineGraph_mem_pseudolineFamily f _, hz₃.2⟩
    have h3 : S3.ncard = 3 := Set.ncard_eq_three.mpr ⟨_, _, _,
      hf.injective_pseudolineGraph.ne h12_i, hf.injective_pseudolineGraph.ne h13_i,
      hf.injective_pseudolineGraph.ne h23_i, rfl⟩
    have hle := Set.ncard_le_ncard hsub ((finite_pseudolineFamily f).subset (Set.sep_subset _ _))
    rw [h3, ← LineArrangement.multiplicity_def] at hle; omega

/-! #### General-position local perturbation around non-`k`-rich vertices -/

private noncomputable def localPerturbedEdge (x₀ δ₀ a b ε x : ℝ) : ℝ :=
  ((x₀ + δ₀ - x) * a + (x - (x₀ - δ₀)) * b) / (2 * δ₀) + ε * max 0 (1 - |x - x₀| / δ₀)

private lemma continuous_localPerturbedEdge (x₀ δ₀ a b ε : ℝ) :
    Continuous (localPerturbedEdge x₀ δ₀ a b ε) := by unfold localPerturbedEdge; fun_prop

private lemma localPerturbedEdge_left {x₀ δ₀ a b ε : ℝ} (hδ : 0 < δ₀) :
    localPerturbedEdge x₀ δ₀ a b ε (x₀ - δ₀) = a := by
  unfold localPerturbedEdge; rw [show x₀ - δ₀ - x₀ = -δ₀ by ring, abs_neg, abs_of_pos hδ,
    div_self hδ.ne', sub_self]; norm_num; field_simp [hδ.ne']; ring

private lemma localPerturbedEdge_right {x₀ δ₀ a b ε : ℝ} (hδ : 0 < δ₀) :
    localPerturbedEdge x₀ δ₀ a b ε (x₀ + δ₀) = b := by
  unfold localPerturbedEdge; rw [show x₀ + δ₀ - x₀ = δ₀ by ring, abs_of_pos hδ,
    div_self hδ.ne', sub_self]; norm_num; field_simp [hδ.ne']; ring

private lemma localPerturbedEdge_left_half {x₀ δ₀ a b ε x : ℝ} (hδ : 0 < δ₀)
    (hx1 : x₀ - δ₀ ≤ x) (hx2 : x ≤ x₀) :
    localPerturbedEdge x₀ δ₀ a b ε x =
      ((x₀ - x) * a + (x - (x₀ - δ₀)) * ((a + b) / 2 + ε)) / δ₀ := by
  unfold localPerturbedEdge
  have habs : |x - x₀| = x₀ - x := by rw [abs_of_nonpos (sub_nonpos.mpr hx2)]; ring
  rw [habs, max_eq_right (sub_nonneg.mpr ((div_le_one hδ).mpr (by linarith)))]
  field_simp [hδ.ne']; ring

private lemma localPerturbedEdge_right_half {x₀ δ₀ a b ε x : ℝ} (hδ : 0 < δ₀)
    (hx1 : x₀ ≤ x) (hx2 : x ≤ x₀ + δ₀) :
    localPerturbedEdge x₀ δ₀ a b ε x =
      ((x₀ + δ₀ - x) * ((a + b) / 2 + ε) + (x - x₀) * b) / δ₀ := by
  unfold localPerturbedEdge; rw [abs_of_nonneg (sub_nonneg.mpr hx1),
    max_eq_right (sub_nonneg.mpr ((div_le_one hδ).mpr (by linarith)))]; field_simp [hδ.ne']; ring

private lemma abs_sub_le_of_mem_Icc {x c r : ℝ} (hx : x ∈ Icc (c - r) (c + r)) : |x - c| ≤ r :=
  abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma abs_localPerturbedEdge_sub_le {x₀ δ₀ y₀ a b ε x : ℝ} (hδ : 0 < δ₀)
    (hx : x ∈ Icc (x₀ - δ₀) (x₀ + δ₀)) :
    |localPerturbedEdge x₀ δ₀ a b ε x - y₀| ≤ max |a - y₀| |b - y₀| + |ε| := by
  unfold localPerturbedEdge; have h2δ : 0 < 2 * δ₀ := by linarith
  have hw1 : 0 ≤ (x₀ + δ₀ - x) / (2 * δ₀) := div_nonneg (by linarith [hx.2]) h2δ.le
  have hw2 : 0 ≤ (x - (x₀ - δ₀)) / (2 * δ₀) := div_nonneg (by linarith [hx.1]) h2δ.le
  have hwsum : (x₀ + δ₀ - x) / (2 * δ₀) + (x - (x₀ - δ₀)) / (2 * δ₀) = 1 := by
    field_simp [hδ.ne']; ring
  have hbase : ((x₀ + δ₀ - x) * a + (x - (x₀ - δ₀)) * b) / (2 * δ₀) - y₀ =
      (x₀ + δ₀ - x) / (2 * δ₀) * (a - y₀) + (x - (x₀ - δ₀)) / (2 * δ₀) * (b - y₀) := by
    field_simp [hδ.ne']; ring
  have htent_le : max 0 (1 - |x - x₀| / δ₀) ≤ 1 :=
    max_le zero_le_one (by have : 0 ≤ |x - x₀| / δ₀ := div_nonneg (abs_nonneg _) hδ.le; linarith)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left |a - y₀| |b - y₀|) hw1
  have h2 := mul_le_mul_of_nonneg_left (le_max_right |a - y₀| |b - y₀|) hw2
  have hbase_le :
      |((x₀ + δ₀ - x) * a + (x - (x₀ - δ₀)) * b) / (2 * δ₀) - y₀| ≤ max |a - y₀| |b - y₀| := by
    rw [hbase]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
    calc (x₀ + δ₀ - x) / (2 * δ₀) * |a - y₀| + (x - (x₀ - δ₀)) / (2 * δ₀) * |b - y₀|
        ≤ (x₀ + δ₀ - x) / (2 * δ₀) * max |a - y₀| |b - y₀| +
            (x - (x₀ - δ₀)) / (2 * δ₀) * max |a - y₀| |b - y₀| := add_le_add h1 h2
      _ = ((x₀ + δ₀ - x) / (2 * δ₀) + (x - (x₀ - δ₀)) / (2 * δ₀)) * max |a - y₀| |b - y₀| := by ring
      _ = max |a - y₀| |b - y₀| := by rw [hwsum, one_mul]
  have heps_le : |ε * max 0 (1 - |x - x₀| / δ₀)| ≤ |ε| := by
    rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    simpa using mul_le_mul_of_nonneg_left htent_le (abs_nonneg ε)
  have hsplit : ((x₀ + δ₀ - x) * a + (x - (x₀ - δ₀)) * b) / (2 * δ₀) +
      ε * max 0 (1 - |x - x₀| / δ₀) - y₀ =
      (((x₀ + δ₀ - x) * a + (x - (x₀ - δ₀)) * b) / (2 * δ₀) - y₀) +
        ε * max 0 (1 - |x - x₀| / δ₀) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hbase_le heps_le)

private lemma existsUnique_affine_zero {u v p q : ℝ} (huv : u < v) (hpq : p * q < 0) :
    ∃! x ∈ Ioo u v, (v - x) * p + (x - u) * q = 0 := by
  have hp_ne_q : p - q ≠ 0 := fun heq ↦ by
    have hpq_eq : p = q := sub_eq_zero.mp heq; rw [hpq_eq] at hpq; nlinarith [sq_nonneg q]
  let x₀ : ℝ := (v * p - u * q) / (p - q)
  have hx₀_eq : (v - x₀) * p + (x₀ - u) * q = 0 := by dsimp only [x₀]; field_simp [hp_ne_q]; ring
  have hx₀_sub_u : x₀ - u = (v - u) * p / (p - q) := by dsimp only [x₀]; field_simp [hp_ne_q]; ring
  have hv_sub_x₀ : v - x₀ = (v - u) * (-q) / (p - q) := by
    dsimp only [x₀]; field_simp [hp_ne_q]; ring
  have hx₀_mem : x₀ ∈ Ioo u v := by
    have hvu : 0 < v - u := sub_pos.mpr huv
    rcases lt_or_gt_of_ne (show p ≠ 0 from fun h ↦ by simp [h] at hpq) with hp | hp
    · have hq : 0 < q := by nlinarith
      have hpq_neg : p - q < 0 := by linarith
      exact ⟨sub_pos.mp (hx₀_sub_u ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hvu hp) hpq_neg),
        sub_pos.mp (hv_sub_x₀ ▸
          div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hvu (by linarith)) hpq_neg)⟩
    · have hq : q < 0 := by nlinarith
      have hpq_pos : 0 < p - q := by linarith
      exact ⟨sub_pos.mp (hx₀_sub_u ▸ div_pos (mul_pos hvu hp) hpq_pos),
        sub_pos.mp (hv_sub_x₀ ▸ div_pos (mul_pos hvu (by linarith)) hpq_pos)⟩
  refine ⟨x₀, ⟨hx₀_mem, hx₀_eq⟩, fun y ⟨_, hy⟩ ↦
    sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hp_ne_q)⟩
  linarith [show (v - y) * p + (y - u) * q = (v - u) * p - (p - q) * (y - u) by ring,
    show (v - x₀) * p + (x₀ - u) * q = (v - u) * p - (p - q) * (x₀ - u) by ring]

private lemma no_affine_zero_of_mul_pos {u v p q x : ℝ} (huv : u < v) (hx : x ∈ Icc u v)
    (hpq : 0 < p * q) : (v - x) * p + (x - u) * q ≠ 0 := by
  intro heq; have hvx : 0 ≤ v - x := sub_nonneg.mpr hx.2
  have hxu : 0 ≤ x - u := sub_nonneg.mpr hx.1; have hvu : 0 < v - u := sub_pos.mpr huv
  rcases lt_or_gt_of_ne (show p ≠ 0 from fun h ↦ by simp [h] at hpq) with hp | hp
  · have hq : q < 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hvx hp.le, mul_nonpos_of_nonneg_of_nonpos hxu hq.le]
  · have hq : 0 < q := by nlinarith
    nlinarith [mul_nonneg hvx hp.le, mul_nonneg hxu hq.le]

private lemma existsUnique_affine_zero_Icc {u v p q : ℝ} (huv : u < v) (hpq : p * q < 0) :
    ∃! x ∈ Icc u v, (v - x) * p + (x - u) * q = 0 := by
  obtain ⟨x₀, ⟨hx₀_ioo, hx₀_eq⟩, hx₀_uniq⟩ := existsUnique_affine_zero huv hpq
  refine ⟨x₀, ⟨⟨hx₀_ioo.1.le, hx₀_ioo.2.le⟩, hx₀_eq⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  by_cases hyl : y = u
  · subst hyl
    have hp0 : p = 0 := (mul_eq_zero.mp (by simpa using hy_eq)).resolve_left (by linarith)
    simp [hp0] at hpq
  · by_cases hyr : y = v
    · subst hyr
      have hq0 : q = 0 := (mul_eq_zero.mp (by simpa using hy_eq)).resolve_left (by linarith)
      simp [hq0] at hpq
    · exact hx₀_uniq y ⟨⟨lt_of_le_of_ne hy.1 (Ne.symm hyl), lt_of_le_of_ne hy.2 hyr⟩, hy_eq⟩

private lemma existsUnique_eq_localPerturbedEdge {x₀ δ₀ a₁ b₁ ε₁ a₂ b₂ ε₂ : ℝ} (hδ : 0 < δ₀)
    (hab : (a₁ - a₂) * (b₁ - b₂) < 0) (hc : (a₁ + b₁) / 2 + ε₁ ≠ (a₂ + b₂) / 2 + ε₂) :
    ∃! x ∈ Icc (x₀ - δ₀) (x₀ + δ₀),
      localPerturbedEdge x₀ δ₀ a₁ b₁ ε₁ x = localPerturbedEdge x₀ δ₀ a₂ b₂ ε₂ x := by
  let c₁ := (a₁ + b₁) / 2 + ε₁; let c₂ := (a₂ + b₂) / 2 + ε₂
  have hc_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have hprod : ((a₁ - a₂) * (c₁ - c₂)) * ((c₁ - c₂) * (b₁ - b₂)) < 0 := by
    have hsq : 0 < (c₁ - c₂) ^ 2 := sq_pos_of_ne_zero hc_ne
    nlinarith [show ((a₁ - a₂) * (c₁ - c₂)) * ((c₁ - c₂) * (b₁ - b₂)) =
      ((a₁ - a₂) * (b₁ - b₂)) * (c₁ - c₂) ^ 2 by ring]
  have hleft_iff : ∀ x, x₀ - δ₀ ≤ x → x ≤ x₀ →
      (localPerturbedEdge x₀ δ₀ a₁ b₁ ε₁ x = localPerturbedEdge x₀ δ₀ a₂ b₂ ε₂ x ↔
        (x₀ - x) * (a₁ - a₂) + (x - (x₀ - δ₀)) * (c₁ - c₂) = 0) := fun x hx1 hx2 ↦ by
    rw [localPerturbedEdge_left_half hδ hx1 hx2, localPerturbedEdge_left_half hδ hx1 hx2,
      div_eq_div_iff hδ.ne' hδ.ne']
    refine ⟨fun h ↦ (mul_eq_zero.mp ?_).resolve_right hδ.ne',
      fun h ↦ congrArg (· * δ₀) (by dsimp only [c₁, c₂] at h ⊢; linarith)⟩
    dsimp only [c₁, c₂]; linear_combination h
  have hright_iff : ∀ x, x₀ ≤ x → x ≤ x₀ + δ₀ →
      (localPerturbedEdge x₀ δ₀ a₁ b₁ ε₁ x = localPerturbedEdge x₀ δ₀ a₂ b₂ ε₂ x ↔
        (x₀ + δ₀ - x) * (c₁ - c₂) + (x - x₀) * (b₁ - b₂) = 0) := fun x hx1 hx2 ↦ by
    rw [localPerturbedEdge_right_half hδ hx1 hx2, localPerturbedEdge_right_half hδ hx1 hx2,
      div_eq_div_iff hδ.ne' hδ.ne']
    refine ⟨fun h ↦ (mul_eq_zero.mp ?_).resolve_right hδ.ne',
      fun h ↦ congrArg (· * δ₀) (by dsimp only [c₁, c₂] at h ⊢; linarith)⟩
    dsimp only [c₁, c₂]; linear_combination h
  rcases lt_or_gt_of_ne (show (a₁ - a₂) * (c₁ - c₂) ≠ 0 from fun h ↦ by simp [h] at hprod) with
    hac | hac
  · have hcb : 0 < (c₁ - c₂) * (b₁ - b₂) := by nlinarith
    obtain ⟨x_star, ⟨hx_icc, hx_eq⟩, hx_uniq⟩ :=
      existsUnique_affine_zero_Icc (show x₀ - δ₀ < x₀ by linarith) hac
    refine ⟨x_star, ⟨⟨hx_icc.1, by linarith [hx_icc.2]⟩,
      (hleft_iff x_star hx_icc.1 hx_icc.2).mpr hx_eq⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
    by_cases hy_le : y ≤ x₀
    · exact hx_uniq y ⟨⟨hy.1, hy_le⟩, (hleft_iff y hy.1 hy_le).mp hy_eq⟩
    · exact absurd ((hright_iff y (le_of_not_ge hy_le) hy.2).mp hy_eq)
        (no_affine_zero_of_mul_pos (by linarith) ⟨le_of_not_ge hy_le, hy.2⟩ hcb)
  · have hcb : (c₁ - c₂) * (b₁ - b₂) < 0 := by nlinarith
    obtain ⟨x_star, ⟨hx_icc, hx_eq⟩, hx_uniq⟩ :=
      existsUnique_affine_zero_Icc (show x₀ < x₀ + δ₀ by linarith) hcb
    refine ⟨x_star, ⟨⟨by linarith [hx_icc.1], hx_icc.2⟩,
      (hright_iff x_star hx_icc.1 hx_icc.2).mpr hx_eq⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
    by_cases hy_ge : x₀ ≤ y
    · exact hx_uniq y ⟨⟨hy_ge, hy.2⟩, (hright_iff y hy_ge hy.2).mp hy_eq⟩
    · exact absurd ((hleft_iff y hy.1 (le_of_not_ge hy_ge)).mp hy_eq)
        (no_affine_zero_of_mul_pos (by linarith) ⟨hy.1, le_of_not_ge hy_ge⟩ hac)

private lemma exists_generalPosition_eps (x₀ δ₀ η_bound : ℝ) (hδ : 0 < δ₀) (hη : 0 < η_bound) :
    ∀ (d : ℕ) (a b : Fin d → ℝ), (∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → (a r₁ - a r₂) * (b r₁ - b r₂) < 0) →
      ∃ ε : Fin d → ℝ, (∀ r, |ε r| < η_bound) ∧
        (∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → (a r₁ + b r₁) / 2 + ε r₁ ≠ (a r₂ + b r₂) / 2 + ε r₂) ∧
        ∀ r₁ r₂ r₃ : Fin d, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ → ∀ x ∈ Icc (x₀ - δ₀) (x₀ + δ₀),
            ¬ (localPerturbedEdge x₀ δ₀ (a r₁) (b r₁) (ε r₁) x =
                 localPerturbedEdge x₀ δ₀ (a r₂) (b r₂) (ε r₂) x ∧
               localPerturbedEdge x₀ δ₀ (a r₁) (b r₁) (ε r₁) x =
                 localPerturbedEdge x₀ δ₀ (a r₃) (b r₃) (ε r₃) x)
  | 0, _, _, _ => ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | d + 1, a, b, hab => by
    classical
    have hab' : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ →
        (a r₁.castSucc - a r₂.castSucc) * (b r₁.castSucc - b r₂.castSucc) < 0 :=
      fun r₁ r₂ hne ↦ hab r₁.castSucc r₂.castSucc ((Fin.castSucc_injective d).ne hne)
    obtain ⟨ε₀, hε₀_lt, hε₀_mid, hε₀_no3⟩ :=
      exists_generalPosition_eps x₀ δ₀ η_bound hδ hη d (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) hab'
    let aL := a (Fin.last d); let bL := b (Fin.last d)
    let ex := fun r₁ r₂ hne ↦
      existsUnique_eq_localPerturbedEdge (x₀ := x₀) hδ (hab' r₁ r₂ hne) (hε₀_mid r₁ r₂ hne)
    let crossX : Fin d → Fin d → ℝ := fun r₁ r₂ ↦ if h : r₁ ≠ r₂ then (ex r₁ r₂ h).choose else x₀
    have hcrossX_spec : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → crossX r₁ r₂ ∈ Icc (x₀ - δ₀) (x₀ + δ₀) ∧
        localPerturbedEdge x₀ δ₀ (a r₁.castSucc) (b r₁.castSucc) (ε₀ r₁) (crossX r₁ r₂) =
          localPerturbedEdge x₀ δ₀ (a r₂.castSucc) (b r₂.castSucc) (ε₀ r₂) (crossX r₁ r₂) :=
      fun r₁ r₂ hne ↦ by
        dsimp only [crossX]; rw [dite_eq_left hne]; exact (ex r₁ r₂ hne).choose_spec.1
    have hcrossX_uniq : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → ∀ x ∈ Icc (x₀ - δ₀) (x₀ + δ₀),
        localPerturbedEdge x₀ δ₀ (a r₁.castSucc) (b r₁.castSucc) (ε₀ r₁) x =
          localPerturbedEdge x₀ δ₀ (a r₂.castSucc) (b r₂.castSucc) (ε₀ r₂) x →
        x = crossX r₁ r₂ := fun r₁ r₂ hne x hx heq ↦ by
      dsimp only [crossX]; rw [dite_eq_left hne]; exact (ex r₁ r₂ hne).choose_spec.2 x ⟨hx, heq⟩
    have htent_pos : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → 0 < max 0 (1 - |crossX r₁ r₂ - x₀| / δ₀) := by
      intro r₁ r₂ hne; have hsp := hcrossX_spec r₁ r₂ hne
      refine lt_of_lt_of_le ?_ (le_max_right 0 _)
      rw [sub_pos, div_lt_one hδ, abs_lt]; refine ⟨?_, ?_⟩
      · by_contra hle; have hxl : crossX r₁ r₂ = x₀ - δ₀ := by linarith [hsp.1.1]
        have heq := hsp.2; rw [hxl, localPerturbedEdge_left hδ, localPerturbedEdge_left hδ] at heq
        have hmul := hab' r₁ r₂ hne; rw [heq, sub_self, zero_mul] at hmul; exact lt_irrefl 0 hmul
      · by_contra hle; have hxr : crossX r₁ r₂ = x₀ + δ₀ := by linarith [hsp.1.2]
        have heq := hsp.2; rw [hxr, localPerturbedEdge_right hδ, localPerturbedEdge_right hδ] at heq
        have hmul := hab' r₁ r₂ hne; rw [heq, sub_self, mul_zero] at hmul; exact lt_irrefl 0 hmul
    let bad₁ : Finset ℝ :=
      Finset.univ.image (fun r : Fin d ↦ (a r.castSucc + b r.castSucc) / 2 + ε₀ r - (aL + bL) / 2)
    let bad₂ : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : Fin d × Fin d ↦
      let x := crossX p.1 p.2
      let y := localPerturbedEdge x₀ δ₀ (a p.1.castSucc) (b p.1.castSucc) (ε₀ p.1) x
      (y - ((x₀ + δ₀ - x) * aL + (x - (x₀ - δ₀)) * bL) / (2 * δ₀)) / max 0 (1 - |x - x₀| / δ₀)
    obtain ⟨εL, hεL_ioo, hεL_not⟩ :=
      ((Set.Ioo_infinite (neg_lt_self hη)).sdiff (Finset.finite_toSet (bad₁ ∪ bad₂))).nonempty
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hεL_not
    let ε : Fin (d + 1) → ℝ := Fin.snoc ε₀ εL
    have hε_mid : ∀ r₁ r₂ : Fin (d + 1), r₁ ≠ r₂ →
        (a r₁ + b r₁) / 2 + ε r₁ ≠ (a r₂ + b r₂) / 2 + ε r₂ :=
      Fin.lastCases
        (Fin.lastCases (fun h ↦ (h rfl).elim) fun r₂ _ heq ↦ hεL_not.1
          (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, by
            simp only [ε, Fin.snoc_last, Fin.snoc_castSucc] at heq; linarith⟩))
        fun r₁ ↦ Fin.lastCases
          (fun _ heq ↦ hεL_not.1 (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, by
            simp only [ε, Fin.snoc_last, Fin.snoc_castSucc] at heq; linarith⟩))
          fun r₂ hne heq ↦ by
            simp only [ε, Fin.snoc_castSucc] at heq
            exact hε₀_mid r₁ r₂ (fun h ↦ hne (congrArg Fin.castSucc h)) heq
    have hno3_last : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → ∀ x ∈ Icc (x₀ - δ₀) (x₀ + δ₀),
        ¬ (localPerturbedEdge x₀ δ₀ (a r₁.castSucc) (b r₁.castSucc) (ε₀ r₁) x =
             localPerturbedEdge x₀ δ₀ (a r₂.castSucc) (b r₂.castSucc) (ε₀ r₂) x ∧
           localPerturbedEdge x₀ δ₀ (a r₁.castSucc) (b r₁.castSucc) (ε₀ r₁) x =
             localPerturbedEdge x₀ δ₀ aL bL εL x) := fun r₁ r₂ hne x hx ⟨h12, h1L⟩ ↦ by
      have hxeq : x = crossX r₁ r₂ := hcrossX_uniq r₁ r₂ hne x hx h12; subst hxeq
      apply hεL_not.2; refine Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_univ _, ?_⟩
      dsimp only [localPerturbedEdge] at h1L ⊢; rw [div_eq_iff (htent_pos r₁ r₂ hne).ne']; linarith
    refine ⟨ε, Fin.lastCases (by simp only [ε, Fin.snoc_last]; exact abs_lt.mpr hεL_ioo)
      (fun r ↦ by simpa [ε] using hε₀_lt r), hε_mid,
      fun r₁ r₂ r₃ h12 h13 h23 x hx ⟨heq12, heq13⟩ ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨i₁, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last r₂ with ⟨i₂, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last r₃ with ⟨i₃, rfl⟩ | rfl <;>
      try first | exact h12 rfl | exact h13 rfl | exact h23 rfl
    · simp only [ε, Fin.snoc_castSucc] at heq12 heq13
      exact hε₀_no3 i₁ i₂ i₃ (fun h ↦ h12 (congrArg Fin.castSucc h))
        (fun h ↦ h13 (congrArg Fin.castSucc h)) (fun h ↦ h23 (congrArg Fin.castSucc h))
        x hx ⟨heq12, heq13⟩
    · simp only [ε, Fin.snoc_castSucc, Fin.snoc_last] at heq12 heq13
      exact hno3_last i₁ i₂ (fun h ↦ h12 (congrArg Fin.castSucc h)) x hx ⟨heq12, heq13⟩
    · simp only [ε, Fin.snoc_castSucc, Fin.snoc_last] at heq12 heq13
      exact hno3_last i₁ i₃ (fun h ↦ h13 (congrArg Fin.castSucc h)) x hx ⟨heq13, heq12⟩
    · simp only [ε, Fin.snoc_castSucc, Fin.snoc_last] at heq12 heq13
      exact hno3_last i₂ i₃ (fun h ↦ h23 (congrArg Fin.castSucc h)) x hx
        ⟨heq12.symm.trans heq13, heq12.symm⟩

private noncomputable def applyPerturbList : List (ℝ × ℝ × ℝ × ℝ × ℝ) → (ℝ → ℝ) → (ℝ → ℝ)
  | [], g => g
  | (x₀, δ₀, a, b, ε) :: rest, g => fun x ↦
      if x ∈ Icc (x₀ - δ₀) (x₀ + δ₀) then localPerturbedEdge x₀ δ₀ a b ε x
      else applyPerturbList rest g x

private lemma applyPerturbList_eq_of_notMem {g : ℝ → ℝ} : ∀ {L : List (ℝ × ℝ × ℝ × ℝ × ℝ)} {x : ℝ},
    (∀ t ∈ L, x ∉ Icc (t.1 - t.2.1) (t.1 + t.2.1)) → applyPerturbList L g x = g x
  | [], _, _ => rfl
  | (x₀, δ₀, a, b, ε) :: rest, x, hnot => by
    dsimp only [applyPerturbList]
    rw [ite_eq_right fun hm ↦ absurd hm (hnot _ (List.mem_cons.mpr (Or.inl rfl)))]
    exact applyPerturbList_eq_of_notMem fun t ht ↦ hnot t (List.mem_cons.mpr (Or.inr ht))

private lemma continuous_applyPerturbList {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ {L : List (ℝ × ℝ × ℝ × ℝ × ℝ)},
      (∀ t ∈ L, 0 < t.2.1 ∧ g (t.1 - t.2.1) = t.2.2.1 ∧ g (t.1 + t.2.1) = t.2.2.2.1) →
      L.Pairwise (fun t₁ t₂ ↦
        Disjoint (Icc (t₁.1 - t₁.2.1) (t₁.1 + t₁.2.1)) (Icc (t₂.1 - t₂.2.1) (t₂.1 + t₂.2.1))) →
      Continuous (applyPerturbList L g)
  | [], _, _ => hg
  | (x₀, δ₀, a, b, ε) :: rest, hvalid, hpair => by
    rw [List.pairwise_cons] at hpair
    have hhead := hvalid (x₀, δ₀, a, b, ε) (List.mem_cons.mpr (Or.inl rfl))
    refine Continuous.if (fun x hx ↦ ?_) (continuous_localPerturbedEdge x₀ δ₀ a b ε)
      (continuous_applyPerturbList hg (fun t ht ↦ hvalid t (List.mem_cons.mpr (Or.inr ht))) hpair.2)
    change x ∈ frontier (Icc (x₀ - δ₀) (x₀ + δ₀)) at hx
    rw [frontier_Icc (by linarith [hhead.1]), Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [applyPerturbList_eq_of_notMem fun t ht hm ↦ Set.disjoint_left.mp (hpair.1 t ht)
      (hx.elim (fun e ↦ e ▸ ⟨le_rfl, by linarith [hhead.1]⟩)
        (fun e ↦ e ▸ ⟨by linarith [hhead.1], le_rfl⟩)) hm]
    rcases hx with rfl | rfl
    · rw [localPerturbedEdge_left hhead.1, hhead.2.1]
    · rw [localPerturbedEdge_right hhead.1, hhead.2.2]

private lemma applyPerturbList_mem {g : ℝ → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ℝ}
    (hx : x ∈ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀)) :
    ∀ {L : List (EuclideanSpace ℝ (Fin 2))},
      L.Pairwise (fun q₁ q₂ ↦
        Disjoint (Icc (q₁ 0 - δ q₁) (q₁ 0 + δ q₁)) (Icc (q₂ 0 - δ q₂) (q₂ 0 + δ q₂))) →
      p₀ ∈ L → applyPerturbList
        (L.map fun q ↦ (q 0, δ q, g (q 0 - δ q), g (q 0 + δ q), ε q)) g x =
        localPerturbedEdge (p₀ 0) (δ p₀) (g (p₀ 0 - δ p₀)) (g (p₀ 0 + δ p₀)) (ε p₀) x
  | [], _, h => absurd h List.not_mem_nil
  | q :: rest, hpL, hmemL => by
    rw [List.pairwise_cons] at hpL; simp only [List.map_cons, applyPerturbList]
    rcases List.mem_cons.mp hmemL with rfl | hmem_rest
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [ite_eq_right_iff.mpr fun hxq ↦
        absurd hxq (Set.disjoint_left.mp (hpL.1 p₀ hmem_rest) · hx)]
      exact applyPerturbList_mem hx hpL.2 hmem_rest

private lemma opposite_sign_at_delta {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) {p₀ : EuclideanSpace ℝ (Fin 2)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) {i j : Fin n} (hij : i ≠ j)
    (hpi : p₀ ∈ pseudolineGraph (f i)) (hpj : p₀ ∈ pseudolineGraph (f j)) :
    (f i (p₀ 0 - δ₀) - f j (p₀ 0 - δ₀)) * (f i (p₀ 0 + δ₀) - f j (p₀ 0 + δ₀)) < 0 := by
  have hx₀ : p₀ 0 = hf.crossingX hij :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) (hf.eq_crossingPoint_of_mem hij hpi hpj)
  have hsp := (hf.crossingX_spec hij).2; have hl := hsp (p₀ 0 - δ₀) (by linarith [hx₀])
  have hr := hsp (p₀ 0 + δ₀) (by linarith [hx₀]); rw [← hx₀] at hl hr
  have hhl : 0 < (f i (p₀ 0 - δ₀) - f j (p₀ 0 - δ₀)) * (-δ₀) *
      (f i (p₀ 0 + 1) - f j (p₀ 0 + 1)) := by convert hl using 2; ring
  have hhr : 0 < (f i (p₀ 0 + δ₀) - f j (p₀ 0 + δ₀)) * δ₀ *
      (f i (p₀ 0 + 1) - f j (p₀ 0 + 1)) := by convert hr using 2; ring
  have hprod := mul_pos hhl hhr
  have hsq : 0 < δ₀ ^ 2 * (f i (p₀ 0 + 1) - f j (p₀ 0 + 1)) ^ 2 := by
    have hne1 : f i (p₀ 0 + 1) - f j (p₀ 0 + 1) ≠ 0 := fun h0 ↦ by simp [h0] at hhr
    positivity
  nlinarith [show ((f i (p₀ 0 - δ₀) - f j (p₀ 0 - δ₀)) * (-δ₀) *
      (f i (p₀ 0 + 1) - f j (p₀ 0 + 1))) * ((f i (p₀ 0 + δ₀) - f j (p₀ 0 + δ₀)) * δ₀ *
      (f i (p₀ 0 + 1) - f j (p₀ 0 + 1))) = -((f i (p₀ 0 - δ₀) - f j (p₀ 0 - δ₀)) *
      (f i (p₀ 0 + δ₀) - f j (p₀ 0 + δ₀))) *
      (δ₀ ^ 2 * (f i (p₀ 0 + 1) - f j (p₀ 0 + 1)) ^ 2) by ring]

private noncomputable def finsetMinOrOne (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.min' h else 1

private lemma finsetMinOrOne_pos {S : Finset ℝ} (hpos : ∀ r ∈ S, 0 < r) : 0 < finsetMinOrOne S := by
  dsimp only [finsetMinOrOne]; split_ifs with h
  · exact (Finset.lt_min'_iff S h).mpr hpos
  · exact zero_lt_one

private lemma finsetMinOrOne_le {S : Finset ℝ} {r : ℝ} (hr : r ∈ S) : finsetMinOrOne S ≤ r := by
  dsimp only [finsetMinOrOne]; rw [dite_eq_left ⟨r, hr⟩]; exact Finset.min'_le S r hr

private structure PerturbWitness {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) where
  g : Fin n → ℝ → ℝ
  δ : EuclideanSpace ℝ (Fin 2) → ℝ
  η : EuclideanSpace ℝ (Fin 2) → ℝ
  cont : ∀ i, Continuous (g i)
  agree : ∀ u : ↥(richVertices f k), ∀ i, u.1 ∈ pseudolineGraph (f i) → g i (u.1 0) = u.1 1
  δ_pos : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k, 0 < δ p₀
  η_pos : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k, 0 < η p₀
  no_vert : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ q ∈ LineArrangement.vertices (pseudolineFamily f), q ≠ p₀ →
      (q 0, q 1) ∉ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀) ×ˢ Icc (p₀ 1 - η p₀) (p₀ 1 + η p₀)
  disj : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ q ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k, q ≠ p₀ →
      Disjoint (Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀) ×ˢ Icc (p₀ 1 - η p₀) (p₀ 1 + η p₀))
        (Icc (q 0 - δ q) (q 0 + δ q) ×ˢ Icc (q 1 - η q) (q 1 + η q))
  out_box : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ i : Fin n, p₀ ∉ pseudolineGraph (f i) →
      ∀ x ∈ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀), η p₀ < |g i x - p₀ 1|
  in_box : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ i : Fin n, p₀ ∈ pseudolineGraph (f i) →
      ∀ x ∈ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀), |g i x - p₀ 1| < η p₀
  uniq_cross : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ i j : Fin n, i ≠ j → p₀ ∈ pseudolineGraph (f i) → p₀ ∈ pseudolineGraph (f j) →
      ∃! x ∈ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀), g i x = g j x
  no_triple : ∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
    ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      p₀ ∈ pseudolineGraph (f i₁) → p₀ ∈ pseudolineGraph (f i₂) → p₀ ∈ pseudolineGraph (f i₃) →
      ∀ x ∈ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀), ¬ (g i₁ x = g i₂ x ∧ g i₁ x = g i₃ x)
  out_eq : ∀ (i : Fin n) (x : ℝ),
    (∀ p₀ ∈ LineArrangement.vertices (pseudolineFamily f) \ richVertices f k,
      p₀ ∈ pseudolineGraph (f i) → x ∉ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀)) → g i x = f i x

private noncomputable def exists_generalPosition_perturbation {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) : PerturbWitness f k := by
  classical
  let V_all := LineArrangement.vertices (pseudolineFamily f); let V_bad := V_all \ richVertices f k
  have hV_all : V_all.Finite := hf.finite_vertices; have hV_bad : V_bad.Finite := hV_all.sdiff
  let Sy : EuclideanSpace ℝ (Fin 2) → Finset ℝ := fun p₀ ↦
    (hV_all.toFinset.filter (fun q ↦ q ≠ p₀ ∧ q 0 = p₀ 0)).image (fun q ↦ |q 1 - p₀ 1| / 3)
  let Sout : EuclideanSpace ℝ (Fin 2) → Finset ℝ := fun p₀ ↦
    (Finset.univ.filter (fun i : Fin n ↦ p₀ ∉ pseudolineGraph (f i))).image
      (fun i ↦ |f i (p₀ 0) - p₀ 1| / 2)
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun p₀ ↦
    min (finsetMinOrOne (Sy p₀)) (finsetMinOrOne (Sout p₀))
  have hη_pos : ∀ p₀, 0 < η p₀ := fun p₀ ↦ lt_min
    (finsetMinOrOne_pos fun r hr ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr; have hq' := (Finset.mem_filter.mp hq).2
      refine div_pos (abs_pos.mpr (sub_ne_zero.mpr fun hy ↦ hq'.1 ?_)) (by norm_num)
      rw [euclideanSpace_fin2_eq_mkPoint q, euclideanSpace_fin2_eq_mkPoint p₀, mkPoint_inj]
      exact ⟨hq'.2, hy⟩)
    (finsetMinOrOne_pos fun r hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2))))
  let Sx : EuclideanSpace ℝ (Fin 2) → Finset ℝ := fun p₀ ↦
    (hV_all.toFinset.filter (fun q ↦ q 0 ≠ p₀ 0)).image (fun q ↦ |q 0 - p₀ 0| / 3)
  have hcont_i : ∀ (p₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin n),
      ∃ δᵢ > 0, ∀ x, |x - p₀ 0| ≤ δᵢ → |f i x - f i (p₀ 0)| < η p₀ / 4 := fun p₀ i ↦ by
    obtain ⟨δᵢ, hδᵢ, hball⟩ := Metric.continuousAt_iff.mp
      (hf.continuous i).continuousAt (η p₀ / 4) (by linarith [hη_pos p₀])
    exact ⟨δᵢ / 2, half_pos hδᵢ, fun x hx ↦ by
      simpa [Real.dist_eq] using hball (by rw [Real.dist_eq]; linarith)⟩
  let Scont : EuclideanSpace ℝ (Fin 2) → Finset ℝ := fun p₀ ↦
    Finset.univ.image (fun i : Fin n ↦ (hcont_i p₀ i).choose)
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p₀ ↦
    min (finsetMinOrOne (Sx p₀)) (finsetMinOrOne (Scont p₀))
  have hδ_pos : ∀ p₀, 0 < δ p₀ := fun p₀ ↦ lt_min
    (finsetMinOrOne_pos fun r hr ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)) (by norm_num))
    (finsetMinOrOne_pos fun r hr ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact (hcont_i p₀ i).choose_spec.1)
  let Ix : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun p₀ ↦ Icc (p₀ 0 - δ p₀) (p₀ 0 + δ p₀)
  let seg : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ → ℝ → ℝ := fun p₀ i e ↦
    localPerturbedEdge (p₀ 0) (δ p₀) (f i (p₀ 0 - δ p₀)) (f i (p₀ 0 + δ p₀)) e
  have hsepy : ∀ p₀ q, q ∈ V_all → q 0 = p₀ 0 → q ≠ p₀ → 3 * η p₀ ≤ |q 1 - p₀ 1| := by
    intro p₀ q hqV hx0 hqne; have hmem : |q 1 - p₀ 1| / 3 ∈ Sy p₀ :=
      Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hV_all.mem_toFinset.mpr hqV, hqne, hx0⟩, rfl⟩
    have hle : η p₀ ≤ |q 1 - p₀ 1| / 3 := (min_le_left _ _).trans (finsetMinOrOne_le hmem); linarith
  have hsepx : ∀ p₀ q, q ∈ V_all → q 0 ≠ p₀ 0 → 3 * δ p₀ ≤ |q 0 - p₀ 0| := by
    intro p₀ q hqV hx0; have hmem : |q 0 - p₀ 0| / 3 ∈ Sx p₀ :=
      Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hV_all.mem_toFinset.mpr hqV, hx0⟩, rfl⟩
    have hle : δ p₀ ≤ |q 0 - p₀ 0| / 3 := (min_le_left _ _).trans (finsetMinOrOne_le hmem); linarith
  have hout0 : ∀ p₀ (i : Fin n), p₀ ∉ pseudolineGraph (f i) → 2 * η p₀ ≤ |f i (p₀ 0) - p₀ 1| := by
    intro p₀ i hi; have hmem : |f i (p₀ 0) - p₀ 1| / 2 ∈ Sout p₀ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hle : η p₀ ≤ |f i (p₀ 0) - p₀ 1| / 2 := (min_le_right _ _).trans (finsetMinOrOne_le hmem)
    linarith
  have hdiff_bound : ∀ p₀ (i : Fin n) x, x ∈ Ix p₀ → |f i x - f i (p₀ 0)| < η p₀ / 4 :=
    fun p₀ i x hx ↦ (hcont_i p₀ i).choose_spec.2 x ((abs_sub_le_of_mem_Icc hx).trans
      ((min_le_right _ _).trans
        (finsetMinOrOne_le (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hbox : ∀ p₀ q, q ∈ V_all → q ≠ p₀ →
      (q 0, q 1) ∉ Ix p₀ ×ˢ Icc (p₀ 1 - η p₀) (p₀ 1 + η p₀) := by
    intro p₀ q hqV hqne ⟨hx, hy⟩; have hη0 := hη_pos p₀; have hδ0 := hδ_pos p₀
    by_cases hx0 : q 0 = p₀ 0
    · have hs := hsepy p₀ q hqV hx0 hqne; have ha := abs_sub_le_of_mem_Icc hy; linarith
    · have hs := hsepx p₀ q hqV hx0; have ha := abs_sub_le_of_mem_Icc hx; linarith
  have hout : ∀ p₀ (i : Fin n), p₀ ∉ pseudolineGraph (f i) →
      ∀ x ∈ Ix p₀, η p₀ < |f i x - p₀ 1| := by
    intro p₀ i hi x hx; have h0 := hout0 p₀ i hi; have hd := hdiff_bound p₀ i x hx
    have htri : |f i (p₀ 0) - p₀ 1| ≤ |f i (p₀ 0) - f i x| + |f i x - p₀ 1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (f i (p₀ 0) - f i x) (f i x - p₀ 1)
    rw [abs_sub_comm (f i (p₀ 0)) (f i x)] at htri; have := hη_pos p₀; linarith
  have hin : ∀ p₀ (i : Fin n), p₀ ∈ pseudolineGraph (f i) →
      ∀ x ∈ Ix p₀, |f i x - p₀ 1| < η p₀ / 4 :=
    fun p₀ i hi x hx ↦ hi.symm ▸ hdiff_bound p₀ i x hx
  have hex_eps_at : ∀ p₀ (hp : p₀ ∈ V_bad), ∃ ε : Fin n → ℝ, (∀ i, |ε i| < η p₀ / 4) ∧
      (∀ i j : Fin n, i ≠ j → p₀ ∈ pseudolineGraph (f i) → p₀ ∈ pseudolineGraph (f j) →
        ∃! x ∈ Ix p₀, seg p₀ i (ε i) x = seg p₀ j (ε j) x) ∧
      (∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ → p₀ ∈ pseudolineGraph (f i₁) →
        p₀ ∈ pseudolineGraph (f i₂) → p₀ ∈ pseudolineGraph (f i₃) →
        ∀ x ∈ Ix p₀, ¬ (seg p₀ i₁ (ε i₁) x = seg p₀ i₂ (ε i₂) x ∧
          seg p₀ i₁ (ε i₁) x = seg p₀ i₃ (ε i₃) x)) := by
    intro p₀ _; let S_in := Finset.univ.filter (fun i : Fin n ↦ p₀ ∈ pseudolineGraph (f i))
    let e : Fin S_in.card ≃ ↥S_in := S_in.equivFin.symm
    obtain ⟨ε₀, hε₀_lt, hε₀_mid, hε₀_no3⟩ := exists_generalPosition_eps (p₀ 0) (δ p₀) (η p₀ / 4)
      (hδ_pos p₀) (by linarith [hη_pos p₀]) S_in.card
      (fun r ↦ f (e r).1 (p₀ 0 - δ p₀)) (fun r ↦ f (e r).1 (p₀ 0 + δ p₀))
      (fun r₁ r₂ hne ↦ opposite_sign_at_delta hf (hδ_pos p₀)
        (fun h ↦ hne (e.injective (Subtype.ext h)))
        (Finset.mem_filter.mp (e r₁).2).2 (Finset.mem_filter.mp (e r₂).2).2)
    have hmemS : ∀ {i}, p₀ ∈ pseudolineGraph (f i) → i ∈ S_in :=
      fun hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hinj_e : ∀ {i j} (hi : i ∈ S_in) (hj : j ∈ S_in), i ≠ j →
        e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := fun _ _ hij h ↦ hij (by simpa using e.symm.injective h)
    refine ⟨fun i ↦ if hi : i ∈ S_in then ε₀ (e.symm ⟨i, hi⟩) else 0, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs with hi
      · exact hε₀_lt _
      · rw [abs_zero]; linarith [hη_pos p₀]
    · intro i j hij hpi hpj; dsimp only [seg]
      rw [dite_eq_left (hmemS hpi), dite_eq_left (hmemS hpj)]
      have hmid' := hε₀_mid _ _ (hinj_e (hmemS hpi) (hmemS hpj) hij)
      simp only [e.apply_symm_apply] at hmid'
      exact existsUnique_eq_localPerturbedEdge (hδ_pos p₀)
        (opposite_sign_at_delta hf (hδ_pos p₀) hij hpi hpj) hmid'
    · intro i₁ i₂ i₃ h12 h13 h23 hp1 hp2 hp3 x hx; dsimp only [seg]
      rw [dite_eq_left (hmemS hp1), dite_eq_left (hmemS hp2), dite_eq_left (hmemS hp3)]
      simpa only [e.apply_symm_apply] using hε₀_no3 _ _ _ (hinj_e (hmemS hp1) (hmemS hp2) h12)
        (hinj_e (hmemS hp1) (hmemS hp3) h13) (hinj_e (hmemS hp2) (hmemS hp3) h23) x hx
  let ε : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ := fun p ↦
    if h : p ∈ V_bad then (hex_eps_at p h).choose else 0
  let badList : List (EuclideanSpace ℝ (Fin 2)) := hV_bad.toFinset.toList
  let pList : Fin n → List (ℝ × ℝ × ℝ × ℝ × ℝ) := fun i ↦
    (badList.filter (fun p₀ ↦ p₀ ∈ pseudolineGraph (f i))).map
      (fun p₀ ↦ (p₀ 0, δ p₀, f i (p₀ 0 - δ p₀), f i (p₀ 0 + δ p₀), ε p₀ i))
  let g : Fin n → ℝ → ℝ := fun i ↦ applyPerturbList (pList i) (f i)
  have hdisj_x : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin 2), q₁ ∈ V_all → q₂ ∈ V_all → q₁ 0 ≠ q₂ 0 →
      Disjoint (Ix q₁) (Ix q₂) := by
    intro q₁ q₂ hq1 hq2 hxne; have hs1 := hsepx q₁ q₂ hq2 hxne.symm
    have hs2 := hsepx q₂ q₁ hq1 hxne; rw [abs_sub_comm] at hs2
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hd1 := abs_sub_le_of_mem_Icc hx1; have hd2 := abs_sub_le_of_mem_Icc hx2
    have htri : |q₂ 0 - q₁ 0| ≤ |x - q₁ 0| + |x - q₂ 0| := by
      simpa [sub_sub_sub_cancel_right] using abs_sub (x - q₁ 0) (x - q₂ 0)
    have := hδ_pos q₁; have := hδ_pos q₂; linarith
  have hpair_f : ∀ i : Fin n, (badList.filter (fun q ↦ q ∈ pseudolineGraph (f i))).Pairwise
        (fun q₁ q₂ ↦ Disjoint (Ix q₁) (Ix q₂)) := fun i ↦
    ((Finset.nodup_toList _).filter _).imp_of_mem fun hq₁ hq₂ hne ↦ by
      rw [List.mem_filter, Finset.mem_toList, hV_bad.mem_toFinset, decide_eq_true_eq] at hq₁ hq₂
      exact hdisj_x _ _ hq₁.1.1 hq₂.1.1 (ne_zero_coord_of_mem_pseudolineGraph hq₁.2 hq₂.2 hne)
  have hg_outside : ∀ (i : Fin n) (x : ℝ),
      (∀ p₀ ∈ V_bad, p₀ ∈ pseudolineGraph (f i) → x ∉ Ix p₀) → g i x = f i x := fun i x hnot ↦
    applyPerturbList_eq_of_notMem fun t ht ↦ by
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_filter, Finset.mem_toList, hV_bad.mem_toFinset, decide_eq_true_eq] at hp₀
      exact hnot p₀ hp₀.1 hp₀.2
  have hg_inside : ∀ (i : Fin n) (p₀ : EuclideanSpace ℝ (Fin 2)) (hp₀ : p₀ ∈ V_bad),
      p₀ ∈ pseudolineGraph (f i) → ∀ x ∈ Ix p₀, g i x = seg p₀ i (ε p₀ i) x :=
    fun i p₀ hp₀ hpi x hx ↦ applyPerturbList_mem hx (hpair_f i)
      (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (hV_bad.mem_toFinset.mpr hp₀),
        decide_eq_true_eq.mpr hpi⟩)
  have h_in_bound : ∀ p₀ (hp₀ : p₀ ∈ V_bad) (i : Fin n), p₀ ∈ pseudolineGraph (f i) →
      ∀ x ∈ Ix p₀, |g i x - p₀ 1| < η p₀ := by
    intro p₀ hp₀ i hpi x hx; have heps := (hex_eps_at p₀ hp₀).choose_spec
    have hε_eq : ε p₀ = (hex_eps_at p₀ hp₀).choose := dite_eq_left hp₀
    rw [hg_inside i p₀ hp₀ hpi x hx, hε_eq]
    have h1 := hin p₀ i hpi (p₀ 0 - δ p₀) ⟨le_rfl, by linarith [hδ_pos p₀]⟩
    have h2 := hin p₀ i hpi (p₀ 0 + δ p₀) ⟨by linarith [hδ_pos p₀], le_rfl⟩
    calc |seg p₀ i ((hex_eps_at p₀ hp₀).choose i) x - p₀ 1|
        ≤ max |f i (p₀ 0 - δ p₀) - p₀ 1| |f i (p₀ 0 + δ p₀) - p₀ 1| +
            |(hex_eps_at p₀ hp₀).choose i| := abs_localPerturbedEdge_sub_le (hδ_pos p₀) hx
      _ < η p₀ / 4 + η p₀ / 4 := add_lt_add (max_lt h1 h2) (heps.1 i)
      _ < η p₀ := by linarith [hη_pos p₀]
  exact {
    g := g, δ := δ, η := η, cont := fun i ↦ continuous_applyPerturbList (hf.continuous i)
      (fun t ht ↦ by obtain ⟨p₀, _, rfl⟩ := List.mem_map.mp ht; exact ⟨hδ_pos p₀, rfl, rfl⟩)
      (List.pairwise_map.mpr ((hpair_f i).imp fun h ↦ h)),
    agree := fun u i hui ↦ by
      have hnot : ∀ p₀ ∈ V_bad, p₀ ∈ pseudolineGraph (f i) → u.1 0 ∉ Ix p₀ := by
        intro p₀ hp₀ hpi hxu; have h1 := hin p₀ i hpi (u.1 0) hxu; rw [← hui, abs_lt] at h1
        exact hbox p₀ u.1 u.2.1 (fun h ↦ hp₀.2 (h ▸ u.2))
          ⟨hxu, ⟨by linarith [hη_pos p₀], by linarith [hη_pos p₀]⟩⟩
      rw [hg_outside i (u.1 0) hnot, hui],
    δ_pos := fun p₀ _ ↦ hδ_pos p₀, η_pos := fun p₀ _ ↦ hη_pos p₀, no_vert := fun p₀ _ ↦ hbox p₀,
    disj := fun p₀ hp₀ q hqB hqne ↦ Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩ ↦ by
      by_cases hx0 : q 0 = p₀ 0
      · have hy_sep := hsepy p₀ q hqB.1 hx0 hqne
        have hy_sep2 := hsepy q p₀ hp₀.1 hx0.symm hqne.symm; rw [abs_sub_comm] at hy_sep2
        have hd1 := abs_sub_le_of_mem_Icc hy1; have hd2 := abs_sub_le_of_mem_Icc hy2
        have htri : |q 1 - p₀ 1| ≤ |y - p₀ 1| + |y - q 1| := by
          simpa [sub_sub_sub_cancel_right] using abs_sub (y - p₀ 1) (y - q 1)
        have := hη_pos p₀; have := hη_pos q; linarith
      · exact Set.disjoint_left.mp (hdisj_x p₀ q hp₀.1 hqB.1 (Ne.symm hx0)) hx1 hx2,
    out_box := fun p₀ hp₀ i hi x hx ↦ by
      by_cases hex_q : ∃ q ∈ V_bad, q ∈ pseudolineGraph (f i) ∧ x ∈ Ix q
      · obtain ⟨q, hqB, hqi, hxq⟩ := hex_q; have hqne : q ≠ p₀ := fun h ↦ hi (h ▸ hqi)
        have hqx0 : q 0 = p₀ 0 := by
          by_contra hx0; exact Set.disjoint_left.mp (hdisj_x p₀ q hp₀.1 hqB.1 (Ne.symm hx0)) hx hxq
        have hq1_eq : f i (p₀ 0) = q 1 := hqx0 ▸ hqi.symm
        have hbnd1 : 2 * η p₀ ≤ |q 1 - p₀ 1| := hq1_eq ▸ hout0 p₀ i hi
        have hbnd2 : 3 * η q ≤ |q 1 - p₀ 1| :=
          abs_sub_comm (p₀ 1) (q 1) ▸ hsepy q p₀ hp₀.1 hqx0.symm hqne.symm
        have hgq := h_in_bound q hqB i hqi x hxq
        have htri : |q 1 - p₀ 1| ≤ |g i x - q 1| + |g i x - p₀ 1| := by
          rw [add_comm]; simpa [sub_sub_sub_cancel_right] using abs_sub (g i x - p₀ 1) (g i x - q 1)
        have := hη_pos p₀; have := hη_pos q; linarith
      · push Not at hex_q; rw [hg_outside i x hex_q]; exact hout p₀ i hi x hx,
    in_box := h_in_bound,
    uniq_cross := fun p₀ hp₀ i j hij hpi hpj ↦ by
      obtain ⟨x_star, ⟨hx_mem, hx_eq⟩, hx_uniq⟩ :=
        (hex_eps_at p₀ hp₀).choose_spec.2.1 i j hij hpi hpj
      have hε_eq : ε p₀ = (hex_eps_at p₀ hp₀).choose := dite_eq_left hp₀
      refine ⟨x_star, ⟨hx_mem, ?_⟩, fun y ⟨hy, hy_eq⟩ ↦ hx_uniq y ⟨hy, ?_⟩⟩
      · rwa [hg_inside i p₀ hp₀ hpi x_star hx_mem, hg_inside j p₀ hp₀ hpj x_star hx_mem, hε_eq]
      · rwa [hg_inside i p₀ hp₀ hpi y hy, hg_inside j p₀ hp₀ hpj y hy, hε_eq] at hy_eq,
    no_triple := fun p₀ hp₀ i₁ i₂ i₃ h12 h13 h23 hp1 hp2 hp3 x hx ⟨heq12, heq13⟩ ↦ by
      have hε_eq : ε p₀ = (hex_eps_at p₀ hp₀).choose := dite_eq_left hp₀
      rw [hg_inside i₁ p₀ hp₀ hp1 x hx, hg_inside i₂ p₀ hp₀ hp2 x hx, hε_eq] at heq12
      rw [hg_inside i₁ p₀ hp₀ hp1 x hx, hg_inside i₃ p₀ hp₀ hp3 x hx, hε_eq] at heq13
      exact (hex_eps_at p₀ hp₀).choose_spec.2.2
        i₁ i₂ i₃ h12 h13 h23 hp1 hp2 hp3 x hx ⟨heq12, heq13⟩,
    out_eq := hg_outside }

/-- Székely's richness graph of an arrangement of `n` pseudolines has classical topological
crossing number at most `n.choose 2`. -/
theorem richnessGraph_topologicalCrossingNumber_le {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) :
    (richnessGraph hf k).topologicalCrossingNumber ≤ n.choose 2 := by classical
  let W := exists_generalPosition_perturbation hf k
  let γ : ∀ ⦃u v : ↥(richVertices f k)⦄, (richnessGraph hf k).Adj u v →
      _root_.Path (richnessVertexPos u) (richnessVertexPos v) :=
    fun _ _ h ↦ curveEdgePath hf k W.cont W.agree h
  let V_all := LineArrangement.vertices (pseudolineFamily f); let V_bad := V_all \ richVertices f k
  have hV_all : V_all.Finite := hf.finite_vertices; have hV_bad : V_bad.Finite := hV_all.sdiff
  let Ix : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun p₀ ↦ Icc (p₀ 0 - W.δ p₀) (p₀ 0 + W.δ p₀)
  have hmk_eq : ∀ {z : ℂ} {w : ↥(richVertices f k)},
      mkPoint z.re z.im = w.1 → z = richnessVertexPos w := fun {z w} heq ↦ by
    rw [euclideanSpace_fin2_eq_mkPoint w.1, mkPoint_inj] at heq; exact Complex.ext heq.1 heq.2
  have hne_pl : ∀ {a₁ b₁ a₂ b₂ : ↥(richVertices f k)}
      (ha₁ : (richnessGraph hf k).Adj a₁ b₁) (ha₂ : (richnessGraph hf k).Adj a₂ b₂) (x : ℝ),
      s(a₁, b₁) ≠ s(a₂, b₂) → x ∈ Ioo (min (a₁.1 0) (b₁.1 0)) (max (a₁.1 0) (b₁.1 0)) →
      x ∈ Ioo (min (a₂.1 0) (b₂.1 0)) (max (a₂.1 0) (b₂.1 0)) →
      hf.edgePseudoline k ha₁ ≠ hf.edgePseudoline k ha₂ := fun ha₁ ha₂ _ hne hx₁ hx₂ heq ↦
    Set.disjoint_left.mp (disjoint_Ioo_x_of_consecutive (hf.edgePseudoline_spec k ha₁)
      (heq ▸ hf.edgePseudoline_spec k ha₂) hne) hx₁ hx₂
  have hcross_box : ∀ {i j : Fin n} (hij : i ≠ j) {x y : ℝ}, W.g i x = y → W.g j x = y →
      (∀ w : ↥(richVertices f k), mkPoint x y ≠ w.1) →
      ∃! p₀ ∈ V_bad, (x, y) ∈ Ix p₀ ×ˢ Icc (p₀ 1 - W.η p₀) (p₀ 1 + W.η p₀) ∧
        p₀ ∈ pseudolineGraph (f i) ∧ p₀ ∈ pseudolineGraph (f j) := by
    intro i j hij x y hgi hgj hnot_rich
    by_cases hex : ∃ p₀ ∈ V_bad, (p₀ ∈ pseudolineGraph (f i) ∨ p₀ ∈ pseudolineGraph (f j)) ∧
        x ∈ Ix p₀
    · obtain ⟨p₀, hp₀, hpij, hx⟩ := hex
      have hpi : p₀ ∈ pseudolineGraph (f i) := by
        by_contra hni; have hpj := hpij.resolve_left hni
        have hlt := W.in_box p₀ hp₀ j hpj x hx; have hgt := W.out_box p₀ hp₀ i hni x hx
        rw [hgi] at hgt; rw [hgj] at hlt; linarith
      have hpj : p₀ ∈ pseudolineGraph (f j) := by
        by_contra hnj; have hlt := W.in_box p₀ hp₀ i hpi x hx
        have hgt := W.out_box p₀ hp₀ j hnj x hx; rw [hgi] at hlt; rw [hgj] at hgt; linarith
      have hy : y ∈ Icc (p₀ 1 - W.η p₀) (p₀ 1 + W.η p₀) := by
        have hlt := W.in_box p₀ hp₀ i hpi x hx; rw [hgi, abs_lt] at hlt
        exact ⟨by linarith, by linarith⟩
      refine ⟨p₀, ⟨hp₀, ⟨hx, hy⟩, hpi, hpj⟩, fun q ⟨hq, hqbox, _, _⟩ ↦ ?_⟩
      by_contra hqne; exact Set.disjoint_left.mp (W.disj p₀ hp₀ q hq hqne) ⟨hx, hy⟩ hqbox
    · push Not at hex
      have hfi : mkPoint x y ∈ pseudolineGraph (f i) := by
        change mkPoint x y 1 = f i (mkPoint x y 0)
        simp [← W.out_eq i x (fun p₀ hp₀ hpi hx ↦ hex p₀ hp₀ (Or.inl hpi) hx), hgi]
      have hfj : mkPoint x y ∈ pseudolineGraph (f j) := by
        change mkPoint x y 1 = f j (mkPoint x y 0)
        simp [← W.out_eq j x (fun p₀ hp₀ hpj hx ↦ hex p₀ hp₀ (Or.inr hpj) hx), hgj]
      have hpV : mkPoint x y ∈ V_all :=
        hf.eq_crossingPoint_of_mem hij hfi hfj ▸ hf.crossingPoint_mem_vertices hij
      have hp_not_bad : mkPoint x y ∉ V_bad := fun hbad ↦ by
        have hδ₀ := W.δ_pos (mkPoint x y) hbad
        exact hex (mkPoint x y) hbad (Or.inl hfi) ⟨by simp; linarith, by simp; linarith⟩
      exact absurd rfl (hnot_rich ⟨mkPoint x y, by by_contra hnr; exact hp_not_bad ⟨hpV, hnr⟩⟩)
  have hno_vert : ∀ ⦃u v : ↥(richVertices f k)⦄ (h : (richnessGraph hf k).Adj u v)
      (w : ↥(richVertices f k)), richnessVertexPos w ∉ γ h '' Ioo (0 : I) 1 := by
    intro u v h w hw; dsimp only [γ] at hw; rw [mem_curveEdgePath_image_Ioo_iff] at hw
    have hsp := hf.edgePseudoline_spec k h; let i := hf.edgePseudoline k h
    have hnot_bad : ∀ p₀ ∈ V_bad, p₀ ∈ pseudolineGraph (f i) → w.1 0 ∉ Ix p₀ := by
      intro p₀ hp₀ hpi hxw; have hlt := W.in_box p₀ hp₀ i hpi (w.1 0) hxw
      have hw1 : W.g i (w.1 0) = w.1 1 := hw.2.symm; rw [hw1, abs_lt] at hlt
      exact W.no_vert p₀ hp₀ w.1 w.2.1 (fun heq ↦ hp₀.2 (heq ▸ w.2))
        ⟨hxw, ⟨by linarith, by linarith⟩⟩
    have hfi : w.1 ∈ pseudolineGraph (f i) := by
      change w.1 1 = f i (w.1 0); rw [← W.out_eq i (w.1 0) hnot_bad]; exact hw.2
    exact hsp.2.2.2 w.1 ⟨w.2, hfi⟩ hw.1
  have hsimple : (richnessGraph hf k).IsSimpleDrawing richnessVertexPos γ := by
    refine ⟨⟨richnessVertexPos_injective,
      fun _ _ h ↦ curveEdgePath_injective hf k W.cont W.agree h,
      fun _ _ h ↦ curveEdgePath_range_symm hf k W.cont W.agree h, hno_vert, ?_⟩,
      fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ ?_, fun u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
    · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
      rw [Set.disjoint_left]; intro z hz₁ hz₂; have hz₁_mem : z ∈ γ h '' Ioo (0 : I) 1 := hz₁
      dsimp only [γ] at hz₁ hz₂; rw [mem_curveEdgePath_image_Ioo_iff] at hz₁ hz₂
      have hij := hne_pl h h' z.re hne hz₁.1 hz₂.1
      obtain ⟨p₀, ⟨hp₀, _, hpi, hpj⟩, _⟩ := hcross_box hij hz₁.2.symm hz₂.2.symm
        fun w₀ heq ↦ hno_vert h w₀ (hmk_eq heq ▸ hz₁_mem)
      have hsp₁ := hf.edgePseudoline_spec k h; have hsp₂ := hf.edgePseudoline_spec k h'
      have hw_mem₁ : w.1 ∈ pseudolineGraph (f (hf.edgePseudoline k h)) :=
        Sym2.mem_iff.mp hw₁ |>.elim (fun e ↦ e ▸ hsp₁.1) (fun e ↦ e ▸ hsp₁.2.1)
      have hw_mem₂ : w.1 ∈ pseudolineGraph (f (hf.edgePseudoline k h')) :=
        Sym2.mem_iff.mp hw₂ |>.elim (fun e ↦ e ▸ hsp₂.1) (fun e ↦ e ▸ hsp₂.2.1)
      exact hp₀.2 (((hf.eq_crossingPoint_of_mem hij hw_mem₁ hw_mem₂).trans
        (hf.eq_crossingPoint_of_mem hij hpi hpj).symm) ▸ w.2)
    · refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have hz₁' := hz₁; have hz₂' := hz₂; dsimp only [γ] at hz₁' hz₂'
      rw [Set.mem_inter_iff, mem_curveEdgePath_image_Ioo_iff,
        mem_curveEdgePath_image_Ioo_iff] at hz₁' hz₂'
      have hij := hne_pl h₁ h₂ z₁.re hne hz₁'.1.1 hz₁'.2.1
      obtain ⟨p₁, ⟨hp₁, hp₁box, h1i, h1j⟩, _⟩ := hcross_box hij hz₁'.1.2.symm hz₁'.2.2.symm
        fun w₀ heq ↦ hno_vert h₁ w₀ (hmk_eq heq ▸ hz₁.1)
      obtain ⟨p₂, ⟨hp₂, hp₂box, h2i, h2j⟩, _⟩ := hcross_box hij hz₂'.1.2.symm hz₂'.2.2.symm
        fun w₀ heq ↦ hno_vert h₁ w₀ (hmk_eq heq ▸ hz₂.1)
      have hp12_eq : p₁ = p₂ :=
        (hf.eq_crossingPoint_of_mem hij h1i h1j).trans (hf.eq_crossingPoint_of_mem hij h2i h2j).symm
      subst hp12_eq
      have hx_eq : z₁.re = z₂.re := (W.uniq_cross p₁ hp₁ _ _ hij h1i h1j).unique
        ⟨hp₁box.1, hz₁'.1.2.symm.trans hz₁'.2.2⟩ ⟨hp₂box.1, hz₂'.1.2.symm.trans hz₂'.2.2⟩
      apply Complex.ext hx_eq; rw [hz₁'.1.2, hz₂'.1.2, hx_eq]
    · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
      have hz₁_mem : z ∈ γ h₁ '' Ioo (0 : I) 1 := hz₁
      dsimp only [γ] at hz₁ hz₂ hz₃; rw [mem_curveEdgePath_image_Ioo_iff] at hz₁ hz₂ hz₃
      have h12_i := hne_pl h₁ h₂ z.re h12 hz₁.1 hz₂.1
      have h13_i := hne_pl h₁ h₃ z.re h13 hz₁.1 hz₃.1
      have h23_i := hne_pl h₂ h₃ z.re h23 hz₂.1 hz₃.1
      have hnot_rich : ∀ w₀ : ↥(richVertices f k), mkPoint z.re z.im ≠ w₀.1 :=
        fun w₀ heq ↦ hno_vert h₁ w₀ (hmk_eq heq ▸ hz₁_mem)
      obtain ⟨p₁₂, ⟨hp₁₂, hpbox, hp1, hp2⟩, _⟩ := hcross_box h12_i hz₁.2.symm hz₂.2.symm hnot_rich
      obtain ⟨p₁₃, ⟨hp₁₃, hpbox13, _, hp3'⟩, _⟩ := hcross_box h13_i hz₁.2.symm hz₃.2.symm hnot_rich
      have hp_eq : p₁₂ = p₁₃ := by_contra fun hne_p ↦
        Set.disjoint_left.mp (W.disj p₁₂ hp₁₂ p₁₃ hp₁₃ (Ne.symm hne_p)) hpbox hpbox13
      subst hp_eq
      exact W.no_triple p₁₂ hp₁₂ _ _ _ h12_i h13_i h23_i hp1 hp2 hp3' z.re hpbox.1
        ⟨hz₁.2.symm.trans hz₂.2, hz₁.2.symm.trans hz₃.2⟩
  refine hsimple.topologicalCrossingNumber_le.trans ?_
  rw [SimpleGraph.crossingCount_def]
  let CrossSet := {q : Sym2 (Sym2 ↥(richVertices f k)) × ℂ |
    ∃ (u v u' v' : ↥(richVertices f k))
      (h : (richnessGraph hf k).Adj u v) (h' : (richnessGraph hf k).Adj u' v'),
      q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  let TargetSet := {t : EuclideanSpace ℝ (Fin 2) × Set (Fin n) | t.1 ∈ V_bad ∧
    ∃ i j : Fin n, i ≠ j ∧ t.2 = ({i, j} : Set (Fin n)) ∧
      t.1 ∈ pseudolineGraph (f i) ∧ t.1 ∈ pseudolineGraph (f j)}
  have hTarget_fin : TargetSet.Finite :=
    (hV_bad.prod (Set.finite_univ (α := Set (Fin n)))).subset fun t ht ↦ ⟨ht.1, trivial⟩
  have hex_witness : ∀ q : ↥CrossSet, ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (i j : Fin n),
      p₀ ∈ V_bad ∧ i ≠ j ∧ (q.1.2.re, q.1.2.im) ∈ Ix p₀ ×ˢ Icc (p₀ 1 - W.η p₀) (p₀ 1 + W.η p₀) ∧
      p₀ ∈ pseudolineGraph (f i) ∧ p₀ ∈ pseudolineGraph (f j) ∧
      ∃ (u v u' v' : ↥(richVertices f k)) (h : (richnessGraph hf k).Adj u v)
        (h' : (richnessGraph hf k).Adj u' v'),
        q.1.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        hf.edgePseudoline k h = i ∧ hf.edgePseudoline k h' = j ∧
        q.1.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) := by
    rintro ⟨⟨p, z⟩, u, v, u', v', h, h', hp, hne, hz⟩; have hz' := hz; dsimp only [γ] at hz'
    rw [Set.mem_inter_iff, mem_curveEdgePath_image_Ioo_iff, mem_curveEdgePath_image_Ioo_iff] at hz'
    have hij := hne_pl h h' z.re hne hz'.1.1 hz'.2.1
    obtain ⟨p₀, ⟨hp₀, hpbox, hpi, hpj⟩, _⟩ := hcross_box hij hz'.1.2.symm hz'.2.2.symm
      fun w₀ heq ↦ hno_vert h w₀ (hmk_eq heq ▸ hz.1)
    exact ⟨p₀, hf.edgePseudoline k h, hf.edgePseudoline k h', hp₀, hij, hpbox, hpi, hpj,
      u, v, u', v', h, h', hp, hne, rfl, rfl, hz⟩
  let ψ : ↥CrossSet → ↥TargetSet := fun q ↦
    let hw := hex_witness q; let hs := hw.choose_spec.choose_spec.choose_spec
    ⟨(hw.choose, ({hw.choose_spec.choose, hw.choose_spec.choose_spec.choose} : Set (Fin n))),
      hs.1, hw.choose_spec.choose, hw.choose_spec.choose_spec.choose, hs.2.1, rfl,
      hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ heq; have hval := congrArg Subtype.val heq; dsimp only [ψ] at hval
    generalize hw₁_eq : (hex_witness q₁).choose = p₁
    generalize hi₁_eq : (hex_witness q₁).choose_spec.choose = i₁
    generalize hj₁_eq : (hex_witness q₁).choose_spec.choose_spec.choose = j₁
    generalize hw₂_eq : (hex_witness q₂).choose = p₂
    generalize hi₂_eq : (hex_witness q₂).choose_spec.choose = i₂
    generalize hj₂_eq : (hex_witness q₂).choose_spec.choose_spec.choose = j₂
    obtain ⟨hp₁, hij₁, hbox₁, hpi₁, hpj₁, u₁, v₁, u₁', v₁', h₁, h₁', hp_eq₁, _,
      hei₁, hej₁, hz₁⟩ := (hex_witness q₁).choose_spec.choose_spec.choose_spec
    obtain ⟨hp₂, hij₂, hbox₂, hpi₂, hpj₂, u₂, v₂, u₂', v₂', h₂, h₂', hp_eq₂, _,
      hei₂, hej₂, hz₂⟩ := (hex_witness q₂).choose_spec.choose_spec.choose_spec
    simp only [hw₁_eq, hw₂_eq] at *
    simp only [hi₁_eq, hi₂_eq] at *
    simp only [hj₁_eq, hj₂_eq] at *
    have hp₀_eq : p₁ = p₂ := congrArg Prod.fst hval
    have hpair_eq : ({i₁, j₁} : Set (Fin n)) = {i₂, j₂} := congrArg Prod.snd hval; subst hp₀_eq
    have hs_eq : (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
      have hi1 : i₁ ∈ ({i₂, j₂} : Set (Fin n)) := hpair_eq ▸ Set.mem_insert _ _
      have hj1 : j₁ ∈ ({i₂, j₂} : Set (Fin n)) :=
        hpair_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi1 hj1
      rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
      · exact absurd rfl hij₁
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hij₁
    rw [Set.mem_inter_iff, mem_curveEdgePath_image_Ioo_iff,
      mem_curveEdgePath_image_Ioo_iff] at hz₁ hz₂
    rw [hei₁, hej₁] at hz₁; rw [hei₂, hej₂] at hz₂
    have hx_eq : q₁.1.2.re = q₂.1.2.re := by
      rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (W.uniq_cross p₁ hp₁ _ _ hij₂ hpi₂ hpj₂).unique
          ⟨hbox₁.1, hz₁.1.2.symm.trans hz₁.2.2⟩ ⟨hbox₂.1, hz₂.1.2.symm.trans hz₂.2.2⟩
      · exact (W.uniq_cross p₁ hp₁ _ _ hij₂ hpi₂ hpj₂).unique
          ⟨hbox₁.1, hz₁.2.2.symm.trans hz₁.1.2⟩ ⟨hbox₂.1, hz₂.1.2.symm.trans hz₂.2.2⟩
    have hz_eq : q₁.1.2 = q₂.1.2 := by
      rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Complex.ext hx_eq (by rw [hz₁.1.2, hz₂.1.2, hx_eq])
      · exact Complex.ext hx_eq (by rw [hz₁.1.2, hz₂.2.2, hx_eq])
    have hsame_edge : ∀ {m : Fin n} {a₁ b₁ a₂ b₂ : ↥(richVertices f k)}
        (ha₁ : (richnessGraph hf k).Adj a₁ b₁) (ha₂ : (richnessGraph hf k).Adj a₂ b₂),
        hf.edgePseudoline k ha₁ = m → hf.edgePseudoline k ha₂ = m →
        q₁.1.2.re ∈ Ioo (min (a₁.1 0) (b₁.1 0)) (max (a₁.1 0) (b₁.1 0)) →
        q₁.1.2.re ∈ Ioo (min (a₂.1 0) (b₂.1 0)) (max (a₂.1 0) (b₂.1 0)) →
        s(a₁, b₁) = s(a₂, b₂) := fun ha₁ ha₂ hm₁ hm₂ hx₁ hx₂ ↦ by_contra fun hne_e ↦
      hne_pl ha₁ ha₂ q₁.1.2.re hne_e hx₁ hx₂ (hm₁.trans hm₂.symm)
    have he_pair : s(s(u₁, v₁), s(u₁', v₁')) = s(s(u₂, v₂), s(u₂', v₂')) := by
      rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hsame_edge h₁ h₂ hei₁ hei₂ hz₁.1.1 (hx_eq ▸ hz₂.1.1),
          hsame_edge h₁' h₂' hej₁ hej₂ hz₁.2.1 (hx_eq ▸ hz₂.2.1)]
      · rw [hsame_edge h₁ h₂' hei₁ hej₂ hz₁.1.1 (hx_eq ▸ hz₂.2.1),
          hsame_edge h₁' h₂ hej₁ hei₂ hz₁.2.1 (hx_eq ▸ hz₂.1.1), Sym2.eq_swap]
    exact Subtype.ext (Prod.ext (hp_eq₁.trans (he_pair.trans hp_eq₂.symm)) hz_eq)
  let instFinTarget := hTarget_fin.fintype
  let instFinCross := @Fintype.ofFinite _ (@Finite.of_injective _ _ instFinTarget.finite ψ hψ_inj)
  have hle_card : CrossSet.ncard ≤ TargetSet.ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_le_of_injective ψ hψ_inj
  refine hle_card.trans ?_; rw [Set.ncard_eq_toFinset_card _ hTarget_fin]
  let fiber : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2) × Set (Fin n)) :=
    fun p₀ ↦ ((Finset.univ.filter (fun i : Fin n ↦ p₀ ∈ pseudolineGraph (f i))).powersetCard
      2).image (fun s : Finset (Fin n) ↦ (p₀, (s : Set (Fin n))))
  have hdecomp : hTarget_fin.toFinset = hV_bad.toFinset.biUnion fiber := by
    ext ⟨p₀, S⟩; dsimp only [fiber]; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq, TargetSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hp₀, i, j, hij, hS, hpi, hpj⟩ ↦ ⟨p₀, hp₀, {i, j}, ⟨fun x hx ↦ ?_,
        Finset.card_pair hij⟩, ⟨rfl, hS ▸ Finset.coe_pair⟩⟩,
      fun ⟨q, hq, s, ⟨hsub, hcard⟩, hq_eq, hS⟩ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpi
      · rw [Finset.mem_singleton.mp hx']; exact hpj
    · subst hq_eq; obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
      exact ⟨hq, i, j, hij, hS ▸ Finset.coe_pair, hsub (Finset.mem_insert_self i {j}),
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))⟩
  have hfiber_card : ∀ p₀ ∈ hV_bad.toFinset,
      (fiber p₀).card = (LineArrangement.multiplicity (pseudolineFamily f) p₀).choose 2 := by
    intro p₀ _; dsimp only [fiber]; rw [Finset.card_image_of_injective _ (fun s₁ s₂ h ↦
      Finset.coe_injective (congrArg Prod.snd h)), Finset.card_powersetCard,
      ← ncard_pseudolineGraph_eq_multiplicity hf p₀, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2; ext i; simp
  rw [hdecomp, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber_card]
    refine (Finset.sum_le_sum_of_subset fun p hp ↦
      hV_all.mem_toFinset.mpr (hV_bad.mem_toFinset.mp hp).1).trans_eq ?_
    rw [← finsum_mem_eq_finite_toFinset_sum _ hV_all,
      ← LineArrangement.choose_two_ncard_eq_finsum_choose_two_multiplicity
        (finite_pseudolineFamily f) hf.isLineArrangement, hf.ncard_pseudolineFamily]
  · intro p₁ _ p₂ _ hpne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht₁ ht₂
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp ht₁; obtain ⟨s₂, _, h2⟩ := Finset.mem_image.mp ht₂
    exact hpne (congrArg Prod.fst h2).symm

end PlanarDrawing

/-! ### 4. Dual Szemerédi–Trotter Theorem (Lemma 2) -/

section DualSzemerediTrotter

private lemma topologicalCrossingNumber_real_le_sq_div_two {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : IsEuclideanPseudolineArrangement f) (k : ℕ) (hn : 1 ≤ n) :
    ((richnessGraph hf k).topologicalCrossingNumber : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  refine (Nat.cast_le.mpr (richnessGraph_topologicalCrossingNumber_le hf k)).trans ?_
  rw [Nat.choose_two_right, le_div_iff₀ (by norm_num)]
  have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (n * (n - 1)) 2
  push_cast [hn] at hdiv; nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

private lemma dual_st_algebra {k m e n : ℕ} {C c B : ℝ}
    (hk_pos : 0 < (k : ℝ)) (hC : 1 < C) (hc : 0 < c) (hB_nonneg : 0 ≤ B * (n : ℝ) ^ 2 / (k : ℝ) ^ 3)
    (h_edge : (k : ℝ) * (m : ℝ) ≤ (e : ℝ) + (n : ℝ))
    (hcr : 0 < m → C * (n : ℝ) < (k : ℝ) * (m : ℝ) →
      c * (e : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 2)
    (hconst : 1 ≤ B * (2 * c * ((C - 1) / C) ^ 3)) :
    (m : ℝ) ≤ C * (n : ℝ) / (k : ℝ) + B * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hcase : (k : ℝ) * (m : ℝ) ≤ C * (n : ℝ)
  · have hm_le : (m : ℝ) ≤ C * (n : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
    linarith
  · push Not at hcase
    have hm_pos_nat : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hcase; nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have he_ge : (C - 1) / C * (k : ℝ) * (m : ℝ) ≤ (e : ℝ) := by
      have h1 : (C - 1) * ((k : ℝ) * (m : ℝ)) ≤ C * (e : ℝ) := by nlinarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hdiv_le : c * ((C - 1) / C * (k : ℝ) * (m : ℝ)) ^ 3 / (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he_ge 3) hc.le) (sq_nonneg _)).trans
        (hcr hm_pos_nat hcase)
    rw [show c * ((C - 1) / C * (k : ℝ) * (m : ℝ)) ^ 3 / (m : ℝ) ^ 2 =
      c * ((C - 1) / C) ^ 3 * ((k : ℝ) ^ 3 * (m : ℝ)) by field_simp [hm_pos.ne']] at hdiv_le
    have hm_le2 : (m : ℝ) ≤ B * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hk_pos 3)]
      have hB_pos : 0 < B := pos_of_mul_pos_left (zero_lt_one.trans_le hconst) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hconst (show 0 ≤ (k : ℝ) ^ 3 * (m : ℝ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left (show 2 * c * ((C - 1) / C) ^ 3 *
        ((k : ℝ) ^ 3 * (m : ℝ)) ≤ (n : ℝ) ^ 2 by linarith) hB_pos.le
      linarith
    have hnonneg1 : 0 ≤ C * (n : ℝ) / (k : ℝ) := by positivity
    linarith

private lemma dual_szemeredi_trotter_of_crossing {n k : ℕ} {f : Fin n → ℝ → ℝ}
    (hk : 2 ≤ k) (hkn : k ≤ n - 1) (hf : IsEuclideanPseudolineArrangement f) {C c B : ℝ}
    (hC : 1 < C) (hc : 0 < c) (hB : 0 ≤ B) (hconst : 1 ≤ B * (2 * c * ((C - 1) / C) ^ 3))
    (hcr : ∀ [Finite ↥(richVertices f k)], 0 < Nat.card ↥(richVertices f k) →
      C * (n : ℝ) < (k : ℝ) * (Nat.card ↥(richVertices f k) : ℝ) →
      c * ((richnessGraph hf k).edgeSet.ncard : ℝ) ^ 3 / (Nat.card ↥(richVertices f k) : ℝ) ^ 2 ≤
        ((richnessGraph hf k).topologicalCrossingNumber : ℝ)) :
    (richVertexCount f k : ℝ) ≤ C * (n : ℝ) / (k : ℝ) + B * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_edge : (k : ℝ) * (richVertexCount f k : ℝ) ≤
      ((richnessGraph hf k).edgeSet.ncard : ℝ) + (n : ℝ) := by
    exact_mod_cast hf.mul_richVertexCount_le_edgeSet_add k
  let instFin : Finite ↥(richVertices f k) := (hf.finite_richVertices k).to_subtype
  have hcard_eq : Nat.card ↥(richVertices f k) = richVertexCount f k := Nat.card_coe_set_eq _
  refine dual_st_algebra hk_pos hC hc (by positivity) h_edge (fun hm_pos hgt ↦ ?_) hconst
  have hcr' := @hcr instFin (hcard_eq.symm ▸ hm_pos) (hcard_eq.symm ▸ hgt)
  rw [hcard_eq] at hcr'
  exact hcr'.trans (topologicalCrossingNumber_real_le_sq_div_two hf k (by omega))

/-- **Lemma 2 (first bound)**: for `5 ≤ k ≤ n - 1` and a Euclidean
pseudoline arrangement `f` of `n` curves, the number of $k$-rich vertices satisfies
$|V_k| \le 5 n / k + (125 / 2) n^2 / k^3$, proved unconditionally under standard Lean axioms. -/
theorem dual_szemeredi_trotter {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ}
    (hk : 5 ≤ k) (hkn : k ≤ n - 1) (hf : IsEuclideanPseudolineArrangement f) :
    (richVertexCount f k : ℝ) ≤
      5 * (n : ℝ) / (k : ℝ) + (125 / 2 : ℝ) * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  refine dual_szemeredi_trotter_of_crossing (c := 1 / 64) (by omega) hkn hf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun hm_pos hgt ↦ ?_)
  have hk_ge : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hedge : (k : ℝ) * (Nat.card ↥(richVertices f k) : ℝ) ≤
      ((richnessGraph hf k).edgeSet.ncard : ℝ) + (n : ℝ) := by
    rw [Nat.card_coe_set_eq]; exact_mod_cast hf.mul_richVertexCount_le_edgeSet_add k
  exact (richnessGraph hf k).div_le_topologicalCrossingNumber (by exact_mod_cast (by nlinarith :
    4 * (Nat.card ↥(richVertices f k) : ℝ) ≤ ((richnessGraph hf k).edgeSet.ncard : ℝ))) hm_pos

universe u

/-- **Lemma 1 (Ajtai–Chvátal–Newborn–Szemerédi–Leighton and Ackerman Crossing
Lemma)**: for every nonempty finite simple graph `G`, `4 * |V| ≤ |E(G)|` implies
`(1 / 64) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`, and `(695 / 100) * |V| ≤ |E(G)|`
implies `(1 / 29) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`. -/
theorem ackerman_crossing_lemma {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 0 < Nat.card V) :
    (4 * Nat.card V ≤ G.edgeSet.ncard →
      (1 / 64 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
        (G.topologicalCrossingNumber : ℝ)) ∧
    ((695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
      (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
        (G.topologicalCrossingNumber : ℝ)) :=
  ⟨fun h4 ↦ G.div_le_topologicalCrossingNumber h4 hn,
    fun h695 ↦ PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber G hn h695⟩

/-- **Lemma 2 (sharper bound)**: for `8 ≤ k ≤ n - 1` and a Euclidean
pseudoline arrangement `f` of `n` curves, the number of $k$-rich vertices satisfies
$|V_k| \le 14 n / k + 18.12 \, n^2 / k^3$. -/
theorem dual_szemeredi_trotter_sharp {n : ℕ} {f : Fin n → ℝ → ℝ} {k : ℕ}
    (hk : 8 ≤ k) (hkn : k ≤ n - 1) (hf : IsEuclideanPseudolineArrangement f) :
    (richVertexCount f k : ℝ) ≤
      14 * (n : ℝ) / (k : ℝ) + (1812 / 100 : ℝ) * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  refine dual_szemeredi_trotter_of_crossing (c := 1 / 29) (by omega) hkn hf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun hm_pos hgt ↦ ?_)
  have hk_ge : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hedge : (k : ℝ) * (Nat.card ↥(richVertices f k) : ℝ) ≤
      ((richnessGraph hf k).edgeSet.ncard : ℝ) + (n : ℝ) := by
    rw [Nat.card_coe_set_eq]; exact_mod_cast hf.mul_richVertexCount_le_edgeSet_add k
  exact PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber
    (richnessGraph hf k) hm_pos (by nlinarith)
end DualSzemerediTrotter
end Papers.arxiv_2204_06101
end
