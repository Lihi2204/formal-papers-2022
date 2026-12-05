module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03820.Defs
public import Papers.arxiv_2201_03820.Parameterized
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 3 Bipartite Construction, Claims 1–3, and Diameter Six (`arXiv:2201.03820`)

This module formalizes the core bipartite graph construction `H` of `arXiv:2201.03820` Section 3
(`main.tex:542–1866`) from a Red-Blue Dominating Set instance `x`:

- **Construction** (`bipartiteConstruction x`): vertex set
  `A ∪ B ∪ C_0 ∪ ... ∪ C_{b-1} ∪ D ∪ {★, †}` with `|C_i| = |D| = b² + 3` and budget `ℓ = b + k + 2`.
- **Claim 1** (`claim_mvc_bipartiteConstruction`, `main.tex:587–593`): `mvc(H) = |B| + 1`.
- **Claim 2** (`claim_invariant_bipartiteConstruction`, `main.tex:595–603`, `claim-invariant`):
  for `k < |B|`, every vertex cover of `H` of size at most `|B| + k + 2` contains `B ∪ {★}`.
- **Forward direction & Claim 3** (`bipartiteConstruction_forward`, `main.tex:633–1859`):
  `x ∈ RBDS → HasEternalConnectedVertexCover H (|B| + k + 2)`.
- **Backward direction** (`bipartiteConstruction_backward`, `main.tex:607–631`):
  `HasEternalVertexCover H (|B| + k + 2) → x ∈ RBDS` whenever every blue vertex has a red neighbor
  and `k < |B|`.
- **Bipartiteness and diameter six** (`bipartiteConstruction_isBipartite`,
  `bipartiteConstruction_ediam_le_six`, `bipartiteConstruction_ediam_eq_six_of_no_common_neighbor`).

## Main definitions

- `Papers.arxiv_2201_03820.distinctList`, `starV`, `daggerV`, `redV`, `blueV`, `depStarV`,
  `depBlueV`, `bipartiteConstruction`, `starNode`, `daggerNode`, `redNode`, `blueNode`,
  `depStarNode`, `depBlueNode`.

## Main results

- `bipartiteConstruction_isBipartite`, `claim_mvc_bipartiteConstruction`,
  `claim_invariant_bipartiteConstruction`, `bipartiteConstruction_forward`,
  `bipartiteConstruction_backward`, `bipartiteConstruction_ediam_le_six`,
  `bipartiteConstruction_ediam_eq_six_of_no_common_neighbor`.
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section VertexEncoding

/-- Deduplicate a list of natural numbers preserving first occurrences. -/
def distinctList (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

/-- Membership in `distinctList l` matches membership in `l`. -/
theorem mem_distinctList {l : List ℕ} {v : ℕ} : v ∈ distinctList l ↔ v ∈ l :=
  mem_selectDistinct_replicate

/-- `distinctList l` has no duplicate entries. -/
theorem nodup_distinctList (l : List ℕ) : (distinctList l).Nodup :=
  nodup_selectDistinct _ _

/-- The length of `distinctList l` equals the cardinality of `l.toFinset`. -/
theorem length_distinctList (l : List ℕ) : (distinctList l).length = l.toFinset.card :=
  length_selectDistinct_replicate l

/-- `distinctList` is computable in polynomial time. -/
theorem computableInPolyTime_distinctList :
    ComputableInPolyTime distinctList (encList encNat) (encList encNat) := by
  unfold distinctList
  have hrep : ComputableInPolyTime (fun l : List ℕ => List.replicate l.length true)
      (encList encNat) encBits :=
    (bitsReplicate true).comp' (length_list encNat)
  exact (computableInPolyTime_selectDistinct encNat).comp' (id'.prod hrep)

/-- Vertex identifier for the universal vertex `★`. -/
def starV : ℕ := 0

/-- Vertex identifier for the backup vertex `†`. -/
def daggerV : ℕ := 1

/-- Vertex identifier for the `idx`-th distinct red vertex in `A`. -/
def redV (idx : ℕ) : ℕ := 4 * idx + 2

/-- Vertex identifier for the `i`-th distinct blue vertex in `B`. -/
def blueV (i : ℕ) : ℕ := 4 * i + 3

/-- Vertex identifier for the `j`-th dependent vertex of `★` in `D`. -/
def depStarV (j : ℕ) : ℕ := 4 * j + 4

/-- Vertex identifier for the `j`-th dependent vertex of blue vertex `i` in `C_i`, where
`s = b² + 3` is the dependent block size. -/
def depBlueV (s i j : ℕ) : ℕ := 4 * (i * s + j) + 5

/-- Disjointness and injectivity helpers for the mod-4 vertex encoding. -/
theorem starV_ne_daggerV : starV ≠ daggerV := by decide

/-- `starV ≠ redV idx`. -/
theorem starV_ne_redV (idx : ℕ) : starV ≠ redV idx := by unfold starV redV; omega

/-- `starV ≠ blueV i`. -/
theorem starV_ne_blueV (i : ℕ) : starV ≠ blueV i := by unfold starV blueV; omega

/-- `starV ≠ depStarV j`. -/
theorem starV_ne_depStarV (j : ℕ) : starV ≠ depStarV j := by unfold starV depStarV; omega

/-- `starV ≠ depBlueV s i j`. -/
theorem starV_ne_depBlueV (s i j : ℕ) : starV ≠ depBlueV s i j := by
  unfold starV depBlueV; omega

/-- `daggerV ≠ redV idx`. -/
theorem daggerV_ne_redV (idx : ℕ) : daggerV ≠ redV idx := by unfold daggerV redV; omega

/-- `daggerV ≠ blueV i`. -/
theorem daggerV_ne_blueV (i : ℕ) : daggerV ≠ blueV i := by unfold daggerV blueV; omega

/-- `daggerV ≠ depStarV j`. -/
theorem daggerV_ne_depStarV (j : ℕ) : daggerV ≠ depStarV j := by
  unfold daggerV depStarV; omega

/-- `daggerV ≠ depBlueV s i j`. -/
theorem daggerV_ne_depBlueV (s i j : ℕ) : daggerV ≠ depBlueV s i j := by
  unfold daggerV depBlueV; omega

/-- `redV idx ≠ blueV i`. -/
theorem redV_ne_blueV (idx i : ℕ) : redV idx ≠ blueV i := by unfold redV blueV; omega

/-- `redV idx ≠ depStarV j`. -/
theorem redV_ne_depStarV (idx j : ℕ) : redV idx ≠ depStarV j := by
  unfold redV depStarV; omega

/-- `redV idx ≠ depBlueV s i j`. -/
theorem redV_ne_depBlueV (idx s i j : ℕ) : redV idx ≠ depBlueV s i j := by
  unfold redV depBlueV; omega

/-- `blueV i ≠ depStarV j`. -/
theorem blueV_ne_depStarV (i j : ℕ) : blueV i ≠ depStarV j := by
  unfold blueV depStarV; omega

/-- `blueV i ≠ depBlueV s i' j`. -/
theorem blueV_ne_depBlueV (i s i' j : ℕ) : blueV i ≠ depBlueV s i' j := by
  unfold blueV depBlueV; omega

/-- `depStarV j ≠ depBlueV s i j'`. -/
theorem depStarV_ne_depBlueV (j s i j' : ℕ) : depStarV j ≠ depBlueV s i j' := by
  unfold depStarV depBlueV; omega

/-- Injectivity of `redV`. -/
theorem redV_injective {a b : ℕ} (h : redV a = redV b) : a = b := by
  unfold redV at h; omega

/-- Injectivity of `blueV`. -/
theorem blueV_injective {a b : ℕ} (h : blueV a = blueV b) : a = b := by
  unfold blueV at h; omega

/-- Injectivity of `depStarV`. -/
theorem depStarV_injective {a b : ℕ} (h : depStarV a = depStarV b) : a = b := by
  unfold depStarV at h; omega

/-- Injectivity of `depBlueV s` on `j₁, j₂ < s`. -/
theorem depBlueV_injective {s i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < s) (hj₂ : j₂ < s)
    (h : depBlueV s i₁ j₁ = depBlueV s i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold depBlueV at h
  have heq : i₁ * s + j₁ = i₂ * s + j₂ := by omega
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : i₁ * s + j₁ < (i₁ + 1) * s := by nlinarith
      have : (i₁ + 1) * s ≤ i₂ * s := Nat.mul_le_mul_right s hlt
      omega
    · have : i₂ * s + j₂ < (i₂ + 1) * s := by nlinarith
      have : (i₂ + 1) * s ≤ i₁ * s := Nat.mul_le_mul_right s hgt
      omega
  subst hi
  exact ⟨rfl, by omega⟩

end VertexEncoding

section BipartiteConstruction

/-- The Section 3 bipartite graph `H` constructed from an `RBDSInstance` (`arXiv:2201.03820`,
`main.tex:542–578`):
- vertex set `A ∪ B ∪ C_0 ∪ ... ∪ C_{b-1} ∪ D ∪ {★, †}` where `|C_i| = |D| = b² + 3`;
- structural edges `(v_p, u_q)` from `x.edges`, type-`i` sliding edges `(u_i, w)` for `w ∈ C_i`,
  type-`★` sliding edges `(★, w)` for `w ∈ D`, supplier edges `(★, v_p)` for `v_p ∈ A`, and the
  bridge edge `(★, †)`. -/
def bipartiteConstruction (x : RBDSInstance) : Graph :=
  let R := distinctList x.red
  let B := distinctList x.blue
  let r := R.length
  let b := B.length
  let s := b * b + 3
  let verts :=
    [starV, daggerV] ++
      ((List.range r).map redV ++
        ((List.range b).map blueV ++
          ((List.range s).map depStarV ++
            (List.range b).flatMap fun i => (List.range s).map fun j => depBlueV s i j)))
  let structEdges :=
    R.zipIdx.flatMap fun rp =>
      B.zipIdx.flatMap fun bp =>
        if x.edges.any (fun e => decide (e = (rp.1, bp.1))) then [(redV rp.2, blueV bp.2)] else []
  let slideBlueEdges :=
    (List.range b).flatMap fun i => (List.range s).map fun j => (blueV i, depBlueV s i j)
  let slideStarEdges := (List.range s).map fun j => (starV, depStarV j)
  let supplierEdges := (List.range r).map fun idx => (starV, redV idx)
  let edges :=
    (starV, daggerV) ::
      (structEdges ++ (slideBlueEdges ++ (slideStarEdges ++ supplierEdges)))
  ⟨verts, edges⟩

/-- Vertex membership characterization for `bipartiteConstruction x`. -/
theorem mem_bipartiteConstruction_vertices (x : RBDSInstance) (v : ℕ) :
    v ∈ (bipartiteConstruction x).vertices ↔
      v = starV ∨ v = daggerV ∨
      (∃ idx < (distinctList x.red).length, v = redV idx) ∨
      (∃ i < (distinctList x.blue).length, v = blueV i) ∨
      (∃ j < (distinctList x.blue).length * (distinctList x.blue).length + 3, v = depStarV j) ∨
      (∃ i < (distinctList x.blue).length,
        ∃ j < (distinctList x.blue).length * (distinctList x.blue).length + 3,
          v = depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j) := by
  simp only [bipartiteConstruction, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((rfl | rfl) | ⟨idx, hidx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨idx, hidx, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))))
  · rintro (rfl | rfl | ⟨idx, hidx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨idx, hidx, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))

/-- Directed edge-list membership characterization for `bipartiteConstruction x`. -/
theorem mem_bipartiteConstruction_edges (x : RBDSInstance) (u v : ℕ) :
    (u, v) ∈ (bipartiteConstruction x).edges ↔
      (u = starV ∧ v = daggerV) ∨
      (∃ (idx : ℕ) (hidx : idx < (distinctList x.red).length)
         (i : ℕ) (hi : i < (distinctList x.blue).length),
        ((distinctList x.red)[idx]'hidx, (distinctList x.blue)[i]'hi) ∈ x.edges ∧
        u = redV idx ∧ v = blueV i) ∨
      (∃ i < (distinctList x.blue).length,
        ∃ j < (distinctList x.blue).length * (distinctList x.blue).length + 3,
          u = blueV i ∧
          v = depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j) ∨
      (∃ j < (distinctList x.blue).length * (distinctList x.blue).length + 3,
        u = starV ∧ v = depStarV j) ∨
      (∃ idx < (distinctList x.red).length, u = starV ∧ v = redV idx) := by
  simp only [bipartiteConstruction, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists]
  constructor
  · rintro (⟨rfl, rfl⟩ |
      (⟨rv, idx, hrv, bv, i, hbv, hite⟩ |
      (⟨i, hi, j, hj, rfl, rfl⟩ |
      (⟨j, hj, rfl, rfl⟩ | ⟨idx, hidx, rfl, rfl⟩))))
    · exact Or.inl ⟨rfl, rfl⟩
    · by_cases hany : (x.edges.any fun e => decide (e = (rv, bv))) = true
      · simp only [hany, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hite
        obtain ⟨hidx, hrv_eq⟩ := List.getElem?_eq_some_iff.1 hrv
        obtain ⟨hi, hbv_eq⟩ := List.getElem?_eq_some_iff.1 hbv
        obtain ⟨e, he, heq⟩ := List.any_eq_true.1 hany
        rw [decide_eq_true_iff] at heq
        subst hrv_eq; subst hbv_eq
        exact Or.inr (Or.inl ⟨idx, hidx, i, hi, heq ▸ he, hite.1, hite.2⟩)
      · simp [hany] at hite
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ |
      ⟨idx, hidx, i, hi, hedge, rfl, rfl⟩ |
      ⟨i, hi, j, hj, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩ |
      ⟨idx, hidx, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨(distinctList x.red)[idx], idx, List.getElem?_eq_getElem hidx,
        (distinctList x.blue)[i], i, List.getElem?_eq_getElem hi, ?_⟩)
      have hany : (x.edges.any fun e =>
          decide (e = ((distinctList x.red)[idx], (distinctList x.blue)[i]))) = true :=
        List.any_eq_true.2 ⟨_, hedge, by simp⟩
      simp [hany]
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, rfl⟩)))

/-- The universal vertex `★` as a declared vertex of `bipartiteConstruction x`. -/
def starNode (x : RBDSInstance) : {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨starV, (mem_bipartiteConstruction_vertices x starV).2 (Or.inl rfl)⟩

/-- The backup vertex `†` as a declared vertex of `bipartiteConstruction x`. -/
def daggerNode (x : RBDSInstance) : {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨daggerV, (mem_bipartiteConstruction_vertices x daggerV).2 (Or.inr (Or.inl rfl))⟩

/-- The `idx`-th red vertex in `A` as a declared vertex of `bipartiteConstruction x`. -/
def redNode (x : RBDSInstance) (idx : ℕ) (hidx : idx < (distinctList x.red).length) :
    {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨redV idx, (mem_bipartiteConstruction_vertices x _).2
    (Or.inr (Or.inr (Or.inl ⟨idx, hidx, rfl⟩)))⟩

/-- The `i`-th blue vertex in `B` as a declared vertex of `bipartiteConstruction x`. -/
def blueNode (x : RBDSInstance) (i : ℕ) (hi : i < (distinctList x.blue).length) :
    {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨blueV i, (mem_bipartiteConstruction_vertices x _).2
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))⟩

/-- The `j`-th dependent vertex of `★` in `D` as a declared vertex of `bipartiteConstruction x`. -/
def depStarNode (x : RBDSInstance) (j : ℕ)
    (hj : j < (distinctList x.blue).length * (distinctList x.blue).length + 3) :
    {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨depStarV j, (mem_bipartiteConstruction_vertices x _).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))⟩

/-- The `j`-th dependent vertex of blue vertex `i` in `C_i` as a declared vertex of
`bipartiteConstruction x`. -/
def depBlueNode (x : RBDSInstance) (i j : ℕ) (hi : i < (distinctList x.blue).length)
    (hj : j < (distinctList x.blue).length * (distinctList x.blue).length + 3) :
    {v // v ∈ (bipartiteConstruction x).vertices} :=
  ⟨depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j,
    (mem_bipartiteConstruction_vertices x _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)))))⟩

/-- Underlying vertex identifier of `starNode x`. -/
theorem starNode_val (x : RBDSInstance) : (starNode x).1 = starV := by rfl

/-- Underlying vertex identifier of `daggerNode x`. -/
theorem daggerNode_val (x : RBDSInstance) : (daggerNode x).1 = daggerV := by rfl

/-- Underlying vertex identifier of `blueNode x i hi`. -/
theorem blueNode_val (x : RBDSInstance) (i : ℕ) (hi : i < (distinctList x.blue).length) :
    (blueNode x i hi).1 = blueV i := by rfl

/-- Underlying vertex identifier of `redNode x idx hidx`. -/
theorem redNode_val (x : RBDSInstance) (idx : ℕ) (hidx : idx < (distinctList x.red).length) :
    (redNode x idx hidx).1 = redV idx := by rfl

private theorem adj_star_dagger (x : RBDSInstance) :
    (bipartiteConstruction x).induced.Adj (starNode x) (daggerNode x) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨starV_ne_daggerV, Or.inl ((mem_bipartiteConstruction_edges x _ _).2 (Or.inl ⟨rfl, rfl⟩))⟩

private theorem adj_star_red (x : RBDSInstance) (idx : ℕ)
    (hidx : idx < (distinctList x.red).length) :
    (bipartiteConstruction x).induced.Adj (starNode x) (redNode x idx hidx) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨starV_ne_redV idx, Or.inl ((mem_bipartiteConstruction_edges x _ _).2
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, hidx, rfl, rfl⟩)))))⟩

private theorem adj_star_depStar (x : RBDSInstance) (j : ℕ)
    (hj : j < (distinctList x.blue).length * (distinctList x.blue).length + 3) :
    (bipartiteConstruction x).induced.Adj (starNode x) (depStarNode x j hj) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨starV_ne_depStarV j, Or.inl ((mem_bipartiteConstruction_edges x _ _).2
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)))))⟩

private theorem adj_blue_depBlue (x : RBDSInstance) (i j : ℕ)
    (hi : i < (distinctList x.blue).length)
    (hj : j < (distinctList x.blue).length * (distinctList x.blue).length + 3) :
    (bipartiteConstruction x).induced.Adj (blueNode x i hi) (depBlueNode x i j hi hj) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨blueV_ne_depBlueV _ _ _ _, Or.inl ((mem_bipartiteConstruction_edges x _ _).2
    (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl, rfl⟩))))⟩

private theorem adj_red_blue (x : RBDSInstance) (idx i : ℕ)
    (hidx : idx < (distinctList x.red).length) (hi : i < (distinctList x.blue).length)
    (he : ((distinctList x.red)[idx], (distinctList x.blue)[i]) ∈ x.edges) :
    (bipartiteConstruction x).induced.Adj (redNode x idx hidx) (blueNode x i hi) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  exact ⟨redV_ne_blueV idx i, Or.inl ((mem_bipartiteConstruction_edges x _ _).2
    (Or.inr (Or.inl ⟨idx, hidx, i, hi, he, rfl, rfl⟩)))⟩

/-- `bipartiteConstruction x` is always bipartite (`arXiv:2201.03820`, Section 3): `B ∪ {★}`
receives color `0` and `A ∪ D ∪ (⋃ C_i) ∪ {†}` receives color `1`. -/
theorem bipartiteConstruction_isBipartite (x : RBDSInstance) :
    (bipartiteConstruction x).induced.IsBipartite := by
  let col : {v // v ∈ (bipartiteConstruction x).vertices} → Fin 2 := fun v =>
    if v.1 = starV ∨ v.1 % 4 = 3 then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  have hdir : ∀ a b : ℕ, (a, b) ∈ (bipartiteConstruction x).edges →
      (if a = starV ∨ a % 4 = 3 then (0 : Fin 2) else 1) ≠
        (if b = starV ∨ b % 4 = 3 then (0 : Fin 2) else 1) := by
    intro a b hab
    rcases (mem_bipartiteConstruction_edges x a b).1 hab with
      ⟨rfl, rfl⟩ | ⟨idx, _, i, _, -, rfl, rfl⟩ |
      ⟨i, _, j, _, rfl, rfl⟩ | ⟨j, _, rfl, rfl⟩ | ⟨idx, _, rfl, rfl⟩
    · simp [starV, daggerV]
    · have h1 : ¬(redV idx = starV ∨ redV idx % 4 = 3) := by unfold redV starV; omega
      have h2 : blueV i = starV ∨ blueV i % 4 = 3 := Or.inr (by unfold blueV; omega)
      rw [ite_eq_right h1, ite_eq_left h2]; decide
    · have h1 : blueV i = starV ∨ blueV i % 4 = 3 := Or.inr (by unfold blueV; omega)
      set s := (distinctList x.blue).length * (distinctList x.blue).length + 3
      have h2 : ¬(depBlueV s i j = starV ∨ depBlueV s i j % 4 = 3) := by
        unfold depBlueV starV; omega
      rw [ite_eq_left h1, ite_eq_right h2]; decide
    · have h2 : ¬(depStarV j = starV ∨ depStarV j % 4 = 3) := by unfold depStarV starV; omega
      rw [ite_eq_right h2]; simp
    · have h2 : ¬(redV idx = starV ∨ redV idx % 4 = 3) := by unfold redV starV; omega
      rw [ite_eq_right h2]; simp
  rcases huv.2 with h1 | h2
  · exact hdir u.1 v.1 h1
  · exact (hdir v.1 u.1 h2).symm

/-- **Claim 1** (`arXiv:2201.03820`, `main.tex:587–593`): the minimum vertex cover number of `H`
is `|B| + 1`. -/
theorem claim_mvc_bipartiteConstruction (x : RBDSInstance) :
    mvc (bipartiteConstruction x).induced = x.blue.toFinset.card + 1 := by
  classical
  set b := (distinctList x.blue).length
  have hb_eq : b = x.blue.toFinset.card := length_distinctList x.blue
  rw [← hb_eq]
  apply le_antisymm
  · let K : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
      insert (starNode x) ((Finset.univ : Finset (Fin b)).image fun i => blueNode x i.1 i.2)
    have hK_card : K.card ≤ b + 1 := by
      calc K.card ≤ ((Finset.univ : Finset (Fin b)).image _).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin b)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = b + 1 := by rw [Finset.card_fin]
    have hK_vc : (bipartiteConstruction x).induced.IsVertexCover (K : Set _) := by
      intro u v huv
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
      have hdir : ∀ a b' : {v // v ∈ (bipartiteConstruction x).vertices},
          (a.1, b'.1) ∈ (bipartiteConstruction x).edges → a ∈ K ∨ b' ∈ K := by
        intro a b' hab
        rcases (mem_bipartiteConstruction_edges x a.1 b'.1).1 hab with
          ⟨ha, -⟩ | ⟨_, _, i, hi, -, -, hb'⟩ | ⟨i, hi, _, _, ha, -⟩ |
          ⟨_, _, ha, -⟩ | ⟨_, _, ha, -⟩
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
        · exact Or.inr (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext hb'.symm⟩))
        · exact Or.inl (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ha.symm⟩))
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
      rcases huv.2 with h1 | h2
      · simpa [Finset.mem_coe] using hdir u v h1
      · simpa [Finset.mem_coe] using (hdir v u h2).symm
    exact mvc_le_iff.2 ⟨K, hK_vc, hK_card⟩
  · obtain ⟨S, hS_vc, hS_card⟩ := exists_vertexCover_card_eq_mvc (bipartiteConstruction x).induced
    rw [← hS_card]
    let pickStar : {v // v ∈ (bipartiteConstruction x).vertices} :=
      if starNode x ∈ S then starNode x else depStarNode x 0 (by omega)
    let pickBlue : Fin b → {v // v ∈ (bipartiteConstruction x).vertices} := fun i =>
      if blueNode x i.1 i.2 ∈ S then blueNode x i.1 i.2
      else depBlueNode x i.1 0 i.2 (by omega)
    have hpickStar_mem : pickStar ∈ S := by
      dsimp only [pickStar]
      split_ifs with h
      · exact h
      · exact (hS_vc (adj_star_depStar x 0 (by omega))).resolve_left h
    have hpickBlue_mem : ∀ i : Fin b, pickBlue i ∈ S := by
      intro i
      dsimp only [pickBlue]
      split_ifs with h
      · exact h
      · exact (hS_vc (adj_blue_depBlue x i.1 0 i.2 (by omega))).resolve_left h
    let M : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
      insert pickStar ((Finset.univ : Finset (Fin b)).image pickBlue)
    have hM_sub : M ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzm
      · exact hpickStar_mem
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hzm
        exact hpickBlue_mem i
    have hinj : Function.Injective pickBlue := by
      intro i j hij
      have hval : (pickBlue i).1 = (pickBlue j).1 := congrArg Subtype.val hij
      dsimp only [pickBlue] at hval
      split_ifs at hval
      · exact Fin.ext (blueV_injective hval)
      · exact absurd hval (blueV_ne_depBlueV _ _ _ _)
      · exact absurd hval.symm (blueV_ne_depBlueV _ _ _ _)
      · exact Fin.ext (depBlueV_injective (by omega) (by omega) hval).1
    have hnot : pickStar ∉ (Finset.univ : Finset (Fin b)).image pickBlue := by
      intro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      have hval : (pickBlue i).1 = pickStar.1 := congrArg Subtype.val hi
      dsimp only [pickBlue, pickStar] at hval
      split_ifs at hval
      · exact absurd hval.symm (starV_ne_blueV i.1)
      · exact absurd hval (blueV_ne_depStarV i.1 0)
      · exact absurd hval.symm (starV_ne_depBlueV _ i.1 0)
      · exact absurd hval.symm (depStarV_ne_depBlueV 0 _ i.1 0)
    have hM_card : M.card = b + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hM_card ▸ Finset.card_le_card hM_sub

/-- **Claim 2 (`claim-invariant`)** (`arXiv:2201.03820`, `main.tex:595–603`): assuming `k < |B|`,
any vertex cover of `H` of size at most `|B| + k + 2` must contain `★` and every blue vertex `B`.
-/
theorem claim_invariant_bipartiteConstruction {x : RBDSInstance}
    (hk : x.k < x.blue.toFinset.card)
    {S : Finset {v // v ∈ (bipartiteConstruction x).vertices}}
    (hvc : (bipartiteConstruction x).induced.IsVertexCover (S : Set _))
    (hcard : S.card ≤ x.blue.toFinset.card + x.k + 2) :
    starNode x ∈ S ∧ ∀ i (hi : i < (distinctList x.blue).length), blueNode x i hi ∈ S := by
  classical
  set b := (distinctList x.blue).length
  have hb_eq : b = x.blue.toFinset.card := length_distinctList x.blue
  set s := b * b + 3 with hs_def
  have hlt_s : b + x.k + 2 < s := by
    have h1 : x.k < b := hb_eq.symm ▸ hk
    nlinarith
  constructor
  · by_contra hstar
    let Dset : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
      (Finset.univ : Finset (Fin s)).image fun j => depStarNode x j.1 j.2
    have hsub : Dset ⊆ S := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hvc (adj_star_depStar x j.1 j.2)).resolve_left hstar
    have hDcard : Dset.card = s := by
      rw [Finset.card_image_of_injective _
        (fun a b hab => Fin.ext (depStarV_injective (congrArg Subtype.val hab))), Finset.card_fin]
    have := Finset.card_le_card hsub
    omega
  · intro i hi
    by_contra hblue
    let Cset : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
      (Finset.univ : Finset (Fin s)).image fun j => depBlueNode x i j.1 hi j.2
    have hsub : Cset ⊆ S := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hvc (adj_blue_depBlue x i j.1 hi j.2)).resolve_left hblue
    have hCcard : Cset.card = s := by
      rw [Finset.card_image_of_injective _ (fun a b hab =>
        Fin.ext (depBlueV_injective a.2 b.2 (congrArg Subtype.val hab)).2), Finset.card_fin]
    have := Finset.card_le_card hsub
    omega

/-- **Forward Direction & Claim 3** (`arXiv:2201.03820`, `main.tex:633–1859`): if `x ∈ RBDS`, then
`bipartiteConstruction x` admits an eternal **connected** vertex cover (and hence an eternal vertex
cover) of size at most `|B| + k + 2`. -/
theorem bipartiteConstruction_forward {x : RBDSInstance} (hx : x ∈ RBDS) :
    HasEternalConnectedVertexCover (bipartiteConstruction x).induced
      (x.blue.toFinset.card + x.k + 2) := by
  classical
  obtain ⟨Sred, hSred_sub, hSred_card, hSred_dom⟩ := mem_RBDS_iff.1 hx
  set R := distinctList x.red
  set B := distinctList x.blue
  set r := R.length
  set b := B.length
  have hb_eq : b = x.blue.toFinset.card := length_distinctList x.blue
  let SA : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
    ((Finset.univ : Finset (Fin r)).filter fun idx => R[idx.1] ∈ Sred).image
      fun idx => redNode x idx.1 idx.2
  have hSA_card : SA.card ≤ Sred.card := by
    have himg : ((Finset.univ : Finset (Fin r)).filter fun idx => R[idx.1] ∈ Sred).image
        (fun idx : Fin r => R[idx.1]) ⊆ Sred := by
      intro z hz
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hidx).2
    have hR_inj : Function.Injective (fun idx : Fin r => R[idx.1]) := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctList x.red)).1 hab)
    calc SA.card ≤ ((Finset.univ : Finset (Fin r)).filter fun idx => R[idx.1] ∈ Sred).card :=
          Finset.card_image_le
      _ = (((Finset.univ : Finset (Fin r)).filter fun idx => R[idx.1] ∈ Sred).image
            fun idx : Fin r => R[idx.1]).card := (Finset.card_image_of_injective _ hR_inj).symm
      _ ≤ Sred.card := Finset.card_le_card himg
  let Bset : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
    (Finset.univ : Finset (Fin b)).image fun i => blueNode x i.1 i.2
  let K₀ : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
    insert (starNode x) (Bset ∪ SA)
  have hK₀_card : K₀.card ≤ b + x.k + 1 := by
    have hBcard : Bset.card ≤ b := by
      calc Bset.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
        _ = b := Finset.card_fin b
    calc K₀.card ≤ (Bset ∪ SA).card + 1 := Finset.card_insert_le _ _
      _ ≤ Bset.card + SA.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ b + x.k + 1 := by omega
  have hK₀_vc : (bipartiteConstruction x).induced.IsVertexCover (K₀ : Set _) := by
    intro u v huv
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    have hdir : ∀ a b' : {v // v ∈ (bipartiteConstruction x).vertices},
        (a.1, b'.1) ∈ (bipartiteConstruction x).edges → a ∈ K₀ ∨ b' ∈ K₀ := by
      intro a b' hab
      rcases (mem_bipartiteConstruction_edges x a.1 b'.1).1 hab with
        ⟨ha, -⟩ | ⟨_, _, i, hi, -, -, hb'⟩ | ⟨i, hi, _, _, ha, -⟩ |
        ⟨_, _, ha, -⟩ | ⟨_, _, ha, -⟩
      · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext hb'.symm⟩)))
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ha.symm⟩)))
      · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
      · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
    rcases huv.2 with h1 | h2
    · simpa [Finset.mem_coe] using hdir u v h1
    · simpa [Finset.mem_coe] using (hdir v u h2).symm
  have hstar_K₀ : starNode x ∈ (K₀ : Set _) := Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  have hK₀_conn : ((bipartiteConstruction x).induced.induce (K₀ : Set _)).Connected := by
    have hreach : ∀ z : (K₀ : Set {v // v ∈ (bipartiteConstruction x).vertices}),
        ((bipartiteConstruction x).induced.induce (K₀ : Set _)).Reachable
          ⟨starNode x, hstar_K₀⟩ z := by
      intro z
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 z.2) with hzs | hzBSA
      · have : z = ⟨starNode x, hstar_K₀⟩ := Subtype.ext hzs
        rw [this]
      · rcases Finset.mem_union.1 hzBSA with hzB | hzA
        · obtain ⟨i, -, hzi⟩ := Finset.mem_image.1 hzB
          have hbi_mem : B[i.1] ∈ x.blue := mem_distinctList.1 (List.getElem_mem i.2)
          obtain ⟨rv, hrvS, hrvb⟩ := hSred_dom B[i.1] hbi_mem
          have hrvR : rv ∈ R := mem_distinctList.2 (hSred_sub rv hrvS)
          obtain ⟨idx, hidx, hRidx⟩ := List.mem_iff_getElem.1 hrvR
          have hred_K₀ : redNode x idx hidx ∈ (K₀ : Set _) :=
            Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨⟨idx, hidx⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hRidx.symm ▸ hrvS⟩, rfl⟩)))
          have h1 : ((bipartiteConstruction x).induced.induce (K₀ : Set _)).Adj
              ⟨starNode x, hstar_K₀⟩ ⟨redNode x idx hidx, hred_K₀⟩ := adj_star_red x idx hidx
          have h2 : ((bipartiteConstruction x).induced.induce (K₀ : Set _)).Adj
              ⟨redNode x idx hidx, hred_K₀⟩ z := by
            change (bipartiteConstruction x).induced.Adj (redNode x idx hidx) z.1
            rw [← hzi]
            exact adj_red_blue x idx i.1 hidx i.2 (hRidx.symm ▸ hrvb)
          exact h1.reachable.trans h2.reachable
        · obtain ⟨idx, -, hzidx⟩ := Finset.mem_image.1 hzA
          have h1 : ((bipartiteConstruction x).induced.induce (K₀ : Set _)).Adj
              ⟨starNode x, hstar_K₀⟩ z := by
            change (bipartiteConstruction x).induced.Adj (starNode x) z.1
            rw [← hzidx]
            exact adj_star_red x idx.1 idx.2
          exact h1.reachable
    have : Nonempty (K₀ : Set _) := ⟨⟨starNode x, hstar_K₀⟩⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have hdagger_not : daggerNode x ∉ K₀ := by
    intro hmem
    rcases Finset.mem_insert.1 hmem with h1 | h2
    · exact absurd (congrArg Subtype.val h1) starV_ne_daggerV.symm
    · rcases Finset.mem_union.1 h2 with hB | hA
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hB
        exact absurd (congrArg Subtype.val hi) (daggerV_ne_blueV i.1).symm
      · obtain ⟨idx, -, hidx⟩ := Finset.mem_image.1 hA
        exact absurd (congrArg Subtype.val hidx) (daggerV_ne_redV idx.1).symm
  have hExt : ∃ y, y ∉ K₀ ∧ ∃ w ∈ K₀, (bipartiteConstruction x).induced.Adj y w :=
    ⟨daggerNode x, hdagger_not, starNode x, Finset.mem_insert_self _ _,
      (adj_star_dagger x).symm⟩
  exact (hasEternalConnectedVertexCover_of_connected_vertexCover hK₀_vc hK₀_conn hExt).mono
    (by omega)

/-- **Backward Direction** (`arXiv:2201.03820`, `main.tex:607–631`): assuming every blue vertex has
at least one red neighbor and `k < |B|`, if `bipartiteConstruction x` admits an eternal vertex
cover of size at most `|B| + k + 2`, then `x ∈ RBDS`. -/
theorem bipartiteConstruction_backward {x : RBDSInstance}
    (hdom_blue : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges)
    (hk : x.k < x.blue.toFinset.card)
    (hEVC : HasEternalVertexCover (bipartiteConstruction x).induced
      (x.blue.toFinset.card + x.k + 2)) :
    x ∈ RBDS := by
  classical
  set R := distinctList x.red
  set B := distinctList x.blue
  set r := R.length
  set b := B.length
  set s := b * b + 3
  have hb_eq : b = x.blue.toFinset.card := length_distinctList x.blue
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 hEVC
  obtain ⟨S₀, hS₀⟩ := hF.nonempty
  have hex_dag : ∃ S ∈ F, daggerNode x ∈ S := by
    by_cases hdag : daggerNode x ∈ S₀
    · exact ⟨S₀, hS₀, hdag⟩
    · obtain ⟨S₁, hS₁, hmv⟩ := hF.defend hS₀ (adj_star_dagger x)
      exact ⟨S₁, hS₁, hmv.dest_mem_of_notMem hdag⟩
  obtain ⟨S, hSF, hdagS⟩ := hex_dag
  have hS_vc : (bipartiteConstruction x).induced.IsVertexCover (S : Set _) := hF.isVertexCover hSF
  have hS_card : S.card ≤ b + x.k + 2 := hb_eq ▸ hF.card_le hSF
  have hinv := claim_invariant_bipartiteConstruction hk hS_vc (hF.card_le hSF)
  have hblue_nbr : ∀ i : Fin b, ∃ rv ∈ x.red, (rv, B[i.1]) ∈ x.edges := fun i =>
    hdom_blue B[i.1] (mem_distinctList.1 (List.getElem_mem i.2))
  choose nbrOf hnbr_red hnbr_edge using hblue_nbr
  let Bset : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
    (Finset.univ : Finset (Fin b)).image fun i => blueNode x i.1 i.2
  let Core : Finset {v // v ∈ (bipartiteConstruction x).vertices} :=
    insert (starNode x) (insert (daggerNode x) Bset)
  have hCore_sub : Core ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz1
    · exact hinv.1
    · rcases Finset.mem_insert.1 hz1 with rfl | hzB
      · exact hdagS
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hzB
        exact hinv.2 i.1 i.2
  have hCore_card : Core.card = b + 2 := by
    have hB_card : Bset.card = b := by
      rw [Finset.card_image_of_injective _
        (fun a c hac => Fin.ext (blueV_injective (congrArg Subtype.val hac))), Finset.card_fin]
    have hdag_not_B : daggerNode x ∉ Bset := by
      intro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      exact absurd (congrArg Subtype.val hi) (daggerV_ne_blueV i.1).symm
    have hstar_not : starNode x ∉ insert (daggerNode x) Bset := by
      intro hmem
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact absurd (congrArg Subtype.val h1) starV_ne_daggerV
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h2
        exact absurd (congrArg Subtype.val hi) (starV_ne_blueV i.1).symm
    rw [Finset.card_insert_of_notMem hstar_not, Finset.card_insert_of_notMem hdag_not_B, hB_card]
  let Rem := S \ Core
  have hRem_card : Rem.card ≤ x.k := by
    have h1 := Finset.card_sdiff_add_card_eq_card hCore_sub
    change (S \ Core).card ≤ x.k
    omega
  let isRedOrDep (z : {v // v ∈ (bipartiteConstruction x).vertices}) : Prop :=
    (∃ idx : Fin r, z = redNode x idx.1 idx.2) ∨
    (∃ i : Fin b, ∃ j : Fin s, z = depBlueNode x i.1 j.1 i.2 j.2)
  let proj (z : {v // v ∈ (bipartiteConstruction x).vertices}) : ℕ :=
    if h1 : ∃ idx : Fin r, z = redNode x idx.1 idx.2 then R[h1.choose.1]
    else if h2 : ∃ i : Fin b, ∃ j : Fin s, z = depBlueNode x i.1 j.1 i.2 j.2 then
      nbrOf h2.choose
    else 0
  let D : Finset ℕ := (Rem.filter isRedOrDep).image proj
  rw [mem_RBDS_iff]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro rv hrv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hrv
    have hzP := (Finset.mem_filter.1 hz).2
    dsimp only [proj]
    split_ifs with h1 h2
    · exact mem_distinctList.1 (List.getElem_mem h1.choose.2)
    · exact hnbr_red h2.choose
    · rcases hzP with h1' | h2'
      · exact absurd h1' h1
      · exact absurd h2' h2
  · calc D.card ≤ (Rem.filter isRedOrDep).card := Finset.card_image_le
      _ ≤ Rem.card := Finset.card_filter_le _ _
      _ ≤ x.k := hRem_card
  · intro bv hbv
    have hbvB : bv ∈ B := mem_distinctList.2 hbv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hbvB
    by_contra hnot_dom
    push Not at hnot_dom
    have hno_nbr : ∀ w ∈ S, ¬(bipartiteConstruction x).induced.Adj w (blueNode x i hi) := by
      intro w hwS hadj
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h1 | h2
      · rcases (mem_bipartiteConstruction_edges x w.1 (blueV i)).1 h1 with
          ⟨-, hne⟩ | ⟨idx, hidx, i', hi', hedge, hw_eq, hbi_eq⟩ |
          ⟨i', _, j, _, -, hne⟩ | ⟨j, _, -, hne⟩ | ⟨idx, _, -, hne⟩
        · exact absurd hne.symm (daggerV_ne_blueV i)
        · obtain rfl := blueV_injective hbi_eq
          have hw_not_core : w ∉ Core := by
            intro hc
            rcases Finset.mem_insert.1 hc with h | hc1
            · exact absurd (hw_eq.symm.trans (congrArg Subtype.val h)) (starV_ne_redV idx).symm
            · rcases Finset.mem_insert.1 hc1 with h | hcB
              · exact absurd (hw_eq.symm.trans (congrArg Subtype.val h))
                  (daggerV_ne_redV idx).symm
              · obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hcB
                exact absurd (hw_eq.symm.trans (congrArg Subtype.val hj').symm)
                  (redV_ne_blueV idx j'.1)
          have hw_rem : w ∈ Rem := Finset.mem_sdiff.2 ⟨hwS, hw_not_core⟩
          have h1w : ∃ idx' : Fin r, w = redNode x idx'.1 idx'.2 :=
            ⟨⟨idx, hidx⟩, Subtype.ext hw_eq⟩
          have hproj_eq : proj w = R[idx] := by
            simp only [proj, h1w, ↓reduceDIte]
            have hEq : (h1w.choose : Fin r).1 = idx :=
              redV_injective ((congrArg Subtype.val h1w.choose_spec).symm.trans hw_eq)
            simp [hEq]
          have hmemD : R[idx] ∈ D := Finset.mem_image.2
            ⟨w, Finset.mem_filter.2 ⟨hw_rem, Or.inl h1w⟩, hproj_eq⟩
          exact hnot_dom R[idx] hmemD hedge
        · exact absurd hne (blueV_ne_depBlueV i s i' j)
        · exact absurd hne (blueV_ne_depStarV i j)
        · exact absurd hne.symm (redV_ne_blueV idx i)
      · rcases (mem_bipartiteConstruction_edges x (blueV i) w.1).1 h2 with
          ⟨hne, -⟩ | ⟨idx, _, _, _, -, hne, -⟩ |
          ⟨i', hi', j, hj, hbi_eq, hw_eq⟩ | ⟨j, _, hne, -⟩ | ⟨idx, _, hne, -⟩
        · exact absurd hne.symm (starV_ne_blueV i)
        · exact absurd hne.symm (redV_ne_blueV idx i)
        · obtain rfl := blueV_injective hbi_eq
          have hw_not_core : w ∉ Core := by
            intro hc
            rcases Finset.mem_insert.1 hc with h | hc1
            · exact absurd (hw_eq.symm.trans (congrArg Subtype.val h))
                (starV_ne_depBlueV s i j).symm
            · rcases Finset.mem_insert.1 hc1 with h | hcB
              · exact absurd (hw_eq.symm.trans (congrArg Subtype.val h))
                  (daggerV_ne_depBlueV s i j).symm
              · obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hcB
                exact absurd (hw_eq.symm.trans (congrArg Subtype.val hj').symm)
                  (blueV_ne_depBlueV j'.1 s i j).symm
          have hw_rem : w ∈ Rem := Finset.mem_sdiff.2 ⟨hwS, hw_not_core⟩
          have hnot1 : ¬∃ idx' : Fin r, w = redNode x idx'.1 idx'.2 := by
            rintro ⟨idx', hidx'⟩
            exact absurd (hw_eq.symm.trans (congrArg Subtype.val hidx'))
              (redV_ne_depBlueV idx'.1 s i j).symm
          have h2w : ∃ i'' : Fin b, ∃ j'' : Fin s, w = depBlueNode x i''.1 j''.1 i''.2 j''.2 :=
            ⟨⟨i, hi⟩, ⟨j, hj⟩, Subtype.ext hw_eq⟩
          have hproj_eq : proj w = nbrOf ⟨i, hi⟩ := by
            simp only [proj, hnot1, ↓reduceDIte, h2w]
            obtain ⟨j', hj'⟩ := h2w.choose_spec
            have hiEq : h2w.choose = ⟨i, hi⟩ := Fin.ext
              (depBlueV_injective j'.2 hj
                ((congrArg Subtype.val hj').symm.trans hw_eq)).1
            rw [hiEq]
          have hmemD : nbrOf ⟨i, hi⟩ ∈ D := Finset.mem_image.2
            ⟨w, Finset.mem_filter.2 ⟨hw_rem, Or.inr h2w⟩, hproj_eq⟩
          exact hnot_dom (nbrOf ⟨i, hi⟩) hmemD (hnbr_edge ⟨i, hi⟩)
        · exact absurd hne.symm (starV_ne_blueV i)
        · exact absurd hne.symm (starV_ne_blueV i)
    have hnbrR : nbrOf ⟨i, hi⟩ ∈ R := mem_distinctList.2 (hnbr_red ⟨i, hi⟩)
    obtain ⟨idx, hidx, hRidx⟩ := List.mem_iff_getElem.1 hnbrR
    have hadj : (bipartiteConstruction x).induced.Adj (blueNode x i hi) (redNode x idx hidx) :=
      (adj_red_blue x idx i hidx hi (hRidx.symm ▸ hnbr_edge ⟨i, hi⟩)).symm
    have hred_notS : redNode x idx hidx ∉ S := fun h => hno_nbr _ h hadj.symm
    obtain ⟨S', hS'F, hmv⟩ := hF.defend hSF hadj
    have hblue_notS' : blueNode x i hi ∉ S' :=
      hmv.notMem_after_forced_move hadj.ne hred_notS hno_nbr
    have hinv' := claim_invariant_bipartiteConstruction hk (hF.isVertexCover hS'F) (hF.card_le hS'F)
    exact hblue_notS' (hinv'.2 i hi)

/-- Every vertex of `bipartiteConstruction x` is at distance at most `3` from `★` (when every blue
vertex has a red neighbor), hence `ediam ≤ 6` (`arXiv:2201.03820`, `main.tex:1864`). -/
theorem bipartiteConstruction_ediam_le_six {x : RBDSInstance}
    (hdom_blue : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges) :
    (bipartiteConstruction x).induced.ediam ≤ 6 := by
  have hdist_star : ∀ v : {v // v ∈ (bipartiteConstruction x).vertices},
      (bipartiteConstruction x).induced.edist (starNode x) v ≤ 3 := by
    intro v
    rcases (mem_bipartiteConstruction_vertices x v.1).1 v.2 with
      hv | hv | ⟨idx, hidx, hv⟩ | ⟨i, hi, hv⟩ | ⟨j, hj, hv⟩ | ⟨i, hi, j, hj, hv⟩
    · have : v = starNode x := Subtype.ext hv
      rw [this, SimpleGraph.edist_self]; exact bot_le
    · have : v = daggerNode x := Subtype.ext hv
      rw [this]
      exact (SimpleGraph.edist_le (adj_star_dagger x).toWalk).trans (by norm_num)
    · have : v = redNode x idx hidx := Subtype.ext hv
      rw [this]
      exact (SimpleGraph.edist_le (adj_star_red x idx hidx).toWalk).trans (by norm_num)
    · have : v = blueNode x i hi := Subtype.ext hv
      rw [this]
      obtain ⟨rv, hrv, hedge⟩ := hdom_blue (distinctList x.blue)[i]
        (mem_distinctList.1 (List.getElem_mem hi))
      obtain ⟨idx, hidx, hRidx⟩ := List.mem_iff_getElem.1 (mem_distinctList.2 hrv)
      let w := (adj_star_red x idx hidx).toWalk.append
        (adj_red_blue x idx i hidx hi (hRidx.symm ▸ hedge)).toWalk
      exact (SimpleGraph.edist_le w).trans (by
        simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        norm_num)
    · have : v = depStarNode x j hj := Subtype.ext hv
      rw [this]
      exact (SimpleGraph.edist_le (adj_star_depStar x j hj).toWalk).trans (by norm_num)
    · have : v = depBlueNode x i j hi hj := Subtype.ext hv
      rw [this]
      obtain ⟨rv, hrv, hedge⟩ := hdom_blue (distinctList x.blue)[i]
        (mem_distinctList.1 (List.getElem_mem hi))
      obtain ⟨idx, hidx, hRidx⟩ := List.mem_iff_getElem.1 (mem_distinctList.2 hrv)
      let w := ((adj_star_red x idx hidx).toWalk.append
        (adj_red_blue x idx i hidx hi (hRidx.symm ▸ hedge)).toWalk).append
        (adj_blue_depBlue x i j hi hj).toWalk
      exact (SimpleGraph.edist_le w).trans (by
        simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        norm_num)
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  calc (bipartiteConstruction x).induced.edist u v
      ≤ (bipartiteConstruction x).induced.edist u (starNode x) +
          (bipartiteConstruction x).induced.edist (starNode x) v := SimpleGraph.edist_triangle
    _ = (bipartiteConstruction x).induced.edist (starNode x) u +
          (bipartiteConstruction x).induced.edist (starNode x) v := by rw [SimpleGraph.edist_comm]
    _ ≤ 3 + 3 := add_le_add (hdist_star u) (hdist_star v)
    _ = 6 := by norm_num

private theorem adj_depBlue_only {x : RBDSInstance} {i j : ℕ}
    {hi : i < (distinctList x.blue).length}
    {hj : j < (distinctList x.blue).length * (distinctList x.blue).length + 3}
    {w : {v // v ∈ (bipartiteConstruction x).vertices}}
    (hadj : (bipartiteConstruction x).induced.Adj (depBlueNode x i j hi hj) w) :
    w = blueNode x i hi := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
  set s := (distinctList x.blue).length * (distinctList x.blue).length + 3
  rcases hadj.2 with h1 | h2
  · rcases (mem_bipartiteConstruction_edges x _ w.1).1 h1 with
      ⟨h, -⟩ | ⟨idx, _, _, _, -, h, -⟩ | ⟨i', _, _, _, h, -⟩ |
      ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · exact absurd h (starV_ne_depBlueV s i j).symm
    · exact absurd h (redV_ne_depBlueV idx s i j).symm
    · exact absurd h (blueV_ne_depBlueV i' s i j).symm
    · exact absurd h (starV_ne_depBlueV s i j).symm
    · exact absurd h (starV_ne_depBlueV s i j).symm
  · rcases (mem_bipartiteConstruction_edges x w.1 _).1 h2 with
      ⟨-, h⟩ | ⟨_, _, i', _, -, -, h⟩ | ⟨i', hi', j', hj', hw, hdep⟩ |
      ⟨j', _, -, h⟩ | ⟨idx, _, -, h⟩
    · exact absurd h (daggerV_ne_depBlueV s i j).symm
    · exact absurd h (blueV_ne_depBlueV i' s i j).symm
    · obtain ⟨hi_eq, -⟩ := depBlueV_injective hj hj' hdep
      exact Subtype.ext (hw.trans (congrArg blueV hi_eq.symm))
    · exact absurd h (depStarV_ne_depBlueV j' s i j).symm
    · exact absurd h (redV_ne_depBlueV idx s i j).symm

private theorem walk_depBlue_length_ge_six {x : RBDSInstance}
    (hdom_blue : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (distinctList x.blue).length)
    (hi₂ : i₂ < (distinctList x.blue).length) (hne : i₁ ≠ i₂)
    (hno_common : ∀ rv ∈ x.red,
      ¬((rv, (distinctList x.blue)[i₁]) ∈ x.edges ∧ (rv, (distinctList x.blue)[i₂]) ∈ x.edges))
    {a b : {v // v ∈ (bipartiteConstruction x).vertices}}
    (ha : a = depBlueNode x i₁ 0 hi₁ (by omega))
    (hb : b = depBlueNode x i₂ 0 hi₂ (by omega))
    (w : (bipartiteConstruction x).induced.Walk a b) : 6 ≤ w.length := by
  cases w with
  | nil =>
    have hval : (depBlueNode x i₁ 0 hi₁ (by omega)).1 = (depBlueNode x i₂ 0 hi₂ (by omega)).1 :=
      congrArg Subtype.val (ha.symm.trans hb)
    exact absurd (depBlueV_injective (by omega) (by omega) hval).1 hne
  | @cons _ u₁ _ h1 w₁ =>
    have hu₁ : u₁ = blueNode x i₁ hi₁ := adj_depBlue_only (ha ▸ h1)
    subst hu₁
    cases w₁ with
    | nil =>
      exact absurd (congrArg Subtype.val hb) (blueV_ne_depBlueV i₁ _ i₂ 0)
    | @cons _ u₂ _ h2 w₂ =>
      cases w₂ with
      | nil =>
        have hEq := adj_depBlue_only (hb ▸ h2.symm)
        exact absurd (blueV_injective (congrArg Subtype.val hEq)) hne
      | @cons _ u₃ _ h3 w₃ =>
        cases w₃ with
        | nil =>
          have hu₂ : u₂ = blueNode x i₂ hi₂ := adj_depBlue_only (hb ▸ h3.symm)
          subst hu₂
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at h2
          rcases h2.2 with he | he <;>
            rcases (mem_bipartiteConstruction_edges x _ _).1 he with
              ⟨h, -⟩ | ⟨idx, _, _, _, -, h, -⟩ | ⟨_, _, _, _, -, h⟩ |
              ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
          · exact absurd h (starV_ne_blueV i₁).symm
          · exact absurd h (redV_ne_blueV idx i₁).symm
          · exact absurd h (blueV_ne_depBlueV i₂ _ _ _)
          · exact absurd h (starV_ne_blueV i₁).symm
          · exact absurd h (starV_ne_blueV i₁).symm
          · exact absurd h (starV_ne_blueV i₂).symm
          · exact absurd h (redV_ne_blueV idx i₂).symm
          · exact absurd h (blueV_ne_depBlueV i₁ _ _ _)
          · exact absurd h (starV_ne_blueV i₂).symm
          · exact absurd h (starV_ne_blueV i₂).symm
        | @cons _ u₄ _ h4 w₄ =>
          cases w₄ with
          | nil =>
            have hu₃ : u₃ = blueNode x i₂ hi₂ := adj_depBlue_only (hb ▸ h4.symm)
            subst hu₃
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at h2 h3
            have h2red : ∃ idx, ∃ hidx : idx < (distinctList x.red).length,
                u₂ = redNode x idx hidx ∧
                ((distinctList x.red)[idx], (distinctList x.blue)[i₁]) ∈ x.edges := by
              rcases h2.2 with he | he
              · rcases (mem_bipartiteConstruction_edges x _ _).1 he with
                  ⟨h, -⟩ | ⟨idx, _, _, _, -, h, -⟩ | ⟨i', hi', j, hj, hbi, hu2⟩ |
                  ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
                · exact absurd h (starV_ne_blueV i₁).symm
                · exact absurd h (redV_ne_blueV idx i₁).symm
                · obtain rfl := blueV_injective hbi
                  have hu2' : u₂ = depBlueNode x i₁ j hi₁ hj := Subtype.ext hu2
                  have h3' : (bipartiteConstruction x).induced.Adj (depBlueNode x i₁ j hi₁ hj)
                      (blueNode x i₂ hi₂) := hu2' ▸
                    ((Graph.induced_adj (G := bipartiteConstruction x)).2
                      ((Graph.toSimpleGraph_adj (G := bipartiteConstruction x)).2 h3))
                  exact absurd (blueV_injective (congrArg Subtype.val (adj_depBlue_only h3')))
                    hne.symm
                · exact absurd h (starV_ne_blueV i₁).symm
                · exact absurd h (starV_ne_blueV i₁).symm
              · rcases (mem_bipartiteConstruction_edges x _ _).1 he with
                  ⟨-, h⟩ | ⟨idx, hidx, i', hi', hedge, hu2, hbi⟩ | ⟨_, _, _, _, -, h⟩ |
                  ⟨_, _, -, h⟩ | ⟨idx, _, -, h⟩
                · exact absurd h (daggerV_ne_blueV i₁).symm
                · obtain rfl := blueV_injective hbi
                  exact ⟨idx, hidx, Subtype.ext hu2, hedge⟩
                · exact absurd h (blueV_ne_depBlueV i₁ _ _ _)
                · exact absurd h (blueV_ne_depStarV i₁ _)
                · exact absurd h (redV_ne_blueV idx i₁).symm
            obtain ⟨idx, hidx, rfl, hedge₁⟩ := h2red
            have hedge₂ : ((distinctList x.red)[idx], (distinctList x.blue)[i₂]) ∈ x.edges := by
              rcases h3.2 with he | he
              · rcases (mem_bipartiteConstruction_edges x _ _).1 he with
                  ⟨h, -⟩ | ⟨idx', _, i', _, hedge, hred, hbi⟩ | ⟨_, _, _, _, h, -⟩ |
                  ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
                · exact absurd h (starV_ne_redV idx).symm
                · obtain rfl := redV_injective hred
                  obtain rfl := blueV_injective hbi
                  exact hedge
                · exact absurd h (redV_ne_blueV idx _)
                · exact absurd h (starV_ne_redV idx).symm
                · exact absurd h (starV_ne_redV idx).symm
              · rcases (mem_bipartiteConstruction_edges x _ _).1 he with
                  ⟨h, -⟩ | ⟨idx', _, _, _, -, h, -⟩ | ⟨_, _, _, _, -, h⟩ |
                  ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
                · exact absurd h (starV_ne_blueV i₂).symm
                · exact absurd h (redV_ne_blueV idx' i₂).symm
                · exact absurd h (redV_ne_depBlueV idx _ _ _)
                · exact absurd h (starV_ne_blueV i₂).symm
                · exact absurd h (starV_ne_blueV i₂).symm
            exact absurd ⟨hedge₁, hedge₂⟩
              (hno_common _ (mem_distinctList.1 (List.getElem_mem hidx)))
          | @cons _ u₅ _ h5 w₅ =>
            cases w₅ with
            | nil =>
              have hu₄ : u₄ = blueNode x i₂ hi₂ := adj_depBlue_only (hb ▸ h5.symm)
              subst hu₄
              obtain ⟨col⟩ := bipartiteConstruction_isBipartite x
              have hc1 : col (blueNode x i₁ hi₁) ≠ col u₂ := col.valid h2
              have hc2 : col u₂ ≠ col u₃ := col.valid h3
              have hc3 : col u₃ ≠ col (blueNode x i₂ hi₂) := col.valid h4
              obtain ⟨rv₁, hrv₁, he₁⟩ := hdom_blue (distinctList x.blue)[i₁]
                (mem_distinctList.1 (List.getElem_mem hi₁))
              obtain ⟨idx₁, hidx₁, hR₁⟩ := List.mem_iff_getElem.1 (mem_distinctList.2 hrv₁)
              obtain ⟨rv₂, hrv₂, he₂⟩ := hdom_blue (distinctList x.blue)[i₂]
                (mem_distinctList.1 (List.getElem_mem hi₂))
              obtain ⟨idx₂, hidx₂, hR₂⟩ := List.mem_iff_getElem.1 (mem_distinctList.2 hrv₂)
              have hs1 := col.valid (adj_star_red x idx₁ hidx₁)
              have hr1 := col.valid (adj_red_blue x idx₁ i₁ hidx₁ hi₁ (hR₁.symm ▸ he₁))
              have hs2 := col.valid (adj_star_red x idx₂ hidx₂)
              have hr2 := col.valid (adj_red_blue x idx₂ i₂ hidx₂ hi₂ (hR₂.symm ▸ he₂))
              have hfin : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
              have hsame : col (blueNode x i₁ hi₁) = col (blueNode x i₂ hi₂) :=
                (hfin _ _ _ hr1.symm hs1.symm).trans (hfin _ _ _ hs2 hr2)
              have hdiff : col (blueNode x i₁ hi₁) ≠ col (blueNode x i₂ hi₂) := by
                rw [hfin _ _ _ hc1 hc2]
                exact hc3
              exact absurd hsame hdiff
            | cons _ w₆ =>
              simp only [SimpleGraph.Walk.length_cons]
              omega

/-- If two distinct blue vertices share no common red neighbor (and every blue vertex has a red
neighbor), then `bipartiteConstruction x` has **exact** extended diameter `6`. -/
theorem bipartiteConstruction_ediam_eq_six_of_no_common_neighbor {x : RBDSInstance}
    (hdom_blue : ∀ b' ∈ x.blue, ∃ r' ∈ x.red, (r', b') ∈ x.edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (distinctList x.blue).length)
    (hi₂ : i₂ < (distinctList x.blue).length) (hne : i₁ ≠ i₂)
    (hno_common : ∀ rv ∈ x.red,
      ¬((rv, (distinctList x.blue)[i₁]) ∈ x.edges ∧ (rv, (distinctList x.blue)[i₂]) ∈ x.edges)) :
    (bipartiteConstruction x).induced.ediam = 6 := by
  apply le_antisymm (bipartiteConstruction_ediam_le_six hdom_blue)
  refine le_trans ?_ (SimpleGraph.edist_le_ediam
    (u := depBlueNode x i₁ 0 hi₁ (by omega)) (v := depBlueNode x i₂ 0 hi₂ (by omega)))
  rw [SimpleGraph.edist]
  refine le_iInf fun w => ?_
  exact_mod_cast walk_depBlue_length_ge_six hdom_blue hi₁ hi₂ hne hno_common rfl rfl w

/-! ### Polynomial-time computability of `bipartiteConstruction` -/

private theorem computableInPolyTime_redV_comp {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun c => redV (f c)) enc encNat := by
  unfold redV
  exact binary_add' (binary_mul' (const 4) (unary_to_binary.comp' hf)) (const 2)

private theorem computableInPolyTime_blueV_comp {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun c => blueV (f c)) enc encNat := by
  unfold blueV
  exact binary_add' (binary_mul' (const 4) (unary_to_binary.comp' hf)) (const 3)

private theorem computableInPolyTime_depStarV_comp {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun c => depStarV (f c)) enc encNat := by
  unfold depStarV
  exact binary_add' (binary_mul' (const 4) (unary_to_binary.comp' hf)) (const 4)

private theorem computableInPolyTime_depBlueV_comp {γ : Type} {enc : γ ↪ List Bool}
    {s i j : γ → ℕ} (hs : ComputableInPolyTime s enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => depBlueV (s c) (i c) (j c)) enc encNat := by
  unfold depBlueV
  have h1 : ComputableInPolyTime (fun c => i c * s c + j c) enc encUnary :=
    unary_add.comp' ((unary_mul.comp' (hi.prod hs)).prod hj)
  exact binary_add' (binary_mul' (const 4) (unary_to_binary.comp' h1)) (const 5)

private theorem computableInPolyTime_bipartiteVerts :
    ComputableInPolyTime (fun x : RBDSInstance => (bipartiteConstruction x).vertices)
      encRBDS (encList encNat) := by
  have hR : ComputableInPolyTime (fun x : RBDSInstance => distinctList x.red)
      encRBDS (encList encNat) :=
    computableInPolyTime_distinctList.comp' (encRBDS_red_polyTime id')
  have hB : ComputableInPolyTime (fun x : RBDSInstance => distinctList x.blue)
      encRBDS (encList encNat) :=
    computableInPolyTime_distinctList.comp' (encRBDS_blue_polyTime id')
  have hr : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.red).length)
      encRBDS encUnary := (length_list encNat).comp' hR
  have hb : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.blue).length)
      encRBDS encUnary := (length_list encNat).comp' hB
  have hs : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (distinctList x.blue).length * (distinctList x.blue).length + 3) encRBDS encUnary :=
    unary_add.comp' ((unary_mul.comp' (hb.prod hb)).prod (const 3))
  have hRedVs : ComputableInPolyTime
      (fun x : RBDSInstance => (List.range (distinctList x.red).length).map redV)
      encRBDS (encList encNat) :=
    mapWithInput (unary_range' hr) (computableInPolyTime_redV_comp (snd encRBDS encUnary))
  have hBlueVs : ComputableInPolyTime
      (fun x : RBDSInstance => (List.range (distinctList x.blue).length).map blueV)
      encRBDS (encList encNat) :=
    mapWithInput (unary_range' hb) (computableInPolyTime_blueV_comp (snd encRBDS encUnary))
  have hDepStarVs : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map depStarV)
      encRBDS (encList encNat) :=
    mapWithInput (unary_range' hs) (computableInPolyTime_depStarV_comp (snd encRBDS encUnary))
  have hDepBlueLeaf : ComputableInPolyTime
      (fun p : (RBDSInstance × ℕ) × ℕ =>
        depBlueV ((distinctList p.1.1.blue).length * (distinctList p.1.1.blue).length + 3)
          p.1.2 p.2)
      (encPair (encPair encRBDS encUnary) encUnary) encNat :=
    computableInPolyTime_depBlueV_comp
      (hs.comp' ((fst encRBDS encUnary).comp' (fst (encPair encRBDS encUnary) encUnary)))
      ((snd encRBDS encUnary).comp' (fst (encPair encRBDS encUnary) encUnary))
      (snd (encPair encRBDS encUnary) encUnary)
  have hDepBlueMid : ComputableInPolyTime
      (fun p : RBDSInstance × ℕ =>
        (List.range ((distinctList p.1.blue).length * (distinctList p.1.blue).length + 3)).map
          fun j =>
            depBlueV ((distinctList p.1.blue).length * (distinctList p.1.blue).length + 3) p.2 j)
      (encPair encRBDS encUnary) (encList encNat) :=
    mapWithInput (unary_range' (hs.comp' (fst encRBDS encUnary))) hDepBlueLeaf
  have hDepBlueVs : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (List.range (distinctList x.blue).length).flatMap fun i =>
          (List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map
            fun j =>
              depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j)
      encRBDS (encList encNat) :=
    flatMapWithInput (unary_range' hb) hDepBlueMid
  unfold bipartiteConstruction
  exact listAppend' (const [starV, daggerV])
    (listAppend' hRedVs (listAppend' hBlueVs (listAppend' hDepStarVs hDepBlueVs)))

private theorem computableInPolyTime_bipartiteStructEdges :
    ComputableInPolyTime
      (fun x : RBDSInstance =>
        (distinctList x.red).zipIdx.flatMap fun rp =>
          (distinctList x.blue).zipIdx.flatMap fun bp =>
            if x.edges.any (fun e => decide (e = (rp.1, bp.1))) then
              [(redV rp.2, blueV bp.2)]
            else [])
      encRBDS (encList (encPair encNat encNat)) := by
  have hR : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.red).zipIdx)
      encRBDS (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp' (computableInPolyTime_distinctList.comp' (encRBDS_red_polyTime id'))
  have hB : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.blue).zipIdx)
      encRBDS (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp' (computableInPolyTime_distinctList.comp' (encRBDS_blue_polyTime id'))
  have hCond : ComputableInPolyTime
      (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        q.1.1.edges.any fun e => decide (e = (q.1.2.1, q.2.1)))
      (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)) encBool := by
    have hE : ComputableInPolyTime
        (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.edges)
        (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
        (encList (encPair encNat encNat)) :=
      (encRBDS_edges_polyTime id').comp'
        ((fst encRBDS (encPair encNat encUnary)).comp'
          (fst (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)))
    refine anyWithInput hE ?_
    have hTarget : ComputableInPolyTime
        (fun t : ((RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => (t.1.1.2.1, t.1.2.1))
        (encPair (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
          (encPair encNat encNat))
        (encPair encNat encNat) := by
      have hr1 : ComputableInPolyTime
          (fun t : ((RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.2.1)
          (encPair (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
            (encPair encNat encNat)) encNat :=
        (fst encNat encUnary).comp'
          ((snd encRBDS (encPair encNat encUnary)).comp'
            ((fst (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)).comp'
              (fst (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
                (encPair encNat encNat))))
      have hb1 : ComputableInPolyTime
          (fun t : ((RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.2.1)
          (encPair (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
            (encPair encNat encNat)) encNat :=
        (fst encNat encUnary).comp'
          ((snd (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)).comp'
            (fst (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
              (encPair encNat encNat)))
      exact hr1.prod hb1
    have hElem : ComputableInPolyTime
        (fun t : ((RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => t.2)
        (encPair (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
          (encPair encNat encNat))
        (encPair encNat encNat) :=
      snd (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
        (encPair encNat encNat)
    exact decide_eq' hElem hTarget
  have hPair : ComputableInPolyTime
      (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) => [(redV q.1.2.2, blueV q.2.2)])
      (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
      (encList (encPair encNat encNat)) := by
    have hidx : ComputableInPolyTime
        (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
        (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)) encUnary :=
      (snd encNat encUnary).comp'
        ((snd encRBDS (encPair encNat encUnary)).comp'
          (fst (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)))
    have hi : ComputableInPolyTime
        (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary)) encUnary :=
      (snd encNat encUnary).comp'
        (snd (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
    exact cons' ((computableInPolyTime_redV_comp hidx).prod (computableInPolyTime_blueV_comp hi))
      (const [])
  have hInner : ComputableInPolyTime
      (fun q : (RBDSInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if q.1.1.edges.any (fun e => decide (e = (q.1.2.1, q.2.1))) then
          [(redV q.1.2.2, blueV q.2.2)]
        else [])
      (encPair (encPair encRBDS (encPair encNat encUnary)) (encPair encNat encUnary))
      (encList (encPair encNat encNat)) :=
    ite' hCond hPair (const [])
  have hMid : ComputableInPolyTime
      (fun p : RBDSInstance × (ℕ × ℕ) =>
        (distinctList p.1.blue).zipIdx.flatMap fun bp =>
          if p.1.edges.any (fun e => decide (e = (p.2.1, bp.1))) then
            [(redV p.2.2, blueV bp.2)]
          else [])
      (encPair encRBDS (encPair encNat encUnary)) (encList (encPair encNat encNat)) :=
    flatMapWithInput (hB.comp' (fst encRBDS (encPair encNat encUnary))) hInner
  exact flatMapWithInput hR hMid

private theorem computableInPolyTime_bipartiteOtherEdges :
    ComputableInPolyTime
      (fun x : RBDSInstance =>
        ((List.range (distinctList x.blue).length).flatMap fun i =>
            (List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map
              fun j => (blueV i,
                depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j)) ++
          (((List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map
              fun j => (starV, depStarV j)) ++
            (List.range (distinctList x.red).length).map fun idx => (starV, redV idx)))
      encRBDS (encList (encPair encNat encNat)) := by
  have hr : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.red).length)
      encRBDS encUnary :=
    (length_list encNat).comp' (computableInPolyTime_distinctList.comp' (encRBDS_red_polyTime id'))
  have hb : ComputableInPolyTime (fun x : RBDSInstance => (distinctList x.blue).length)
      encRBDS encUnary :=
    (length_list encNat).comp'
      (computableInPolyTime_distinctList.comp' (encRBDS_blue_polyTime id'))
  have hs : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (distinctList x.blue).length * (distinctList x.blue).length + 3) encRBDS encUnary :=
    unary_add.comp' ((unary_mul.comp' (hb.prod hb)).prod (const 3))
  have hSlideBlueLeaf : ComputableInPolyTime
      (fun p : (RBDSInstance × ℕ) × ℕ =>
        (blueV p.1.2,
          depBlueV ((distinctList p.1.1.blue).length * (distinctList p.1.1.blue).length + 3)
            p.1.2 p.2))
      (encPair (encPair encRBDS encUnary) encUnary) (encPair encNat encNat) := by
    have hi : ComputableInPolyTime (fun p : (RBDSInstance × ℕ) × ℕ => p.1.2)
        (encPair (encPair encRBDS encUnary) encUnary) encUnary :=
      (snd encRBDS encUnary).comp' (fst (encPair encRBDS encUnary) encUnary)
    have hj : ComputableInPolyTime (fun p : (RBDSInstance × ℕ) × ℕ => p.2)
        (encPair (encPair encRBDS encUnary) encUnary) encUnary :=
      snd (encPair encRBDS encUnary) encUnary
    have hs' : ComputableInPolyTime
        (fun p : (RBDSInstance × ℕ) × ℕ =>
          (distinctList p.1.1.blue).length * (distinctList p.1.1.blue).length + 3)
        (encPair (encPair encRBDS encUnary) encUnary) encUnary :=
      hs.comp' ((fst encRBDS encUnary).comp' (fst (encPair encRBDS encUnary) encUnary))
    exact (computableInPolyTime_blueV_comp hi).prod (computableInPolyTime_depBlueV_comp hs' hi hj)
  have hSlideBlue : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (List.range (distinctList x.blue).length).flatMap fun i =>
          (List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map
            fun j => (blueV i,
              depBlueV ((distinctList x.blue).length * (distinctList x.blue).length + 3) i j))
      encRBDS (encList (encPair encNat encNat)) :=
    flatMapWithInput (unary_range' hb)
      (mapWithInput (unary_range' (hs.comp' (fst encRBDS encUnary))) hSlideBlueLeaf)
  have hSlideStar : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (List.range ((distinctList x.blue).length * (distinctList x.blue).length + 3)).map
          fun j => (starV, depStarV j))
      encRBDS (encList (encPair encNat encNat)) :=
    mapWithInput (unary_range' hs)
      ((const starV).prod (computableInPolyTime_depStarV_comp (snd encRBDS encUnary)))
  have hSupplier : ComputableInPolyTime
      (fun x : RBDSInstance =>
        (List.range (distinctList x.red).length).map fun idx => (starV, redV idx))
      encRBDS (encList (encPair encNat encNat)) :=
    mapWithInput (unary_range' hr)
      ((const starV).prod (computableInPolyTime_redV_comp (snd encRBDS encUnary)))
  exact listAppend' hSlideBlue (listAppend' hSlideStar hSupplier)

/-- `bipartiteConstruction` is computable in polynomial time. -/
theorem computableInPolyTime_bipartiteConstruction :
    ComputableInPolyTime bipartiteConstruction encRBDS encGraph := by
  have hEdges : ComputableInPolyTime (fun x : RBDSInstance => (bipartiteConstruction x).edges)
      encRBDS (encList (encPair encNat encNat)) := by
    unfold bipartiteConstruction
    exact cons' (const (starV, daggerV))
      (listAppend' computableInPolyTime_bipartiteStructEdges
        computableInPolyTime_bipartiteOtherEdges)
  exact encGraph_mk_polyTime computableInPolyTime_bipartiteVerts hEdges

end BipartiteConstruction

end Papers.arxiv_2201_03820
